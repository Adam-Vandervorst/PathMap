use std::borrow::Cow;
use core::ops::Bound;
use fast_slice_utils::find_prefix_overlap;
use crate::utils::{BitMask, ByteMask};
use crate::zipper::*;

/// Where the focus is, relative to the bounding path
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Region {
    /// On the bounding path: the focus is a prefix of the bound, or the bound itself
    OnBound,
    /// Off the bounding path, on the side the zipper keeps.  Everything below is kept as well
    Inside,
    /// Off the bounding path, on the side the zipper drops.  Nothing below is kept
    Outside,
}

/// The focus position, as far as the bound is concerned
#[derive(Clone, Copy, Debug)]
struct Pos {
    /// Length of the longest common prefix of the focus path and the bound
    shared: usize,
    region: Region,
    /// The focus path's byte at index `shared`, the one that left the bounding path.  Meaningful
    /// only when `region` is not `OnBound`
    off_byte: u8,
}

impl Pos {
    const ROOT: Pos = Pos { shared: 0, region: Region::OnBound, off_byte: 0 };

    /// Updates the position after the focus descended `path`
    #[inline]
    fn descend(&mut self, bound: &[u8], above: bool, path: &[u8]) {
        if self.region != Region::OnBound {
            return
        }
        let rest = &bound[self.shared..];
        let overlap = find_prefix_overlap(rest, path);
        self.shared += overlap;
        if overlap < path.len() {
            let byte = path[overlap];
            //A path that continues below the end of the bound sorts after it, as does one that
            // leaves the bound on a greater byte
            let after = overlap == rest.len() || byte > rest[overlap];
            self.region = if after == above { Region::Inside } else { Region::Outside };
            self.off_byte = byte;
        }
    }

    /// Updates the position after the focus ascended to `depth`
    #[inline]
    fn ascend(&mut self, depth: usize) {
        if depth <= self.shared {
            self.shared = depth;
            self.region = Region::OnBound;
        }
    }
}

/// Keeps a [`Pos`] current while the source zipper moves on its own, by observing its movement
struct Tracker<'a> {
    bound: &'a [u8],
    above: bool,
    depth: usize,
    pos: &'a mut Pos,
}

impl PathObserver for Tracker<'_> {
    #[inline]
    fn descend_to(&mut self, path: &[u8]) {
        self.pos.descend(self.bound, self.above, path);
        self.depth += path.len();
    }
    #[inline]
    fn ascend(&mut self, steps: usize) {
        self.depth -= steps;
        self.pos.ascend(self.depth);
    }
}

/// A [Zipper] type that wraps another `Zipper`, and keeps only the part of its trie that sorts
/// above or below a bounding path
///
/// Paths are ordered the way a trie is traversed: byte by byte, with a path sorting before every
/// path it is a prefix of.  That is the order in which [`to_next_val`](ZipperIteration::to_next_val)
/// visits values.  [`above`](Self::above) keeps the paths that sort after the bound and
/// [`below`](Self::below) the ones that sort before it; `inclusive` decides whether the bound
/// itself is kept.
///
/// The `BoundedZipper` has the root of the `source` zipper, and paths keep their place.  Paths
/// that only lead to dropped parts of the trie do not exist in the `BoundedZipper`, so it behaves
/// like a zipper over a copy of the source with the dropped values removed and their paths pruned.
/// The root is the one path that is never pruned.
///
/// The bound costs one pass along the bounding path when the zipper is created.  After that, the
/// source zipper does all the moving, and while the focus is off the bounding path, operations are
/// handed to it as they are.  To keep the paths between two bounds, bound a `BoundedZipper` again.
///
/// ```
/// use pathmap::{PathMap, zipper::*};
///
/// let keys: [&[u8]; 5] = [b"ant", b"bat", b"bee", b"beetle", b"cat"];
/// let map: PathMap<()> = keys.into_iter().map(|k| (k, ())).collect();
/// let collect = |mut z: BoundedZipper<_>| {
///     let mut paths = Vec::new();
///     while z.to_next_val() {
///         paths.push(String::from_utf8(z.path().to_vec()).unwrap());
///     }
///     paths
/// };
///
/// let z = BoundedZipper::above(map.read_zipper(), b"bee", true);
/// assert_eq!(collect(z), ["bee", "beetle", "cat"]);
///
/// let z = BoundedZipper::above(map.read_zipper(), b"bee", false);
/// assert_eq!(collect(z), ["beetle", "cat"]);
///
/// let z = BoundedZipper::below(map.read_zipper(), b"bee", true);
/// assert_eq!(collect(z), ["ant", "bat", "bee"]);
///
/// // The bound doesn't have to be a path in the trie
/// let mut z = BoundedZipper::below(map.read_zipper(), b"bat-", false);
/// z.descend_to(b"b");
/// assert_eq!(z.child_count(), 1); // "be.." sorts above the bound
/// z.reset();
/// assert_eq!(collect(z), ["ant", "bat"]);
/// ```
pub struct BoundedZipper<'bound, Z> {
    /// Always at the same path as this zipper's focus
    source: Z,
    bound: Cow<'bound, [u8]>,
    /// `true` to keep what sorts after the bound, `false` to keep what sorts before it
    above: bool,
    inclusive: bool,
    /// The length of the longest prefix of `bound` that exists in this zipper.  Past that depth the
    /// bounding path leads to nothing that is kept
    live: usize,
    pos: Pos,
}

/// Cloning gives an independent zipper at the same focus
impl<'bound, Z: Clone + ZipperPath> Clone for BoundedZipper<'bound, Z> {
    fn clone(&self) -> Self {
        //Not every zipper's clone is at the focus of the original: a `ReadZipperOwned`'s is back at
        // its root.  `pos` is only right for a source zipper at this zipper's focus
        let mut source = self.source.clone();
        source.move_to_path(self.source.path());
        Self {
            source,
            bound: self.bound.clone(),
            above: self.above,
            inclusive: self.inclusive,
            live: self.live,
            pos: self.pos,
        }
    }
}

impl<'bound, Z: ZipperMoving> BoundedZipper<'bound, Z> {
    /// Creates a new `BoundedZipper` over the part of the `source` zipper that sorts after `bound`.
    /// The `bound` path itself is kept if `inclusive` is `true`
    ///
    /// The `source` zipper is reset, and `bound` is relative to its root.
    pub fn above<P: Into<Cow<'bound, [u8]>>>(source: Z, bound: P, inclusive: bool) -> Self {
        Self::new(source, bound.into(), true, inclusive)
    }

    /// Creates a new `BoundedZipper` over the part of the `source` zipper that sorts before `bound`.
    /// The `bound` path itself is kept if `inclusive` is `true`
    ///
    /// The `source` zipper is reset, and `bound` is relative to its root.
    pub fn below<P: Into<Cow<'bound, [u8]>>>(source: Z, bound: P, inclusive: bool) -> Self {
        Self::new(source, bound.into(), false, inclusive)
    }

    fn new(mut source: Z, bound: Cow<'bound, [u8]>, above: bool, inclusive: bool) -> Self {
        source.reset();
        let live = Self::find_live(&mut source, &bound, above, inclusive);
        Self { source, bound, above, inclusive, live, pos: Pos::ROOT }
    }

    /// Finds how much of `bound` leads to something that is kept: a value or the end of a path, on
    /// the bounding path or off to the side that is kept
    fn find_live(source: &mut Z, bound: &[u8], above: bool, inclusive: bool) -> usize {
        let mut depth = source.descend_to_existing(bound);
        loop {
            let ends_here = source.is_val() || (source.child_count() == 0 && source.path_exists());
            let leads_somewhere = match bound.get(depth) {
                //A prefix of the bound sorts before it
                Some(&byte) => {
                    let kept_side = if above { bytes_after(byte) } else { bytes_before(byte) };
                    (!above && ends_here) || !(source.child_mask() & kept_side).is_empty_mask()
                },
                //Everything below the bound sorts after it
                None => (inclusive && ends_here) || (above && source.child_count() > 0),
            };
            if leads_somewhere || depth == 0 {
                break
            }
            source.ascend_byte();
            depth -= 1;
        }
        source.reset();
        depth
    }
}

impl<'bound, Z> BoundedZipper<'bound, Z> {
    /// Returns the bounding path, relative to the zipper's root
    pub fn bound_path(&self) -> &[u8] {
        &self.bound
    }

    /// Returns `true` if the zipper keeps the part of the source that sorts after the
    /// [`bound_path`](Self::bound_path), or `false` if it keeps the part that sorts before it
    pub fn is_above(&self) -> bool {
        self.above
    }

    /// Returns `true` if the [`bound_path`](Self::bound_path) itself is kept
    pub fn is_inclusive(&self) -> bool {
        self.inclusive
    }

    /// Whether a value `depth` bytes along the bound is kept
    #[inline]
    fn keeps_val_on_bound(&self, depth: usize) -> bool {
        if self.above {
            self.inclusive && depth == self.bound.len()
        } else {
            self.inclusive || depth < self.bound.len()
        }
    }

    /// Whether a value at `pos` is kept
    #[inline]
    fn keeps_val(&self, pos: Pos) -> bool {
        match pos.region {
            Region::Inside => true,
            Region::Outside => false,
            Region::OnBound => self.keeps_val_on_bound(pos.shared),
        }
    }

    /// Whether a value at `path`, relative to the focus, is kept
    #[inline]
    fn keeps_val_at(&self, path: &[u8]) -> bool {
        let mut pos = self.pos;
        pos.descend(&self.bound, self.above, path);
        self.keeps_val(pos)
    }

    /// The child mask `depth` bytes along the bound, where the source has `source_mask`
    #[inline]
    fn mask_on_bound(&self, depth: usize, source_mask: ByteMask) -> ByteMask {
        match self.bound.get(depth) {
            Some(&byte) => {
                let kept_side = if self.above { bytes_after(byte) } else { bytes_before(byte) };
                let mut mask = source_mask & kept_side;
                if depth < self.live && source_mask.test_bit(byte) {
                    mask.set_bit(byte);
                }
                mask
            },
            //At the bound itself, everything below sorts after it
            None => if self.above { source_mask } else { ByteMask::EMPTY },
        }
    }
}

/// The bytes that sort after `byte`
#[inline]
fn bytes_after(byte: u8) -> ByteMask {
    ByteMask::from_range((Bound::Excluded(byte), Bound::Unbounded))
}

/// The bytes that sort before `byte`
#[inline]
fn bytes_before(byte: u8) -> ByteMask {
    ByteMask::from_range(..byte)
}

impl<'bound, Z: Zipper> Zipper for BoundedZipper<'bound, Z> {
    fn path_exists(&self) -> bool {
        match self.pos.region {
            Region::Inside => self.source.path_exists(),
            Region::Outside => false,
            Region::OnBound => self.pos.shared <= self.live && self.source.path_exists(),
        }
    }
    fn is_val(&self) -> bool {
        self.keeps_val(self.pos) && self.source.is_val()
    }
    fn child_count(&self) -> usize {
        match self.pos.region {
            Region::Inside => self.source.child_count(),
            Region::Outside => 0,
            Region::OnBound => self.child_mask().count_bits(),
        }
    }
    fn child_mask(&self) -> ByteMask {
        match self.pos.region {
            Region::Inside => self.source.child_mask(),
            Region::Outside => ByteMask::EMPTY,
            Region::OnBound => self.mask_on_bound(self.pos.shared, self.source.child_mask()),
        }
    }
}

impl<'bound, Z: ZipperMoving + Clone> BoundedZipper<'bound, Z> {
    /// Brings `pos` up to date after the source ascended
    #[inline]
    fn note_ascent(&mut self) {
        self.pos.ascend(self.source.depth());
    }

    /// Internal implementation of [`ZipperMoving::ascend_until`] (`VAL`) and
    /// [`ZipperMoving::ascend_until_branch`]
    fn ascend_until_internal<const VAL: bool>(&mut self) -> usize {
        //Everywhere this zipper would stop, the source would too: a kept value is a value of the
        // source, and a kept branch has no more children than the source's.  So visit the source's
        // stops, and pass the ones that are not ours.  Those are all on the bounding path, or
        // outside of what is kept.
        let mut ascended = 0;
        loop {
            let steps = if VAL { self.source.ascend_until() } else { self.source.ascend_until_branch() };
            if steps == 0 {
                return ascended
            }
            ascended += steps;
            self.note_ascent();
            let stop = match self.pos.region {
                Region::Inside => true,
                Region::Outside => false,
                Region::OnBound => self.source.at_root() || self.child_count() > 1 || (VAL && self.is_val()),
            };
            if stop {
                return ascended
            }
        }
    }

    /// Internal implementation of [`ZipperMoving::to_next_sibling_byte`] (`NEXT`) and
    /// [`ZipperMoving::to_prev_sibling_byte`]
    fn to_sibling_byte<const NEXT: bool>(&mut self) -> Option<u8> {
        let depth = self.source.depth();
        if depth == 0 {
            return None
        }
        let parent_depth = depth - 1;
        if self.pos.shared < parent_depth {
            //The parent is off the bounding path, so the siblings are all where the focus is
            return match self.pos.region {
                Region::Inside => if NEXT { self.source.to_next_sibling_byte() } else { self.source.to_prev_sibling_byte() },
                _ => None,
            }
        }
        if self.pos.region == Region::Inside && NEXT == self.above {
            //The siblings on the far side of the focus from the bounding path are kept, like the focus
            let byte = if NEXT { self.source.to_next_sibling_byte() } else { self.source.to_prev_sibling_byte() }?;
            self.pos.off_byte = byte;
            return Some(byte)
        }
        //The parent is on the bounding path, and decides which siblings are kept
        let cur_byte = if self.pos.shared == depth { self.bound[parent_depth] } else { self.pos.off_byte };
        self.ascend_byte();
        let mask = self.child_mask();
        let sibling = if NEXT { mask.next_bit(cur_byte) } else { mask.prev_bit(cur_byte) };
        self.descend_to_byte(sibling.unwrap_or(cur_byte));
        sibling
    }

    /// Counts the kept values at and below a focus on the bounding path
    fn val_count_on_bound(&self) -> usize {
        //A clone of the source zipper may not be at the focus (see `clone`), but on the bounding path
        // the way there is known
        let mut source = self.source.clone();
        source.reset();
        source.descend_to(&self.bound[..self.pos.shared]);
        let mut depth = self.pos.shared;
        let mut count = 0;
        while depth <= self.live {
            if self.keeps_val_on_bound(depth) && source.is_val() {
                count += 1;
            }
            let mask = self.mask_on_bound(depth, source.child_mask());
            let bound_byte = self.bound.get(depth).copied();
            for byte in mask.iter() {
                if Some(byte) != bound_byte {
                    source.descend_to_byte(byte);
                    count += source.val_count();
                    source.ascend_byte();
                }
            }
            match bound_byte {
                Some(byte) if mask.test_bit(byte) => source.descend_to_byte(byte),
                _ => break,
            }
            depth += 1;
        }
        count
    }
}

impl<'bound, Z: ZipperMoving + Clone> ZipperMoving for BoundedZipper<'bound, Z> {
    #[inline]
    fn depth(&self) -> usize {
        self.source.depth()
    }
    #[inline]
    fn at_root(&self) -> bool {
        self.source.at_root()
    }
    #[inline]
    fn focus_byte(&self) -> Option<u8> {
        self.source.focus_byte()
    }
    fn reset(&mut self) {
        self.source.reset();
        self.pos = Pos::ROOT;
    }
    fn val_count(&self) -> usize {
        match self.pos.region {
            Region::Inside => self.source.val_count(),
            Region::Outside => 0,
            Region::OnBound => self.val_count_on_bound(),
        }
    }
    fn descend_to<K: AsRef<[u8]>>(&mut self, k: K) {
        let k = k.as_ref();
        self.source.descend_to(k);
        self.pos.descend(&self.bound, self.above, k);
    }
    fn descend_to_existing<K: AsRef<[u8]>>(&mut self, k: K) -> usize {
        let k = k.as_ref();
        match self.pos.region {
            Region::Inside => return self.source.descend_to_existing(k),
            Region::Outside => return 0,
            Region::OnBound => {},
        }
        if self.pos.shared > self.live {
            return 0
        }
        //Follow the bounding path for as long as `k` does, and as far as it leads somewhere
        let rest = &self.bound[self.pos.shared..];
        let along = find_prefix_overlap(rest, k).min(self.live - self.pos.shared);
        let mut descended = self.source.descend_to_existing(&k[..along]);
        self.pos.shared += descended;
        if descended < along || along == k.len() {
            return descended
        }
        //The next byte leaves the bounding path, or the part of it that leads somewhere
        if self.child_mask().test_bit(k[along]) {
            let below = self.source.descend_to_existing(&k[along..]);
            self.pos.descend(&self.bound, self.above, &k[along..along + below]);
            descended += below;
        }
        descended
    }
    fn descend_to_val<K: AsRef<[u8]>>(&mut self, k: K) -> usize {
        let k = k.as_ref();
        let mut descended = 0;
        while descended < k.len() {
            if self.pos.region == Region::Inside {
                return descended + self.source.descend_to_val(&k[descended..])
            }
            if !self.descend_to_existing_byte(k[descended]) {
                break
            }
            descended += 1;
            if self.is_val() {
                break
            }
        }
        descended
    }
    #[inline]
    fn descend_to_byte(&mut self, k: u8) {
        self.source.descend_to_byte(k);
        self.pos.descend(&self.bound, self.above, &[k]);
    }
    fn descend_to_existing_byte(&mut self, k: u8) -> bool {
        match self.pos.region {
            Region::Inside => self.source.descend_to_existing_byte(k),
            Region::Outside => false,
            Region::OnBound => {
                let exists = self.child_mask().test_bit(k);
                if exists {
                    self.descend_to_byte(k);
                }
                exists
            },
        }
    }
    fn descend_indexed_byte(&mut self, idx: usize) -> Option<u8> {
        match self.pos.region {
            Region::Inside => self.source.descend_indexed_byte(idx),
            Region::Outside => None,
            Region::OnBound => {
                let byte = self.child_mask().indexed_bit::<true>(idx)?;
                self.descend_to_byte(byte);
                Some(byte)
            },
        }
    }
    fn descend_first_byte(&mut self) -> Option<u8> {
        match self.pos.region {
            Region::Inside => self.source.descend_first_byte(),
            _ => self.descend_indexed_byte(0),
        }
    }
    fn descend_last_byte(&mut self) -> Option<u8> {
        match self.pos.region {
            Region::Inside => self.source.descend_last_byte(),
            Region::Outside => None,
            Region::OnBound => {
                let byte = self.child_mask().indexed_bit::<false>(0)?;
                self.descend_to_byte(byte);
                Some(byte)
            },
        }
    }
    fn descend_until_observed<Obs: PathObserver>(&mut self, obs: &mut Obs) -> bool {
        let mut descended = false;
        loop {
            match self.pos.region {
                Region::Inside => {
                    //A value the focus arrived at is where the descent ends, but the source would
                    // continue below it
                    if descended && self.source.is_val() {
                        return true
                    }
                    return self.source.descend_until_observed(obs) || descended
                },
                Region::Outside => return descended,
                Region::OnBound => {
                    if descended && self.is_val() {
                        return true
                    }
                    let mask = self.child_mask();
                    if mask.count_bits() != 1 {
                        return descended
                    }
                    let byte = mask.indexed_bit::<true>(0).unwrap();
                    self.descend_to_byte(byte);
                    obs.descend_to_byte(byte);
                    descended = true;
                },
            }
        }
    }
    fn ascend(&mut self, steps: usize) -> usize {
        let ascended = self.source.ascend(steps);
        self.note_ascent();
        ascended
    }
    #[inline]
    fn ascend_byte(&mut self) -> bool {
        let ascended = self.source.ascend_byte();
        self.note_ascent();
        ascended
    }
    fn ascend_until(&mut self) -> usize {
        self.ascend_until_internal::<true>()
    }
    fn ascend_until_branch(&mut self) -> usize {
        self.ascend_until_internal::<false>()
    }
    fn to_next_sibling_byte(&mut self) -> Option<u8> {
        self.to_sibling_byte::<true>()
    }
    fn to_prev_sibling_byte(&mut self) -> Option<u8> {
        self.to_sibling_byte::<false>()
    }
}

impl<'bound, Z: ZipperPath + Clone> ZipperPath for BoundedZipper<'bound, Z> {
    #[inline]
    fn path(&self) -> &[u8] {
        self.source.path()
    }
}

impl<'bound, Z: ZipperAbsolutePath + Clone> ZipperAbsolutePath for BoundedZipper<'bound, Z> {
    fn origin_path(&self) -> &[u8] {
        self.source.origin_path()
    }
    fn root_prefix_path(&self) -> &[u8] {
        self.source.root_prefix_path()
    }
}

impl<'bound, Z: ZipperPathBuffer + Clone> ZipperPathBuffer for BoundedZipper<'bound, Z> {
    unsafe fn origin_path_assert_len(&self, len: usize) -> &[u8] {
        unsafe{ self.source.origin_path_assert_len(len) }
    }
    fn prepare_buffers(&mut self) {
        self.source.prepare_buffers()
    }
    fn reserve_buffers(&mut self, path_len: usize, stack_depth: usize) {
        self.source.reserve_buffers(path_len, stack_depth)
    }
}

impl<'bound, Z: ZipperConcrete> ZipperConcrete for BoundedZipper<'bound, Z> {
    fn shared_node_id(&self) -> Option<u64> {
        //On the bounding path the trie below the focus is not the one the source's node holds
        match self.pos.region {
            Region::Inside => self.source.shared_node_id(),
            _ => None,
        }
    }
    fn is_shared(&self) -> bool {
        match self.pos.region {
            Region::Inside => self.source.is_shared(),
            _ => false,
        }
    }
}

impl<'bound, V, Z: ZipperValues<V>> ZipperValues<V> for BoundedZipper<'bound, Z> {
    fn val(&self) -> Option<&V> {
        if self.keeps_val(self.pos) { self.source.val() } else { None }
    }
}

impl<'bound, V, Z: ZipperValuesAt<V>> ZipperValuesAt<V> for BoundedZipper<'bound, Z> {
    fn val_at<K: AsRef<[u8]>>(&self, path: K) -> Option<&V> {
        let path = path.as_ref();
        if self.keeps_val_at(path) { self.source.val_at(path) } else { None }
    }
}

impl<'bound, 'a, V, Z: ZipperReadOnlyValues<'a, V>> ZipperReadOnlyValues<'a, V> for BoundedZipper<'bound, Z> {
    fn get_val(&self) -> Option<&'a V> {
        if self.keeps_val(self.pos) { self.source.get_val() } else { None }
    }
    fn get_val_at<K: AsRef<[u8]>>(&self, path: K) -> Option<&'a V> {
        let path = path.as_ref();
        if self.keeps_val_at(path) { self.source.get_val_at(path) } else { None }
    }
}

impl<'bound, 'a, V, Z: ZipperReadOnlyConditionalValues<'a, V>> ZipperReadOnlyConditionalValues<'a, V> for BoundedZipper<'bound, Z> {
    type WitnessT = Z::WitnessT;
    fn witness<'w>(&self) -> Self::WitnessT {
        self.source.witness()
    }
    fn get_val_with_witness<'w>(&self, witness: &'w Self::WitnessT) -> Option<&'w V> where 'a: 'w {
        if self.keeps_val(self.pos) { self.source.get_val_with_witness(witness) } else { None }
    }
}

impl<'bound, Z: ZipperIteration + Clone> BoundedZipper<'bound, Z> {
    /// Internal implementation of [`ZipperIteration::to_next_val_observed`], for a focus that is
    /// off the bounding path and kept
    fn to_next_val_inside<Obs: PathObserver>(&mut self, obs: &mut Obs) -> bool {
        //The source visits values in sort order, so its next value is this zipper's next value
        // as well, unless it lies past the bound
        let mut tracker = Tracker {
            bound: &self.bound,
            above: self.above,
            depth: self.source.depth(),
            pos: &mut self.pos,
        };
        if !self.source.to_next_val_observed(&mut (&mut tracker, &mut *obs)) {
            debug_assert!(self.source.at_root());
            self.pos = Pos::ROOT;
            return false
        }
        if self.keeps_val(self.pos) {
            return true
        }
        //Everything from here on sorts after the bound
        debug_assert!(!self.above);
        let depth = self.source.depth();
        self.reset();
        obs.ascend(depth);
        false
    }
}

impl<'bound, Z: ZipperIteration + Clone> BoundedZipper<'bound, Z> {
    /// Internal implementation of [`ZipperIteration::descend_first_k_path_observed`] and
    /// [`ZipperIteration::to_next_k_path_observed`].  Finds the next path at `base_depth + k`, in
    /// the trie below `base_depth`.  With `advance`, the focus and what is below it are left
    /// behind first
    fn k_path_internal<Obs: PathObserver>(&mut self, k: usize, base_depth: usize, mut advance: bool, obs: &mut Obs) -> bool {
        let target_depth = base_depth + k;
        loop {
            if !advance {
                //Descend to the target depth, along the first path that reaches it
                let depth = self.depth();
                if depth == target_depth {
                    return true
                }
                if self.pos.region == Region::Inside {
                    //Nothing below the focus is on the bounding path, so the source finds the rest
                    if self.source.descend_first_k_path_observed(target_depth - depth, obs) {
                        return true
                    }
                } else if let Some(byte) = self.descend_first_byte() {
                    obs.descend_to_byte(byte);
                    continue
                }
            }
            advance = false;
            //Nothing more is below the focus.  Move on to the next branch
            loop {
                if self.depth() == base_depth {
                    return false
                }
                if let Some(byte) = self.to_next_sibling_byte() {
                    obs.ascend(1);
                    obs.descend_to_byte(byte);
                    break
                }
                self.ascend_byte();
                obs.ascend(1);
            }
        }
    }
}

impl<'bound, Z: ZipperIteration + Clone> ZipperIteration for BoundedZipper<'bound, Z> {
    fn to_next_val_observed<Obs: PathObserver>(&mut self, obs: &mut Obs) -> bool {
        loop {
            if self.pos.region == Region::Inside {
                return self.to_next_val_inside(obs)
            }
            if let Some(byte) = self.descend_first_byte() {
                obs.descend_to_byte(byte);
                if self.is_val() {
                    return true
                }
            } else {
                loop {
                    if let Some(byte) = self.to_next_sibling_byte() {
                        obs.ascend(1);
                        obs.descend_to_byte(byte);
                        if self.is_val() {
                            return true
                        }
                        break
                    }
                    if self.ascend_byte() {
                        obs.ascend(1);
                    }
                    if self.at_root() {
                        return false
                    }
                }
            }
        }
    }

    fn descend_last_path_observed<Obs: PathObserver>(&mut self, obs: &mut Obs) -> bool {
        let mut descended = false;
        loop {
            if self.pos.region == Region::Inside {
                return self.source.descend_last_path_observed(obs) || descended
            }
            match self.descend_last_byte() {
                Some(byte) => {
                    obs.descend_to_byte(byte);
                    descended = true;
                },
                None => return descended,
            }
        }
    }

    fn descend_first_k_path_observed<Obs: PathObserver>(&mut self, k: usize, obs: &mut Obs) -> bool {
        if k == 0 {
            return false
        }
        let depth = self.depth();
        self.k_path_internal(k, depth, false, obs)
    }

    fn to_next_k_path_observed<Obs: PathObserver>(&mut self, k: usize, obs: &mut Obs) -> bool {
        //No other path has the focus as its root
        if k == 0 {
            return false
        }
        let depth = self.depth();
        if depth < k {
            self.reset();
            obs.ascend(depth);
            return false
        }
        let base_depth = depth - k;
        if self.pos.region == Region::Inside {
            //From `inside_depth` down the focus is off the bounding path, and so is everything
            // below that point, which the source can traverse on its own
            let inside_depth = base_depth.max(self.pos.shared + 1);
            if depth > inside_depth {
                if self.source.to_next_k_path_observed(depth - inside_depth, obs) {
                    return true
                }
                if inside_depth == base_depth {
                    return false
                }
            }
        }
        self.k_path_internal(k, base_depth, true, obs)
    }
}

//The default impls are built on `to_next_val`, which is implemented natively above
impl<'bound, 'a, V, Z> ZipperReadOnlyIteration<'a, V> for BoundedZipper<'bound, Z>
    where Z: ZipperReadOnlyIteration<'a, V> + Clone { }

impl<'bound, 'a, V, Z> ZipperReadOnlyConditionalIteration<'a, V> for BoundedZipper<'bound, Z>
    where Z: ZipperReadOnlyConditionalIteration<'a, V> + Clone { }

crate::impl_name_only_debug!(
    impl<'bound, Z> core::fmt::Debug for BoundedZipper<'bound, Z>
);

#[cfg(test)]
mod tests {
    use core::cmp::Ordering;
    use super::*;
    use crate::PathMap;

    type Bounded<'a, V> = BoundedZipper<'static, ReadZipperUntracked<'a, 'static, V>>;

    /// What a `BoundedZipper` is specified to keep
    fn kept(path: &[u8], bound: &[u8], above: bool, inclusive: bool) -> bool {
        match path.cmp(bound) {
            Ordering::Equal => inclusive,
            Ordering::Greater => above,
            Ordering::Less => !above,
        }
    }

    fn bounded<'a, V: Clone + Send + Sync + Unpin>(map: &'a PathMap<V>, bound: &[u8], above: bool, inclusive: bool) -> Bounded<'a, V> {
        if above {
            BoundedZipper::above(map.read_zipper(), bound.to_vec(), inclusive)
        } else {
            BoundedZipper::below(map.read_zipper(), bound.to_vec(), inclusive)
        }
    }

    fn map_of(keys: &[&[u8]]) -> PathMap<u32> {
        keys.iter().enumerate().map(|(i, k)| (k, i as u32)).collect()
    }

    fn val_paths<Z: ZipperIteration + ZipperPath>(mut z: Z) -> Vec<Vec<u8>> {
        let mut paths = Vec::new();
        if z.is_val() {
            paths.push(z.path().to_vec());
        }
        while z.to_next_val() {
            paths.push(z.path().to_vec());
        }
        assert!(z.at_root());
        paths
    }

    #[test]
    fn keeps_one_side_of_the_bound() {
        let keys: &[&[u8]] = &[b"", b"a", b"ab", b"abc", b"abd", b"b", b"ba"];
        let map = map_of(keys);
        let strs = |z: Bounded<u32>| -> Vec<String> {
            val_paths(z).into_iter().map(|p| String::from_utf8(p).unwrap()).collect()
        };
        assert_eq!(strs(bounded(&map, b"ab", true, true)), ["ab", "abc", "abd", "b", "ba"]);
        assert_eq!(strs(bounded(&map, b"ab", true, false)), ["abc", "abd", "b", "ba"]);
        assert_eq!(strs(bounded(&map, b"ab", false, true)), ["", "a", "ab"]);
        assert_eq!(strs(bounded(&map, b"ab", false, false)), ["", "a"]);

        //A bound that is not a path in the trie
        assert_eq!(strs(bounded(&map, b"abcc", true, true)), ["abd", "b", "ba"]);
        assert_eq!(strs(bounded(&map, b"abcc", false, true)), ["", "a", "ab", "abc"]);

        //The empty path sorts before every other path
        assert_eq!(strs(bounded(&map, b"", true, true)).len(), keys.len());
        assert_eq!(strs(bounded(&map, b"", true, false)).len(), keys.len() - 1);
        assert_eq!(strs(bounded(&map, b"", false, true)), [""]);
        assert!(strs(bounded(&map, b"", false, false)).is_empty());
    }

    /// The prefixes of the bound sort before it.  Above the bound they only exist where they lead
    /// to something that is kept
    #[test]
    fn paths_to_dropped_values_are_pruned() {
        let map = map_of(&[b"abc", b"abd", b"ax", b"b"]);

        let mut z = bounded(&map, b"abd", true, false);
        assert_eq!(z.child_mask(), ByteMask::from_iter([b'a', b'b']));
        z.descend_to(b"a");
        assert!(z.path_exists());
        assert_eq!(z.child_mask(), ByteMask::from(b'x'));
        z.descend_to(b"b");
        assert!(!z.path_exists());
        assert_eq!(z.child_count(), 0);
        z.descend_to(b"d");
        assert!(!z.path_exists());
        assert!(!z.is_val());

        let mut z = bounded(&map, b"abd", true, true);
        z.descend_to(b"ab");
        assert!(z.path_exists());
        assert!(!z.is_val());
        assert_eq!(z.child_mask(), ByteMask::from(b'd'));
        assert_eq!(z.val_count(), 1);
        z.descend_to(b"d");
        assert_eq!(z.val(), Some(&1));

        //Below the bound its prefixes are kept, but only the ones that hold or lead to something
        let mut z = bounded(&map, b"abc", false, false);
        assert_eq!(z.child_count(), 0);
        z.descend_to(b"a");
        assert!(!z.path_exists());
        let mut z = bounded(&map, b"abd", false, false);
        assert_eq!(z.descend_until(), true);
        assert_eq!(z.path(), b"abc");
        assert_eq!(z.to_next_sibling_byte(), None);
        assert_eq!(z.ascend_until(), 3);

        //Nothing is kept, and only the root is left
        let mut z = bounded(&map, b"c", true, true);
        assert!(z.path_exists());
        assert_eq!(z.child_count(), 0);
        assert_eq!(z.val_count(), 0);
        assert!(!z.to_next_val());
        assert!(!z.descend_until());
    }

    #[test]
    fn val_at_respects_the_bound() {
        let map = map_of(&[b"a", b"ab", b"abc", b"b"]);
        let z = bounded(&map, b"ab", false, true);
        assert_eq!(z.val_at(b"a"), Some(&0));
        assert_eq!(z.val_at(b"ab"), Some(&1));
        assert_eq!(z.val_at(b"abc"), None);
        assert_eq!(z.val_at(b"b"), None);
        assert_eq!(z.get_val_at(b"ab"), Some(&1));

        let mut z = bounded(&map, b"ab", true, false);
        assert_eq!(z.val_at(b"ab"), None);
        assert_eq!(z.val_at(b"abc"), Some(&2));
        z.descend_to(b"a");
        assert_eq!(z.val(), None);
        assert_eq!(z.get_val(), None);
        assert_eq!(z.val_at(b"b"), None);
        assert_eq!(z.val_at(b"bc"), Some(&2));
    }

    /// The source stops at values and branches the `BoundedZipper` doesn't have
    #[test]
    fn ascend_until_passes_dropped_stops() {
        let map = map_of(&[b"a", b"ab", b"abcd", b"abcx", b"abd"]);
        let mut z = bounded(&map, b"abcx", true, true);
        z.descend_to(b"abcx");
        assert_eq!(z.ascend_until(), 2);
        assert_eq!(z.path(), b"ab");
        assert!(!z.is_val());
        assert_eq!(z.child_count(), 2);
        assert_eq!(z.ascend_until(), 2);
        assert!(z.at_root());

        let mut z = bounded(&map, b"abcx", false, false);
        z.descend_to(b"abcd");
        assert_eq!(z.ascend_until_branch(), 4);
        assert!(z.at_root());
        z.descend_to(b"abcd");
        assert_eq!(z.ascend_until(), 2);
        assert_eq!(z.path(), b"ab");
    }

    #[test]
    fn bounded_zipper_can_be_bounded_again() {
        let map = map_of(&[b"a", b"b", b"ba", b"c", b"ca", b"d"]);
        let z = BoundedZipper::above(map.read_zipper(), b"b", false);
        let z = BoundedZipper::below(z, b"ca", false);
        assert_eq!(val_paths(z), [&b"ba"[..], b"c"]);
    }

    /// A factor of a product that depends on the path before it: every pair of paths where the
    /// second sorts before the first
    #[test]
    fn bounded_zipper_as_dependent_factor() {
        let map: PathMap<()> = [b"aa", b"ab", b"ba", b"bb"].into_iter().map(|k| (k, ())).collect();
        let mut dpz = DependentProductZipperG::new_enroll(map.clone().into_read_zipper(&[]), map, |map: PathMap<()>, path: &[u8], factor| {
            let below = (factor == 0).then(|| BoundedZipper::below(map.clone().into_read_zipper(&[]), path.to_vec(), false));
            (map, below)
        });
        let mut pairs = Vec::new();
        while dpz.to_next_val() {
            if dpz.path().len() == 4 {
                pairs.push(String::from_utf8(dpz.path().to_vec()).unwrap());
            }
        }
        assert_eq!(pairs, ["abaa", "baaa", "baab", "bbaa", "bbab", "bbba"]);
    }

    /// A clone of a [ReadZipperOwned] is back at its root.  A `BoundedZipper` over one keeps its
    /// focus when it is cloned, and counts values from its focus
    #[test]
    fn clone_and_val_count_over_a_zipper_whose_clone_resets() {
        let map: PathMap<u32> = [(&b"a"[..], 1), (b"b", 2)].into_iter().collect();
        let mut z = BoundedZipper::above(map.into_read_zipper(b""), b"a", false);
        z.descend_to(b"b");
        let copy = z.clone();
        assert_eq!(copy.path(), b"b");
        assert_eq!(copy.val(), Some(&2));
        assert_eq!(copy.val_at(b"a"), None);

        let map: PathMap<u32> = [(&b"a"[..], 1), (b"b", 2), (b"ba", 3), (b"bb", 4), (b"c", 5)].into_iter().collect();
        let mut z = BoundedZipper::above(map.clone().into_read_zipper(b""), b"ba", true);
        z.descend_to(b"b");
        assert_eq!(z.val(), None);
        assert_eq!(z.val_count(), 2);
        let mut copy = z.clone();
        assert_eq!(copy.val_at(b"a"), Some(&3));
        assert_eq!(copy.to_next_sibling_byte(), Some(b'c'));
        assert_eq!(z.path(), b"b");

        let mut z = BoundedZipper::below(map.into_read_zipper(b""), b"bb", false);
        z.descend_to(b"b");
        assert_eq!(z.val_count(), 2);
        z.descend_to(b"a");
        assert_eq!(z.clone().val(), Some(&3));
    }

    /// The comparison of [bounded_zipper_matches_materialized], for a `BoundedZipper` over a zipper
    /// that owns its trie, and for clones of it
    #[test]
    fn bounded_owned_zipper_and_its_clones_match_materialized() {
        let maps = if cfg!(miri) { 1 } else { 12 };
        let mut rng = Rng(0x1234_5678_9ABC_DEF1);
        for map_idx in 0..maps {
            let entries: Vec<(Vec<u8>, bool)> = (0..2 + map_idx % 9).map(|_| rng.path(4))
                .collect::<std::collections::BTreeSet<_>>().into_iter()
                .map(|path| (path, rng.below(4) != 0)).collect();
            let bound = if map_idx % 2 == 0 { entries[rng.below(entries.len())].0.clone() } else { rng.path(5) };
            let lookups: Vec<Vec<u8>> = (0..4).map(|_| rng.path(3)).collect();
            let positions: Vec<_> = positions_for(&entries, &bound).into_iter().step_by(if cfg!(miri) { 16 } else { 1 }).collect();
            for (above, inclusive) in [(true, true), (true, false), (false, true), (false, false)] {
                let source = map_of_entries(&entries, |_| true);
                let expected = map_of_entries(&entries, |path| kept(path, &bound, above, inclusive));
                let mut expected_z = expected.read_zipper();
                let owned = source.into_read_zipper(b"");
                let mut z = if above { BoundedZipper::above(owned, &bound[..], inclusive) } else { BoundedZipper::below(owned, &bound[..], inclusive) };
                for position in &positions {
                    z.reset();
                    z.descend_to(position);
                    expected_z.reset();
                    expected_z.descend_to(position);
                    let what = format!("at {position:?}\nentries={entries:?} bound={bound:?} above={above} inclusive={inclusive}");
                    assert_eq!(state(&z, &lookups), state(&expected_z, &lookups), "{what}");
                    let mut copy = z.clone();
                    assert_eq!(state(&copy, &lookups), state(&expected_z, &lookups), "clone {what}");
                    //The clone moves on its own
                    let mut expected_copy = expected_z.clone();
                    assert_eq!(copy.to_next_val(), expected_copy.to_next_val(), "clone to_next_val {what}");
                    assert_eq!(state(&copy, &lookups), state(&expected_copy, &lookups), "clone after to_next_val {what}");
                    assert_eq!(z.path(), &position[..], "{what}");
                }
            }
        }
    }

    /// Small deterministic generator, to keep the comparison below reproducible
    struct Rng(u64);

    impl Rng {
        fn next(&mut self) -> u64 {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            self.0
        }
        fn below(&mut self, n: usize) -> usize {
            (self.next() >> 33) as usize % n
        }
        fn path(&mut self, max_len: usize) -> Vec<u8> {
            let len = self.below(max_len + 1);
            (0..len).map(|_| ALPHABET[self.below(ALPHABET.len())]).collect()
        }
    }

    /// Few bytes, to get paths that share prefixes.  Includes both ends of the byte range
    const ALPHABET: &[u8] = &[0, 1, 2, 255];

    #[derive(Clone, Debug)]
    enum Op {
        DescendTo(Vec<u8>),
        DescendToCheck(Vec<u8>),
        DescendToExisting(Vec<u8>),
        DescendToVal(Vec<u8>),
        DescendToByte(u8),
        DescendToExistingByte(u8),
        DescendIndexedByte(usize),
        DescendFirstByte,
        DescendLastByte,
        DescendUntil,
        DescendUntilMaxBytes(usize),
        Ascend(usize),
        AscendByte,
        AscendUntil,
        AscendUntilBranch,
        ToNextSiblingByte,
        ToPrevSiblingByte,
        ToNextStep,
        ToPrevStep,
        ToNextVal,
        ToPrevVal,
        DescendLastVal,
        DescendLastPath,
        DescendFirstKPath(usize),
        ToNextKPath(usize),
        MoveToPath(Vec<u8>),
        Reset,
    }

    /// Applies `op`, keeping `obs` on the path of the zipper.  Returns what the method returned
    fn apply<Z: ZipperIteration + ZipperPath>(z: &mut Z, op: &Op, obs: &mut Vec<u8>) -> String {
        let observed = match op {
            Op::DescendUntil => Some(z.descend_until_observed(obs)),
            Op::DescendUntilMaxBytes(n) => Some(z.descend_until_max_bytes_observed(*n, obs)),
            Op::ToNextStep => Some(z.to_next_step_observed(obs)),
            Op::ToPrevStep => Some(z.to_prev_step_observed(obs)),
            Op::ToNextVal => Some(z.to_next_val_observed(obs)),
            Op::ToPrevVal => Some(z.to_prev_val_observed(obs)),
            Op::DescendLastVal => Some(z.descend_last_val_observed(obs)),
            Op::DescendLastPath => Some(z.descend_last_path_observed(obs)),
            Op::DescendFirstKPath(k) => Some(z.descend_first_k_path_observed(*k, obs)),
            Op::ToNextKPath(k) => Some(z.to_next_k_path_observed(*k, obs)),
            _ => None,
        };
        if let Some(result) = observed {
            return format!("{result:?}")
        }
        let result = match op {
            Op::DescendTo(p) => { z.descend_to(p); String::new() },
            Op::DescendToCheck(p) => format!("{:?}", z.descend_to_check(p)),
            Op::DescendToExisting(p) => format!("{:?}", z.descend_to_existing(p)),
            Op::DescendToVal(p) => format!("{:?}", z.descend_to_val(p)),
            Op::DescendToByte(b) => { z.descend_to_byte(*b); String::new() },
            Op::DescendToExistingByte(b) => format!("{:?}", z.descend_to_existing_byte(*b)),
            Op::DescendIndexedByte(i) => format!("{:?}", z.descend_indexed_byte(*i)),
            Op::DescendFirstByte => format!("{:?}", z.descend_first_byte()),
            Op::DescendLastByte => format!("{:?}", z.descend_last_byte()),
            Op::Ascend(n) => format!("{:?}", z.ascend(*n)),
            Op::AscendByte => format!("{:?}", z.ascend_byte()),
            Op::AscendUntil => format!("{:?}", z.ascend_until()),
            Op::AscendUntilBranch => format!("{:?}", z.ascend_until_branch()),
            Op::ToNextSiblingByte => format!("{:?}", z.to_next_sibling_byte()),
            Op::ToPrevSiblingByte => format!("{:?}", z.to_prev_sibling_byte()),
            Op::MoveToPath(p) => format!("{:?}", z.move_to_path(p)),
            Op::Reset => { z.reset(); String::new() },
            _ => unreachable!(),
        };
        obs.clear();
        obs.extend_from_slice(z.path());
        result
    }

    /// Everything the read-only methods report about the focus
    fn state<Z>(z: &Z, lookups: &[Vec<u8>]) -> String
        where Z: ZipperIteration + ZipperPath + ZipperValues<u32> + ZipperValuesAt<u32>
    {
        let lookups: Vec<_> = lookups.iter().map(|p| z.val_at(p)).collect();
        format!("path={:?} depth={} at_root={} focus_byte={:?} exists={} is_val={} val={:?} mask={:?} children={} val_count={} val_at={:?}",
            z.path(), z.depth(), z.at_root(), if z.at_root() { None } else { z.focus_byte() },
            z.path_exists(), z.is_val(), z.val(), z.child_mask(), z.child_count(), z.val_count(), lookups)
    }

    fn ops_with(paths: &[Vec<u8>]) -> Vec<Op> {
        let mut ops = vec![
            Op::DescendFirstByte, Op::DescendLastByte, Op::DescendUntil, Op::AscendByte, Op::AscendUntil,
            Op::AscendUntilBranch, Op::ToNextSiblingByte, Op::ToPrevSiblingByte, Op::ToNextStep,
            Op::ToPrevStep, Op::ToNextVal, Op::ToPrevVal, Op::DescendLastVal, Op::DescendLastPath, Op::Reset,
        ];
        for n in 0..4 {
            ops.extend([Op::DescendIndexedByte(n), Op::DescendUntilMaxBytes(n), Op::Ascend(n), Op::DescendFirstKPath(n)]);
            //A read zipper's `to_next_k_path(0)` doesn't do what the default implementation does
            if n > 0 {
                ops.push(Op::ToNextKPath(n));
            }
        }
        for &byte in ALPHABET {
            ops.extend([Op::DescendToByte(byte), Op::DescendToExistingByte(byte)]);
        }
        for path in paths {
            ops.extend([Op::DescendTo(path.clone()), Op::DescendToCheck(path.clone()),
                Op::DescendToExisting(path.clone()), Op::DescendToVal(path.clone()), Op::MoveToPath(path.clone())]);
        }
        ops
    }

    /// Builds a map of the `entries` that `keep` accepts.  An entry is a path, and whether it has
    /// a value.  One without is a dangling path, if no other entry continues it
    fn map_of_entries(entries: &[(Vec<u8>, bool)], keep: impl Fn(&[u8]) -> bool) -> PathMap<u32> {
        let mut map = PathMap::new();
        for (i, (path, has_val)) in entries.iter().enumerate() {
            let is_leaf = !entries.iter().any(|(other, _)| other.len() > path.len() && other.starts_with(path));
            if !keep(path) {
                continue
            }
            if *has_val {
                map.insert(path, i as u32);
            } else if is_leaf {
                map.create_path(path);
            }
        }
        map
    }

    /// Checks a `BoundedZipper` over `entries` against a zipper over a map that holds only the
    /// entries the bound keeps: every operation from every position in `positions`, and then
    /// `walks` random sequences of operations
    fn check_against_materialized(entries: &[(Vec<u8>, bool)], bound: &[u8], above: bool, inclusive: bool, positions: &[Vec<u8>], walks: usize, rng: &mut Rng) {
        let source = map_of_entries(entries, |_| true);
        let expected = map_of_entries(entries, |path| kept(path, bound, above, inclusive));
        let mut actual_z = bounded(&source, bound, above, inclusive);
        let mut expected_z = expected.read_zipper();
        let context = |what: &str| format!("{what}\nentries={entries:?} bound={bound:?} above={above} inclusive={inclusive}");

        let expected_vals: Vec<Vec<u8>> = entries.iter()
            .filter(|(path, has_val)| *has_val && kept(path, bound, above, inclusive))
            .map(|(path, _)| path.clone()).collect();
        assert_eq!(val_paths(actual_z.clone()), expected_vals, "{}", context("iteration"));

        let lookups: Vec<Vec<u8>> = (0..4).map(|_| rng.path(3)).collect();
        let op_paths: Vec<Vec<u8>> = (0..3).map(|_| rng.path(4)).chain([bound.to_vec()]).collect();
        let ops = ops_with(&op_paths);

        for position in positions {
            for op in &ops {
                actual_z.reset();
                actual_z.descend_to(position);
                expected_z.reset();
                expected_z.descend_to(position);
                let what = context(&format!("{op:?} from {position:?}"));
                assert_eq!(state(&actual_z, &lookups), state(&expected_z, &lookups), "before {what}");
                let (mut actual_obs, mut expected_obs) = (position.clone(), position.clone());
                assert_eq!(apply(&mut actual_z, op, &mut actual_obs), apply(&mut expected_z, op, &mut expected_obs), "result of {what}");
                assert_eq!(state(&actual_z, &lookups), state(&expected_z, &lookups), "after {what}");
                assert_eq!(actual_obs, actual_z.path(), "observer after {what}");
            }
        }

        for _ in 0..walks {
            actual_z.reset();
            expected_z.reset();
            let mut obs = (Vec::new(), Vec::new());
            let mut trace = Vec::new();
            for _ in 0..24 {
                let op = &ops[rng.below(ops.len())];
                trace.push(op.clone());
                let what = context(&format!("walk {trace:?}"));
                assert_eq!(apply(&mut actual_z, op, &mut obs.0), apply(&mut expected_z, op, &mut obs.1), "result of {what}");
                assert_eq!(state(&actual_z, &lookups), state(&expected_z, &lookups), "after {what}");
                assert_eq!(obs.0, actual_z.path(), "observer after {what}");
            }
        }
    }

    /// Every prefix of the entries and of the bound, and those with a byte or two added
    fn positions_for(entries: &[(Vec<u8>, bool)], bound: &[u8]) -> Vec<Vec<u8>> {
        let mut positions = std::collections::BTreeSet::new();
        for path in entries.iter().map(|(path, _)| &path[..]).chain([bound]) {
            for len in 0..=path.len() {
                let prefix = &path[..len];
                positions.insert(prefix.to_vec());
                for &byte in ALPHABET {
                    positions.insert([prefix, &[byte]].concat());
                }
                positions.insert([prefix, &[1, 255]].concat());
            }
        }
        positions.into_iter().collect()
    }

    #[test]
    fn bounded_zipper_matches_materialized() {
        //Miri gets a single small map and the random walks only, to keep its run time down
        let (maps, bounds, walks, sweep) = if cfg!(miri) {
            (1, 1, 1, false)
        } else if cfg!(feature = "heavy_tests") {
            (64, 12, 64, true)
        } else {
            (10, 5, 16, true)
        };
        let mut rng = Rng(0x9E37_79B9_7F4A_7C15);
        for map_idx in 0..maps {
            //Sorted and distinct, as the comparison of the iteration order needs.  One entry in
            // four is a path without a value
            let entries: Vec<(Vec<u8>, bool)> = (0..2 + map_idx % 9).map(|_| rng.path(4))
                .collect::<std::collections::BTreeSet<_>>().into_iter()
                .map(|path| (path, rng.below(4) != 0)).collect();
            for bound_idx in 0..bounds {
                let bound = match bound_idx {
                    //An entry, a prefix of an entry, and paths that may or may not be in the trie
                    0 => entries[rng.below(entries.len())].0.clone(),
                    1 => { let entry = &entries[rng.below(entries.len())].0; entry[..rng.below(entry.len() + 1)].to_vec() },
                    _ => rng.path(5),
                };
                let positions = if sweep { positions_for(&entries, &bound) } else { Vec::new() };
                for (above, inclusive) in [(true, true), (true, false), (false, true), (false, false)] {
                    check_against_materialized(&entries, &bound, above, inclusive, &positions, walks, &mut rng);
                }
            }
        }
    }

    //A bound that keeps everything: the focus is off the bounding path everywhere but at the root
    crate::zipper::zipper_moving_tests::zipper_moving_tests!(bounded_zipper_everything,
        |keys: &[&[u8]]| keys.iter().map(|k| (k, ())).collect::<PathMap<()>>(),
        |btm: &mut PathMap<()>, path: &[u8]| -> _ {
            BoundedZipper::above(btm.read_zipper_at_path(path), &b""[..], true)
        }
    );

    crate::zipper::zipper_moving_tests::zipper_val_at_tests!(bounded_zipper_everything,
        |keys: &[&[u8]]| keys.iter().map(|k| (k, ())).collect::<PathMap<()>>(),
        |btm: &mut PathMap<()>, path: &[u8]| -> _ {
            BoundedZipper::above(btm.read_zipper_at_path(path), &b""[..], true)
        }
    );

    crate::zipper::zipper_iteration_tests::zipper_iteration_tests!(bounded_zipper_everything,
        |keys: &[&[u8]]| keys.iter().map(|k| (k, ())).collect::<PathMap<()>>(),
        |btm: &mut PathMap<()>, path: &[u8]| -> _ {
            BoundedZipper::above(btm.read_zipper_at_path(path), &b""[..], true)
        }
    );

    /// Adds paths to the map that sort after the ones the shared suites test with, to be dropped
    /// by a `BoundedZipper` that keeps what is below `[255]`
    fn below_junk<'a>(btm: &'a mut PathMap<()>, path: &[u8]) -> Bounded<'a, ()> {
        for junk in [&[255][..], &[255, 0], &[255, 255, 1]] {
            btm.insert([path, junk].concat(), ());
        }
        BoundedZipper::below(btm.read_zipper_at_path(path), vec![255], false)
    }

    crate::zipper::zipper_moving_tests::zipper_moving_tests!(bounded_zipper_below,
        |keys: &[&[u8]]| keys.iter().map(|k| (k, ())).collect::<PathMap<()>>(),
        |btm: &mut PathMap<()>, path: &[u8]| -> _ { below_junk(btm, path) }
    );

    crate::zipper::zipper_moving_tests::zipper_val_at_tests!(bounded_zipper_below,
        |keys: &[&[u8]]| keys.iter().map(|k| (k, ())).collect::<PathMap<()>>(),
        |btm: &mut PathMap<()>, path: &[u8]| -> _ { below_junk(btm, path) }
    );

    crate::zipper::zipper_iteration_tests::zipper_iteration_tests!(bounded_zipper_below,
        |keys: &[&[u8]]| keys.iter().map(|k| (k, ())).collect::<PathMap<()>>(),
        |btm: &mut PathMap<()>, path: &[u8]| -> _ { below_junk(btm, path) }
    );
}
