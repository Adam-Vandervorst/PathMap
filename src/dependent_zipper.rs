
use crate::alloc::{GlobalAlloc, global_alloc};
use crate::PathMap;

// note, this is almost identical in implementation to ProductZipperG
// It's very likely, for maintainability, we'll want to implement ProductZipperG as a simple policy over DependentProductZipperG
// However, all my attempts at this failed so far because of the enroll enter/exit closure types in the struct
use crate::utils::ByteMask;
use crate::zipper::*;
use crate::product_zipper::has_value;


/// A [Zipper] type that moves through a Cartesian product trie created by extending each path in a primary
/// trie with the computed virtual trie, doing it recursively for all returned tries
///
/// Compared to [ProductZipperG], this allows the factors zippers to be calculated on the fly, and depend on the prefix.
///
/// If the primary holds no value the product is empty.  The other factors aren't known ahead of time, so
/// one that holds no value can't remove the path it would have extended.  That path is left dangling: it
/// exists, but it has no value and nothing below it, and no more factors are entered there.
///
/// NOTE: `val_at` and `get_val_at` don't enter factors, so from above such a path they still return the
/// value of the factor the path came through.
///
/// GOAT: The shape of this API is still experimental.  Creating new owned zippers is not great for performance and
/// there is probably a design that allows mutable references to be returned from an object with an appropriate lifetime.
#[derive(Clone)]
pub struct DependentProductZipperG<'trie, PrimaryZ, SecondaryZ, V, C, F>
    where
        V: Clone + Send + Sync,
{
    factor_paths: Vec<usize>,
    primary: PrimaryZ,
    secondary: Vec<SecondaryZ>,
    enroll_payload: Option<C>,
    enroll: F,
    /// Set when the primary holds no value.  The primary then only carries the path, and no factor is entered
    empty: bool,
    /// The depth of the end of a path where `enroll` returned a factor without a value.  Up to date
    /// whenever the focus is at the end of a path, and matches no other focus
    dead_end: Option<usize>,
    _marker: core::marker::PhantomData<(&'trie V, F)>
}

impl<'trie, PrimaryZ, SecondaryZ, V, C, F : Clone + for <'a> FnOnce(C, &'a [u8], usize) -> (C, Option<SecondaryZ>)> DependentProductZipperG<'trie, PrimaryZ, SecondaryZ, V, C, F>
    where
        V: Clone + Send + Sync,
        PrimaryZ: ZipperMoving + ZipperPath,
        SecondaryZ: ZipperIteration,
{
    /// Creates a new `DependentProductZipperG` from the provided enroll function
    ///
    /// `enroll` is called with the path so far and the number of factors entered, each time the
    /// focus arrives at the end of a path in the factors entered so far.  That includes the root of
    /// a primary without children, at creation, and the root of a factor that is only a root
    /// value, right after `enroll` returned that factor.  `enroll` ends the product by returning `None`,
    /// which keeps the value at the focus, or by returning a factor that holds no value, which leaves the
    /// focus a dangling path.
    pub fn new_enroll(primary: PrimaryZ, enroll_payload: C, enroll: F) -> Self
        where
            PrimaryZ: ZipperValues<V> + ZipperIteration
    {
        let mut new_zipper = Self {
            factor_paths: Vec::new(),
            primary: primary,
            secondary: vec![],
            enroll_payload: Some(enroll_payload),
            enroll,
            empty: false,
            dead_end: None,
            _marker: core::marker::PhantomData,
        };
        new_zipper.empty = !has_value(&mut new_zipper.primary);
        new_zipper.enter_factors();
        new_zipper
    }

    /// Returns the index of the factor containing the `DependentProductZipperG` focus
    ///
    /// Returns `0` if the focus is in the primary factor.  The returned value will always be
    /// `zipper.focus_factor() < zipper.factor_count()`.
    pub fn focus_factor(&self) -> usize {
        self.factor_idx(true).map_or(0, |x| x + 1)
    }

    /// Actual focus factor calculation.
    /// Returns a valid index into `self.factor_paths`, truncating to parents if requested.
    fn factor_idx(&self, truncate_up: bool) -> Option<usize> {
        debug_assert_eq!(self.factor_paths.len(), self.secondary.len(),
            "factor_paths and secondary must stay in step");
        let len = self.depth();
        let mut factor = self.factor_paths.len().checked_sub(1)?;
        while truncate_up && self.factor_paths[factor] == len {
            factor = factor.checked_sub(1)?;
        }
        Some(factor)
    }

    /// Returns a slice of the path indices that represent the end-points of the portion of the path from each
    /// factor
    ///
    /// The first [`focus_factor`](Self::focus_factor) indices are the end-points of the factors
    /// before the one containing the current focus, which is not included.  When the focus is itself the
    /// end-point of its factor, the zipper has already entered the next factor there, and the slice has
    /// one more index, equal to the length of [path](ZipperPath::path).
    ///
    /// Indices will be offsets into the buffer returned by [path](ZipperPath::path).  To get an offset into
    /// [origin_path](ZipperAbsolutePath::origin_path), add the length of the prefix path from
    /// [root_prefix_path](ZipperAbsolutePath::root_prefix_path).
    pub fn path_indices(&self) -> &[usize] {
        &self.factor_paths
    }

    /// Returns `true` if the product has no value at the focus, whatever the factors say
    #[inline]
    fn is_valueless(&self) -> bool {
        self.empty || self.dead_end == Some(self.depth())
    }

    /// Returns `true` if the last active factor zipper is positioned at the end of a valid path
    /// (i.e. a stitch point to the next zipper)
    fn is_path_end(&self) -> bool {
        if let Some(idx) = self.factor_idx(false) {
            self.secondary[idx].child_count() == 0 && self.secondary[idx].path_exists()
        } else {
            self.primary.child_count() == 0 && self.primary.path_exists()
        }
    }

    /// Remove top factors if they are at root
    fn exit_factors(&mut self) -> bool {
        let len = self.depth();
        let mut exited = false;
        while self.factor_paths.last() == Some(&len) {
            self.factor_paths.pop();
            self.secondary.pop();
            exited = true;
        }
        exited
    }

    /// Enter factors at current location if we're on the end of the factor's path
    ///
    /// A factor that is only a root value is at the end of its path as soon as it is entered, so
    /// the factor after it is entered at the same location
    fn enter_factors(&mut self) -> bool {
        let len = self.depth();
        // enter the next factors while we can
        let mut entered = false;
        self.dead_end = None;
        while !self.empty && self.is_path_end() {
            // this clone is hideous, but I don't remember how to get rid of it
            let (payload, ret) = self.enroll.clone()(self.enroll_payload.take().unwrap(), self.path() as _, self.secondary.len());
            let _ = self.enroll_payload.insert(payload);
            let Some(mut nz) = ret else { break };
            if !has_value(&mut nz) {
                self.dead_end = Some(len);
                break
            }
            self.factor_paths.push(len);
            self.secondary.push(nz);
            entered = true;
        }
        entered
    }

    /// A combination between `ascend_until` and `ascend_until_branch`.
    /// if `allow_stop_on_val` is `true`, behaves as `ascend_until`
    fn ascend_cond(&mut self, allow_stop_on_val: bool) -> usize {
        if self.empty { return self.ascend(self.depth()) }
        let mut ascended = 0;
        loop {
            let delta = self.ascend_cond_within_factors(allow_stop_on_val);
            ascended += delta;
            //The factors entered at the starting location were left to ascend.  If the zipper is still
            // there, or at another end of a path, enter them again
            self.enter_factors();
            //A factor's value at a dead end isn't in the product, so it's no place to stop
            if delta == 0 || self.depth() == 0 || self.dead_end.is_none() {
                return ascended
            }
        }
    }
    fn ascend_cond_within_factors(&mut self, allow_stop_on_val: bool) -> usize {
        let mut plen = self.depth();
        let mut ascended = 0;
        loop {
            while self.factor_paths.last() == Some(&plen) {
                self.factor_paths.pop();
                self.secondary.pop();
            }
            if let Some(idx) = self.factor_idx(false) {
                let zipper = &mut self.secondary[idx];
                //The inner zipper reports how far it moved, so the primary can be brought along
                //without measuring its path before and after
                let delta = if allow_stop_on_val {
                    zipper.ascend_until()
                } else {
                    zipper.ascend_until_branch()
                };
                plen -= delta;
                self.primary.ascend(delta);
                ascended += delta;
                //A factor's root without children is the root of a factor with nothing below it,
                // where the ascent started from a path that doesn't exist.  It's no branch
                if delta > 0 && (self.child_count() > 1 || (allow_stop_on_val && self.is_val())) {
                    return ascended;
                }
            } else {
                return ascended + if allow_stop_on_val {
                    self.primary.ascend_until()
                } else {
                    self.primary.ascend_until_branch()
                };
            }
        }
    }

    /// a combination between `to_next_sibling` and `to_prev_sibling`
    fn to_sibling_byte(&mut self, next: bool) -> Option<u8> {
        if self.depth() == 0 { return None }
        let byte = self.focus_byte()?;
        let ascended = self.ascend(1);
        debug_assert_eq!(ascended, 1, "must ascend");
        let child_mask = self.child_mask();
        let Some(sibling_byte) = (if next {
            child_mask.next_bit(byte)
        } else {
            child_mask.prev_bit(byte)
        }) else {
            self.descend_to_byte(byte);
            return None;
        };
        self.descend_to_byte(sibling_byte);
        Some(sibling_byte)
    }
}

impl<'trie, PrimaryZ, SecondaryZ, V, C, F : Clone + for <'a> FnOnce(C, &'a [u8], usize) -> (C, Option<SecondaryZ>)> ZipperAbsolutePath
    for DependentProductZipperG<'trie, PrimaryZ, SecondaryZ, V, C, F>
    where
        V: Clone + Send + Sync,
        PrimaryZ: ZipperAbsolutePath,
        SecondaryZ: ZipperIteration,
{
    fn origin_path(&self) -> &[u8] { self.primary.origin_path() }
    fn root_prefix_path(&self) -> &[u8] { self.primary.root_prefix_path() }
}

impl<'trie, PrimaryZ, SecondaryZ, V, C, F : Clone + for <'a> FnOnce(C, &'a [u8], usize) -> (C, Option<SecondaryZ>)> ZipperConcrete
    for DependentProductZipperG<'trie, PrimaryZ, SecondaryZ, V, C, F>
    where
        V: Clone + Send + Sync,
        PrimaryZ: ZipperMoving + ZipperPath + ZipperConcrete,
        SecondaryZ: ZipperIteration + ZipperConcrete,
{
    fn shared_node_id(&self) -> Option<u64> {
        if self.is_valueless() { return None }
        if let Some(idx) = self.factor_idx(true) {
            self.secondary[idx].shared_node_id()
        } else {
            self.primary.shared_node_id()
        }
    }
    fn is_shared(&self) -> bool {
        if self.is_valueless() { return false }
        if let Some(idx) = self.factor_idx(true) {
            self.secondary[idx].is_shared()
        } else {
            self.primary.is_shared()
        }
    }
}

impl<'trie, PrimaryZ, SecondaryZ, V, C, F : Clone + for <'a> FnOnce(C, &'a [u8], usize) -> (C, Option<SecondaryZ>)> ZipperPathBuffer
    for DependentProductZipperG<'trie, PrimaryZ, SecondaryZ, V, C, F>
    where
        V: Clone + Send + Sync,
        PrimaryZ: ZipperMoving + ZipperPath + ZipperPathBuffer,
        SecondaryZ: ZipperIteration + ZipperPathBuffer,
{
    unsafe fn origin_path_assert_len(&self, len: usize) -> &[u8] { unsafe{ self.primary.origin_path_assert_len(len) } }
    fn prepare_buffers(&mut self) { self.primary.prepare_buffers() }
    fn reserve_buffers(&mut self, path_len: usize, stack_depth: usize) { self.primary.reserve_buffers(path_len, stack_depth) }
}

impl<'trie, PrimaryZ, SecondaryZ, V, C, F : Clone + for <'a> FnOnce(C, &'a [u8], usize) -> (C, Option<SecondaryZ>)> ZipperValues<V>
    for DependentProductZipperG<'trie, PrimaryZ, SecondaryZ, V, C, F>
    where
        V: Clone + Send + Sync,
        PrimaryZ: ZipperMoving + ZipperPath + ZipperValues<V>,
        SecondaryZ: ZipperIteration + ZipperValues<V>,
{
    fn val(&self) -> Option<&V> {
        if self.is_valueless() { return None }
        if let Some(idx) = self.factor_idx(true) {
            self.secondary[idx].val()
        } else {
            self.primary.val()
        }
    }
}

impl<'trie, PrimaryZ, SecondaryZ, V, C, F : Clone + for <'a> FnOnce(C, &'a [u8], usize) -> (C, Option<SecondaryZ>)> ZipperValuesAt<V>
    for DependentProductZipperG<'trie, PrimaryZ, SecondaryZ, V, C, F>
    where
        V: Clone + Send + Sync,
        PrimaryZ: ZipperMoving + ZipperPath + ZipperValuesAt<V>,
        SecondaryZ: ZipperIteration + ZipperPath + ZipperValuesAt<V>,
{
    fn val_at<K: AsRef<[u8]>>(&self, path: K) -> Option<&V> {
        if self.is_valueless() { return None }
        if let Some(idx) = self.factor_idx(true) {
            self.secondary[idx].val_at(path)
        } else {
            self.primary.val_at(path)
        }
    }
}

impl<'trie, PrimaryZ, SecondaryZ, V, C, F : Clone + for <'a> FnOnce(C, &'a [u8], usize) -> (C, Option<SecondaryZ>)> ZipperReadOnlyValues<'trie, V>
    for DependentProductZipperG<'trie, PrimaryZ, SecondaryZ, V, C, F>
    where
        V: Clone + Send + Sync,
        PrimaryZ: ZipperMoving + ZipperPath + ZipperReadOnlyValues<'trie, V>,
        SecondaryZ: ZipperIteration + ZipperReadOnlyValues<'trie, V>,
{
    fn get_val(&self) -> Option<&'trie V> {
        if self.is_valueless() { return None }
        if let Some(idx) = self.factor_idx(true) {
            self.secondary[idx].get_val()
        } else {
            self.primary.get_val()
        }
    }
    fn get_val_at<K: AsRef<[u8]>>(&self, path: K) -> Option<&'trie V> {
        if self.is_valueless() { return None }
        if let Some(idx) = self.factor_idx(true) {
            self.secondary[idx].get_val_at(path)
        } else {
            self.primary.get_val_at(path)
        }
    }
}

impl<'trie, PrimaryZ, SecondaryZ, V, C, F : Clone + for <'a> FnOnce(C, &'a [u8], usize) -> (C, Option<SecondaryZ>)> ZipperReadOnlyConditionalValues<'trie, V>
    for DependentProductZipperG<'trie, PrimaryZ, SecondaryZ, V, C, F>
    where
        V: Clone + Send + Sync,
        PrimaryZ: ZipperMoving + ZipperPath + ZipperReadOnlyConditionalValues<'trie, V>,
        SecondaryZ: ZipperIteration + ZipperReadOnlyConditionalValues<'trie, V>,
{
    type WitnessT = (PrimaryZ::WitnessT, Vec<SecondaryZ::WitnessT>);
    fn witness<'w>(&self) -> Self::WitnessT {
        let primary_witness = self.primary.witness();
        let secondary_witnesses = self.secondary.iter().map(|secondary| secondary.witness()).collect();
        (primary_witness, secondary_witnesses)
    }
    fn get_val_with_witness<'w>(&self, witness: &'w Self::WitnessT) -> Option<&'w V> where 'trie: 'w {
        if self.is_valueless() { return None }
        if let Some(idx) = self.factor_idx(true) {
            self.secondary[idx].get_val_with_witness(&witness.1[idx])
        } else {
            self.primary.get_val_with_witness(&witness.0)
        }
    }
}

impl<'trie, PrimaryZ, SecondaryZ, V, C, F : Clone + for <'a> FnOnce(C, &'a [u8], usize) -> (C, Option<SecondaryZ>)> Zipper for DependentProductZipperG<'trie, PrimaryZ, SecondaryZ, V, C, F>
    where
        V: Clone + Send + Sync,
        PrimaryZ: ZipperMoving + ZipperPath + Zipper,
        SecondaryZ: ZipperIteration + Zipper,
{
    fn path_exists(&self) -> bool {
        if self.empty { return self.depth() == 0 }
        if let Some(idx) = self.factor_idx(true) {
            self.secondary[idx].path_exists()
        } else {
            self.primary.path_exists()
        }
    }
    fn is_val(&self) -> bool {
        if self.is_valueless() { return false }
        if let Some(idx) = self.factor_idx(true) {
            self.secondary[idx].is_val()
        } else {
            self.primary.is_val()
        }
    }
    fn child_count(&self) -> usize {
        if self.empty { return 0 }
        if let Some(idx) = self.factor_idx(false) {
            self.secondary[idx].child_count()
        } else {
            self.primary.child_count()
        }
    }
    fn child_mask(&self) -> ByteMask {
        if self.empty { return ByteMask::EMPTY }
        if let Some(idx) = self.factor_idx(false) {
            self.secondary[idx].child_mask()
        } else {
            self.primary.child_mask()
        }
    }
}

impl<'trie, PrimaryZ, SecondaryZ, V, C, F : Clone + for <'a> FnOnce(C, &'a [u8], usize) -> (C, Option<SecondaryZ>)> ZipperMoving for DependentProductZipperG<'trie, PrimaryZ, SecondaryZ, V, C, F>
    where
        V: Clone + Send + Sync,
        PrimaryZ: ZipperMoving + ZipperPath,
        SecondaryZ: ZipperIteration,
{
    #[inline]
    fn depth(&self) -> usize {
        self.primary.depth()
    }
    #[inline]
    fn focus_byte(&self) -> Option<u8> {
        self.primary.focus_byte()
    }
    fn reset(&mut self) {
        self.factor_paths.clear();
        self.secondary.clear();
        self.primary.reset();
        self.enter_factors();
    }
    fn val_count(&self) -> usize {
        unimplemented!("method will probably get removed")
    }
    fn descend_to_existing<K: AsRef<[u8]>>(&mut self, path: K) -> usize {
        if self.empty { return 0 }
        let mut path = path.as_ref();
        let mut descended = 0;
        'descend: while !path.is_empty() {
            self.enter_factors();
            let good;
            if let Some(idx) = self.factor_idx(false) {
                good = self.secondary[idx].descend_to_existing(path);
                self.primary.descend_to(&path[..good]);
            } else {
                good = self.primary.descend_to_existing(path);
            };
            if good == 0 {
                break 'descend;
            }
            descended += good;
            path = &path[good..];
        }
        self.enter_factors();
        descended
    }
    fn descend_to<K: AsRef<[u8]>>(&mut self, path: K) {
        let path = path.as_ref();
        let good = self.descend_to_existing(path);
        if good == path.len() {
            return
        }
        let rest = &path[good..];
        if let Some(idx) = self.factor_idx(false) {
            self.secondary[idx].descend_to(rest);
        }

        self.primary.descend_to(rest);
    }
    #[inline]
    fn descend_to_byte(&mut self, k: u8) {
        self.descend_to([k])
    }
    fn descend_indexed_byte(&mut self, child_idx: usize) -> Option<u8> {
        let mask = self.child_mask();
        let byte = mask.indexed_bit::<true>(child_idx)?;
        self.descend_to_byte(byte);
        Some(byte)
    }
    #[inline]
    fn descend_first_byte(&mut self) -> Option<u8> {
        self.descend_indexed_byte(0)
    }
    fn descend_until_observed<Obs: PathObserver>(&mut self, obs: &mut Obs) -> bool {
        let mut moved = false;
        self.enter_factors();
        while self.child_count() == 1 {
            moved |= if let Some(idx) = self.factor_idx(false) {
                //The primary carries the whole product path, so it has to follow whatever the
                //secondary descends.  Mirroring the movement keeps it in step without buffering
                //the bytes.
                let zipper = &mut self.secondary[idx];
                zipper.descend_until_observed(&mut (MirrorPathObserver(&mut self.primary), &mut *obs))
            } else {
                self.primary.descend_until_observed(&mut *obs)
            };
            self.enter_factors();
            if self.is_val() {
                break
            }
        }
        moved
    }
    #[inline]
    fn to_next_sibling_byte(&mut self) -> Option<u8> {
        self.to_sibling_byte(true)
    }
    #[inline]
    fn to_prev_sibling_byte(&mut self) -> Option<u8> {
        self.to_sibling_byte(false)
    }
    fn ascend(&mut self, steps: usize) -> usize {
        let mut remaining = steps;
        while remaining > 0 {
            self.exit_factors();
            if let Some(idx) = self.factor_idx(false) {
                let len = self.depth() - self.factor_paths[idx];
                let delta = len.min(remaining);
                self.secondary[idx].ascend(delta);
                self.primary.ascend(delta);
                remaining -= delta;
            } else {
                remaining -= self.primary.ascend(remaining);
                break
            }
        }
        //The factors entered at the starting location were left to ascend.  If the zipper couldn't
        // move from there, as at the root, enter them again
        self.enter_factors();
        steps - remaining
    }
    #[inline]
    fn ascend_byte(&mut self) -> bool {
        self.ascend(1) == 1
    }
    #[inline]
    fn ascend_until(&mut self) -> usize {
        self.ascend_cond(true)
    }
    #[inline]
    fn ascend_until_branch(&mut self) -> usize {
        self.ascend_cond(false)
    }
}

impl<'trie, PrimaryZ, SecondaryZ, V, C, F : Clone + for <'a> FnOnce(C, &'a [u8], usize) -> (C, Option<SecondaryZ>)> ZipperPath for DependentProductZipperG<'trie, PrimaryZ, SecondaryZ, V, C, F>
    where
        V: Clone + Send + Sync,
        PrimaryZ: ZipperMoving + ZipperPath,
        SecondaryZ: ZipperIteration,
{
    #[inline]
    fn path(&self) -> &[u8] {
        self.primary.path()
    }
}

impl<'trie, PrimaryZ, SecondaryZ, V, C, F : Clone + for <'a> FnOnce(C, &'a [u8], usize) -> (C, Option<SecondaryZ>)> ZipperIteration
for DependentProductZipperG<'trie, PrimaryZ, SecondaryZ, V, C, F>
    where
        V: Clone + Send + Sync,
        //The `enroll` closure receives the path traversed so far, which comes from the primary
        PrimaryZ: ZipperIteration + ZipperPath,
        SecondaryZ: ZipperIteration,
{ } //Use the default impl for all methods

impl<'trie, PrimaryZ, SecondaryZ, V: Clone + Send + Sync + Unpin, C, F : Clone + for <'a> FnOnce(C, &'a [u8], usize) -> (C, Option<SecondaryZ>)> ZipperSubtries<V, GlobalAlloc> for DependentProductZipperG<'trie, PrimaryZ, SecondaryZ, V, C, F>
    where
        V: Clone + Send + Sync,
        PrimaryZ: ZipperMoving + ZipperPath + ZipperValues<V>,
        SecondaryZ: ZipperIteration + ZipperValues<V>,
{
    fn native_subtries(&self) -> bool { false }
    fn try_make_map(&self) -> Option<PathMap<V, GlobalAlloc>> { None }
    fn trie_ref(&self) -> Option<TrieRef<'_, V, GlobalAlloc>> { None }
    fn alloc(&self) -> GlobalAlloc { global_alloc() }
}

#[cfg(test)]
mod tests {
    use crate::zipper::*;
    use crate::PathMap;

    #[test]
    fn dep_test_1() {
        let mut btm = PathMap::new();
        let rs = ["arrow", "bow", "cannon", "roman", "romane", "romanus", "romulus", "rubens", "ruber", "rubicon", "rubicundus", "rom'i"];
        rs.iter().enumerate().for_each(|(i, r)| { btm.set_val_at(r.as_bytes(), i); });

        let mut dpz = DependentProductZipperG::new_enroll(btm.into_read_zipper(&[]), (), |_, _, c| {
            if c == 0 { ((), Some(PathMap::single(".postfix", 0).into_read_zipper(&[]))) } else { ((), None) }
        });

        let mut full = String::new();
        let mut observed = Vec::<u8>::new();
        while dpz.to_next_val_observed(&mut observed) {
            assert_eq!(&observed[..], dpz.path());
            if dpz.child_count() == 0 {
                full.push_str(std::str::from_utf8(dpz.path()).unwrap());
                full.push('\n');
            }
        }
        assert_eq!(full, "arrow.postfix
bow.postfix
cannon.postfix
rom'i.postfix
romane.postfix
romanus.postfix
romulus.postfix
rubens.postfix
ruber.postfix
rubicon.postfix
rubicundus.postfix
")
    }

    #[test]
    fn dep_test_2() {
        let mut btm = PathMap::new();
        let rs = ["arrow", "bow", "cannon", "roman", "romane", "romanus", "romulus", "rubens", "ruber", "rubicon", "rubicundus", "rom'i"];
        rs.iter().enumerate().for_each(|(i, r)| { btm.set_val_at(r.as_bytes(), i); });

        let mut dpz = DependentProductZipperG::new_enroll(btm.into_read_zipper(&[]), (),  |_, p, c| {
            if c == 0 { ((), Some(PathMap::single(p, 0).into_read_zipper(&[]))) } else { ((), None) }
        });

        let mut full = String::new();
        let mut observed = Vec::<u8>::new();
        while dpz.to_next_val_observed(&mut observed) {
            assert_eq!(&observed[..], dpz.path());
            if dpz.child_count() == 0 {
                full.push_str(std::str::from_utf8(dpz.path()).unwrap());
                full.push('\n');
            }
        }
        assert_eq!(full, "arrowarrow
bowbow
cannoncannon
rom'irom'i
romaneromane
romanusromanus
romulusromulus
rubensrubens
ruberruber
rubiconrubicon
rubicundusrubicundus
")
    }

    fn map(paths: &[&str]) -> PathMap<usize> {
        paths.iter().enumerate().map(|(i, p)| (p.as_bytes(), i)).collect()
    }

    /// A factor without a value leaves the path it would have extended dangling.  The other paths of
    /// the product aren't affected
    #[test]
    fn dep_valueless_factor_leaves_dangling_path() {
        let mut dangling = PathMap::<usize>::new();
        dangling.create_path(b"zz");
        for valueless in [PathMap::new(), dangling] {
            let primary = map(&["ab", "abcd", "abce", "b"]);
            let mut dpz = DependentProductZipperG::new_enroll(primary.into_read_zipper(&[]), (), |_, p: &[u8], c| {
                let factor = if p == b"abcd" { valueless.clone() } else { map(&["x"]) };
                ((), (c == 0).then(|| factor.into_read_zipper(&[])))
            });
            let mut vals = vec![];
            while dpz.to_next_val() { vals.push(String::from_utf8(dpz.path().to_vec()).unwrap()) }
            assert_eq!(vals, ["ab", "abce", "abcex", "b", "bx"]);
            let mut steps = vec![];
            while dpz.to_next_step() { steps.push(String::from_utf8(dpz.path().to_vec()).unwrap()) }
            assert_eq!(steps, ["a", "ab", "abc", "abcd", "abce", "abcex", "b", "bx"]);

            let check_dead = |dpz: &mut dyn FnMut() -> (Vec<u8>, bool, bool, Option<usize>, usize)| {
                assert_eq!(dpz(), (b"abcd".to_vec(), true, false, None, 0));
            };
            macro_rules! check_dead {
                () => { check_dead(&mut || (dpz.path().to_vec(), dpz.path_exists(), dpz.is_val(), dpz.val().copied(), dpz.child_count())) }
            }
            //By every way of arriving
            dpz.descend_to(b"abcd");
            check_dead!();
            assert_eq!(dpz.val_at(b""), None);
            dpz.descend_to(b"");
            check_dead!();
            dpz.descend_to(b"zz");
            assert!(!dpz.path_exists());
            assert_eq!(dpz.ascend(2), 2);
            check_dead!();
            assert_eq!(dpz.to_next_sibling_byte(), Some(b'e'));
            assert!(dpz.is_val());
            assert_eq!(dpz.to_prev_sibling_byte(), Some(b'd'));
            check_dead!();
            dpz.reset();
            assert_eq!(dpz.descend_to_existing(b"abcdx"), 4);
            check_dead!();

            //Ascending passes the dead end, as it passes any dangling path
            dpz.descend_to(b"x");
            assert_eq!(dpz.ascend_until(), 2);
            assert_eq!(dpz.path(), b"abc");
            dpz.descend_to(b"dx");
            assert_eq!(dpz.ascend_until_branch(), 2);
            assert_eq!(dpz.path(), b"abc");
        }
    }

    /// The same where the path came through a secondary factor, and through one that is only a root value
    #[test]
    fn dep_valueless_factor_after_others() {
        let mut dpz = DependentProductZipperG::new_enroll(map(&["a"]).into_read_zipper(&[]), (), |_, _, c| {
            ((), [map(&["xy", "xz"]), map(&[""]), PathMap::new()].get(c).map(|m| m.clone().into_read_zipper(&[])))
        });
        let mut vals = vec![];
        while dpz.to_next_val() { vals.push(dpz.path().to_vec()) }
        assert_eq!(vals, [b"a"]);
        dpz.descend_to(b"axy");
        assert!(dpz.path_exists() && !dpz.is_val());
        dpz.descend_to(b"q");
        assert_eq!(dpz.ascend_until(), 2);
        assert_eq!(dpz.path(), b"ax");
    }

    /// Nothing is enrolled for a primary without a value
    #[test]
    fn dep_valueless_primary_is_empty() {
        let mut primary = PathMap::<usize>::new();
        primary.create_path(b"ab");
        let mut dpz = DependentProductZipperG::new_enroll(primary.into_read_zipper(&[]), (), |_, _, _| -> ((), Option<ReadZipperOwned<usize>>) {
            panic!("enrolled a factor")
        });
        assert!(dpz.path_exists());
        assert!(!dpz.to_next_step());
        assert!(!dpz.descend_to_check(b"ab"));
        assert_eq!(dpz.ascend_until(), 2);
    }
}
