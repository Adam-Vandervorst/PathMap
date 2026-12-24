
use crate::alloc::{GlobalAlloc, global_alloc};
use crate::PathMap;

// note, this is almost identical in implementation to ProductZipperG
// It's very likely, for maintainability, we'll want to implement ProductZipperG as a simple policy over DependentProductZipperG
// However, all my attempts at this failed so far because of the enroll enter/exit closure types in the struct
use crate::utils::ByteMask;
use crate::zipper::*;


/// A [Zipper] type that moves through a Cartesian product trie created by extending each path in a primary
/// trie with the computed virtual trie, doing it recursively for all returned tries
///
/// Compared to [ProductZipperG], this allows the factors zippers to be calculated on the fly, and depend on the prefix.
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
    _marker: core::marker::PhantomData<(&'trie V, F)>
}

impl<'trie, PrimaryZ, SecondaryZ, V, C, F : Clone + for <'a> FnOnce(C, &'a [u8], usize) -> (C, Option<SecondaryZ>)> DependentProductZipperG<'trie, PrimaryZ, SecondaryZ, V, C, F>
    where
        V: Clone + Send + Sync,
        PrimaryZ: ZipperMoving + ZipperPath,
        SecondaryZ: ZipperMoving,
{
    /// Creates a new `DependentProductZipperG` from the provided enroll function
    pub fn new_enroll(primary: PrimaryZ, enroll_payload: C, enroll: F) -> Self
        where
            PrimaryZ: ZipperValues<V>
    {
        Self {
            factor_paths: Vec::new(),
            primary: primary,
            secondary: vec![],
            enroll_payload: Some(enroll_payload),
            enroll,
            _marker: core::marker::PhantomData,
        }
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
    fn enter_factors(&mut self) -> bool {
        let len = self.depth();
        // enter the next factor if we can
        let mut entered = false;
        if self.is_path_end() {
            // this clone is hideous, but I don't remember how to get rid of it
            let (payload, ret) = self.enroll.clone()(self.enroll_payload.take().unwrap(), self.path() as _, self.secondary.len());
            let _ = self.enroll_payload.insert(payload);
            if let Some(nz) = ret {
                self.factor_paths.push(len);
                self.secondary.push(nz);
                entered = true;
            }
        }
        entered
    }

    /// A combination between `ascend_until` and `ascend_until_branch`.
    /// if `allow_stop_on_val` is `true`, behaves as `ascend_until`
    fn ascend_cond(&mut self, allow_stop_on_val: bool) -> usize {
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
                if delta > 0 && (self.child_count() != 1 || (allow_stop_on_val && self.is_val())) {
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
        SecondaryZ: ZipperMoving,
{
    fn origin_path(&self) -> &[u8] { self.primary.origin_path() }
    fn root_prefix_path(&self) -> &[u8] { self.primary.root_prefix_path() }
}

impl<'trie, PrimaryZ, SecondaryZ, V, C, F : Clone + for <'a> FnOnce(C, &'a [u8], usize) -> (C, Option<SecondaryZ>)> ZipperConcrete
    for DependentProductZipperG<'trie, PrimaryZ, SecondaryZ, V, C, F>
    where
        V: Clone + Send + Sync,
        PrimaryZ: ZipperMoving + ZipperPath + ZipperConcrete,
        SecondaryZ: ZipperMoving + ZipperConcrete,
{
    fn shared_node_id(&self) -> Option<u64> {
        if let Some(idx) = self.factor_idx(true) {
            self.secondary[idx].shared_node_id()
        } else {
            self.primary.shared_node_id()
        }
    }
    fn is_shared(&self) -> bool {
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
        SecondaryZ: ZipperMoving + ZipperPathBuffer,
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
        SecondaryZ: ZipperMoving + ZipperValues<V>,
{
    fn val(&self) -> Option<&V> {
        if let Some(idx) = self.factor_idx(true) {
            self.secondary[idx].val()
        } else {
            self.primary.val()
        }
    }
}

/// Where the walk of [DependentProductZipperG::get_val_at_walk] stands: a read zipper forked from
/// one of the zipper's own factors, or a factor zipper the walk enrolled itself
enum Probe<P, S, N> {
    Primary(P),
    Secondary(usize, S),
    Enrolled(N),
}

impl<'trie, PrimaryZ, SecondaryZ, V, C, F : Clone + for <'a> FnOnce(C, &'a [u8], usize) -> (C, Option<SecondaryZ>)> DependentProductZipperG<'trie, PrimaryZ, SecondaryZ, V, C, F>
    where
        V: Clone + Send + Sync + 'trie,
        PrimaryZ: ZipperMoving + ZipperPath + ZipperReadOnlyValues<'trie, V> + ZipperForking<V>,
        SecondaryZ: ZipperMoving + ZipperReadOnlyValues<'trie, V> + ZipperForking<V>,
        C: Clone,
{
    /// Internal.  `descend_to(path)` then [`get_val`](ZipperReadOnlyValues::get_val), without moving:
    /// replays `descend_to` on zippers forked from the factors, calling `enroll` (on a copy of the
    /// payload) wherever the walk stands on a leaf, as `enter_factors` does
    ///
    /// The factor whose zipper is at the focus is `factor_idx(false)` (a factor entered at the focus
    /// sits at its root).  A location's value is the one of the factor it was reached in, not of a
    /// factor entered there.
    fn get_val_at_walk(&self, path: &[u8]) -> Option<&'trie V> {
        //A value inside the focus's factor is the answer: a descent only enters the next factor at
        // a leaf, and a leaf has nothing below it for `path` to continue into
        let here = match self.factor_idx(false) {
            Some(idx) => self.secondary[idx].get_val_at(path),
            None => self.primary.get_val_at(path),
        };
        if here.is_some() {
            return here
        }
        let at_leaf = |probe: &Probe<PrimaryZ::ReadZipperT<'_>, SecondaryZ::ReadZipperT<'_>, SecondaryZ>| match probe {
            Probe::Primary(z) => z.child_count() == 0 && z.path_exists(),
            Probe::Secondary(_, z) => z.child_count() == 0 && z.path_exists(),
            Probe::Enrolled(z) => z.child_count() == 0 && z.path_exists(),
        };
        //A fork is `None` where the zipper's focus doesn't exist, so nothing below it does either
        let mut probe = match self.factor_idx(false) {
            Some(idx) => Probe::Secondary(idx, self.secondary[idx].fork_read_zipper()?),
            None => Probe::Primary(self.primary.fork_read_zipper()?),
        };
        let mut payload = self.enroll_payload.clone();
        let mut factor_count = self.secondary.len();
        //The product path at the start of `path` and up to `pos`, for `enroll`, built on first use
        let mut walked: Option<Vec<u8>> = None;
        //Where in `path` the current factor's zipper stood when the walk took it up
        let mut factor_start = 0;
        let mut pos = 0;
        //`enter_factors`: returns whether a factor was entered
        let mut enter = |probe: &mut Probe<_, _, SecondaryZ>, pos: usize, factor_start: &mut usize| -> bool {
            if !at_leaf(probe) {
                return false
            }
            let Some(p) = payload.take() else { return false };
            let walked = walked.get_or_insert_with(|| self.path().to_vec());
            walked.truncate(self.path().len());
            walked.extend_from_slice(&path[..pos]);
            let (p, entered) = self.enroll.clone()(p, walked, factor_count);
            payload = Some(p);
            match entered {
                Some(z) => {
                    *probe = Probe::Enrolled(z);
                    factor_count += 1;
                    *factor_start = pos;
                    true
                },
                None => false,
            }
        };
        while pos < path.len() {
            enter(&mut probe, pos, &mut factor_start);
            let good = match &mut probe {
                Probe::Primary(z) => z.descend_to_existing(&path[pos..]),
                Probe::Secondary(_, z) => z.descend_to_existing(&path[pos..]),
                Probe::Enrolled(z) => z.descend_to_existing(&path[pos..]),
            };
            if good == 0 {
                //`descend_to` then enters at most one more factor, and takes the rest of the path
                // into that factor's zipper whether it exists there or not
                enter(&mut probe, pos, &mut factor_start);
                break
            }
            pos += good;
        }
        match probe {
            Probe::Primary(_) => self.primary.get_val_at(&path[factor_start..]),
            Probe::Secondary(idx, _) => self.secondary[idx].get_val_at(&path[factor_start..]),
            Probe::Enrolled(mut z) => {
                if pos < path.len() {
                    z.descend_to(&path[pos..]);
                }
                z.get_val()
            },
        }
    }
}

impl<'trie, PrimaryZ, SecondaryZ, V, C, F : Clone + for <'a> FnOnce(C, &'a [u8], usize) -> (C, Option<SecondaryZ>)> ZipperValuesAt<V>
    for DependentProductZipperG<'trie, PrimaryZ, SecondaryZ, V, C, F>
    where
        V: Clone + Send + Sync + 'trie,
        PrimaryZ: ZipperMoving + ZipperPath + ZipperReadOnlyValues<'trie, V> + ZipperForking<V>,
        SecondaryZ: ZipperMoving + ZipperReadOnlyValues<'trie, V> + ZipperForking<V>,
        C: Clone,
{
    /// The same as `descend_to(path)` then [`val`](ZipperValues::val), also across factor joints
    ///
    /// A factor past the focus doesn't exist until a descent reaches it: the walk has the enroll
    /// function make it, and drops it after.  So the value must not live in that factor's zipper,
    /// which is why this needs factor zippers whose values outlive them ([ZipperReadOnlyValues]).
    fn val_at<K: AsRef<[u8]>>(&self, path: K) -> Option<&V> {
        let path = path.as_ref();
        if path.is_empty() {
            return self.val()
        }
        self.get_val_at_walk(path)
    }
}

impl<'trie, PrimaryZ, SecondaryZ, V, C, F : Clone + for <'a> FnOnce(C, &'a [u8], usize) -> (C, Option<SecondaryZ>)> ZipperReadOnlyValues<'trie, V>
    for DependentProductZipperG<'trie, PrimaryZ, SecondaryZ, V, C, F>
    where
        V: Clone + Send + Sync + 'trie,
        PrimaryZ: ZipperMoving + ZipperPath + ZipperReadOnlyValues<'trie, V> + ZipperForking<V>,
        SecondaryZ: ZipperMoving + ZipperReadOnlyValues<'trie, V> + ZipperForking<V>,
        C: Clone,
{
    fn get_val(&self) -> Option<&'trie V> {
        if let Some(idx) = self.factor_idx(true) {
            self.secondary[idx].get_val()
        } else {
            self.primary.get_val()
        }
    }
    /// The same as `descend_to(path)` then [`get_val`](ZipperReadOnlyValues::get_val), also across
    /// factor joints
    fn get_val_at<K: AsRef<[u8]>>(&self, path: K) -> Option<&'trie V> {
        let path = path.as_ref();
        if path.is_empty() {
            return self.get_val()
        }
        self.get_val_at_walk(path)
    }
}

impl<'trie, PrimaryZ, SecondaryZ, V, C, F : Clone + for <'a> FnOnce(C, &'a [u8], usize) -> (C, Option<SecondaryZ>)> ZipperReadOnlyConditionalValues<'trie, V>
    for DependentProductZipperG<'trie, PrimaryZ, SecondaryZ, V, C, F>
    where
        V: Clone + Send + Sync,
        PrimaryZ: ZipperMoving + ZipperPath + ZipperReadOnlyConditionalValues<'trie, V>,
        SecondaryZ: ZipperMoving + ZipperReadOnlyConditionalValues<'trie, V>,
{
    type WitnessT = (PrimaryZ::WitnessT, Vec<SecondaryZ::WitnessT>);
    fn witness<'w>(&self) -> Self::WitnessT {
        let primary_witness = self.primary.witness();
        let secondary_witnesses = self.secondary.iter().map(|secondary| secondary.witness()).collect();
        (primary_witness, secondary_witnesses)
    }
    fn get_val_with_witness<'w>(&self, witness: &'w Self::WitnessT) -> Option<&'w V> where 'trie: 'w {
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
        SecondaryZ: ZipperMoving + Zipper,
{
    fn path_exists(&self) -> bool {
        if let Some(idx) = self.factor_idx(true) {
            self.secondary[idx].path_exists()
        } else {
            self.primary.path_exists()
        }
    }
    fn is_val(&self) -> bool {
        if let Some(idx) = self.factor_idx(true) {
            self.secondary[idx].is_val()
        } else {
            self.primary.is_val()
        }
    }
    fn child_count(&self) -> usize {
        if let Some(idx) = self.factor_idx(false) {
            self.secondary[idx].child_count()
        } else {
            self.primary.child_count()
        }
    }
    fn child_mask(&self) -> ByteMask {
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
        SecondaryZ: ZipperMoving,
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
    }
    fn val_count(&self) -> usize {
        unimplemented!("method will probably get removed")
    }
    fn descend_to_existing<K: AsRef<[u8]>>(&mut self, path: K) -> usize {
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
                return (steps - remaining) + self.primary.ascend(remaining);
            }
        }
        steps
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
        SecondaryZ: ZipperMoving,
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
        SecondaryZ: ZipperMoving + ZipperValues<V>,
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
}
