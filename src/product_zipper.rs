
use crate::alloc::{Allocator, GlobalAlloc};
use crate::utils::ByteMask;
use crate::trie_node::*;
use crate::zipper::*;
use zipper_priv::*;

/// A [Zipper] type that moves through a Cartesian product trie created by extending each path in a primary
/// trie with the root of the next secondardary trie, doing it recursively for all provided tries
pub struct ProductZipper<'factor_z, 'trie, V: Clone + Send + Sync, A: Allocator = GlobalAlloc> {
    z: read_zipper_core::ReadZipperCore<'trie, 'static, V, A>,
    /// All of the seconday factors beyond the primary factor
    secondaries: Vec<TrieRef<'trie, V, A>>,
    /// The indices in the zipper's path that correspond to the start-point of each secondary factor,
    /// which is conceptually the same as the end-point of each indexed factor
    factor_paths: Vec<usize>,
    /// We need to hang onto the zippers for the life of this object, so their trackers stay alive
    source_zippers: Vec<Box<dyn Zipper + 'factor_z>>
}

impl<V: Clone + Send + Sync + Unpin, A: Allocator> core::fmt::Debug for ProductZipper<'_, '_, V, A> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        let path = crate::utils::debug::render_debug_path(self.path(), crate::utils::debug::PathRenderMode::TryAscii).unwrap();
        f.debug_struct("ProductZipper")
            .field("path", &path)
            .field("is_val", &self.is_val())
            .field("child_cnt", &self.child_count())
            .field("child_mask", &self.child_mask())
            .field("factor_cnt", &self.factor_count())
            .field("focus_factor", &self.focus_factor())
            .finish()
    }
}

impl<'factor_z, 'trie, V: Clone + Send + Sync + Unpin, A: Allocator> ProductZipper<'factor_z, 'trie, V, A> {
    /// Creates a new `ProductZipper` from the provided zippers
    ///
    /// Panics if any of the provided factor zippers return `false` from the [`ZipperSubtries::native_subtries`].
    ///
    /// WARNING: passing `other_zippers` that are not at node roots may lead to a panic.  This is
    /// an implementation issue, but would be very difficult to fix and may not be worth fixing.
    pub fn new<PrimaryZ, OtherZ, ZipperList>(mut primary_z: PrimaryZ, other_zippers: ZipperList) -> Self
        where
        PrimaryZ: ZipperMoving + ZipperPath + ZipperReadOnlySubtries<'trie, V, A> + 'factor_z,
        OtherZ: ZipperSubtries<V, A> + 'factor_z,
        ZipperList: IntoIterator<Item=OtherZ>,
    {
        let other_z_iter = other_zippers.into_iter();
        let (mut secondaries, mut source_zippers) = match other_z_iter.size_hint() {
            (_, Some(hint)) => (Vec::with_capacity(hint), Vec::with_capacity(hint+1)),
            (_, None) => (Vec::new(), Vec::new())
        };

        //Get the core out of the primary zipper
        //This unwrap won't fail because all the types that implement `ZipperMoving` have cores
        let core_z = primary_z.take_core().unwrap();
        source_zippers.push(Box::new(primary_z) as Box<dyn Zipper>);

        //Get TrieRefs for the remaining zippers
        for other_z in other_z_iter {
            //SAFETY: We ensure the trie accessible from this TrieRef remains accessible by ensuring the zipper
            // won't be dropped until the PZ is dropped
            let trie_ref: TrieRef<'trie, V, A> = unsafe{ core::mem::transmute(other_z.trie_ref().unwrap()) };
            secondaries.push(trie_ref);
            source_zippers.push(Box::new(other_z));
        }

        Self{z: core_z, factor_paths: Vec::with_capacity(secondaries.len()), secondaries, source_zippers}
    }
    /// Creates a new `ProductZipper` from a single zipper, with the expectation that more zippers
    /// will be added using [new_factors](Self::new_factors)
    pub fn new_with_primary<PrimaryZ>(mut primary_z: PrimaryZ) -> Self
        where PrimaryZ: ZipperMoving + ZipperReadOnlySubtries<'trie, V, A> + 'factor_z,
    {
        let mut source_zippers = Vec::new();

        //Get the core out of the primary zipper
        //This unwrap won't fail because all the types that implement `ZipperMoving` have cores
        let core_z = primary_z.take_core().unwrap();
        source_zippers.push(Box::new(primary_z) as Box<dyn Zipper>);

        Self{z: core_z, factor_paths: Vec::new(), secondaries: vec![], source_zippers}
    }
    /// Appends additional factors to a `ProductZipper`.  This is useful when dealing with
    /// factor zippers of different types
    ///
    /// Panics the provided factor zipper returns `false` from the [`ZipperSubtries::native_subtries`].
    ///
    /// WARNING: the same warning as above applies about passing other zippers that aren't at node roots
    pub fn new_factors<OtherZ, ZipperList>(&mut self, other_zippers: ZipperList)
        where
        OtherZ: ZipperSubtries<V, A> + 'factor_z,
        ZipperList: IntoIterator<Item=OtherZ>,
    {
        let other_z_iter = other_zippers.into_iter();
        for other_z in other_z_iter {
            //SAFETY: We ensure the trie accessible from this TrieRef remains accessible by ensuring the zipper
            // won't be dropped until the PZ is dropped
            let trie_ref: TrieRef<'trie, V, A> = unsafe{ core::mem::transmute(other_z.trie_ref().unwrap()) };
            self.secondaries.push(trie_ref);
            self.source_zippers.push(Box::new(other_z));
        }
    }
    /// Reserves a path buffer of at least `len` bytes.  Will never shrink the path buffer
    /// NOTE, this doesn't offer any value over the standard `reserve_buffers` method which is now implemented
    /// on many zipper types
    #[deprecated]
    pub fn reserve_path_buffer(&mut self, reserve_len: usize) {
        const AVG_BYTES_PER_NODE: usize = 8;
        self.reserve_buffers(reserve_len, (reserve_len / AVG_BYTES_PER_NODE) + 1);
    }
    #[inline]
    fn has_next_factor(&mut self) -> bool {
        self.factor_paths.len() < self.secondaries.len()
    }
    fn enroll_next_factor(&mut self) {
        //If there is a `_secondary_root_val`, it lands at the same path as the value where the
        // paths are joined.  And the value from the earlier zipper takes precedence
        let (secondary_root, partial_path, _secondary_root_val) = self.secondaries[self.factor_paths.len()].borrow_raw_parts();

        //SAFETY: We won't drop the `secondaries` vec until we're done with the stack of node references
        let secondary_root: TaggedNodeRef<'trie, V, A> = unsafe{ core::mem::transmute(secondary_root) };

        //TODO! Dealing with hidden root path in a secondary factor is very nasty.  I'm going to punt
        // on handling this until we move this feature out of the experimental stage.
        //See "WARNING" in ProductZipper creation methods
        assert_eq!(partial_path.len(), 0);

        self.z.deregularize();
        self.z.push_node(secondary_root);
        self.factor_paths.push(self.depth());
    }
    /// Internal method to descend across the boundary between two factor zippers if the focus is on a value
    ///
    /// The ProductZipper's internal representation can be a bit tricky.  See the documentation on
    /// `product_zipper_test4` for more discussion.
    #[inline]
    fn ensure_descend_next_factor(&mut self) {
        if self.factor_paths.len() < self.secondaries.len() && self.z.child_count() == 0 && self.z.path_exists() {

            //We don't want to push the same factor on the stack twice
            if let Some(factor_path_len) = self.factor_paths.last() {
                if *factor_path_len == self.depth() {
                    return
                }
            }

            self.enroll_next_factor();
        }
    }
    /// Internal method to make sure `self.factor_paths` is correct after an ascend method
    #[inline]
    fn fix_after_ascend(&mut self) {
        while let Some(factor_path_start) = self.factor_paths.last() {
            if self.z.depth() < *factor_path_start {
                self.factor_paths.pop();
            } else {
                break
            }
        }
    }
}

impl<'trie, V: Clone + Send + Sync + Unpin + 'trie, A: Allocator + 'trie> ZipperMoving for ProductZipper<'_, 'trie, V, A> {
    #[inline]
    fn depth(&self) -> usize {
        self.z.depth()
    }
    #[inline]
    fn focus_byte(&self) -> Option<u8> {
        self.z.focus_byte()
    }
    fn reset(&mut self) {
        self.factor_paths.clear();
        self.z.reset()
    }
    fn val_count(&self) -> usize {
        debug_assert!(self.focus_factor() == self.factor_count() - 1);
        self.z.val_count()
    }
    fn descend_to_existing<K: AsRef<[u8]>>(&mut self, k: K) -> usize {
        let k = k.as_ref();
        let mut descended = 0;

        while descended < k.len() {
            let this_step = self.z.descend_to_existing(&k[descended..]);
            if this_step == 0 {
                break
            }
            descended += this_step;

            if self.has_next_factor() {
                if self.z.child_count() == 0 && self.factor_paths.last().map(|l| *l).unwrap_or(0) < self.depth() {
                    self.enroll_next_factor();
                }
            } else {
                break
            }
        }
        descended
    }
    fn descend_to<K: AsRef<[u8]>>(&mut self, k: K) {
        let k = k.as_ref();
        let descended = self.descend_to_existing(k);
        if descended != k.len() {
            self.z.descend_to(&k[descended..]);
        }
    }
    fn descend_to_check<K: AsRef<[u8]>>(&mut self, k: K) -> bool {
        let k = k.as_ref();
        let descended = self.descend_to_existing(k);
        if descended != k.len() {
            self.z.descend_to(&k[descended..]);
            return false
        }
        true
    }
    #[inline]
    fn descend_to_byte(&mut self, k: u8) {
        self.z.descend_to_byte(k);
        if self.z.child_count() == 0 {
            if self.has_next_factor() {
                if self.z.path_exists() {
                    debug_assert!(self.factor_paths.last().map(|l| *l).unwrap_or(0) < self.depth());
                    self.enroll_next_factor();
                    if self.z.node_key().len() > 0 {
                        self.z.regularize();
                    }
                }
            }
        }
    }
    #[inline]
    fn descend_to_existing_byte(&mut self, k: u8) -> bool {
        let descended = self.z.descend_to_existing_byte(k);
        if descended && self.z.child_count() == 0 {
            if self.has_next_factor() {
                debug_assert!(self.factor_paths.last().map(|l| *l).unwrap_or(0) < self.depth());
                self.enroll_next_factor();
                if self.z.node_key().len() > 0 {
                    self.z.regularize();
                }
            }
        }
        descended
    }
    fn descend_indexed_byte(&mut self, child_idx: usize) -> Option<u8> {
        let result = self.z.descend_indexed_byte(child_idx);
        self.ensure_descend_next_factor();
        result
    }
    fn descend_first_byte(&mut self) -> Option<u8> {
        let result = self.z.descend_first_byte();
        self.ensure_descend_next_factor();
        result
    }
    fn descend_until_observed<Obs: PathObserver>(&mut self, obs: &mut Obs) -> bool {
        let mut moved = false;
        while self.z.child_count() == 1 {
            moved |= self.z.descend_until_observed(&mut *obs);
            self.ensure_descend_next_factor();
            if self.z.is_val() {
                break;
            }
        }
        moved
    }
    fn to_next_sibling_byte(&mut self) -> Option<u8> {
        if self.depth() == 0 { return None }
        //Stepping sideways leaves a factor entered at this depth.
        if self.factor_paths.last().cloned() == Some(self.depth()) {
            self.factor_paths.pop();
            self.z.deregularize();
            self.z.regularize();
        }
        let moved = self.z.to_next_sibling_byte();
        self.ensure_descend_next_factor();
        moved
    }
    fn to_prev_sibling_byte(&mut self) -> Option<u8> {
        if self.depth() == 0 { return None }
        //Stepping sideways leaves a factor entered at this depth.
        if self.factor_paths.last().cloned() == Some(self.depth()) {
            self.factor_paths.pop();
            self.z.deregularize();
            self.z.regularize();
        }
        let moved = self.z.to_prev_sibling_byte();
        self.ensure_descend_next_factor();
        moved
    }
    fn ascend(&mut self, steps: usize) -> usize {
        let ascended = self.z.ascend(steps);
        self.fix_after_ascend();
        ascended
    }
    fn ascend_byte(&mut self) -> bool {
        let ascended = self.z.ascend_byte();
        self.fix_after_ascend();
        ascended
    }
    fn ascend_until(&mut self) -> usize {
        let ascended = self.z.ascend_until();
        self.fix_after_ascend();
        ascended
    }
    fn ascend_until_branch(&mut self) -> usize {
        let ascended = self.z.ascend_until_branch();
        self.fix_after_ascend();
        ascended
    }
}

impl<'trie, V: Clone + Send + Sync + Unpin + 'trie, A: Allocator + 'trie> ZipperPath for ProductZipper<'_, 'trie, V, A> {
    #[inline]
    fn path(&self) -> &[u8] {
        self.z.path()
    }
}

impl<'trie, V: Clone + Send + Sync + Unpin + 'trie, A: Allocator + 'trie> ZipperIteration for ProductZipper<'_, 'trie, V, A> { } //Use the default impl for all methods

impl<'trie, V: Clone + Send + Sync + Unpin + 'trie, A: Allocator + 'trie> ZipperValues<V> for ProductZipper<'_, 'trie, V, A> {
    fn val(&self) -> Option<&V> {
        unsafe{ self.z.get_val() }
    }
}

impl<'trie, V: Clone + Send + Sync + Unpin + 'trie, A: Allocator + 'trie> ZipperValuesAt<V> for ProductZipper<'_, 'trie, V, A> {
    /// The same as `descend_to(path)` then [`val`](ZipperValues::val), also across factor joints.
    fn val_at<K: AsRef<[u8]>>(&self, path: K) -> Option<&V> {
        let mut path = path.as_ref();
        if path.is_empty() {
            return self.val();
        }
        let (mut node, mut node_key, _) = self.z.borrow_raw_parts();
        let mut next_factor = self.factor_paths.len();
        loop {
            match walk_node_val_at::<true, _, _>(node, node_key, path) {
                NodeWalk::End(val) => return val,
                NodeWalk::Miss => return None,
                NodeWalk::Leaf(rem) => {
                    //If there is a secondary root value, the earlier factor's value takes
                    // precedence, as in `enroll_next_factor`
                    let secondary = self.secondaries.get(next_factor)?;
                    next_factor += 1;
                    (node, node_key, _) = secondary.borrow_raw_parts();
                    path = rem;
                }
            }
        }
    }
}

/// A [`witness`](ZipperReadOnlyConditionalValues::witness) type used by [`ProductZipper`]
pub struct ProductZipperWitness<V: Clone + Send + Sync, A: Allocator>((ReadZipperWitness<V, A>, Vec<TrieRefOwned<V, A>>));

impl<'factor_z, 'trie, V: Clone + Send + Sync + Unpin + 'trie, A: Allocator + 'trie> ZipperReadOnlyConditionalValues<'trie, V> for ProductZipper<'factor_z, 'trie, V, A> {
    type WitnessT = ProductZipperWitness<V, A>;
    fn witness<'w>(&self) -> Self::WitnessT {
        let primary_witness = self.z.witness();
        let secondary_witnesses = self.secondaries.iter().filter_map(|trie_ref| {
            match trie_ref {
                TrieRef::Owned(trie_ref) => Some(trie_ref.clone()),
                TrieRef::Borrowed(_) => None
            }
        }).collect();
        ProductZipperWitness((primary_witness, secondary_witnesses))
    }
    fn get_val_with_witness<'w>(&self, _witness: &'w Self::WitnessT) -> Option<&'w V> where 'trie: 'w {
        //SAFETY: We know the witnesses are keeping the nodes we're borrowing from alive
        unsafe{ self.z.get_val() }
    }
}

impl<'trie, V: Clone + Send + Sync + Unpin + 'trie, A: Allocator + 'trie> Zipper for ProductZipper<'_, 'trie, V, A> {
    #[inline]
    fn path_exists(&self) -> bool {
        self.z.path_exists()
    }
    fn is_val(&self) -> bool {
        self.z.is_val()
    }
    fn child_count(&self) -> usize {
        self.z.child_count()
    }
    fn child_mask(&self) -> ByteMask {
        self.z.child_mask()
    }
}

impl<V: Clone + Send + Sync + Unpin, A: Allocator> ZipperConcrete for ProductZipper<'_, '_, V, A> {
    //GOAT, this is a temporary fix to provide correctness at the expense of reporting sharing until
    // https://github.com/Adam-Vandervorst/PathMap/pull/136 gets sorted.
    fn shared_node_id(&self) -> Option<u64> {
        if self.factor_paths.len() == 0 {
            self.z.shared_node_id()
        } else {
            None
        }
    }
    //GOAT, this is a temporary fix to provide correctness at the expense of reporting sharing until
    // https://github.com/Adam-Vandervorst/PathMap/pull/136 gets sorted.
    fn is_shared(&self) -> bool {
        if self.factor_paths.len() == 0 {
            self.z.is_shared()
        } else {
            false
        }
    }
}

impl<'trie, V: Clone + Send + Sync + Unpin + 'trie, A: Allocator + 'trie> ZipperPathBuffer for ProductZipper<'_, 'trie, V, A> {
    unsafe fn origin_path_assert_len(&self, len: usize) -> &[u8] { unsafe{ self.z.origin_path_assert_len(len) } }
    fn prepare_buffers(&mut self) { self.z.prepare_buffers() }
    fn reserve_buffers(&mut self, path_len: usize, stack_depth: usize) { self.z.reserve_buffers(path_len, stack_depth) }
}

impl<'trie, V: Clone + Send + Sync + Unpin + 'trie, A: Allocator + 'trie> ZipperAbsolutePath for ProductZipper<'_, 'trie, V, A> {
    fn origin_path(&self) -> &[u8] { self.z.origin_path() }
    fn root_prefix_path(&self) -> &[u8] { self.z.root_prefix_path() }
}

/// A [Zipper] type that moves through a Cartesian product trie created by extending each path in a primary
/// trie with the root of the next secondardary trie, doing it recursively for all provided tries
///
/// Compared to [ProductZipper], this is a generic virtual zipper that works without
/// inspecting the inner workings of primary and secondary zippers.  `ProductZipperG` is more general,
/// while `ProductZipper` is faster in situations where it can be used.
///
/// NOTE: In the future, this generic type will be renamed to `ProductZipper`, and the existing
/// [ProductZipper] will be renamed something else or removed entirely.
pub struct ProductZipperG<'trie, PrimaryZ, SecondaryZ, V>
    where
        V: Clone + Send + Sync,
{
    factor_paths: Vec<usize>,
    primary: PrimaryZ,
    secondary: Vec<SecondaryZ>,
    _marker: core::marker::PhantomData<&'trie V>
}

impl<'trie, PrimaryZ, SecondaryZ, V> ProductZipperG<'trie, PrimaryZ, SecondaryZ, V>
    where
        V: Clone + Send + Sync,
        PrimaryZ: ZipperMoving,
        SecondaryZ: ZipperMoving,
{
    /// Creates a new `ProductZipper` from the provided zippers
    pub fn new<ZipperList>(primary: PrimaryZ, other_zippers: ZipperList) -> Self
        where
            ZipperList: IntoIterator<Item=SecondaryZ>,
            PrimaryZ: ZipperValues<V>,
            SecondaryZ: ZipperValues<V>,
    {
        Self {
            factor_paths: Vec::new(),
            primary,
            secondary: other_zippers.into_iter().collect(),
            _marker: core::marker::PhantomData,
        }
    }

    /// Actual focus factor calculation.
    /// Returns a valid index into `self.factor_paths`, truncating to parents if requested.
    fn factor_idx(&self, truncate_up: bool) -> Option<usize> {
        let len = self.depth();
        let mut factor = self.factor_paths.len().checked_sub(1)?;
        while truncate_up && self.factor_paths[factor] == len {
            factor = factor.checked_sub(1)?;
        }
        Some(factor)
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
            exited = true;
        }
        exited
    }

    /// Enter factors at current location if we're on the end of the factor's path
    fn enter_factors(&mut self) -> bool {
        let len = self.depth();
        // enter the next factor if we can
        let mut entered = false;
        if self.factor_paths.len() < self.secondary.len() && self.is_path_end() {
            self.factor_paths.push(len);
            entered = true;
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

impl<'trie, PrimaryZ, SecondaryZ, V> ZipperAbsolutePath
    for ProductZipperG<'trie, PrimaryZ, SecondaryZ, V>
    where
        V: Clone + Send + Sync,
        PrimaryZ: ZipperAbsolutePath,
        SecondaryZ: ZipperMoving + ZipperPath,
{
    fn origin_path(&self) -> &[u8] { self.primary.origin_path() }
    fn root_prefix_path(&self) -> &[u8] { self.primary.root_prefix_path() }
}

impl<'trie, PrimaryZ, SecondaryZ, V> ZipperConcrete
    for ProductZipperG<'trie, PrimaryZ, SecondaryZ, V>
    where
        V: Clone + Send + Sync,
        PrimaryZ: ZipperMoving + ZipperPath + ZipperConcrete,
        SecondaryZ: ZipperMoving + ZipperPath + ZipperConcrete,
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

impl<'trie, PrimaryZ, SecondaryZ, V> ZipperPathBuffer
    for ProductZipperG<'trie, PrimaryZ, SecondaryZ, V>
    where
        V: Clone + Send + Sync,
        PrimaryZ: ZipperMoving + ZipperPath + ZipperPathBuffer,
        SecondaryZ: ZipperMoving + ZipperPath + ZipperPathBuffer,
{
    unsafe fn origin_path_assert_len(&self, len: usize) -> &[u8] { unsafe{ self.primary.origin_path_assert_len(len) } }
    fn prepare_buffers(&mut self) { self.primary.prepare_buffers() }
    fn reserve_buffers(&mut self, path_len: usize, stack_depth: usize) { self.primary.reserve_buffers(path_len, stack_depth) }
}

impl<'trie, PrimaryZ, SecondaryZ, V> ZipperValues<V>
    for ProductZipperG<'trie, PrimaryZ, SecondaryZ, V>
    where
        V: Clone + Send + Sync,
        PrimaryZ: ZipperMoving + ZipperPath + ZipperValues<V>,
        SecondaryZ: ZipperMoving + ZipperPath + ZipperValues<V>,
{
    fn val(&self) -> Option<&V> {
        if let Some(idx) = self.factor_idx(true) {
            self.secondary[idx].val()
        } else {
            self.primary.val()
        }
    }
}

/// Where `descend_to(path)` would end, as `(factor, path)`: the factor whose value the focus there
/// shows (`None` for the primary) and the path from that factor zipper's current position.  `None`
/// if `path` does not exist.  Internal to the `val_at` impls of [ProductZipperG].
type ValAtTarget<'p> = Option<(Option<usize>, &'p [u8])>;

impl<'trie, PrimaryZ, SecondaryZ, V> ProductZipperG<'trie, PrimaryZ, SecondaryZ, V>
    where
        V: Clone + Send + Sync,
        PrimaryZ: ZipperMoving + ZipperForking<V>,
        SecondaryZ: ZipperMoving + ZipperForking<V>,
{
    /// Internal.  Replays `descend_to_existing` along `path` on zippers forked from the factors,
    /// leaving the factors themselves alone, and says which factor holds the location it ends at
    ///
    /// The factor whose zipper is at the focus is `factor_idx(false)` (a factor entered at the focus
    /// sits at its root); every factor after it is at its root.  As in `descend_to_existing`, the walk
    /// enters the next factor wherever it stands on a leaf, and a location's value is the one of the
    /// factor it was reached in, not of a factor entered there.
    fn val_at_target<'p>(&self, path: &'p [u8]) -> ValAtTarget<'p> {
        let mut factor = self.factor_idx(false);
        let mut entered = self.factor_paths.len();
        //A fork is `None` where the zipper's focus doesn't exist, so nothing below it does either
        let fork = |factor: Option<usize>| match factor {
            Some(idx) => self.secondary[idx].fork_read_zipper().map(Probe::Secondary),
            None => self.primary.fork_read_zipper().map(Probe::Primary),
        };
        let mut probe = fork(factor)?;
        //Where in `path` the current factor's zipper stood when the walk took it up
        let mut factor_start = 0;
        //The factor that consumed the last byte, and where it started
        let mut last = (factor, 0);
        let mut pos = 0;
        while pos < path.len() {
            if entered < self.secondary.len() && probe.child_count() == 0 && probe.path_exists() {
                factor = Some(entered);
                entered += 1;
                factor_start = pos;
                probe = fork(factor)?;
            }
            let good = probe.descend_to_existing(&path[pos..]);
            if good == 0 {
                //`descend_to` then enters at most one more factor, and takes the rest of the path
                // into that factor's zipper whether it exists there or not (an empty factor is
                // only passed through this way).  The factor's own `val_at` says what is there
                if entered < self.secondary.len() && probe.child_count() == 0 && probe.path_exists() {
                    factor = Some(entered);
                    factor_start = pos;
                }
                return Some((factor, &path[factor_start..]))
            }
            pos += good;
            last = (factor, factor_start);
        }
        Some((last.0, &path[last.1..]))
    }
}

/// A read zipper forked from the primary or from a secondary factor, for
/// [ProductZipperG::val_at_target]
enum Probe<P, S> {
    Primary(P),
    Secondary(S),
}

impl<P: ZipperMoving, S: ZipperMoving> Probe<P, S> {
    fn child_count(&self) -> usize {
        match self { Self::Primary(z) => z.child_count(), Self::Secondary(z) => z.child_count() }
    }
    fn path_exists(&self) -> bool {
        match self { Self::Primary(z) => z.path_exists(), Self::Secondary(z) => z.path_exists() }
    }
    fn descend_to_existing(&mut self, path: &[u8]) -> usize {
        match self { Self::Primary(z) => z.descend_to_existing(path), Self::Secondary(z) => z.descend_to_existing(path) }
    }
}

impl<'trie, PrimaryZ, SecondaryZ, V> ZipperValuesAt<V>
    for ProductZipperG<'trie, PrimaryZ, SecondaryZ, V>
    where
        V: Clone + Send + Sync,
        PrimaryZ: ZipperMoving + ZipperPath + ZipperValuesAt<V> + ZipperForking<V>,
        SecondaryZ: ZipperMoving + ZipperPath + ZipperValuesAt<V> + ZipperForking<V>,
{
    /// The same as `descend_to(path)` then [`val`](ZipperValues::val), also across factor joints
    fn val_at<K: AsRef<[u8]>>(&self, path: K) -> Option<&V> {
        let path = path.as_ref();
        if path.is_empty() {
            return self.val()
        }
        //A value inside the focus's factor is the answer: a descent only enters the next factor at
        // a leaf, and a leaf has nothing below it for `path` to continue into
        let here = match self.factor_idx(false) {
            Some(idx) => self.secondary[idx].val_at(path),
            None => self.primary.val_at(path),
        };
        if here.is_some() || self.factor_paths.len() >= self.secondary.len() {
            return here
        }
        match self.val_at_target(path)? {
            (Some(idx), rest) => self.secondary[idx].val_at(rest),
            (None, rest) => self.primary.val_at(rest),
        }
    }
}

impl<'trie, PrimaryZ, SecondaryZ, V> ZipperReadOnlyValues<'trie, V>
    for ProductZipperG<'trie, PrimaryZ, SecondaryZ, V>
    where
        V: Clone + Send + Sync,
        PrimaryZ: ZipperMoving + ZipperPath + ZipperReadOnlyValues<'trie, V> + ZipperForking<V>,
        SecondaryZ: ZipperMoving + ZipperPath + ZipperReadOnlyValues<'trie, V> + ZipperForking<V>,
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
        //See `val_at`
        let here = match self.factor_idx(false) {
            Some(idx) => self.secondary[idx].get_val_at(path),
            None => self.primary.get_val_at(path),
        };
        if here.is_some() || self.factor_paths.len() >= self.secondary.len() {
            return here
        }
        match self.val_at_target(path)? {
            (Some(idx), rest) => self.secondary[idx].get_val_at(rest),
            (None, rest) => self.primary.get_val_at(rest),
        }
    }
}

impl<'trie, PrimaryZ, SecondaryZ, V> ZipperReadOnlyConditionalValues<'trie, V>
    for ProductZipperG<'trie, PrimaryZ, SecondaryZ, V>
    where
        V: Clone + Send + Sync,
        PrimaryZ: ZipperMoving + ZipperPath + ZipperReadOnlyConditionalValues<'trie, V>,
        SecondaryZ: ZipperMoving + ZipperPath + ZipperReadOnlyConditionalValues<'trie, V>,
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

impl<'trie, PrimaryZ, SecondaryZ, V> Zipper for ProductZipperG<'trie, PrimaryZ, SecondaryZ, V>
    where
        V: Clone + Send + Sync,
        PrimaryZ: ZipperMoving + Zipper,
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

impl<'trie, PrimaryZ, SecondaryZ, V> ZipperMoving for ProductZipperG<'trie, PrimaryZ, SecondaryZ, V>
    where
        V: Clone + Send + Sync,
        PrimaryZ: ZipperMoving,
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
        for secondary in &mut self.secondary {
            secondary.reset();
        }
        self.primary.reset();
    }
    #[inline]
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

impl<'trie, PrimaryZ, SecondaryZ, V> ZipperPath for ProductZipperG<'trie, PrimaryZ, SecondaryZ, V>
    where
        V: Clone + Send + Sync,
        PrimaryZ: ZipperMoving + ZipperPath,
        SecondaryZ: ZipperMoving + ZipperPath,
{
    #[inline]
    fn path(&self) -> &[u8] {
        self.primary.path()
    }
}

impl<'trie, PrimaryZ, SecondaryZ, V> ZipperIteration
for ProductZipperG<'trie, PrimaryZ, SecondaryZ, V>
    where
        V: Clone + Send + Sync,
        PrimaryZ: ZipperIteration,
        SecondaryZ: ZipperIteration,
{ } //Use the default impl for all methods

impl_zipper_debug!(
    impl<V: Clone + Send + Sync + Unpin, PrimaryZ, SecondaryZ> core::fmt::Debug for ProductZipperG<'_, PrimaryZ, SecondaryZ, V>
        where PrimaryZ: ZipperAbsolutePath, SecondaryZ: ZipperAbsolutePath
);

/// Implemented on both [ProductZipper] types to provide abstraction across them
pub trait ZipperProduct : ZipperMoving + Zipper + ZipperAbsolutePath + ZipperIteration {
    /// Returns the number of factors composing the `ProductZipper`
    ///
    /// The minimum returned value will be 1 because the primary factor is counted.
    fn factor_count(&self) -> usize;

    /// Returns the index of the factor containing the `ProductZipper` focus
    ///
    /// Returns `0` if the focus is in the primary factor.  The returned value will always be
    /// `zipper.focus_factor() < zipper.factor_count()`.
    fn focus_factor(&self) -> usize;

    /// Returns a slice of the path indices that represent the end-points of the portion of the path from each
    /// factor
    ///
    /// The first [`focus_factor`](ZipperProduct::focus_factor) indices are the end-points of the factors
    /// before the one containing the current focus, which is not included.  When the focus is itself the
    /// end-point of its factor, the zipper has already entered the next factor there, and the slice has
    /// one more index, equal to the length of [path](ZipperPath::path).
    ///
    /// Indices will be offsets into the buffer returned by [path](ZipperPath::path).  To get an offset into
    /// [origin_path](ZipperAbsolutePath::origin_path), add the length of the prefix path from
    /// [root_prefix_path](ZipperAbsolutePath::root_prefix_path).
    fn path_indices(&self) -> &[usize];
}

impl<'trie, V: Clone + Send + Sync + Unpin, A: Allocator> ZipperProduct for ProductZipper<'_, 'trie, V, A> {
    fn factor_count(&self) -> usize {
        self.secondaries.len() + 1
    }
    fn focus_factor(&self) -> usize {
        match self.factor_paths.last() {
            Some(factor_path_len) => {
                let factor_idx = self.factor_paths.len();
                if *factor_path_len < self.depth() {
                    factor_idx
                } else {
                    factor_idx - 1
                }
            },
            None => 0
        }
    }
    fn path_indices(&self) -> &[usize] {
        &self.factor_paths
    }
}

impl <'trie, PZ, SZ, V: crate::TrieValue> ZipperProduct for ProductZipperG<'trie, PZ, SZ, V> where
    PZ : ZipperMoving + Zipper + ZipperAbsolutePath + ZipperIteration,
    SZ : ZipperMoving + Zipper + ZipperAbsolutePath + ZipperIteration {
    fn focus_factor(&self) -> usize {
        self.factor_idx(true).map_or(0, |x| x + 1)
    }
    fn factor_count(&self) -> usize {
        self.secondary.len() + 1
    }
    fn path_indices(&self) -> &[usize] {
        &self.factor_paths
    }
}

/// A simple wrapper that lifts a Zipper into a single-factor product zipper
pub struct OneFactor<Z> {
    z: Z
}

impl <Z : ZipperMoving + Zipper + ZipperAbsolutePath + ZipperIteration> OneFactor<Z> {
    pub fn new(z: Z) -> Self {
        OneFactor{ z }
    }
}

impl <Z : ZipperMoving + Zipper + ZipperAbsolutePath + ZipperIteration> ZipperProduct for OneFactor<Z> {
    fn focus_factor(&self) -> usize {
        0
    }
    fn factor_count(&self) -> usize {
        1
    }
    fn path_indices(&self) -> &[usize] {
        &[]
    }
}

impl <Z : Zipper> Zipper for OneFactor<Z> { zipper_impl_lens!(Zipper self => self.z); }
impl <Z : ZipperAbsolutePath> ZipperAbsolutePath for OneFactor<Z> { zipper_impl_lens!(ZipperAbsolutePath self => self.z); }
impl <Z : ZipperMoving> ZipperMoving for OneFactor<Z> { zipper_impl_lens!(ZipperMoving self => self.z); }
impl <Z : ZipperMoving + ZipperPath> ZipperPath for OneFactor<Z> { zipper_impl_lens!(ZipperPath self => self.z); }
impl <Z : ZipperIteration> ZipperIteration for OneFactor<Z> { zipper_impl_lens!(ZipperIteration self => self.z); }
impl <V, Z : ZipperValues<V>> ZipperValues<V> for OneFactor<Z> { zipper_impl_lens!(ZipperValues self => self.z); }
impl <V, Z : ZipperValuesAt<V>> ZipperValuesAt<V> for OneFactor<Z> { zipper_impl_lens!(ZipperValuesAt self => self.z); }
impl <V, Z : ZipperForking<V>> ZipperForking<V> for OneFactor<Z> { type ReadZipperT<'a> = Z::ReadZipperT<'a> where Z: 'a; zipper_impl_lens!(ZipperForking self => self.z); }
impl <V: Clone + Send + Sync, A: Allocator, Z : ZipperSubtries<V, A>> ZipperSubtries<V, A> for OneFactor<Z> { zipper_impl_lens!(ZipperSubtries self => self.z); }
impl <V: Clone + Send + Sync, A: Allocator, Z : ZipperInfallibleSubtries<V, A>> ZipperInfallibleSubtries<V, A> for OneFactor<Z> { zipper_impl_lens!(ZipperInfallibleSubtries self => self.z); }
impl<'a, V: Clone + Send + Sync, Z> ZipperReadOnlyValues<'a, V> for OneFactor<Z> where Z: ZipperReadOnlyValues<'a, V>, Self: ZipperValues<V> { zipper_impl_lens!(ZipperReadOnlyValues self => self.z); }
impl<'a, V: Clone + Send + Sync, Z> ZipperReadOnlyConditionalValues<'a, V> for OneFactor<Z> where Z: ZipperReadOnlyConditionalValues<'a, V>, Self: ZipperValues<V> { type WitnessT = Z::WitnessT; zipper_impl_lens!(ZipperReadOnlyConditionalValues self => self.z); }
impl<'a, V, Z> ZipperReadOnlyIteration<'a, V> for OneFactor<Z> where Z: ZipperReadOnlyIteration<'a, V>, Self: ZipperReadOnlyValues<'a, V> + ZipperIteration { zipper_impl_lens!(ZipperReadOnlyIteration self => self.z); }
impl<'a, V, Z> ZipperReadOnlyConditionalIteration<'a, V> for OneFactor<Z> where Z: ZipperReadOnlyConditionalIteration<'a, V>, Self: ZipperReadOnlyConditionalValues<'a, V, WitnessT = Z::WitnessT> + ZipperIteration { zipper_impl_lens!(ZipperReadOnlyConditionalIteration self => self.z); }
impl<'a, V: Clone + Send + Sync + 'a, Z, A: Allocator + 'a> ZipperReadOnlySubtries<'a, V, A> for OneFactor<Z> where Z: ZipperReadOnlySubtries<'a, V, A>, Self: ZipperReadOnlyPriv<'a, V, A> + ZipperSubtries<V, A> { zipper_impl_lens!(ZipperReadOnlySubtries self => self.z); }
impl<Z> ZipperConcrete for OneFactor<Z> where Z: ZipperConcrete { zipper_impl_lens!(ZipperConcrete self => self.z); }
impl<Z> ZipperPathBuffer for OneFactor<Z> where Z: ZipperPathBuffer { zipper_impl_lens!(ZipperPathBuffer self => self.z); }


#[cfg(test)]
mod tests {
    use fast_slice_utils::find_prefix_overlap;
    use crate::utils::ByteMask;
    use crate::zipper::*;
    use crate::PathMap;
    use crate::morphisms::Catamorphism;

    macro_rules! impl_product_zipper_tests {
        ($mod:ident, $ProductZipper:ident, $convert:ident) => {
            impl_product_zipper_tests!($mod, $ProductZipper, $convert, read_zipper);
        };
        ($mod:ident, $ProductZipper:ident, $convert:ident, $read_zipper_u64:ident) => {
            // --- START OF MACRO GENERATED MOD ---
            pub mod $mod {
                use super::*;
    #[test]
    fn does_not_enter_factor_at_nonexistent_path() {
        let primary = PathMap::from_iter([(b"a".as_slice(), ())]);
        let secondary = PathMap::from_iter([(b"b".as_slice(), ())]);
        $convert!(primary);
        $convert!(secondary);
        let mut pz = $ProductZipper::new(primary.read_zipper(), [secondary.read_zipper()]);

        pz.descend_to(b"x");
        assert!(!pz.path_exists());
        assert_eq!(pz.child_count(), 0);
        assert_eq!(pz.descend_first_byte(), None);
        assert_eq!(pz.path(), b"x");
        assert!(!pz.path_exists());
        assert_eq!(pz.focus_factor(), 0);
        assert!(pz.path_indices().is_empty());
    }

    /// k-path walks stay within the requested depth, including with a primary rooted at a
    /// missing path or at a leaf.
    #[test]
    fn k_path_walk_from_the_root() {
        let mut a = PathMap::<()>::new();
        for p in [&[2u8, 2, 0, 0][..], &[0xe7]] { a.set_val_at(p, ()); }
        let b = a.clone();
        $convert!(a);
        $convert!(b);
        for root in [&[0xaau8, 0x77][..], &[0xe7u8][..], &[][..]] {
            for k in 1..4 {
                let mut z = $ProductZipper::new(a.read_zipper_at_path(root), [b.read_zipper()]);
                let mut paths = vec![];
                if z.descend_first_k_path(k) {
                    paths.push(z.path().to_vec());
                    while paths.len() < 64 && z.to_next_k_path(k) { paths.push(z.path().to_vec()); }
                }
                assert_eq!(z.path(), &[] as &[u8], "{root:?} k={k}");
                assert!(paths.iter().all(|p| p.len() == k), "{root:?} k={k}: {paths:?}");
                if root == &[0xaau8, 0x77][..] {
                    assert!(paths.is_empty(), "a missing primary has no paths: {paths:?}");
                }
            }
        }
    }

    /// Builds a path long enough to span several trie nodes, so a `descend_until` over it is
    /// reported to a [PathObserver] as several separate segments
    fn long_path(len: usize) -> Vec<u8> {
        (0..len).map(|i| b'a' + (i % 26) as u8).collect()
    }

    /// `descend_until` through a secondary factor must leave the product zipper exactly where an
    /// equivalent `descend_to` would, including when the secondary's descent spans several nodes
    /// and is therefore reported in multiple segments.
    #[test]
    fn product_zipper_descend_until_multi_segment_secondary() {
        for secondary_len in [1usize, 3, 40, 200, 500] {
            let secondary_path = long_path(secondary_len);
            let l = PathMap::from_iter([(b"X".as_slice(), ())]);
            let r = PathMap::from_iter([(secondary_path.as_slice(), ())]);
            $convert!(l);
            $convert!(r);

            //Descend into the secondary factor with `descend_until`
            let mut pz = $ProductZipper::new(l.read_zipper(), [r.read_zipper()]);
            pz.descend_to(b"X");
            let moved = pz.descend_until();

            //An independent zipper walked to the same place with `descend_to`
            let mut expected = $ProductZipper::new(l.read_zipper(), [r.read_zipper()]);
            expected.descend_to(b"X");
            expected.descend_to(&secondary_path);

            assert_eq!(moved, true, "len={secondary_len}: should have descended");
            assert_eq!(pz.path(), expected.path(), "len={secondary_len}: path mismatch");
            assert_eq!(pz.path_exists(), expected.path_exists(), "len={secondary_len}: path_exists mismatch");
            assert_eq!(pz.val(), expected.val(), "len={secondary_len}: val mismatch");
            assert_eq!(pz.child_count(), expected.child_count(), "len={secondary_len}: child_count mismatch");
            assert_eq!(pz.child_mask(), expected.child_mask(), "len={secondary_len}: child_mask mismatch");
        }
    }

    /// The observer passed to `descend_until_observed` must receive exactly the bytes the focus moved over,
    /// no matter how many segments the underlying descent was reported in
    #[test]
    fn product_zipper_descend_until_observer_matches_movement() {
        for secondary_len in [1usize, 3, 40, 200, 500] {
            let secondary_path = long_path(secondary_len);
            let l = PathMap::from_iter([(b"X".as_slice(), ())]);
            let r = PathMap::from_iter([(secondary_path.as_slice(), ())]);
            $convert!(l);
            $convert!(r);

            let mut pz = $ProductZipper::new(l.read_zipper(), [r.read_zipper()]);
            pz.descend_to(b"X");
            let before = pz.path().to_vec();

            let mut observed = Vec::new();
            pz.descend_until_observed(&mut observed);

            let mut expected_observed = pz.path().to_vec();
            expected_observed.drain(..before.len());
            assert_eq!(observed, expected_observed,
                "len={secondary_len}: observer must report exactly the bytes descended");
        }
    }

    /// Repeated `descend_until` calls that cross from the primary into a secondary, and onward
    /// into a third factor, must agree with a zipper descended directly to the same path
    #[test]
    fn product_zipper_descend_until_across_factors() {
        let mid = long_path(120);
        let tail = long_path(90);
        let l = PathMap::from_iter([(b"X".as_slice(), ())]);
        let r = PathMap::from_iter([(mid.as_slice(), ())]);
        let e = PathMap::from_iter([(tail.as_slice(), ())]);
        $convert!(l);
        $convert!(r);
        $convert!(e);

        let mut pz = $ProductZipper::new(l.read_zipper(), [r.read_zipper(), e.read_zipper()]);
        //Drive the whole product path using only `descend_until`
        while pz.descend_until() {}

        let mut full = b"X".to_vec();
        full.extend_from_slice(&mid);
        full.extend_from_slice(&tail);

        let mut expected = $ProductZipper::new(l.read_zipper(), [r.read_zipper(), e.read_zipper()]);
        expected.descend_to(&full);

        assert_eq!(pz.path(), expected.path(), "path mismatch after crossing factors");
        assert_eq!(pz.path_exists(), expected.path_exists());
        assert_eq!(pz.val(), expected.val());
        assert_eq!(pz.child_count(), expected.child_count());
    }

    /// Tests a very simple two-level product zipper
    #[test]
    fn product_zipper_test1() {
        let keys = [b"AAa", b"AAb", b"AAc"];
        let keys2 = [b"DDd", b"EEe", b"FFf"];
        let map = PathMap::from_iter(keys.into_iter().enumerate().map(|(i, v)| (v, i as u64)));
        let map2 = PathMap::from_iter(keys2.into_iter().enumerate().map(|(i, v)| (v, (i + 1000) as u64)));
        $convert!(*map);
        $convert!(*map2);

        let rz = map.$read_zipper_u64();
        let mut pz = $ProductZipper::new(rz, [map2.$read_zipper_u64()]);

        //Descend within the first factor
        pz.descend_to(b"AA");
        assert!(pz.path_exists());
        assert_eq!(pz.path(), b"AA");
        assert_eq!(pz.val(), None);
        assert_eq!(pz.child_count(), 3);
        pz.descend_to(b"a");
        assert!(pz.path_exists());
        assert_eq!(pz.path(), b"AAa");
        assert_eq!(pz.val(), Some(&0));
        assert_eq!(pz.child_count(), 3);

        //Step to the next factor
        pz.descend_to(b"DD");
        assert!(pz.path_exists());
        assert_eq!(pz.path(), b"AAaDD");
        assert_eq!(pz.val(), None);
        assert_eq!(pz.child_count(), 1);
        pz.descend_to(b"d");
        assert!(pz.path_exists());
        assert_eq!(pz.path(), b"AAaDDd");
        assert_eq!(pz.val(), Some(&1000));
        assert_eq!(pz.child_count(), 0);
        pz.descend_to(b"GGg");
        assert!(!pz.path_exists());
        assert_eq!(pz.path(), b"AAaDDdGGg");
        assert_eq!(pz.val(), None);
        assert_eq!(pz.child_count(), 0);

        //Test Reset, if the zipper was in another factor
        pz.reset();
        assert_eq!(pz.path(), b"");
        pz.descend_to(b"AA");
        assert!(pz.path_exists());
        assert_eq!(pz.path(), b"AA");
        assert_eq!(pz.val(), None);
        assert_eq!(pz.child_count(), 3);

        //Try to descend to a non-existent path that would be within the first factor
        pz.descend_to(b"aBBb");
        assert!(!pz.path_exists());
        assert_eq!(pz.path(), b"AAaBBb");
        assert_eq!(pz.val(), None);
        assert_eq!(pz.child_count(), 0);

        //Now descend to the second factor in one jump
        pz.reset();
        pz.descend_to(b"AAaDD");
        assert!(pz.path_exists());
        assert_eq!(pz.path(), b"AAaDD");
        assert_eq!(pz.val(), None);
        assert_eq!(pz.child_count(), 1);
        pz.reset();
        pz.descend_to(b"AAaDDd");
        assert!(pz.path_exists());
        assert_eq!(pz.path(), b"AAaDDd");
        assert_eq!(pz.val(), Some(&1000));
        assert_eq!(pz.child_count(), 0);
        pz.descend_to(b"GG");
        assert!(!pz.path_exists());
        assert_eq!(pz.path(), b"AAaDDdGG");
        assert_eq!(pz.val(), None);
        assert_eq!(pz.child_count(), 0);

        //Make sure we can ascend out of a secondary factor; in this sub-test we'll hit the path middles
        assert_eq!(pz.ascend(1), 1);
        assert_eq!(pz.val(), None);
        assert_eq!(pz.path(), b"AAaDDdG");
        assert_eq!(pz.child_count(), 0);
        assert_eq!(pz.ascend(3), 3);
        assert_eq!(pz.path(), b"AAaD");
        assert_eq!(pz.val(), None);
        assert_eq!(pz.child_count(), 1);
        assert_eq!(pz.ascend(2), 2);
        assert_eq!(pz.path(), b"AA");
        assert_eq!(pz.val(), None);
        assert_eq!(pz.child_count(), 3);
        assert!(pz.ascend(3) < 3);
        assert_eq!(pz.path(), b"");
        assert_eq!(pz.val(), None);
        assert_eq!(pz.child_count(), 1);
        assert!(pz.at_root());

        pz.descend_to(b"AAaDDdGG");
        assert!(!pz.path_exists());
        assert_eq!(pz.path(), b"AAaDDdGG");
        assert_eq!(pz.val(), None);
        assert_eq!(pz.child_count(), 0);

        //Now try to hit the path transition points
        assert_eq!(pz.ascend(2), 2);
        assert_eq!(pz.path(), b"AAaDDd");
        assert_eq!(pz.val(), Some(&1000));
        assert_eq!(pz.child_count(), 0);
        assert_eq!(pz.ascend(3), 3);
        assert_eq!(pz.path(), b"AAa");
        assert_eq!(pz.val(), Some(&0));
        assert_eq!(pz.child_count(), 3);
        assert_eq!(pz.ascend(3), 3);
        assert_eq!(pz.path(), b"");
        assert_eq!(pz.val(), None);
        assert_eq!(pz.child_count(), 1);
        assert!(pz.at_root());
    }

    /// Tests a 3-level product zipper, with a catamorphism, and no funny-business in the tries
    ///
    ///TODO: Port this test away from the deprecated `SplitCata` / `SplitCataJumping` API
    #[test]
    fn product_zipper_test2() {
        let lpaths = ["abcdefghijklmnopqrstuvwxyz".as_bytes(), "arrow".as_bytes(), "x".as_bytes()];
        let rpaths = ["ABCDEFGHIJKLMNOPQRSTUVWXYZ".as_bytes(), "a".as_bytes(), "bow".as_bytes()];
        let epaths = ["foo".as_bytes(), "pho".as_bytes()];
        let l = PathMap::from_iter(lpaths.iter().map(|x| (x, ())));
        let r = PathMap::from_iter(rpaths.iter().map(|x| (x, ())));
        let e = PathMap::from_iter(epaths.iter().map(|x| (x, ())));
        $convert!(l);
        $convert!(r);
        $convert!(e);
        let p = $ProductZipper::new(l.read_zipper(), [r.read_zipper(), e.read_zipper()]);

        let mut map_cnt = 0;
        let mut collapse_cnt = 0;
        #[allow(deprecated)]
        p.into_cata_side_effect(crate::morphisms::SplitCata::new(
            |_, _p| {
                // println!("Map  {}", String::from_utf8_lossy(_p));
                map_cnt += 1;
            },
            |_, _, _p| {
                // println!("Col *{}", String::from_utf8_lossy(_p));
                collapse_cnt += 1
            },
            |_, _, _| ()));

        // println!("{map_cnt} {collapse_cnt}");
        assert_eq!(map_cnt, 18);
        assert_eq!(collapse_cnt, 12);
    }

    /// Same as `product_zipper_test2` but with tries that contain values along the paths
    ///
    ///TODO: Port this test away from the deprecated `SplitCata` / `SplitCataJumping` API
    #[test]
    fn product_zipper_test3() {
        let lpaths = ["abcdefghijklmnopqrstuvwxyz".as_bytes(), "arrow".as_bytes(), "x".as_bytes(), "arr".as_bytes()];
        let rpaths = ["ABCDEFGHIJKLMNOPQRSTUVWXYZ".as_bytes(), "a".as_bytes(), "bow".as_bytes(), "bo".as_bytes()];
        let epaths = ["foo".as_bytes(), "pho".as_bytes(), "f".as_bytes()];
        let l = PathMap::from_iter(lpaths.iter().map(|x| (x, ())));
        let r = PathMap::from_iter(rpaths.iter().map(|x| (x, ())));
        let e = PathMap::from_iter(epaths.iter().map(|x| (x, ())));
        $convert!(l);
        $convert!(r);
        $convert!(e);
        let p = $ProductZipper::new(l.read_zipper(), [r.read_zipper(), e.read_zipper()]);

        let mut map_cnt = 0;
        let mut collapse_cnt = 0;
        #[allow(deprecated)]
        p.into_cata_side_effect(crate::morphisms::SplitCata::new(
            |_, _p| {
                // println!("Map  {}", String::from_utf8_lossy(_p));
                map_cnt += 1;
            },
            |_, _, _p| {
                // println!("Col *{}", String::from_utf8_lossy(_p));
                collapse_cnt += 1
            },
            |_, _, _| ()));

        // println!("{map_cnt} {collapse_cnt}");
        assert_eq!(map_cnt, 18);
        assert_eq!(collapse_cnt, 25);
    }

    /// Narrows in on some tricky behavior surrounding values at factor transitions.  The issue is that the
    /// same path can be represented with more than one regularized form.  In the test below, the path:
    /// `abcdefghijklmnopqrstuvwxyzbo` falls on the transition point (value) in the second factor, signaling
    /// a step to the third factor.
    ///
    /// However, the regularization behavior means that the zipper's `focus_node` will be regularized to point
    /// to the 'w' in "bow".  This doesn't actually represent the 'w', but rather represents "the node that
    /// follows 'o', which just happens to be 'w'".  On ascent, however, the `focus_node` will be the base
    /// of the third factor, e.g. the {'f', 'p'} node.
    ///
    /// These are both valid configurations for the zipper and the user-facing methods should behave the same
    /// regardless of the config.
    ///
    /// NOTE: This logic is the same regardless of node type, but using `all_dense_nodes` will shake out any
    /// problems more aggressively.
    #[test]
    fn product_zipper_test4() {
        let lpaths = ["abcdefghijklmnopqrstuvwxyz".as_bytes(), "arrow".as_bytes(), "x".as_bytes(), "arr".as_bytes()];
        let rpaths = ["ABCDEFGHIJKLMNOPQRSTUVWXYZ".as_bytes(), "a".as_bytes(), "bow".as_bytes(), "bo".as_bytes()];
        let epaths = ["foo".as_bytes(), "pho".as_bytes(), "f".as_bytes()];
        let l = PathMap::from_iter(lpaths.iter().map(|x| (x, ())));
        let r = PathMap::from_iter(rpaths.iter().map(|x| (x, ())));
        let e = PathMap::from_iter(epaths.iter().map(|x| (x, ())));
        $convert!(l);
        $convert!(r);
        $convert!(e);
        let mut p = $ProductZipper::new(l.read_zipper(), [r.read_zipper(), e.read_zipper()]);

        p.descend_to("abcdefghijklmnopqrstuvwxyzbow");
        assert!(p.is_val());
        assert_eq!(p.child_count(), 2);
        assert_eq!(p.child_mask(), ByteMask::from_iter([b'p', b'f']));

        p.descend_first_byte();
        p.ascend_byte();
        assert!(p.is_val());
        assert_eq!(p.child_count(), 2);
        assert_eq!(p.child_mask(), ByteMask::from_iter([b'p', b'f']));
    }

    #[test]
    fn product_zipper_test5() {
        let lpaths = ["abcdefghijklmnopqrstuvwxyz".as_bytes(), "arrow".as_bytes(), "x".as_bytes(), "arr".as_bytes()];
        let rpaths = ["ABCDEFGHIJKLMNOPQRSTUVWXYZ".as_bytes(), "a".as_bytes(), "bow".as_bytes(), "bo".as_bytes()];
        let epaths = ["foo".as_bytes(), "pho".as_bytes(), "f".as_bytes()];
        let l = PathMap::from_iter(lpaths.iter().map(|x| (x, ())));
        let r = PathMap::from_iter(rpaths.iter().map(|x| (x, ())));
        let e = PathMap::from_iter(epaths.iter().map(|x| (x, ())));
        $convert!(l);
        $convert!(r);
        $convert!(e);

        {
            let mut p = $ProductZipper::new(l.read_zipper(), [r.read_zipper(), e.read_zipper()]);
            p.descend_to("abcdefghijklmnopqrstuvwxyzbowfo");
            assert!(p.path_exists());
            assert_eq!(p.path(), b"abcdefghijklmnopqrstuvwxyzbowfo");
            assert!(p.descend_first_byte().is_some());
            assert_eq!(p.path(), b"abcdefghijklmnopqrstuvwxyzbowfoo");
        }
        {
            let mut p = $ProductZipper::new(l.read_zipper(), [r.read_zipper(), e.read_zipper()]);
            p.descend_to("abcdefghijklmnopqrstuvwxyzbowf");
            assert_eq!(p.path(), b"abcdefghijklmnopqrstuvwxyzbowf");
            assert!(p.is_val());
            p.descend_to("oo");
            assert!(p.path_exists());
            assert!(p.is_val());
        }
        {
            let mut p = $ProductZipper::new(l.read_zipper(), [r.read_zipper(), e.read_zipper()]);
            p.descend_to("abcdefghijklmnopqrstuvwxyzbowfo");
            assert_eq!(p.path(), b"abcdefghijklmnopqrstuvwxyzbowfo");
            assert!(p.ascend_byte());
            assert_eq!(p.path(), b"abcdefghijklmnopqrstuvwxyzbowf");
            assert!(p.ascend_byte());
            assert_eq!(p.path(), b"abcdefghijklmnopqrstuvwxyzbow");
            p.descend_to_byte(b'p');
            assert!(p.path_exists());
            assert_eq!(p.path(), b"abcdefghijklmnopqrstuvwxyzbowp");
            p.descend_to_byte(b'h');
            assert!(p.path_exists());
            assert_eq!(p.path(), b"abcdefghijklmnopqrstuvwxyzbowph");
            p.descend_to_byte(b'o');
            assert!(p.path_exists());
            assert_eq!(p.path(), b"abcdefghijklmnopqrstuvwxyzbowpho");
            assert!(p.is_val());
            assert!(p.ascend_until() > 0);
            assert_eq!(p.path(), b"abcdefghijklmnopqrstuvwxyzbow");
            assert_eq!(p.ascend(3), 3);
            assert_eq!(vec![b'A', b'a', b'b'], p.child_mask().iter().collect::<Vec<_>>());
            p.descend_to("ABCDEFGHIJKLMNOPQRSTUVWXYZ");
            assert!(p.path_exists());
            assert_eq!(vec![b'f', b'p'], p.child_mask().iter().collect::<Vec<_>>())
        }
    }

    #[test]
    fn product_zipper_test6() {
        let lpaths = ["abcdefghijklmnopqrstuvwxyz".as_bytes(), "arrow".as_bytes(), "x".as_bytes(), "arr".as_bytes()];
        let rpaths = ["ABCDEFGHIJKLMNOPQRSTUVWXYZ".as_bytes(), "a".as_bytes(), "bow".as_bytes(), "bo".as_bytes()];
        let epaths = ["foo".as_bytes(), "pho".as_bytes(), "f".as_bytes()];
        let l = PathMap::from_iter(lpaths.iter().map(|x| (x, ())));
        let r = PathMap::from_iter(rpaths.iter().map(|x| (x, ())));
        let e = PathMap::from_iter(epaths.iter().map(|x| (x, ())));
        $convert!(l);
        $convert!(r);
        $convert!(e);

        {
            let mut p = $ProductZipper::new(l.read_zipper(), [r.read_zipper(), e.read_zipper()]);
            p.descend_to("ABCDEFGHIJKLMNOPQRSTUVWXYZ");
            assert!(!p.path_exists());
            // println!("p {}", std::str::from_utf8(p.path()).unwrap());
            assert!(p.ascend(27) < 27);
        }
    }

    /// Hits an additional bug where an intermediate value might be stepped over by one `descend_to`
    /// but used as a marker to move to the product zipper by the other `descend...` methods 
    #[test]
    fn product_zipper_test7() {
        let apaths = ["arr".as_bytes(), "arrow".as_bytes(), "arrowhead".as_bytes()];
        let bpaths = ["bo".as_bytes(), "bow".as_bytes(), "bowie".as_bytes()];
        let cpaths = ["cl".as_bytes(), "club".as_bytes(), "clubhouse".as_bytes()];
        let a = PathMap::from_iter(apaths.iter().map(|x| (x, ())));
        let b = PathMap::from_iter(bpaths.iter().map(|x| (x, ())));
        let c = PathMap::from_iter(cpaths.iter().map(|x| (x, ())));
        $convert!(a);
        $convert!(b);
        $convert!(c);
        let mut p1 = $ProductZipper::new(a.read_zipper(), [b.read_zipper(), c.read_zipper()]);
        let mut p2 = $ProductZipper::new(a.read_zipper(), [b.read_zipper(), c.read_zipper()]);

        // Reference
        for _ in 0..23 {
            p1.descend_first_byte();
        }
        assert_eq!(p1.path_exists(), true);
        assert_eq!(p1.path(), b"arrowheadbowieclubhouse");
        assert!(p1.is_val());

        // Validate that I can do the same thing with descend_to()
        p2.descend_to(b"arrowheadbowieclubhouse");
        assert_eq!(p2.path_exists(), true);
        assert_eq!(p2.path(), b"arrowheadbowieclubhouse");
        assert!(p2.is_val());

        // Validate that I can back up, and re-descend
        {
            p2.ascend(20);
            assert_eq!(p2.path(), b"arr");
            assert_eq!(p2.path_exists(), true);
            assert!(p2.is_val());

            p2.descend_to(b"owheadbowieclub");
            assert_eq!(p2.path(), b"arrowheadbowieclub");
            assert_eq!(p2.path_exists(), true);
            assert!(p2.is_val());
        }

        //Now descend to a non-existent path off of the first factor, and re-ascend to
        // an existing path
        {
            p2.reset();
            // "arrowbow" should't exist because the path continues from "arrowhead"
            p2.descend_to(b"arrowbow");
            assert_eq!(p2.path(), b"arrowbow");
            assert_eq!(p2.path_exists(), false);

            // "arrowbowclub" should't exist because we started in a trie that doesn't exist
            p2.descend_to(b"club");
            assert_eq!(p2.path(), b"arrowbowclub");
            assert_eq!(p2.path_exists(), false);

            p2.ascend(9);
            assert_eq!(p2.path(), b"arr");
            assert_eq!(p2.path_exists(), true);
            assert!(p2.is_val());

            p2.descend_to(b"owheadbowieclub");
            assert_eq!(p2.path(), b"arrowheadbowieclub");
            assert_eq!(p2.path_exists(), true);
            assert!(p2.is_val());
        }

        //Now descend to a non-existent path off of the second factor, and re-ascend to
        // get back to an existing path
        {
            p2.reset();
            // "arrowheadbowclub" should't exist because the path continues from "bowie"
            p2.descend_to(b"arrowheadbowclub");
            assert_eq!(p2.path(), b"arrowheadbowclub");
            assert_eq!(p2.path_exists(), false);

            p2.ascend(5);
            assert_eq!(p2.path(), b"arrowheadbo");
            assert_eq!(p2.path_exists(), true);
            assert!(p2.is_val());

            p2.descend_to(b"wieclub");
            assert_eq!(p2.path(), b"arrowheadbowieclub");
            assert_eq!(p2.path_exists(), true);
            assert!(p2.is_val());
        }
    }

    #[test]
    fn product_zipper_test8() {
        let lpaths = ["abcdefghijklmnopqrstuvwxyz".as_bytes(), "arr".as_bytes(), "arrow".as_bytes(), "x".as_bytes()];
        let rpaths = ["ABCDEFGHIJKLMNOPQRSTUVWXYZ".as_bytes(), "a".as_bytes(), "bo".as_bytes(), "bow".as_bytes(), "bat".as_bytes(), "bit".as_bytes()];
        let epaths = ["foo".as_bytes(), "pho".as_bytes(), "f".as_bytes()];
        let l = PathMap::from_iter(lpaths.iter().map(|x| (x, ())));
        let r = PathMap::from_iter(rpaths.iter().map(|x| (x, ())));
        let e = PathMap::from_iter(epaths.iter().map(|x| (x, ())));
        $convert!(l);
        $convert!(r);
        $convert!(e);

        let new_pz = || $ProductZipper::new(l.read_zipper(), [r.read_zipper(), e.read_zipper()]);

        let mut moving_pz = new_pz();
        let cata_pz = new_pz();
        cata_pz.into_cata_side_effect(|_, _, _, path| {
            // println!("{}", String::from_utf8_lossy(path));
            let overlap = find_prefix_overlap(path, moving_pz.path());
            if overlap < moving_pz.path().len() {
                moving_pz.ascend(moving_pz.path().len() - overlap);
            }
            if moving_pz.path().len() < path.len() {
                moving_pz.descend_to(&path[moving_pz.path().len()..]);
                assert!(moving_pz.path_exists());
            }
            assert_eq!(moving_pz.path(), path);

            let mut fresh_pz = new_pz();
            fresh_pz.descend_to(path);

            assert_eq!(moving_pz.path(), fresh_pz.path());
            assert_eq!(moving_pz.path_exists(), fresh_pz.path_exists());
            assert_eq!(moving_pz.val(), fresh_pz.val());
            assert_eq!(moving_pz.child_count(), fresh_pz.child_count());
            assert_eq!(moving_pz.child_mask(), fresh_pz.child_mask());
        })
    }

    /// Tests the ProductZipper's implementation of `to_next_k_path` or `to_next_sibling_byte`, stepping across factors
    #[test]
    fn product_zipper_test9() {
        let paths = [
            vec![3, 196, 50, 193, 52],
            vec![3, 196, 50, 194, 49, 54],
            vec![3, 196, 50, 194, 49, 55],
        ];
        let map: PathMap<()> = paths.iter().map(|path| (path, ())).collect();
        $convert!(map);
        let mut z = $ProductZipper::new(map.read_zipper(), [map.read_zipper(), map.read_zipper()]);

        z.descend_to([3, 196, 50, 193, 52, 3, 196, 50, 194, 49, 54]);
        assert_eq!(z.path_exists(), true);
        //This steps across a factor boundary, so it checks the reporting through the seam
        let mut observed = z.path().to_vec();
        assert_eq!(z.to_next_k_path_observed(2, &mut observed), true);
        assert_eq!(z.path_exists(), true);
        assert_eq!(&observed[..], z.path());
        assert_eq!(z.child_mask(), ByteMask::from_iter([3]));
    }

    /// Reproduce a bug in ProductZipperG, where continuing to descend past a non-existent
    /// path somehow leads to re-entering the next factor
    #[test]
    fn product_zipper_testa() {
        let paths = [
            vec![3, 196, 101, 100, 103, 101, 193, 49, 194, 49, 56],
            vec![3, 196, 101, 100, 103, 101, 193, 49, 194, 50, 48],
        ];
        let map: PathMap<()> = paths.iter().map(|path| (path, ())).collect();
        $convert!(map);
        let mut z = $ProductZipper::new(map.read_zipper(), [map.read_zipper(), map.read_zipper()]);

        assert_eq!(z.path_exists(), true);
        z.descend_to_byte(3);
        assert_eq!(z.path_exists(), true);
        z.descend_to_byte(196);
        assert_eq!(z.path_exists(), true);
        z.descend_to([101, 100, 103, 101]);
        assert_eq!(z.path_exists(), true);
        z.descend_to_byte(193);
        assert_eq!(z.path_exists(), true);
        assert_eq!(z.path(), [3, 196, 101, 100, 103, 101, 193]);
        z.descend_to_byte(194);
        assert_eq!(z.path(), [3, 196, 101, 100, 103, 101, 193, 194]);
        assert_eq!(z.path_exists(), false);
        z.descend_to_byte(3);
        assert_eq!(z.path(), [3, 196, 101, 100, 103, 101, 193, 194, 3]);
        assert_eq!(z.path_exists(), false);
    }

    /// Test focussed heavily on `descend_to_byte`, with tests for stitching at dangling paths
    #[test]
    fn product_zipper_testb() {
        let paths = [
            vec![3, 196, 101, 49],
            vec![3, 196, 101, 50],
        ];
        let mut map = PathMap::<()>::new();
        paths.into_iter().for_each(|path| { map.create_path(path); });
        map.insert([3, 196], ());
        map.insert([3, 196, 101, 49], ());
        $convert!(map);
        let mut z = $ProductZipper::new(map.read_zipper(), [map.read_zipper(), map.read_zipper()]);

        assert_eq!(z.path_exists(), true);
        assert_eq!(z.child_count(), 1);
        assert_eq!(z.child_mask(), ByteMask::from_iter([3u8]));
        assert_eq!(z.is_val(), false);

        z.descend_to_byte(3);
        assert_eq!(z.path_exists(), true);
        assert_eq!(z.child_count(), 1);
        assert_eq!(z.child_mask(), ByteMask::from_iter([196u8]));
        assert_eq!(z.is_val(), false);

        z.descend_to_byte(196);
        assert_eq!(z.path_exists(), true);
        assert_eq!(z.child_count(), 1);
        assert_eq!(z.child_mask(), ByteMask::from_iter([101u8]));
        assert_eq!(z.is_val(), true);

        z.descend_to_byte(101);
        assert_eq!(z.path_exists(), true);
        assert_eq!(z.child_count(), 2);
        assert_eq!(z.child_mask(), ByteMask::from_iter([49u8, 50]));
        assert_eq!(z.is_val(), false);

        z.descend_to_byte(50);
        assert_eq!(z.path_exists(), true);
        assert_eq!(z.child_count(), 1);
        assert_eq!(z.child_mask(), ByteMask::from_iter([3u8]));
        assert_eq!(z.is_val(), false);

        z.descend_to_byte(3);
        assert_eq!(z.path_exists(), true);
        assert_eq!(z.child_count(), 1);
        assert_eq!(z.child_mask(), ByteMask::from_iter([196u8]));
        assert_eq!(z.is_val(), false);

        z.descend_to_byte(196);
        assert_eq!(z.path_exists(), true);
        assert_eq!(z.is_val(), true);
        assert_eq!(z.child_count(), 1);
        assert_eq!(z.child_mask(), ByteMask::from_iter([101u8]));

        z.descend_to_byte(101);
        assert_eq!(z.path_exists(), true);
        assert_eq!(z.child_count(), 2);
        assert_eq!(z.child_mask(), ByteMask::from_iter([49u8, 50]));
        assert_eq!(z.is_val(), false);

        z.descend_to_byte(49);
        assert_eq!(z.path_exists(), true);
        assert_eq!(z.child_count(), 1);
        assert_eq!(z.child_mask(), ByteMask::from_iter([3u8]));
        assert_eq!(z.is_val(), true);

        z.descend_to_byte(3);
        assert_eq!(z.path_exists(), true);
        assert_eq!(z.child_count(), 1);
        assert_eq!(z.child_mask(), ByteMask::from_iter([196u8]));
        assert_eq!(z.is_val(), false);

        z.descend_to_byte(196);
        assert_eq!(z.path_exists(), true);
        assert_eq!(z.child_count(), 1);
        assert_eq!(z.child_mask(), ByteMask::from_iter([101u8]));
        assert_eq!(z.is_val(), true);

        z.descend_to_byte(101);
        assert_eq!(z.path_exists(), true);
        assert_eq!(z.child_count(), 2);
        assert_eq!(z.child_mask(), ByteMask::from_iter([49u8, 50]));
        assert_eq!(z.is_val(), false);

        z.descend_to_byte(50);
        assert_eq!(z.path_exists(), true);
        assert_eq!(z.child_count(), 0);
        assert_eq!(z.child_mask(), ByteMask::EMPTY);
        assert_eq!(z.is_val(), false);

        z.descend_to_byte(3);
        assert_eq!(z.path_exists(), false);
        assert_eq!(z.child_count(), 0);
        assert_eq!(z.child_mask(), ByteMask::EMPTY);
        assert_eq!(z.is_val(), false);
    }

    /// Hits some of the `descend_to_byte` stitch transitions, in the context where we'll have a ByteNode
    #[test]
    fn product_zipper_testc() {
        let pm: PathMap<()> = [
            (&[1, 192], ()),
            (&[4, 196], ()),
            (&[193, 102], ())
        ].into_iter().collect();

        let mut pz = $ProductZipper::new(pm.read_zipper(), [pm.read_zipper()]);

        pz.descend_to_byte(1);
        pz.descend_to_byte(192);
        assert_eq!(pz.child_count(), 3);
        assert_eq!(pz.child_mask(), ByteMask::from_iter([1u8, 4, 193]));
    }

    /// This test assembles a map with a single dangling path, and stitches multiple of them
    /// together into a PZ, so the resulting virtual trie is just one long path with repetitions.
    ///
    /// We then validate that `ascend`, `ascend_until`, `ascend_until_branch`, etc. all do the right
    /// thing traversing across multiple factors, not stopping spuriously at the factor stitch points.
    ///
    /// Also we test `descend_until` in this case, because the correct behavior should be to
    /// seamlessly descend, flowing across multiple factor zippers in one call
    #[test]
    fn product_zipper_testd() {
        let snip = b"-=**=-";
        let repeats = 5;
        let mut map = PathMap::<()>::new();
        map.create_path(snip);

        let factors: Vec<_> = (0..repeats-1).into_iter().map(|_| map.read_zipper()).collect();
        let mut pz = $ProductZipper::new(map.read_zipper(), factors);

        let mut full_path = snip.to_vec();
        for _ in 0..repeats-1 {
            full_path.extend(snip);
        }

        // descend_to is already well tested, but we're using it to set up the conditions for the ascend tests
        pz.descend_to(&full_path);
        assert_eq!(pz.path(), full_path);
        assert_eq!(pz.path_exists(), true);
        assert_eq!(pz.child_count(), 0);
        assert_eq!(pz.is_val(), false);

        // test ascend
        assert_eq!(pz.ascend(snip.len() * (repeats-1)), snip.len() * (repeats-1));
        assert_eq!(pz.path(), snip);
        assert_eq!(pz.path_exists(), true);
        assert_eq!(pz.child_count(), 1);
        assert_eq!(pz.is_val(), false);

        // test ascend_until
        pz.reset();
        pz.descend_to(&full_path);
        assert!(pz.ascend_until() > 0);
        assert_eq!(pz.path(), []);
        assert_eq!(pz.path_exists(), true);
        assert_eq!(pz.child_count(), 1);
        assert_eq!(pz.is_val(), false);

        // test ascend_until_branch
        pz.descend_to(&full_path);
        assert!(pz.ascend_until_branch() > 0);
        assert_eq!(pz.path(), []);
        assert_eq!(pz.path_exists(), true);
        assert_eq!(pz.child_count(), 1);
        assert_eq!(pz.is_val(), false);

        // test descend_until
        assert_eq!(pz.descend_until(), true);
        assert_eq!(pz.path(), full_path);
        assert_eq!(pz.path_exists(), true);
        assert_eq!(pz.child_count(), 0);
        assert_eq!(pz.is_val(), false);
    }

    /// Repeated reset-and-redescend cycles must each land in the same place.  A zipper that
    /// unwinds its factor state incompletely on reset will diverge on the second or later pass.
    #[test]
    fn product_zipper_repeated_reset_test() {
        let snip = b"-=**=-";
        let mut map = PathMap::<()>::new();
        map.create_path(snip);
        $convert!(map);

        let factors: Vec<_> = (0..3).into_iter().map(|_| map.read_zipper()).collect();
        let mut pz = $ProductZipper::new(map.read_zipper(), factors);

        let mut full_path = snip.to_vec();
        for _ in 0..3 { full_path.extend(snip); }

        //Every cycle must reproduce the first one exactly
        for cycle in 0..4 {
            pz.reset();
            assert_eq!(pz.path(), b"", "cycle {cycle}: reset should return to the root");
            pz.descend_to(&full_path);
            assert_eq!(pz.path(), full_path, "cycle {cycle}: path mismatch");
            assert_eq!(pz.path_exists(), true, "cycle {cycle}: path_exists mismatch");
            assert_eq!(pz.child_count(), 0, "cycle {cycle}: child_count mismatch");
        }
    }

    /// Ascending back to the root and descending again must reproduce the original position,
    /// for each of the three ascent methods
    #[test]
    fn product_zipper_ascend_redescend_test() {
        let snip = b"-=**=-";
        let mut map = PathMap::<()>::new();
        map.create_path(snip);
        $convert!(map);

        let mut full_path = snip.to_vec();
        for _ in 0..3 { full_path.extend(snip); }

        //Each ascent method gets a fresh zipper, then has to descend the same path twice
        for mode in 0..3 {
            let factors: Vec<_> = (0..3).into_iter().map(|_| map.read_zipper()).collect();
            let mut pz = $ProductZipper::new(map.read_zipper(), factors);

            pz.descend_to(&full_path);
            assert_eq!(pz.path(), full_path, "mode {mode}: first descent");

            match mode {
                0 => { pz.ascend(full_path.len()); },
                1 => { while pz.ascend_until() > 0 {} },
                _ => { while pz.ascend_until_branch() > 0 {} },
            }
            assert_eq!(pz.path(), b"", "mode {mode}: should have returned to the root");

            //The second descent must reach exactly the same place as the first
            pz.descend_to(&full_path);
            assert_eq!(pz.path(), full_path, "mode {mode}: second descent");
            assert_eq!(pz.path_exists(), true, "mode {mode}: path_exists after redescent");
            assert_eq!(pz.child_count(), 0, "mode {mode}: child_count after redescent");
        }
    }

    /// Sibling movement that crosses a factor boundary must keep the factors consistent, so a
    /// subsequent descent still works
    #[test]
    fn product_zipper_sibling_across_factor_test() {
        //The primary branches, so there are siblings to step between
        let l = PathMap::from_iter([(b"a".as_slice(), ()), (b"b".as_slice(), ())]);
        let r = PathMap::from_iter([(b"XY".as_slice(), ())]);
        $convert!(l);
        $convert!(r);

        let mut pz = $ProductZipper::new(l.read_zipper(), [r.read_zipper()]);

        //Descend into the first branch and on into the secondary factor
        pz.descend_to(b"aXY");
        assert_eq!(pz.path(), b"aXY");
        assert_eq!(pz.path_exists(), true);

        //Ascend back to the branch point and step to the sibling
        pz.ascend(2);
        assert_eq!(pz.path(), b"a");
        assert!(pz.to_next_sibling_byte().is_some());
        assert_eq!(pz.path(), b"b");

        //The sibling must be able to descend into its own copy of the secondary factor
        pz.descend_to(b"XY");
        assert_eq!(pz.path(), b"bXY", "sibling should descend into the secondary factor");
        assert_eq!(pz.path_exists(), true);
    }

    /// Factors of differing lengths must stitch together correctly, unlike the repeated-identical
    /// factors used elsewhere, where an off-by-one in factor bookkeeping can go unnoticed
    #[test]
    fn product_zipper_uneven_factors_test() {
        let l = PathMap::from_iter([(b"A".as_slice(), ())]);
        let r = PathMap::from_iter([(b"BBBBBBBB".as_slice(), ())]);
        let e = PathMap::from_iter([(b"CC".as_slice(), ())]);
        $convert!(l);
        $convert!(r);
        $convert!(e);

        let mut pz = $ProductZipper::new(l.read_zipper(), [r.read_zipper(), e.read_zipper()]);
        let full_path = b"ABBBBBBBBCC";

        pz.descend_to(full_path);
        assert_eq!(pz.path(), full_path);
        assert_eq!(pz.path_exists(), true);
        assert_eq!(pz.child_count(), 0);

        //Ascend into the middle factor and back out again
        pz.ascend(3);
        assert_eq!(pz.path(), b"ABBBBBBB");
        assert_eq!(pz.path_exists(), true);

        pz.reset();
        pz.descend_to(full_path);
        assert_eq!(pz.path(), full_path, "path after reset and redescent");
        assert_eq!(pz.path_exists(), true);
    }

    #[test]
    fn product_zipper_inspection_test() {
        let lpaths = ["abcdefghijklmnopqrstuvwxyz".as_bytes(), "arr".as_bytes(), "arrow".as_bytes(), "x".as_bytes()];
        let rpaths = ["ABCDEFGHIJKLMNOPQRSTUVWXYZ".as_bytes(), "a".as_bytes(), "bo".as_bytes(), "bow".as_bytes(), "bat".as_bytes(), "bit".as_bytes()];
        let epaths = ["foo".as_bytes(), "pho".as_bytes(), "f".as_bytes()];
        let l = PathMap::from_iter(lpaths.iter().map(|x| (x, ())));
        let r = PathMap::from_iter(rpaths.iter().map(|x| (x, ())));
        let e = PathMap::from_iter(epaths.iter().map(|x| (x, ())));
        $convert!(l);
        $convert!(r);
        $convert!(e);
        let mut pz = $ProductZipper::new(l.read_zipper_at_borrowed_path(b"abcdefghijklm"), [r.read_zipper(), e.read_zipper()]);

        assert_eq!(pz.focus_factor(), 0);
        assert_eq!(pz.path_indices().len(), 0);
        assert_eq!(pz.path(), b"");
        assert_eq!(pz.origin_path(), b"abcdefghijklm");

        pz.descend_to(b"nopqrstuvwxyz");
        assert!(pz.path_exists());

        assert_eq!(pz.focus_factor(), 0);
        assert_eq!(pz.path(), b"nopqrstuvwxyz");
        assert_eq!(pz.origin_path(), b"abcdefghijklmnopqrstuvwxyz");

        pz.descend_to(b"AB");
        assert!(pz.path_exists());

        assert_eq!(pz.focus_factor(), 1);
        assert_eq!(pz.path_indices()[0], 13);
        assert_eq!(pz.path().len(), 15);
        assert_eq!(pz.path(), b"nopqrstuvwxyzAB");
        assert_eq!(pz.origin_path(), b"abcdefghijklmnopqrstuvwxyzAB");

        pz.reset();
        assert_eq!(pz.child_mask(), ByteMask::from_iter([b'n']));
        pz.descend_to(b"nopqrstuvwxyzbowph");
        assert!(pz.path_exists());
        assert_eq!(pz.focus_factor(), 2);
        assert_eq!(pz.path_indices()[0], 13);
        assert_eq!(pz.path_indices()[1], 16);
        assert_eq!(pz.path(), b"nopqrstuvwxyzbowph");
    }
            }
            // --- END OF MACRO GENERATED MOD ---
        };
    }

    /// `ProductZipper::val_at(p)` is `descend_to(p); val()`, at and across factor joints.  It used to
    /// panic with the focus on a joint or inside the first node of a secondary factor
    #[test]
    fn product_zipper_val_at_matches_descend() {
        fn all_paths(max_len: usize) -> Vec<Vec<u8>> {
            let mut out = vec![vec![]];
            let mut i = 0;
            while i < out.len() {
                if out[i].len() < max_len {
                    for b in [b'a', b'b', b'c', b'd', b'x'] {
                        let mut p = out[i].clone();
                        p.push(b);
                        out.push(p);
                    }
                }
                i += 1;
            }
            out
        }
        let primary = PathMap::from_iter([(b"a".as_slice(), 1u64), (b"bx".as_slice(), 2), (b"b".as_slice(), 3)]);
        let secondary = PathMap::from_iter([(b"bcd".as_slice(), 4u64), (b"bce".as_slice(), 5), (b"x".as_slice(), 6)]);
        let mut dangling = PathMap::<u64>::new();
        dangling.create_path(b"c");
        dangling.set_val_at(b"d", 7);
        let third = PathMap::from_iter([(b"a".as_slice(), 8u64), (b"cd".as_slice(), 9)]);
        let factor_sets: [&[&PathMap<u64>]; 3] = [&[&secondary], &[&secondary, &third], &[&dangling, &secondary]];
        //Miri is too slow for the full sweep
        let (focus_len, suffix_len) = if cfg!(miri) { (2, 2) } else { (3, 4) };
        let focuses = all_paths(focus_len);
        let suffixes = all_paths(suffix_len);
        for factors in factor_sets {
            let new_pz = || ProductZipper::new(primary.read_zipper(), factors.iter().map(|m| m.read_zipper()));
            for focus in focuses.iter() {
                let mut pz = new_pz();
                pz.descend_to(focus);
                for suffix in suffixes.iter() {
                    let mut expected = new_pz();
                    expected.descend_to(focus);
                    expected.descend_to(suffix);
                    assert_eq!(pz.val_at(suffix), expected.val(), "focus {focus:?} path {suffix:?}");
                }
            }
        }
        //The original report: primary {a}, secondary {bcd, bce}, `val_at([])` at `a` and at `ab`
        let primary = PathMap::from_iter([(b"a".as_slice(), 1u64)]);
        let secondary = PathMap::from_iter([(b"bcd".as_slice(), 2u64), (b"bce".as_slice(), 3)]);
        let mut pz = ProductZipper::new(primary.read_zipper(), [secondary.read_zipper()]);
        pz.descend_to(b"a");
        assert_eq!(pz.val_at(b""), Some(&1));
        assert_eq!(pz.val_at(b"bcd"), Some(&2));
        pz.descend_to(b"b");
        assert_eq!(pz.val_at(b""), None);
        assert_eq!(pz.val_at(b"ce"), Some(&3));

        //Keys longer than a node's keys, with the focus partway into a node, across joints
        let long = |n: usize, last: u8| { let mut p = vec![b'a'; n]; p.push(last); p };
        let primary = PathMap::from_iter([(long(60, b'b'), 1u64), (long(60, b'c'), 2)]);
        let secondary = PathMap::from_iter([(long(70, b'd'), 3u64), (b"x".to_vec(), 4)]);
        let new_pz = || ProductZipper::new(primary.read_zipper(), [secondary.read_zipper()]);
        for focus_len in [0, 1, 10, 47, 48, 49, 59, 60, 61, 62, 100, 131] {
            let mut pz = new_pz();
            let mut focus = long(60, b'b');
            focus.extend(long(70, b'd'));
            focus.truncate(focus_len);
            pz.descend_to(&focus);
            for target in [long(60, b'b'), long(60, b'c'), [long(60, b'b'), long(70, b'd')].concat(), [long(60, b'c'), b"x".to_vec()].concat(), [long(60, b'b'), b"xx".to_vec()].concat()] {
                let Some(suffix) = target.strip_prefix(&focus[..]) else { continue };
                let mut expected = new_pz();
                expected.descend_to(&target);
                assert_eq!(pz.val_at(suffix), expected.val(), "focus len {focus_len} target {target:?}");
            }
        }
    }

    /// `ProductZipperG::val_at(p)` and `get_val_at(p)` are its own `descend_to(p)` then `val()`, at
    /// and across factor joints.  They used to ask only the focus's factor
    #[test]
    fn product_zipper_g_val_at_matches_descend() {
        fn all_paths(max_len: usize) -> Vec<Vec<u8>> {
            let mut out = vec![vec![]];
            let mut i = 0;
            while i < out.len() {
                if out[i].len() < max_len {
                    for b in [b'a', b'b', b'c', b'd', b'x'] {
                        let mut p = out[i].clone();
                        p.push(b);
                        out.push(p);
                    }
                }
                i += 1;
            }
            out
        }
        let long = |n: usize, last: u8| { let mut p = vec![b'a'; n]; p.push(last); p };
        let primary = PathMap::from_iter([(b"a".as_slice(), 1u64), (b"bx".as_slice(), 2), (b"b".as_slice(), 3)]);
        let secondary = PathMap::from_iter([(b"bcd".as_slice(), 4u64), (b"bce".as_slice(), 5), (b"x".as_slice(), 6)]);
        let mut dangling = PathMap::<u64>::new();
        dangling.create_path(b"c");
        dangling.set_val_at(b"d", 7);
        let third = PathMap::from_iter([(b"a".as_slice(), 8u64), (b"cd".as_slice(), 9)]);
        let long_primary = PathMap::from_iter([(long(60, b'b'), 1u64), (long(60, b'c'), 2)]);
        let long_secondary = PathMap::from_iter([(long(70, b'd'), 3u64), (b"x".to_vec(), 4)]);
        let cases: [(&PathMap<u64>, &[&PathMap<u64>]); 4] = [
            (&primary, &[&secondary]),
            (&primary, &[&secondary, &third]),
            (&primary, &[&dangling, &secondary]),
            (&long_primary, &[&long_secondary]),
        ];
        //Miri is too slow for the full sweep
        let (focus_len, suffix_len) = if cfg!(miri) { (2, 2) } else { (3, 4) };
        let mut focuses = all_paths(focus_len);
        let mut suffixes = all_paths(suffix_len);
        let mut long_target = long(60, b'b');
        long_target.extend(long(70, b'd'));
        for len in [1, 10, 47, 48, 49, 60, 61, 62, 100, 131] {
            focuses.push(long_target[..len].to_vec());
        }
        suffixes.extend([long(60, b'b'), long(60, b'c'), long_target.clone(), [long(60, b'c'), b"x".to_vec()].concat()]);
        for (p, factors) in cases {
            let new_pz = || ProductZipperG::new(p.read_zipper(), factors.iter().map(|m| m.read_zipper()));
            for focus in focuses.iter() {
                let mut pz = new_pz();
                pz.descend_to(focus);
                for suffix in suffixes.iter() {
                    let mut expected = new_pz();
                    expected.descend_to(focus);
                    expected.descend_to(suffix);
                    assert_eq!(pz.val_at(suffix), expected.val(), "focus {focus:?} path {suffix:?}");
                    assert_eq!(pz.get_val_at(suffix), expected.val(), "focus {focus:?} path {suffix:?}");
                    //The suffix's own path, as `val_at` from the focus finds it
                    let mut full = focus.clone();
                    full.extend(suffix);
                    let mut root = new_pz();
                    assert_eq!(root.val_at(&full), expected.val(), "from the root: path {full:?}");
                    root.descend_to(&full);
                    assert_eq!(root.val(), expected.val(), "path {full:?}");
                }
            }
        }
    }

    macro_rules! noop { ($x:ident) => {}; (*$x:ident) => {}; }
    impl_product_zipper_tests!(pz_concrete, ProductZipper, noop);
    impl_product_zipper_tests!(pz_generic, ProductZipperG, noop);

    /// Adapts [DependentProductZipperG] to the `new(primary, [secondaries])` shape the shared
    /// product-zipper test suite uses, by handing out a fixed list of factors in order.  This lets
    /// the suite exercise `DependentProductZipperG`, which is otherwise near-identical to
    /// [ProductZipperG].
    struct DependentPZAdapter;

    impl DependentPZAdapter {
        fn new<'trie, PrimaryZ, SecondaryZ, V, L>(primary: PrimaryZ, others: L)
            -> DependentProductZipperG<'trie, PrimaryZ, SecondaryZ, V,
                   (), impl Clone + for<'a> FnOnce((), &'a [u8], usize) -> ((), Option<SecondaryZ>)>
            where
                V: Clone + Send + Sync,
                PrimaryZ: ZipperMoving + ZipperPath + ZipperValues<V>,
                SecondaryZ: ZipperMoving + ZipperPath + Clone,
                L: IntoIterator<Item = SecondaryZ>,
        {
            let factors: Vec<SecondaryZ> = others.into_iter().collect();
            DependentProductZipperG::new_enroll(primary, (), move |_, _, idx| {
                ((), factors.get(idx).cloned())
            })
        }
    }

    impl_product_zipper_tests!(pz_dependent, DependentPZAdapter, noop);

    /// `DependentProductZipperG::val_at(p)` and `get_val_at(p)` are its own `descend_to(p)` then
    /// `get_val()`, at and across factor joints, with fixed factors and with factors that depend on
    /// the path and on the enroll payload.  They used to ask only the focus's factor
    #[test]
    fn dependent_zipper_get_val_at_matches_descend() {
        fn all_paths(max_len: usize) -> Vec<Vec<u8>> {
            let mut out = vec![vec![]];
            let mut i = 0;
            while i < out.len() {
                if out[i].len() < max_len {
                    for b in [b'a', b'b', b'c', b'd', b'x'] {
                        let mut p = out[i].clone();
                        p.push(b);
                        out.push(p);
                    }
                }
                i += 1;
            }
            out
        }
        /// Returns how many lookups found a value, and how many of those crossed a joint
        fn check<'t, Z>(new_pz: &dyn Fn() -> Z, focus_factor: fn(&Z) -> usize, focuses: &[Vec<u8>], suffixes: &[Vec<u8>]) -> (usize, usize)
            where Z: ZipperMoving + ZipperPath + ZipperValuesAt<u64> + ZipperReadOnlyValues<'t, u64>
        {
            let (mut crossed, mut found) = (0, 0);
            for focus in focuses {
                let mut pz = new_pz();
                pz.descend_to(focus);
                for suffix in suffixes {
                    let mut expected = new_pz();
                    expected.descend_to(focus);
                    expected.descend_to(suffix);
                    let want = expected.get_val();
                    assert_eq!(pz.get_val_at(suffix), want, "focus {focus:?} path {suffix:?}");
                    assert_eq!(pz.val_at(suffix), want, "focus {focus:?} path {suffix:?}");
                    if want.is_some() {
                        found += 1;
                        if focus_factor(&expected) > focus_factor(&pz) { crossed += 1 }
                    }
                }
            }
            (found, crossed)
        }
        let primary = PathMap::from_iter([(b"a".as_slice(), 1u64), (b"bx".as_slice(), 2), (b"b".as_slice(), 3)]);
        let secondary = PathMap::from_iter([(b"bcd".as_slice(), 4u64), (b"bce".as_slice(), 5), (b"x".as_slice(), 6)]);
        let mut dangling = PathMap::<u64>::new();
        dangling.create_path(b"c");
        dangling.set_val_at(b"d", 7);
        let third = PathMap::from_iter([(b"a".as_slice(), 8u64), (b"cd".as_slice(), 9)]);
        let (focus_len, suffix_len) = if cfg!(miri) { (2, 2) } else { (3, 4) };
        let focuses = all_paths(focus_len);
        let suffixes = all_paths(suffix_len);

        let factor_sets: [&[&PathMap<u64>]; 3] = [&[&secondary], &[&secondary, &third], &[&dangling, &secondary]];
        for factors in factor_sets {
            let (found, crossed) = check(&|| DependentPZAdapter::new(primary.read_zipper(), factors.iter().map(|m| m.read_zipper())),
                |z| z.focus_factor(), &focuses, &suffixes);
            assert!(found > 0 && crossed > 0 && crossed < found, "the sweep reaches values across and within joints");
        }

        //The next factor depends on the path's last byte; the payload counts the factors entered and
        // stops after three
        let (found, crossed) = check(&|| DependentProductZipperG::new_enroll(primary.read_zipper(), 0usize,
            |n: usize, path: &[u8], _idx: usize| {
                if n >= 3 { return (n, None) }
                let m = if path.last() == Some(&b'x') { &third } else { &secondary };
                (n + 1, Some(m.read_zipper()))
            }), |z| z.focus_factor(), &focuses, &suffixes);
        assert!(found > 0 && crossed > 0);

        //At a joint, a path inside the factor entered there is found by `val_at` too
        let mut pz = DependentPZAdapter::new(primary.read_zipper(), [secondary.read_zipper()]);
        pz.descend_to(b"a");
        assert_eq!(pz.val_at(b""), Some(&1));
        assert_eq!(pz.val_at(b"bcd"), Some(&4));
        assert_eq!(pz.get_val_at(b"bcd"), Some(&4));
    }

    #[cfg(feature="arena_compact")]
    macro_rules! to_act {
        (*$x:ident) => {
            to_act!($x, |x| *x);
        };
        ($x:ident) => {
            to_act!($x, |_x| 0);
        };
        ($x:ident, $m:expr) => {
            let $x = crate::arena_compact::ArenaCompactTree::from_zipper($x.read_zipper(), $m);
        };
    }

    #[cfg(feature="arena_compact")]
    impl_product_zipper_tests!(pz_generic_act, ProductZipperG, to_act, read_zipper_u64);

    crate::zipper::zipper_moving_tests::zipper_moving_tests!(product_zipper,
        |keys: &[&[u8]]| {
            let mut btm = PathMap::new();
            keys.iter().for_each(|k| { btm.set_val_at(k, ()); });
            btm
        },
        |btm: &mut PathMap<()>, path: &[u8]| -> _ {
            ProductZipper::new::<_, TrieRef<()>, _>(btm.read_zipper_at_path(path), [])
    });

    crate::zipper::zipper_moving_tests::zipper_val_at_tests!(product_zipper,
        |keys: &[&[u8]]| {
            let mut btm = PathMap::new();
            keys.iter().for_each(|k| { btm.set_val_at(k, ()); });
            btm
        },
        |btm: &mut PathMap<()>, path: &[u8]| -> _ {
            ProductZipper::new::<_, TrieRef<()>, _>(btm.read_zipper_at_path(path), [])
    });

    crate::zipper::zipper_iteration_tests::zipper_iteration_tests!(product_zipper,
        |keys: &[&[u8]]| {
            let mut btm = PathMap::new();
            keys.iter().for_each(|k| { btm.set_val_at(k, ()); });
            btm
        },
        |btm: &mut PathMap<()>, path: &[u8]| -> _ {
            ProductZipper::new::<_, TrieRef<()>, _>(btm.read_zipper_at_path(path), [])
    });

    crate::zipper::zipper_moving_tests::zipper_moving_tests!(product_zipper_generic,
        |keys: &[&[u8]]| {
            let mut btm = PathMap::new();
            keys.iter().for_each(|k| { btm.set_val_at(k, ()); });
            btm
        },
        |btm: &mut PathMap<()>, path: &[u8]| -> _ {
            ProductZipperG::new::<[ReadZipperUntracked<()>; 0]>(btm.read_zipper_at_path(path), [])
    });

    crate::zipper::zipper_moving_tests::zipper_val_at_tests!(product_zipper_generic,
        |keys: &[&[u8]]| {
            let mut btm = PathMap::new();
            keys.iter().for_each(|k| { btm.set_val_at(k, ()); });
            btm
        },
        |btm: &mut PathMap<()>, path: &[u8]| -> _ {
            ProductZipperG::new::<[ReadZipperUntracked<()>; 0]>(btm.read_zipper_at_path(path), [])
    });

    crate::zipper::zipper_iteration_tests::zipper_iteration_tests!(product_zipper_generic,
        |keys: &[&[u8]]| {
            let mut btm = PathMap::new();
            keys.iter().for_each(|k| { btm.set_val_at(k, ()); });
            btm
        },
        |btm: &mut PathMap<()>, path: &[u8]| -> _ {
            ProductZipperG::new::<[ReadZipperUntracked<()>; 0]>(btm.read_zipper_at_path(path), [])
    });

    /// A failed sibling step at the root of a factor stays in that factor
    #[test]
    fn product_zipper_no_sibling_at_factor_root() {
        let mut a = PathMap::<u64>::new();
        a.set_val_at(&[0u8, 0], 1);
        let mut b = PathMap::<u64>::new();
        b.set_val_at(&[5u8], 2);
        for prev in [false, true] {
            let mut z = ProductZipper::new(a.read_zipper(), [b.read_zipper()]);
            assert!(z.to_next_val());
            assert_eq!(z.path(), &[0, 0]);
            let moved = if prev { z.to_prev_sibling_byte() } else { z.to_next_sibling_byte() };
            assert_eq!(moved, None);
            assert_eq!(z.child_count(), 1);
            let _ = (z.is_shared(), z.shared_node_id());
            assert!(z.to_next_val());
            assert_eq!((z.path(), z.val()), (&[0u8, 0, 5][..], Some(&2)));
        }
    }

    /// Sibling steps out of a factor entered below an empty node, as a dropped head writer leaves
    #[test]
    fn product_zipper_k_path_past_empty_node() {
        let mut a = PathMap::<u64>::new();
        for p in [&[0u8][..], &[0, 0, 0], &[1]] { a.set_val_at(p, 0); }
        {
            let zh = a.zipper_head();
            zh.write_zipper_at_exclusive_path(&[1u8, 0]).unwrap().set_val(0);
            let _w = zh.write_zipper_at_exclusive_path(&[0u8, 0, 0, 0]).unwrap();
        }
        let b = a.clone();
        let mut z = ProductZipper::new(a.read_zipper(), [b.read_zipper()]);
        let mut paths = vec![];
        if z.descend_first_k_path(3) {
            paths.push(z.path().to_vec());
            while paths.len() < 64 && z.to_next_k_path(3) { paths.push(z.path().to_vec()); }
        }
        assert!(paths.iter().all(|p| p.len() == 3), "{paths:?}");
    }
}

//POSSIBLE FUTURE DIRECTION:
// A ProductZipper appears to create a new space for the purposes of zipper movement, but
// the space is an ephemeral projection.  Unlike other space operations, if the user tried
// to graft this space or materialize it into a map, they would get something that would
// not match their expectations.
//
// This is the reason the ProductZipper doesn't implement the `ZipperSubtries` trait, and
// why it cannot supply a source for `graft`, `make_map`, or any other algebraic ops.
//
// A more holistic way of performing this kind of transformation is likely desirable, but
// that has a number of unexplored complications such as the impact to exclusivity (is this
// de-facto aliasing?) and how the linkages could be parameterized after-the-fact, or
// re-parameterized en masse (without visiting each node in the sub-space), or when the
// parameters would be allowed to change vs. when they must remain constant.
//
