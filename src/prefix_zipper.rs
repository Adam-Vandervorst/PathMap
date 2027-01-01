use std::borrow::Cow;
use fast_slice_utils::{find_prefix_overlap, starts_with};
use crate::alloc::Allocator;
use crate::utils::ByteMask;
use crate::PathMap;
use crate::trie_node::{AbstractNodeRef, TaggedNodeRef, TrieNodeODRc};
use crate::zipper::*;

#[derive(Clone)]
enum PrefixPos {
    Source,
    Prefix { valid: usize },
    PrefixOff { valid: usize, invalid: usize },
}

impl PrefixPos {
    // #[inline]
    // fn is_prefix(&self) -> bool {
    //     matches!(self, PrefixPos::Prefix {..})
    // }
    #[inline]
    fn is_invalid(&self) -> bool {
        matches!(self, PrefixPos::PrefixOff {..})
    }
    #[inline]
    fn is_source(&self) -> bool {
        matches!(self, PrefixPos::Source)
    }
    #[inline]
    fn prefixed_depth(&self) -> Option<usize> {
        match self {
            PrefixPos::Prefix { valid } => Some(*valid),
            PrefixPos::PrefixOff { valid, invalid } => Some(*valid + *invalid),
            PrefixPos::Source => None,
        }
    }
}

/// A [Zipper] type that wrapps another `Zipper`, and allows an arbitrary path to prepend the
/// wrapped zipper's space
///
/// ```
/// use pathmap::{PathMap, zipper::*};
///
/// let map: PathMap<()> = [(b"A", ()), (b"B", ())].into_iter().collect();
/// let mut rz = PrefixZipper::new(b"origin.prefix.", map.read_zipper());
/// rz.set_root_prefix_path(b"origin.").unwrap();
///
/// rz.descend_to(b"prefix.A");
/// assert_eq!(rz.path_exists(), true);
/// assert_eq!(rz.origin_path(), b"origin.prefix.A");
/// assert_eq!(rz.path(), b"prefix.A");
/// assert_eq!(rz.root_prefix_path(), b"origin.");
/// ```
#[derive(Clone)]
pub struct PrefixZipper<'prefix, Z> {
    path: Vec<u8>,
    source: Z,
    prefix: Cow<'prefix, [u8]>,
    origin_depth: usize,
    position: PrefixPos,
}

impl<'prefix, Z>  PrefixZipper<'prefix, Z>
    where
        Z: ZipperMoving
{
    /// Creates a new `PrefixZipper` wrapping the supplied `source` zipper and prepending the
    /// supplied `prefix`
    pub fn new<P>(prefix: P, mut source: Z) -> Self
        where P: Into<Cow<'prefix, [u8]>>
    {
        let prefix = prefix.into();
        source.reset();
        let position = if prefix.is_empty() {
            PrefixPos::Source
        } else {
            PrefixPos::Prefix { valid: 0 }
        };
        Self {
            path: Vec::new(),
            source,
            prefix,
            origin_depth: 0,
            position,
        }
    }

    pub fn with_origin(mut self, origin: &[u8]) -> Result<Self, &'static str> {
        if !starts_with(&*self.prefix, origin) {
            return Err("set_origin must be called within prefix");
        }
        self.origin_depth = origin.len();
        self.reset();
        Ok(self)
    }

    /// Sets the portion of the zipper's `prefix` to treat as the [`root_prefix_path`](ZipperAbsolutePath::root_prefix_path)
    ///
    /// The remaining portion of the `prefix` will be part of the [`path`](ZipperPath::path).
    /// This method resets the zipper, and typically it is called immediately after creating the `PrefixZipper`.
    pub fn set_root_prefix_path(&mut self, root_prefix_path: &[u8]) -> Result<(), &'static str> {
        if !starts_with(&*self.prefix, root_prefix_path) {
            return Err("zipper's prefix must begin with root_prefix_path");
        }
        self.origin_depth = root_prefix_path.len();
        self.reset();
        Ok(())
    }

    fn set_valid(&mut self, valid: usize) {
        debug_assert!(valid <= self.prefix.len(), "valid prefix can't be outside prefix");
        self.position = if valid == self.prefix.len() - self.origin_depth {
            PrefixPos::Source
        } else {
            PrefixPos::Prefix { valid }
        };
    }

    /// Descends over whatever remains of the `prefix`, leaving the focus at the source's root
    ///
    /// Returns `true` if the focus moved.  The descended bytes are appended to this zipper's path
    /// buffer and reported to `obs`.  Does nothing if the focus is not on the prefix or if the
    /// source's root does not exist.
    #[inline]
    fn consume_prefix<Obs: PathObserver>(&mut self, obs: &mut Obs) -> bool {
        let PrefixPos::Prefix { valid } = self.position else {
            return false;
        };
        if !self.source.path_exists() {
            return false;
        }
        let prefix_rest = &self.prefix[self.origin_depth + valid..];
        self.path.extend_from_slice(prefix_rest);
        obs.descend_to(prefix_rest);
        self.position = PrefixPos::Source;
        true
    }

    fn ascend_n(&mut self, mut steps: usize) -> Result<(), usize> {
        if let PrefixPos::PrefixOff { valid, mut invalid } = self.position {
            if invalid > steps {
                invalid -= steps;
                self.position = PrefixPos::PrefixOff { valid, invalid };
                return Ok(());
            }
            steps -= invalid;
            self.set_valid(valid.saturating_sub(steps));
            return if let Some(remaining) = steps.checked_sub(valid) {
                Err(remaining)
            } else {
                Ok(())
            };
        }
        if self.position.is_source() {
            //The source reports how far it moved, so there's no need to measure its path
            let ascended = self.source.ascend(steps);
            if ascended == steps {
                return Ok(())
            }
            steps -= ascended;
            self.position = PrefixPos::Prefix { valid: self.prefix.len() - self.origin_depth };
            // Intermediate state: self.position points one off
        }
        if let PrefixPos::Prefix { valid } = self.position {
            self.set_valid(valid.saturating_sub(steps));
            return if let Some(remaining) = steps.checked_sub(valid) {
                Err(remaining)
            } else {
                Ok(())
            };
        }
        Err(steps)
    }
    fn ascend_until_n<const VAL: bool>(&mut self) -> Option<usize> {
        if self.at_root() {
            return None;
        }
        let mut ascended = 0;
        if self.position.is_source() {
            let moved = if VAL {
                self.source.ascend_until()
            } else {
                self.source.ascend_until_branch()
            };
            if moved > 0 && ((VAL && self.source.is_val()) || self.source.child_count() > 1) {
                return Some(moved);
            }
            //Falling through here means the source ascended all the way to its own root, so the
            //distance it reports is the whole of the path it had descended
            debug_assert!(self.source.at_root());
            ascended += moved;
            let valid = self.prefix.len() - self.origin_depth;
            self.position = PrefixPos::Prefix { valid };
        }
        ascended += self.position.prefixed_depth()
            .expect("we should no longer pointe at source at this point");
        self.set_valid(0);
        Some(ascended)
    }

    /// Moves to the next (`NEXT`) or previous sibling byte
    fn to_sibling_byte<const NEXT: bool>(&mut self) -> Option<u8> {
        match self.position {
            PrefixPos::Source => {
                let byte = if NEXT { self.source.to_next_sibling_byte() } else { self.source.to_prev_sibling_byte() }?;
                *self.path.last_mut().unwrap() = byte;
                Some(byte)
            },
            //One byte off the prefix, the parent is on the prefix, and its only child is the next
            // prefix byte
            PrefixPos::PrefixOff { valid, invalid: 1 } => {
                let byte = self.prefix[self.origin_depth + valid];
                let focus_byte = self.path.last_mut().unwrap();
                let in_dir = if NEXT { byte > *focus_byte } else { byte < *focus_byte };
                if in_dir && self.source.path_exists() {
                    *focus_byte = byte;
                    self.set_valid(valid + 1);
                    Some(byte)
                } else {
                    None
                }
            },
            //A focus on the prefix is its parent's only child, and further off the prefix the
            // parent doesn't exist
            _ => None,
        }
    }
}

impl<'prefix, Z> PrefixZipper<'prefix, Z> {
    /// Private function to deal with `at` methods, that take paths relative to the zipper focus
    #[inline]
    fn adjust_lookup_path<'a>(&'a self, path: &'a [u8]) -> Option<&'a [u8]> {
        match self.position {
            PrefixPos::Source => Some(path),
            PrefixPos::Prefix { valid } => {
                let rest_prefix = &self.prefix[self.origin_depth + valid..];
                if !starts_with(path, rest_prefix) {
                    return None;
                }
                Some(&path[rest_prefix.len()..])
            }
            PrefixPos::PrefixOff { .. } => None,
        }
    }

    /// Returns the path that must be descended before the PrefixZipper's focus is at the root of the inner zipper, or
    /// `None` if the focus is no longer along the prefix path
    #[inline]
    pub fn prefix_path_below_focus(&self) -> Option<&[u8]> {
        match self.position {
            PrefixPos::Prefix { valid } => Some( &self.prefix[self.origin_depth + valid..] ),
            PrefixPos::PrefixOff { valid: _, invalid: _ } => None,
            PrefixPos::Source => Some(&[]),
        }
    }

    /// Builds the root node of the subtrie `stem.len()` bytes above the source's root: the `stem`
    /// path, then `child`, with `val` at the end of `stem` (or a dangling path if both are empty).
    /// `child` must already have empty nodes filtered out.
    fn wrap_stem_node<V: Clone + Send + Sync, A: Allocator>(
        &self,
        stem: &[u8],
        child: Option<TrieNodeODRc<V, A>>,
        val: Option<V>,
    ) -> TrieNodeODRc<V, A>
        where Z: ZipperSubtries<V, A>
    {
        debug_assert!(!stem.is_empty());
        debug_assert!(child.as_ref().map_or(true, |node| !node.as_tagged().node_is_empty()));
        let alloc = self.source.alloc();
        #[cfg(not(feature = "all_dense_nodes"))]
        {
            use crate::line_list_node::LineListNode;
            use crate::trie_node::TrieNode;
            let mut node = LineListNode::new_in(alloc.clone());
            match (child, val) {
                (Some(child), Some(val)) => {
                    //A list node holds a value and onward child at the same key only at length 1
                    let (head, last) = stem.split_at(stem.len() - 1);
                    node.node_set_val(last, val).unwrap_or_else(|_| unreachable!());
                    node.node_set_branch(last, child).unwrap_or_else(|_| unreachable!());
                    let leaf = TrieNodeODRc::new_in(node, alloc.clone());
                    if head.is_empty() {
                        return leaf;
                    }
                    let mut parent = LineListNode::new_in(alloc.clone());
                    parent.node_set_branch(head, leaf).unwrap_or_else(|_| unreachable!());
                    TrieNodeODRc::new_in(parent, alloc)
                },
                (None, Some(val)) => {
                    node.node_set_val(stem, val).unwrap_or_else(|_| unreachable!());
                    TrieNodeODRc::new_in(node, alloc)
                },
                (child, None) => {
                    node.node_set_branch(stem, child.unwrap_or_else(TrieNodeODRc::new_empty))
                        .unwrap_or_else(|_| unreachable!());
                    TrieNodeODRc::new_in(node, alloc)
                },
            }
        }
        #[cfg(feature = "all_dense_nodes")]
        {
            use crate::dense_byte_node::DenseByteNode;
            let (&last, head) = stem.split_last().unwrap();
            let mut leaf = DenseByteNode::with_capacity_in(1, alloc.clone());
            match (child, val) {
                (None, None) => { leaf.set_dangling_cf(last); },
                (child, val) => {
                    if let Some(child) = child { leaf.set_child(last, child); }
                    if let Some(val) = val { leaf.set_val(last, val); }
                },
            }
            let mut node = TrieNodeODRc::new_in(leaf, alloc.clone());
            for &b in head.iter().rev() {
                let mut parent = DenseByteNode::with_capacity_in(1, alloc.clone());
                parent.set_child(b, node);
                node = TrieNodeODRc::new_in(parent, alloc.clone());
            }
            node
        }
    }

    /// Builds the subtrie root node for `stem` from an infallible source, or `None` if the
    /// source's root does not exist
    fn stem_node<V: Clone + Send + Sync, A: Allocator>(&self, stem: &[u8]) -> Option<TrieNodeODRc<V, A>>
        where Z: ZipperInfallibleSubtries<V, A> + ZipperSubtries<V, A>
    {
        self.source.path_exists().then(|| {
            let child = self.source.get_focus().into_option()
                .filter(|node| !node.as_tagged().node_is_empty());
            self.wrap_stem_node(stem, child, self.source.val().cloned())
        })
    }

    /// Fallible counterpart of [Self::stem_node] for [ZipperSubtries]
    fn try_stem_node<V: Clone + Send + Sync + Unpin, A: Allocator>(&self, stem: &[u8]) -> Option<Option<TrieNodeODRc<V, A>>>
        where Z: ZipperSubtries<V, A>
    {
        if !self.source.path_exists() {
            return Some(None);
        }
        let (child, root_val) = self.source.try_make_map()?.into_root();
        #[cfg(feature = "graft_root_vals")]
        let val = root_val;
        #[cfg(not(feature = "graft_root_vals"))]
        let val = {
            let _ = root_val;
            self.source.val().cloned()
        };
        Some(Some(self.wrap_stem_node(stem, child, val)))
    }

    /// Outlined slow path for [ZipperReadOnlySubtries::trie_ref_at_path] when the focus is on the prefix
    #[inline(never)]
    fn trie_ref_at_path_from_prefix<'a, V: Clone + Send + Sync + Unpin + 'a, A: Allocator + 'a>(
        &self,
        valid: usize,
        path: &[u8],
    ) -> TrieRef<'a, V, A>
        where Z: ZipperReadOnlySubtries<'a, V, A> + ZipperSubtries<V, A>
    {
        let rest_prefix = &self.prefix[self.origin_depth + valid..];
        let min_len = path.len().min(rest_prefix.len());
        if path[..min_len] == rest_prefix[..min_len] {
            if path.len() >= rest_prefix.len() {
                return self.source.trie_ref_at_path(&path[rest_prefix.len()..]).into();
            }
            if let Some(Some(root)) = self.try_stem_node(&rest_prefix[path.len()..]) {
                return TrieRefOwned::new_with_node_and_val_in(Some(root), None, self.source.alloc()).into();
            }
        }
        TrieRefBorrowed::new_invalid_in(self.source.alloc()).into()
    }
}

impl<'prefix, Z> ZipperConcrete for PrefixZipper<'prefix, Z>
    where
        Z: ZipperConcrete
{
    fn shared_node_id(&self) -> Option<u64> {
        match self.position {
            PrefixPos::Source => self.source.shared_node_id(),
            _ => None,
        }
    }
    fn is_shared(&self) -> bool {
        match self.position {
            PrefixPos::Source => self.source.is_shared(),
            _ => false,
        }
    }
}

impl<'prefix, Z, V> ZipperValues<V> for PrefixZipper<'prefix, Z>
    where
        Z: ZipperValues<V>
{
    fn val(&self) -> Option<&V> {
        if !self.position.is_source() {
            return None;
        }
        self.source.val()
    }
}

impl<'prefix, Z, V> ZipperValuesAt<V> for PrefixZipper<'prefix, Z>
    where
        Z: ZipperValuesAt<V>
{
    fn val_at<K: AsRef<[u8]>>(&self, path: K) -> Option<&V> {
        let path = self.adjust_lookup_path(path.as_ref())?;
        self.source.val_at(path)
    }
}

impl<'prefix, 'source, Z, V> ZipperReadOnlyValues<'source, V>
    for PrefixZipper<'prefix, Z>
    where
        Z: ZipperReadOnlyValues<'source, V>
{
    fn get_val(&self) -> Option<&'source V> {
        //NOTE: This impl mirrors `val`
        if !self.position.is_source() {
            return None;
        }
        self.source.get_val()
    }
    fn get_val_at<K: AsRef<[u8]>>(&self, path: K) -> Option<&'source V> {
        let path = self.adjust_lookup_path(path.as_ref())?;
        self.source.get_val_at(path)
    }
}

impl<'prefix, 'source, Z, V> ZipperReadOnlyConditionalValues<'source, V>
    for PrefixZipper<'prefix, Z>
    where
        Z: ZipperReadOnlyConditionalValues<'source, V>
{
    type WitnessT = Z::WitnessT;
    fn witness<'w>(&self) -> Self::WitnessT { self.source.witness() }
    fn get_val_with_witness<'w>(&self, witness: &'w Self::WitnessT) -> Option<&'w V> where 'source: 'w {
        if !self.position.is_source() {
            return None;
        }
        self.source.get_val_with_witness(witness)
    }
}

impl<'prefix, Z> ZipperPathBuffer for PrefixZipper<'prefix, Z>
    where Z: ZipperMoving
{
    unsafe fn origin_path_assert_len(&self, len: usize) -> &[u8] {
        assert!(self.path.capacity() >= len);
        unsafe{ core::slice::from_raw_parts(self.path.as_ptr(), len) }
    }
    fn prepare_buffers(&mut self) {
        if self.path.len() < self.origin_depth {
            self.prepare_path_buf_cold()
        }
        debug_assert_eq!(&self.prefix[..self.origin_depth], &self.path[..self.origin_depth]);
    }
    fn reserve_buffers(&mut self, path_len: usize, _stack_depth: usize) {
        self.path.reserve(path_len);
    }
}

impl<'prefix, Z> PrefixZipper<'prefix, Z> {
    #[cold]
    fn prepare_path_buf_cold(&mut self) {
        self.path.clear();
        self.path.extend_from_slice(&self.prefix[..self.origin_depth]);
    }
}

impl<'prefix, Z> Zipper for PrefixZipper<'prefix, Z>
    where
        Z: Zipper
{
    fn path_exists(&self) -> bool {
        match self.position {
            //The source stays at its root while the focus is in the prefix, and the prefix only
            // exists if the source's root does
            PrefixPos::Prefix {..} => self.source.path_exists(),
            PrefixPos::PrefixOff {..} => false,
            PrefixPos::Source => self.source.path_exists(),
        }
    }
    fn is_val(&self) -> bool {
        match self.position {
            PrefixPos::Source => self.source.is_val(),
            _ => false,
        }
    }
    fn child_count(&self) -> usize {
        match self.position {
            PrefixPos::Prefix {..} => self.source.path_exists() as usize,
            PrefixPos::PrefixOff {..} => 0,
            PrefixPos::Source => self.source.child_count(),
        }
    }
    fn child_mask(&self) -> ByteMask {
        match self.position {
            PrefixPos::Prefix { valid } if self.source.path_exists() => {
                let byte = self.prefix[self.origin_depth + valid];
                ByteMask::from(byte)
            },
            PrefixPos::Prefix {..} => ByteMask::EMPTY,
            PrefixPos::PrefixOff {..} => ByteMask::EMPTY,
            PrefixPos::Source => self.source.child_mask(),
        }
    }
}

impl<'prefix, Z> ZipperMoving for PrefixZipper<'prefix, Z>
    where
        Z: ZipperMoving
{
    #[inline]
    fn depth(&self) -> usize {
        self.path.len() - self.origin_depth
    }

    fn at_root(&self) -> bool {
        match self.position {
            PrefixPos::Prefix { valid } => valid == 0,
            PrefixPos::PrefixOff {..} => false,
            PrefixPos::Source => self.prefix.len() <= self.origin_depth && self.source.at_root(),
        }
    }

    #[inline]
    fn focus_byte(&self) -> Option<u8> {
        self.path.last().cloned()
    }

    fn reset(&mut self) {
        self.prepare_buffers();
        self.path.truncate(self.origin_depth);
        debug_assert_eq!(self.path, &self.prefix[..self.origin_depth]);
        self.source.reset();
        self.set_valid(0);
    }

    fn val_count(&self) -> usize {
        if self.position.is_invalid() { 0 } else { self.source.val_count() }
    }

    fn descend_to_existing<K: AsRef<[u8]>>(&mut self, patho: K) -> usize {
        if self.position.is_invalid() {
            return 0;
        }
        let mut descended = 0;
        let mut path = patho.as_ref();
        if let PrefixPos::Prefix { valid } = &self.position {
            let valid = *valid;
            let rest_prefix = &self.prefix[self.origin_depth + valid..];
            let overlap = if self.source.path_exists() { find_prefix_overlap(rest_prefix, path) } else { 0 };
            path = &path[overlap..];
            self.set_valid(valid + overlap);
            descended += overlap;
        }
        if self.position.is_source() {
            descended += self.source.descend_to_existing(path);
        }
        self.path.extend_from_slice(&patho.as_ref()[..descended]);
        descended
    }

    fn descend_to<K: AsRef<[u8]>>(&mut self, path: K) {
        let mut path = path.as_ref();
        let existing = self.descend_to_existing(path);
        path = &path[existing..];
        if path.is_empty() {
            return;
        }
        self.path.extend_from_slice(&path);
        self.position = match self.position {
            PrefixPos::Prefix { valid } =>
                PrefixPos::PrefixOff { valid, invalid: path.len() },
            PrefixPos::PrefixOff { valid, invalid } =>
                PrefixPos::PrefixOff { valid, invalid: invalid + path.len() },
            PrefixPos::Source => {
                self.source.descend_to(path);
                PrefixPos::Source
            },
        };
    }

    #[inline]
    fn descend_to_byte(&mut self, k: u8) {
        self.descend_to([k])
    }

    fn descend_indexed_byte(&mut self, child_idx: usize) -> Option<u8> {
        let mask = self.child_mask();
        let byte = mask.indexed_bit::<true>(child_idx)?;
        self.descend_to_byte(byte);
        debug_assert!(self.path_exists());
        Some(byte)
    }

    #[inline]
    fn descend_first_byte(&mut self) -> Option<u8> {
        self.descend_indexed_byte(0)
    }

    fn descend_until_observed<Obs: PathObserver>(&mut self, obs: &mut Obs) -> bool {
        if self.position.is_invalid() {
            return false;
        }
        let descended_prefix = self.consume_prefix(obs);
        //The source's root ends the descent if it holds a value; if it branches or is a leaf,
        // the source's own `descend_until_observed` is already a no-op
        if descended_prefix && self.source.is_val() {
            return true;
        }
        descended_prefix | self.source.descend_until_observed(&mut (&mut self.path, &mut *obs))
    }

    fn descend_until_max_bytes_observed<Obs: PathObserver>(&mut self, max_bytes: usize, obs: &mut Obs) -> bool {
        if max_bytes == 0 {
            return false;
        }
        let (descended_prefix, remaining) = match self.position {
            PrefixPos::Source => (false, max_bytes),
            PrefixPos::Prefix { valid } => {
                if !self.source.path_exists() {
                    return false;
                }
                let rest = &self.prefix[self.origin_depth + valid..];
                let taken_len = max_bytes.min(rest.len());
                let taken = &rest[..taken_len];
                self.path.extend_from_slice(taken);
                obs.descend_to(taken);
                self.set_valid(valid + taken_len);
                let remaining = max_bytes - taken_len;
                if remaining == 0 || self.source.is_val() {
                    return true;
                }
                (true, remaining)
            },
            PrefixPos::PrefixOff {..} => return false,
        };
        descended_prefix | self.source.descend_until_max_bytes_observed(remaining, &mut (&mut self.path, &mut *obs))
    }

    #[inline]
    fn to_next_sibling_byte(&mut self) -> Option<u8> {
        self.to_sibling_byte::<true>()
    }

    #[inline]
    fn to_prev_sibling_byte(&mut self) -> Option<u8> {
        self.to_sibling_byte::<false>()
    }
    fn ascend(&mut self, steps: usize) -> usize {
        let ascended = match self.ascend_n(steps) {
            Err(remaining) => steps - remaining,
            Ok(()) => steps,
        };
        self.path.truncate(self.path.len() - ascended);
        ascended
    }
    #[inline]
    fn ascend_byte(&mut self) -> bool {
        self.ascend(1) == 1
    }
    #[inline]
    fn ascend_until(&mut self) -> usize {
        let Some(ascended) = self.ascend_until_n::<true>() else {
            return 0;
        };
        self.path.truncate(self.path.len() - ascended);
        ascended
    }
    #[inline]
    fn ascend_until_branch(&mut self) -> usize {
        let Some(ascended) = self.ascend_until_n::<false>() else {
            return 0;
        };
        self.path.truncate(self.path.len() - ascended);
        ascended
    }
}

impl<'prefix, Z> ZipperPath for PrefixZipper<'prefix, Z>
    where Z: ZipperMoving
{
    #[inline]
    fn path(&self) -> &[u8] {
        &self.path[self.origin_depth..]
    }
}

/// An interface for a [Zipper] to support accessing the full path buffer used to create the zipper
impl<'prefix, Z> ZipperAbsolutePath for PrefixZipper<'prefix, Z>
    where Z: ZipperAbsolutePath
{
    fn origin_path(&self) -> &[u8] {
        &self.path
    }
    fn root_prefix_path(&self) -> &[u8] {
        &self.path[..self.origin_depth]
    }
}

impl<'prefix, Z> ZipperIteration for PrefixZipper<'prefix, Z>
    where Z: ZipperIteration
{
    fn to_next_val_observed<Obs: PathObserver>(&mut self, obs: &mut Obs) -> bool {
        let found = 'search: {
            //Inside the source, delegate directly without checking the prefix or path existence.
            if !self.position.is_source() {
                if let PrefixPos::PrefixOff { valid, invalid } = self.position {
                    let mismatch = self.origin_depth + valid;
                    if self.path[mismatch] >= self.prefix[mismatch] {
                        break 'search false;
                    }
                    //The source sorts after the focus; retract the invalid suffix before entering it.
                    self.ascend(invalid);
                    obs.ascend(invalid);
                }
                if !self.consume_prefix(obs) {
                    break 'search false;
                }
                if self.source.is_val() {
                    break 'search true;
                }
            }
            self.source.to_next_val_observed(&mut (&mut self.path, &mut *obs))
        };
        if !found {
            let depth = self.depth();
            self.reset();
            obs.ascend(depth);
        }
        found
    }

    fn descend_last_path_observed<Obs: PathObserver>(&mut self, obs: &mut Obs) -> bool {
        if self.position.is_invalid() {
            return false;
        }
        self.consume_prefix(obs) | self.source.descend_last_path_observed(&mut (&mut self.path, &mut *obs))
    }

    fn descend_first_k_path_observed<Obs: PathObserver>(&mut self, k: usize, obs: &mut Obs) -> bool {
        if k == 0 {
            return false;
        }
        match self.position {
            PrefixPos::PrefixOff {..} => false,
            PrefixPos::Source => {
                self.source.descend_first_k_path_observed(k, &mut (&mut self.path, &mut *obs))
            },
            PrefixPos::Prefix { valid } => {
                if !self.source.path_exists() {
                    return false;
                }
                //The prefix is a single forced path, so the bytes it contributes always exist and
                // never branch.  Descend as much of `k` as the prefix covers, then ask the source
                // for the rest.
                let rest = &self.prefix[self.origin_depth + valid..];
                let rest_len = rest.len();
                if k <= rest_len {
                    let taken = &rest[..k];
                    self.path.extend_from_slice(taken);
                    obs.descend_to(taken);
                    self.set_valid(valid + k);
                    return true;
                }
                self.path.extend_from_slice(rest);
                obs.descend_to(rest);
                self.position = PrefixPos::Source;
                if self.source.descend_first_k_path_observed(k - rest_len, &mut (&mut self.path, &mut *obs)) {
                    true
                } else {
                    self.path.truncate(self.path.len() - rest_len);
                    self.position = PrefixPos::Prefix { valid };
                    obs.ascend(rest_len);
                    false
                }
            },
        }
    }

    fn to_next_k_path_observed<Obs: PathObserver>(&mut self, k: usize, obs: &mut Obs) -> bool {
        let depth = self.depth();
        if depth < k {
            self.reset();
            obs.ascend(depth);
            return false;
        }
        let rewind = match self.position {
            PrefixPos::PrefixOff { valid, invalid } => {
                //Off the prefix, the only location that can follow the focus is on the prefix: it
                // must sort after the focus, and the common root must be on the prefix (where the
                // focus left it, or above)
                let mismatch = self.origin_depth + valid;
                if k >= invalid && self.path[mismatch] < self.prefix[mismatch] && self.source.path_exists() {
                    self.ascend(invalid);
                    obs.ascend(invalid);
                    if self.descend_first_k_path_observed(invalid, obs) {
                        return true;
                    }
                    k - invalid
                } else {
                    k
                }
            },
            PrefixPos::Source => {
                //Only the portion of `k` inside the source can have alternatives to step to, so
                // `k` is clamped to the source's depth.  Iterating at the clamped depth visits
                // exactly the same positions, because the prefix above it is a single forced path.
                let source_depth = self.source.depth();
                if source_depth > 0 {
                    let clamped = k.min(source_depth);
                    if self.source.to_next_k_path_observed(clamped, &mut (&mut self.path, &mut *obs)) {
                        return true;
                    }
                    k - clamped
                } else {
                    k
                }
            },
            PrefixPos::Prefix {..} => k,
        };
        if rewind > 0 {
            self.ascend(rewind);
            obs.ascend(rewind);
        }
        false
    }
}

//The default impl is built on `to_next_val`, which is implemented natively above, so it picks up
//that implementation without needing its own
impl<'prefix, 'a, V, Z> ZipperReadOnlyIteration<'a, V> for PrefixZipper<'prefix, Z> where Z: ZipperReadOnlyIteration<'a, V>, Self: ZipperReadOnlyValues<'a, V> + ZipperIteration { }

impl<'prefix, 'a, V, Z> ZipperReadOnlyConditionalIteration<'a, V> for PrefixZipper<'prefix, Z> where Z: ZipperReadOnlyConditionalIteration<'a, V>, Self: ZipperReadOnlyConditionalValues<'a, V, WitnessT = Z::WitnessT> + ZipperIteration { }

impl<'prefix, Z, V> ZipperForking<V> for PrefixZipper<'prefix, Z>
    where
        Z: ZipperIteration + ZipperForking<V>
{
    type ReadZipperT<'a> = PrefixZipper<'prefix, Z::ReadZipperT<'a>> where Self: 'a;
    fn fork_read_zipper<'a>(&'a self) -> Option<<Self as ZipperForking<V>>::ReadZipperT<'a>> {
        if !self.path_exists() { return None; }
        // Keep the path to the new root for absolute paths and reset. Only the
        // prefix after that root remains part of the child's traversal space.
        let (prefix, position) = match self.position {
            PrefixPos::Prefix {..} => (self.prefix.clone(), PrefixPos::Prefix { valid: 0 }),
            PrefixPos::Source => (Cow::Owned(self.path.clone()), PrefixPos::Source),
            PrefixPos::PrefixOff {..} => return None,
        };
        Some(PrefixZipper {
            path: self.path.clone(),
            position,
            source: self.source.fork_read_zipper()?,
            prefix,
            origin_depth: self.path.len(),
        })
    }
}

//GOAT, Remove the 'static bound on V and A, as soon as we redo the interior of ReadZipperOwned.
// See GOAT comment above ReadZipperOwned struct definition
impl<'prefix, 'a, V: Clone + Send + Sync + Unpin + 'static, Z, A: Allocator + 'static> zipper_priv::ZipperReadOnlyPriv<'a, V, A> for PrefixZipper<'prefix, Z>
    where
        Z: zipper_priv::ZipperReadOnlyPriv<'a, V, A>,
        Self: ZipperSubtries<V, A>
{
    fn borrow_raw_parts<'z>(&'z self) -> (TaggedNodeRef<'z, V, A>, &'z [u8], Option<&'z V>) { panic!() } //Not sure how we'd implement borrow_raw_parts for a PrefixZipper, in the general case
    fn take_core(&mut self) -> Option<read_zipper_core::ReadZipperCore<'a, 'static, V, A>> {
        if let Some(prefix_path) = self.prefix_path_below_focus() {
            if prefix_path.len() > 0 {
                let temp_map = self.try_make_map();
                return temp_map.and_then(|map| {
                    let mut owned_z: ReadZipperOwned<V, A> = map.into_read_zipper(b"");
                    owned_z.take_core()
                })
            } else {
                self.source.take_core()
            }
        } else {
            self.source.take_core()
        }
    }
}

impl<'prefix, V: Clone + Send + Sync + Unpin, Z, A: Allocator> ZipperSubtries<V, A> for PrefixZipper<'prefix, Z>
    where
        Z: ZipperSubtries<V, A>
{
    #[inline]
    fn native_subtries(&self) -> bool { self.source.native_subtries() }
    #[inline]
    fn try_make_map(&self) -> Option<PathMap<V, A>> {
        if !self.native_subtries() {
            return None
        }
        match self.position {
            PrefixPos::Source => self.source.try_make_map(),
            PrefixPos::Prefix { valid } => {
                let stem = &self.prefix[self.origin_depth + valid..];
                Some(PathMap::new_with_root_in(self.try_stem_node(stem)?, None, self.source.alloc()))
            },
            PrefixPos::PrefixOff { .. } => Some(PathMap::new_in(self.source.alloc())),
        }
    }
    #[inline]
    fn trie_ref(&self) -> Option<TrieRef<'_, V, A>> {
        if !self.native_subtries() {
            return None
        }
        match self.position {
            PrefixPos::Source => self.source.trie_ref(),
            PrefixPos::Prefix { valid } => {
                let stem = &self.prefix[self.origin_depth + valid..];
                Some(match self.try_stem_node(stem)? {
                    Some(root) => TrieRefOwned::new_with_node_and_val_in(Some(root), None, self.source.alloc()).into(),
                    None => TrieRefBorrowed::new_invalid_in(self.source.alloc()).into(),
                })
            },
            PrefixPos::PrefixOff { .. } => Some(TrieRefBorrowed::new_invalid_in(self.source.alloc()).into()),
        }
    }
    #[inline]
    fn alloc(&self) -> A { self.source.alloc() }
}

impl<'prefix, V: Clone + Send + Sync + Unpin, Z, A: Allocator> ZipperInfallibleSubtries<V, A> for PrefixZipper<'prefix, Z>
    where
        Z: ZipperInfallibleSubtries<V, A> + ZipperSubtries<V, A>
{
    #[inline]
    fn make_map(&self) -> PathMap<V, A> {
        match self.position {
            PrefixPos::Source => self.source.make_map(),
            PrefixPos::Prefix { valid } => {
                let stem = &self.prefix[self.origin_depth + valid..];
                PathMap::new_with_root_in(self.stem_node(stem), None, self.source.alloc())
            },
            PrefixPos::PrefixOff { .. } => PathMap::new_in(self.source.alloc()),
        }
    }
    #[inline]
    fn get_trie_ref(&self) -> TrieRef<'_, V, A> {
        match self.position {
            PrefixPos::Source => self.source.get_trie_ref(),
            PrefixPos::Prefix { valid } => {
                let stem = &self.prefix[self.origin_depth + valid..];
                match self.stem_node(stem) {
                    Some(root) => TrieRefOwned::new_with_node_and_val_in(Some(root), None, self.source.alloc()).into(),
                    None => TrieRefBorrowed::new_invalid_in(self.source.alloc()).into(),
                }
            },
            PrefixPos::PrefixOff { .. } => TrieRefBorrowed::new_invalid_in(self.source.alloc()).into(),
        }
    }
    #[inline]
    fn get_focus(&self) -> OpaqueAbstractNodeRef<'_, V, A> {
        match self.position {
            PrefixPos::Source => self.source.get_focus(),
            PrefixPos::Prefix { valid } => {
                let stem = &self.prefix[self.origin_depth + valid..];
                OpaqueAbstractNodeRef(self.stem_node(stem).map_or(AbstractNodeRef::None, AbstractNodeRef::OwnedRc))
            },
            PrefixPos::PrefixOff { .. } => OpaqueAbstractNodeRef(AbstractNodeRef::None),
        }
    }
    #[inline]
    fn get_focus_at<K: AsRef<[u8]>>(&self, path: K) -> OpaqueAbstractNodeRef<'_, V, A> {
        match self.position {
            PrefixPos::Source => self.source.get_focus_at(path),
            PrefixPos::Prefix { valid } => {
                let path = path.as_ref();
                let rest_prefix = &self.prefix[self.origin_depth + valid..];
                let min_len = path.len().min(rest_prefix.len());
                if path[..min_len] == rest_prefix[..min_len] {
                    if path.len() >= rest_prefix.len() {
                        //The location is the source's root or below it
                        return self.source.get_focus_at(&path[rest_prefix.len()..]);
                    }
                    //The location is on the prefix, strictly above the source's root
                    return OpaqueAbstractNodeRef(
                        self.stem_node(&rest_prefix[path.len()..])
                            .map_or(AbstractNodeRef::None, AbstractNodeRef::OwnedRc)
                    );
                }
                OpaqueAbstractNodeRef(AbstractNodeRef::None)
            },
            PrefixPos::PrefixOff { .. } => OpaqueAbstractNodeRef(AbstractNodeRef::None),
        }
    }
    #[inline]
    fn try_borrow_focus(&self) -> Option<OpaqueTrieNodeRef<'_, V, A>> {
        //The nodes along the prefix are not stored anywhere, so there is nothing to borrow
        if self.position.is_source() { self.source.try_borrow_focus() } else { None }
    }
}

impl<'prefix, 'a, V: Clone + Send + Sync + Unpin + 'a, Z, A: Allocator + 'a> ZipperReadOnlySubtries<'a, V, A> for PrefixZipper<'prefix, Z>
    where
        Z: ZipperReadOnlySubtries<'a, V, A>,
        Self: zipper_priv::ZipperReadOnlyPriv<'a, V, A> + ZipperSubtries<V, A>,
{
    //A location on the prefix has no counterpart in the source, so the source's own `TrieRefT` can't
    // express it.  It is built as an owned trie instead, as in `get_trie_ref`
    type TrieRefT = TrieRef<'a, V, A>;
    #[inline]
    fn trie_ref_at_path<K: AsRef<[u8]>>(&self, path: K) -> Self::TrieRefT {
        match self.position {
            PrefixPos::Source => self.source.trie_ref_at_path(path).into(),
            PrefixPos::Prefix { valid } => self.trie_ref_at_path_from_prefix(valid, path.as_ref()),
            PrefixPos::PrefixOff { .. } => TrieRefBorrowed::new_invalid_in(self.source.alloc()).into(),
        }
    }
}

crate::zipper::impl_zipper_debug!(
    impl<Z> core::fmt::Debug for PrefixZipper<'_, Z>
        where Z: ZipperAbsolutePath
);

#[cfg(test)]
mod tests {
    use super::PrefixZipper;
    use crate::trie_map::PathMap;
    use crate::zipper::Zipper;
    use crate::zipper::ZipperMoving;
    use crate::zipper::ZipperAbsolutePath;
    use crate::zipper::ZipperIteration;
    use crate::zipper::ZipperPath;
    use crate::zipper::ZipperReadOnlyValues;
    use crate::zipper::ZipperValuesAt;

    //The whole prefix is the root prefix, so these run the shared suites against a `PrefixZipper`
    //whose focus begins in the source
    crate::zipper::zipper_moving_tests::zipper_moving_tests!(prefix_zipper,
        |keys: &[&[u8]]| {
            keys.iter().map(|k| (k, ())).collect::<PathMap<()>>()
        },
        |btm: &mut PathMap<()>, path: &[u8]| -> _ {
            let mut z = PrefixZipper::new(path.to_vec(), btm.read_zipper_at_path(path));
            z.set_root_prefix_path(path).unwrap();
            z
        }
    );

    crate::zipper::zipper_iteration_tests::zipper_iteration_tests!(prefix_zipper,
        |keys: &[&[u8]]| {
            keys.iter().map(|k| (k, ())).collect::<PathMap<()>>()
        },
        |btm: &mut PathMap<()>, path: &[u8]| -> _ {
            let mut z = PrefixZipper::new(path.to_vec(), btm.read_zipper_at_path(path));
            z.set_root_prefix_path(path).unwrap();
            z
        }
    );

    /// Iteration when part of the `prefix` lies below the zipper's root, so the focus starts inside
    /// the prefix and the methods must cross the seam into the source
    #[test]
    fn prefix_zipper_iter_across_seam() {
        let keys: &[&[u8]] = &[b"pre.fix.aa", b"pre.fix.ab", b"pre.fix.b"];
        let btm: PathMap<()> = keys.iter().map(|k| (k, ())).collect();

        let make = || {
            let mut z = PrefixZipper::new(b"pre.fix.".to_vec(), btm.read_zipper_at_path(b"pre.fix."));
            //Only `pre.` is the root prefix, so `fix.` remains part of the zipper's own path
            z.set_root_prefix_path(b"pre.").unwrap();
            z
        };

        //`to_next_val` must traverse the rest of the prefix before reaching source values
        let mut z = make();
        let mut obs = Vec::<u8>::new();
        let mut found = vec![];
        while z.to_next_val_observed(&mut obs) {
            assert_eq!(&obs[..], z.path(), "observer diverged from path");
            found.push(z.path().to_vec());
        }
        assert_eq!(found, vec![b"fix.aa".to_vec(), b"fix.ab".to_vec(), b"fix.b".to_vec()]);

        //`descend_last_path` crosses the seam and lands on the last path by sort order
        let mut z = make();
        let mut obs = Vec::<u8>::new();
        assert!(z.descend_last_path_observed(&mut obs));
        assert_eq!(z.path(), b"fix.b");
        assert_eq!(&obs[..], z.path());

        //k_path where `k` spans the seam: 5 bytes covers `fix.` plus one source byte
        let mut z = make();
        let mut obs = Vec::<u8>::new();
        assert!(z.descend_first_k_path_observed(5, &mut obs));
        assert_eq!(z.path(), b"fix.a");
        assert_eq!(&obs[..], z.path());
        assert!(z.to_next_k_path_observed(5, &mut obs));
        assert_eq!(z.path(), b"fix.b");
        assert_eq!(&obs[..], z.path());
        assert!(!z.to_next_k_path_observed(5, &mut obs));
        assert_eq!(z.path(), b"");
        assert_eq!(&obs[..], z.path());

        //k_path where `k` lands inside the prefix, which is a single forced path with no siblings
        let mut z = make();
        let mut obs = Vec::<u8>::new();
        assert!(z.descend_first_k_path_observed(2, &mut obs));
        assert_eq!(z.path(), b"fi");
        assert_eq!(&obs[..], z.path());
        assert!(!z.to_next_k_path_observed(2, &mut obs));
        assert_eq!(z.path(), b"");
        assert_eq!(&obs[..], z.path());

        //A missing path within the prefix also rewinds to the common root.
        let mut z = make();
        z.descend_to(b"fix.x");
        let mut obs = z.path().to_vec();
        assert!(!z.to_next_k_path_observed(2, &mut obs));
        assert_eq!(z.path(), b"fix");
        assert_eq!(&obs[..], z.path());

        //An oversized step resets the zipper to its root, including the observer.
        assert!(!z.to_next_k_path_observed(99, &mut obs));
        assert_eq!(z.path(), b"");
        assert_eq!(&obs[..], z.path());

        //`k` deeper than anything the source can supply, so the prefix bytes descended on the way
        //must be rewound and the focus left where it started
        let mut z = make();
        let mut obs = Vec::<u8>::new();
        assert_eq!(z.path(), b"");
        assert!(!z.descend_first_k_path_observed(99, &mut obs));
        assert_eq!(z.path(), b"", "a failed descent must leave the focus unmoved");
        assert_eq!(&obs[..], z.path());
    }

    #[test]
    fn prefix_zipper_to_next_val_from_missing_path() {
        fn check<Z: ZipperIteration + ZipperPath + ZipperAbsolutePath>(
            mut z: Z, materialized: &PathMap<u64>, origin: &[u8], start: &[u8],
        ) {
            let mut expected = materialized.read_zipper_at_path(origin);
            z.descend_to(start);
            expected.descend_to(start);
            let mut observed = start.to_vec();
            //Continue after exhaustion as well, checking that iteration restarts at the root.
            for _ in 0..5 {
                assert_eq!(z.to_next_val_observed(&mut observed), expected.to_next_val(), "from {start:?}");
                assert_eq!(z.path(), expected.path(), "from {start:?}");
                assert_eq!(observed, z.path(), "observer from {start:?}");
                assert_eq!(z.root_prefix_path(), origin);
            }
            z.reset();
            z.descend_to(start);
            expected.reset();
            expected.descend_to(start);
            assert_eq!(z.to_next_val(), expected.to_next_val());
            assert_eq!(z.path(), expected.path());
        }

        // Keep the full Cartesian product natively; Miri uses representative
        // cases below, retaining both zipper types and exhaustion/restart checks.
        #[cfg(not(miri))]
        for keys in [
            &[b"ab".as_slice(), b"cd"][..],
            &[b"".as_slice(), b"ab", b"cd"][..],
            &[b"".as_slice()][..],
            &[][..],
        ] {
            let source: PathMap<u64> = keys.iter().map(|key| (key, 1)).collect();
            for (prefix, origin) in [
                (b"p".as_slice(), b"".as_slice()),
                (b"pre.p", b""), (b"pre.p", b"pre."), (b"", b""),
            ] {
                let materialized: PathMap<u64> = keys.iter()
                    .map(|key| ([prefix, key].concat(), 1)).collect();
                for start in [
                    b"ozz".as_slice(), b"qzz", b"pbb", b"pzz", b"p",
                    b"pre.ozz", b"pre.qzz", b"pre.pbb", b"pre.pzz",
                    b"pre.p", b"pre.pab", b"pre.pcd", b"pr", b"",
                ] {
                    let z = PrefixZipper::new(prefix, source.read_zipper()).with_origin(origin).unwrap();
                    check(z, &materialized, origin, start);
                    let z = PrefixZipper::new(prefix, source.clone().into_write_zipper(b""))
                        .with_origin(origin).unwrap();
                    check(z, &materialized, origin, start);
                }
            }
        }

        #[cfg(miri)]
        {
            let branches: &[&[u8]] = &[b"ab", b"cd"];
            let root_and_branches: &[&[u8]] = &[b"", b"ab", b"cd"];
            let root_only: &[&[u8]] = &[b""];
            for (keys, prefix, origin, start) in [
                // Missing paths before/after the prefix and between source values.
                (branches, b"p".as_slice(), b"".as_slice(), b"ozz".as_slice()),
                (branches, b"p", b"", b"qzz"),
                (branches, b"p", b"", b"pbb"),
                // A partially consumed prefix, a missing prefix branch, and a
                // focus inside the prefix before crossing into the source.
                (branches, b"pre.p", b"pre.", b"pbb"),
                (root_and_branches, b"pre.p", b"", b"pre.ozz"),
                (branches, b"pre.p", b"", b"pr"),
                // A value at the seam, a singleton, no prefix, and an empty map.
                (root_and_branches, b"pre.p", b"pre.", b"p"),
                (root_only, b"p", b"", b"pzz"),
                (branches, b"", b"", b"bb"),
                (&[][..], b"", b"", b""),
            ] {
                let source: PathMap<u64> = keys.iter().map(|key| (key, 1)).collect();
                let materialized: PathMap<u64> = keys.iter()
                    .map(|key| ([prefix, key].concat(), 1)).collect();
                let z = PrefixZipper::new(prefix, source.read_zipper()).with_origin(origin).unwrap();
                check(z, &materialized, origin, start);
                let z = PrefixZipper::new(prefix, source.into_write_zipper(b""))
                    .with_origin(origin).unwrap();
                check(z, &materialized, origin, start);
            }
        }
    }

    const PATHS1: &[(&[u8], u64)] = &[
        (b"0000", 0),
        (b"00000", 1),
        (b"00011", 2),
        (b"11111", 3),
        (b"11222", 4),
    ];
    const PATHS2: &[(&[u8], u64)] = &[
        (b"000", 0),
        (b"00000", 0),
        (b"00111", 1),
    ];
    const PATHS3: &[(&[u8], u64)] = &[
        (b"", 0),
        (b"0000", 4),
    ];

    #[test]
    fn test_prefix_zipper1() {
        let map = PathMap::from_iter(PATHS1.iter().map(|&x| x));
        let mut rz = PrefixZipper::new(b"prefix", map.read_zipper());
        rz.set_root_prefix_path(b"pre").unwrap();
        assert_eq!(rz.descend_to_existing(b"fix00000"), 8);
        assert!(rz.ascend_until() > 0);
        assert_eq!(rz.path(), b"fix0000");
        assert_eq!(rz.origin_path(), b"prefix0000");
        assert_eq!(rz.descend_to_existing(b"0"), 1);
        assert!(rz.ascend_until_branch() > 0);
        assert_eq!(rz.path(), b"fix000");
        assert!(rz.ascend_until_branch() > 0);
        assert_eq!(rz.path(), b"fix");
        assert!(rz.ascend_until_branch() > 0);
        assert_eq!(rz.path(), b"");
        assert_eq!(rz.origin_path(), b"pre");
        assert_eq!(rz.ascend_until_branch(), 0);
    }

    #[test]
    fn test_prefix_zipper2() {
        let map = PathMap::from_iter(PATHS2.iter().map(|&x| x));
        let mut rz = PrefixZipper::new(b"prefix", map.read_zipper());
        rz.set_root_prefix_path(b"pre").unwrap();
        assert_eq!(rz.descend_to_existing(b"fix00000"), 8);
        assert!(rz.ascend_until() > 0);
        assert_eq!(rz.path(), b"fix000");
        assert_eq!(rz.origin_path(), b"prefix000");
        assert!(rz.ascend_until() > 0);
        assert_eq!(rz.path(), b"fix00");
        assert!(rz.ascend_until() > 0);
        assert_eq!(rz.path(), b"");
        assert_eq!(rz.ascend_until(), 0);
        assert_eq!(rz.descend_to_existing(b"fix00000"), 8);
        assert!(rz.ascend_until_branch() > 0);
        assert_eq!(rz.path(), b"fix00");
        assert!(rz.ascend_until_branch() > 0);
        assert_eq!(rz.path(), b"");
        assert_eq!(rz.origin_path(), b"pre");
        assert_eq!(rz.ascend_until_branch(), 0);
    }

    #[test]
    fn prefix_zipper_val_at_test() {
        let map = PathMap::from_iter(PATHS3.iter().map(|&x| x));
        let mut rz = PrefixZipper::new(b"prefix", map.read_zipper());

        //Validate that `val_at` and `get_val_at` do the right thing when the focus is in the wrapped zipper
        rz.descend_to(b"prefix");
        assert_eq!(rz.val_at(b"0000"), Some(&4));
        assert_eq!(rz.get_val_at(b"0000"), Some(&4));

        //Now make sure the right thing happens when we are coming from the prefix
        rz.reset();
        assert_eq!(rz.val_at(b"0000"), None);
        assert_eq!(rz.get_val_at(b"0000"), None);
        assert_eq!(rz.val_at(b"prefix0000"), Some(&4));
        assert_eq!(rz.get_val_at(b"prefix0000"), Some(&4));
        assert_eq!(rz.val_at(b"prefix"), Some(&0));
        assert_eq!(rz.get_val_at(b"prefix"), Some(&0));
        assert_eq!(rz.val_at(b"prefoo"), None);
        assert_eq!(rz.get_val_at(b"prefoo"), None);
    }

    /// `descend_until` must return `true` whenever the focus moved.  When the zipper is positioned
    /// within its prefix, consuming the remainder of the prefix *is* a movement, even when the
    /// wrapped source zipper cannot descend any further from its own root.
    #[test]
    fn prefix_zipper_descend_until_within_prefix() {
        //`PATHS1` branches at its root (between `0` and `1`), so the source zipper's `descend_until`
        // returns `false` without moving
        let map = PathMap::from_iter(PATHS1.iter().map(|&x| x));
        assert!(map.read_zipper().child_count() > 1, "source must branch at its root");

        let mut rz = PrefixZipper::new(b"prefix", map.read_zipper());
        assert_eq!(rz.path(), b"");

        let moved = rz.descend_until();

        //The focus advanced across the whole prefix...
        assert_eq!(rz.path(), b"prefix");
        //...so `descend_until` must report that it moved
        assert_eq!(moved, true);
    }

    /// A prefix in front of a source rooted at a missing path doesn't exist either
    #[test]
    fn prefix_zipper_over_missing_source() {
        let mut map = PathMap::<u64>::new();
        map.set_val_at(&[0u8], 1);
        let mut z = PrefixZipper::new(&[0u8, 7][..], map.read_zipper_at_path(&[5u8]));
        assert!(!z.path_exists());
        assert_eq!(z.child_count(), 0);
        assert_eq!(z.descend_first_byte(), None);
        assert!(!z.to_next_step());
        assert!(!z.to_next_val());
        assert!(!z.descend_until());
        assert!(!z.descend_first_k_path(1));
        assert_eq!(z.path(), &[] as &[u8]);
        assert_eq!(z.descend_to_existing(&[0u8, 7]), 0);
        z.descend_to(&[0u8]);
        assert!(!z.path_exists());
        assert_eq!(z.descend_first_byte(), None);

        //With the source present the prefix exists as before
        let mut z = PrefixZipper::new(&[0u8, 7][..], map.read_zipper());
        assert!(z.path_exists());
        assert_eq!(z.descend_first_byte(), Some(0));
        assert!(z.path_exists());
        let mut steps = vec![];
        z.reset();
        while z.to_next_step() { steps.push(z.path().to_vec()); }
        assert_eq!(steps, vec![vec![0], vec![0, 7], vec![0, 7, 0]]);
    }

    /// A fork is rooted at the focus, wherever the focus is
    #[test]
    fn prefix_zipper_fork_at_focus() {
        use crate::zipper::ZipperForking;
        let mut map = PathMap::<u64>::new();
        map.set_val_at(&[], 0);
        map.set_val_at(&[5u8], 1);
        map.set_val_at(&[5u8, 6], 2);
        fn steps<Z: ZipperMoving + ZipperPath>(z: &mut Z) -> Vec<Vec<u8>> {
            let mut v = vec![];
            while z.to_next_step() { v.push(z.path().to_vec()); assert!(v.len() < 16); }
            v
        }
        for owned_prefix in [false, true] {
            for origin in [&[][..], &[2u8][..], &[2u8, 3][..]] {
                for (at, want) in [
                    (&[][..], vec![vec![2], vec![2, 3], vec![2, 3, 5], vec![2, 3, 5, 6]]),
                    (&[2u8][..], vec![vec![3], vec![3, 5], vec![3, 5, 6]]),
                    (&[2u8, 3][..], vec![vec![5], vec![5, 6]]),
                    (&[2u8, 3, 5][..], vec![vec![6]]),
                    (&[2u8, 3, 5, 6][..], vec![]),
                    (&[9u8][..], vec![]),
                ] {
                    if !at.starts_with(origin) { continue; }
                    let prefix = if owned_prefix {
                        std::borrow::Cow::Owned(vec![2u8, 3])
                    } else {
                        std::borrow::Cow::Borrowed(&[2u8, 3][..])
                    };
                    let mut z = PrefixZipper::new(prefix, map.read_zipper());
                    z.set_root_prefix_path(origin).unwrap();
                    z.descend_to(&at[origin.len()..]);
                    let fork = z.fork_read_zipper();
                    assert_eq!(fork.is_some(), z.path_exists(), "{at:?}");
                    let Some(mut f) = fork else { continue };
                    assert!(f.at_root(), "{at:?}");
                    assert_eq!(f.path_exists(), z.path_exists(), "{at:?}");
                    assert_eq!(f.path(), b"");
                    assert_eq!(f.origin_path(), at);
                    assert_eq!(f.root_prefix_path(), at);
                    assert_eq!(f.get_val(), z.get_val());
                    assert_eq!(f.prefix_path_below_focus(), z.prefix_path_below_focus());
                    assert_eq!(steps(&mut f), want, "{at:?}");
                    f.reset();
                    f.descend_to(&[1u8, 1]);
                    assert_eq!(f.ascend(5), 2, "{at:?}");
                    assert!(f.at_root(), "{at:?}");
                    f.descend_to(&[1u8, 1]);
                    f.reset();
                    assert_eq!(f.origin_path(), at);
                    assert_eq!(f.get_val(), z.get_val());

                    f.descend_to(&[2u8, 3, 5, 6][at.len()..]);
                    let mut nested = f.fork_read_zipper().unwrap();
                    assert!(nested.at_root());
                    assert_eq!(nested.path(), b"");
                    assert_eq!(nested.root_prefix_path(), &[2u8, 3, 5, 6]);
                    assert_eq!(nested.get_val(), Some(&2));
                    assert_eq!(nested.ascend(1), 0);
                    nested.descend_to(&[9u8]);
                    assert!(nested.fork_read_zipper().is_none());
                    nested.reset();
                    assert_eq!(nested.get_val(), Some(&2));
                }
            }
        }
        //An empty prefix, including a fork after descending into the source
        let mut z = PrefixZipper::new(&[][..], map.read_zipper());
        z.set_root_prefix_path(&[]).unwrap();
        let mut f = z.fork_read_zipper().expect("focus path exists");
        assert_eq!(steps(&mut f), vec![vec![5], vec![5, 6]]);
        f.reset();
        f.descend_to(&[5u8]);
        let mut nested = f.fork_read_zipper().unwrap();
        assert!(nested.at_root());
        assert_eq!(nested.path(), b"");
        assert_eq!(nested.root_prefix_path(), &[5u8]);
        assert!(nested.to_next_val());
        assert_eq!(nested.path(), &[6u8]);
        assert_eq!(nested.get_val(), Some(&2));
        assert!(!nested.to_next_val());
        nested.reset();
        assert_eq!(nested.origin_path(), &[5u8]);
        assert_eq!(nested.get_val(), Some(&1));
    }

    fn dump(map: &PathMap<u64>) -> Vec<(Vec<u8>, Option<u64>)> {
        let mut z = map.read_zipper();
        let mut out = vec![];
        while z.to_next_step() {
            out.push((z.path().to_vec(), z.get_val().cloned()));
        }
        out
    }

    /// Subtries taken on the prefix are "the rest of the prefix, then the source", with the source's
    /// root value at the end of the prefix; off the prefix there is nothing
    #[test]
    fn prefix_zipper_subtries_from_the_prefix() {
        use crate::utils::ByteMask;
        use crate::zipper::*;
        let src: PathMap<u64> = [(&[][..], 5u64), (&[7u8][..], 1)].into_iter().collect();
        let view = vec![(vec![1], None), (vec![1, 2], Some(5)), (vec![1, 2, 7], Some(1))];
        let mut pz = PrefixZipper::new(&[1u8, 2][..], src.read_zipper());

        assert_eq!(dump(&pz.make_map()), view);
        assert_eq!(dump(&pz.try_make_map().unwrap()), view);
        assert_eq!(dump(&pz.get_trie_ref().make_map()), view);
        let mut dst = PathMap::<u64>::new();
        dst.write_zipper().graft(&pz);
        assert_eq!(dump(&dst), view);
        let mut dst = PathMap::<u64>::new();
        dst.write_zipper().join_into(&pz);
        assert_eq!(dump(&dst), view);
        //`get_focus_at` on the prefix, and at the source's root
        let mut dst = PathMap::<u64>::new();
        dst.write_zipper().graft_src_at(&pz, &[1u8]);
        assert_eq!(dump(&dst), vec![(vec![2], Some(5)), (vec![2, 7], Some(1))]);
        let mut dst = PathMap::<u64>::new();
        dst.write_zipper().graft_src_at(&pz, &[1u8, 2]);
        assert_eq!(dump(&dst), vec![(vec![7], Some(1))]);

        let t = pz.trie_ref_at_path(&[1u8]);
        assert!(t.path_exists());
        assert_eq!(t.val(), None);
        assert_eq!(t.child_mask(), ByteMask::from(2));
        assert_eq!(pz.trie_ref_at_path(&[1u8, 2]).val(), Some(&5));
        assert_eq!(pz.trie_ref_at_path(&[1u8, 2, 7]).val(), Some(&1));
        assert!(!pz.trie_ref_at_path(&[1u8, 3]).path_exists());
        assert!(!pz.trie_ref_at_path(&[7u8]).path_exists());
        //There is no stored node to borrow on the prefix
        assert!(pz.try_borrow_focus().is_none());

        //Off the prefix
        pz.descend_to_byte(0);
        assert!(dump(&pz.make_map()).is_empty());
        assert!(!pz.get_trie_ref().path_exists());
        assert!(!pz.trie_ref_at_path(&[]).path_exists());
        let mut dst: PathMap<u64> = [(&[3u8][..], 3u64)].into_iter().collect();
        dst.write_zipper().graft(&pz);
        assert!(dump(&dst).is_empty());

        //Over an empty source the prefix exists, as a dangling path
        let empty = PathMap::<u64>::new();
        let pz = PrefixZipper::new(&[2u8, 3][..], empty.read_zipper());
        assert!(pz.path_exists());
        let stem = vec![(vec![2], None), (vec![2, 3], None)];
        assert_eq!(dump(&pz.make_map()), stem);
        let mut dst = PathMap::<u64>::new();
        dst.write_zipper().graft(&pz);
        assert_eq!(dump(&dst), stem);
        assert!(pz.trie_ref_at_path(&[2u8, 3]).path_exists());

        //All four (child, val) combinations with 1-byte and long (> MAX_NODE_KEY_BYTES) stems,
        // plus a missing source and a write-zipper source
        let long_stem = vec![b'a'; crate::trie_node::MAX_NODE_KEY_BYTES + 12];
        for stem in [&[9u8][..], &long_stem[..]] {
            for (entries, want_at_stem, want_child) in [
                (&[(&[][..], 5u64), (&[7u8][..], 1)][..], Some(5), Some(1)),
                (&[(&[][..], 5u64)][..], Some(5), None),
                (&[(&[7u8][..], 1)][..], None, Some(1)),
                (&[][..], None, None),
            ] {
                let mut src: PathMap<u64> = entries.iter().copied().collect();
                let pz = PrefixZipper::new(stem, src.read_zipper());
                let mut child_path = stem.to_vec();
                child_path.push(7);
                for map in [pz.make_map(), pz.try_make_map().unwrap(), pz.get_trie_ref().make_map(), pz.trie_ref().unwrap().make_map(), pz.trie_ref_at_path(&[]).make_map()] {
                    assert!(map.path_exists_at(stem));
                    assert_eq!(map.val_at(stem).copied(), want_at_stem);
                    assert_eq!(map.val_at(&child_path).copied(), want_child);
                }
                let wz_pz = PrefixZipper::new(stem, src.write_zipper());
                let map = wz_pz.make_map();
                assert!(map.path_exists_at(stem));
                assert_eq!(map.val_at(stem).copied(), want_at_stem);
                assert_eq!(map.val_at(&child_path).copied(), want_child);
            }
            let missing_src: PathMap<u64> = [(&[0u8][..], 1u64)].into_iter().collect();
            let pz = PrefixZipper::new(stem, missing_src.read_zipper_at_path(&[5u8]));
            assert!(dump(&pz.make_map()).is_empty());
            assert!(dump(&pz.try_make_map().unwrap()).is_empty());
            assert!(!pz.get_trie_ref().path_exists());
            assert!(!pz.trie_ref().unwrap().path_exists());
            assert!(!pz.trie_ref_at_path(&[]).path_exists());
        }
    }

    /// Moves that end, start or look one byte off the prefix, or stop at the source's root
    #[test]
    fn prefix_zipper_moves_around_the_prefix() {
        use crate::utils::ByteMask;
        use crate::zipper::*;
        //`descend_until` stops at the source's root when it has a value or branches
        let src: PathMap<u64> = [(&[][..], 5u64), (&[3u8, 4][..], 6)].into_iter().collect();
        let mut pz = PrefixZipper::new(&[1u8][..], src.read_zipper());
        assert!(pz.descend_until());
        assert_eq!(pz.path(), &[1]);
        assert_eq!(pz.val(), Some(&5));
        assert!(pz.descend_until());
        assert_eq!(pz.path(), &[1, 3, 4]);
        let src: PathMap<u64> = [(&[3u8][..], 1u64), (&[4u8][..], 2)].into_iter().collect();
        let mut pz = PrefixZipper::new(&[1u8, 2][..], src.read_zipper());
        assert!(pz.descend_until_max_bytes(5));
        assert_eq!(pz.path(), &[1, 2]);
        assert_eq!(pz.child_count(), 2);

        //`descend_until_max_bytes_observed` mid-prefix, across the seam, and inside the source
        let src: PathMap<u64> = [(&[3u8, 4, 5][..], 1u64)].into_iter().collect();
        let mut pz = PrefixZipper::new(&[1u8, 2][..], src.read_zipper());
        let mut obs = Vec::<u8>::new();
        assert!(!pz.descend_until_max_bytes_observed(0, &mut obs));
        assert!(pz.descend_until_max_bytes_observed(1, &mut obs));
        assert_eq!(pz.path(), &[1]);
        assert_eq!(obs, &[1]);
        assert!(pz.descend_until_max_bytes_observed(2, &mut obs));
        assert_eq!(pz.path(), &[1, 2, 3]);
        assert_eq!(obs, &[1, 2, 3]);
        assert!(pz.descend_until_max_bytes_observed(1, &mut obs));
        assert_eq!(pz.path(), &[1, 2, 3, 4]);
        assert_eq!(obs, &[1, 2, 3, 4]);
        assert!(pz.descend_until_max_bytes_observed(5, &mut obs));
        assert_eq!(pz.path(), &[1, 2, 3, 4, 5]);
        assert_eq!(obs, &[1, 2, 3, 4, 5]);

        //One byte off the prefix, the next prefix byte is a sibling
        let src: PathMap<u64> = [(&[9u8][..], 1u64), (&[8u8][..], 2)].into_iter().collect();
        let mut pz = PrefixZipper::new(&[2u8][..], src.read_zipper());
        pz.descend_to_byte(0);
        assert_eq!(pz.to_next_sibling_byte(), Some(2));
        assert_eq!(pz.path(), &[2]);
        assert_eq!(pz.child_mask(), ByteMask::from_iter([8u8, 9]));
        assert_eq!(pz.to_next_sibling_byte(), None);
        assert_eq!(pz.to_prev_sibling_byte(), None);
        pz.reset();
        pz.descend_to_byte(3);
        assert_eq!(pz.to_next_sibling_byte(), None);
        assert_eq!(pz.to_prev_sibling_byte(), Some(2));
        assert_eq!(pz.get_val_at(&[9u8]), Some(&1));
        pz.reset();
        pz.descend_to(&[0u8, 0]);
        assert_eq!(pz.to_next_sibling_byte(), None);
        pz.reset();
        pz.descend_to_byte(0);
        assert!(pz.to_next_step());
        assert_eq!(pz.path(), &[2]);
        pz.reset();
        pz.descend_to_byte(3);
        assert!(pz.to_prev_step());
        assert_eq!(pz.path(), &[2, 9]);
        pz.reset();
        pz.descend_to_byte(1);
        assert!(pz.to_next_k_path(1));
        assert_eq!(pz.path(), &[2]);
        pz.reset();
        pz.descend_to(&[1u8, 0]);
        assert!(pz.to_next_k_path(2));
        assert_eq!(pz.path(), &[2, 8]);
        pz.reset();
        pz.descend_to(&[1u8, 0]);
        assert!(!pz.to_next_k_path(1));
        assert_eq!(pz.path(), &[1]);
        pz.reset();
        pz.descend_to(&[1u8, 0, 0]);
        let mut obs = pz.path().to_vec();
        assert!(!pz.to_next_k_path_observed(3, &mut obs));
        assert_eq!(pz.path(), &[]);
        assert_eq!(obs, &[]);
        pz.reset();
        pz.descend_to_byte(3);
        assert!(!pz.to_next_k_path(1));
        assert_eq!(pz.path(), &[]);

        //`val_count` off the prefix
        pz.reset();
        assert_eq!(pz.val_count(), 2);
        pz.descend_to_byte(0);
        assert_eq!(pz.val_count(), 0);
        pz.reset();
        pz.descend_to(&[2u8, 9]);
        assert_eq!(pz.val_count(), 1);
    }
}
