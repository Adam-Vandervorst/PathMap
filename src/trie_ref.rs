
use core::slice;
use core::mem::MaybeUninit;

use crate::alloc::{global_alloc, Allocator, GlobalAlloc};
use crate::utils::ByteMask;
use crate::PathMap;
use crate::trie_node::*;
use crate::zipper::*;
use crate::zipper::read_zipper_core::*;
use crate::zipper::zipper_priv::*;

/// A borrowed read-only reference to a location in a trie
///
/// `TrieRef`s are like a read-only [Zipper] that can't move, but it is *much* smaller, cheaper to
/// create, and cheaper to work with.
//
//TODO: If we want to get a `TrieRef` down a little smaller, we can push the tag from [TaggedNodeRef]
// into 3 or 4 unused bits in the pointer.  (i.e. convert it to a SlimPtr)
//
//TODO: We could go even further towards shrinking the `TrieRef` and ultimately get down to 16 Bytes
// total by modifying the TrieNode API to create a "location_ref".  That would look roughly like this:
//
// - The `node_contains_partial_key` method would be expanded into something like:
//  `fn location_for_partial_key(&self, key: &[u8]) -> u64;`  The returned location token
//  would uniquely identify any existing location within the node.
//
// - The returned location token needs to be able to represent any location within the node,
//  not just endpoints.  For a ByteNode, it's easy, it's just a sentinel to indicate pointing
//  at the base of the node, and a u8 for positions one byte below the base.  For the ListNode/
//  aka PairNode, the logic would probably be a bit to indicate whether we're looking at slot0
//  or slot1, and a counter to indicate how many bytes into that slot's key we are pointing at.
//
// - There would be universally recognized sentinel value (universal across all node types) for
//   non-existant paths, which would be the equivalent to `node_contains_partial_key` returning false.
//
// - We'd want another method to reverse the transformation from location token back into a path,
//   This would be needed to initialize the path of a zipper, forked from a TrieRef, and likely
//   elsewhere too if we used location tokens extensively inside the zipper.
//
// - Many accessor functions could take a location token instead of a node_key.  For example,
//   `count_branches`, `node_branches_mask`, `get_node_at_key` (may rename it), `get_node_at_key`,
//   `node_get_child`
//
// - Implementing this change above may have some interactions with `tiny_node` / TinyRefNode,
//   it could lead to some potential simplifications to the code overall, if we can come up with
//   an interface that allows any subtrie within a node to function as a node unto itself.
//   Because currently `TinyRefNode` targets a special case, so we need a fallback for when
//   that case doesn't apply.
//
pub struct TrieRefBorrowed<'a, V: Clone + Send + Sync, A: Allocator = GlobalAlloc> {
    focus_node: Option<&'a TrieNodeODRc<V, A>>,
    val_or_key: ValRefOrKey<'a, V>,
    alloc: A
}

impl<V: Clone + Send + Sync> Default for TrieRefBorrowed<'_, V> {
    fn default() -> Self {
        Self::new_invalid_in(global_alloc())
    }
}

/// A TrieRef will never have both a non-zero-len node_key and a non-None value reference
#[repr(C)]
union ValRefOrKey<'a, V> {
    /// A length byte, followed by the key bytes themselves
    node_key: (u8, [MaybeUninit<u8>; MAX_NODE_KEY_BYTES]),
    /// [`VAL_SENTINEL`], followed by the reference to the value
    val_ref: (u64, Option<&'a V>)
}

/// Marks the first part of the `val_ref` variant of the [ValRefOrKey] enum.  This will never occur
/// by accident because the length byte at the beginning of the `node_key` variant has limited range
const VAL_SENTINEL: u64 = 0xFFFFFFFFFFFFFFFF;

impl<V> Clone for ValRefOrKey<'_, V> {
    #[inline]
    fn clone(&self) -> Self {
        *self
    }
}
impl<V> Copy for ValRefOrKey<'_, V> {}

impl<V> ValRefOrKey<'_, V> {
    /// Returns `true` if the union contains a val, otherwise `false`
    #[inline]
    fn is_val(&self) -> bool {
        if unsafe{ self.node_key.0 } == 0xFF {
            debug_assert_eq!(VAL_SENTINEL, unsafe{ self.val_ref.0 });
            true
        } else {
            false
        }
    }
}

/// Internal function to encapsulate the logic to walk a path and then make a new TrieRef.  Abstracted so it can
/// create either kind of TrieRef (owned or borrowed)
#[inline(always)]
fn trie_ref_from_key_and_path_in<'a, 'paths, V, A, R, RootValF, BuildF, InvalidF>(
    mut node: &'a TrieNodeODRc<V, A>,
    root_val_f: RootValF,
    node_key: &'paths [u8],
    path: &'paths [u8],
    alloc: A,
    build: BuildF,
    invalid: InvalidF,
) -> R
where
    V: Clone + Send + Sync,
    A: Allocator + 'a,
    RootValF: FnOnce() -> Option<&'a V>,
    BuildF: FnOnce(&'a TrieNodeODRc<V, A>, &[u8], Option<&'a V>, A) -> R,
    InvalidF: FnOnce(A) -> R,
{
    // A focus key longer than any key in a node cannot exist here.
    if node_key.len() > MAX_NODE_KEY_BYTES {
        return invalid(alloc);
    }
    let mut path = path;
    let node_key_len = node_key.len();
    let path_len = path.len();
    let mut temp_key_buf: [MaybeUninit<u8>; MAX_NODE_KEY_BYTES] = [MaybeUninit::uninit(); MAX_NODE_KEY_BYTES];
    if node_key_len > 0 && path_len > 0 {
        let available = MAX_NODE_KEY_BYTES - node_key_len;
        if path_len <= available {
            // The candidate fits in the node-key buffer. Let the normal walker handle child boundaries.
            path = unsafe {
                // SAFETY: node_key_len + path_len <= MAX_NODE_KEY_BYTES.
                let dst = temp_key_buf.as_mut_ptr().cast::<u8>();
                core::ptr::copy_nonoverlapping(node_key.as_ptr(), dst, node_key_len);
                core::ptr::copy_nonoverlapping(path.as_ptr(), dst.add(node_key_len), path_len);
                core::slice::from_raw_parts(dst, node_key_len + path_len)
            };
        } else {
            let next_node_path = unsafe {
                // SAFETY: the copies exactly fill the stack buffer.
                let dst = temp_key_buf.as_mut_ptr().cast::<u8>();
                core::ptr::copy_nonoverlapping(node_key.as_ptr(), dst, node_key_len);
                core::ptr::copy_nonoverlapping(path.as_ptr(), dst.add(node_key_len), available);
                core::slice::from_raw_parts(dst, MAX_NODE_KEY_BYTES)
            };
            match node.as_tagged().node_get_child(next_node_path) {
                // The combined key is longer than the buffer, so a child found within
                // this buffer necessarily leaves part of `path` to traverse.
                Some((consumed, next)) if consumed >= node_key_len => {
                    node = next;
                    path = &path[consumed - node_key_len..];
                }
                _ => return invalid(alloc),
            }
        }
    } else if path_len == 0 {
        path = node_key;
    }

    let (node, key, val) = if path.is_empty() {
        (node, &[] as &[u8], root_val_f())
    } else {
        node_along_path(node, path, None, false)
    };
    if key.len() > MAX_NODE_KEY_BYTES ||
        (!key.is_empty() && !node.as_tagged().node_contains_partial_key(key))
    {
        invalid(alloc)
    } else {
        build(node, key, val, alloc)
    }
}

impl<V: Clone + Send + Sync, A: Allocator> Clone for TrieRefBorrowed<'_, V, A> {
    #[inline]
    fn clone(&self) -> Self {
        Self{
            focus_node: self.focus_node,
            val_or_key: self.val_or_key,
            alloc: self.alloc.clone(),
        }
    }
}
impl<V: Clone + Send + Sync, A: Allocator + Copy> Copy for TrieRefBorrowed<'_, V, A> {}

impl<'a, V: Clone + Send + Sync + 'a, A: Allocator + 'a> TrieRefBorrowed<'a, V, A> {
    /// Borrow the underlying node when the focus is exactly at its boundary.
    /// The focus value is stored outside this node and is not included.
    #[inline]
    pub(crate) fn aligned_node(&self) -> Option<TaggedNodeRef<'a, V, A>> {
        self.focus_node
            .filter(|_| self.node_key().is_empty())
            .map(|node| node.as_tagged())
    }

    /// Makes a new TrieRefBorrowed from its parts
    #[inline(always)]
    fn new_from_parts(
        node: &'a TrieNodeODRc<V, A>,
        key: &[u8],
        val: Option<&'a V>,
        alloc: A,
    ) -> Self {
        let val_or_key = if !key.is_empty() {
            let mut node_key_bytes = [MaybeUninit::uninit(); MAX_NODE_KEY_BYTES];
            unsafe {
                core::ptr::copy_nonoverlapping(
                    key.as_ptr(),
                    node_key_bytes.as_mut_ptr().cast::<u8>(),
                    key.len(),
                );
            }
            ValRefOrKey { node_key: (key.len() as u8, node_key_bytes) }
        } else {
            ValRefOrKey { val_ref: (VAL_SENTINEL, val) }
        };

        Self { focus_node: Some(node), val_or_key, alloc }
    }

    /// Makes a new `TrieRef` that points to no trie node.
    #[inline]
    pub(crate) fn new_invalid_in(alloc: A) -> Self {
        Self {
            focus_node: None,
            val_or_key: ValRefOrKey { node_key: (0, [MaybeUninit::uninit(); MAX_NODE_KEY_BYTES]) },
            alloc,
        }
    }
    /// Internal function to implement [ZipperReadOnlySubtries::trie_ref_at_path] for all the types that need it
    ///
    /// The root value is computed lazily because it is only needed if the combined `node_key + path`
    /// resolves to the current node root rather than to a non-empty key within that node.
    pub(crate) fn new_with_key_and_path_in<'paths>(
        node: &'a TrieNodeODRc<V, A>,
        root_val_f: impl FnOnce() -> Option<&'a V>,
        node_key: &'paths [u8],
        path: &'paths [u8],
        alloc: A,
    ) -> Self {
        trie_ref_from_key_and_path_in(
            node,
            root_val_f,
            node_key,
            path,
            alloc,
            Self::new_from_parts,
            Self::new_invalid_in,
        )
    }

    /// Internal Method to convert a trie ref into an [AbstractNodeRef]
    #[inline]
    pub(crate) fn into_focus(self) -> AbstractNodeRef<'a, V, A> {
        if let Some(focus_node) = self.focus_node {
            let node_key = self.node_key();
            if node_key.is_empty() {
                AbstractNodeRef::BorrowedRc(focus_node)
            } else {
                focus_node.as_tagged().get_node_at_key(node_key)
            }
        } else {
            AbstractNodeRef::None
        }
    }

    /// Internal.  Checks if the `TrieRef` is valid, which is a prerequisite to see if it's pointing
    /// at an existing path
    #[inline]
    fn is_valid(&self) -> bool {
        self.focus_node.is_some()
    }
    /// Internal.  Gets the node key from the `TrieRef`
    #[inline]
    fn node_key(&self) -> &[u8] {
        debug_assert!(self.focus_node.is_some());
        if self.val_or_key.is_val() {
            &[]
        } else {
            let key_len = unsafe{ self.val_or_key.node_key.0 } as usize;
            debug_assert!(key_len <= MAX_NODE_KEY_BYTES);
            unsafe{ slice::from_raw_parts(self.val_or_key.node_key.1.as_ptr().cast(), key_len) }
        }
    }
    // /// Internal.  Gets the root val from the `TrieRef`, which is `None` if the `TrieRef` has a [Self::node_key]
    // #[inline]
    // fn root_val(&self) -> Option<&'a V> {
    //     if unsafe{ self.val_or_key.val_ref.0 } == VAL_SENTINEL {
    //         unsafe{ self.val_or_key.val_ref.1 }
    //     } else {
    //         None
    //     }
    // }
}

impl<V: Clone + Send + Sync + Unpin, A: Allocator> Zipper for TrieRefBorrowed<'_, V, A> {
    #[inline]
    fn path_exists(&self) -> bool {
        //A TrieRef created at a non-existent path should not be given a focus_node
        debug_assert!(if let Some(node) = self.focus_node {
            let key = self.node_key();
            key.is_empty() || node.as_tagged().node_contains_partial_key(key)
        } else {
            true
        });
        self.focus_node.is_some()
    }
    fn is_val(&self) -> bool {
        self.get_val().is_some()
    }
    fn child_count(&self) -> usize {
        if let Some(node) = self.focus_node {
            node.as_tagged().count_branches(self.node_key())
        } else {
            0
        }
    }
    fn child_mask(&self) -> ByteMask {
        if let Some(node) = self.focus_node {
            node.as_tagged().node_branches_mask(self.node_key())
        } else {
            ByteMask::EMPTY
        }
    }
}

impl<V: Clone + Send + Sync + Unpin, A: Allocator> ZipperValues<V> for TrieRefBorrowed<'_, V, A> {
    fn val(&self) -> Option<&V> {
        self.get_val()
    }
}

impl<V: Clone + Send + Sync + Unpin, A: Allocator> ZipperValuesAt<V> for TrieRefBorrowed<'_, V, A> {
    fn val_at<K: AsRef<[u8]>>(&self, path: K) -> Option<&V> {
        self.get_val_at(path)
    }
}

impl<V: Clone + Send + Sync + Unpin, A: Allocator> ZipperForking<V> for TrieRefBorrowed<'_, V, A> {
    type ReadZipperT<'a> = ReadZipperUntracked<'a, 'a, V, A> where Self: 'a;
    fn fork_read_zipper<'a>(&'a self) -> Option<Self::ReadZipperT<'a>> {
        let focus_node = self.focus_node?;
        let core_z = read_zipper_core::ReadZipperCore::new_with_node_and_path_internal_in(OwnedOrBorrowed::Borrowed(focus_node), self.node_key(), 0, self.val(), self.alloc.clone());
        Some(Self::ReadZipperT::new_forked_with_inner_zipper(core_z))
    }
}

impl<V: Clone + Send + Sync + Unpin, A: Allocator> ZipperSubtries<V, A> for TrieRefBorrowed<'_, V, A> {
    fn native_subtries(&self) -> bool { true }
    fn try_make_map(&self) -> Option<PathMap<V, A>> { Some(self.make_map()) }
    fn trie_ref(&self) -> Option<TrieRef<'_, V, A>> { Some(self.get_trie_ref()) }
    fn alloc(&self) -> A { self.alloc.clone() }
}

impl<V: Clone + Send + Sync + Unpin, A: Allocator> ZipperInfallibleSubtries<V, A> for TrieRefBorrowed<'_, V, A> {
    fn make_map(&self) -> PathMap<V, A> {
        #[cfg(not(feature = "graft_root_vals"))]
        let root_val = None;
        #[cfg(feature = "graft_root_vals")]
        let root_val = self.val().cloned();

        let root_node = self.get_focus().into_option();
        PathMap::new_with_root_in(root_node, root_val, self.alloc.clone())
    }
    fn get_trie_ref(&self) -> TrieRef<'_, V, A> {
        self.clone().into()
    }
    fn get_focus(&self) -> OpaqueAbstractNodeRef<'_, V, A> {
        if let Some(focus_node) = self.focus_node {
            let node_key = self.node_key();
            if node_key.is_empty() {
                OpaqueAbstractNodeRef(AbstractNodeRef::BorrowedRc(focus_node))
            } else {
                OpaqueAbstractNodeRef(focus_node.as_tagged().get_node_at_key(node_key))
            }
        } else {
            OpaqueAbstractNodeRef(AbstractNodeRef::None)
        }
    }
    fn get_focus_at<K: AsRef<[u8]>>(&self, path: K) -> OpaqueAbstractNodeRef<'_, V, A> {
        if let Some(focus_node) = self.focus_node {
            OpaqueAbstractNodeRef(TrieRefBorrowed::new_with_key_and_path_in(
                focus_node,
                || self.get_val(),
                self.node_key(),
                path.as_ref(),
                self.alloc.clone(),
            ).into_focus())
        } else {
            OpaqueAbstractNodeRef(AbstractNodeRef::None)
        }
    }
    fn try_borrow_focus(&self) -> Option<OpaqueTrieNodeRef<'_, V, A>> {
        if let Some(focus_node) = self.focus_node {
            let node_key = self.node_key();
            if node_key.is_empty() {
                Some(OpaqueTrieNodeRef(focus_node))
            } else {
                match focus_node.as_tagged().node_get_child(node_key) {
                    Some((consumed_bytes, child_node)) => {
                        debug_assert_eq!(consumed_bytes, node_key.len());
                        Some(OpaqueTrieNodeRef(child_node))
                    },
                    None => None
                }
            }
        } else {
            None
        }
    }
}

impl<'a, V: Clone + Send + Sync + Unpin + 'a, A: Allocator + 'a> ZipperReadOnlyValues<'a, V> for TrieRefBorrowed<'a, V, A> {
    #[inline]
    fn get_val(&self) -> Option<&'a V> {
        if let Some(focus_node) = self.focus_node {
            let key = self.node_key();
            if key.is_empty() {
                unsafe {
                    debug_assert_eq!(self.val_or_key.val_ref.0, VAL_SENTINEL);
                    self.val_or_key.val_ref.1
                }
            } else {
                focus_node.as_tagged().node_get_val(key)
            }
        } else {
            None
        }
    }
    fn get_val_at<K: AsRef<[u8]>>(&self, path: K) -> Option<&'a V> {
        if let Some(focus_node) = self.focus_node {
            TrieRefBorrowed::new_with_key_and_path_in(
                focus_node,
                || self.get_val(),
                self.node_key(),
                path.as_ref(),
                self.alloc.clone(),
            ).get_val()
        } else {
            None
        }
    }
}

impl<'a, V: Clone + Send + Sync + Unpin + 'a, A: Allocator + 'a> ZipperReadOnlySubtries<'a, V, A> for TrieRefBorrowed<'a, V, A> {
    type TrieRefT = TrieRefBorrowed<'a, V, A>;
    fn trie_ref_at_path<K: AsRef<[u8]>>(&self, path: K) -> TrieRefBorrowed<'a, V, A> {
        if let Some(focus_node) = self.focus_node {
            Self::new_with_key_and_path_in(
                focus_node,
                || self.get_val(),
                self.node_key(),
                path.as_ref(),
                self.alloc.clone(),
            )
        } else {
            Self::new_invalid_in(self.alloc.clone())
        }
    }
}

impl<V: Clone + Send + Sync + Unpin, A: Allocator> ZipperConcrete for TrieRefBorrowed<'_, V, A> {
    fn shared_node_id(&self) -> Option<u64> {
        self.is_valid().then(|| read_zipper_core::read_zipper_shared_node_id(self)).flatten()
    }
    fn is_shared(&self) -> bool {
        match self.focus_node {
            Some(node) => self.node_key().is_empty() && !node.is_empty() && node.refcount() > 1,
            None => false,
        }
    }
}

impl<'a, V: Clone + Send + Sync + Unpin, A: Allocator + 'a> ZipperReadOnlyPriv<'a, V, A> for TrieRefBorrowed<'a, V, A> {
    fn borrow_raw_parts<'z>(&'z self) -> (TaggedNodeRef<'a, V, A>, &'z [u8], Option<&'a V>) {
        let focus_node = self.focus_node.unwrap();
        (focus_node.as_tagged(), self.node_key(), self.get_val())
    }
    fn take_core(&mut self) -> Option<read_zipper_core::ReadZipperCore<'a, 'static, V, A>> {
        None
    }
}

/// An owned read-only reference to a location in a trie.  See [TrieRef]
///
#[derive(Clone)]
pub struct TrieRefOwned<V: Clone + Send + Sync, A: Allocator = GlobalAlloc> {
    focus_node: Option<TrieNodeODRc<V, A>>,
    val_or_key: ValOrKey<V>,
    alloc: A,
}

/// A TrieRef will never have both a non-zero-len node_key and a non-None value
#[repr(C)]
union ValOrKey<V> {
    /// A length byte, followed by the key bytes themselves
    node_key: (u8, [MaybeUninit<u8>; MAX_NODE_KEY_BYTES]),
    /// [`VAL_SENTINEL`], followed by the reference to the value
    val: (u64, core::mem::ManuallyDrop<Option<V>>)
}

impl<V> Drop for ValOrKey<V> {
    fn drop(&mut self) {
        if self.is_val() {
            unsafe{ core::mem::ManuallyDrop::drop(&mut self.val.1) }
        }
    }
}

impl<V: Clone> Clone for ValOrKey<V> {
    fn clone(&self) -> Self {
        if self.is_val() {
            let val_ref = unsafe{ &self.val.1 } as &Option<V>;
            ValOrKey { val: (VAL_SENTINEL, core::mem::ManuallyDrop::new(val_ref.clone())) }
        } else {
            ValOrKey { node_key: unsafe{ self.node_key } }
        }
    }
}

impl<V> ValOrKey<V> {
    /// Returns `true` if the union contains a val, otherwise `false`
    #[inline]
    fn is_val(&self) -> bool {
        if unsafe{ self.node_key.0 } == 0xFF {
            debug_assert_eq!(VAL_SENTINEL, unsafe{ self.val.0 });
            true
        } else {
            false
        }
    }
}

impl<V: Clone + Send + Sync + Unpin, A: Allocator> From<PathMap<V, A>> for TrieRefOwned<V, A> {
    fn from(map: PathMap<V, A>) -> Self {
        let alloc = map.alloc.clone();
        let (node, val) = map.into_root();
        Self::new_with_node_and_val_in(node, val, alloc)
    }
}

impl<V: Clone + Send + Sync, A: Allocator> TrieRefOwned<V, A> {
    /// Makes a new TrieRefOwned from its parts
    #[inline(always)]
    fn new_from_parts(
        node: &TrieNodeODRc<V, A>,
        key: &[u8],
        val: Option<&V>,
        alloc: A,
    ) -> Self {
        let val_or_key = if !key.is_empty() {
            let mut node_key_bytes = [MaybeUninit::uninit(); MAX_NODE_KEY_BYTES];
            unsafe {
                core::ptr::copy_nonoverlapping(
                    key.as_ptr(),
                    node_key_bytes.as_mut_ptr().cast::<u8>(),
                    key.len(),
                );
            }
            ValOrKey { node_key: (key.len() as u8, node_key_bytes) }
        } else {
            ValOrKey { val: (VAL_SENTINEL, core::mem::ManuallyDrop::new(val.cloned())) }
        };

        Self { focus_node: Some(node.clone()), val_or_key, alloc }
    }

    /// Makes a `TrieRefOwned` to an existing location, from the node below it and its value
    ///
    /// `None` for the node means the location has nothing below it, not that it doesn't exist: the
    /// `TrieRefOwned` is still valid, holds `val`, and gets an empty node.  A caller with a location
    /// that may not exist must check that first, and use [Self::new_invalid_in] if it doesn't.
    #[inline]
    pub(crate) fn new_with_node_and_val_in(focus_node: Option<TrieNodeODRc<V, A>>, val: Option<V>, alloc: A) -> Self {
        let focus_node = match focus_node {
            Some(node) => node,
            #[cfg(feature = "slim_ptrs")]
            None => TrieNodeODRc::new_empty(),
            #[cfg(not(feature = "slim_ptrs"))]
            None => TrieNodeODRc::new_allocated_in(0, 0, alloc.clone()),
        };
        Self { focus_node: Some(focus_node), val_or_key: ValOrKey { val: (VAL_SENTINEL, core::mem::ManuallyDrop::new(val)) }, alloc }
    }
    /// Makes a new `TrieRef` that points to no trie node.
    #[inline]
    pub(crate) fn new_invalid_in(alloc: A) -> Self {
        Self {
            focus_node: None,
            val_or_key: ValOrKey { node_key: (0, [MaybeUninit::uninit(); MAX_NODE_KEY_BYTES]) },
            alloc,
        }
    }
    /// Internal function to implement [ZipperReadOnlySubtries::trie_ref_at_path] for all the types that need it
    pub(crate) fn new_with_key_and_path_in<'a, 'paths>(node: &TrieNodeODRc<V, A>, root_val: Option<&'a V>, node_key: &'paths [u8], path: &'paths [u8], alloc: A) -> Self {
        trie_ref_from_key_and_path_in(
            node,
            || root_val,
            node_key,
            path,
            alloc,
            Self::new_from_parts,
            Self::new_invalid_in,
        )
    }

    /// Internal.  Checks if the `TrieRef` is valid, which is a prerequisite to see if it's pointing
    /// at an existing path
    #[inline]
    fn is_valid(&self) -> bool {
        self.focus_node.is_some()
    }
    /// Internal.  Gets the node key from the `TrieRef`
    #[inline]
    fn node_key(&self) -> &[u8] {
        debug_assert!(self.focus_node.is_some());
        if self.val_or_key.is_val() {
            &[]
        } else {
            let key_len = unsafe{ self.val_or_key.node_key.0 } as usize;
            debug_assert!(key_len <= MAX_NODE_KEY_BYTES);
            unsafe{ slice::from_raw_parts(self.val_or_key.node_key.1.as_ptr().cast(), key_len) }
        }
    }
}

impl<V: Clone + Send + Sync + Unpin, A: Allocator> Zipper for TrieRefOwned<V, A> {
    #[inline]
    fn path_exists(&self) -> bool {
        //A TrieRef created at a non-existent path should not be given a focus_node
        debug_assert!(if let Some(node) = self.focus_node.as_ref() {
            let key = self.node_key();
            key.is_empty() || node.as_tagged().node_contains_partial_key(key)
        } else {
            true
        });
        self.focus_node.is_some()
    }
    fn is_val(&self) -> bool {
        self.val().is_some()
    }
    fn child_count(&self) -> usize {
        if let Some(node) = self.focus_node.as_ref() {
            node.as_tagged().count_branches(self.node_key())
        } else {
            0
        }
    }
    fn child_mask(&self) -> ByteMask {
        if let Some(node) = self.focus_node.as_ref() {
            node.as_tagged().node_branches_mask(self.node_key())
        } else {
            ByteMask::EMPTY
        }
    }
}

impl<V: Clone + Send + Sync + Unpin, A: Allocator> ZipperValues<V> for TrieRefOwned<V, A> {
    fn val(&self) -> Option<&V> {
        if self.focus_node.is_some() {
            let key = self.node_key();
            if key.len() > 0 {
                self.focus_node.as_ref().unwrap().as_tagged().node_get_val(key)
            } else {
                unsafe{
                    debug_assert_eq!(self.val_or_key.val.0, VAL_SENTINEL);
                    let option_ref: &Option<V> = &self.val_or_key.val.1;
                    option_ref.as_ref()
                }
            }
        } else {
            None
        }
    }
}

impl<V: Clone + Send + Sync + Unpin, A: Allocator> ZipperValuesAt<V> for TrieRefOwned<V, A> {
    fn val_at<K: AsRef<[u8]>>(&self, path: K) -> Option<&V> {
        if self.is_valid() {
            TrieRefBorrowed::new_with_key_and_path_in(
                self.focus_node.as_ref().unwrap(),
                || self.val(),
                self.node_key(),
                path.as_ref(),
                self.alloc.clone(),
            ).get_val()
        } else {
            None
        }
    }
}

impl<V: Clone + Send + Sync + Unpin, A: Allocator> ZipperForking<V> for TrieRefOwned<V, A> {
    type ReadZipperT<'a> = ReadZipperUntracked<'a, 'a, V, A> where Self: 'a;
    fn fork_read_zipper<'a>(&'a self) -> Option<Self::ReadZipperT<'a>> {
        let focus_node = self.focus_node.as_ref()?;
        let core_z = read_zipper_core::ReadZipperCore::new_with_node_and_path_internal_in(OwnedOrBorrowed::Borrowed(focus_node), self.node_key(), 0, self.val(), self.alloc.clone());
        Some(Self::ReadZipperT::new_forked_with_inner_zipper(core_z))
    }
}

impl<V: Clone + Send + Sync + Unpin, A: Allocator> ZipperSubtries<V, A> for TrieRefOwned<V, A> {
    fn native_subtries(&self) -> bool { true }
    fn try_make_map(&self) -> Option<PathMap<V, A>> { Some(self.make_map()) }
    fn trie_ref(&self) -> Option<TrieRef<'_, V, A>> { Some(self.get_trie_ref()) }
    fn alloc(&self) -> A { self.alloc.clone() }
}

impl<V: Clone + Send + Sync + Unpin, A: Allocator> ZipperInfallibleSubtries<V, A> for TrieRefOwned<V, A> {
    fn make_map(&self) -> PathMap<V, A> {
        #[cfg(not(feature = "graft_root_vals"))]
        let root_val = None;
        #[cfg(feature = "graft_root_vals")]
        let root_val = self.val().cloned();

        let root_node = self.get_focus().into_option();
        PathMap::new_with_root_in(root_node, root_val, self.alloc.clone())
    }
    fn get_trie_ref(&self) -> TrieRef<'_, V, A> {
        self.clone().into()
    }
    fn get_focus(&self) -> OpaqueAbstractNodeRef<'_, V, A> {
        if self.is_valid() {
            let node_key = self.node_key();
            if node_key.len() > 0 {
                OpaqueAbstractNodeRef(self.focus_node.as_ref().unwrap().as_tagged().get_node_at_key(node_key))
            } else {
                OpaqueAbstractNodeRef(AbstractNodeRef::BorrowedRc(&self.focus_node.as_ref().unwrap()))
            }
        } else {
            OpaqueAbstractNodeRef(AbstractNodeRef::None)
        }
    }
    fn get_focus_at<K: AsRef<[u8]>>(&self, path: K) -> OpaqueAbstractNodeRef<'_, V, A> {
        if self.is_valid() {
            OpaqueAbstractNodeRef(TrieRefBorrowed::new_with_key_and_path_in(
                self.focus_node.as_ref().unwrap(),
                || self.val(),
                self.node_key(),
                path.as_ref(),
                self.alloc.clone(),
            ).into_focus())
        } else {
            OpaqueAbstractNodeRef(AbstractNodeRef::None)
        }
    }
    fn try_borrow_focus(&self) -> Option<OpaqueTrieNodeRef<'_, V, A>> {
        if self.is_valid() {
            let node_key = self.node_key();
            if node_key.len() == 0 {
                self.focus_node.as_ref().map(|node| OpaqueTrieNodeRef(node))
            } else {
                match self.focus_node.as_ref().unwrap().as_tagged().node_get_child(node_key) {
                    Some((consumed_bytes, child_node)) => {
                        debug_assert_eq!(consumed_bytes, node_key.len());
                        Some(OpaqueTrieNodeRef(child_node))
                    },
                    None => None
                }
            }
        } else {
            None
        }
    }
}

/// A [`witness`](ZipperReadOnlyConditionalValues::witness) type used by [`TrieRefOwned`]
pub struct TrieRefWitness<V: Clone + Send + Sync, A: Allocator>(TrieRefOwned<V, A>);

impl<'a, V: Clone + Send + Sync + Unpin + 'a, A: Allocator + 'a> ZipperReadOnlyConditionalValues<'a, V> for TrieRefOwned<V, A> {
    type WitnessT = TrieRefWitness<V, A>;
    fn witness<'w>(&self) -> Self::WitnessT {
        TrieRefWitness(self.clone())
    }
    #[inline]
    fn get_val_with_witness<'w>(&self, witness: &'w TrieRefWitness<V, A>) -> Option<&'w V> where 'a: 'w {
        if self.is_valid() {
            debug_assert_eq!(witness.0.focus_node, self.focus_node);
            witness.0.val()
        } else {
            None
        }
    }
}

impl<'a, V: Clone + Send + Sync + Unpin + 'a, A: Allocator + 'a> ZipperReadOnlySubtries<'a, V, A> for TrieRefOwned<V, A> {
    type TrieRefT = TrieRefOwned<V, A>;
    fn trie_ref_at_path<K: AsRef<[u8]>>(&self, path: K) -> TrieRefOwned<V, A> {
        if self.is_valid() {
            let path = path.as_ref();
            let node_key = self.node_key();
            Self::new_with_key_and_path_in(self.focus_node.as_ref().unwrap(), self.val(), node_key, path, self.alloc.clone())
        } else {
            Self::new_invalid_in(self.alloc.clone())
        }
    }
}

impl<V: Clone + Send + Sync + Unpin, A: Allocator> ZipperConcrete for TrieRefOwned<V, A> {
    fn shared_node_id(&self) -> Option<u64> {
        self.is_valid().then(|| read_zipper_core::read_zipper_shared_node_id(self)).flatten()
    }
    fn is_shared(&self) -> bool {
        match &self.focus_node {
            Some(node) => self.node_key().is_empty() && !node.is_empty() && node.refcount() > 1,
            None => false
        }
    }
}

impl<'a, V: Clone + Send + Sync + Unpin, A: Allocator + 'a> ZipperReadOnlyPriv<'a, V, A> for TrieRefOwned<V, A> {
    fn borrow_raw_parts<'z>(&'z self) -> (TaggedNodeRef<'z, V, A>, &'z [u8], Option<&'z V>) {
        let node = self.focus_node.as_ref().unwrap().as_tagged();
        (node, self.node_key(), self.val())
    }
    fn take_core(&mut self) -> Option<read_zipper_core::ReadZipperCore<'a, 'static, V, A>> {
        None
    }
}

/// An abstract wrapper type over [TrieRefBorrowed] and [TrieRefOwned], with capabilities that are the intersection
/// of the two
#[derive(Clone)]
pub enum TrieRef<'a, V: Clone + Send + Sync, A: Allocator = GlobalAlloc> {
    Borrowed(TrieRefBorrowed<'a, V, A>),
    Owned(TrieRefOwned<V, A>)
}

impl<'a, V: Clone + Send + Sync, A: Allocator> From<TrieRefBorrowed<'a, V, A>> for TrieRef<'a, V, A> {
    #[inline]
    fn from(src: TrieRefBorrowed<'a, V, A>) -> Self {
        TrieRef::Borrowed(src)
    }
}

impl<V: Clone + Send + Sync, A: Allocator> From<TrieRefOwned<V, A>> for TrieRef<'_, V, A> {
    #[inline]
    fn from(src: TrieRefOwned<V, A>) -> Self {
        TrieRef::Owned(src)
    }
}

impl<V: Clone + Send + Sync + Unpin, A: Allocator> From<PathMap<V, A>> for TrieRef<'_, V, A> {
    #[inline]
    fn from(map: PathMap<V, A>) -> Self {
        TrieRefOwned::from(map).into()
    }
}

impl<V: Clone + Send + Sync + Unpin, A: Allocator> Zipper for TrieRef<'_, V, A> {
    #[inline]
    fn path_exists(&self) -> bool {
        match self {
            TrieRef::Borrowed(trie_ref) => trie_ref.path_exists(),
            TrieRef::Owned(trie_ref) => trie_ref.path_exists(),
        }
    }
    #[inline]
    fn is_val(&self) -> bool {
        match self {
            TrieRef::Borrowed(trie_ref) => trie_ref.is_val(),
            TrieRef::Owned(trie_ref) => trie_ref.is_val(),
        }
    }
    #[inline]
    fn child_count(&self) -> usize {
        match self {
            TrieRef::Borrowed(trie_ref) => trie_ref.child_count(),
            TrieRef::Owned(trie_ref) => trie_ref.child_count(),
        }
    }
    #[inline]
    fn child_mask(&self) -> ByteMask {
        match self {
            TrieRef::Borrowed(trie_ref) => trie_ref.child_mask(),
            TrieRef::Owned(trie_ref) => trie_ref.child_mask(),
        }
    }
}

impl<V: Clone + Send + Sync + Unpin, A: Allocator> ZipperValues<V> for TrieRef<'_, V, A> {
    #[inline]
    fn val(&self) -> Option<&V> {
        match self {
            TrieRef::Borrowed(trie_ref) => trie_ref.val(),
            TrieRef::Owned(trie_ref) => trie_ref.val(),
        }
    }
}

impl<V: Clone + Send + Sync + Unpin, A: Allocator> ZipperValuesAt<V> for TrieRef<'_, V, A> {
    #[inline]
    fn val_at<K: AsRef<[u8]>>(&self, path: K) -> Option<&V> {
        match self {
            TrieRef::Borrowed(trie_ref) => trie_ref.val_at(path),
            TrieRef::Owned(trie_ref) => trie_ref.val_at(path),
        }
    }
}

impl<V: Clone + Send + Sync + Unpin, A: Allocator> ZipperForking<V> for TrieRef<'_, V, A> {
    type ReadZipperT<'a> = ReadZipperUntracked<'a, 'a, V, A> where Self: 'a;
    fn fork_read_zipper<'a>(&'a self) -> Option<Self::ReadZipperT<'a>> {
        match self {
            TrieRef::Borrowed(trie_ref) => trie_ref.fork_read_zipper(),
            TrieRef::Owned(trie_ref) => trie_ref.fork_read_zipper(),
        }
    }
}

impl<V: Clone + Send + Sync + Unpin, A: Allocator> ZipperSubtries<V, A> for TrieRef<'_, V, A> {
    #[inline]
    fn native_subtries(&self) -> bool { true }
    #[inline]
    fn try_make_map(&self) -> Option<PathMap<V, A>> { Some(self.make_map()) }
    #[inline]
    fn trie_ref(&self) -> Option<TrieRef<'_, V, A>> { Some(self.get_trie_ref()) }
    #[inline]
    fn alloc(&self) -> A {
        match self {
            TrieRef::Borrowed(trie_ref) => trie_ref.alloc(),
            TrieRef::Owned(trie_ref) => trie_ref.alloc(),
        }
    }
}

impl<V: Clone + Send + Sync + Unpin, A: Allocator> ZipperInfallibleSubtries<V, A> for TrieRef<'_, V, A> {
    #[inline]
    fn make_map(&self) -> PathMap<V, A> {
        match self {
            TrieRef::Borrowed(trie_ref) => trie_ref.make_map(),
            TrieRef::Owned(trie_ref) => trie_ref.make_map(),
        }
    }
    #[inline]
    fn get_trie_ref(&self) -> TrieRef<'_, V, A> {
        self.clone()
    }
    #[inline]
    fn get_focus(&self) -> OpaqueAbstractNodeRef<'_, V, A> {
        match self {
            TrieRef::Borrowed(trie_ref) => trie_ref.get_focus(),
            TrieRef::Owned(trie_ref) => trie_ref.get_focus(),
        }
    }
    #[inline]
    fn get_focus_at<K: AsRef<[u8]>>(&self, path: K) -> OpaqueAbstractNodeRef<'_, V, A> {
        match self {
            TrieRef::Borrowed(trie_ref) => trie_ref.get_focus_at(path),
            TrieRef::Owned(trie_ref) => trie_ref.get_focus_at(path),
        }
    }
    #[inline]
    fn try_borrow_focus(&self) -> Option<OpaqueTrieNodeRef<'_, V, A>> {
        match self {
            TrieRef::Borrowed(trie_ref) => trie_ref.try_borrow_focus(),
            TrieRef::Owned(trie_ref) => trie_ref.try_borrow_focus(),
        }
    }
}

impl<'a, V: Clone + Send + Sync + Unpin + 'a, A: Allocator + 'a> ZipperReadOnlyConditionalValues<'a, V> for TrieRef<'a, V, A> {
    type WitnessT = TrieRefWitness<V, A>;
    fn witness<'w>(&self) -> Self::WitnessT {
        match self {
            TrieRef::Borrowed(trie_ref) => TrieRefWitness(TrieRefOwned::new_invalid_in(trie_ref.alloc.clone())),
            TrieRef::Owned(trie_ref) => trie_ref.witness(),
        }
    }
    #[inline]
    fn get_val_with_witness<'w>(&self, witness: &'w TrieRefWitness<V, A>) -> Option<&'w V> where 'a: 'w {
        match self {
            TrieRef::Borrowed(trie_ref) => trie_ref.get_val(),
            TrieRef::Owned(trie_ref) => trie_ref.get_val_with_witness(witness),
        }
    }
}

impl<'a, V: Clone + Send + Sync + Unpin + 'a, A: Allocator + 'a> ZipperReadOnlySubtries<'a, V, A> for TrieRef<'a, V, A> {
    type TrieRefT = TrieRef<'a, V, A>;
    #[inline]
    fn trie_ref_at_path<K: AsRef<[u8]>>(&self, path: K) -> TrieRef<'a, V, A> {
        match self {
            TrieRef::Borrowed(trie_ref) => TrieRef::Borrowed(trie_ref.trie_ref_at_path(path)),
            TrieRef::Owned(trie_ref) => TrieRef::Owned(trie_ref.trie_ref_at_path(path)),
        }
    }
}

impl<V: Clone + Send + Sync + Unpin, A: Allocator> ZipperConcrete for TrieRef<'_, V, A> {
    fn shared_node_id(&self) -> Option<u64> {
        match self {
            TrieRef::Borrowed(trie_ref) => trie_ref.shared_node_id(),
            TrieRef::Owned(trie_ref) => trie_ref.shared_node_id(),
        }
    }
    fn is_shared(&self) -> bool {
        match self {
            TrieRef::Borrowed(trie_ref) => trie_ref.is_shared(),
            TrieRef::Owned(trie_ref) => trie_ref.is_shared(),
        }
    }
}

impl<'a, V: Clone + Send + Sync + Unpin, A: Allocator + 'a> ZipperReadOnlyPriv<'a, V, A> for TrieRef<'a, V, A> {
    fn borrow_raw_parts<'z>(&'z self) -> (TaggedNodeRef<'z, V, A>, &'z [u8], Option<&'z V>) {
        match self {
            TrieRef::Borrowed(trie_ref) => trie_ref.borrow_raw_parts(),
            TrieRef::Owned(trie_ref) => trie_ref.borrow_raw_parts(),
        }
    }
    fn take_core(&mut self) -> Option<read_zipper_core::ReadZipperCore<'a, 'static, V, A>> {
        None
    }
}


/// Internal macro to implement Debug on TrieRef types
macro_rules! impl_trie_ref_debug {
    (impl $($impl_tail:tt)*) => {
        impl $($impl_tail)* {
            fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
                f.debug_struct(core::any::type_name::<Self>())
                    .field("child_mask", &self.child_mask())
                    .field("shared_node_id", &self.shared_node_id())
                    .finish()
            }
        }
    };
}

impl_trie_ref_debug!(
    impl<V: Clone + Send + Sync + Unpin, A: Allocator> core::fmt::Debug for TrieRefBorrowed<'_, V, A>
);

impl_trie_ref_debug!(
    impl<V: Clone + Send + Sync + Unpin, A: Allocator> core::fmt::Debug for TrieRefOwned<V, A>
);

impl_trie_ref_debug!(
    impl<V: Clone + Send + Sync + Unpin, A: Allocator> core::fmt::Debug for TrieRef<'_, V, A>
);

#[cfg(test)]
mod tests {
    use crate::{trie_node::AbstractNodeRef, utils::ByteMask, zipper::*, PathMap};

    #[test]
    fn trie_ref_test1() {

        let keys = ["Hello", "Hell", "Help", "Helsinki"];
        let map: PathMap<()> = keys.iter().map(|k| (k, ())).collect();

        // With the current node types, there likely isn't any reason the node would be split at "He"
        let trie_ref = map.trie_ref_at_path(b"He");
        #[cfg(not(feature = "all_dense_nodes"))]
        assert_eq!(trie_ref.node_key(), b"He");
        assert_eq!(trie_ref.val(), None);
        assert_eq!(trie_ref.path_exists(), true);

        // "Hel" on the other hand was likely split into its own node
        let trie_ref = map.trie_ref_at_path(b"Hel");
        let node = trie_ref.get_focus();
        assert!(matches!(node.0, AbstractNodeRef::BorrowedRc(_)));
        assert_eq!(trie_ref.val(), None);
        assert_eq!(trie_ref.path_exists(), true);

        // Make sure we get a value at a leaf
        let trie_ref = map.trie_ref_at_path(b"Help");
        assert_eq!(trie_ref.val(), Some(&()));
        assert_eq!(trie_ref.path_exists(), true);

        // Make sure we get a value in the middle of a path
        let trie_ref = map.trie_ref_at_path(b"Hell");
        assert_eq!(trie_ref.val(), Some(&()));
        assert_eq!(trie_ref.path_exists(), true);

        // Try a path that doesn't exist
        let trie_ref = map.trie_ref_at_path(b"Hi");
        assert_eq!(trie_ref.val(), None);
        assert_eq!(trie_ref.path_exists(), false);

        // Try a very long path that doesn't exist but is sure to blow the single-node path buffer
        let trie_ref = map.trie_ref_at_path(b"Hello Mr. Washington, my name is John, but sometimes people call me Jack.  I live in Springfield.");
        assert_eq!(trie_ref.val(), None);
        assert_eq!(trie_ref.path_exists(), false);

        //Try using TrieRefs to descend a trie
        let trie_ref0 = map.trie_ref_at_path(b"H");
        assert_eq!(trie_ref0.val(), None);
        assert_eq!(trie_ref0.path_exists(), true);
        assert_eq!(trie_ref0.child_count(), 1);
        assert_eq!(trie_ref0.child_mask(), ByteMask::from(b'e'));

        //"Hel"
        let trie_ref1 = trie_ref0.trie_ref_at_path(b"el");
        assert_eq!(trie_ref1.val(), None);
        assert_eq!(trie_ref1.path_exists(), true);
        assert_eq!(trie_ref1.child_count(), 3);

        //"Hello"
        let trie_ref2 = trie_ref1.trie_ref_at_path(b"lo");
        assert_eq!(trie_ref2.val(), Some(&()));
        assert_eq!(trie_ref2.path_exists(), true);
        assert_eq!(trie_ref2.child_count(), 0);

        //"HelloOperator"
        let trie_ref3 = trie_ref2.trie_ref_at_path(b"Operator");
        assert_eq!(trie_ref3.val(), None);
        assert_eq!(trie_ref3.path_exists(), false);
        assert_eq!(trie_ref3.child_count(), 0);

        //"HelloOperator, give me number 9"
        let trie_ref4 = trie_ref3.trie_ref_at_path(b", give me number 9");
        assert_eq!(trie_ref4.val(), None);
        assert_eq!(trie_ref4.path_exists(), false);
        assert_eq!(trie_ref4.child_count(), 0);

        //"Hell"
        let trie_ref2 = trie_ref1.trie_ref_at_path(b"l");
        assert_eq!(trie_ref2.val(), Some(&()));
        assert_eq!(trie_ref2.path_exists(), true);
        assert_eq!(trie_ref2.child_count(), 1);
    }

    #[test]
    fn trie_ref_test2() {
        let rs = ["arrow", "bow", "cannon", "roman", "romane", "romanus^", "romulus", "rubens", "ruber", "rubicon", "rubicundus", "rom'i"];
        let btm: PathMap<usize> = rs.into_iter().enumerate().map(|(i, r)| (r.as_bytes(), i) ).collect();

        let trie_ref = btm.trie_ref_at_path([]);
        assert_eq!(trie_ref.val(), None);
        assert_eq!(trie_ref.path_exists(), true);
        assert_eq!(trie_ref.child_count(), 4);

        let trie_ref = trie_ref.trie_ref_at_path([b'a']);
        assert_eq!(trie_ref.val(), None);
        assert_eq!(trie_ref.path_exists(), true);
        assert_eq!(trie_ref.child_count(), 1);

        let trie_ref = btm.trie_ref_at_path(b"r");
        let mut z = trie_ref.fork_read_zipper().expect("focus path exists");
        assert_eq!(z.val_count(), 9);
        z.descend_to(b"om");
        assert_eq!(z.val_count(), 5);
        assert_eq!(z.path(), b"om");
        assert_eq!(z.origin_path(), b"om");

        let new_map = trie_ref.make_map();
        assert_eq!(new_map.val_count(), 9);
    }

    /// Tests that a TrieRef can't be invalidated through a ZipperHead
    #[test]
    fn trie_ref_test3() {
        let mut map = PathMap::<usize>::new();
        map.set_val_at(b"path", 42);
        let zh = map.zipper_head();
        let rz = zh.read_zipper_at_borrowed_path(b"path").unwrap();
        let tr = rz.trie_ref_at_path(b"");
        assert_eq!(tr.val(), Some(&42));

        //Ensure the TrieRef is still intact after the RZ that it came from is gone
        drop(rz);
        assert_eq!(tr.val(), Some(&42));

        //Ensure the TrieRef is intact after path in the trie is overwritten (the TrieRef holds its own node pointer)
        let mut wz = zh.write_zipper_at_exclusive_path(b"path").unwrap();
        wz.set_val(24);
        assert_eq!(wz.val(), Some(&24));
        assert_eq!(tr.val(), Some(&42));
        drop(wz);

        //Ensure the TrieRef didn't interfere with new ReadZippers created from the ZipperHead
        let rz = zh.read_zipper_at_path(b"path").unwrap();
        assert_eq!(rz.val(), Some(&24));
        drop(rz);
        let mut rz = zh.read_zipper_at_path(b"").unwrap();
        rz.descend_to(b"path");
        assert_eq!(rz.path_exists(), true);
        assert_eq!(rz.val(), Some(&24));
        drop(rz);
        assert_eq!(tr.val(), Some(&42));

        //Lastly, check that the TrieRef didn't mess up the map
        let mut wz = zh.write_zipper_at_exclusive_path(b"path").unwrap();
        wz.remove_val(true);
        drop(wz);
        drop(zh);
        assert_eq!(map.val_at(b"path"), None);

        assert_eq!(tr.val(), Some(&42));
    }

    #[test]
    fn trie_ref_val_at_test() {
        fn assert_val_at<T: ZipperValuesAt<i32>>(trie_ref: T) {
            assert_eq!(trie_ref.val(), None);
            assert_eq!(trie_ref.val_at(b"root:a:new_a"), Some(&10));
            assert_eq!(trie_ref.val_at(b"root:a:nested:deep"), Some(&11));
            assert_eq!(trie_ref.val_at(b"root:b:missing"), None);
        }

        let mut borrowed_map = PathMap::<i32>::new();
        borrowed_map.set_val_at(b"root:a:new_a", 10);
        borrowed_map.set_val_at(b"root:a:nested:deep", 11);
        borrowed_map.set_val_at(b"root:c:new_c", 30);
        assert_val_at(borrowed_map.trie_ref_at_path(b""));

        let mut owned_map = PathMap::<i32>::new();
        owned_map.set_val_at(b"root:a:new_a", 10);
        owned_map.set_val_at(b"root:a:nested:deep", 11);
        owned_map.set_val_at(b"root:c:new_c", 30);
        let owned = match TrieRef::from(owned_map) {
            TrieRef::Owned(trie_ref) => trie_ref,
            TrieRef::Borrowed(_) => unreachable!(),
        };
        assert_val_at(owned);
    }

    #[test]
    fn trie_ref_graft_src_at_test() {
        fn assert_graft_src_at<S: ZipperInfallibleSubtries<i32>>(src_ref: S) {
            let mut dst = PathMap::<i32>::new();
            dst.set_val_at(b"root:p:old_p", 1);
            dst.set_val_at(b"root:q:old_q", 2);
            dst.set_val_at(b"root:r:old_r", 3);
            dst.set_val_at(b"root:s:old_s", 4);
            dst.set_val_at(b"root:t:old_t", 5);

            dst.write_zipper_at_path(b"root:p").graft_src_at(&src_ref, b"a");
            dst.write_zipper_at_path(b"root:q").graft_src_at(&src_ref, b"a:nested");
            dst.write_zipper_at_path(b"root:r").graft_src_at(&src_ref, b"branch:mid");
            dst.write_zipper_at_path(b"root:s").graft_src_at(&src_ref, b"missing");

            assert_eq!(dst.val_at(b"root:p:old_p"), None);
            assert_eq!(dst.val_at(b"root:p:new_a"), Some(&10));
            assert_eq!(dst.val_at(b"root:p:nested:deep"), Some(&11));
            assert_eq!(dst.val_at(b"root:p:branch:mid:leaf"), None);
            assert_eq!(dst.val_at(b"root:p:c:new_c"), None);

            assert_eq!(dst.val_at(b"root:q:old_q"), None);
            assert_eq!(dst.val_at(b"root:q:deep"), Some(&11));
            assert_eq!(dst.val_at(b"root:q:new_a"), None);

            assert_eq!(dst.val_at(b"root:r:old_r"), None);
            assert_eq!(dst.val_at(b"root:r:leaf"), Some(&40));
            assert_eq!(dst.val_at(b"root:r:deep"), None);

            assert_eq!(dst.val_at(b"root:s:old_s"), None);
            assert_eq!(dst.val_at(b"root:s"), None);
            assert_eq!(dst.val_at(b"root:s:old_s"), None);

            assert_eq!(dst.val_at(b"root:t:old_t"), Some(&5));
        }

        let mut borrowed_src = PathMap::<i32>::new();
        borrowed_src.set_val_at(b"root:a:new_a", 10);
        borrowed_src.set_val_at(b"root:a:nested:deep", 11);
        borrowed_src.set_val_at(b"root:branch:mid:leaf", 40);
        borrowed_src.set_val_at(b"root:c:new_c", 30);
        assert_graft_src_at(borrowed_src.trie_ref_at_path(b"root:"));

        let mut owned_src = PathMap::<i32>::new();
        owned_src.set_val_at(b"root:a:new_a", 10);
        owned_src.set_val_at(b"root:a:nested:deep", 11);
        owned_src.set_val_at(b"root:branch:mid:leaf", 40);
        owned_src.set_val_at(b"root:c:new_c", 30);
        let owned = match TrieRef::from(owned_src) {
            TrieRef::Owned(trie_ref) => trie_ref,
            TrieRef::Borrowed(_) => unreachable!(),
        };
        assert_graft_src_at(owned.trie_ref_at_path(b"root:"));
    }

    /// `TrieRef::new_with_key_and_path_in` descends one step before handing the rest of
    /// the walk to `node_along_path`, and assumed the child it found was reached at or
    /// beyond the end of `node_key`.  `create_path` materialises an empty node part-way
    /// along a key, so the child can be reached *inside* `node_key`; the release build
    /// then computed `consumed - node_key_len` on a `usize` and indexed a slice at
    /// 18446744073709551612, and the debug build tripped the assertion.
    #[test]
    fn trie_ref_key_crossing_a_node_boundary() {
        //Nothing below: the answer is None
        let mut map = PathMap::<u64>::new();
        map.create_path(&[2u8, 2]);
        let mut wz = map.write_zipper_at_path(&[2u8, 2]);
        wz.descend_to(&[2u8, 1, 3, 1]);
        assert!(!wz.path_exists());
        assert_eq!(wz.val_at(&[1u8, 1]), None);
        assert_eq!(wz.val_at(&[]), None);
        drop(wz);

        //Something below: the answer is what is stored there
        map.insert(&[2u8, 2, 2, 1, 3, 1, 1, 1], 5);
        map.insert(&[2u8, 2, 2, 1, 3, 1, 4], 6);
        let mut wz = map.write_zipper_at_path(&[2u8, 2]);
        wz.descend_to(&[2u8, 1, 3, 1]);
        assert_eq!(wz.val_at(&[1u8, 1]), Some(&5));
        assert_eq!(wz.val_at(&[4u8]), Some(&6));
        assert_eq!(wz.val_at(&[1u8]), None);
        drop(wz);

        //And directly through a TrieRef taken below the empty node
        let tr = map.trie_ref_at_path(&[2u8, 2, 2, 1, 3, 1]);
        assert_eq!(tr.val_at(&[1u8, 1]), Some(&5));
        let tr = map.trie_ref_at_path(&[2u8, 2, 2, 1, 3, 1, 1]);
        assert_eq!(tr.val_at(&[1u8]), Some(&5));
        let tr = map.trie_ref_at_path(&[2u8, 2, 2, 1]);
        assert_eq!(tr.val_at(&[3u8, 1, 4]), Some(&6));
    }

    /// `val_at` on a dangling child of a focus with a value is `None`
    #[test]
    fn trie_ref_val_at_dangling_child_is_none() {
        let mut map = PathMap::<u64>::new();
        map.set_val_at(&[0u8], 7);
        map.create_path(&[0u8, 3]);

        //Read zipper descended to the value-bearing location
        let mut rz = map.read_zipper();
        rz.descend_to(&[0u8]);
        assert_eq!(rz.val(), Some(&7));
        assert!({ let mut z = rz.fork_read_zipper().expect("focus path exists"); z.descend_to(&[3u8]); z.path_exists() });
        assert_eq!(rz.val_at(&[3u8]), None);
        assert_eq!(rz.get_val_at(&[3u8]), None);
        assert_eq!(rz.val_at(&[3u8, 9]), None);
        assert_eq!(rz.val_at(&[5u8]), None);
        assert_eq!(rz.val_at(&[]), Some(&7));
        drop(rz);

        //Write zipper
        let mut wz = map.write_zipper();
        wz.descend_to(&[0u8]);
        assert_eq!(wz.val_at(&[3u8]), None);
        assert_eq!(wz.val_at(&[]), Some(&7));
        drop(wz);

        //TrieRefs, borrowed and owned
        assert_eq!(map.trie_ref_at_path(&[0u8]).val_at(&[3u8]), None);
        assert_eq!(map.trie_ref_at_path(&[0u8]).val_at(&[]), Some(&7));
        assert_eq!(map.trie_ref_at_path(&[]).val_at(&[0u8, 3]), None);
        let owned = match TrieRef::from(map.clone()) {
            TrieRef::Owned(trie_ref) => trie_ref,
            TrieRef::Borrowed(_) => unreachable!(),
        };
        assert_eq!(owned.trie_ref_at_path(&[0u8]).val_at(&[3u8]), None);
        assert_eq!(owned.trie_ref_at_path(&[0u8]).val_at(&[]), Some(&7));
        assert_eq!(owned.val_at(&[0u8, 3]), None);

        //A value stored exactly at a node boundary is still found
        map.set_val_at(&[0u8, 3], 8);
        map.set_val_at(&[0u8, 3, 1], 9);
        let mut rz = map.read_zipper();
        rz.descend_to(&[0u8]);
        assert_eq!(rz.val_at(&[3u8]), Some(&8));
        assert_eq!(rz.val_at(&[3u8, 1]), Some(&9));
        assert_eq!(map.trie_ref_at_path(&[0u8]).val_at(&[3u8]), Some(&8));
    }

    fn assert_invalid_trie_ref<T>(trie_ref: &T)
    where
        T: Zipper
            + ZipperValues<u64>
            + ZipperSubtries<u64>
            + ZipperInfallibleSubtries<u64>
            + ZipperConcrete,
    {
        assert!(!trie_ref.path_exists());
        assert!(!trie_ref.is_val());
        assert_eq!(trie_ref.child_count(), 0);
        assert_eq!(trie_ref.child_mask(), ByteMask::EMPTY);

        assert_eq!(trie_ref.val(), None);
        assert_eq!(trie_ref.val_at(b"anything"), None);

        assert!(trie_ref.native_subtries());
        assert!(trie_ref.try_make_map().unwrap().is_empty());
        assert!(!trie_ref.trie_ref().unwrap().path_exists());
        let _ = trie_ref.alloc();

        assert!(trie_ref.make_map().is_empty());
        assert!(!trie_ref.get_trie_ref().path_exists());
        let _ = trie_ref.get_focus();
        let _ = trie_ref.get_focus_at(b"anything");
        assert!(trie_ref.try_borrow_focus().is_none());

        assert_eq!(trie_ref.shared_node_id(), None);
        assert!(!trie_ref.is_shared());
    }

    #[test]
    fn nonexistent_path_produces_invalid_borrowed_trie_ref() {
        let mut map = PathMap::<u64>::new();
        map.insert(b"hello", 1);
        map.insert(b"helium", 2);

        // A partial key within a physical node is still an existing logical trie node.
        assert!(map.trie_ref_at_path(b"hel").path_exists());

        // "hex" diverges from both stored paths at its final byte.
        let trie_ref = map.trie_ref_at_path(b"hex");
        assert_invalid_trie_ref(&trie_ref);
        assert_eq!(trie_ref.get_val(), None);
        assert_eq!(trie_ref.get_val_at(b"llo"), None);
        assert!(!trie_ref.trie_ref_at_path(b"llo").path_exists());

        // Default construction exercises the explicit invalid constructor as well.
        assert_invalid_trie_ref(&TrieRefBorrowed::<u64>::default());
    }

    #[test]
    fn nonexistent_path_produces_invalid_owned_trie_ref() {
        let mut map = PathMap::<u64>::new();
        map.insert(b"hello", 1);
        map.insert(b"helium", 2);

        let root = TrieRefOwned::from(map);
        let trie_ref = root.trie_ref_at_path(b"hex");
        assert_invalid_trie_ref(&trie_ref);
        assert!(!trie_ref.trie_ref_at_path(b"llo").path_exists());

        let witness = trie_ref.witness();
        assert_eq!(trie_ref.get_val_with_witness(&witness), None);
    }

    #[test]
    fn nonexistent_path_remains_invalid_through_trie_ref_enum() {
        let mut borrowed_map = PathMap::<u64>::new();
        borrowed_map.insert(b"hello", 1);
        let borrowed = borrowed_map.trie_ref_at_path(b"hex");
        let borrowed: TrieRef<'_, u64> = borrowed.into();
        assert_invalid_trie_ref(&borrowed);
        let witness = borrowed.witness();
        assert_eq!(borrowed.get_val_with_witness(&witness), None);
        assert!(!borrowed.trie_ref_at_path(b"llo").path_exists());

        let mut owned_map = PathMap::<u64>::new();
        owned_map.insert(b"hello", 1);
        let owned = TrieRefOwned::from(owned_map).trie_ref_at_path(b"hex");
        let owned: TrieRef<'_, u64> = owned.into();
        assert_invalid_trie_ref(&owned);
        let witness = owned.witness();
        assert_eq!(owned.get_val_with_witness(&witness), None);
        assert!(!owned.trie_ref_at_path(b"llo").path_exists());
    }

    #[test]
    fn owned_trie_ref_reports_shared_root_node() {
        let mut map = PathMap::<u64>::new();
        map.insert(b"hello", 1);

        let alias = map.clone();
        let trie_ref = TrieRefOwned::from(map);

        assert!(trie_ref.is_shared());
        assert_eq!(trie_ref.shared_node_id(), alias.shared_node_id());

        drop(alias);

        assert!(!trie_ref.is_shared());
        assert_eq!(trie_ref.shared_node_id(), None);
    }

    #[test]
    fn borrowed_trie_ref_reports_shared_root_node() {
        let mut map = PathMap::<u64>::new();
        map.insert(b"hello", 1);

        let alias = map.clone();
        let trie_ref = map.trie_ref_at_path(b"");

        assert!(trie_ref.is_shared());
        assert_eq!(trie_ref.shared_node_id(), alias.shared_node_id());

        #[cfg(not(feature = "all_dense_nodes"))]
        {
            // "hel" is a logical position inside the shared physical root node.
            let interior = map.trie_ref_at_path(b"hel");
            assert!(interior.path_exists());
            assert!(!interior.is_shared());
            assert_eq!(interior.shared_node_id(), None);
        }

        drop(alias);

        assert!(!trie_ref.is_shared());
        assert_eq!(trie_ref.shared_node_id(), None);
    }

    /// `val_at` and `trie_ref_at_path` where the focus key plus the path are longer than a node key
    #[test]
    fn trie_ref_long_node_key_and_path() {
        let mut map = PathMap::<u64>::new();
        map.set_val_at(&[0u8; 70], 5);
        map.set_val_at(&[1u8], 6);
        for (focus, rest) in [(10usize, 60usize), (30, 40), (47, 23), (69, 1)] {
            let mut rz = map.read_zipper();
            rz.descend_to(&vec![0u8; focus]);
            assert_eq!(rz.val_at(&vec![0u8; rest]), Some(&5), "{focus}+{rest}");
            assert_eq!(rz.trie_ref_at_path(&vec![0u8; rest]).val(), Some(&5), "{focus}+{rest}");
            assert_eq!(rz.val_at(&vec![0u8; rest + 1]), None, "{focus}+{rest}");
        }
        //A focus far below anything in the trie
        let mut rz = map.read_zipper();
        rz.descend_to(&[7u8; 60]);
        assert_eq!(rz.val_at(&[1u8]), None);
        assert_eq!(rz.val_at(&[7u8; 60]), None);
        assert!(!rz.trie_ref_at_path(&[1u8]).path_exists());
    }

    /// `is_shared` where the focus is the empty sentinel node
    #[test]
    fn trie_ref_is_shared_on_empty_node() {
        let mut map = PathMap::<u64>::new();
        map.set_val_at(&[1u8], 1);
        map.remove_val_at(&[1u8], false);
        let empty = PathMap::<u64>::new();
        for m in [&map, &empty] {
            for path in [&[][..], &[1u8][..]] {
                let t = m.trie_ref_at_path(path);
                let _ = (t.is_shared(), t.shared_node_id());
            }
        }
        let mut src = PathMap::<u64>::new();
        src.set_val_at(&[2u8, 3], 1);
        {
            let mut wz = src.write_zipper_at_path(&[2u8]);
            wz.remove_branches(false);
        }
        let t = src.trie_ref_at_path(&[2u8]);
        let _ = (t.is_shared(), t.shared_node_id());
    }

    /// Every split of a long path into a focus and a lookup path agrees with a lookup from the root
    #[test]
    fn trie_ref_long_key_every_split() {
        #[cfg(miri)]
        const KEY_LENGTHS: &[(u8, usize)] = &[(0, 49)];
        #[cfg(not(miri))]
        const KEY_LENGTHS: &[(u8, usize)] = &[(0, 100), (1, 130), (2, 49), (3, 48), (4, 47)];

        #[cfg(miri)]
        const BRANCH_POINTS: &[usize] = &[30];
        #[cfg(not(miri))]
        const BRANCH_POINTS: &[usize] = &[30, 48, 49, 96];

        #[cfg(miri)]
        fn rest_lengths(remaining: usize) -> impl Iterator<Item = usize> {
            [0, remaining, remaining + 1].into_iter()
        }
        #[cfg(not(miri))]
        fn rest_lengths(remaining: usize) -> impl Iterator<Item = usize> {
            0..=(remaining + 1).min(120)
        }

        let mut map = PathMap::<u64>::new();
        let mut keys: Vec<Vec<u8>> = vec![];
        for &(n, len) in KEY_LENGTHS {
            let mut k = vec![n; len];
            keys.push(k.clone());
            //A branch part way along, and one just past a node key's length
            for &at in BRANCH_POINTS {
                if at < len { k[at] = 9; keys.push(k[..(at + 5).min(len)].to_vec()); k[at] = n; }
            }
        }
        for (i, k) in keys.iter().enumerate() { map.set_val_at(k, i as u64); }
        for k in keys.iter() {
            for focus in 0..=k.len() {
                let mut rz = map.read_zipper();
                rz.descend_to(&k[..focus]);
                for rest in rest_lengths(k.len() - focus) {
                    let mut path = k[focus..].iter().copied().take(rest).collect::<Vec<u8>>();
                    while path.len() < rest { path.push(7); }
                    let mut full = k[..focus].to_vec();
                    full.extend(&path);
                    let want = map.val_at(&full);
                    assert_eq!(rz.val_at(&path), want, "focus {focus} rest {rest} key {}", k.len());
                    assert_eq!(rz.trie_ref_at_path(&path).val(), want, "focus {focus} rest {rest} key {}", k.len());
                }
            }
        }
    }

    /// A `TrieRefOwned` to a location with nothing below it still exists and holds the location's
    /// value: `TrieRefOwned::from` a childless map, and a write zipper's `get_trie_ref` at a leaf.
    /// Both used to give an invalid ref and drop the value
    #[test]
    fn trie_ref_owned_childless_location() {
        let mut m = PathMap::<u64>::new();
        m.set_val_at([], 5);
        for t in [TrieRef::from(m.clone()), TrieRefOwned::from(m.clone()).into()] {
            assert!(t.path_exists());
            assert_eq!(t.val(), Some(&5));
            assert_eq!(t.child_count(), 0);
            assert_eq!(t.val_at([1]), None);
            assert!(!t.trie_ref_at_path([1]).path_exists());
            let mut rz = t.fork_read_zipper().unwrap();
            assert_eq!(rz.val(), Some(&5));
            assert!(!rz.descend_first_byte().is_some());
            #[cfg(feature = "graft_root_vals")]
            assert_eq!(t.make_map().val_at([]), Some(&5));
            assert!(t.make_map().read_zipper().child_count() == 0);
        }

        //An empty map: the root exists, with no value
        let t = TrieRefOwned::from(PathMap::<u64>::new());
        assert!(t.path_exists());
        assert_eq!(t.val(), None);
        assert_eq!(t.child_count(), 0);

        //A write zipper at a leaf, at a dangling path, and at a path that doesn't exist
        let mut m = PathMap::<u64>::new();
        m.set_val_at([2], 66);
        m.create_path([3, 4]);
        let mut wz = m.write_zipper();
        wz.descend_to([2]);
        assert_eq!(wz.val(), Some(&66));
        let t = wz.get_trie_ref();
        assert!(t.path_exists());
        #[cfg(feature = "graft_root_vals")]
        assert_eq!(t.val(), Some(&66));
        assert_eq!(t.child_count(), 0);
        wz.reset();
        wz.descend_to([3, 4]);
        assert!(wz.path_exists());
        let t = wz.get_trie_ref();
        assert!(t.path_exists());
        assert_eq!(t.val(), None);
        wz.reset();
        wz.descend_to([3, 5]);
        assert!(!wz.path_exists());
        let t = wz.get_trie_ref();
        assert!(!t.path_exists());
        assert_eq!(t.val(), None);
        //A location with children is unchanged
        wz.reset();
        wz.descend_to([3]);
        let t = wz.get_trie_ref();
        assert!(t.path_exists());
        assert_eq!(t.child_count(), 1);
    }
}
