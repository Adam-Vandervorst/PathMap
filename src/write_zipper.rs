
use maybe_dangling::MaybeDangling;
use core::ptr::NonNull;

use crate::alloc::{Allocator, GlobalAlloc};
use crate::utils::{ByteMask, BitMask};
use crate::trie_node::*;
use crate::PathMap;
use crate::zipper::*;
use crate::zipper_tracking::*;
use crate::ring::{AlgebraicResult, AlgebraicStatus, DistributiveLattice, Lattice, COUNTER_IDENT, SELF_IDENT};

/// Implemented on [Zipper] types that allow modification of the trie
//GOAT: Long term, the ZipperMoving bound doesn't belong here.  But we'll want to break ZipperWriting into a
// separate trait that allows writing at a specific path that we can also implement in PathMap
pub trait ZipperWriting<V: Clone + Send + Sync, A: Allocator = GlobalAlloc>: WriteZipperPriv<V, A> + ZipperMoving {
    /// A [ZipperHead] that can be created from this zipper
    type ZipperHead<'z> where Self: 'z;

    /// Returns a mutable reference to a value at the zipper's focus, or None if no value exists
    fn get_val_mut(&mut self) -> Option<&mut V>;

    /// Deprecated alias for [ZipperWriting::get_val_mut]
    #[deprecated] //GOAT-old-names
    fn get_value_mut(&mut self) -> Option<&mut V> {
        self.get_val_mut()
    }

    /// Returns a mutable reference to the value at the zipper's focus, inserting `default` if no
    /// value exists
    fn get_val_or_set_mut(&mut self, default: V) -> &mut V;

    /// Deprecated alias for [ZipperWriting::get_val_or_set_mut]
    #[deprecated] //GOAT-old-names
    fn get_value_or_insert(&mut self, default: V) -> &mut V {
        self.get_val_or_set_mut(default)
    }

    /// Returns a mutable reference to the value at the zipper's focus, inserting the result of `func`
    /// if no value exists
    fn get_val_or_set_mut_with<F>(&mut self, func: F) -> &mut V where F: FnOnce() -> V;

    /// Deprecated alias for [ZipperWriting::get_val_or_set_mut_with]
    #[deprecated] //GOAT-old-names
    fn get_value_or_insert_with<F>(&mut self, func: F) -> &mut V where F: FnOnce() -> V {
        self.get_val_or_set_mut_with(func)
    }

    /// Sets the value at the zipper's focus
    ///
    /// Returns `Some(replaced_val)` if an existing value was replaced, otherwise returns `None` if
    /// the value was added without replacing anything.
    fn set_val(&mut self, val: V) -> Option<V> {
        self.set_val_at([], val)
    }

    /// Sets the value at a path relative to the zipper's focus
    ///
    /// Returns `Some(replaced_val)` if an existing value was replaced, otherwise returns `None` if
    /// the value was added without replacing anything.
    fn set_val_at<K: AsRef<[u8]>>(&mut self, path: K, val: V) -> Option<V>;

    /// Deprecated alias for [ZipperWriting::set_val]
    #[deprecated] //GOAT-old-names
    fn set_value(&mut self, val: V) -> Option<V> {
        self.set_val(val)
    }

    /// Removes the value at the zipper's focus.  Does not affect any onward branches.  Returns `Some(val)`
    /// with the value that was removed, otherwise returns `None`
    ///
    /// `prune=false` leaves an emptied focus dangling; `true` applies [Self::prune_path]
    /// afterward, including at a pre-existing dangling tip. See the [pruning guide](https://pathmap-rs.github.io/1.02.06_zipper_writing.html#pruning-behavior).
    fn remove_val(&mut self, prune: bool) -> Option<V>;

    /// Deprecated alias for [ZipperWriting::remove_val]
    #[deprecated] //GOAT-old-names
    fn remove_value(&mut self) -> Option<V> {
        self.remove_val(true)
    }

    /// Creates a [ZipperHead] at the zipper's current focus
    fn zipper_head<'z>(&'z mut self) -> Self::ZipperHead<'z>;

    /// Replaces the subtrie at the zipper's focus with the subtrie at the focus of `read_zipper`
    ///
    /// The destination focus value is replaced with the source focus value, or removed if the
    /// source has no focus value.
    ///
    /// NOTE: If the `read_zipper` is not on an existing path (according to [Zipper::path_exists]) then the
    /// effect will be the same as calling [remove_subtrie](ZipperWriting::remove_subtrie) with
    /// `prune=false`.
    fn graft<Z: ZipperInfallibleSubtries<V, A>>(&mut self, read_zipper: &Z);

    /// Replaces the subtrie at the zipper's focus with the subtrie located at `path`, relative to the focus of
    /// the `src` zipper
    ///
    /// The destination focus value is replaced with the source value at `path`, or removed if the
    /// source has no value there.
    ///
    /// If `path` does not specify an existing path then the effect will be the same as calling
    /// [remove_subtrie](ZipperWriting::remove_subtrie) with `prune=false`.
    fn graft_src_at<Z: ZipperInfallibleSubtries<V, A>, K: AsRef<[u8]>>(&mut self, src: &Z, path: K);

    /// Replaces the subtrie at the zipper's focus with the contents of a [PathMap], consuming the map
    ///
    /// The destination focus value is replaced with the map's root value, or removed if the map has
    /// no root value.
    ///
    /// NOTE: If the `map` is empty then the effect will be the same as calling
    /// [remove_subtrie](ZipperWriting::remove_subtrie) with `prune=false`.
    fn graft_map(&mut self, map: PathMap<V, A>);

    /// Grafts each [PathMap] returned by the `maps` iterator at the corresponding child byte indicated by a 
    /// set bit in `child_mask`.
    ///
    /// If `remove_unset` is `true` then [Zipper::child_mask] will be equal to `child_mask` when this operations
    /// completes.  If it is `false`, then the branches corresponding to set bits will be grafted, but branches
    /// corresponding to unset bits will be left alone.
    ///
    /// Panics if the `maps` iterator returns fewer maps than the number of set bits in `child_mask`
    fn graft_child_maps<I: IntoIterator<Item=PathMap<V, A>>>(&mut self, child_mask: ByteMask, maps: I, remove_unset: bool) {
        if remove_unset {
            self.remove_unmasked_branches(child_mask, false);
        }

        let mut maps_iter = maps.into_iter();
        for child_byte in child_mask.iter() {
            let map = maps_iter.next().expect("maps iterator returned fewer items than the number of set bits in child_mask");
            self.descend_to_byte(child_byte);
            self.graft_map(map);
            self.ascend_byte();
        }
    }

    /// Grafts each branch at the corresponding child byte indicated by a set bit in `child_mask`
    ///
    /// If `remove_unset` is `true` then the branches corresponding to unset bits will not exist after this
    /// function completes.  If it is `false` then the branches corresponding to unset bits will be left alone.
    ///
    /// Set bits that correspond to non-existent branches in `src` will be non-existent in `self` after this
    /// function completes.
    ///
    /// WARNING: The implementation may reserve space based on every set bit in `child_mask`, including for
    /// branches that are absent from `src`. Don't use a mask with vastly more set bits than source branches to
    /// avoid unnecessarily large allocations.
    fn graft_masked_branches<Z: ZipperInfallibleSubtries<V, A>>(&mut self, src: &Z, child_mask: ByteMask, remove_unset: bool) {
        if remove_unset {
            self.remove_branches(false);
        }

        for child_byte in child_mask.iter() {
            self.descend_to_byte(child_byte);
            self.graft_src_at(src, &[child_byte]);
            self.ascend_byte();
        }
    }

    /// Joins (union of) the subtrie at the focus of `read_zipper` into the subtrie at the focus of `self`
    ///
    /// If the `self` zipper is at a path that does not exist, this method behaves like [graft](ZipperWriting::graft).
    fn join_into<Z: ZipperInfallibleSubtries<V, A>>(&mut self, read_zipper: &Z) -> AlgebraicStatus where V: Lattice;

    /// Depracated alias for [ZipperWriting::join_into].  Likely to be removed in the future to make way
    /// for a method that interacts with two read-only arguments and returns a newly constructed subtrie or map.
    #[deprecated] //GOAT-old-names
    fn join<Z: ZipperInfallibleSubtries<V, A>>(&mut self, read_zipper: &Z) -> AlgebraicStatus where V: Lattice {
        self.join_into(read_zipper)
    }

    /// Joins (union of) the contents of a [PathMap] into the trie below the zipper's focus,
    /// consuming the map
    fn join_map_into(&mut self, map: PathMap<V, A>) -> AlgebraicStatus where V: Lattice;

    /// Depracated alias for [ZipperWriting::join_map_into]
    #[deprecated] //GOAT-old-names
    fn join_map(&mut self, map: PathMap<V, A>) -> AlgebraicStatus where V: Lattice {
        self.join_map_into(map)
    }

    /// Joins the subtrie at the focus of `src_zipper` into the subtrie at the focus of `self`, consuming the
    /// subtrie from the `src_zipper`
    ///
    /// `prune=false` leaves an emptied source focus dangling; `true` applies
    /// `src_zipper.prune_path()` afterward, including at a pre-existing dangling tip. See the [pruning guide](https://pathmap-rs.github.io/1.02.06_zipper_writing.html#pruning-behavior).
    fn join_into_take<Z: ZipperInfallibleSubtries<V, A> + ZipperWriting<V, A>>(&mut self, src_zipper: &mut Z, prune: bool) -> AlgebraicStatus where V: Lattice;

    /// Collapses all the paths below the zipper's focus by removing the leading `byte_cnt` bytes from
    /// each path and joins together all of the downstream subtries
    ///
    /// ## Behavior
    ///
    /// Replaces the subtrie at the focus with the join of the subtries `byte_cnt` bytes below
    /// the focus. Values at exactly that depth are joined to replace the focus value.
    /// Paths ending before that depth are removed. A `byte_cnt` of zero is an identity operation.
    ///
    /// Returns `true` if the resulting subtrie contains a focus value or downstream branches,
    /// otherwise returns `false`.
    ///
    /// NOTE: for legacy reasons, this operation is sometimes called `drop_head`
    ///
    /// `prune=false` leaves an emptied focus dangling; `true` applies [Self::prune_path]
    /// afterward, including at a pre-existing dangling tip. See the [pruning guide](https://pathmap-rs.github.io/1.02.06_zipper_writing.html#pruning-behavior).
    fn join_k_path_into(&mut self, byte_cnt: usize, prune: bool) -> bool where V: Lattice;

    /// Collapses all the paths below the zipper's focus by removing the leading `byte_cnt` bytes from
    /// each path and meets together all of the downstream subtries
    ///
    /// Returns `true` if the resulting subtrie contains a focus value or downstream branches,
    /// otherwise returns `false`.
    ///
    /// `prune=false` leaves an emptied focus dangling; `true` applies [Self::prune_path]
    /// afterward, including at a pre-existing dangling tip. See the [pruning guide](https://pathmap-rs.github.io/1.02.06_zipper_writing.html#pruning-behavior).
    fn meet_k_path_into(&mut self, byte_cnt: usize, prune: bool) -> bool where V: Lattice;

    /// Deprecated alias for [ZipperWriting::join_k_path_into]
    #[deprecated] //GOAT-old-names
    fn drop_head(&mut self, byte_cnt: usize) -> bool where V: Lattice {
        self.join_k_path_into(byte_cnt, true)
    }

    /// Inserts `prefix` in front of every path in the subtrie at the focus, including
    /// the path to the focus value.
    ///
    /// The zipper's focus does not move.  An empty prefix is a no-op.
    /// An existing dangling tip is extended by `prefix`, including at an empty map's root.
    /// Returns true if the focus path exists; otherwise returns false and leaves the trie unchanged.
    ///
    /// NOTE: This is the inverse of [Self::join_k_path_into], although it cannot perfectly undo `join_k_path_into`
    /// because `join_k_path_into` loses information about the prior nested structure.  However, `join_k_path_into`
    /// will undo `insert_prefix`.
    fn insert_prefix<K: AsRef<[u8]>>(&mut self, prefix: K) -> bool;

    /// Move the subtrie at the focus upward by n path bytes, deleting all path bytes and associated values,
    /// along with other branches that descend from the deleted path segment.
    ///
    /// Returns the number of bytes ascended, at most `n`. If `n > self.depth()`, the subtrie
    /// is lifted to the zipper's root and the original depth is returned.
    ///
    #[doc = concat!("<div>\n", include_str!("docs/remove_prefix.svg"), "\n</div>")]
    fn remove_prefix(&mut self, n: usize) -> usize;

    /// Meets (retains the intersection of) the subtrie below the zipper's focus with the subtrie downstream
    /// from the focus of `read_zipper`
    ///
    /// `prune=false` leaves an emptied focus dangling; `true` applies [Self::prune_path]
    /// afterward, including at a pre-existing dangling tip. See the [pruning guide](https://pathmap-rs.github.io/1.02.06_zipper_writing.html#pruning-behavior).
    fn meet_into<Z: ZipperInfallibleSubtries<V, A>>(&mut self, read_zipper: &Z, prune: bool) -> AlgebraicStatus where V: Lattice;

    /// Deprecated alias for [ZipperWriting::meet_into].  May be replaced in the future with a different method
    #[deprecated] //GOAT-old-names
    fn meet<Z: ZipperInfallibleSubtries<V, A>>(&mut self, read_zipper: &Z) -> AlgebraicStatus where V: Lattice {
        self.meet_into(read_zipper, true)
    }

    /// Replaces the subtrie at this zipper's focus with the intersection of the subtries at the foci
    /// of `rz_a` and `rz_b`.
    ///
    /// This operation does not inspect the destination's existing contents. Consequently, it never
    /// returns [AlgebraicStatus::Identity]: it returns `Element` for a nonempty intersection and
    /// `None` for an empty one.
    fn meet_2<'z, ZA: ZipperInfallibleSubtries<V, A>, ZB: ZipperInfallibleSubtries<V, A>>(&mut self, rz_a: &ZA, rz_b: &ZB) -> AlgebraicStatus where V: Lattice;

    /// Subtracts the subtrie downstream of the focus of `read_zipper` from the subtrie below the `self` zipper's
    /// focus
    ///
    /// `prune=false` leaves an emptied focus dangling; `true` applies [Self::prune_path]
    /// afterward, including at a pre-existing dangling tip. See the [pruning guide](https://pathmap-rs.github.io/1.02.06_zipper_writing.html#pruning-behavior).
    fn subtract_into<Z: ZipperInfallibleSubtries<V, A>>(&mut self, read_zipper: &Z, prune: bool) -> AlgebraicStatus where V: DistributiveLattice;

    /// Deprecated alias for [ZipperWriting::subtract_into]
    #[deprecated] //GOAT-old-names
    fn subtract<Z: ZipperInfallibleSubtries<V, A>>(&mut self, read_zipper: &Z) -> AlgebraicStatus where V: DistributiveLattice {
        self.subtract_into(read_zipper, true)
    }

    /// Restricts paths in the subtrie at the `self` focus to paths prefixed by a path to a value in `read_zipper`
    ///
    /// NOTE: In the future this method is likely to be replaced by a "restrict" policy which may
    /// be passed as an argument to [ZipperWriting::meet_into]
    fn restrict<Z: ZipperInfallibleSubtries<V, A>>(&mut self, read_zipper: &Z) -> AlgebraicStatus;

    /// Populates the "stem" paths in `self` with the corresponding subtries in `read_zipper`
    ///
    /// NOTE: Any stem path without a corresponding path in `read_zipper` will be removed from `self`.
    /// Returns false if the focus was at a non-existent path in the trie.
    ///
    /// GOAT, I feel like `restricting` might not be a very evocative name here.  The way I think of this
    /// operation is as a bunch of "stems" in the WriteZipper, that get their downstream contents populated
    /// by the corresponding paths in the ReadZipper.  Ideas for names are: "blossom", "fill_in", "expound",
    /// "populate", etc.  I avoided "bloom" and "expand" because those both have other connotations.
    //GOAT, gotta document this much better and decide if a return of AlgebraicStatus is called for.  Probably.
    fn restricting<Z: ZipperInfallibleSubtries<V, A>>(&mut self, read_zipper: &Z) -> bool;

    /// Creates a new [PathMap] from the zipper's focus, removing subtrie at the focus.
    ///
    /// `prune=false` leaves an emptied focus dangling; `true` applies [Self::prune_path]
    /// afterward, including at a pre-existing dangling tip. See the [pruning guide](https://pathmap-rs.github.io/1.02.06_zipper_writing.html#pruning-behavior).
    fn take_map(&mut self, prune: bool) -> Option<PathMap<V, A>>;

    /// Removes all branches below the zipper's focus.  Does not affect the value if there is one.  Returns `true`
    /// if a branch was removed, otherwise returns `false`
    ///
    /// `prune=false` leaves an emptied focus dangling; `true` applies [Self::prune_path]
    /// afterward, including at a pre-existing dangling tip. See the [pruning guide](https://pathmap-rs.github.io/1.02.06_zipper_writing.html#pruning-behavior).
    fn remove_branches(&mut self, prune: bool) -> bool;

    /// Removes the subtrie at the zipper's focus, including its value and all downstream branches.
    /// Returns `true` if a value or branch was removed, otherwise returns `false`.
    ///
    /// `prune=false` leaves an emptied focus dangling; `prune=true` applies [Self::prune_path]
    /// afterward, including at a pre-existing dangling tip. See the [pruning guide](https://pathmap-rs.github.io/1.02.06_zipper_writing.html#pruning-behavior).
    fn remove_subtrie(&mut self, prune: bool) -> bool {
        let removed_branches = self.remove_branches(prune);
        let removed_val = self.remove_val(prune).is_some();
        removed_branches || removed_val
    }

    /// Removes multiple branches below the zipper's focus based on the supplied 256-bit `mask`
    ///
    /// Key bytes for which the corresponding `mask` bit is `0` will be removed.
    ///
    /// `prune=false` leaves an emptied focus dangling; `true` applies [Self::prune_path]
    /// afterward, including at a pre-existing dangling tip. See the [pruning guide](https://pathmap-rs.github.io/1.02.06_zipper_writing.html#pruning-behavior).
    fn remove_unmasked_branches(&mut self, mask: ByteMask, prune: bool);

    /// Creates a dangling path to the current zipper focus.  Returns `true` if new path bytes were created, or
    /// `false` if the path already existed
    ///
    /// Calling this method will guarantee that [Zipper::path_exists] subsequently returns `true` for this location.
    fn create_path(&mut self) -> bool;

    /// Prunes a dangling path above the zipper's focus.  Returns the number of path bytes removed
    ///
    /// Calling this method may result in [Zipper::path_exists] subsequently returning `false`, where it previously returned `true`
    ///
    /// This method cannot prune the trie above the zipper's root.
    /// This method has no effect if there is a value at the focus, or any downstream paths from the focus.
    fn prune_path(&mut self) -> usize;

    /// Convenience to prune and ascend the zipper to the first non-dangling path
    ///
    /// Equivalent to:
    /// ```ignore
    /// let bytes = z.prune_path();
    /// z.ascend(bytes);
    /// return bytes
    /// ```
    //NOTE: This ought to go in a trait that's a supertrait on both `ZipperWriting` and `ZipperMoving`,
    // however, there currently isn't such a thing; hence the lack of default impl.  If we implement
    // non-moving `ZipperWriting` types in the furure, we may want to move this method
    fn prune_ascend(&mut self) -> usize;
}

pub(crate) mod write_zipper_priv {
    use super::*;

    pub trait WriteZipperPriv<V: Clone + Send + Sync, A: Allocator> {
        fn take_focus(&mut self, prune: bool) -> Option<TrieNodeODRc<V, A>>;
        /// Takes the root_prefix_path from a zipper, and leaves its buffers in an "unprepared" state
        fn take_root_prefix_path(&mut self) -> Vec<u8>;
        /// Returns the allocator belonging to the WZ
        fn alloc(&self) -> A;
    }
}
use write_zipper_priv::*;

impl<V: Clone + Send + Sync, Z, A: Allocator> ZipperWriting<V, A> for &mut Z where Z: ZipperWriting<V, A> {
    type ZipperHead<'z> = Z::ZipperHead<'z> where Self: 'z;
    fn get_val_mut(&mut self) -> Option<&mut V> { (**self).get_val_mut() }
    fn get_val_or_set_mut(&mut self, default: V) -> &mut V { (**self).get_val_or_set_mut(default) }
    fn get_val_or_set_mut_with<F>(&mut self, func: F) -> &mut V where F: FnOnce() -> V { (**self).get_val_or_set_mut_with(func) }
    fn set_val(&mut self, val: V) -> Option<V> { (**self).set_val(val) }
    fn set_val_at<K: AsRef<[u8]>>(&mut self, path: K, val: V) -> Option<V> { (**self).set_val_at(path, val) }
    fn remove_val(&mut self, prune: bool) -> Option<V> { (**self).remove_val(prune) }
    fn zipper_head<'z>(&'z mut self) -> Self::ZipperHead<'z> { (**self).zipper_head() }
    fn graft<RZ: ZipperInfallibleSubtries<V, A>>(&mut self, read_zipper: &RZ) { (**self).graft(read_zipper) }
    fn graft_src_at<RZ: ZipperInfallibleSubtries<V, A>, K: AsRef<[u8]>>(&mut self, src: &RZ, path: K) { (**self).graft_src_at(src, path) }
    fn graft_map(&mut self, map: PathMap<V, A>) { (**self).graft_map(map) }
    fn graft_masked_branches<RZ: ZipperInfallibleSubtries<V, A>>(&mut self, src: &RZ, child_mask: ByteMask, remove_unset: bool) { (**self).graft_masked_branches(src, child_mask, remove_unset) }
    fn graft_child_maps<I: IntoIterator<Item=PathMap<V, A>>>(&mut self, child_mask: ByteMask, maps: I, remove_unset: bool) { (**self).graft_child_maps(child_mask, maps, remove_unset) }
    fn join_into<RZ: ZipperInfallibleSubtries<V, A>>(&mut self, read_zipper: &RZ) -> AlgebraicStatus where V: Lattice { (**self).join_into(read_zipper) }
    fn join_map_into(&mut self, map: PathMap<V, A>) -> AlgebraicStatus where V: Lattice { (**self).join_map_into(map) }
    fn join_into_take<RZ: ZipperInfallibleSubtries<V, A> + ZipperWriting<V, A>>(&mut self, src_zipper: &mut RZ, prune: bool) -> AlgebraicStatus where V: Lattice { (**self).join_into_take(src_zipper, prune) }
    fn join_k_path_into(&mut self, byte_cnt: usize, prune: bool) -> bool where V: Lattice { (**self).join_k_path_into(byte_cnt, prune) }
    fn meet_k_path_into(&mut self, byte_cnt: usize, prune: bool) -> bool where V: Lattice { (**self).meet_k_path_into(byte_cnt, prune) }
    fn insert_prefix<K: AsRef<[u8]>>(&mut self, prefix: K) -> bool { (**self).insert_prefix(prefix) }
    fn remove_prefix(&mut self, n: usize) -> usize { (**self).remove_prefix(n) }
    fn meet_into<RZ: ZipperInfallibleSubtries<V, A>>(&mut self, read_zipper: &RZ, prune: bool) -> AlgebraicStatus where V: Lattice { (**self).meet_into(read_zipper, prune) }
    fn meet_2<RZA: ZipperInfallibleSubtries<V, A>, RZB: ZipperInfallibleSubtries<V, A>>(&mut self, rz_a: &RZA, rz_b: &RZB) -> AlgebraicStatus where V: Lattice { (**self).meet_2(rz_a, rz_b) }
    fn subtract_into<RZ: ZipperInfallibleSubtries<V, A>>(&mut self, read_zipper: &RZ, prune: bool) -> AlgebraicStatus where V: DistributiveLattice { (**self).subtract_into(read_zipper, prune) }
    fn restrict<RZ: ZipperInfallibleSubtries<V, A>>(&mut self, read_zipper: &RZ) -> AlgebraicStatus { (**self).restrict(read_zipper) }
    fn restricting<RZ: ZipperInfallibleSubtries<V, A>>(&mut self, read_zipper: &RZ) -> bool { (**self).restricting(read_zipper) }
    fn take_map(&mut self, prune: bool) -> Option<PathMap<V, A>> { (**self).take_map(prune) }
    fn remove_branches(&mut self, prune: bool) -> bool { (**self).remove_branches(prune) }
    fn remove_subtrie(&mut self, prune: bool) -> bool { (**self).remove_subtrie(prune) }
    fn remove_unmasked_branches(&mut self, mask: ByteMask, prune: bool) { (**self).remove_unmasked_branches(mask, prune) }
    fn create_path(&mut self) -> bool { (**self).create_path() }
    fn prune_path(&mut self) -> usize { (**self).prune_path() }
    fn prune_ascend(&mut self) -> usize { (**self).prune_ascend() }
}

impl<V: Clone + Send + Sync, Z, A: Allocator> WriteZipperPriv<V, A> for &mut Z where Z: WriteZipperPriv<V, A> {
    fn take_focus(&mut self, prune: bool) -> Option<TrieNodeODRc<V, A>> { (**self).take_focus(prune) }
    fn take_root_prefix_path(&mut self) -> Vec<u8> { (**self).take_root_prefix_path() }
    fn alloc(&self) -> A { (**self).alloc() }
}

// ***---***---***---***---***---***---***---***---***---***---***---***---***---***---***---***---***---***---
// WriteZipperBuffer
// ***---***---***---***---***---***---***---***---***---***---***---***---***---***---***---***---***---***---

/// Buffers taken from a write zipper for reuse by another write zipper.
///
/// A write zipper's path buffer and node stack can grow substantially while it is being used.
/// A `WriteZipperBuffer` keeps those allocations alive after the zipper is dropped, so they can be
/// handed to [PathMap::write_zipper_with_buffer] or
/// [ZipperCreation::write_zipper_at_exclusive_path_with_buffer].
///
/// A `WriteZipperBuffer` holds no cursor state: all its buffers are always empty, and only their
/// capacity is carried over to the next zipper.
pub struct WriteZipperBuffer<V: Clone + Send + Sync, A: Allocator = GlobalAlloc> {
    prefix_buf: Vec<u8>,
    prefix_idx: Vec<usize>,
    stack: NodeStackVec<V, A>,
}

// SAFETY: The node stack is always empty, so the buffer doesn't refer to any node
unsafe impl<V: Clone + Send + Sync, A: Allocator> Send for WriteZipperBuffer<V, A> {}
unsafe impl<V: Clone + Send + Sync, A: Allocator> Sync for WriteZipperBuffer<V, A> {}

// ***---***---***---***---***---***---***---***---***---***---***---***---***---***---***---***---***---***---
// WriteZipperTracked
// ***---***---***---***---***---***---***---***---***---***---***---***---***---***---***---***---***---***---

/// A [write zipper](ZipperWriting) type for editing and adding paths and values in the trie
pub struct WriteZipperTracked<'a, 'path, V: Clone + Send + Sync, A: Allocator = GlobalAlloc> {
    z: WriteZipperCore<'a, 'path, V, A>,
    _tracker: Option<ZipperTracker<TrackingWrite>>,
}

//The Drop impl ensures the tracker gets dropped at the right time
impl<V: Clone + Send + Sync, A: Allocator> Drop for WriteZipperTracked<'_, '_, V, A> {
    fn drop(&mut self) { }
}

impl<'a, V: Clone + Send + Sync + Unpin, A: Allocator + 'a> Zipper for WriteZipperTracked<'a, '_, V, A>{
    fn path_exists(&self) -> bool { self.z.path_exists() }
    fn is_val(&self) -> bool { self.z.is_val() }
    fn child_count(&self) -> usize { self.z.child_count() }
    fn child_mask(&self) -> ByteMask { self.z.child_mask() }
}

impl<'a, V: Clone + Send + Sync + Unpin, A: Allocator + 'a> ZipperValues<V> for WriteZipperTracked<'a, '_, V, A>{
    fn val(&self) -> Option<&V> { self.z.val() }
}

impl<'a, V: Clone + Send + Sync + Unpin, A: Allocator + 'a> ZipperValuesAt<V> for WriteZipperTracked<'a, '_, V, A>{
    fn val_at<K: AsRef<[u8]>>(&self, path: K) -> Option<&V> { self.z.val_at(path) }
}

impl<'trie, V: Clone + Send + Sync + Unpin, A: Allocator + 'trie> ZipperForking<V> for WriteZipperTracked<'trie, '_, V, A>{
    type ReadZipperT<'a> = ReadZipperUntracked<'a, 'a, V, A> where Self: 'a;
    fn fork_read_zipper<'a>(&'a self) -> Option<Self::ReadZipperT<'a>> {
        let rz_core = self.z.fork_read_zipper()?;
        Some(Self::ReadZipperT::new_forked_with_inner_zipper(rz_core))
    }
}

impl<'a, V: Clone + Send + Sync + Unpin, A: Allocator + 'a> ZipperSubtries<V, A> for WriteZipperTracked<'a, '_, V, A>{
    fn native_subtries(&self) -> bool { true }
    fn try_make_map(&self) -> Option<PathMap<V, A>> { Some(self.z.make_map()) }
    fn trie_ref(&self) -> Option<TrieRef<'_, V, A>> { Some(self.z.get_trie_ref()) }
    fn alloc(&self) -> A { self.z.alloc.clone() }
}

impl<'a, V: Clone + Send + Sync + Unpin, A: Allocator + 'a> ZipperInfallibleSubtries<V, A> for WriteZipperTracked<'a, '_, V, A>{
    fn make_map(&self) -> PathMap<V, A> { self.z.make_map() }
    fn get_trie_ref(&self) -> TrieRef<'_, V, A> { self.z.get_trie_ref() }
    fn get_focus(&self) -> OpaqueAbstractNodeRef<'_, V, A> { self.z.get_focus() }
    fn get_focus_at<K: AsRef<[u8]>>(&self, path: K) -> OpaqueAbstractNodeRef<'_, V, A> { self.z.get_focus_at(path) }
    fn try_borrow_focus(&self) -> Option<OpaqueTrieNodeRef<'_, V, A>> { self.z.try_borrow_focus() }
}

impl<'a, 'path, V: Clone + Send + Sync + Unpin, A: Allocator + 'a> ZipperMoving for WriteZipperTracked<'a, 'path, V, A> {
    #[inline] fn depth(&self) -> usize { self.z.depth() }
    fn at_root(&self) -> bool { self.z.at_root() }
    #[inline] fn focus_byte(&self) -> Option<u8> { self.z.focus_byte() }
    fn reset(&mut self) { self.z.reset() }
    fn val_count(&self) -> usize { self.z.val_count() }
    fn descend_to<K: AsRef<[u8]>>(&mut self, k: K) { self.z.descend_to(k) }
    fn descend_to_byte(&mut self, k: u8) { self.z.descend_to_byte(k) }
    fn descend_indexed_byte(&mut self, child_idx: usize) -> Option<u8> { self.z.descend_indexed_byte(child_idx) }
    fn descend_first_byte(&mut self) -> Option<u8> { self.z.descend_first_byte() }
    fn descend_until_observed<Obs: PathObserver>(&mut self, obs: &mut Obs) -> bool { self.z.descend_until_observed(obs) }
    fn to_next_sibling_byte(&mut self) -> Option<u8> { self.z.to_next_sibling_byte() }
    fn to_prev_sibling_byte(&mut self) -> Option<u8> { self.z.to_prev_sibling_byte() }
    fn ascend(&mut self, steps: usize) -> usize { self.z.ascend(steps) }
    fn ascend_byte(&mut self) -> bool { self.z.ascend_byte() }
    fn ascend_until(&mut self) -> usize { self.z.ascend_until() }
    fn ascend_until_branch(&mut self) -> usize { self.z.ascend_until_branch() }
}

impl<'a, 'path, V: Clone + Send + Sync + Unpin, A: Allocator + 'a> ZipperPath for WriteZipperTracked<'a, 'path, V, A> {
    fn path(&self) -> &[u8] { self.z.path() }
}

impl<'a, 'path, V: Clone + Send + Sync + Unpin, A: Allocator + 'a> ZipperPathBuffer for WriteZipperTracked<'a, 'path, V, A> {
    unsafe fn origin_path_assert_len(&self, len: usize) -> &[u8] { unsafe{ self.z.origin_path_assert_len(len) } }
    fn prepare_buffers(&mut self) { self.z.prepare_buffers() }
    fn reserve_buffers(&mut self, path_len: usize, stack_depth: usize) { self.z.reserve_buffers(path_len, stack_depth) }
}

impl<'a, 'path, V: Clone + Send + Sync + Unpin, A: Allocator + 'a> ZipperAbsolutePath for WriteZipperTracked<'a, 'path, V, A> {
    fn origin_path(&self) -> &[u8] { self.z.origin_path() }
    fn root_prefix_path(&self) -> &[u8] { self.z.root_prefix_path() }
}

impl<'a, 'path, V: Clone + Send + Sync + Unpin, A: Allocator + 'a> WriteZipperTracked<'a, 'path, V, A> {
    //GOAT, this method currently isn't called
    // /// Creates a new zipper, with a path relative to a node
    // pub(crate) fn new_with_node_and_path(root_node: &'a mut TrieNodeODRc<V>, path: &'k [u8], tracker: ZipperTracker) -> Self {
    //     let core = WriteZipperCore::<'a, 'k, V>::new_with_node_and_path(root_node, path);
    //     Self { z: core, tracker, }
    // }
    //GOAT, currently unused
    // /// Creates a new zipper, with a path relative to a node, assuming the path is fully-contained within
    // /// the node
    // ///
    // /// NOTE: This method currently doesn't descend subnodes.  Use [Self::new_with_node_and_path] if you can't
    // /// guarantee the path is within the supplied node.
    // pub(crate) fn new_with_node_and_path_internal(root_node: &'a mut TrieNodeODRc<V>, root_val: Option<&'a mut Option<V>>, path: &'path [u8], root_key_start: usize, tracker: ZipperTracker<TrackingWrite>) -> Self {
    //     let core = WriteZipperCore::<'a, 'path, V>::new_with_node_and_path_internal(root_node, root_val, path, root_key_start);
    //     Self { z: core, _tracker: Some(tracker), }
    // }

    /// Consumes the `WriteZipperTracked`, and returns a [ReadZipperTracked] in its place
    ///
    /// The returned read zipper will have the same root and focus as the the consumed write zipper.
    pub fn into_read_zipper(mut self) -> ReadZipperTracked<'a, 'static, V, A> {
        let tracker = self._tracker.take().map(|tracker| tracker.into_reader());
        let root_node = self.z.focus_stack.take_root().unwrap();
        let root_path = &self.z.key.prefix_buf[..self.z.key.origin_path.len()];
        let descended_path = &self.z.key.prefix_buf[self.z.key.origin_path.len()..];
        let root_val = core::mem::take(&mut self.z.root_val);
        let root_val = root_val.and_then(|root_val| unsafe{ (&*root_val).as_ref() });

        let mut new_zipper = ReadZipperTracked::new_with_node_and_cloned_path_in(root_node, false, root_path, root_path.len(), self.z.key.root_key_start, root_val, self.z.alloc.clone(), tracker);
        new_zipper.descend_to(descended_path);
        new_zipper
    }
}

impl<'a, V: Clone + Send + Sync + Unpin, A: Allocator> WriteZipperTracked<'a, 'static, V, A> {
    /// Same as [WriteZipperUntracked::new_with_node_and_path_internal], but clones the path so the `'path` lifetime isn't needed
    pub(crate) fn new_with_node_and_cloned_path_internal_in(root_node: &'a mut TrieNodeODRc<V, A>, root_val: Option<&'a mut Option<V>>, path: &[u8], root_key_start: usize, alloc: A, tracker: Option<ZipperTracker<TrackingWrite>>) -> Self {
        let core = WriteZipperCore::<'a, 'static, V, A>::new_with_node_and_cloned_path_internal_in(root_node, root_val, path, root_key_start, alloc);
        Self { z: core, _tracker: tracker }
    }
    /// Same as [Self::new_with_node_and_cloned_path_internal_in], but reuses the allocations held by `buffer`
    pub(crate) fn new_with_node_and_buffer_internal_in(root_node: &'a mut TrieNodeODRc<V, A>, root_val: Option<&'a mut Option<V>>, path: &[u8], root_key_start: usize, alloc: A, buffer: WriteZipperBuffer<V, A>, tracker: Option<ZipperTracker<TrackingWrite>>) -> Self {
        let core = WriteZipperCore::<'a, 'static, V, A>::new_with_node_and_buffer_internal_in(root_node, root_val, path, root_key_start, alloc, buffer);
        Self { z: core, _tracker: tracker }
    }
}

impl<'a, 'path, V: Clone + Send + Sync + Unpin, A: Allocator> WriteZipperTracked<'a, 'path, V, A> {
    /// Consumes the zipper and returns its reusable traversal buffers.
    ///
    /// NOTE: For a zipper created by a [ZipperHead], this does not prune the zipper's root prefix path the
    /// way [ZipperCreation::cleanup_write_zipper] does
    pub fn into_zipper_buffer(mut self) -> WriteZipperBuffer<V, A> {
        self.z.take_zipper_buffer()
    }
}

impl<'a, 'path, V: Clone + Send + Sync + Unpin, A: Allocator + 'a> ZipperWriting<V, A> for WriteZipperTracked<'a, 'path, V, A> {
    type ZipperHead<'z> = ZipperHead<'z, 'a, V, A> where Self: 'z;
    fn get_val_mut(&mut self) -> Option<&mut V> { self.z.get_val_mut() }
    fn get_val_or_set_mut(&mut self, default: V) -> &mut V { self.z.get_val_or_set_mut(default) }
    fn get_val_or_set_mut_with<F>(&mut self, func: F) -> &mut V where F: FnOnce() -> V { self.z.get_val_or_set_mut_with(func) }
    fn set_val(&mut self, val: V) -> Option<V> { self.z.set_val(val) }
    fn set_val_at<K: AsRef<[u8]>>(&mut self, path: K, val: V) -> Option<V> { self.z.set_val_at(path, val) }
    fn remove_val(&mut self, prune: bool) -> Option<V> { self.z.remove_val(prune) }
    fn zipper_head<'z>(&'z mut self) -> Self::ZipperHead<'z> { self.z.zipper_head() }
    fn graft<Z: ZipperInfallibleSubtries<V, A>>(&mut self, read_zipper: &Z) { self.z.graft(read_zipper) }
    fn graft_src_at<Z: ZipperInfallibleSubtries<V, A>, K: AsRef<[u8]>>(&mut self, src: &Z, path: K) { self.z.graft_src_at(src, path) }
    fn graft_map(&mut self, map: PathMap<V, A>) { self.z.graft_map(map) }
    fn graft_masked_branches<Z: ZipperInfallibleSubtries<V, A>>(&mut self, src: &Z, child_mask: ByteMask, remove_unset: bool) { self.z.graft_masked_branches(src, child_mask, remove_unset) }
    fn graft_child_maps<I: IntoIterator<Item=PathMap<V, A>>>(&mut self, child_mask: ByteMask, maps: I, remove_unset: bool) { self.z.graft_child_maps(child_mask, maps, remove_unset) }
    fn join_into<Z: ZipperInfallibleSubtries<V, A>>(&mut self, read_zipper: &Z) -> AlgebraicStatus where V: Lattice { self.z.join_into(read_zipper) }
    fn join_map_into(&mut self, map: PathMap<V, A>) -> AlgebraicStatus where V: Lattice { self.z.join_map_into(map) }
    fn join_into_take<Z: ZipperInfallibleSubtries<V, A> + ZipperWriting<V, A>>(&mut self, src_zipper: &mut Z, prune: bool) -> AlgebraicStatus where V: Lattice { self.z.join_into_take(src_zipper, prune) }
    fn join_k_path_into(&mut self, byte_cnt: usize, prune: bool) -> bool where V: Lattice { self.z.join_k_path_into(byte_cnt, prune) }
    fn meet_k_path_into(&mut self, byte_cnt: usize, prune: bool) -> bool where V: Lattice { self.z.meet_k_path_into(byte_cnt, prune) }
    fn insert_prefix<K: AsRef<[u8]>>(&mut self, prefix: K) -> bool { self.z.insert_prefix(prefix) }
    fn remove_prefix(&mut self, n: usize) -> usize { self.z.remove_prefix(n) }
    fn meet_into<Z: ZipperInfallibleSubtries<V, A>>(&mut self, read_zipper: &Z, prune: bool) -> AlgebraicStatus where V: Lattice { self.z.meet_into(read_zipper, prune) }
    fn meet_2<ZA: ZipperInfallibleSubtries<V, A>, ZB: ZipperInfallibleSubtries<V, A>>(&mut self, rz_a: &ZA, rz_b: &ZB) -> AlgebraicStatus where V: Lattice { self.z.meet_2(rz_a, rz_b) }
    fn subtract_into<Z: ZipperInfallibleSubtries<V, A>>(&mut self, read_zipper: &Z, prune: bool) -> AlgebraicStatus where V: DistributiveLattice { self.z.subtract_into(read_zipper, prune) }
    fn restrict<Z: ZipperInfallibleSubtries<V, A>>(&mut self, read_zipper: &Z) -> AlgebraicStatus { self.z.restrict(read_zipper) }
    fn restricting<Z: ZipperInfallibleSubtries<V, A>>(&mut self, read_zipper: &Z) -> bool { self.z.restricting(read_zipper) }
    fn take_map(&mut self, prune: bool) -> Option<PathMap<V, A>> { self.z.take_map(prune) }
    fn remove_branches(&mut self, prune: bool) -> bool { self.z.remove_branches(prune) }
    fn remove_subtrie(&mut self, prune: bool) -> bool { self.z.remove_subtrie(prune) }
    fn remove_unmasked_branches(&mut self, mask: ByteMask, prune: bool) { self.z.remove_unmasked_branches(mask, prune) }
    fn create_path(&mut self) -> bool { self.z.create_path() }
    fn prune_path(&mut self) -> usize { self.z.prune_path() }
    fn prune_ascend(&mut self) -> usize { self.z.prune_ascend() }
}

impl<'a, 'path, V: Clone + Send + Sync + Unpin, A: Allocator + 'a> WriteZipperPriv<V, A> for WriteZipperTracked<'a, 'path, V, A> {
    fn take_focus(&mut self, prune: bool) -> Option<TrieNodeODRc<V, A>> { self.z.take_focus(prune) }
    fn take_root_prefix_path(&mut self) -> Vec<u8> { self.z.take_root_prefix_path() }
    fn alloc(&self) -> A { self.z.alloc.clone() }
}

crate::zipper::impl_zipper_debug!(
    impl<'a, 'path, V: Clone + Send + Sync + Unpin + 'a, A: Allocator + 'a> core::fmt::Debug for WriteZipperTracked<'a, 'path, V, A>
);

// ***---***---***---***---***---***---***---***---***---***---***---***---***---***---***---***---***---***---
// WriteZipperUntracked
// ***---***---***---***---***---***---***---***---***---***---***---***---***---***---***---***---***---***---

/// A [write zipper](ZipperWriting) type for editing and adding paths and values in the trie, used when it
/// is possible to statically guarantee non-interference between zippers
pub struct WriteZipperUntracked<'a, 'k, V: Clone + Send + Sync, A: Allocator = GlobalAlloc> {
    z: WriteZipperCore<'a, 'k, V, A>,
}

impl<'a, V: Clone + Send + Sync + Unpin, A: Allocator + 'a> Zipper for WriteZipperUntracked<'a, '_, V, A> {
    fn path_exists(&self) -> bool { self.z.path_exists() }
    fn is_val(&self) -> bool { self.z.is_val() }
    fn child_count(&self) -> usize { self.z.child_count() }
    fn child_mask(&self) -> ByteMask { self.z.child_mask() }
}

impl<'a, V: Clone + Send + Sync + Unpin, A: Allocator + 'a> ZipperValues<V> for WriteZipperUntracked<'a, '_, V, A> {
    fn val(&self) -> Option<&V> { self.z.val() }
}

impl<'a, V: Clone + Send + Sync + Unpin, A: Allocator + 'a> ZipperValuesAt<V> for WriteZipperUntracked<'a, '_, V, A> {
    fn val_at<K: AsRef<[u8]>>(&self, path: K) -> Option<&V> { self.z.val_at(path) }
}

impl<'trie, V: Clone + Send + Sync + Unpin, A: Allocator + 'trie> ZipperForking<V> for WriteZipperUntracked<'trie, '_, V, A> {
    type ReadZipperT<'a> = ReadZipperUntracked<'a, 'a, V, A> where Self: 'a;
    fn fork_read_zipper<'a>(&'a self) -> Option<Self::ReadZipperT<'a>> {
        let rz_core = self.z.fork_read_zipper()?;
        Some(Self::ReadZipperT::new_forked_with_inner_zipper(rz_core))
    }
}

impl<'a, V: Clone + Send + Sync + Unpin, A: Allocator + 'a> ZipperSubtries<V, A> for WriteZipperUntracked<'a, '_, V, A> {
    fn native_subtries(&self) -> bool { true }
    fn try_make_map(&self) -> Option<PathMap<V, A>> { Some(self.z.make_map()) }
    fn trie_ref(&self) -> Option<TrieRef<'_, V, A>> { Some(self.z.get_trie_ref()) }
    fn alloc(&self) -> A { self.z.alloc.clone() }
}

impl<'a, V: Clone + Send + Sync + Unpin, A: Allocator + 'a> ZipperInfallibleSubtries<V, A> for WriteZipperUntracked<'a, '_, V, A> {
    fn make_map(&self) -> PathMap<V, A> { self.z.make_map() }
    fn get_trie_ref(&self) -> TrieRef<'_, V, A> { self.z.get_trie_ref() }
    fn get_focus(&self) -> OpaqueAbstractNodeRef<'_, V, A> { self.z.get_focus() }
    fn get_focus_at<K: AsRef<[u8]>>(&self, path: K) -> OpaqueAbstractNodeRef<'_, V, A> { self.z.get_focus_at(path) }
    fn try_borrow_focus(&self) -> Option<OpaqueTrieNodeRef<'_, V, A>> { self.z.try_borrow_focus() }
}

impl<'a, 'path, V: Clone + Send + Sync + Unpin, A: Allocator + 'a> ZipperMoving for WriteZipperUntracked<'a, 'path, V, A> {
    #[inline] fn depth(&self) -> usize { self.z.depth() }
    fn at_root(&self) -> bool { self.z.at_root() }
    #[inline] fn focus_byte(&self) -> Option<u8> { self.z.focus_byte() }
    fn reset(&mut self) { self.z.reset() }
    fn val_count(&self) -> usize { self.z.val_count() }
    fn descend_to<K: AsRef<[u8]>>(&mut self, k: K) { self.z.descend_to(k) }
    fn descend_to_byte(&mut self, k: u8) { self.z.descend_to_byte(k) }
    fn descend_indexed_byte(&mut self, child_idx: usize) -> Option<u8> { self.z.descend_indexed_byte(child_idx) }
    fn descend_first_byte(&mut self) -> Option<u8> { self.z.descend_first_byte() }
    fn descend_until_observed<Obs: PathObserver>(&mut self, obs: &mut Obs) -> bool { self.z.descend_until_observed(obs) }
    fn to_next_sibling_byte(&mut self) -> Option<u8> { self.z.to_next_sibling_byte() }
    fn to_prev_sibling_byte(&mut self) -> Option<u8> { self.z.to_prev_sibling_byte() }
    fn ascend(&mut self, steps: usize) -> usize { self.z.ascend(steps) }
    fn ascend_byte(&mut self) -> bool { self.z.ascend_byte() }
    fn ascend_until(&mut self) -> usize { self.z.ascend_until() }
    fn ascend_until_branch(&mut self) -> usize { self.z.ascend_until_branch() }
}

impl<'a, 'path, V: Clone + Send + Sync + Unpin, A: Allocator + 'a> ZipperPath for WriteZipperUntracked<'a, 'path, V, A> {
    fn path(&self) -> &[u8] { self.z.path() }
}

impl<'a, 'path, V: Clone + Send + Sync + Unpin, A: Allocator + 'a> ZipperPathBuffer for WriteZipperUntracked<'a, 'path, V, A> {
    unsafe fn origin_path_assert_len(&self, len: usize) -> &[u8] { unsafe{ self.z.origin_path_assert_len(len) } }
    fn prepare_buffers(&mut self) { self.z.prepare_buffers() }
    fn reserve_buffers(&mut self, path_len: usize, stack_depth: usize) { self.z.reserve_buffers(path_len, stack_depth) }
}

impl<'a, 'path, V: Clone + Send + Sync + Unpin, A: Allocator + 'a> ZipperAbsolutePath for WriteZipperUntracked<'a, 'path, V, A> {
    fn origin_path(&self) -> &[u8] { self.z.origin_path() }
    fn root_prefix_path(&self) -> &[u8] { self.z.root_prefix_path() }
}

impl <'a, V: Clone + Send + Sync + Unpin, A: Allocator> WriteZipperUntracked<'a, 'static, V, A> {
    //GOAT, currently unneeded, but we may add the method back that requires this
    // /// See [WriteZipperUntracked::new_with_node_and_path_internal]
    // pub(crate) fn new_with_node_and_cloned_path_internal_in(root_node: &'a mut TrieNodeODRc<V, A>, root_val: Option<&'a mut Option<V>>, path: &[u8], root_key_start: usize, alloc: A) -> Self {
    //     let core = WriteZipperCore::<'a, 'static, V, A>::new_with_node_and_cloned_path_internal_in(root_node, root_val, path, root_key_start, alloc);
    //     Self { z: core }
    // }
}

impl <'a, 'path, V: Clone + Send + Sync + Unpin, A: Allocator + 'a> WriteZipperUntracked<'a, 'path, V, A> {
    /// Creates a new zipper, with a path relative to a node
    pub(crate) fn new_with_node_and_path_in(root_node: &'a mut TrieNodeODRc<V, A>, root_val: Option<&'a mut Option<V>>, path: &'path [u8], root_prefix_len: usize, root_key_start: usize, alloc: A) -> Self {
        let core = WriteZipperCore::<'a, 'path, V, A>::new_with_node_and_path_in(root_node, root_val, path, root_prefix_len, root_key_start, alloc);
        Self { z: core }
    }
    /// Creates a new zipper, with a path relative to a node, assuming the path is fully-contained within
    /// the node
    ///
    /// NOTE: This method doesn't descend subnodes.  Use [WriteZipperUntracked::new_with_node_and_path] if you can't
    /// guarantee the path is within the supplied node.
    pub(crate) fn new_with_node_and_path_internal_in(root_node: &'a mut TrieNodeODRc<V, A>, root_val: Option<&'a mut Option<V>>, path: &'path [u8], root_key_start: usize, alloc: A) -> Self {
        let core = WriteZipperCore::<'a, 'path, V, A>::new_with_node_and_path_internal_in(root_node, root_val, path, root_key_start, alloc);
        Self { z: core }
    }
    /// Consumes the `WriteZipperUntracked`, and returns a [ReadZipperUntracked] in its place
    ///
    /// The returned read zipper will have the same root and focus as the the consumed write zipper.
    pub fn into_read_zipper(mut self) -> ReadZipperUntracked<'a, 'static, V, A> {
        let root_node = self.z.focus_stack.take_root().unwrap();
        let root_path = &self.z.key.prefix_buf[..self.z.key.origin_path.len()];
        let descended_path = &self.z.key.prefix_buf[self.z.key.origin_path.len()..];
        let root_val = core::mem::take(&mut self.z.root_val);
        let root_val = root_val.and_then(|root_val| unsafe{ (&*root_val).as_ref() });

        let mut new_zipper = ReadZipperUntracked::new_with_node_and_cloned_path_in(root_node, root_path, root_path.len(), self.z.key.root_key_start, root_val, self.z.alloc.clone());
        new_zipper.descend_to(descended_path);
        new_zipper
    }
    /// Internal method to access `WriteZipperCore` inside `WriteZipperUntracked`
    #[inline]
    pub(crate) fn core(&mut self) -> &mut WriteZipperCore<'a, 'path, V, A> {
        &mut self.z
    }
    /// Consumes the zipper and returns its reusable traversal buffers.
    pub fn into_zipper_buffer(mut self) -> WriteZipperBuffer<V, A> {
        self.z.take_zipper_buffer()
    }
}

impl <'a, V: Clone + Send + Sync + Unpin, A: Allocator + 'a> WriteZipperUntracked<'a, 'static, V, A> {
    /// See [WriteZipperCore::new_with_node_and_buffer_internal_in]
    pub(crate) fn new_with_node_and_buffer_internal_in(root_node: &'a mut TrieNodeODRc<V, A>, root_val: Option<&'a mut Option<V>>, path: &[u8], root_key_start: usize, alloc: A, buffer: WriteZipperBuffer<V, A>) -> Self {
        let core = WriteZipperCore::<'a, 'static, V, A>::new_with_node_and_buffer_internal_in(root_node, root_val, path, root_key_start, alloc, buffer);
        Self { z: core }
    }
}

impl<'a, 'path, V: Clone + Send + Sync + Unpin, A: Allocator + 'a> ZipperWriting<V, A> for WriteZipperUntracked<'a, 'path, V, A> {
    type ZipperHead<'z> = ZipperHead<'z, 'a, V, A> where Self: 'z;
    fn get_val_mut(&mut self) -> Option<&mut V> { self.z.get_val_mut() }
    fn get_val_or_set_mut(&mut self, default: V) -> &mut V { self.z.get_val_or_set_mut(default) }
    fn get_val_or_set_mut_with<F>(&mut self, func: F) -> &mut V where F: FnOnce() -> V { self.z.get_val_or_set_mut_with(func) }
    fn set_val(&mut self, val: V) -> Option<V> { self.z.set_val(val) }
    fn set_val_at<K: AsRef<[u8]>>(&mut self, path: K, val: V) -> Option<V> { self.z.set_val_at(path, val) }
    fn remove_val(&mut self, prune: bool) -> Option<V> { self.z.remove_val(prune) }
    fn zipper_head<'z>(&'z mut self) -> Self::ZipperHead<'z> { self.z.zipper_head() }
    fn graft<Z: ZipperInfallibleSubtries<V, A>>(&mut self, read_zipper: &Z) { self.z.graft(read_zipper) }
    fn graft_src_at<Z: ZipperInfallibleSubtries<V, A>, K: AsRef<[u8]>>(&mut self, src: &Z, path: K) { self.z.graft_src_at(src, path) }
    fn graft_map(&mut self, map: PathMap<V, A>) { self.z.graft_map(map) }
    fn graft_masked_branches<Z: ZipperInfallibleSubtries<V, A>>(&mut self, src: &Z, child_mask: ByteMask, remove_unset: bool) { self.z.graft_masked_branches(src, child_mask, remove_unset) }
    fn graft_child_maps<I: IntoIterator<Item=PathMap<V, A>>>(&mut self, child_mask: ByteMask, maps: I, remove_unset: bool) { self.z.graft_child_maps(child_mask, maps, remove_unset) }
    fn join_into<Z: ZipperInfallibleSubtries<V, A>>(&mut self, read_zipper: &Z) -> AlgebraicStatus where V: Lattice { self.z.join_into(read_zipper) }
    fn join_map_into(&mut self, map: PathMap<V, A>) -> AlgebraicStatus where V: Lattice { self.z.join_map_into(map) }
    fn join_into_take<Z: ZipperInfallibleSubtries<V, A> + ZipperWriting<V, A>>(&mut self, src_zipper: &mut Z, prune: bool) -> AlgebraicStatus where V: Lattice { self.z.join_into_take(src_zipper, prune) }
    fn join_k_path_into(&mut self, byte_cnt: usize, prune: bool) -> bool where V: Lattice { self.z.join_k_path_into(byte_cnt, prune) }
    fn meet_k_path_into(&mut self, byte_cnt: usize, prune: bool) -> bool where V: Lattice { self.z.meet_k_path_into(byte_cnt, prune) }
    fn insert_prefix<K: AsRef<[u8]>>(&mut self, prefix: K) -> bool { self.z.insert_prefix(prefix) }
    fn remove_prefix(&mut self, n: usize) -> usize { self.z.remove_prefix(n) }
    fn meet_into<Z: ZipperInfallibleSubtries<V, A>>(&mut self, read_zipper: &Z, prune: bool) -> AlgebraicStatus where V: Lattice { self.z.meet_into(read_zipper, prune) }
    fn meet_2<ZA: ZipperInfallibleSubtries<V, A>, ZB: ZipperInfallibleSubtries<V, A>>(&mut self, rz_a: &ZA, rz_b: &ZB) -> AlgebraicStatus where V: Lattice { self.z.meet_2(rz_a, rz_b) }
    fn subtract_into<Z: ZipperInfallibleSubtries<V, A>>(&mut self, read_zipper: &Z, prune: bool) -> AlgebraicStatus where V: DistributiveLattice { self.z.subtract_into(read_zipper, prune) }
    fn restrict<Z: ZipperInfallibleSubtries<V, A>>(&mut self, read_zipper: &Z) -> AlgebraicStatus { self.z.restrict(read_zipper) }
    fn restricting<Z: ZipperInfallibleSubtries<V, A>>(&mut self, read_zipper: &Z) -> bool { self.z.restricting(read_zipper) }
    fn take_map(&mut self, prune: bool) -> Option<PathMap<V, A>> { self.z.take_map(prune) }
    fn remove_branches(&mut self, prune: bool) -> bool { self.z.remove_branches(prune) }
    fn remove_subtrie(&mut self, prune: bool) -> bool { self.z.remove_subtrie(prune) }
    fn remove_unmasked_branches(&mut self, mask: ByteMask, prune: bool) { self.z.remove_unmasked_branches(mask, prune) }
    fn create_path(&mut self) -> bool { self.z.create_path() }
    fn prune_path(&mut self) -> usize { self.z.prune_path() }
    fn prune_ascend(&mut self) -> usize { self.z.prune_ascend() }
}

impl<'a, 'path, V: Clone + Send + Sync + Unpin, A: Allocator + 'a> WriteZipperPriv<V, A> for WriteZipperUntracked<'a, 'path, V, A> {
    fn take_focus(&mut self, prune: bool) -> Option<TrieNodeODRc<V, A>> { self.z.take_focus(prune) }
    fn take_root_prefix_path(&mut self) -> Vec<u8> { self.z.take_root_prefix_path() }
    fn alloc(&self) -> A { self.z.alloc.clone() }
}

crate::zipper::impl_zipper_debug!(
    impl<'a, 'path, V: Clone + Send + Sync + Unpin + 'a, A: Allocator + 'a> core::fmt::Debug for WriteZipperUntracked<'a, 'path, V, A>
);

// ***---***---***---***---***---***---***---***---***---***---***---***---***---***---***---***---***---***---
// WriteZipperOwned
// ***---***---***---***---***---***---***---***---***---***---***---***---***---***---***---***---***---***---

/// A [Zipper] for editing a trie for situations where a lifetime is inconvenient
///
/// I am on the fence about whether this object has much value as part of the public API.  The only benefit
/// I see is that it saves the caller from creating a new temporary [write zipper](ZipperWriting) and re-traversing to the
/// zipper root each time, which could be a perf gain.  On the other hand, this object has higher overhead
/// than the ordinary borrowed `WriteZipper`, both at creation time as well as during use.
pub struct WriteZipperOwned<V: Clone + Send + Sync + 'static, A: Allocator + 'static = GlobalAlloc> {
    map: MaybeDangling<Box<PathMap<V, A>>>,
    z: WriteZipperCore<'static, 'static, V, A>,
}

impl<V: 'static + Clone + Send + Sync + Unpin, A: Allocator> Clone for WriteZipperOwned<V, A> {
    fn clone(&self) -> Self {
        let new_map = (**self.map).clone();
        Self::new_with_map(new_map, self.root_prefix_path())
    }
}

impl<V: Clone + Send + Sync + Unpin, A: Allocator> Zipper for WriteZipperOwned<V, A> { zipper_impl_lens!(Zipper self => self.z); }
impl<V: Clone + Send + Sync + Unpin, A: Allocator> ZipperValues<V> for WriteZipperOwned<V, A> { zipper_impl_lens!(ZipperValues self => self.z); }
impl<V: Clone + Send + Sync + Unpin, A: Allocator> ZipperValuesAt<V> for WriteZipperOwned<V, A> { zipper_impl_lens!(ZipperValuesAt self => self.z); }
impl<V: Clone + Send + Sync + Unpin, A: Allocator> ZipperInfallibleSubtries<V, A> for WriteZipperOwned<V, A> { zipper_impl_lens!(ZipperInfallibleSubtries self => self.z); }
impl<V: Clone + Send + Sync + Unpin, A: Allocator> ZipperMoving for WriteZipperOwned<V, A> { zipper_impl_lens!(ZipperMoving self => self.z); }
impl<V: Clone + Send + Sync + Unpin, A: Allocator> ZipperPath for WriteZipperOwned<V, A> { zipper_impl_lens!(ZipperPath self => self.z); }
impl<V: Clone + Send + Sync + Unpin, A: Allocator> ZipperPathBuffer for WriteZipperOwned<V, A> { zipper_impl_lens!(ZipperPathBuffer self => self.z); }
impl<V: Clone + Send + Sync + Unpin, A: Allocator> ZipperAbsolutePath for WriteZipperOwned<V, A> { zipper_impl_lens!(ZipperAbsolutePath self => self.z); }


impl<V: Clone + Send + Sync + Unpin, A: Allocator> ZipperForking<V> for WriteZipperOwned<V, A> {
    type ReadZipperT<'a> = ReadZipperUntracked<'a, 'a, V, A> where Self: 'a;
    fn fork_read_zipper<'a>(&'a self) -> Option<Self::ReadZipperT<'a>> {
        let rz_core = self.z.fork_read_zipper()?;
        Some(Self::ReadZipperT::new_forked_with_inner_zipper(rz_core))
    }
}

impl<V: Clone + Send + Sync + Unpin, A: Allocator> ZipperSubtries<V, A> for WriteZipperOwned<V, A> {
    fn native_subtries(&self) -> bool { true } // Why not self.z.native_subtries ?
    fn try_make_map(&self) -> Option<PathMap<V, A>> { Some(self.z.make_map()) }
    fn trie_ref(&self) -> Option<TrieRef<'_, V, A>> { Some(self.z.get_trie_ref()) }
    fn alloc(&self) -> A { self.z.alloc.clone() }
}

impl <V: Clone + Send + Sync + Unpin> WriteZipperOwned<V> {
    /// Create a brand new `WriteZipperOwned` containing no paths nor values
    pub fn new() -> Self {
        PathMap::new().into_write_zipper(&[])
    }
}

impl <V: Clone + Send + Sync + Unpin, A: Allocator> WriteZipperOwned<V, A> {
    /// Create a brand new `WriteZipperOwned` containing no paths nor values
    pub fn new_in(alloc: A) -> Self {
        PathMap::new_in(alloc).into_write_zipper(&[])
    }
    /// Creates a new `WriteZipperOwned`, consuming a `map`
    pub(crate) fn new_with_map<K: AsRef<[u8]>>(map: PathMap<V, A>, path: K) -> Self {
        let path = path.as_ref();
        map.ensure_root();
        let alloc = map.alloc.clone();
        let map = MaybeDangling::new(Box::new(map));
        let root_ref = unsafe{ &mut *map.root.get() }.as_mut().unwrap();
        let root_val = match path.len() == 0 {
            true => Some(unsafe{ &mut *map.root_val.get() }),
            false => None
        };
        let core = WriteZipperCore::new_with_node_and_cloned_path_in(root_ref, root_val, &*path, path.len(), 0, alloc);
        Self { map, z: core }
    }
    /// Consumes the zipper and returns a map contained within the zipper
    pub fn into_map(self) -> PathMap<V, A> {
        drop(self.z);
        let map = MaybeDangling::into_inner(self.map);
        *map
    }
    /// Consumes the zipper and returns its reusable traversal buffers.
    pub fn into_zipper_buffer(mut self) -> WriteZipperBuffer<V, A> {
        self.z.take_zipper_buffer()
    }
    /// Consumes the `WriteZipperOwned`, and returns a [ReadZipperOwned] in its place
    ///
    /// The returned read zipper will have the same root and focus as the the consumed write zipper.
    pub fn into_read_zipper(mut self) -> ReadZipperOwned<V, A> {
        let descended_path = &self.z.key.prefix_buf[self.z.key.origin_path.len()..].to_vec();
        let root_prefix_len = self.root_prefix_path().len();
        let path = self.take_root_prefix_path();
        let map = self.into_map();
        let mut new_zipper = ReadZipperOwned::new_with_map(map, &path[..root_prefix_len]);
        new_zipper.descend_to(descended_path);
        new_zipper
    }
    /// Internal method to access `WriteZipperCore` inside `WriteZipperOwned`
    pub(crate) fn core(&mut self) -> &mut WriteZipperCore<'static, 'static, V, A> {
        &mut self.z
    }
}

impl<V: Clone + Send + Sync + Unpin, A: Allocator> ZipperWriting<V, A> for WriteZipperOwned<V, A> {
    type ZipperHead<'z> = ZipperHead<'z, 'static, V, A> where Self: 'z;
    fn get_val_mut(&mut self) -> Option<&mut V> { self.z.get_val_mut() }
    fn get_val_or_set_mut(&mut self, default: V) -> &mut V { self.z.get_val_or_set_mut(default) }
    fn get_val_or_set_mut_with<F>(&mut self, func: F) -> &mut V where F: FnOnce() -> V { self.z.get_val_or_set_mut_with(func) }
    fn set_val(&mut self, val: V) -> Option<V> { self.z.set_val(val) }
    fn set_val_at<K: AsRef<[u8]>>(&mut self, path: K, val: V) -> Option<V> { self.z.set_val_at(path, val) }
    fn remove_val(&mut self, prune: bool) -> Option<V> { self.z.remove_val(prune) }
    fn zipper_head<'z>(&'z mut self) -> Self::ZipperHead<'z> { self.z.zipper_head() }
    fn graft<Z: ZipperInfallibleSubtries<V, A>>(&mut self, read_zipper: &Z) { self.z.graft(read_zipper) }
    fn graft_src_at<Z: ZipperInfallibleSubtries<V, A>, K: AsRef<[u8]>>(&mut self, src: &Z, path: K) { self.z.graft_src_at(src, path) }
    fn graft_map(&mut self, map: PathMap<V, A>) { self.z.graft_map(map) }
    fn graft_masked_branches<Z: ZipperInfallibleSubtries<V, A>>(&mut self, src: &Z, child_mask: ByteMask, remove_unset: bool) { self.z.graft_masked_branches(src, child_mask, remove_unset) }
    fn graft_child_maps<I: IntoIterator<Item=PathMap<V, A>>>(&mut self, child_mask: ByteMask, maps: I, remove_unset: bool) { self.z.graft_child_maps(child_mask, maps, remove_unset) }
    fn join_into<Z: ZipperInfallibleSubtries<V, A>>(&mut self, read_zipper: &Z) -> AlgebraicStatus where V: Lattice { self.z.join_into(read_zipper) }
    fn join_map_into(&mut self, map: PathMap<V, A>) -> AlgebraicStatus where V: Lattice { self.z.join_map_into(map) }
    fn join_into_take<Z: ZipperInfallibleSubtries<V, A> + ZipperWriting<V, A>>(&mut self, src_zipper: &mut Z, prune: bool) -> AlgebraicStatus where V: Lattice { self.z.join_into_take(src_zipper, prune) }
    fn join_k_path_into(&mut self, byte_cnt: usize, prune: bool) -> bool where V: Lattice { self.z.join_k_path_into(byte_cnt, prune) }
    fn meet_k_path_into(&mut self, byte_cnt: usize, prune: bool) -> bool where V: Lattice { self.z.meet_k_path_into(byte_cnt, prune) }
    fn insert_prefix<K: AsRef<[u8]>>(&mut self, prefix: K) -> bool { self.z.insert_prefix(prefix) }
    fn remove_prefix(&mut self, n: usize) -> usize { self.z.remove_prefix(n) }
    fn meet_into<Z: ZipperInfallibleSubtries<V, A>>(&mut self, read_zipper: &Z, prune: bool) -> AlgebraicStatus where V: Lattice { self.z.meet_into(read_zipper, prune) }
    fn meet_2<ZA: ZipperInfallibleSubtries<V, A>, ZB: ZipperInfallibleSubtries<V, A>>(&mut self, rz_a: &ZA, rz_b: &ZB) -> AlgebraicStatus where V: Lattice { self.z.meet_2(rz_a, rz_b) }
    fn subtract_into<Z: ZipperInfallibleSubtries<V, A>>(&mut self, read_zipper: &Z, prune: bool) -> AlgebraicStatus where V: DistributiveLattice { self.z.subtract_into(read_zipper, prune) }
    fn restrict<Z: ZipperInfallibleSubtries<V, A>>(&mut self, read_zipper: &Z) -> AlgebraicStatus { self.z.restrict(read_zipper) }
    fn restricting<Z: ZipperInfallibleSubtries<V, A>>(&mut self, read_zipper: &Z) -> bool { self.z.restricting(read_zipper) }
    fn take_map(&mut self, prune: bool) -> Option<PathMap<V, A>> { self.z.take_map(prune) }
    fn remove_branches(&mut self, prune: bool) -> bool { self.z.remove_branches(prune) }
    fn remove_subtrie(&mut self, prune: bool) -> bool { self.z.remove_subtrie(prune) }
    fn remove_unmasked_branches(&mut self, mask: ByteMask, prune: bool) { self.z.remove_unmasked_branches(mask, prune) }
    fn create_path(&mut self) -> bool { self.z.create_path() }
    fn prune_path(&mut self) -> usize { self.z.prune_path() }
    fn prune_ascend(&mut self) -> usize { self.z.prune_ascend() }
}

impl<V: Clone + Send + Sync + Unpin, A: Allocator> WriteZipperPriv<V, A> for WriteZipperOwned<V, A> {
    fn take_focus(&mut self, prune: bool) -> Option<TrieNodeODRc<V, A>> { self.z.take_focus(prune) }
    fn take_root_prefix_path(&mut self) -> Vec<u8> { self.z.take_root_prefix_path() }
    fn alloc(&self) -> A { self.z.alloc.clone() }
}

impl<V: Clone + Send + Sync + Unpin, A: Allocator> ZipperIteration for WriteZipperOwned<V, A> { } //Use the default impl for all methods

impl<V: Clone + Send + Sync + Unpin, A: Allocator> std::iter::IntoIterator for WriteZipperOwned<V, A> {
    type Item = (Vec<u8>, V);
    type IntoIter = OwnedZipperIter<V, A>;

    fn into_iter(self) -> Self::IntoIter {
        OwnedZipperIter {
            started: false,
            zipper: self,
        }
    }
}

/// An iterator for depth-first traversal of a [ZipperWriting] type or a [PathMap]
///
/// NOTE: This is a convenience to allow access to syntactic sugar like `for` loops, [collect](std::iter::Iterator::collect),
///  etc.  It will always be faster to use the zipper itself for iteration and traversal.
pub struct OwnedZipperIter<V: Clone + Send + Sync + 'static, A: Allocator + 'static = GlobalAlloc>{
    started: bool,
    zipper: WriteZipperOwned<V, A>,
}

impl<V: Clone + Send + Sync + Unpin + 'static, A: Allocator + 'static> Iterator for OwnedZipperIter<V, A> {
    type Item = (Vec<u8>, V);

    fn next(&mut self) -> Option<(Vec<u8>, V)> {
        if !self.started {
            self.started = true;
            if let Some(val) = self.zipper.remove_val(true) {
                return Some((self.zipper.path().to_vec(), val))
            }
        }
        if self.zipper.to_next_val() {
            match self.zipper.remove_val(true) {
                Some(val) => return Some((self.zipper.path().to_vec(), val)),
                None => None
            }
        } else {
            None
        }
    }
}

crate::impl_name_only_debug!(
    impl<V: Clone + Send + Sync + Unpin + 'static, A: Allocator + 'static> core::fmt::Debug for OwnedZipperIter<V, A>
);

crate::zipper::impl_zipper_debug!(
    impl<V: Clone + Send + Sync + Unpin, A: Allocator> core::fmt::Debug for WriteZipperOwned<V, A>
);

// ***---***---***---***---***---***---***---***---***---***---***---***---***---***---***---***---***---***---
// WriteZipperCore (the actual implementation)
// ***---***---***---***---***---***---***---***---***---***---***---***---***---***---***---***---***---***---

/// The core implementation of WriteZipper
pub(crate) struct WriteZipperCore<'a, 'k, V: Clone + Send + Sync, A: Allocator> {
    pub(crate) key: KeyFields<'k>,

    pub(crate) root_val: Option<*mut Option<V>>,

    /// The stack of node references.  We need a "rooted" Vec in case we need to upgrade the node at the root of the zipper
    pub(crate) focus_stack: MutNodeStack<'a, V, A>,
    pub(crate) alloc: A,
}

unsafe impl<V: Clone + Send + Sync, A: Allocator> Send for WriteZipperCore<'_, '_, V, A> {}
unsafe impl<V: Clone + Send + Sync, A: Allocator> Sync for WriteZipperCore<'_, '_, V, A> {}

/// The part of the zipper that contains the path and key-related fields.  So it can be borrowed separately
///
/// For a more complete description of the meaning of the fields, see [read_zipper_core::ReadZipperCore::new_with_node_and_path]
//
//TODO: We may want to unify this object with the ReadZipper's fields now that they do exactly the same thing, but the ReadZipper
// stores a single Vec for nodes and path indices, where the WriteZipper has them separate.
pub(crate) struct KeyFields<'path> {
    /// The zipper's root prefix path
    pub(crate) origin_path: SliceOrLen<'path>,
    /// The index into `origin_path` of the start of the root node's key
    pub(crate) root_key_start: usize,
    /// Stores the entire path, including the bytes from origin_path
    pub(crate) prefix_buf: Vec<u8>,
    /// Stores the lengths for each successive node's key
    pub(crate) prefix_idx: Vec<usize>,
}

impl<'trie, V: Clone + Send + Sync + Unpin, A: Allocator + 'trie> Zipper for WriteZipperCore<'trie, '_, V, A> {
    fn path_exists(&self) -> bool {
        let key = self.key.node_key();
        if key.len() > 0 {
            self.focus_stack.top().unwrap().node_contains_partial_key(key)
        } else {
            true
        }
    }
    fn is_val(&self) -> bool {
        let key = self.key.node_key();
        if key.len() == 0 {
            debug_assert!(self.at_root());
            match self.root_val {
                Some(root_ptr) => unsafe{ &*root_ptr }.is_some(),
                None => false
            }
        } else {
            self.focus_stack.top().unwrap().node_contains_val(key)
        }
    }
    fn child_count(&self) -> usize {
        match self.focus_stack.top() {
            Some(focus_node) => {
                node_count_branches_recursive(focus_node, self.key.node_key())
            },
            None => 0
        }
    }
    fn child_mask(&self) -> ByteMask {
        let focus_node = match self.focus_stack.top() {
            Some(focus_node) => focus_node,
            None => return ByteMask::EMPTY
        };
        let node_key = self.key.node_key();
        if node_key.len() == 0 {
            return focus_node.node_branches_mask(b"")
        }
        match focus_node.node_get_child(node_key) {
            Some((consumed_bytes, child_node)) => {
                let child_node = child_node.as_tagged();
                if node_key.len() >= consumed_bytes {
                    child_node.node_branches_mask(&node_key[consumed_bytes..])
                } else {
                    ByteMask::EMPTY
                }
            },
            None => focus_node.node_branches_mask(node_key)
        }
    }
}

impl<'trie, V: Clone + Send + Sync + Unpin, A: Allocator + 'trie> ZipperForking<V> for WriteZipperCore<'trie, '_, V, A> {
    type ReadZipperT<'a> = crate::zipper::read_zipper_core::ReadZipperCore<'a, 'a, V, A> where Self: 'a;
    fn fork_read_zipper<'a>(&'a self) -> Option<Self::ReadZipperT<'a>> {
        if !self.path_exists() { return None; }
        let new_root_val = self.val();
        let path = self.origin_path();

        Some(read_zipper_core::ReadZipperCore::new_with_node_and_path_in(self.focus_parent(), false, path, path.len(), self.key.node_key_start(), new_root_val, self.alloc.clone()))
    }
}

impl<'a, V: Clone + Send + Sync + Unpin, A: Allocator + 'a> WriteZipperCore<'a, '_, V, A> {
    fn make_map(&self) -> PathMap<V, A> {
        let root_val = self.val().cloned();

        let root_node = self.get_focus().into_option();
        PathMap::new_with_root_in(root_node, root_val, self.alloc.clone())
    }
    fn get_trie_ref(&self) -> TrieRef<'_, V, A> {
        let root_node = self.get_focus().into_option();
        let root_val = self.val().cloned();

        //A location with something below it or a value exists, so only check one with neither
        if root_node.is_none() && root_val.is_none() && !self.path_exists() {
            return TrieRefOwned::new_invalid_in(self.alloc.clone()).into()
        }
        TrieRefOwned::new_with_node_and_val_in(root_node, root_val, self.alloc.clone()).into()
    }
}

impl<'a, 'path, V: Clone + Send + Sync + Unpin, A: Allocator + 'a> ZipperMoving for WriteZipperCore<'a, 'path, V, A> {
    #[inline]
    fn depth(&self) -> usize {
        self.key.prefix_buf.len().saturating_sub(self.key.origin_path.len())
    }

    #[inline]
    fn at_root(&self) -> bool {
        self.key.prefix_buf.len() <= self.key.origin_path.len()
    }

    #[inline]
    fn focus_byte(&self) -> Option<u8> {
        self.key.prefix_buf.last().cloned()
    }

    fn reset(&mut self) {
        self.focus_stack.to_root();
        self.key.prefix_buf.truncate(self.key.origin_path.len());
        self.key.prefix_idx.clear();
    }

    fn val_count(&self) -> usize {
        let root_val = self.is_val() as usize;
        let focus = self.get_focus();
        if focus.is_none() {
            root_val
        } else {
            val_count_below_root(focus.as_tagged()) + root_val
        }
    }
    fn descend_to<K: AsRef<[u8]>>(&mut self, k: K) {
        let key = k.as_ref();
        self.key.prepare_buffers();
        self.key.prefix_buf.extend(key);
        self.descend_to_internal();
    }

    fn ascend(&mut self, steps: usize) -> usize {
        let mut remaining = steps;
        loop {
            if self.key.node_key().len() == 0 {
                self.ascend_across_nodes();
            }
            if remaining == 0 {
                return steps
            }
            if self.at_root() {
                return steps - remaining
            }
            debug_assert!(self.key.node_key().len() > 0);
            let cur_jump = remaining.min(self.key.excess_key_len());
            self.key.prefix_buf.truncate(self.key.prefix_buf.len() - cur_jump);
            remaining -= cur_jump;
        }
    }

    fn ascend_until(&mut self) -> usize {
        if self.at_root() {
            return 0;
        }
        let mut ascended = 0;
        loop {
            ascended += self.ascend_within_node();
            //Normalise *before* deciding we are done, the way `ascend` does.
            if self.key.node_key().len() == 0 {
                self.ascend_across_nodes();
            }
            if self.at_root() {
                return ascended;
            }
            if self.child_count() > 1 || self.is_val() {
                break;
            }
        }
        debug_assert!(self.key.node_key().len() > 0); //We should never finish with a zero-length node-key
        ascended
    }

    fn ascend_until_branch(&mut self) -> usize {
        if self.at_root() {
            return 0;
        }
        let mut ascended = 0;
        loop {
            ascended += self.ascend_within_node();
            //Normalise *before* deciding we are done, the way `ascend` does.
            if self.key.node_key().len() == 0 {
                self.ascend_across_nodes();
            }
            if self.at_root() {
                return ascended;
            }
            if self.child_count() > 1 {
                break;
            }
        }
        debug_assert!(self.key.node_key().len() > 0); //We should never finish with a zero-length node-key
        ascended
    }
}

impl<'a, 'path, V: Clone + Send + Sync + Unpin, A: Allocator + 'a> ZipperPath for WriteZipperCore<'a, 'path, V, A> {
    fn path(&self) -> &[u8] {
        if self.key.prefix_buf.len() > 0 {
            &self.key.prefix_buf[self.key.origin_path.len()..]
        } else {
            &[]
        }
    }
}

impl<'a, 'path, V: Clone + Send + Sync + Unpin, A: Allocator + 'a> ZipperAbsolutePath for WriteZipperCore<'a, 'path, V, A> {
    fn origin_path(&self) -> &[u8] {
        self.key.origin_path()
    }
    fn root_prefix_path(&self) -> &[u8] {
        self.key.root_prefix_path()
    }
}

impl<'a, 'path, V: Clone + Send + Sync + Unpin, A: Allocator + 'a> ZipperPathBuffer for WriteZipperCore<'a, 'path, V, A> {
    unsafe fn origin_path_assert_len(&self, len: usize) -> &[u8] {
        if self.key.prefix_buf.capacity() > 0 {
            assert!(len <= self.key.prefix_buf.capacity());
            unsafe{ core::slice::from_raw_parts(self.key.prefix_buf.as_ptr(), len) }
        } else {
            assert!(len <= self.key.origin_path.len());
            unsafe{ &self.key.origin_path.as_slice_unchecked() }
        }
    }
    fn prepare_buffers(&mut self) { self.key.prepare_buffers() }
    fn reserve_buffers(&mut self, path_len: usize, stack_depth: usize) { self.key.reserve_buffers(path_len, stack_depth) }
}

impl <'a, V: Clone + Send + Sync + Unpin, A: Allocator> WriteZipperCore<'a, 'static, V, A> {
    /// Same as [Self::new_with_node_and_cloned_path_internal_in], but stores the path and node stack in
    /// the allocations held by `buffer`
    pub(crate) fn new_with_node_and_buffer_internal_in(root_node: &'a mut TrieNodeODRc<V, A>, root_val: Option<&'a mut Option<V>>, path: &[u8], root_key_start: usize, alloc: A, buffer: WriteZipperBuffer<V, A>) -> Self {
        let WriteZipperBuffer { prefix_buf, prefix_idx, stack } = buffer;
        let focus_stack = MutNodeStack::new_with_stack(root_node, stack);
        debug_assert!((path.len()-root_key_start == 0) != (root_val.is_none())); //We must have either a node_path or a root_val, but never both
        Self {
            key: KeyFields::new_cloned_path_in_buffer(path, root_key_start, prefix_buf, prefix_idx),
            root_val: root_val.map(|val| val as *mut Option<V>),
            focus_stack,
            alloc,
        }
    }
    pub(crate) fn new_with_node_and_cloned_path_in(root_node: &'a mut TrieNodeODRc<V, A>, root_val: Option<&'a mut Option<V>>, path: &[u8], root_prefix_len: usize, root_key_start: usize, alloc: A) -> Self {
        let (key, node) = node_along_path_mut(root_node, &path[root_key_start..], true);

        let new_root_key_start = root_prefix_len - key.len();
        Self::new_with_node_and_cloned_path_internal_in(node, root_val, path, new_root_key_start, alloc)
    }
    /// See [WriteZipperUntracked::new_with_node_and_path_internal]
    pub(crate) fn new_with_node_and_cloned_path_internal_in(root_node: &'a mut TrieNodeODRc<V, A>, root_val: Option<&'a mut Option<V>>, path: &[u8], root_key_start: usize, alloc: A) -> Self {
        let focus_stack = MutNodeStack::new(root_node);
        debug_assert!((path.len()-root_key_start == 0) != (root_val.is_none())); //We must have either a node_path or a root_val, but never both
        Self {
            key: KeyFields::new_cloned_path(path, root_key_start),
            root_val: root_val.map(|val| val as *mut Option<V>),
            focus_stack,
            alloc,
        }
    }
}

impl <'a, 'path, V: Clone + Send + Sync + Unpin, A: Allocator + 'a> WriteZipperCore<'a, 'path, V, A> {
    /// Takes the buffer allocations out of the zipper for reuse.  The zipper is left without its path,
    /// so it must be dropped right after this call
    pub(crate) fn take_zipper_buffer(&mut self) -> WriteZipperBuffer<V, A> {
        let mut prefix_buf = core::mem::take(&mut self.key.prefix_buf);
        prefix_buf.clear();
        let mut prefix_idx = core::mem::take(&mut self.key.prefix_idx);
        prefix_idx.clear();
        let stack = self.focus_stack.take_stack();
        WriteZipperBuffer { prefix_buf, prefix_idx, stack }
    }
    /// Creates a new zipper, with a path relative to a node
    pub(crate) fn new_with_node_and_path_in(root_node: &'a mut TrieNodeODRc<V, A>, root_val: Option<&'a mut Option<V>>, path: &'path [u8], root_prefix_len: usize, root_key_start: usize, alloc: A) -> Self {
        let (key, node) = node_along_path_mut(root_node, &path[root_key_start..], true);

        let new_root_key_start = root_prefix_len - key.len();
        Self::new_with_node_and_path_internal_in(node, root_val, path, new_root_key_start, alloc)
    }
    /// See [WriteZipperUntracked::new_with_node_and_path_internal]
    pub(crate) fn new_with_node_and_path_internal_in(root_node: &'a mut TrieNodeODRc<V, A>, root_val: Option<&'a mut Option<V>>, path: &'path [u8], root_key_start: usize, alloc: A) -> Self {
        let focus_stack = MutNodeStack::new(root_node);
        debug_assert!((path.len()-root_key_start == 0) != (root_val.is_none())); //We must have either a node_path or a root_val, but never both
        Self {
            key: KeyFields::new(path, root_key_start),
            root_val: root_val.map(|val| val as *mut Option<V>),
            focus_stack,
            alloc,
        }
    }

    // GOAT, Temporary (but medium term necessary)
    // / Temporary stand-in for the commented-out implementation below.  This whole function body should
    // / be deleted at the earliest opportunity.
    // /
    // / This temporary impl that treats read zippers the same as write zippers is needed on account of
    // / the fact that a read_zipper holds a reference to the root value, which lives in the parent node.
    // / However that node can be upgraded as part of a ZipperHead operation, to make a rooting site for
    // / another upstream zipper.  This unfortunately means we have no choice but to make the parent node
    // / into a CellNode, until we can change this unfortunate fact, by implementing the proposal in:
    // / [A.0001_map_root_values.md], Alternative 2.
    // /
    // / To head off the question: "Why not just clone ODRc reference the root into the read zipper" (I
    // / went part way down this implementation path myself), the answer is that some ReadZipper methods
    // / return borrows in the `'trie` lifetime, so the zipper can be dropped without invalidating the
    // / reference lifetime.
    // pub(crate) fn splitting_borrow_focus(&mut self) -> (TaggedNodeRef<'_, V, A>, Option<&V>) {
    //     let self_ptr: *mut Self = self;
    //     let node_key = self.key.node_key();
    //     if node_key.len() == 1 {
    //         let parent_node = self.focus_stack.top().unwrap().reborrow();
    //         if parent_node.is_cell_node() {
    //             if let Some(focus_node) = parent_node.node_get_child(node_key) {
    //                 let focus_node = focus_node.1.as_tagged();
    //                 let focus_val = parent_node.node_get_val(node_key);
    //                 return (focus_node, focus_val)
    //             }
    //         }
    //     }
    //     //SAFETY: This is another "We need polonius" case.  We are totally done with all the borrows
    //     // of self before we get here, but the borrow checker can't see that since one of the return
    //     // paths keeps the borrow alive
    //     let (zipper_root_node, zipper_root_val) = prepare_exclusive_write_path(unsafe{ &mut *self_ptr }, &[]);
    //     (zipper_root_node.as_tagged(), zipper_root_val.as_ref())
    // }

    /// Internal method to borrow the node at the zipper's focus, splitting the node if necessary
    ///
    /// This is called for the ZipperHead's root, the first time a ReadZipper is created in a ZipperHead,
    /// to isolate the part of the trie that is below the ZipperHead from the part of the trie above it.
    pub(crate) fn splitting_borrow_focus(&mut self) -> (*const TrieNodeODRc<V, A>, Option<NonNull<V>>) {
        let node = match self.try_borrow_focus() {
            Some(root) => root.0,
            None => {
                self.split_at_focus();
                self.try_borrow_focus().unwrap().0
            },
        };
        let val = self.val();
        (node, val.map(|v| v.into()))
    }

    /// Internal method to ensure the focus begins at its own node, splitting the node if necessary
    pub(crate) fn split_at_focus(&mut self) {
        let alloc = self.alloc.clone();
        let sub_branch_added = self.in_zipper_mut_static_result(
            |node, key| {
                let new_node = if let Some(remaining) = node.take_node_at_key(key, usize::MAX) {
                    remaining
                } else {
                    #[cfg(not(feature = "all_dense_nodes"))]
                    {
                        TrieNodeODRc::new_in(crate::line_list_node::LineListNode::new_in(alloc.clone()), alloc)
                    }
                    #[cfg(feature = "all_dense_nodes")]
                    {
                        TrieNodeODRc::new_in(crate::dense_byte_node::DenseByteNode::new_in(alloc.clone()), alloc)
                    }
                };
                node.node_set_branch(key, new_node)
            },
            |_, _| true);
        if sub_branch_added {
            self.mend_root();
            self.descend_to_internal();
        }
    }

    /// Similar to [WriteZipperCore::try_borrow_focus], but it may reset the focus_stack to an
    /// undescended root state.  This is currently only called by [prepare_exclusive_write_path]
    pub(crate) fn try_borrow_focus_mut(&mut self) -> Option<&mut TrieNodeODRc<V, A>> {
        let node_key = self.key.node_key();
        if node_key.len() == 0 {
            debug_assert!(self.at_root());
            debug_assert_eq!(self.focus_stack.depth(), 1);
            self.focus_stack.to_root();
            self.focus_stack.root_mut()
        } else {
            //A child that ends short of the focus is a node *above* the focus: the stack does not
            // descend into an empty node (a dangling path, as `prune_path` can leave behind), so
            // the focus key can run through one.  The focus then has no node of its own.
            match self.focus_stack.top_mut().unwrap().node_into_child_mut(node_key) {
                Some((consumed_bytes, child_node)) if consumed_bytes == node_key.len() => Some(child_node),
                _ => None
            }
        }
    }

    pub(crate) fn get_focus(&self) -> OpaqueAbstractNodeRef<'_, V, A> {
        let node_key = self.key.node_key();
        if node_key.len() > 0 {
            OpaqueAbstractNodeRef(self.focus_stack.top().unwrap().get_node_at_key(node_key))
        } else {
            debug_assert!(self.at_root());
            OpaqueAbstractNodeRef( unsafe{ AbstractNodeRef::BorrowedRc(self.focus_stack.root_unchecked()) } )
        }
    }
    pub(crate) fn get_focus_at<K: AsRef<[u8]>>(&self, path: K) -> OpaqueAbstractNodeRef<'_, V, A> {
        OpaqueAbstractNodeRef(TrieRefBorrowed::new_with_key_and_path_in(
            self.focus_parent(),
            || self.val(),
            self.key.node_key(),
            path.as_ref(),
            self.alloc.clone(),
        ).into_focus())
    }
    pub(crate) fn try_borrow_focus(&self) -> Option<OpaqueTrieNodeRef<'_, V, A>> {
        let node_key = self.key.node_key();
        if node_key.len() == 0 {
            debug_assert!(self.at_root());
            debug_assert_eq!(self.focus_stack.depth(), 1);
            Some(OpaqueTrieNodeRef( unsafe{ self.focus_stack.root_unchecked() } ))
        } else {
            match self.focus_stack.top().unwrap().node_get_child(node_key) {
                Some((consumed_bytes, child_node)) if consumed_bytes == node_key.len() => Some(OpaqueTrieNodeRef(child_node)),
                //A child that ends short of the focus is a node *above* it: the focus is below a dangling
                // path held as an empty node, so it doesn't exist
                _ => None
            }
        }
    }

    /// Internal method to re-borrow a WriteZipperCore without the `'path` lifetime
    fn as_static_path_zipper(&mut self) -> &mut WriteZipperCore<'a, 'static, V, A> {
        self.prepare_buffers();
        debug_assert!(
            !self.key.origin_path.is_slice() || self.key.origin_path.len() == 0,
            "a prepared zipper must not retain a borrowed origin path"
        );
        unsafe{ &mut *(self as *mut WriteZipperCore<V, A>).cast() }
    }

    //GOAT, the concept of a regularized zipper might not be very useful for WriteZippers, so I may be able to delete this code
    // /// Ensures the zipper is in its regularized form
    // ///
    // /// Unlike a ReadZipper, a WriteZipper's regularized form is holding the parent node at the top of the
    // /// `focus_stack`, where `node_key()` contains the key necesary to access the zipper's focus.  The
    // /// reason is because the most common and expensive operations in a ReadZipper are moves and iteration,
    // /// while the most common operations in a WriteZipper are sets and grafts.  Therefore the regularized
    // /// form is the closest to what's needed to perform those ops
    // ///
    // /// Therefore, `node_key().len() == 0` is usually deregularized.
    // ///
    // /// There is a special case, however, when the `focus_stack.top()` is the zipper's root node.  A
    // /// "thread-safe" WriteZipper must be able to function without accessing the parent node, because
    // /// the parent node may be shared among multiple zippers.
    // #[inline]
    // fn is_regularized(&self) -> bool {
    //     let key_start = self.key.node_key_start();
    //     self.key.prefix_buf.len() > key_start || self.at_root()
    // }

    /// Returns the parent and path from which the top of the focus_stack can be re-acquired
    fn focus_parent(&self) -> &TrieNodeODRc<V, A> {
        let parent_key = self.key.parent_key();
        if parent_key.len() == 0 {
            return unsafe{ self.focus_stack.root_unchecked() }
        }

        let parent_node = self.focus_stack.before_top_unchecked();
        let (key_len, node) = parent_node.node_get_child(parent_key).unwrap();
        debug_assert_eq!(key_len, parent_key.len());
        node
    }

    /// See [ZipperValues::val]
    pub fn val(&self) -> Option<&V> {
        let node_key = self.key.node_key();
        if node_key.len() > 0 {
            self.focus_stack.top().unwrap().node_get_val(node_key)
        } else {
            debug_assert!(self.at_root());
            self.root_val.as_ref().and_then(|val| unsafe{&**val}.as_ref())
        }
    }
    /// See [ZipperValuesAt::val_at]
    pub fn val_at<K: AsRef<[u8]>>(&self, path: K) -> Option<&V> {
        TrieRefBorrowed::new_with_key_and_path_in(
            self.focus_parent(),
            || self.val(),
            self.key.node_key(),
            path.as_ref(),
            self.alloc.clone(),
        ).get_val()
    }
    /// See [ZipperWriting::get_val_mut]
    pub fn get_val_mut(&mut self) -> Option<&mut V> {
        let node_key = self.key.node_key();
        if node_key.len() > 0 {
            self.focus_stack.top_mut().unwrap().node_into_val_ref_mut(node_key)
        } else {
            debug_assert!(self.at_root());
            self.root_val.as_mut().and_then(|val| unsafe{&mut **val}.as_mut())
        }
    }
    /// Consumes the zipper and returns an `&mut` ref to the value at the zipper's focus
    /// Used in the implementation of some top-level PathMap ops
    ///
    /// **WARNING** This API must NOT be made public, because it would allow the tracker to
    /// drop while retaining access to nodes in the trie
    pub(crate) fn into_value_mut(mut self) -> Option<&'a mut V> {
        let node_key = self.key.node_key();
        if node_key.len() > 0 {
            self.focus_stack.into_top().unwrap().node_into_val_ref_mut(node_key)
        } else {
            debug_assert!(self.at_root());
            self.root_val.as_mut().and_then(|val| unsafe{&mut **val}.as_mut())
        }
    }
    /// See [ZipperWriting::get_val_or_set_mut]
    pub fn get_val_or_set_mut(&mut self, default: V) -> &mut V {
        self.get_val_or_set_mut_with(|| default)
    }
    /// See [ZipperWriting::get_val_or_set_mut_with]
    pub fn get_val_or_set_mut_with<F>(&mut self, func: F) -> &mut V
        where F: FnOnce() -> V
    {
        if !self.is_val() {
            self.set_val(func());
        }
        self.get_val_mut().unwrap()
    }
    /// See [ZipperWriting::set_val]
    pub fn set_val(&mut self, val: V) -> Option<V> {
        self.set_val_at(&[], val)
    }
    /// Internal.  `prune`, unless the focus doesn't exist
    ///
    /// A pruning removal is the removal with `prune = false` followed by `prune_path`, which does
    /// nothing at a focus that doesn't exist.  This has to be decided before the removal: pruning
    /// starts wherever the focus's node is empty, and a missing focus below a dangling path held as an
    /// empty node (a write zipper's stump, an emptied graft) is in that empty node too.
    #[inline]
    fn prune_if_focus_exists(&self, prune: bool) -> bool {
        prune && self.path_exists()
    }

    /// Internal.  Whether the focus is a valueless link to an empty node, e.g. the node a `ZipperHead`
    /// splits off at its root to give a read zipper a node of its own.  That is a dangling tip, but the
    /// node holding the link isn't empty, so [Self::prune_path_internal] needs this to recognise it.
    fn focus_is_empty_child_link(&self) -> bool {
        let key = self.key.node_key();
        if key.is_empty() {
            return false
        }
        let node = self.focus_stack.top().unwrap();
        match node.node_get_child(key) {
            Some((consumed, child)) => consumed == key.len() && child.as_tagged().node_is_empty() && !node.node_contains_val(key),
            None => false,
        }
    }

    #[inline(always)]
    fn node_prune_limit(&self, prune: bool) -> usize {
        if prune {
            self.key.origin_path.len().saturating_sub(self.key.node_key_start())
        } else {
            usize::MAX
        }
    }

    /// See [ZipperWriting::remove_val]
    pub fn remove_val(&mut self, prune: bool) -> Option<V> {
        if self.key.node_key().len() == 0 {
            debug_assert!(self.at_root());
            let root_val_ref = self.root_val.as_mut().unwrap();
            return core::mem::take(unsafe{&mut **root_val_ref})
        }
        let prune = self.prune_if_focus_exists(prune);
        let prune_limit = self.node_prune_limit(prune);
        let mut focus_node = self.focus_stack.top_mut().unwrap();
        let result = focus_node.node_remove_val(self.key.node_key(), prune_limit);
        if prune {
            self.prune_path_internal(false);
        }
        result
    }
    /// See [WriteZipper::zipper_head]
    pub fn zipper_head<'z>(&'z mut self) -> ZipperHead<'z, 'a, V, A> {
        self.key.prepare_buffers();
        ZipperHead::new_borrowed(self.as_static_path_zipper())
    }
    /// Consumes the WriteZipper, returning a ZipperHead
    ///
    /// NOTE: Currently this is an internal-only method to enable the [PathMap::zipper_head] method,
    /// although it might be convenient to expose it publicly.  We'd need to make sure the ZipperHead could
    /// carry along the tracker.
    /// UPDATE: No!!!  We definitely don't want to make this method public because a WriteZipperOwned's
    /// WriteZipperCore must never be separated from the fields that back its root (map, etc.).  and also
    /// it should not be separated from its tracker.  So in general it's a very bad idea to consume a
    /// WriteZipperCore without also consuming the object that contains it.
    pub(crate) fn into_zipper_head(self) -> ZipperHead<'a, 'a, V, A> where 'path: 'static {
        //NOTE, we are assuming this method is called from [PathMap::zipper_head] on a freshly-created
        // WriteZipper at the map root.  Is there is an associated path, we need to call `prepare_buffers`,
        // just like [ZipperWriting::zipper_head] does above.
        debug_assert_eq!(self.key.node_key().len(), 0);
        ZipperHead::new_owned(self)
    }
    /// See [ZipperWriting::graft]
    pub fn graft<Z: ZipperInfallibleSubtries<V, A>>(&mut self, read_zipper: &Z) {
        self.graft_internal(read_zipper.get_focus().into_option());

        let _ = match read_zipper.val() {
            Some(src_val) => self.set_val(src_val.clone()),
            None => self.remove_val(false)
        };
    }
    /// See [ZipperWriting::graft_src_at]
    fn graft_src_at<Z: ZipperInfallibleSubtries<V, A>, K: AsRef<[u8]>>(&mut self, src: &Z, path: K) {
        self.graft_internal(src.get_focus_at(&path).into_option());

        let _ = match src.val_at(&path) {
            Some(src_val) => self.set_val(src_val.clone()),
            None => self.remove_val(false)
        };
    }
    /// See [ZipperWriting::graft_map]
    pub fn graft_map(&mut self, map: PathMap<V, A>) {
        let (src_root_node, src_root_val) = map.into_root();
        self.graft_internal(src_root_node);

        let _ = match src_root_val {
            Some(src_val) => self.set_val(src_val),
            None => self.remove_val(false)
        };
    }
    /// Internal helper called by graft_masked_branches
    fn merge_branches_into_focus<CfSrc: crate::dense_byte_node::CoFree<V=V, A=A>, const REMOVE_UNSET: bool>(
        focus_node: &mut TrieNodeODRc<V, A>,
        src_node: &crate::dense_byte_node::ByteNode<CfSrc, A>,
        child_mask: ByteMask,
    ) {
        use crate::dense_byte_node::{merge_branches_into_byte_node, OrdinaryCoFree};

        let replacement = match focus_node.as_tagged() {
            TaggedNodeRef::DenseByteNode(node) => {
                merge_branches_into_byte_node::<_, _, _, _, REMOVE_UNSET>(node, src_node, child_mask)
            },
            TaggedNodeRef::CellByteNode(node) => {
                merge_branches_into_byte_node::<_, _, _, _, REMOVE_UNSET>(node, src_node, child_mask)
            },
            TaggedNodeRef::LineListNode(node) => {
                let mut line_node = node.clone();
                let replacement = line_node.convert_to_dense::<OrdinaryCoFree<V, A>>(child_mask.count_bits() + 2);
                let node = replacement.as_tagged().as_dense().unwrap();
                merge_branches_into_byte_node::<_, _, _, _, REMOVE_UNSET>(node, src_node, child_mask)
            },
            _ => unreachable!(),
        }
        ;
        *focus_node = replacement;
    }
    /// One masked branch of [Self::graft_masked_branches]: `self`'s branch at `byte` becomes the
    /// source's, value included.  A source with nothing there (a dangling branch included) is
    /// grafting nothing; see [Self::empty_branch]
    fn graft_masked_branch<Z: ZipperInfallibleSubtries<V, A>>(&mut self, src: &Z, byte: u8) {
        let src_node = src.get_focus_at([byte]).into_option().filter(|node| !node.as_tagged().node_is_empty());
        let src_val = src.val_at([byte]);
        if src_node.is_none() && src_val.is_none() {
            return self.empty_branch(byte)
        }
        //`graft_src_at`, without looking the source up a second time
        self.descend_to_byte(byte);
        self.graft_internal(src_node);
        match src_val {
            Some(val) => { self.set_val(val.clone()); },
            None => { self.remove_val(false); },
        }
        self.ascend_byte();
    }
    /// Grafting nothing at the branch `byte`: its contents and value go, but the location is
    /// neither created nor destroyed.  An existing branch survives as a dangling path, as after
    /// `graft` of an empty source, and an absent one stays absent
    fn empty_branch(&mut self, byte: u8) {
        self.descend_to_byte(byte);
        if self.path_exists() {
            self.remove_branches(false);
            self.remove_val(false);
        }
        self.ascend_byte();
    }
    /// See [ZipperWriting::graft_masked_branches]
    pub fn graft_masked_branches<Z: ZipperInfallibleSubtries<V, A>>(&mut self, src: &Z, child_mask: ByteMask, remove_unset: bool) {
        // The dense-node merge handles both pieces of the contract directly: it removes
        // masked branches absent from `src`, and (when requested) every unmasked branch.
        // Do not pre-clear or pre-filter `self`: that throws away the destination node the
        // merge is meant to copy selectively, turning the bulk path into a rebuild.
        match child_mask.count_bits() {
            0 => {
                if remove_unset {
                    self.remove_branches(false);
                }
            }
            1 => {
                if remove_unset {
                    self.remove_branches(false);
                }
                // SAFETY: this arm is selected only when `child_mask` has one bit.
                let byte = unsafe { child_mask.indexed_bit::<true>(0).unwrap_unchecked() };
                self.graft_masked_branch(src, byte);
            }
            2 => {
                if remove_unset {
                    self.remove_branches(false);
                }
                // SAFETY: this arm is selected only when `child_mask` has two bits.
                let first_byte = unsafe { child_mask.indexed_bit::<true>(0).unwrap_unchecked() };
                self.graft_masked_branch(src, first_byte);

                // SAFETY: `first_byte` is one of the two set bits, so it has a successor.
                let second_byte = unsafe { child_mask.next_bit(first_byte).unwrap_unchecked() };
                self.graft_masked_branch(src, second_byte);
            }
            _ => {
                let src_focus = src.get_focus();
                self.graft_masked_from_node(src_focus.try_as_tagged(), child_mask, remove_unset);
            }
        }
    }

    /// The byte-node merge behind [Self::graft_masked_branches] (more than two masked branches)
    /// and [Self::graft_child_maps]: each masked branch of the focus becomes `src`'s branch, and a
    /// masked branch `src` lacks is emptied but kept as a dangling path, as by `graft` of nothing
    fn graft_masked_from_node(&mut self, src: Option<TaggedNodeRef<'_, V, A>>, child_mask: ByteMask, remove_unset: bool) {
        //A source with nothing below its focus empties the masked branches; that is the merge
        // below with an empty byte node as the source
        let src = src.filter(|node| !node.node_is_empty());
        if src.is_none() && (remove_unset || child_mask & self.child_mask() == ByteMask::EMPTY) {
            if remove_unset {
                self.remove_branches(false);
            }
            return
        }
        //An empty node holds no allocation, so it can live on the stack
        let empty_src = crate::dense_byte_node::DenseByteNode::<V, A>::new_in(self.alloc.clone());
        let src_tagged = match src {
            Some(src) => src,
            None => empty_src.as_tagged(),
        };
        // Split the focus if we're in the middle of another node.  A focus that
        // is a dangling stub (an empty child node, which `get_child_mut` declines
        // to hand out) has no node to merge into even after the split, so the
        // branches are merged into a fresh node that is grafted in afterwards.
        // This used to unwrap the missing node.
        // A focus that does not exist is not split either, since the split would
        // create it: the fresh node is grafted only if the merge produced something.
        let mut fresh_node: Option<TrieNodeODRc<V, A>> = None;
        let self_focus_node = match self.try_borrow_focus_mut() {
            Some(node) => node,
            None => {
                if self.path_exists() {
                    self.split_at_focus();
                }
                match self.try_borrow_focus_mut() {
                    Some(node) => node,
                    None => {
                        let alloc = self.alloc.clone();
                        fresh_node.insert(TrieNodeODRc::new_in(
                            crate::dense_byte_node::DenseByteNode::<V, A>::new_in(alloc.clone()), alloc))
                    }
                }
            }
        };
        match src_tagged {
            TaggedNodeRef::DenseByteNode(src_node) => {
                if remove_unset {
                    Self::merge_branches_into_focus::<crate::dense_byte_node::OrdinaryCoFree<V, A>, true>(self_focus_node, src_node, child_mask);
                } else {
                    Self::merge_branches_into_focus::<crate::dense_byte_node::OrdinaryCoFree<V, A>, false>(self_focus_node, src_node, child_mask);
                }
            },
            TaggedNodeRef::CellByteNode(src_node) => {
                if remove_unset {
                    Self::merge_branches_into_focus::<crate::dense_byte_node::CellCoFree<V, A>, true>(self_focus_node, src_node, child_mask);
                } else {
                    Self::merge_branches_into_focus::<crate::dense_byte_node::CellCoFree<V, A>, false>(self_focus_node, src_node, child_mask);
                }
            },
            TaggedNodeRef::LineListNode(src_node) => {
                let mut src_node = src_node.clone();
                let src_dense = src_node.convert_to_dense::<crate::dense_byte_node::OrdinaryCoFree<V, A>>(3);
                let src_dense = src_dense.as_tagged().as_dense().unwrap();
                if remove_unset {
                    Self::merge_branches_into_focus::<crate::dense_byte_node::OrdinaryCoFree<V, A>, true>(self_focus_node, src_dense, child_mask);
                } else {
                    Self::merge_branches_into_focus::<crate::dense_byte_node::OrdinaryCoFree<V, A>, false>(self_focus_node, src_dense, child_mask);
                }
            },
            TaggedNodeRef::TinyRefNode(src_node) => {
                let mut src_node = src_node.into_full().unwrap();
                let src_dense = src_node.convert_to_dense::<crate::dense_byte_node::OrdinaryCoFree<V, A>>(3);
                let src_dense = src_dense.as_tagged().as_dense().unwrap();
                if remove_unset {
                    Self::merge_branches_into_focus::<crate::dense_byte_node::OrdinaryCoFree<V, A>, true>(self_focus_node, src_dense, child_mask);
                } else {
                    Self::merge_branches_into_focus::<crate::dense_byte_node::OrdinaryCoFree<V, A>, false>(self_focus_node, src_dense, child_mask);
                }
            },
            TaggedNodeRef::EmptyNode => unreachable!(),
        }
        if let Some(node) = fresh_node {
            if !node.as_tagged().node_is_empty() {
                self.graft_internal(Some(node));
            }
        }
    }

    /// Optimized implementation of [ZipperWriting::graft_child_maps] for WriteZipperCore
    ///
    /// This implementation constructs a new node with the appropriate children directly,
    /// rather than descending/ascending for each child.
    pub fn graft_child_maps<I: IntoIterator<Item=PathMap<V, A>>>(&mut self, child_mask: ByteMask, maps: I, remove_unset: bool) {
        let map_count = child_mask.count_bits();

        // With enough children to justify a ByteNode, gather the maps into one
        if map_count > 2 {
            let mut new_node = crate::dense_byte_node::DenseByteNode::with_capacity_in(map_count, self.alloc.clone());
            let mut maps_iter = maps.into_iter();
            for child_byte in child_mask.iter() {
                let map = maps_iter.next().expect("maps iterator returned fewer items than the number of set bits in child_mask");
                let (src_root_node, src_root_val) = map.into_root();
                if let Some(node) = src_root_node.filter(|n| !n.as_tagged().node_is_empty()) {
                    new_node.set_child(child_byte, node);
                }
                if let Some(val) = src_root_val {
                    new_node.set_val(child_byte, val);
                }
            }
            if !remove_unset {
                //Each branch is *replaced* by its map, exactly as `graft_masked_branches` replaces
                // it with the source's, so merge the gathered node in the same way
                return self.graft_masked_from_node(Some(new_node.as_tagged()), child_mask, false)
            }
            //Replacing all children: the gathered node is the new focus
            let new_node_odrc = TrieNodeODRc::new_in(new_node, self.alloc.clone());
            if new_node_odrc.as_tagged().node_is_empty() {
                // Every map was empty.  Grafting the empty node would create the focus out of nothing
                self.remove_branches(false);
            } else {
                self.graft_internal(Some(new_node_odrc));
            }
        } else {
            // If we don't have enough children to justify forcing a new ByteNode, just set the nodes
            if remove_unset {
                self.remove_branches(false);
            }
            let mut maps_iter = maps.into_iter();
            for child_byte in child_mask.iter() {
                let map = maps_iter.next().expect("maps iterator returned fewer items than the number of set bits in child_mask");
                let (src_root_node, src_root_val) = map.into_root();

                let src_root_node = src_root_node.filter(|n| !n.as_tagged().node_is_empty());
                if remove_unset {
                    //Everything below the focus is already gone
                    if let Some(node) = src_root_node {
                        self.set_node_at_child_path(&[child_byte], node)
                    }
                    if let Some(val) = src_root_val {
                        let _ = self.set_val_at(&[child_byte], val);
                    }
                } else {
                    //Each branch is *replaced* by its map, the way `graft` replaces a subtrie.  An
                    // empty map empties the branch, whose location survives as a dangling path
                    self.descend_to_byte(child_byte);
                    match src_root_node {
                        Some(node) => self.graft_internal(Some(node)),
                        None => { self.remove_branches(false); },
                    }
                    match src_root_val {
                        Some(val) => { self.set_val(val); },
                        None => { self.remove_val(false); },
                    }
                    self.ascend_byte();
                }
            }
        }
    }

    /// Sets a child node at a position below the current focus
    #[inline]
    fn set_node_at_child_path(&mut self, path: &[u8], src: TrieNodeODRc<V, A>) {
        let sub_branch_added = self.with_node_at_path(path,
            |node, key| {
                node.node_set_branch(key, src)
            },
            |_, _| true);
        if sub_branch_added {
            self.mend_root();
            self.descend_to_internal();
        }
    }

    /// Sets a value at a path relative to the focus
    #[inline]
    fn set_val_at<K: AsRef<[u8]>>(&mut self, path: K, val: V) -> Option<V> {
        let path = path.as_ref();

        //Special case for the root val
        if path.is_empty() && self.key.node_key().is_empty() {
            debug_assert!(self.at_root());
            let root_val_ref = self.root_val.as_mut().unwrap();
            return core::mem::replace(unsafe { &mut **root_val_ref }, Some(val));
        }
        let (old_val, created_subnode) = if path.is_empty() {
            self.in_zipper_mut_static_result(
                |node, remaining_key| node.node_set_val(remaining_key, val),
                |_new_leaf_node, _remaining_key| (None, true))
        } else {
            self.with_node_at_path(path,
                |node, remaining_key| node.node_set_val(remaining_key, val),
                |_new_leaf_node, _remaining_key| (None, true))
        };
        if created_subnode {
            self.mend_root();
            self.descend_to_internal();
        }
        old_val
    }

    /// See [ZipperWriting::join_into]
    pub fn join_into<Z: ZipperInfallibleSubtries<V, A>>(&mut self, read_zipper: &Z) -> AlgebraicStatus where V: Lattice {
        let src_root_val = read_zipper.val().cloned();
        let val_status = match (self.get_val_mut(), src_root_val) {
            (Some(self_val), Some(src_val)) => { self_val.join_into(src_val) },
            (None, Some(src_val)) => { self.set_val(src_val); AlgebraicStatus::Element },
            (Some(_), None) => { AlgebraicStatus::Identity },
            (None, None) => { AlgebraicStatus::None },
        };

        let src = read_zipper.get_focus();
        let self_focus = self.get_focus();
        if src.is_none() || src.as_tagged().node_is_empty() {
            let node_status = if self_focus.is_none() || self_focus.as_tagged().node_is_empty() {
                AlgebraicStatus::None
            } else {
                AlgebraicStatus::Identity
            };
            return node_status.merge(val_status, true, true);
        }
        // `try_as_tagged` answers `Some` for a `BorrowedRc` whatever it holds, so an empty
        // destination must be treated the same as a missing destination. Unioning nothing with
        // the source produces the source; otherwise `pjoin_dyn` reports `SELF_IDENT` and drops it.
        let node_status = match self_focus.try_as_tagged().filter(|n| !n.node_is_empty()) {
            Some(self_node) => {
                match self_node.pjoin_dyn(src.as_tagged()) {
                    AlgebraicResult::Element(joined) => {
                        self.graft_internal(Some(joined));
                        AlgebraicStatus::Element
                    }
                    AlgebraicResult::Identity(mask) => {
                        if mask & SELF_IDENT > 0 {
                            AlgebraicStatus::Identity
                        } else {
                            debug_assert!(mask & COUNTER_IDENT > 0);
                            self.graft_internal(src.into_option());
                            AlgebraicStatus::Element
                        }
                    },
                    AlgebraicResult::None => {
                        self.graft_internal(None);
                        AlgebraicStatus::None
                    }
                }
            },
            // No destination node, or an empty one: the result is the source.
            None => { self.graft_internal(src.into_option()); AlgebraicStatus::Element }
        };
        node_status.merge(val_status, true, true)
    }
    /// See [ZipperWriting::join_map_into]
    pub fn join_map_into(&mut self, map: PathMap<V, A>) -> AlgebraicStatus where V: Lattice {
        let (src_root_node, src_root_val) = map.into_root();
        let val_status = match (self.get_val_mut(), src_root_val) {
            (Some(self_val), Some(src_val)) => { self_val.join_into(src_val) },
            (None, Some(src_val)) => { self.set_val(src_val); AlgebraicStatus::Element },
            (Some(_), None) => { AlgebraicStatus::Identity },
            (None, None) => { AlgebraicStatus::None },
        };

        let self_focus = self.get_focus();
        let src = match src_root_node.filter(|node| !node.as_tagged().node_is_empty()) {
            Some(src) => src,
            None => {
                //Joining nothing changes nothing, at a focus that exists.  Whether an empty node
                // happens to be materialised below the focus must not matter.
                let node_status = if self.path_exists() {
                    AlgebraicStatus::Identity
                } else {
                    AlgebraicStatus::None
                };
                return node_status.merge(val_status, true, true);
            }
        };
        let node_status = match self_focus.try_as_tagged() {
            Some(self_node) => {
                match self_node.pjoin_dyn(src.as_tagged()) {
                    AlgebraicResult::Element(joined) => {
                        self.graft_internal(Some(joined));
                        AlgebraicStatus::Element
                    },
                    AlgebraicResult::Identity(mask) => {
                        if mask & SELF_IDENT > 0 {
                            AlgebraicStatus::Identity
                        } else {
                            debug_assert!(mask & COUNTER_IDENT > 0);
                            self.graft_internal(Some(src));
                            AlgebraicStatus::Element
                        }
                    },
                    AlgebraicResult::None => {
                        self.graft_internal(None);
                        AlgebraicStatus::None
                    }
                }
            },
            None => { self.graft_internal(Some(src)); AlgebraicStatus::Element }
        };

        node_status.merge(val_status, true, true)
    }
    /// See [ZipperWriting::join_into_take]
    pub fn join_into_take<Z: ZipperInfallibleSubtries<V, A> + ZipperWriting<V, A>>(&mut self, src_zipper: &mut Z, prune: bool) -> AlgebraicStatus where V: Lattice {
        // Remove the source value before taking its branches so pruning can empty the focus.
        let val_status = match (self.get_val_mut(), src_zipper.remove_val(false)) {
            (Some(self_val), Some(src_val)) => self_val.join_into(src_val),
            (None, Some(src_val)) => { self.set_val(src_val); AlgebraicStatus::Element },
            (Some(_), None) => AlgebraicStatus::Identity,
            (None, None) => AlgebraicStatus::None,
        };

        // Dangling focuses may be represented by empty sentinel nodes, which cannot be grafted
        // or made mutable. Treat them as absent branches on either side of the join.
        let node_status = match src_zipper.take_focus(prune).filter(|n| !n.as_tagged().node_is_empty()) {
            None => {
                let self_focus = self.get_focus();
                if self_focus.is_none() || self_focus.as_tagged().node_is_empty() {
                    AlgebraicStatus::None
                } else {
                    AlgebraicStatus::Identity
                }
            },
            Some(src) => {
                match self.take_focus(false) {
                    Some(mut self_node) if !self_node.as_tagged().node_is_empty() => {
                        let status = self_node.join_into(src);
                        self.graft_internal(Some(self_node));
                        status
                    },
                    _ => {
                        self.graft_internal(Some(src));
                        AlgebraicStatus::Element
                    }
                }
            }
        };
        node_status.merge(val_status, true, true)
    }
    /// See [ZipperWriting::join_k_path_into]
    pub fn join_k_path_into(&mut self, byte_cnt: usize, prune: bool) -> bool where V: Lattice {
        if byte_cnt == 0 {
            let result = self.is_val() || self.child_count() > 0;
            if prune && !result { self.prune_path(); }
            return result
        }

        let mut root_val = None;
        let new_node = self.get_focus().into_option().and_then(|mut self_node| {
            self_node.make_mut().drop_head_dyn(byte_cnt, &mut root_val)
        }).filter(|node| !node.as_tagged().node_is_empty());
        let result = root_val.is_some() || new_node.is_some();
        self.graft_internal(new_node);
        if self.key.node_key().is_empty() {
            debug_assert!(self.at_root());
            // At the map root, replace the separately stored value without another node lookup.
            let root_val_ref = self.root_val.as_mut().unwrap();
            unsafe { **root_val_ref = root_val; }
        } else {
            match root_val {
                Some(val) => { self.set_val(val); },
                None => { self.remove_val(false); },
            }
        }
        if prune && !result {
            self.prune_path();
        }
        result
    }
    /// See [ZipperWriting::meet_k_path_into]
    pub fn meet_k_path_into(&mut self, byte_cnt: usize, prune: bool) -> bool where V: Lattice {
        if byte_cnt == 0 {
            if prune { self.drop_dangling_below_focus(); }
            let result = self.is_val() || self.below_focus_has_val();
            if prune && !result { self.prune_path(); }
            return result
        }
        // The provisional k-path iterator requires at least one child to terminate.
        if self.child_count() == 0 {
            self.remove_subtrie(prune);
            return false
        }
        //GOAT, this is a provisional implementation with the wrong performance characteristics, but should have the right behavior
        let temp_map = if self.descend_first_k_path(byte_cnt) {
            let mut temp_map = self.take_map(false).unwrap_or_else(|| PathMap::new_in(self.alloc.clone()));

            while self.to_next_k_path(byte_cnt) {
                if temp_map.is_empty() {
                    self.ascend(byte_cnt);
                    break;
                }
                let other_map = self.take_map(false).unwrap_or_else(|| PathMap::new_in(self.alloc.clone()));
                temp_map = temp_map.meet(&other_map);
            }
            temp_map
        } else {
            PathMap::new_in(self.alloc.clone())
        };
        //Only values count: a result of nothing but dangling paths is empty
        if temp_map.val_at::<&[u8]>(&[]).is_none() && !temp_map.read_zipper().to_next_val() {
            self.remove_subtrie(prune);
            false
        } else {
            self.graft_map(temp_map);
            if prune {
                self.drop_dangling_below_focus();
            }
            true
        }
    }

    /// GOAT.  Trash impl of k_path iteration, to facilitate provisional impl of `meet_k_path_into`
    fn descend_first_k_path(&mut self, k: usize) -> bool {
        self.k_path_internal(k, self.path().len())
    }

    /// GOAT.  Trash impl of k_path iteration, to facilitate provisional impl of `meet_k_path_into`
    fn to_next_k_path(&mut self, k: usize) -> bool {
        let base_idx = if self.path().len() >= k {
            self.path().len() - k
        } else {
            return false
        };
        self.k_path_internal(k, base_idx)
    }

    /// GOAT.  Trash impl of k_path iteration, to facilitate provisional impl of `meet_k_path_into`
    #[inline]
    fn k_path_internal(&mut self, k: usize, base_idx: usize) -> bool {
        loop {
            if self.path().len() < base_idx + k {
                while self.descend_first_byte().is_some() {
                    if self.path().len() == base_idx + k { return true }
                }
            }
            if self.to_next_sibling_byte().is_some() {
                if self.path().len() == base_idx + k { return true }
                continue
            }
            while self.path().len() > base_idx {
                self.ascend_byte();
                if self.path().len() == base_idx { return false }
                if self.to_next_sibling_byte().is_some() { break }
            }
        }
    }

    /// See [ZipperWriting::insert_prefix]
    pub fn insert_prefix<K: AsRef<[u8]>>(&mut self, prefix: K) -> bool {
        let prefix = prefix.as_ref();
        if prefix.is_empty() {
            return self.path_exists();
        }
        let focus_node = self.get_focus().into_option();
        let focus_val = self.remove_val(false);
        if let Some(focus_node) = focus_node {
            let prefixed = make_parents_in(prefix, focus_node, self.alloc.clone());
            self.graft_internal(Some(prefixed));
        } else if focus_val.is_none() {
            if !self.path_exists() {
                return false;
            }
            let prefixed = make_parents_in(prefix, TrieNodeODRc::new_empty(), self.alloc.clone());
            self.graft_internal(Some(prefixed));
        }
        if let Some(val) = focus_val {
            self.set_val_at(prefix, val);
        }
        true
    }
    /// See [ZipperWriting::remove_prefix]
    pub fn remove_prefix(&mut self, n: usize) -> usize {
        if n == 0 || self.at_root() {
            return 0;
        }
        let downstream_node = self.get_focus().into_option();
        let focus_val = self.remove_val(false);
        let ascended = self.ascend(n);
        self.graft_internal(downstream_node);
        match focus_val {
            Some(val) => { self.set_val(val); },
            None => { self.remove_val(false); },
        }
        ascended
    }
    /// The subtrie below the focus as a map without a root value, sharing the focus node
    fn below_focus_map(&self) -> Option<PathMap<V, A>> {
        self.get_focus().into_option().map(|node| PathMap::new_with_root_in(Some(node), None, self.alloc.clone()))
    }
    /// `true` if any value lies strictly below the focus.  Stops at the first one
    fn below_focus_has_val(&self) -> bool {
        match self.below_focus_map() {
            Some(map) => map.read_zipper().to_next_val(),
            None => false,
        }
    }
    /// Removes every dangling path strictly below the focus; the focus itself stays.  Walks the
    /// whole subtrie, but only copies the nodes along the paths it removes
    fn drop_dangling_below_focus(&mut self) {
        /// Returns whether the subtrie below `rz`'s focus holds a value.  Records, for every location
        /// that survives, the child bytes whose subtries hold none
        fn walk<Z: ZipperMoving + ZipperPath + ZipperValues<V2>, V2>(rz: &mut Z, at_top: bool, doomed: &mut Vec<(Vec<u8>, ByteMask)>) -> bool {
            let mut drop = ByteMask::EMPTY;
            let mut any = false;
            for b in rz.child_mask().iter() {
                rz.descend_to_byte(b);
                let has = rz.is_val() | walk(rz, false, doomed);
                rz.ascend_byte();
                if has { any = true } else { drop.set_bit(b) }
            }
            if drop != ByteMask::EMPTY && (any || at_top || rz.is_val()) {
                doomed.push((rz.path().to_vec(), drop));
            }
            any
        }
        let Some(map) = self.below_focus_map() else { return };
        let mut doomed = vec![];
        walk(&mut map.read_zipper(), true, &mut doomed);
        drop(map);
        for (path, drop) in doomed {
            self.descend_to(&path);
            let keep = self.child_mask() & drop.not();
            self.remove_unmasked_branches(keep, false);
            self.ascend(path.len());
        }
    }
    /// See [ZipperWriting::meet_into]
    pub fn meet_into<Z: ZipperInfallibleSubtries<V, A>>(&mut self, read_zipper: &Z, prune: bool) -> AlgebraicStatus where V: Lattice {
        let src_root_val = read_zipper.val();
        let (val_status, val_was_none) = match (self.get_val_mut(), src_root_val) {
            (Some(self_val), Some(src_val)) => {
                let new_status = match self_val.pmeet(src_val) {
                    AlgebraicResult::Element(new_val) => {self.set_val(new_val); AlgebraicStatus::Element },
                    AlgebraicResult::None => {self.remove_val(prune); AlgebraicStatus::None },
                    AlgebraicResult::Identity(mask) if mask & SELF_IDENT > 0 => { AlgebraicStatus::Identity },
                    //The meet is the source's value
                    AlgebraicResult::Identity(_) => { self.set_val(src_val.clone()); AlgebraicStatus::Element },
                };
                (new_status, false)
            },
            (None, Some(_)) => { (AlgebraicStatus::None, true) },
            (Some(_), None) => { self.remove_val(prune); (AlgebraicStatus::None, false) },
            (None, None) => { (AlgebraicStatus::None, true) },
        };

        let node_was_none;
        let node_status = match self.get_focus().try_as_tagged() {
            Some(self_node) => {
                if !self_node.node_is_empty() {
                    node_was_none = false;
                    let src = read_zipper.get_focus();
                    if src.is_none() {
                        self.graft_internal(None);
                        if prune {
                            self.prune_path();
                        }
                        AlgebraicStatus::None
                    } else {
                        match self_node.pmeet_dyn(src.as_tagged()) {
                            AlgebraicResult::Element(intersection) => {
                                self.graft_internal(Some(intersection));
                                AlgebraicStatus::Element
                            },
                            AlgebraicResult::None => {
                                self.graft_internal(None);
                                if prune {
                                    self.prune_path();
                                }
                                AlgebraicStatus::None
                            },
                            AlgebraicResult::Identity(mask) => {
                                if mask & SELF_IDENT > 0 {
                                    AlgebraicStatus::Identity
                                } else {
                                    debug_assert_eq!(mask, COUNTER_IDENT); //It's gotta be self or other
                                    self.graft_internal(Some(src.into_option().unwrap()));
                                    AlgebraicStatus::Element
                                }
                            },
                        }
                    }
                } else {
                    node_was_none = true;
                    AlgebraicStatus::None
                }
            },
            None => {
                node_was_none = true;
                AlgebraicStatus::None
            }
        };

        //`prune` leaves no dangling path below the focus.  Without it some may remain, but the
        // status only reflects the values: a result without any is `None`
        if prune {
            self.drop_dangling_below_focus();
        }
        let node_status = match node_status {
            AlgebraicStatus::None => AlgebraicStatus::None,
            status => if self.below_focus_has_val() { status } else { AlgebraicStatus::None },
        };
        if prune {
            self.prune_path();
        }

        node_status.merge(val_status, node_was_none, val_was_none)
    }
    /// See [WriteZipper::meet_2]
    pub fn meet_2<ZA: ZipperInfallibleSubtries<V, A>, ZB: ZipperInfallibleSubtries<V, A>>(&mut self, rz_a: &ZA, rz_b: &ZB) -> AlgebraicStatus where V: Lattice {
        let root_val = match (rz_a.val(), rz_b.val()) {
            (Some(a), Some(b)) => a.pmeet(b).into_option([a, b]),
            _ => None,
        };
        let a_focus = rz_a.get_focus();
        let b_focus = rz_b.get_focus();
        let intersection = match (a_focus.try_as_tagged(), b_focus.try_as_tagged()) {
            (Some(a), Some(b)) => a.pmeet_dyn(b).map_into_option(|idx| match idx {
                0 => a_focus.into_option(),
                1 => b_focus.into_option(),
                _ => unreachable!(),
            }),
            _ => None,
        }.filter(|node| !node.as_tagged().node_is_empty());
        let has_root_val = root_val.is_some();
        self.graft_internal(intersection);
        match root_val {
            Some(val) => { self.set_val(val); },
            None => { self.remove_val(false); },
        }
        //Dangling paths may remain, but a result without values is `None`
        if has_root_val || self.below_focus_has_val() { AlgebraicStatus::Element } else { AlgebraicStatus::None }
    }
    /// See [ZipperWriting::subtract_into]
    pub fn subtract_into<Z: ZipperInfallibleSubtries<V, A>>(&mut self, read_zipper: &Z, prune: bool) -> AlgebraicStatus where V: DistributiveLattice {
        let src_root_val = read_zipper.val();
        let (val_status, val_was_none) = match (self.get_val_mut(), src_root_val) {
            (Some(self_val), Some(src_val)) => {
                let new_status = match self_val.psubtract(src_val) {
                    AlgebraicResult::Element(new_val) => {self.set_val(new_val); AlgebraicStatus::Element },
                    AlgebraicResult::None => {self.remove_val(prune); AlgebraicStatus::None },
                    AlgebraicResult::Identity(_) => { AlgebraicStatus::Identity }
                };
                (new_status, false)
            },
            (None, Some(_)) => { (AlgebraicStatus::None, true) },
            (Some(_), None) => { (AlgebraicStatus::Identity, false) },
            (None, None) => { (AlgebraicStatus::None, true) },
        };

        let node_was_none;
        let src = read_zipper.get_focus();
        let self_focus = self.get_focus();
        let self_focus = self_focus.try_as_tagged().and_then(|node| {
            match node.node_is_empty() {
                true => None,
                false => Some(node)
            }
        });
        let node_status = if src.is_none() {
            if self_focus.is_none() {
                node_was_none = true;
                AlgebraicStatus::None
            } else {
                node_was_none = false;
                AlgebraicStatus::Identity
            }
        } else {
            match self_focus {
                Some(self_node) => {
                    node_was_none = false;
                    match self_node.psubtract_dyn(src.as_tagged()) {
                        AlgebraicResult::Element(diff) => {
                            self.graft_internal(Some(diff));
                            AlgebraicStatus::Element
                        },
                        AlgebraicResult::None => {
                            self.graft_internal(None);
                            if prune {
                                self.prune_path();
                            }
                            AlgebraicStatus::None
                        },
                        AlgebraicResult::Identity(mask) => {
                            debug_assert_eq!(mask, SELF_IDENT); //subtract is non-commutative
                            AlgebraicStatus::Identity
                        },
                    }
                },
                None => {
                    node_was_none = true;
                    AlgebraicStatus::None
                }
            }
        };

        if prune && node_was_none {
            // No node operation ran at an already dangling focus.
            self.prune_path();
        }

        node_status.merge(val_status, node_was_none, val_was_none)
    }
    /// See [WriteZipper::restrict]
    pub fn restrict<Z: ZipperInfallibleSubtries<V, A>>(&mut self, read_zipper: &Z) -> AlgebraicStatus {
        if read_zipper.is_val() {
            return if self.is_val() || self.child_count() > 0 {
                AlgebraicStatus::Identity
            } else {
                AlgebraicStatus::None
            }
        }
        let removed_val = self.remove_val(false).is_some();
        let src = read_zipper.get_focus();
        if src.is_none() || src.as_tagged().node_is_empty() {
            self.graft_internal(None);
            return AlgebraicStatus::None
        }
        match self.get_focus().try_as_tagged().filter(|n| !n.node_is_empty()) {
            Some(self_node) => {
                match self_node.prestrict_dyn(src.as_tagged()) {
                    AlgebraicResult::Element(restricted) if restricted.as_tagged().node_is_empty() => {
                        self.graft_internal(None);
                        AlgebraicStatus::None
                    },
                    AlgebraicResult::Element(restricted) => {
                        self.graft_internal(Some(restricted));
                        AlgebraicStatus::Element
                    },
                    AlgebraicResult::None => {
                        self.graft_internal(None);
                        AlgebraicStatus::None
                    },
                    AlgebraicResult::Identity(mask) => {
                        debug_assert_eq!(mask, SELF_IDENT); //restrict is non-commutative
                        if removed_val { AlgebraicStatus::Element } else { AlgebraicStatus::Identity }
                    },
                }
            },
            None => AlgebraicStatus::None
        }
    }
    /// See [WriteZipper::restricting]
    pub fn restricting<Z: ZipperInfallibleSubtries<V, A>>(&mut self, read_zipper: &Z) -> bool {
        //Either side with nothing below its focus leaves `self` alone, whether or not an empty
        // node happens to be materialised there
        let src = read_zipper.get_focus();
        if src.try_as_tagged().map_or(true, |node| node.node_is_empty()) {
            return false
        }
        match self.get_focus().try_as_tagged().filter(|node| !node.node_is_empty()) {
            Some(self_node) => {
                match src.as_tagged().prestrict_dyn(self_node) {
                    AlgebraicResult::Element(restricted) => self.graft_internal(Some(restricted)),
                    AlgebraicResult::None => self.graft_internal(None),
                    AlgebraicResult::Identity(mask) => {
                        debug_assert_eq!(mask, SELF_IDENT); //restrict is non-commutative
                        self.graft_internal(src.into_option())
                    },
                }
                true
            },
            None => false
        }
    }
    /// See [WriteZipper::remove_branches]
    pub fn remove_branches(&mut self, prune: bool) -> bool {
        let prune = self.prune_if_focus_exists(prune);
        let node_key = self.key.node_key();
        if node_key.len() > 0 {
            let prune_limit = self.node_prune_limit(prune);
            let mut focus_node = self.focus_stack.top_mut().unwrap();
            let removed = focus_node.node_remove_all_branches(node_key, prune_limit);
            if prune {
                self.prune_path_internal(false);
            }
            removed
        } else {
            debug_assert_eq!(self.focus_stack.depth(), 1);
            if self.focus_stack.top().map(|node| node.node_is_empty()).unwrap_or(false) {
                return false
            } else {
                self.focus_stack.to_root();
                let stack_root = self.focus_stack.root_mut().unwrap();
                *stack_root = TrieNodeODRc::new_allocated_in(0, 0, self.alloc.clone());
                true
            }
        }
    }
    /// Optimized implementation of [ZipperWriting::remove_subtrie].
    pub fn remove_subtrie(&mut self, prune: bool) -> bool {
        if self.key.node_key().is_empty() {
            // At the map root, the value is stored separately from the branches.
            let removed_branches = self.remove_branches(false);
            let removed_val = self.remove_val(false).is_some();
            return removed_branches || removed_val;
        }

        let prune = self.prune_if_focus_exists(prune);
        let prune_limit = self.node_prune_limit(prune);
        let removed = {
            // Hold one mutable node guard and defer pruning until both removals are complete.
            let mut focus_node = self.focus_stack.top_mut().unwrap();
            let key = self.key.node_key();
            let removed_branches = focus_node.node_remove_all_branches(key, usize::MAX);
            let removed_val = focus_node.node_remove_val(key, prune_limit).is_some();
            removed_branches || removed_val
        };
        if prune {
            self.prune_path_internal(false);
        }
        removed
    }

    /// See [WriteZipper::take_map]
    pub fn take_map(&mut self, prune: bool) -> Option<PathMap<V, A>> {
        let root_val = self.remove_val(prune);

        //An empty node left at the focus (e.g. by `create_path` or `remove_val`) is nothing to take
        let root_node = self.take_focus(prune).filter(|node| !node.as_tagged().node_is_empty());

        if root_node.is_some() || root_val.is_some() {
            Some(PathMap::new_with_root_in(root_node, root_val, self.alloc.clone()))
        } else {
            None
        }
    }
    /// See [WriteZipper::remove_unmasked_branches]
    pub fn remove_unmasked_branches(&mut self, mask: ByteMask, prune: bool) {
        let prune = self.prune_if_focus_exists(prune);
        let node_key = self.key.node_key();
        let prune_limit = self.node_prune_limit(prune);
        let mut focus_node = self.focus_stack.top_mut().unwrap();
        if node_key.len() > 0 {
            match focus_node.node_get_child_mut(node_key) {
                Some((consumed_bytes, child_node)) => {
                    if node_key.len() >= consumed_bytes && !child_node.is_empty() {
                        child_node.make_mut().node_remove_unmasked_branches(&node_key[consumed_bytes..], mask, prune_limit.saturating_sub(consumed_bytes));
                        if child_node.as_tagged().node_is_empty() {
                            focus_node.node_remove_all_branches(&node_key[..consumed_bytes], prune_limit);
                        }
                    } else {
                        //Zipper is positioned at non-existent or dangling node.  Removing anything from nothing is nothing
                    }
                },
                None => {
                    focus_node.node_remove_unmasked_branches(node_key, mask, prune_limit);
                }
            }
        } else {
            debug_assert!(self.key.prefix_buf.len() <= self.key.origin_path.len()); //Equivalent to `self.at_root()`, but can't borrow `self` here
            focus_node.node_remove_unmasked_branches(node_key, mask, prune_limit);
        }
        if prune {
            self.prune_path_internal(false);
        }
    }

    /// See [ZipperWriting::create_path]
    fn create_path(&mut self) -> bool {
        if self.key.node_key().len() == 0 {
            debug_assert!(self.at_root());
            return false;
        } else {
            let (created_path, created_subnode) = self.in_zipper_mut_static_result(
                |node, remaining_key| node.node_create_dangling(remaining_key),
                |_new_leaf_node, _remaining_key| (true, true));
            if created_subnode {
                self.mend_root();
                self.descend_to_internal();
            }
            created_path
        }
    }

    /// See [ZipperWriting::prune_path]
    pub(crate) fn prune_path(&mut self) -> usize {
        self.prune_path_with_floor(0)
    }

    /// [Self::prune_path] that removes nothing at or above `floor`; see [Self::prune_path_internal_with_floor]
    pub(crate) fn prune_path_with_floor(&mut self, floor: usize) -> usize {
        let key = self.key.node_key();
        if key.len() > 0 {
            let min_keep_len = self.key.origin_path.len().max(floor).saturating_sub(self.key.node_key_start());
            let node_pruned_bytes = self.focus_stack.top_mut().unwrap().node_remove_dangling(key, min_keep_len);
            let trie_pruned_bytes = if node_pruned_bytes > 0 {
                let pruned = self.prune_path_internal_with_floor(false, floor);
                //Removing the dangling path can restructure the node, so that the focus key now runs
                // through a child node the stack has not descended into
                self.descend_to_internal();
                pruned
            } else { 0 };
            node_pruned_bytes.max(trie_pruned_bytes)
        } else {
            0
        }
    }

    /// See [ZipperWriting::prune_ascend]
    fn prune_ascend(&mut self) -> usize {
        let bytes = self.prune_path();
        self.ascend(bytes);
        bytes
    }

    /// Internal method, Removes and returns the node at the zipper's focus.  This method may leave behind a dangling path
    #[inline]
    fn take_focus(&mut self, prune: bool) -> Option<TrieNodeODRc<V, A>> {
        let prune_limit = self.node_prune_limit(prune);
        let mut focus_node = self.focus_stack.top_mut().unwrap();
        let node_key = self.key.node_key();
        if node_key.len() == 0 {
            debug_assert!(self.at_root());
            let mut replacement_node = TrieNodeODRc::new_allocated_in(0, 0, self.alloc.clone());
            self.focus_stack.backtrack();
            let stack_root = self.focus_stack.root_mut().unwrap();
            core::mem::swap(stack_root, &mut replacement_node);
            if !replacement_node.as_tagged().node_is_empty() {
                Some(replacement_node)
            } else {
                None
            }
        } else {
            let result = focus_node.take_node_at_key(node_key, prune_limit);
            if prune {
                self.prune_path_internal(false);
            }
            result
        }
    }

    #[inline]
    fn take_root_prefix_path(&mut self) -> Vec<u8> {
        self.prepare_buffers();
        self.reset();
        let mut prefix_path = vec![];
        core::mem::swap(&mut self.key.prefix_buf, &mut prefix_path);

        if !self.key.origin_path.is_slice() {
            //This leaves the zipper with a potentially messed-up origin path, which is ok if we are ready to
            // drop this zipper.  If, however, we want to continue using it, we need to make a new prefix_path
            // that is initialized with the origin_path data, instead of setting it to a zero-length slice
            self.key.origin_path.set_slice(&[]);
        }
        prefix_path
    }

    /// Internal implementation of graft, and other methods that do the same thing
    #[inline]
    pub(crate) fn graft_internal(&mut self, src: Option<TrieNodeODRc<V, A>>) {
        match src {
            Some(src) => {
                debug_assert!(!src.as_tagged().node_is_empty());
                if self.key.node_key().len() > 0 {
                    //The focus_stack.top() is the parent node of the focus, so we'll replace its child
                    let sub_branch_added = self.in_zipper_mut_static_result(
                        |node, key| {
                            // A graft replaces everything below the focus
                            node.node_remove_all_branches(key, usize::MAX);
                            node.node_set_branch(key, src)
                        },
                        |_, _| true);
                    if sub_branch_added {
                        self.mend_root();
                        self.descend_to_internal();
                    }
                } else {
                    //The zipper is at the root, so we need to replace the root node
                    debug_assert!(self.at_root());
                    debug_assert_eq!(self.key.prefix_idx.len(), 0);
                    debug_assert_eq!(self.key.prefix_buf.len(), self.key.origin_path.len());
                    debug_assert_eq!(self.focus_stack.depth(), 1);
                    self.focus_stack.to_root();
                    let stack_root = self.focus_stack.root_mut().unwrap();
                    *stack_root = src;
                }
            },
            None => { self.remove_branches(false); }
        }
    }

    /// An internal function to attempt a mutable operation on a node, and replace the node if the node needed
    /// to be upgraded
    #[inline]
    pub(crate) fn in_zipper_mut_static_result<NodeF, RetryF, R>(&mut self, node_f: NodeF, retry_f: RetryF) -> R
        where
        NodeF: FnOnce(&mut TaggedNodeRefMut<'_, V, A>, &[u8]) -> Result<R, TrieNodeODRc<V, A>>,
        RetryF: FnOnce(&mut TaggedNodeRefMut<'_, V, A>, &[u8]) -> R,
    {
        let key = self.key.node_key();
        match node_f(&mut self.focus_stack.top_mut().unwrap(), key) {
            Ok(result) => result,
            Err(replacement_node) => {
                replace_top_node(&mut self.focus_stack, &self.key, replacement_node);
                retry_f(&mut self.focus_stack.top_mut().unwrap(), key)
            },
        }
    }

    /// An internal function to follow a path relative to the zipper's focus, and perform an operation on the
    /// node at the path
    #[inline]
    pub(crate) fn with_node_at_path<NodeF, RetryF, R>(&mut self, path: &[u8], node_f: NodeF, retry_f: RetryF) -> R
        where
        NodeF: FnOnce(&mut TaggedNodeRefMut<'_, V, A>, &[u8]) -> Result<R, TrieNodeODRc<V, A>>,
        RetryF: FnOnce(&mut TaggedNodeRefMut<'_, V, A>, &[u8]) -> R,
    {
        let key = self.key.node_key();
        let mut focus_node = self.focus_stack.top_mut().unwrap();
        if !key.is_empty() && let Some((key_bytes, child_node)) = focus_node.node_get_child_mut(key) {
            debug_assert_eq!(key_bytes, key.len());
            with_node_at_path_mut(child_node, path, node_f, retry_f)
        } else if key.is_empty() {
            // At the zipper root there is no focus key to combine with `path`.
            // Walk existing children first, as write_zipper_at_path does.
            drop(focus_node);
            with_node_at_path_mut(self.focus_stack.root_mut().unwrap(), path, node_f, retry_f)
        } else if key.len() + path.len() <= MAX_NODE_KEY_BYTES {
            let mut key_buf = [0u8; MAX_NODE_KEY_BYTES];
            key_buf[..key.len()].copy_from_slice(key);
            key_buf[key.len()..key.len()+path.len()].copy_from_slice(path);
            let full_key = &key_buf[..key.len()+path.len()];
            // No child sits at the focus, but one further along `full_key` may already hold part
            // of the path. The node ops expect a key that doesn't pass through a child, so step in.
            if let Some((consumed, child_node)) = focus_node.node_get_child_mut(full_key) && consumed < full_key.len() {
                return with_node_at_path_mut(child_node, &full_key[consumed..], node_f, retry_f)
            }
            drop(focus_node);
            self.in_zipper_mut_static_result(
                |focus_node, _| node_f(focus_node, full_key),
                |focus_node, _| retry_f(focus_node, full_key),
            )
        } else {
            // The focus is not represented by its own node yet. Take any subtree
            // below it, apply the operation there, then back-fill the focus path
            // using the same node insertion machinery as set_val.
            let mut child = focus_node.take_node_at_key(key, usize::MAX).filter(|node| !node.is_empty()).unwrap_or_else(|| {
                #[cfg(not(feature = "all_dense_nodes"))]
                { TrieNodeODRc::new_in(crate::line_list_node::LineListNode::new_in(self.alloc.clone()), self.alloc.clone()) }
                #[cfg(feature = "all_dense_nodes")]
                { TrieNodeODRc::new_in(crate::dense_byte_node::DenseByteNode::new_in(self.alloc.clone()), self.alloc.clone()) }
            });
            let result = with_node_at_path_mut(&mut child, path, node_f, retry_f);
            drop(focus_node);
            self.in_zipper_mut_static_result(
                |node, key| node.node_set_branch(key, child),
                |_, _| true,
            );
            self.mend_root();
            self.descend_to_internal();
            result
        }
    }

    /// Internal method to recursively prune empty nodes from the trie, starting at the focus, and working
    /// upward until a value or branch is encountered.
    ///
    /// If `should_ascend` is `false`, then this method does not move the zipper, but may cause [Self::path_exists]
    /// to return `false`.  If `should_ascend` is `true`, this method will move the zipper in an identical way
    /// to [`ZipperMoving::ascend_until`]
    pub(crate) fn prune_path_internal(&mut self, should_ascend: bool) -> usize {
        self.prune_path_internal_with_floor(should_ascend, 0)
    }

    /// [Self::prune_path_internal] that also stops at `floor`, a path length counted from the start of
    /// the origin path (as `prefix_buf` is).  Nothing at or above `floor` is removed, and the node that
    /// begins at `floor`, if any, stays in place.
    pub(crate) fn prune_path_internal_with_floor(&mut self, should_ascend: bool, floor: usize) -> usize {

        //We need to make sure we're at the end of a dangling path: the focus's node is empty, or the
        // focus links to an empty node
        if !self.focus_stack.top().unwrap().node_is_empty() && !self.focus_is_empty_child_link() {
            return 0
        }

        //Reimplementation of KeyFields.origin_path(), to allow us to split the borrow
        let path_buf = if self.key.prefix_buf.capacity() == 0 {
            self.key.origin_path.as_slice()
        } else {
            &self.key.prefix_buf[..]
        };
        let root_len = self.key.origin_path.len().max(floor);
        let mut temp_path = path_buf;
        let mut ascended = false;
        let mut just_popped = false;
        let mut node_key_end = temp_path.len();
        let mut stopped_at_zipper_root = false;

        //This loop mirrors the behavior of `ascend_until`, popping from the node stack but leaving the path buffer alone
        loop {
            debug_assert!(temp_path.len() >= root_len);
            if temp_path.len() == root_len {
                stopped_at_zipper_root = root_len > 0;
                break
            }
            let node_key_start = self.key.node_key_start();
            let node_key = &temp_path[node_key_start..];

            //This mirrors the logic of `ascend_within_node`, but using our alternative path buffer
            let branch_key = self.focus_stack.top().unwrap().prior_branch_key(node_key);
            let new_len = root_len.max(node_key_start + branch_key.len());
            ascended = true;
            temp_path = &temp_path[..new_len];

            // When we break, we want to drop everything after the current `node_key`, so
            // this will yield a 1-byte node key
            node_key_end = new_len + 1;

            //This mirrors the logic of `ascend_across_nodes`
            let node_key = &temp_path[node_key_start..];
            if node_key.len() == 0 {
                //Stop at the bottom of the stack, and at a node that begins at the floor
                if self.key.prefix_idx.len() == 0 || node_key_start == floor {
                    break;
                }
                self.focus_stack.try_backtrack_node();
                self.key.prefix_idx.pop();
                just_popped = true;
            }

            //This mirrors the logic of `child_count` and `is_val`
            let mut node_key_start = self.key.node_key_start();
            let node_key = &temp_path[node_key_start..];
            let focus_node = self.focus_stack.top().unwrap();
            if node_count_branches_recursive(focus_node, node_key) > 1 {
                if just_popped {
                    let mut node_path = &path_buf[node_key_start..];
                    Self::descend_step_internal(&mut self.focus_stack, &mut self.key.prefix_idx, &mut node_path, &mut node_key_start);
                }
                break
            }
            just_popped = false;

            //If we encounter a value, then we should also stop ascending
            if focus_node.node_contains_val(node_key) {
                //In this case, we want to remove the current subtrie, as opposed to the subtrie
                // one level deeper that we remove in the other cases, when we stop due to a branch
                node_key_end = temp_path.len();
                break;
            }
        };

        //At this point, the zipper's node stack reflects the position it would be after `ascend_until`
        if ascended {
            let mut focus_node = self.focus_stack.top_mut().unwrap();
            let node_key_start = self.key.node_key_start();
            if stopped_at_zipper_root {
                node_key_end = temp_path.len();
            }
            let next_node_key = &path_buf[node_key_start..node_key_end];

            //The path to the node or subnode we need to remove might not be within the focus node,
            // so get the actual node that we want to remove the contents from
            let (mut container_node, next_node_key, consumed) = match focus_node.node_get_child_mut(next_node_key) {
                Some((consumed_bytes, new_focus)) => {
                    if consumed_bytes < next_node_key.len() {
                        (new_focus.make_mut(), &next_node_key[consumed_bytes..], consumed_bytes)
                    } else {
                        (focus_node, next_node_key, 0)
                    }
                },
                None => (focus_node, next_node_key, 0)
            };

            let prune_limit = if stopped_at_zipper_root { root_len.saturating_sub(node_key_start + consumed) } else { 0 };
            container_node.node_remove_all_branches(next_node_key, prune_limit);
        }
        debug_assert!(temp_path.len() >= root_len);
        let pruned_bytes = path_buf.len() - temp_path.len();

        if should_ascend {
            self.key.prefix_buf.truncate(temp_path.len());
        } else if ascended {
            //The zipper didn't move, so restore the node stack to the focus
            self.descend_to_internal();
        }

        pruned_bytes
    }

    /// Internal method that regularizes the `focus_stack` if nodes were created above the root
    #[inline]
    pub(crate) fn mend_root(&mut self) {
        if self.key.prefix_idx.len() == 0 && self.key.origin_path.len() > 1 {
            debug_assert_eq!(self.focus_stack.depth(), 1);

            let root_prefix_path = &self.key.root_prefix_path();
            let node_key_start = self.key.node_key_start();
            if node_key_start < root_prefix_path.len() {
                let root_slice = &root_prefix_path[node_key_start..];
                let root_ref = self.focus_stack.take_root().unwrap();
                let (key, node) = node_along_path_mut(root_ref, root_slice, true);
                if key.len() < root_slice.len() {
                    self.key.root_key_start += root_slice.len() - key.len();
                }
                self.focus_stack.replace_root(node);
            }
        }
    }

    /// Internal method to perform the part of `descend_to` that moves the focus node
    pub(crate) fn descend_to_internal(&mut self) {

        let mut key_start = self.key.node_key_start();
        //NOTE: this is a copy of the self.key.node_key() function, but we can't borrow the whole key structure in this code
        let mut key = if self.key.prefix_buf.len() > 0 {
            &self.key.prefix_buf
        } else {
            unsafe{ self.key.origin_path.as_slice_unchecked() }
        };
        key = &key[key_start..];
        //Explanation: This 2 is based on the fact that a WriteZipper's focus_stack holds the parent node
        // to the focus, so we must have a `node_key` unless the zipper is at the root, and the minimum
        // `node_key` length is 1 byte
        if key.len() < 2 {
            return;
        }

        //Step until we get to the end of the key or find a leaf node
        while Self::descend_step_internal(&mut self.focus_stack, &mut self.key.prefix_idx, &mut key, &mut key_start) { }
    }

    /// Follows the path buffer, pushing a single node onto the stack
    #[inline]
    pub(crate) fn descend_step_internal(focus_stack: &mut MutNodeStack<'a, V, A>, prefix_idx: &mut Vec<usize>, key: &mut &[u8], key_start: &mut usize) -> bool {
        focus_stack.advance(|node| {
            if let Some((consumed_byte_cnt, next_node)) = node.node_get_child_mut(key) {
                if consumed_byte_cnt < key.len() {
                    *key_start += consumed_byte_cnt;
                    prefix_idx.push(*key_start);
                    *key = &key[consumed_byte_cnt..];
                    Some(next_node.make_mut())
                } else {
                    None
                }
            } else {
                None
            }
        })
    }
    /// Internal method which doesn't actually move the zipper, but ensures `self.node_key().len() > 0`
    /// WARNING, must never be called if `self.node_key().len() != 0`
    #[inline]
    fn ascend_across_nodes(&mut self) {
        debug_assert!(self.key.node_key().len() == 0);
        self.focus_stack.try_backtrack_node();
        self.key.prefix_idx.pop();
    }
    /// Internal method used to impement `ascend_until` when ascending within a node
    #[inline]
    fn ascend_within_node(&mut self) -> usize {
        let branch_key = self.focus_stack.top().unwrap().prior_branch_key(self.key.node_key());
        let new_len = self.key.origin_path.len().max(self.key.node_key_start() + branch_key.len());
        let old_len = self.key.prefix_buf.len();
        self.key.prefix_buf.truncate(new_len);
        old_len - new_len
    }
}

/// An internal function to replace the node at a the top of the focus stack
#[inline]
pub(crate) fn replace_top_node<'cursor, V: Clone + Send + Sync, A: Allocator + 'cursor>(focus_stack: &mut MutNodeStack<'cursor, V, A>,
    key: &KeyFields, replacement_node: TrieNodeODRc<V, A>)
{
    if focus_stack.depth() > 1 {
        focus_stack.backtrack();
        let mut parent_node = unsafe{ focus_stack.top_mut().unwrap_unchecked() };
        let parent_key = key.parent_key();
        parent_node.node_replace_child(parent_key, replacement_node);
        focus_stack.advance(|node| node.node_get_child_mut(parent_key).map(|(_, child_node)| child_node.make_mut()));
    } else {
        let stack_root = focus_stack.root_mut().unwrap();
        *stack_root = replacement_node;
    }
}

/// An internal function to replace the node at a the top of the focus stack
#[inline]
pub(crate) fn swap_top_node<'cursor, V: Clone + Send + Sync, A: Allocator + 'cursor, F>(focus_stack: &mut MutNodeStack<'cursor, V, A>,
    key: &KeyFields, func: F)
    where F: FnOnce(TrieNodeODRc<V, A>) -> TrieNodeODRc<V, A>
{
    if focus_stack.depth() > 1 {
        focus_stack.backtrack();
        let mut parent_node = unsafe{ focus_stack.top_mut().unwrap_unchecked() };
        let parent_key = key.parent_key();
        let existing_node = parent_node.take_node_at_key(parent_key, usize::MAX).unwrap();
        let replacement_node = func(existing_node);
        parent_node.node_set_branch(parent_key, replacement_node).unwrap();
        focus_stack.advance(|node| node.node_get_child_mut(parent_key).map(|(_, child_node)| child_node.make_mut()));
    } else {
        let stack_root = focus_stack.root_mut().unwrap();
        let mut temp_node = TrieNodeODRc::new_empty();
        core::mem::swap(&mut temp_node, stack_root);
        let replacement_node = func(temp_node);
        *stack_root = replacement_node;
    }
}

/// Internal function to create a parent path leading up to the supplied `child_node`
#[inline]
fn make_parents_in<V: Clone + Send + Sync, A: Allocator>(path: &[u8], child_node: TrieNodeODRc<V, A>, alloc: A) -> TrieNodeODRc<V, A> {
    debug_assert!(!path.is_empty(), "make_parents_in needs at least one path byte; an empty path would drop child_node");

    #[cfg(not(feature = "all_dense_nodes"))]
    {
        #[cfg(not(feature = "bridge_nodes"))]
        {
            let mut new_node = crate::line_list_node::LineListNode::new_in(alloc.clone());
            new_node.node_set_branch(path, child_node).unwrap_or_else(|_| panic!());
            TrieNodeODRc::new_in(new_node, alloc)
        }
        #[cfg(feature = "bridge_nodes")]
        {
            let new_node = crate::bridge_node::BridgeNode::new_in(path, true, child_node.into());
            TrieNodeODRc::new_in(new_node)
        }
    }

    #[cfg(feature = "all_dense_nodes")]
    {
        let mut end = child_node;
        for i in (0..path.len()).rev() {
            let mut new_node = crate::dense_byte_node::DenseByteNode::new_in(alloc.clone());
            new_node.set_child(path[i], end);
            end = TrieNodeODRc::new_in(new_node, alloc.clone());
        }
        end
    }
}

impl KeyFields<'static> {
    /// Same as [Self::new_cloned_path], but copies `path` into `prefix_buf`, which must be empty
    #[inline]
    fn new_cloned_path_in_buffer(path: &[u8], root_key_start: usize, mut prefix_buf: Vec<u8>, prefix_idx: Vec<usize>) -> Self {
        debug_assert!(prefix_buf.is_empty() && prefix_idx.is_empty());
        prefix_buf.extend_from_slice(path);
        Self {
            origin_path: SliceOrLen::new_owned(path.len()),
            root_key_start,
            prefix_buf,
            prefix_idx,
        }
    }
    #[inline]
    fn new_cloned_path(path: &[u8], root_key_start: usize) -> Self {
        let prefix_buf = path.to_vec();
        Self {
            origin_path: SliceOrLen::new_owned(path.len()),
            root_key_start,
            prefix_buf,
            prefix_idx: vec![],
        }
    }
}

impl<'k> KeyFields<'k> {
    #[inline]
    fn new(path: &'k [u8], root_key_start: usize) -> Self {
        Self {
            origin_path: path.into(),
            root_key_start,
            prefix_buf: vec![],
            prefix_idx: vec![],
        }
    }
    /// Local implementation of `origin_path`
    pub(crate) fn origin_path(&self) -> &[u8] {
        if self.prefix_buf.capacity() == 0 {
            unsafe{ self.origin_path.as_slice_unchecked() }
        } else {
            &self.prefix_buf
        }
    }
    pub(crate) fn root_prefix_path(&self) -> &[u8] {
        if self.prefix_buf.capacity() > 0 {
            &self.prefix_buf[..self.origin_path.len()]
        } else {
            unsafe{ &self.origin_path.as_slice_unchecked() }
        }
    }
    /// Internal method to ensure buffers to facilitate movement of zipper are allocated and initialized
    #[inline]
    pub(crate) fn prepare_buffers(&mut self) {
        if self.prefix_buf.capacity() == 0 {
            self.reserve_buffers(EXPECTED_PATH_LEN, EXPECTED_DEPTH)
        }
    }
    #[cold]
    fn reserve_buffers(&mut self, path_len: usize, stack_depth: usize) {
        let path_len = path_len.max(self.origin_path.len());
        if self.prefix_buf.capacity() < path_len {
            let was_unallocated = self.prefix_buf.capacity() == 0;
            self.prefix_buf.reserve(path_len.saturating_sub(self.prefix_buf.len()));
            if was_unallocated {
                self.prefix_buf.extend(unsafe{ self.origin_path.as_slice_unchecked() });
                //The path now lives in `prefix_buf`; release the borrowed slice.
                self.origin_path.make_len();
            }
        }
        if self.prefix_idx.capacity() < stack_depth {
            self.prefix_idx.reserve(stack_depth.saturating_sub(self.prefix_idx.len()));
        }
    }
    /// Internal method returning the index to the key char beyond the path to the `self.focus_node`
    #[inline]
    pub(crate) fn node_key_start(&self) -> usize {
        self.prefix_idx.last().map(|i| *i).unwrap_or(self.root_key_start)
    }
    /// Internal method returning the key within the focus node
    #[inline]
    pub(crate) fn node_key(&self) -> &[u8] {
        let key_start = self.node_key_start();
        if self.prefix_buf.len() > 0 {
            &self.prefix_buf[key_start..]
        } else {
            unsafe{ &self.origin_path.as_slice_unchecked()[key_start..] }
        }
    }
    /// Internal method similar to `self.node_key().len()`, but returns the number of chars that can be
    /// legally ascended within the node, taking into account the root_key
    #[inline]
    fn excess_key_len(&self) -> usize {
        self.prefix_buf.len() - self.prefix_idx.last().map(|i| *i).unwrap_or(self.origin_path.len())
    }
    /// Internal method returning the key that leads to `self.focus_node` within the parent
    ///
    /// See corresponding function [read_zipper_core::ReadZipperCore::parent_key] for more context
    #[inline]
    pub(crate) fn parent_key(&self) -> &[u8] {
        if self.prefix_buf.len() > 0 {
            let key_start = if self.prefix_idx.len() > 1 {
                unsafe{ *self.prefix_idx.get_unchecked(self.prefix_idx.len()-2) }
            } else {
                self.root_key_start
            };
            &self.prefix_buf[key_start..self.node_key_start()]
        } else {
            &[]
        }
    }
}

// ***---***---***---***---***---***---***---***---***---***---***---***---***---***---***---***---***---***---
// MutNodeStack: A replacement for MutCursor, follows the same pattern but stores TaggedNodeRefMut internally
// ***---***---***---***---***---***---***---***---***---***---***---***---***---***---***---***---***---***---

use mut_node_stack::{MutNodeStack, NodeStackVec};
mod mut_node_stack {
    use smallvec::{SmallVec, smallvec};
    use core::ptr::NonNull;
    use core::marker::PhantomData;
    use crate::alloc::Allocator;
    use super::{TaggedNodeRef, TaggedNodeRefMut, TaggedNodePtr, TrieNodeODRc};

    /// The storage behind a [MutNodeStack], which can be moved between stacks for reuse
    pub type NodeStackVec<V, A> = SmallVec<[TaggedNodePtr<V, A>; 1]>;

    /// See [mutcursor::MutCursorRootedVec] for discussion about behavior
    pub struct MutNodeStack<'a, V: Clone + Send + Sync, A: Allocator> {
        root: Option<NonNull<TrieNodeODRc<V, A>>>,
        //GOAT, TODO get ridda small_vec.  I don't think it does anything for us anymore because we recreate the root TaggedNodeRefMut as needed
        stack: SmallVec<[TaggedNodePtr<V, A>; 1]>,
        phantom: PhantomData<TaggedNodeRefMut<'a, V, A>>
    }

    impl<'a, V: Clone + Send + Sync, A: Allocator + 'a> MutNodeStack<'a, V, A> {
        #[inline]
        pub fn new(root: &'a mut TrieNodeODRc<V, A>) -> Self {
            Self { root: Some(NonNull::from(root)), stack: smallvec![], phantom: PhantomData }
        }
        /// Same as [Self::new], but uses `stack`, which must be empty, as the storage
        #[inline]
        pub(crate) fn new_with_stack(root: &'a mut TrieNodeODRc<V, A>, stack: NodeStackVec<V, A>) -> Self {
            debug_assert!(stack.is_empty());
            Self { root: Some(NonNull::from(root)), stack, phantom: PhantomData }
        }
        /// Returns the heap allocation backing the stack, if it has spilled out of its inline slot
        #[cfg(test)]
        pub fn heap_ptr(&self) -> Option<*const TaggedNodePtr<V, A>> {
            self.stack.spilled().then(|| self.stack.as_ptr())
        }
        /// Moves to the root, and takes the (empty) storage out of the stack
        #[inline]
        pub fn take_stack(&mut self) -> NodeStackVec<V, A> {
            self.stack.clear();
            core::mem::take(&mut self.stack)
        }
        #[inline]
        pub fn top(&self) -> Option<TaggedNodeRef<'_, V, A>> {
            match self.stack.last() {
                Some(top) => Some(unsafe{ top.as_tagged() }),
                None => unsafe{ self.root.and_then(|ptr| {
                    let ptr = ptr.as_ref();
                    match ptr.is_empty() {
                        true => None,
                        false => Some(ptr.as_tagged())
                    }
                }) }
            }
        }
        ///GOAT, This is going to make miri mad.  This is used in the creation of a ReadZipper, forked
        /// from this WriteZipper.  Ideally we'd ascend the zipper up a level, do the forking, and re-descend,
        /// however we don't have a mutable borrow of the source zipper in `fork_read_zipper`, which leads here.
        ///While this method can cause UB and must be fixed, fixing it is a pain and I'm going to hold off until
        /// the change to the TrieNode contract moves root values inside nodes
        ///
        ///GOAT update... Why can't we just use the same logic as `get_focus`??
        pub fn before_top_unchecked(&self) -> TaggedNodeRef<'a, V, A> {
            if self.stack.len() >= 2 {
                let before_last = self.stack.len() - 2;
                unsafe{ self.stack[before_last].as_tagged() }
            } else {
                unsafe{ self.root.unwrap().as_mut().make_mut().cast() }
            }
        }
        #[inline]
        pub fn into_top(mut self) -> Option<TaggedNodeRefMut<'a, V, A>> {
            match self.stack.pop() {
                Some(node_ptr) => unsafe{ Some(node_ptr.into_tagged_mut()) },
                None => unsafe{ self.root.map(|mut ptr| ptr.as_mut().make_mut()) }
            }
        }
        #[inline]
        pub fn top_mut(&mut self) -> Option<TaggedNodeRefMut<'_, V, A>> {
            match self.stack.last() {
                Some(node_ptr) => unsafe{ Some(node_ptr.into_tagged_mut()) },
                None => unsafe{ self.root.map(|mut ptr| ptr.as_mut().make_mut()) }
            }
        }
        #[inline]
        pub fn root_mut(&mut self) -> Option<&mut TrieNodeODRc<V, A>> {
            if self.stack.is_empty() {
                self.root.map(|mut root| unsafe{ root.as_mut() })
            } else {
                None
            }
        }
        #[inline]
        pub unsafe fn root_unchecked(&self) -> &TrieNodeODRc<V, A> {
            debug_assert_eq!(self.stack.len(), 0);
            self.root.map(|root| unsafe{ root.as_ref() }).unwrap()
        }
        #[inline]
        pub fn take_root(&mut self) -> Option<&'a mut TrieNodeODRc<V, A>> {
            self.to_root();
            self.root.take().map(|mut root| unsafe{ root.as_mut() })
        }
        #[inline]
        pub fn replace_root(&mut self, root: &'a mut TrieNodeODRc<V, A>) {
            debug_assert_eq!(self.stack.len(), 0); //panic!("Illegal operation, unable to replace borrowed root");
            self.root = Some(NonNull::from(root));
        }
        #[inline]
        pub fn to_root(&mut self) {
            self.stack.clear();
        }
        #[inline]
        pub fn depth(&self) -> usize {
            self.stack.len() + 1
        }
        #[inline]
        pub fn advance<'r, F>(&mut self, step_f: F) -> bool
            where
            'a: 'r,
            F: FnOnce(&'r mut TaggedNodeRefMut<'a, V, A>) -> Option<TaggedNodeRefMut<'a, V, A>>,
        {
            let mut old_top_ref = self.top_mut().unwrap();

            //SAFETY: The `MutNodeStack` type ensures that the mutably borrowed stack frames aren't
            // accessible.  See the `mutcursor` crate for a more thorough discussion on this pattern
            // and why it's safe.
            let borrowed_top = unsafe{ core::mem::transmute(&mut old_top_ref) };

            match step_f(borrowed_top) {
                Some(new_ref) => {
                    self.stack.push(new_ref.into());
                    true
                },
                None => false
            }
        }
        #[inline]
        pub fn backtrack(&mut self) {
            self.stack.pop();
        }
        #[inline]
        pub fn try_backtrack_node(&mut self) {
            if self.stack.len() > 0 {
                self.backtrack()
            }
        }
    }
}


#[cfg(test)]
mod tests {
    use crate::ring::AlgebraicStatus;
    use crate::ring::{AlgebraicResult, DistributiveLattice, Lattice};
    use crate::trie_map::*;
    use crate::utils::ByteMask;
    use crate::zipper::*;
    use crate::trie_node::*;
    use crate::alloc::GlobalAlloc;

    /// Paths that branch 4 ways at each of 6 levels, so traversals cross several nodes
    #[cfg(not(miri))]
    fn branchy_map() -> PathMap<usize> {
        let mut map = PathMap::new();
        let mut path = [0u8; 6];
        for i in 0..4usize.pow(6) {
            for (level, byte) in path.iter_mut().enumerate() {
                *byte = b'a' + ((i >> (2 * level)) & 3) as u8;
            }
            map.set_val_at(&path, i);
        }
        map
    }

    // Keep the buffer tests' probe paths and branching peers without 4096 insertions.
    #[cfg(miri)]
    fn branchy_map() -> PathMap<usize> {
        [b"dcbadc".as_slice(), b"abcdab", b"abcdaa", b"abcaab", b"abadab", b"aacdab", b"bacdab",
            b"da", b"db", b"dd", b"dca", b"dcc", b"dcd"]
            .into_iter().map(|path| (path, branchy_val(path))).collect()
    }

    fn buffer_ptrs<V: Clone + Send + Sync + Unpin, A: crate::alloc::Allocator>(z: &WriteZipperCore<'_, '_, V, A>) -> (*const u8, *const usize, Option<*const TaggedNodePtr<V, A>>) {
        (z.key.prefix_buf.as_ptr(), z.key.prefix_idx.as_ptr(), z.focus_stack.heap_ptr())
    }

    #[test]
    fn write_zipper_with_buffer_reuses_allocations() {
        let mut map = branchy_map();
        let mut wz = map.write_zipper();
        wz.reserve_buffers(4096, 512);
        wz.descend_to(b"dcbadc");
        assert_eq!(wz.val(), Some(&branchy_val(b"dcbadc")));
        let ptrs = buffer_ptrs(&wz.z);
        assert!(ptrs.2.is_some(), "node stack should have spilled to the heap");
        let buffer = wz.into_zipper_buffer();

        let mut wz = map.write_zipper_with_buffer(buffer);
        assert_eq!(wz.path(), b"");
        assert_eq!(wz.origin_path(), b"");
        wz.descend_to(b"abcdab");
        assert_eq!(buffer_ptrs(&wz.z), ptrs);
        assert_eq!(wz.set_val(7), Some(branchy_val(b"abcdab")));
        assert_eq!(buffer_ptrs(&wz.z), ptrs);

        // Move the buffer to a zipper on another map
        let buffer = wz.into_zipper_buffer();
        assert_eq!(map.val_at(b"abcdab"), Some(&7));
        let mut other = PathMap::<usize>::new();
        let mut wz = other.write_zipper_with_buffer(buffer);
        wz.descend_to(b"xyz");
        wz.set_val(1);
        assert_eq!(wz.z.key.prefix_buf.as_ptr(), ptrs.0);
        drop(wz);
        assert_eq!(other.val_at(b"xyz"), Some(&1));
        assert_eq!(other.val_count(), 1);
    }

    /// The value [branchy_map] stores at `path`
    fn branchy_val(path: &[u8]) -> usize {
        path.iter().enumerate().map(|(level, byte)| ((byte - b'a') as usize) << (2 * level)).sum()
    }

    #[test]
    fn write_zipper_with_unallocated_buffer() {
        let mut map = PathMap::<usize>::new();
        let buffer = map.write_zipper().into_zipper_buffer();
        let mut wz = map.write_zipper_with_buffer(buffer);
        wz.descend_to(b"alphabet");
        wz.set_val(1);
        drop(wz);
        assert_eq!(map.val_at(b"alphabet"), Some(&1));

        let buffer = WriteZipperOwned::<usize>::new().into_zipper_buffer();
        let mut wz = map.write_zipper_with_buffer(buffer);
        wz.descend_to(b"alpine");
        wz.set_val(2);
        drop(wz);
        assert_eq!(map.val_at(b"alpine"), Some(&2));
    }

    #[test]
    fn write_zipper_buffer_drop_and_send() {
        fn assert_send_sync<T: Send + Sync>(_: &T) {}
        let mut map = branchy_map();
        let mut wz = map.write_zipper();
        wz.reserve_buffers(256, 32);
        wz.descend_to(b"abcdab");
        let buffer = wz.into_zipper_buffer();
        assert_send_sync(&buffer);
        drop(buffer);
    }

    #[test]
    fn zipper_head_write_zipper_with_buffer() {
        let mut map = branchy_map();
        let zh = map.zipper_head();

        let mut wz = zh.write_zipper_at_exclusive_path(b"ab").unwrap();
        wz.reserve_buffers(4096, 512);
        wz.descend_to(b"cdab");
        let (prefix_ptr, idx_ptr, _) = buffer_ptrs(&wz.z);
        let buffer = wz.into_zipper_buffer();

        let mut wz = zh.write_zipper_at_exclusive_path_with_buffer(b"ba", buffer).unwrap();
        assert_eq!(wz.path(), b"");
        assert_eq!(wz.origin_path(), b"ba");
        #[cfg(not(miri))]
        assert_eq!(wz.val_count(), 4usize.pow(4));
        #[cfg(miri)]
        assert_eq!(wz.val_count(), 1);
        wz.descend_to(b"cdab");
        assert_eq!(wz.z.key.prefix_buf.as_ptr(), prefix_ptr);
        assert_eq!(wz.z.key.prefix_idx.as_ptr(), idx_ptr);
        wz.set_val(100);

        // A conflicting zipper is refused while `wz` is alive
        let spare = PathMap::<usize>::new().write_zipper().into_zipper_buffer();
        assert!(zh.write_zipper_at_exclusive_path_with_buffer(b"bacd", spare).is_err());

        let buffer = wz.into_zipper_buffer();
        let mut wz = unsafe{ zh.write_zipper_at_exclusive_path_with_buffer_unchecked(b"zz", buffer) };
        assert_eq!(wz.origin_path(), b"zz");
        wz.descend_to(b"top");
        wz.set_val(200);
        assert_eq!(wz.z.key.prefix_buf.as_ptr(), prefix_ptr);
        zh.cleanup_write_zipper(wz);
        drop(zh);

        assert_eq!(map.val_at(b"bacdab"), Some(&100));
        assert_eq!(map.val_at(b"zztop"), Some(&200));
        assert_eq!(map.val_at(b"abcdab"), Some(&branchy_val(b"abcdab")));
    }

    /// `PathMap::iter` exposes values but not dangling paths.  Check every value and, when a
    /// test cares about dangling structure, its explicitly supplied path probes as well.
    fn assert_map_unchanged<V>(before: &PathMap<V>, after: &PathMap<V>, path_probes: &[&[u8]])
    where
        V: Clone + Send + Sync + Unpin + PartialEq + core::fmt::Debug,
    {
        assert_eq!(after.val_count(), before.val_count(), "value count changed");
        assert_eq!(
            after.iter().map(|(key, value)| (key, value.clone())).collect::<Vec<_>>(),
            before.iter().map(|(key, value)| (key, value.clone())).collect::<Vec<_>>(),
            "map values changed",
        );
        for path in path_probes {
            assert_eq!(after.path_exists_at(path), before.path_exists_at(path),
                "path {path:?} changed existence");
        }
    }

    /// Removing a value that shares its key with the onward child must not
    /// leave a path-preserving sentinel behind: the node would then hold two
    /// onward children under one key, and the accessors disagree about which
    /// one the byte leads to.  `node_get_child` picks the real subtrie (so
    /// `val_at`, `descend_to` and `val_count` stay right) while
    /// `next_items` picks the empty sentinel, so every stepping traversal
    /// walks into nothing and reports the map as empty.
    ///
    /// Grafting is what puts the child in slot 0 and the value in slot 1;
    /// built by insertion the two are the other way around, which took the
    /// branch that already had this check.
    #[test]
    fn write_zipper_remove_val_beside_child_test() {
        let leaf: PathMap<u64> = PathMap::from_iter([("x", 1u64)]);
        let mut map = PathMap::<u64>::new();
        {
            let mut wz = map.write_zipper_at_path(b"a");
            wz.graft(&leaf.read_zipper());  //the child at "a" goes to slot 0
        }
        map.set_val_at(b"a", 9);            //the value at "a" goes to slot 1
        assert_eq!(map.val_count(), 2);

        {
            //`graft` removes the focus value this way when the source has none
            let mut wz = map.write_zipper_at_path(b"a");
            assert_eq!(wz.remove_val(false), Some(9));
        }

        //What the map holds, according to everything except iteration
        assert_eq!(map.val_count(), 1);
        assert_eq!(map.val_at(b"a"), None);
        assert_eq!(map.val_at(b"ax"), Some(&1));

        let mut visited = vec![];
        let mut z = map.read_zipper();
        while z.to_next_val() {
            visited.push((z.path().to_vec(), *z.val().unwrap()));
            assert!(visited.len() <= 1, "iteration must terminate");
        }
        assert_eq!(visited, vec![(b"ax".to_vec(), 1)],
            "iteration must visit every value in the map");
    }

    /// The way the above shows up in practice: grafting into a path *inside*
    /// an already-grafted subtrie.  `graft` removes the focus value when the
    /// source has no root value, which is where the sentinel came from.
    #[test]
    fn write_zipper_graft_into_grafted_subtrie_test() {
        //A leaf whose root carries a value, so grafting it makes a node with a
        // value and an onward child under the same key
        let leaf: PathMap<u64> = PathMap::from_iter([("", 9u64), ("x", 1)]);
        let mut src = PathMap::<u64>::new();
        {
            let mut wz = src.write_zipper_at_path(b"a");
            wz.graft(&leaf.read_zipper());
        }
        // src == {"a": 9, "ax": 1}

        let mut map = PathMap::<u64>::new();
        {
            let mut wz = map.write_zipper_at_path(b"a");
            wz.graft(&src.read_zipper());
        }
        {
            //the second graft lands inside the subtrie the first one installed
            let mut wz = map.write_zipper_at_path(b"aa");
            wz.graft(&src.read_zipper());
        }

        assert_eq!(map.val_count(), 2);
        assert_eq!(map.val_at(b"aaa"), Some(&9));
        assert_eq!(map.val_at(b"aaax"), Some(&1));

        let mut visited = vec![];
        let mut z = map.read_zipper();
        while z.to_next_val() {
            visited.push((z.path().to_vec(), *z.val().unwrap()));
            assert!(visited.len() <= 2, "iteration must terminate");
        }
        assert_eq!(visited, vec![
            (b"aaa".to_vec(), 9),
            (b"aaax".to_vec(), 1),
        ], "iteration must visit every value in the map");
    }

    #[test]
    fn write_zipper_set_val_test1() {
        let mut map = PathMap::<usize>::new();
        let mut zipper = map.write_zipper_at_path(b"in");
        for i in 0usize..32 {
            zipper.descend_to_byte(0);
            zipper.descend_to(i.to_be_bytes());
            zipper.set_val(i);
            zipper.reset();
        }
        drop(zipper);

        // for (k, v) in map.iter() {
        //     println!("{:?} {v}", k);
        // }

        let mut zipper = map.read_zipper_at_path(b"in\0");
        for i in 0usize..32 {
            zipper.descend_to(i.to_be_bytes());
            assert_eq!(zipper.path_exists(), true);
            assert_eq!(*zipper.get_val().unwrap(), i);
            zipper.reset();
        }
        drop(zipper);
    }

    /// Hits an edge case, where we want to ensure that the zipper's root gets mended
    /// (with `mend_root`) when a node is upgraded to a different node type
    #[test]
    fn write_zipper_set_val_test2() {
        let mut map = PathMap::<()>::new();

        //We want to ensure we get a PairNode at the map root
        map.set_val_at(b"OnePath", ());
        map.set_val_at(b"2Path", ());
        #[cfg(not(feature = "all_dense_nodes"))]
        assert!(map.root().unwrap().as_tagged().as_list().is_some());

        let mut wz = map.write_zipper_at_path(b"3Path");
        assert_eq!(wz.is_val(), false);

        //Now force the node to upgrade with set_val
        assert_eq!(wz.set_val(()), None);
        assert_eq!(wz.is_val(), true);
        assert_eq!(wz.get_val_mut(), Some(&mut ()));
    }

    /// Hits an edge case around fixing a WriteZipper's root (with `mend_root`)
    #[test]
    fn write_zipper_set_val_test3() {
        let mut map = PathMap::<()>::new();

        //We want to ensure we get a PairNode at the map root
        map.set_val_at(b"aaa111", ());
        map.set_val_at(b"bbb", ());
        map.set_val_at(b"aaa222", ());

        let mut wz = map.write_zipper_at_path(b"aaa");
        assert_eq!(wz.is_val(), false);

        //Now force the node to upgrade with set_val
        assert_eq!(wz.set_val(()), None);
        assert_eq!(wz.is_val(), true);
        assert_eq!(wz.get_val_mut(), Some(&mut ()));
    }

    #[test]
    fn write_zipper_root_value_test() {
        let mut map = PathMap::<usize>::new();
        let mut zipper = map.write_zipper();

        assert_eq!(zipper.is_val(), false);
        assert_eq!(zipper.val(), None);
        assert_eq!(zipper.get_val_mut(), None);

        assert_eq!(zipper.set_val(42), None);
        assert_eq!(zipper.is_val(), true);
        assert_eq!(zipper.val(), Some(&42));
        assert_eq!(zipper.get_val_mut().unwrap(), &42);

        *zipper.get_val_mut().unwrap() = 1337;
        assert_eq!(zipper.val(), Some(&1337));

        assert_eq!(zipper.remove_val(true), Some(1337));
        assert_eq!(zipper.is_val(), false);
        assert_eq!(zipper.val(), None);
        assert_eq!(zipper.get_val_mut(), None);
    }

    #[test]
    fn write_zipper_get_val_or_set_test() {
        let mut map = PathMap::<u64>::new();
        map.write_zipper_at_path(b"Drenths").get_val_or_set_mut(42);
        assert_eq!(map.val_at(b"Drenths"), Some(&42));

        *map.write_zipper_at_path(b"Drenths").get_val_or_set_mut(42) = 24;
        assert_eq!(map.val_at(b"Drenths"), Some(&24));

        let mut zipper = map.write_zipper_at_path(b"Drenths");
        *zipper.get_val_or_set_mut(42) = 0;
        assert_eq!(zipper.val(), Some(&0));
        drop(zipper);

        map.write_zipper().get_val_or_set_mut(42);
        assert_eq!(map.val_at([]), Some(&42));

        *map.write_zipper().get_val_or_set_mut(42) = 24;
        assert_eq!(map.val_at([]), Some(&24));

        let mut zipper = map.write_zipper();
        *zipper.get_val_or_set_mut(42) = 0;
        assert_eq!(zipper.val(), Some(&0))
    }

    #[test]
    fn write_zipper_iter_copy_test() {
        const N: usize = 32;

        let mut map = PathMap::<usize>::new();
        let mut zipper = map.write_zipper_at_path(b"in\0");
        for i in 0..N {
            zipper.descend_to(i.to_be_bytes());
            zipper.set_val(i);
            zipper.reset();
        }
        drop(zipper);

        let zipper_head = map.zipper_head();
        {
            let mut sanity_counter = 0;
            let mut writer_z = unsafe{ zipper_head.write_zipper_at_exclusive_path_unchecked(b"out\0") };
            let mut reader_z = unsafe{ zipper_head.read_zipper_at_path_unchecked(b"in\0") };
            let witness = reader_z.witness();
            while let Some(val) = reader_z.to_next_get_val_with_witness(&witness) {
                writer_z.descend_to(reader_z.path());
                writer_z.set_val(*val * 65536);
                writer_z.reset();
                sanity_counter += 1;
            }
            assert_eq!(sanity_counter, N);
        }
        drop(zipper_head);

        assert_eq!(map.val_count(), N*2);
        let mut in_path = b"in\0".to_vec();
        let mut out_path = b"out\0".to_vec();
        for i in 0..N {
            in_path.truncate(3);
            in_path.extend(i.to_be_bytes());
            assert_eq!(map.val_at(&in_path), Some(&i));
            out_path.truncate(4);
            out_path.extend(i.to_be_bytes());
            assert_eq!(map.val_at(&out_path), Some(&(i * 65536)));
        }
    }

    #[test]
    fn write_zipper_graft_test1() {
        let a_keys = ["arrow", "bow", "cannon", "roman", "romane", "romanus", "romulus", "rubens", "ruber", "rubicon", "rubicundus", "rom'i"];
        let mut a: PathMap<i32> = a_keys.iter().enumerate().map(|(i, k)| (k, i as i32)).collect();

        let b_keys = ["ad", "d", "ll", "of", "om", "ot", "ugh", "und"];
        let b: PathMap<i32> = b_keys.iter().enumerate().map(|(i, k)| (k, (i + 1000) as i32)).collect();

        let mut wz = a.write_zipper_at_path(b"ro");
        let rz = b.read_zipper();
        wz.graft(&rz);
        drop(wz);

        //Test that the original keys were left alone, above the graft point
        assert_eq!(a.val_at(b"arrow").unwrap(), &0);
        assert_eq!(a.val_at(b"bow").unwrap(), &1);
        assert_eq!(a.val_at(b"cannon").unwrap(), &2);

        //Test that the pruned keys are gone
        assert_eq!(a.val_at(b"roman"), None);
        assert_eq!(a.val_at(b"romulus"), None);
        assert_eq!(a.val_at(b"rom'i"), None);

        //More keys after but above the graft point weren't harmed
        assert_eq!(a.val_at(b"rubens").unwrap(), &7);
        assert_eq!(a.val_at(b"ruber").unwrap(), &8);
        assert_eq!(a.val_at(b"rubicundus").unwrap(), &10);

        //And test that the new keys were grafted into place
        assert_eq!(a.val_at(b"road").unwrap(), &1000);
        assert_eq!(a.val_at(b"rod").unwrap(), &1001);
        assert_eq!(a.val_at(b"roll").unwrap(), &1002);
        assert_eq!(a.val_at(b"roof").unwrap(), &1003);
        assert_eq!(a.val_at(b"room").unwrap(), &1004);
        assert_eq!(a.val_at(b"root").unwrap(), &1005);
        assert_eq!(a.val_at(b"rough").unwrap(), &1006);
        assert_eq!(a.val_at(b"round").unwrap(), &1007);
    }

    /// Tests to make sure graft doesn't create aliasing by accident 
    #[test]
    fn write_zipper_graft_test2() {
        let mut src = PathMap::<()>::new();
        let mut dst = PathMap::<()>::new();
        src.set_val_at(b"one:val", ());
        src.set_val_at(b"one:two:val", ());
        src.set_val_at(b"one:two:three:val", ());

        let mut wz = dst.write_zipper_at_path(b"one:");
        let mut rz = src.read_zipper();
        rz.descend_to(b"one:");
        wz.graft(&rz);
        drop(wz);

        assert_eq!(dst.val_at(b"one:two:val"), Some(&()));
        assert_eq!(src.val_at(b"one:two:junk"), None);

        let zh = dst.zipper_head();
        let mut wz = zh.write_zipper_at_exclusive_path(b"one:").unwrap();
        wz.descend_to(b"two:junk");
        wz.set_val(());
        drop(wz);
        drop(zh);

        assert_eq!(dst.val_at(b"one:two:junk"), Some(&()));
        assert_eq!(src.val_at(b"one:two:junk"), None);
    }

    #[test]
    fn write_zipper_join_into_test1() {
        let a_keys = ["arrow", "bow", "cannon", "roman", "romane", "romanus", "romulus", "rubens", "ruber", "rubicon", "rubicundus", "rom'i"];
        let mut a: PathMap<u64> = a_keys.iter().enumerate().map(|(i, k)| (k, i as u64)).collect();
        assert_eq!(a.val_count(), 12);

        let b_keys = ["road", "rod", "roll", "roof", "room", "root", "rough", "round"];
        let b: PathMap<u64> = b_keys.iter().enumerate().map(|(i, k)| (k, (i + 1000) as u64)).collect();
        assert_eq!(b.val_count(), 8);

        let mut wz = a.write_zipper_at_path(b"ro");
        let mut rz = b.read_zipper();
        rz.descend_to(b"ro");
        wz.join_into(&rz);
        drop(wz);

        //Test that the original keys were left alone, above the graft point
        assert_eq!(a.val_count(), 20);
        assert_eq!(a.val_at(b"arrow").unwrap(), &0);
        assert_eq!(a.val_at(b"bow").unwrap(), &1);
        assert_eq!(a.val_at(b"cannon").unwrap(), &2);

        //Test that the blended downstream keys are still there
        assert_eq!(a.val_at(b"roman").unwrap(), &3);
        assert_eq!(a.val_at(b"romulus").unwrap(), &6);
        assert_eq!(a.val_at(b"rom'i").unwrap(), &11);

        //More keys after but above the graft point weren't harmed
        assert_eq!(a.val_at(b"rubens").unwrap(), &7);
        assert_eq!(a.val_at(b"ruber").unwrap(), &8);
        assert_eq!(a.val_at(b"rubicundus").unwrap(), &10);

        //And test that the new keys were grafted into place
        assert_eq!(a.val_at(b"road").unwrap(), &1000);
        assert_eq!(a.val_at(b"rod").unwrap(), &1001);
        assert_eq!(a.val_at(b"roll").unwrap(), &1002);
        assert_eq!(a.val_at(b"roof").unwrap(), &1003);
        assert_eq!(a.val_at(b"room").unwrap(), &1004);
        assert_eq!(a.val_at(b"root").unwrap(), &1005);
        assert_eq!(a.val_at(b"rough").unwrap(), &1006);
        assert_eq!(a.val_at(b"round").unwrap(), &1007);
    }

    /// Tests how `join_into` handles dangling path arguments (no values, just path structure)
    #[test]
    fn write_zipper_join_into_test2() {
        // Test 1: join_into with read zipper at a dangling path
        let mut btm: PathMap<()> = PathMap::new();
        btm.create_path(&[1, 255, 0]);
        let zh = btm.zipper_head();

        let mut wz = zh.write_zipper_at_exclusive_path(&[0, 255, 0]).unwrap();
        wz.create_path();
        let rz = zh.read_zipper_at_path(&[1, 255, 0]).unwrap();
        let alg_result = wz.join_into(&rz);
        assert_eq!(alg_result, AlgebraicStatus::None); // Both zippers are at dangling paths
        drop(wz);
        drop(rz);
        drop(zh);

        // Verify both dangling paths exist but no values
        assert_eq!(btm.val_at(&[0, 255, 0]), None);
        assert_eq!(btm.val_at(&[1, 255, 0]), None);

        // Test 2: join_into to move some dangling paths
        let mut btm2: PathMap<()> = PathMap::new();
        btm2.create_path(&[1, 255, 0]);
        btm2.create_path(&[1, 255, 1]);
        btm2.create_path(&[1, 200, 5]);
        let zh2 = btm2.zipper_head();

        let mut wz = zh2.write_zipper_at_exclusive_path(&[0]).unwrap();
        let rz = zh2.read_zipper_at_path(&[1]).unwrap();
        let alg_result = wz.join_into(&rz);
        assert_eq!(alg_result, AlgebraicStatus::Element); // We created some new dangling paths

        drop(wz);
        drop(rz);
        drop(zh2);

        // Verify the structure was joined but no values exist
        assert_eq!(btm2.path_exists_at(&[0, 255, 0]), true);
        assert_eq!(btm2.path_exists_at(&[0, 255, 1]), true);
        assert_eq!(btm2.path_exists_at(&[0, 200, 5]), true);
        assert_eq!(btm2.val_at(&[0, 255, 0]), None);
        assert_eq!(btm2.val_at(&[0, 255, 1]), None);
        assert_eq!(btm2.val_at(&[0, 200, 5]), None);
        assert_eq!(btm2.val_at(&[1, 255, 0]), None);
        let rz = btm2.read_zipper();
        assert_eq!(rz.child_count(), 2); // Should have both [0] and [1] branches
    }

    /// Tests status results when joining maps that have root values
    #[test]
    fn write_zipper_join_into_test3() {

        // ---------------------------------------------------------------
        // Root-value-Only Tests

        //A new root value should return Element
        let mut dst = PathMap::<u64>::new();
        let mut src = PathMap::new();
        src.insert(b"", 7);
        let status = dst.write_zipper().join_map_into(src);
        assert_eq!(dst.val_at(b""), Some(&7));
        assert_eq!(status, AlgebraicStatus::Element);

        //Joining root val with itself should return Identity (idempotent value policy)
        let mut dst = PathMap::<u64>::new();
        dst.insert(b"", 7);
        let mut src = PathMap::new();
        src.insert(b"", 7);
        let status = dst.write_zipper().join_map_into(src);
        assert_eq!(dst.val_at(b""), Some(&7));
        assert_eq!(status, AlgebraicStatus::Identity);

        //Joining in nothing should return Identity
        let mut dst = PathMap::<u64>::new();
        dst.insert(b"", 7);
        let status = dst.write_zipper().join_map_into(PathMap::new());
        assert_eq!(dst.val_at(b""), Some(&7));
        assert_eq!(status, AlgebraicStatus::Identity);

        //Joining nothing with nothin is still nothing
        let mut dst = PathMap::<u64>::new();
        let src = PathMap::<u64>::new();
        let status = dst.write_zipper().join_into(&src.read_zipper());
        assert_eq!(dst.val_at(b""), None);
        assert_eq!(status, AlgebraicStatus::None);

        // ---------------------------------------------------------------
        // Root-value + Subtrie Tests

        // An identical root value and identical subtrie return Identity.
        let mut dst = PathMap::<u64>::new();
        dst.insert(b"", 7);
        dst.insert(b"branch:leaf", 11);
        let mut src = PathMap::new();
        src.insert(b"", 7);
        src.insert(b"branch:leaf", 11);
        let status = dst.write_zipper().join_map_into(src);
        assert_eq!(dst.val_at(b""), Some(&7));
        assert_eq!(dst.val_at(b"branch:leaf"), Some(&11));
        assert_eq!(status, AlgebraicStatus::Identity);

        // A new root value and Identical subtrie is still Element.
        let mut dst = PathMap::<u64>::new();
        dst.insert(b"branch:leaf", 11);
        let mut src = PathMap::new();
        src.insert(b"", 7);
        src.insert(b"branch:leaf", 11);
        let status = dst.write_zipper().join_map_into(src);
        assert_eq!(dst.val_at(b""), Some(&7));
        assert_eq!(dst.val_at(b"branch:leaf"), Some(&11));
        assert_eq!(status, AlgebraicStatus::Element);

        // An identical root value and a different subtrie is Element too.
        let mut dst = PathMap::<u64>::new();
        dst.insert(b"", 7);
        let mut src = PathMap::new();
        src.insert(b"", 7);
        src.insert(b"branch:leaf", 11);
        let status = dst.write_zipper().join_map_into(src);
        assert_eq!(dst.val_at(b""), Some(&7));
        assert_eq!(dst.val_at(b"branch:leaf"), Some(&11));
        assert_eq!(status, AlgebraicStatus::Element);
    }

    /// Focus values participate in both the join and its status, independently of branches.
    #[test]
    fn write_zipper_join_focus_values() {
        for dst_path in [b"".as_slice(), b"destination", b"destination/deep"] {
            for src_path in [b"".as_slice(), b"source", b"source/deep"] {
                for dst_val in [None, Some(false), Some(true)] {
                    for src_val in [None, Some(false), Some(true)] {
                        for branches in 0..4 {
                            for take in [false, true] {
                                for prune in [false, true] {
                                    let mut dst = PathMap::<bool>::new();
                                    let mut src = PathMap::<bool>::new();
                                    if let Some(val) = dst_val { dst.insert(dst_path, val); }
                                    if let Some(val) = src_val { src.insert(src_path, val); }
                                    let dst_branch = [dst_path, b"/leaf"].concat();
                                    let src_branch = [src_path, b"/leaf"].concat();
                                    if branches & 1 != 0 { dst.insert(&dst_branch, true); }
                                    if branches & 2 != 0 { src.insert(&src_branch, true); }
                                    let original_src = src.clone();
                                    let joined_val = match (dst_val, src_val) {
                                        (Some(a), Some(b)) => Some(a | b),
                                        (a, b) => a.or(b),
                                    };
                                    let expected_status = if joined_val != dst_val || branches == 2 {
                                        AlgebraicStatus::Element
                                    } else if joined_val.is_some() || branches != 0 {
                                        AlgebraicStatus::Identity
                                    } else {
                                        AlgebraicStatus::None
                                    };

                                    let mut dst_z = dst.write_zipper();
                                    dst_z.descend_to(dst_path);
                                    let status = if take {
                                        let mut src_z = src.write_zipper();
                                        src_z.descend_to(src_path);
                                        let status = dst_z.join_into_take(&mut src_z, prune);
                                        assert_eq!(src_z.val(), None);
                                        assert_eq!(src_z.child_count(), 0);
                                        assert_eq!(src_z.path(), src_path);
                                        if !src_path.is_empty() && (src_val.is_some() || branches & 2 != 0) {
                                            assert_eq!(src_z.path_exists(), !prune);
                                        }
                                        status
                                    } else {
                                        dst_z.join_into(&src.read_zipper_at_path(src_path))
                                    };
                                    assert_eq!(status, expected_status,
                                        "dst={dst_path:?}, src={src_path:?}, values={dst_val:?}/{src_val:?}, branches={branches}, take={take}, prune={prune}");
                                    assert_eq!(dst_z.val().copied(), joined_val);
                                    assert_eq!(dst_z.path(), dst_path);
                                    drop(dst_z);
                                    assert_eq!(dst.val_at(&dst_branch).copied(), (branches != 0).then_some(true));
                                    if !take { assert!(src.iter().eq(original_src.iter())); }
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn write_zipper_join_focus_values_lattice_element() {
        for take in [false, true] {
            let mut dst = PathMap::single(b"focus", LatticeProbe(ProbeState::Original));
            let mut src = PathMap::single(b"focus", LatticeProbe(ProbeState::Original));
            let mut dst_z = dst.write_zipper_at_path(b"focus");
            let status = if take {
                dst_z.join_into_take(&mut src.write_zipper_at_path(b"focus"), true)
            } else {
                dst_z.join_into(&src.read_zipper_at_path(b"focus"))
            };
            assert_eq!(status, AlgebraicStatus::Element);
            assert_eq!(dst_z.val(), Some(&LatticeProbe(ProbeState::Joined)));
            assert_eq!(src.val_at(b"focus").is_some(), !take);
        }
    }

    #[test]
    fn write_zipper_join_into_take_test1() {
        let keys = ["a:arrow", "a:bow", "a:cannon", "a:roman", "a:romane", "a:romanus", "a:romulus", "a:rubens", "a:ruber", "a:rubicon", "a:rubicundus", "a:rom'i",
            "b:road", "b:rod", "b:roll", "b:roof", "b:room", "b:root", "b:rough", "b:round"];
        let mut map: PathMap<u64> = keys.iter().enumerate().map(|(i, k)| (k, i as u64)).collect();
        assert_eq!(map.val_count(), 20);

        assert_eq!(map.val_count(), 20);
        assert_eq!(map.val_at(b"a:arrow").unwrap(), &0);
        assert_eq!(map.val_at(b"a:bow").unwrap(), &1);
        assert_eq!(map.val_at(b"a:cannon").unwrap(), &2);
        assert_eq!(map.val_at(b"a:roman").unwrap(), &3);
        assert_eq!(map.val_at(b"a:romulus").unwrap(), &6);
        assert_eq!(map.val_at(b"a:rom'i").unwrap(), &11);
        assert_eq!(map.val_at(b"a:rubens").unwrap(), &7);
        assert_eq!(map.val_at(b"a:ruber").unwrap(), &8);
        assert_eq!(map.val_at(b"a:rubicundus").unwrap(), &10);
        assert_eq!(map.val_at(b"b:road").unwrap(), &12);
        assert_eq!(map.val_at(b"b:rod").unwrap(), &13);
        assert_eq!(map.val_at(b"b:roll").unwrap(), &14);
        assert_eq!(map.val_at(b"b:roof").unwrap(), &15);
        assert_eq!(map.val_at(b"b:room").unwrap(), &16);
        assert_eq!(map.val_at(b"b:root").unwrap(), &17);
        assert_eq!(map.val_at(b"b:rough").unwrap(), &18);
        assert_eq!(map.val_at(b"b:round").unwrap(), &19);

        let head = map.zipper_head();
        let mut a = head.write_zipper_at_exclusive_path(b"a:").unwrap();
        let mut b = head.write_zipper_at_exclusive_path(b"b:").unwrap();
        assert_eq!(a.val_count(), 12);
        assert_eq!(b.val_count(), 8);

        a.join_into_take(&mut b, true);
        assert_eq!(a.val_count(), 20);
        assert_eq!(b.val_count(), 0);

        drop(a);
        drop(b);
        drop(head);

        //Test the keys are where we expect them to be, and not where they should not be
        assert_eq!(map.val_count(), 20);
        assert_eq!(map.val_at(b"a:arrow").unwrap(), &0);
        assert_eq!(map.val_at(b"a:bow").unwrap(), &1);
        assert_eq!(map.val_at(b"a:cannon").unwrap(), &2);
        assert_eq!(map.val_at(b"a:roman").unwrap(), &3);
        assert_eq!(map.val_at(b"a:romulus").unwrap(), &6);
        assert_eq!(map.val_at(b"a:rom'i").unwrap(), &11);
        assert_eq!(map.val_at(b"a:rubens").unwrap(), &7);
        assert_eq!(map.val_at(b"a:ruber").unwrap(), &8);
        assert_eq!(map.val_at(b"a:rubicundus").unwrap(), &10);
        assert_eq!(map.val_at(b"a:road").unwrap(), &12);
        assert_eq!(map.val_at(b"a:rod").unwrap(), &13);
        assert_eq!(map.val_at(b"a:roll").unwrap(), &14);
        assert_eq!(map.val_at(b"a:roof").unwrap(), &15);
        assert_eq!(map.val_at(b"a:room").unwrap(), &16);
        assert_eq!(map.val_at(b"a:root").unwrap(), &17);
        assert_eq!(map.val_at(b"a:rough").unwrap(), &18);
        assert_eq!(map.val_at(b"a:round").unwrap(), &19);

        assert_eq!(map.val_at(b"b:road"), None);
        assert_eq!(map.val_at(b"b:round"), None);
    }

    /// Tests how `join_into_take` handles dangling path arguments with prune parameter
    #[test]
    fn write_zipper_join_into_take_test2() {
        // Test 1: Join and take dangling paths from [1] into [0] with prune=true
        let mut btm: PathMap<()> = PathMap::new();
        btm.create_path(&[1, 255, 0]);
        btm.create_path(&[1, 255, 1]);
        let zh = btm.zipper_head();

        let mut wz = zh.write_zipper_at_exclusive_path(&[0, 255]).unwrap();
        let mut src_wz = zh.write_zipper_at_exclusive_path(&[1]).unwrap();
        src_wz.descend_to_byte(255);
        let alg_result = wz.join_into_take(&mut src_wz, true);
        assert_eq!(alg_result, AlgebraicStatus::Element); // All paths are dangling
        drop(wz);
        zh.cleanup_write_zipper(src_wz);
        drop(zh);

        // Dangling paths should be moved to [0] and removed from [1]
        assert_eq!(btm.path_exists_at(&[1]), false);
        assert_eq!(btm.path_exists_at(&[0, 255, 0]), true);
        assert_eq!(btm.path_exists_at(&[0, 255, 1]), true);
        assert_eq!(btm.val_at(&[0, 255, 0]), None);
        assert_eq!(btm.val_at(&[0, 255, 1]), None);
        let rz = btm.read_zipper();
        assert_eq!(rz.child_count(), 1);
        assert_eq!(rz.child_mask(), ByteMask::from(0));

        // Test 2: with prune=false to leave dangling paths
        let mut btm2: PathMap<()> = PathMap::new();
        btm2.create_path(&[1, 255, 0]);
        let zh2 = btm2.zipper_head();

        let mut wz = zh2.write_zipper_at_exclusive_path(&[0, 255]).unwrap();
        let mut src_wz = zh2.write_zipper_at_exclusive_path(&[1]).unwrap();
        src_wz.descend_to_byte(255);
        let alg_result = wz.join_into_take(&mut src_wz, false);
        assert_eq!(alg_result, AlgebraicStatus::Element);
        drop(wz);
        zh2.cleanup_write_zipper(src_wz);
        drop(zh2);

        assert_eq!(btm2.path_exists_at(&[1, 255, 0]), false);
        assert_eq!(btm2.path_exists_at(&[1, 255]), true);
        assert_eq!(btm2.path_exists_at(&[0, 255, 0]), true);
        assert_eq!(btm2.val_at(&[0, 255, 0]), None);
        let rz = btm2.read_zipper();
        assert_eq!(rz.child_count(), 2);
        assert_eq!(rz.child_mask(), ByteMask::from_iter([0, 1]));
    }

    #[test]
    fn write_zipper_meet_2_focus_values_match_map() {
        for dst_path in [b"".as_slice(), b"destination/focus"] {
            for (a_path, b_path) in [(b"".as_slice(), b"".as_slice()),
                (b"left/focus".as_slice(), b"right/focus".as_slice())] {
                for old_val in [None, Some(false), Some(true)] {
                    for a_val in [None, Some(false), Some(true)] {
                        for b_val in [None, Some(false), Some(true)] {
                            for branches in 0..4 {
                                let mut a_subtrie = PathMap::<bool>::new();
                                let mut b_subtrie = PathMap::<bool>::new();
                                if let Some(val) = a_val { a_subtrie.insert(b"", val); }
                                if let Some(val) = b_val { b_subtrie.insert(b"", val); }
                                if branches & 1 != 0 {
                                    a_subtrie.insert(b"child", false);
                                    a_subtrie.insert(b"left_only", true);
                                }
                                if branches & 2 != 0 {
                                    b_subtrie.insert(b"child", true);
                                    b_subtrie.insert(b"right_only", false);
                                }
                                let expected = a_subtrie.meet(&b_subtrie);
                                let expected_status = if expected.is_empty() {
                                    AlgebraicStatus::None
                                } else {
                                    AlgebraicStatus::Element
                                };
                                let mut a = PathMap::new();
                                let mut b = PathMap::new();
                                a.write_zipper_at_path(a_path).graft_map(a_subtrie);
                                b.write_zipper_at_path(b_path).graft_map(b_subtrie);
                                let before_a: Vec<_> = a.iter().map(|(k, v)| (k, *v)).collect();
                                let before_b: Vec<_> = b.iter().map(|(k, v)| (k, *v)).collect();
                                let mut dst = PathMap::new();
                                if let Some(val) = old_val { dst.insert(dst_path, val); }
                                dst.insert([dst_path, b"obsolete"].concat(), true);
                                if !dst_path.is_empty() { dst.insert(b"outside", false); }

                                let mut wz = dst.write_zipper();
                                wz.descend_to(dst_path);
                                let status = wz.meet_2(&a.read_zipper_at_path(a_path), &b.read_zipper_at_path(b_path));
                                assert_eq!(status, expected_status,
                                    "dst={dst_path:?}, sources={a_path:?}/{b_path:?}, values={old_val:?}/{a_val:?}/{b_val:?}, branches={branches}");
                                assert_eq!(wz.path(), dst_path);
                                assert!(wz.path_exists());
                                assert!(wz.make_map().iter().eq(expected.iter()));
                                drop(wz);
                                if !dst_path.is_empty() { assert_eq!(dst.val_at(b"outside"), Some(&false)); }
                                assert_eq!(a.iter().map(|(k, v)| (k, *v)).collect::<Vec<_>>(), before_a);
                                assert_eq!(b.iter().map(|(k, v)| (k, *v)).collect::<Vec<_>>(), before_b);
                                assert_valid_trie(dst.root());
                            }
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn write_zipper_meet_2_new_focus_value() {
        let a = PathMap::single(b"", LatticeProbe(ProbeState::Original));
        let b = PathMap::single(b"", LatticeProbe(ProbeState::Original));
        let mut dst = PathMap::single(b"", LatticeProbe(ProbeState::Joined));
        let mut wz = dst.write_zipper();
        assert_eq!(wz.meet_2(&a.read_zipper(), &b.read_zipper()), AlgebraicStatus::Element);
        assert_eq!(wz.val(), Some(&LatticeProbe(ProbeState::Met)));
        assert_eq!(wz.child_count(), 0);
    }

    #[test]
    fn write_zipper_meet_2_disjoint_focus_values() {
        use std::collections::HashSet;

        for retain_child in [false, true] {
            let mut a = PathMap::single(b"", HashSet::from([1u8]));
            let mut b = PathMap::single(b"", HashSet::from([2u8]));
            if retain_child {
                a.insert(b"child", HashSet::from([3u8]));
                b.insert(b"child", HashSet::from([3u8]));
            }
            let mut dst = PathMap::single(b"", HashSet::from([4u8]));
            let mut wz = dst.write_zipper();
            let expected_status = if retain_child { AlgebraicStatus::Element } else { AlgebraicStatus::None };
            assert_eq!(wz.meet_2(&a.read_zipper(), &b.read_zipper()), expected_status);
            assert_eq!(wz.val(), None);
            assert_eq!(wz.child_count(), usize::from(retain_child));
            if retain_child {
                wz.descend_to(b"child");
                assert_eq!(wz.val(), Some(&HashSet::from([3u8])));
            }
        }
    }

    #[test]
    fn write_zipper_meet_into_test1() {
        let a_keys = ["12345", "1aaaa", "1bbbb", "1cccc", "1dddd"];
        let b_keys = ["12345", "1zzzz"];
        let a: PathMap<()> = a_keys.iter().map(|k| (k, ())).collect();
        let mut b: PathMap<()> = b_keys.iter().map(|k| (k, ())).collect();

        let az = a.read_zipper();
        assert_eq!(az.val_count(), a_keys.len());

        //Test an Element result
        let mut bz = b.write_zipper();
        assert_eq!(bz.val_count(), b_keys.len());
        let result = bz.meet_into(&az, true);
        assert_eq!(result, AlgebraicStatus::Element);
        assert_eq!(bz.val_count(), 1);
        bz.descend_to("12345");
        assert!(bz.path_exists());
        assert_eq!(bz.val(), Some(&()));

        //Test an Identity result
        let b_keys = ["12345"];
        let mut b: PathMap<()> = b_keys.iter().map(|k| (k, ())).collect();
        let mut bz = b.write_zipper();
        let result = bz.meet_into(&az, true);
        assert_eq!(result, AlgebraicStatus::Identity);
        assert_eq!(bz.val_count(), 1);
        bz.descend_to("12345");
        assert!(bz.path_exists());
        assert_eq!(bz.val(), Some(&()));

        //Test a None result
        let a_keys = ["1aaaa", "1bbbb", "1cccc", "1dddd"];
        let a: PathMap<()> = a_keys.iter().map(|k| (k, ())).collect();
        let az = a.read_zipper();
        assert_eq!(az.val_count(), a_keys.len());
        bz.reset();
        let result = bz.meet_into(&az, true);
        assert_eq!(result, AlgebraicStatus::None);
        assert_eq!(bz.child_count(), 0);
    }

    /// This tests a ByteNode meeting a ListNode through a WriteZipper positioned above the root.  This is
    /// designed to shake out bugs in the abstract-meet function, such as the bug where the `ListNode` `self`
    /// was a perfect subset of the `DenseNode` `other`, but the `COUNTER_IDENT` flag was set in error.
    #[test]
    fn write_zipper_meet_into_test2() {
        let a_keys = [
            vec![193, 11],
            vec![194, 1, 0],
            vec![194, 2, 5],
            vec![194, 3, 2],
            vec![194, 5, 8],
            vec![194, 6, 4],
            vec![194, 7, 63],
            vec![194, 7, 160],
            vec![194, 7, 161],
            vec![194, 7, 162],
            vec![194, 7, 163],
            vec![194, 7, 164],
        ];
        let b_keys = [
            vec![194, 7, 163, 194, 4, 160],
            vec![194, 7, 163, 194, 7, 162],
            vec![194, 7, 163, 194, 7, 163],
            vec![194, 7, 163, 194, 8, 0],
        ];

        let a: PathMap<()> = a_keys.iter().map(|k| (k, ())).collect();
        let mut b: PathMap<()> = b_keys.iter().map(|k| (k, ())).collect();

        let rz = a.read_zipper();

        let mut wz = b.write_zipper();
        wz.descend_to([194, 7, 163]);

        //Create enough peer branches that we can be reasonably sure we're a byte node now
        // and then clean them up
        wz.descend_to([0, 0, 0, 0]);
        wz.set_val(());
        wz.ascend(4);
        wz.descend_to([1, 0, 0, 1]);
        wz.set_val(());
        wz.ascend(4);
        wz.descend_to([2, 0, 0, 2]);
        wz.set_val(());
        wz.ascend(4);
        wz.descend_to([0, 0, 0, 0]);
        wz.remove_val(true);
        wz.ascend(4);
        wz.descend_to([1, 0, 0, 1]);
        wz.remove_val(true);
        wz.ascend(4);
        wz.descend_to([2, 0, 0, 2]);
        wz.remove_val(true);
        wz.ascend(4);

        wz.meet_into(&rz, true);

        assert_eq!(wz.val_count(), 2);
        wz.descend_to([194, 7, 162]);
        assert!(wz.path_exists());
        assert!(wz.val().is_some());
        assert_eq!(wz.ascend(3), 3);
        wz.descend_to([194, 7, 163]);
        assert!(wz.path_exists());
        assert!(wz.val().is_some());
    }

    /// Tests whether the [WriteZipper::meet_into] operation will do the right thing with the root value
    #[test]
    fn write_zipper_meet_into_test3() {
        //Validate meet with empty clears the root val
        let mut map = PathMap::new();
        map.insert(b"b", ());
        map.insert(b"a", ());
        map.insert(b"", ());
        let empty_map = PathMap::new();
        assert_eq!(map.write_zipper().meet_into(&empty_map.read_zipper(), true), AlgebraicStatus::None);
        assert_eq!(map.iter().count(), 0);

        //Validate meet with identity leaves the root val alone
        let mut map = PathMap::new();
        map.insert(b"b", ());
        map.insert(b"a", ());
        map.insert(b"", ());
        let ident_map = map.clone();
        assert_eq!(map.write_zipper().meet_into(&ident_map.read_zipper(), true), AlgebraicStatus::Identity);
        assert_map_unchanged(&ident_map, &map, &[]);

        //Validate meet with just_root keeps the root val and removes the rest
        let mut map = PathMap::new();
        map.insert(b"b", ());
        map.insert(b"a", ());
        map.insert(b"", ());
        let mut just_root_map = PathMap::new();
        just_root_map.insert(b"", ());
        assert_eq!(map.write_zipper().meet_into(&just_root_map.read_zipper(), true), AlgebraicStatus::Element);
        assert_eq!(map.iter().count(), 1);

        //Validate meet with all_but_root removes the root
        let mut map = PathMap::new();
        map.insert(b"b", ());
        map.insert(b"a", ());
        map.insert(b"", ());
        let mut all_but_root_map = PathMap::new();
        all_but_root_map.insert(b"b", ());
        all_but_root_map.insert(b"a", ());
        assert_eq!(map.write_zipper().meet_into(&all_but_root_map.read_zipper(), true), AlgebraicStatus::Element);
        assert_eq!(map.iter().count(), 2);
    }

    /// Tests how `meet_into` handles dangling path arguments (no values, just path structure)
    #[test]
    fn write_zipper_meet_into_test4() {
        // Test 1: meet_into at leaf level with both paths dangling
        let mut btm: PathMap<()> = PathMap::new();
        btm.create_path(&[1, 255, 0]);
        btm.create_path(&[0, 255, 0]);
        btm.create_path(&[0, 255, 1]);
        let zh = btm.zipper_head();

        let mut wz = zh.write_zipper_at_exclusive_path(&[0, 255, 0]).unwrap();
        let rz = zh.read_zipper_at_path(&[1, 255, 0]).unwrap();
        let alg_result = wz.meet_into(&rz, true);
        assert_eq!(alg_result, AlgebraicStatus::None); // We're at the end of two dangling paths
        drop(wz);
        drop(rz);

        // Test 2: meet where read zipper is at a non-existent path
        let mut wz = zh.write_zipper_at_exclusive_path(&[0, 255, 1]).unwrap();
        let rz = zh.read_zipper_at_path(&[1, 255, 1]).unwrap();
        let alg_result = wz.meet_into(&rz, true);
        assert_eq!(alg_result, AlgebraicStatus::None);
        zh.cleanup_write_zipper(wz);
        drop(rz);
        drop(zh);

        // Verify the wz's path was pruned, but the other paths are left alone
        assert_eq!(btm.path_exists_at(&[0, 255, 1]), false);
        assert_eq!(btm.path_exists_at(&[1, 255, 0]), true);
        assert_eq!(btm.path_exists_at(&[0, 255, 0]), true);

        // Test 3: meet from a higher level with all dangling paths and prune=true.  The meet keeps no
        // value, and `prune` leaves no dangling path, so nothing is left below the focus
        let mut btm2: PathMap<()> = PathMap::new();
        btm2.create_path(&[0, 255, 0]);
        btm2.create_path(&[0, 255, 1]);
        btm2.create_path(&[0, 200, 5]);
        btm2.create_path(&[1, 255, 0]);
        let zh2 = btm2.zipper_head();

        let mut wz = zh2.write_zipper_at_exclusive_path(&[0]).unwrap();
        let rz = zh2.read_zipper_at_path(&[1]).unwrap();
        let alg_result = wz.meet_into(&rz, true);
        assert_eq!(alg_result, AlgebraicStatus::None);
        drop(wz);
        drop(rz);
        drop(zh2);

        // Verify the meet operation did what it should have
        assert_eq!(btm2.path_exists_at(&[1, 255, 0]), true);
        assert_eq!(btm2.path_exists_at(&[0, 255, 0]), false);
        assert_eq!(btm2.path_exists_at(&[0, 200, 5]), false);
        assert_eq!(btm2.path_exists_at(&[0, 255, 1]), false);
    }

    /// A write zipper must not modify trie above its root via prune
    #[test]
    fn prune_should_not_cross_zipper_root() {
        let mut map = PathMap::<u64>::new();
        map.create_path(b"ab");
        let pruned = map.write_zipper_at_path(b"ab").prune_path();
        assert!(map.path_exists_at(b"ab"));
        assert_eq!(pruned, 0);

        let mut map = PathMap::<u64>::new();
        map.create_path(b"abcd");
        let mut wz = map.write_zipper_at_path(b"ab");
        wz.descend_to(b"cd");
        let pruned = wz.prune_path();
        assert!(map.path_exists_at(b"ab"));
        assert!(!map.path_exists_at(b"abcd"));
        assert_eq!(pruned, 2);

        // Two values split at "a".  Root the zipper above, at, and below the split.
        for (zipper_root, expected_pruned) in [
            (b"".as_slice(), 2),
            (b"a".as_slice(), 2),
            (b"ab".as_slice(), 1),
        ] {
            let mut map = PathMap::<u64>::new();
            map.set_val_at(b"abc", 1);
            map.set_val_at(b"axd", 2);
            #[cfg(not(feature = "all_dense_nodes"))]
            {
                let (consumed, pair_node) = map.root().unwrap().as_tagged().node_get_child(b"a").unwrap();
                assert_eq!(consumed, 1);
                assert!(pair_node.as_tagged().as_list().is_some());
            }

            let mut wz = map.write_zipper_at_path(zipper_root);
            wz.descend_to(&b"abc"[zipper_root.len()..]);
            assert_eq!(wz.remove_val(false), Some(1));
            assert_eq!(wz.prune_path(), expected_pruned, "zipper_root={zipper_root:?}");
            assert!(map.path_exists_at(zipper_root), "zipper_root={zipper_root:?}");
            assert!(!map.path_exists_at(b"abc"), "zipper_root={zipper_root:?}");
            assert_eq!(map.get(b"axd"), Some(&2));
        }

        // Three root branches force a ByteNode.  Keep the zipper root after pruning its last child.
        let mut map = PathMap::<u64>::new();
        for (path, val) in [(b"a0", 1), (b"b0", 2), (b"c0", 3)] {
            map.set_val_at(path, val);
        }
        assert!(map.root().unwrap().as_tagged().as_dense().is_some());
        let mut wz = map.write_zipper_at_path(b"a");
        wz.descend_to(b"0");
        assert_eq!(wz.remove_val(false), Some(1));
        assert_eq!(wz.prune_path(), 1);
        wz.reset();
        assert_eq!(wz.prune_path(), 0);
        assert!(map.path_exists_at(b"a"));
        assert!(!map.path_exists_at(b"a0"));
        assert_eq!(map.get(b"b0"), Some(&2));
        assert_eq!(map.get(b"c0"), Some(&3));
    }

    #[test]
    fn prune_should_not_cross_zipper_root_across_nodes() {
        let path: Vec<u8> = (0..100).map(|i| i as u8).collect();
        for root_len in [1, 5, 16, 32, 47, 48, 49, 64, 95] {
            let mut map = PathMap::<u64>::new();
            map.create_path(&path);
            let mut wz = map.write_zipper_at_path(&path[..root_len]);
            wz.descend_to(&path[root_len..]);
            assert_eq!(wz.prune_path(), path.len() - root_len, "root_len={root_len}");
            assert!(map.path_exists_at(&path[..root_len]), "root_len={root_len}");
            assert!(!map.path_exists_at(&path), "root_len={root_len}");
        }
    }

    #[test]
    fn prune_preserves_zipper_root_with_sibling_paths() {
        for sibling in [&b"ax"[..], &b"abef"[..]] {
            let mut map = PathMap::<u64>::new();
            map.create_path(b"abcd");
            map.set_val_at(sibling, 1);
            let mut wz = map.write_zipper_at_path(b"ab");
            wz.descend_to(b"cd");
            assert_eq!(wz.prune_path(), 2);
            assert!(map.path_exists_at(b"ab"));
            assert!(!map.path_exists_at(b"abcd"));
            assert_eq!(map.get(sibling), Some(&1));
        }
    }

    #[test]
    fn prune_flags_preserve_zipper_root() {
        type Check = fn(&[u8], usize) -> (bool, bool, bool);
        let methods: &[(&str, Check)] = &[
            ("remove_val", |path, root_len| {
                let mut map = PathMap::<u64>::new();
                map.set_val_at(path, 1);
                let mut wz = map.write_zipper_at_path(&path[..root_len]);
                wz.descend_to(&path[root_len..]);
                let removed = wz.remove_val(true);
                (removed == Some(1), map.path_exists_at(&path[..root_len]), !map.path_exists_at(path))
            }),
            ("remove_branches", |path, root_len| {
                let mut map = PathMap::<u64>::new();
                map.set_val_at(path, 1);
                let focus = &path[..path.len() - 1];
                let mut wz = map.write_zipper_at_path(&path[..root_len]);
                wz.descend_to(&focus[root_len..]);
                let removed = wz.remove_branches(true);
                (removed, map.path_exists_at(&path[..root_len]), !map.path_exists_at(focus) && !map.path_exists_at(path))
            }),
            ("remove_unmasked_branches", |path, root_len| {
                let mut map = PathMap::<u64>::new();
                map.set_val_at(path, 1);
                let focus = &path[..path.len() - 1];
                let mut wz = map.write_zipper_at_path(&path[..root_len]);
                wz.descend_to(&focus[root_len..]);
                wz.remove_unmasked_branches(ByteMask::EMPTY, true);
                (true, map.path_exists_at(&path[..root_len]), !map.path_exists_at(focus) && !map.path_exists_at(path))
            }),
            ("take_map", |path, root_len| {
                let mut map = PathMap::<u64>::new();
                map.set_val_at(path, 1);
                let focus = &path[..path.len() - 1];
                let mut wz = map.write_zipper_at_path(&path[..root_len]);
                wz.descend_to(&focus[root_len..]);
                let taken = wz.take_map(true);
                (taken.is_some(), map.path_exists_at(&path[..root_len]), !map.path_exists_at(path))
            }),
            ("join_into_take", |path, root_len| {
                let mut source = PathMap::<u64>::new();
                source.set_val_at(path, 1);
                let focus = &path[..path.len() - 1];
                let mut src_wz = source.write_zipper_at_path(&path[..root_len]);
                src_wz.descend_to(&focus[root_len..]);
                let mut destination = PathMap::<u64>::new();
                let mut dst_wz = destination.write_zipper_at_path(b"z");
                let status = dst_wz.join_into_take(&mut src_wz, true);
                (status == AlgebraicStatus::Element, source.path_exists_at(&path[..root_len]), !source.path_exists_at(path))
            }),
            ("meet_k_path_into", |path, root_len| {
                let mut map = PathMap::<u64>::new();
                map.set_val_at(path, 1);
                let focus = &path[..path.len() - 1];
                let mut wz = map.write_zipper_at_path(&path[..root_len]);
                wz.descend_to(&focus[root_len..]);
                let result = wz.meet_k_path_into(2, true);
                (!result, map.path_exists_at(&path[..root_len]), !map.path_exists_at(path))
            }),
            ("meet_into", |path, root_len| {
                let mut map = PathMap::<u64>::new();
                map.set_val_at(path, 1);
                let empty = PathMap::<u64>::new();
                let rz = empty.read_zipper();
                let mut wz = map.write_zipper_at_path(&path[..root_len]);
                wz.descend_to(&path[root_len..]);
                let status = wz.meet_into(&rz, true);
                (status == AlgebraicStatus::None, map.path_exists_at(&path[..root_len]), !map.path_exists_at(path))
            }),
            ("subtract_into", |path, root_len| {
                let mut map = PathMap::<u64>::new();
                map.set_val_at(path, 1);
                let mut source = PathMap::<u64>::new();
                source.set_val_at(b"", 1);
                let rz = source.read_zipper();
                let mut wz = map.write_zipper_at_path(&path[..root_len]);
                wz.descend_to(&path[root_len..]);
                let status = wz.subtract_into(&rz, true);
                (status == AlgebraicStatus::None, map.path_exists_at(&path[..root_len]), !map.path_exists_at(path))
            }),
        ];
        let long_path: Vec<u8> = (0..100).map(|i| i as u8).collect();
        let cases = [(b"abcd".as_slice(), 2), (long_path.as_slice(), 5), (long_path.as_slice(), 95)];
        let mut failures = Vec::new();
        for &(method, check) in methods {
            for &(path, root_len) in &cases {
                let (operation_succeeded, root_preserved, target_removed) = check(path, root_len);
                if !operation_succeeded || !root_preserved || !target_removed {
                    failures.push(format!("{method}: path_len={}, root_len={root_len}: operation_succeeded={operation_succeeded}, root_preserved={root_preserved}, target_removed={target_removed}", path.len()));
                }
            }
        }
        assert!(failures.is_empty(), "{failures:?}");
    }

    #[test]
    fn prune_flags_preserve_sibling_paths() {
        for root in [b"".as_slice(), b"a", b"ab"] {
            for remove_branches in [false, true] {
                let mut map = PathMap::<u64>::new();
                map.set_val_at(b"abc", 1);
                map.set_val_at(b"axd", 2);
                let mut wz = map.write_zipper_at_path(root);
                if remove_branches {
                    wz.descend_to(&b"ab"[root.len()..]);
                    assert!(wz.remove_branches(true));
                } else {
                    wz.descend_to(&b"abc"[root.len()..]);
                    assert_eq!(wz.remove_val(true), Some(1));
                }
                assert!(map.path_exists_at(root), "root={root:?}, remove_branches={remove_branches}");
                assert!(!map.path_exists_at(b"abc"));
                assert_eq!(map.get(b"axd"), Some(&2));
            }
        }

        for remove_branches in [false, true] {
            let mut map = PathMap::<u64>::new();
            for (path, val) in [(b"a0", 1), (b"b0", 2), (b"c0", 3)] {
                map.set_val_at(path, val);
            }
            let mut wz = map.write_zipper_at_path(b"a");
            if remove_branches {
                assert!(wz.remove_branches(true));
            } else {
                wz.descend_to(b"0");
                assert_eq!(wz.remove_val(true), Some(1));
            }
            assert!(map.path_exists_at(b"a"));
            assert!(!map.path_exists_at(b"a0"));
            assert_eq!(map.get(b"b0"), Some(&2));
            assert_eq!(map.get(b"c0"), Some(&3));
        }
    }

    /// `try_borrow_focus` / `try_borrow_focus_mut` at a missing focus below a dangling path held as an
    /// empty node are `None`, as the read zipper's are.  They used to hand out the empty node above the
    /// focus as the focus's own (a debug assertion in debug builds)
    #[test]
    fn write_zipper_try_borrow_focus_below_dangling() {
        let mut m = PathMap::<u64>::new();
        m.set_val_at(&[1u8], 0);
        m.create_path(&[0u8]);
        let mut wz = m.write_zipper();
        wz.descend_to(&[0u8, 0]);
        assert!(!wz.path_exists());
        assert!(wz.try_borrow_focus().is_none());
        assert!(wz.core().try_borrow_focus_mut().is_none());
        drop(wz);
        assert!(m.read_zipper_at_path(&[0u8, 0]).try_borrow_focus().is_none());

        //Below a ZipperHead writer's stump
        let mut m = PathMap::<u64>::new();
        { let zh = m.zipper_head(); let _w = zh.write_zipper_at_exclusive_path(&[0u8]).unwrap(); }
        let mut wz = m.write_zipper();
        wz.descend_to(&[0u8, 7, 7]);
        assert!(!wz.path_exists());
        assert!(wz.try_borrow_focus().is_none());
        assert!(wz.core().try_borrow_focus_mut().is_none());
        //At the stump itself, the node is the focus's
        wz.reset();
        wz.descend_to(&[0u8]);
        assert!(wz.path_exists());
        assert!(wz.try_borrow_focus().is_some());
        assert!(wz.core().try_borrow_focus_mut().is_some());
        drop(wz);

        //`graft_masked_branches` at a missing focus below the stump grafts at the focus, not into the
        // stump's node
        let src = PathMap::from_iter([(&[5u8][..], 50u64), (&[6u8][..], 60)]);
        let mut wz = m.write_zipper();
        wz.descend_to(&[0u8, 7]);
        wz.graft_masked_branches(&src.read_zipper(), ByteMask::from_iter([5u8]), false);
        drop(wz);
        assert_eq!(m.val_at(&[0u8, 7, 5]), Some(&50));
        assert_eq!(m.val_at(&[0u8, 5]), None);
        assert_eq!(m.val_at(&[0u8, 7, 6]), None);
    }

    /// A write after `prune_path` (or `meet_into(.., true)`) must reach the focus node
    #[test]
    fn write_zipper_write_after_prune_path_below_a_graft() {
        let build = || {
            let mut m0 = PathMap::<u64>::new();
            let mut m1 = PathMap::<u64>::new();
            m1.set_val_at(&[1u8, 0, 0, 0, 0], 7);
            m0.create_path(&[0u8, 0]);
            m1.create_path(&[1u8]);
            (m0, m1)
        };

        // prune_path directly
        let (mut m0, m1) = build();
        {
            let mut wz = m0.write_zipper_at_path(&[0u8, 0]);
            let rz = m1.read_zipper_at_path(&[1u8]);
            wz.graft(&rz);
            wz.descend_last_byte();
            wz.remove_branches(false);
            wz.prune_path();
            assert_eq!(wz.path(), &[0u8]);
            assert_eq!(*wz.get_val_or_set_mut_with(|| 3), 3);
            assert_eq!(wz.val(), Some(&3));
        }
        assert_eq!(m0.val_at(&[0u8, 0, 0]), Some(&3));
        assert_eq!(m0.val_count(), 1);

        // through meet_into with prune
        let (mut m0, m1) = build();
        {
            let mut wz = m0.write_zipper_at_path(&[0u8, 0]);
            let rz = m1.read_zipper_at_path(&[1u8]);
            wz.graft(&rz);
            wz.descend_last_byte();
            wz.meet_into(&rz, true);
            assert_eq!(wz.path(), &[0u8]);
            assert_eq!(*wz.get_val_or_set_mut_with(|| 3), 3);
            assert_eq!(wz.val(), Some(&3));
        }
        assert_eq!(m0.val_at(&[0u8, 0, 0]), Some(&3));
    }


    /// Tests whether the [WriteZipper::subtract_into] operation will do the right thing with the root value
    #[test]
    fn write_zipper_subtract_into_test1() {
        //Validate subtract of identity clears the root val
        let mut map = PathMap::new();
        map.insert(b"b", ());
        map.insert(b"a", ());
        map.insert(b"", ());
        let ident_map = map.clone();
        assert_eq!(map.write_zipper().subtract_into(&ident_map.read_zipper(), true), AlgebraicStatus::None);
        assert_eq!(map.iter().count(), 0);

        //Validate subtract of empty keeps the root val
        let mut map = PathMap::new();
        map.insert(b"b", ());
        map.insert(b"a", ());
        map.insert(b"", ());
        let before = map.clone();
        let empty_map = PathMap::new();
        assert_eq!(map.write_zipper().subtract_into(&empty_map.read_zipper(), true), AlgebraicStatus::Identity);
        assert_map_unchanged(&before, &map, &[]);

        //Validate subtract of just_root clears the root val
        let mut map = PathMap::new();
        map.insert(b"b", ());
        map.insert(b"a", ());
        map.insert(b"", ());
        let mut just_root_map = PathMap::new();
        just_root_map.insert(b"", ());
        assert_eq!(map.write_zipper().subtract_into(&just_root_map.read_zipper(), true), AlgebraicStatus::Element);
        assert_eq!(map.iter().count(), 2);

        //Validate subtract of all_but_root keeps it
        let mut map = PathMap::new();
        map.insert(b"b", ());
        map.insert(b"a", ());
        map.insert(b"", ());
        let mut all_but_root_map = PathMap::new();
        all_but_root_map.insert(b"b", ());
        all_but_root_map.insert(b"a", ());
        assert_eq!(map.write_zipper().subtract_into(&all_but_root_map.read_zipper(), true), AlgebraicStatus::Element);
        assert_eq!(map.iter().count(), 1);
    }

    /// `subtract_into` keeps a value when the source only has a longer path through it
    #[test]
    fn write_zipper_subtract_into_value_under_source_path() {
        let mut map: PathMap<u64> = PathMap::new();
        map.insert([0], 0);
        map.insert([0, 0], 0);
        map.insert([0, 0, 0], 0);
        map.insert([1, 0, 0], 0);
        let mut src: PathMap<u64> = PathMap::new();
        src.insert([0, 0], 0);
        src.insert([1, 0, 0], 0);

        assert_eq!(map.write_zipper().subtract_into(&src.read_zipper(), false), AlgebraicStatus::Element);
        let remaining: Vec<(Vec<u8>, u64)> = map.iter().map(|(k, v)| (k.to_vec(), *v)).collect();
        assert_eq!(remaining, vec![(vec![0], 0), (vec![0, 0, 0], 0)]);

        // Same shape, reached through a join first
        let mut map: PathMap<u64> = PathMap::new();
        map.insert([], 0);
        map.insert([0], 0);
        map.insert([0, 0, 0], 0);
        let mut src: PathMap<u64> = PathMap::new();
        src.insert([], 0);
        src.insert([0, 0], 0);
        src.insert([1, 0, 0], 0);
        let mut wz = map.write_zipper();
        wz.join_into(&src.read_zipper());
        wz.subtract_into(&src.read_zipper(), false);
        drop(wz);
        let remaining: Vec<(Vec<u8>, u64)> = map.iter().map(|(k, v)| (k.to_vec(), *v)).collect();
        assert_eq!(remaining, vec![(vec![0], 0), (vec![0, 0, 0], 0)]);
    }

    /// Tests how `subtract_into` handles dangling paths, including situations with extraneous empty nodes hanging around
    #[test]
    fn write_zipper_subtract_into_test2() {
        let mut btm: PathMap<()> = PathMap::new();
        btm.insert([1, 255, 0], ());
        let zh = btm.zipper_head();

        //Make a single value, at the root of a shared path
        // then do a subtract, which should result in the removal of the value
        let mut wz = zh.write_zipper_at_exclusive_path(&[0, 255, 0]).unwrap();
        wz.set_val(());
        let rz = zh.read_zipper_at_path(&[1, 255, 0]).unwrap();
        let alg_result = wz.subtract_into(&rz, true);
        assert_eq!(alg_result, AlgebraicStatus::None);
        drop(wz);
        drop(rz);

        //Now, recreate the value, but do a subtract from another zipper higher in the trie
        // this should result in the removal of the whole [0, ...] path
        let mut wz = zh.write_zipper_at_exclusive_path(&[0, 255, 0]).unwrap();
        wz.set_val(());
        drop(wz);

        let mut wz = zh.write_zipper_at_exclusive_path(&[0]).unwrap();
        let rz = zh.read_zipper_at_path(&[1]).unwrap();
        let alg_result = wz.subtract_into(&rz, true);
        assert_eq!(alg_result, AlgebraicStatus::None);
        zh.cleanup_write_zipper(wz);
        drop(rz);

        drop(zh);
        assert_eq!(btm.read_zipper().child_count(), 1);
        assert_eq!(btm.read_zipper().child_mask(), ByteMask::from(1));
    }

    /// Tests `subtract_into` interactions specifically involving Dangling Paths
    #[test]
    fn write_zipper_subtract_into_test3() {
        // Case 1: Value - Dangling Path (Same Path)
        // Subtracting a path with NO value from a path WITH a value should change nothing.
        {
            let mut map: PathMap<()> = PathMap::new();
            map.insert(b"a", ());
            let mut sub: PathMap<()> = PathMap::new();
            sub.create_path(b"a");

            let mut wz = map.write_zipper();
            let rz = sub.read_zipper();
            wz.descend_to(b"a");
            assert_eq!(wz.subtract_into(&rz, true), AlgebraicStatus::Identity);
            drop(wz);
            assert!(map.val_at(b"a").is_some());
        }

        // Case 2: Dangling Path - Value (Same Path)
        // Subtracting a value from a dangling path should result in a removed path.
        {
            let mut map: PathMap<()> = PathMap::new();
            map.create_path(b"b");
            let mut sub: PathMap<()> = PathMap::new();
            sub.insert(b"b", ());

            let mut wz = map.write_zipper();
            let rz = sub.read_zipper();
            assert_eq!(wz.subtract_into(&rz, true), AlgebraicStatus::None);
            drop(wz);
            assert!(!map.path_exists_at(b"b"));
        }

        // Case 3: Dangling Path - Dangling Path (Same Path)
        // Subtracting a dangling path from a dangling path should result in a removed path.
        // (Empty - Empty -> Empty -> Prune)
        {
            let mut map: PathMap<()> = PathMap::new();
            map.create_path(b"c");
            let mut sub: PathMap<()> = PathMap::new();
            sub.create_path(b"c");

            let mut wz = map.write_zipper();
            let rz = sub.read_zipper();
            assert_eq!(wz.subtract_into(&rz, true), AlgebraicStatus::None);
            drop(wz);
            assert!(!map.path_exists_at(b"c"));
        }

        // Case 4: Dangling Path - Deep Value
        // Subtracting a deep value from a shallow dangling path.
        // 'map' has no value at 'd'. 'sub' has value at 'd/sub'.
        // The result at 'd' is still no value, so it should be pruned.
        {
            let mut map: PathMap<()> = PathMap::new();
            map.create_path(b"d");
            let mut sub: PathMap<()> = PathMap::new();
            sub.insert(b"d/sub", ());

            let mut wz = map.write_zipper();
            let rz = sub.read_zipper();
            assert_eq!(wz.subtract_into(&rz, true), AlgebraicStatus::None);
            drop(wz);
            assert!(!map.path_exists_at(b"d"));
        }

        // Case 5: Deep Value - Dangling Path
        // Subtracting a shallow dangling path from a deep value.
        // 'map' has value at 'e/sub'. 'sub' has dangling path at 'e'.
        // The dangling path at 'e' has no value to subtract from 'map's structure.
        {
            let mut map: PathMap<()> = PathMap::new();
            map.insert(b"e/sub", ());
            let mut sub: PathMap<()> = PathMap::new();
            sub.create_path(b"e");

            let mut wz = map.write_zipper();
            let rz = sub.read_zipper();
            assert_eq!(wz.subtract_into(&rz, true), AlgebraicStatus::Identity);
            drop(wz);
            assert!(map.val_at(b"e/sub").is_some());
        }
    }

    /// Exercises a mixed sequence of joins, meets, and subtraction
    ///
    /// With `n=200` and keys `"k_0"`, `"k_1"`, etc., this operation
    /// sequence builds internal trie shapes that route through
    /// compressed `LineListNode` handling during subtraction.
    #[test]
    fn write_zipper_subtract_into_test4() {
        #[cfg(not(miri))]
        let n = 200u64;
        #[cfg(miri)]
        let n = 8u64; // Retains a nonempty result after the full operation chain.

        // Build 8 maps with keys "k_{j*step}" for step 1..8
        let maps: Vec<PathMap<u64>> = (0..8).map(|i| {
            let mut m = PathMap::<u64>::new();
            let step = (i + 1) as u64;
            for j in 0..n {
                let k = j * step;
                m.set_val_at(format!("k_{}", k).as_bytes(), k);
            }
            m
        }).collect();

        // Chain of operations using only public zipper API:
        // ((((A|B) & C) | D) & E) | F) & G) \ H
        let mut r = maps[0].clone();
        r.write_zipper().join_into(&maps[1].read_zipper());       // A | B
        r.write_zipper().meet_into(&maps[2].read_zipper(), true); // & C
        r.write_zipper().join_into(&maps[3].read_zipper());       // | D
        r.write_zipper().meet_into(&maps[4].read_zipper(), true); // & E
        r.write_zipper().join_into(&maps[5].read_zipper());       // | F
        r.write_zipper().meet_into(&maps[6].read_zipper(), true); // & G
        r.write_zipper().subtract_into(&maps[7].read_zipper(), true); // \ H

        // Sanity check: result should be non-empty.
        let mut rz = r.read_zipper();
        let mut count = 0;
        use crate::zipper::ZipperIteration;
        while rz.to_next_val() { count += 1; }
        assert!(count > 0);
    }

    #[test]
    fn write_zipper_restrict_focus_values_match_map() {
        let paths: &[&[u8]] = &[b"", b"k", b"k/", b"k/leaf", b"k/dangling",
            b"other", b"other/", b"other/dangling"];
        for dst_path in [b"".as_slice(), b"destination/deep"] {
            for src_path in [b"".as_slice(), b"source/deep"] {
                for dst_val in [false, true] {
                    for src_val in [false, true] {
                        for dst_branches in 0..4 {
                            for src_branches in 0..4 {
                                let mut dst_subtrie = PathMap::<bool>::new();
                                if dst_val { dst_subtrie.insert(b"", true); }
                                match dst_branches {
                                    1 => { dst_subtrie.insert(b"k/leaf", true); },
                                    2 => { dst_subtrie.create_path(b"k/dangling"); },
                                    3 => {
                                        dst_subtrie.insert(b"k/leaf", true);
                                        dst_subtrie.insert(b"other", false);
                                        dst_subtrie.create_path(b"other/dangling");
                                    },
                                    _ => {},
                                }
                                let mut src_subtrie = PathMap::<bool>::new();
                                // Presence, rather than the boolean's contents, validates every path.
                                if src_val { src_subtrie.insert(b"", false); }
                                match src_branches {
                                    1 => { src_subtrie.insert(b"k", false); },
                                    2 => { src_subtrie.insert(b"unmatched", true); },
                                    3 => { src_subtrie.create_path(b"k"); },
                                    _ => {},
                                }
                                let expected = dst_subtrie.restrict(&src_subtrie);
                                let unchanged = paths.iter().all(|path|
                                    dst_subtrie.val_at(path) == expected.val_at(path) &&
                                    dst_subtrie.path_exists_at(path) == expected.path_exists_at(path));
                                let expected_status = if expected.is_empty() {
                                    AlgebraicStatus::None
                                } else if unchanged {
                                    AlgebraicStatus::Identity
                                } else {
                                    AlgebraicStatus::Element
                                };
                                assert_eq!(crate::ring::Quantale::prestrict(&dst_subtrie, &src_subtrie).status(), expected_status);

                                let mut dst = PathMap::<bool>::new();
                                let mut src = PathMap::<bool>::new();
                                dst.write_zipper_at_path(dst_path).graft_map(dst_subtrie);
                                src.write_zipper_at_path(src_path).graft_map(src_subtrie);
                                if !dst_path.is_empty() { dst.insert(b"outside", false); }
                                let original_src = src.clone();
                                let mut wz = dst.write_zipper();
                                wz.descend_to(dst_path);
                                assert_eq!(wz.restrict(&src.read_zipper_at_path(src_path)), expected_status,
                                    "dst={dst_path:?}, src={src_path:?}, focus values={dst_val}/{src_val}, branches={dst_branches}/{src_branches}");
                                assert_eq!(wz.path(), dst_path);
                                let actual = wz.make_map();
                                assert!(actual.iter().eq(expected.iter()));
                                for path in paths.iter().filter(|path| !path.is_empty()) {
                                    assert_eq!(actual.path_exists_at(path), expected.path_exists_at(path));
                                }
                                drop(wz);
                                if !dst_path.is_empty() { assert_eq!(dst.val_at(b"outside"), Some(&false)); }
                                assert!(src.iter().eq(original_src.iter()));
                                assert_valid_trie(dst.root());
                            }
                        }
                    }
                }
            }
        }
    }

    /// Tests how `restrict` handles dangling path arguments (no values, just path structure)
    #[test]
    fn write_zipper_restrict_test2() {
        // Test 1: Restrict with dangling paths in both write and read zippers
        let mut btm: PathMap<()> = PathMap::new();
        btm.create_path(&[1, 255, 0]);
        btm.create_path(&[0, 255, 0]);
        btm.create_path(&[0, 255, 1]);
        btm.create_path(&[0, 200, 5]);
        let zh = btm.zipper_head();

        // Restrict [0] subtree to paths that exist in [1] subtree (all dangling)
        // NOTE: For now, it's values and not dangling paths that define which paths should be included,
        // but we'll likely revisit this when restrict becomes a meet policy
        let mut wz = zh.write_zipper_at_exclusive_path(&[0]).unwrap();
        let rz = zh.read_zipper_at_path(&[1]).unwrap();
        let alg_result = wz.restrict(&rz);
        assert_eq!(alg_result, AlgebraicStatus::None);
        drop(wz);
        drop(rz);
        drop(zh);

        // Test 2: restrict at leaf level with dangling paths
        // NOTE: Once again it's values and not dangling paths that inform restrict, but this will probably
        // be changed in the future
        let mut btm2: PathMap<()> = PathMap::new();
        btm2.create_path(&[0, 255, 0]);
        btm2.create_path(&[1, 255, 0]);
        let zh2 = btm2.zipper_head();

        let mut wz = zh2.write_zipper_at_exclusive_path(&[0, 255, 0]).unwrap();
        let rz = zh2.read_zipper_at_path(&[1, 255, 0]).unwrap();
        let alg_result = wz.restrict(&rz);
        assert_eq!(alg_result, AlgebraicStatus::None); // Both dangling
        drop(wz);
        drop(rz);
        drop(zh2);

        // Test 3: restrict where read zipper has no matching paths - should remove everything
        let mut btm3: PathMap<()> = PathMap::new();
        btm3.create_path(&[0, 255, 0]);
        btm3.create_path(&[0, 255, 1]);
        btm3.create_path(&[1, 200, 5]);
        let zh3 = btm3.zipper_head();

        let mut wz = zh3.write_zipper_at_exclusive_path(&[0]).unwrap();
        let rz = zh3.read_zipper_at_path(&[1]).unwrap();
        let alg_result = wz.restrict(&rz);
        assert_eq!(alg_result, AlgebraicStatus::None); // No matching structure
        zh3.cleanup_write_zipper(wz);
        drop(rz);
        drop(zh3);

        // All paths under [0] should be removed since [1] has no matching structure
        assert_eq!(btm3.path_exists_at(&[0, 255]), false);
        assert_eq!(btm3.path_exists_at(&[0]), false);
        assert_eq!(btm3.path_exists_at(&[1, 200, 5]), true);
        let rz = btm3.read_zipper();
        assert_eq!(rz.child_count(), 1);
        assert_eq!(rz.child_mask(), ByteMask::from(1));
    }

    #[test]
    fn write_zipper_movement_test() {
        let keys = ["romane", "romanus", "romulus", "rubens", "ruber", "rubicon", "rubicundus", "rom'i"];
        let mut map: PathMap<u64> = keys.iter().enumerate().map(|(i, k)| (k, i as u64)).collect();

        let mut wz = map.write_zipper_at_path(b"ro");
        assert_eq!(wz.child_count(), 1);
        wz.descend_to(b"manus");
        assert!(wz.path_exists());
        assert_eq!(wz.path(), b"manus");
        assert_eq!(wz.child_count(), 0);
        wz.reset();
        assert_eq!(wz.path(), b"");
        assert_eq!(wz.child_count(), 1);
        wz.descend_to(b"mulus");
        assert!(wz.path_exists());
        assert_eq!(wz.path(), b"mulus");
        assert_eq!(wz.child_count(), 0);
        assert!(wz.ascend_until() > 0);
        assert_eq!(wz.path(), b"m");
        assert_eq!(wz.child_count(), 3);

        //Make sure we can't ascend above the zipper's root with ascend_until
        assert!(wz.ascend_until() > 0);
        assert_eq!(wz.path(), b"");
        assert_eq!(wz.ascend_until(), 0);

        //Test step-wise `ascend`
        wz.descend_to(b"manus");
        assert_eq!(wz.path(), b"manus");
        assert_eq!(wz.ascend(1), 1);
        assert_eq!(wz.path(), b"manu");
        assert!(wz.ascend(5) < 5);
        assert_eq!(wz.path(), b"");
        assert_eq!(wz.at_root(), true);
        wz.descend_to(b"mane");
        assert_eq!(wz.path(), b"mane");
        assert_eq!(wz.ascend(3), 3);
        assert_eq!(wz.path(), b"m");
        assert_eq!(wz.child_count(), 3);
    }

    #[test]
    fn write_zipper_compound_join_test() {
        let mut map = PathMap::<u64>::new();

        let b_keys = ["alligator", "giraffe", "gazelle", "gadfly"];
        let b: PathMap<u64> = b_keys.iter().enumerate().map(|(i, k)| (k, i as u64)).collect();

        let mut wz = map.write_zipper();
        let mut rz = b.read_zipper();
        rz.descend_to(b"alli");
        wz.graft(&rz);
        rz.reset();
        assert_eq!(wz.join_into(&rz), AlgebraicStatus::Element);
        drop(wz);

        assert_eq!(map.val_count(), 5);
        let values: Vec<String> = map.iter().map(|(path, _)| String::from_utf8_lossy(&path[..]).to_string()).collect();
        assert_eq!(values, vec!["alligator", "gadfly", "gator", "gazelle", "giraffe"]);
    }

    #[test]
    fn write_zipper_remove_branches_test() {
        let keys = ["arrow", "bow", "cannon", "roman", "romane", "romanus", "romulus", "rubens", "ruber", "rubicon", "rubicundus", "rom'i",
            "abcdefghijklmnopqrstuvwxyz"];
        let mut map: PathMap<i32> = keys.iter().enumerate().map(|(i, k)| (k, i as i32)).collect();

        let mut wz = map.write_zipper_at_path(b"roman");
        wz.remove_branches(true);
        drop(wz);

        //Test that the original keys were left alone, above the graft point
        assert_eq!(map.val_at(b"arrow").unwrap(), &0);
        assert_eq!(map.val_at(b"bow").unwrap(), &1);
        assert_eq!(map.val_at(b"cannon").unwrap(), &2);
        assert_eq!(map.val_at(b"rom'i").unwrap(), &11);

        //Test that the value is ok
        assert_eq!(map.val_at(b"roman").unwrap(), &3);

        //Test that the pruned keys are gone
        assert_eq!(map.val_at(b"romane"), None);
        assert_eq!(map.val_at(b"romanus"), None);

        let mut wz = map.write_zipper();
        wz.descend_to(b"ro");
        assert!(wz.path_exists());
        wz.remove_branches(true);
        assert!(!wz.path_exists());
        drop(wz);

        let mut wz = map.write_zipper();
        wz.descend_to(b"abcdefghijklmnopq");
        assert!(wz.path_exists());
        assert_eq!(wz.path(), b"abcdefghijklmnopq");
        wz.remove_branches(true);
        assert!(!wz.path_exists());
        assert_eq!(wz.path(), b"abcdefghijklmnopq");
        drop(wz);

        assert!(!map.path_exists_at(b"abcdefghijklmnopq"));
        assert!(!map.path_exists_at(b"abc"));
    }

    #[test]
    fn write_zipper_drop_head_test1() {
        let keys = [
            "123:abc:Bob",
            "123:def:Jim",
            "123:ghi:Pam",
            "123:jkl:Sue",
            "123:dog:Bob:Fido",
            "123:cat:Jim:Felix",
            "123:dog:Pam:Bandit",
            "123:owl:Sue:Cornelius"];
        let mut map: PathMap<u64> = keys.iter().enumerate().map(|(i, k)| (k, i as u64)).collect();
        let mut wz = map.write_zipper_at_path(b"123:");

        wz.join_k_path_into(4, true);
        drop(wz);

        let ref_keys: Vec<&[u8]> = vec![
            b"123:Bob",
            b"123:Bob:Fido",
            b"123:Jim",
            b"123:Jim:Felix",
            b"123:Pam",
            b"123:Pam:Bandit",
            b"123:Sue",
            b"123:Sue:Cornelius"];
        assert_eq!(map.iter().map(|(k, _v)| k).collect::<Vec<Vec<u8>>>(), ref_keys);
    }

    #[test]
    fn write_zipper_drop_head_long_key_test1() {

        //A single long key
        let key = b"12345678901234567890123456789012345678901234567890";
        let mut map = PathMap::<u64>::new();
        map.set_val_at(key, 42);
        for i in 0..key.len() {
            assert_eq!(map.val_at(&key[i..]), Some(&42));
            let mut wz = map.write_zipper();
            wz.join_k_path_into(1, true);
        }

        //A slightly more complicated tree
        let keys: Vec<&[u8]> = vec![
            b"12345678901234567890123456789012345678901234567890",
            b"12345ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrs",
            b"1234567890FGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrs",
            b"123456789012345KLMNOPQRSTUVWXYZabcdefghijklmnopqrs",
            b"12345678901234567890PQRSTUVWXYZabcdefghijklmnopqrs",
            b"1234567890123456789012345UVWXYZabcdefghijklmnopqrs",
            b"123456789012345678901234567890Zabcdefghijklmnopqrs",
            b"12345678901234567890123456789012345efghijklmnopqrs",
            b"1234567890123456789012345678901234567890jklmnopqrs",
            b"123456789012345678901234567890123456789012345opqrs", ];
        let mut map: PathMap<u64> = keys.iter().enumerate().map(|(i, k)| (k, i as u64)).collect();
        for i in 0..keys[0].len() {
            assert_eq!(map.val_at(&keys[0][i..]), Some(&0));
            if i < 45 {
                assert_eq!(map.val_at(&keys[9][i..]), Some(&9));
            }
            if i > 10 {
                assert_eq!(map.val_count(), 11-(i/5));
            }
            let mut wz = map.write_zipper();
            wz.join_k_path_into(1, true);
        }
    }

    #[test]
    fn write_zipper_drop_head_test2() {
        let keys: Vec<Vec<u8>> = vec![
            vec![1, 2, 4, 65, 2, 42, 237, 3, 1, 173, 165, 3, 16, 200, 213, 4, 0, 166, 47, 81, 4, 0, 167, 216, 181, 4, 6, 125, 178, 225, 4, 6, 142, 119, 117, 4, 64, 232, 214, 129, 4, 65, 128, 13, 13, 4, 65, 144],
            vec![1, 2, 4, 69, 2, 13, 183],
        ];
        let mut map: PathMap<u64> = keys.iter().enumerate().map(|(i, k)| (k, i as u64)).collect();
        let mut wz = map.write_zipper_at_path(&[1]);
        wz.join_k_path_into(3, true);
        drop(wz);

        assert_eq!(map.val_at(&vec![1, 2, 42, 237, 3, 1, 173, 165, 3, 16, 200, 213, 4, 0, 166, 47, 81, 4, 0, 167, 216, 181, 4, 6, 125, 178, 225, 4, 6, 142, 119, 117, 4, 64, 232, 214, 129, 4, 65, 128, 13, 13, 4, 65, 144]), Some(&0));
        assert_eq!(map.val_at(&vec![1, 2, 13, 183]), Some(&1));
        assert_eq!(map.val_count(), 2);

        let mut map: PathMap<u64> = keys.iter().enumerate().map(|(i, k)| (k, i as u64)).collect();
        let mut wz = map.write_zipper_at_path(&[1]);
        wz.join_k_path_into(27, true);
        drop(wz);

        assert_eq!(map.val_at(&vec![1, 178, 225, 4, 6, 142, 119, 117, 4, 64, 232, 214, 129, 4, 65, 128, 13, 13, 4, 65, 144]), Some(&0));
        assert_eq!(map.val_count(), 1);
    }

    #[test]
    fn write_zipper_drop_head_test3() {
        let keys = [[0, 0], [0, 1], [1, 0], [1, 1]];
        let mut map: PathMap<()> = keys.iter().map(|k| (k, ())).collect();
        let mut wz = map.write_zipper();

        wz.join_k_path_into(1, true);
        assert_eq!(wz.val_count(), 2);

        let keys = [
            [194, 11, 87, 194, 3, 165],
            [194, 11, 87, 194, 8, 218],
            [194, 11, 87, 194, 10, 156],
            [194, 11, 87, 194, 13, 138],
            [194, 11, 87, 194, 21, 128],
            [194, 11, 87, 194, 21, 132],
            [194, 17, 239, 194, 3, 165],
            [194, 17, 239, 194, 8, 218],
            [194, 17, 239, 194, 10, 156],
            [194, 17, 239, 194, 13, 138],
            [194, 17, 239, 194, 21, 128],
            [194, 17, 239, 194, 21, 132],
        ];

        let mut b: PathMap<()> = keys.iter().map(|k| (k, ())).collect();
        let mut wz = b.write_zipper();

        wz.join_k_path_into(3, true);
        assert_eq!(wz.val_count(), 6);
    }

    #[test]
    fn write_zipper_drop_head_test4() {
        let paths = [
            vec![0, 1, 0, 1, 2, 1, 6, 1, 8, 1, 12, 1, 16],
            vec![0, 1, 1, 1, 0, 2, 16, 224, 3, 0, 240, 0],
            vec![0, 1, 1, 1, 0, 3, 2, 255, 208, 4, 0, 255],
            vec![0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
            vec![0, 1, 1, 1, 2, 1, 4, 1, 12, 1, 40, 1, 116],
            vec![0, 1, 2, 1, 0, 1, 0, 2, 0, 128, 1, 0, 2, 1],
            vec![0, 1, 2, 1, 10, 1, 11, 1, 100, 2, 3, 233, 2],
            vec![0, 1, 3, 1, 21, 1, 22, 1, 23, 1, 24, 1, 25],
        ];
        let mut map: PathMap<()> = paths.iter().map(|k| (k, ())).collect();

        let mut wz = map.write_zipper();
        wz.descend_to([0, 1]);
        wz.join_k_path_into(1, true);
        assert_eq!(wz.val_count(), 8);
    }

    #[test]
    fn write_zipper_drop_head_test5() {
        let paths = [
            vec![193, 191, 193, 193, 191],
            vec![193, 191, 193, 194, 12, 28],
            vec![193, 191, 193, 194, 18, 9],
            vec![193, 191, 194, 193, 191],
            vec![193, 191, 194, 194, 12, 28],
            vec![193, 191, 194, 194, 15, 47],
            vec![193, 191, 194, 194, 18, 9],
        ];
        let mut map: PathMap<()> = paths.iter().map(|k| (k, ())).collect();

        let mut wz = map.write_zipper();
        wz.descend_to([193, 191]);
        wz.join_k_path_into(1, true);
        assert_eq!(wz.val_count(), 4);
    }

    /// Test pruning (or not pruning) behavior of `drop_head`
    #[test]
    fn write_zipper_drop_head_test6() {
        let paths = [
            vec![193, 191, 193, 193, 191],
            vec![193, 191, 193, 194, 12, 28],
            vec![193, 191, 193, 194, 18, 9],
            vec![193, 191, 194, 193, 191],
            vec![193, 191, 194, 194, 12, 28],
            vec![193, 191, 194, 194, 15, 47],
            vec![193, 191, 194, 194, 18, 9],
        ];

        // Values exactly four bytes below the focus collapse to its value, with no branches.
        // A nonempty focus must survive both pruning modes.
        for prune in [false, true] {
            let mut map: PathMap<()> = paths.iter().map(|k| (k, ())).collect();
            let mut wz = map.write_zipper();
            wz.descend_to([193, 191]);
            assert!(wz.join_k_path_into(4, prune));
            assert_eq!(wz.val(), Some(&()));
            assert_eq!(wz.val_count(), 1);
            assert_eq!(wz.child_count(), 0);
            assert!(wz.path_exists());
            drop(wz);
            assert_eq!(map.val_at([193, 191]), Some(&()));
            assert_valid_trie(map.root());
        }
    }

    #[test]
    fn write_zipper_join_k_path_focus_values() {
        #[derive(Clone, Debug, PartialEq, Eq)]
        struct Flags(u64);
        impl Lattice for Flags {
            fn pjoin(&self, other: &Self) -> AlgebraicResult<Self> {
                AlgebraicResult::Element(Flags(self.0 | other.0))
            }
            fn pmeet(&self, other: &Self) -> AlgebraicResult<Self> {
                AlgebraicResult::Element(Flags(self.0 & other.0))
            }
        }
        let entries: &[(&[u8], u64)] = &[
            (b"", 128), (b"a", 64), (b"ab", 1), (b"cd", 2), (b"ef", 4),
            (b"abx", 8), (b"cdx", 16), (b"long", 32),
        ];
        for focus in [b"".as_slice(), b"focus/deep"] {
            for shared in [false, true] {
                for prune in [false, true] {
                    for k in [0, 1, 2, 3, 4, 5, usize::MAX] {
                        let mut map = PathMap::new();
                        let mut expected = PathMap::new();
                        for &(path, flags) in entries {
                            map.insert([focus, path].concat(), Flags(flags));
                            if path.len() >= k {
                                let suffix = &path[k..];
                                let joined = expected.val_at(suffix).map_or(flags, |v: &Flags| v.0 | flags);
                                expected.insert(suffix, Flags(joined));
                            }
                        }
                        if !focus.is_empty() { map.insert(b"outside", Flags(256)); }
                        let original = shared.then(|| map.clone());
                        let mut wz = map.write_zipper();
                        wz.descend_to(focus);
                        assert_eq!(wz.join_k_path_into(k, prune), !expected.is_empty());
                        assert_eq!(wz.path(), focus);
                        assert!(wz.make_map().iter().eq(expected.iter()),
                            "focus={focus:?}, shared={shared}, prune={prune}, k={k}");
                        if k == 2 { assert_eq!(wz.val(), Some(&Flags(7))); }
                        if k == 4 { assert_eq!(wz.val(), Some(&Flags(32))); }
                        drop(wz);
                        if !focus.is_empty() {
                            assert_eq!(map.val_at(b"outside"), Some(&Flags(256)));
                            assert_eq!(map.path_exists_at(focus), !expected.is_empty() || !prune);
                        }
                        if let Some(original) = original {
                            for &(path, flags) in entries {
                                assert_eq!(original.val_at([focus, path].concat()), Some(&Flags(flags)));
                            }
                        }
                        assert_valid_trie(map.root());
                    }
                }
            }
        }

        // A single moved value replaces an existing focus value, even when the new value is false.
        for focus in [b"".as_slice(), b"focus"] {
            let mut map = PathMap::new();
            map.insert(focus, true);
            map.insert([focus, b"child"].concat(), false);
            let mut wz = map.write_zipper_at_path(focus);
            assert!(wz.join_k_path_into(5, true));
            assert_eq!(wz.val(), Some(&false));
            assert_eq!(wz.child_count(), 0);
        }
        // Positive depths clear a focus-only value, an empty focus, and a dangling focus.
        for focus in [b"".as_slice(), b"tip", b"missing"] {
            for valued in [false, true] {
                for prune in [false, true] {
                    let mut map = PathMap::<bool>::new();
                    if valued { map.insert(focus, true); }
                    else if focus == b"tip" { map.create_path(focus); }
                    let mut wz = map.write_zipper();
                    wz.descend_to(focus);
                    assert!(!wz.join_k_path_into(1, prune));
                    assert_eq!(wz.val(), None);
                    assert_eq!(wz.child_count(), 0);
                }
            }
        }
    }

    /// Calling join_k_path_into(0) is an identity. But passing `prune = true` should still prune an already
    /// dangling focus. Exercise the public zipper API against empty, singleton, dense, focused, off-trie,
    /// and dangling cases so this property does not depend on a particular internal node representation.
    #[test]
    fn write_zipper_join_k_path_zero() {
        fn assert_join_k_path_zero_behavior(source: PathMap<u64>, focus: &[u8], observed_paths: &[&[u8]])
        {
            for prune in [false, true] {
                let mut expected = source.clone();
                let expected_status = {
                    let mut zipper = expected.write_zipper();
                    zipper.descend_to(focus);
                    let nonempty = zipper.is_val() || zipper.child_count() != 0;
                    let focus_is_dangling = zipper.path_exists() && !zipper.is_val() && zipper.child_count() == 0;
                    if prune && focus_is_dangling {
                        zipper.prune_path();
                    }
                    nonempty
                };

                let mut map = source.clone();
                let actual_status = {
                    let mut zipper = map.write_zipper();
                    zipper.descend_to(focus);
                    zipper.join_k_path_into(0, prune)
                };

                assert_eq!(actual_status, expected_status, "join_k_path_into(0, prune = {prune}) status");
                assert_map_unchanged(&expected, &map, observed_paths);
            }
        }

        // Empty maps and a root value have no downstream continuation.
        assert_join_k_path_zero_behavior(PathMap::<u64>::new(), b"", &[b"".as_slice()]);
        let mut root_value = PathMap::<u64>::new();
        root_value.write_zipper().set_val(1);
        assert_join_k_path_zero_behavior(root_value, b"", &[b"".as_slice()]);

        // A single compressed path uses the sparse representation; several distinct first bytes
        // exercise the dense representation.
        let mut singleton = PathMap::<u64>::new();
        singleton.set_val_at(b"ab", 1);
        assert_join_k_path_zero_behavior(singleton, b"", &[b"a", b"ab"]);
        let mut dense = PathMap::<u64>::new();
        for (key, value) in [(b"ax".as_slice(), 1), (b"by", 2), (b"cz", 3), (b"dw", 4)] {
            dense.set_val_at(key, value);
        }
        assert_join_k_path_zero_behavior(dense, b"", &[b"a", b"ax", b"b", b"by", b"c", b"cz", b"d", b"dw"]);

        // The focus's value and its onward branches must both remain intact; nor may an off-trie
        // focus alter an otherwise unrelated map.
        let mut focused = PathMap::<u64>::new();
        for (key, value) in [(b"p".as_slice(), 1), (b"pa", 2), (b"pbc", 3), (b"pbd", 4)] {
            focused.set_val_at(key, value);
        }
        assert_join_k_path_zero_behavior(focused.clone(), b"p", &[b"p", b"pa", b"pb", b"pbc", b"pbd"]);
        assert_join_k_path_zero_behavior(focused, b"missing", &[b"p", b"pa", b"pbc", b"pbd", b"missing"]);

        // A dangling path below the focus survives, but pruning a dangling focus itself is the
        // exception to zero-length identity: it is equivalent to `prune_path()`.
        let mut dangling = PathMap::<u64>::new();
        assert!(dangling.create_path(b"xyz"));
        assert_join_k_path_zero_behavior(dangling.clone(), b"", &[b"x", b"xy", b"xyz"]);
        assert_join_k_path_zero_behavior(dangling, b"xyz", &[b"x", b"xy", b"xyz"]);
    }

    /// Tests a code path where a single PairNode could represent the trie before the drop_head, but now can't
    #[test]
    fn write_zipper_drop_head_test7() {
        let mut map: PathMap<u64> = [
            (b"1ab".as_slice(), 1),
            (b"2ac".as_slice(), 2),
        ].into_iter().collect();
        assert!(map.write_zipper().join_k_path_into(1, true));
        assert_eq!(map.val_at(b"ab"), Some(&1));
        assert_eq!(map.val_at(b"ac"), Some(&2));
    }

    #[test]
    fn write_zipper_meet_k_path_into_test1() {
        let keys = [
            "123:abc:Bob",
            "123:abc:Jim",
            "123:abc:Pam",
            "123:abc:Sue",
            "123:def:Nan",
            "123:def:Mel",
            "123:def:Bob",
            "123:def:Sue"];
        let mut map: PathMap<()> = keys.iter().map(|k| (k, ())).collect();
        let mut wz = map.write_zipper_at_path(b"123:");

        assert!(wz.meet_k_path_into(4, true));

        assert_eq!(map.val_count(), 2);
        assert_eq!(map.get(b"123:Bob"), Some(&()));
        assert_eq!(map.get(b"123:Sue"), Some(&()));
    }

    #[test]
    fn write_zipper_meet_k_path_into_test2() {
        // keys := {foo, bar}.e0 \/ {foo, cux, baz}.e1 \/ {cux}.e2
        let keys = [
            b"123:foo:e0",
            b"123:foo:e1",
            b"123:bar:e0",
            b"123:cux:e1",
            b"123:cux:e2",
            b"123:baz:e1"].map(|e| e.as_slice());
        let mut map: PathMap<()> = PathMap::from_iter(keys);
        let mut wz = map.write_zipper_at_path(b"123:");

        // /\(keys <| {foo, bar}) == {e0}
        wz.restrict(&PathMap::from_iter([&b"foo"[..], &b"bar"[..]]).into_read_zipper(&[]));
        assert!(wz.meet_k_path_into(4, true));
        drop(wz);
        assert_eq!(map.val_count(), 1);
        assert_eq!(map.get(b"123:e0"), Some(&()));
    }

    #[test]
    fn write_zipper_meet_k_path_empty_removes_focus_value() {
        for focus in [b"".as_slice(), b"p".as_slice()] {
            for prune in [false, true] {
                let mut map = PathMap::<()>::new();
                map.set_val_at(focus, ());
                for suffix in [b"ax", b"by", b"cz"] {
                    let key = [focus, suffix.as_slice()].concat();
                    map.set_val_at(key, ());
                }
                let mut wz = map.write_zipper();
                wz.descend_to(focus);
                // The meet becomes empty before the last depth-one subtrie is consumed.
                assert!(!wz.meet_k_path_into(1, prune));
                assert_eq!(wz.path(), focus);
                assert!(!wz.is_val());
                assert_eq!(wz.child_count(), 0);
                assert_eq!(wz.path_exists(), focus.is_empty() || !prune);
                drop(wz);
                assert_eq!(map.val_count(), 0);
            }
        }
    }

    #[test]
    fn write_zipper_meet_k_path_edge_cases() {
        // Input and expected keys are relative to the target focus. Include value-only
        // results: they are nonempty even though they have no downstream branches.
        type Case = (&'static str, &'static [&'static [u8]], usize, &'static [&'static [u8]]);
        let cases: &[Case] = &[
            ("empty", &[], 1, &[]),
            ("leaf", &[b""], 1, &[]),
            ("depth exceeds all paths", &[b"", b"a", b"bc"], 3, &[]),
            ("single subtrie", &[b"", b"ab", b"abc"], 2, &[b"", b"c"]),
            ("value-only result", &[b"", b"a", b"b"], 1, &[b""]),
            ("focus value removed by nonempty meet", &[b"", b"ax", b"bx"], 1, &[b"x"]),
            ("only some depth-k roots have values", &[b"a", b"ax", b"bx"], 1, &[b"x"]),
            ("short paths do not participate", &[b"", b"a", b"bcx", b"dex"], 2, &[b"x"]),
            ("empty meet on final subtrie", &[b"", b"ax", b"by"], 1, &[]),
            ("zero depth empty", &[], 0, &[]),
            ("zero depth leaf", &[b""], 0, &[b""]),
            ("zero depth branches", &[b"", b"a", b"bc"], 0, &[b"", b"a", b"bc"]),
        ];
        for &(name, input, k, expected) in cases {
            for focus in [b"".as_slice(), b"p".as_slice()] {
                for prune in [false, true] {
                    let mut map = PathMap::<()>::new();
                    for key in input {
                        map.set_val_at([focus, key].concat(), ());
                    }
                    // A sibling must survive iteration and pruning at a non-root focus.
                    if !focus.is_empty() { map.set_val_at(b"sibling", ()); }
                    let mut wz = map.write_zipper();
                    wz.descend_to(focus);
                    let status = wz.meet_k_path_into(k, prune);
                    assert_eq!(status, !expected.is_empty(), "{name}, focus={focus:?}, prune={prune}");
                    assert_eq!(wz.path(), focus, "{name}");
                    drop(wz);
                    let mut expected_map = PathMap::<()>::new();
                    for key in expected {
                        expected_map.set_val_at([focus, key].concat(), ());
                    }
                    if !focus.is_empty() { expected_map.set_val_at(b"sibling", ()); }
                    assert_map_unchanged(&expected_map, &map, &[]);
                }
            }
        }
    }

    #[test]
    fn write_zipper_meet_k_path_dangling_focus() {
        for k in [0, 1, 10] {
            for prune in [false, true] {
                let mut map = PathMap::<()>::new();
                map.create_path(b"prefix/tip");
                map.set_val_at(b"sibling", ());
                let mut wz = map.write_zipper_at_path(b"prefix");
                wz.descend_to(b"/tip");
                assert!(!wz.meet_k_path_into(k, prune));
                assert_eq!(wz.path(), b"/tip");
                assert_eq!(wz.path_exists(), !prune);
                drop(wz);
                assert!(map.path_exists_at(b"prefix"), "zipper root must survive pruning");
                assert_eq!(map.val_at(b"sibling"), Some(&()));
                assert_eq!(map.val_count(), 1);
            }
        }
    }

    #[test]
    fn write_zipper_insert_prefix_test() {
        let keys = [
            "123:Bob:Fido",
            "123:Jim:Felix",
            "123:Pam:Bandit",
            "123:Sue:Cornelius"];
        let mut map: PathMap<u64> = keys.iter().enumerate().map(|(i, k)| (k, i as u64)).collect();
        let mut wz = map.write_zipper_at_path(b"123:");

        wz.insert_prefix(b"pet:");
        drop(wz);

        // let paths: Vec<String> = map.iter().map(|(k, _)| String::from_utf8_lossy(&k[..]).to_string()).collect();
        let ref_keys: Vec<&[u8]> = vec![
            b"123:pet:Bob:Fido",
            b"123:pet:Jim:Felix",
            b"123:pet:Pam:Bandit",
            b"123:pet:Sue:Cornelius"];
        assert_eq!(map.iter().map(|(k, _v)| k).collect::<Vec<Vec<u8>>>(), ref_keys);

        // Test that drop_head undoes insert_prefix
        let mut wz = map.write_zipper();
        wz.insert_prefix(b"people:");
        //let paths: Vec<String> = map.iter().map(|(k, _)| String::from_utf8_lossy(&k[..]).to_string()).collect();
        wz.join_k_path_into(b"people:".len(), true);
        drop(wz);

        assert_eq!(map.iter().map(|(k, _v)| k).collect::<Vec<Vec<u8>>>(), ref_keys);
    }

    /// A focus in the middle of a compressed key run must replace the old run,
    /// rather than retain it alongside the prefixed copy.
    #[test]
    fn write_zipper_insert_prefix_mid_key_replaces_old_downstream_path() {
        let mut map = PathMap::<()>::new();
        map.set_val_at(b"aaa", ());
        let mut wz = map.write_zipper();
        wz.descend_to(b"a");
        assert!(wz.insert_prefix(b"b"));
        drop(wz);
        assert_eq!(
            map.iter().map(|(k, _)| k).collect::<Vec<Vec<u8>>>(),
            vec![b"abaa".to_vec()]
        );
        assert!(map.get(b"aaa").is_none());
        let mut rz = map.read_zipper();
        rz.descend_to(b"aa");
        assert!(!rz.path_exists(), "stale key run must be gone");
        assert_valid_trie(map.root());

        // The compressed run can continue into a branch as well.
        let mut map = PathMap::<()>::new();
        map.set_val_at(b"abcd", ());
        map.set_val_at(b"abce", ());
        let mut wz = map.write_zipper();
        wz.descend_to(b"ab");
        assert!(wz.insert_prefix(b"X"));
        drop(wz);
        assert_eq!(
            map.iter().map(|(k, _)| k).collect::<Vec<Vec<u8>>>(),
            vec![b"abXcd".to_vec(), b"abXce".to_vec()]
        );
        assert_valid_trie(map.root());
    }

    #[test]
    fn write_zipper_insert_prefix_moves_focus_value() {
        let mut map = PathMap::<()>::new();
        for key in [b"a".as_slice(), b"ab", b"ac"] {
            map.set_val_at(key, ());
        }
        let mut wz = map.write_zipper();
        wz.descend_to(b"a");
        assert!(wz.insert_prefix(b"Z"));
        drop(wz);
        assert_eq!(
            map.iter().map(|(k, _)| k).collect::<Vec<Vec<u8>>>(),
            vec![b"aZ".to_vec(), b"aZb".to_vec(), b"aZc".to_vec()]
        );
        assert_valid_trie(map.root());
    }

    #[test]
    fn write_zipper_insert_prefix_value_only_and_round_trip() {
        for focus in [b"".as_slice(), b"a", b"a/deep/focus"] {
            for prefix in [b"".as_slice(), b"Z", b"long/prefix/"] {
                for branches in [false, true] {
                    let mut map = PathMap::<u64>::new();
                    map.set_val_at(focus, 7);
                    if branches {
                        map.set_val_at([focus, b"child"].concat(), 9);
                    }
                    if !focus.is_empty() { map.set_val_at(b"outside", 11); }
                    let before = map.clone();
                    let mut wz = map.write_zipper();
                    wz.descend_to(focus);
                    assert!(wz.insert_prefix(prefix));
                    assert_eq!(wz.path(), focus);
                    assert!(wz.path_exists());
                    assert_eq!(wz.val(), if prefix.is_empty() { Some(&7) } else { None });
                    let shifted = wz.make_map();
                    assert_eq!(shifted.val_at(prefix), Some(&7));
                    assert_eq!(shifted.val_at([prefix, b"child"].concat()), branches.then_some(&9));
                    assert_eq!(shifted.val_count(), if branches { 2 } else { 1 });
                    assert!(wz.join_k_path_into(prefix.len(), false));
                    assert_eq!(wz.path(), focus);
                    drop(wz);
                    assert_map_unchanged(&before, &map, &[]);
                    assert_valid_trie(map.root());
                }
            }
        }
    }

    #[test]
    fn write_zipper_insert_prefix_dangling_and_missing_focus() {
        for focus in [b"".as_slice(), b"a", b"long/dangling/path"] {
            for prefix in [b"".as_slice(), b"Z", b"long/prefix/"] {
                for exists in [false, true] {
                    if focus.is_empty() && !exists { continue; }
                    for root_len in [0, focus.len()] {
                        let mut map = PathMap::<u64>::new();
                        if !focus.is_empty() { map.set_val_at(b"outside", 11); }
                        if exists { map.create_path(focus); }
                        let mut expected = map.clone();
                        if exists { expected.create_path([focus, prefix].concat()); }

                        let mut wz = map.write_zipper_at_path(&focus[..root_len]);
                        wz.descend_to(&focus[root_len..]);
                        assert_eq!(wz.path_exists(), exists);
                        assert_eq!(wz.insert_prefix(prefix), exists,
                            "focus={focus:?}, prefix={prefix:?}, exists={exists}, root_len={root_len}");
                        assert_eq!(wz.path(), &focus[root_len..]);
                        assert_eq!(wz.path_exists(), exists);
                        assert_eq!(wz.val(), None);
                        drop(wz);
                        assert_eq!(all_locations(&map), all_locations(&expected));
                        assert_valid_trie(map.root());
                    }
                }
            }
        }
    }

    #[test]
    fn write_zipper_insert_prefix_empty_is_identity() {
        let mut map = PathMap::<u64>::new();
        map.set_val_at(b"ab", 1);
        map.set_val_at(b"ac", 2);
        let before = map.clone();
        assert!(map.write_zipper().insert_prefix(b""));
        assert_map_unchanged(&before, &map, &[]);
        let mut wz = map.write_zipper();
        wz.descend_to(b"a");
        assert!(wz.insert_prefix(b""));
        drop(wz);
        assert_map_unchanged(&before, &map, &[]);
        assert_valid_trie(map.root());
    }

    #[test]
    fn write_zipper_graft_over_single_line() {
        for src_key in [[0u8, 3u8], [0u8, 0u8]] {
            let mut dst = PathMap::<u64>::new();
            dst.set_val_at([0, 0], 1);
            let mut src = PathMap::<u64>::new();
            src.set_val_at(src_key, 8);
            let mut wz = dst.write_zipper_at_path(&[0]);
            let mut rz = src.read_zipper();
            rz.descend_to(&[0]);
            wz.graft(&rz);
            drop(wz);
            assert_eq!(
                dst.iter().map(|(k, _)| k).collect::<Vec<Vec<u8>>>(),
                vec![vec![0, src_key[1]]]
            );
            assert_eq!(dst.get([0, src_key[1]]), Some(&8));
            assert_valid_trie(dst.root());
        }
    }

    fn assert_insert_prefix_rewrite(mut keys: Vec<Vec<u8>>, focus: Vec<u8>, prefix: Vec<u8>) {
        keys.sort();
        keys.dedup();

        let mut map = PathMap::<()>::new();
        for key in &keys {
            map.set_val_at(key, ());
        }

        let mut expected: Vec<Vec<u8>> = keys
            .iter()
            .map(|key| {
                if key.starts_with(&focus) {
                    [&focus[..], &prefix[..], &key[focus.len()..]].concat()
                } else {
                    key.clone()
                }
            })
            .collect();
        expected.sort();

        let mut wz = map.write_zipper();
        wz.descend_to(&focus);
        wz.insert_prefix(&prefix);
        drop(wz);

        assert_eq!(
            map.iter().map(|(k, _)| k).collect::<Vec<Vec<u8>>>(),
            expected,
            "keys {keys:?}, focus {focus:?}, prefix {prefix:?}"
        );
        assert_valid_trie(map.root());
    }

    #[test]
    fn write_zipper_insert_prefix_randomized() {
        // Miri runs this same corpus generator with a small budget. This keeps
        // the test's behavior identical while completing comfortably quickly.
        #[cfg(miri)]
        const CASE_COUNT: usize = 20;
        #[cfg(not(miri))]
        const CASE_COUNT: usize = 2_000;

        use rand::prelude::*;

        let mut rng = StdRng::from_seed([42; 32]);
        for _ in 0..CASE_COUNT {
            let alphabet = rng.random_range(2..4u8);
            let mut keys: Vec<Vec<u8>> = (0..rng.random_range(1..7))
                .map(|_| {
                    let len = rng.random_range(0..=5usize);
                    (0..len)
                        .map(|_| b'a' + rng.random_range(0..alphabet))
                        .collect()
                })
                .collect();
            keys.sort();
            keys.dedup();

            let focus = {
                let key = &keys[rng.random_range(0..keys.len())];
                key[..rng.random_range(0..=key.len())].to_vec()
            };
            let prefix: Vec<u8> = (0..rng.random_range(1..=3usize))
                .map(|_| b'a' + rng.random_range(0..alphabet))
                .collect();
            assert_insert_prefix_rewrite(keys, focus, prefix);
        }
    }

    #[test]
    fn write_zipper_remove_prefix_test() {
        let keys = [
            "123:Bob.Fido",
            "123:Jim.Felix",
            "123:Pam.Bandit",
            "123:Sue.Cornelius"];

        //Test where we don't bottom-out the zipper
        let mut map: PathMap<u64> = keys.iter().enumerate().map(|(i, k)| (k, i as u64)).collect();
        let mut wz = map.write_zipper_at_path(b"123");

        wz.descend_to(b":Pam");
        assert_eq!(wz.remove_prefix(0), 0);
        assert_eq!(wz.path(), b":Pam");
        assert_eq!(wz.remove_prefix(4), 4);
        assert_eq!(wz.path(), b"");
        drop(wz);

        assert_eq!(map.val_count(), 1);
        assert_eq!(map.val_at(b"123.Bandit"), Some(&2));

        //Test where we *do* exactly bottom-out the zipper
        let mut map: PathMap<u64> = keys.iter().enumerate().map(|(i, k)| (k, i as u64)).collect();
        let mut wz = map.write_zipper_at_path(b"123:");

        wz.descend_to(b"Pam.");
        assert_eq!(wz.remove_prefix(4), 4);
        drop(wz);

        assert_eq!(map.val_count(), 1);
        assert_eq!(map.val_at(b"123:Bandit"), Some(&2));

        //Now test where we crash into the bottom of the zipper
        let mut map: PathMap<u64> = keys.iter().enumerate().map(|(i, k)| (k, i as u64)).collect();
        let mut wz = map.write_zipper_at_path(b"123:");

        wz.descend_to(b"Pam.");
        assert_eq!(wz.remove_prefix(9), 4);
        assert_eq!(wz.path(), b"");
        assert_eq!(wz.remove_prefix(9), 0);
        drop(wz);

        assert_eq!(map.val_count(), 1);
        assert_eq!(map.val_at(b"123:Bandit"), Some(&2));
    }

    #[test]
    fn write_zipper_remove_prefix_focus_values() {
        for (origin, n, target, ascended) in [
            (b"".as_slice(), 0, b"abc".as_slice(), 0),
            (b"".as_slice(), 2, b"a".as_slice(), 2),
            (b"".as_slice(), 3, b"".as_slice(), 3),
            (b"".as_slice(), 9, b"".as_slice(), 3),
            (b"a".as_slice(), 9, b"a".as_slice(), 2),
        ] {
            for focus_val in [None, Some(77u64)] {
                for destination_val in [None, Some(11u64)] {
                    for branches in [false, true] {
                        let mut map = PathMap::<u64>::new();
                        map.create_path(b"abc");
                        map.set_val_at(b"outside", 99);
                        map.set_val_at(b"a/other", 22);
                        map.set_val_at(b"ab/sibling", 33);
                        if let Some(val) = destination_val { map.set_val_at(target, val); }
                        if let Some(val) = focus_val { map.set_val_at(b"abc", val); }
                        if branches { map.set_val_at(b"abc/child", 88); }

                        let mut expected = if n == 0 { map.clone() } else { PathMap::new() };
                        if n != 0 {
                            expected.create_path(target);
                            if let Some(val) = focus_val { expected.set_val_at(target, val); }
                            if branches { expected.set_val_at([target, b"/child"].concat(), 88); }
                            if !target.is_empty() { expected.set_val_at(b"outside", 99); }
                        }
                        let mut wz = map.write_zipper_at_path(origin);
                        wz.descend_to(&b"abc"[origin.len()..]);
                        let before_val = wz.val().copied();
                        assert_eq!(wz.remove_prefix(n), ascended);
                        assert_eq!(wz.path(), &target[origin.len()..]);
                        assert_eq!(wz.val().copied(), if n == 0 { before_val } else { focus_val },
                            "origin={origin:?}, n={n}, focus_val={focus_val:?}, destination_val={destination_val:?}, branches={branches}");
                        drop(wz);
                        assert_eq!(all_locations(&map), all_locations(&expected));
                        assert_valid_trie(map.root());
                    }
                }
            }
        }
    }

    #[test]
    fn write_zipper_remove_prefix_focus_value_replaces_map_root() {
        let mut map = PathMap::<u64>::new();
        map.set_val_at(b"", 11);
        map.set_val_at(b"abc", 77);
        map.set_val_at(b"abc/child", 88);
        map.set_val_at(b"other", 99);
        let mut wz = map.write_zipper();
        wz.descend_to(b"abc");
        assert_eq!(wz.remove_prefix(3), 3);
        assert_eq!(wz.path(), b"");
        assert_eq!(wz.val(), Some(&77));
        assert_eq!(wz.remove_prefix(5), 0);
        assert_eq!(wz.val(), Some(&77));
        drop(wz);
        assert_eq!(map.val_at(b""), Some(&77));
        assert_eq!(map.val_at(b"/child"), Some(&88));
        assert_eq!(map.val_count(), 2);
        assert!(!map.path_exists_at(b"abc"));
        assert!(!map.path_exists_at(b"other"));
        assert_valid_trie(map.root());
    }

    #[test]
    fn write_zipper_map_test() {
        let keys = ["arrow", "bow", "cannon", "roman", "romane", "romanus", "romulus", "rubens", "ruber", "rubicon", "rubicundus", "rom'i"];
        let mut map: PathMap<u64> = keys.iter().enumerate().map(|(i, k)| (k, i as u64)).collect();

        let mut wr = map.write_zipper();
        wr.descend_to(b"rom");
        let sub_map = wr.take_map(true).unwrap();
        drop(wr);

        let sub_map_keys: Vec<String> = sub_map.iter().map(|(k, _v)| String::from_utf8_lossy(&k).to_string()).collect();
        assert_eq!(sub_map_keys, ["'i", "an", "ane", "anus", "ulus"]);
        let map_keys: Vec<String> = map.iter().map(|(k, _v)| String::from_utf8_lossy(&k).to_string()).collect();
        assert_eq!(map_keys, ["arrow", "bow", "cannon", "rubens", "ruber", "rubicon", "rubicundus"]);

        let mut wr = map.write_zipper();
        wr.descend_to(b"c");
        wr.join_map_into(sub_map);
        drop(wr);

        let map_keys: Vec<String> = map.iter().map(|(k, _v)| String::from_utf8_lossy(&k).to_string()).collect();
        assert_eq!(map_keys, ["arrow", "bow", "c'i", "can", "cane", "cannon", "canus", "culus", "rubens", "ruber", "rubicon", "rubicundus"]);
    }

    #[test]
    fn write_zipper_mask_children_and_values() {
        let keys = ["arrow", "bow", "cannon", "roman", "romane", "romanus", "romulus", "rubens", "ruber", "rubicon", "rubicundus", "rom'i",
            "abcdefghijklmnopqrstuvwxyz"];
        let mut map: PathMap<i32> = keys.iter().enumerate().map(|(i, k)| (k, i as i32)).collect();

        let mut wr = map.write_zipper();

        let mut m = [0, 0, 0, 0];
        for b in "abc".bytes() { m[((b & 0b11000000) >> 6) as usize] |= 1u64 << (b & 0b00111111); }
        wr.remove_unmasked_branches(m.into(), true);
        drop(wr);

        let result = map.iter().map(|(k, _v)| String::from_utf8_lossy(&k).to_string()).collect::<Vec<_>>();

        assert_eq!(result, ["abcdefghijklmnopqrstuvwxyz", "arrow", "bow", "cannon"]);
    }

    #[test]
    fn write_zipper_mask_children_and_values_at_path() {
        let keys = [
            "123:abc:Bob",
            "123:def:Jim",
            "123:ghi:Pam",
            "123:jkl:Sue",
            "123:dog:Bob:Fido",
            "123:cat:Jim:Felix",
            "123:dog:Pam:Bandit",
            "123:owl:Sue:Cornelius"];
        let mut map: PathMap<u64> = keys.iter().enumerate().map(|(i, k)| (k, i as u64)).collect();

        let mut wr = map.write_zipper();
        wr.descend_to("123:".as_bytes());
        // println!("{:?}", wr.child_mask());

        let mut m = [0, 0, 0, 0];
        for b in "dco".bytes() { m[((b & 0b11000000) >> 6) as usize] |= 1u64 << (b & 0b00111111); }
        wr.remove_unmasked_branches(m.into(), true);
        m = [0, 0, 0, 0];
        wr.descend_to("d".as_bytes());
        for b in "o".bytes() { m[((b & 0b11000000) >> 6) as usize] |= 1u64 << (b & 0b00111111); }
        wr.remove_unmasked_branches(m.into(), true);
        drop(wr);

        let result = map.iter().map(|(k, _v)| String::from_utf8_lossy(&k).to_string()).collect::<Vec<_>>();
        assert_eq!(result, [
            "123:cat:Jim:Felix",
            "123:dog:Bob:Fido",
            "123:dog:Pam:Bandit",
            "123:owl:Sue:Cornelius"]);

        let keys = [
            "a1",
            "a2",
            "a1a",
            "a1b",
            "a1a1",
            "a1a2",
            "a1a1a",
            "a1a1b"];
        let mut map: PathMap<u64> = keys.iter().enumerate().map(|(i, k)| (k, i as u64)).collect();
        let mut wr = map.write_zipper_at_path(b"a1");
        // println!("{:?}", wr.child_mask());

        m = [0, 0, 0, 0];
        for b in "b".bytes() { m[((b & 0b11000000) >> 6) as usize] |= 1u64 << (b & 0b00111111); }
        wr.remove_unmasked_branches(m.into(), true);
        drop(wr);

        let result = map.iter().map(|(k, _v)| String::from_utf8_lossy(&k).to_string()).collect::<Vec<_>>();
        assert_eq!(result, [
            "a1",
            "a1b",
            "a2"]);
    }

    #[test]
    fn write_zipper_remove_unmask_branches() {
        let keys = ["Wilson", "Taft", "Roosevelt", "McKinley", "Cleveland", "Harrison", "Arthur", "Garfield"];
        let mut map: PathMap<u64> = keys.iter().enumerate().map(|(i, k)| (k, i as u64)).collect();

        let mut wr = map.write_zipper();
        wr.remove_unmasked_branches([0xFF, !(1<<(b'M'-64)), 0xFF, 0xFF].into(), true);
        //McKinley didn't make it
        wr.descend_to("McKinley");
        assert_eq!(wr.val(), None);

        wr.reset();
        wr.descend_to("Roos");
        assert_eq!(wr.path_exists(), true);
        wr.remove_unmasked_branches([0xFF, !(1<<(b'i'-64)), 0xFF, 0xFF].into(), true);
        //Missed Roosevelt
        wr.descend_to("evelt");
        assert_eq!(wr.val(), Some(&2));

        wr.reset();
        wr.descend_to("Garf");
        assert_eq!(wr.path_exists(), true);
        wr.remove_unmasked_branches([0xFF, !(1<<(b'i'-64)), 0xFF, 0xFF].into(), true);
        wr.descend_to("ield");
        //Garfield was removed
        assert_eq!(wr.val(), None);
    }

    #[test]
    fn write_zipper_test_remove_unmasked_branches_non_existent_path() {
        let mut map: PathMap<()> = PathMap::new();
        for key in [b"a".as_slice(), b"b", b"c"] {
            map.set_val_at(key, ());
        }

        let mut wz = map.write_zipper_at_path(b"a:x");
        wz.remove_unmasked_branches(ByteMask::EMPTY, false);
    }

    #[test]
    fn write_zipper_test_zipper_conversion() {
        let keys = [
            "123:dog:Bob:Fido",
            "123:cat:Jim:Felix",
            "123:dog:Pam:Bandit",
            "123:owl:Sue:Cornelius"];
        let mut map: PathMap<u64> = keys.iter().enumerate().map(|(i, k)| (k, i as u64)).collect();

        // Simplistic test where the WZ is untracker, created with a statically safe method
        let mut wz = map.write_zipper_at_path(b"12");
        assert_eq!(wz.path(), b"");
        wz.descend_to(b"3:");
        assert_eq!(wz.path(), b"3:");

        let mut rz = wz.into_read_zipper();
        assert_eq!(rz.path(), b"3:");
        rz.reset();
        rz.descend_to(b"3:dog:");
        assert_eq!(rz.path_exists(), true);
        assert_eq!(rz.child_count(), 2);
        drop(rz);

        // ZipperHead test, to make sure the tracker is doing the right thing when converted
        let zh = map.zipper_head();
        let mut wz = zh.write_zipper_at_exclusive_path(b"12").unwrap();
        assert_eq!(wz.path(), b"");
        wz.descend_to(b"3:");
        assert_eq!(wz.path(), b"3:");

        let mut rz = wz.into_read_zipper();
        assert_eq!(rz.path(), b"3:");
        rz.reset();
        rz.descend_to(b"3:dog:");
        assert_eq!(rz.path_exists(), true);
        assert_eq!(rz.child_count(), 2);

        assert!(zh.write_zipper_at_exclusive_path(b"1").is_err());
        assert!(zh.write_zipper_at_exclusive_path(b"12").is_err());
        assert!(zh.write_zipper_at_exclusive_path(b"123").is_err());

        let mut rz2 = zh.read_zipper_at_borrowed_path(b"1").unwrap();
        assert_eq!(rz2.path(), b"");
        rz2.descend_to(b"23:dog:");
        assert_eq!(rz2.path_exists(), true);
        assert_eq!(rz.child_count(), 2);

        let rz3 = zh.read_zipper_at_borrowed_path(b"123:").unwrap();
        assert_eq!(rz3.child_count(), 3);
    }

    #[test]
    fn write_zipper_join_results_test1() {
        let mut map = PathMap::<bool>::new();
        let head = map.zipper_head();

        // Empty \/-> Empty should be `None`
        let mut wz = head.write_zipper_at_exclusive_path(b"dst:").unwrap();
        let rz = head.read_zipper_at_path(b"src:").unwrap();
        assert_eq!(wz.join_into(&rz), AlgebraicStatus::None);
        drop(wz);
        drop(rz);

        // Something \/-> Empty should be `Element`
        let mut wz = head.write_zipper_at_exclusive_path(b"src:").unwrap();
        wz.descend_to_byte(b'A');
        wz.set_val(true);
        drop(wz);
        let mut wz = head.write_zipper_at_exclusive_path(b"dst:").unwrap();
        let rz = head.read_zipper_at_path(b"src:").unwrap();
        assert_eq!(wz.join_into(&rz), AlgebraicStatus::Element);
        assert_eq!(wz.join_into(&rz), AlgebraicStatus::Identity); //Subsequent call should be `Identity`
        drop(wz);
        drop(rz);

        // [A] \/-> [A] should be `Identity`
        let mut wz = head.write_zipper_at_exclusive_path(b"dst:").unwrap();
        let rz = head.read_zipper_at_path(b"src:").unwrap();
        assert_eq!(wz.join_into(&rz), AlgebraicStatus::Identity);
        drop(wz);
        drop(rz);

        // [A, B] \/-> [A] should be `Element`
        let mut wz = head.write_zipper_at_exclusive_path(b"src:").unwrap();
        wz.descend_to_byte(b'B');
        wz.set_val(true);
        drop(wz);
        let mut wz = head.write_zipper_at_exclusive_path(b"dst:").unwrap();
        let rz = head.read_zipper_at_path(b"src:").unwrap();
        assert_eq!(wz.join_into(&rz), AlgebraicStatus::Element);
        assert_eq!(wz.join_into(&rz), AlgebraicStatus::Identity); //Subsequent call should be `Identity`
        drop(wz);
        drop(rz);

        // [B] \/-> [A, B] should be `Identity`
        let mut wz = head.write_zipper_at_exclusive_path(b"src:").unwrap();
        wz.descend_to_byte(b'A');
        wz.remove_val(true);
        drop(wz);
        let mut wz = head.write_zipper_at_exclusive_path(b"dst:").unwrap();
        let rz = head.read_zipper_at_path(b"src:").unwrap();
        assert_eq!(wz.join_into(&rz), AlgebraicStatus::Identity);
        drop(wz);
        drop(rz);

        // [C, D] \/-> [A, B] should be `Element`
        let mut wz = head.write_zipper_at_exclusive_path(b"src:").unwrap();
        wz.remove_branches(true);
        wz.descend_to_byte(b'C');
        wz.set_val(true);
        wz.ascend_byte();
        wz.descend_to_byte(b'D');
        wz.set_val(true);
        drop(wz);
        let mut wz = head.write_zipper_at_exclusive_path(b"dst:").unwrap();
        let rz = head.read_zipper_at_path(b"src:").unwrap();
        assert_eq!(wz.join_into(&rz), AlgebraicStatus::Element);
        assert_eq!(wz.join_into(&rz), AlgebraicStatus::Identity); //Subsequent call should be `Identity`
        drop(wz);
        drop(rz);

        // [Carousel] \/-> [A, B, C, D] should be `Element`
        let mut wz = head.write_zipper_at_exclusive_path(b"src:").unwrap();
        wz.remove_branches(true);
        wz.descend_to(b"Carousel");
        wz.set_val(true);
        drop(wz);
        let mut wz = head.write_zipper_at_exclusive_path(b"dst:").unwrap();
        let rz = head.read_zipper_at_path(b"src:").unwrap();
        assert_eq!(wz.join_into(&rz), AlgebraicStatus::Element);
        assert_eq!(wz.join_into(&rz), AlgebraicStatus::Identity); //Subsequent call should be `Identity`
        drop(wz);
        drop(rz);

        // Empty \/-> Something should be `Identity`
        let mut wz = head.write_zipper_at_exclusive_path(b"src:").unwrap();
        wz.remove_branches(true);
        drop(wz);
        let mut wz = head.write_zipper_at_exclusive_path(b"dst:").unwrap();
        let rz = head.read_zipper_at_path(b"src:").unwrap();
        assert_eq!(wz.join_into(&rz), AlgebraicStatus::Identity);
        drop(wz);
        drop(rz);
    }

    /// Tests correctness of the `origin_path` for a WriteZipper off a map
    #[test]
    fn origin_path_test1() {
        let mut map = PathMap::<()>::new();
        let mut wz = map.write_zipper_at_path(b"This path can take you anywhere.  Just close your eyes...");

        assert_eq!(wz.path(), b"");
        assert_eq!(wz.origin_path(), b"This path can take you anywhere.  Just close your eyes...");
        wz.set_val(());

        wz.descend_to(b" and open your heart.");
        assert_eq!(wz.path(), b" and open your heart.");
        assert_eq!(wz.origin_path(), b"This path can take you anywhere.  Just close your eyes... and open your heart.");

        wz.set_val(());
        assert_eq!(wz.origin_path(), b"This path can take you anywhere.  Just close your eyes... and open your heart.");
    }

    /// Tests the origin_path for zippers created from a ZipperHead
    #[test]
    fn origin_path_test2() {
        let mut map = PathMap::<()>::new();
        map.set_val_at(b"You can do anything with Zombocom.  The only limit is yourself.", ());
        let zh = map.zipper_head();

        // Make sure ReadZippers off a ZipperHead have the right origin_path
        let mut rz = zh.read_zipper_at_borrowed_path(b"You can do anything with Zombocom.").unwrap();
        assert_eq!(rz.path(), b"");
        assert_eq!(rz.origin_path(), b"You can do anything with Zombocom.");
        rz.descend_to(b"  The only limit is yourself.");
        assert_eq!(rz.path(), b"  The only limit is yourself.");
        assert_eq!(rz.origin_path(), b"You can do anything with Zombocom.  The only limit is yourself.");

        // Make sure WriteZippers off a ZipperHead have the right origin_path
        let mut wz = zh.write_zipper_at_exclusive_path(b"This path can take you anywhere.  Just close your eyes...").unwrap();
        assert_eq!(wz.path(), b"");
        assert_eq!(wz.origin_path(), b"This path can take you anywhere.  Just close your eyes...");
        wz.set_val(());
        wz.descend_to(b" and open your heart.");
        assert_eq!(wz.path(), b" and open your heart.");
        assert_eq!(wz.origin_path(), b"This path can take you anywhere.  Just close your eyes... and open your heart.");
        wz.set_val(());
        assert_eq!(wz.is_val(), true);
        assert_eq!(wz.origin_path(), b"This path can take you anywhere.  Just close your eyes... and open your heart.");

        // Test forking a zipper from a WriteZipper and make sure it inherits the origin_path
        wz.ascend(6);
        assert_eq!(wz.is_val(), false);
        let mut rz = wz.fork_read_zipper().expect("focus path exists");
        assert_eq!(rz.path(), b"");
        assert_eq!(rz.origin_path(), b"This path can take you anywhere.  Just close your eyes... and open your ");
        assert_eq!(rz.is_val(), false);
        rz.descend_to(b"heart.");
        assert_eq!(wz.origin_path(), b"This path can take you anywhere.  Just close your eyes... and open your ");
        assert_eq!(rz.origin_path(), b"This path can take you anywhere.  Just close your eyes... and open your heart.");
        assert_eq!(rz.is_val(), true);
        drop(rz);
        wz.descend_to(b"heart.");
        assert_eq!(wz.is_val(), true);

        // Test converting a WriteZipper into a ReadZipper
        let mut rz = wz.into_read_zipper();
        assert_eq!(rz.is_val(), true);
        assert_eq!(rz.path(), b" and open your heart.");
        assert_eq!(rz.origin_path(), b"This path can take you anywhere.  Just close your eyes... and open your heart.");
        rz.ascend(6);
        assert_eq!(rz.path(), b" and open your ");
        assert_eq!(rz.origin_path(), b"This path can take you anywhere.  Just close your eyes... and open your ");
        assert_eq!(rz.is_val(), false);
        rz.reset();
        assert_eq!(rz.path(), b"");
        assert_eq!(rz.origin_path(), b"This path can take you anywhere.  Just close your eyes...");
        assert_eq!(rz.is_val(), true);
    }

    #[test]
    fn write_zipper_prune_path_test1() {
        let mut map = PathMap::<()>::new();
        map.set_val_at([196, 34, 48, 48, 34, 2, 193, 44, 3, 195, 118, 97, 108, 192, 192, 2, 193, 44, 3, 202, 115, 119, 97, 112, 101, 100, 45, 118, 97, 108, 3, 195, 118, 97, 108, 128, 129, 3, 195, 118, 97, 108, 129, 128], ());
        map.set_val_at([196, 34, 48, 49, 34, 2, 193, 44, 3, 195, 118, 97, 108, 192, 192, 2, 193, 44, 3, 196, 112, 97, 105, 114, 128, 129], ());
        let mut wz = map.write_zipper();

        //Sanity checking
        wz.descend_to([196, 34, 48, 48, 34, 2, 193, 44, 3, 195, 118, 97, 108, 192, 192, 2, 193, 44, 3, 202, 115, 119, 97, 112, 101, 100, 45, 118, 97, 108, 3, 195, 118, 97, 108, 128, 129, 3, 195, 118, 97, 108, 129, 128]);
        assert_eq!(wz.is_val(), true);
        assert_eq!(wz.path_exists(), true);

        //Now delete one of the paths
        wz.remove_val(true); //This remove should already perform a prune
        assert_eq!(wz.is_val(), false);
        assert_eq!(wz.path_exists(), false);

        //Validate that it pruned up to the shared branching point
        wz.move_to_path([196, 34, 48,]);
        assert_eq!(wz.is_val(), false);
        assert_eq!(wz.path_exists(), true);
        assert_eq!(wz.child_count(), 1);
        assert_eq!(wz.child_mask(), ByteMask::from(49));

        //Move back to the deleted branch
        wz.move_to_path([196, 34, 48, 48, 34, 2, 193, 44, 3, 195, 118, 97, 108, 192, 192, 2, 193, 44, 3, 202, 115, 119, 97, 112, 101, 100, 45, 118, 97, 108, 3, 195, 118, 97, 108, 128, 129, 3, 195, 118, 97, 108, 129, 128]);
        assert_eq!(wz.is_val(), false);
        assert_eq!(wz.path_exists(), false);

        //Now run `prune_path`.  This `prune_path` should do nothing
        wz.z.prune_path();
        drop(wz);

        //Now we should still see the branch we didn't prune
        assert_eq!(map.val_count(), 1);
        let mut rz = map.read_zipper();
        rz.descend_to([196, 34, 48, 49, 34, 2, 193, 44, 3, 195, 118, 97, 108, 192, 192, 2, 193, 44, 3, 196, 112, 97, 105, 114, 128, 129]);
        assert_eq!(rz.is_val(), true);
        assert_eq!(rz.path_exists(), true);
        rz.move_to_path([196, 34, 48,]);
        assert_eq!(rz.is_val(), false);
        assert_eq!(rz.path_exists(), true);
        assert_eq!(rz.child_count(), 1);
        assert_eq!(rz.child_mask(), ByteMask::from(49));
    }

    /// This test exercises removing values to create dangling paths, with an emphasis on pair nodes
    #[test]
    fn write_zipper_prune_path_test2() {
        let mut map = PathMap::<()>::new();
        map.set_val_at([0], ());
        map.set_val_at([0, 0, 0], ());
        map.set_val_at([0, 0, 1, 0, 0], ());
        let mut wz = map.write_zipper();
        wz.descend_to([0, 0, 1, 0, 0]);

        //Remove a value from a path within a pair node
        assert_eq!(wz.path_exists(), true);
        assert_eq!(wz.remove_val(false), Some(()));
        assert_eq!(wz.remove_val(false), None);
        assert_eq!(wz.path_exists(), true);
        assert_eq!(wz.prune_path(), 3);
        assert_eq!(wz.path(), &[0, 0, 1, 0, 0]);
        assert_eq!(wz.path_exists(), false);
        assert_eq!(wz.set_val(()), None);
        assert_eq!(wz.remove_val(false), Some(()));
        assert_eq!(wz.path_exists(), true);

        //Now re-add the value again at the now-dangling path
        assert_eq!(wz.set_val(()), None);
        assert_eq!(wz.path_exists(), true);
        assert_eq!(wz.remove_val(false), Some(()));
        assert_eq!(wz.val(), None);
        assert_eq!(wz.path_exists(), true);

        //Now try adding more stuff downstream of the dangling path
        wz.descend_to([2, 3, 4]);
        assert_eq!(wz.path_exists(), false);
        assert_eq!(wz.path(), &[0, 0, 1, 0, 0, 2, 3, 4]);
        assert_eq!(wz.path_exists(), false);
        assert_eq!(wz.set_val(()), None);
        assert_eq!(wz.path_exists(), true);
        assert_eq!(wz.val(), Some(&()));
        assert_eq!(wz.remove_val(false), Some(()));
        assert_eq!(wz.val(), None);
        assert_eq!(wz.path_exists(), true);
        assert_eq!(wz.path(), &[0, 0, 1, 0, 0, 2, 3, 4]);
        assert_eq!(wz.prune_path(), 6); //Prune back to the value at [0, 0, 0]
        assert_eq!(wz.path_exists(), false);
        assert_eq!(wz.ascend(4), 4);
        assert_eq!(wz.path_exists(), false);
        assert_eq!(wz.ascend(2), 2);
        assert_eq!(wz.path_exists(), true);
        assert_eq!(wz.path(), &[0, 0]);

        //Set up the conditions to test removing nodes from the middle of paths
        wz.descend_to([0, 1, 2]);
        assert_eq!(wz.path_exists(), false);
        assert_eq!(wz.set_val(()), None);
        wz.descend_to([3, 4]);
        assert_eq!(wz.path_exists(), false);
        assert_eq!(wz.set_val(()), None);
        assert_eq!(wz.remove_val(false), Some(()));
        assert_eq!(wz.path_exists(), true);
        assert_eq!(wz.path(), &[0, 0, 0, 1, 2, 3, 4]);
        wz.reset();

        //Remove some values from the middle of paths
        wz.descend_to([0]);
        assert_eq!(wz.path_exists(), true);
        assert_eq!(wz.remove_val(false), Some(()));
        assert_eq!(wz.path_exists(), true);
        wz.descend_to([0]);
        assert_eq!(wz.path_exists(), true);
        assert_eq!(wz.remove_val(false), None);
        assert_eq!(wz.path_exists(), true);
        assert_eq!(wz.child_count(), 1);
        wz.descend_to([0]);
        assert_eq!(wz.path_exists(), true);
        assert_eq!(wz.child_count(), 1);
        assert_eq!(wz.remove_val(false), Some(()));
        assert_eq!(wz.path_exists(), true);
        wz.descend_to([1]);
        assert_eq!(wz.path_exists(), true);
        assert_eq!(wz.child_count(), 1);
        assert_eq!(wz.remove_val(false), None);
        assert_eq!(wz.path_exists(), true);
        wz.descend_to([2]);
        assert_eq!(wz.path_exists(), true);
        assert_eq!(wz.child_count(), 1);

        //Attempt a prune-remove, when there is still some upstream path
        assert_eq!(wz.remove_val(true), Some(()));
        assert_eq!(wz.path_exists(), true);
        wz.descend_to([3]);
        assert_eq!(wz.path_exists(), true);
        assert_eq!(wz.child_count(), 1);
        assert_eq!(wz.remove_val(true), None);
        assert_eq!(wz.path_exists(), true);
        wz.descend_to([4]);
        assert_eq!(wz.path_exists(), true);
        assert_eq!(wz.child_count(), 0);
        assert_eq!(wz.path_exists(), true);
        assert_eq!(wz.val(), None);
        wz.descend_to([5]);
        assert_eq!(wz.path_exists(), false);

        //Try pruning below the end of a dangling path and make sure it fails
        assert_eq!(wz.prune_path(), 0);

        //And try pruning above the end
        assert_eq!(wz.ascend(2), 2);
        assert_eq!(wz.prune_path(), 0);
        assert!(wz.descend_first_byte().is_some());

        //Now validate that prune goes all the way to the root
        assert_eq!(wz.path(), &[0, 0, 0, 1, 2, 3, 4]);
        assert_eq!(wz.path_exists(), true);
        assert_eq!(wz.prune_path(), 7);
        assert_eq!(wz.path_exists(), false);
        assert_eq!(wz.ascend(7), 7);
        assert_eq!(wz.path(), &[]);
        assert_eq!(wz.path_exists(), true);
        assert_eq!(wz.child_count(), 0);
        assert_eq!(wz.val(), None);
    }

    //Similar test to `write_zipper_prune_path_test2`, but designed to exercise byte nodes
    #[test]
    fn write_zipper_prune_path_test3() {
        let mut map = PathMap::<()>::new();
        map.set_val_at([0], ());
        map.set_val_at([1, 0, 0], ());
        map.set_val_at([1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ());
        map.set_val_at([1, 0, 2], ());
        map.set_val_at([1, 0, 3], ());
        map.set_val_at([2, 0, 0], ());
        let mut wz = map.write_zipper();

        //Remove a value from a path within a byte node
        wz.descend_to([1, 0, 3]);
        assert_eq!(wz.path_exists(), true);
        assert_eq!(wz.remove_val(false), Some(()));
        assert_eq!(wz.remove_val(false), None);
        assert_eq!(wz.path_exists(), true);
        assert_eq!(wz.prune_path(), 1);
        assert_eq!(wz.path(), &[1, 0, 3]);
        assert_eq!(wz.path_exists(), false);
        assert_eq!(wz.set_val(()), None);
        assert_eq!(wz.remove_val(false), Some(()));
        assert_eq!(wz.path_exists(), true);

        //Now re-add the value again at the now-dangling path
        assert_eq!(wz.set_val(()), None);
        assert_eq!(wz.path_exists(), true);
        assert_eq!(wz.remove_val(false), Some(()));
        assert_eq!(wz.val(), None);
        assert_eq!(wz.path_exists(), true);

        //Now try adding more stuff downstream of the dangling path
        wz.descend_to([4, 5, 6]);
        assert_eq!(wz.path(), &[1, 0, 3, 4, 5, 6]);
        assert_eq!(wz.path_exists(), false);
        assert_eq!(wz.set_val(()), None);
        assert_eq!(wz.path_exists(), true);
        assert_eq!(wz.val(), Some(&()));
        assert_eq!(wz.remove_val(false), Some(()));
        assert_eq!(wz.val(), None);
        assert_eq!(wz.path_exists(), true);
        assert_eq!(wz.path(), &[1, 0, 3, 4, 5, 6]);
        assert_eq!(wz.prune_path(), 4); //Prune back to the value at [1, 0, 0]
        assert_eq!(wz.path_exists(), false);
        assert_eq!(wz.ascend(3), 3);
        assert_eq!(wz.path_exists(), false);
        assert_eq!(wz.ascend(1), 1);
        assert_eq!(wz.path_exists(), true);
        assert_eq!(wz.path(), &[1, 0]);
        assert_eq!(wz.child_count(), 3);

        //Set up the conditions to test removing nodes from the middle of paths
        wz.descend_to([1]);
        assert_eq!(wz.path_exists(), true);
        assert_eq!(wz.val(), None);
        assert_eq!(wz.set_val(()), None);
        wz.descend_to([0, 0]);
        assert_eq!(wz.set_val(()), None);
        assert_eq!(wz.path_exists(), true);
        assert_eq!(wz.path(), &[1, 0, 1, 0, 0]);
        wz.reset();

        //Remove some values from the middle of paths
        wz.descend_to([1, 0, 1]);
        assert_eq!(wz.remove_val(false), Some(()));
        assert_eq!(wz.path_exists(), true);
        wz.descend_to([0, 0]);
        assert_eq!(wz.remove_val(true), Some(()));
        assert_eq!(wz.path_exists(), true);
        assert_eq!(wz.child_count(), 1);
        wz.descend_to([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]);        assert_eq!(wz.child_count(), 0);
        assert_eq!(wz.path_exists(), true);
        assert_eq!(wz.val(), Some(&()));
        assert_eq!(wz.remove_val(false), Some(()));
        assert_eq!(wz.path_exists(), true);
        assert_eq!(wz.prune_path(), 50);
        assert_eq!(wz.path_exists(), false);
        assert_eq!(wz.ascend(49), 49);
        assert_eq!(wz.path_exists(), false);
        assert_eq!(wz.ascend_byte(), true);
        assert_eq!(wz.path_exists(), true);
        assert_eq!(wz.path(), &[1, 0]);
        assert_eq!(wz.child_count(), 2);

        //Make sure the `remove_val` with the `prune` flag does the right thing
        wz.descend_to_byte(0);
        assert_eq!(wz.path_exists(), true);
        assert_eq!(wz.prune_path(), 0);
        assert_eq!(wz.remove_val(true), Some(()));
        assert_eq!(wz.path_exists(), false);
        assert_eq!(wz.prune_path(), 0);
        assert_eq!(wz.ascend_byte(), true);
        assert_eq!(wz.child_count(), 1);
        wz.descend_to_byte(2);
        assert_eq!(wz.path_exists(), true);
        assert_eq!(wz.remove_val(false), Some(()));
        assert_eq!(wz.path_exists(), true);
        assert_eq!(wz.prune_path(), 3);
        assert_eq!(wz.path_exists(), false);
        assert_eq!(wz.ascend(3), 3);
        assert_eq!(wz.child_count(), 2);
    }

    /// This test exercises removing branches to create dangling paths, with an emphasis on pair nodes
    #[test]
    fn write_zipper_prune_path_test4() {
        let mut map = PathMap::<()>::new();
        map.set_val_at([0], ());
        map.set_val_at([0, 0, 0], ());
        map.set_val_at([0, 0, 1, 0, 0, 0, 0], ());
        let mut wz = map.write_zipper();

        //Use `remove_branches` to to cut a path within a pair node
        wz.descend_to([0, 0, 1, 0, 0]);
        assert_eq!(wz.path_exists(), true);
        assert_eq!(wz.remove_branches(false), true);
        assert_eq!(wz.path_exists(), true);
        wz.descend_to_byte(0);
        assert_eq!(wz.path_exists(), false);
        assert_eq!(wz.ascend_byte(), true);
        assert_eq!(wz.path_exists(), true);

        //Test `prune`
        assert_eq!(wz.prune_path(), 3);
        assert_eq!(wz.path(), &[0, 0, 1, 0, 0]);
        assert_eq!(wz.path_exists(), false);
        assert_eq!(wz.ascend(3), 3);
        assert_eq!(wz.path_exists(), true);

        //Recreate some new paths, remove one and try re-extending it
        wz.descend_to([0, 0, 0, 0]);
        assert_eq!(wz.path_exists(), false);
        assert_eq!(wz.set_val(()), None);
        assert_eq!(wz.ascend(4), 4);
        wz.descend_to([0, 0, 1, 0]);
        assert_eq!(wz.path_exists(), false);
        assert_eq!(wz.set_val(()), None);
        assert_eq!(wz.ascend(2), 2);
        wz.descend_to_byte(0);
        assert_eq!(wz.remove_branches(false), true);
        assert_eq!(wz.path_exists(), true);
        wz.descend_to_byte(0);
        assert_eq!(wz.path_exists(), false);
        assert_eq!(wz.set_val(()), None);
        assert_eq!(wz.ascend_byte(), true);
        assert_eq!(wz.remove_branches(false), true);

        //A test for `remove_unmasked_branches`
        wz.reset();
        assert_eq!(wz.child_count(), 1);
        wz.descend_to_byte(0);
        assert_eq!(wz.path_exists(), true);
        assert_eq!(wz.child_count(), 1);
        wz.descend_to_byte(0);
        assert_eq!(wz.path_exists(), true);
        assert_eq!(wz.child_count(), 1);
        assert_eq!(wz.prune_path(), 0);
        wz.remove_unmasked_branches(ByteMask::from_iter([1u8]), false);
        assert_eq!(wz.child_count(), 0);
        assert_eq!(wz.path_exists(), true);
        assert_eq!(wz.prune_path(), 1);
        wz.reset();
        assert_eq!(wz.child_count(), 1);
        wz.descend_to_byte(0);
        assert_eq!(wz.path_exists(), true);
        assert_eq!(wz.child_count(), 0);
        assert_eq!(wz.val(), Some(&()));
        assert_eq!(wz.prune_path(), 0);
        assert_eq!(wz.remove_val(false), Some(()));
        assert_eq!(wz.prune_path(), 1);
    }

    /// This test exercises `take_node` (source for join_take, take_map, etc.) to remove branches to create dangling paths, with an emphasis on pair nodes
    #[test]
    fn write_zipper_prune_path_test5() {
        let mut src_map = PathMap::<()>::new();
        src_map.set_val_at([0], ());
        src_map.set_val_at([0, 0, 0], ());
        src_map.set_val_at([0, 0, 1, 0, 0, 0, 0], ());
        let mut src_z = src_map.write_zipper();

        //Test removing from the middle of a node
        src_z.descend_to([0, 0, 1, 0, 0]);
        assert_eq!(src_z.path_exists(), true);
        let mut dst_map = src_z.take_map(false).unwrap();
        assert_eq!(src_z.path_exists(), true);
        src_z.descend_to_byte(0);
        assert_eq!(src_z.path_exists(), false);
        assert_eq!(src_z.ascend_byte(), true);
        assert_eq!(src_z.path_exists(), true);

        //Test prune
        assert_eq!(src_z.prune_path(), 3);
        assert_eq!(src_z.path(), &[0, 0, 1, 0, 0]);
        assert_eq!(src_z.path_exists(), false);
        assert_eq!(src_z.ascend(3), 3);
        assert_eq!(src_z.path_exists(), true);

        //Test removing from a node boundary
        let mut dst_z = dst_map.write_zipper();
        assert_eq!(dst_z.join_into_take(&mut src_z, false), AlgebraicStatus::Element);
        assert_eq!(src_z.path_exists(), true);
        assert_eq!(src_z.prune_path(), 1);
        assert_eq!(src_z.path_exists(), false);

        drop(src_z);
        drop(dst_z);
        assert_eq!(src_map.val_count(), 1);
        assert_eq!(dst_map.val_count(), 2);
    }

    //Similar test to `write_zipper_prune_path_test4`, but designed to exercise byte nodes
    #[test]
    fn write_zipper_prune_path_test6() {
        let mut map = PathMap::<()>::new();
        map.set_val_at([0], ());
        map.set_val_at([1, 9, 0], ());
        map.set_val_at([1, 9, 0, 9, 0], ());
        map.set_val_at([1, 9, 0, 9, 1], ());
        map.set_val_at([1, 9, 0, 9, 2], ());
        map.set_val_at([1, 9, 0, 9, 3], ());
        map.set_val_at([1, 9, 1], ());
        map.set_val_at([1, 9, 2], ());
        map.set_val_at([1, 9, 3], ());
        map.set_val_at([2, 9, 0], ());
        let mut wz = map.write_zipper();

        //Use `remove_unmaksed_branches` to chop off every part of a ByteNode
        wz.descend_to([1, 9, 0, 9]);
        assert_eq!(wz.path_exists(), true);
        assert_eq!(wz.child_count(), 4);
        wz.remove_unmasked_branches(ByteMask::EMPTY, false);
        assert_eq!(wz.path_exists(), true);
        assert_eq!(wz.child_count(), 0);
        assert_eq!(wz.prune_path(), 1);
        assert_eq!(wz.path_exists(), false);

        assert_eq!(wz.ascend_byte(), true);
        assert_eq!(wz.path_exists(), true);
        assert_eq!(wz.child_count(), 0);
        assert_eq!(wz.ascend_byte(), true);
        assert_eq!(wz.child_count(), 4);
        wz.remove_branches(false);
        assert_eq!(wz.child_count(), 0);
        assert_eq!(wz.path_exists(), true);
        assert_eq!(wz.path(), &[1, 9]);
        assert_eq!(wz.prune_path(), 2);
        assert_eq!(wz.path_exists(), false);
        assert_eq!(wz.ascend_byte(), true);
        assert_eq!(wz.path_exists(), false);
        assert_eq!(wz.ascend_byte(), true);
        assert_eq!(wz.path_exists(), true);
        assert_eq!(wz.child_count(), 2);
    }

    /// This test exercises `create_path`
    #[test]
    fn write_zipper_prune_path_test7() {
        let mut map = PathMap::<()>::new();
        let mut wz = map.write_zipper();

        wz.descend_to([0, 0]);
        assert_eq!(wz.path_exists(), false);
        assert_eq!(wz.set_val(()), None);
        assert_eq!(wz.path_exists(), true);
        assert_eq!(wz.ascend_byte(), true);

        assert_eq!(wz.path_exists(), true);
        assert_eq!(wz.create_path(), false);
        assert!(wz.descend_first_byte().is_some());
        assert_eq!(wz.path_exists(), true);
        assert_eq!(wz.create_path(), false);
        assert_eq!(wz.val(), Some(&()));
        assert_eq!(wz.descend_first_byte(), None);
        wz.descend_to_byte(0);
        assert_eq!(wz.path_exists(), false);
        assert_eq!(wz.create_path(), true);
        assert_eq!(wz.path_exists(), true);
        wz.descend_to([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]);
        assert_eq!(wz.path_exists(), false);
        assert_eq!(wz.create_path(), true);
        assert_eq!(wz.prune_ascend(), 57);
        assert_eq!(wz.path(), &[0, 0]);
        assert_eq!(wz.path_exists(), true);

        assert_eq!(wz.ascend_byte(), true);
        wz.descend_to_byte(0);
        assert_eq!(wz.path_exists(), true);
        assert_eq!(wz.create_path(), false);
        assert_eq!(wz.val(), Some(&()));
        assert_eq!(wz.ascend_byte(), true);
        wz.descend_to_byte(1);
        assert_eq!(wz.path_exists(), false);
        assert_eq!(wz.create_path(), true);
        assert_eq!(wz.ascend_byte(), true);
        wz.descend_to_byte(2);
        assert_eq!(wz.path_exists(), false);
        assert_eq!(wz.create_path(), true);
        assert_eq!(wz.ascend_byte(), true);
        wz.descend_to([3, 0, 0, 0]);
        assert_eq!(wz.path_exists(), false);
        assert_eq!(wz.create_path(), true);
        assert_eq!(wz.ascend(4), 4);
        assert_eq!(wz.child_count(), 4);
    }

    /// Tests an edge case in pruning where we end up needing to prune to a point in the
    /// middle of a multi-node path
    #[test]
    fn write_zipper_prune_test8() {
        let paths = [
            "123:abc:Bob", "123:abc:Jim", "123:abc:Pam", "123:abc:Sue",
            "123:def:Bob", "123:def:Mel", "123:def:Nan", "123:def:Sue",
            "123:ghi:Jan", "123:ghi:Jen", "123:ghi:Jim", "123:ghi:Jon",
            "123:g1", "123:g2", "123:g3",
        ];
        let mut map = PathMap::<()>::new();
        for path in paths {
            map.create_path(path);
        }
        map.prune_path(b"123:g1");
        map.prune_path(b"123:g2");
        map.prune_path(b"123:g3");
        let mut wz = map.write_zipper_at_path(b"123:");

        wz.descend_to(b"abc:");
        let _ = wz.take_map(true);
        assert_eq!(wz.move_to_path(b"def:"), 0);
        assert_eq!(wz.child_mask(), ByteMask::from_iter([b'B', b'M', b'N', b'S',]));
        assert_eq!(wz.child_count(), 4);
        let _ = wz.take_map(true);
        assert_eq!(wz.child_count(), 0);
        assert_eq!(wz.child_mask(), ByteMask::EMPTY);
        assert_eq!(wz.move_to_path(b"ghi:"), 0);
        assert_eq!(wz.child_mask(), ByteMask::from(b'J'));
        assert_eq!(wz.child_count(), 1);
        let _ = wz.take_map(true);
        assert_eq!(wz.child_mask(), ByteMask::EMPTY);
        assert_eq!(wz.child_count(), 0);
    }

    /// Tests that `prune_path` won't destroy a value at the zipper's focus, when that zipper's focus is at the root
    /// of a ZipperHead's WriteZipper
    #[test]
    fn write_zipper_prune_test9() {
        let mut btm: PathMap<()> = PathMap::new();

        //Make a single value at the root of a ZipperHead's WriteZipper
        let zh = btm.zipper_head();
        let mut wz = zh.write_zipper_at_exclusive_path(&[2, 199, 116, 114, 105, 103, 103, 101, 114, 193, 120]).unwrap();
        wz.set_val(());
        drop(wz);
        drop(zh);
        let mut wz = btm.write_zipper_at_path(&[2, 199, 116, 114, 105, 103, 103, 101, 114, 193, 120]);

        //Validate that the value is where we think it is
        assert_eq!(wz.path_exists(), true);
        assert_eq!(wz.is_val(), true);
        assert_eq!(wz.child_count(), 0);
        assert_eq!(wz.child_mask(), ByteMask::EMPTY);

        //Now try and prune it away, which should fail to do anything
        wz.prune_path();
        assert_eq!(wz.path_exists(), true);
        assert_eq!(wz.is_val(), true);
        assert_eq!(wz.child_count(), 0);
        assert_eq!(wz.child_mask(), ByteMask::EMPTY);

        //Now remove the val, but don't prune
        wz.remove_val(false);
        assert_eq!(wz.path_exists(), true);
        assert_eq!(wz.is_val(), false);
        assert_eq!(wz.child_count(), 0);
        assert_eq!(wz.child_mask(), ByteMask::EMPTY);

        //The zipper root remains even after its value is removed.
        assert_eq!(wz.prune_path(), 0);
        assert_eq!(wz.path_exists(), true);
        assert_eq!(wz.is_val(), false);
        assert_eq!(wz.child_count(), 0);
        assert_eq!(wz.child_mask(), ByteMask::EMPTY);
    }

    /// Make sure a WriteZipper method with `prune=true` results in exactly the same ending trie state as the same
    /// method called with `prune=false` followed by a call to `prune_path`
    #[test]
    fn write_zipper_prune_flag_test() {
        // Keep the minimal regression case easy to recognize.
        for flag in [false, true] {
            let mut map = PathMap::<u64>::new();
            map.create_path([0]);
            let mut wz = map.write_zipper();
            wz.descend_to(&[0]);
            wz.remove_unmasked_branches(ByteMask::EMPTY, flag);
            if !flag {
                assert_eq!(wz.prune_path(), 1);
            }
            assert!(
                !wz.path_exists(),
                "remove_unmasked_branches with prune={flag} left a dangling focus"
            );
        }

        #[cfg(miri)]
        const CASE_COUNT: usize = 1;
        #[cfg(not(miri))]
        const CASE_COUNT: usize = 400;
        #[cfg(not(miri))]
        const PATH_COUNT: usize = 12;
        #[cfg(miri)]
        const PATH_COUNT: usize = 2;
        #[cfg(not(miri))]
        const EXTRA_PATH_COUNT: usize = 4;
        #[cfg(miri)]
        const EXTRA_PATH_COUNT: usize = 1;
        #[cfg(not(miri))]
        const MAX_SHORT_PATH_LEN: usize = 7;
        #[cfg(miri)]
        const MAX_SHORT_PATH_LEN: usize = 2;
        const OPS: [&str; 8] = [
            "remove_val", "remove_branches", "remove_unmasked_branches", "take_map",
            "join_k_path_into", "meet_into", "subtract_into", "join_into_take",
        ];

        use rand::prelude::*;
        let mut rng = StdRng::from_seed([53; 32]);
        let mut failures = Vec::new();
        'cases: for case_idx in 0..CASE_COUNT {
            let alphabet = rng.random_range(2..=5u8);
            let mut map = PathMap::<u64>::new();
            let mut source = PathMap::<u64>::new();
            let mut paths = Vec::new();
            for path_idx in 0..rng.random_range(1..=PATH_COUNT) {
                let len = if case_idx % 8 == 0 && path_idx == 0 {
                    #[cfg(not(miri))]
                    let range = 48..=55usize;
                    #[cfg(miri)]
                    let range = 3..=4usize;
                    rng.random_range(range)
                } else {
                    rng.random_range(0..=MAX_SHORT_PATH_LEN)
                };
                let path: Vec<u8> = (0..len).map(|_| rng.random_range(0..alphabet)).collect();
                map.set_val_at(&path, 1u64 << rng.random_range(0..8));
                if rng.random_bool(0.5) {
                    source.set_val_at(&path, 1u64 << rng.random_range(0..8));
                }
                paths.push(path);
            }
            for _ in 0..rng.random_range(0..=EXTRA_PATH_COUNT) {
                let len = rng.random_range(1..=MAX_SHORT_PATH_LEN);
                let path: Vec<u8> = (0..len).map(|_| rng.random_range(0..alphabet)).collect();
                map.create_path(&path);
                paths.push(path);
            }
            for _ in 0..rng.random_range(0..=EXTRA_PATH_COUNT) {
                let len = rng.random_range(0..=MAX_SHORT_PATH_LEN);
                let path: Vec<u8> = (0..len).map(|_| rng.random_range(0..alphabet)).collect();
                source.set_val_at(&path, 1u64 << rng.random_range(0..8));
            }
            let chosen = &paths[rng.random_range(0..paths.len())];
            let mut focus = chosen[..rng.random_range(0..=chosen.len())].to_vec();
            if rng.random_bool(0.2) { focus.push(alphabet); } // An off-trie focus.
            let root_len = rng.random_range(0..=focus.len());
            let mask = ByteMask::from_iter((0..=alphabet).filter(|_| rng.random_bool(0.5)));
            let k = rng.random_range(0..=4usize);

            for (op_idx, op) in OPS.iter().enumerate() {
                let run = |prune: bool| {
                    let mut dst = map.clone();
                    let mut src = source.clone();
                    {
                        let mut wz = dst.write_zipper_at_path(&focus[..root_len]);
                        wz.descend_to(&focus[root_len..]);
                        match op_idx {
                            0 => { wz.remove_val(prune); },
                            1 => { wz.remove_branches(prune); },
                            2 => { wz.remove_unmasked_branches(mask, prune); },
                            3 => { wz.take_map(prune); },
                            4 => { wz.join_k_path_into(k, prune); },
                            //`prune` leaves no dangling path anywhere below the focus, not just at it
                            5 => { wz.meet_into(&src.read_zipper_at_path(&focus), prune); if !prune { wz.z.drop_dangling_below_focus(); } },
                            6 => { wz.subtract_into(&src.read_zipper_at_path(&focus), prune); },
                            7 => {
                                let mut src_wz = src.write_zipper_at_path(&focus[..root_len]);
                                src_wz.descend_to(&focus[root_len..]);
                                wz.join_into_take(&mut src_wz, prune);
                                if !prune { src_wz.prune_path(); }
                            },
                            _ => unreachable!(),
                        }
                        if !prune && op_idx != 7 { wz.prune_path(); }
                    }
                    assert_valid_trie(dst.root());
                    assert_valid_trie(src.root());
                    (all_locations(&dst), all_locations(&src))
                };
                if run(true) != run(false) {
                    failures.push(format!("case={case_idx} op={op} focus={focus:?} root_len={root_len} k={k}"));
                    if failures.len() == 20 { break 'cases; }
                }
            }
        }
        assert!(failures.is_empty(), "{failures:?}");
    }

    #[test]
    fn remove_unmasked_prunes_dangling_focus_below_zipper_root() {
        let mut map = PathMap::<u64>::new();
        map.create_path([0, 1, 2]);
        let mut wz = map.write_zipper_at_path(&[0, 1]);
        wz.descend_to(&[2]);
        wz.remove_unmasked_branches(ByteMask::EMPTY, true);
        assert!(!wz.path_exists());
        assert!(map.path_exists_at(&[0, 1]));
    }

    /// A pruning remove at a focus that doesn't exist removes nothing, also below a dangling path held
    /// as an empty node: one an empty `graft_masked_branches` leaves, or a `ZipperHead` writer's stump.
    /// The prune used to start there, because the focus's node (the empty one) is empty
    #[test]
    fn prune_at_missing_focus_below_empty_node_keeps_parent() {
        let exists = |m: &PathMap<u64>, p: &[u8]| m.read_zipper_at_path(p).path_exists();
        //Below an emptied graft
        let mut m0 = PathMap::<u64>::new();
        m0.set_val_at(&[], 0);
        m0.set_val_at(&[0u8, 0, 0, 0, 0], 0);
        let mut m1 = PathMap::<u64>::new();
        m1.set_val_at(&[1u8, 1, 0, 0], 0);
        let rz = m1.read_zipper_at_path(&[1u8]);
        let mut wz = m0.write_zipper();
        wz.descend_to(&[0u8]);
        wz.graft_masked_branches(&rz, ByteMask::from_iter([3u8, 2, 0]), true);
        assert!(wz.path_exists());
        wz.descend_to_byte(0);
        wz.remove_unmasked_branches(ByteMask::from_iter([0u8]), true);
        wz.ascend_byte();
        assert!(wz.path_exists());

        //Below a stump, as below an ordinary dangling path
        let mut a = PathMap::<u64>::new();
        a.create_path(&[0u8]);
        a.remove(&[0u8, 0]);
        assert!(exists(&a, &[0]));
        let mut b = PathMap::<u64>::new();
        { let zh = b.zipper_head(); let _w = zh.write_zipper_at_exclusive_path(&[0u8]).unwrap(); }
        assert!(exists(&b, &[0]));
        b.remove(&[0u8, 0]);
        assert!(exists(&b, &[0]));

        //Every pruning remove, inside a session, below a stump a nested writer left
        let mut m = PathMap::<u64>::new();
        m.set_val_at(&[9u8], 1);
        {
            let zh = m.zipper_head();
            { let _w = zh.write_zipper_at_exclusive_path(&[0u8, 1]).unwrap(); }
            let mut w = zh.write_zipper_at_exclusive_path(&[0u8]).unwrap();
            w.descend_to(&[1u8, 5]);
            assert!(!w.path_exists());
            assert_eq!(w.remove_val(true), None);
            assert!(!w.remove_branches(true));
            w.remove_unmasked_branches(ByteMask::EMPTY, true);
            assert!(!w.remove_subtrie(true));
        }
        assert!(exists(&m, &[0, 1]));

        //At a focus that exists, the prune still happens
        let mut m = PathMap::<u64>::new();
        { let zh = m.zipper_head(); let _w = zh.write_zipper_at_exclusive_path(&[0u8]).unwrap(); }
        m.set_val_at(&[0u8, 1], 3);
        assert_eq!(m.remove(&[0u8, 1]), Some(3));
        assert!(!exists(&m, &[0]));
        let mut m = PathMap::<u64>::new();
        { let zh = m.zipper_head(); let _w = zh.write_zipper_at_exclusive_path(&[0u8]).unwrap(); }
        let mut wz = m.write_zipper();
        wz.descend_to(&[0u8]);
        wz.remove_branches(true);
        drop(wz);
        assert!(!exists(&m, &[0]));
    }

    /// A dangling tip held as a link to an empty node is pruned like any other: the node a
    /// `ZipperHead` splits off at its root for a read zipper is left behind at a leaf, and `remove`
    /// used to leave the location dangling
    #[test]
    fn prune_dangling_tip_linking_to_empty_node() {
        let exists = |m: &PathMap<u64>, p: &[u8]| m.read_zipper_at_path(p).path_exists();
        let leaf_head_read = || {
            let mut m = PathMap::<u64>::new();
            m.set_val_at(&[1u8], 0);
            m.set_val_at(&[2u8, 3], 7);
            let zh = m.into_zipper_head(&[1u8]);
            drop(zh.read_zipper_at_path(&[]).unwrap());
            zh.into_map()
        };
        let mut m = leaf_head_read();
        assert_eq!(m.remove(&[1u8]), Some(0));
        assert!(!exists(&m, &[1]));
        assert_eq!(m.val_at(&[2u8, 3]), Some(&7));

        //The other ways to prune the emptied tip
        let mut m = leaf_head_read();
        m.remove_val_at(&[1u8], false);
        assert!(exists(&m, &[1]));
        { let mut wz = m.write_zipper(); wz.descend_to(&[1u8]); assert_eq!(wz.prune_path(), 1); }
        assert!(!exists(&m, &[1]));
        let mut m = leaf_head_read();
        m.remove_val_at(&[1u8], false);
        m.prune_path(&[1u8]);
        assert!(!exists(&m, &[1]));
        for which in 0..2 {
            let mut m = leaf_head_read();
            m.remove_val_at(&[1u8], false);
            let mut wz = m.write_zipper();
            wz.descend_to(&[1u8]);
            if which == 0 { wz.remove_branches(true); } else { wz.remove_subtrie(true); }
            drop(wz);
            assert!(!exists(&m, &[1]), "which {which}");
        }

        //A head from a write zipper
        let mut m = PathMap::<u64>::new();
        m.set_val_at(&[1u8, 2], 0);
        {
            let mut wz = m.write_zipper_at_path(&[1u8]);
            let zh = wz.zipper_head();
            drop(zh.read_zipper_at_path(&[2u8]).unwrap());
        }
        m.remove(&[1u8, 2]);
        assert!(!exists(&m, &[1, 2]));
        assert!(!exists(&m, &[1]));
    }

    #[test]
    fn write_zipper_shared_queries_preserve_focus_borrows() {
        let mut map = PathMap::from_iter([(b"a".as_slice(), 10u64), (b"ab", 20), (b"ac", 30)]);
        let mut wz = map.write_zipper();
        wz.descend_to(b"a");
        // The value and the child-node handle both reside in the stack's root node.
        assert_eq!(wz.z.focus_stack.depth(), 1);
        let focus = wz.get_focus();
        assert!(matches!(focus.0, AbstractNodeRef::BorrowedRc(_)));
        let value = wz.val();
        assert_eq!(wz.child_count(), 2);
        assert_eq!(wz.val_count(), 3);
        assert_eq!(focus.0.as_tagged().node_branches_mask(&[]), ByteMask::from_iter([b'b', b'c']));
        assert_eq!(value, Some(&10));

        // Shared queries must also work when the value is borrowed first.
        let value = wz.val();
        let focus = wz.get_focus();
        assert_eq!(focus.0.as_tagged().node_branches_mask(&[]), ByteMask::from_iter([b'b', b'c']));
        assert_eq!(value, Some(&10));
    }

    /// Tests [`ZipperInfallibleSubtries::get_focus`] and [`ZipperInfallibleSubtries::try_borrow_focus`] internal APIs on [`WriteZipperCore`]
    #[test]
    fn write_zipper_focus_nodes() {
        let mut map = PathMap::<()>::new();
        map.set_val_at(b"one.val", ());
        map.set_val_at(b"one.two.val", ());
        map.set_val_at(b"one.two.three.val", ());
        map.set_val_at(b"one.two.three.four.val", ());

        //Test descending a read zipper
        let mut wz = map.write_zipper();
        wz.descend_to(b"one.");

        //We should be at a node boundary, as long as this part of the path got encoded as a PairNode (or a ByteNode)
        let node = wz.try_borrow_focus().unwrap();
        assert_eq!(node.0.as_tagged().count_branches(&[]), 2);
        let expected_mask: ByteMask = [b't', b'v'].into_iter().collect();
        assert_eq!(node.0.as_tagged().node_branches_mask(&[]), expected_mask);
        assert!(matches!(wz.get_focus().0, AbstractNodeRef::BorrowedRc(_))); //Make sure we get the ODRc
        drop(wz);

        //Test creating a read zipper at the location, using `read_zipper_at_path`
        let wz = map.write_zipper_at_path(b"one.two.");

        //We should be at a node boundary, as long as this part of the path got encoded as a PairNode (or a ByteNode)
        let node = wz.try_borrow_focus().unwrap();
        assert_eq!(node.0.as_tagged().count_branches(&[]), 2);
        let expected_mask: ByteMask = [b't', b'v'].into_iter().collect();
        assert_eq!(node.0.as_tagged().node_branches_mask(&[]), expected_mask);
        assert!(matches!(wz.get_focus().0, AbstractNodeRef::BorrowedRc(_))); //Make sure we get the ODRc
        drop(wz);

        //Test creating a read zipper from a ZipperHead
        let zh = map.zipper_head();
        let wz = zh.write_zipper_at_exclusive_path(b"one.two.three.").unwrap();

        // We should be at a node boundary, as long as this part of the path got encoded as a PairNode (or a ByteNode)
        let node = wz.try_borrow_focus().unwrap();
        assert_eq!(node.0.as_tagged().count_branches(&[]), 2);
        let expected_mask: ByteMask = [b'f', b'v'].into_iter().collect();
        assert_eq!(node.0.as_tagged().node_branches_mask(&[]), expected_mask);
        assert!(matches!(wz.get_focus().0, AbstractNodeRef::BorrowedRc(_))); //Make sure we get the ODRc
    }

    /// Tests the zipper `val_count` method, including with root values
    const ZIPPER_VAL_COUNT_TEST1_KEYS: &[&[u8]] = &[b"", b"arrow"];
    #[test]
    fn write_zipper_val_count_test1() {
        let mut map: PathMap<()> = ZIPPER_VAL_COUNT_TEST1_KEYS.into_iter().cloned().collect();
        let mut zipper = map.write_zipper();

        assert_eq!(zipper.path(), b"");
        assert_eq!(zipper.val_count(), 2);
        assert_eq!(zipper.descend_until(), true);
        assert_eq!(zipper.path(), b"arrow");
        assert_eq!(zipper.val_count(), 1);
    }

    #[test]
    fn write_zipper_graft_child_maps_test1() {
        // Create a base map with some initial structure
        let mut map: PathMap<i32> = PathMap::new();
        map.set_val_at(b"root:a:x", 1);
        map.set_val_at(b"root:a:y", 2);
        map.set_val_at(b"root:b:x", 3);
        map.set_val_at(b"root:b:y", 4);
        map.set_val_at(b"root:c:x", 5);
        map.set_val_at(b"root:c:y", 6);
        map.set_val_at(b"root:d:x", 7);

        // Test 1: Graft child maps with remove_unset = true
        // This should replace children 'a' and 'c', and remove 'b' and 'd'
        let mut map_for_a: PathMap<i32> = PathMap::new();
        map_for_a.set_val_at(b":new_a", 10);

        let mut map_for_c: PathMap<i32> = PathMap::new();
        map_for_c.set_val_at(b":new_c", 30);

        let child_mask = ByteMask::from(b'a') | ByteMask::from(b'c');
        let maps = vec![map_for_a, map_for_c];

        let mut wz = map.write_zipper_at_path(b"root:");
        wz.graft_child_maps(child_mask, maps, true);
        drop(wz);

        // After grafting with remove_unset=true, only 'a' and 'c' branches should exist
        assert_eq!(map.val_at(b"root:a:new_a"), Some(&10));
        assert_eq!(map.val_at(b"root:c:new_c"), Some(&30));
        assert_eq!(map.val_at(b"root:a:x"), None);
        assert_eq!(map.val_at(b"root:a:y"), None);
        assert_eq!(map.val_at(b"root:b:x"), None);
        assert_eq!(map.val_at(b"root:b:y"), None);
        assert_eq!(map.val_at(b"root:d:x"), None);

        // Test 2: Graft child maps with remove_unset = false
        let mut map2: PathMap<i32> = PathMap::new();
        map2.set_val_at(b"root:a:old", 100);
        map2.set_val_at(b"root:b:old", 200);
        map2.set_val_at(b"root:c:old", 300);

        let mut map_for_b: PathMap<i32> = PathMap::new();
        map_for_b.set_val_at(b":new_b", 222);

        let child_mask2 = ByteMask::from(b'b');
        let maps2 = vec![map_for_b];

        let mut wz2 = map2.write_zipper_at_path(b"root:");
        wz2.graft_child_maps(child_mask2, maps2, false);
        drop(wz2);

        // After grafting with remove_unset=false, 'a' and 'c' should remain, 'b' should be replaced
        assert_eq!(map2.val_at(b"root:a:old"), Some(&100));
        assert_eq!(map2.val_at(b"root:b:old"), None);
        assert_eq!(map2.val_at(b"root:b:new_b"), Some(&222));
        assert_eq!(map2.val_at(b"root:c:old"), Some(&300));

        // Test 3: Graft multiple child maps
        let mut map3: PathMap<i32> = PathMap::new();

        let mut map_for_x: PathMap<i32> = PathMap::new();
        map_for_x.set_val_at(b":data", 111);

        let mut map_for_y: PathMap<i32> = PathMap::new();
        map_for_y.set_val_at(b":info", 222);

        let mut map_for_z: PathMap<i32> = PathMap::new();
        map_for_z.set_val_at(b":stuff", 333);

        let child_mask3 = ByteMask::from(b'x') | ByteMask::from(b'y') | ByteMask::from(b'z');
        let maps3 = vec![map_for_x, map_for_y, map_for_z];

        let mut wz3 = map3.write_zipper();
        wz3.graft_child_maps(child_mask3, maps3, true);
        drop(wz3);

        assert_eq!(map3.val_at(b"x:data"), Some(&111));
        assert_eq!(map3.val_at(b"y:info"), Some(&222));
        assert_eq!(map3.val_at(b"z:stuff"), Some(&333));
        assert_eq!(map3.val_count(), 3);

        // Test 4: Empty mask should result in all branches removed when remove_unset=true
        let mut map4: PathMap<i32> = PathMap::new();
        map4.set_val_at(b"root:a", 1);
        map4.set_val_at(b"root:b", 2);

        let empty_mask = ByteMask::EMPTY;
        let empty_maps: Vec<PathMap<i32>> = vec![];

        let mut wz4 = map4.write_zipper_at_path(b"root:");
        wz4.graft_child_maps(empty_mask, empty_maps, true);
        drop(wz4);

        assert_eq!(map4.val_at(b"root:a"), None);
        assert_eq!(map4.val_at(b"root:b"), None);
    }

    #[test]
    fn write_zipper_graft_child_maps_test2() {
        // This test explicitly covers all 4 code paths through the optimized graft_child_maps implementation:
        // 1. map_count < 2 && remove_unset == true
        // 2. map_count < 2 && remove_unset == false
        // 3. map_count > 2 && remove_unset == true
        // 4. map_count > 2 && remove_unset == false

        // Path 1: map_count < 2 (specifically 1) && remove_unset == true
        // This tests the slow path with a single child being grafted and other children removed
        let mut map1: PathMap<i32> = PathMap::new();
        map1.set_val_at(b"root:a:old1", 1);
        map1.set_val_at(b"root:b:old2", 2);
        map1.set_val_at(b"root:c:old3", 3);

        let mut map_for_a: PathMap<i32> = PathMap::new();
        map_for_a.set_val_at(b":new_a", 100);
        map_for_a.set_val_at(b":nested:deep", 101);

        let child_mask1 = ByteMask::from(b'a');  // Only 1 child, so map_count == 1
        let maps1 = vec![map_for_a];

        let mut wz1 = map1.write_zipper_at_path(b"root:");
        wz1.graft_child_maps(child_mask1, maps1, true);
        drop(wz1);

        // Only 'a' branch should exist, 'b' and 'c' should be removed
        assert_eq!(map1.val_at(b"root:a:new_a"), Some(&100));
        assert_eq!(map1.val_at(b"root:a:nested:deep"), Some(&101));
        assert_eq!(map1.val_at(b"root:a:old1"), None);
        assert_eq!(map1.val_at(b"root:b:old2"), None);
        assert_eq!(map1.val_at(b"root:c:old3"), None);

        // Path 2: map_count < 2 (specifically 1) && remove_unset == false
        // This tests the slow path with a single child being grafted but other children preserved
        let mut map2: PathMap<i32> = PathMap::new();
        map2.set_val_at(b"root:x:old_x", 10);
        map2.set_val_at(b"root:y:old_y", 20);
        map2.set_val_at(b"root:z:old_z", 30);

        let mut map_for_y: PathMap<i32> = PathMap::new();
        map_for_y.set_val_at(b":new_y", 200);

        let child_mask2 = ByteMask::from(b'y');  // Only 1 child, so map_count == 1
        let maps2 = vec![map_for_y];

        let mut wz2 = map2.write_zipper_at_path(b"root:");
        wz2.graft_child_maps(child_mask2, maps2, false);
        drop(wz2);

        // 'y' should be replaced, 'x' and 'z' should be preserved
        assert_eq!(map2.val_at(b"root:x:old_x"), Some(&10));
        assert_eq!(map2.val_at(b"root:y:old_y"), None);
        assert_eq!(map2.val_at(b"root:y:new_y"), Some(&200));
        assert_eq!(map2.val_at(b"root:z:old_z"), Some(&30));

        // Path 3: map_count > 2 (specifically 3) && remove_unset == true
        // This tests the FAST PATH optimized implementation that builds a new ByteNode directly
        let mut map3: PathMap<i32> = PathMap::new();
        map3.set_val_at(b"root:a:old", 1);
        map3.set_val_at(b"root:b:old", 2);
        map3.set_val_at(b"root:c:old", 3);
        map3.set_val_at(b"root:d:old", 4);
        map3.set_val_at(b"root:e:old", 5);

        let mut map_for_a: PathMap<i32> = PathMap::new();
        map_for_a.set_val_at(b":new_a", 300);

        let mut map_for_c: PathMap<i32> = PathMap::new();
        map_for_c.set_val_at(b":new_c", 301);

        let mut map_for_e: PathMap<i32> = PathMap::new();
        map_for_e.set_val_at(b":new_e", 302);

        let child_mask3 = ByteMask::from(b'a') | ByteMask::from(b'c') | ByteMask::from(b'e');  // 3 children, map_count == 3
        let maps3 = vec![map_for_a, map_for_c, map_for_e];

        let mut wz3 = map3.write_zipper_at_path(b"root:");
        wz3.graft_child_maps(child_mask3, maps3, true);
        drop(wz3);

        // Only 'a', 'c', and 'e' branches should exist, 'b' and 'd' should be removed
        assert_eq!(map3.val_at(b"root:a:new_a"), Some(&300));
        assert_eq!(map3.val_at(b"root:c:new_c"), Some(&301));
        assert_eq!(map3.val_at(b"root:e:new_e"), Some(&302));
        assert_eq!(map3.val_at(b"root:a:old"), None);
        assert_eq!(map3.val_at(b"root:b:old"), None);
        assert_eq!(map3.val_at(b"root:d:old"), None);
        assert_eq!(map3.val_count(), 3);

        // Path 4: map_count > 2 (specifically 4) && remove_unset == false
        // This tests the slow path with multiple children being grafted but others preserved
        let mut map4: PathMap<i32> = PathMap::new();
        map4.set_val_at(b"root:p:old_p", 40);
        map4.set_val_at(b"root:q:old_q", 41);
        map4.set_val_at(b"root:r:old_r", 42);
        map4.set_val_at(b"root:s:old_s", 43);
        map4.set_val_at(b"root:t:old_t", 44);

        let mut map_for_p: PathMap<i32> = PathMap::new();
        map_for_p.set_val_at(b":new_p", 400);

        let mut map_for_q: PathMap<i32> = PathMap::new();
        map_for_q.set_val_at(b":new_q", 401);

        let mut map_for_r: PathMap<i32> = PathMap::new();
        map_for_r.set_val_at(b":new_r", 402);

        let mut map_for_s: PathMap<i32> = PathMap::new();
        map_for_s.set_val_at(b":new_s", 403);

        let child_mask4 = ByteMask::from(b'p') | ByteMask::from(b'q') | ByteMask::from(b'r') | ByteMask::from(b's');  // 4 children, map_count == 4
        let maps4 = vec![map_for_p, map_for_q, map_for_r, map_for_s];

        let mut wz4 = map4.write_zipper_at_path(b"root:");
        wz4.graft_child_maps(child_mask4, maps4, false);
        drop(wz4);

        // 'p', 'q', 'r', 's' should be replaced, 't' should be preserved
        assert_eq!(map4.val_at(b"root:p:old_p"), None);
        assert_eq!(map4.val_at(b"root:p:new_p"), Some(&400));
        assert_eq!(map4.val_at(b"root:q:old_q"), None);
        assert_eq!(map4.val_at(b"root:q:new_q"), Some(&401));
        assert_eq!(map4.val_at(b"root:r:old_r"), None);
        assert_eq!(map4.val_at(b"root:r:new_r"), Some(&402));
        assert_eq!(map4.val_at(b"root:s:old_s"), None);
        assert_eq!(map4.val_at(b"root:s:new_s"), Some(&403));
        assert_eq!(map4.val_at(b"root:t:old_t"), Some(&44));  // 't' preserved
    }

    #[test]
    fn write_zipper_graft_masked_branches_test1() {
        // Source has masked branches `a` and `c`, but no `b`, plus an unrelated `e` branch.
        let mut src: PathMap<i32> = PathMap::new();
        src.set_val_at(b"root:", 700);
        src.set_val_at(b"root:a:new_a", 10);
        src.set_val_at(b"root:a:nested:deep", 11);
        src.set_val_at(b"root:c:new_c", 30);
        src.set_val_at(b"root:e:unmasked", 50);

        let child_mask = ByteMask::from_iter([b'a', b'b', b'c']);

        // Case 1: `remove_unset=false` replaces masked branches and removes masked-missing `b`, while preserving unmasked siblings.
        let mut dst1: PathMap<i32> = PathMap::new();
        dst1.set_val_at(b"root:", 900);
        dst1.set_val_at(b"root:a:old_a", 1);
        dst1.set_val_at(b"root:b:old_b", 2);
        dst1.set_val_at(b"root:c:old_c", 3);
        dst1.set_val_at(b"root:d:old_d", 4);
        dst1.set_val_at(b"root:z:old_z", 26);

        let mut wz1 = dst1.write_zipper_at_path(b"root:");
        let mut rz1 = src.read_zipper_at_path(b"root:");
        wz1.graft_masked_branches(&mut rz1, child_mask, false);
        assert_eq!(wz1.val(), Some(&900));
        assert_eq!(rz1.path(), b"");
        assert_eq!(rz1.child_mask(), ByteMask::from_iter([b'a', b'c', b'e']));
        drop(wz1);
        drop(rz1);

        assert_eq!(dst1.val_at(b"root:"), Some(&900));
        assert_eq!(dst1.val_at(b"root:a:old_a"), None);
        assert_eq!(dst1.val_at(b"root:a:new_a"), Some(&10));
        assert_eq!(dst1.val_at(b"root:a:nested:deep"), Some(&11));
        assert_eq!(dst1.val_at(b"root:b:old_b"), None);
        assert_eq!(dst1.val_at(b"root:c:old_c"), None);
        assert_eq!(dst1.val_at(b"root:c:new_c"), Some(&30));
        assert_eq!(dst1.val_at(b"root:d:old_d"), Some(&4));
        assert_eq!(dst1.val_at(b"root:z:old_z"), Some(&26));
        assert_eq!(dst1.val_at(b"root:e:unmasked"), None);

        // Case 2: `remove_unset=true` removes unmasked siblings in addition to grafting masked branches.
        let mut dst2: PathMap<i32> = PathMap::new();
        dst2.set_val_at(b"root:", 901);
        dst2.set_val_at(b"root:a:old_a", 101);
        dst2.set_val_at(b"root:b:old_b", 102);
        dst2.set_val_at(b"root:c:old_c", 103);
        dst2.set_val_at(b"root:d:old_d", 104);
        dst2.set_val_at(b"root:z:old_z", 126);

        let mut wz2 = dst2.write_zipper_at_path(b"root:");
        let mut rz2 = src.read_zipper_at_path(b"root:");
        wz2.graft_masked_branches(&mut rz2, child_mask, true);
        assert_eq!(wz2.val(), Some(&901));
        assert_eq!(rz2.path(), b"");
        drop(wz2);
        drop(rz2);

        assert_eq!(dst2.val_at(b"root:"), Some(&901));
        assert_eq!(dst2.val_at(b"root:a:old_a"), None);
        assert_eq!(dst2.val_at(b"root:a:new_a"), Some(&10));
        assert_eq!(dst2.val_at(b"root:a:nested:deep"), Some(&11));
        assert_eq!(dst2.val_at(b"root:b:old_b"), None);
        assert_eq!(dst2.val_at(b"root:c:old_c"), None);
        assert_eq!(dst2.val_at(b"root:c:new_c"), Some(&30));
        assert_eq!(dst2.val_at(b"root:d:old_d"), None);
        assert_eq!(dst2.val_at(b"root:z:old_z"), None);
        assert_eq!(dst2.val_count(), 4);

        // Case 3: a masked child missing in `src` must not create a new dangling branch when `self` also lacks that child.
        let mut dst3: PathMap<i32> = PathMap::new();
        dst3.set_val_at(b"root:", 902);

        let mut wz3 = dst3.write_zipper_at_path(b"root:");
        let mut rz3 = src.read_zipper_at_path(b"root:");
        wz3.graft_masked_branches(&mut rz3, child_mask, false);
        assert_eq!(wz3.val(), Some(&902));
        assert_eq!(wz3.child_mask(), ByteMask::from_iter([b'a', b'c']));
        assert_eq!(rz3.path(), b"");
        drop(wz3);
        drop(rz3);

        let rz3 = dst3.read_zipper_at_path(b"root:b");
        assert_eq!(rz3.path_exists(), false);
        drop(rz3);
        assert_eq!(dst3.val_at(b"root:"), Some(&902));
        assert_eq!(dst3.val_at(b"root:a:new_a"), Some(&10));
        assert_eq!(dst3.val_at(b"root:a:nested:deep"), Some(&11));
        assert_eq!(dst3.val_at(b"root:b"), None);
        assert_eq!(dst3.val_at(b"root:c:new_c"), Some(&30));
        assert_eq!(dst3.val_count(), 4);
    }

    #[test]
    fn write_zipper_graft_masked_branches_test2() {
        // Case 4: Root the source zipper at `root` rather than `root:` so `get_focus_at(&[child_byte])`
        // must resolve the `:` child from a focus with a non-empty remaining key, then graft the
        // entire downstream subtree below that branch.
        let mut src: PathMap<i32> = PathMap::new();
        src.set_val_at(b"root:a:new_a", 10);
        src.set_val_at(b"root:a:nested:deep", 11);
        src.set_val_at(b"root:c:new_c", 30);
        src.set_val_at(b"root:e:unmasked", 50);

        let child_mask = ByteMask::from(b':');

        let mut dst: PathMap<i32> = PathMap::new();
        dst.set_val_at(b"root:a:old_a", 1);
        dst.set_val_at(b"root:b:old_b", 2);
        dst.set_val_at(b"root:c:old_c", 3);
        dst.set_val_at(b"root:d:old_d", 4);
        dst.set_val_at(b"root:z:old_z", 26);

        let mut wz = dst.write_zipper_at_path(b"root");
        let mut rz = src.read_zipper_at_path(b"root");
        wz.graft_masked_branches(&mut rz, child_mask, false);
        drop(wz);
        drop(rz);

        let rz = dst.read_zipper_at_path(b"root:");
        assert_eq!(rz.path_exists(), true);
        drop(rz);
        assert_eq!(dst.val_at(b"root:a:old_a"), None);
        assert_eq!(dst.val_at(b"root:a:new_a"), Some(&10));
        assert_eq!(dst.val_at(b"root:a:nested:deep"), Some(&11));
        assert_eq!(dst.val_at(b"root:b:old_b"), None);
        assert_eq!(dst.val_at(b"root:c:old_c"), None);
        assert_eq!(dst.val_at(b"root:c:new_c"), Some(&30));
        assert_eq!(dst.val_at(b"root:d:old_d"), None);
        assert_eq!(dst.val_at(b"root:z:old_z"), None);
        assert_eq!(dst.val_at(b"root:e:unmasked"), Some(&50));
    }

    #[test]
    fn write_zipper_graft_masked_branches_test3() {
        // Force the specialized `resulting_child_count > 2` path, while still including a masked child
        // that is missing from the source so we preserve the semantics of removing old destination data.
        let mut src: PathMap<i32> = PathMap::new();
        src.set_val_at(b"root:a:new_a", 10);
        src.set_val_at(b"root:c:new_c", 30);
        src.set_val_at(b"root:d:new_d", 40);

        let child_mask = ByteMask::from_iter([b'a', b'b', b'c', b'd']);

        let mut dst: PathMap<i32> = PathMap::new();
        dst.set_val_at(b"root:a:old_a", 1);
        dst.set_val_at(b"root:b:old_b", 2);
        dst.set_val_at(b"root:c:old_c", 3);
        dst.set_val_at(b"root:d:old_d", 4);
        dst.set_val_at(b"root:z:old_z", 26);

        let mut wz = dst.write_zipper_at_path(b"root:");
        let rz = src.read_zipper_at_path(b"root:");
        wz.graft_masked_branches(&rz, child_mask, false);
        drop(wz);

        assert_eq!(dst.val_at(b"root:a:old_a"), None);
        assert_eq!(dst.val_at(b"root:a:new_a"), Some(&10));
        assert_eq!(dst.val_at(b"root:b:old_b"), None);
        assert_eq!(dst.val_at(b"root:c:old_c"), None);
        assert_eq!(dst.val_at(b"root:c:new_c"), Some(&30));
        assert_eq!(dst.val_at(b"root:d:old_d"), None);
        assert_eq!(dst.val_at(b"root:d:new_d"), Some(&40));
        assert_eq!(dst.val_at(b"root:z:old_z"), Some(&26));
    }

    /// Issue #85: the ≥3-bit path of `graft_masked_branches` must materialize a dangling focus.
    #[test]
    fn graft_masked_branches_three_bits_at_dangling_focus() {
        use crate::utils::BitMask;
        fn mk(keys: &[&[u8]]) -> PathMap<()> {
            let mut m = PathMap::new();
            for k in keys { m.set_val_at(k, ()); }
            m
        }
        fn keys(m: &PathMap<()>) -> Vec<String> {
            m.iter().map(|(k, _)| String::from_utf8_lossy(&k).into_owned()).collect()
        }
        fn dangling_c() -> PathMap<()> {
            let mut m = mk(&[b"ca", b"cb", b"d"]);
            { let mut wz = m.write_zipper(); wz.descend_to(b"c"); wz.remove_branches(false); }
            assert_eq!(keys(&m), ["d"]);
            m
        }
        fn mask(bytes: &[u8]) -> ByteMask {
            let mut m = ByteMask::EMPTY;
            for b in bytes { m.set_bit(*b); }
            m
        }

        let mut m = dangling_c();
        let o = mk(&[b"ax", b"bx", b"dx"]);
        {
            let mut wz = m.write_zipper();
            wz.descend_to(b"c");
            wz.graft_masked_branches(&o.read_zipper(), mask(b"abd"), false);
        }
        assert_eq!(keys(&m), ["cax", "cbx", "cdx", "d"]);

        //The one- and two-bit paths have a separate implementation at the same dangling focus.
        let mut m = dangling_c();
        let o = mk(&[b"ax", b"bx", b"dx"]);
        {
            let mut wz = m.write_zipper();
            wz.descend_to(b"c");
            wz.graft_masked_branches(&o.read_zipper(), mask(b"ab"), false);
        }
        assert_eq!(keys(&m), ["cax", "cbx", "d"]);

        //The ≥3-bit path also works at a genuinely absent focus; it must not rely on a sentinel.
        let mut m = mk(&[b"d"]);
        let o = mk(&[b"ax", b"bx", b"dx"]);
        {
            let mut wz = m.write_zipper();
            wz.descend_to(b"c");
            wz.graft_masked_branches(&o.read_zipper(), mask(b"abd"), false);
        }
        assert_eq!(keys(&m), ["cax", "cbx", "cdx", "d"]);
    }

    /// `prune_path` that restructures the focus's parent node, so that the focus key runs through a
    /// child node; the next write must go into that node, not beside it in the parent
    #[test]
    fn write_after_prune_path_restructures_parent() {
        let mut map = PathMap::<u64>::new();
        for p in [&[0u8, 1, 0, 1, 0, 0][..], &[0, 1, 0, 1], &[], &[0, 1, 0, 0], &[1, 0, 0, 1, 0, 0]] {
            map.set_val_at(p, 1);
        }
        {
            let mut wz = map.write_zipper_at_path(&[0u8]);
            wz.remove_val(false);
            wz.descend_to_byte(1);
            wz.descend_to_byte(1);
            wz.ascend_byte();
            wz.descend_to_byte(0);
            wz.graft_masked_branches(&PathMap::new().read_zipper(), ByteMask::from_iter([0u8, 1, 2]), true);
            wz.prune_path();
            //The node stack must reach the deepest node along the focus key
            let key = wz.z.key.node_key();
            if let Some((consumed, child)) = wz.z.focus_stack.top().unwrap().node_get_child(key) {
                assert!(consumed == key.len() || child.is_empty(), "focus key {key:?} runs through an undescended child");
            }
            wz.set_val(3);
        }
        crate::trie_node::assert_valid_trie(map.root());
        let got: Vec<(Vec<u8>, u64)> = map.iter().map(|(k, v)| (k.to_vec(), *v)).collect();
        assert_eq!(got, vec![(vec![], 1), (vec![0, 1, 0], 3), (vec![1, 0, 0, 1, 0, 0], 1)]);
    }

    /// `graft_masked_branches` at a focus that `prune_path` just removed, below a zipper root that
    /// survives as a dangling path.  The focus key then runs through that empty node; the
    /// branches must land at the focus, not in the node above it
    #[test]
    fn graft_masked_branches_after_prune_path_below_root() {
        let mut src = PathMap::<u64>::new();
        for b in [0u8, 1, 3] { src.set_val_at(&[b], b as u64 + 1); }
        let mut other = PathMap::<u64>::new();
        other.set_val_at(&[0u8], 0);
        other.set_val_at(&[0u8; 39], 0);
        other.set_val_at(&[0u8; 7], 0);
        let mut map = PathMap::<u64>::new();
        {
            let mut z = map.write_zipper_at_path(&[0u8, 0]);
            z.descend_to(&[0u8, 0]);
            z.graft_masked_branches(&other.read_zipper(), ByteMask::from_iter([0u8]), false);
            z.graft_masked_branches(&PathMap::new().read_zipper(), ByteMask::from_iter([0u8, 1, 3]), true);
            assert_eq!(z.prune_path(), 2);
            assert!(!z.path_exists());
            z.graft_masked_branches(&src.read_zipper(), ByteMask::from_iter([0u8, 1, 3]), false);
        }
        let got: Vec<(Vec<u8>, u64)> = map.iter().map(|(k, v)| (k.to_vec(), *v)).collect();
        assert_eq!(got, vec![(vec![0, 0, 0, 0, 0], 1), (vec![0, 0, 0, 0, 1], 2), (vec![0, 0, 0, 0, 3], 4)]);
    }


    /// Joining child slots whose onward nodes are empty, as left by dropped head writers
    #[test]
    fn join_k_path_into_empty_child_nodes() {
        let mut map = PathMap::<u64>::new();
        map.set_val_at(&[0, 0], 1);
        {
            let zh = map.zipper_head();
            let _w0 = zh.write_zipper_at_exclusive_path(&[0, 2]).unwrap();
            let _w1 = zh.write_zipper_at_exclusive_path(&[1, 2]).unwrap();
        }
        map.write_zipper().join_k_path_into(1, false);
        assert_eq!(map.val_at(&[0]), Some(&1));
        assert_eq!(map.val_count(), 1);
    }
    /// `graft_child_maps` and `graft_masked_branches` below a root path too long for one node key
    #[test]
    fn graft_child_maps_long_root() {
        for root_len in [47usize, 48, 60, 200] {
            let root = vec![0u8; root_len];
            let mut map = PathMap::<u64>::new();
            {
                let mut wz = map.write_zipper_at_path(&root);
                wz.graft_child_maps(ByteMask::from_iter([1u8, 3]), [PathMap::single([2u8], 5), PathMap::single([], 6)], false);
            }
            let mut want = root.clone();
            want.extend([1u8, 2]);
            assert_eq!(map.val_at(&want), Some(&5), "root {root_len}");
            want.truncate(root_len);
            want.push(3);
            assert_eq!(map.val_at(&want), Some(&6), "root {root_len}");

            let mut src = PathMap::<u64>::new();
            src.set_val_at([4u8, 4], 9);
            let mut map = PathMap::<u64>::new();
            {
                let mut wz = map.write_zipper_at_path(&root);
                wz.graft_masked_branches(&src.read_zipper(), ByteMask::from_iter([4u8]), false);
            }
            let mut want = root.clone();
            want.extend([4u8, 4]);
            assert_eq!(map.val_at(&want), Some(&9), "root {root_len}");
        }
    }

    #[test]
    fn set_val_at_below_long_missing_focus() {
        for focus_len in [48usize, 60, 200] {
            let focus = vec![0u8; focus_len];
            let child_path = vec![1u8; 96];
            let mut map = PathMap::<u64>::new();
            {
                let mut zipper = map.write_zipper_at_path(&focus);
                assert_eq!(zipper.set_val_at(&child_path, 7), None);
            }
            let mut full_path = focus;
            full_path.extend_from_slice(&child_path);
            assert_eq!(map.val_at(&full_path), Some(&7));
            assert_eq!(map.set_val_at(&full_path, 8), Some(7));
            assert_eq!(map.val_at(&full_path), Some(&8));
        }
    }

    #[test]
    fn set_val_at_through_child_below_focus() {
        // https://github.com/Adam-Vandervorst/PathMap/issues/175
        let mut map = PathMap::<()>::new();
        {
            let mut wz = map.write_zipper();
            wz.descend_to(b"x");
            assert_eq!(wz.set_val_at(b"ab", ()), None);
            assert_eq!(wz.set_val_at(b"ac", ()), None);
            assert_eq!(wz.set_val_at(b"ab", ()), Some(()));
        }
        assert_eq!(map.val_count(), 2);
        assert_eq!(map.val_at(b"xab"), Some(&()));
        assert_eq!(map.val_at(b"xac"), Some(&()));

        let mut map = PathMap::<u64>::new();
        {
            let mut wz = map.write_zipper();
            wz.descend_to([1u8, 2]);
            assert_eq!(wz.set_val_at([3u8, 2], 0), None);
            assert_eq!(wz.set_val_at([3u8, 0, 3], 1), None);
            assert_eq!(wz.set_val_at([3u8, 2], 2), Some(0));
            assert_eq!(wz.set_val_at([2u8], 3), None);
        }
        assert_eq!(map.val_count(), 3);
        assert_eq!(map.val_at([1u8, 2, 3, 2]), Some(&2));
        assert_eq!(map.val_at([1u8, 2, 3, 0, 3]), Some(&1));
        assert_eq!(map.val_at([1u8, 2, 2]), Some(&3));
    }

    #[test]
    fn set_val_at_through_child_below_long_focus() {
        // As above, but the last path is long enough that the focus and path don't fit one node key
        let focus = [0u8; 40];
        let long_path = b"ab12345678";
        let mut map = PathMap::<u64>::new();
        {
            let mut wz = map.write_zipper();
            wz.descend_to(&focus);
            assert_eq!(wz.set_val_at(b"ab", 0), None);
            assert_eq!(wz.set_val_at(b"ac", 1), None);
            assert_eq!(wz.set_val_at(long_path, 2), None);
            assert_eq!(wz.set_val_at(long_path, 3), Some(2));
        }
        assert_eq!(map.val_count(), 3);
        for (path, val) in [(&b"ab"[..], 0), (b"ac", 1), (long_path, 3)] {
            let mut full_path = focus.to_vec();
            full_path.extend_from_slice(path);
            assert_eq!(map.val_at(&full_path), Some(&val));
        }
    }

    #[test]
    fn set_val_at_through_shared_child_keeps_clone_unchanged() {
        let mut map = PathMap::<u64>::new();
        {
            let mut wz = map.write_zipper();
            wz.descend_to(b"x");
            wz.set_val_at(b"ab", 0);
            wz.set_val_at(b"ac", 1);
        }
        let snapshot = map.clone();
        {
            let mut wz = map.write_zipper();
            wz.descend_to(b"x");
            assert_eq!(wz.set_val_at(b"ab", 2), Some(0));
            assert_eq!(wz.set_val_at(b"ad", 3), None);
            assert_eq!(wz.path(), b"x");
        }
        assert_eq!(map.val_count(), 3);
        assert_eq!(map.val_at(b"xab"), Some(&2));
        assert_eq!(map.val_at(b"xac"), Some(&1));
        assert_eq!(map.val_at(b"xad"), Some(&3));
        assert_eq!(snapshot.val_count(), 2);
        assert_eq!(snapshot.val_at(b"xab"), Some(&0));
        assert_eq!(snapshot.val_at(b"xac"), Some(&1));
        assert_eq!(snapshot.val_at(b"xad"), None);
    }

    #[test]
    fn set_val_at_through_child_at_node_key_length_boundary() {
        let focus = [0u8; 40];
        for combined_len in [MAX_NODE_KEY_BYTES, MAX_NODE_KEY_BYTES + 1] {
            let mut path = b"ab".to_vec();
            path.resize(combined_len - focus.len(), b'1');
            let mut map = PathMap::<u64>::new();
            {
                let mut wz = map.write_zipper();
                wz.descend_to(&focus);
                assert_eq!(wz.set_val_at(b"ab", 0), None);
                assert_eq!(wz.set_val_at(b"ac", 1), None);
                assert_eq!(wz.set_val_at(&path, 2), None);
                assert_eq!(wz.set_val_at(&path, 3), Some(2));
                assert_eq!(wz.path(), focus);
                assert_eq!(wz.val_at(b"ab"), Some(&0));
                assert_eq!(wz.val_at(b"ac"), Some(&1));
                assert_eq!(wz.val_at(&path), Some(&3));
            }
            assert_eq!(map.val_count(), 3);
            for (suffix, val) in [(&b"ab"[..], 0), (b"ac", 1), (&path, 3)] {
                let mut full_path = focus.to_vec();
                full_path.extend_from_slice(suffix);
                assert_eq!(map.val_at(&full_path), Some(&val));
            }
        }
    }

    #[test]
    fn set_val_at_empty_path_sets_focus() {
        let mut map = PathMap::<u64>::new();
        {
            let mut zipper = map.write_zipper_at_path(b"focus");
            assert_eq!(zipper.set_val_at(&[], 7), None);
            assert_eq!(zipper.set_val_at(&[], 8), Some(7));
        }
        assert_eq!(map.val_at(b"focus"), Some(&8));
        {
            let mut zipper = map.write_zipper();
            assert_eq!(zipper.set_val_at(&[], 9), None);
            assert_eq!(zipper.set_val_at(&[], 10), Some(9));
        }
        assert_eq!(map.val_at([]), Some(&10));
        assert_eq!(map.val_at(b"focus"), Some(&8));
    }

    /// lean/FINDINGS.md #15, `graft_child_maps_dense`: grafting nothing must neither create nor
    /// destroy a location, and `graft_child_maps` must not abort on a dense destination.
    ///
    /// The contract for one masked branch is that of `graft` at that branch: the source's
    /// contents and value replace whatever was there.  A source with nothing at the branch
    /// (absent, or a dangling path) therefore empties an existing branch -- which then survives
    /// as a dangling path, exactly as after `graft` of an empty source -- and leaves an absent
    /// branch absent.  `remove_unset` removes the unset branches outright first.
    #[test]
    fn graft_child_maps_dense() {
        use crate::utils::BitMask;
        fn mask(bytes: &[u8]) -> ByteMask {
            let mut m = ByteMask::EMPTY;
            for b in bytes { m.set_bit(*b); }
            m
        }
        fn dump(m: &PathMap<u64>) -> Vec<(Vec<u8>, Option<u64>)> {
            // Every location, dangling ones included, with its value.
            let mut z = m.read_zipper();
            let mut out = Vec::new();
            while z.to_next_step() { out.push((z.path().to_vec(), z.val().copied())); }
            out
        }
        fn mk(kvs: &[(&[u8], u64)]) -> PathMap<u64> {
            let mut m = PathMap::new();
            for (k, v) in kvs { m.set_val_at(k, *v); }
            m
        }

        // (a) A dense destination (>= 3 branches) used to reach `node_get_child_mut` with an
        //     empty key and abort.
        let mut dst = mk(&[(&[0, 0], 1), (&[1, 0], 1), (&[2, 0], 1), (&[3, 0], 1)]);
        let child = mk(&[(&[], 7), (&[3], 8)]);
        dst.write_zipper().graft_child_maps(mask(&[0]), vec![child], false);
        assert_eq!(dump(&dst), vec![
            (vec![0], Some(7)), (vec![0, 3], Some(8)),
            (vec![1], None), (vec![1, 0], Some(1)),
            (vec![2], None), (vec![2, 0], Some(1)),
            (vec![3], None), (vec![3, 0], Some(1)),
        ]);

        // (b) Empty maps at a non-existent focus: nothing is created, both with and without
        //     `remove_unset`, and the same for `graft_masked_branches` from an empty source.
        for remove_unset in [true, false] {
            let mut m = mk(&[(&[1], 1)]);
            {
                let mut wz = m.write_zipper();
                wz.descend_to(&[0u8, 0]);
                wz.graft_child_maps(mask(&[0, 1, 2]), vec![PathMap::new(); 3], remove_unset);
                assert!(!wz.path_exists());
            }
            assert_eq!(dump(&m), vec![(vec![1], Some(1))]);
        }
        for bits in [&[0u8][..], &[0, 2], &[0, 2, 3]] {
            let mut m = mk(&[(&[1], 1)]);
            let src = mk(&[(&[1, 0], 5)]);
            {
                let mut wz = m.write_zipper();
                wz.descend_to(&[2u8, 2]);
                wz.graft_masked_branches(&src.read_zipper(), mask(bits), false);
                assert!(!wz.path_exists(), "{bits:?}");
            }
            assert_eq!(dump(&m), vec![(vec![1], Some(1))], "{bits:?}");
        }

        // (c) A masked branch the source lacks is emptied but its location survives; a branch
        //     the source has is replaced, value included (and a missing source value removes the
        //     old one).  One-, two- and three-bit masks take different code paths.
        let src = mk(&[(&[1, 0], 5)]);
        for bits in [&[0u8][..], &[0, 1], &[0, 1, 2]] {
            let mut m = mk(&[(&[0], 9), (&[0, 7], 9), (&[1], 1), (&[1, 1], 1), (&[3], 3)]);
            m.write_zipper().graft_masked_branches(&src.read_zipper(), mask(bits), false);
            let mut expected = vec![(vec![0], None)];
            if bits.contains(&1) {
                expected.extend([(vec![1], None), (vec![1, 0], Some(5))]);
            } else {
                expected.extend([(vec![1], Some(1)), (vec![1, 1], Some(1))]);
            }
            expected.push((vec![3], Some(3)));
            assert_eq!(dump(&m), expected, "{bits:?}");
        }
        // A source whose focus is a bare value (no node) or a dangling path takes yet another
        // path, and must behave as an empty source.
        for src in [mk(&[(&[], 4)]), { let mut s = PathMap::<u64>::new(); s.write_zipper().create_path(); s }] {
            let mut m = mk(&[(&[0], 9), (&[0, 7], 9), (&[1], 1), (&[3], 3)]);
            m.write_zipper().graft_masked_branches(&src.read_zipper(), mask(&[0, 1, 2]), false);
            assert_eq!(dump(&m), vec![(vec![0], None), (vec![1], None), (vec![3], Some(3))]);
        }
        // With `remove_unset` the branches go outright.
        let mut m = mk(&[(&[0], 9), (&[0, 7], 9), (&[1], 1), (&[3], 3)]);
        m.write_zipper().graft_masked_branches(&src.read_zipper(), mask(&[0, 1, 2]), true);
        assert_eq!(dump(&m), vec![(vec![1], None), (vec![1, 0], Some(5))]);

        // (d) `graft_child_maps` fed the source's own child subtries agrees with (c).
        for bits in [&[0u8][..], &[0, 1], &[0, 1, 2]] {
            let maps: Vec<PathMap<u64>> = bits.iter().map(|b| {
                let mut z = src.read_zipper();
                z.descend_to_byte(*b);
                z.make_map()
            }).collect();
            let mut m = mk(&[(&[0], 9), (&[0, 7], 9), (&[1], 1), (&[1, 1], 1), (&[3], 3)]);
            let mut reference = m.clone();
            m.write_zipper().graft_child_maps(mask(bits), maps, false);
            reference.write_zipper().graft_masked_branches(&src.read_zipper(), mask(bits), false);
            assert_eq!(dump(&m), dump(&reference), "{bits:?}");
        }
        // A map with contents but no root value removes the old value; an empty map empties
        // the branch and keeps the location.
        let mut m = mk(&[(&[0], 9), (&[0, 7], 9), (&[1], 1)]);
        m.write_zipper().graft_child_maps(mask(&[0]), vec![mk(&[(&[3], 3)])], false);
        assert_eq!(dump(&m), vec![(vec![0], None), (vec![0, 3], Some(3)), (vec![1], Some(1))]);
        let mut m = mk(&[(&[0], 9), (&[0, 7], 9), (&[1], 1)]);
        m.write_zipper().graft_child_maps(mask(&[0]), vec![PathMap::new()], false);
        assert_eq!(dump(&m), vec![(vec![0], None), (vec![1], Some(1))]);
    }

    #[test]
    fn graft_masked_branches_covered_mask_with_dangling_children() {
        let mut src = PathMap::<u64>::new();
        src.create_path([0]);
        src.set_val_at([80, 4], 5);
        src.create_path([200]);

        let mut dst = PathMap::from_iter([
            (vec![0], 9), (vec![0, 7], 9), (vec![80], 1),
            (vec![80, 1], 1), (vec![255], 3),
        ]);
        dst.write_zipper().graft_masked_branches(
            &src.read_zipper(), ByteMask::from_iter([0, 80, 200]), false,
        );

        // All masked locations exist in the source, but only one has content.
        // Emptying an existing destination branch preserves its location;
        // grafting a dangling child at an absent branch must not create it.
        assert!(dst.path_exists_at([0]));
        assert_eq!(dst.val_at([0]), None);
        assert!(!dst.path_exists_at([0, 7]));
        assert_eq!(dst.val_at([80]), None);
        assert!(!dst.path_exists_at([80, 1]));
        assert_eq!(dst.val_at([80, 4]), Some(&5));
        assert!(!dst.path_exists_at([200]));
        assert_eq!(dst.val_at([255]), Some(&3));
    }

    #[test]
    fn write_zipper_graft_masked_branches_test4() {
        // Upper bound 0: remove_unset=true with an empty mask.
        let src: PathMap<i32> = PathMap::new();

        let mut dst: PathMap<i32> = PathMap::new();
        dst.set_val_at(b"root:a:old_a", 1);
        dst.set_val_at(b"root:b:old_b", 2);

        let mut wz = dst.write_zipper_at_path(b"root:");
        let rz = src.read_zipper_at_path(b"root:");
        wz.graft_masked_branches(&rz, ByteMask::EMPTY, true);
        drop(wz);

        assert_eq!(dst.val_at(b"root:a:old_a"), None);
        assert_eq!(dst.val_at(b"root:b:old_b"), None);
        let rz = dst.read_zipper_at_path(b"root:");
        assert_eq!(rz.child_count(), 0);
    }

    #[test]
    fn write_zipper_graft_masked_branches_test5() {
        // Upper bound 2: remove_unset=false with one preserved child and one masked child.
        let mut src: PathMap<i32> = PathMap::new();
        src.set_val_at(b"root:a:new_a", 10);

        let mut dst: PathMap<i32> = PathMap::new();
        dst.set_val_at(b"root:a:old_a", 1);
        dst.set_val_at(b"root:z:old_z", 26);

        let mut wz = dst.write_zipper_at_path(b"root:");
        let rz = src.read_zipper_at_path(b"root:");
        wz.graft_masked_branches(&rz, ByteMask::from(b'a'), false);
        drop(wz);

        assert_eq!(dst.val_at(b"root:a:old_a"), None);
        assert_eq!(dst.val_at(b"root:a:new_a"), Some(&10));
        assert_eq!(dst.val_at(b"root:z:old_z"), Some(&26));
    }

    /// Focussed on child values associated with the branches
    #[test]
    fn write_zipper_graft_masked_branches_test6() {
        let mut src: PathMap<i32> = PathMap::new();
        src.set_val_at(b"abcdefg", 0);
        src.set_val_at(b"hijklmnop", 1);
        src.set_val_at(b"qrstuwvxyz", 2);
        src.set_val_at(b"0", 3);
        src.set_val_at(b"1", 4);
        src.set_val_at(b"2", 5);
        src.set_val_at(b"3", 6);
        src.set_val_at(b"4", 7);
        src.set_val_at(b"5", 8);
        src.set_val_at(b"6789", 9);

        let child_mask = ByteMask::from_iter([
            b'a', b'h', b'q', b'0', b'1', b'2', b'3', b'4', b'5', b'6'
        ]);

        let mut dst: PathMap<i32> = PathMap::new();
        let mut wz = dst.write_zipper();
        let rz = src.read_zipper();
        wz.graft_masked_branches(&rz, child_mask, false);
        drop(wz);

        assert_eq!(dst.val_at(b"abcdefg"), Some(&0));
        assert_eq!(dst.val_at(b"hijklmnop"), Some(&1));
        assert_eq!(dst.val_at(b"qrstuwvxyz"), Some(&2));
        assert_eq!(dst.val_at(b"0"), Some(&3));
        assert_eq!(dst.val_at(b"1"), Some(&4));
        assert_eq!(dst.val_at(b"2"), Some(&5));
        assert_eq!(dst.val_at(b"3"), Some(&6));
        assert_eq!(dst.val_at(b"4"), Some(&7));
        assert_eq!(dst.val_at(b"5"), Some(&8));
        assert_eq!(dst.val_at(b"6789"), Some(&9));
    }

    #[derive(Debug, PartialEq)]
    enum ProbeState {
        Original,
        Cloned,
        Joined,
        Met,
        Subtracted,
    }

    /// Test object to record what happens to a value in the trie during some algebraic ops
    #[derive(Debug, PartialEq)]
    struct LatticeProbe(ProbeState);

    impl Clone for LatticeProbe {
        fn clone(&self) -> Self {
            Self(ProbeState::Cloned)
        }
    }

    impl Lattice for LatticeProbe {
        fn pjoin(&self, other: &Self) -> AlgebraicResult<Self> {
            let _ = other;
            AlgebraicResult::Element(Self(ProbeState::Joined))
        }

        fn pmeet(&self, other: &Self) -> AlgebraicResult<Self> {
            let _ = other;
            AlgebraicResult::Element(Self(ProbeState::Met))
        }
    }

    impl DistributiveLattice for LatticeProbe {
        fn psubtract(&self, other: &Self) -> AlgebraicResult<Self> {
            let _ = other;
            AlgebraicResult::Element(Self(ProbeState::Subtracted))
        }
    }

    #[test]
    fn write_zipper_shared_root_skips_lattice_methods() {
        let mut join_map = PathMap::single(b"k", LatticeProbe(ProbeState::Original));
        let join_source = join_map.clone();
        let join_status = join_map
            .write_zipper()
            .join_into(&join_source.read_zipper());
        assert_eq!(join_status, AlgebraicStatus::Identity);
        assert_eq!(join_map.get(b"k"), Some(&LatticeProbe(ProbeState::Original)));

        let mut join_map = PathMap::single(b"k", LatticeProbe(ProbeState::Original));
        let join_source = join_map.clone();
        let join_status = join_map.write_zipper().join_map_into(join_source);
        assert_eq!(join_status, AlgebraicStatus::Identity);
        assert_eq!(join_map.get(b"k"), Some(&LatticeProbe(ProbeState::Original)));

        let mut meet_map = PathMap::single(b"k", LatticeProbe(ProbeState::Original));
        let meet_source = meet_map.clone();
        let meet_status = meet_map
            .write_zipper()
            .meet_into(&meet_source.read_zipper(), true);
        assert_eq!(meet_status, AlgebraicStatus::Identity);
        assert_eq!(meet_map.get(b"k"), Some(&LatticeProbe(ProbeState::Original)));

        let mut subtract_map = PathMap::single(b"k", LatticeProbe(ProbeState::Original));
        let subtract_source = subtract_map.clone();
        let subtract_status = subtract_map
            .write_zipper()
            .subtract_into(&subtract_source.read_zipper(), true);
        assert_eq!(subtract_status, AlgebraicStatus::None);
        assert_eq!(subtract_map.get(b"k"), None);
    }

    crate::zipper::zipper_moving_tests::zipper_moving_tests!(write_zipper,
        |keys: &[&[u8]]| {
            let mut btm = PathMap::new();
            keys.iter().for_each(|k| { btm.set_val_at(k, ()); });
            btm
        },
        |btm: &mut PathMap<()>, path: &[u8]| -> WriteZipperUntracked<(), GlobalAlloc> {
            btm.write_zipper_at_path(path)
    });

    crate::zipper::zipper_moving_tests::zipper_val_at_tests!(write_zipper,
        |keys: &[&[u8]]| {
            let mut btm = PathMap::new();
            keys.iter().for_each(|k| { btm.set_val_at(k, ()); });
            btm
        },
        |btm: &mut PathMap<()>, path: &[u8]| -> WriteZipperUntracked<(), GlobalAlloc> {
            btm.write_zipper_at_path(path)
    });

    crate::zipper::zipper_iteration_tests::zipper_iteration_tests!(write_zipper_owned,
        |keys: &[&[u8]]| {
            let mut btm = PathMap::new();
            keys.iter().for_each(|k| { btm.set_val_at(k, ()); });
            btm
        },
        |btm: &mut PathMap<()>, path: &[u8]| -> WriteZipperOwned<()> {
            btm.clone().into_write_zipper(path)
    });

    /// Joining into an empty destination must graft the nonempty source rather than report that
    /// the destination is already the result.
    #[test]
    fn write_zipper_join_into_empty_destination() {
        let mut src = PathMap::<u64>::new();
        src.insert(&[0u8, 0, 0, 0], 7);
        src.insert(&[0u8, 0, 1], 8);
        let mut rz = src.read_zipper();
        rz.descend_to(&[0u8]);

        let mut empty = PathMap::<u64>::new();
        let status = { let mut wz = empty.write_zipper(); wz.join_into(&rz) };
        assert_eq!(status, AlgebraicStatus::Element);
        assert_eq!(empty.val_count(), 2);
        assert_eq!(empty.val_at(&[0u8, 0, 0]), Some(&7));
        assert_eq!(empty.val_at(&[0u8, 1]), Some(&8));

        let mut dangling = PathMap::<u64>::new();
        dangling.create_path(&[3u8]);
        let status = { let mut wz = dangling.write_zipper_at_path(&[3u8]); wz.join_into(&rz) };
        assert_eq!(status, AlgebraicStatus::Element);
        assert_eq!(dangling.val_count(), 2);
        assert_eq!(dangling.val_at(&[3u8, 0, 0, 0]), Some(&7));
        assert_eq!(dangling.val_at(&[3u8, 0, 1]), Some(&8));
    }

    /// Verifies that `ascend_until` and `ascend_until_branch` return a write zipper in
    /// a usable root state: the root value remains readable, replaceable, and removable,
    /// while values outside the zipper's rooted subtrie remain unchanged.
    #[test]
    fn write_zipper_ascend_until_normalises_at_the_root() {
        let ups: Vec<(&str, fn(&mut WriteZipperUntracked<'_, '_, u64>) -> usize)> = vec![
            ("ascend_until", |wz| wz.ascend_until()),
            ("ascend_until_branch", |wz| wz.ascend_until_branch()),
        ];
        for (label, up) in ups {
            let mut map = PathMap::<u64>::new();
            map.insert(&[2u8, 2, 0, 2], 52);
            let mut wz = map.write_zipper_at_path(&[2u8, 1]);
            wz.get_val_or_set_mut_with(|| 198);   //a value at the zipper's root [2,1]
            wz.move_to_path(&[2u8, 2, 1, 1]);     //off the trie
            wz.create_path();                     //materialise it
            let n = up(&mut wz);
            assert!(wz.at_root(), "{label}");
            assert_eq!(n, 4, "{label}");
            assert_eq!(wz.val(), Some(&198), "{label}");
            assert!(wz.is_val(), "{label}");
            //Writing at the root must work too
            assert_eq!(wz.set_val(199), Some(198), "{label}");
            assert_eq!(wz.remove_val(false), Some(199), "{label}");
            drop(wz);
            assert_eq!(map.val_at(&[2u8, 1]), None, "{label}");
            assert_eq!(map.val_at(&[2u8, 2, 0, 2]), Some(&52), "{label}");
        }
    }
    /// Exercises `meet_2` when one source is rooted at a dangling path: an empty node
    /// left behind by `create_path`. The intersection with an empty node is empty, so
    /// the operation returns `None` and does not graft anything.
    #[test]
    fn write_zipper_meet_2_with_an_empty_source_node() {
        for (label, b_keys, b_dangling) in [
            ("b holds a value below", &[&[0u8, 1][..]][..], &[][..]),
            ("b dangling too", &[][..], &[&[0u8][..]][..]),
            ("b empty", &[][..], &[][..]),
        ] {
            let mut a = PathMap::<u64>::new();
            a.create_path(&[0u8]);
            let mut b = PathMap::<u64>::new();
            for k in b_keys { b.insert(k, 2); }
            for k in b_dangling { b.create_path(k); }

            let mut dst = PathMap::<u64>::new();
            dst.insert(&[5u8], 9);
            let ra = a.read_zipper_at_path(&[0u8]);
            let rb = b.read_zipper_at_path(&[0u8]);
            let mut wz = dst.write_zipper();
            assert_eq!(wz.meet_2(&ra, &rb), AlgebraicStatus::None, "{label}");
            assert_eq!(wz.child_count(), 0, "{label}");
            drop(wz);
            assert_eq!(dst.val_count(), 0, "{label}");

            //With the operands swapped
            let mut dst = PathMap::<u64>::new();
            let mut wz = dst.write_zipper();
            assert_eq!(wz.meet_2(&rb, &ra), AlgebraicStatus::None, "{label}, swapped");
            drop(wz);
            assert_eq!(dst.val_count(), 0, "{label}, swapped");
        }
    }

    /// A map holding `extra` plus `{ca, cb}`, after `remove_branches(prune = false)` at "c": the node
    /// holding "c" now has a dangling child there, i.e. the empty sentinel.  With one extra key the
    /// parent is a LineListNode; with three or more it is a DenseByteNode carrying the sentinel in a CoFree.
    fn with_dangling_c(extra: &[&[u8]]) -> PathMap<()> {
        let mut m = PathMap::<()>::new();
        for k in [b"ca".as_slice(), b"cb"] { m.set_val_at(k, ()); }
        for k in extra { m.set_val_at(k, ()); }
        let mut wz = m.write_zipper(); wz.descend_to(b"c"); wz.remove_branches(false); drop(wz);
        let mut rz = m.read_zipper(); rz.descend_to(b"c");
        assert!(rz.path_exists());
        m
    }
    fn lln_with_dangling_child() -> PathMap<()> { with_dangling_c(&[b"d"]) }
    fn dense_with_dangling_child() -> PathMap<()> { with_dangling_c(&[b"d", b"e", b"f"]) }
    fn unit_keys(m: &PathMap<()>) -> Vec<Vec<u8>> {
        m.iter().map(|(k, _)| k).collect()
    }
    fn assert_dangling_path(m: &PathMap<()>, path: &[u8]) {
        let mut rz = m.read_zipper();
        rz.descend_to(path);
        assert!(rz.path_exists(), "dangling path {path:?} was pruned");
        assert!(!rz.is_val(), "dangling path {path:?} unexpectedly has a value");
        assert_eq!(rz.child_count(), 0, "dangling path {path:?} unexpectedly has children");
    }
    fn make_dangling_path_map(paths: &[&[u8]]) -> PathMap<()> {
        let mut m = PathMap::<()>::new();
        for path in paths { assert!(m.create_path(path)); }
        m
    }

    /// Joining into a dense node whose child at that byte is a dangling sentinel
    #[test]
    fn write_zipper_join_into_dangling_dense_child() {
        let mut other = PathMap::<()>::new(); other.set_val_at(b"ca", ());
        let joined = dense_with_dangling_child().join(&other);
        let expected = vec![b"ca".to_vec(), b"d".to_vec(), b"e".to_vec(), b"f".to_vec()];
        assert_eq!(unit_keys(&joined), expected);
        assert_valid_trie(joined.root());

        let mut m = dense_with_dangling_child();
        m.write_zipper().join_into(&other.read_zipper());
        assert_eq!(unit_keys(&m), expected);
        assert_valid_trie(m.root());

        //Symmetric: the dangling child arrives from the *other* operand
        let mut dense = PathMap::<()>::new();
        for k in [b"ca".as_slice(), b"d", b"e", b"f"] { dense.set_val_at(k, ()); }
        let joined = dense.join(&lln_with_dangling_child());
        assert_eq!(unit_keys(&joined), expected);
        assert_eq!(joined.iter().count(), 4);
        assert_valid_trie(joined.root());
        dense.write_zipper().join_into(&lln_with_dangling_child().read_zipper());
        assert_eq!(unit_keys(&dense), expected);
        assert_eq!(dense.iter().count(), 4);
        assert_valid_trie(dense.root());
    }

    fn assert_drop_head_case(source: PathMap<()>, expected: &[&[u8]]) {
        let expected: Vec<Vec<u8>> = expected.iter().map(|key| key.to_vec()).collect();
        let expected_status = !expected.is_empty();

        let mut without_pruning = source.clone();
        assert_eq!(without_pruning.write_zipper().join_k_path_into(1, false), expected_status);
        assert_eq!(unit_keys(&without_pruning), expected, "join_k_path_into(prune = false)");
        assert_valid_trie(without_pruning.root());

        let mut with_pruning = source;
        assert_eq!(with_pruning.write_zipper().join_k_path_into(1, true), expected_status);
        assert_eq!(unit_keys(&with_pruning), expected, "join_k_path_into(prune = true)");
        assert_valid_trie(with_pruning.root());
    }

    /// Dropping head bytes over a dangling sentinel child, in both node types. Values at the cut
    /// become the focus value; values before it are discarded.
    #[test]
    fn write_zipper_drop_head_over_dangling_child() {
        //Both operations skip a dangling child while retaining downstream values.
        assert_drop_head_case(with_dangling_c(&[b"dx", b"dy", b"ex", b"fz"]), &[b"x", b"y", b"z"]); // DenseByteNode
        assert_drop_head_case(with_dangling_c(&[b"dx"]), &[b"x"]); // LineListNode

        //Issue #82's exact node shapes: the branches become empty, but the values at depth one
        //are joined into the focus value.
        assert_drop_head_case(dense_with_dangling_child(), &[b""]);
        assert_drop_head_case(lln_with_dangling_child(), &[b""]);

        //A root with no visible values and only the dangling path exercises the minimal empty result.
        assert_drop_head_case(with_dangling_c(&[]), &[]);
    }

    /// Randomized: no-prune removals sprinkle dangling sentinels through random tries; join must be
    /// the union of the value sets and join_k_path_into must be the head-dropped key set, with no panics
    /// and valid nodes throughout
    #[test]
    fn write_zipper_dangling_children_algebra_randomized() {
        #[cfg(miri)]
        const CASE_COUNT: usize = 2;
        #[cfg(not(miri))]
        const CASE_COUNT: usize = 600;

        use rand::prelude::*;
        let mut rng = StdRng::from_seed([11; 32]);
        for _ in 0..CASE_COUNT {
            let alphabet = rng.random_range(2..6u8);
            let gen_map = |rng: &mut StdRng| {
                let mut keys: Vec<Vec<u8>> = (0..rng.random_range(1..12)).map(|_| {
                    let len = rng.random_range(1..=5usize);
                    (0..len).map(|_| b'a' + rng.random_range(0..alphabet)).collect()
                }).collect();
                let mut m = PathMap::<()>::new();
                for k in &keys { m.set_val_at(k, ()); }
                keys.shuffle(rng);
                for k in keys.iter().take(keys.len() / 2) {
                    let cut = rng.random_range(0..k.len());
                    let mut wz = m.write_zipper(); wz.descend_to(&k[..cut]);
                    if rng.random_bool(0.5) { wz.remove_branches(false); } else { wz.remove_val(false); }
                }
                m
            };
            let a = gen_map(&mut rng);
            let b = gen_map(&mut rng);
            let keys = |m: &PathMap<()>| m.iter().map(|(k, _)| k).collect::<Vec<Vec<u8>>>();
            assert_valid_trie(a.root());
            assert_valid_trie(b.root());

            let mut expected = keys(&a); expected.extend(keys(&b)); expected.sort(); expected.dedup();
            let joined = a.join(&b);
            assert_eq!(keys(&joined), expected, "join");
            assert_valid_trie(joined.root());
            let mut a2 = a.clone();
            a2.write_zipper().join_into(&b.read_zipper());
            assert_eq!(keys(&a2), expected, "join_into");
            assert_valid_trie(a2.root());

            let k = rng.random_range(1..=2usize);
            // Values at depth k become the root value; shallower values are discarded.
            let mut expected: Vec<Vec<u8>> = keys(&a).into_iter().filter(|key| key.len() >= k).map(|key| key[k..].to_vec()).collect();
            expected.sort(); expected.dedup();
            let mut a3 = a.clone();
            a3.write_zipper().join_k_path_into(k, false);
            assert_eq!(keys(&a3), expected, "join_k_path_into({k})");
            assert_eq!(a3.val_count(), expected.len(), "join_k_path_into({k}) val_count");
            assert_valid_trie(a3.root());
        }
    }

    /// Joining two maps whose roots are allocated-but-empty nodes (here: emptied by `remove_branches`
    /// at the root).  `merge_list_nodes` used to `assume_init` an entry that was never written and then
    /// drop the garbage payload; the fault is only sometimes visible natively, always under miri.
    #[test]
    fn write_zipper_join_emptied_roots() {
        let emptied = || { let mut m = PathMap::<()>::new(); m.set_val_at(b"x", ()); assert!(m.write_zipper().remove_branches(false)); assert_eq!(m.iter().count(), 0); m };
        let joined = emptied().join(&emptied());
        assert_eq!(joined.iter().count(), 0);
        let mut a = emptied();
        a.write_zipper().join_into(&emptied().read_zipper());
        assert_eq!(a.iter().count(), 0);
        let mut plain = PathMap::<()>::new(); plain.set_val_at(b"yz", ());
        assert_eq!(emptied().join(&plain).iter().count(), 1);
        assert_eq!(plain.join(&emptied()).iter().count(), 1);
    }

    /// The same byte is a dangling path (no value, no onward node) in two DenseByteNodes being joined
    #[test]
    fn write_zipper_join_dangling_in_both_dense_nodes() {
        let dangling_c = || {
            let mut m = PathMap::<()>::new();
            for k in [b"ca".as_slice(), b"cb", b"d", b"e", b"f"] { m.set_val_at(k, ()); }
            let mut wz = m.write_zipper(); wz.descend_to(b"c"); wz.remove_branches(false); drop(wz);
            let mut rz = m.read_zipper(); rz.descend_to(b"c");
            assert!(rz.path_exists());
            m
        };
        let joined = dangling_c().join(&dangling_c());
        let expected = vec![b"d".to_vec(), b"e".to_vec(), b"f".to_vec()];
        assert_eq!(unit_keys(&joined), expected);
        assert_dangling_path(&joined, b"c");
        assert_valid_trie(joined.root());
        let mut a = dangling_c();
        a.write_zipper().join_into(&dangling_c().read_zipper());
        assert_eq!(unit_keys(&a), expected);
        assert_dangling_path(&a, b"c");
        assert_eq!(a.iter().count(), 3);
        assert_valid_trie(a.root());
    }

    /// `join_k_path_into` where the two slots of a LineListNode shorten onto the *same* key: the payloads
    /// must be merged.  Previously two value slots were left on one key (a path with two values:
    /// iteration reported it once, `val_count` twice).
    #[test]
    fn write_zipper_join_k_path_collapsing_keys() {
        let keys = |m: &PathMap<()>| m.iter().map(|(k, _)| k).collect::<Vec<Vec<u8>>>();

        let mut m = PathMap::<()>::new();
        for k in [b"aaaa".as_slice(), b"acaa"] { m.set_val_at(k, ()); }
        assert!(m.write_zipper().join_k_path_into(3, false));
        assert_eq!(keys(&m), vec![b"a".to_vec()]);
        assert_eq!(m.val_count(), 1);
        assert_valid_trie(m.root());

        //two children collapsing onto one key
        let mut m = PathMap::<()>::new();
        for k in [b"abx1".as_slice(), b"abx2", b"acx1", b"acx3"] { m.set_val_at(k, ()); }
        let mut wz = m.write_zipper(); wz.descend_to(b"a"); assert!(wz.join_k_path_into(1, false)); drop(wz);
        assert_eq!(keys(&m), vec![b"ax1".to_vec(), b"ax2".to_vec(), b"ax3".to_vec()]);
        assert_eq!(m.val_count(), 3);
        assert_valid_trie(m.root());

        //a value and a child on the same key is the legal representation and is left alone
        let mut m = PathMap::<()>::new();
        for k in [b"aaa".as_slice(), b"acab", b"acac"] { m.set_val_at(k, ()); }
        assert!(m.write_zipper().join_k_path_into(2, false));
        assert_eq!(keys(&m), vec![b"a".to_vec(), b"ab".to_vec(), b"ac".to_vec()]);
        assert_eq!(m.val_count(), 3);
    }

    /// Head-dropping is a join of the surviving subtries, so it must preserve dangling paths even
    /// when they collide.  This deliberately uses no values, keeping the question independent of
    /// any particular value lattice's treatment of its bottom element.
    #[test]
    fn write_zipper_join_k_path_dangling_paths() {
        //Both paths shorten to "d", so their join is one dangling path at "d".
        let mut m = make_dangling_path_map(&[b"abcd", b"dddd"]);
        assert!(m.write_zipper().join_k_path_into(3, false));
        assert_eq!(m.read_zipper().child_count(), 1);
        assert_dangling_path(&m, b"d");
        assert_valid_trie(m.root());

        //Dropping the complete paths leaves nothing downstream of the root, so the operation reports
        //false.  The root focus itself still exists, but it has neither a value nor any children.
        let mut m = make_dangling_path_map(&[b"abcd", b"dddd"]);
        let status = m.write_zipper().join_k_path_into(4, false);
        assert!(!status);
        assert!(m.is_empty());
        let rz = m.read_zipper();
        assert!(rz.path_exists());
        assert!(!rz.is_val());
        assert_eq!(rz.child_count(), 0);
        assert_valid_trie(m.root());

        //Distinct suffixes must both survive the join.
        let mut m = make_dangling_path_map(&[b"abcd", b"efgh"]);
        assert!(m.write_zipper().join_k_path_into(3, false));
        assert_eq!(m.read_zipper().child_count(), 2);
        assert_dangling_path(&m, b"d");
        assert_dangling_path(&m, b"h");
        assert_valid_trie(m.root());
    }

    /// An emptied root (`remove_branches` at the root always leaves a LineListNode) joined with an empty
    /// map whose root was materialized by a read (a dense node under `all_dense_nodes`): both orders,
    /// with and without a root value.  Exercises the empty∪empty paths of every node-type pairing.
    #[test]
    fn write_zipper_join_mixed_empty_roots() {
        let emptied = || { let mut m = PathMap::<()>::new(); m.set_val_at(b"x", ()); assert!(m.write_zipper().remove_branches(true)); m };
        let empty_with_root = || { let m = PathMap::<()>::new(); assert_eq!(m.iter().count(), 0); m };
        assert_eq!(emptied().join(&empty_with_root()).iter().count(), 0);
        assert_eq!(empty_with_root().join(&emptied()).iter().count(), 0);
        let mut a = emptied(); a.write_zipper().join_into(&empty_with_root().read_zipper()); assert_eq!(a.iter().count(), 0);
        let mut a = empty_with_root(); a.write_zipper().join_into(&emptied().read_zipper()); assert_eq!(a.iter().count(), 0);
        let mut a = emptied(); a.set_val_at(b"", ());
        assert_eq!(a.join(&empty_with_root()).iter().count(), 1);
        assert_eq!(empty_with_root().join(&a).iter().count(), 1);
    }

    /// `join_k_path_into` shortening two value keys onto a shared first byte must yield the canonical
    /// layout (Child@"a" -> {a, b}), not (Val@"aa", Val@"ab"): the latter defeats indexed descent and
    /// every catamorphism engine (the PR #31 iterative engine loops on it).
    #[test]
    fn write_zipper_drop_head_shared_first_byte_is_canonical() {
        use crate::morphisms::Catamorphism;
        let mut m = PathMap::<()>::new();
        for k in [b"aaa".as_slice(), b"bab"] { m.set_val_at(k, ()); }
        assert!(m.write_zipper().join_k_path_into(1, false));
        assert_eq!(m.iter().map(|(k, _)| k).collect::<Vec<Vec<u8>>>(), vec![b"aa".to_vec(), b"ab".to_vec()]);
        //indexed descent must reach both children below "a"
        let mut rz = m.read_zipper();
        rz.descend_to_byte(b'a');
        assert!(rz.path_exists());
        assert_eq!(rz.child_count(), 2);
        assert!(rz.descend_indexed_byte(1).is_some());
        //the (zipper-driven) cached cata must agree with iteration
        let n = m.read_zipper().into_cata_cached(|_m, ws: &mut [usize], v: Option<&()>| ws.iter().sum::<usize>() + v.is_some() as usize);
        assert_eq!(n, 2);
        assert_valid_trie(m.root());

        //the same through a shared (grafted) subtrie, as the randomized program found it
        let mut map = PathMap::<()>::new(); map.set_val_at(b"", ());
        let mut other = PathMap::<()>::new();
        for k in [b"".as_slice(), b"a", b"aaaa", b"abab", b"b", b"ba", b"baa", b"bbaa", b"bbb"] { other.set_val_at(k, ()); }
        { let mut rz = other.read_zipper(); rz.descend_to(b"a"); let mut wz = map.write_zipper(); wz.graft(&rz); }
        assert!(map.write_zipper().join_k_path_into(1, false));
        let n = map.read_zipper().into_cata_cached(|_m, ws: &mut [usize], v: Option<&()>| ws.iter().sum::<usize>() + v.is_some() as usize);
        assert_eq!(n, 2);
        assert_eq!(map.val_at(b""), None);
        assert_valid_trie(map.root());
    }

    /// Issue #85: `join_into_take` at a dangling destination focus panicked in make_unique
    /// (take_focus hands back the empty sentinel), and a dangling *source* focus handed the
    /// sentinel to graft_internal.
    #[test]
    fn write_zipper_join_into_take_at_dangling_focus() {
        fn mk(keys: &[&[u8]]) -> PathMap<()> { let mut m = PathMap::new(); for k in keys { m.set_val_at(k, ()); } m }
        fn keys(m: &PathMap<()>) -> Vec<String> { m.iter().map(|(k, _)| String::from_utf8_lossy(&k).into_owned()).collect() }
        fn dangling_c() -> PathMap<()> {
            let mut m = mk(&[b"ca", b"cb", b"d"]);
            { let mut wz = m.write_zipper(); wz.descend_to(b"c"); wz.remove_branches(false); }
            assert_eq!(keys(&m), ["d"]);
            m
        }
        //Dangling destination
        let mut m = dangling_c();
        let mut o = mk(&[b"x"]);
        {
            let mut wz = m.write_zipper();
            wz.descend_to(b"c");
            let mut src = o.write_zipper();
            assert_eq!(wz.join_into_take(&mut src, false), AlgebraicStatus::Element);
        }
        assert_eq!(keys(&m), ["cx", "d"]);
        assert_eq!(keys(&o), Vec::<String>::new());

        //The non-taking join already worked at the same dangling destination focus.
        let mut m = dangling_c();
        {
            let mut wz = m.write_zipper();
            wz.descend_to(b"c");
            assert_eq!(wz.join_map_into(mk(&[b"x"])), AlgebraicStatus::Element);
        }
        assert_eq!(keys(&m), ["cx", "d"]);

        //Dangling source
        let mut m = mk(&[b"x"]);
        let mut o = dangling_c();
        {
            let mut wz = m.write_zipper();
            let mut src = o.write_zipper();
            src.descend_to(b"c");
            assert_eq!(wz.join_into_take(&mut src, false), AlgebraicStatus::Identity);
        }
        assert_eq!(keys(&m), ["x"]);

        //Both real, which already worked
        let mut m = mk(&[b"cy", b"d"]);
        let mut o = mk(&[b"x"]);
        {
            let mut wz = m.write_zipper();
            wz.descend_to(b"c");
            let mut src = o.write_zipper();
            assert_eq!(wz.join_into_take(&mut src, false), AlgebraicStatus::Element);
        }
        assert_eq!(keys(&m), ["cx", "cy", "d"]);
    }

    /// `join_into` from a source focus partway into a line node (a `TinyRefNode`)
    #[test]
    fn write_zipper_join_into_mid_key_source_keeps_destination() {
        fn mk(ps: &[(&[u8], u64)]) -> PathMap<u64> { let mut m = PathMap::new(); for (p, v) in ps { m.set_val_at(p, *v); } m }
        fn vals(m: &PathMap<u64>) -> Vec<(Vec<u8>, u64)> { m.iter().map(|(k, v)| (k.to_vec(), *v)).collect() }
        let src = mk(&[(&[0, 0, 0], 7)]);

        //Dense destination
        let mut dst = mk(&[(&[0], 7), (&[1], 1), (&[2], 2), (&[3], 3)]);
        let before = vals(&dst);
        let st = { let mut wz = dst.write_zipper(); let mut rz = src.read_zipper(); rz.descend_to(&[0, 0]); wz.join_into(&rz) };
        assert_eq!(st, AlgebraicStatus::Identity);
        assert_eq!(vals(&dst), before);

        //List destination
        let mut dst = mk(&[(&[0], 7), (&[0, 0], 0)]);
        let before = vals(&dst);
        let st = { let mut wz = dst.write_zipper(); let mut rz = src.read_zipper(); rz.descend_to(&[0, 0]); wz.join_into(&rz) };
        assert_eq!(st, AlgebraicStatus::Identity);
        assert_eq!(vals(&dst), before);

        //And a join that does add something still says so, with the destination intact
        let mut dst = mk(&[(&[1], 1), (&[2], 2), (&[3], 3)]);
        let st = { let mut wz = dst.write_zipper(); let mut rz = src.read_zipper(); rz.descend_to(&[0, 0]); wz.join_into(&rz) };
        assert_eq!(st, AlgebraicStatus::Element);
        assert_eq!(vals(&dst), vec![(vec![0], 7), (vec![1], 1), (vec![2], 2), (vec![3], 3)]);
    }

    /// `join_into` of a source already contained under a destination child is `Identity`
    #[test]
    fn write_zipper_join_into_contained_under_child_is_identity() {
        fn mk(ps: &[(&[u8], u64)]) -> PathMap<u64> { let mut m = PathMap::new(); for (p, v) in ps { m.set_val_at(p, *v); } m }
        fn vals(m: &PathMap<u64>) -> Vec<(Vec<u8>, u64)> { m.iter().map(|(k, v)| (k.to_vec(), *v)).collect() }
        let mut dst = mk(&[(&[0, 0], 0), (&[0, 1], 0)]);
        let before = vals(&dst);
        let src = mk(&[(&[0, 0], 0)]);
        let st = { let mut wz = dst.write_zipper(); wz.join_into(&src.read_zipper()) };
        assert_eq!(st, AlgebraicStatus::Identity);
        assert_eq!(vals(&dst), before);

        //The mirror image: the source holds the child, the destination the longer key
        let mut dst = mk(&[(&[0, 0], 0)]);
        let src = mk(&[(&[0, 0], 0), (&[0, 1], 0)]);
        let st = { let mut wz = dst.write_zipper(); wz.join_into(&src.read_zipper()) };
        assert_eq!(st, AlgebraicStatus::Element);
        assert_eq!(vals(&dst), vals(&src));
    }

    /// Dense `restrict` is `Identity` even when the restrictor has extra branches
    #[test]
    fn write_zipper_restrict_wider_restrictor_is_identity() {
        fn mk(ps: &[(&[u8], u64)]) -> PathMap<u64> { let mut m = PathMap::new(); for (p, v) in ps { m.set_val_at(p, *v); } m }
        fn vals(m: &PathMap<u64>) -> Vec<(Vec<u8>, u64)> { m.iter().map(|(k, v)| (k.to_vec(), *v)).collect() }

        let mut dst = mk(&[(&[0], 1), (&[1], 2), (&[2], 3)]);
        let before = vals(&dst);
        let restrictor = mk(&[(&[0], 0), (&[1], 0), (&[2], 0), (&[3], 0), (&[4], 0)]);
        let st = { let mut wz = dst.write_zipper(); wz.restrict(&restrictor.read_zipper()) };
        assert_eq!(st, AlgebraicStatus::Identity);
        assert_eq!(vals(&dst), before);

        //A restriction that really does drop a branch still reports it
        let mut dst = mk(&[(&[0], 1), (&[1], 2), (&[2], 3)]);
        let restrictor = mk(&[(&[0], 0), (&[1], 0), (&[3], 0), (&[4], 0)]);
        let st = { let mut wz = dst.write_zipper(); wz.restrict(&restrictor.read_zipper()) };
        assert_eq!(st, AlgebraicStatus::Element);
        assert_eq!(vals(&dst), vec![(vec![0], 1), (vec![1], 2)]);
    }

    /// Dense `restrict` against a list node drops a value in the same node as a kept child
    #[test]
    fn write_zipper_restrict_drops_value_beside_kept_child() {
        fn mk(ps: &[(&[u8], u64)]) -> PathMap<u64> { let mut m = PathMap::new(); for (p, v) in ps { m.set_val_at(p, *v); } m }
        fn vals(m: &PathMap<u64>) -> Vec<(Vec<u8>, u64)> { m.iter().map(|(k, v)| (k.to_vec(), *v)).collect() }

        //Dense root with a value and a child at [0]
        let mut dst = mk(&[(&[0], 7), (&[0, 0], 1), (&[1], 2), (&[2], 3)]);
        let filter = mk(&[(&[0], 0), (&[0, 0], 0), (&[5], 0), (&[6], 0)]);
        { let mut wz = dst.write_zipper(); wz.meet_into(&filter.read_zipper(), false); }
        assert_eq!(vals(&dst), vec![(vec![0], 7), (vec![0, 0], 1)]);

        //The restrictor has no value at `[0]`, so `[0]` is not kept, while `[0, 0]` is
        let restrictor = mk(&[(&[0, 0], 0)]);
        let st = { let mut wz = dst.write_zipper(); wz.restrict(&restrictor.read_zipper()) };
        assert_eq!(vals(&dst), vec![(vec![0, 0], 1)]);
        assert_eq!(st, AlgebraicStatus::Element);
    }

    /// Dense `restrict` drops a dangling path not kept by the restrictor
    #[test]
    fn write_zipper_restrict_drops_dangling_branch() {
        fn mk(ps: &[(&[u8], u64)]) -> PathMap<u64> { let mut m = PathMap::new(); for (p, v) in ps { m.set_val_at(p, *v); } m }
        fn vals(m: &PathMap<u64>) -> Vec<(Vec<u8>, u64)> { m.iter().map(|(k, v)| (k.to_vec(), *v)).collect() }

        //Dense root with [0] dangling
        let mut dst = mk(&[(&[0], 1), (&[1], 2), (&[2], 3), (&[3], 4)]);
        let filter = mk(&[(&[0], 1), (&[1], 2)]);
        { let mut wz = dst.write_zipper(); wz.meet_into(&filter.read_zipper(), false); }
        dst.remove_val_at(&[0u8], false);
        assert_eq!(dst.path_exists_at(&[0u8]), true, "[0] should be left dangling");
        assert_eq!(vals(&dst), vec![(vec![1], 2)]);

        //The restrictor has no value at [0], so the dangling [0] goes
        let restrictor = mk(&[(&[0, 9], 0), (&[1], 0)]);
        let st = { let mut wz = dst.write_zipper(); wz.restrict(&restrictor.read_zipper()) };
        assert_eq!(st, AlgebraicStatus::Element);
        assert_eq!(dst.path_exists_at(&[0u8]), false);
        assert_eq!(vals(&dst), vec![(vec![1], 2)]);

        //A dangling path that is kept stays: the restrictor has a value at [0].
        let mut dst = mk(&[(&[0], 1), (&[1], 2), (&[2], 3), (&[3], 4)]);
        { let mut wz = dst.write_zipper(); wz.meet_into(&filter.read_zipper(), false); }
        dst.remove_val_at(&[0u8], false);
        let restrictor = mk(&[(&[0], 0), (&[1], 0)]);
        let st = { let mut wz = dst.write_zipper(); wz.restrict(&restrictor.read_zipper()) };
        assert_eq!(st, AlgebraicStatus::Identity);
        assert_eq!(dst.path_exists_at(&[0u8]), true);
        assert_eq!(vals(&dst), vec![(vec![1], 2)]);

        //Fuzzer reproducer
        let mut map0 = PathMap::<u64>::new();
        map0.set_val_at(&[0u8], 0);
        let mut map1 = PathMap::<u64>::new();
        map1.set_val_at(&[0u8, 0, 0, 0], 0);
        map1.set_val_at(&[1u8], 0);
        {
            let mut wz = map0.write_zipper_at_path(&[]);
            let mut rz = map1.read_zipper_at_path(&[]);
            wz.join_into(&rz);
            wz.descend_first_byte();
            rz.to_next_val();
            wz.subtract_into(&rz, false);
            rz.to_next_val();
            wz.meet_into(&rz, false);
        }
        assert_eq!(map0.path_exists_at(&[0u8]), true, "meet_into leaves [0] dangling");
        let st = { let mut wz = map0.write_zipper(); wz.restrict(&map1.read_zipper()) };
        assert_eq!(st, AlgebraicStatus::Element);
        assert_eq!(map0.path_exists_at(&[0u8]), false);
        assert_eq!(vals(&map0), vec![(vec![1], 0)]);

    }
    /// `remove_unmasked_branches` at or below a dangling path does nothing
    #[test]
    fn write_zipper_test_remove_unmasked_branches_dangling_focus() {
        //List node root: onward link at [0], dangling stub at [1, 0]
        let mut map = PathMap::<u64>::new();
        map.set_val_at([0u8], 0);
        map.set_val_at([0u8, 0], 1);
        assert!(map.create_path([1u8, 0]));

        //Focus exactly on the dangling path
        let mut wz = map.write_zipper_at_path(&[1u8, 0]);
        assert!(wz.path_exists());
        wz.remove_unmasked_branches(ByteMask::EMPTY, false);
        assert!(wz.path_exists());
        drop(wz);

        //Focus below the dangling path
        let mut wz = map.write_zipper_at_path(&[1u8, 0, 7]);
        wz.remove_unmasked_branches(ByteMask::EMPTY, false);
        drop(wz);

        //Nothing may have changed
        assert_eq!(map.val_at([0u8]), Some(&0));
        assert_eq!(map.val_at([0u8, 0]), Some(&1));
        assert_eq!(map.val_at([1u8, 0]), None);
        let mut rz = map.read_zipper();
        rz.descend_to([1u8, 0]);
        assert!(rz.path_exists());
        drop(rz);
        assert_eq!(map.val_count(), 2);
    }

    /// Every location in `map`, dangling ones included, with its value
    fn all_locations(map: &PathMap<u64>) -> Vec<(Vec<u8>, Option<u64>)> {
        let mut rz = map.read_zipper();
        let mut locations = vec![];
        loop {
            locations.push((rz.path().to_vec(), rz.val().cloned()));
            if !rz.to_next_step() { break }
        }
        locations
    }

    /// Dense `subtract_into` against a list or tiny node drops a dangling path the source reaches
    #[test]
    fn write_zipper_subtract_into_dense_drops_reached_dangling_path() {
        // Empty onward link at [2]; the source (a LineListNode) reaches [2]
        let mut dst = PathMap::<u64>::new();
        for b in [1u8, 3, 4] { dst.set_val_at(&[b], 1); }
        dst.create_path(&[2u8]);
        let mut src = PathMap::<u64>::new();
        src.set_val_at(&[2u8, 0, 1], 246);
        let mut wz = dst.write_zipper();
        assert_eq!(wz.subtract_into(&src.read_zipper(), false), AlgebraicStatus::Element);
        drop(wz);
        assert_eq!(all_locations(&dst), vec![(vec![], None), (vec![1], Some(1)), (vec![3], Some(1)), (vec![4], Some(1))]);

        // Dangling [2] from an empty meet; the source is a TinyRefNode
        let mut dst = PathMap::<u64>::new();
        dst.set_val_at(&[2u8, 0, 0, 0, 0], 0);
        dst.set_val_at(&[0u8, 0, 0, 0, 0], 0);
        dst.set_val_at(&[0u8], 0);
        let mut srcs = PathMap::<u64>::new();
        srcs.set_val_at(&[1u8, 2, 0], 0);
        let mut wz = dst.write_zipper();
        wz.descend_to_byte(2);
        let ra = srcs.read_zipper_at_path(&[1u8]);
        let rb = srcs.read_zipper_at_path(&[1u8, 0]);
        assert_eq!(wz.meet_2(&ra, &rb), AlgebraicStatus::None);
        wz.reset();
        assert_eq!({ let mut probe = wz.fork_read_zipper().expect("focus path exists"); probe.descend_to(&[2u8]); probe.path_exists() }, true, "the meet should leave [2] dangling");
        assert_eq!(wz.subtract_into(&ra, false), AlgebraicStatus::Element);
        drop(wz);
        assert_eq!(all_locations(&dst), vec![
            (vec![], None), (vec![0], Some(0)), (vec![0, 0], None), (vec![0, 0, 0], None),
            (vec![0, 0, 0, 0], None), (vec![0, 0, 0, 0, 0], Some(0)),
        ]);
    }

    #[test]
    fn write_zipper_prune_after_graft_masked() {
        let mut map = PathMap::<u64>::new();
        map.set_val_at(&[0, 0], 0);
        // [] (no value) -> [0] (no value) -> [0, 0] (value 0).
        let empty = PathMap::<u64>::new();
        let rz = empty.read_zipper();
        let mut wz = map.write_zipper();
        wz.descend_to_byte(0);
        // Focus is [0]; the trie still has the value at [0, 0].
        wz.graft_masked_branches(&rz, ByteMask::from_iter([0, 1, 3]), true);
        // The empty source replaces the downstream subtrie
        // The focus is still [0], but now it should be dangling, with no downstream values or children.
        assert!(wz.path_exists(), "graft should leave the focus dangling");
        assert_eq!(wz.remove_val(true), None);
        // remove_val has no value to remove, but the focus should be the tip of a dangling path, which should be pruned
        assert!(!wz.path_exists(), "remove_val(true) should prune the dangling focus");
    }

    /// A masked graft can leave an allocated but empty node at the focus.  Each
    /// prune-aware operation must handle that state, regardless of the shape of
    /// the focus and its ancestors.
    #[test]
    fn write_zipper_prune_flag_after_masked_graft_shapes() {
        let empty = PathMap::<u64>::new();
        let focus = [10u8, 20];
        let cases: &[(&str, &[u8], &[u8], &[u8], bool)] = &[
            ("single child, list parent", &[0], &[21], &[30], false),
            ("two children, list parent", &[0, 1], &[21], &[30], false),
            ("four children, dense parent", &[0, 1, 2, 3], &[21, 22, 23], &[30, 31, 32], true),
        ];
        let ops = [
            "remove_val", "remove_branches", "remove_unmasked_branches", "take_map",
            "meet_into", "subtract_into",
        ];

        for &(shape, children, siblings, root_siblings, dense_parent) in cases {
            let mut original = PathMap::<u64>::new();
            for &child in children {
                original.set_val_at(&[10, 20, child], child as u64);
            }
            for &sibling in siblings {
                original.set_val_at(&[10, sibling], sibling as u64);
            }
            for &sibling in root_siblings {
                original.set_val_at(&[sibling], sibling as u64);
            }

            let root = original.root().unwrap().as_tagged();
            let (consumed, parent) = root.node_get_child(&[10]).unwrap();
            assert_eq!(consumed, 1, "{shape}");
            if dense_parent {
                assert!(root.as_dense().is_some(), "{shape}: root should be dense");
                assert!(parent.as_tagged().as_dense().is_some(), "{shape}: focus parent should be dense");
            } else {
                #[cfg(not(feature = "all_dense_nodes"))]
                {
                    assert!(root.as_list().is_some(), "{shape}: root should be a list");
                    assert!(parent.as_tagged().as_list().is_some(), "{shape}: focus parent should be a list");
                }
            }

            let mut expected = PathMap::<u64>::new();
            for &sibling in siblings {
                expected.set_val_at(&[10, sibling], sibling as u64);
            }
            for &sibling in root_siblings {
                expected.set_val_at(&[sibling], sibling as u64);
            }

            for root_len in [0, 1] {
                for (op_idx, op) in ops.iter().enumerate() {
                    let run = |prune: bool| {
                        let mut map = original.clone();
                        {
                            let mut wz = map.write_zipper_at_path(&focus[..root_len]);
                            wz.descend_to(&focus[root_len..]);
                            assert!(wz.path_exists(), "{shape}, {op}: missing focus before graft");
                            assert_eq!(wz.child_count(), children.len(), "{shape}, {op}: wrong starting shape");

                            wz.graft_masked_branches(
                                &empty.read_zipper(),
                                ByteMask::from_iter([0, 1, 2, 3]),
                                true,
                            );
                            assert!(wz.path_exists(), "{shape}, {op}: graft removed focus");
                            assert!(!wz.is_val(), "{shape}, {op}: graft added a value");
                            assert_eq!(wz.child_count(), 0, "{shape}, {op}: graft left children");

                            match op_idx {
                                0 => { assert_eq!(wz.remove_val(prune), None); },
                                1 => { wz.remove_branches(prune); },
                                2 => { wz.remove_unmasked_branches(ByteMask::EMPTY, prune); },
                                3 => { wz.take_map(prune); },
                                4 => { wz.meet_into(&empty.read_zipper(), prune); },
                                5 => { wz.subtract_into(&empty.read_zipper(), prune); },
                                _ => unreachable!(),
                            }
                            if !prune { wz.prune_path(); }
                            assert!(!wz.path_exists(), "{shape}, {op}, prune={prune}: dangling focus survived");
                        }
                        assert_valid_trie(map.root());
                        all_locations(&map)
                    };
                    let with_flag = run(true);
                    assert_eq!(with_flag, run(false), "{shape}, {op}, root_len={root_len}");
                    assert_eq!(with_flag, all_locations(&expected), "{shape}, {op}, root_len={root_len}");
                }
            }
        }
    }

    #[test]
    fn remove_subtrie_removes_focus_and_descendants() {
        #[cfg(not(miri))]
        let sibling_counts = [1u8, 8];
        #[cfg(miri)]
        let sibling_counts = [1u8];
        #[cfg(not(miri))]
        let root_lengths = [0, 1, 3];
        #[cfg(miri)]
        let root_lengths = [1];
        #[cfg(not(miri))]
        const CONTINUATION_LEN: usize = 64;
        #[cfg(miri)]
        const CONTINUATION_LEN: usize = 4;
        #[cfg(not(miri))]
        const SHAPES: &[usize] = &[0, 1, 2, 3, 4, 5];
        #[cfg(miri)]
        const SHAPES: &[usize] = &[4]; // Combines a focus value, child value, and dangling descendant.

        for prune in [false, true] {
            for siblings in sibling_counts {
                for root_len in root_lengths {
                    // Include a long compressed continuation and a dangling descendant.
                    let focus = [0u8, 0, 0];
                    for &shape in SHAPES {
                        let mut original = PathMap::<u64>::new();
                        original.set_val_at([], 99);
                        for byte in 1..=siblings {
                            original.set_val_at([byte], byte as u64);
                        }
                        match shape {
                            0 => {}, // Absent focus.
                            1 => { original.create_path(focus); },
                            2 => { original.set_val_at(focus, 42); },
                            3 => { original.set_val_at([0; CONTINUATION_LEN], 43); },
                            4 => {
                                original.set_val_at(focus, 42);
                                original.set_val_at([0; CONTINUATION_LEN], 43);
                                original.create_path([0, 0, 0, 1]);
                            },
                            5 => { original.create_path([0; CONTINUATION_LEN]); },
                            _ => unreachable!(),
                        }
                        let before = all_locations(&original);
                        let mut expected = original.clone();
                        let mut actual = original.clone();
                        let expected_removed = {
                            let mut z = expected.write_zipper_at_path(&focus[..root_len]);
                            z.descend_to(&focus[root_len..]);
                            let branches = z.remove_branches(prune);
                            let value = z.remove_val(prune).is_some();
                            branches || value
                        };
                        {
                            let mut z = actual.write_zipper_at_path(&focus[..root_len]);
                            z.descend_to(&focus[root_len..]);
                            assert_eq!(z.remove_subtrie(prune), expected_removed,
                                "shape={shape}, siblings={siblings}, root_len={root_len}, prune={prune}");
                            assert_eq!(z.path(), &focus[root_len..]);
                            assert!(!z.is_val());
                            assert_eq!(z.child_count(), 0);
                        }
                        assert_eq!(all_locations(&actual), all_locations(&expected),
                            "shape={shape}, siblings={siblings}, root_len={root_len}, prune={prune}");
                        assert_valid_trie(actual.root());
                        assert_eq!(all_locations(&original), before, "shared source changed");
                    }
                }
            }
        }
    }

    #[test]
    fn remove_subtrie_clears_map_root_and_allows_owned_zipper_reuse() {
        fn remove<Z: ZipperWriting<u64>>(mut z: Z, prune: bool) -> bool {
            z.remove_subtrie(prune)
        }
        for prune in [false, true] {
            for shape in 0..4 {
                let mut map = PathMap::<u64>::new();
                if shape & 1 != 0 { map.set_val_at([], 1); }
                if shape & 2 != 0 { map.set_val_at(b"child", 2); }
                {
                    let mut z = map.write_zipper();
                    assert_eq!(remove(&mut z, prune), shape != 0);
                    assert!(!z.remove_subtrie(prune));
                    assert!(z.at_root());
                }
                assert!(map.is_empty());
                assert_valid_trie(map.root());

                let mut owned = map.into_write_zipper([]);
                owned.set_val(3);
                assert!(owned.remove_subtrie(prune));
                assert!(!owned.is_val());
                owned.descend_to(b"child");
                owned.set_val(4);
                assert!(owned.remove_subtrie(prune));
                assert_eq!(owned.path(), b"child");
                // Reusing the zipper after pruning must still write at the same focus.
                owned.set_val(5);
                assert_eq!(owned.val(), Some(&5));
            }
        }
    }

    #[test]
    fn remove_branches_at_dangling_focus_reports_no_branches() {
        for (shape, siblings, allocated_child) in [
            ("list sentinel", &[1u8][..], false),
            ("list allocated child", &[1u8][..], true),
            ("dense sentinel", &[1u8, 2, 3][..], false),
            ("dense allocated child", &[1u8, 2, 3][..], true),
        ] {
            for prune in [false, true] {
                let mut map = PathMap::<u64>::new();
                if allocated_child {
                    map.set_val_at(&[0, 4], 4);
                } else {
                    map.create_path([0]);
                }
                for &sibling in siblings {
                    map.set_val_at(&[sibling], sibling as u64);
                }
                let empty = PathMap::<u64>::new();
                let mut wz = map.write_zipper();
                wz.descend_to_byte(0);
                if allocated_child {
                    wz.graft_masked_branches(&empty.read_zipper(), ByteMask::from_iter([4, 5, 6]), true);
                }
                assert!(wz.path_exists(), "{shape}");
                assert!(!wz.is_val(), "{shape}");
                assert_eq!(wz.child_count(), 0, "{shape}");

                assert!(!wz.remove_branches(prune), "{shape}, prune={prune}: no branches existed");
                assert_eq!(wz.path_exists(), !prune, "{shape}, prune={prune}");
                drop(wz);
                for &sibling in siblings {
                    assert_eq!(map.val_at(&[sibling]), Some(&(sibling as u64)), "{shape}");
                }
            }
        }
    }

    #[test]
    fn write_zipper_forks_handle_missing_paths_and_empty_roots() {
        let mut map = PathMap::<u64>::new();
        assert!(map.write_zipper().fork_read_zipper().is_some());
        assert!(map.clone().into_write_zipper(b"").fork_read_zipper().is_some());
        map.insert(b"ab", 7);
        assert!(map.write_zipper_at_path(b"missing").fork_read_zipper().is_none());
        assert!(map.into_write_zipper(b"missing").fork_read_zipper().is_none());
    }

    /// `meet_into` must store the meet of the focus values even when it equals the source's value
    /// (`pmeet` reports that as `Identity(COUNTER_IDENT)`)
    #[test]
    fn write_zipper_meet_into_focus_value_from_source() {
        let mut dst = PathMap::<ByteMask>::new();
        dst.set_val_at(b"", ByteMask::from_iter([1u8, 2]));
        let mut src = PathMap::<ByteMask>::new();
        src.set_val_at(b"", ByteMask::from_iter([2u8]));
        let status = dst.write_zipper().meet_into(&src.read_zipper(), false);
        assert_eq!(status, AlgebraicStatus::Element);
        assert_eq!(dst.val_at(b""), Some(&ByteMask::from_iter([2u8])));
        assert_eq!(dst.val_at(b""), src.meet(&dst).val_at(b""));
    }

    /// `take_map` of a focus holding only a value returns a map with that value at its root, and the
    /// map must take writes below the root.  The empty node left at the focus used to come along,
    /// and the first write panicked on it ("make_unique on an empty sentinel node")
    #[test]
    fn take_map_of_value_only_focus_then_write() {
        let mut map = PathMap::<u64>::new();
        map.set_val_at([1u8, 0], 1);
        let mut taken = map.write_zipper_at_path(&[1u8, 0]).take_map(false).unwrap();
        taken.set_val_at([5u8], 2);
        assert_eq!(taken.iter().map(|(k, v)| (k, *v)).collect::<Vec<_>>(), vec![(vec![], 1), (vec![5], 2)]);
    }

    /// Nothing below the focus and no value at it is nothing to take, whether or not an empty node
    /// is materialised there
    #[test]
    fn take_map_of_empty_focus_is_none() {
        let mut map = PathMap::<u64>::new();
        map.create_path([1u8, 0]);
        assert!(map.write_zipper_at_path(&[1u8, 0]).take_map(false).is_none());

        let mut map = PathMap::<u64>::new();
        map.set_val_at([1u8, 0], 1);
        let mut wz = map.write_zipper_at_path(&[1u8, 0]);
        wz.remove_val(false);
        assert!(wz.take_map(false).is_none());
    }

    /// `restricting` by a source with nothing below its focus leaves the destination alone, as it
    /// does for a source focus that does not exist
    #[test]
    fn restricting_by_dangling_source_focus_is_no_op() {
        let mut src = PathMap::<u64>::new();
        src.create_path([7u8]);
        let mut map = PathMap::<u64>::new();
        map.set_val_at([1u8], 1);
        map.set_val_at([2u8], 2);
        let changed = map.write_zipper().restricting(&src.read_zipper_at_path(&[7u8]));
        assert!(!changed);
        assert_eq!(map.iter().map(|(k, v)| (k, *v)).collect::<Vec<_>>(), vec![(vec![1], 1), (vec![2], 2)]);
    }

    /// `subtract_into` with only unequal values is `Identity`
    #[test]
    fn write_zipper_subtract_into_unequal_values_is_identity() {
        fn mk(ps: &[(&[u8], u64)]) -> PathMap<u64> { let mut m = PathMap::new(); for (p, v) in ps { m.set_val_at(p, *v); } m }
        fn vals(m: &PathMap<u64>) -> Vec<(Vec<u8>, u64)> { m.iter().map(|(k, v)| (k.to_vec(), *v)).collect() }

        let mut dst = mk(&[(&[0], 1), (&[0, 0], 2), (&[1], 3), (&[2], 4)]);
        let before = vals(&dst);
        let src = mk(&[(&[0], 9), (&[0, 0], 9), (&[1], 9), (&[2], 9)]);
        let st = { let mut wz = dst.write_zipper(); wz.subtract_into(&src.read_zipper(), false) };
        assert_eq!(st, AlgebraicStatus::Identity);
        assert_eq!(vals(&dst), before);

        //Equal values still annihilate
        let mut dst = mk(&[(&[0], 1), (&[0, 0], 2), (&[1], 3), (&[2], 4)]);
        let src = mk(&[(&[0], 9), (&[0, 0], 2), (&[1], 9), (&[2], 9)]);
        let st = { let mut wz = dst.write_zipper(); wz.subtract_into(&src.read_zipper(), false) };
        assert_eq!(st, AlgebraicStatus::Element);
        assert_eq!(vals(&dst), vec![(vec![0], 1), (vec![1], 3), (vec![2], 4)]);
    }
}

