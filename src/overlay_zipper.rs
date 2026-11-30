
//GOAT, Internal discussion about the API we eventually want.
//
//It strikes me that "overlay" is *almost* join.  The main difference being the treatment of values. One
// possible direction is to embrace this and upgrade this to a full "JoinZipper" that performs a join
// on-the-fly.
//
//However, with the rearchitecture of the algebraic ops towards support for policies and subtrie algebra,
// that might make this too complicated.  In either case, I'd prefer to wait until that change fully shakes
// out before trying to mess with this zipper.  Also the algebraic traits are (and will be) defined with
// the expectations that new trie storage can be created, and thus it seems tricky to shoe-horn that into
// a zipper API.
//
//A half-step might be to change the mapping function into a "merging" function,
// e.g. `Fn(Option<&VBase>, Option<&VOverlay>) -> VOverlay`  Although this also breaks the trait contract
// with ZipperValues, etc. because we don't have a place to store the newly created value
//

use arrayvec::ArrayVec;
use fast_slice_utils::find_prefix_overlap;
use crate::utils::{BitMask, ByteMask};
use crate::zipper::{Zipper, ZipperMoving, ZipperPath, PathObserver, ZipperIteration, ZipperValues, ZipperValuesAt};

/// Zipper that traverses a virtual trie formed by fusing the tries of two other zippers
pub struct OverlayZipper<AV, BV, OutV, AZipper, BZipper, Mapping>
    where
        Mapping: for<'a> Fn(Option<&'a AV>, Option<&'a BV>) -> Option<&'a OutV>,
{
    a: AZipper,
    b: BZipper,
    mapping: Mapping,
    _marker: core::marker::PhantomData<(AV, BV, OutV)>,
}

fn identity_ref<'a, V>(a_val: Option<&'a V>, b_val: Option<&'a V>) -> Option<&'a V> { a_val.or(b_val) }

impl<V, AZipper, BZipper> OverlayZipper<V, V, V, AZipper, BZipper, for<'a> fn(Option<&'a V>, Option<&'a V>) -> Option<&'a V>>
    where
        AZipper: ZipperMoving,
        BZipper: ZipperMoving,
{
    /// Create a new `OverlayZipper` from two other zippers, using a default value mapping function
    ///
    /// In cases where both source zippers supply a value, the value from `AZipper` will be supplied by
    /// the `OverlayZipper`.
    pub fn new(a: AZipper, b: BZipper) -> Self {
        Self::with_mapping(a, b, identity_ref)
    }
}

impl<AV, BV, OutV, AZipper, BZipper, Mapping>
    OverlayZipper<AV, BV, OutV, AZipper, BZipper, Mapping>
    where
        AZipper: ZipperMoving,
        BZipper: ZipperMoving,
        Mapping: for<'a> Fn(Option<&'a AV>, Option<&'a BV>) -> Option<&'a OutV>,
{
    /// Create a new `OverlayZipper` from two other zippers, using a the supplied value mapping function
    pub fn with_mapping(mut a: AZipper, mut b: BZipper, mapping: Mapping) -> Self {
        a.reset();
        b.reset();
        Self {
            a, b,
            mapping,
            _marker: core::marker::PhantomData,
        }
    }
}

impl<AV, BV, OutV, AZipper, BZipper, Mapping>
    OverlayZipper<AV, BV, OutV, AZipper, BZipper, Mapping>
    where
        AZipper: ZipperMoving + ZipperPath + ZipperValues<AV>,
        BZipper: ZipperMoving + ZipperPath + ZipperValues<BV>,
        Mapping: for<'a> Fn(Option<&'a AV>, Option<&'a BV>) -> Option<&'a OutV>,
{
    /// Internal.  `descend_until` as far as the sources take it: each source stops at its own values
    /// and branches, and the descent stops where the two part ways
    fn descend_until_sources<Obs: PathObserver>(&mut self, obs: &mut Obs) -> bool {
        //Descending happens in buffer-sized chunks, so neither source can outrun what we're able
        // to capture.  As long as both sources fill a whole chunk and agree on every byte of it,
        // the chunk is committed and we go around again.  Any other outcome ends the descent and
        // is settled by the case analysis below.
        const CHUNK: usize = 48;
        let mut path_a = ArrayVec::<u8, CHUNK>::new();
        let mut path_b = ArrayVec::<u8, CHUNK>::new();

        //Total bytes committed to `obs` across all completed chunks
        let mut committed = 0usize;
        #[cfg(debug_assertions)]
        let start_depth = self.a.path().len();

        loop {
            path_a.clear();
            path_b.clear();
            let desc_a = self.a.descend_until_max_bytes_observed(CHUNK, &mut path_a);
            let desc_b = self.b.descend_until_max_bytes_observed(CHUNK, &mut path_b);

            if !desc_a && !desc_b {
                break;
            }
            if !desc_a && desc_b {
                if self.a.child_count() == 0 {
                    self.a.descend_to(&path_b);
                    obs.descend_to(&path_b);
                    committed += path_b.len();
                } else {
                    let to_ascend = path_b.len();
                    let ascended = self.b.ascend(to_ascend);
                    debug_assert_eq!(ascended, to_ascend);
                }
                break;
            }
            if desc_a && !desc_b {
                if self.b.child_count() == 0 {
                    self.b.descend_to(&path_a);
                    obs.descend_to(&path_a);
                    committed += path_a.len();
                } else {
                    let to_ascend = path_a.len();
                    let ascended = self.a.ascend(to_ascend);
                    debug_assert_eq!(ascended, to_ascend);
                }
                break;
            }

            //Both moved.  Keep the portion they agree on and rewind the rest
            let overlap = find_prefix_overlap(&path_a, &path_b);
            if path_a.len() > overlap {
                let to_ascend = path_a.len() - overlap;
                let ascended = self.a.ascend(to_ascend);
                debug_assert_eq!(ascended, to_ascend);
            }
            if path_b.len() > overlap {
                let to_ascend = path_b.len() - overlap;
                let ascended = self.b.ascend(to_ascend);
                debug_assert_eq!(ascended, to_ascend);
            }
            //Both sources must now sit at the same position: the agreed-upon prefix
            debug_assert_eq!(self.a.path(), self.b.path());
            if overlap > 0 {
                obs.descend_to(&path_a[..overlap]);
                committed += overlap;
            }

            //Only a full chunk that both sources agreed on end-to-end can be continued.  Anything
            // shorter means at least one source stopped on its own, so the descent is complete.
            if overlap < CHUNK || path_a.len() != CHUNK || path_b.len() != CHUNK {
                break;
            }
        }

        #[cfg(debug_assertions)]
        debug_assert_eq!(start_depth + committed, self.a.path().len());
        committed > 0
    }

    /// Internal.  `ascend_until` (`stop_at_val`) or `ascend_until_branch`, over the overlay's own trie
    ///
    /// Each source's own stops can't be used: a branch can be formed by the union (one child in each
    /// source, a different byte), and a source value may be one the mapping filters out.  So this
    /// climbs a byte at a time and asks the overlay.
    fn ascend_cond(&mut self, stop_at_val: bool) -> usize {
        let mut ascended = 0;
        while self.ascend_byte() {
            ascended += 1;
            if self.child_count() > 1 || (stop_at_val && self.is_val()) {
                break
            }
        }
        ascended
    }

    fn to_sibling(&mut self, next: bool) -> Option<u8> {
        let last = self.focus_byte()?;
        self.ascend(1);
        let child_mask = self.child_mask();
        let maybe_child = if next {
            child_mask.next_bit(last)
        } else {
            child_mask.prev_bit(last)
        };
        let Some(child) = maybe_child else {
            self.descend_to_byte(last);
            return None;
        };
        self.descend_to_byte(child);
        Some(child)
    }
}

impl<AV, BV, OutV, AZipper, BZipper, Mapping> ZipperValues<OutV>
    for OverlayZipper<AV, BV, OutV, AZipper, BZipper, Mapping>
    where
        AZipper: ZipperValues<AV>,
        BZipper: ZipperValues<BV>,
        Mapping: for<'a> Fn(Option<&'a AV>, Option<&'a BV>) -> Option<&'a OutV>,
{
    fn val(&self) -> Option<&OutV> {
        (self.mapping)(self.a.val(), self.b.val())
    }
}

impl<AV, BV, OutV, AZipper, BZipper, Mapping> ZipperValuesAt<OutV>
    for OverlayZipper<AV, BV, OutV, AZipper, BZipper, Mapping>
    where
        AZipper: ZipperValuesAt<AV>,
        BZipper: ZipperValuesAt<BV>,
        Mapping: for<'a> Fn(Option<&'a AV>, Option<&'a BV>) -> Option<&'a OutV>,
{
    fn val_at<K: AsRef<[u8]>>(&self, path: K) -> Option<&OutV> {
        (self.mapping)(self.a.val_at(&path), self.b.val_at(&path))
    }
}

impl<AV, BV, OutV, AZipper, BZipper, Mapping> Zipper
    for OverlayZipper<AV, BV, OutV, AZipper, BZipper, Mapping>
    where
        AZipper: Zipper + ZipperValues<AV>,
        BZipper: Zipper + ZipperValues<BV>,
        Mapping: for<'a> Fn(Option<&'a AV>, Option<&'a BV>) -> Option<&'a OutV>,
{
    fn path_exists(&self) -> bool {
        self.a.path_exists() || self.b.path_exists()
    }
    fn is_val(&self) -> bool {
        //NOTE: the mapping function has the ability to nullify the value, so we need ZipperValues to implement this correctly
        // self.a.is_val() || self.b.is_val()
        self.val().is_some()
    }
    fn child_count(&self) -> usize {
        self.child_mask().count_bits()
    }
    fn child_mask(&self) -> ByteMask {
        self.a.child_mask() | self.b.child_mask()
    }
}

impl<AV, BV, OutV, AZipper, BZipper, Mapping> ZipperMoving
    for OverlayZipper<AV, BV, OutV, AZipper, BZipper, Mapping>
    where
        AZipper: ZipperMoving + ZipperPath + ZipperValues<AV>,
        BZipper: ZipperMoving + ZipperPath + ZipperValues<BV>,
        Mapping: for<'a> Fn(Option<&'a AV>, Option<&'a BV>) -> Option<&'a OutV>,
{
    #[inline]
    fn depth(&self) -> usize {
        let depth = self.a.depth();
        debug_assert_eq!(depth, self.b.depth());
        depth
    }

    fn at_root(&self) -> bool {
        self.a.at_root() || self.b.at_root()
    }

    #[inline]
    fn focus_byte(&self) -> Option<u8> {
        //The sources may be rooted at different paths, so at the root their bytes differ
        if self.depth() == 0 {
            return None;
        }
        let byte = self.a.focus_byte();
        debug_assert_eq!(byte, self.b.focus_byte());
        byte
    }

    fn reset(&mut self) {
        self.a.reset();
        self.b.reset();
    }

    fn val_count(&self) -> usize {
        todo!()
    }

    fn descend_to<P: AsRef<[u8]>>(&mut self, path: P) {
        let path = path.as_ref();
        self.a.descend_to(path);
        self.b.descend_to(path);
    }

    fn descend_to_existing<P: AsRef<[u8]>>(&mut self, path: P) -> usize {
        let path = path.as_ref();
        let depth_a = self.a.descend_to_existing(path);
        let depth_b = self.b.descend_to_existing(path);
        if depth_a > depth_b {
            self.b.descend_to(&path[depth_b..depth_a]);
            depth_a
        } else if depth_b > depth_a {
            self.a.descend_to(&path[depth_a..depth_b]);
            depth_b
        } else {
            depth_a
        }
    }

    fn descend_to_val<K: AsRef<[u8]>>(&mut self, path: K) -> usize {
        let path = path.as_ref();
        let mut descended = 0;
        while descended < path.len() {
            let remaining = &path[descended..];
            let depth_a = self.a.descend_to_val(remaining);
            let depth_b = self.b.descend_to_val(remaining);
            // A source at a value can return zero without finding a new value along the path.
            let advanced = if depth_a < depth_b {
                if depth_a > 0 && self.a.is_val() {
                    self.b.ascend(depth_b - depth_a);
                    depth_a
                } else {
                    self.a.descend_to(&remaining[depth_a..depth_b]);
                    depth_b
                }
            } else if depth_b < depth_a {
                if depth_b > 0 && self.b.is_val() {
                    self.a.ascend(depth_a - depth_b);
                    depth_b
                } else {
                    self.b.descend_to(&remaining[depth_b..depth_a]);
                    depth_a
                }
            } else {
                depth_a
            };
            descended += advanced;
            if advanced == 0 || self.is_val() {
                break;
            }
        }
        descended
    }

    fn descend_to_byte(&mut self, k: u8) {
        self.a.descend_to(&[k]);
        self.b.descend_to(&[k]);
    }

    fn descend_first_byte(&mut self) -> Option<u8> {
        self.descend_indexed_byte(0)
    }

    fn descend_indexed_byte(&mut self, idx: usize) -> Option<u8> {
        let child_mask = self.child_mask();
        let byte = child_mask.indexed_bit::<true>(idx)?;
        self.descend_to_byte(byte);
        Some(byte)
    }

    fn descend_until_observed<Obs: PathObserver>(&mut self, obs: &mut Obs) -> bool {
        //The sources stop at their own values, but the overlay's values come from the mapping: a stop
        // at a source value the mapping filtered out is not the overlay's stop, so carry on from there
        // while the overlay has one child and no value
        let mut moved = false;
        while self.descend_until_sources(obs) {
            moved = true;
            if self.is_val() || self.child_count() != 1 {
                break
            }
        }
        moved
    }

    fn ascend(&mut self, steps: usize) -> usize {
        //Both sources move together, so they must report the same distance
        let a = self.a.ascend(steps);
        let b = self.b.ascend(steps);
        debug_assert_eq!(a, b);
        a.max(b)
    }

    fn ascend_byte(&mut self) -> bool {
        self.ascend(1) == 1
    }

    fn ascend_until(&mut self) -> usize {
        self.ascend_cond(true)
    }

    fn ascend_until_branch(&mut self) -> usize {
        self.ascend_cond(false)
    }

    fn to_next_sibling_byte(&mut self) -> Option<u8> {
        self.to_sibling(true)
    }

    fn to_prev_sibling_byte(&mut self) -> Option<u8> {
        self.to_sibling(false)
    }
}

impl<AV, BV, OutV, AZipper, BZipper, Mapping> ZipperPath
    for OverlayZipper<AV, BV, OutV, AZipper, BZipper, Mapping>
    where
        AZipper: ZipperMoving + ZipperPath + ZipperValues<AV>,
        BZipper: ZipperMoving + ZipperPath + ZipperValues<BV>,
        Mapping: for<'a> Fn(Option<&'a AV>, Option<&'a BV>) -> Option<&'a OutV>,
{
    fn path(&self) -> &[u8] {
        self.a.path()
    }
}

impl<AV, BV, OutV, AZipper, BZipper, Mapping> ZipperIteration
    for OverlayZipper<AV, BV, OutV, AZipper, BZipper, Mapping>
    where
        AZipper: ZipperMoving + ZipperPath + ZipperValues<AV>,
        BZipper: ZipperMoving + ZipperPath + ZipperValues<BV>,
        Mapping: for<'a> Fn(Option<&'a AV>, Option<&'a BV>) -> Option<&'a OutV>,
{ }

crate::impl_name_only_debug!(
    impl<AV, BV, OutV, AZipper, BZipper, Mapping> core::fmt::Debug for OverlayZipper<AV, BV, OutV, AZipper, BZipper, Mapping>
        where
        Mapping: for<'a> Fn(Option<&'a AV>, Option<&'a BV>) -> Option<&'a OutV>,
);

#[cfg(test)]
mod tests {
    use crate::{
        alloc::GlobalAlloc,
        PathMap,
        zipper::{
            ReadZipperUntracked,
            zipper_iteration_tests,
            zipper_moving_tests,
            Zipper,
            ZipperMoving,
            ZipperPath,
            ZipperValues,
            OverlayZipper
        },
    };

    // #[test]
    // fn overlay_preserves_keys() {
    //     // base: ACT { "aaa" -> 1, "bbb" -> 3 }
    //     // overlay: PathMap { "aaa" -> 2, "ccc" -> 4 }
    //     // result: Overlay { "aaa" -> 2, "bbb" -> 3, "ccc" -> 4 }
    //     let keys: &[&[u8]] = &[b"a", b"aa", b"ab", b"b", b"ba", b"bb"];
    //     let trie_a = keys[..3].into_iter().map(|k| (k, ())).collect::<PathMap<()>>();
    //     let trie_b = keys[3..].into_iter().map(|k| (k, ())).collect::<PathMap<()>>();
    //     let mut oz = OverlayZipper::new(trie_a.read_zipper(), trie_b.read_zipper());
    //     assert_eq!(oz.keys(), keys);
    // }

    type Mapping = for<'a> fn(Option<&'a ()>, Option<&'a ()>) -> Option<&'a ()>;
    type OZ<'a, V, A=GlobalAlloc> = OverlayZipper<
        V, V, V,
        ReadZipperUntracked<'a, 'static, V, A>,
        ReadZipperUntracked<'a, 'static, V, A>,
        Mapping
    >;
    zipper_moving_tests::zipper_moving_tests!(overlay_zipper,
        |keys: &[&[u8]]| {
            let cutoff = keys.len() / 3 * 2;
            // eprintln!("keys={:?}", &keys);
            eprintln!("a_keys={:?}\nb_keys={:?}", &keys[..cutoff], &keys[cutoff..]);
            let a = keys[..cutoff].into_iter().map(|k| (k, ())).collect::<PathMap<()>>();
            let b = keys[cutoff..].into_iter().map(|k| (k, ())).collect::<PathMap<()>>();
            (a, b)
        },
        |trie: &mut (PathMap<()>, PathMap<()>), path: &[u8]| -> OZ<'_, ()> {
            OverlayZipper::new(
                trie.0.read_zipper_at_path(path),
                trie.1.read_zipper_at_path(path),
            )
        }
    );

    zipper_moving_tests::zipper_val_at_tests!(overlay_zipper,
        |keys: &[&[u8]]| {
            let cutoff = keys.len() / 3 * 2;
            // eprintln!("keys={:?}", &keys);
            eprintln!("a_keys={:?}\nb_keys={:?}", &keys[..cutoff], &keys[cutoff..]);
            let a = keys[..cutoff].into_iter().map(|k| (k, ())).collect::<PathMap<()>>();
            let b = keys[cutoff..].into_iter().map(|k| (k, ())).collect::<PathMap<()>>();
            (a, b)
        },
        |trie: &mut (PathMap<()>, PathMap<()>), path: &[u8]| -> OZ<'_, ()> {
            OverlayZipper::new(
                trie.0.read_zipper_at_path(path),
                trie.1.read_zipper_at_path(path),
            )
        }
    );

    zipper_iteration_tests::zipper_iteration_tests!(overlay_zipper,
        |keys: &[&[u8]]| {
            let cutoff = keys.len() / 3 * 2;
            // eprintln!("a_keys={:?}\nb_keys={:?}", &keys[..cutoff], &keys[cutoff..]);
            let a = keys[..cutoff].into_iter().map(|k| (k, ())).collect::<PathMap<()>>();
            let b = keys[cutoff..].into_iter().map(|k| (k, ())).collect::<PathMap<()>>();
            (a, b)
        },
        |trie: &mut (PathMap<()>, PathMap<()>), path: &[u8]| -> OZ<'_, ()> {
            OverlayZipper::new(
                trie.0.read_zipper_at_path(path),
                trie.1.read_zipper_at_path(path),
            )
        }
    );

    /// The chunk size used by `OverlayZipper::descend_until`
    const CHUNK: usize = 48;

    /// Builds an overlay over two maps, each holding the single supplied path
    fn overlay_of<'a>(a_key: &[u8], b_key: &[u8],
                      a: &'a mut PathMap<()>, b: &'a mut PathMap<()>) -> OZ<'a, ()> {
        a.set_val_at(a_key, ());
        b.set_val_at(b_key, ());
        OverlayZipper::new(a.read_zipper(), b.read_zipper())
    }

    /// Both sources share a single path of `len` bytes, so `descend_until` must descend the whole
    /// thing regardless of how it lands relative to the chunk boundary
    fn assert_full_descent(len: usize) {
        let key = vec![b'x'; len];
        let (mut a, mut b) = (PathMap::new(), PathMap::new());
        let mut oz = overlay_of(&key, &key, &mut a, &mut b);

        let moved = oz.descend_until();
        assert_eq!(moved, true, "len={len}: should have descended");
        assert_eq!(oz.path(), &key[..], "len={len}: should reach the end of the path");
    }

    #[test]
    fn overlay_descent_shorter_than_chunk() { assert_full_descent(CHUNK - 1); }

    #[test]
    fn overlay_descent_exactly_one_chunk() { assert_full_descent(CHUNK); }

    #[test]
    fn overlay_descent_one_past_chunk() { assert_full_descent(CHUNK + 1); }

    #[test]
    fn overlay_descent_spanning_several_chunks() { assert_full_descent(CHUNK * 3 + 7); }

    /// The observer must receive exactly the bytes the focus actually moved over, even when the
    /// descent spans several chunks
    #[test]
    fn overlay_observer_receives_whole_descent() {
        let key = vec![b'x'; CHUNK * 2 + 5];
        let (mut a, mut b) = (PathMap::new(), PathMap::new());
        let mut oz = overlay_of(&key, &key, &mut a, &mut b);

        let mut observed = Vec::new();
        let moved = oz.descend_until_observed(&mut observed);
        assert_eq!(moved, true);
        assert_eq!(observed, oz.path(), "observer must match the resulting path");
        assert_eq!(observed, key);
    }

    /// When the sources diverge, the focus stops at their common prefix.  Divergence is placed on
    /// both sides of the chunk boundary to check the loop terminates at the right byte.
    fn assert_diverges_at(common_len: usize) {
        let mut key_a = vec![b'x'; common_len]; key_a.push(b'A'); key_a.extend([b'x'; 4]);
        let mut key_b = vec![b'x'; common_len]; key_b.push(b'B'); key_b.extend([b'x'; 4]);
        let (mut a, mut b) = (PathMap::new(), PathMap::new());
        let mut oz = overlay_of(&key_a, &key_b, &mut a, &mut b);

        let mut observed = Vec::new();
        let moved = oz.descend_until_observed(&mut observed);

        assert_eq!(moved, common_len > 0, "common_len={common_len}");
        assert_eq!(oz.path(), &vec![b'x'; common_len][..],
            "common_len={common_len}: focus must stop at the common prefix");
        assert_eq!(observed, oz.path(),
            "common_len={common_len}: observer must match the resulting path");
    }

    #[test]
    fn overlay_diverges_within_first_chunk() { assert_diverges_at(CHUNK / 2); }

    #[test]
    fn overlay_diverges_at_chunk_boundary() { assert_diverges_at(CHUNK); }

    #[test]
    fn overlay_diverges_just_past_chunk_boundary() { assert_diverges_at(CHUNK + 1); }

    #[test]
    fn overlay_diverges_after_several_chunks() { assert_diverges_at(CHUNK * 2 + 3); }

    /// One source runs far past the other, spanning multiple chunks.  The shorter source is a
    /// leaf, so the overlay follows the longer one.
    #[test]
    fn overlay_one_source_much_longer() {
        let short = vec![b'x'; 4];
        let long = vec![b'x'; CHUNK * 2 + 9];
        let (mut a, mut b) = (PathMap::new(), PathMap::new());
        let mut oz = overlay_of(&short, &long, &mut a, &mut b);

        let mut observed = Vec::new();
        let moved = oz.descend_until_observed(&mut observed);
        assert_eq!(moved, true);
        assert_eq!(observed, oz.path(), "observer must match the resulting path");
    }

    /// Sources rooted at different paths: no focus byte, and no sibling step, at the root
    #[test]
    fn overlay_sources_at_different_roots() {
        use crate::zipper::ZipperIteration;
        let mut a = PathMap::<u64>::new();
        for p in [&[1u8, 5][..], &[1, 6], &[2, 5, 1]] { a.set_val_at(p, 1); }
        let mut z = OverlayZipper::new(a.read_zipper_at_path(&[1u8]), a.read_zipper_at_path(&[2u8]));
        assert_eq!(z.focus_byte(), None);
        assert_eq!(z.to_next_sibling_byte(), None);
        assert_eq!(z.to_prev_sibling_byte(), None);
        let mut steps = vec![];
        while z.to_next_step() { steps.push(z.path().to_vec()); assert!(steps.len() < 16); }
        assert_eq!(steps, vec![vec![5], vec![5, 1], vec![6]]);
        let mut o = Vec::new();
        while z.to_next_val_observed(&mut o) { assert_eq!(&o[..], z.path()); }
    }

    /// `descend_to_val` keeps both sources at the same place when the second one stops first
    #[test]
    fn overlay_descend_to_val_second_stops_first() {
        let mut a = PathMap::<u64>::new();
        a.set_val_at(&[1u8, 2, 3], 1);
        let mut b = PathMap::<u64>::new();
        b.set_val_at(&[1u8, 7], 2);
        for (x, y) in [(&a, &b), (&b, &a)] {
            let mut z = OverlayZipper::new(x.read_zipper(), y.read_zipper());
            assert_eq!(z.descend_to_val(&[1u8, 2, 3, 4, 5]), 3);
            assert_eq!(z.depth(), 3);
            assert_eq!(z.path(), &[1u8, 2, 3]);
            assert_eq!(z.ascend(3), 3);
            assert_eq!(z.depth(), 0);
        }
    }

    #[test]
    fn overlay_descend_to_val_skips_values_filtered_by_mapping() {
        fn only_a<'a>(a: Option<&'a u64>, _: Option<&'a u64>) -> Option<&'a u64> { a }
        fn only_b<'a>(_: Option<&'a u64>, b: Option<&'a u64>) -> Option<&'a u64> { b }

        let mut a = PathMap::<u64>::new();
        a.set_val_at(&[1u8, 2, 3], 3);
        let mut b = PathMap::<u64>::new();
        b.set_val_at(&[1u8], 1);

        let mut z = OverlayZipper::with_mapping(a.read_zipper(), b.read_zipper(), only_a);
        assert_eq!(z.descend_to_val(&[1u8, 2, 3]), 3);
        assert_eq!(z.path(), &[1u8, 2, 3]);
        assert_eq!(z.val(), Some(&3));

        let mut a = PathMap::<u64>::new();
        a.set_val_at(&[1u8], 1);
        a.set_val_at(&[1u8, 2], 2);
        let mut b = PathMap::<u64>::new();
        b.set_val_at(&[1u8, 2, 3], 3);

        let mut z = OverlayZipper::with_mapping(a.read_zipper(), b.read_zipper(), only_b);
        assert_eq!(z.descend_to_val(&[1u8, 2, 3]), 3);
        assert_eq!(z.path(), &[1u8, 2, 3]);
        assert_eq!(z.val(), Some(&3));
    }

    /// `ascend_until` / `ascend_until_branch` stop where the overlay branches or has a value, not
    /// where a source does: a branch formed by the union is a stop, a value the mapping filtered out
    /// is not.  `descend_until` doesn't stop at a filtered-out value either.  All three used to take
    /// the sources' stops
    #[test]
    fn overlay_until_moves_follow_the_overlay() {
        fn b_unless_a<'a>(a: Option<&'a u64>, b: Option<&'a u64>) -> Option<&'a u64> { if a.is_some() { None } else { b } }

        //A branch formed by the union
        let mut a = PathMap::<u64>::new();
        a.set_val_at(&[1u8, 0, 0, 0], 0);
        let mut b = PathMap::<u64>::new();
        b.set_val_at(&[1u8, 1, 0, 0], 0);
        let mut z = OverlayZipper::new(a.read_zipper(), b.read_zipper());
        z.descend_to(&[1u8, 0]);
        assert_eq!(z.ascend_until(), 1);
        assert_eq!(z.path(), &[1u8]);
        assert_eq!(z.child_count(), 2);
        z.descend_to(&[0u8, 0]);
        assert_eq!(z.ascend_until_branch(), 2);
        assert_eq!(z.path(), &[1u8]);

        //A value the mapping filters out
        let mut a = PathMap::<u64>::new();
        a.set_val_at(&[2u8], 0);
        a.set_val_at(&[2u8, 0, 0, 0, 0], 0);
        let b = PathMap::<u64>::new();
        let mut z = OverlayZipper::with_mapping(a.read_zipper(), b.read_zipper(), b_unless_a);
        z.descend_to(&[2u8, 0, 0]);
        assert_eq!(z.ascend_until(), 3);
        assert_eq!(z.path(), &[] as &[u8]);
        assert!(z.descend_until());
        assert_eq!(z.path(), &[2u8, 0, 0, 0, 0]);
        z.reset();
        assert!(z.descend_until_max_bytes(3));
        assert_eq!(z.path(), &[2u8, 0, 0]);
    }
}
