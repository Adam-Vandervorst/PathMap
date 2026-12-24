//! `DependentProductZipperG`: a product zipper whose next factor is chosen by
//! a closure at each joint.
//!
//! The primary factor is map1 at `r`, `product_root`: the longest prefix of
//! root1 at which map1 has children.  (A random root1 is nearly always a fresh
//! dangling leaf, and a primary that holds no value makes the product empty.)
//! Every time the zipper stands on a leaf of its current factor (a location that
//! exists and has no children) it calls `enroll(ctx, path, n)`, where `path` is
//! the path from `r` and `n` the number of secondary factors already entered, and
//! the closure picks the next factor from a fixed set of snapshots taken right
//! after the header (so nothing aliases the live map0):
//!
//! ```text
//! n >= ctx.max_depth  -> no further factor
//! (n + |path| + Σ path) mod 4:
//!   0 -> map0 (snapshot) at its root
//!   1 -> map1 at its root
//!   2 -> map1 at root1 (often a lone dangling path)
//!   3 -> no further factor
//! ```
//!
//! No further factor keeps the leaf as it is.  A factor that holds no value
//! leaves it dangling.
//!
//! The context carries the depth bound (`max_depth`) and a call counter that
//! the closure threads through but never reads, so the trie presented does not
//! depend on the order of calls.  `Sources/Dependent.lean` mirrors the choice.
//!
//! Capabilities: no `ZipperForking`, no `ZipperInfallibleSubtries` (so no merge
//! and no `make_map`: `ZipperSubtries::try_make_map` is `None` -- probed, so a
//! `Some` would diverge), no `ZipperReadOnlyIteration`, and `val_count` is
//! `unimplemented!`.  `ZipperReadOnlyValues` is served, and the probe also
//! checks `ZipperReadOnlyConditionalValues` (`get_val_with_witness`).

use pathmap::zipper::*;
use pathmap::PathMap;

use crate::harness::*;
use crate::sources::product::product_root;
use crate::sources::trailer;

/// The carried context: the nesting bound and a call counter.
#[derive(Clone, Copy, Debug)]
pub struct Ctx {
    pub max_depth: usize,
    pub calls: usize,
}

/// The nesting bound: at most this many secondary factors on any path.
pub const MAX_DEPTH: usize = 2;

type Rz<'a> = ReadZipperUntracked<'a, 'static, u64>;

impl<'a, F> ReadSource for DependentProductZipperG<'a, Rz<'a>, Rz<'a>, u64, Ctx, F>
where
    F: Clone + for<'x> FnOnce(Ctx, &'x [u8], usize) -> (Ctx, Option<Rz<'a>>),
{
    const SKIP: &'static str = "skip:dependent";
    const VAL_COUNT: bool = false;
    fn dump_fork(&self) -> Option<String> {
        None
    }
    fn make_map_val_count(&self) -> Option<usize> {
        // `ZipperSubtries` is implemented but declines: no native subtries, no
        // map, no trie ref.  Probed so that a change shows up as a divergence.
        let _ = ZipperSubtries::<u64>::alloc(self);
        if ZipperSubtries::<u64>::native_subtries(self) || ZipperSubtries::<u64>::trie_ref(self).is_some() {
            return Some(usize::MAX);
        }
        // The factor bookkeeping, checked here because this probe otherwise
        // answers the skip token: a violation answers a number instead, which
        // no KNOWN entry covers.  `path_indices` are the depths at which the
        // factors on the stack begin, so they never decrease (a factor that is
        // only a root value has the next one stacked at the same depth) and none
        // is below the focus; `focus_factor` counts the ones strictly above it (a
        // factor entered at the focus has not been moved into).  The doc's
        // `path_indices().len() == focus_factor()` does not hold at a joint, where
        // the factors just entered are listed too (finding D4).
        let (pi, ff, depth) = (self.path_indices(), self.focus_factor(), self.depth());
        let above = pi.iter().filter(|&&i| i < depth).count();
        if !pi.is_sorted() || pi.iter().any(|&i| i > depth) || ff != above {
            return Some(usize::MAX - 1);
        }
        ZipperSubtries::<u64>::try_make_map(self).map(|m| m.val_count())
    }
    fn get_val_probe(&self, path: &[u8]) -> Option<(Option<u64>, Option<u64>, bool)> {
        let (g, ga) = (self.get_val().copied(), self.get_val_at(path).copied());
        let w = self.witness();
        let gw = self.get_val_with_witness(&w).copied();
        // Concrete-zipper queries, for coverage: neither is observable here.
        let _ = (self.is_shared(), self.shared_node_id());
        let agree = g == self.val().copied() && ga == self.val_at(path).copied() && gw == g;
        Some((g, ga, agree))
    }
    fn to_next_get_val_probe(&mut self) -> Option<(bool, Option<u64>, bool)> {
        None
    }
}

/// The factor choice; `Sources/Dependent.lean` `choose` mirrors it.
pub fn choose(path: &[u8], n: usize) -> usize {
    (n + path.len() + path.iter().map(|&b| b as usize).sum::<usize>()) % 4
}

/// The `enroll` closure over the snapshots (a function so the factors'
/// lifetime can be named).
fn make_enroll<'a>(
    s0: &'a PathMap<u64>,
    s1: &'a PathMap<u64>,
    r1: &'a [u8],
) -> impl Clone + for<'x> FnOnce(Ctx, &'x [u8], usize) -> (Ctx, Option<Rz<'a>>) + 'a {
    move |c: Ctx, path: &[u8], n: usize| {
        let next = Ctx { max_depth: c.max_depth, calls: c.calls + 1 };
        if n >= c.max_depth {
            return (next, None);
        }
        let z = match choose(path, n) {
            0 => Some(s0.read_zipper()),
            1 => Some(s1.read_zipper()),
            2 => Some(s1.read_zipper_at_path(r1)),
            _ => None,
        };
        (next, z)
    }
}

/// `--source dependent` (see the module docs).
pub fn run(bytes: &[u8], check: bool) -> String {
    let Some(mut d) = Dec::new(bytes) else { return "EMPTY\n".to_string(); };
    let Some((mut map0, map1, root0, root1)) = decode_header(&mut d) else {
        return "EMPTY\n".to_string();
    };
    // Snapshots for the factors, taken after the header; map1 is never written.
    let snap0: PathMap<u64> = map0.clone();
    let snap1: PathMap<u64> = map1.clone();
    let r = product_root(&map1, &root1);
    let mut out = String::new();
    {
        let enroll = make_enroll(&snap0, &snap1, &root1);
        let mut rz = DependentProductZipperG::new_enroll(
            map1.read_zipper_at_path(&r),
            Ctx { max_depth: MAX_DEPTH, calls: 0 },
            enroll,
        );
        rz.prepare_buffers();
        rz.reserve_buffers(64, 8);
        let mut wz = map0.write_zipper_at_path(&root0);
        run_ops(&mut d, &mut out, &mut wz, &root0, &mut rz, &r, check);
    }
    trailer(&mut out, &map0, &map1, &root0, &r);
    out
}
