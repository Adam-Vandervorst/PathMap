//! The cost of a [BoundedZipper], next to doing the same with the zipper it wraps.
//!
//! Every case is named `trie/source/bound/variant`, and runs once with `variant` `bare` and
//! once with `bounded`.  `bounded` runs a workload on a `BoundedZipper` over the source zipper.
//! `bare` runs it on the source zipper alone, stopping or skipping by hand where the bound would:
//!
//! - `after`: the bound sorts after every path, and what is below it is kept, so nothing is
//!   dropped.  `bare` is the plain workload, and the difference is what the wrapper costs.
//! - `below_mid`: the bound is the median path, and what is below it is kept.  `bare` compares
//!   the path with the bound to know where to stop.
//! - `above_mid`: the bound is the median path, and what is above it is kept.  `bare` descends
//!   to the bound and starts from there.
//!
//! The tries are dense 4-byte counters, random 8-byte keys, the words of Shakespeare, and the
//! expressions of a MORK space.  The sources are a read zipper, a read zipper behind a
//! [PrefixZipper], and with the `arena_compact` feature, an [ArenaCompactTree] zipper.

use std::fmt;
use std::cell::OnceCell;
use divan::{Bencher, Divan, black_box};
use pathmap::{PathMap, zipper::*};
#[cfg(feature = "arena_compact")]
use pathmap::arena_compact::ArenaCompactTree;
use rand::{Rng, SeedableRng, rngs::StdRng};

fn main() {
    Divan::from_args().sample_count(30).main();
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Trie { DenseU32, SparseU64, Words, Logic }

#[derive(Clone, Copy, PartialEq, Eq)]
enum Source {
    Read,
    Prefix,
    #[cfg(feature = "arena_compact")]
    Act,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum BoundCase { After, BelowMid, AboveMid }

#[derive(Clone, Copy)]
struct Case {
    trie: Trie,
    source: Source,
    bound: BoundCase,
    bounded: bool,
}

impl fmt::Display for Case {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let trie = match self.trie {
            Trie::DenseU32 => "dense_u32",
            Trie::SparseU64 => "sparse_u64",
            Trie::Words => "words",
            Trie::Logic => "logic",
        };
        let source = match self.source {
            Source::Read => "read",
            Source::Prefix => "prefix",
            #[cfg(feature = "arena_compact")]
            Source::Act => "act",
        };
        let bound = match self.bound {
            BoundCase::After => "after",
            BoundCase::BelowMid => "below_mid",
            BoundCase::AboveMid => "above_mid",
        };
        write!(f, "{trie}/{source}/{bound}/{}", if self.bounded { "bounded" } else { "bare" })
    }
}

fn cases() -> Vec<Case> {
    let sources = [
        Source::Read,
        Source::Prefix,
        #[cfg(feature = "arena_compact")]
        Source::Act,
    ];
    let mut cases = Vec::new();
    for trie in [Trie::DenseU32, Trie::SparseU64, Trie::Words, Trie::Logic] {
        for source in sources {
            for bound in [BoundCase::After, BoundCase::BelowMid, BoundCase::AboveMid] {
                for bounded in [false, true] {
                    cases.push(Case { trie, source, bound, bounded });
                }
            }
        }
    }
    cases
}

/// The path a [PrefixZipper] source puts in front of the trie
const PREFIX: &[u8] = b"space/facts/";

/// A trie and what the workloads need to know about it
struct Data {
    map: PathMap<()>,
    #[cfg(feature = "arena_compact")]
    act: ArenaCompactTree<Vec<u8>>,
    /// The median path
    mid: Vec<u8>,
    /// A path that sorts after every path in the trie
    after: Vec<u8>,
    /// Paths spread evenly over the trie, to look up
    sample: Vec<Vec<u8>>,
    /// The depth to iterate at with the `k_path` methods
    k: usize,
}

fn data_file(name: &str) -> std::path::PathBuf {
    let data_dir = match std::env::var("BENCH_DATA_DIR") {
        Ok(val) => std::path::PathBuf::from(val),
        Err(_) => std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("benches"),
    };
    data_dir.join(name)
}

fn build(trie: Trie) -> Data {
    let mut map = PathMap::<()>::new();
    let k = match trie {
        Trie::DenseU32 => {
            for i in 0..500_000u32 {
                map.insert(i.to_be_bytes(), ());
            }
            4
        },
        Trie::SparseU64 => {
            let mut rng = StdRng::seed_from_u64(1);
            for _ in 0..500_000 {
                map.insert(rng.random::<u64>().to_be_bytes(), ());
            }
            8
        },
        Trie::Words => {
            let text = std::fs::read_to_string(data_file("shakespeare.txt")).unwrap();
            for word in text.split(|c: char| !c.is_alphanumeric()).filter(|word| !word.is_empty()) {
                map.insert(word, ());
            }
            3
        },
        Trie::Logic => {
            let paths = std::fs::File::open(data_file("big_logic.metta.paths")).unwrap();
            pathmap::paths_serialization::deserialize_paths(map.write_zipper(), paths, ()).unwrap();
            3
        },
    };
    let paths: Vec<Vec<u8>> = map.iter().map(|(path, _)| path).collect();
    let mid = paths[paths.len() / 2].clone();
    let mut after = paths.last().unwrap().clone();
    after.push(0);
    let sample = paths.iter().step_by((paths.len() / 4096).max(1)).cloned().collect();
    Data {
        #[cfg(feature = "arena_compact")]
        act: ArenaCompactTree::from_zipper(map.read_zipper(), |_| 0),
        k: k.min(mid.len()),
        map, mid, after, sample,
    }
}

/// Builds each trie once.  An `ArenaCompactTree` can't be shared between threads, so each thread
/// that asks gets its own, which for these single-threaded benchmarks is one
fn data(trie: Trie) -> &'static Data {
    thread_local! {
        static DATA: [OnceCell<&'static Data>; 4] = const { [OnceCell::new(), OnceCell::new(), OnceCell::new(), OnceCell::new()] };
    }
    DATA.with(|data| *data[trie as usize].get_or_init(|| Box::leak(Box::new(build(trie)))))
}

#[derive(Clone, Copy)]
enum Workload { Construct, NextVal, KPath, Steps, Lookups, ValAt }

/// What a workload gets, next to the zipper
struct Params {
    bound_case: BoundCase,
    /// The median path, which is the bound in the `mid` cases
    mid: Vec<u8>,
    sample: Vec<Vec<u8>>,
    k: usize,
}

impl Params {
    /// Whether the bound keeps `path`.  For the `bare` variants, which have to check by hand
    #[inline]
    fn keeps(&self, path: &[u8]) -> bool {
        match self.bound_case {
            BoundCase::After => true,
            BoundCase::BelowMid => path < &self.mid[..],
            BoundCase::AboveMid => path > &self.mid[..],
        }
    }
}

/// Visits every value with `to_next_val`
fn next_val<Z: ZipperIteration + ZipperPath>(z: &mut Z, by_hand: Option<&Params>) -> usize {
    let mut count = 0;
    match by_hand.map(|params| (params.bound_case, params)) {
        None | Some((BoundCase::After, _)) => {
            while z.to_next_val() {
                count += 1;
            }
        },
        Some((BoundCase::BelowMid, params)) => {
            while z.to_next_val() && z.path() < &params.mid[..] {
                count += 1;
            }
        },
        Some((BoundCase::AboveMid, params)) => {
            z.descend_to(&params.mid);
            while z.to_next_val() {
                count += 1;
            }
        },
    }
    count
}

/// Visits every path `k` bytes below the root with `descend_first_k_path` and `to_next_k_path`
fn k_path<Z: ZipperIteration + ZipperPath>(z: &mut Z, k: usize, by_hand: Option<&Params>) -> usize {
    let mut count = 0;
    match by_hand.map(|params| (params.bound_case, params)) {
        None | Some((BoundCase::After, _)) => {
            if z.descend_first_k_path(k) {
                count += 1;
                while z.to_next_k_path(k) {
                    count += 1;
                }
            }
        },
        Some((BoundCase::BelowMid, params)) => {
            if z.descend_first_k_path(k) {
                while z.path() <= &params.mid[..k] {
                    count += 1;
                    if !z.to_next_k_path(k) {
                        break
                    }
                }
            }
        },
        Some((BoundCase::AboveMid, params)) => {
            z.descend_to(&params.mid[..k]);
            count += 1;
            while z.to_next_k_path(k) {
                count += 1;
            }
        },
    }
    count
}

/// Visits every path with `to_next_step`, a byte at a time
fn steps<Z: ZipperIteration + ZipperPath>(z: &mut Z, by_hand: Option<&Params>) -> usize {
    let mut count = 0;
    match by_hand.map(|params| (params.bound_case, params)) {
        None | Some((BoundCase::After, _)) => {
            while z.to_next_step() {
                count += 1;
            }
        },
        Some((BoundCase::BelowMid, params)) => {
            while z.to_next_step() && z.path() < &params.mid[..] {
                count += 1;
            }
        },
        Some((BoundCase::AboveMid, params)) => {
            z.descend_to(&params.mid);
            while z.to_next_step() {
                count += 1;
            }
        },
    }
    count
}

/// Moves to each of the sample paths from the root, and checks for a value
fn lookups<Z: ZipperIteration + ZipperPath>(z: &mut Z, params: &Params, by_hand: bool) -> usize {
    let mut count = 0;
    for path in &params.sample {
        if by_hand && !params.keeps(path) {
            continue
        }
        z.reset();
        z.descend_to(path);
        count += z.is_val() as usize;
    }
    count
}

/// Reads each of the sample paths from the root with `val_at`
fn val_at<Z: ZipperValuesAt<()>>(z: &mut Z, params: &Params, by_hand: bool) -> usize {
    let mut count = 0;
    for path in &params.sample {
        if by_hand && !params.keeps(path) {
            continue
        }
        count += z.val_at(path).is_some() as usize;
    }
    count
}

fn bench_zipper<Z, B>(bencher: Bencher, workload: Workload, params: &Params, by_hand: bool, make: impl Fn() -> Z, bare: impl Fn() -> B)
    where
        Z: ZipperIteration + ZipperPath + ZipperValuesAt<()>,
        B: ZipperIteration + ZipperPath + ZipperValuesAt<()>,
{
    let by_hand_params = by_hand.then_some(params);
    //What the hand-written variant and the `BoundedZipper` count may differ by the few paths that
    // lie along the bound, but no more than that
    let check = |count: usize, expected: usize| {
        assert!(count.abs_diff(expected) <= params.mid.len() + 2, "counted {count}, and a bare zipper {expected}");
        assert!(expected > 0);
    };
    match workload {
        Workload::Construct => bencher.bench_local(|| black_box(make())),
        Workload::NextVal => {
            check(next_val(&mut make(), by_hand_params), next_val(&mut bare(), Some(params)));
            bencher.with_inputs(&make).bench_local_values(|mut z| next_val(&mut z, by_hand_params))
        },
        Workload::KPath => {
            check(k_path(&mut make(), params.k, by_hand_params), k_path(&mut bare(), params.k, Some(params)));
            bencher.with_inputs(&make).bench_local_values(|mut z| k_path(&mut z, params.k, by_hand_params))
        },
        Workload::Steps => {
            check(steps(&mut make(), by_hand_params), steps(&mut bare(), Some(params)));
            bencher.with_inputs(&make).bench_local_values(|mut z| steps(&mut z, by_hand_params))
        },
        Workload::Lookups => {
            check(lookups(&mut make(), params, by_hand), lookups(&mut bare(), params, true));
            bencher.with_inputs(&make).bench_local_values(|mut z| lookups(&mut z, params, by_hand))
        },
        Workload::ValAt => {
            check(val_at(&mut make(), params, by_hand), val_at(&mut bare(), params, true));
            bencher.with_inputs(&make).bench_local_values(|mut z| val_at(&mut z, params, by_hand))
        },
    }
}

fn bench_source<Z>(bencher: Bencher, workload: Workload, case: Case, prefix: &[u8], source: impl Fn() -> Z)
    where Z: ZipperIteration + ZipperPath + ZipperValuesAt<()> + Clone
{
    let data = data(case.trie);
    let prefixed = |path: &[u8]| [prefix, path].concat();
    let params = Params {
        bound_case: case.bound,
        mid: prefixed(&data.mid),
        sample: data.sample.iter().map(|path| prefixed(path)).collect(),
        k: prefix.len() + data.k,
    };
    if case.bounded {
        let after = prefixed(&data.after);
        let bounded = || match case.bound {
            BoundCase::After => BoundedZipper::below(source(), &after[..], false),
            BoundCase::BelowMid => BoundedZipper::below(source(), &params.mid[..], false),
            BoundCase::AboveMid => BoundedZipper::above(source(), &params.mid[..], false),
        };
        bench_zipper(bencher, workload, &params, false, bounded, &source)
    } else {
        bench_zipper(bencher, workload, &params, true, &source, &source)
    }
}

fn bench_case(bencher: Bencher, workload: Workload, case: Case) {
    let data = data(case.trie);
    match case.source {
        Source::Read => bench_source(bencher, workload, case, &[], || data.map.read_zipper()),
        Source::Prefix => bench_source(bencher, workload, case, PREFIX, || PrefixZipper::new(PREFIX, data.map.read_zipper())),
        #[cfg(feature = "arena_compact")]
        Source::Act => bench_source(bencher, workload, case, &[], || data.act.read_zipper()),
    }
}

#[divan::bench(args = cases())]
fn construct(bencher: Bencher, case: &Case) {
    bench_case(bencher, Workload::Construct, *case)
}

#[divan::bench(args = cases())]
fn next_val_iter(bencher: Bencher, case: &Case) {
    bench_case(bencher, Workload::NextVal, *case)
}

#[divan::bench(args = cases())]
fn k_path_iter(bencher: Bencher, case: &Case) {
    bench_case(bencher, Workload::KPath, *case)
}

#[divan::bench(args = cases())]
fn step_iter(bencher: Bencher, case: &Case) {
    bench_case(bencher, Workload::Steps, *case)
}

#[divan::bench(args = cases())]
fn descend_to_lookups(bencher: Bencher, case: &Case) {
    bench_case(bencher, Workload::Lookups, *case)
}

#[divan::bench(args = cases())]
fn val_at_lookups(bencher: Bencher, case: &Case) {
    bench_case(bencher, Workload::ValAt, *case)
}
