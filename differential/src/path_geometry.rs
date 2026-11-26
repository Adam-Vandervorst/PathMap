// Finite geometry of valued paths, shared by the trace and algebraic fuzzers.
// This module also compiles inside a standalone trace reproducer.
use pathmap::{
    PathMap,
    experimental::path_sets::{branches, hull},
    zipper::Zipper,
};
use std::cmp::Ordering;

/// Compare the Kraft weight with one, exactly at any depth. Each unused slot
/// supplies 256 slots at the next depth. Once more slots remain than there
/// are keys in the whole input, the inequality is already strict.
pub(crate) fn kraft_order(a: &PathMap<()>) -> Ordering {
    let mut lengths = vec![0usize];
    for (p, _) in a.iter() {
        if lengths.len() <= p.len() {
            lengths.resize(p.len() + 1, 0);
        }
        lengths[p.len()] += 1;
    }
    let count = a.val_count();
    let mut slots = 1usize;
    for occupied in lengths {
        let Some(free) = slots.checked_sub(occupied) else {
            return Ordering::Greater;
        };
        if free > count {
            return Ordering::Less;
        }
        slots = free.saturating_mul(256);
    }
    0.cmp(&slots)
}

pub(crate) fn branch_rank(a: &PathMap<()>) -> usize {
    let mut forks = branches(a);
    let mut rank = 0;
    let height = a.iter().map(|(p, _)| p.len()).max().unwrap_or(0);
    while !forks.is_empty() {
        rank += 1;
        assert!(
            rank <= height,
            "branch iteration exceeded input height {height}"
        );
        forks = branches(&forks);
    }
    rank
}

pub(crate) fn excess(a: &PathMap<()>, forks: &PathMap<()>) -> usize {
    forks
        .iter()
        .map(|(p, _)| a.read_zipper_at_path(p).child_count().saturating_sub(1))
        .sum()
}

pub(crate) fn profile<V: Clone + Send + Sync + Unpin>(src: &PathMap<V>) -> String {
    // Remove bare edges before counting children.
    let a: PathMap<()> = src.iter().map(|(p, _)| (p, ())).collect();
    let forks = branches(&a);
    let generators = a.iter().filter(|(p, _)| !forks.contains(p)).count();
    let order = match kraft_order(&a) {
        Ordering::Less => "<",
        Ordering::Equal => "=",
        Ordering::Greater => ">",
    };
    format!(
        "{},{},{},{},{}",
        branch_rank(&a),
        hull(&a).val_count(),
        excess(&a, &forks),
        generators,
        order
    )
}
