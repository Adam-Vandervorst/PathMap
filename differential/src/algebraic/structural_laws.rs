//! Numeric and higher-order convex laws outside the equation exporter's grammar.
use super::{Case, Class, Divergence, FuzzValue, model, signature};
use crate::path_geometry::{branch_rank, excess, kraft_order};
use pathmap::{
    PathMap,
    experimental::path_sets::{branches, hull},
    zipper::ZipperWriting,
};
use std::{cmp::Ordering, collections::BTreeSet};

type Space = PathMap<()>;

/// Compute the closed subsets from the pairwise LCP definition, independently
/// of the native branch kernel. Four source marks give at most seven closure
/// marks, so the entire inclusion order fits in a small bit-mask search.
fn closed_meet_distributive(a: &Space) -> bool {
    let source = a.iter().take(4).map(|(p, _)| (p, ())).collect();
    let mut closure = model::divergence(&source, &source);
    closure.extend(source);
    let paths: Vec<_> = closure.into_keys().collect();
    let closed_space: Space = paths.iter().map(|p| (p, ())).collect();
    let forks = branches(&closed_space);
    let mut fork_mask = 0usize;
    for (p, _) in forks.iter() {
        let Ok(i) = paths.binary_search(&p) else {
            return false;
        };
        fork_mask |= 1 << i;
    }
    let mut rules = Vec::new();
    for (i, x) in paths.iter().enumerate() {
        for (j, y) in paths[..i].iter().enumerate() {
            let n = x.iter().zip(y).take_while(|(l, r)| l == r).count();
            if n < x.len() && n < y.len() {
                let k = paths
                    .binary_search_by(|p| p.as_slice().cmp(&x[..n]))
                    .unwrap();
                rules.push(((1 << i) | (1 << j), 1 << k));
            }
        }
    }
    let full = (1usize << paths.len()) - 1;
    let mut covers = Vec::new();
    // Every proper superset has a larger mask, so maximal subsets appear first.
    for s in (0..full).rev() {
        let closed = rules
            .iter()
            .all(|&(pair, lcp)| s & pair != pair || s & lcp != 0);
        if s & fork_mask == fork_mask && !closed {
            return false;
        }
        if closed && !covers.iter().any(|&c| s & c == s) {
            covers.push(s);
        }
    }
    let expected: BTreeSet<_> = (0..paths.len())
        .map(|i| 1 << i)
        .filter(|bit| fork_mask & bit == 0)
        .map(|bit| full ^ bit)
        .collect();
    covers.iter().fold(full, |common, c| common & c) == fork_mask
        && covers.into_iter().collect::<BTreeSet<_>>() == expected
}

/// Use every available suffix shape of the chosen rank. Prefixing a suffix
/// by a case path also lets equal-rank grafts differ on single-shape inputs.
fn graft_ranks(code: &Space, suffixes: &[Space], paths: &[Vec<u8>]) -> Option<(usize, usize)> {
    if code.is_empty() {
        return None;
    }
    let ranks: Vec<_> = suffixes
        .iter()
        .filter(|s| !s.is_empty())
        .map(|s| (s, branch_rank(s)))
        .collect();
    let &(_, k) = ranks.first()?;
    let candidates: Vec<_> = ranks
        .iter()
        .filter(|(_, rank)| *rank == k)
        .map(|(s, _)| *s)
        .collect();
    let mut graft = Space::new();
    for (i, (prefix, _)) in code.iter().enumerate() {
        let stem = paths
            .get(i % paths.len().max(1))
            .map(Vec::as_slice)
            .unwrap_or_default();
        let suffix = candidates[i % candidates.len()];
        let focus = [prefix.as_slice(), stem].concat();
        let mut z = graft.write_zipper_at_path(&focus);
        z.graft_map(suffix.clone());
        // Include the focus mark in either configuration of graft_root_vals.
        if suffix.contains([]) {
            z.set_val(());
        }
    }
    Some((branch_rank(&graft), branch_rank(code) + k))
}

pub(super) fn check<V: FuzzValue>(case: &Case<V>) -> Vec<Divergence> {
    let spaces: Vec<Space> = case
        .operands
        .iter()
        .map(|m| m.iter().map(|(p, _)| (p, ())).collect())
        .collect();
    let a = &spaces[0];
    let tips = hull(a);
    let mut out = Vec::new();
    let mut fail = |law: &str, detail: String| {
        out.push(Divergence {
            class: Class::Law,
            signature: signature::<V>("law", &format!("path_set/{law}")),
            detail,
        })
    };
    if !closed_meet_distributive(a) {
        fail(
            "closed_meet_distributive",
            format!(
                "closed subset lattice of {:?}",
                a.iter().collect::<Vec<_>>()
            ),
        );
    }
    if !a.is_empty() {
        let rhs = 1 + excess(a, &branches(a));
        if tips.val_count() != rhs {
            fail(
                "tip_count",
                format!("{} tips, one plus fork excess is {rhs}", tips.val_count()),
            );
        }
    }
    if kraft_order(&tips) == Ordering::Greater {
        fail(
            "kraft_antichain",
            format!("overfull prefix code {:?}", tips.iter().collect::<Vec<_>>()),
        );
    }
    if let Some((got, expected)) = graft_ranks(&tips, &spaces[1..], &case.law_paths) {
        if got != expected {
            fail(
                "branchRank_graft",
                format!("grafted rank {got}, expected {expected}"),
            );
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn space(paths: &[&[u8]]) -> Space {
        paths.iter().map(|p| (p, ())).collect()
    }

    #[test]
    fn covers_and_heterogeneous_grafts() {
        for a in [
            Space::new(),
            space(&[&[]]),
            space(&[&[], &[1], &[1, 2], &[1, 3]]),
        ] {
            assert!(closed_meet_distributive(&a));
        }
        let code = space(&[&[0], &[1]]);
        let suffixes = [code.clone(), space(&[&[], &[7], &[7, 1], &[7, 2], &[7, 3]])];
        assert_eq!(graft_ranks(&code, &suffixes, &[vec![]]), Some((2, 2)));
        assert_eq!(
            graft_ranks(&space(&[&[]]), &[space(&[&[]])], &[]),
            Some((0, 0))
        );
    }

    #[test]
    fn kraft_and_tip_count_on_full_byte_fanout() {
        let mut code: Space = (0..=255u8).map(|b| ([b], ())).collect();
        assert_eq!(kraft_order(&code), Ordering::Equal);
        assert_eq!(excess(&code, &branches(&code)), 255);
        code.set_val_at([], ());
        assert_eq!(kraft_order(&code), Ordering::Greater);
        assert_eq!(
            kraft_order(&Space::single(vec![0; 256], ())),
            Ordering::Less
        );
    }
}
