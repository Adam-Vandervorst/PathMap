import PathMapModel.Sources.Product

/-!
# `DependentProductZipperG`

`DependentProductZipperG::new_enroll(map1.read_zipper_at_path(root1), ctx,
enroll)`, from `differential/src/sources/dependent.rs`.  A product zipper
whose next factor is computed, at each joint, by `enroll(ctx, path, n)`:
`path` is the path from the zipper's root to the joint and `n` the number of
secondary factors already entered.

## What the trie presented is

A **joint** is a leaf of the factor the focus is in: a location that exists
and has no children (`is_path_end`).  At a joint the closure may return a
factor, whose trie is grafted *below* the joint:

* the joint's own value is the earlier factor's (`factor_idx(true)` skips the
  factors entered at the current depth), so a factor's root value is never
  seen;
* the root of the primary counts: a primary that is only a root value is a joint;
* a factor that is only a root value leaves the joint a leaf, so the closure is
  asked again there, with `n + 1`: factors entered at one joint stack;
* a factor that holds no value ends the product there, and the joint is left
  **dangling**: it exists, with no value and nothing below it.  The factors
  aren't known ahead of time, so the path itself can't be taken back (user,
  2026-12-24, PR #217);
* a primary that holds no value makes the product empty, and the closure is
  never asked.

Every read is the native `Zip` specification applied to the view, `val_at`
included: `val_at(p)` is what `descend_to(p)` then `val()` would see.  The
crate's `val_at`/`get_val_at` look only in the focus factor (finding D3).

The primary is rooted at `r`, `Product.productRoot`: the longest prefix of
root1 at which map1 has children.  root1 itself is nearly always a fresh dangling
leaf, and a primary there would hold no value.

So the view is map1 with everything from `r` down replaced by `expand` of
map1's subtrie at `r`: walk the factor's locations, and below every leaf
splice in the expansion of the factor the closure picks there.  This is the
same denotation as the fixed-factor `ProductZipperG` (at every leaf of factor
`i`, factor `i+1` is grafted; the earlier value wins), with the factor chosen
per joint, and with a dangling joint where `ProductZipperG` would be empty.

## The closure

```text
n >= maxDepth                        -> none
(n + |path| + Σ path) mod 4 = 0      -> map0 (snapshot after the header)
                             = 1      -> map1 at its root
                             = 2      -> map1 at root1
                             = 3      -> none
```

map1 at root1 is often a lone dangling path, so factors without a value are
common.  The context carries `maxDepth` and a call counter the choice never
reads, so the view is a function of the seeded maps alone.

## Capabilities

No `ZipperForking`, no `ZipperInfallibleSubtries` (its `ZipperSubtries` impl
declines: `try_make_map` is `None`), no `ZipperReadOnlyIteration`, and
`val_count` is `unimplemented!`.  `ZipperReadOnlyValues` is implemented.
-/

namespace PathMapModel
namespace Dependent

/-- `MAX_DEPTH` in `dependent.rs`: at most this many secondary factors. -/
def maxDepth : Nat := 2

/-- `choose` in `dependent.rs`. -/
def choose (p : Path) (n : Nat) : Nat :=
  (n + p.length + (p.map (·.toNat)).foldl (· + ·) 0) % 4

/-- The factor the closure returns at joint `p` (relative to the primary's root)
with `n` secondary factors entered. -/
def factor (m0 m1 : PathMap UInt64) (r1 : Path) (p : Path) (n : Nat) :
    Option (PathMap UInt64) :=
  if n ≥ maxDepth then none
  else match choose p n with
    | 0 => some m0
    | 1 => some m1
    | 2 => some (m1.subtrie r1)
    | _ => none

/-- The entries of factor `t` entered at `base` with `k` factors already on the
stack (`k = 0`: the primary), each joint replaced by the expansion there.
`rootVal` is the value shown at the factor's root: its own for the primary, the
joint's for a later factor, whose root value is never seen.  `t.entries` is
canonical, so a location is a leaf iff the next entry does not extend it, and the
output is canonical too (an expansion sorts between its joint and the joint's next
sibling).  `fuel` bounds the recursion; the closure stops at `maxDepth`, so
`maxDepth + 1` suffices. -/
def expand (fac : Path → Nat → Option (PathMap UInt64)) :
    Nat → PathMap UInt64 → Path → Nat → Option UInt64 → List (Path × Option UInt64)
  | 0, t, base, _, rootVal =>
    t.entries.map fun (q, v) => (base ++ q, if q.isEmpty then rootVal else v)
  | fuel + 1, t, base, k, rootVal =>
    let rec go : List (Path × Option UInt64) → List (Path × Option UInt64)
      | [] => []
      | (q, v) :: rest =>
        let leaf := match rest with
          | (q', _) :: _ => !Path.isPrefixOf q q'
          | [] => true
        let v := if q.isEmpty then rootVal else v
        let here := match (if leaf then fac (base ++ q) k else none) with
          | none => [(base ++ q, v)]
          | some s =>
            if Product.hasValue s then expand fac fuel s (base ++ q) (k + 1) v
            else [(base ++ q, none)]
        here ++ go rest
    go t.entries

/-- map1 with its subtrie at the primary's root replaced by the product
expansion. -/
def view (m0 m1 : PathMap UInt64) (_r0 r1 : Path) : PathMap UInt64 × Path :=
  let r := Product.productRoot m1 r1
  let primary := m1.subtrie r
  let prod :=
    if Product.hasValue primary then
      expand (factor m0 m1 r1) (maxDepth + 1) primary [] 0 (primary.valAt [])
    else [([], none)]
  let before := m1.entries.filter fun (p, _) => Path.lt p r
  let after := m1.entries.filter fun (p, _) => !Path.lt p r && !Path.isPrefixOf r p
  ({ entries := before ++ prod.map (fun (q, v) => (r ++ q, v)) ++ after }, r)

end Dependent

def Dependent.caps : Caps :=
  { fork := false, makeMap := false, merge := false, getValIter := false, valCount := false }

def Source.dependent : Source :=
  { name := "dependent", view := Dependent.view, caps := Dependent.caps }

namespace Dependent

/-! ## Fixtures -/

private def mkT (vs : List (Path × UInt64)) : PathMap UInt64 := PathMap.mk' vs []

/-- The view is canonical: what `mk'` would make of its own entries. -/
private def canonical (t : PathMap UInt64) : Bool :=
  (PathMap.mk' t.vals t.paths).entries == t.entries

private def ents (t : PathMap UInt64 × Path) := (t.1.entries, t.2)

-- Primary `{[1]:5}` at root `[]`: the joint `[1]` has `choose [1] 0 = 2`,
-- map1 at root1 (the primary itself); its leaf `[1,1]` has
-- `choose [1,1] 1 = 1`, map1 again; at `[1,1,1]` two factors are entered
-- and the closure stops.
#guard (view (mkT [([7], 9)]) (mkT [([1], 5)]) [] []).1.vals ==
  [([1], 5), ([1, 1], 5), ([1, 1, 1], 5)]
-- The joint `[3]` (`choose = 0`: map0) keeps the primary's value; map0's root
-- value `3` is hidden.
#guard (view (mkT [([], 3), ([2], 4)]) (mkT [([], 1), ([3], 6)]) [] []).1.vals ==
  [([], 1), ([3], 6), ([3, 2], 4), ([3, 2, 2], 4)]
-- A primary that is only a root value is a joint: `choose [] 0 = 0` grafts map0
-- there, and at its leaf `[2]` `choose [2] 1 = 0` grafts it again.
#guard (view (mkT [([2], 4)]) (mkT [([], 1)]) [] []).1.vals == [([], 1), ([2], 4), ([2, 2], 4)]
-- map0 is empty at the joint `[3]`: it is left dangling.
#guard ents (view PathMap.empty (mkT [([3], 5)]) [] []) == ([([], none), ([3], none)], [])
-- So is one below a factor: `[1]` gets map1 at root1, whose leaf `[1,3]` has
-- `choose = 3` (no factor, the value stays) and `[1,1]` gets map1, ...
#guard (view PathMap.empty (mkT [([1], 5), ([3], 6)]) [] []).1.entries ==
  [([], none), ([1], some 5), ([1, 1], some 5), ([1, 1, 1], some 5), ([1, 1, 3], some 6),
   ([1, 3], some 6), ([3], none)]
-- A factor that is only a root value stacks: at `[3]` map0 = {[]:7} is entered,
-- then `choose [3] 1 = 1` picks map1.
#guard (view (mkT [([], 7)]) (mkT [([3], 5)]) [] []).1.vals == [([3], 5), ([3, 3], 5)]
-- With no value after the root-only factor, the joint dangles: at `[2, 2]`,
-- `choose = 2 + 4 = 2` is map1 at root1 = `[9]`, a lone dangling path.
#guard ((view (mkT [([1], 1)]) (PathMap.mk' [([2, 2], 5)] [[9]]) [] [9]).1.entries.find?
  (·.1 == [2, 2])) == some ([2, 2], none)
-- A primary without a value: the product is empty.
#guard ents (view (mkT [([2], 4)]) (PathMap.mk' [] [[5]]) [] []) == ([([], none)], [])
#guard canonical (view (mkT [([2], 4), ([2, 3], 1), ([0], 0)])
  (mkT [([1], 5), ([1, 2], 7), ([3], 0)]) [] []).1

end Dependent
end PathMapModel
