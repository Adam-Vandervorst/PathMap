import PrunedModel

/-! Export the structural predicates evaluated by the algebraic fuzzer. A primitive
    observation has a Lean meaning and a Rust argument. Comparisons and connectives
    generate Rust and compose their meanings. Every emitted predicate requires a proof. -/
open PrunedModel PrunedModel.Convex PathMapModel

namespace StructuralExport

private structure Term (S : Type) (α : Sort u) where
  meaning : S → α
  args : List (String × String)
  rust : String

private def nat (name : String) (f : S → Nat) : Term S Nat := ⟨f, [(name, "usize")], name⟩
private def prop (name : String) (f : S → Prop) : Term S Prop := ⟨f, [(name, "bool")], name⟩
private def one : Term S Nat := ⟨fun _ => 1, [], "1"⟩
private def op (f : α → β → γ) (symbol : String) (a : Term S α) (b : Term S β) : Term S γ :=
  ⟨fun s => f (a.meaning s) (b.meaning s), a.args ++ b.args, s!"({a.rust} {symbol} {b.rust})"⟩
private def plus {S : Type} := @op Nat Nat Nat S (· + ·) "+"
private def eqN {S : Type} := @op Nat Nat Prop S Eq "=="
private def leN {S : Type} := @op Nat Nat Prop S LE.le "<="
private def iffP {S : Type} := @op Prop Prop Prop S Iff "=="
private def implies (p q : Term S Prop) : Term S Prop :=
  ⟨fun s => p.meaning s → q.meaning s, p.args ++ q.args, s!"(!{p.rust} || {q.rust})"⟩

private def law (name : Lean.Name) (expr : Term S Prop) (_ : ∀ s, expr.meaning s) : String :=
  let args := String.intercalate ", " ((expr.args.eraseDups).map fun (n,t) => s!"{n}: {t}")
  let id := name.toString.splitOn "." |>.getLast!
  let code := if expr.rust.startsWith "(" then (expr.rust.drop 1 |>.dropEnd 1).toString else expr.rust
  s!"pub(super) fn {id}({args}) -> Check " ++ "{\n" ++
    s!"    (\"{id}\", {code})" ++ "\n}\n"

private def rank := nat "rank" branchRank
private def tips := nat "tips" (fun a => count (hull a))
private def live := prop "live" (fun a => a ≠ ofPaths [])

private structure Fork where
  a : PathSpace
  n : Nat

private def hasFork (s : Fork) := ∃ (p : Path) (c d : UInt8), c ≠ d ∧
  (unwrap s.a (p ++ [c]) ≠ ofPaths [] ∧ s.n ≤ branchRank (unwrap s.a (p ++ [c]))) ∧
  (unwrap s.a (p ++ [d]) ≠ ofPaths [] ∧ s.n ≤ branchRank (unwrap s.a (p ++ [d])))

private structure Graft where
  a : PathSpace
  b : Path → PathSpace
  k : Nat
  code : Antichain a
  nonempty : a ≠ ofPaths []
  occupied : ∀ p ∈ a, b p ≠ ofPaths []
  ranks : ∀ p ∈ a, branchRank (b p) = k

private structure Interval where
  a : PathSpace
  c : PathSpace
  closed : IsClosed a
  subset : Included c a

private structure Mark where
  a : PathSpace
  p : Path
  closed : IsClosed a
  marked : p ∈ a

private structure Edits where
  t : PathSpace
  p : Path
  q : Path

private def commuteAt (s : Edits) (f g : PathSpace → PathSpace) :=
  PrunedMap.localEdit s.p f (PrunedMap.localEdit s.q g s.t) =
    PrunedMap.localEdit s.q g (PrunedMap.localEdit s.p f s.t)

private def clear (_ : PathSpace) := PrunedMap.empty (V := Unit)
private def mark (_ : PathSpace) := PrunedMap.mk' [([], ())]

-- These three finite probes decide the universal predicate on any starting map.
private theorem edits_test (s : Edits) :
    (commuteAt s clear mark ∧ commuteAt s mark clear ∧ commuteAt s basis hull) ↔
      (¬ (s.p ≼ s.q) = true) ∧ (¬ (s.q ≼ s.p) = true) := by
  rcases s with ⟨t,p,q⟩
  constructor
  · rintro ⟨left, right, _⟩
    constructor
    · intro hp
      obtain ⟨r, rfl⟩ := (Path.isPrefixOf_iff p q).mp hp
      exact PrunedMap.clear_mark_conflict () p r t left
    · intro hq
      obtain ⟨r, rfl⟩ := (Path.isPrefixOf_iff q p).mp hq
      exact PrunedMap.clear_mark_conflict () q r t right.symm
  · intro h
    have all := (PrunedMap.localEdits_commute_iff (V := Unit) p q).mpr h
    exact ⟨all _ _ _, all _ _ _, all _ _ _⟩

private def space (name : String) (f : S → PathSpace) : Term S PathSpace :=
  ⟨f, [(name, "&pathmap::PathMap<()>")], name⟩

private def eqSpace (a b : Term S PathSpace) : Term S Prop :=
  ⟨fun s => a.meaning s = b.meaning s, a.args ++ b.args,
    s!"super::structural_probes::same_keys({a.rust}, {b.rust})"⟩

private def fullCapacity (f : PathSpace → PathSpace) : Term PathSpace Prop :=
  ⟨fun a => kraft (height a) (f a) ≤ 256 ^ height a, [("order", "std::cmp::Ordering")],
    "(order != std::cmp::Ordering::Greater)"⟩

private def enoughTips : Term PathSpace Prop :=
  ⟨fun a => 2 ^ branchRank a ≤ count (hull a), rank.args ++ tips.args,
    "(tips.checked_ilog2().is_some_and(|log| rank <= log as usize))"⟩

private def laws : List String := [
  law ``tip_count
    (implies live (eqN tips (plus one (nat "excess" excess)))) (fun _ => tip_count),
  law ``branchRank_le_height (leN rank (nat "height" height)) branchRank_le_height,
  -- Taking the integer logarithm on the Rust side avoids overflowing a machine shift.
  law ``pow_branchRank_le_tip_count
    (implies live enoughTips)
    (fun _ => pow_branchRank_le_tip_count),
  law ``kraft_antichain (implies (prop "antichain" Antichain) (fullCapacity id))
    (fun _ h => kraft_antichain h (Nat.le_refl _)),
  law ``kraft_basis (fullCapacity basis) kraft_basis,
  law ``kraft_hull (fullCapacity hull) kraft_hull,
  law ``branchRank_succ_le_iff
    (iffP (leN (plus (nat "n" Fork.n) one) (nat "rank" (fun s => branchRank s.a)))
      (prop "has_fork" hasFork)) (fun s => branchRank_succ_le_iff s.a s.n),
  law ``branchRank_graft
    (eqN (nat "grafted" (fun s : Graft => branchRank (bind s.a (fun p => wrap p (s.b p)))))
      (plus (nat "outer" (fun s => branchRank s.a)) (nat "inner" Graft.k)))
    (fun s => branchRank_graft s.code s.nonempty s.occupied s.ranks),
  law ``closed_iff_branches
    (iffP (prop "closed" IsClosed) (prop "includes_forks" (fun a => Included (branches a) a)))
    closed_iff_branches,
  law ``closed_cover_iff
    (iffP (prop "is_cover" (fun s : Interval => ClosedLowerCover s.c s.a))
      (prop "deletes_generator" (fun s => ∃ x ∈ diff s.a (branches s.a), s.c = diff s.a [x])))
    (fun s => closed_cover_iff s.closed),
  law ``closed_of_branches_subset
    (implies (prop "includes_forks" (fun s : Interval => Included (branches s.a) s.c))
      (prop "closed" (fun s => IsClosed s.c)))
    (fun s h => closed_of_branches_subset h s.subset),
  law ``closed_meet_distributive
    (iffP (prop "in_every_cover" (fun s : Mark => ∀ c, ClosedLowerCover c s.a → s.p ∈ c))
      (prop "branch" (fun s => s.p ∈ branches s.a)))
    (fun s => (closed_meet_distributive s.closed).2.1 s.p s.marked),
  law ``PrunedMap.localEdits_commute_iff
    (iffP (prop "commute" (fun s => commuteAt s clear mark ∧ commuteAt s mark clear ∧ commuteAt s basis hull))
      (prop "incomparable" (fun s => (¬ (s.p ≼ s.q) = true) ∧ (¬ (s.q ≼ s.p) = true))))
    edits_test,
  law ``space_eq_root_union_children
    (eqSpace (space "original" id) (space "assembled" (fun a => union (inter a (ofPaths [[]]))
      (bind (head a) fun c => wrap c (unwrap a c)))))
    space_eq_root_union_children]

end StructuralExport

def main : IO Unit := do
  IO.println "// @generated by lean/StructuralLaws.lean. Regenerate with lake env lean --run StructuralLaws.lean."
  IO.println "#![allow(non_snake_case)]\n\npub(super) type Check = (&'static str, bool);\n"
  IO.print (String.intercalate "\n" StructuralExport.laws)
