import PrunedModel.Convex.Morphisms

/-! Branch rank under concatenation with a prefix code. -/
namespace PrunedModel.Convex
open PathMapModel

private theorem branches_decrease_height {a : PathSpace} (h : branches a ≠ ofPaths []) :
    height (branches a) < height a := by
  simpa [branches] using divergence_depth h

/-- A chain has rank zero. Each nonempty round of taking branch points adds one. -/
def branchRank (a : PathSpace) : Nat :=
  if h : branches a = ofPaths [] then 0 else branchRank (branches a) + 1
termination_by height a
decreasing_by exact branches_decrease_height h

private theorem branchIter_shift (a : PathSpace) (n : Nat) :
    branchIter a (n + 1) = branchIter (branches a) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg branches ih

/-- On a nonempty space the rank is the last nonempty branch iterate. -/
theorem branchIter_nonempty_iff_le_rank {a : PathSpace} (ha : a ≠ ofPaths []) (n : Nat) :
    branchIter a n ≠ ofPaths [] ↔ n ≤ branchRank a := by
  induction n generalizing a with
  | zero => simp [branchIter, ha]
  | succ n ih =>
    rw [branchIter_shift, branchRank.eq_1 a]
    by_cases ends : branches a = ofPaths []
    · have emptyIter (k : Nat) : branchIter (ofPaths []) k = ofPaths [] := by
        induction k with
        | zero => rfl
        | succ k hk => simp [branchIter, hk, branches]
      simp [ends, emptyIter]
    · simp [ends, ih ends]

private theorem rank_of_branches_eq {a b : PathSpace} (h : branches a = branches b) :
    branchRank a = branchRank b := by
  rw [branchRank.eq_1 a, branchRank.eq_1 b, h]

private abbrev graft (a : PathSpace) (b : Path → PathSpace) :=
  bind a (fun r => wrap r (b r))

private theorem mem_graft (a : PathSpace) (b : Path → PathSpace) (p : Path) :
    p ∈ graft a b ↔ ∃ r ∈ a, ∃ s ∈ b r, r ++ s = p := by
  simp only [graft, mem_bind, mem_wrap]

/-- Two witnesses either fork in the outer code or inside the same graft. -/
private theorem branches_graft {a : PathSpace} {b : Path → PathSpace}
    (code : Antichain a) (live : ∀ r ∈ a, b r ≠ ofPaths []) :
    branches (graft a b) = union (graft a (fun r => branches (b r))) (branches a) := by
  apply Zippy.ext
  intro p
  simp only [branches, mem_divergence, mem_union, mem_graft]
  constructor
  · rintro ⟨_, ⟨r, hr, s, hs, rfl⟩, _, ⟨t, ht, u, hu, rfl⟩, fork⟩
    by_cases h : r = t
    · subst t
      rw [Path.divergence_wrap, Option.map_eq_some_iff] at fork
      obtain ⟨v, hv, he⟩ := fork
      exact Or.inl ⟨r, hr, v, ⟨s, hs, u, hu, hv⟩, he⟩
    · cases hd : Path.divergence r t with
      | none =>
        rcases (Path.divergence_none_iff _ _).mp hd with hrt | htr
        · exact False.elim (h (code r hr t ht hrt))
        · exact False.elim (h (code t ht r hr htr).symm)
      | some q =>
        have he := (Path.divergence_extend_both s u hd).symm.trans fork
        exact Or.inr ⟨r, hr, t, ht, hd.trans he⟩
  · rintro (⟨r, hr, v, ⟨s, hs, t, ht, h⟩, rfl⟩ | ⟨r, hr, t, ht, h⟩)
    · exact ⟨_, ⟨r, hr, s, hs, rfl⟩, _, ⟨r, hr, t, ht, rfl⟩, by simp [Path.divergence_wrap, h]⟩
    · obtain ⟨s, hs⟩ := (ne_empty_iff _).mp (live r hr)
      obtain ⟨u, hu⟩ := (ne_empty_iff _).mp (live t ht)
      exact ⟨_, ⟨r, hr, s, hs, rfl⟩, _, ⟨t, ht, u, hu, rfl⟩, Path.divergence_extend_both _ _ h⟩

private theorem graft_absorbs_outer {a : PathSpace} {b : Path → PathSpace}
    (live : ∀ r ∈ a, b r ≠ ofPaths []) :
    branchRank (union (graft a b) (branches a)) = branchRank (graft a b) := by
  have covered : ∀ p ∈ branches a, ∃ q ∈ graft a b, (p ≼ q) = true := by
    intro p hp
    obtain ⟨r, hr, hpr⟩ := divergence_output_covered hp
    obtain ⟨s, hs⟩ := (ne_empty_iff _).mp (live r hr)
    exact ⟨_, (mem_graft _ _ _).mpr ⟨r, hr, s, hs, rfl⟩, Path.prefix_trans hpr (Path.prefix_append r s)⟩
  apply rank_of_branches_eq
  apply Zippy.ext
  intro p
  change p ∈ divergence (union _ _) (union _ _) ↔ p ∈ divergence _ _
  rw [divergence_covered_marks covered, divergence_comm, divergence_covered_marks covered]

/-- Grafting nonempty spaces of equal rank onto a prefix code adds their
    common rank to that of the code. -/
theorem branchRank_graft {A : PathSpace} {B : Path → PathSpace} {k : Nat}
    (code : Antichain A) (ha : A ≠ ofPaths [])
    (live : ∀ a ∈ A, B a ≠ ofPaths [])
    (equalRank : ∀ a ∈ A, branchRank (B a) = k) :
    branchRank (bind A (fun a => wrap a (B a))) = branchRank A + k := by
  change branchRank (graft A B) = _
  induction k generalizing B with
  | zero =>
    simp only [Nat.add_zero]
    apply rank_of_branches_eq
    rw [branches_graft code live]
    apply Zippy.ext
    intro p
    rw [mem_union, mem_graft]
    refine ⟨fun h => h.elim ?_ id, Or.inr⟩
    rintro ⟨a, ha', q, hq, rfl⟩
    have hn := (ne_empty_iff _).mpr ⟨q, hq⟩
    have hr := equalRank a ha'
    simp [branchRank.eq_1 (B a), hn] at hr
  | succ k ih =>
    let next := fun a => branches (B a)
    have hn : ∀ a ∈ A, next a ≠ ofPaths [] := by
      intro a ha' he
      have hr := equalRank a ha'
      simp [branchRank.eq_1 (B a), show branches (B a) = _ from he] at hr
    have hr : ∀ a ∈ A, branchRank (next a) = k := by
      intro a ha'
      have h := equalRank a ha'
      rw [branchRank.eq_1 (B a), dif_neg (hn a ha')] at h
      exact Nat.succ.inj h
    have split := branches_graft code live
    have hasFork : branches (graft A B) ≠ ofPaths [] := by
      obtain ⟨a, ha'⟩ := (ne_empty_iff _).mp ha
      obtain ⟨q, hq⟩ := (ne_empty_iff _).mp (hn a ha')
      rw [split]
      exact (ne_empty_iff _).mpr ⟨a ++ q, mem_union_left _ ((mem_graft _ _ _).mpr ⟨a, ha', q, hq, rfl⟩)⟩
    rw [branchRank.eq_1 (graft A B), dif_neg hasFork, split, graft_absorbs_outer hn, ih hn hr,
      Nat.add_assoc]

/-- A uniform graft is concatenation of path sets. -/
theorem branchRank_product {a b : PathSpace} (code : Antichain a)
    (ha : a ≠ ofPaths []) (hb : b ≠ ofPaths []) :
    branchRank (product a b) = branchRank a + branchRank b := by
  have he : product a b = graft a (fun _ => b) :=
    Zippy.ext (fun p => (mem_product a b p).trans (mem_graft a _ p).symm)
  rw [he]
  exact branchRank_graft code ha (fun _ _ => hb) (fun _ _ => rfl)

end PrunedModel.Convex
