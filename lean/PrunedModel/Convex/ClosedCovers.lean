import PrunedModel.Convex.ClosedGeometry

namespace PrunedModel.Convex
open PathMapModel

/-- A cover in the inclusion order on LCP-closed spaces. -/
def ClosedLowerCover (c a : PathSpace) : Prop :=
  IsClosed c ∧ IsClosed a ∧ Included c a ∧ c ≠ a ∧
    ∀ t, IsClosed t → Included c t → Included t a → t = c ∨ t = a

theorem closed_of_branches_subset {a s : PathSpace}
    (h : Included (branches a) s) (hs : Included s a) : IsClosed s :=
  (closed_iff_branches s).mpr fun p => h p ∘ divergence_mono hs hs p

private theorem delete_ne_self {a : PathSpace} {x : Path} (hx : x ∈ a) : diff a [x] ≠ a := by
  intro he
  have removed : x ∈ diff a [x] := by rwa [he]
  simp at removed

private theorem included_delete {a s : PathSpace} {x : Path} :
    Included s (diff a [x]) ↔ Included s a ∧ x ∉ s := by
  simp [Included]
  grind

theorem closed_cover_iff {a c : PathSpace} (ha : IsClosed a) :
    ClosedLowerCover c a ↔ ∃ x ∈ diff a (branches a), c = diff a [x] := by
  have deleteSub (x : Path) : Included (diff a [x]) a :=
    fun _ hp => ((mem_diff _ _ _).mp hp).1
  have deleteClosed {x : Path} (hx : x ∈ diff a (branches a)) : IsClosed (diff a [x]) :=
    closed_of_branches_subset
      (included_delete.mpr ⟨(closed_iff_branches a).mp ha, ((mem_diff _ _ _).mp hx).2⟩)
      (deleteSub x)
  constructor
  · rintro ⟨hc, _, hca, hne, cover⟩
    have missing : ¬ Included (diff a (branches a)) c := by
      intro contains
      have he := (completion_generators a c).mpr
        ⟨contains, fun p hp => completion_extensive a p (hca p hp)⟩
      exact hne (Zippy.ext fun p => ((closed_iff_completion c).mp hc p).symm.trans
        ((he p).trans ((closed_iff_completion a).mp ha p)))
    simp only [Included, Classical.not_forall] at missing
    obtain ⟨x, hx, hn⟩ := missing
    have between := cover _ (deleteClosed hx) (included_delete.mpr ⟨hca, hn⟩) (deleteSub x)
    exact ⟨x, hx, (between.resolve_right (delete_ne_self ((mem_diff _ _ _).mp hx).1)).symm⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨deleteClosed hx, ha, deleteSub x, delete_ne_self ((mem_diff _ _ _).mp hx).1, ?_⟩
    intro t _ hct hta
    by_cases ht : x ∈ t
    · right
      apply Zippy.ext
      simp_all [Included]
      grind
    · exact Or.inl (Zippy.ext fun p => ⟨(included_delete.mpr ⟨hta, ht⟩) p, hct p⟩)

/-- The lower covers delete individual nonbranch marks. Their common marks
    are the branch points, and every space in the resulting interval is closed. -/
theorem closed_meet_distributive {a : PathSpace} (ha : IsClosed a) :
    (∀ c, ClosedLowerCover c a ↔
      ∃ x ∈ diff a (branches a), c = diff a [x]) ∧
    (∀ p ∈ a, (∀ c, ClosedLowerCover c a → p ∈ c) ↔ p ∈ branches a) ∧
    (∀ s, Included (branches a) s → Included s a → IsClosed s) := by
  refine ⟨fun _ => closed_cover_iff ha, ?_, fun _ => closed_of_branches_subset⟩
  intro p hp
  constructor
  · intro hall
    apply Classical.byContradiction
    intro hn
    have hx := hall _ ((closed_cover_iff ha).mpr ⟨p, (mem_diff _ _ _).mpr ⟨hp, hn⟩, rfl⟩)
    simp at hx
  · intro hb c hc
    obtain ⟨x, hx, rfl⟩ := (closed_cover_iff ha).mp hc
    have hn := ((mem_diff _ _ _).mp hx).2
    exact (mem_diff _ _ _).mpr ⟨hp, by simpa using (fun e => hn (e ▸ hb) : p ≠ x)⟩

end PrunedModel.Convex
