import PrunedModel.Refine

/-! Reordering edits of prefix-incomparable subtrees. -/
open PathMapModel

namespace PrunedModel.PrunedMap

/-- An edit computes its replacement from the current contents of one subtree. -/
def localEdit {V} (p : Path) (f : PrunedMap V → PrunedMap V) (t : PrunedMap V) :=
  t.replaceAt p (f (t.subtrie p))

private theorem no_common_extension {p q : Path}
    (hp : ¬ (p ≼ q) = true) (hq : ¬ (q ≼ p) = true) (x y : Path) :
    p ++ x ≠ q ++ y := by
  intro h
  have left : p <+: q ++ y := ⟨x, h⟩
  rcases List.prefix_or_prefix_of_prefix left (show q <+: q ++ y from ⟨y, rfl⟩) with h | h
  · exact hp ((Path.isPrefixOf_iff _ _).mpr (List.prefix_iff_exists_eq_append.mp h))
  · exact hq ((Path.isPrefixOf_iff _ _).mpr (List.prefix_iff_exists_eq_append.mp h))

private theorem disjoint_read {V} (t m : PrunedMap V) {p q : Path}
    (hp : ¬ (p ≼ q) = true) (hq : ¬ (q ≼ p) = true) :
    (t.replaceAt p m).subtrie q = t.subtrie q := by
  apply ext
  intro x
  change ((t.replaceAt p m).subtrie q).valAt x = (t.subtrie q).valAt x
  rw [valAt_subtrie, valAt_subtrie]
  exact valAt_replaceAt_of_not (no_common_extension hq hp x)

private theorem edits_commute {V} {p q : Path}
    (hp : ¬ (p ≼ q) = true) (hq : ¬ (q ≼ p) = true)
    (f g : PrunedMap V → PrunedMap V) (t : PrunedMap V) :
    localEdit p f (localEdit q g t) = localEdit q g (localEdit p f t) := by
  unfold localEdit
  rw [disjoint_read _ _ hq hp, disjoint_read _ _ hp hq]
  apply ext
  intro k
  change (replaceAt _ p _).valAt k = (replaceAt _ q _).valAt k
  simp only [valAt_replaceAt]
  cases hpk : Path.stripPrefix p k <;> cases hqk : Path.stripPrefix q k <;> try rfl
  rename_i x y
  exact False.elim (no_common_extension hp hq x y
    (((Path.stripPrefix_eq_some p k x).mp hpk).symm.trans ((Path.stripPrefix_eq_some q k y).mp hqk)))

/-- Clearing an outer focus after marking an inner focus erases the mark.
    The other order preserves it, including when the two focuses coincide. -/
theorem clear_mark_conflict {V} (v : V) (p r : Path) (t : PrunedMap V) :
    localEdit p (fun _ => empty) (localEdit (p ++ r) (fun _ => mk' [([], v)]) t) ≠
      localEdit (p ++ r) (fun _ => mk' [([], v)]) (localEdit p (fun _ => empty) t) := by
  intro e
  have point := congrArg (fun m : PrunedMap V => m.valAt (p ++ r)) e
  unfold localEdit at point
  rw [valAt_replaceAt_append] at point
  have inner (x : PrunedMap V) :
      (x.replaceAt (p ++ r) (mk' [([], v)])).valAt (p ++ r) = some v := by
    simpa [valAt_mk'] using valAt_replaceAt_append x (p ++ r) (mk' [([], v)]) []
  rw [inner] at point
  cases point

/-- Exact uniform reordering criterion, for equality of the resulting valued maps. -/
theorem localEdits_commute_iff {V : Type} [Nonempty V] (p q : Path) :
    (∀ (f g : PrunedMap V → PrunedMap V) t,
      localEdit p f (localEdit q g t) = localEdit q g (localEdit p f t)) ↔
    (¬ (p ≼ q) = true) ∧ (¬ (q ≼ p) = true) := by
  constructor
  · intro h
    constructor
    · intro hp
      obtain ⟨r, rfl⟩ := (Path.isPrefixOf_iff p q).mp hp
      exact clear_mark_conflict (Classical.ofNonempty : V) p r empty (h _ _ _)
    · intro hq
      obtain ⟨r, rfl⟩ := (Path.isPrefixOf_iff q p).mp hq
      exact clear_mark_conflict (Classical.ofNonempty : V) q r empty (h _ _ _).symm
  · rintro ⟨hp, hq⟩
    exact edits_commute hp hq

end PrunedModel.PrunedMap
