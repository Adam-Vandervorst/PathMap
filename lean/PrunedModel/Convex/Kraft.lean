import PrunedModel.Convex.Morphisms

/-! Kraft's inequality and the tip-count identity by induction on occupied subtries. -/
namespace PrunedModel.Convex
open PathMapModel

def kraft (n : Nat) (a : PathSpace) : Nat := (a.keys.map fun p => 256 ^ (n - p.length)).sum
def arity (a : PathSpace) (p : Path) : Nat := count (head (unwrap a p))

/-- Total number of extra children over all forks. -/
def excess (a : PathSpace) : Nat := ((branches a).keys.map fun p => arity a p - 1).sum

/-- Partition a sum into its root and one sum per occupied child. The indexing
    space may contain extra heads, whose subtries then contribute zero. -/
private theorem sum_children (s a : PathSpace) (heads : Included (head s) (head a)) (f : Path → Nat) :
    (s.keys.map f).sum = (if [] ∈ s then f [] else 0) +
      ((head a).keys.map fun c => ((unwrap s c).keys.map (fun r => f (c ++ r))).sum).sum := by
  let root : List Path := if [] ∈ s then [[]] else []
  let sub (c : Path) := (unwrap s c).keys.map (c ++ ·)
  let children := (head a).keys.flatMap sub
  have single {c} (hc : c ∈ (head a).keys) : ∃ b : UInt8, c = [b] := by
    obtain ⟨b, he, _⟩ := (mem_head _ _).mp ((mem_keys _ _).mp hc)
    exact ⟨b, he⟩
  have childKeys : children.Nodup := by
    apply List.pairwise_flatMap.mpr
    constructor
    · intro c _
      apply List.pairwise_map.mpr
      exact (keys_nodup _).imp (fun h e => h (List.append_cancel_left e))
    · apply List.Pairwise.imp_of_mem ?_ (keys_nodup (head a))
      intro c d hc hd hne x hx y hy he
      obtain ⟨b, rfl⟩ := single hc
      obtain ⟨e, rfl⟩ := single hd
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hy
      exact hne (congrArg (fun k => [k]) (List.cons.inj he).1)
  have childMem (p : Path) : p ∈ children ↔ p ≠ [] ∧ p ∈ s := by
    simp only [children, List.mem_flatMap, sub, List.mem_map, mem_keys, mem_unwrap]
    constructor
    · rintro ⟨c, hc, r, hr, rfl⟩
      obtain ⟨b, rfl, _⟩ := (mem_head _ _).mp hc
      exact ⟨by simp, hr⟩
    · rintro ⟨hn, hp⟩
      have hr := hp
      rw [space_eq_root_union_children s] at hr
      rcases (mem_union _ _ _).mp hr with h | h
      · exact False.elim (hn (by simpa using ((mem_inter _ _ _).mp h).2))
      · obtain ⟨c, hc, hw⟩ := (mem_bind _ _ _).mp h
        obtain ⟨r, _, rfl⟩ := (mem_wrap _ _ _).mp hw
        exact ⟨c, heads c hc, r, hp, rfl⟩
  have perm : s.keys.Perm (root ++ children) := by
    apply (List.perm_ext_iff_of_nodup (keys_nodup _) ?_).mpr
    · intro p
      by_cases h : [] ∈ s <;> simp [root, h, childMem] <;> grind
    · by_cases h : [] ∈ s <;> simp [root, h, childKeys, childMem]
  have combine (cs : List Path) :
      (((cs.flatMap sub).map f).sum) =
      (cs.map fun c => ((unwrap s c).keys.map (fun r => f (c ++ r))).sum).sum := by
    induction cs with
    | nil => rfl
    | cons c cs ih => simp [sub, List.flatMap_cons, Function.comp_def, ih]
  rw [(perm.map f).sum_nat, List.map_append, List.sum_append_nat, combine]
  by_cases h : [] ∈ s <;> simp [root, h]

private theorem head_bound (a : PathSpace) : count (head a) ≤ 256 := by
  let bytes := (List.range 256).map (fun i => [UInt8.ofNat i])
  have sub : (head a).keys ⊆ bytes := by
    intro p hp
    obtain ⟨c, rfl, _⟩ := (mem_head _ _).mp ((mem_keys _ _).mp hp)
    exact List.mem_map.mpr ⟨c.toNat, List.mem_range.mpr c.toNat_lt, by simp⟩
  simpa [bytes, count] using (keys_nodup _).length_le_of_subset sub

private theorem sum_bounded {xs : List α} {f : α → Nat} {m : Nat}
    (h : ∀ x ∈ xs, f x ≤ m) : (xs.map f).sum ≤ xs.length * m := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have ht := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

theorem kraft_antichain {a : PathSpace} (h : Antichain a) {n : Nat} (hn : height a ≤ n) :
    kraft n a ≤ 256 ^ n := by
  induction a using trie_induction generalizing n with
  | step a ih =>
    by_cases root : [] ∈ a
    · have he : a = ofPaths [[]] := Zippy.ext fun p => by
        simp only [mem_ofPaths, List.mem_singleton]
        exact ⟨fun hp => (h [] root p hp rfl).symm, fun e => e ▸ root⟩
      subst a
      simp [kraft, show (ofPaths [[]]).keys = [[]] from rfl]
    · unfold kraft
      rw [sum_children a a (fun _ hp => hp), if_neg root, Nat.zero_add]
      cases n with
      | zero =>
        have he : head a = ofPaths [] := (head_empty a).mpr (fun p hp =>
          List.length_eq_zero_iff.mp (Nat.le_zero.mp ((height_le a 0).mp hn p hp)))
        rw [(keys_eq_nil_iff _).mpr he]
        simp
      | succ n =>
        apply Nat.le_trans (m := (head a).keys.length * 256 ^ n)
        · apply sum_bounded
          intro c hc
          have hc' := (mem_keys _ _).mp hc
          obtain ⟨b, rfl, _⟩ := (mem_head _ _).mp hc'
          simp only [List.singleton_append, List.length_cons, Nat.add_sub_add_right]
          apply ih [b] hc'
          · intro p hp q hq hpq
            have he := h _ ((mem_unwrap _ _ _).mp hp) _ ((mem_unwrap _ _ _).mp hq)
              (by simpa [Path.isPrefixOf] using hpq)
            exact (List.cons.inj he).2
          · have := height_unwrap_lt hc'
            omega
        · rw [Nat.pow_succ, Nat.mul_comm (256 ^ n)]
          exact Nat.mul_le_mul_right _ (head_bound a)

/-- Tips of any space obey Kraft's inequality. -/
theorem kraft_hull (a : PathSpace) : kraft (height a) (hull a) ≤ 256 ^ height a :=
  kraft_antichain (hull_is_antichain a)
    ((height_le _ _).mpr fun _ hp => length_le_height (hull_subset a hp))

/-- So do its roots. -/
theorem kraft_basis (a : PathSpace) : kraft (height a) (basis a) ≤ 256 ^ height a := by
  apply kraft_antichain ?_ ((height_le _ _).mpr fun _ hp => length_le_height (basis_subset a hp))
  intro p hp q hq hpq
  by_cases he : p = q
  · exact he
  · have hh := basis_antichain hp hq he
    rw [hpq] at hh
    contradiction

/-- The resolution is immaterial: a finer one multiplies both sides alike. -/
theorem kraft_scale {a : PathSpace} {n : Nat} (hn : height a ≤ n) (k : Nat) :
    kraft (n + k) a = 256 ^ k * kraft n a := by
  have hl : ∀ p ∈ a.keys, p.length ≤ n :=
    fun p hp => (height_le a n).mp hn p (Zippy.mem_keys.mp hp)
  unfold kraft
  generalize a.keys = ps at hl ⊢
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have hp := hl p List.mem_cons_self
    have he : n + k - p.length = k + (n - p.length) := by omega
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, he, Nat.pow_add, Nat.mul_add,
      ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))]

/-- The bound is attained, and it fails without the antichain hypothesis. -/
theorem kraft_tight : kraft 1 (ofPaths [[]]) = 256 ^ 1 := by decide

theorem kraft_needs_antichain : ¬ kraft 1 (ofPaths [[],[0]]) ≤ 256 ^ 1 := by decide

private theorem ones (xs : List α) : (xs.map (fun _ => 1 : α → Nat)).sum = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih, Nat.add_comm]

private theorem sum_succ (xs : List α) (f : α → Nat) :
    (xs.map (fun x => 1 + f x)).sum = xs.length + (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega

/-- A root with two children is a fork. -/
private theorem root_branch {a : PathSpace} (h : 2 ≤ count (head a)) :
    ([] : Path) ∈ branches a := by
  have hmem : ∀ p ∈ (head a).keys, p ∈ head a := fun p hp => (mem_keys _ _).mp hp
  have hnd := keys_nodup (head a)
  unfold count at h
  generalize (head a).keys = l at h hmem hnd
  rcases l with _ | ⟨p, _ | ⟨q, l⟩⟩
  · simp at h
  · simp at h
  · have hpq : p ≠ q := by
      intro he
      subst he
      simp at hnd
    obtain ⟨x, rfl, hx⟩ := (mem_head a p).mp (hmem p (by simp))
    obtain ⟨y, rfl, hy⟩ := (mem_head a q).mp (hmem q (by simp))
    exact (mem_divergence_children a a []).mpr ⟨x, y, fun he => hpq (by rw [he]), hx, hy⟩

/-- Every tip beyond the first accounts for one extra child at a fork. -/
theorem tip_count {a : PathSpace} (h : a ≠ ofPaths []) :
    count (hull a) = 1 + excess a := by
  induction a using trie_induction with
  | step a ih =>
    have covered {s : PathSpace} (hs : ∀ p ∈ s, ∃ q ∈ a, (p ≼ q) = true) :
        Included (head s) (head a) := by
      intro c hc
      obtain ⟨b, rfl, r, hr⟩ := (mem_head _ _).mp hc
      obtain ⟨q, _, hp⟩ := hs (b :: r) hr
      obtain ⟨t, rfl⟩ := (Path.prefix_iff_extension _ _).mp hp
      exact (mem_head _ _).mpr ⟨b, rfl, r ++ t, by assumption⟩
    have tips := sum_children (hull a) a
      (covered (fun p hp => ⟨p, hull_subset _ hp, Path.prefix_self p⟩)) (fun _ => 1)
    simp only [ones] at tips
    change count (hull a) = (if [] ∈ hull a then 1 else 0) +
      ((head a).keys.map fun c => count (unwrap (hull a) c)).sum at tips
    have tilt (c : Path) (hc : c ∈ (head a).keys) :
        count (unwrap (hull a) c) = 1 + excess (unwrap a c) := by
      have hc' := (mem_keys _ _).mp hc
      obtain ⟨b, rfl, _⟩ := (mem_head _ _).mp hc'
      have he : unwrap (hull a) [b] = hull (unwrap a [b]) :=
        Zippy.ext fun p => (mem_unwrap _ _ _).trans (hull_cons a b p)
      exact he ▸ ih [b] hc' ((head_unwrap_nonempty _ _).mp hc')
    rw [List.map_congr_left tilt, sum_succ] at tips
    have forks := sum_children (branches a) a
      (covered (fun _ hp => divergence_output_covered hp)) (fun p => arity a p - 1)
    simp only [unwrap_branches, arity, Zippy.unwrap_eps, ← Zippy.unwrap_unwrap] at forks
    change excess a = (if [] ∈ branches a then count (head a) - 1 else 0) +
      ((head a).keys.map fun c => excess (unwrap a c)).sum at forks
    change count (hull a) = (if [] ∈ hull a then 1 else 0) + (count (head a) + _) at tips
    rw [forks, tips]
    by_cases root : [] ∈ hull a
    · have hz : count (head a) = 0 := (count_eq_zero _).mpr ((hull_nil a).mp root).2
      rw [if_pos root, hz]; split <;> omega
    · have hp : count (head a) ≠ 0 := by
        intro hz
        have he := (count_eq_zero _).mp hz
        obtain ⟨p, hp⟩ := (ne_empty_iff _).mp h
        have eqp := (head_empty a).mp he p hp
        exact root ((hull_nil a).mpr ⟨eqp ▸ hp, he⟩)
      rw [if_neg root]
      by_cases hb : [] ∈ branches a
      · rw [if_pos hb]; omega
      · have := Nat.lt_of_not_le (fun h2 => hb (root_branch h2))
        rw [if_neg hb]; omega

/-- Every fork has at least two children. -/
theorem arity_branch {a : PathSpace} {p : Path} (h : p ∈ branches a) : 2 ≤ arity a p := by
  obtain ⟨x, y, hxy, ⟨s, hs⟩, ⟨t, ht⟩⟩ := (mem_divergence_children a a p).mp h
  have hx : [x] ∈ head (unwrap a p) :=
    (mem_head _ _).mpr ⟨x, rfl, s, (mem_unwrap _ _ _).mpr hs⟩
  have hy : [y] ∈ head (unwrap a p) :=
    (mem_head _ _).mpr ⟨y, rfl, t, (mem_unwrap _ _ _).mpr ht⟩
  have hnd : ([[x], [y]] : List Path).Nodup := by simp [hxy]
  exact hnd.length_le_of_subset (l₂ := (head (unwrap a p)).keys) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact (mem_keys _ _).mpr hx
    · exact (mem_keys _ _).mpr hy)

/-- Forks are outnumbered by tips: `branch_count` with `hull a` in place of `a`. -/
theorem branch_count_hull (a : PathSpace) : count (branches a) ≤ count (hull a) - 1 := by
  by_cases ha : a = ofPaths []
  · rw [ha, show branches (ofPaths []) = ofPaths [] from divergence_empty_left _, (count_eq_zero _).mpr rfl]
    exact Nat.zero_le _
  · have hl : ∀ p ∈ (branches a).keys, 1 ≤ arity a p - 1 := fun p hp => by
      have h2 := arity_branch ((mem_keys _ _).mp hp)
      omega
    have hsum : count (branches a) ≤ excess a := by
      unfold count excess
      generalize (branches a).keys = l at hl ⊢
      induction l with
      | nil => exact Nat.le_refl _
      | cons p l ih =>
        have h1 := hl p List.mem_cons_self
        have h2 := ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))
        rw [List.length_cons, List.map_cons, List.sum_cons]
        omega
    rw [tip_count ha]
    omega

end PrunedModel.Convex
