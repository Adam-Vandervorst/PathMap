import PrunedModel.Convex.PathSetCardinality

/-! Two conservation laws for prefix codes, both proved by splitting a space on
its first byte.

* Kraft's inequality. A path of length `k` owns the `256 ^ (n - k)` words of
  length `n` that extend it, and the members of an antichain own disjoint sets
  of words. Weights are scaled by `256 ^ n`, so every statement stays in `Nat`.
* The tip count. A fork with `k` children turns one path into `k`, so a
  nonempty space has one tip, plus `k - 1` more for every fork. -/
namespace PrunedModel.Convex
open PathMapModel

/-- Kraft weight at resolution `n`: `256 ^ n` times the sum of `256 ^ (-length)`. -/
def kraft (n : Nat) (a : PathSpace) : Nat := (a.keys.map fun p => 256 ^ (n - p.length)).sum

/-- Number of distinct next bytes below `p`. -/
def arity (a : PathSpace) (p : Path) : Nat := count (head (unwrap a p))

/-! ### Splitting a sum on the first byte -/

/-- `G 0 + ⋯ + G (m - 1)`. -/
private def rsum (G : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => rsum G m + G m

private theorem rsum_succ (G : Nat → Nat) (m : Nat) : rsum G (m + 1) = rsum G m + G m := rfl

private theorem rsum_congr {G H : Nat → Nat} {m : Nat} (h : ∀ i, i < m → G i = H i) :
    rsum G m = rsum H m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [rsum_succ, rsum_succ, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]

private theorem rsum_add (G H : Nat → Nat) (m : Nat) :
    rsum (fun i => G i + H i) m = rsum G m + rsum H m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [rsum_succ, rsum_succ, rsum_succ, ih]; omega

private theorem rsum_le (G : Nat → Nat) (b : Nat) (h : ∀ i, G i ≤ b) (m : Nat) :
    rsum G m ≤ m * b := by
  induction m with
  | zero => simp [rsum]
  | succ m ih =>
    have hm := h m
    rw [rsum_succ, Nat.succ_mul]
    omega

/-- Tails of the paths whose first byte is `i`. -/
private def bucket (i : Nat) (ps : List Path) : List Path :=
  ps.filterMap fun p => match p with
    | d :: q => if d.toNat = i then some q else none
    | [] => none

private theorem bucket_nil_cons (i : Nat) (ps : List Path) : bucket i ([] :: ps) = bucket i ps := rfl

private theorem bucket_cons (i : Nat) (d : UInt8) (q : Path) (ps : List Path) :
    bucket i ((d :: q) :: ps) = if d.toNat = i then q :: bucket i ps else bucket i ps := by
  by_cases h : d.toNat = i <;> simp [bucket, h]

private theorem mem_bucket {i : Nat} {ps : List Path} {q : Path} :
    q ∈ bucket i ps ↔ ∃ d : UInt8, d.toNat = i ∧ d :: q ∈ ps := by
  induction ps with
  | nil => simp [bucket]
  | cons p ps ih =>
    cases p with
    | nil => rw [bucket_nil_cons, ih]; simp
    | cons e r =>
      rw [bucket_cons]
      by_cases he : e.toNat = i
      · rw [if_pos he, List.mem_cons, ih]
        constructor
        · rintro (rfl | ⟨d, hd, hm⟩)
          · exact ⟨e, he, List.mem_cons_self⟩
          · exact ⟨d, hd, List.mem_cons_of_mem _ hm⟩
        · rintro ⟨d, hd, hm⟩
          rcases List.mem_cons.mp hm with hh | hm
          · exact Or.inl (List.cons.inj hh).2
          · exact Or.inr ⟨d, hd, hm⟩
      · rw [if_neg he, ih]
        constructor
        · rintro ⟨d, hd, hm⟩
          exact ⟨d, hd, List.mem_cons_of_mem _ hm⟩
        · rintro ⟨d, hd, hm⟩
          rcases List.mem_cons.mp hm with hh | hm
          · exact absurd ((List.cons.inj hh).1 ▸ hd) he
          · exact ⟨d, hd, hm⟩

/-- A relation that survives dropping a shared first byte survives bucketing. -/
private theorem bucket_pairwise {R : Path → Path → Prop}
    (hR : ∀ (d : UInt8) (q r : Path), R (d :: q) (d :: r) → R q r)
    {ps : List Path} (h : ps.Pairwise R) (i : Nat) : (bucket i ps).Pairwise R := by
  induction ps with
  | nil => exact List.Pairwise.nil
  | cons p ps ih =>
    obtain ⟨hp, hps⟩ := List.pairwise_cons.mp h
    cases p with
    | nil => rw [bucket_nil_cons]; exact ih hps
    | cons e r =>
      rw [bucket_cons]
      by_cases he : e.toNat = i
      · rw [if_pos he]
        refine List.pairwise_cons.mpr ⟨?_, ih hps⟩
        intro q hq
        obtain ⟨d, hd, hm⟩ := mem_bucket.mp hq
        have hde : d = e := UInt8.toNat_inj.mp (hd.trans he.symm)
        subst hde
        exact hR _ _ _ (hp _ hm)
      · rw [if_neg he]; exact ih hps

private theorem bucket_nodup {ps : List Path} (h : ps.Nodup) (i : Nat) : (bucket i ps).Nodup :=
  bucket_pairwise (R := fun p q => p ≠ q) (fun _ _ _ hne he => hne (by rw [he])) h i

/-- Sum of `F i` over the tails in bucket `i`, for the first `m` buckets. -/
private def bsum (F : Nat → Path → Nat) (ps : List Path) (m : Nat) : Nat :=
  rsum (fun i => ((bucket i ps).map (F i)).sum) m

private theorem bsum_succ (F : Nat → Path → Nat) (ps : List Path) (m : Nat) :
    bsum F ps (m + 1) = bsum F ps m + ((bucket m ps).map (F m)).sum := rfl

private theorem bsum_nil (F : Nat → Path → Nat) (m : Nat) : bsum F [] m = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [bsum_succ, ih]; rfl

private theorem bsum_nil_cons (F : Nat → Path → Nat) (ps : List Path) (m : Nat) :
    bsum F ([] :: ps) m = bsum F ps m := rfl

private theorem bsum_cons (F : Nat → Path → Nat) (d : UInt8) (q : Path) (ps : List Path)
    (m : Nat) :
    bsum F ((d :: q) :: ps) m = (if d.toNat < m then F d.toNat q else 0) + bsum F ps m := by
  induction m with
  | zero => simp [bsum, rsum]
  | succ m ih =>
    rw [bsum_succ, bsum_succ, ih, bucket_cons]
    rcases Nat.lt_trichotomy d.toNat m with h | h | h
    · rw [if_pos h, if_neg (Nat.ne_of_lt h), if_pos (by omega : d.toNat < m + 1)]; omega
    · subst h
      rw [if_neg (Nat.lt_irrefl _), if_pos rfl, if_pos (by omega : d.toNat < d.toNat + 1),
        List.map_cons, List.sum_cons]
      omega
    · rw [if_neg (by omega : ¬ d.toNat < m), if_neg (by omega : ¬ d.toNat = m),
        if_neg (by omega : ¬ d.toNat < m + 1)]
      omega

/-- A sum over a duplicate-free list splits into its root and the 256 buckets. -/
private theorem sum_split (f : Path → Nat) : ∀ ps : List Path, ps.Nodup →
    (ps.map f).sum =
      (if [] ∈ ps then f [] else 0) + bsum (fun i q => f (UInt8.ofNat i :: q)) ps 256 := by
  intro ps
  induction ps with
  | nil => intro _; simp [bsum_nil]
  | cons p ps ih =>
    intro h
    obtain ⟨hp, hps⟩ := List.nodup_cons.mp h
    rw [List.map_cons, List.sum_cons, ih hps]
    cases p with
    | nil => rw [if_neg hp, if_pos List.mem_cons_self, bsum_nil_cons]; omega
    | cons d q =>
      have hd : d.toNat < 256 := d.toNat_lt
      rw [bsum_cons, if_pos hd, UInt8.ofNat_toNat]
      by_cases hm : [] ∈ ps
      · rw [if_pos hm, if_pos (List.mem_cons_of_mem _ hm)]; omega
      · rw [if_neg hm, if_neg (fun hh => hm (by simpa using hh))]; omega

private theorem sum_perm {l₁ l₂ : List Path} (h : l₁.Perm l₂) (f : Path → Nat) :
    (l₁.map f).sum = (l₂.map f).sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih]
  | swap x y l => simp only [List.map_cons, List.sum_cons]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem bucket_keys (s : PathSpace) {i : Nat} (hi : i < 256) (q : Path) :
    q ∈ bucket i s.keys ↔ q ∈ (unwrap s [UInt8.ofNat i]).keys := by
  rw [mem_bucket, mem_keys, mem_unwrap]
  constructor
  · rintro ⟨d, hd, hm⟩
    have hde : d = UInt8.ofNat i := by rw [← hd, UInt8.ofNat_toNat]
    subst hde
    exact (mem_keys _ _).mp hm
  · intro hm
    exact ⟨UInt8.ofNat i, UInt8.toNat_ofNat_of_lt' hi, (mem_keys _ _).mpr hm⟩

/-- A sum over a space splits into its root and the 256 subspaces below it. -/
private theorem keys_sum_split (s : PathSpace) (f : Path → Nat) :
    (s.keys.map f).sum = (if [] ∈ s then f [] else 0) +
      rsum (fun i =>
        ((unwrap s [UInt8.ofNat i]).keys.map fun q => f (UInt8.ofNat i :: q)).sum) 256 := by
  have hroot : (if [] ∈ s.keys then f [] else 0) = (if [] ∈ s then f [] else 0) := by
    by_cases h : [] ∈ s
    · rw [if_pos h, if_pos ((mem_keys _ _).mpr h)]
    · rw [if_neg h, if_neg (fun hh => h ((mem_keys _ _).mp hh))]
  rw [sum_split f s.keys (keys_nodup s), hroot]
  unfold bsum
  refine Nat.add_left_cancel_iff.mpr (rsum_congr fun i hi => ?_)
  exact sum_perm ((List.perm_ext_iff_of_nodup (bucket_nodup (keys_nodup s) i)
    (keys_nodup _)).mpr (bucket_keys s hi)) _

/-! ### Kraft's inequality -/

/-- Neither path is a prefix of the other. -/
private def Apart (p q : Path) : Prop := (p ≼ q) = false ∧ (q ≼ p) = false

private theorem apart_tail {d : UInt8} {q r : Path} (h : Apart (d :: q) (d :: r)) : Apart q r := by
  simpa [Apart, Path.isPrefixOf] using h

private theorem apart_nodup {ps : List Path} (h : ps.Pairwise Apart) : ps.Nodup :=
  h.imp (fun hpq he => by subst he; simp [Apart] at hpq)

/-- The empty path is comparable to everything, so it can only stand alone. -/
private theorem apart_nil_mem {ps : List Path} (h : ps.Pairwise Apart) (hn : [] ∈ ps) :
    ps = [[]] := by
  cases ps with
  | nil => simp at hn
  | cons p ps =>
    obtain ⟨hp, _⟩ := List.pairwise_cons.mp h
    cases p with
    | nil =>
      have he : ps = [] := List.eq_nil_iff_forall_not_mem.mpr (fun q hq => by
        have hh := (hp q hq).1
        simp [Path.isPrefixOf] at hh)
      rw [he]
    | cons d r =>
      have hm : [] ∈ ps := by simpa using hn
      have hh := (hp [] hm).2
      simp [Path.isPrefixOf] at hh

/-- Kraft's inequality on a list of pairwise incomparable paths. -/
private theorem weight_le (n : Nat) : ∀ ps : List Path, ps.Pairwise Apart →
    (∀ p ∈ ps, p.length ≤ n) → (ps.map fun p => 256 ^ (n - p.length)).sum ≤ 256 ^ n := by
  induction n with
  | zero =>
    intro ps hp hl
    by_cases hn : [] ∈ ps
    · rw [apart_nil_mem hp hn]; simp
    · have he : ps = [] := List.eq_nil_iff_forall_not_mem.mpr (fun p hpm => by
        have hz : p = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp (hl p hpm))
        exact hn (hz ▸ hpm))
      rw [he]; simp
  | succ n ih =>
    intro ps hp hl
    by_cases hn : [] ∈ ps
    · rw [apart_nil_mem hp hn]; simp
    · rw [sum_split _ ps (apart_nodup hp), if_neg hn, Nat.zero_add, Nat.pow_succ, Nat.mul_comm]
      unfold bsum
      apply rsum_le
      intro i
      simp only [List.length_cons, Nat.add_sub_add_right]
      apply ih _ (bucket_pairwise (fun _ _ _ => apart_tail) hp i)
      intro q hq
      obtain ⟨d, _, hm⟩ := mem_bucket.mp hq
      have hlen := hl _ hm
      simp only [List.length_cons] at hlen
      omega

/-- **Kraft's inequality.** A prefix code cannot claim more than the whole
space of words: `∑ 256 ^ (-length p) ≤ 1` over any antichain. -/
theorem kraft_antichain {a : PathSpace} (h : Antichain a) {n : Nat} (hn : height a ≤ n) :
    (a.keys.map fun p => 256 ^ (n - p.length)).sum ≤ 256 ^ n := by
  apply weight_le n a.keys
  · apply List.Pairwise.imp_of_mem ?_ (keys_nodup a)
    intro p q hp hq hne
    have hp := Zippy.mem_keys.mp hp
    have hq := Zippy.mem_keys.mp hq
    constructor
    · cases he : p ≼ q with
      | false => rfl
      | true => exact absurd (h p hp q hq he) hne
    · cases he : q ≼ p with
      | false => rfl
      | true => exact absurd (h q hq p hp he).symm hne
  · intro p hp
    exact (height_le a n).mp hn p (Zippy.mem_keys.mp hp)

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

/-! ### The tip count -/

private theorem count_eq_sum (s : PathSpace) : count s = (s.keys.map fun _ => 1).sum := by
  unfold count
  generalize s.keys = l
  induction l with
  | nil => rfl
  | cons p l ih => rw [List.length_cons, List.map_cons, List.sum_cons, ih]; omega

private theorem unwrap_nil (a : PathSpace) : unwrap a [] = a :=
  Zippy.ext fun p => by simp [mem_unwrap]

private theorem unwrap_cons (a : PathSpace) (c : UInt8) (q : Path) :
    unwrap a (c :: q) = unwrap (unwrap a [c]) q :=
  Zippy.ext fun p => by simp [mem_unwrap]

private theorem unwrap_hull (a : PathSpace) (c : UInt8) :
    unwrap (hull a) [c] = hull (unwrap a [c]) :=
  Zippy.ext fun p => (mem_unwrap _ _ _).trans (hull_cons a c p)

private theorem unwrap_branches (a : PathSpace) (c : UInt8) :
    unwrap (branches a) [c] = branches (unwrap a [c]) :=
  Zippy.ext fun p => (mem_unwrap _ _ _).trans (divergence_unwrap a a [c] p).symm

private theorem count_empty : count (ofPaths []) = 0 := (count_eq_zero _).mpr rfl
private theorem hull_empty : hull (ofPaths []) = ofPaths [] := (hull_nonempty _).mpr rfl
private theorem branches_empty : branches (ofPaths []) = ofPaths [] := divergence_empty_left _

private theorem arity_nil (a : PathSpace) : arity a [] = count (head a) := by
  rw [arity, unwrap_nil]

private theorem arity_cons (a : PathSpace) (c : UInt8) (q : Path) :
    arity a (c :: q) = arity (unwrap a [c]) q := by
  rw [arity, arity, unwrap_cons a c q]

/-- Total number of extra children, over all forks. -/
private def excess (a : PathSpace) : Nat := ((branches a).keys.map fun p => arity a p - 1).sum

private theorem excess_empty : excess (ofPaths []) = 0 := by
  rw [excess, branches_empty, (keys_eq_nil_iff _).mpr rfl]; rfl

private theorem tips_split (a : PathSpace) :
    count (hull a) = (if [] ∈ hull a then 1 else 0) +
      rsum (fun i => count (hull (unwrap a [UInt8.ofNat i]))) 256 := by
  rw [count_eq_sum (hull a), keys_sum_split]
  refine Nat.add_left_cancel_iff.mpr (rsum_congr fun i _ => ?_)
  rw [← unwrap_hull]
  exact (count_eq_sum _).symm

private theorem excess_split (a : PathSpace) :
    excess a = (if [] ∈ branches a then arity a [] - 1 else 0) +
      rsum (fun i => excess (unwrap a [UInt8.ofNat i])) 256 := by
  rw [excess, keys_sum_split]
  refine Nat.add_left_cancel_iff.mpr (rsum_congr fun i _ => ?_)
  rw [unwrap_branches]
  simp only [arity_cons]
  rfl

/-- The root's arity counts the nonempty subspaces below it. -/
private theorem head_count (a : PathSpace) :
    count (head a) =
      rsum (fun i => if unwrap a [UInt8.ofNat i] = ofPaths [] then 0 else 1) 256 := by
  have hroot : ([] : Path) ∉ head a := by
    intro h
    obtain ⟨c, hc, _⟩ := (mem_head a []).mp h
    cases hc
  rw [count_eq_sum (head a), keys_sum_split, if_neg hroot, Nat.zero_add]
  apply rsum_congr
  intro i _
  rw [← count_eq_sum]
  by_cases he : unwrap a [UInt8.ofNat i] = ofPaths []
  · rw [if_pos he]
    apply (count_eq_zero _).mpr
    apply (eq_empty_iff _).mpr
    intro p hp
    obtain ⟨c, hc, t, ht⟩ := (mem_head a _).mp ((mem_unwrap _ _ _).mp hp)
    simp at hc
    obtain ⟨rfl, _⟩ := hc
    exact (eq_empty_iff _).mp he t ((mem_unwrap _ _ _).mpr ht)
  · rw [if_neg he]
    have hs : unwrap (head a) [UInt8.ofNat i] = ofPaths [[]] := by
      apply Zippy.ext
      intro p
      rw [mem_unwrap, mem_head, mem_ofPaths]
      constructor
      · rintro ⟨c, hc, _⟩
        simp at hc
        simp [hc.2]
      · intro hp
        obtain ⟨t, ht⟩ := (ne_empty_iff _).mp he
        have hp0 : p = [] := by simpa using hp
        subst hp0
        exact ⟨UInt8.ofNat i, rfl, t, (mem_unwrap a [UInt8.ofNat i] t).mp ht⟩
    rw [hs]
    exact count_singleton []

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

/-- One level of the count: the claim for the subspaces gives it for the space. -/
private theorem tip_step {a : PathSpace} (ha : a ≠ ofPaths [])
    (ih : ∀ i, i < 256 → unwrap a [UInt8.ofNat i] ≠ ofPaths [] →
      count (hull (unwrap a [UInt8.ofNat i])) = 1 + excess (unwrap a [UInt8.ofNat i])) :
    count (hull a) = 1 + excess a := by
  have hsub : rsum (fun i => count (hull (unwrap a [UInt8.ofNat i]))) 256 =
      count (head a) + rsum (fun i => excess (unwrap a [UInt8.ofNat i])) 256 := by
    rw [head_count, ← rsum_add]
    apply rsum_congr
    intro i hi
    by_cases he : unwrap a [UInt8.ofNat i] = ofPaths []
    · rw [if_pos he, he, hull_empty, count_empty, excess_empty]
    · rw [if_neg he]
      exact ih i hi he
  rw [tips_split, hsub, excess_split, arity_nil]
  by_cases ht : [] ∈ hull a
  · have hz : count (head a) = 0 := (count_eq_zero _).mpr ((hull_nil a).mp ht).2
    rw [if_pos ht, hz]
    split <;> omega
  · have hpos : count (head a) ≠ 0 := by
      intro hz
      have hh := (count_eq_zero _).mp hz
      obtain ⟨p, hp⟩ := (ne_empty_iff a).mp ha
      have hp0 := (head_empty a).mp hh p hp
      subst hp0
      exact ht ((hull_nil a).mpr ⟨hp, hh⟩)
    rw [if_neg ht]
    by_cases hb : [] ∈ branches a
    · rw [if_pos hb]; omega
    · have hlt : count (head a) < 2 := Nat.lt_of_not_le (fun h2 => hb (root_branch h2))
      rw [if_neg hb]; omega

private theorem tip_count_aux (n : Nat) : ∀ a : PathSpace, height a ≤ n → a ≠ ofPaths [] →
    count (hull a) = 1 + excess a := by
  induction n with
  | zero =>
    intro a hn ha
    apply tip_step ha
    intro i _ he
    obtain ⟨p, hp⟩ := (ne_empty_iff _).mp he
    have hl := (height_le a 0).mp hn _ ((mem_unwrap _ _ _).mp hp)
    simp at hl
  | succ n ih =>
    intro a hn ha
    apply tip_step ha
    intro i _ he
    apply ih _ ?_ he
    apply (height_le _ _).mpr
    intro p hp
    have hl := (height_le a (n + 1)).mp hn _ ((mem_unwrap _ _ _).mp hp)
    simp only [List.length_append, List.length_cons, List.length_nil] at hl
    omega

/-- **Tip count.** A nonempty space has one tip, plus `k - 1` more for every
fork with `k` children. -/
theorem tip_count {a : PathSpace} (h : a ≠ ofPaths []) :
    count (hull a) = 1 + ((branches a).keys.map fun p => arity a p - 1).sum :=
  tip_count_aux (height a) a (Nat.le_refl _) h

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
  · rw [ha, branches_empty, count_empty]
    exact Nat.zero_le _
  · have hl : ∀ p ∈ (branches a).keys, 1 ≤ arity a p - 1 := fun p hp => by
      have h2 := arity_branch ((mem_keys _ _).mp hp)
      omega
    have hsum : count (branches a) ≤ ((branches a).keys.map fun p => arity a p - 1).sum := by
      unfold count
      generalize (branches a).keys = l at hl ⊢
      induction l with
      | nil => exact Nat.le_refl _
      | cons p l ih =>
        have h1 := hl p List.mem_cons_self
        have h2 := ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))
        rw [List.length_cons, List.map_cons, List.sum_cons]
        omega
    have ht := tip_count ha
    omega

end PrunedModel.Convex
