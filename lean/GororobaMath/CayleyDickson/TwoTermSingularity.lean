/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.AlignedPairEndpoints
public import GororobaMath.CayleyDickson.AnticommutatorNullity
public import GororobaMath.CayleyDickson.BasisIsometry
public import GororobaMath.CayleyDickson.NormMultiplicativeSubspace

/-!
# Two-term zero divisors and the maximum families of units without them

Convention: `e ℝ k i` is the standard unit of `Tower ℝ k` with index `i : BitVec k`, `L_i` is left
multiplication by it, and `alignedPairCount k i j` is the dimension of the kernel of left
multiplication by `e i + e j` (`Tower.finrank_ker_mulLeft_e_add_e`).

For distinct nonzero `i` and `j` and real `a`, `b` not both zero, `a e_i + b e_j` annihilates a
nonzero element exactly when `a ^ 2 = b ^ 2` and `L_i`, `L_j` do not anticommute. The first
condition is an equation of norms: `a e_i x = -b e_j x` and `e_i`, `e_j` preserve the trace form.
The second is `(L_i ± L_j) ^ 2 = -2 ± (L_i L_j + L_j L_i)`.

A set of indices is free when no two of its members have an aligned pair. The unit `1` and the unit
adjoined last are free with every index. Two indices in different halves with nonzero low parts are
free only when the low parts agree. A free set with more than four members therefore lies in one
half up to the unit of the other half, so the largest size grows by one at each doubling and the
number of largest sets doubles. At level `n ≥ 3` the largest size is `n + 5`, and there are
`2 ^ (n - 3)` sets of that size. The count is of sets of maximum size: from level `k + 1 = 4` on,
`{1, e_(2^k), e_a, e_(2^k + a)}` with `0 < a < 2 ^ k` is a free set of four members to which no
index can be added (`Tower.doubledPair_maximal`).

The size `n + 5` is the dimension of `Tower.isGreatest_finrank_normMul` for a reason: the units of a
maximum free set span a space of norm-multiplicative elements, and a set of units that spans such a
space is free. The maximum free sets are therefore the maximum norm-multiplicative subspaces
spanned by units.

## Main results

* `Tower.alignedPairCount_eq_zero_iff_anticommute`: `L_i` and `L_j` anticommute exactly when the
  pair has no aligned index.
* `Tower.exists_mul_eq_zero_iff`: the two-term criterion.
* `Tower.isGreatest_card_pairFree`: the largest free set has `n + 5` members.
* `Tower.card_maximumPairFree`: `2 ^ (n - 3)` free sets have `n + 5` members.
* `Tower.mem_maximumPairFree_iff_normMul`: a set of `n + 5` indices is free exactly when its units
  span a space of norm-multiplicative elements.
-/

@[expose] public section

namespace CayleyDickson

namespace Tower

open Module

section Singularity

variable {k : ℕ}

theorem alignedPairCount_eq_zero_iff_anticommute {i j : BitVec k} (hij : i ≠ j) (hi : i ≠ 0#k)
    (hj : j ≠ 0#k) :
    alignedPairCount k i j = 0 ↔
      ∀ x, e ℝ k i * (e ℝ k j * x) + e ℝ k j * (e ℝ k i * x) = 0 := by
  have hsum := sum_sq_anticommEntry (R := ℝ) hij hi hj
  constructor
  · intro h
    rw [h, Nat.cast_zero, mul_zero] at hsum
    have hcol : ∀ c, e ℝ k i * (e ℝ k j * e ℝ k c) + e ℝ k j * (e ℝ k i * e ℝ k c) = 0 := by
      intro c
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun c _ =>
        Finset.sum_nonneg fun d _ => sq_nonneg (anticommEntry (R := ℝ) i j c d)).1 hsum c
          (Finset.mem_univ c)
      refine (basis ℝ k).ext_elem fun d => ?_
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun d _ =>
        sq_nonneg (anticommEntry (R := ℝ) i j c d)).1 h1 d (Finset.mem_univ d)
      rw [_root_.map_zero, Finsupp.zero_apply]
      exact pow_eq_zero_iff two_ne_zero |>.1 h2
    let A : Tower ℝ k →ₗ[ℝ] Tower ℝ k :=
      mulLeft ℝ k (e ℝ k i) ∘ₗ mulLeft ℝ k (e ℝ k j) +
        mulLeft ℝ k (e ℝ k j) ∘ₗ mulLeft ℝ k (e ℝ k i)
    have hA : A = 0 := (basis ℝ k).ext fun c => by
      rw [basis_apply]
      exact hcol c
    intro x
    exact congrArg (fun f : Tower ℝ k →ₗ[ℝ] Tower ℝ k => f x) hA
  · intro h
    have hz : ∑ c, ∑ d, anticommEntry (R := ℝ) i j c d ^ 2 = 0 :=
      Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => by
        rw [anticommEntry, h, _root_.map_zero, Finsupp.zero_apply, zero_pow two_ne_zero]
    rw [hz] at hsum
    have : (alignedPairCount k i j : ℝ) = 0 := by linarith
    exact_mod_cast this

private theorem finrank_pos_iff_exists (a : Tower ℝ k) :
    finrank ℝ (LinearMap.ker (mulLeft ℝ k a)) ≠ 0 ↔ ∃ x, x ≠ 0 ∧ a * x = 0 := by
  rw [ne_eq, Submodule.finrank_eq_zero, Submodule.eq_bot_iff]
  push Not
  exact exists_congr fun x => ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

/-- **Two-term criterion.** For distinct nonzero indices and coefficients not both zero,
`a e_i + b e_j` annihilates a nonzero element exactly when `a ^ 2 = b ^ 2` and `L_i`, `L_j` do not
anticommute. -/
theorem exists_mul_eq_zero_iff {i j : BitVec k} (hij : i ≠ j) (hi : i ≠ 0#k) (hj : j ≠ 0#k)
    {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) :
    (∃ x, x ≠ 0 ∧ (a • e ℝ k i + b • e ℝ k j) * x = 0) ↔
      a ^ 2 = b ^ 2 ∧ ¬ ∀ x, e ℝ k i * (e ℝ k j * x) + e ℝ k j * (e ℝ k i * x) = 0 := by
  rw [← alignedPairCount_eq_zero_iff_anticommute hij hi hj]
  have h2 : IsLeftRegular (2 : ℝ) := fun _ _ h => mul_left_cancel₀ two_ne_zero h
  have scale : ∀ (c : ℝ) (u : Tower ℝ k), c ≠ 0 →
      ((∃ x, x ≠ 0 ∧ (c • u) * x = 0) ↔ ∃ x, x ≠ 0 ∧ u * x = 0) := fun c u hc =>
    exists_congr fun x => and_congr_right fun _ => by
      rw [smul_mul_assoc', smul_eq_zero, or_iff_right hc]
  have key : a ^ 2 = b ^ 2 →
      ((∃ x, x ≠ 0 ∧ (a • e ℝ k i + b • e ℝ k j) * x = 0) ↔ ¬ alignedPairCount k i j = 0) := by
    intro h
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with rfl | rfl
    · rw [← smul_add, scale a _ (by tauto), ← finrank_pos_iff_exists,
        finrank_ker_mulLeft_e_add_e h2]
    · rw [neg_smul, neg_add_eq_sub, ← smul_sub, scale b _ (by simpa using hab),
        ← finrank_pos_iff_exists, finrank_ker_mulLeft_e_sub_e h2 k hij.symm, alignedPairCount_comm]
  refine ⟨fun h => ?_, fun h => (key h.1).2 h.2⟩
  have hsq : a ^ 2 = b ^ 2 := by
    obtain ⟨x, hx, h0⟩ := h
    rw [add_mul, smul_mul_assoc', smul_mul_assoc'] at h0
    have h1 := congrArg (fun z => dot k z z) (eq_neg_of_add_eq_zero_left h0)
    simp only [dot_neg_left, dot_neg_right, dot_smul_left, dot_smul_right,
      dot_e_mul_self] at h1
    have hxx : dot k x x ≠ 0 := dot_self_ne_zero mul_self_nonneg hx
    apply mul_right_cancel₀ hxx
    linarith
  exact ⟨hsq, (key hsq).1 h⟩

end Singularity

section Families

variable {k : ℕ}

/-- A set of indices no two of which have an aligned pair. -/
abbrev PairFree (s : Finset (BitVec k)) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, alignedPairCount k i j = 0

/-- The low parts of the members of `s` in the half `I`. -/
def lowPart (I : Bool) (s : Finset (BitVec (k + 1))) : Finset (BitVec k) :=
  Finset.univ.filter fun a => BitVec.cons I a ∈ s

/-- The members of `C` in the half `I`, with the unit of the other half. -/
def adjoin (I : Bool) (C : Finset (BitVec k)) : Finset (BitVec (k + 1)) :=
  insert (BitVec.cons (!I) 0#k) (C.image (BitVec.cons I))

theorem cons_injective (I : Bool) : Function.Injective (BitVec.cons I : BitVec k → _) :=
  fun a b h => by simpa only [BitVec.setWidth_cons] using congrArg (BitVec.setWidth k) h

theorem cons_ne_cons_not (I : Bool) (a b : BitVec k) : BitVec.cons I a ≠ BitVec.cons (!I) b :=
  fun h => by simpa using congrArg BitVec.msb h

theorem mem_lowPart {I : Bool} {s : Finset (BitVec (k + 1))} {a : BitVec k} :
    a ∈ lowPart I s ↔ BitVec.cons I a ∈ s := by
  rw [lowPart, Finset.mem_filter, and_iff_right (Finset.mem_univ a)]

theorem lowPart_adjoin (I : Bool) (C : Finset (BitVec k)) : lowPart I (adjoin I C) = C := by
  ext a
  rw [mem_lowPart, adjoin, Finset.mem_insert, or_iff_right (cons_ne_cons_not I a 0#k),
    (cons_injective I).mem_finset_image]

theorem lowPart_not_adjoin (I : Bool) (C : Finset (BitVec k)) :
    lowPart (!I) (adjoin I C) = {0#k} := by
  ext a
  rw [mem_lowPart, adjoin, Finset.mem_insert, Finset.mem_singleton, (cons_injective _).eq_iff,
    or_iff_left]
  rintro h
  obtain ⟨b, -, hb⟩ := Finset.mem_image.1 h
  exact cons_ne_cons_not I b a hb

theorem ext_lowPart (I : Bool) {s t : Finset (BitVec (k + 1))} (h1 : lowPart I s = lowPart I t)
    (h2 : lowPart (!I) s = lowPart (!I) t) : s = t := by
  have hall : ∀ J, lowPart J s = lowPart J t := by
    intro J
    by_cases hJ : J = I
    · rw [hJ, h1]
    · rw [Bool.eq_not_of_ne hJ, h2]
  ext x
  rw [← BitVec.cons_msb_setWidth x, ← mem_lowPart, ← mem_lowPart, hall]

theorem card_eq_add (I : Bool) (s : Finset (BitVec (k + 1))) :
    s.card = (lowPart I s).card + (lowPart (!I) s).card := by
  have hs : s = (lowPart I s).image (BitVec.cons I) ∪
      (lowPart (!I) s).image (BitVec.cons (!I)) := by
    ext x
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
    constructor
    · intro hx
      rw [← BitVec.cons_msb_setWidth x] at hx
      by_cases hI : x.msb = I
      · exact Or.inl ⟨_, mem_lowPart.2 (hI ▸ hx), by rw [← hI, BitVec.cons_msb_setWidth]⟩
      · have hI' := Bool.eq_not_of_ne hI
        exact Or.inr ⟨_, mem_lowPart.2 (hI' ▸ hx), by rw [← hI', BitVec.cons_msb_setWidth]⟩
    · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) <;> exact mem_lowPart.1 ha
  conv_lhs => rw [hs]
  rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (cons_injective _),
    Finset.card_image_of_injective _ (cons_injective _)]
  rw [Finset.disjoint_left]
  rintro x hx hx'
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨b, -, hb⟩ := Finset.mem_image.1 hx'
  exact cons_ne_cons_not I a b hb.symm

theorem PairFree.lowPart {s : Finset (BitVec (k + 1))} (hs : PairFree s) (I : Bool) :
    PairFree (lowPart I s) := by
  intro a ha b hb
  have h := hs _ (mem_lowPart.1 ha) _ (mem_lowPart.1 hb)
  rw [alignedPairCount_cons_same] at h
  omega

theorem alignedPairCount_cons_zero_left (I : Bool) (j : BitVec (k + 1)) :
    alignedPairCount (k + 1) (BitVec.cons I 0#k) j = 0 := by
  cases I
  · rw [show BitVec.cons false 0#k = 0#(k + 1) by simp, alignedPairCount_zero_left]
  · exact alignedPairCount_top_left k j

theorem PairFree.adjoin {C : Finset (BitVec k)} (hC : PairFree C) (I : Bool) :
    PairFree (adjoin I C) := by
  intro i hi j hj
  rcases Finset.mem_insert.1 hi with rfl | hi
  · exact alignedPairCount_cons_zero_left _ _
  rcases Finset.mem_insert.1 hj with rfl | hj
  · rw [alignedPairCount_comm, alignedPairCount_cons_zero_left]
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hi
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hj
  rw [alignedPairCount_cons_same, hC a ha b hb, mul_zero]

/-- A free set with more than four members lies in one half up to the unit of the other. -/
theorem PairFree.card_le_or_subset (hk : 3 ≤ k) {s : Finset (BitVec (k + 1))} (hs : PairFree s) :
    s.card ≤ 4 ∨ ∃ I, Tower.lowPart (!I) s ⊆ {0#k} := by
  by_cases h0 : Tower.lowPart false s ⊆ {0#k}
  · exact Or.inr ⟨true, h0⟩
  by_cases h1 : Tower.lowPart true s ⊆ {0#k}
  · exact Or.inr ⟨false, h1⟩
  left
  obtain ⟨a, ha, ha0⟩ := Finset.not_subset.1 h0
  obtain ⟨b, hb, hb0⟩ := Finset.not_subset.1 h1
  rw [Finset.mem_singleton] at ha0 hb0
  have cross : ∀ c ∈ Tower.lowPart false s, ∀ d ∈ Tower.lowPart true s,
      c = 0#k ∨ d = 0#k ∨ c = d := fun c hc d hd =>
    (alignedPairCount_cons_mixed_eq_zero_iff hk (by decide) c d).1
      (hs _ (mem_lowPart.1 hc) _ (mem_lowPart.1 hd))
  have hf : Tower.lowPart false s ⊆ {0#k, b} := fun c hc => by
    rw [Finset.mem_insert, Finset.mem_singleton]
    rcases cross c hc b hb with h | h | h
    · exact Or.inl h
    · exact absurd h hb0
    · exact Or.inr h
  have ht : Tower.lowPart true s ⊆ {0#k, a} := fun d hd => by
    rw [Finset.mem_insert, Finset.mem_singleton]
    rcases cross a ha d hd with h | h | h
    · exact absurd h ha0
    · exact Or.inl h
    · exact Or.inr h.symm
  have h2 := (Finset.card_le_card hf).trans Finset.card_le_two
  have h3 := (Finset.card_le_card ht).trans Finset.card_le_two
  have h4 := card_eq_add false s
  rw [Bool.not_false] at h4
  omega

/-- A free set at level `n ≥ 3` has at most `n + 5` members. -/
theorem PairFree.card_le {n : ℕ} (hn : 3 ≤ n) (s : Finset (BitVec n)) (hs : PairFree s) :
    s.card ≤ n + 5 := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h := Finset.card_le_univ s
    rw [card_bitVec] at h
    omega
  | succ n hn ih =>
    rcases hs.card_le_or_subset hn with h | ⟨I, h⟩
    · omega
    · have h1 := ih _ (hs.lowPart I)
      have h2 := Finset.card_le_card h
      rw [Finset.card_singleton] at h2
      rw [card_eq_add I s]
      omega

/-- The free sets with `n + 5` members. -/
def maximumPairFree (n : ℕ) : Finset (Finset (BitVec n)) :=
  Finset.univ.filter fun s => s.card = n + 5 ∧ PairFree s

theorem mem_maximumPairFree {n : ℕ} {s : Finset (BitVec n)} :
    s ∈ maximumPairFree n ↔ s.card = n + 5 ∧ PairFree s := by
  rw [maximumPairFree, Finset.mem_filter, and_iff_right (Finset.mem_univ s)]

theorem maximumPairFree_three : maximumPairFree 3 = {Finset.univ} := by
  ext s
  rw [mem_maximumPairFree, Finset.mem_singleton]
  constructor
  · rintro ⟨h, -⟩
    rw [← Finset.card_eq_iff_eq_univ, card_bitVec, h]
    norm_num
  · rintro rfl
    refine ⟨by rw [Finset.card_univ, card_bitVec]; norm_num, fun i _ j _ => ?_⟩
    exact alignedPairCount_eq_zero_of_le_three le_rfl i j

theorem maximumPairFree_succ {n : ℕ} (hn : 3 ≤ n) :
    maximumPairFree (n + 1) =
      (maximumPairFree n).image (adjoin false) ∪ (maximumPairFree n).image (adjoin true) := by
  have hiff : ∀ s, s ∈ maximumPairFree (n + 1) ↔ ∃ I, ∃ C ∈ maximumPairFree n, adjoin I C = s := by
    intro s
    constructor
    · intro hs
      obtain ⟨hc, hf⟩ := mem_maximumPairFree.1 hs
      rcases hf.card_le_or_subset hn with h | ⟨I, h⟩
      · omega
      have h1 := PairFree.card_le hn _ (hf.lowPart I)
      have h2 := Finset.card_le_card h
      rw [Finset.card_singleton] at h2
      have h3 := card_eq_add I s
      refine ⟨I, lowPart I s, mem_maximumPairFree.2 ⟨by omega, hf.lowPart I⟩, ?_⟩
      refine ext_lowPart I (lowPart_adjoin I _) ?_
      rw [lowPart_not_adjoin]
      exact (Finset.eq_of_subset_of_card_le h (by rw [Finset.card_singleton]; omega)).symm
    · rintro ⟨I, C, hC, rfl⟩
      obtain ⟨hc, hf⟩ := mem_maximumPairFree.1 hC
      refine mem_maximumPairFree.2 ⟨?_, hf.adjoin I⟩
      rw [card_eq_add I, lowPart_adjoin, lowPart_not_adjoin, Finset.card_singleton, hc]
  ext s
  rw [hiff, Finset.mem_union, Finset.mem_image, Finset.mem_image, Bool.exists_bool]

/-- **The count.** At level `n ≥ 3` exactly `2 ^ (n - 3)` free sets have `n + 5` members. -/
theorem card_maximumPairFree {n : ℕ} (hn : 3 ≤ n) : (maximumPairFree n).card = 2 ^ (n - 3) := by
  induction n, hn using Nat.le_induction with
  | base => rw [maximumPairFree_three, Finset.card_singleton, Nat.sub_self, pow_zero]
  | succ n hn ih =>
    have hinj : ∀ I, Function.Injective (adjoin I : Finset (BitVec n) → _) := fun I C D h => by
      rw [← lowPart_adjoin I C, h, lowPart_adjoin]
    rw [maximumPairFree_succ hn, Finset.card_union_of_disjoint,
      Finset.card_image_of_injective _ (hinj _), Finset.card_image_of_injective _ (hinj _), ih,
      ← two_mul, ← pow_succ']
    · rw [show n - 3 + 1 = n + 1 - 3 by omega]
    · rw [Finset.disjoint_left]
      intro s hs hs'
      obtain ⟨C, -, rfl⟩ := Finset.mem_image.1 hs
      obtain ⟨D, hD, h⟩ := Finset.mem_image.1 hs'
      have h1 := lowPart_not_adjoin false C
      rw [Bool.not_false, ← h, lowPart_adjoin] at h1
      have h2 := (mem_maximumPairFree.1 hD).1
      rw [h1, Finset.card_singleton] at h2
      omega

/-- The largest free set at level `n ≥ 3` has `n + 5` members. -/
theorem isGreatest_card_pairFree {n : ℕ} (hn : 3 ≤ n) :
    IsGreatest {d | ∃ s : Finset (BitVec n), s.card = d ∧ PairFree s} (n + 5) := by
  refine ⟨?_, fun d ⟨s, hd, hs⟩ => hd ▸ PairFree.card_le hn s hs⟩
  have h : (maximumPairFree n).Nonempty := by
    rw [← Finset.card_pos, card_maximumPairFree hn]
    exact Nat.two_pow_pos _
  obtain ⟨s, hs⟩ := h
  exact ⟨s, mem_maximumPairFree.1 hs⟩

/-- The units `1`, `e_(2^k)`, `e_a` and `e_(2^k + a)`. -/
def doubledPair (a : BitVec k) : Finset (BitVec (k + 1)) :=
  Finset.univ.filter fun x => x.setWidth k = 0#k ∨ x.setWidth k = a

theorem cons_mem_doubledPair {a b : BitVec k} (I : Bool) :
    BitVec.cons I b ∈ doubledPair a ↔ b = 0#k ∨ b = a := by
  rw [doubledPair, Finset.mem_filter, and_iff_right (Finset.mem_univ _), BitVec.setWidth_cons]

theorem card_doubledPair {a : BitVec k} (ha : a ≠ 0#k) : (doubledPair a).card = 4 := by
  have h : ∀ I, lowPart I (doubledPair a) = {0#k, a} := fun I => by
    ext b
    rw [mem_lowPart, cons_mem_doubledPair, Finset.mem_insert, Finset.mem_singleton]
  rw [card_eq_add false, h, h, Finset.card_pair ha.symm]

/-- From level 4 on, a free set of four members to which no index can be added. -/
theorem doubledPair_maximal (hk : 3 ≤ k) {a : BitVec k} (ha : a ≠ 0#k) :
    PairFree (doubledPair a) ∧ ∀ x ∉ doubledPair a, ¬ PairFree (insert x (doubledPair a)) := by
  constructor
  · intro i hi j hj
    rw [← BitVec.cons_msb_setWidth i, cons_mem_doubledPair] at hi
    rw [← BitVec.cons_msb_setWidth j, cons_mem_doubledPair] at hj
    rw [← BitVec.cons_msb_setWidth i, ← BitVec.cons_msb_setWidth j]
    by_cases h : i.msb = j.msb
    · rw [h, alignedPairCount_cons_same]
      rcases hi with hi | hi <;> rcases hj with hj | hj <;>
        simp only [hi, hj, alignedPairCount_self, alignedPairCount_zero_left,
          alignedPairCount_zero_right, mul_zero]
    · rw [alignedPairCount_cons_mixed_eq_zero_iff hk h]
      rcases hi with hi | hi
      · exact Or.inl hi
      · rcases hj with hj | hj
        · exact Or.inr (Or.inl hj)
        · exact Or.inr (Or.inr (hi.trans hj.symm))
  · intro x hx hfree
    rw [← BitVec.cons_msb_setWidth x, cons_mem_doubledPair, not_or] at hx
    have h := hfree x (Finset.mem_insert_self _ _) (BitVec.cons (!x.msb) a)
      (Finset.mem_insert_of_mem ((cons_mem_doubledPair _).2 (Or.inr rfl)))
    rw [← BitVec.cons_msb_setWidth x, BitVec.msb_cons,
      alignedPairCount_cons_mixed_eq_zero_iff hk (by simp)] at h
    rcases h with h | h | h
    · exact hx.1 h
    · exact ha h
    · exact hx.2 h

section Span

/-- The span of the units with index in `s`. -/
def unitSpan {n : ℕ} (s : Finset (BitVec n)) : Submodule ℝ (Tower ℝ n) :=
  Submodule.span ℝ (e ℝ n '' s)

theorem finrank_unitSpan {n : ℕ} (s : Finset (BitVec n)) : finrank ℝ (unitSpan s) = s.card := by
  have h : LinearIndependent ℝ fun i : s => e ℝ n i := by
    have := (basis ℝ n).linearIndependent.comp ((↑) : s → BitVec n) Subtype.val_injective
    rwa [show basis ℝ n ∘ ((↑) : s → BitVec n) = fun i : s => e ℝ n i from
      funext fun i => basis_apply ℝ n _] at this
  rw [unitSpan, Set.image_eq_range]
  exact (finrank_span_eq_card h).trans (Fintype.card_coe s)

private theorem mem_unitSpan_adjoin {I : Bool} {C : Finset (BitVec k)} {w : Tower ℝ (k + 1)}
    (hw : w ∈ unitSpan (adjoin I C)) :
    ∃ u ∈ unitSpan C, ∃ r : ℝ, w = if I then mk (r • 1) u else mk u (r • 1) := by
  have ef : ∀ a : BitVec k, e ℝ (k + 1) (BitVec.cons false a) = mk (e ℝ k a) 0 := fun a => by
    rw [e_succ_of_not_msb (by simp), BitVec.setWidth_cons]
  have et : ∀ a : BitVec k, e ℝ (k + 1) (BitVec.cons true a) = mk 0 (e ℝ k a) := fun a => by
    rw [e_succ_of_msb (by simp), BitVec.setWidth_cons]
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    rcases Finset.mem_insert.1 (Finset.mem_coe.1 hi) with rfl | hi
    · refine ⟨0, Submodule.zero_mem _, 1, ?_⟩
      cases I
      · rw [Bool.not_false, et, e_zero, one_smul]
        rfl
      · rw [Bool.not_true, ef, e_zero, one_smul]
        rfl
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hi
      refine ⟨e ℝ k a, Submodule.subset_span ⟨a, ha, rfl⟩, 0, ?_⟩
      cases I
      · rw [ef, zero_smul]
        rfl
      · rw [et, zero_smul]
        rfl
  | zero =>
    refine ⟨0, Submodule.zero_mem _, 0, ?_⟩
    cases I <;> rw [zero_smul] <;> rfl
  | add x y _ _ hx hy =>
    obtain ⟨u, hu, r, rfl⟩ := hx
    obtain ⟨v, hv, s, rfl⟩ := hy
    refine ⟨u + v, Submodule.add_mem _ hu hv, r + s, ?_⟩
    cases I
    · exact (add_mk _ _ _ _).trans (by rw [← add_smul]; rfl)
    · exact (add_mk _ _ _ _).trans (by rw [← add_smul]; rfl)
  | smul c x _ hx =>
    obtain ⟨u, hu, r, rfl⟩ := hx
    refine ⟨c • u, Submodule.smul_mem _ c hu, c * r, ?_⟩
    cases I
    · exact (smul_mk _ _ _).trans (by rw [smul_smul]; rfl)
    · exact (smul_mk _ _ _).trans (by rw [smul_smul]; rfl)

/-- The units of a maximum free set span norm-multiplicative elements. -/
theorem normMul_of_mem_unitSpan {n : ℕ} (hn : 3 ≤ n) {s : Finset (BitVec n)}
    (hs : s ∈ maximumPairFree n) {w : Tower ℝ n} (hw : w ∈ unitSpan s) : NormMul w := by
  induction n, hn using Nat.le_induction with
  | base => exact fun x => dot_mul_self_of_le_three le_rfl w x
  | succ n hn ih =>
    rw [maximumPairFree_succ hn, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hs
    rcases hs with ⟨C, hC, rfl⟩ | ⟨C, hC, rfl⟩
    · obtain ⟨u, hu, r, rfl⟩ := mem_unitSpan_adjoin hw
      exact (ih hC hu).mk_smul_one r
    · obtain ⟨u, hu, r, rfl⟩ := mem_unitSpan_adjoin hw
      exact (ih hC hu).smul_one_mk r

/-- Units that span norm-multiplicative elements form a free set. -/
theorem pairFree_of_normMul {n : ℕ} {s : Finset (BitVec n)}
    (h : ∀ w ∈ unitSpan s, NormMul w) : PairFree s := by
  intro i hi j hj
  by_contra hne
  have hij : i ≠ j := by
    rintro rfl
    exact hne (alignedPairCount_self n i)
  have h2 : IsLeftRegular (2 : ℝ) := fun _ _ h => mul_left_cancel₀ two_ne_zero h
  rw [← finrank_ker_mulLeft_e_add_e h2, ← ne_eq, finrank_pos_iff_exists] at hne
  obtain ⟨x, hx, h0⟩ := hne
  have hw := h (e ℝ n i + e ℝ n j) (Submodule.add_mem _
    (Submodule.subset_span ⟨i, hi, rfl⟩) (Submodule.subset_span ⟨j, hj, rfl⟩)) x
  rw [h0, dot_zero_left] at hw
  have ha := (mul_eq_zero.1 hw.symm).resolve_right (dot_self_ne_zero mul_self_nonneg hx)
  have h1 := congrArg (fun z => (basis ℝ n).repr z i)
    (eq_zero_of_dot_self_eq_zero mul_self_nonneg ha)
  simp [repr_e, hij.symm] at h1

/-- A set of `n + 5` indices is free exactly when its units span norm-multiplicative elements. -/
theorem mem_maximumPairFree_iff_normMul {n : ℕ} (hn : 3 ≤ n) {s : Finset (BitVec n)} :
    s ∈ maximumPairFree n ↔ s.card = n + 5 ∧ ∀ w ∈ unitSpan s, NormMul w :=
  ⟨fun hs => ⟨(mem_maximumPairFree.1 hs).1, fun _ hw => normMul_of_mem_unitSpan hn hs hw⟩,
    fun h => mem_maximumPairFree.2 ⟨h.1, pairFree_of_normMul h.2⟩⟩

end Span

end Families

end Tower

end CayleyDickson
