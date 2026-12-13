/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.DerivationRestriction
public import GororobaMath.CayleyDickson.AssociatorSpan

/-!
# The dimension profile of real tower derivations

Every shift vanishes at zero and at its own index. This exhausts the
first two levels. A nonzero quaternion shift has one free coefficient,
the signed rotation of the other two imaginary units.
-/

@[expose] public section

namespace CayleyDickson.Tower

open Module

variable {K : Type*} [Field K] [NeZero (2 : K)]

private theorem shift_axis_zero {k : ℕ} {p : BitVec k} (d : shiftSpace K p) :
    d.val 0#k = 0 ∧ d.val p = 0 := by
  have h : ShiftLeibniz p d.val := d.property
  have unit (i : BitVec k) : sign k 0#k i = 1 ∧ sign k i 0#k = 1 := by
    simp [sign, negSign_zero_left, negSign_zero_right]
  have hz := h 0#k 0#k
  rw [BitVec.xor_self, BitVec.zero_xor, (unit _).1, (unit _).2, (unit _).1,
    Int.cast_one, one_mul] at hz
  have h0 : d.val 0#k = 0 := left_eq_add.mp hz
  have hp := h p p
  rw [BitVec.xor_self, h0, mul_zero, (unit p).1, (unit p).2, Int.cast_one, one_mul] at hp
  rw [← two_mul] at hp
  exact ⟨h0, (mul_eq_zero.mp hp.symm).resolve_left (NeZero.ne 2)⟩

private def axis (p : BitVec 2) : BitVec 2 := if p = 1 then 2 else 1

private def spinCoeff (p i : BitVec 2) : ℤ :=
  if i = 0 ∨ i = p then 0 else sign 2 p i

private theorem spin_rule : ∀ p : BitVec 2, p ≠ 0 → ∀ i j : BitVec 2,
    sign 2 i j * spinCoeff p (i ^^^ j) =
      sign 2 (i ^^^ p) j * spinCoeff p i + sign 2 i (j ^^^ p) * spinCoeff p j := by
  decide

private theorem quaternion_shift (K : Type*) [Field K] [NeZero (2 : K)]
    (p : BitVec 2) (hp : p ≠ 0) :
    finrank K (shiftSpace K p) = 1 := by
  let f : shiftSpace K p →ₗ[K] K :=
    { toFun := fun d => d.val (axis p)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have inj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro d hd
    change d.val (axis p) = 0 at hd
    obtain ⟨h0, h1⟩ := shift_axis_zero d
    have h := d.property p (axis p)
    rw [h1, hd, mul_zero, mul_zero, add_zero] at h
    have hn : (sign 2 p (axis p) : K) ≠ 0 := by unfold sign; split <;> simp
    have he := (mul_eq_zero.mp h).resolve_left hn
    have cover : ∀ q : BitVec 2, q ≠ 0 → ∀ i, i = 0 ∨ i = q ∨ i = axis q ∨ i = q ^^^ axis q := by
      decide
    apply Subtype.ext
    funext i
    rcases cover p hp i with rfl | rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact hd
    · exact he
  let u : shiftSpace K p := ⟨fun i => (spinCoeff p i : K), by
    intro i j
    simpa only [Int.cast_add, Int.cast_mul] using
      congrArg (Int.cast (R := K)) (spin_rule p hp i j)⟩
  have surj : Function.Surjective f := by
    intro r
    have hn : ∀ q : BitVec 2, q ≠ 0 → spinCoeff q (axis q) ≠ 0 := by decide
    have hu : f u ≠ 0 := by
      change (spinCoeff p (axis p) : K) ≠ 0
      have hc := hn p hp
      unfold spinCoeff at hc ⊢
      split
      next he => exact False.elim (hc (ite_eq_left he))
      · unfold sign; split <;> simp
    exact ⟨(r / f u) • u, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hu]⟩
  rw [(LinearEquiv.ofBijective f ⟨inj, surj⟩).finrank_eq, Module.finrank_self]

/-- The dimension sequence is 0, 0, 3, then 14 at every subsequent level. -/
theorem finrank_derivation_profile (K : Type*) [Field K] [StarRing K] [TrivialStar K]
    [NeZero (2 : K)] [NeZero (3 : K)] (k : ℕ) :
    finrank K (leibnizSubmodule K k) = if k < 2 then 0 else if k = 2 then 3 else 14 := by
  split
  next hk =>
    rw [finrank_leibniz_eq_sum_shifts]
    apply Finset.sum_eq_zero
    intro p _
    have sub : Subsingleton (shiftSpace K p) := by
      by_cases h : p = 0
      · subst p
        exact ⟨fun d f => Subtype.ext ((ShiftLeibniz.zero_shift d.property).trans
          (ShiftLeibniz.zero_shift f.property).symm)⟩
      have cover : ∀ i : BitVec k, i = 0 ∨ i = p := by
        have : k = 0 ∨ k = 1 := by omega
        rcases this with rfl | rfl <;> revert h p <;> decide
      have hz (d : shiftSpace K p) : d = 0 := by
        apply Subtype.ext
        funext i
        rcases cover i with rfl | rfl
        · exact (shift_axis_zero d).1
        · exact (shift_axis_zero d).2
      exact ⟨fun d f => (hz d).trans (hz f).symm⟩
    exact Module.finrank_zero_of_subsingleton
  next hk =>
    split
    next he =>
      subst k
      rw [finrank_leibniz_eq_sum_shifts]
      have dim (p : BitVec 2) : finrank K (shiftSpace K p) = if p = 0 then 0 else 1 := by
        split
        · subst p
          have : Subsingleton (shiftSpace K (0 : BitVec 2)) :=
            ⟨fun d f => Subtype.ext ((ShiftLeibniz.zero_shift d.property).trans
              (ShiftLeibniz.zero_shift f.property).symm)⟩
          exact Module.finrank_zero_of_subsingleton
        · exact quaternion_shift K p ‹_›
      simp_rw [dim]
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const]
      decide
    next => exact finrank_derivations_of_three_le (by omega)

theorem finrank_real_derivation_profile (k : ℕ) :
    finrank ℝ (leibnizSubmodule ℝ k) = if k < 2 then 0 else if k = 2 then 3 else 14 :=
  finrank_derivation_profile ℝ k

namespace Historical

/-- On the alternative levels the three-term associator expression of
C-178 scales the alternating map by three halves. -/
theorem three_term_apply {k : ℕ} (hk : k ≤ 3) (a b x : Tower ℝ k) :
    ((3 / 2 : ℝ) • alternatingAt k a b) x =
      associator a b x - associator b a x + associator x a b := by
  rw [LinearMap.smul_apply, alternating_apply, associator_cyclic_of_le_three hk x a b,
    eq_neg_of_add_eq_zero_left (associator_add_swap_left_of_le_three hk b a x)]
  module

/-- Multiplication by the nonzero scale preserves the full operator span. -/
private theorem scaled_span (k : ℕ) :
    Submodule.span ℝ (Set.range fun ab : Tower ℝ k × Tower ℝ k =>
      (3 / 2 : ℝ) • alternatingAt k ab.1 ab.2) =
    Submodule.span ℝ (Set.range fun ab : Tower ℝ k × Tower ℝ k =>
      alternatingAt k ab.1 ab.2) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨q, rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨q, rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨q, rfl⟩
    have hm : (3 / 2 : ℝ) • alternatingAt k q.1 q.2 ∈
        Submodule.span ℝ (Set.range fun ab : Tower ℝ k × Tower ℝ k =>
          (3 / 2 : ℝ) • alternatingAt k ab.1 ab.2) := Submodule.subset_span ⟨q, rfl⟩
    have h := Submodule.smul_mem _ (2 / 3 : ℝ) hm
    rwa [smul_smul, show (2 / 3 : ℝ) * (3 / 2) = 1 by norm_num, one_smul] at h

private theorem scaled_fails (q : Pair) :
    (3 / 2 : ℝ) • alternating (e ℝ 3 q.val.1) (e ℝ 3 q.val.2) ∉ leibnizSubmodule ℝ 3 := by
  intro h
  have t := (leibnizSubmodule ℝ 3).smul_mem (2 / 3 : ℝ) h
  rw [smul_smul, show (2 / 3 : ℝ) * (3 / 2) = 1 by norm_num, one_smul] at t
  exact alternating_fails q t

/-- C-178 uses this expression even after alternativity fails. -/
noncomputable def threeTermAt (k : ℕ) (a b : Tower ℝ k) : Module.End ℝ (Tower ℝ k) where
  toFun x := associator a b x - associator b a x + associator x a b
  map_add' x y := by
    simp only [associator_add_left, associator_add_right]
    abel
  map_smul' r x := by
    simp only [associator, smul_mul_assoc', mul_smul_comm', smul_add, smul_sub,
      RingHom.id_apply]

theorem three_term_eq {k : ℕ} (hk : k ≤ 3) (a b : Tower ℝ k) :
    threeTermAt k a b = (3 / 2 : ℝ) • alternatingAt k a b :=
  LinearMap.ext fun x => (three_term_apply hk a b x).symm

theorem three_term_span {k : ℕ} (hk : k ≤ 3) :
    Submodule.span ℝ (Set.range fun ab : Tower ℝ k × Tower ℝ k =>
      threeTermAt k ab.1 ab.2) =
    Submodule.span ℝ (Set.range fun ab : Tower ℝ k × Tower ℝ k =>
      alternatingAt k ab.1 ab.2) := by
  simp only [three_term_eq hk]
  exact scaled_span k

theorem three_term_fails (q : Pair) :
    threeTermAt 3 (e ℝ 3 q.val.1) (e ℝ 3 q.val.2) ∉ leibnizSubmodule ℝ 3 := by
  rw [three_term_eq (le_refl 3)]
  exact scaled_fails q

/-- At every higher level the diagonal separates the two families.
The alternating map vanishes there, while the right alternative defect survives. -/
theorem three_term_diagonal_separates {k : ℕ} (hk : 4 ≤ k) :
    ∃ a : Tower ℝ k, ∀ r : ℝ, threeTermAt k a a ≠ r • alternatingAt k a a := by
  obtain ⟨x, a, hx⟩ := exists_right_alternative_ne (R := ℝ) two_ne_zero k hk
  refine ⟨a, fun r h => hx ?_⟩
  have e := LinearMap.congr_fun h x
  rw [LinearMap.smul_apply, alternating_apply, sub_self, smul_zero] at e
  change associator a a x - associator a a x + associator x a a = 0 at e
  rw [sub_self, zero_add] at e
  exact sub_eq_zero.mp e

end Historical

/-- The commutator product identity in the order used by C-200. -/
theorem commutator_product {A : Type*} [NonAssocRing A] (a b c : A) :
    commutator a (b * c) = commutator a b * c + b * commutator a c -
      associator a b c + associator b a c - associator b c a := by
  linear_combination (norm := abel) commutator_mul_sub a b c

end CayleyDickson.Tower
