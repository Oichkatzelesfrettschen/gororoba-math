/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.OctonionOperators

/-!
# The historical associator experiment

For a fixed row shift, three unordered pairs partition six imaginary inputs.
A signed sum of the six readings isolates one pair.
-/

@[expose] public section

namespace CayleyDickson.Tower.Historical

abbrev I := BitVec 3

abbrev Pair := {q : I × I // q.1 ≠ 0 ∧ q.1 < q.2}

def shift (q : Pair) : I := q.val.1 ^^^ q.val.2

def coeff (q : Pair) (i : I) : ℤ :=
  -2 * basisAssocCoeff 3 q.val.1 q.val.2 i

def weight (q : Pair) (i : I) : ℤ :=
  if i = q.val.1 ∨ i = q.val.2 then -sign 3 (shift q) i else sign 3 (shift q) i

/-- The 21 pairs give 441 ordered comparisons. Lean 4.35 takes 251 ms in type checking
with asynchronous elaboration off. -/
private theorem dual : ∀ p q : Pair, shift q = shift p →
    ((∑ i : I, weight p i * coeff q i) = 0 ↔ q ≠ p) := by
  decide +kernel

/-- Each of 21 pairs tests up to eight products. Lean 4.35 takes 90.2 ms in
type checking with asynchronous elaboration off. -/
private theorem failures : ∀ p : Pair, ∃ i : I,
    sign 3 p.val.1 i * coeff p (p.val.1 ^^^ i) ≠
      coeff p p.val.1 * sign 3 (shift p ^^^ p.val.1) i +
      coeff p i * sign 3 p.val.1 (shift p ^^^ i) := by
  decide +kernel

/-- The historical left commutator defect on an unordered imaginary basis pair. -/
noncomputable def old (q : Pair) : Module.End ℝ (Tower ℝ 3) where
  toFun := leftCommutatorDefect (e ℝ 3 q.val.1) (e ℝ 3 q.val.2)
  map_add' x y := by
    simp only [leftCommutatorDefect, mul_add]
    abel
  map_smul' r x := by
    simp only [leftCommutatorDefect, mul_smul_comm', smul_sub, RingHom.id_apply]

theorem onBasis (q : Pair) (i : I) :
    old q (e ℝ 3 i) = coeff q i • e ℝ 3 (shift q ^^^ i) := by
  change leftCommutatorDefect (e ℝ 3 q.val.1) (e ℝ 3 q.val.2) (e ℝ 3 i) = _
  rw [leftCommutatorDefect_eq (le_refl 3), associator_e_e_e, smul_smul]
  rfl

theorem fails (q : Pair) : old q ∉ leibnizSubmodule ℝ 3 := by
  intro h
  obtain ⟨i, hi⟩ := failures q
  have he := h (e ℝ 3 q.val.1) (e ℝ 3 i)
  rw [e_mul_e_sign, map_zsmul, onBasis, onBasis, onBasis, smul_mul_assoc, mul_smul_comm,
    e_mul_e_sign, e_mul_e_sign, smul_smul, smul_smul, smul_smul,
    ← BitVec.xor_assoc q.val.1, BitVec.xor_comm q.val.1 (shift q),
    BitVec.xor_assoc, ← add_smul] at he
  exact zsmul_e_ne_zsmul_e rfl (by exact_mod_cast sub_ne_zero.mpr hi) _ _ he

private theorem reading (p q : Pair) :
    (∑ i : I, (weight p i : ℝ) *
      (basis ℝ 3).repr (old q (e ℝ 3 i)) (shift p ^^^ i)) = 0 ↔ q ≠ p := by
  have entry (i : I) : (basis ℝ 3).repr (old q (e ℝ 3 i)) (shift p ^^^ i) =
      if shift q = shift p then (coeff q i : ℝ) else 0 := by
    rw [onBasis, map_zsmul, Finsupp.smul_apply, repr_e, zsmul_eq_mul]
    simp
  by_cases hs : shift q = shift p
  · simp only [entry, hs, ite_true]
    exact_mod_cast dual p q hs
  · have hqp : q ≠ p := fun he => hs (congrArg shift he)
    simp [entry, hs, hqp]

/-- The weighted reading vanishes on every other pair, so a zero linear
combination has zero coefficient at each pair. -/
theorem independent : LinearIndependent ℝ old := by
  rw [Fintype.linearIndependent_iff]
  intro c hc p
  have row (i : I) :
      ∑ q, c q * (basis ℝ 3).repr (old q (e ℝ 3 i)) (shift p ^^^ i) = 0 := by
    have h := congrArg (fun D : Module.End ℝ (Tower ℝ 3) =>
      (basis ℝ 3).repr (D (e ℝ 3 i)) (shift p ^^^ i)) hc
    simpa [LinearMap.sum_apply, Finsupp.finsetSum_apply] using h
  have h : ∑ q, c q * (∑ i : I, (weight p i : ℝ) *
      (basis ℝ 3).repr (old q (e ℝ 3 i)) (shift p ^^^ i)) = 0 := by
    simp_rw [Finset.mul_sum, mul_left_comm (c _) (↑(weight p _) : ℝ)]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, row, mul_zero, Finset.sum_const_zero]
  rw [Finset.sum_eq_single p] at h
  · exact (mul_eq_zero.mp h).resolve_right (mt (reading p p).mp (by simp))
  · intro q _ hq
    rw [(reading p q).mpr hq, mul_zero]
  · simp

/-- The real span of the 21 historical basis maps has dimension 21. -/
theorem finrank_old :
    Module.finrank ℝ (Submodule.span ℝ (Set.range old)) = 21 := by
  rw [finrank_span_eq_card independent]
  decide

/-- In any associative ring the left regular representation preserves products. -/
theorem associative_vanishes {A : Type*} [Ring A] (a b x : A) :
    leftCommutatorDefect a b x = 0 := by
  simp only [leftCommutatorDefect, commutator, sub_mul, mul_assoc, sub_self]

/-- Associativity kills the historical defect at the real and quaternion levels
and every intermediate level. -/
theorem vanishes {k : ℕ} (hk : k ≤ 2) (a b x : Tower ℝ k) :
    leftCommutatorDefect a b x = 0 := by
  rw [leftCommutatorDefect_eq (by omega), associator_eq_zero_of_le_two hk, smul_zero]

end CayleyDickson.Tower.Historical
