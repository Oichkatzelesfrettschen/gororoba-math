/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.Clifford.RadonBound

/-!
# The dimension of a real multiplication with positive multiplicative norm

A left identity suffices. Polarizing in the second argument then in the
first gives the Clifford relations on the perpendicular of that identity.
The argument assumes neither associativity nor alternativity.
-/

@[expose] public section
namespace Clifford.CompositionDimension
open Module Submodule CayleyDickson.Tower
open scoped RealInnerProductSpace

theorem arithmetic (n : ℕ) (hn : n ≠ 0) (h : n ≤ hurwitzRadon n) :
    n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 := by
  let b := n.factorization 2
  have l : 2 ^ b ≤ n := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n 2)
  have e : hurwitzRadon n = hurwitzRadon (2 ^ b) := (hurwitzRadon_two_pow b).symm
  have hb : b < 4 := by
    by_contra! hi
    have t := hurwitzRadon_lt hi
    omega
  rw [e, hurwitzRadon_two_pow] at h
  interval_cases b <;> norm_num at h l <;> omega

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem polar (L : V →ₗ[ℝ] End ℝ V) (norm : ∀ a x, ‖L a x‖ = ‖a‖ * ‖x‖)
    (a b x y : V) :
    ⟪L a x, L b y⟫ + ⟪L b x, L a y⟫ = 2 * ⟪a, b⟫ * ⟪x, y⟫ := by
  have scale (u : V) : ⟪L u x, L u y⟫ = ‖u‖ ^ 2 * ⟪x, y⟫ := by
    have h := norm_add_sq_real (L u x) (L u y)
    rw [← map_add, norm, norm, norm, mul_pow, mul_pow, mul_pow, norm_add_sq_real] at h
    linarith
  have h := scale (a + b)
  rw [map_add, LinearMap.add_apply, LinearMap.add_apply, inner_add_left, inner_add_right,
    inner_add_right, scale, scale, norm_add_sq_real] at h
  linarith

theorem dimension [FiniteDimensional ℝ V] (L : V →ₗ[ℝ] End ℝ V)
    (norm : ∀ a x, ‖L a x‖ = ‖a‖ * ‖x‖) (e : V) (he : e ≠ 0) (unit : L e = 1) :
    finrank ℝ V = 1 ∨ finrank ℝ V = 2 ∨ finrank ℝ V = 4 ∨ finrank ℝ V = 8 := by
  let W := (ℝ ∙ e)ᗮ
  have dim : 1 + finrank ℝ W = finrank ℝ V := by
    simpa [finrank_span_singleton he, W] using (ℝ ∙ e).finrank_add_finrank_orthogonal
  let B := stdOrthonormalBasis ℝ W
  let A := fun i => L (B i).val
  have skew (i) (x y : V) : ⟪A i x, y⟫ = -⟪x, A i y⟫ := by
    have t := polar L norm e (B i).val x y
    rw [unit, _root_.one_apply_eq_self, _root_.one_apply_eq_self,
      mem_orthogonal_singleton_iff_inner_right.mp (B i).property, mul_zero, zero_mul] at t
    exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans t)
  have cliff (i j) (x y : V) :
      ⟪A i (A j x), y⟫ + ⟪A j (A i x), y⟫ =
        -(2 * (if i = j then 1 else 0) * ⟪x, y⟫) := by
    rw [skew i (A j x) y, skew j (A i x) y, ← neg_add, add_comm]
    have eq : ⟪(B i).val, (B j).val⟫ = if i = j then 1 else 0 :=
      orthonormal_iff_ite.mp B.orthonormal i j
    rw [← eq, ← polar L norm]
  have hn : finrank ℝ V ≠ 0 := by omega
  apply arithmetic _ hn
  have bound : finrank ℝ W < hurwitzRadon (finrank ℝ V) := by
    apply RadonBound.upper hn A
    · intro i
      ext x
      apply ext_inner_right ℝ
      intro y
      change ⟪A i (A i x), y⟫ = ⟪-x, y⟫
      rw [inner_neg_left]
      have t := cliff i i x y
      rw [ite_eq_left rfl] at t
      linarith
    · intro i j ne
      unfold RadonBound.anti
      ext x
      apply ext_inner_right ℝ
      intro y
      change ⟪A i (A j x), y⟫ = ⟪-A j (A i x), y⟫
      rw [inner_neg_left]
      have t := cliff i j x y
      rw [ite_eq_right ne, mul_zero, zero_mul, neg_zero] at t
      exact eq_neg_of_add_eq_zero_left t
  omega

end Clifford.CompositionDimension
