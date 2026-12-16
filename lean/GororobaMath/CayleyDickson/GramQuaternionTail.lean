/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GramReflection
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-! # Complex quaternion block and radial integration -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Matrix
open scoped Topology ComplexConjugate
namespace GramLimit.Reflection

def block (z : Fin 3 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, -z 2, z 1; z 2, 0, -z 0; -z 1, z 0, 0]

theorem block_gram (z : Fin 3 → ℂ) :
    (block z)ᴴ * block z =
      (∑ i, z i * conj (z i)) • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
        Matrix.vecMulVec z (fun i => conj (z i)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [block, Fin.isValue, Fin.zero_eta, Matrix.mul_apply, conjTranspose_apply,
      of_apply, cons_val', cons_val_zero, cons_val_fin_one, RCLike.star_def, Fin.sum_univ_three,
      map_zero, mul_zero, cons_val_one, zero_add, cons_val, map_neg, mul_neg, neg_mul, neg_neg,
      vecMulVec, Matrix.sub_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one,
      Fin.mk_one, zero_mul, neg_zero, add_zero, Nat.reduceAdd, ne_eq, zero_ne_one,
      not_false_eq_true, one_apply_ne, zero_sub, neg_inj, Fin.reduceFinMk, Fin.reduceEq,
      one_ne_zero, add_sub_cancel_right] <;>
      ring

def primitive (x : ℝ) := -(1 + x + x ^ 2 / 2) * Real.exp (-x)

theorem radial (x : ℝ) :
    (∫ y in Ioi (4 * x), y ^ 2 * Real.exp (-y) / 2) / 4 = lower x := by
  have hd (y : ℝ) : HasDerivAt primitive (y ^ 2 * Real.exp (-y) / 2) y := by
    have h := hasDerivAt_id' y
    convert ((h.const_add 1 |>.add ((h.pow 2).div_const 2)).neg.mul h.neg.exp) using 1
    all_goals first | rfl |
      (simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, mul_div_cancel_left₀, neg_add_rev,
        Pi.neg_apply, Pi.pow_apply, Pi.add_apply, mul_neg];
      ring)
  have lim : Tendsto primitive atTop (𝓝 0) := by
    have t := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero
    have h := ((t 0).add (t 1) |>.add ((t 2).div_const 2)).neg
    norm_num at h
    exact h.congr fun y => by simp only [primitive, neg_add_rev]; ring
  have e := integral_Ioi_of_hasDerivAt_of_nonneg' (a := 4 * x)
    (fun y _ => hd y) (fun y _ => by positivity) lim
  rw [e, lower, primitive, neg_mul, zero_sub, neg_mul, neg_neg]
  ring

/-- The squared singular spectrum consists of zero and a double root.
The identity also holds when the double root vanishes. -/
theorem block_det (z : Fin 3 → ℂ) (u : ℂ) :
    (u • (1 : Matrix (Fin 3) (Fin 3) ℂ) - (block z)ᴴ * block z).det =
      u * (u - ∑ i, z i * conj (z i)) ^ 2 := by
  rw [block_gram, Matrix.det_fin_three]
  simp only [Fin.sum_univ_three, Fin.isValue, vecMulVec, Matrix.sub_apply, Matrix.smul_apply,
    one_apply_eq, smul_eq_mul, mul_one, of_apply, add_sub_cancel_right, ne_eq, Fin.reduceEq,
    not_false_eq_true, one_apply_ne, mul_zero, zero_sub, sub_neg_eq_add, zero_add, zero_ne_one,
    one_ne_zero]
  ring

private theorem shell (a : ℝ) (ha : 0 ≤ a) :
    (∫ r in Ioi a, r ^ 5 * Real.exp (-(r ^ 2 / 2))) =
      -8 * primitive (a ^ 2 / 2) := by
  let F := fun r : ℝ => 8 * primitive (r ^ 2 / 2)
  have hd (r : ℝ) : HasDerivAt F (r ^ 5 * Real.exp (-(r ^ 2 / 2))) r := by
    have h := ((hasDerivAt_id' r).pow 2).div_const 2
    unfold F primitive
    convert (((h.const_add 1 |>.add ((h.pow 2).div_const 2)).neg.mul h.neg.exp).const_mul 8) using 1
    all_goals
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, mul_div_cancel_left₀, Pi.pow_apply,
        neg_add_rev, Pi.neg_apply, Pi.add_apply, mul_neg]
      ring
  have lim : Tendsto primitive atTop (𝓝 0) := by
    have t := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero
    have h := ((t 0).add (t 1) |>.add ((t 2).div_const 2)).neg
    norm_num at h
    exact h.congr fun y => by simp only [primitive, neg_add_rev]; ring
  have ht : Tendsto (fun r : ℝ => r ^ 2 / 2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).atTop_div_const (by norm_num : (0 : ℝ) < 2)
  have hf : Tendsto F atTop (𝓝 0) := by
    simpa [F, Function.comp_def] using (lim.comp ht).const_mul 8
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (a := a) (fun r _ => hd r)
    (fun r hr => by have : 0 ≤ r := ha.trans (le_of_lt hr); positivity) hf]
  unfold F
  ring

/-- In six real dimensions the Gaussian radial Jacobian is r⁵.
The common surface factor cancels against the total Gaussian integral. -/
theorem gaussian_six {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (dim : Module.finrank ℝ E = 6)
    (x : ℝ) (hx : 0 ≤ x) :
    (∫ v : E, (if 8 * x < ‖v‖ ^ 2 then Real.exp (-(‖v‖ ^ 2 / 2)) else 0) ∂μ) =
      4 * lower x * ∫ v : E, Real.exp (-(‖v‖ ^ 2 / 2)) ∂μ := by
  let a := Real.sqrt (8 * x)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hsq : a ^ 2 = 8 * x := Real.sq_sqrt (by positivity)
  have h : (∫ r in Ioi (0 : ℝ), r ^ 5 *
      (if 8 * x < r ^ 2 then Real.exp (-(r ^ 2 / 2)) else 0)) =
      ∫ r in Ioi a, r ^ 5 * Real.exp (-(r ^ 2 / 2)) := by
    rw [← Set.inter_eq_self_of_subset_right (Ioi_subset_Ioi ha),
      ← setIntegral_indicator measurableSet_Ioi]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hr' : 0 < r := hr
    have iff : 8 * x < r ^ 2 ↔ a < r := by
      rw [← hsq, sq_lt_sq₀ ha hr'.le]
    simp [Set.indicator, iff, mul_ite]
  rw [integral_fun_norm_addHaar μ (fun r => if 8 * x < r ^ 2 then
    Real.exp (-(r ^ 2 / 2)) else 0),
    integral_fun_norm_addHaar μ (fun r => Real.exp (-(r ^ 2 / 2)))]
  simp only [dim, smul_eq_mul, nsmul_eq_mul, show 6 - 1 = (5 : ℕ) by decide]
  rw [h, shell a ha, shell 0 le_rfl, hsq, show 8 * x / 2 = 4 * x by ring]
  simp only [Nat.cast_ofNat, primitive, neg_add_rev, neg_mul, mul_neg, lower, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero, neg_zero,
    Real.exp_zero, mul_one, neg_neg]
  ring

end GramLimit.Reflection
