/- SPDX-License-Identifier: Apache-2.0 -/
module
public import GororobaMath.CayleyDickson.GramApproximation

/-! # A triangular taper improves the integrated sine error by a factor of 2k+1. -/

@[expose] public section
namespace GramLimit
open MeasureTheory Set Filter

theorem taperedRemainderBound (k : ℕ) (hk : 0 < k) (t y : ℝ) (ht : 0 < t) :
    |remainder k t y| ≤ t^(2*k) * |y|^(2*k) /
      (((2*k).factorial : ℝ) * (2*k) * (2*k+1)) := by
  let a := |y|^(2*k) / ((2*k).factorial : ℝ)
  let g (u : ℝ) := a * ((1-u/t)*u^(2*k-1))
  have hc : Continuous g := by unfold g; fun_prop
  unfold remainder
  calc
    _ ≤ ∫ u in Ioc (0 : ℝ) t, |(1-u/t) * (Real.sin (u*y) - sinePoly k (u*y)) / u| :=
      abs_integral_le_integral_abs
    _ ≤ ∫ u in Ioc (0 : ℝ) t, g u := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
        (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hp := hu.1
      have hl : 0 ≤ 1-u/t := sub_nonneg.mpr ((div_le_one ht).mpr hu.2)
      rw [abs_div, abs_mul, abs_of_nonneg hl, abs_of_pos hp, div_le_iff₀ hp]
      refine (mul_le_mul_of_nonneg_left (sineError k hk (u*y)) hl).trans_eq ?_
      unfold g a
      rw [abs_mul, abs_of_pos hp, mul_pow, mul_assoc, mul_assoc (1-u/t),
        ← pow_succ, show 2*k-1+1=2*k by omega]
      ring
    _ = _ := by
      have hi (j : ℕ) : IntegrableOn (fun u : ℝ => u^j) (Ioc 0 t) :=
        (continuous_id.pow j).integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have h (u : ℝ) : (1-u/t)*u^(2*k-1) = u^(2*k-1) - u^(2*k)/t := by
        conv_rhs => rhs; lhs; rw [show 2*k=2*k-1+1 by omega, pow_succ]
        ring
      unfold g a
      simp_rw [h]
      rw [integral_const_mul, integral_sub (hi _) ((hi _).div_const t), integral_div,
        ← intervalIntegral.integral_of_le ht.le, ← intervalIntegral.integral_of_le ht.le,
        integral_pow, integral_pow, zero_pow (Nat.succ_ne_zero _), zero_pow (Nat.succ_ne_zero _),
        sub_zero, sub_zero, pow_succ t (2*k), show 2*k-1+1=2*k by omega]
      rw [← Nat.cast_add_one, show 2*k-1+1=2*k by omega]
      push_cast
      field_simp
      ring

end GramLimit
