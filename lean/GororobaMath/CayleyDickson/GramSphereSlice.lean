/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GramQuaternionTail
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! # The six-coordinate radial polynomial and its limit -/

@[expose] public section
noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace GramLimit.Reflection

/-- Survival polynomial of Beta(3,a), used only on the unit interval. -/
def survival (a : ℕ) (u : ℝ) :=
  (1 - u) ^ a * (1 + a * u + a * (a + 1 : ℝ) * u ^ 2 / 2)

def density (k : ℕ) (u : ℝ) :=
  ((k : ℝ) + 1) * (k + 2) * (k + 3) / 2 * u ^ 2 * (1 - u) ^ k

theorem survival_deriv (k : ℕ) (u : ℝ) :
    HasDerivAt (survival (k + 1)) (-density k u) u := by
  have h := hasDerivAt_id' u
  have g := ((h.const_sub 1).pow (k+1)).mul
    (((h.const_mul (↑(k+1 : ℕ) : ℝ)).const_add 1).add
      (((h.pow 2).const_mul ((↑(k+1 : ℕ) : ℝ) * (↑(k+1 : ℕ) + 1 : ℝ))).div_const 2))
  unfold survival density
  convert g using 1
  all_goals (simp only [Pi.add_apply, Pi.pow_apply, Nat.cast_add, Nat.cast_one,
    Nat.add_sub_cancel, pow_succ, pow_zero, one_mul, mul_one]; ring)

theorem beta_integral (k : ℕ) (u : ℝ) :
    (∫ x in u..1, density k x) = survival (k+1) u := by
  have hi : IntervalIntegrable (density k) volume u 1 := by
    apply Continuous.intervalIntegrable
    unfold density
    fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => (survival_deriv k x).neg) (by simpa only [neg_neg] using hi)
  simpa only [Pi.neg_apply, neg_neg, show survival (k + 1) 1 = 0 by
    rw [survival, sub_self, zero_pow (Nat.succ_ne_zero k), zero_mul],
    neg_zero, zero_sub] using h

/-- Algebraic extension of the upper tail. The probability interpretation requires
0 ≤ b and n ≥ 4, where n is half the real dimension. -/
def sliceTail (b : ℝ) (n : ℕ) :=
  if 4*b/n < 1 then survival (n-3) (4*b/n) else 0

/-- In the probability domain the cutoff clips the integral at its upper endpoint. -/
theorem slice_integral (b : ℝ) (k : ℕ) :
    sliceTail b (k+4) =
      ∫ x in min (4*b/((k+4 : ℕ) : ℝ)) 1..1, density k x := by
  unfold sliceTail
  split
  next h =>
    rw [min_eq_left h.le, beta_integral, show k+4-3 = k+1 by omega]
  next h =>
    rw [min_eq_right (le_of_not_gt h), intervalIntegral.integral_same]

theorem slice_limit (b : ℝ) :
    Tendsto (sliceTail b) atTop (𝓝 (4 * lower b)) := by
  have hu : Tendsto (fun n : ℕ => 4*b/(n : ℝ)) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop _
  have hb := (tendsto_const_nhds (x := (1 : ℝ))).sub hu
  have hh := (Real.tendsto_one_add_div_pow_exp (-(4*b))).div (hb.pow 3) (by norm_num)
  have ha := (tendsto_const_nhds (x := 4*b)).sub (hu.const_mul 3)
  have hc := (tendsto_const_nhds (x := (1 : ℝ))).add ha
  have h := hh.mul (hc.add ((ha.mul (ha.add hu)).div_const 2))
  have e : Real.exp (-(4*b)) / (1-0)^3 *
      (1+(4*b-3*0)+(4*b-3*0)*(4*b-3*0+0)/2) = 4 * lower b := by
    unfold lower
    rw [neg_mul]
    ring
  rw [← e]
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 3, hu.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))]
    with n hn hlt
  change 4*b/(n:ℝ) < 1 at hlt
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hx : 1 - 4*b/(n:ℝ) ≠ 0 := (sub_pos.mpr hlt).ne'
  simp only [Pi.div_apply,
    sliceTail, ite_eq_left hlt, survival, neg_div, ← sub_eq_add_neg, Nat.cast_sub hn,
    Nat.cast_ofNat]
  rw [show (1-4*b/(n:ℝ))^n = (1-4*b/(n:ℝ))^(n-3) * (1-4*b/(n:ℝ))^3 by
    rw [← pow_add, Nat.sub_add_cancel hn], mul_div_cancel_right₀ _ (pow_ne_zero 3 hx)]
  field_simp

end GramLimit.Reflection
