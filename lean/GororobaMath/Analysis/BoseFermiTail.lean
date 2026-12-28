/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Bose and Fermi tails as single-mode occupation numbers

Convention. `z > 0` is an energy in units of the temperature, a mode holds
`i` quanta of energy `i z`, and the weight of `i` quanta is `exp (-(i z))`.
Unlimited occupation (powers `x ^ i`, every `i ≥ 0`) gives the partition
function `1 / (1 - exp (-z))`; occupation at most one (exterior powers,
`i ∈ {0, 1}`) gives `1 + exp (-z)`. The mean occupation is minus the
derivative of the logarithm of the partition function.

Source: OpenAI, *Simultaneous adelic comparison and arithmetic tensor
geometry* (December 14, 2026), `build/main.tex`: the capacity bound
`d log sum_i e^{-is/d}` (lines 5236-5241), the tail `b_1(s)` and the measure
with tail `1/(e^z-1)` (lines 5773-5790), and the pointer to the exterior
power tail `1/(e^z+1)` at line 5790. Definition `def:bose` (lines 5796-5803)
projects onto the plane a vector of `ℝ^3` with uniform direction and length
density `t e^{-t}`; `projection_tail_integral` is the integral behind the
tail `e^{-y}` of each summand.

So the capacity bound with spacing `s / d` is `d` times the logarithm of the
Bose partition function, and its tail `b_1` is that logarithm; no claim is
made here about the sector theorem `thm:F6` or about the measure itself.
-/

@[expose] public section

open Real Filter Topology

namespace BoseFermiTail

/-- The Bose occupation as a geometric sum: `∑_{m ≥ 1} e^{-m z} = 1/(e^z - 1)`
(source line 5781). -/
theorem bose_tsum {z : ℝ} (hz : 0 < z) :
    ∑' m : ℕ, exp (-(((m : ℝ) + 1) * z)) = 1 / (exp z - 1) := by
  have hr0 : 0 ≤ exp (-z) := (exp_pos _).le
  have hr1 : exp (-z) < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr hz)
  have hterm : ∀ m : ℕ, exp (-(((m : ℝ) + 1) * z)) = exp (-z) * exp (-z) ^ m := by
    intro m
    rw [← exp_natCast_mul, ← exp_add]
    congr 1
    ring
  simp_rw [hterm]
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
  have hez : 1 < exp z := one_lt_exp_iff.mpr hz
  rw [exp_neg]
  field_simp

/-- The Fermi occupation as an alternating geometric sum:
`∑_{m ≥ 0} (-1)^m e^{-(m+1) z} = 1/(e^z + 1)`. -/
theorem fermi_tsum {z : ℝ} (hz : 0 < z) :
    ∑' m : ℕ, (-1) ^ m * exp (-(((m : ℝ) + 1) * z)) = 1 / (exp z + 1) := by
  have hr1 : ‖-exp (-z)‖ < 1 := by
    rw [norm_neg, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact exp_lt_one_iff.mpr (neg_lt_zero.mpr hz)
  have hterm : ∀ m : ℕ,
      (-1) ^ m * exp (-(((m : ℝ) + 1) * z)) = exp (-z) * (-exp (-z)) ^ m := by
    intro m
    rw [neg_pow (exp (-z)), ← exp_natCast_mul,
      show exp (-z) * ((-1) ^ m * exp (↑m * -z)) = (-1) ^ m * (exp (-z) * exp (↑m * -z)) by ring,
      ← exp_add]
    congr 2
    ring
  simp_rw [hterm]
  rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hr1, exp_neg]
  have h1 : exp z + 1 ≠ 0 := by positivity
  field_simp
  rw [sub_neg_eq_add, div_self h1]

/-- Mean Bose occupation from the partition function: the logarithm of
`1 / (1 - e^{-z})`, which is `b_1(z)` of the source, has derivative
`-1/(e^z - 1)` at `z > 0`. -/
theorem hasDerivAt_bose_logPartition {z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun x => -log (1 - exp (-x))) (-(1 / (exp z - 1))) z := by
  have hlt : exp (-z) < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr hz)
  have hne : 1 - exp (-z) ≠ 0 := by linarith
  have hd : HasDerivAt (fun x => 1 - exp (-x)) (exp (-z)) z := by
    simpa using ((hasDerivAt_neg z).exp).const_sub 1
  convert (hd.log hne).neg using 1
  have hez : 1 < exp z := one_lt_exp_iff.mpr hz
  have hsub : exp z - 1 ≠ 0 := by linarith
  rw [exp_neg]
  field_simp

/-- Mean Fermi occupation from the partition function: the logarithm of
`1 + e^{-z}` has derivative `-1/(e^z + 1)`. -/
theorem hasDerivAt_fermi_logPartition (z : ℝ) :
    HasDerivAt (fun x => log (1 + exp (-x))) (-(1 / (exp z + 1))) z := by
  have hne : 1 + exp (-z) ≠ 0 := by positivity
  have hd : HasDerivAt (fun x => 1 + exp (-x)) (-exp (-z)) z := by
    simpa using ((hasDerivAt_neg z).exp).const_add 1
  convert hd.log hne using 1
  have hpos : 0 < exp z + 1 := by positivity
  rw [exp_neg]
  field_simp

/-- The capacity bound of the source, `d log ∑_{i ≥ 0} e^{-i s / d}`, is
`d` times the Bose log partition function at `s / d` (source lines
5236-5241). -/
theorem capacity_eq_logPartition {s d : ℝ} (hs : 0 < s) (hd : 0 < d) :
    d * log (∑' i : ℕ, exp (-((i : ℝ) * (s / d)))) = d * -log (1 - exp (-(s / d))) := by
  have hpos : 0 < s / d := div_pos hs hd
  have hr0 : 0 ≤ exp (-(s / d)) := (exp_pos _).le
  have hr1 : exp (-(s / d)) < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr hpos)
  have hterm : ∀ i : ℕ, exp (-((i : ℝ) * (s / d))) = exp (-(s / d)) ^ i := by
    intro i
    rw [← exp_natCast_mul]
    congr 1
    ring
  simp_rw [hterm]
  rw [tsum_geometric_of_lt_one hr0 hr1, log_inv]

/-- The antiderivative behind each summand of the Bose measure. For a unit
vector `w`, the projection of the source's vector on `w` is `T U` with `T` of
density `t e^{-t}` and `U` uniform on `[-1, 1]`, and
`P(T U > y) = (1/2) ∫_y^∞ y (1 + v) e^{-v} / v^2 dv`. On `[y, Y]` the
integral is `e^{-y} - y e^{-Y} / Y`, which tends to `e^{-y}`. -/
theorem projection_tail_integral {y Y : ℝ} (hy : 0 < y) (hyY : y ≤ Y) :
    ∫ v in y..Y, y * ((1 + v) * exp (-v) / v ^ 2) = exp (-y) - y * exp (-Y) / Y := by
  have hpos : ∀ v ∈ Set.uIcc y Y, 0 < v := by
    intro v hv
    rw [Set.uIcc_of_le hyY] at hv
    exact lt_of_lt_of_le hy hv.1
  have hderiv : ∀ v ∈ Set.uIcc y Y,
      HasDerivAt (fun x => -(y * exp (-x) / x)) (y * ((1 + v) * exp (-v) / v ^ 2)) v := by
    intro v hv
    have hv0 : v ≠ 0 := (hpos v hv).ne'
    have h1 : HasDerivAt (fun x => y * exp (-x)) (y * -exp (-v)) v := by
      simpa using (((hasDerivAt_neg v).exp).const_mul y)
    convert ((h1.div (hasDerivAt_id' v) hv0).neg) using 1
    field_simp
    ring
  have hcont : ContinuousOn (fun v => y * ((1 + v) * exp (-v) / v ^ 2)) (Set.uIcc y Y) := by
    refine ContinuousOn.mul continuousOn_const (ContinuousOn.div ?_ ?_ ?_)
    · fun_prop
    · fun_prop
    · intro v hv
      exact pow_ne_zero 2 (hpos v hv).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)]
  field_simp
  ring

/-- The improper integral: as `Y → ∞` the integral on `[y, Y]` tends to
`e^{-y}`, the tail `2 P(T U > y)` of each summand of the Bose measure. -/
theorem projection_tail_limit {y : ℝ} (hy : 0 < y) :
    Tendsto (fun Y => ∫ v in y..Y, y * ((1 + v) * exp (-v) / v ^ 2)) atTop
      (𝓝 (exp (-y))) := by
  have h3 : Tendsto (fun Y : ℝ => exp (-Y) * Y⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_exp_neg_atTop_nhds_zero.mul tendsto_inv_atTop_zero
  have h4 := (tendsto_const_nhds : Tendsto (fun _ : ℝ => exp (-y)) atTop (𝓝 (exp (-y)))).sub
    (h3.const_mul y)
  rw [mul_zero, sub_zero] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_ge_atTop y] with Y hY
  rw [projection_tail_integral hy hY]
  ring

end BoseFermiTail
