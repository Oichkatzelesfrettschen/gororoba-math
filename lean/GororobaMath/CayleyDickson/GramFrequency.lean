/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GramQuaternionTail
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.FunProp

/-! # Radial integral and strict transfer for coupled spectral blocks

The integral starts from the conditional survival formula for a sum of
independent exponential and Gamma variables. The transfer accepts finite
lower bounds that converge from either side at each shifted threshold.
The joint Gaussian law and the finite matrix count remain separate inputs.
-/

@[expose] public section
noncomputable section
namespace GramLimit.Frequency
open MeasureTheory Filter Set Real
open scoped Topology

def e5 (x : ℝ) := 1+x+x^2/2+x^3/6+x^4/24+x^5/120
def prim (x : ℝ) := -exp x * e5 (-x)

theorem deriv_prim (x : ℝ) : HasDerivAt prim (x^5 * exp x / 120) x := by
  have h := (hasDerivAt_id' x).neg
  have p := (((h.const_add 1 |>.add ((h.pow 2).div_const 2)).add
    ((h.pow 3).div_const 6)).add ((h.pow 4).div_const 24)).add
    ((h.pow 5).div_const 120)
  unfold prim e5
  convert (Real.hasDerivAt_exp x).neg.mul p using 1
  simp only [Pi.neg_apply, Pi.pow_apply, even_two, Even.neg_pow, Pi.add_apply, neg_mul,
    Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_neg, mul_one, neg_neg, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, mul_div_cancel_left₀]
  ring

theorem radial_pair (y : ℝ) :
    exp (-y) * e5 y + exp (-(2*y)) * (∫ s in (0:ℝ)..y, s^5 * exp s / 120) =
    exp (-(2*y)) + exp (-y) * (2*y + y^3/3 + y^5/60) := by
  have hi : IntervalIntegrable (fun s : ℝ => s^5 * exp s / 120) MeasureTheory.volume 0 y :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => deriv_prim x) hi]
  unfold prim e5
  have h : exp (-(2*y)) = exp (-y) * exp (-y) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h, Real.exp_zero, Real.exp_neg]
  field_simp
  ring

/-- Charge the interaction of a pair to its two endpoints. -/
theorem charge (a b c : ℝ) (hc : 0 ≤ c) :
    2*c*a*b ≤ c*a^2 + c*b^2 := by
  nlinarith [mul_nonneg hc (sq_nonneg (a-b))]

theorem margin (t T w a : ℝ) (h : t + w < T) (ha : a ≠ 0) :
    t*a^2 < T*a^2 - w*a^2 := by
  nlinarith [mul_lt_mul_of_pos_right h (sq_pos_of_ne_zero ha)]

/-- Closed sets at shifted thresholds give a strict bound even at an atom. -/
theorem transfer {μ : ProbabilityMeasure ℝ} {ν : ℕ → ProbabilityMeasure ℝ}
    (conv : Tendsto ν atTop (𝓝 μ)) {x : ℝ} (f : ℝ → ℝ)
    (hc : ContinuousWithinAt f (Ioi x) x)
    (g : ℝ → ℕ → ℝ)
    (hl : ∀ b > x, Tendsto (g b) atTop (𝓝 (f b)))
    (bound : ∀ b > x, ∀ᶠ n in atTop, g b n ≤ (ν n : Measure ℝ).real (Ioi b)) :
    f x ≤ (μ : Measure ℝ).real (Ioi x) := by
  refine le_of_tendsto hc ?_
  filter_upwards [self_mem_nhdsWithin] with b hb
  have h := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto conv
    (isClosed_Ici (a := b))
  apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp
  refine le_trans ?_ (h.trans (measure_mono (Ici_subset_Ioi.mpr hb)))
  have ht := (ENNReal.tendsto_ofReal (hl b hb))
  rw [← ht.limsup_eq]
  refine limsup_le_limsup ?_
  filter_upwards [bound b hb] with n hn
  exact ((ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mpr hn).trans
    (measure_mono Ioi_subset_Ici_self)

end GramLimit.Frequency
