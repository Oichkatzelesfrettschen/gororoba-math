/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# Transfer of the exterior logarithm to the running width

After division by the running power, bounded quadratic errors in the
imaginary determinant and the real energy slope disappear on the logarithmic
scale. Neither error needs to have a limit.
-/

@[expose] public section

open Filter Real Topology

namespace GororobaMath.Cataldo

/-- Scale separating the first logarithm from the analytic quadratic term. -/
noncomputable def logScale (k : ℝ) := k ^ 2 * log k

private theorem scale_limit : Tendsto logScale (𝓝[>] 0) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa only [rpow_natCast, mul_comm] using!
      tendsto_log_mul_rpow_nhdsGT_zero (r := (2 : ℕ)) (by norm_num)
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with k hk hu
    exact mul_ne_zero (pow_ne_zero 2 (ne_of_gt hk)) (log_neg hk hu).ne

/-- The running index shift multiplies log of the scaled frequency.
The factor of two belongs to the difference of the two exponents. -/
noncomputable def carrierLog (ν μ : ℝ → ℝ) (k : ℝ) :=
  2 * (ν k - μ k) * log (k / √3)

/-- The physical substitution changes the logarithmic coefficient by −1/3.
The constant offset of the logarithm disappears in the limit. -/
theorem physical_phase {ν μ : ℝ → ℝ} {γ : ℝ}
    (h : Tendsto (fun k => 2 * (ν k - μ k) / (-(k ^ 2 / 3))) (𝓝[>] 0) (𝓝 γ)) :
    Tendsto (fun k => carrierLog ν μ k / logScale k) (𝓝[>] 0) (𝓝 (-γ / 3)) := by
  have ht := tendsto_log_nhdsGT_zero.inv_tendsto_atBot.const_mul (log (√3))
  have hr := (h.neg.div_const 3).mul (ht.const_sub 1)
  rw [mul_zero, sub_zero, mul_one] at hr
  apply hr.congr'
  filter_upwards [scale_limit.eventually self_mem_nhdsWithin] with k hk
  change k ^ 2 * log k ≠ 0 at hk
  have hk' : k ≠ 0 := by
    intro he
    simp [he] at hk
  have hl : log k ≠ 0 := right_ne_zero_of_mul hk
  change -(2 * (ν k - μ k) / (-(k ^ 2 / 3))) / 3 *
    (1 - log (√3) * (log k)⁻¹) = _
  unfold carrierLog logScale
  rw [log_div hk' (by positivity)]
  field_simp

/-- Exponentiation preserves a first-order logarithmic correction,
including a vanishing correction. -/
theorem exponential_log_limit {a : ℝ} {p : ℝ → ℝ}
    (hp : Tendsto (fun k => p k / logScale k) (𝓝[>] 0) (𝓝 a)) :
    Tendsto (fun k => (exp (p k) - 1) / logScale k) (𝓝[>] 0) (𝓝 a) := by
  have hl : Tendsto logScale (𝓝[>] 0) (𝓝 0) :=
    scale_limit.mono_right nhdsWithin_le_nhds
  have hzero : Tendsto p (𝓝[>] 0) (𝓝 0) := by
    have h := hp.mul hl
    rw [mul_zero] at h
    exact h.congr' ((scale_limit.eventually self_mem_nhdsWithin).mono
      fun _ hk => div_mul_cancel₀ _ hk)
  have hc := (continuousAt_dslope_same.mpr (Real.differentiableAt_exp (x := 0))).tendsto
  rw [dslope_same, Real.deriv_exp, exp_zero] at hc
  have h := hp.mul (hc.comp hzero)
  rw [mul_one] at h
  apply h.congr'
  filter_upwards with k
  have hs := sub_smul_dslope exp 0 (p k)
  rw [sub_zero, smul_eq_mul, exp_zero] at hs
  change p k / logScale k * dslope exp 0 (p k) = _
  rw [← hs]
  ring

private theorem small_error {e : ℝ → ℝ} {B : ℝ}
    (he : ∀ᶠ k in 𝓝[>] (0 : ℝ), |e k| ≤ B) :
    Tendsto (fun k => e k / log k) (𝓝[>] 0) (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have h := (tendsto_log_nhdsGT_zero.inv_tendsto_atBot.norm).const_mul B
  rw [norm_zero, mul_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
  filter_upwards [he] with k hk
  rw [div_eq_mul_inv, norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hk (norm_nonneg _)

/-- The normalized determinant identity allows unrelated bounded errors
on either side. The physical substitution κ² = −k²/3 fixes the sign. -/
theorem width_transfer (R e d p : ℝ → ℝ) (γ slope B : ℝ)
    (hp : Tendsto (fun k => p k / logScale k) (𝓝[>] 0) (𝓝 (-γ / 3)))
    (hb : ∀ᶠ k in 𝓝[>] (0 : ℝ), |e k| ≤ B ∧ |d k| ≤ B)
    (eqn : ∀ᶠ k in 𝓝[>] (0 : ℝ),
      (1 + k ^ 2 * d k) * R k =
        (1 + slope * k) * exp (p k) + k ^ 2 * e k) :
    Tendsto (fun k => (R k - 1 - slope * k) / (k ^ 2 * log k)) (𝓝[>] 0) (𝓝 (-γ / 3)) := by
  have he := small_error (hb.mono fun _ h => h.1)
  have hd := small_error (hb.mono fun _ h => h.2)
  have hl : Tendsto logScale (𝓝[>] 0) (𝓝 0) :=
    scale_limit.mono_right nhdsWithin_le_nhds
  have hk : Tendsto (fun k : ℝ => k) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hlin := (hk.const_mul slope).const_add 1
  rw [mul_zero, add_zero] at hlin
  have hden := (hl.mul hd).const_add 1
  rw [mul_zero, add_zero] at hden
  have num := ((hlin.mul (exponential_log_limit hp)).add he).sub (hlin.mul hd)
  have hlim := num.div hden one_ne_zero
  rw [one_mul, add_zero, mul_zero, sub_zero, div_one] at hlim
  apply hlim.congr'
  filter_upwards [eqn, hden.eventually_ne one_ne_zero,
    scale_limit.eventually self_mem_nhdsWithin] with k h hn hz
  change logScale k ≠ 0 at hz
  change 1 + logScale k * (d k / log k) ≠ 0 at hn
  have hlog : log k ≠ 0 := right_ne_zero_of_mul hz
  have hc (x : ℝ) : logScale k * (x / log k) = k ^ 2 * x := by
    unfold logScale
    field_simp
  rw [hc] at hn
  change ((1 + slope * k) * ((exp (p k) - 1) / logScale k) +
    e k / log k - (1 + slope * k) * (d k / log k)) /
    (1 + logScale k * (d k / log k)) = (R k - 1 - slope * k) / logScale k
  rw [hc, div_eq_div_iff hn hz]
  calc
    _ = (1 + slope * k) * (exp (p k) - 1) +
        logScale k * (e k / log k) - (1 + slope * k) * (logScale k * (d k / log k)) := by
      field_simp
    _ = _ := by
      rw [hc, hc]
      linear_combination -h

/-- Continue the equality of two Cauchy lines to a rotated boundary point.
The cross product avoids division at zeros of individual components. -/
theorem continue_matching {U : Set ℂ} {z₀ z : ℂ} (hu : IsPreconnected U) (h₀ : z₀ ∈ U)
    (hz : z ∈ closure U) {f p g q : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hp : AnalyticOnNhd ℂ p U)
    (hg : AnalyticOnNhd ℂ g U) (hq : AnalyticOnNhd ℂ q U)
    (hmatch : ∃ᶠ t in 𝓝[≠] z₀, f t * q t = p t * g t)
    (hl : ContinuousWithinAt (fun t => f t * q t) U z)
    (hr : ContinuousWithinAt (fun t => p t * g t) U z) :
    f z * q z = p z * g z := by
  have he := (hf.mul hq).eqOn_of_preconnected_of_frequently_eq (hp.mul hg) hu h₀ hmatch
  have := mem_closure_iff_nhdsWithin_neBot.mp hz
  have hlx : Tendsto (fun t => p t * g t) (𝓝[U] z) (𝓝 (f z * q z)) :=
    Tendsto.congr' (eventually_mem_nhdsWithin.mono fun _ h => he h) hl
  exact tendsto_nhds_unique hlx hr

/-- The throat Wronskian and normalized derivative imply a positive width
when the imaginary part of the exterior amplitude is negative. -/
theorem width_sign {S P Q μ F : ℝ} (hμ : 0 < μ)
    (hw : 3 * S * P / 2 = 2 * μ) (hd : 0 < Q / S) (hf : F < 0) :
    0 < -(P * F) / Q := by
  have hp : 0 < S * P := by linarith
  have hs : S ≠ 0 := left_ne_zero_of_mul hp.ne'
  have hq : Q ≠ 0 := left_ne_zero_of_mul (show Q * S⁻¹ ≠ 0 by
    rw [← div_eq_mul_inv]
    exact hd.ne')
  have hsq : 0 < S ^ 2 := sq_pos_of_ne_zero hs
  have hpos := div_pos (mul_pos hp (neg_pos.mpr hf)) (mul_pos hsq hd)
  convert hpos using 1
  field_simp

/-- At a boundary zero, Y is the imaginary energy and W the running power.
The imaginary slope and complex outgoing amplitude may have independent
bounded quadratic errors. The linear term rotates the complex amplitude. -/
theorem boundary_width (Y W d ν μ : ℝ → ℝ) (Q T e : ℝ → ℂ)
    (A : ℂ) (q r γ B : ℝ) (hq : q ≠ 0) (ha : A.im ≠ 0)
    (hν : Tendsto (fun k => 2 * (ν k - μ k) / (-(k ^ 2 / 3))) (𝓝[>] 0) (𝓝 γ))
    (hb : ∀ᶠ k in 𝓝[>] (0 : ℝ), |(e k).im / A.im| ≤ B ∧ |d k / q| ≤ B)
    (hz : ∀ᶠ k in 𝓝[>] (0 : ℝ), W k ≠ 0 ∧ Q k + T k = 0)
    (hs : ∀ᶠ k in 𝓝[>] (0 : ℝ), (Q k).im = Y k * (q + k ^ 2 * d k))
    (ht : ∀ᶠ k in 𝓝[>] (0 : ℝ), T k = (W k : ℂ) *
      ((1 + Complex.I * (r : ℂ) * k) * A * (exp (carrierLog ν μ k) : ℂ) +
        (k : ℂ) ^ 2 * e k)) :
    Tendsto (fun k => (Y k / W k / (-A.im / q) - 1 - (r * A.re / A.im) * k) /
      (k ^ 2 * log k)) (𝓝[>] 0) (𝓝 (-γ / 3)) := by
  apply width_transfer (fun k => Y k / W k / (-A.im / q))
    (fun k => (e k).im / A.im) (fun k => d k / q) (carrierLog ν μ) γ
    (r * A.re / A.im) B (physical_phase hν) hb
  filter_upwards [hz, hs, ht] with k hzero hqk htk
  obtain ⟨hw, h⟩ := hzero
  have hi := congrArg Complex.im h
  rw [Complex.add_im, hqk, htk] at hi
  simp only [Complex.mul_im, Complex.add_im, Complex.zero_im, Complex.ofReal_im,
    Complex.ofReal_re, Complex.mul_re, Complex.add_re, Complex.one_im, Complex.one_re,
    Complex.I_im, Complex.I_re, sq, zero_mul, mul_zero, add_zero, zero_add,
    sub_zero, one_mul] at hi
  field_simp
  linear_combination -hi

end GororobaMath.Cataldo
