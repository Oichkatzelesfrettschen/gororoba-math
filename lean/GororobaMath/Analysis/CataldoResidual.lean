/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.Analysis.CataldoPotential

/-!
# Uniform exterior residual

Factoring out the inverse square leaves a function of κ and t = κ/y
continuous at (0,0). For y ≥ a > 0 the same neighborhood controls the
whole ray. This also supplies the removable value at zero frequency.
-/

@[expose] public section

open Filter Topology

namespace GororobaMath.Cataldo

/-- The numerator of the residual after factoring out 1/y².
The second term accounts for the translated Coulomb pole. -/
noncomputable def residualCore (C h κ t : ℂ) :=
  translatedTail C h t 0 + indicialBase C - (4 / 3) * h * κ ^ 2 * pole h t -
    (2 / 3 * κ + (2 / 3 * κ) ^ 2)

/-- The removable extension used by the compactified carrier equation. -/
noncomputable def carrierResidual (C h κ : ℂ) (y : ℝ) :=
  residualCore C h κ (κ / y) / (y : ℂ) ^ 2

/-- The compact expression agrees with the physical quotient wherever
the frequency, radius and three static denominators are regular. -/
theorem residual_equation (C h κ x : ℂ) (y : ℝ) (hk : κ ≠ 0) (hy : 0 < y)
    (hx : x = y / κ + h) (h₀ : x ≠ 0) (h₁ : x + 1 ≠ 0) (h₂ : 3 * x + 4 ≠ 0) :
    carrierResidual C h κ y =
      1 + 4 / 3 * κ / ((y : ℂ) + h * κ) +
      exteriorNumerator C 1 x / (576 * (x + 1) ^ 2 * (3 * x + 4) ^ 2 * x ^ 2) / κ ^ 2 -
      (1 + 4 / 3 * κ / y + (2 / 3 * κ + (2 / 3 * κ) ^ 2) / (y : ℂ) ^ 2) := by
  have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hx' : x * (κ / y) = 1 + h * (κ / y) := by rw [hx]; field_simp
  have he := translated_equation C h (κ / y) 0 x (div_ne_zero hk hy') hx' h₀ h₁ h₂
  have hd : (y : ℂ) + h * κ ≠ 0 := by
    rw [show (y : ℂ) + h * κ = x * κ by rw [hx]; field_simp]
    exact mul_ne_zero h₀ hk
  have hp : pole h (κ / y) = (y : ℂ) / (y + h * κ) := by
    unfold pole
    rw [show 1 + h * (κ / y) = (y + h * κ) / y by field_simp, inv_div]
  unfold carrierResidual residualCore
  rw [he, hp]
  simp only [zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero]
  generalize exteriorNumerator C 1 x = N
  generalize 3 * x + 4 = z at h₂ ⊢
  generalize hw : (y : ℂ) + h * κ = w at hd ⊢
  field_simp
  rw [← hw]
  ring

theorem residual_limit (C h : ℂ) :
    Tendsto (fun p : ℂ × ℂ => residualCore C h p.1 p.2) (𝓝 0) (𝓝 (indicialBase C)) := by
  have hc : ContinuousAt (fun p : ℂ × ℂ => residualCore C h p.1 p.2) 0 := by
    unfold residualCore translatedTail exteriorNumerator pole
    fun_prop (disch := simp)
  simpa [translated_origin, residualCore] using hc.tendsto

/-- One frequency neighborhood gives one integrable majorant for all
y ≥ a, including κ = 0, and the real exponent condition of solve_carrier. -/
theorem residual_bound (C h : ℂ) (a : ℝ) (ha : 0 < a) :
    ∀ᶠ κ : ℂ in 𝓝 0, (-(4 / 3 : ℂ) * κ).re ≤ a ∧
      ∀ y ≥ a, ‖carrierResidual C h κ y‖ ≤ (‖indicialBase C‖ + 1) / y ^ 2 := by
  have hb : ∀ᶠ p : ℂ × ℂ in 𝓝 0, ‖residualCore C h p.1 p.2‖ < ‖indicialBase C‖ + 1 :=
    (residual_limit C h).norm.eventually (gt_mem_nhds (by linarith))
  obtain ⟨δ, hd, hδ⟩ := Metric.eventually_nhds_iff.mp hb
  have small (r : ℝ) (hr : 0 < r) : ∀ᶠ κ : ℂ in 𝓝 0, ‖κ‖ < r :=
    continuous_norm.continuousAt.eventually (gt_mem_nhds (by simpa))
  have hc : Continuous (fun κ : ℂ => (-(4 / 3 : ℂ) * κ).re) := by fun_prop
  have hc' : ∀ᶠ κ : ℂ in 𝓝 0, (-(4 / 3 : ℂ) * κ).re < a :=
    hc.continuousAt.eventually (gt_mem_nhds (by simpa))
  filter_upwards [small δ hd, small (δ * a) (mul_pos hd ha), hc'] with κ hk hka hkc
  refine ⟨hkc.le, fun y hy => ?_⟩
  have hy' := ha.trans_le hy
  have hh : dist (κ, κ / (y : ℂ)) (0 : ℂ × ℂ) < δ := by
    rw [dist_zero_right, Prod.norm_def, max_lt_iff, norm_div, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hy']
    exact ⟨hk, (div_lt_iff₀ hy').mpr (hka.trans_le (mul_le_mul_of_nonneg_left hy hd.le))⟩
  rw [carrierResidual, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy']
  exact div_le_div_of_nonneg_right (hδ hh).le (sq_nonneg _)

private theorem avoid_pole (d : ℂ) (a : ℝ) (ha : 0 < a) :
    ∀ᶠ κ : ℂ in 𝓝 0, κ ≠ 0 → ∀ y ≥ a, (y : ℂ) / κ + d ≠ 0 := by
  have hc : Continuous (fun κ => ‖d * κ‖) := by fun_prop
  have small : ∀ᶠ κ : ℂ in 𝓝 0, ‖d * κ‖ < a :=
    hc.continuousAt.eventually (gt_mem_nhds (by simpa))
  filter_upwards [small] with κ hκ hk y hy eq
  have E : d * κ = -(y : ℂ) := by
    rw [show d = -((y : ℂ) / κ) by linear_combination eq]
    field_simp
  rw [E, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ha.trans_le hy)] at hκ
  exact (not_lt_of_ge hy) hκ

/-- The same frequency neighborhood excludes every pole on the entire
ray and bounds the residual of the original rational equation. -/
theorem physical_residual (C h : ℂ) (a : ℝ) (ha : 0 < a) :
    ∀ᶠ κ : ℂ in 𝓝 0, (-(4 / 3 : ℂ) * κ).re ≤ a ∧
      ∀ y ≥ a, ‖carrierResidual C h κ y‖ ≤ (‖indicialBase C‖ + 1) / y ^ 2 ∧
        (κ ≠ 0 →
          let x := (y : ℂ) / κ + h
          x ≠ 0 ∧ x + 1 ≠ 0 ∧ 3 * x + 4 ≠ 0 ∧
          carrierResidual C h κ y =
            1 + 4 / 3 * κ / ((y : ℂ) + h * κ) +
            exteriorNumerator C 1 x / (576 * (x + 1) ^ 2 * (3 * x + 4) ^ 2 * x ^ 2) / κ ^ 2 -
            (1 + 4 / 3 * κ / y + (2 / 3 * κ + (2 / 3 * κ) ^ 2) / (y : ℂ) ^ 2)) := by
  filter_upwards [residual_bound C h a ha, avoid_pole h a ha, avoid_pole (h + 1) a ha,
    avoid_pole (h + 4 / 3) a ha] with κ hb p q r
  refine ⟨hb.1, fun y hy => ⟨hb.2 y hy, fun hk => ?_⟩⟩
  have h₀ := p hk y hy
  have h₁ : (y : ℂ) / κ + h + 1 ≠ 0 := by rw [add_assoc]; exact q hk y hy
  have h₂ : 3 * ((y : ℂ) / κ + h) + 4 ≠ 0 := by
    intro e
    apply r hk y hy
    linear_combination e / 3
  exact ⟨h₀, h₁, h₂, residual_equation C h κ _ y hk (ha.trans_le hy) rfl h₀ h₁ h₂⟩

end GororobaMath.Cataldo
