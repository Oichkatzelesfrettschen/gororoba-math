/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Function.L2Space

/-! # Centered Gaussian integration by parts for the radial derivative -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace GramLimit

private abbrev density := gaussianPDFReal 0 1

private theorem weighted {g : ℝ → ℝ} (hg : Integrable g (gaussianReal 0 1)) :
    Integrable (fun x => density x * g x) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)] at hg
  simpa [density, smul_eq_mul] using hg

private theorem score (x : ℝ) :
    HasDerivAt (fun t => density t * t) (density x * (1 - x ^ 2)) x := by
  have h : HasDerivAt (fun t : ℝ => -(t ^ 2) / 2) (-x) x := by
    convert (((hasDerivAt_id' x).pow 2).neg.div_const 2) using 1
    ring
  have e : density = fun t : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t^2) / 2) := by
    ext t
    simp [density, gaussianPDFReal]
  rw [e]
  convert (h.exp.const_mul (Real.sqrt (2 * Real.pi))⁻¹).mul (hasDerivAt_id' x) using 1
  ring

theorem radial_coordinate (f g : ℝ → ℝ) (h : ∀ x, HasDerivAt f (g x) x)
    (hg : Measurable g) {C D : ℝ} (hf : ∀ x, ‖f x‖ ≤ C) (hd : ∀ x, ‖g x‖ ≤ D) :
    ∫ x, x * g x ∂gaussianReal 0 1 =
      ∫ x, (x ^ 2 - 1) * f x ∂gaussianReal 0 1 := by
  have hx : MemLp id 2 (gaussianReal 0 1) := memLp_id_gaussianReal' _ (by simp)
  have xi : Integrable id (gaussianReal 0 1) := hx.integrable (by norm_num)
  have fc : Continuous f := continuous_iff_continuousAt.mpr fun x => (h x).continuousAt
  have b := fc.aestronglyMeasurable (μ := gaussianReal 0 1)
  have a := weighted (xi.mul_bdd hg.aestronglyMeasurable (Filter.Eventually.of_forall hd))
  have c := weighted (xi.mul_bdd b (Filter.Eventually.of_forall hf))
  have d := weighted (((integrable_const (1 : ℝ)).sub hx.integrable_sq).mul_bdd b
    (Filter.Eventually.of_forall hf))
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  have e := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u' := fun x => density x * (1 - x^2)) (v' := g)
    (fun x _ => score x) (fun x _ => h x)
    (by simpa [Pi.mul_def, mul_assoc] using a)
    (by simpa [Pi.mul_def, mul_assoc] using d)
    (by simpa [Pi.mul_def, mul_assoc] using c)
  rw [← integral_neg] at e
  simp only [smul_eq_mul]
  have swap (a : ℝ) : -(density a * (1 - a ^ 2) * f a) = density a * ((a ^ 2 - 1) * f a) := by ring
  simp_rw [swap] at e
  simpa only [density, mul_assoc] using e

end GramLimit
end
