/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Real.Sqrt

/-!
# Almost sure concentration along the doubling tower

Use normalized traces indexed by the level n, so the dimension is 2^n.
The squared error bound is an input. The dimensions may share randomness.
-/

@[expose] public section

namespace GramLimit

open MeasureTheory Filter Topology
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A summable sequence of nonnegative integrals gives pointwise summability
almost everywhere. This step uses Tonelli rather than independence. -/
theorem summable_ae (P : Measure Ω) (f : ℕ → Ω → ℝ)
    (hi : ∀ n, Integrable (f n) P) (hn : ∀ n x, 0 ≤ f n x)
    (hs : Summable fun n => ∫ x, f n x ∂P) :
    ∀ᵐ x ∂P, Summable fun n => f n x := by
  have hm (n : ℕ) : AEMeasurable (fun x => ENNReal.ofReal (f n x)) P :=
    (hi n).aemeasurable.ennreal_ofReal
  have hfin : (∫⁻ x, ∑' n, ENNReal.ofReal (f n x) ∂P) ≠ ∞ := by
    rw [lintegral_tsum hm]
    have eq (n : ℕ) : (∫⁻ x, ENNReal.ofReal (f n x) ∂P) =
        ENNReal.ofReal (∫ x, f n x ∂P) :=
      (ofReal_integral_eq_lintegral_ofReal (hi n) (ae_of_all P (hn n))).symm
    simp only [eq]
    exact hs.tsum_ofReal_ne_top
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hm) hfin] with x hx
  simpa only [ENNReal.toReal_ofReal (hn _ x)] using ENNReal.summable_toReal hx.ne

/-- Squared errors of order one over dimension vanish almost surely. -/
theorem concentrate (P : Measure Ω) (X : ℕ → Ω → ℝ) (a : ℕ → ℝ) (C : ℝ)
    (hi : ∀ n, Integrable (fun x => (X n x - a n) ^ 2) P)
    (hv : ∀ n, (∫ x, (X n x - a n) ^ 2 ∂P) ≤ C * (1 / 2) ^ n) :
    ∀ᵐ x ∂P, Tendsto (fun n => X n x - a n) atTop (𝓝 0) := by
  have h := (summable_geometric_of_lt_one (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (by norm_num)).mul_left C
  have hs := h.of_nonneg_of_le (fun n => integral_nonneg (fun x => sq_nonneg (X n x - a n))) hv
  filter_upwards [summable_ae P _ hi (fun _ _ => sq_nonneg _) hs] with x hx
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [Real.dist_eq, sub_zero, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using
    hx.tendsto_atTop_zero.sqrt

end GramLimit
