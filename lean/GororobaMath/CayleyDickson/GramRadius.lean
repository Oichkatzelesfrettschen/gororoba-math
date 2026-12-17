/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GramScore
public import GororobaMath.CayleyDickson.GramConcentration
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # The radius of independent Gaussian vectors of doubling dimension

One probability space carries an independent standard Gaussian vector of
dimension `2 ^ j` for every `j`. The squared radius over the dimension
has mean square error `2 / 2 ^ j`, a summable sequence, so the radius over the
square root of the dimension tends to one almost surely.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace GramLimit

/-- Independent standard Gaussian vectors of dimension `2 ^ j`, one for each `j`. -/
def gaussLaw : Measure (∀ j : ℕ, Fin (2 ^ j) → ℝ) :=
  Measure.infinitePi (fun j => Measure.pi (fun _ : Fin (2 ^ j) => gaussianReal 0 1))

instance : IsProbabilityMeasure gaussLaw := by
  unfold gaussLaw
  infer_instance

theorem gaussLaw_eval (j : ℕ) :
    MeasurePreserving (fun ω : ∀ j, Fin (2 ^ j) → ℝ => ω j) gaussLaw
      (Measure.pi fun _ : Fin (2 ^ j) => gaussianReal 0 1) :=
  measurePreserving_eval_infinitePi _ j

/-- The squared radius over the dimension has mean square error `2 / 2 ^ j`. -/
theorem radius_sq_error (j : ℕ) :
    Integrable (fun ω : ∀ j, Fin (2 ^ j) → ℝ =>
      ((∑ i, (ω j i) ^ 2) / 2 ^ j - 1) ^ 2) gaussLaw ∧
    ∫ ω, ((∑ i, (ω j i) ^ 2) / 2 ^ j - 1) ^ 2 ∂gaussLaw = 2 * (1 / 2) ^ j := by
  let μ := Measure.pi fun _ : Fin (2 ^ j) => gaussianReal 0 1
  let s : (Fin (2 ^ j) → ℝ) → ℝ := fun z => (∑ i, (z i) ^ 2) - 2 ^ j
  have hd : (0 : ℝ) < 2 ^ j := by positivity
  have hv : ∫ z, s z ^ 2 ∂μ = 2 * 2 ^ j := by
    have h := score_second (ι := Fin (2 ^ j))
    simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at h
    exact h
  have hs : Integrable (fun z => s z ^ 2) μ :=
    Integrable.of_integral_ne_zero (by rw [hv]; positivity)
  let g : (Fin (2 ^ j) → ℝ) → ℝ := fun z => s z ^ 2 / (2 ^ j) ^ 2
  have hg : Integrable g μ := hs.div_const _
  have hfun : (fun ω : ∀ j, Fin (2 ^ j) → ℝ => ((∑ i, (ω j i) ^ 2) / 2 ^ j - 1) ^ 2) =
      fun ω => g (ω j) := by
    funext ω
    simp only [g, s]
    field_simp
  rw [hfun]
  have e := gaussLaw_eval j
  refine ⟨e.integrable_comp_of_integrable hg, ?_⟩
  have hm := integral_map e.measurable.aemeasurable (f := g)
    (by rw [e.map_eq]; exact hg.aestronglyMeasurable)
  rw [e.map_eq] at hm
  rw [← hm, integral_div, hv, one_div_pow]
  field_simp

/-- The radius over the square root of the dimension tends to one almost surely. -/
theorem radius_tendsto : ∀ᵐ ω ∂gaussLaw,
    Tendsto (fun j => ‖(WithLp.toLp 2 (ω j) : EuclideanSpace ℝ (Fin (2 ^ j)))‖ /
      Real.sqrt (2 ^ j)) atTop (𝓝 1) := by
  have h := concentrate gaussLaw (fun j ω => (∑ i, (ω j i) ^ 2) / 2 ^ j) (fun _ => 1) 2
    (fun j => (radius_sq_error j).1) (fun j => (radius_sq_error j).2.le)
  filter_upwards [h] with ω hω
  have hq : Tendsto (fun j => (∑ i, (ω j i) ^ 2) / (2 : ℝ) ^ j) atTop (𝓝 1) := by
    simpa using hω.add_const 1
  have hs := hq.sqrt
  rw [Real.sqrt_one] at hs
  refine hs.congr fun j => ?_
  rw [EuclideanSpace.norm_eq, Real.sqrt_div' _ (by positivity : (0 : ℝ) ≤ 2 ^ j)]
  simp only [Real.norm_eq_abs, sq_abs]

end GramLimit
end
