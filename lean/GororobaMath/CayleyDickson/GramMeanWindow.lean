/- SPDX-License-Identifier: Apache-2.0 -/
module
public import GororobaMath.CayleyDickson.GramAllOrders

/-! # Passing a marginal compression estimate to the limiting Gram law -/

@[expose] public section
open MeasureTheory Filter Topology GramLimit Set
open scoped ENNReal
namespace CayleyDickson.Tower.Projection.AllOrders

theorem sphere_moments (k : ℕ) :
    Tendsto (fun n => ∫ x, (gram (unitOperand n x) ^ k).trace / 2 ^ n
      ∂uniformSphere (Ambient n)) atTop (𝓝 (moments k)) :=
  (target_limit k).choose_spec.congr fun n => (uniform_mean n k).symm

/-- Measurable upper bounds suffice. They may use a different exceptional
set at each dimension. The open set stays fixed while dimension grows. -/
theorem open_bound (G : Set ℝ) (ho : IsOpen G)
    (f : ∀ j, Surface (Ambient j) → ℝ≥0∞) (hf : ∀ j, Measurable (f j))
    (hd : ∀ᶠ j in atTop, ∀ᵐ u ∂uniformSphere (Ambient j),
      gramMeasure (unitOperand j u) G ≤ f j u) :
    (limitingLaw : Measure ℝ) G ≤
      liminf (fun j => ∫⁻ u, f j u ∂uniformSphere (Ambient j)) atTop := by
  let p := fun j => uniformSphere (Ambient j)
  let _ : ∀ j, IsProbabilityMeasure (p j) := sphere_probability
  let P := Measure.infinitePi p
  have he := measurePreserving_eval_infinitePi p
  have hw := empirical_limit (P := P) (fun j => Function.eval j) he
  have h : ∀ᵐ x ∂P, ∀ᶠ j in atTop, gramMeasure (unitOperand j (x j)) G ≤ f j (x j) := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 hd
    have hh : ∀ j, ∀ᵐ x ∂P, N ≤ j → gramMeasure (unitOperand j (x j)) G ≤ f j (x j) := by
      intro j
      by_cases hj : N ≤ j
      · exact ((he j).quasiMeasurePreserving.ae (hN j hj)).mono fun _ ha _ => ha
      exact Eventually.of_forall fun _ ha => (hj ha).elim
    exact (ae_all_iff.mpr hh).mono fun _ hx => eventually_atTop.2 ⟨N, hx⟩
  let g := fun j (x : ∀ i, Surface (Ambient i)) => f j (x j)
  have hg (j : ℕ) : Measurable (g j) := (hf j).comp (he j).measurable
  have eq (j : ℕ) : (∫⁻ x, g j x ∂P) = ∫⁻ u, f j u ∂uniformSphere (Ambient j) :=
    (he j).lintegral_comp (hf j)
  have fatou := lintegral_liminf_le (μ := P) (u := atTop) hg
  simp_rw [eq] at fatou
  refine le_trans ?_ fatou
  have c : (∫⁻ _x, (limitingLaw : Measure ℝ) G ∂P) = (limitingLaw : Measure ℝ) G := by
    simp [P]
  rw [← c]
  apply lintegral_mono_ae
  filter_upwards [hw, h] with x hx hm
  exact (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hx ho).trans
    (liminf_le_liminf hm)

/-- The hypothesis is an expectation estimate, with a lower limit in
dimension. It imposes no samplewise bound on the sequence of spectra. -/
def MeanCompression : Prop :=
  ∀ (n : ℕ) (δ : ℝ), 0 < δ → δ ≤ 1 / 2 →
    ∃ f : ∀ j, Surface (Ambient j) → ℝ≥0∞, (∀ j, Measurable (f j)) ∧
      (∀ᶠ j in atTop, ∀ᵐ u ∂uniformSphere (Ambient j),
        gramMeasure (unitOperand j u) {x | |2 - Real.sqrt x| < δ} ≤ f j u) ∧
      liminf (fun j => ∫⁻ u, f j u ∂uniformSphere (Ambient j)) atTop ≤
        ENNReal.ofReal (8 * δ * Real.sqrt (2 ^ (n + 1)) + 5 / (2 * 2 ^ (n + 1)))

theorem limiting_window (h : MeanCompression) : Window (limitingLaw : Measure ℝ) := by
  apply windowOfCompression (laws := fun _ => limitingLaw) tendsto_const_nhds
  intro n δ hp hu
  obtain ⟨f, hf, hd, hb⟩ := h n δ hp hu
  apply Eventually.of_forall
  intro _
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact (open_bound _ (isOpen_lt (by fun_prop) continuous_const) f hf hd).trans hb

end CayleyDickson.Tower.Projection.AllOrders
