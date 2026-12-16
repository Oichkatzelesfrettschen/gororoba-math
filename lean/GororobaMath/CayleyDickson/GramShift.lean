/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GramPairTail

/-! # Summing the paired radial estimates and passing to the moment series -/

@[expose] public section
open MeasureTheory Filter Topology Set GramLimit
open scoped ENNReal
namespace CayleyDickson.Tower.Projection.AllOrders

/-- The compressed dilation pays one unit of total normalized rank.
The final term accounts for both deleted coordinate sets. -/
theorem pair_budget {ι : Type*} [Fintype ι] (m δ p e : ℝ)
    (hm : 0 < m) (hd : 0 ≤ δ) (hu : δ ≤ 1 / 2) (hp : 0 ≤ p)
    (r c : ι → ℝ) (hr : ∑ i, r i ≤ 1)
    (hc : ∀ i, c i ≤ 8 * δ * Real.sqrt m * r i)
    (energy : e ^ 2 ≤ p / m) (radial : (2 - δ) * p ≤ (∑ i, c i) + e) :
    p + 2/m ≤ 8 * δ * Real.sqrt m + 5/(2*m) := by
  have hsum : ∑ i, c i ≤ 8 * δ * Real.sqrt m := by
    refine (Finset.sum_le_sum (fun i _ => hc i)).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_of_le_one_right (by positivity) hr
  have he : 2*e ≤ p + 1/m := by
    rw [div_eq_mul_one_div p] at energy
    by_contra! h
    nlinarith [sq_nonneg (p-1/m), mul_self_lt_mul_self (by positivity : 0 ≤ p+1/m) h]
  have eq : 5/(2*m) = 2/m + 1/m/2 := by field_simp; ring
  linarith [mul_nonneg (sub_nonneg.mpr hu) hp]

/-- The finite input allows different bounds and different exceptional
sets at every dimension. Its final estimate precedes the rank summation. -/
def PairEstimates : Prop :=
  ∀ (n : ℕ) (δ : ℝ), 0 < δ → δ ≤ 1 / 2 →
    ∃ f : ∀ j, Surface (Ambient j) → ℝ≥0∞, (∀ j, Measurable (f j)) ∧
      (∀ᶠ j in atTop, ∀ᵐ u ∂uniformSphere (Ambient j),
        gramMeasure (unitOperand j u) {x | |2 - Real.sqrt x| < δ} ≤ f j u) ∧
      ∀ᶠ j in atTop, ∃ (k : ℕ) (r c : Fin k → ℝ) (p e : ℝ),
        let m : ℝ := 2^(n+1)
        0 ≤ p ∧ (∑ i, r i) ≤ 1 ∧ (∀ i, c i ≤ 8 * δ * Real.sqrt m * r i) ∧
        e ^ 2 ≤ p / m ∧ (2 - δ) * p ≤ (∑ i, c i) + e ∧
        (∫⁻ u, f j u ∂uniformSphere (Ambient j)) ≤ ENNReal.ofReal (p + 2/m)

theorem mean_of_pairs (bounds : PairEstimates) : MeanCompression := by
  intro n δ hd hu
  obtain ⟨f,hf,hg,h⟩ := bounds n δ hd hu
  refine ⟨f,hf,hg,liminf_le_of_frequently_le' ?_⟩
  apply Eventually.frequently
  filter_upwards [h] with j hj
  obtain ⟨k,r,c,p,e,hp,hr,hc,he,hdil,hfull⟩ := hj
  exact hfull.trans (ENNReal.ofReal_le_ofReal
    (pair_budget (2^(n+1)) δ p e (by positivity) hd.le hu hp r c hr hc he hdil))

theorem tail_of_pairs (bounds : PairEstimates) :
    (limitingLaw : Measure ℝ) {4} = 0 ∧
    ∀ n, |(limitingLaw : Measure ℝ).real (Ioi 4) - momentMass moments n| ≤
      50 * (1/4 : ℝ)^n :=
  tail_of_mean (mean_of_pairs bounds)

theorem series_of_pairs (bounds : PairEstimates) :
    let A := momentMass moments
    Summable (fun n => |A (n+1) - A n|) ∧
    HasSum (fun n => A (n+1) - A n) ((limitingLaw : Measure ℝ).real (Ioi 4) - A 0) :=
  (tail_of_window (limiting_window (mean_of_pairs bounds))).2

/-- A measurable upper estimate on the complementary open ray suffices.
The empirical spectral measure itself need not be a measurable function of the operand. -/
theorem strict_of_complement {x : ℝ} (g : ℝ → ℝ)
    (cont : ContinuousWithinAt g (Ioi x) x)
    (bound : ∀ b > x, ∃ f : ∀ j, Surface (Ambient j) → ℝ≥0∞,
      (∀ j, Measurable (f j)) ∧
      (∀ᶠ j in atTop, ∀ᵐ u ∂uniformSphere (Ambient j),
        gramMeasure (unitOperand j u) (Iio b) ≤ f j u) ∧
      liminf (fun j => ∫⁻ u, f j u ∂uniformSphere (Ambient j)) atTop +
        ENNReal.ofReal (g b) ≤ 1) :
    g x ≤ (limitingLaw : Measure ℝ).real (Ioi x) := by
  refine le_of_tendsto cont ?_
  filter_upwards [self_mem_nhdsWithin] with b hb
  obtain ⟨f,hf,hd,hm⟩ := bound b hb
  have h := (add_le_add (open_bound _ isOpen_Iio f hf hd)
    (le_refl (ENNReal.ofReal (g b)))).trans hm
  have r := ENNReal.toReal_mono ENNReal.one_ne_top h
  rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_one, ← Measure.real, ← compl_Ici,
    probReal_compl_eq_one_sub measurableSet_Ici] at r
  refine le_trans ?_ (measureReal_mono (μ := (limitingLaw : Measure ℝ))
    (Ici_subset_Ioi.mpr hb))
  have he : g b ≤ (ENNReal.ofReal (g b)).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal ENNReal.ofReal_ne_top).mp le_rfl
  linarith

end CayleyDickson.Tower.Projection.AllOrders
