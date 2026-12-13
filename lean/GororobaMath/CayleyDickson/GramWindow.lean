/- SPDX-License-Identifier: Apache-2.0 -/
module
public import GororobaMath.CayleyDickson.GramKernel
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # Passing dyadic compression estimates to a closed singular window -/

@[expose] public section
namespace GramLimit
open MeasureTheory Set Filter Topology

theorem dyadicScale (r : ℝ) (hr : 0 < r) (hu : r ≤ 1 / 2) :
    ∃ n : ℕ, 8 * (17 * r / 16) * Real.sqrt (2 ^ (n + 1)) + 5 / (2 * 2 ^ (n + 1)) ≤
      16 * r ^ (2 / 3 : ℝ) := by
  let t := r ^ (1/3 : ℝ)
  have ht : 0 < t := by unfold t; positivity
  have h2 : t^2 = r ^ (2 / 3 : ℝ) := by
    unfold t
    rw [← Real.rpow_mul_natCast hr.le]
    norm_num
  have h3 : t^3 = r := by
    unfold t
    rw [← Real.rpow_mul_natCast hr.le]
    norm_num
  have hs : t ≤ 1 := Real.rpow_le_one hr.le (by linarith) (by norm_num)
  obtain ⟨n, hl, hh⟩ := exists_nat_pow_near
    (one_le_inv₀ (by positivity : 0 < t^2) |>.mpr (by nlinarith)) (by norm_num : (1:ℝ) < 2)
  refine ⟨n, ?_⟩
  let m := (2:ℝ)^(n+1)
  have hm : 0 < m := by unfold m; positivity
  have hlow : 1 < m*t^2 := (inv_lt_iff_one_lt_mul₀ (by positivity : 0 < t^2)).mp hh
  have hhigh : m*t^2 ≤ 2 := by
    rw [← one_div] at hl
    have h := (le_div_iff₀ (by positivity : 0 < t^2)).mp hl
    unfold m
    rw [pow_succ]
    nlinarith
  have hsqrt : t * Real.sqrt m ≤ 3/2 := by
    have he : (t * Real.sqrt m)^2 ≤ 2 := by
      rw [mul_pow, Real.sq_sqrt hm.le, mul_comm]
      exact hhigh
    nlinarith
  have hb : 5/(2*m) ≤ 5/2*t^2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  rw [← h2, ← h3]
  change 8 * (17*t^3/16) * Real.sqrt m + 5/(2*m) ≤ 16*t^2
  nlinarith [mul_le_mul_of_nonneg_left hsqrt (sq_nonneg t)]

theorem windowOfCompression {μ : ProbabilityMeasure ℝ} {laws : ℕ → ProbabilityMeasure ℝ}
    (hlim : Tendsto laws atTop (𝓝 μ))
    (bound : ∀ (n : ℕ) (δ : ℝ), 0 < δ → δ ≤ 1 / 2 → ∀ᶠ j in atTop,
      (laws j : Measure ℝ).real {x | |2 - Real.sqrt x| < δ} ≤
        8 * δ * Real.sqrt (2 ^ (n + 1)) + 5 / (2 * 2 ^ (n + 1))) :
    Window (μ : Measure ℝ) := by
  intro r hr hu
  by_cases h : 1/4 ≤ r
  · refine (measureReal_mono (subset_univ _)).trans ?_
    rw [probReal_univ]
    have he := Real.rpow_le_rpow_of_exponent_ge hr (by linarith : r ≤ 1)
      (by norm_num : (2 / 3 : ℝ) ≤ 1)
    rw [Real.rpow_one] at he
    linarith
  obtain ⟨n, hn⟩ := dyadicScale r hr hu
  let G := {x : ℝ | |2 - Real.sqrt x| < 17 * r / 16}
  have ho : IsOpen G := isOpen_lt (by fun_prop) continuous_const
  have hs : {x : ℝ | |2 - Real.sqrt x| ≤ r} ⊆ G :=
    fun _ hx => lt_of_le_of_lt hx (by linarith : r < 17 * r / 16)
  refine (measureReal_mono hs).trans ?_
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  refine (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim ho).trans ?_
  refine (liminf_le_limsup).trans (limsup_le_of_le ?_ ?_)
  · isBoundedDefault
  filter_upwards [bound n (17 * r / 16) (by positivity) (by linarith)] with j hj
  simpa only [G, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    using ENNReal.ofReal_le_ofReal (hj.trans hn)

theorem Window.strictTailLimit {μ : ProbabilityMeasure ℝ} {laws : ℕ → ProbabilityMeasure ℝ}
    (w : Window (μ : Measure ℝ)) (h : Tendsto laws atTop (𝓝 μ)) :
    Tendsto (fun j => (laws j : Measure ℝ).real (Ioi 4)) atTop
      (𝓝 ((μ : Measure ℝ).real (Ioi 4))) := by
  have hn : (μ : Measure ℝ) (frontier (Ioi 4)) = 0 := by
    rw [frontier_Ioi]
    exact w.noAtom
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h hn)

end GramLimit
