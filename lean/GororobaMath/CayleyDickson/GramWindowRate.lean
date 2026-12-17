/- SPDX-License-Identifier: Apache-2.0 -/
module
public import GororobaMath.CayleyDickson.GramShift

/-! # Refined dyadic scale and closed singular window rate for `limitingLaw` -/

@[expose] public section
namespace CayleyDickson.Tower.Projection.AllOrders
open MeasureTheory Set GramLimit Filter Topology
open scoped ENNReal

theorem balancedScale (r : ℝ) (hr : 0 < r) (hu : r ≤ 1 / 2) :
    ∃ n : ℕ, 4 * (101 * r / 100) * Real.sqrt (2 ^ (n + 1)) + 5 / (2 * 2 ^ (n + 1)) ≤
      7 * r ^ (2 / 3 : ℝ) := by
  let t := r ^ (1 / 3 : ℝ)
  have ht : 0 < t := by unfold t; positivity
  have h2 : t ^ 2 = r ^ (2 / 3 : ℝ) := by
    unfold t
    rw [← Real.rpow_mul_natCast hr.le]
    norm_num
  have h3 : t ^ 3 = r := by
    unfold t
    rw [← Real.rpow_mul_natCast hr.le]
    norm_num
  have hs : t ≤ 1 := Real.rpow_le_one hr.le (by linarith) (by norm_num)
  obtain ⟨n, hl, hh⟩ := exists_nat_pow_near
    (one_le_inv₀ (by positivity : 0 < t ^ 2) |>.mpr (by nlinarith)) (by norm_num : (1 : ℝ) < 2)
  refine ⟨n, ?_⟩
  let m := (2 : ℝ) ^ (n + 1)
  have hm : 0 < m := by unfold m; positivity
  have hlow : 1 < m * t ^ 2 := (inv_lt_iff_one_lt_mul₀ (by positivity : 0 < t ^ 2)).mp hh
  have hhigh : m * t ^ 2 ≤ 2 := by
    rw [← one_div] at hl
    have h := (le_div_iff₀ (by positivity : 0 < t ^ 2)).mp hl
    unfold m
    rw [pow_succ]
    nlinarith
  let z := t * Real.sqrt m
  have hz_pos : 0 < z := by unfold z; positivity
  have hz2 : z ^ 2 = m * t ^ 2 := by
    dsimp [z]
    rw [mul_pow, Real.sq_sqrt hm.le, mul_comm]
  have hz_lo : 1 ≤ z := by nlinarith [hz2, hlow, hz_pos]
  have hz_hi : z ≤ 71 / 50 := by nlinarith [hz2, hhigh, hz_pos]
  have hpoly : 5 / 2 ≤ (7 - 101 / 25 * z) * z ^ 2 := by
    have hprod : 0 ≤ (101 / 25 * z + 3471 / 1250) * (z - 1) * (71 / 50 - z) := by
      have ha : 0 ≤ 101 / 25 * z + 3471 / 1250 := by linarith
      have hb : 0 ≤ z - 1 := by linarith
      have hc : 0 ≤ 71 / 50 - z := by linarith
      positivity
    linarith only [hprod, hz_hi]
  rw [← h2, ← h3]
  change 4 * (101 * t ^ 3 / 100) * Real.sqrt m + 5 / (2 * m) ≤ 7 * t ^ 2
  have hmul : (4 * (101 * t ^ 3 / 100) * Real.sqrt m + 5 / (2 * m)) * m ≤ (7 * t ^ 2) * m := by
    have h1 : (4 * (101 * t ^ 3 / 100) * Real.sqrt m + 5 / (2 * m)) * m =
        101 / 25 * z ^ 3 + 5 / 2 := by
      have h5 : 5 / (2 * m) * m = 5 / 2 := by
        rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hm.ne']
      have hz3 : z ^ 3 = m * t ^ 3 * Real.sqrt m := by
        calc z ^ 3 = z * z ^ 2 := by ring
          _ = (t * Real.sqrt m) * (m * t ^ 2) := by rw [hz2]
          _ = m * t ^ 3 * Real.sqrt m := by ring
      rw [add_mul, h5, hz3]
      ring
    have h2' : (7 * t ^ 2) * m = 7 * z ^ 2 := by
      rw [hz2]
      ring
    rw [h1, h2']
    linarith only [hpoly]
  exact le_of_mul_le_mul_right hmul hm

/-- The Gaussian majorant may depend on the entire coupling. Almost sure
eventual domination allows a random radius that tends to one. -/
theorem coupled_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (u : ∀ j, Ω → Surface (Ambient j))
    (law : ∀ j, MeasurePreserving (u j) P (uniformSphere (Ambient j)))
    (W : Set ℝ) (ho : IsOpen W) (m δ : ℝ) (hm : 0 < m) (hd : 0 < δ)
    (N : ℕ → ℝ) (hN : ∀ j, 0 < N j)
    (G : ℕ → Ω → ℝ) (hg : ∀ j, Measurable (G j))
    (hi : ∀ j, Integrable (G j) P) (hn : ∀ j, 0 ≤ᵐ[P] G j)
    (dom : ∀ᵐ ω ∂P, ∀ᶠ j in atTop,
      (gramMeasure (unitOperand j (u j ω)) : Measure ℝ) W ≤
        ENNReal.ofReal (G j ω / N j + 2/m))
    (mean : ∀ᶠ j in atTop, ∫ ω, G j ω ∂P ≤ 4 * δ * Real.sqrt m * N j + N j / m / 2) :
    (limitingLaw : Measure ℝ).real W ≤ 4 * δ * Real.sqrt m + 5 / (2*m) := by
  have hpos : 0 ≤ 4 * δ * Real.sqrt m + 5 / (2 * m) := by positivity
  rw [← ENNReal.ofReal_le_ofReal_iff hpos, Measure.real,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]
  let f : ℕ → Ω → ℝ≥0∞ := fun j ω => ENNReal.ofReal (G j ω / N j + 2 / m)
  have hf : ∀ j, Measurable (f j) := fun j =>
    ENNReal.measurable_ofReal.comp (((hg j).div_const (N j)).add_const (2 / m))
  have hw := empirical_limit (P := P) u law
  have fatou := lintegral_liminf_le (μ := P) (u := atTop) hf
  have hle : (limitingLaw : Measure ℝ) W ≤ liminf (fun j => ∫⁻ ω, f j ω ∂P) atTop := by
    refine le_trans ?_ fatou
    have hc : (∫⁻ _ω, (limitingLaw : Measure ℝ) W ∂P) = (limitingLaw : Measure ℝ) W := by
      simp
    rw [← hc]
    apply lintegral_mono_ae
    filter_upwards [hw, dom] with ω hω hdom
    exact (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hω ho).trans
      (liminf_le_liminf hdom)
  refine hle.trans (liminf_le_of_frequently_le' ?_)
  apply Eventually.frequently
  filter_upwards [mean] with j hmean
  have hfi : Integrable (fun ω => G j ω / N j + 2 / m) P :=
    ((hi j).div_const (N j)).add (integrable_const (2 / m))
  have hnn : 0 ≤ᵐ[P] fun ω => G j ω / N j + 2 / m := by
    filter_upwards [hn j] with ω hω
    change 0 ≤ G j ω at hω
    exact add_nonneg (div_nonneg hω (hN j).le) (by positivity)
  change (∫⁻ ω, ENNReal.ofReal (G j ω / N j + 2 / m) ∂P) ≤ _
  rw [← ofReal_integral_eq_lintegral_ofReal hfi hnn]
  apply ENNReal.ofReal_le_ofReal
  have hint : ∫ ω, (G j ω / N j + 2 / m) ∂P = (∫ ω, G j ω ∂P) / N j + 2 / m := by
    rw [integral_add ((hi j).div_const (N j)) (integrable_const (2 / m)), integral_div]
    simp
  rw [hint]
  have hdiv : (∫ ω, G j ω ∂P) / N j ≤ (4 * δ * Real.sqrt m * N j + N j / m / 2) / N j :=
    div_le_div_of_nonneg_right hmean (hN j).le
  have hcalc : (4 * δ * Real.sqrt m * N j + N j / m / 2) / N j + 2 / m =
      4 * δ * Real.sqrt m + 5 / (2 * m) := by
    have hNj := hN j
    field_simp
    ring
  linarith

/-- The inner radius leaves space for radial normalization and a continuous
cutoff before the outer radius. Only the comparison and mean are eventual. -/
def CoupledCompression {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (u : ∀ j, Ω → Surface (Ambient j)) : Prop :=
  ∀ (n : ℕ) (ρ δ : ℝ), 0 < ρ → ρ < δ → δ ≤ 1 / 2 →
    ∃ (N : ℕ → ℝ) (G : ℕ → Ω → ℝ),
      (∀ j, 0 < N j) ∧ (∀ j, Measurable (G j)) ∧
      (∀ j, Integrable (G j) P) ∧ (∀ j, 0 ≤ᵐ[P] G j) ∧
      (∀ᵐ ω ∂P, ∀ᶠ j in atTop,
        gramMeasure (unitOperand j (u j ω)) {x | |2 - Real.sqrt x| < ρ} ≤
          ENNReal.ofReal (G j ω / N j + 2 / 2^(n+1))) ∧
      (∀ᶠ j in atTop, ∫ ω, G j ω ∂P ≤
        4 * δ * Real.sqrt (2^(n+1)) * N j + N j / 2^(n+1) / 2)

theorem closed_window_of_open_bound
    (hopen : ∀ (n : ℕ) (ρ δ : ℝ), 0 < ρ → ρ < δ → δ ≤ 1 / 2 →
      (limitingLaw : Measure ℝ).real {x | |2 - Real.sqrt x| < ρ} ≤
        4 * δ * Real.sqrt (2 ^ (n + 1)) + 5 / (2 * 2 ^ (n + 1)))
    (r : ℝ) (hr : 0 < r) :
    (limitingLaw : Measure ℝ).real {x | |2 - Real.sqrt x| ≤ r} ≤ 7 * r ^ (2 / 3 : ℝ) := by
  by_cases h : 1 / 4 ≤ r
  · refine (measureReal_mono (subset_univ _)).trans ?_
    rw [probReal_univ]
    have h1 : (1 / 4 : ℝ) ^ (2 / 3 : ℝ) ≤ r ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) h (by norm_num)
    have h2 : (1 / 4 : ℝ) ≤ (1 / 4 : ℝ) ^ (2 / 3 : ℝ) := by
      have he := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 4)
        (by norm_num : (1 / 4 : ℝ) ≤ 1) (by norm_num : (2 / 3 : ℝ) ≤ 1)
      rwa [Real.rpow_one] at he
    linarith
  obtain ⟨n, hn⟩ := balancedScale r hr (by linarith)
  have hs : {x : ℝ | |2 - Real.sqrt x| ≤ r} ⊆ {x : ℝ | |2 - Real.sqrt x| < 201 * r / 200} :=
    fun _ hx => lt_of_le_of_lt hx (by linarith : r < 201 * r / 200)
  exact (measureReal_mono hs).trans
    ((hopen n (201 * r / 200) (101 * r / 100) (by linarith) (by linarith) (by linarith)).trans hn)

theorem coupled_window {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {u : ∀ j, Ω → Surface (Ambient j)}
    (law : ∀ j, MeasurePreserving (u j) P (uniformSphere (Ambient j)))
    (h : CoupledCompression P u) (r : ℝ) (hr : 0 < r) :
    (limitingLaw : Measure ℝ).real {x | |2 - Real.sqrt x| ≤ r} ≤ 7 * r ^ (2 / 3 : ℝ) := by
  refine closed_window_of_open_bound ?_ r hr
  intro n ρ δ hp hw hu
  obtain ⟨N,G,hN,hg,hi,hn,dom,mean⟩ := h n ρ δ hp hw hu
  exact coupled_bound u law _ (isOpen_lt (by fun_prop) continuous_const) (2^(n+1)) δ
    (by positivity) (hp.trans hw) N hN G hg hi hn dom mean

theorem sharp_rate
    (mass : ∀ r : ℝ, 0 < r →
      (limitingLaw : Measure ℝ).real {x | |2 - Real.sqrt x| ≤ r} ≤ 7 * r ^ (2 / 3 : ℝ))
    (n : ℕ) :
    |(limitingLaw : Measure ℝ).real (Ioi 4) - momentMass moments n| ≤ 23 * (1 / 4 : ℝ) ^ n := by
  have h : partialMass (limitingLaw : Measure ℝ) n = momentMass moments n := by
    rw [← show (fun i : ℕ => ∫ x : ℝ, x ^ i ∂(limitingLaw : Measure ℝ)) = moments from
      funext represents.moment]
    exact readoutOfMoments represents.support represents.finite _ _ (by positivity)
  have hi := kernelIntegrable (μ := (limitingLaw : Measure ℝ)) kernelEstimate
  have hj := taperedOfError kernelEstimate n (pairing_error n).1
  have hpair := approxErrorOfRate n (pairing_error n).2 (hi n) hj
  have hsmooth := smooth_error kernelEstimate 7 mass n (hi n)
  have hpow : (1 / 8 : ℝ) ^ n ≤ (1 / 4 : ℝ) ^ n := by
    gcongr
    norm_num
  rw [← h]
  calc
    |(limitingLaw : Measure ℝ).real (Ioi 4) - partialMass (limitingLaw : Measure ℝ) n|
        ≤ |(limitingLaw : Measure ℝ).real (Ioi 4) - smoothMass (limitingLaw : Measure ℝ) n| +
          |smoothMass (limitingLaw : Measure ℝ) n - partialMass (limitingLaw : Measure ℝ) n| :=
      abs_sub_le _ _ _
    _ ≤ (1 / 2 * (1 / 8 : ℝ) ^ n + 3 * 7 * (1 / 4 : ℝ) ^ n) + (1 / 4 : ℝ) ^ n :=
      add_le_add hsmooth hpair
    _ ≤ 23 * (1 / 4 : ℝ) ^ n := by linarith [show (0 : ℝ) ≤ (1 / 4 : ℝ)^n by positivity]

theorem coupled_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {u : ∀ j, Ω → Surface (Ambient j)}
    (law : ∀ j, MeasurePreserving (u j) P (uniformSphere (Ambient j)))
    (h : CoupledCompression P u) :
    (limitingLaw : Measure ℝ) {4} = 0 ∧
    ∀ n, |(limitingLaw : Measure ℝ).real (Ioi 4) - momentMass moments n| ≤
      23 * (1/4 : ℝ)^n := by
  have mass := coupled_window law h
  have hw : Window (limitingLaw : Measure ℝ) := by
    intro r hr _
    exact (mass r hr).trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  exact ⟨hw.noAtom, sharp_rate mass⟩

/-- Absolute coefficient weights propagate per-moment input uncertainty. -/
noncomputable def propagatedError (err : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ j ∈ Finset.range (8 * (8 ^ n) ^ 2),
    |sineWeight (8 ^ n) j| *
      ∑ m ∈ Finset.range (2 * j + 2), |pairWeight (2 * j + 1) m| * err (m / 2)) / Real.pi

theorem abs_seriesTerm_sub_le (a b err : ℕ → ℝ) (t : ℝ) (j : ℕ)
    (h : ∀ m < 2 * j + 2, |a (m / 2) - b (m / 2)| ≤ err (m / 2)) :
    |seriesTerm a t j - seriesTerm b t j| ≤
      |sineWeight t j| *
        ∑ m ∈ Finset.range (2 * j + 2), |pairWeight (2 * j + 1) m| * err (m / 2) := by
  unfold seriesTerm
  rw [← mul_sub, abs_mul, ← Finset.sum_sub_distrib]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc
    |∑ m ∈ Finset.range (2 * j + 2),
        (pairWeight (2 * j + 1) m * a (m / 2) - pairWeight (2 * j + 1) m * b (m / 2))|
      ≤ ∑ m ∈ Finset.range (2 * j + 2),
          |pairWeight (2 * j + 1) m * a (m / 2) - pairWeight (2 * j + 1) m * b (m / 2)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ Finset.range (2 * j + 2), |pairWeight (2 * j + 1) m| * err (m / 2) := by
        refine Finset.sum_le_sum fun m hm => ?_
        rw [← mul_sub, abs_mul]
        exact mul_le_mul_of_nonneg_left (h m (Finset.mem_range.mp hm)) (abs_nonneg _)

theorem abs_momentMass_sub_le (a err : ℕ → ℝ) (n : ℕ)
    (h : ∀ k < 8 * (8 ^ n) ^ 2, |a k - moments k| ≤ err k) :
    |momentMass a n - momentMass moments n| ≤ propagatedError err n := by
  unfold momentMass propagatedError
  have hsub :
      (1 - (∑ j ∈ Finset.range (8 * (8 ^ n) ^ 2), seriesTerm a (8 ^ n) j) / Real.pi) -
        (1 - (∑ j ∈ Finset.range (8 * (8 ^ n) ^ 2), seriesTerm moments (8 ^ n) j) / Real.pi) =
      -((∑ j ∈ Finset.range (8 * (8 ^ n) ^ 2),
          (seriesTerm a (8 ^ n) j - seriesTerm moments (8 ^ n) j)) / Real.pi) := by
    rw [Finset.sum_sub_distrib]
    ring
  rw [hsub, abs_neg, abs_div, abs_of_pos Real.pi_pos]
  refine div_le_div_of_nonneg_right ?_ Real.pi_pos.le
  calc
    |∑ j ∈ Finset.range (8 * (8 ^ n) ^ 2),
        (seriesTerm a (8 ^ n) j - seriesTerm moments (8 ^ n) j)|
      ≤ ∑ j ∈ Finset.range (8 * (8 ^ n) ^ 2),
          |seriesTerm a (8 ^ n) j - seriesTerm moments (8 ^ n) j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range (8 * (8 ^ n) ^ 2),
          |sineWeight (8 ^ n) j| *
            ∑ m ∈ Finset.range (2 * j + 2), |pairWeight (2 * j + 1) m| * err (m / 2) := by
        refine Finset.sum_le_sum fun j hj => ?_
        refine abs_seriesTerm_sub_le a moments err (8 ^ n) j fun m hm => ?_
        have hj' : j < 8 * (8 ^ n) ^ 2 := Finset.mem_range.mp hj
        exact h (m / 2) (by omega)

theorem total_error_bound
    (mass : ∀ r : ℝ, 0 < r →
      (limitingLaw : Measure ℝ).real {x | |2 - Real.sqrt x| ≤ r} ≤ 7 * r ^ (2 / 3 : ℝ))
    (a err : ℕ → ℝ) (n : ℕ) (y rounding : ℝ)
    (h_err : ∀ k < 8 * (8 ^ n) ^ 2, |a k - moments k| ≤ err k)
    (h_round : |y - momentMass a n| ≤ rounding) :
    |(limitingLaw : Measure ℝ).real (Ioi 4) - y| ≤
      23 * (1 / 4 : ℝ) ^ n + propagatedError err n + rounding := by
  have h1 : |(limitingLaw : Measure ℝ).real (Ioi 4) - momentMass moments n| ≤
      23 * (1 / 4 : ℝ) ^ n :=
    sharp_rate mass n
  have h2 : |momentMass moments n - momentMass a n| ≤ propagatedError err n := by
    rw [abs_sub_comm]
    exact abs_momentMass_sub_le a err n h_err
  have h3 : |momentMass a n - y| ≤ rounding := by
    rw [abs_sub_comm]
    exact h_round
  exact (abs_sub_le _ (momentMass a n) _).trans
    (add_le_add ((abs_sub_le _ (momentMass moments n) _).trans (add_le_add h1 h2)) h3)

end CayleyDickson.Tower.Projection.AllOrders
