/- SPDX-License-Identifier: Apache-2.0 -/
module
public import GororobaMath.CayleyDickson.GramSixthMean
public import GororobaMath.CayleyDickson.GramTight
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # A strict-tail upper bound from the six proved sphere moments -/

@[expose] public section
open MeasureTheory Filter Topology GramLimit SphereMoment Set
open scoped Finset
namespace CayleyDickson.Tower

theorem cubic_majorant (x : ℝ) :
    (Ioi (4:ℝ)).indicator (fun _ => (4624:ℝ)) x ≤
      9*x^6 - 54*x^5 + 111*x^4 - 90*x^3 + 25*x^2 := by
  rw [show 9*x^6 - 54*x^5 + 111*x^4 - 90*x^3 + 25*x^2 =
    (3*x^3 - 9*x^2 + 5*x)^2 by ring]
  by_cases hx : 4 < x
  · rw [indicator_of_mem (mem_Ioi.mpr hx)]
    have h : 0 ≤ (x-4) * (3*x^2 + 3*x + 17) :=
      mul_nonneg (by linarith) (by nlinarith)
    have hq : 68 ≤ 3*x^3 - 9*x^2 + 5*x := by linarith
    nlinarith
  rw [indicator_of_notMem (mt mem_Ioi.mp hx)]
  exact sq_nonneg _

theorem finite_upper {n : ℕ} (a : Tower ℝ n) :
    let t := fun k : ℕ => (gram a ^ k).trace / 2^n
    4624 * (gramMeasure a).real (Ioi 4) ≤
      9*t 6 - 54*t 5 + 111*t 4 - 90*t 3 + 25*t 2 := by
  intro t
  have h := integral_mono (μ := gramMeasure a) (gramMeasure_integrable a _)
    (gramMeasure_integrable a _) cubic_majorant
  have i (r : ℝ) (k : ℕ) := (gramMeasure_integrable a (fun x => x^k)).const_mul r
  have j : Integrable (fun x : ℝ => 9*x^6 - 54*x^5) (gramMeasure a) := (i 9 6).sub (i 54 5)
  have l : Integrable (fun x : ℝ => 9*x^6 - 54*x^5 + 111*x^4) (gramMeasure a) := j.add (i 111 4)
  have r : Integrable (fun x : ℝ => 9*x^6 - 54*x^5 + 111*x^4 - 90*x^3) (gramMeasure a) :=
    l.sub (i 90 3)
  rw [integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, mul_comm,
    integral_add r (i 25 2), integral_sub l (i 90 3),
    integral_add j (i 111 4), integral_sub (i 9 6) (i 54 5)] at h
  simpa only [integral_const_mul, gramMeasure_power] using h

theorem eventually_upper {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (v : ∀ n : ℕ, Ω → Surface (Ambient n))
    (law : ∀ n, MeasurePreserving (v n) P (uniformSphere (Ambient n))) :
    ∀ᵐ x ∂P, ∀ᶠ n in atTop,
      (#{i | 4 < (gram_isHermitian (unitOperand n (v n x))).eigenvalues i} : ℝ) / 2 ^ n <
        2886 / 100000 := by
  filter_upwards [trace_concentration v law] with x hx
  let a := fun n => unitOperand n (v n x)
  have lim (k : ℕ) {c : ℝ} (ht : Tendsto (target k) atTop (𝓝 c)) :
      Tendsto (fun n => (gram (a n) ^ k).trace / 2 ^ n) atTop (𝓝 c) := by
    simpa only [Pi.add_apply, sub_add_cancel, zero_add] using (hx k).add ht
  have h6 := (lim 6 Projection.Sixth.sixth_limit).const_mul 9
  have h5 := (lim 5 Projection.Fifth.fifth_limit).const_mul 54
  have h4 := (lim 4 Projection.Fourth.fourth_limit).const_mul 111
  have h3 := (lim 3 Projection.Third.third_limit).const_mul 90
  have h2 := (lim 2 second_limit).const_mul 25
  have h := (((h6.sub h5).add h4).sub h3).add h2
  filter_upwards [h.eventually (gt_mem_nhds (a := (4624:ℝ) * (2886 / 100000)) (by norm_num))]
    with n hn
  rw [← gramMeasure_tail]
  exact lt_of_mul_lt_mul_left (lt_of_le_of_lt (finite_upper (a n)) hn) (by norm_num)

/-- Every weak cluster law inherits the bound, even with mass at four. -/
theorem cluster_upper {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (v : ∀ n : ℕ, Ω → Surface (Ambient n))
    (law : ∀ n, MeasurePreserving (v n) P (uniformSphere (Ambient n))) :
    ∀ᵐ x ∂P, ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ μ : ProbabilityMeasure ℝ,
      Tendsto (fun j => gramLaw (unitOperand (φ j) (v (φ j) x))) atTop (𝓝 μ) →
      (μ : Measure ℝ).real (Ioi 4) ≤ 2886 / 100000 := by
  filter_upwards [eventually_upper v law] with x hx φ hφ μ hw
  have h := (ENNReal.toReal_le_toReal (measure_ne_top (μ : Measure ℝ) (Ioi 4))
    (ENNReal.ofReal_ne_top (r := (2886:ℝ) / 100000))).mpr
    (show (μ : Measure ℝ) (Ioi 4) ≤ ENNReal.ofReal (2886 / 100000) from by
      refine (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hw isOpen_Ioi).trans ?_
      refine (liminf_le_limsup).trans (limsup_le_of_le ?_ ?_)
      · isBoundedDefault
      filter_upwards [hφ.tendsto_atTop.eventually hx] with j hj
      rw [← gramMeasure_tail] at hj
      change gramMeasure (unitOperand (φ j) (v (φ j) x)) (Ioi 4) ≤ _
      simpa only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] using
        ENNReal.ofReal_le_ofReal hj.le)
  simpa only [Measure.real, ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 2886 / 100000)] using h

end CayleyDickson.Tower
