/- SPDX-License-Identifier: Apache-2.0 -/
module
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Probability.Moments.ComplexMGF
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Tactic.Positivity

/-! # Determinacy of nonnegative laws with factorial moment bounds -/

@[expose] public section

namespace GramLimit

open MeasureTheory ProbabilityTheory Complex Set Filter Topology

structure FactorialLaw (μ : Measure ℝ) : Prop where
  support : ∀ᵐ x ∂μ, 0 ≤ x
  finite : ∀ n : ℕ, Integrable (fun x => x ^ n) μ
  bound : ∀ n : ℕ, (∫ x, x ^ n ∂μ) ≤ n.factorial

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure μ] in
theorem FactorialLaw.series (h : FactorialLaw μ) {t : ℝ} (ht : 0 ≤ t) (hu : t < 1) :
    HasSum (fun n : ℕ => t ^ n / n.factorial * ∫ x, x ^ n ∂μ) (mgf id μ t) := by
  let F := fun (n : ℕ) (x : ℝ) => t ^ n / n.factorial * x ^ n
  have hi (n : ℕ) : Integrable (F n) μ := (h.finite n).const_mul _
  have hs : Summable (fun n => ∫ x, ‖F n x‖ ∂μ) := by
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
      (fun n => ?_) (summable_geometric_of_lt_one ht hu)
    have he : (fun x => ‖F n x‖) =ᵐ[μ] F n := by
      filter_upwards [h.support] with x hx
      rw [Real.norm_of_nonneg (show 0 ≤ F n x by unfold F; positivity)]
    rw [integral_congr_ae he]
    unfold F
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (h.bound n) (by positivity :
      0 ≤ t ^ n / n.factorial)).trans_eq (div_mul_cancel₀ _ (by positivity))
  have he (x : ℝ) : ∑' n, F n x = Real.exp (t * x) := by
    rw [Real.exp_eq_exp_ℝ, ← (NormedSpace.expSeries_div_hasSum_exp (t * x)).tsum_eq]
    exact tsum_congr fun n => by simp [F, mul_pow, div_mul_eq_mul_div]
  simpa only [he, F, integral_const_mul, mgf, id_eq] using
    hasSum_integral_of_summable_integral_norm hi hs

theorem FactorialLaw.strip (h : FactorialLaw μ) :
    Iio (1 : ℝ) ⊆ interior (integrableExpSet id μ) := by
  refine interior_maximal (fun t ht => ?_) isOpen_Iio
  change Integrable (fun x : ℝ => Real.exp (t * x)) μ
  rcases le_total t 0 with hn | hp
  · refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
    filter_upwards [h.support] with x hx
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg hn hx
  have hs := h.series hp ht
  have hl := hs.summable.le_tsum 0 (fun n _ =>
    mul_nonneg (by positivity) (integral_nonneg_of_ae (h.support.mono
      fun x hx => pow_nonneg hx n)))
  rw [hs.tsum_eq] at hl
  by_contra hn
  have hz : mgf id μ t = 0 := integral_undef hn
  norm_num [hz] at hl

theorem FactorialLaw.determinate (h : FactorialLaw μ) (g : FactorialLaw ν)
    (he : ∀ n : ℕ, (∫ x, x ^ n ∂μ) = ∫ x, x ^ n ∂ν) : μ = ν := by
  let U := {z : ℂ | z.re < 1}
  have hc : Convex ℝ U := (convex_Iio (1 : ℝ)).linear_preimage reLm
  have hm : AnalyticOnNhd ℂ (complexMGF id μ) U :=
    analyticOnNhd_complexMGF.mono (fun _ hz => h.strip hz)
  have hn : AnalyticOnNhd ℂ (complexMGF id ν) U :=
    analyticOnNhd_complexMGF.mono (fun _ hz => g.strip hz)
  have eq : EqOn (complexMGF id μ) (complexMGF id ν) U := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq hm hn hc.isPreconnected
      (z₀ := ((1/2 : ℝ) : ℂ)) (by norm_num [U]) ?_
    have hr : ∃ᶠ x : ℝ in 𝓝[≠] (1/2 : ℝ), complexMGF id μ x = complexMGF id ν x := by
      refine Eventually.frequently ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        (Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1/2) (by norm_num : (1 : ℝ)/2 < 1))] with t ht
      rw [complexMGF_ofReal, complexMGF_ofReal]
      have hs := h.series ht.1.le ht.2
      simp_rw [he] at hs
      exact congrArg ofReal (hs.unique (g.series ht.1.le ht.2))
    rw [frequently_iff_seq_forall] at hr ⊢
    obtain ⟨xs, hx, hy⟩ := hr
    refine ⟨fun n => xs n, ?_, hy⟩
    rw [tendsto_nhdsWithin_iff] at hx ⊢
    exact ⟨tendsto_ofReal_iff.mpr hx.1, hx.2.mono fun _ hne heq => hne (ofReal_injective heq)⟩
  apply Measure.ext_of_charFun
  funext t
  rw [← complexMGF_id_mul_I, ← complexMGF_id_mul_I]
  exact eq (by simp [U])

end GramLimit

