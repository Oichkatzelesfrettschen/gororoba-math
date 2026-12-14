/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.Schwarz

/-!
# Scalar tests for analytic operators

The first Schwarz estimate bounds a scalar difference quotient. Applying
the same estimate to its removable extension controls the error uniformly
over a norming family. Completeness gives the derivative in norm.
-/

@[expose] public section

open Filter Topology Metric Set Complex

namespace GororobaMath.Cataldo

private theorem slope_error {F : ℂ → ℂ} {a z : ℂ} {r M : ℝ} (hr : 0 < r)
    (hd : DifferentiableOn ℂ F (ball a r)) (hu : ∀ w ∈ ball a r, ‖F w‖ ≤ M)
    (hz : dist z a < r) (hne : z ≠ a) :
    dist (slope F a z) (dslope F a a) ≤ 2 * (2 * M / r) / r * dist z a := by
  have centered {g : ℂ → ℂ} {B : ℝ} (hb : ∀ w ∈ ball a r, ‖g w‖ ≤ B) :
      MapsTo g (ball a r) (closedBall (g a) (2*B)) := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hb _ hw) (hb _ (mem_ball_self hr)))
  have d := (Complex.differentiableOn_dslope (ball_mem_nhds a hr)).mpr hd
  have b := centered (g := dslope F a)
    (fun _ hw => Complex.norm_dslope_le_div_of_mapsTo_ball hd (centered hu) hw)
  rw [← dslope_of_ne _ hne]
  exact Complex.dist_le_div_mul_dist_of_mapsTo_ball d b hz

theorem analytic_norming {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (L : ι → E →L[ℂ] ℂ)
    (norming : ∀ u : E, ∀ C : ℝ, 0 ≤ C → (∀ i, ‖L i u‖ ≤ C) → ‖u‖ ≤ C)
    {T : ℂ → E} {c : ℂ} {M : ℝ} (hm : 0 ≤ M)
    (h : ∀ᶠ z in 𝓝 c, ∀ i, DifferentiableAt ℂ (fun w => L i (T w)) z ∧
      ‖L i (T z)‖ ≤ M) : AnalyticAt ℂ T c := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  filter_upwards [eventually_eventually_nhds.mpr h] with a ha
  obtain ⟨r, hr, hs⟩ := Metric.eventually_nhds_iff.mp ha
  let K := 2 * (2 * M / r) / r
  have hk : 0 ≤ K := by unfold K; positivity
  have bound (i : ι) (z : ℂ) (hz : dist z a < r) (hne : z ≠ a) :
      dist (L i (slope T a z)) (dslope (fun w => L i (T w)) a a) ≤ K * dist z a := by
    let F := fun w => L i (T w)
    have hd : DifferentiableOn ℂ F (ball a r) :=
      fun w hw => (hs hw i).1.differentiableWithinAt
    have eq : L i (slope T a z) = slope F a z := by simp [slope_def_module, F]
    rw [eq]
    exact slope_error hr hd (fun w hw => (hs hw i).2) hz hne
  have hc : Cauchy (map (slope T a) (𝓝[≠] a)) := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance, fun ε he => ?_⟩
    have l : ∀ᶠ z in 𝓝 a, K * dist z a < ε / 2 :=
      (show ContinuousAt (fun z => K * dist z a) a by fun_prop).eventually
        (gt_mem_nhds (by simpa using half_pos he))
    let U := {z | dist z a < r ∧ K * dist z a < ε / 2 ∧ z ≠ a}
    have hu : U ∈ 𝓝[≠] a := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds a hr),
        l.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hl hn using ⟨hz, hl, hn⟩
    refine ⟨slope T a '' U, image_mem_map hu, ?_⟩
    rintro _ ⟨z, ⟨hz, hz', hn⟩, rfl⟩ _ ⟨w, ⟨hw, hw', hm'⟩, rfl⟩
    rw [dist_eq_norm]
    apply lt_of_le_of_lt _ (show K * dist z a + K * dist w a < ε by linarith)
    apply norming _ _ (by positivity)
    intro i
    rw [map_sub, ← dist_eq_norm]
    exact (dist_triangle_right _ _ _).trans (add_le_add (bound i z hz hn) (bound i w hw hm'))
  obtain ⟨d, hd⟩ := CompleteSpace.complete hc
  exact (hasDerivAt_iff_tendsto_slope.mpr
    (show Tendsto (slope T a) (𝓝[≠] a) (𝓝 d) from hd)).differentiableAt

theorem analytic_operator {X : Type} [TopologicalSpace X] [CompactSpace X]
    {T : ℂ → C(X, ℂ) →L[ℂ] C(X, ℂ)} {c : ℂ} {M : ℝ} (hm : 0 ≤ M)
    (h : ∀ᶠ z in 𝓝 c, ∀ f x, DifferentiableAt ℂ (fun w => T w f x) z ∧
      ‖T z f x‖ ≤ M * ‖f‖) : AnalyticAt ℂ T c := by
  let I := {f : C(X, ℂ) // ‖f‖ = 1} × X
  let L := fun i : I => (ContinuousMap.evalCLM ℂ (M := ℂ) i.2).comp
    (ContinuousLinearMap.apply ℂ C(X, ℂ) i.1.val)
  apply analytic_norming L _ hm
  · filter_upwards [h] with z hz i
    obtain ⟨d, b⟩ := hz i.1.val i.2
    rw [i.1.property, mul_one] at b
    exact ⟨d, b⟩
  · intro u B hb he
    apply ContinuousLinearMap.opNorm_le_of_unit_norm hb
    intro f hf
    exact (ContinuousMap.norm_le _ hb).mpr fun x => he (⟨f, hf⟩, x)
open MeasureTheory

theorem integral_diff {α : Type} [MeasurableSpace α] {μ : Measure α}
    {F : ℂ → α → ℂ} {B : α → ℝ} {a : ℂ} {r : ℝ} (hr : 0 < r)
    (hb : Integrable B μ) (hm : ∀ w ∈ ball a r, AEStronglyMeasurable (F w) μ)
    (hd : ∀ᵐ x ∂μ, ∀ w ∈ ball a r, DifferentiableAt ℂ (fun z => F z x) w ∧ ‖F w x‖ ≤ B x) :
    DifferentiableAt ℂ (fun z => ∫ x, F z x ∂μ) a := by
  let S := fun z x => slope (fun w => F w x) a z
  let d := fun x => deriv (fun w => F w x) a
  have ha := mem_ball_self (x := a) hr
  have he : ∀ᶠ z in 𝓝[≠] a, z ∈ ball a r ∧ z ≠ a :=
    Eventually.and (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds a hr)) self_mem_nhdsWithin
  have hi (z) (hz : z ∈ ball a r) : Integrable (F z) μ :=
    hb.mono' (hm z hz) (hd.mono fun x hx => (hx z hz).2)
  have hi' (z) (hz : z ∈ ball a r) : Integrable (S z) μ := by
    simpa only [S, slope_def_module] using!
      (((hi z hz).sub (hi a ha)).smul ((z-a)⁻¹))
  have hlim : Tendsto (fun z => ∫ x, S z x ∂μ) (𝓝[≠] a) (𝓝 (∫ x, d x ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => 2 * B x / r)
    · exact he.mono fun z hz => (hi' z hz.1).aestronglyMeasurable
    · filter_upwards [he] with z hz
      filter_upwards [hd] with x hx
      have h : DifferentiableOn ℂ (fun w => F w x) (ball a r) :=
        fun w hw => (hx w hw).1.differentiableWithinAt
      unfold S
      rw [← dslope_of_ne _ hz.2]
      apply Complex.norm_dslope_le_div_of_mapsTo_ball h _ hz.1
      intro w hw
      rw [mem_closedBall, dist_eq_norm, two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (hx w hw).2 (hx a ha).2)
    · exact (hb.const_mul 2).div_const r
    · exact hd.mono fun x hx => hasDerivAt_iff_tendsto_slope.mp (hx a ha).1.hasDerivAt
  apply HasDerivAt.differentiableAt (f' := ∫ x, d x ∂μ)
  rw [hasDerivAt_iff_tendsto_slope]
  apply hlim.congr'
  filter_upwards [he] with z hz
  simp only [S, slope_def_module, integral_smul, integral_sub (hi z hz.1) (hi a ha)]

end GororobaMath.Cataldo
