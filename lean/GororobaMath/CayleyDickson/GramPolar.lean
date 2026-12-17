/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GramVariance
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! # The direction of a standard Gaussian vector

A density that depends on the norm alone factors through the polar
homeomorphism `homeomorphUnitSphereProd`. The direction then carries a
constant multiple of `volume.toSphere`, and total mass one fixes the
constant. At the origin the direction takes a chosen unit vector; the
origin has Lebesgue measure zero.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Metric Set
open scoped ENNReal
namespace GramLimit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The coordinate densities of independent standard normals multiply. -/
theorem pi_gaussian_density (ι : Type*) [Fintype ι] :
    Measure.pi (fun _ : ι => gaussianReal 0 1) =
      volume.withDensity (fun x : ι → ℝ => ∏ i, gaussianPDF 0 1 (x i)) := by
  refine Measure.pi_eq fun s hs => ?_
  have hp (x : ℝ) : 0 ≤ gaussianPDFReal 0 1 x := gaussianPDFReal_nonneg 0 1 x
  have hi (i : ι) : Integrable (gaussianPDFReal 0 1) ((volume : Measure ℝ).restrict (s i)) :=
    (integrable_gaussianPDFReal 0 1).restrict
  have hprod : Integrable (fun x : ι → ℝ => ∏ i, gaussianPDFReal 0 1 (x i))
      (Measure.pi fun i => (volume : Measure ℝ).restrict (s i)) :=
    Integrable.fintype_prod (f := fun _ => gaussianPDFReal 0 1) hi
  have hfun : (fun x : ι → ℝ => ∏ i, gaussianPDF 0 1 (x i)) =
      fun x => ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (x i)) := by
    funext x
    rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => hp (x i))]
    rfl
  rw [hfun, withDensity_apply _ (MeasurableSet.univ_pi hs), volume_pi, Measure.restrict_pi_pi,
    ← ofReal_integral_eq_lintegral_ofReal hprod
      (Filter.Eventually.of_forall fun x => Finset.prod_nonneg fun i _ => hp _),
    integral_fintype_prod_eq_prod (f := fun _ => gaussianPDFReal 0 1),
    ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg fun x => hp x)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ (hs i), gaussianPDF_def,
    ofReal_integral_eq_lintegral_ofReal (hi i) (Filter.Eventually.of_forall hp)]

open Classical in
/-- The value of the direction map, with `u₀` at the origin. -/
def directionVal (u₀ : sphere (0 : E) 1) (x : E) : E :=
  if x = 0 then (u₀ : E) else ‖x‖⁻¹ • x

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem directionVal_mem (u₀ : sphere (0 : E) 1) (x : E) :
    directionVal u₀ x ∈ sphere (0 : E) 1 := by
  unfold directionVal
  split
  · exact u₀.2
  · rename_i hx
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

/-- The unit vector in the direction of `x`, and `u₀` at the origin. -/
def direction (u₀ : sphere (0 : E) 1) (x : E) : sphere (0 : E) 1 :=
  ⟨directionVal u₀ x, directionVal_mem u₀ x⟩

theorem measurable_direction (u₀ : sphere (0 : E) 1) : Measurable (direction u₀) := by
  refine Measurable.subtype_mk ?_
  unfold directionVal
  exact Measurable.ite (measurableSet_singleton 0) measurable_const
    (by fun_prop : Measurable fun x : E => ‖x‖⁻¹ • x)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem direction_polar (u₀ : sphere (0 : E) 1) (x : ({0}ᶜ : Set E)) :
    direction u₀ x = (homeomorphUnitSphereProd E x).1 := by
  apply Subtype.ext
  have hx : (x : E) ≠ 0 := x.2
  simp [direction, directionVal, hx]

variable [Nontrivial E]

/-- Polar integration of a function of the direction against a radial density. -/
theorem radial_direction (u₀ : sphere (0 : E) 1) (φ : ℝ → ℝ≥0∞) (hφ : Measurable φ)
    (s : Set (sphere (0 : E) 1)) (hs : MeasurableSet s) :
    ∫⁻ x, s.indicator 1 (direction u₀ x) * φ ‖x‖ ∂(volume : Measure E) =
      (volume : Measure E).toSphere s *
        ∫⁻ r, φ r.1 ∂Measure.volumeIoiPow (Module.finrank ℝ E - 1) := by
  let g : E → ℝ≥0∞ := fun x => s.indicator 1 (direction u₀ x) * φ ‖x‖
  have hc : MeasurableSet ({0}ᶜ : Set E) := (measurableSet_singleton 0).compl
  change ∫⁻ x, g x ∂(volume : Measure E) = _
  have h0 : ∫⁻ x, g x ∂(volume : Measure E) = ∫⁻ x in ({0}ᶜ : Set E), g x ∂volume := by
    rw [restrict_compl_singleton]
  rw [h0, ← lintegral_subtype_comap hc]
  let G : sphere (0 : E) 1 × Ioi (0 : ℝ) → ℝ≥0∞ := fun p => s.indicator 1 p.1 * φ p.2.1
  have hG : Measurable G :=
    ((measurable_const.indicator hs).comp measurable_fst).mul
      (hφ.comp (measurable_subtype_coe.comp measurable_snd))
  have eq : (fun x : ({0}ᶜ : Set E) => g x) = G ∘ homeomorphUnitSphereProd E := by
    funext x
    simp only [g, G, Function.comp_apply, direction_polar u₀ x,
      homeomorphUnitSphereProd_apply_snd_coe]
  rw [eq]
  change ∫⁻ x, G (homeomorphUnitSphereProd E x) ∂_ = _
  rw [(Measure.measurePreserving_homeomorphUnitSphereProd volume).lintegral_comp hG]
  have hp := lintegral_prod_mul (μ := (volume : Measure E).toSphere)
    (ν := Measure.volumeIoiPow (Module.finrank ℝ E - 1))
    (f := fun x : sphere (0 : E) 1 => s.indicator 1 x) (g := fun r : Ioi (0 : ℝ) => φ r.1)
    ((measurable_const.indicator hs).aemeasurable) ((hφ.comp measurable_subtype_coe).aemeasurable)
  rw [lintegral_indicator_one hs] at hp
  exact hp

/-- The standard Gaussian density as a function of the radius. -/
def gaussRadial (n : ℕ) (r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ ^ n * Real.exp (-(r ^ 2) / 2))

theorem measurable_gaussRadial (n : ℕ) : Measurable (gaussRadial n) := by
  unfold gaussRadial
  fun_prop

theorem gaussian_prod_radial {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    ∏ i, gaussianPDF 0 1 (x i) =
      gaussRadial (Fintype.card ι) ‖(WithLp.toLp 2 x : EuclideanSpace ℝ ι)‖ := by
  unfold gaussRadial
  simp_rw [gaussianPDF_def, gaussianPDFReal_def]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => by positivity)]
  congr 1
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum,
    EuclideanSpace.real_norm_sq_eq]
  congr 2
  · simp
  · simp only [NNReal.coe_one, mul_one, sub_zero]
    rw [← Finset.sum_div, ← Finset.sum_neg_distrib]

/-- The direction of a standard Gaussian vector is uniform on the unit sphere. -/
theorem gaussian_direction {ι : Type*} [Fintype ι] [Nonempty ι]
    (u₀ : sphere (0 : EuclideanSpace ℝ ι) 1) :
    MeasurePreserving (fun x : ι → ℝ => direction u₀ (WithLp.toLp 2 x))
      (Measure.pi fun _ : ι => gaussianReal 0 1)
      (CayleyDickson.Tower.uniformSphere (EuclideanSpace ℝ ι)) := by
  let F := EuclideanSpace ℝ ι
  let f := fun x : ι → ℝ => direction u₀ (WithLp.toLp 2 x)
  have hf : Measurable f := (measurable_direction u₀).comp (by fun_prop)
  let C := ∫⁻ r, gaussRadial (Fintype.card ι) r.1
    ∂Measure.volumeIoiPow (Module.finrank ℝ F - 1)
  have key (s : Set (sphere (0 : F) 1)) (hs : MeasurableSet s) :
      (Measure.pi fun _ : ι => gaussianReal 0 1).map f s =
        (volume : Measure F).toSphere s * C := by
    rw [Measure.map_apply hf hs, pi_gaussian_density, withDensity_apply _ (hf hs),
      ← lintegral_indicator (hf hs)]
    let G : F → ℝ≥0∞ := fun y =>
      s.indicator 1 (direction u₀ y) * gaussRadial (Fintype.card ι) ‖y‖
    have hG : Measurable G :=
      ((measurable_const.indicator hs).comp (measurable_direction u₀)).mul
        ((measurable_gaussRadial _).comp measurable_norm)
    have eq : (f ⁻¹' s).indicator (fun x : ι → ℝ => ∏ i, gaussianPDF 0 1 (x i)) =
        G ∘ WithLp.toLp 2 := by
      funext x
      by_cases hx : direction u₀ (WithLp.toLp 2 x) ∈ s
      · simp [G, f, Set.indicator, hx, gaussian_prod_radial]
      · simp [G, f, Set.indicator, hx]
    rw [eq]
    exact ((PiLp.volume_preserving_toLp ι).lintegral_comp hG).trans
      (radial_direction u₀ _ (measurable_gaussRadial _) s hs)
  have hone : (volume : Measure F).toSphere univ * C = 1 := by
    rw [← key univ MeasurableSet.univ, Measure.map_apply hf MeasurableSet.univ,
      Set.preimage_univ, measure_univ]
  have hT0 : (volume : Measure F).toSphere univ ≠ 0 := by
    have hd : Module.finrank ℝ F ≠ 0 := Module.finrank_pos.ne'
    simp [hd, (measure_ball_pos (volume : Measure F) 0 one_pos).ne']
  have hTt : (volume : Measure F).toSphere univ ≠ ⊤ := measure_ne_top _ _
  have hC : C = ENNReal.ofReal ((SphereMoment.sphereMeasure F).real univ)⁻¹ := by
    change C = ENNReal.ofReal (((volume : Measure F).toSphere univ).toReal)⁻¹
    rw [ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hT0 hTt),
      ENNReal.ofReal_toReal hTt]
    exact (ENNReal.eq_inv_of_mul_eq_one_left (by rwa [mul_comm] at hone)).trans rfl
  refine ⟨hf, Measure.ext fun s hs => ?_⟩
  rw [key s hs, CayleyDickson.Tower.uniformSphere, Measure.smul_apply, smul_eq_mul, ← hC,
    mul_comm]

end GramLimit
