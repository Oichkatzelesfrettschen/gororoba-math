/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Second and fourth moments of the uniform measure on the unit sphere

Convention: `E` is a real inner product space of finite dimension `d = finrank ℝ E`, and
`sphereMeasure E` is `Measure.toSphere` of its volume, the surface measure on the unit sphere
whose total mass is `d` times the volume of the unit ball. An average over the sphere is an
integral against it divided by `(sphereMeasure E).real univ`.

A linear isometry equivalence of `E` restricts to a measure-preserving equivalence of the sphere
(`measurePreserving_sphereEquiv`): `toSphere` measures a set `s` by the volume of the cone
`Ioo 0 1 • s`, and the isometry carries cones to cones and preserves volume. The reflection of
`Submodule.reflection_sub` carries `v` to any `w` of the same norm, so the integral of a function
of `⟪v, u⟫` depends on `‖v‖` alone (`integral_inner_eq_of_norm_eq`).

The moments then follow by two counts on an orthonormal basis `b`: `∑ i, ⟪b i, u⟫ ^ 2 = 1` on the
sphere gives the second moment, and its square gives the fourth. Polarization over the eight
sign patterns `u₁ ± u₂ ± u₃ ± u₄` turns the fourth power into the product of four linear forms,
whose integral is the sum over the three pairings of the inner products, the sphere's form of the
Isserlis (Wick) rule. For a sum `P` of such products,

    d (d + 2) ∫ P = σ ((4 - d) ∑ i, P (b i) + ¼ ∑ i ≠ j, (P (b i + b j) + P (b i - b j)))

with `σ` the total mass (`quarticAverage_eq`), so the average of a quartic form needs its values at
the basis vectors and their sums and differences only.

## Main results

* `SphereMoment.measurePreserving_sphereEquiv`: a linear isometry preserves `sphereMeasure E`.
* `SphereMoment.integral_inner_mul_inner`: `∫ ⟪v, u⟫ ⟪w, u⟫ = ⟪v, w⟫ σ / d`.
* `SphereMoment.integral_inner_mul_four`: `∫ ⟪u₁, u⟫ ⟪u₂, u⟫ ⟪u₃, u⟫ ⟪u₄, u⟫ =
  (⟪u₁, u₂⟫ ⟪u₃, u₄⟫ + ⟪u₁, u₃⟫ ⟪u₂, u₄⟫ + ⟪u₁, u₄⟫ ⟪u₂, u₃⟫) σ / (d (d + 2))`.
* `SphereMoment.quarticAverage_eq`: the display above.
-/

@[expose] public section

open MeasureTheory Metric Set Module
open scoped Pointwise RealInnerProductSpace

namespace SphereMoment

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The surface measure on the unit sphere of `E`, `Measure.toSphere` of the volume. -/
noncomputable abbrev sphereMeasure (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Measure (sphere (0 : E) 1) :=
  (volume : Measure E).toSphere

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem map_mem_sphere (f : E ≃ₗᵢ[ℝ] E) (u : sphere (0 : E) 1) : f u ∈ sphere (0 : E) 1 := by
  rw [mem_sphere_zero_iff_norm, f.norm_map]
  exact norm_eq_of_mem_sphere u

/-- A linear isometry equivalence of `E` restricted to the unit sphere. -/
noncomputable def sphereEquiv (f : E ≃ₗᵢ[ℝ] E) : sphere (0 : E) 1 ≃ᵐ sphere (0 : E) 1 where
  toFun u := ⟨f u, map_mem_sphere f u⟩
  invFun u := ⟨f.symm u, map_mem_sphere f.symm u⟩
  left_inv u := Subtype.ext (f.symm_apply_apply u)
  right_inv u := Subtype.ext (f.apply_symm_apply u)
  measurable_toFun := (f.continuous.measurable.comp measurable_subtype_coe).subtype_mk
  measurable_invFun := (f.symm.continuous.measurable.comp measurable_subtype_coe).subtype_mk

omit [FiniteDimensional ℝ E] in
theorem coe_sphereEquiv (f : E ≃ₗᵢ[ℝ] E) (u : sphere (0 : E) 1) :
    (sphereEquiv f u : E) = f u := rfl

omit [FiniteDimensional ℝ E] in
theorem coe_sphereEquiv_symm (f : E ≃ₗᵢ[ℝ] E) (u : sphere (0 : E) 1) :
    ((sphereEquiv f).symm u : E) = f.symm u := rfl

omit [FiniteDimensional ℝ E] in
/-- The cone over the preimage of `s` is the preimage of the cone over `s`. -/
theorem Ioo_smul_image_preimage_sphereEquiv (f : E ≃ₗᵢ[ℝ] E) (s : Set (sphere (0 : E) 1)) :
    Ioo (0 : ℝ) 1 • ((↑) '' (sphereEquiv f ⁻¹' s) : Set E) =
      f ⁻¹' (Ioo (0 : ℝ) 1 • ((↑) '' s : Set E)) := by
  ext x
  simp only [Set.mem_smul, Set.mem_image, Set.mem_preimage]
  constructor
  · rintro ⟨r, hr, _, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨r, hr, _, ⟨sphereEquiv f u, hu, rfl⟩, by rw [coe_sphereEquiv, map_smul]⟩
  · rintro ⟨r, hr, _, ⟨v, hv, rfl⟩, hx⟩
    refine ⟨r, hr, _, ⟨(sphereEquiv f).symm v, by rwa [MeasurableEquiv.apply_symm_apply], rfl⟩, ?_⟩
    apply f.injective
    rw [map_smul, ← hx, coe_sphereEquiv_symm, LinearIsometryEquiv.apply_symm_apply]

/-- A linear isometry equivalence preserves the surface measure of the unit sphere. -/
theorem measurePreserving_sphereEquiv (f : E ≃ₗᵢ[ℝ] E) :
    MeasurePreserving (sphereEquiv f) (sphereMeasure E) (sphereMeasure E) := by
  refine ⟨(sphereEquiv f).measurable, ?_⟩
  ext s hs
  have hmp : MeasurePreserving f.toMeasurableEquiv (volume : Measure E) volume :=
    f.measurePreserving
  rw [Measure.map_apply (sphereEquiv f).measurable hs,
    Measure.toSphere_apply' _ ((sphereEquiv f).measurable hs), Measure.toSphere_apply' _ hs,
    Ioo_smul_image_preimage_sphereEquiv]
  congr 1
  exact hmp.measure_preimage_equiv _

theorem integral_comp_isometry (f : E ≃ₗᵢ[ℝ] E) (g : E → ℝ) :
    ∫ u : sphere (0 : E) 1, g (f u) ∂sphereMeasure E =
      ∫ u : sphere (0 : E) 1, g u ∂sphereMeasure E :=
  (measurePreserving_sphereEquiv f).integral_comp' (fun u : sphere (0 : E) 1 => g u)

/-- The integral of a function of `⟪v, u⟫` depends on `‖v‖` alone. -/
theorem integral_inner_eq_of_norm_eq (h : ℝ → ℝ) {v w : E} (hvw : ‖v‖ = ‖w‖) :
    ∫ u : sphere (0 : E) 1, h ⟪w, (u : E)⟫ ∂sphereMeasure E =
      ∫ u : sphere (0 : E) 1, h ⟪v, (u : E)⟫ ∂sphereMeasure E := by
  set R := (ℝ ∙ (v - w))ᗮ.reflection with hRdef
  have hR : R v = w := Submodule.reflection_sub hvw
  have hRR : R (R v) = v := Submodule.reflection_reflection _ _
  have key : ∀ x : E, ⟪w, x⟫ = ⟪v, R x⟫ := fun x => by
    calc ⟪w, x⟫ = ⟪R v, x⟫ := by rw [hR]
      _ = ⟪R (R v), R x⟫ := (R.inner_map_map _ _).symm
      _ = ⟪v, R x⟫ := by rw [hRR]
  calc ∫ u : sphere (0 : E) 1, h ⟪w, (u : E)⟫ ∂sphereMeasure E
      = ∫ u : sphere (0 : E) 1, h ⟪v, R (u : E)⟫ ∂sphereMeasure E := by
        congr 1
        funext u
        rw [key]
    _ = ∫ u : sphere (0 : E) 1, h ⟪v, (u : E)⟫ ∂sphereMeasure E :=
        integral_comp_isometry R (fun x => h ⟪v, x⟫)

/-- A continuous function on the unit sphere is integrable. -/
theorem integrable_of_continuous {g : sphere (0 : E) 1 → ℝ} (hg : Continuous g) :
    Integrable g (sphereMeasure E) :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem continuous_inner_coe (v : E) : Continuous fun u : sphere (0 : E) 1 => ⟪v, (u : E)⟫ :=
  continuous_const.inner continuous_subtype_val

/-- A moment of `⟪v, u⟫` is `‖v‖ ^ n` times the moment of a unit vector. -/
theorem integral_inner_pow (n : ℕ) (v : E) {e : E} (he : ‖e‖ = 1) :
    ∫ u : sphere (0 : E) 1, ⟪v, (u : E)⟫ ^ n ∂sphereMeasure E =
      ‖v‖ ^ n * ∫ u : sphere (0 : E) 1, ⟪e, (u : E)⟫ ^ n ∂sphereMeasure E := by
  have hn : ‖‖v‖ • e‖ = ‖v‖ := by rw [norm_smul, he, mul_one, norm_norm]
  have h1 := integral_inner_eq_of_norm_eq (fun t : ℝ => t ^ n) hn
  beta_reduce at h1
  rw [h1]
  simp_rw [real_inner_smul_left, mul_pow]
  exact integral_const_mul _ _

variable [Nontrivial E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
/-- On the unit sphere the squared coordinates in an orthonormal basis sum to `1`. -/
theorem sum_inner_sq_eq_one {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (u : sphere (0 : E) 1) : ∑ i, ⟪b i, (u : E)⟫ ^ 2 = 1 := by
  have h := b.sum_inner_mul_inner (u : E) (u : E)
  have hu : ⟪(u : E), (u : E)⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u, one_pow]
  refine (Finset.sum_congr rfl fun i _ => ?_).trans (h.trans hu)
  rw [sq, real_inner_comm (b i) (u : E)]

omit [Nontrivial E] in
theorem integral_one : ∫ _u : sphere (0 : E) 1, (1 : ℝ) ∂sphereMeasure E =
    (sphereMeasure E).real univ := by
  rw [integral_const, smul_eq_mul, mul_one]

omit [Nontrivial E] in
theorem integral_eq_total (f : sphere (0 : E) 1 → ℝ) (hf : ∀ u, f u = 1) :
    ∫ u, f u ∂sphereMeasure E = (sphereMeasure E).real univ := by
  rw [← integral_one]
  exact integral_congr_ae (ae_of_all _ hf)

omit [Nontrivial E] in
theorem integrable_inner_pow (z : E) (n : ℕ) :
    Integrable (fun u : sphere (0 : E) 1 => ⟪z, (u : E)⟫ ^ n) (sphereMeasure E) :=
  integrable_of_continuous ((continuous_inner_coe z).pow n)

omit [Nontrivial E] in
theorem integrable_inner_four (z₁ z₂ z₃ z₄ : E) :
    Integrable (fun u : sphere (0 : E) 1 =>
      ⟪z₁, (u : E)⟫ * ⟪z₂, (u : E)⟫ * ⟪z₃, (u : E)⟫ * ⟪z₄, (u : E)⟫) (sphereMeasure E) :=
  integrable_of_continuous ((((continuous_inner_coe z₁).mul (continuous_inner_coe z₂)).mul
    (continuous_inner_coe z₃)).mul (continuous_inner_coe z₄))

/-- The second moment: `∫ ⟪v, u⟫ ^ 2 = ‖v‖ ^ 2 σ / d`. -/
theorem integral_inner_sq (v : E) :
    ∫ u : sphere (0 : E) 1, ⟪v, (u : E)⟫ ^ 2 ∂sphereMeasure E =
      ‖v‖ ^ 2 * ((sphereMeasure E).real univ / finrank ℝ E) := by
  set b := stdOrthonormalBasis ℝ E
  have hd : 0 < finrank ℝ E := Module.finrank_pos
  set i₀ : Fin (finrank ℝ E) := ⟨0, hd⟩
  have hb : ∀ i, ‖b i‖ = 1 := b.orthonormal.1
  obtain ⟨c, hc⟩ : ∃ c, ∫ u : sphere (0 : E) 1, ⟪b i₀, (u : E)⟫ ^ 2 ∂sphereMeasure E = c :=
    ⟨_, rfl⟩
  have hsum : (sphereMeasure E).real univ = finrank ℝ E * c := by
    have h1 : ∫ u : sphere (0 : E) 1, ∑ i, ⟪b i, (u : E)⟫ ^ 2 ∂sphereMeasure E =
        (sphereMeasure E).real univ := integral_eq_total _ (sum_inner_sq_eq_one b)
    have h2 : ∫ u : sphere (0 : E) 1, ∑ i, ⟪b i, (u : E)⟫ ^ 2 ∂sphereMeasure E =
        ∑ i, ∫ u : sphere (0 : E) 1, ⟪b i, (u : E)⟫ ^ 2 ∂sphereMeasure E :=
      integral_finsetSum _ fun i _ => integrable_inner_pow (b i) 2
    have h3 : ∀ i, ∫ u : sphere (0 : E) 1, ⟪b i, (u : E)⟫ ^ 2 ∂sphereMeasure E = c := fun i => by
      rw [integral_inner_pow 2 (b i) (hb i₀), hb i, one_pow, one_mul, hc]
    rw [← h1, h2, Finset.sum_congr rfl fun i _ => h3 i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hd' : (finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [integral_inner_pow 2 v (hb i₀), hc, hsum, mul_div_cancel_left₀ c hd']

/-- The bilinear second moment: `∫ ⟪v, u⟫ ⟪w, u⟫ = ⟪v, w⟫ σ / d`. -/
theorem integral_inner_mul_inner (v w : E) :
    ∫ u : sphere (0 : E) 1, ⟪v, (u : E)⟫ * ⟪w, (u : E)⟫ ∂sphereMeasure E =
      ⟪v, w⟫ * ((sphereMeasure E).real univ / finrank ℝ E) := by
  have hpt : ∀ u : sphere (0 : E) 1, ⟪v, (u : E)⟫ * ⟪w, (u : E)⟫ =
      (⟪v + w, (u : E)⟫ ^ 2 - ⟪v - w, (u : E)⟫ ^ 2) / 4 := fun u => by
    rw [inner_add_left, inner_sub_left]
    ring
  simp_rw [hpt]
  have hsub :
      ∫ u : sphere (0 : E) 1, (⟪v + w, (u : E)⟫ ^ 2 - ⟪v - w, (u : E)⟫ ^ 2) ∂sphereMeasure E =
      ∫ u : sphere (0 : E) 1, ⟪v + w, (u : E)⟫ ^ 2 ∂sphereMeasure E -
        ∫ u : sphere (0 : E) 1, ⟪v - w, (u : E)⟫ ^ 2 ∂sphereMeasure E :=
    integral_sub (integrable_inner_pow _ 2) (integrable_inner_pow _ 2)
  rw [integral_div, hsub, integral_inner_sq, integral_inner_sq, norm_add_sq_real, norm_sub_sq_real]
  ring

/-- The quadratic average: `∫ ∑ i, ∑ j, C i j ⟪b i, u⟫ ⟪b j, u⟫ = (∑ i, C i i) σ / d`. -/
theorem integral_quadratic {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (C : ι → ι → ℝ) :
    ∫ u : sphere (0 : E) 1, ∑ i, ∑ j, C i j * (⟪b i, (u : E)⟫ * ⟪b j, (u : E)⟫) ∂sphereMeasure E =
      (∑ i, C i i) * ((sphereMeasure E).real univ / finrank ℝ E) := by
  classical
  have hint : ∀ i j, Integrable (fun u : sphere (0 : E) 1 =>
      C i j * (⟪b i, (u : E)⟫ * ⟪b j, (u : E)⟫)) (sphereMeasure E) := fun i j =>
    (integrable_of_continuous ((continuous_inner_coe _).mul (continuous_inner_coe _))).const_mul _
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hint i j]
  have hon := orthonormal_iff_ite.mp b.orthonormal
  simp only [integral_const_mul, integral_inner_mul_inner, hon, ite_mul, one_mul, zero_mul,
    mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The surface measure of the unit sphere has positive finite total mass. -/
theorem sphereMeasure_real_univ_pos : 0 < (sphereMeasure E).real univ := by
  rw [measureReal_def, Measure.toSphere_apply_univ]
  apply ENNReal.toReal_pos
  · refine mul_ne_zero ?_ (measure_ball_pos _ _ one_pos).ne'
    exact_mod_cast Module.finrank_pos.ne'
  · exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) measure_ball_lt_top.ne

/-- The sign `±1` of a sign bit. -/
def sgn (b : Bool) : ℝ := if b then -1 else 1

/-- The polarization vector `u₁ ± u₂ ± u₃ ± u₄` of a triple of sign bits. -/
def polar (u₁ u₂ u₃ u₄ : E) (p : Bool × Bool × Bool) : E :=
  u₁ + sgn p.1 • u₂ + sgn p.2.1 • u₃ + sgn p.2.2 • u₄

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
/-- Polarization of the product of four reals over the eight sign patterns. -/
theorem polar_inner_pow_four (u₁ u₂ u₃ u₄ x : E) :
    ∑ p : Bool × Bool × Bool, sgn p.1 * sgn p.2.1 * sgn p.2.2 * ⟪polar u₁ u₂ u₃ u₄ p, x⟫ ^ 4 =
      192 * (⟪u₁, x⟫ * ⟪u₂, x⟫ * ⟪u₃, x⟫ * ⟪u₄, x⟫) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, polar, sgn, inner_add_left,
    real_inner_smul_left, ite_true, Bool.false_eq_true, ite_false]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
/-- Polarization of the squared norm over the same eight sign patterns. -/
theorem polar_inner_self_sq (u₁ u₂ u₃ u₄ : E) :
    ∑ p : Bool × Bool × Bool, sgn p.1 * sgn p.2.1 * sgn p.2.2 *
        ⟪polar u₁ u₂ u₃ u₄ p, polar u₁ u₂ u₃ u₄ p⟫ ^ 2 =
      64 * (⟪u₁, u₂⟫ * ⟪u₃, u₄⟫ + ⟪u₁, u₃⟫ * ⟪u₂, u₄⟫ + ⟪u₁, u₄⟫ * ⟪u₂, u₃⟫) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, polar, sgn, inner_add_left,
    inner_add_right, real_inner_smul_left, real_inner_smul_right, ite_true,
    Bool.false_eq_true, ite_false, real_inner_comm u₁ u₂, real_inner_comm u₁ u₃,
    real_inner_comm u₁ u₄, real_inner_comm u₂ u₃, real_inner_comm u₂ u₄, real_inner_comm u₃ u₄]
  ring

omit [Nontrivial E] in
/-- The product of four linear forms, through the fourth moment `c` of a unit vector. -/
theorem integral_inner_mul_four_of_unit (u₁ u₂ u₃ u₄ : E) {e : E} (he : ‖e‖ = 1) :
    ∫ u : sphere (0 : E) 1, ⟪u₁, (u : E)⟫ * ⟪u₂, (u : E)⟫ * ⟪u₃, (u : E)⟫ * ⟪u₄, (u : E)⟫
        ∂sphereMeasure E =
      (⟪u₁, u₂⟫ * ⟪u₃, u₄⟫ + ⟪u₁, u₃⟫ * ⟪u₂, u₄⟫ + ⟪u₁, u₄⟫ * ⟪u₂, u₃⟫) *
        ((∫ u : sphere (0 : E) 1, ⟪e, (u : E)⟫ ^ 4 ∂sphereMeasure E) / 3) := by
  have hpt : ∀ u : sphere (0 : E) 1,
      ⟪u₁, (u : E)⟫ * ⟪u₂, (u : E)⟫ * ⟪u₃, (u : E)⟫ * ⟪u₄, (u : E)⟫ =
        (∑ p : Bool × Bool × Bool,
          sgn p.1 * sgn p.2.1 * sgn p.2.2 * ⟪polar u₁ u₂ u₃ u₄ p, (u : E)⟫ ^ 4) / 192 :=
    fun u => by rw [polar_inner_pow_four]; ring
  simp_rw [hpt]
  have hs : ∫ u : sphere (0 : E) 1, ∑ p : Bool × Bool × Bool,
        sgn p.1 * sgn p.2.1 * sgn p.2.2 * ⟪polar u₁ u₂ u₃ u₄ p, (u : E)⟫ ^ 4 ∂sphereMeasure E =
      ∑ p : Bool × Bool × Bool, ∫ u : sphere (0 : E) 1,
        sgn p.1 * sgn p.2.1 * sgn p.2.2 * ⟪polar u₁ u₂ u₃ u₄ p, (u : E)⟫ ^ 4 ∂sphereMeasure E :=
    integral_finsetSum _ fun p _ => (integrable_inner_pow _ 4).const_mul _
  have hp : ∀ p : Bool × Bool × Bool, ∫ u : sphere (0 : E) 1,
      sgn p.1 * sgn p.2.1 * sgn p.2.2 * ⟪polar u₁ u₂ u₃ u₄ p, (u : E)⟫ ^ 4 ∂sphereMeasure E =
        sgn p.1 * sgn p.2.1 * sgn p.2.2 * (‖polar u₁ u₂ u₃ u₄ p‖ ^ 4 *
          ∫ u : sphere (0 : E) 1, ⟪e, (u : E)⟫ ^ 4 ∂sphereMeasure E) := fun p => by
    rw [integral_const_mul, integral_inner_pow 4 _ he]
  rw [integral_div, hs, Finset.sum_congr rfl fun p _ => hp p]
  have hn : ∀ p : Bool × Bool × Bool, ‖polar u₁ u₂ u₃ u₄ p‖ ^ 4 =
      ⟪polar u₁ u₂ u₃ u₄ p, polar u₁ u₂ u₃ u₄ p⟫ ^ 2 := fun p => by
    rw [real_inner_self_eq_norm_sq]
    ring
  simp_rw [hn, ← mul_assoc, ← Finset.sum_mul, polar_inner_self_sq]
  ring

/-- The fourth moment of a unit vector is `3 σ / (d (d + 2))`. -/
theorem integral_inner_pow_four_of_unit {e : E} (he : ‖e‖ = 1) :
    ∫ u : sphere (0 : E) 1, ⟪e, (u : E)⟫ ^ 4 ∂sphereMeasure E =
      3 * ((sphereMeasure E).real univ / (finrank ℝ E * (finrank ℝ E + 2))) := by
  set b := stdOrthonormalBasis ℝ E
  set c := ∫ u : sphere (0 : E) 1, ⟪e, (u : E)⟫ ^ 4 ∂sphereMeasure E
  have hd : (0 : ℝ) < finrank ℝ E := Nat.cast_pos.mpr Module.finrank_pos
  have hcont : ∀ i j, Continuous fun u : sphere (0 : E) 1 =>
      ⟪b i, (u : E)⟫ * ⟪b i, (u : E)⟫ * ⟪b j, (u : E)⟫ * ⟪b j, (u : E)⟫ := fun i j =>
    (((continuous_inner_coe _).mul (continuous_inner_coe _)).mul (continuous_inner_coe _)).mul
      (continuous_inner_coe _)
  have hterm : ∀ i j, ∫ u : sphere (0 : E) 1,
      ⟪b i, (u : E)⟫ * ⟪b i, (u : E)⟫ * ⟪b j, (u : E)⟫ * ⟪b j, (u : E)⟫ ∂sphereMeasure E =
        (1 + 2 * (if i = j then (1 : ℝ) else 0)) * (c / 3) := fun i j => by
    rw [integral_inner_mul_four_of_unit _ _ _ _ he]
    have hon := orthonormal_iff_ite.mp b.orthonormal
    have hii : ⟪b i, b i⟫ = 1 := by rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow]
    have hjj : ⟪b j, b j⟫ = 1 := by rw [real_inner_self_eq_norm_sq, b.orthonormal.1 j, one_pow]
    rw [hii, hjj, hon i j]
    split_ifs <;> ring
  have hpt : ∀ u : sphere (0 : E) 1, ∑ i, ∑ j,
      ⟪b i, (u : E)⟫ * ⟪b i, (u : E)⟫ * ⟪b j, (u : E)⟫ * ⟪b j, (u : E)⟫ = 1 := fun u => by
    have h := sum_inner_sq_eq_one b u
    calc ∑ i, ∑ j, ⟪b i, (u : E)⟫ * ⟪b i, (u : E)⟫ * ⟪b j, (u : E)⟫ * ⟪b j, (u : E)⟫
        = (∑ i, ⟪b i, (u : E)⟫ ^ 2) * ∑ j, ⟪b j, (u : E)⟫ ^ 2 := by
          rw [Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          ring
      _ = 1 := by rw [h, one_mul]
  have hrow : ∀ i : Fin (finrank ℝ E),
      ∑ j : Fin (finrank ℝ E), (1 + 2 * (if i = j then (1 : ℝ) else 0)) = finrank ℝ E + 2 :=
    fun i => by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq]
      simp only [Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
  have htot : (sphereMeasure E).real univ = finrank ℝ E * (finrank ℝ E + 2) * (c / 3) := by
    have h1 := integral_eq_total _ hpt
    have h2 : ∫ u : sphere (0 : E) 1, ∑ i, ∑ j,
          ⟪b i, (u : E)⟫ * ⟪b i, (u : E)⟫ * ⟪b j, (u : E)⟫ * ⟪b j, (u : E)⟫ ∂sphereMeasure E =
        ∑ i, ∑ j, ∫ u : sphere (0 : E) 1,
          ⟪b i, (u : E)⟫ * ⟪b i, (u : E)⟫ * ⟪b j, (u : E)⟫ * ⟪b j, (u : E)⟫ ∂sphereMeasure E := by
      rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
        integrable_inner_four _ _ _ _]
      exact Finset.sum_congr rfl fun i _ =>
        integral_finsetSum _ fun j _ => integrable_inner_four _ _ _ _
    rw [← h1, h2]
    simp_rw [hterm, ← Finset.sum_mul, hrow]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [htot]
  field_simp

/-- The sphere's Isserlis rule: the integral of a product of four linear forms is the sum over the
three pairings of the inner products, times `σ / (d (d + 2))`. -/
theorem integral_inner_mul_four (u₁ u₂ u₃ u₄ : E) :
    ∫ u : sphere (0 : E) 1, ⟪u₁, (u : E)⟫ * ⟪u₂, (u : E)⟫ * ⟪u₃, (u : E)⟫ * ⟪u₄, (u : E)⟫
        ∂sphereMeasure E =
      (⟪u₁, u₂⟫ * ⟪u₃, u₄⟫ + ⟪u₁, u₃⟫ * ⟪u₂, u₄⟫ + ⟪u₁, u₄⟫ * ⟪u₂, u₃⟫) *
        ((sphereMeasure E).real univ / (finrank ℝ E * (finrank ℝ E + 2))) := by
  set b := stdOrthonormalBasis ℝ E
  have hd : 0 < finrank ℝ E := Module.finrank_pos
  have he : ‖b ⟨0, hd⟩‖ = 1 := b.orthonormal.1 _
  rw [integral_inner_mul_four_of_unit u₁ u₂ u₃ u₄ he, integral_inner_pow_four_of_unit he]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
/-- The basis form of the Isserlis rule: the three pairings of `p, q, r, s` from the values of the
product `P` at the basis vectors, their sums and their differences. -/
theorem pairings_eq_basis_sum {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (p q r s : E)
    (P : E → ℝ) (hP : ∀ x, P x = ⟪p, x⟫ * ⟪q, x⟫ * ⟪r, x⟫ * ⟪s, x⟫) :
    ⟪p, q⟫ * ⟪r, s⟫ + ⟪p, r⟫ * ⟪q, s⟫ + ⟪p, s⟫ * ⟪q, r⟫ =
      -(Fintype.card ι : ℝ) * ∑ i, P (b i) +
        (∑ i, ∑ j, (P (b i + b j) + P (b i - b j))) / 4 := by
  have hpq : ∀ v w : E, ⟪v, w⟫ = ∑ i, ⟪v, b i⟫ * ⟪w, b i⟫ := fun v w => by
    rw [← b.sum_inner_mul_inner v w]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm w (b i)]
  have hpt : ∀ i j, P (b i + b j) + P (b i - b j) =
      2 * P (b i) + 2 * P (b j) +
        (2 * (⟪p, b i⟫ * ⟪q, b i⟫) * (⟪r, b j⟫ * ⟪s, b j⟫) +
          2 * (⟪r, b i⟫ * ⟪s, b i⟫) * (⟪p, b j⟫ * ⟪q, b j⟫) +
          2 * (⟪p, b i⟫ * ⟪r, b i⟫) * (⟪q, b j⟫ * ⟪s, b j⟫) +
          2 * (⟪q, b i⟫ * ⟪s, b i⟫) * (⟪p, b j⟫ * ⟪r, b j⟫) +
          2 * (⟪p, b i⟫ * ⟪s, b i⟫) * (⟪q, b j⟫ * ⟪r, b j⟫) +
          2 * (⟪q, b i⟫ * ⟪r, b i⟫) * (⟪p, b j⟫ * ⟪s, b j⟫)) := fun i j => by
    simp only [hP, inner_add_right, inner_sub_right]
    ring
  simp only [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  rw [hpq p q, hpq r s, hpq p r, hpq q s, hpq p s, hpq q r]
  ring

/-- The quartic average from basis values: for a function `Q` that is a finite sum of products of
four linear forms and an orthonormal basis `b`,
`d (d + 2) ∫ Q = σ (-d ∑ i, Q (b i) + ¼ ∑ i, ∑ j, (Q (b i + b j) + Q (b i - b j)))`. -/
theorem quarticAverage_eq {ι τ : Type*} [Fintype ι] [Fintype τ] (b : OrthonormalBasis ι ℝ E)
    (Q : E → ℝ) (p q r s : τ → E)
    (hQ : ∀ x, Q x = ∑ t, ⟪p t, x⟫ * ⟪q t, x⟫ * ⟪r t, x⟫ * ⟪s t, x⟫) :
    (finrank ℝ E : ℝ) * (finrank ℝ E + 2) * ∫ u : sphere (0 : E) 1, Q u ∂sphereMeasure E =
      (sphereMeasure E).real univ *
        (-(finrank ℝ E : ℝ) * ∑ i, Q (b i) +
          (∑ i, ∑ j, (Q (b i + b j) + Q (b i - b j))) / 4) := by
  have hd : (0 : ℝ) < finrank ℝ E := Nat.cast_pos.mpr Module.finrank_pos
  have hcard : (Fintype.card ι : ℝ) = finrank ℝ E := by
    rw [Module.finrank_eq_card_basis b.toBasis]
  set W : τ → ℝ := fun t =>
    ⟪p t, q t⟫ * ⟪r t, s t⟫ + ⟪p t, r t⟫ * ⟪q t, s t⟫ + ⟪p t, s t⟫ * ⟪q t, r t⟫
  -- The integral side: linearity and the Isserlis rule term by term.
  have hint : ∫ u : sphere (0 : E) 1, Q u ∂sphereMeasure E =
      (∑ t, W t) * ((sphereMeasure E).real univ / (finrank ℝ E * (finrank ℝ E + 2))) := by
    simp_rw [hQ]
    rw [integral_finsetSum _ fun t _ => integrable_inner_four _ _ _ _, Finset.sum_mul]
    exact Finset.sum_congr rfl fun t _ => integral_inner_mul_four _ _ _ _
  -- The basis side: linearity and `pairings_eq_basis_sum` term by term.
  set Pt : τ → E → ℝ := fun t x => ⟪p t, x⟫ * ⟪q t, x⟫ * ⟪r t, x⟫ * ⟪s t, x⟫ with hPt
  have hQ' : ∀ x, Q x = ∑ t, Pt t x := hQ
  have ht : ∀ t, W t = -(finrank ℝ E : ℝ) * ∑ i, Pt t (b i) +
      (∑ i, ∑ j, (Pt t (b i + b j) + Pt t (b i - b j))) / 4 := fun t => by
    rw [← hcard]
    exact pairings_eq_basis_sum b (p t) (q t) (r t) (s t) (Pt t) fun x => rfl
  have hA : ∑ i, ∑ t, Pt t (b i) = ∑ t, ∑ i, Pt t (b i) := Finset.sum_comm
  have hB : ∑ i, ∑ j, ∑ t, (Pt t (b i + b j) + Pt t (b i - b j)) =
      ∑ t, ∑ i, ∑ j, (Pt t (b i + b j) + Pt t (b i - b j)) := by
    calc ∑ i, ∑ j, ∑ t, (Pt t (b i + b j) + Pt t (b i - b j))
        = ∑ i, ∑ t, ∑ j, (Pt t (b i + b j) + Pt t (b i - b j)) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ t, ∑ i, ∑ j, (Pt t (b i + b j) + Pt t (b i - b j)) := Finset.sum_comm
  have hbasis : -(finrank ℝ E : ℝ) * ∑ i, Q (b i) +
      (∑ i, ∑ j, (Q (b i + b j) + Q (b i - b j))) / 4 = ∑ t, W t := by
    calc -(finrank ℝ E : ℝ) * ∑ i, Q (b i) + (∑ i, ∑ j, (Q (b i + b j) + Q (b i - b j))) / 4
        = -(finrank ℝ E : ℝ) * ∑ i, ∑ t, Pt t (b i) +
            (∑ i, ∑ j, ∑ t, (Pt t (b i + b j) + Pt t (b i - b j))) / 4 := by
          simp only [hQ', ← Finset.sum_add_distrib]
      _ = -(finrank ℝ E : ℝ) * ∑ t, ∑ i, Pt t (b i) +
            (∑ t, ∑ i, ∑ j, (Pt t (b i + b j) + Pt t (b i - b j))) / 4 := by rw [hA, hB]
      _ = ∑ t, W t := by
          rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun t _ => (ht t).symm
  rw [hint, hbasis]
  field_simp

end SphereMoment
