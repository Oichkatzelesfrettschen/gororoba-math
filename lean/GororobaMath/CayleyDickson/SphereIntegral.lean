/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.SphereSymmetry
public import GororobaMath.Analysis.SphereMoments

/-!
# Monomials under real surface measure

Two line reflections rotate a coordinate plane by twice their angle.
The measure has total mass equal to the surface area.
-/

@[expose] public section

open MeasureTheory Metric Module SphereMoment
open scoped Pointwise RealInnerProductSpace

noncomputable section

namespace GramLimit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

abbrev Surface (E : Type*) [NormedAddCommGroup E] := sphere (0 : E) 1

def surfaceIntegral (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    C(Surface E, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ x, f x ∂sphereMeasure E
      map_add' := fun f g => integral_add (integrable_of_continuous f.continuous)
        (integrable_of_continuous g.continuous)
      map_smul' := fun a f => integral_const_mul a (fun x => f x) }
    ((sphereMeasure E).real Set.univ) (fun f => by
      rw [mul_comm]
      exact norm_integral_le_of_norm_le_const
        (Filter.Eventually.of_forall fun x => f.norm_coe_le_norm x))

def pull (f : E ≃ₗᵢ[ℝ] E) : C(Surface E, ℝ) →+* C(Surface E, ℝ) where
  toFun g := g.comp ⟨sphereEquiv f,
    (f.continuous.comp continuous_subtype_val).subtype_mk _⟩
  map_zero' := rfl
  map_add' _ _ := rfl
  map_one' := rfl
  map_mul' _ _ := rfl

theorem preserves (f : E ≃ₗᵢ[ℝ] E) (g : C(Surface E, ℝ)) :
    surfaceIntegral E (pull f g) = surfaceIntegral E g :=
  (measurePreserving_sphereEquiv f).integral_comp' g

def coord (v : E) : C(Surface E, ℝ) := ⟨_, continuous_inner_coe v⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem reflect_inner (a v x : E) (h : ‖v‖ ^ 2 = 1) :
    ⟪a, (ℝ ∙ v).reflection x⟫ = 2 * ⟪v, x⟫ * ⟪a, v⟫ - ⟪a, x⟫ := by
  rw [Submodule.reflection_singleton_apply, RCLike.ofReal_real_eq_id, id_eq, h, div_one,
    two_smul, inner_sub_right, inner_add_right, real_inner_smul_right]
  ring

variable {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ E)

theorem plane (i j : Fin d) (hj : j ≠ i) (t : ℝ) :
    ∃ r : C(Surface E, ℝ) →+* C(Surface E, ℝ),
      (∀ x, surfaceIntegral E (r x) = surfaceIntegral E x) ∧
      r (coord (b i)) = rot (coord (b i)) (coord (b j)) t ∧
      r (coord (b j)) = rot (coord (b j)) (-coord (b i)) t ∧
      ∀ l, l ≠ i → l ≠ j → r (coord (b l)) = coord (b l) := by
  let v := Real.cos (t/2) • b i + Real.sin (t/2) • b j
  have hv : ‖v‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [v, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      b.inner_eq_ite, hj, Ne.symm hj, ↓reduceIte]
    nlinarith [Real.sin_sq_add_cos_sq (t / 2)]
  have hi : ‖b i‖ ^ 2 = 1 := by simp
  have hc : Real.cos t = 2 * Real.cos (t/2) ^ 2 - 1 := by
    simpa only [show 2 * (t / 2) = t by ring] using Real.cos_two_mul (t/2)
  have hs : Real.sin t = 2 * Real.sin (t/2) * Real.cos (t/2) := by
    simpa only [show 2 * (t / 2) = t by ring] using Real.sin_two_mul (t/2)
  let f := (ℝ ∙ b i).reflection.trans (ℝ ∙ v).reflection
  have eq (l : Fin d) (x : Surface E) :
      pull f (coord (b l)) x = 2 * (2 * ⟪b i, (x : E)⟫ * ⟪v, b i⟫ - ⟪v, (x : E)⟫) *
        ⟪b l, v⟫ - (2 * ⟪b i, (x : E)⟫ * ⟪b l, b i⟫ - ⟪b l, (x : E)⟫) := by
    change ⟪b l, (ℝ ∙ v).reflection ((ℝ ∙ b i).reflection (x : E))⟫ = _
    rw [reflect_inner _ _ _ hv, reflect_inner _ _ _ hi, reflect_inner _ _ _ hi]
  refine ⟨pull f, preserves f, ?_, ?_, ?_⟩
  · ext x
    rw [eq]
    change _ = Real.cos t * ⟪b i, (x : E)⟫ - Real.sin t * ⟪b j, (x : E)⟫
    simp only [hc, hs, v, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, b.inner_eq_ite, hj, Ne.symm hj, ↓reduceIte]
    ring
  · ext x
    rw [eq]
    change _ = Real.cos t * ⟪b j, (x : E)⟫ - Real.sin t * -⟪b i, (x : E)⟫
    simp only [hc, hs, v, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, b.inner_eq_ite, hj, ↓reduceIte]
    linear_combination -2 * ⟪b j, (x : E)⟫ * Real.sin_sq_add_cos_sq (t / 2)
  · intro l li lj
    ext x
    rw [eq]
    change _ = ⟪b l, (x : E)⟫
    simp [v, inner_add_right, real_inner_smul_right, b.inner_eq_ite, li, lj]

theorem surface_even (m : Fin d → ℕ) :
    sphereDen d (∑ j, m j) *
      (∫ x : Surface E, ∏ j, ⟪b j, (x : E)⟫ ^ (2 * m j) ∂sphereMeasure E) =
      (sphereMeasure E).real Set.univ * ∏ j, pairCount (m j) := by
  have hu : ∑ j, coord (b j) ^ 2 = 1 := by
    ext x
    simp only [ContinuousMap.sum_apply, ContinuousMap.pow_apply, ContinuousMap.one_apply]
    exact sum_inner_sq_eq_one b x
  have h := even_monomial (surfaceIntegral E) (fun j => coord (b j)) hu
    (rotates_of_symmetry _ _ (plane b)) m
  rw [← integral_one]
  change _ * _ = surfaceIntegral E 1 * _
  rw [← h]
  congr 1
  change _ = ∫ x : Surface E, (∏ j, coord (b j) ^ (2 * m j)) x ∂sphereMeasure E
  simp only [ContinuousMap.prod_apply, ContinuousMap.pow_apply]
  rfl

theorem surface_odd (m : Fin d → ℕ) (i : Fin d) (hi : Odd (m i)) :
    (∫ x : Surface E, ∏ j, ⟪b j, (x : E)⟫ ^ m j ∂sphereMeasure E) = 0 := by
  let f := (ℝ ∙ b i).reflection.trans (LinearIsometryEquiv.neg ℝ)
  have eq (l : Fin d) (x : Surface E) :
      pull f (coord (b l)) x =
      -(2 * ⟪b i, (x : E)⟫ * ⟪b l, b i⟫ - ⟪b l, (x : E)⟫) := by
    change ⟪b l, -(ℝ ∙ b i).reflection (x : E)⟫ = _
    rw [inner_neg_right, reflect_inner _ _ _ (by simp)]
  have flip : pull f (coord (b i)) = -coord (b i) := by
    ext x
    rw [eq, b.inner_eq_ite, ite_eq_left rfl]
    change _ = -⟪b i, (x : E)⟫
    ring
  have fix (l : Fin d) (hl : l ≠ i) : pull f (coord (b l)) = coord (b l) := by
    ext x
    rw [eq, b.inner_eq_ite, ite_eq_right hl, mul_zero, zero_sub, neg_neg]
    rfl
  have h := odd_monomial (surfaceIntegral E) (fun j => coord (b j)) m i hi
    (pull f) (preserves f) flip fix
  change (∫ x : Surface E, (∏ j, coord (b j) ^ m j) x ∂sphereMeasure E) = 0 at h
  simp only [ContinuousMap.prod_apply, ContinuousMap.pow_apply] at h
  exact h

end GramLimit
