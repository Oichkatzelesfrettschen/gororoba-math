/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GramInterlace
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # The trace derivative through repeated eigenvalues

Squared overlaps distribute the scalar Taylor estimate between two orthonormal
eigenbases. The squared eigenvalue gap times that weight is the squared matrix
entry of the perturbation between those bases.
-/

@[expose] public section
noncomputable section
open Module LinearMap Finset MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace GramLimit

theorem primitive_error {f : ℝ → ℝ} {L : ℝ} (hf : Integrable f)
    (hL : 0 ≤ L) (lip : ∀ x y, |f y - f x| ≤ L * |y - x|) (x y : ℝ) :
    |(∫ t in Set.Iio y, f t) - (∫ t in Set.Iio x, f t) - (y - x) * f x| ≤
      L * (y - x)^2 := by
  rw [intervalIntegral.integral_Iio_sub_Iio' hf.integrableOn hf.integrableOn,
    ← smul_eq_mul, ← intervalIntegral.integral_const,
    ← intervalIntegral.integral_sub hf.intervalIntegrable intervalIntegrable_const,
    ← Real.norm_eq_abs]
  have h (t : ℝ) (ht : t ∈ Set.uIoc x y) : ‖f t - f x‖ ≤ L * |y - x| := by
    rw [Real.norm_eq_abs]
    refine (lip x t).trans (mul_le_mul_of_nonneg_left ?_ hL)
    rcases le_total x y with h | h
    · rw [Set.uIoc_of_le h] at ht
      rw [abs_of_pos (sub_pos.mpr ht.1), abs_of_nonneg (sub_nonneg.mpr h)]
      linarith [ht.2]
    · rw [Set.uIoc_of_ge h] at ht
      rw [abs_of_nonpos (sub_nonpos.mpr ht.2), abs_of_nonpos (sub_nonpos.mpr h)]
      linarith [ht.1]
  exact (intervalIntegral.norm_integral_le_of_norm_le_const h).trans_eq
    (by rw [mul_assoc, ← sq, sq_abs])

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {A B : E →ₗ[ℝ] E}

private theorem row_error (b : B.IsSymmetric) {v : E} (hv : ‖v‖ = 1)
    {x : ℝ} (hx : A v = x • v) {f : ℝ → ℝ} {L : ℝ} (hf : Integrable f)
    (hL : 0 ≤ L) (lip : ∀ s t, |f t - f s| ≤ L * |t - s|) :
    |(∑ j, (∫ t in Set.Iio (b.eigenvalues rfl j), f t) *
      ⟪b.eigenvectorBasis rfl j, v⟫ ^ 2) - (∫ t in Set.Iio x, f t) -
      f x * ⟪v, (B - A) v⟫| ≤ L * ‖(B - A) v‖^2 := by
  let u := b.eigenvectorBasis rfl
  have h (j) : ⟪u j, (B - A) v⟫ = (b.eigenvalues rfl j - x) * ⟪u j, v⟫ := by
    have e := b.eigenvectorBasis_apply_self_apply rfl v j
    simp only [OrthonormalBasis.repr_apply_apply, RCLike.ofReal_real_eq_id, id_eq] at e
    rw [LinearMap.sub_apply, inner_sub_right, hx, real_inner_smul_right, sub_mul, e]
  have one : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  have scale : (∫ t in Set.Iio x, f t) = (∫ t in Set.Iio x, f t) * ⟪v, v⟫ := by
    rw [one, mul_one]
  rw [scale, ← u.sum_inner_mul_inner v v, ← u.sum_inner_mul_inner v ((B - A) v),
    ← real_inner_self_eq_norm_sq, ← u.sum_inner_mul_inner ((B - A) v) ((B - A) v),
    mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [real_inner_comm (u j) v, real_inner_comm (u j) ((B - A) v), h]
  have bound := mul_le_mul_of_nonneg_right (primitive_error hf hL lip x
    (b.eigenvalues rfl j)) (sq_nonneg ⟪u j, v⟫)
  have eq (z : ℝ) : |z * ⟪u j, v⟫ ^ 2| = |z| * ⟪u j, v⟫ ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg ⟪u j, v⟫)]
  rw [← eq] at bound
  convert bound using 1
  · congr 1
    unfold u
    ring
  · ring

theorem trace_error (a : A.IsSymmetric) (b : B.IsSymmetric)
    {f : ℝ → ℝ} {L : ℝ} (hf : Integrable f)
    (hL : 0 ≤ L) (lip : ∀ s t, |f t - f s| ≤ L * |t - s|) :
    |primitiveSum b f - primitiveSum a f -
      ∑ i, f (a.eigenvalues rfl i) *
        ⟪a.eigenvectorBasis rfl i, (B - A) (a.eigenvectorBasis rfl i)⟫| ≤
      L * ∑ i, ‖(B - A) (a.eigenvectorBasis rfl i)‖^2 := by
  let u := a.eigenvectorBasis rfl
  let v := b.eigenvectorBasis rfl
  have h : primitiveSum b f = ∑ i, ∑ j, (∫ t in Set.Iio (b.eigenvalues rfl j), f t) *
      ⟪v j, u i⟫ ^ 2 := by
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [← mul_sum]
    have he : ∑ i, ⟪v j, u i⟫ ^ 2 = 1 := by
      calc
        _ = ⟪v j, v j⟫ := by
          rw [← u.sum_inner_mul_inner]
          exact sum_congr rfl fun i _ => by rw [sq, real_inner_comm (u i)]
        _ = 1 := by rw [real_inner_self_eq_norm_sq, v.orthonormal.1, one_pow]
    rw [he, mul_one]
  rw [h, primitiveSum, ← sum_sub_distrib, ← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  have hx := a.apply_eigenvectorBasis rfl i
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hx
  exact row_error b (u.orthonormal.1 i) hx hf hL lip

/-- The derivative of the primitive trace along any symmetric affine line.
The argument uses neither a choice of continuous eigenvectors nor a spectral gap. -/
theorem primitive_deriv (A D : E →ₗ[ℝ] E) (sym : ∀ t : ℝ, (A + t • D).IsSymmetric)
    {f : ℝ → ℝ} {L : ℝ} (hf : Integrable f) (hL : 0 ≤ L)
    (lip : ∀ s t, |f t - f s| ≤ L * |t - s|) (x : ℝ) :
    HasDerivAt (fun t => primitiveSum (sym t) f)
      (∑ i, f ((sym x).eigenvalues rfl i) *
        ⟪(sym x).eigenvectorBasis rfl i, D ((sym x).eigenvectorBasis rfl i)⟫) x := by
  let u := (sym x).eigenvectorBasis rfl
  let d := ∑ i, f ((sym x).eigenvalues rfl i) * ⟪u i, D (u i)⟫
  let K := L * ∑ i, ‖D (u i)‖^2
  rw [hasDerivAt_iff_tendsto_slope_zero, ← tendsto_sub_nhds_zero_iff]
  have ht : Tendsto (fun t : ℝ => K * |t|) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := K)).mul
      (tendsto_id.mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ) (a := 0))).abs
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ne : t ≠ 0 := ht
  have h := trace_error (sym x) (sym (x + t)) hf hL lip
  have he : A + (x + t) • D - (A + x • D) = t • D := by rw [add_smul]; abel
  rw [he] at h
  simp only [LinearMap.smul_apply, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, mul_left_comm (f _) t, ← mul_sum] at h
  change ‖t⁻¹ • (primitiveSum (sym (x + t)) f - primitiveSum (sym x) f) - d‖ ≤ _
  rw [smul_eq_mul, Real.norm_eq_abs, show ∀ z : ℝ, t⁻¹ * z - d = t⁻¹ * (z - t*d)
    from fun z => by field_simp, abs_mul, abs_inv]
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ |t|⁻¹)).trans_eq ?_
  unfold K u
  rw [← sq_abs t]
  field_simp

end GramLimit
