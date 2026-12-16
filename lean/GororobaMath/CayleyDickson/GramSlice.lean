/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GramQuaternionTail
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # Real singular count of one conjugate pair of quaternion frequencies -/

@[expose] public section
noncomputable section
open Module Matrix
open scoped ComplexConjugate InnerProductSpace
namespace GramLimit.Reflection

abbrev Triple := EuclideanSpace ℂ (Fin 3)

def cross (z : Triple) := Matrix.toEuclideanLin (block z.ofLp)

theorem cross_energy (z v : Triple) :
    ‖cross z v‖ ^ 2 = ‖z‖ ^ 2 * ‖v‖ ^ 2 - ‖inner ℂ z v‖ ^ 2 := by
  have gram : LinearMap.adjoint (cross z) (cross z v) =
      (RCLike.ofReal ‖z‖ ^ 2 : ℂ) • v - inner ℂ z v • z := by
    unfold cross
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    apply WithLp.ofLp_injective 2
    change (block z.ofLp)ᴴ *ᵥ (block z.ofLp *ᵥ v.ofLp) =
      (RCLike.ofReal ‖z‖ ^ 2 : ℂ) • v.ofLp - inner ℂ z v • z.ofLp
    rw [mulVec_mulVec, block_gram, sub_mulVec, smul_mulVec, one_mulVec,
      vecMulVec_mulVec, ← inner_self_eq_norm_sq_to_K (𝕜 := ℂ),
      EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct_comm v.ofLp]
    ext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      dotProduct, Pi.star_apply, RCLike.star_def, mul_comm]
    rfl
  have h := LinearMap.adjoint_inner_right (cross z) v (cross z v)
  rw [gram, inner_sub_right, inner_smul_right, inner_smul_right,
    inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
    ← inner_conj_symm v z] at h
  apply RCLike.ofReal_injective (K := ℂ)
  rw [RCLike.ofReal_sub, RCLike.ofReal_mul, RCLike.ofReal_pow, RCLike.ofReal_pow,
    RCLike.ofReal_pow, RCLike.ofReal_pow]
  rw [RCLike.mul_conj] at h
  exact h.symm

theorem cross_count (z : Triple) (t : ℝ) (ht : 0 ≤ t) :
    excess t ((cross z).restrictScalars ℝ) = if t < ‖z‖ then 4 else 0 := by
  split
  next hz =>
    let U := ℂ ∙ z
    have hu : finrank ℂ U = 1 := finrank_span_singleton (norm_pos_iff.mp (ht.trans_lt hz))
    have hd := U.finrank_add_finrank_orthogonal
    rw [hu, finrank_euclideanSpace, Fintype.card_fin] at hd
    have hv : finrank ℝ ↥Uᗮ = 4 := by
      rw [finrank_real_of_complex]
      omega
    rw [← hv]
    apply count_of_split t _ (U.restrictScalars ℝ) (Uᗮ.restrictScalars ℝ)
    · change finrank ℝ U + finrank ℝ ↥Uᗮ = finrank ℝ Triple
      rw [hv, finrank_real_of_complex U, hu,
        finrank_real_of_complex Triple,
        finrank_euclideanSpace, Fintype.card_fin]
    · intro v h
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp (show v ∈ U from h)
      have hzero : cross z z = 0 := by
        apply norm_eq_zero.mp
        have g := cross_energy z z
        rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_of_nonneg
          (norm_nonneg z)] at g
        nlinarith
      change ‖cross z (a • z)‖ ≤ _
      rw [map_smul, hzero, smul_zero, norm_zero]
      exact mul_nonneg ht (norm_nonneg _)
    · intro v h hne
      have orth := Submodule.mem_orthogonal_singleton_iff_inner_right.mp
        (show v ∈ (ℂ ∙ z)ᗮ from h)
      change _ < ‖cross z v‖
      have g := cross_energy z v
      rw [orth, norm_zero, zero_pow (by decide : 2 ≠ 0), sub_zero, ← mul_pow] at g
      rw [(sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp g]
      exact mul_lt_mul_of_pos_right hz (norm_pos_iff.mpr hne)
  next hz =>
    apply Nat.eq_zero_of_le_zero
    have low (v : Triple) : ‖cross z v‖ ≤ t * ‖v‖ := by
      apply le_of_sq_le_sq _ (mul_nonneg ht (norm_nonneg _))
      rw [cross_energy, mul_pow]
      exact (sub_le_self _ (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (le_of_not_gt hz) 2)
          (sq_nonneg _))
    exact Nat.sInf_le ⟨⊤, by rw [finrank_top, Nat.sub_self], fun v _ => low v⟩

end GramLimit.Reflection
