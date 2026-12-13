/- SPDX-License-Identifier: Apache-2.0 -/
module
public import GororobaMath.CayleyDickson.GramWalsh
public import Mathlib.Data.Matrix.Block
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Tactic.Linarith

/-! # Projected trace bound for a selected spectral prefix -/

@[expose] public section
namespace GramPrefix
open Finset Matrix

variable {ι : Type*} [Fintype ι]

theorem projectionWeight (P : Matrix ι ι ℝ) (ht : Pᵀ = P) (hi : P * P = P)
    (i : ι) : 0 ≤ P i i ∧ P i i ≤ 1 := by
  classical
  have aux (Q : Matrix ι ι ℝ) (htq : Qᵀ = Q) (hiq : Q * Q = Q) : 0 ≤ Q i i := by
    have h : Q * Qᵀ = Q := by rw [htq, hiq]
    rw [← h, Matrix.mul_apply]
    exact sum_nonneg fun j _ => mul_self_nonneg _
  refine ⟨aux P ht hi, ?_⟩
  have h := aux (1 - P) (by rw [transpose_sub, transpose_one, ht])
    (by rw [sub_mul, one_mul, mul_sub, mul_one, hi, sub_self, sub_zero])
  simpa using h

theorem weightedPrefix (x w : ι → ℝ) (s : Finset ι) (t : ℝ) (ht : 0 ≤ t)
    (large : ∀ i ∈ s, t ≤ x i) (small : ∀ i ∉ s, x i ≤ t)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (cap : ∑ i, w i ≤ s.card) :
    ∑ i, x i * w i ≤ ∑ i ∈ s, x i := by
  classical
  have h : ∑ i, (x i - t) * w i ≤ ∑ i, if i ∈ s then x i - t else 0 := by
    apply sum_le_sum
    intro i _
    split
    next hi => exact mul_le_of_le_one_right (sub_nonneg.mpr (large i hi)) (hw i).2
    next hi => exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (small i hi)) (hw i).1
  simp only [sub_mul, sum_sub_distrib, ← mul_sum, sum_ite_mem, univ_inter,
    sum_const, nsmul_eq_mul] at h
  linarith [mul_le_mul_of_nonneg_left cap ht]

theorem kyFan [DecidableEq ι] (G P : Matrix ι ι ℝ) (hg : G.IsHermitian)
    (htp : Pᵀ = P) (hip : P * P = P) (s : Finset ι) (t : ℝ) (ht : 0 ≤ t)
    (large : ∀ i ∈ s, t ≤ hg.eigenvalues i)
    (small : ∀ i ∉ s, hg.eigenvalues i ≤ t) (cap : P.trace ≤ s.card) :
    (G * P).trace ≤ ∑ i ∈ s, hg.eigenvalues i := by
  let U : Matrix ι ι ℝ := hg.eigenvectorUnitary
  let Q := Uᵀ * P * U
  have hu : U * Uᵀ = 1 := by
    rw [← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose]
    exact Unitary.mul_star_self_of_mem hg.eigenvectorUnitary.property
  have htq : Qᵀ = Q := by
    unfold Q
    rw [transpose_mul, transpose_mul, transpose_transpose, htp, Matrix.mul_assoc]
  have hiq : Q * Q = Q := by
    unfold Q
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U, hu, one_mul, ← Matrix.mul_assoc P, hip]
  have hcap : Q.trace ≤ s.card := by
    unfold Q
    rw [trace_mul_cycle, hu, one_mul]
    exact cap
  have he : (G * P).trace = ∑ i, hg.eigenvalues i * Q i i := by
    have hs : G = U * diagonal hg.eigenvalues * Uᵀ := by
      simpa only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp] using
        hg.spectral_theorem
    calc
      _ = (U * diagonal hg.eigenvalues * Uᵀ * P).trace := congrArg (fun M => (M * P).trace) hs
      _ = (diagonal hg.eigenvalues * Q).trace := by
        unfold Q
        simp only [Matrix.mul_assoc]
        rw [trace_mul_comm U]
        simp only [Matrix.mul_assoc]
      _ = _ := by simp [Matrix.trace, diagonal_mul]
  rw [he]
  exact weightedPrefix _ (fun i => Q i i) s t ht large small (projectionWeight Q htq hiq) hcap

theorem blockTrace (A B C D : Matrix ι ι ℝ) :
    (fromBlocks A B C D).trace = A.trace + D.trace := by
  simp [Matrix.trace, Fintype.sum_sum_type]

theorem compressBlocks (L P : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) (A B C D U V : Matrix ι ι ℝ)
    (hg : Lᵀ * L = fromBlocks A B C D)
    (hp : Pᵀ = P) (pp : P * P = P) (hu : Uᵀ = U) (uu : U * U = U)
    (hv : Vᵀ = V) (vv : V * V = V) (cover : fromBlocks U 0 0 V * P = P) :
    (Lᵀ * L * P).trace ≤ (A * U).trace + (D * V).trace := by
  let Q := fromBlocks U (0 : Matrix ι ι ℝ) 0 V
  have hq : Qᵀ = Q := by simp [Q, fromBlocks_transpose, hu, hv]
  have qq : Q * Q = Q := by simp [Q, fromBlocks_multiply, uu, vv]
  have pq : P * Q = P := by
    change Q * P = P at cover
    have h := congrArg Matrix.transpose cover
    rwa [transpose_mul, hp, hq] at h
  have h := GramLimit.projectionTrace L P Q hp hq pp qq pq cover
  rw [trace_mul_cycle, trace_mul_cycle L Q, hg] at h
  rw [hg]
  simpa [Q, fromBlocks_multiply, blockTrace] using h

end GramPrefix
