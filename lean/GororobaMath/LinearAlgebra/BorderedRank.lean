/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.LinearAlgebra.BorderedKernel
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The rank of a bordered skew matrix

Convention: `Matrix.bordered M p` is the block matrix `[[0, -pᵀ], [p, M]]` on `Unit ⊕ n` of
`GororobaMath.LinearAlgebra.BorderedKernel`, over a field, with `Mᵀ = -M` and the bilinear pairing
`p ⬝ᵥ u`. The image of `M` is the range of `Matrix.mulVecLin M`.

A border outside the image raises the rank by `2`. The image of a skew `M` is the set of the
vectors that pair to `0` with `ker M`, so such a border `p` has a kernel vector `z` with
`p ⬝ᵥ z ≠ 0`, and the bordered kernel is one dimension below `ker M` on a space one dimension
larger. A border `p = M w` keeps the rank when `w ⬝ᵥ M w = 0`: the bordered matrix is
`A M Aᵀ`, with `A` the matrix whose first row is `w` and whose other rows form the identity, and it
contains `M` as a block. The condition holds for every `w` when `2 ≠ 0`. In characteristic `2` the
hypothesis `Mᵀ = -M` allows a symmetric `M` with `w ⬝ᵥ M w ≠ 0`, and the condition stays a
hypothesis.

## Main results

* `Matrix.rank_bordered_of_notMem_range`: a border outside the image adds `2` to the rank, over
  every field.
* `Matrix.rank_bordered_mulVec`: a border `M w` with `w ⬝ᵥ M w = 0` keeps the rank.
* `Matrix.rank_bordered`: both cases over a field with `2 ≠ 0`.
-/

@[expose] public section

namespace Matrix

variable {K : Type*} [Field K] {n : Type*} [Fintype n]

/-- A vector outside the image of a skew matrix pairs with a kernel vector to a nonzero value. -/
theorem exists_mulVec_eq_zero_of_notMem_range {M : Matrix n n K} (hM : Mᵀ = -M) {p : n → K}
    (hp : p ∉ LinearMap.range M.mulVecLin) : ∃ z, M *ᵥ z = 0 ∧ p ⬝ᵥ z ≠ 0 := by
  classical
  obtain ⟨f, hfp, hf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hp inferInstance
  have hdot : ∀ v : n → K, f v = v ⬝ᵥ fun i => f (Pi.single i 1) := by
    intro v
    conv_lhs => rw [pi_eq_sum_univ' v, map_sum]
    simp only [map_smul, smul_eq_mul, dotProduct]
  refine ⟨fun i => f (Pi.single i 1), ?_, by rwa [← hdot]⟩
  have hvec : (fun i => f (Pi.single i 1)) ᵥ* M = 0 := by
    funext j
    have hj : f (M *ᵥ Pi.single j 1) = 0 := by
      have hmem : f (M *ᵥ Pi.single j 1) ∈ (LinearMap.range M.mulVecLin).map f :=
        Submodule.mem_map_of_mem ⟨Pi.single j 1, rfl⟩
      rwa [hf, Submodule.mem_bot] at hmem
    rw [hdot, dotProduct_comm, dotProduct_mulVec, dotProduct_single_one] at hj
    exact hj
  have h := vecMul_transpose M fun i => f (Pi.single i 1)
  rw [hM, vecMul_neg, hvec, neg_zero] at h
  exact h.symm

/-- The rank and the nullity of a bordered matrix add to the size of `M` plus `1`. -/
theorem rank_bordered_add_finrank_ker (M : Matrix n n K) (p : n → K) :
    (bordered M p).rank + Module.finrank K (LinearMap.ker (bordered M p).mulVecLin) =
      Fintype.card n + 1 := by
  have h := LinearMap.finrank_range_add_finrank_ker (bordered M p).mulVecLin
  rw [finrank_range_mulVecLin, Module.finrank_fintype_fun_eq_card, Fintype.card_sum,
    Fintype.card_unit, add_comm 1] at h
  exact h

/-- A border outside the image of a skew matrix raises the rank by `2`, over every field. -/
theorem rank_bordered_of_notMem_range {M : Matrix n n K} (hM : Mᵀ = -M) {p : n → K}
    (hp : p ∉ LinearMap.range M.mulVecLin) : (bordered M p).rank = M.rank + 2 := by
  classical
  obtain ⟨z, hz, hpz⟩ := exists_mulVec_eq_zero_of_notMem_range hM hp
  have h1 := finrank_ker_bordered_add_one M p z hM hz hpz
  have h2 := rank_bordered_add_finrank_ker M p
  have h3 := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [finrank_range_mulVecLin, Module.finrank_fintype_fun_eq_card] at h3
  rw [Matrix.toLin'_apply', Matrix.toLin'_apply'] at h1
  omega

/-- A skew matrix is contained in its bordered matrix, so a border never lowers the rank. -/
theorem rank_le_rank_bordered (M : Matrix n n K) (p : n → K) : M.rank ≤ (bordered M p).rank := by
  have h : (bordered M p).submatrix Sum.inr Sum.inr = M := by
    ext i j
    rfl
  calc M.rank = ((bordered M p).submatrix Sum.inr Sum.inr).rank := by rw [h]
    _ ≤ (bordered M p).rank := rank_submatrix_le_of_finite_width _ _ _

/-- A border `M w` of a skew matrix with `w ⬝ᵥ M w = 0` keeps the rank, over every field. -/
theorem rank_bordered_mulVec {M : Matrix n n K} (hM : Mᵀ = -M) {w : n → K}
    (hw : w ⬝ᵥ M *ᵥ w = 0) : (bordered M (M *ᵥ w)).rank = M.rank := by
  classical
  refine le_antisymm ?_ (rank_le_rank_bordered M _)
  have hrow : w ᵥ* M = -(M *ᵥ w) := by
    rw [← vecMul_transpose, hM, vecMul_neg, neg_neg]
  let A : Matrix (Unit ⊕ n) n K := Matrix.of (Sum.elim (fun _ => w) fun i => Pi.single i 1)
  have hA : bordered M (M *ᵥ w) = A * (M * Aᵀ) := by
    have hinl : ∀ u : Unit, A (Sum.inl u) = w := fun _ => rfl
    have hinr : ∀ i : n, A (Sum.inr i) = Pi.single i 1 := fun _ => rfl
    have hmul : ∀ (r : Unit ⊕ n) (c : Unit ⊕ n), (A * (M * Aᵀ)) r c = A r ⬝ᵥ M *ᵥ A c := by
      intro r c
      rfl
    ext (u | i) (v | j)
    · rw [hmul, hinl, hw]
      rfl
    · rw [hmul, hinl, hinr, dotProduct_mulVec, hrow, dotProduct_single_one]
      rfl
    · rw [hmul, hinl, hinr, single_one_dotProduct]
      rfl
    · rw [hmul, hinr, hinr, single_one_dotProduct, mulVec_single_one]
      rfl
  rw [hA]
  exact (rank_mul_le_right _ _).trans (rank_mul_le_left _ _)

open Classical in
/-- The rank of a bordered skew matrix over a field with `2 ≠ 0`: the rank of the matrix for a
border inside its image, and `2` more for a border outside. -/
theorem rank_bordered (h2 : (2 : K) ≠ 0) {M : Matrix n n K} (hM : Mᵀ = -M) (p : n → K) :
    (bordered M p).rank =
      M.rank + if p ∈ LinearMap.range M.mulVecLin then 0 else 2 := by
  split_ifs with hp
  · obtain ⟨w, rfl⟩ := hp
    have h : w ⬝ᵥ M *ᵥ w = -(w ⬝ᵥ M *ᵥ w) := by
      conv_lhs => rw [dotProduct_mulVec, ← mulVec_transpose, hM, neg_mulVec, neg_dotProduct,
        dotProduct_comm]
    have h' : 2 * (w ⬝ᵥ M *ᵥ w) = 0 := by
      rw [two_mul]
      exact eq_neg_iff_add_eq_zero.1 h
    exact rank_bordered_mulVec hM ((mul_eq_zero.1 h').resolve_left h2)
  · exact rank_bordered_of_notMem_range hM hp

end Matrix
