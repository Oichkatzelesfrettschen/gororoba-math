/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.CzComplexKernel
public import GororobaMath.CayleyDickson.DoublyPureDeterminant

/-!
# The rank of left multiplication by a doubly pure element

Let `y = mk p q` have pure real halves and put `z = p + i q`. The bordered matrix `A(z, w)` of
`Tower.borderedMatrix` has the border `w` and the block `C_z` of left multiplication by `z` on the
imaginary part. The matrix `Tower.kerMatrix p q` is `A(conj z, z)`, the entrywise conjugate of
`A(z, conj z)`, and the real nullity of `y` is twice its complex nullity.

## Main results

* `Tower.finrank_ker_mulLeft_eq_borderedMatrix`: `dim ker L_y = 2 dim ker A(z, conj z)`.
* `Tower.finrank_range_mulLeft_eq_two_mul_rank`: `rank L_y = 2 rank A(z, conj z)`, at every level.
-/

@[expose] public section

namespace CayleyDickson

namespace Tower

open Module Matrix

variable {k : ℕ}

/-- The complex coordinates `z = p + i q` on all indices. -/
noncomputable def complexVector (p q : Tower ℝ k) (b : BitVec k) : ℂ :=
  ((basis ℝ k).repr p b : ℂ) + Complex.I * ((basis ℝ k).repr q b : ℂ)

/-- `kerMatrix p q` is the bordered matrix `A(conj z, z)`. -/
theorem kerMatrix_eq_borderedMatrix {p q : Tower ℝ k} (hp : re k p = 0) (hq : re k q = 0) :
    kerMatrix p q = borderedMatrix (fun b => star (complexVector p q b)) (complexVector p q) := by
  have hp0 : (basis ℝ k).repr p 0#k = 0 := by rw [repr_zero_eq_re, hp]
  have hq0 : (basis ℝ k).repr q 0#k = 0 := by rw [repr_zero_eq_re, hq]
  have hqs : star q = -q := star_eq_neg_of_re_eq_zero hq
  ext i j
  rw [kerMatrix_apply]
  change _ = borderedBV (fun b => star (complexVector p q b)) (complexVector p q) i j
  by_cases hi : i = 0#k
  · subst hi
    by_cases hj : j = 0#k
    · subst hj
      rw [borderedBV_self, e_zero, mul_one, one_mul, hp0, hq0]
      rfl
    · rw [borderedBV_zero_left _ _ hj, repr_e_mul_zero hj, repr_mul_e, BitVec.zero_xor,
        sign_self_of_ne hj]
      apply Complex.ext <;> simp [complexVector]
  by_cases hj : j = 0#k
  · subst hj
    rw [borderedBV_zero_right _ _ hi, e_zero, mul_one, one_mul]
    apply Complex.ext <;> simp [complexVector]
  rw [repr_e_mul_pure hqs hj hi, repr_mul_e, repr_mul_e]
  by_cases hij : i = j
  · subst hij
    rw [borderedBV_self, BitVec.xor_self, hp0, hq0]
    apply Complex.ext <;> simp
  · rw [borderedBV_of_ne _ _ hi hj hij]
    apply Complex.ext <;> simp [complexVector]

open scoped ComplexOrder in
/-- `A(conj z, conj w)` is the entrywise conjugate of `A(z, w)`, so their ranks agree. -/
theorem rank_borderedMatrix_star (z w : BitVec k → ℂ) :
    (borderedMatrix (fun b => star (z b)) fun b => star (w b)).rank =
      (borderedMatrix z w).rank := by
  have h : (borderedMatrix (fun b => star (z b)) fun b => star (w b)) =
      (borderedMatrix z w)ᴴᵀ := by
    ext i j
    exact (map_borderedBV (starRingEnd ℂ) z w i j).symm
  rw [h, Matrix.rank_transpose, Matrix.rank_conjTranspose]

theorem rank_kerMatrix {p q : Tower ℝ k} (hp : re k p = 0) (hq : re k q = 0) :
    (kerMatrix p q).rank =
      (borderedMatrix (complexVector p q) fun b => star (complexVector p q b)).rank := by
  rw [kerMatrix_eq_borderedMatrix hp hq, ← rank_borderedMatrix_star]
  simp only [star_star]

/-- The rank of left multiplication by a doubly pure `y = mk p q` is twice the complex rank of
`A(z, conj z)`, `z = p + i q`, at every level. -/
theorem finrank_range_mulLeft_eq_two_mul_rank {p q : Tower ℝ k} (hp : re k p = 0)
    (hq : re k q = 0) :
    finrank ℝ (LinearMap.range (mulLeft ℝ (k + 1) (mk p q))) =
      2 * (borderedMatrix (complexVector p q) fun b => star (complexVector p q b)).rank := by
  rw [← rank_kerMatrix hp hq]
  have h1 := finrank_ker_mulLeft_mk_eq (star_eq_neg_of_re_eq_zero hp) (star_eq_neg_of_re_eq_zero hq)
  have h2 := LinearMap.finrank_range_add_finrank_ker (mulLeft ℝ (k + 1) (mk p q))
  have h3 := LinearMap.finrank_range_add_finrank_ker (kerMatrix p q).mulVecLin
  rw [Matrix.finrank_range_mulVecLin, finrank_fintype_fun_eq_card] at h3
  have h4 : Fintype.card (BitVec k) = 2 ^ k := by
    rw [← finrank_eq_card_basis (basis ℝ k), finrank_eq]
  rw [finrank_eq, pow_succ] at h2
  omega

/-- The kernel of left multiplication by a doubly pure `y` has twice the complex dimension of the
kernel of `A(z, conj z)`. -/
theorem finrank_ker_mulLeft_eq_borderedMatrix {p q : Tower ℝ k} (hp : re k p = 0)
    (hq : re k q = 0) :
    finrank ℝ (LinearMap.ker (mulLeft ℝ (k + 1) (mk p q))) =
      2 * finrank ℂ (LinearMap.ker
        (borderedMatrix (complexVector p q) fun b => star (complexVector p q b)).mulVecLin) := by
  have h1 := finrank_range_mulLeft_eq_two_mul_rank hp hq
  have h2 := LinearMap.finrank_range_add_finrank_ker (mulLeft ℝ (k + 1) (mk p q))
  have h3 := LinearMap.finrank_range_add_finrank_ker
    (borderedMatrix (complexVector p q) fun b => star (complexVector p q b)).mulVecLin
  rw [Matrix.finrank_range_mulVecLin, finrank_fintype_fun_eq_card] at h3
  have h4 : Fintype.card (BitVec k) = 2 ^ k := by
    rw [← finrank_eq_card_basis (basis ℝ k), finrank_eq]
  rw [finrank_eq, pow_succ] at h2
  omega

end Tower

end CayleyDickson
