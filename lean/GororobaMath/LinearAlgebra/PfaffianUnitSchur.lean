/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.LinearAlgebra.PfaffianBlockSpecialization
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The Pfaffian of a block matrix with a unit pivot

Convention: as in `GororobaMath.LinearAlgebra.PfaffianBlock`, a matrix is alternating when
`A i j = -A j i` and `A i i = 0` for all indices, and `pfaffianAux A l` is the Pfaffian on the
indices of the list `l` in list order. The matrix `T = fromBlocks B X (-Xᵀ) D` carries a `6 × 6`
alternating block `B` on its leading indices and an alternating block `D` on its complement
indices. The Schur complement of `B` in `T` is `D + Xᵀ * B⁻¹ * X`.

`Matrix.schur_pfaffian_six_universal` states the Schur law without an inverse: the Pfaffian of
`det B • D + Xᵀ * adjugate B * X` is `Pf B ^ 3` times the Pfaffian of `T`. When `Pf B` is a
unit, `det B = Pf B ^ 2` is a unit, `B⁻¹ = (det B)⁻¹ • adjugate B`, and scaling a `4 × 4`
matrix by `det B` scales its Pfaffian by `det B ^ 2 = Pf B ^ 4`. One factor `Pf B ^ 3` cancels
and leaves the Schur law with the inverse.

## Main results

* `Matrix.isUnit_pfaffian_iff_isUnit_det_fin_six`: for alternating `B` of size `6`, `Pf B` is a
  unit exactly when `det B` is a unit.
* `Matrix.pfaffian_six_block_of_isUnit`: for alternating `B` of size `6` with `Pf B` a unit
  and alternating `D` over any commutative ring, the Pfaffian of `T` on the six leading indices
  followed by four complement indices `a, b, c, d` is `Pf B` times the Pfaffian of
  `D + Xᵀ * B⁻¹ * X` on `[a, b, c, d]`.
-/

@[expose] public section

namespace Matrix

/-- For alternating `B` of size `6`, `Pf B` is a unit exactly when `det B` is a unit:
`det B = Pf B ^ 2` by `det_eq_pfaffian_sq_fin_six`, and a square is a unit exactly when its base
is. The determinant-square identity is proved at the sizes `2`, `4` and `6`, so the conversion
stands at size `6`. -/
theorem isUnit_pfaffian_iff_isUnit_det_fin_six {R : Type*} [CommRing R]
    (B : Matrix (Fin 6) (Fin 6) R) (hBs : ∀ i j, B i j = -B j i) (hBd : ∀ i, B i i = 0) :
    IsUnit (pfaffian B) ↔ IsUnit B.det := by
  rw [det_eq_pfaffian_sq_fin_six B hBs hBd, isUnit_pow_iff two_ne_zero]

/-- With `Pf B` a unit, the Pfaffian of `[[B, X], [-Xᵀ, D]]` on the six leading indices and the
complement indices `a, b, c, d` is `Pf B` times the Pfaffian of the Schur complement
`D + Xᵀ * B⁻¹ * X` on `[a, b, c, d]`: the cleared law `schur_pfaffian_six_universal` with the
unit `Pf B ^ 3` cancelled. The hypotheses `hDs` and `hDd` on `D` enter only through
`schur_pfaffian_six_universal`, which states the cleared law for alternating `D`. -/
theorem pfaffian_six_block_of_isUnit {R : Type*} [CommRing R] {κ : Type*}
    (B : Matrix (Fin 6) (Fin 6) R) (X : Matrix (Fin 6) κ R) (D : Matrix κ κ R)
    (hBs : ∀ i j, B i j = -B j i) (hBd : ∀ i, B i i = 0)
    (hDs : ∀ i j, D i j = -D j i) (hDd : ∀ i, D i i = 0)
    (hu : IsUnit (pfaffian B)) (a b c d : κ) :
    pfaffianAux (Matrix.fromBlocks B X (-Xᵀ) D)
        ((List.finRange 6).map Sum.inl ++ [Sum.inr a, Sum.inr b, Sum.inr c, Sum.inr d]) =
      pfaffian B * pfaffianAux (D + Xᵀ * B⁻¹ * X) [a, b, c, d] := by
  have hdet : B.det = pfaffian B ^ 2 := det_eq_pfaffian_sq_fin_six B hBs hBd
  have hdetU : IsUnit B.det := (isUnit_pfaffian_iff_isUnit_det_fin_six B hBs hBd).mp hu
  have hinv : B.det • B⁻¹ = B.adjugate := by
    rw [Matrix.inv_def, smul_smul, Ring.mul_inverse_cancel _ hdetU, one_smul]
  have hS : B.det • (D + Xᵀ * B⁻¹ * X) = B.det • D + Xᵀ * B.adjugate * X := by
    rw [← hinv, Matrix.mul_smul, Matrix.smul_mul, smul_add]
  have h4 : pfaffianAux (B.det • (D + Xᵀ * B⁻¹ * X)) [a, b, c, d] =
      B.det ^ 2 * pfaffianAux (D + Xᵀ * B⁻¹ * X) [a, b, c, d] := by
    have h := pfaffianAux_smul_of_even B.det (D + Xᵀ * B⁻¹ * X) [a, b, c, d] (by simp)
    rw [show ([a, b, c, d] : List κ).length / 2 = 2 by simp] at h
    exact h
  have h := schur_pfaffian_six_universal B X D hBs hBd hDs hDd a b c d
  rw [← hS, h4, hdet] at h
  refine (hu.pow 3).mul_right_inj.mp ?_
  rw [← h]
  ring

open SchurUniversal in
/-- The standard symplectic block over `ℤ` has `Pf B = 1`, a unit, so the lemma applies to every
alternating `D` and every cross block `X`. -/
example (X : Matrix (Fin 6) (Fin 4) ℤ) (D : Matrix (Fin 4) (Fin 4) ℤ)
    (hDs : ∀ i j, D i j = -D j i) (hDd : ∀ i, D i i = 0) :
    pfaffianAux (fromBlocks (stdBlocks (1 : ℤ) 1 1) X (-Xᵀ) D)
        ((List.finRange 6).map Sum.inl ++ [Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3]) =
      pfaffian (stdBlocks (1 : ℤ) 1 1) *
        pfaffianAux (D + Xᵀ * (stdBlocks (1 : ℤ) 1 1)⁻¹ * X) [0, 1, 2, 3] :=
  pfaffian_six_block_of_isUnit _ X D (stdBlocks_skew _ _ _) (stdBlocks_diag _ _ _) hDs hDd
    (by rw [pfaffian_stdBlocks]; simp) 0 1 2 3

end Matrix
