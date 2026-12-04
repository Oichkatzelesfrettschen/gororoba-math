/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.LinearAlgebra.PfaffianBlock
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Schur reduction of a Pfaffian modulo the ideal of four-Pfaffians

Convention: as in `GororobaMath.LinearAlgebra.Pfaffian`, a matrix `A` is skew when
`A i j = -A j i` for all indices and alternating when also `A i i = 0`, and `pfaffianAux A l` is
the Pfaffian on the indices of the list `l` in list order. The block-diagonal matrix
`fromBlocks B 0 0 S` carries `B` on the left indices `Sum.inl i` and `S` on the right indices
`Sum.inr k`.

On a list of left indices followed by a list of right indices, the Pfaffian of the
block-diagonal matrix is the Pfaffian of `B` on the first list times the Pfaffian of `S` on the
second: the zero off-diagonal block decouples the two lists by `pfaffianAux_append_of_zero`, and
`pfaffianAux_reindex` reads each factor on its own block.

For a skew block `B` with `det B` a unit, the matrix `[[B, X], [-Xᵀ, D]]` is congruent to the
block-diagonal matrix with blocks `B` and the Schur complement `D + Xᵀ * B⁻¹ * X`, through the
unipotent matrix `E = [[1, B⁻¹ * X], [0, 1]]`. Skewness of `B` gives `(B⁻¹)ᵀ * B = -1`, which
turns the lower-left block of `Eᵀ * diag(B, D + Xᵀ * B⁻¹ * X)` into `-Xᵀ` and cancels the Schur
correction in the lower-right block.

## Main results

* `Matrix.pfaffianAux_fromBlocks_zero_append`: the Pfaffian of `fromBlocks B 0 0 S` on
  `l₁.map Sum.inl ++ l₂.map Sum.inr` is `pfaffianAux B l₁ * pfaffianAux S l₂`, for any index
  types and without skewness.
* `Matrix.fromBlocks_eq_transpose_mul_fromBlocks_mul`: for skew `B` with `IsUnit B.det`,
  `fromBlocks B X (-Xᵀ) D = Eᵀ * fromBlocks B 0 0 (D + Xᵀ * B⁻¹ * X) * E` with
  `E = fromBlocks 1 (B⁻¹ * X) 0 1`.
-/

@[expose] public section

namespace Matrix

variable {R : Type*} [CommRing R]

/-- The Pfaffian of a block-diagonal matrix on a list of left indices followed by a list of right
indices is the product of the Pfaffians of the two blocks on the two lists: every entry between a
left and a right index lies in a zero block. -/
theorem pfaffianAux_fromBlocks_zero_append {ι κ : Type*} (B : Matrix ι ι R) (S : Matrix κ κ R)
    (l₁ : List ι) (l₂ : List κ) :
    pfaffianAux (fromBlocks B 0 0 S) (l₁.map Sum.inl ++ l₂.map Sum.inr) =
      pfaffianAux B l₁ * pfaffianAux S l₂ := by
  rw [pfaffianAux_append_of_zero (fromBlocks B 0 0 S)]
  · rw [← pfaffianAux_reindex (fromBlocks B 0 0 S) Sum.inl _ l₁ rfl,
      ← pfaffianAux_reindex (fromBlocks B 0 0 S) Sum.inr _ l₂ rfl]
    rfl
  · intro x hx y hy
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
    rfl

/-- Block factorization through the Schur complement: for skew `B` with `det B` a unit,
`[[B, X], [-Xᵀ, D]] = Eᵀ * diag(B, D + Xᵀ * B⁻¹ * X) * E` for `E = [[1, B⁻¹ * X], [0, 1]]`.
Skewness of `B` gives `(B⁻¹)ᵀ * B = -1`. -/
theorem fromBlocks_eq_transpose_mul_fromBlocks_mul {n κ : Type*} [Fintype n] [DecidableEq n]
    [Fintype κ] [DecidableEq κ] (B : Matrix n n R) (X : Matrix n κ R) (D : Matrix κ κ R)
    (hBs : ∀ i j, B i j = -B j i) (hB : IsUnit B.det) :
    fromBlocks B X (-Xᵀ) D =
      (fromBlocks 1 (B⁻¹ * X) 0 1)ᵀ * fromBlocks B 0 0 (D + Xᵀ * B⁻¹ * X) *
        fromBlocks 1 (B⁻¹ * X) 0 1 := by
  have hBT : Bᵀ = -B := by
    ext i j
    rw [transpose_apply, neg_apply, hBs j i]
  have hT : B⁻¹ᵀ * B = -1 := by
    have h : (Bᵀ * B⁻¹)ᵀ = B⁻¹ᵀ * B := by rw [transpose_mul, transpose_transpose]
    rw [← h, hBT, Matrix.neg_mul, mul_nonsing_inv _ hB, transpose_neg, transpose_one]
  rw [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
  simp only [transpose_one, transpose_zero, transpose_mul, Matrix.one_mul, Matrix.zero_mul,
    Matrix.mul_zero, Matrix.mul_one, add_zero, zero_add]
  rw [mul_nonsing_inv_cancel_left _ _ hB, Matrix.mul_assoc, hT]
  congr 1
  · simp
  · simp only [Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, Matrix.mul_assoc]
    abel

end Matrix
