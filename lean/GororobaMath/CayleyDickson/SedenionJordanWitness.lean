/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.Tower

/-!
# A witness that the Hermitian 3 x 3 matrices over the sedenions are not a Jordan algebra

Convention: `Tower ℤ 4` is the sedenion algebra over the integers of
`GororobaMath.CayleyDickson.Tower`, with the product
`(a, b) (c, d) = (a c - star d b, d a + b star c)` and `star (a, b) = (star a, -b)`. The unit
`e n` below is `Tower.e ℤ 4 n`; its index `n : BitVec 4`, read as an integer, is the index of
`cd_core.cd_sign` of gororoba-quantum, and `Tower.sign 4` is that sign function
(`ci/compare_signs.sh`), so the units, their indices and their products are those of the record
below with no renaming. `star` fixes `e 0 = 1` and negates every other unit (`Tower.star_e`).
A matrix is the function of its row and column in `Fin 3`, with Mathlib's product
`(X * Y) i j = ∑ k, X i k * Y k j`, which uses no associativity of the entries. A matrix is
Hermitian when it equals its conjugate transpose (`Matrix.IsHermitian`): entry `(j, i)` is `star`
of entry `(i, j)`.

The product is `symMul X Y = X * Y + Y * X`, twice the Jordan product
`X ∘ Y = (X * Y + Y * X) / 2`, so the statement needs no division by `2`; the square of `X` is
`symMul X X`, as in the record. Each side of the Jordan identity `(X² ∘ Y) ∘ X = X² ∘ (Y ∘ X)`
is three nested products, so replacing `∘` by `symMul` multiplies both sides by `2 ^ 3 = 8`:
over a ring where `2` is invertible the identity holds for `∘` exactly when it holds for
`symMul`. Over `ℤ` the statement is made with `symMul`.

The pair is the first failing member of the family that
`docs/evidence/cd-derivations-jordan/cd_derivations_jordan.py` of gororoba-quantum checks with
its functions `hermitian` and `jordan`. `ci/compare_jordan_witness.sh` evaluates `X`, `Y`, `X²` and
the two sides of the identity in Lean and with those functions on the same matrices, compares the
16 coordinates of each entry, and rejects a record with one unit or one coordinate changed.
`X` has diagonal `(1, 2, 3)` and the units `e 1`, `e 1`,
`e 12` at the positions `(0, 1)`, `(0, 2)`, `(1, 2)`; `Y` has zero diagonal and the units `e 1`,
`e 2`, `e 3` at the same positions; the entries below the diagonal are the conjugates. The
record finds the identity on that family at the levels up to the octonions and its failure at
the sedenions; this file proves the failure for this one pair at level 4 and states nothing
about other levels.

## Main results

* `SedenionJordan.isHermitian_witnessX`, `SedenionJordan.isHermitian_witnessY`: both matrices
  are Hermitian.
* `SedenionJordan.jordan_defect`: `symMul (symMul X² Y) X - symMul X² (symMul Y X)` is `4` times
  the Hermitian matrix with zero diagonal and the entries `e 2 + e 14`, `-e 2`, `e 3` at
  `(0, 1)`, `(0, 2)`, `(1, 2)`, by evaluation (`decide`).
* `SedenionJordan.jordan_identity_ne`: `X` and `Y` are Hermitian and the two sides of the
  identity differ.
-/

@[expose] public section

namespace CayleyDickson.SedenionJordan

open Tower

/-- Twice the Jordan product of two square matrices, `X * Y + Y * X`: the function `jordan` of
the record. -/
def symMul {n α : Type*} [Fintype n] [Mul α] [AddCommMonoid α] (X Y : Matrix n n α) :
    Matrix n n α :=
  X * Y + Y * X

/-- The record's `X`: diagonal `(1, 2, 3)`, the units `e 1`, `e 1`, `e 12` at `(0, 1)`,
`(0, 2)`, `(1, 2)`, and their conjugates below the diagonal. -/
def witnessX : Matrix (Fin 3) (Fin 3) (Tower ℤ 4) :=
  !![1, e ℤ 4 1#4, e ℤ 4 1#4;
    star (e ℤ 4 1#4), 2, e ℤ 4 12#4;
    star (e ℤ 4 1#4), star (e ℤ 4 12#4), 3]

/-- The record's `Y`: zero diagonal, the units `e 1`, `e 2`, `e 3` at `(0, 1)`, `(0, 2)`,
`(1, 2)`, and their conjugates below the diagonal. -/
def witnessY : Matrix (Fin 3) (Fin 3) (Tower ℤ 4) :=
  !![0, e ℤ 4 1#4, e ℤ 4 2#4;
    star (e ℤ 4 1#4), 0, e ℤ 4 3#4;
    star (e ℤ 4 2#4), star (e ℤ 4 3#4), 0]

theorem isHermitian_witnessX : witnessX.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [witnessX, Matrix.conjTranspose_apply]

theorem isHermitian_witnessY : witnessY.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [witnessY, Matrix.conjTranspose_apply]

/-- Equality of integer sedenions, decided coordinatewise through the `DecidableEq` instance of
`CayleyDickson` at each of the four doubles. -/
local instance : DecidableEq (Tower ℤ 4) :=
  inferInstanceAs (DecidableEq (CayleyDickson (CayleyDickson (CayleyDickson (CayleyDickson ℤ)))))

/-- The Jordan defect of the witness pair: `symMul (symMul X² Y) X - symMul X² (symMul Y X)`,
with `X² = symMul X X`, is `4` times a Hermitian matrix with zero diagonal. One evaluation by
`decide`. -/
theorem jordan_defect :
    symMul (symMul (symMul witnessX witnessX) witnessY) witnessX -
        symMul (symMul witnessX witnessX) (symMul witnessY witnessX) =
      (4 : ℤ) • !![0, e ℤ 4 2#4 + e ℤ 4 14#4, -e ℤ 4 2#4;
        star (e ℤ 4 2#4 + e ℤ 4 14#4), 0, e ℤ 4 3#4;
        star (-e ℤ 4 2#4), star (e ℤ 4 3#4), 0] := by
  decide

/-- The Hermitian 3 x 3 matrices over the integer sedenions fail the Jordan identity
`(X² ∘ Y) ∘ X = X² ∘ (Y ∘ X)` for the product `symMul X Y = X * Y + Y * X` (twice the Jordan
product) and `X² = symMul X X`: the Hermitian pair `witnessX`, `witnessY` gives two different
sides. -/
theorem jordan_identity_ne :
    witnessX.IsHermitian ∧ witnessY.IsHermitian ∧
      symMul (symMul (symMul witnessX witnessX) witnessY) witnessX ≠
        symMul (symMul witnessX witnessX) (symMul witnessY witnessX) := by
  refine ⟨isHermitian_witnessX, isHermitian_witnessY, fun h => ?_⟩
  have hd := jordan_defect
  rw [h, sub_self] at hd
  exact absurd hd (by decide)

end CayleyDickson.SedenionJordan
