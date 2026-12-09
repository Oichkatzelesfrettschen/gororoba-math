/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.AlternativeIdentities
public import GororobaMath.CayleyDickson.BasisIsometry

/-!
# The alternativity defect is the Gram defect of left multiplication

Convention: the product of `Tower R k` is the Cayley-Dickson product of
`GororobaMath.CayleyDickson.Tower`, `(a, b) (c, d) = (a c - star d b, d a + b star c)`, over a
commutative ring with the identity as star; `Tower.dot k` is the trace form, `Tower.basis R k` the
basis indexed by `BitVec k`, and the matrix of a linear map has entry `(i, j)` equal to the
coordinate at `i` of the image of `e j` (`LinearMap.toMatrix_apply`).

`Tower.star_mul_mul_sub_eq` states `star a * (a * y) - dot a a • y = a * a * y - a * (a * y)` at
every level. With the matrix form of the adjoint identity, `L_(star a) = (L_a)ᵀ`
(`Tower.toMatrix_mulLeft_star`), the left alternativity defect `a (a y) - (a a) y` is
`(dot a a • 1 - (L_a)ᵀ L_a) y`: it vanishes for every `y` exactly when the Gram matrix of `L_a` is
`dot a a` times the identity. Each column of `L_a` is the image `a * e j` of a basis unit, whose
trace form with itself is `dot a a` (`Tower.dot_mul_e_self`), so the Gram matrix has trace
`2 ^ k * dot a a` at every level. Over the reals these give the averages of the defect over the
unit sphere that `docs/evidence/cd-random-defect-spectral/README.md` of gororoba-quantum computes.

## Main results

* `Tower.mulLeft_mul_self_sub_mulLeft`: `L_a L_a - L_(a a) = dot a a • 1 - L_(star a) L_a`.
* `Tower.toMatrix_mulLeft_mul_self_sub_mulLeft`: the same in the basis,
  `dot a a • 1 - (L_a)ᵀ L_a`.
* `Tower.trace_transpose_mul_toMatrix_mulLeft`: `trace ((L_a)ᵀ L_a) = 2 ^ k * dot a a`.
-/

@[expose] public section

namespace CayleyDickson

namespace Tower

universe u

variable {R : Type u} [CommRing R] [StarRing R] [TrivialStar R] {k : ℕ}

/-- The left alternativity defect of `a` as a linear map: `L_a L_a - L_(a a)` is
`dot a a • 1 - L_(star a) L_a`, at every level over every commutative ring with the identity as
star. -/
theorem mulLeft_mul_self_sub_mulLeft (a : Tower R k) :
    mulLeft R k a * mulLeft R k a - mulLeft R k (a * a) =
      dot k a a • (1 : Module.End R (Tower R k)) - mulLeft R k (star a) * mulLeft R k a := by
  ext y
  simp only [LinearMap.sub_apply, Module.End.mul_apply, mulLeft_apply, LinearMap.smul_apply,
    Module.End.one_apply]
  rw [← neg_sub (a * a * y), ← star_mul_mul_sub_eq a y, neg_sub]

/-- The matrix of the left alternativity defect in the basis is `dot a a • 1 - (L_a)ᵀ L_a`. -/
theorem toMatrix_mulLeft_mul_self_sub_mulLeft (a : Tower R k) :
    LinearMap.toMatrix (basis R k) (basis R k)
        (mulLeft R k a * mulLeft R k a - mulLeft R k (a * a)) =
      dot k a a • (1 : Matrix (BitVec k) (BitVec k) R) -
        (LinearMap.toMatrix (basis R k) (basis R k) (mulLeft R k a)).transpose *
          LinearMap.toMatrix (basis R k) (basis R k) (mulLeft R k a) := by
  rw [mulLeft_mul_self_sub_mulLeft, map_sub, map_smul, LinearMap.toMatrix_one,
    LinearMap.toMatrix_mul, toMatrix_mulLeft_star]

/-- The Gram matrix of left multiplication by `a` has trace `2 ^ k * dot a a`: each column
`a * e j` has trace form `dot a a` with itself. -/
theorem trace_transpose_mul_toMatrix_mulLeft (a : Tower R k) :
    ((LinearMap.toMatrix (basis R k) (basis R k) (mulLeft R k a)).transpose *
        LinearMap.toMatrix (basis R k) (basis R k) (mulLeft R k a)).trace =
      2 ^ k * dot k a a := by
  have hcol (j : BitVec k) :
      ((LinearMap.toMatrix (basis R k) (basis R k) (mulLeft R k a)).transpose *
          LinearMap.toMatrix (basis R k) (basis R k) (mulLeft R k a)) j j = dot k a a := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, LinearMap.toMatrix_apply,
      mulLeft_apply, basis_apply]
    rw [← dot_eq_sum_repr, dot_mul_e_self]
  have hcard : Fintype.card (BitVec k) = 2 ^ k := by
    rw [Fintype.card_congr BitVec.equivFin.toEquiv, Fintype.card_fin]
  simp only [Matrix.trace, Matrix.diag, hcol, Finset.sum_const, Finset.card_univ, hcard,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

end Tower

end CayleyDickson
