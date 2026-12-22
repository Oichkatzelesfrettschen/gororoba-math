/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.BorderedLeftMul
public import GororobaMath.CayleyDickson.PureDoublingTransport
public import GororobaMath.CayleyDickson.SedenionNullityBound
public import GororobaMath.LinearAlgebra.BorderedRank

/-!
# The rank rule for the nullity of a pair of pure elements

Convention: `Tower K k` is the Cayley-Dickson tower over a field `K` whose star is the identity,
with `2 ≠ 0` and, for the pair rule, `I * I = -1` in `K`. An element is pure when `star x = -x`,
equivalently when its coordinate at index `0` vanishes. For a pure `z` the matrix
`C_z = Tower.czMatrix z` is the block of left multiplication by `z` at the nonzero rows and columns,
without the coordinate at index `0`, `Tower.pureCoord z` is the vector of the coordinates of `z`
there, and `Tower.borderDefect z' z` is `0` when `z` lies in the image of `C_z'` and `2` otherwise.

For pure `p` and `q` put `z = p + I q` and `z' = p - I q`. The kernel of left multiplication by
`(p, q)` is the product of the kernels of two blocks (`Tower.finrank_ker_mulLeft_mk_eq_add`). The
matrix of the first block is `[[0, -zᵀ], [z, C_z']]` and that of the second is
`[[0, -z'ᵀ], [z', C_z]]`: each coordinate borders the skew matrix of the other. A border raises the
rank of a skew matrix by `2` outside its image and by `0` inside (`Matrix.rank_bordered`), which
gives

`nullity (p, q) = 2 ^ (k + 1) - rank C_z - rank C_z' - 2 [z ∉ im C_z'] - 2 [z' ∉ im C_z]`.

The statements carry the subtracted terms on the left side. The rule needs neither `z ≠ 0` nor
`z' ≠ 0`: a zero border lies in every image, and a nonzero one lies outside the image of the zero
matrix.

## Main results

* `Tower.toMatrix_kerBlock_submatrix`: the matrix of the block `L p + I R q`.
* `Tower.finrank_ker_kerBlock_add_rank`: the nullity of one block.
* `Tower.nullity_mk_add_rank_add_rank`: the rank rule for a pair of pure elements at every level;
  `Tower.nullity_level_five_add_rank_add_rank` is the case of the 32-dimensional algebra.
* `Tower.nullity_add_rank_add_borderDefect`: `nullity z + rank C_z + 2 [z ∉ im C_z] = 2 ^ k` for one
  pure `z`, null `z` included.
-/

@[expose] public section

namespace CayleyDickson

namespace Tower

universe u

open Module Matrix

variable {K : Type u} [Field K] [StarRing K] [TrivialStar K] {k : ℕ}

/-- The coordinates of `z` at the nonzero indices. -/
noncomputable def pureCoord (z : Tower K k) : NonzeroIndex k → K :=
  fun c => (basis K k).repr z c.1

open Classical in
/-- The rank that the border `z` adds to the skew matrix `C_y`: `0` when `z` lies in the image of
`C_y`, and `2` otherwise. -/
noncomputable def borderDefect (y z : Tower K k) : ℕ :=
  if pureCoord z ∈ LinearMap.range (czMatrix y).mulVecLin then 0 else 2

omit [TrivialStar K] in
theorem borderDefect_of_mem {y z : Tower K k}
    (h : pureCoord z ∈ LinearMap.range (czMatrix y).mulVecLin) : borderDefect y z = 0 :=
  ite_eq_left h

omit [TrivialStar K] in
theorem borderDefect_of_notMem {y z : Tower K k}
    (h : pureCoord z ∉ LinearMap.range (czMatrix y).mulVecLin) : borderDefect y z = 2 :=
  ite_eq_right h

theorem repr_zero_eq_zero_of_star_eq_neg (h2 : (2 : K) ≠ 0) {x : Tower K k} (hx : star x = -x) :
    (basis K k).repr x 0#k = 0 := by
  rw [← re_eq_repr_zero, re_eq_zero_of_star_eq_neg h2 hx]

omit [TrivialStar K] in
/-- The coordinates of `x + a y`. -/
theorem repr_add_smul (x y : Tower K k) (a : K) (i : BitVec k) :
    (basis K k).repr (x + a • y) i = (basis K k).repr x i + a * (basis K k).repr y i := by
  rw [_root_.map_add, _root_.map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]

omit [TrivialStar K] in
/-- The rank of the matrix of an endomorphism of `Tower K k`, reindexed by `borderEquiv`, and its
nullity add to `2 ^ k`. -/
theorem rank_toMatrix_submatrix_add_finrank_ker (f : Tower K k →ₗ[K] Tower K k) :
    ((LinearMap.toMatrix (basis K k) (basis K k) f).submatrix (borderEquiv k)
      (borderEquiv k)).rank + finrank K (LinearMap.ker f) = 2 ^ k := by
  rw [Matrix.rank_submatrix, Matrix.rank_eq_finrank_range_toLin _ (basis K k) (basis K k),
    Matrix.toLin_toMatrix, LinearMap.finrank_range_add_finrank_ker, finrank_eq]

/-- The nullity of an endomorphism whose matrix is `C_y` bordered by `z`. -/
theorem finrank_ker_add_rank_add_borderDefect (h2 : (2 : K) ≠ 0) {f : Tower K k →ₗ[K] Tower K k}
    {y z : Tower K k} (hy : (basis K k).repr y 0#k = 0)
    (hf : (LinearMap.toMatrix (basis K k) (basis K k) f).submatrix (borderEquiv k)
      (borderEquiv k) = Matrix.bordered (czMatrix y) (pureCoord z)) :
    finrank K (LinearMap.ker f) + (czMatrix y).rank + borderDefect y z = 2 ^ k := by
  have h := rank_toMatrix_submatrix_add_finrank_ker f
  rw [hf, Matrix.rank_bordered h2 (czMatrix_transpose hy)] at h
  rw [← h, borderDefect]
  ring

/-- The rank rule for one pure element: `nullity z = 2 ^ k - rank C_z - 2 [z ∉ im C_z]`, for null
`z` too. -/
theorem nullity_add_rank_add_borderDefect (h2 : (2 : K) ≠ 0) {z : Tower K k}
    (hz : star z = -z) : nullity K k z + (czMatrix z).rank + borderDefect z z = 2 ^ k :=
  have hz0 := repr_zero_eq_zero_of_star_eq_neg h2 hz
  finrank_ker_add_rank_add_borderDefect h2 hz0 (mulLeft_matrix_bordered hz0)

/-- For pure `p` and `q` the matrix of the block `L p + I R q` is the skew matrix of `p - I q`
bordered by the coordinates of `p + I q`. -/
theorem toMatrix_kerBlock_submatrix (h2 : (2 : K) ≠ 0) (I : K) {p q : Tower K k}
    (hp : star p = -p) (hq : star q = -q) :
    (LinearMap.toMatrix (basis K k) (basis K k) (kerBlock I p q)).submatrix (borderEquiv k)
        (borderEquiv k) =
      Matrix.bordered (czMatrix (p - I • q)) (pureCoord (p + I • q)) := by
  have hp0 := repr_zero_eq_zero_of_star_eq_neg h2 hp
  have hq0 := repr_zero_eq_zero_of_star_eq_neg h2 hq
  have hentry : ∀ i j : BitVec k, LinearMap.toMatrix (basis K k) (basis K k) (kerBlock I p q) i j =
      (basis K k).repr (kerBlock I p q (e K k j)) i := by
    intro i j
    rw [LinearMap.toMatrix_apply, basis_apply]
  ext (⟨⟩ | r) (⟨⟩ | c)
  · rw [submatrix_apply, borderEquiv_inl, hentry, e_zero, kerBlock_one]
    rw [repr_add_smul, hp0, hq0, mul_zero, add_zero]
    rfl
  · rw [submatrix_apply, borderEquiv_inl, borderEquiv_inr, hentry, kerBlock_apply,
      repr_add_smul, repr_mul_e, repr_e_mul, BitVec.zero_xor, BitVec.xor_zero,
      sign_self_of_ne c.2, negSign_self k c.1 c.2, ite_eq_left rfl]
    change _ = -(basis K k).repr (p + I • q) c.1
    rw [repr_add_smul]
    push_cast
    ring
  · rw [submatrix_apply, borderEquiv_inr, borderEquiv_inl, hentry, e_zero, kerBlock_one]
    rfl
  · have hc : star (e K k c.1) = -e K k c.1 := by rw [star_e, ite_eq_right c.2]
    rw [submatrix_apply, borderEquiv_inr, borderEquiv_inr, hentry,
      kerBlock_apply_of_star_eq_neg I hq hc, repr_add_smul, repr_one_apply,
      ite_eq_right (Ne.symm r.2), mul_zero, add_zero]
    rfl

/-- The nullity of the block `L p + I R q` of pure `p` and `q`: with `z = p + I q` and
`z' = p - I q` it is `2 ^ k - rank C_z' - 2 [z ∉ im C_z']`. The scalar `I` is arbitrary. -/
theorem finrank_ker_kerBlock_add_rank (h2 : (2 : K) ≠ 0) (I : K) {p q : Tower K k}
    (hp : star p = -p) (hq : star q = -q) :
    finrank K (LinearMap.ker (kerBlock I p q)) + (czMatrix (p - I • q)).rank +
      borderDefect (p - I • q) (p + I • q) = 2 ^ k := by
  refine finrank_ker_add_rank_add_borderDefect h2 ?_ (toMatrix_kerBlock_submatrix h2 I hp hq)
  rw [sub_eq_add_neg, ← neg_smul, repr_add_smul, repr_zero_eq_zero_of_star_eq_neg h2 hp,
    repr_zero_eq_zero_of_star_eq_neg h2 hq, mul_zero, add_zero]

/-- The rank rule: over a field with `2 ≠ 0` and `I * I = -1`, for pure `p` and `q` with
`z = p + I q` and `z' = p - I q`,
`nullity (p, q) = 2 ^ (k + 1) - rank C_z - rank C_z' - 2 [z ∉ im C_z'] - 2 [z' ∉ im C_z]`, at every
level. -/
theorem nullity_mk_add_rank_add_rank (h2 : (2 : K) ≠ 0) {I : K} (hI : I * I = -1)
    {p q : Tower K k} (hp : star p = -p) (hq : star q = -q) :
    nullity K (k + 1) (mk p q) + (czMatrix (p + I • q)).rank + (czMatrix (p - I • q)).rank +
      borderDefect (p - I • q) (p + I • q) + borderDefect (p + I • q) (p - I • q) =
        2 ^ (k + 1) := by
  have h := finrank_ker_mulLeft_mk_eq_add h2 hI hp hq
  have h1 := finrank_ker_kerBlock_add_rank h2 I hp hq
  have h1' := finrank_ker_kerBlock_add_rank h2 (-I) hp hq
  rw [neg_smul, sub_neg_eq_add, ← sub_eq_add_neg] at h1'
  rw [nullity, h, pow_succ]
  omega

/-- The rank rule in the 32-dimensional algebra. -/
theorem nullity_level_five_add_rank_add_rank (h2 : (2 : K) ≠ 0) {I : K} (hI : I * I = -1)
    {p q : Tower K 4} (hp : star p = -p) (hq : star q = -q) :
    nullity K 5 (mk p q) + (czMatrix (p + I • q)).rank + (czMatrix (p - I • q)).rank +
      borderDefect (p - I • q) (p + I • q) + borderDefect (p + I • q) (p - I • q) = 32 :=
  nullity_mk_add_rank_add_rank h2 hI hp hq

end Tower

end CayleyDickson
