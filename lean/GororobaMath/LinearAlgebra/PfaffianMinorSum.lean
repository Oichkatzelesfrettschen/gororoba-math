/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.LinearAlgebra.PfaffianForm
public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Minor summation for the Pfaffian

Convention: as in `GororobaMath.LinearAlgebra.Pfaffian`, a matrix `A` is skew when
`A i j = -A j i` for all indices, and `pfaffianAux A l` is the Pfaffian on the indices of the
list `l` in list order. The Gram form of a square matrix `A` over `R` pairs two vectors
`x y : ι → R` to `x ⬝ᵥ (A *ᵥ y)`; for skew `A` it is skew. For `P : Matrix ι κ R`, the entry of
`Pᵀ * A * P` at `(a, b)` is the Gram form at the columns `a` and `b` of `P`.

Over a ring in which `2` is left-regular, the Pfaffian of the Gram form on the list of `n`
vectors `v 0, ..., v (n - 1)` is an alternating multilinear map in `v`. Additivity and
homogeneity in one vector come from `pfaffianAux_append_add` and `pfaffianAux_append_smul` at
the position of that vector, and a repeated vector gives `0` by
`pfaffianAux_eq_zero_of_not_nodup`.

The basis `Basis.exteriorPower` of `⋀[R]^n (ι → R)`, indexed by the `n`-element subsets of a
linearly ordered finite `ι`, expands every alternating map at `n` vectors as a sum over those
subsets: the coefficient of a subset is the minor of the coordinate matrix on that subset, and
the value is the map at the standard basis vectors of the subset in increasing order. At the
columns of `P` the value is the Pfaffian of `A` on the subset, and the expansion is the minor
summation formula.

## Main results

* `Matrix.dotProduct_mulVec_skew`: the Gram form of a skew matrix is skew.
* `Matrix.ofFn_update_eq_take_append`: the list of a family with one entry replaced, split at
  that entry.
* `Matrix.pfaffianAlternatingMap`: the Pfaffian of the Gram form as an alternating map
  `(ι → R) [⋀^Fin n]→ₗ[R] R`, for skew `A` and left-regular `2`.
* `Matrix.alternatingMap_apply_eq_sum_det`: the expansion of an alternating map on `ι → R` over
  the `n`-element subsets of `ι`, with minors of the coordinate matrix as coefficients.
* `Matrix.pfaffianAux_mul_mul_ofFn_of_isLeftRegular`: minor summation for skew `A` over a ring
  in which `2` is left-regular, summed over `Set.powersetCard ι n`.
-/

@[expose] public section

namespace Matrix

variable {R : Type*} [CommRing R]

/-- The Gram form `x ⬝ᵥ (A *ᵥ y)` of a skew matrix is skew. -/
theorem dotProduct_mulVec_skew {ι : Type*} [Fintype ι] (A : Matrix ι ι R)
    (hAs : ∀ i j, A i j = -A j i) (x y : ι → R) :
    x ⬝ᵥ (A *ᵥ y) = -(y ⬝ᵥ (A *ᵥ x)) := by
  have hT : Aᵀ = -A := by
    ext i j
    rw [transpose_apply, neg_apply, hAs j i]
  rw [dotProduct_mulVec, ← mulVec_transpose, hT, neg_mulVec, neg_dotProduct, dotProduct_comm]

/-- The list of a family with the entry at `i` replaced by `x` is the part of the list before
`i`, then `x`, then the part after `i`. -/
theorem ofFn_update_eq_take_append {α : Type*} {n : ℕ} [DecidableEq (Fin n)] (v : Fin n → α)
    (i : Fin n) (x : α) :
    List.ofFn (Function.update v i x) =
      (List.ofFn v).take i ++ x :: (List.ofFn v).drop (i + 1) := by
  have h : List.ofFn (Function.update v i x) = (List.ofFn v).set i x := by
    refine List.ext_getElem (by simp) fun k h1 h2 => ?_
    simp only [List.getElem_ofFn, List.getElem_set, Function.update_apply, Fin.ext_iff]
    by_cases hk : (i : ℕ) = k
    · simp [hk]
    · simp [hk, Ne.symm hk]
  rw [h, List.set_eq_take_append_cons_drop]
  simp only [List.length_ofFn, Fin.is_lt, ↓reduceIte]

/-- For a skew matrix `A` over a ring in which `2` is left-regular, the Pfaffian of the Gram
form `x ⬝ᵥ (A *ᵥ y)` on the list of `n` vectors of `ι → R` is alternating and multilinear in
the vectors. -/
def pfaffianAlternatingMap {ι : Type*} [Fintype ι] (A : Matrix ι ι R)
    (hAs : ∀ i j, A i j = -A j i) (hreg : IsLeftRegular (2 : R)) (n : ℕ) :
    (ι → R) [⋀^Fin n]→ₗ[R] R where
  toFun v := pfaffianAux (fun x y => x ⬝ᵥ (A *ᵥ y)) (List.ofFn v)
  map_update_add' v i x y := by
    simp only [ofFn_update_eq_take_append]
    exact pfaffianAux_append_add _ (fun x y z => add_dotProduct x y _)
      (dotProduct_mulVec_skew A hAs) _ _ _ _
  map_update_smul' v i c x := by
    simp only [ofFn_update_eq_take_append, smul_eq_mul]
    exact pfaffianAux_append_smul _ (fun c x z => by rw [smul_dotProduct, smul_eq_mul])
      (dotProduct_mulVec_skew A hAs) _ _ _ _
  map_eq_zero_of_eq' v i j hij hne :=
    pfaffianAux_eq_zero_of_not_nodup _ (dotProduct_mulVec_skew A hAs) hreg _
      (fun h => hne (List.nodup_ofFn.mp h hij))

/-- The value of `pfaffianAlternatingMap` at `n` vectors is the Pfaffian of the Gram form on
their list. -/
theorem pfaffianAlternatingMap_apply {ι : Type*} [Fintype ι] (A : Matrix ι ι R)
    (hAs : ∀ i j, A i j = -A j i) (hreg : IsLeftRegular (2 : R)) {n : ℕ} (v : Fin n → ι → R) :
    pfaffianAlternatingMap A hAs hreg n v =
      pfaffianAux (fun x y => x ⬝ᵥ (A *ᵥ y)) (List.ofFn v) := rfl

/-- Expansion of an alternating map on `ι → R` at `n` vectors over the `n`-element subsets of
`ι`: the term of a subset `s` is the minor of the coordinate matrix `v i k` on the columns `s`
in increasing order, times the map at the standard basis vectors of `s` in increasing order. The
coefficients are the coordinates of `ιMulti v` in the basis `Basis.exteriorPower` of
`⋀[R]^n (ι → R)`. -/
theorem alternatingMap_apply_eq_sum_det {ι : Type*} [Fintype ι] [LinearOrder ι] {N : Type*}
    [AddCommGroup N] [Module R N] {n : ℕ} (f : (ι → R) [⋀^Fin n]→ₗ[R] N) (v : Fin n → ι → R) :
    f v = ∑ s : Set.powersetCard ι n,
      (Matrix.of fun i j => v i (Set.powersetCard.ofFinEmbEquiv.symm s j)).det •
        f (Pi.basisFun R ι ∘ Set.powersetCard.ofFinEmbEquiv.symm s) := by
  set b := Pi.basisFun R ι
  rw [← exteriorPower.alternatingMapLinearEquiv_apply_ιMulti f v,
    ← (b.exteriorPower n).sum_repr (exteriorPower.ιMulti R n v), map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_smul, exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti,
    exteriorPower.basis_apply, exteriorPower.ιMulti_family,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

private theorem dotProduct_mulVec_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι R) (a b : ι) : Pi.single a 1 ⬝ᵥ (A *ᵥ Pi.single b 1) = A a b := by
  simp [mulVec_single, single_dotProduct]

/-- Minor summation over a ring in which `2` is left-regular: for skew `A` and `P : Matrix ι κ R`,
the Pfaffian of `Pᵀ * A * P` on the columns `v 0, ..., v (n - 1)` is the sum over the
`n`-element subsets `s` of `ι` of the minor of `P` on the rows `s` and the columns `v`, times
the Pfaffian of `A` on `s` in increasing order. -/
theorem pfaffianAux_mul_mul_ofFn_of_isLeftRegular {ι κ : Type*} [Fintype ι] [LinearOrder ι]
    (A : Matrix ι ι R) (hAs : ∀ i j, A i j = -A j i) (hreg : IsLeftRegular (2 : R))
    (P : Matrix ι κ R) {n : ℕ} (v : Fin n → κ) :
    pfaffianAux (Pᵀ * A * P) (List.ofFn v) =
      ∑ s : Set.powersetCard ι n,
        (Matrix.of fun r c : Fin n =>
            P ((s : Finset ι).orderEmbOfFin (Set.powersetCard.card_eq s) r) (v c)).det *
          pfaffianAux A ((s : Finset ι).sort (· ≤ ·)) := by
  have h1 : pfaffianAux (Pᵀ * A * P) (List.ofFn v) =
      pfaffianAlternatingMap A hAs hreg n (fun c i => P i (v c)) := by
    have e : List.ofFn (fun c i => P i (v c)) = (List.ofFn v).map (fun k i => P i k) := by
      rw [List.map_ofFn]
      rfl
    rw [pfaffianAlternatingMap_apply, e, ← pfaffianAux_reindex _ _ _ _ rfl]
    congr 1
    funext a b
    rw [Matrix.mul_assoc]
    rfl
  rw [h1, alternatingMap_apply_eq_sum_det]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [smul_eq_mul, ← det_transpose]
  congr 1
  rw [pfaffianAlternatingMap_apply, ← List.map_ofFn, ← pfaffianAux_reindex _ _ _ _ rfl,
    List.ofFn_eq_map]
  have e : (fun a b => Pi.basisFun R ι a ⬝ᵥ (A *ᵥ Pi.basisFun R ι b)) = A := by
    funext a b
    rw [Pi.basisFun_apply, Pi.basisFun_apply, dotProduct_mulVec_single]
  rw [e]
  exact congrArg (pfaffianAux A) (Finset.listMap_orderEmbOfFin_finRange _ _)

end Matrix
