/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.LinearAlgebra.PfaffianForm
public import Mathlib.LinearAlgebra.Alternating.Basic

/-!
# The Pfaffian of a Gram matrix as an alternating map

Convention: as in `GororobaMath.LinearAlgebra.Pfaffian`, a matrix `A` is skew when
`A i j = -A j i` for all indices, and `pfaffianAux A l` is the Pfaffian on the indices of the
list `l` in list order. The Gram form of a square matrix `A` over `R` pairs two vectors
`x y : ι → R` to `x ⬝ᵥ (A *ᵥ y)`; for skew `A` it is skew.

Over a ring in which `2` is left-regular, the Pfaffian of the Gram form on the list of `n`
vectors `v 0, ..., v (n - 1)` is an alternating multilinear map in `v`. Additivity and
homogeneity in one vector come from `pfaffianAux_append_add` and `pfaffianAux_append_smul` at
the position of that vector, and a repeated vector gives `0` by
`pfaffianAux_eq_zero_of_not_nodup`.

## Main results

* `Matrix.dotProduct_mulVec_skew`: the Gram form of a skew matrix is skew.
* `Matrix.ofFn_update_eq_take_append`: the list of a family with one entry replaced, split at
  that entry.
* `Matrix.pfaffianAlternatingMap`: the Pfaffian of the Gram form as an alternating map
  `(ι → R) [⋀^Fin n]→ₗ[R] R`, for skew `A` and left-regular `2`.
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

end Matrix
