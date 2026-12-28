/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.LinearAlgebra.PfaffianForm
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Minor summation and congruence for the Pfaffian

Convention: as in `GororobaMath.LinearAlgebra.Pfaffian`, a matrix `A` is skew when
`A i j = -A j i` for all indices and alternating when also `A i i = 0`, and `pfaffianAux A l` is
the Pfaffian on the indices of the list `l` in list order. The Gram form of a square matrix `A`
over `R` pairs two vectors `x y : ι → R` to `x ⬝ᵥ (A *ᵥ y)`; for skew `A` it is skew. For
`P : Matrix ι κ R`, the entry of `Pᵀ * A * P` at `(a, b)` is the Gram form at the columns `a`
and `b` of `P`.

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

The generic alternating matrix and the generic `ι × κ` matrix over `MvPolynomial _ ℤ`, in which
`2` is left-regular, carry the formula to every commutative ring by evaluation; the diagonal
condition `A i i = 0` enters there. The congruence `Pf (Pᵀ * A * P) = det P * Pf A` is the
case of a square `P` and the list of all indices, where the only subset is the whole index set.

## Main results

* `Matrix.dotProduct_mulVec_skew`: the Gram form of a skew matrix is skew.
* `Matrix.dotProduct_mulVec_self_eq_zero`: the Gram form of an alternating matrix vanishes on the
  diagonal over every commutative ring.
* `Matrix.pfaffianAlternatingMap`: the Pfaffian of the Gram form as an alternating map
  `(ι → R) [⋀^Fin n]→ₗ[R] R`, for skew `A` and left-regular `2`.
* `Matrix.alternatingMap_apply_eq_sum_det`: the expansion of an alternating map on `ι → R` over
  the `n`-element subsets of `ι`, with minors of the coordinate matrix as coefficients.
* `Matrix.pfaffianAux_mul_mul_ofFn_of_isLeftRegular`: minor summation for skew `A` over a ring
  in which `2` is left-regular, summed over `Set.powersetCard ι n`.
* `Matrix.pfaffianAux_mul_mul_ofFn`: minor summation for alternating `A` over every commutative
  ring, summed over `Set.powersetCard ι n`.
* `Matrix.pfaffianAux_mul_mul_eq_sum`: the same formula for a list `l` of column indices, summed
  over the attached `Finset` `(univ.powersetCard l.length).attach`.
* `Matrix.pfaffianAlternatingMapOfAlt`: the Pfaffian of the Gram form as an alternating map for
  alternating `A` over every commutative ring; a repeated vector gives `0` because every minor in
  its minor summation has two equal columns.
* `Matrix.pfaffian_transpose_mul_mul`: `Pf (Pᵀ * A * P) = det P * Pf A` for alternating `A` of
  size `n` over every commutative ring.
* The example at the end instances the list formula over `ZMod 2`, where `2` is not
  left-regular.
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
    rw [transpose_apply, Matrix.neg_apply, hAs j i]
  rw [dotProduct_mulVec, ← mulVec_transpose, hT, neg_mulVec, neg_dotProduct, dotProduct_comm]

/-- The Gram form of an alternating matrix vanishes on the diagonal over every commutative ring:
`x ⬝ᵥ (A *ᵥ x) = 0`. The terms of the index pairs `(i, j)` and `(j, i)` cancel by skewness and
the term of `(i, i)` vanishes by the zero diagonal, so no division by `2` enters. -/
theorem dotProduct_mulVec_self_eq_zero {ι : Type*} [Fintype ι] (A : Matrix ι ι R)
    (hAs : ∀ i j, A i j = -A j i) (hAd : ∀ i, A i i = 0) (x : ι → R) :
    x ⬝ᵥ (A *ᵥ x) = 0 := by
  have e : x ⬝ᵥ (A *ᵥ x) =
      ∑ p ∈ (Finset.univ : Finset ι) ×ˢ Finset.univ, x p.1 * (A p.1 p.2 * x p.2) := by
    rw [Finset.sum_product]
    simp only [dotProduct, mulVec, Finset.mul_sum]
  rw [e]
  refine Finset.sum_involution (fun p _ => p.swap) (fun p _ => ?_) (fun p _ h hp => h ?_)
    (fun p _ => Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
    (fun p _ => Prod.swap_swap p)
  · rw [Prod.fst_swap, Prod.snd_swap, hAs p.2 p.1]
    ring
  · obtain ⟨a, b⟩ := p
    obtain rfl : b = a := congrArg Prod.fst hp
    rw [hAd, zero_mul, mul_zero]

/-- The list of a family with the entry at `i` replaced by `x` is the part of the list before
`i`, then `x`, then the part after `i`. -/
private theorem ofFn_update_eq_take_append {α : Type*} {n : ℕ} [DecidableEq (Fin n)] (v : Fin n → α)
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
the vectors. For alternating `A` over every commutative ring, `pfaffianAlternatingMapOfAlt` is
the same map without the hypothesis on `2`. -/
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
  refine congrArg₂ (· * ·) (congrArg det ?_) ?_
  · ext r c
    rw [transpose_apply, of_apply, of_apply, Set.powersetCard.ofFinEmbEquiv_symm_apply]
  rw [pfaffianAlternatingMap_apply, ← List.map_ofFn, ← pfaffianAux_reindex _ _ _ _ rfl,
    List.ofFn_eq_map]
  have e : (fun a b => Pi.basisFun R ι a ⬝ᵥ (A *ᵥ Pi.basisFun R ι b)) = A := by
    funext a b
    rw [Pi.basisFun_apply, Pi.basisFun_apply, dotProduct_mulVec_single]
  rw [e]
  exact congrArg (pfaffianAux A) (Finset.listMap_orderEmbOfFin_finRange _ _)

open Finset

namespace MinorSumUniversal

/-- The variables of the generic pair: one per entry of an `ι × ι` matrix and one per entry of
an `ι × κ` matrix. -/
private abbrev Var (ι κ : Type*) := (ι × ι) ⊕ (ι × κ)

/-- The generic alternating matrix over `MvPolynomial (Var ι κ) ℤ`: the variable of the pair
`(i, j)` above the diagonal, its negative below it, and `0` on the diagonal. -/
private noncomputable def genA (ι κ : Type*) [LinearOrder ι] :
    Matrix ι ι (MvPolynomial (Var ι κ) ℤ) :=
  Matrix.of fun i j => if i < j then MvPolynomial.X (Sum.inl (i, j))
    else if j < i then -MvPolynomial.X (Sum.inl (j, i)) else 0

/-- The generic `ι × κ` matrix over `MvPolynomial (Var ι κ) ℤ`: one variable per entry. -/
private noncomputable def genP (ι κ : Type*) : Matrix ι κ (MvPolynomial (Var ι κ) ℤ) :=
  Matrix.of fun i k => MvPolynomial.X (Sum.inr (i, k))

/-- The generic alternating matrix is skew. -/
private theorem genA_skew {ι κ : Type*} [LinearOrder ι] (i j : ι) :
    genA ι κ i j = -genA ι κ j i := by
  simp only [genA, of_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · simp only [h, ↓reduceIte, lt_asymm h, neg_neg]
  · simp only [lt_self_iff_false, ↓reduceIte, neg_zero]
  · simp only [h, ↓reduceIte, lt_asymm h]

/-- `2` is left-regular in an integer polynomial ring: the ring is a domain and `2` evaluates
to `2 ≠ 0` at `0`. -/
private theorem isLeftRegular_two {σ : Type*} : IsLeftRegular (2 : MvPolynomial σ ℤ) := by
  have h2 : (2 : MvPolynomial σ ℤ) ≠ 0 := by
    intro h
    have h1 := congrArg (MvPolynomial.eval fun _ => (0 : ℤ)) h
    simp only [map_ofNat, map_zero, OfNat.ofNat_ne_zero] at h1
  exact mul_right_injective₀ h2

end MinorSumUniversal

open MinorSumUniversal in
/-- Minor summation over every commutative ring: for alternating `A` and `P : Matrix ι κ R`,
the Pfaffian of `Pᵀ * A * P` on the columns `v 0, ..., v (n - 1)` is the sum over the
`n`-element subsets `s` of `ι` of the minor of `P` on the rows `s` and the columns `v`, times
the Pfaffian of `A` on `s` in increasing order. The generic identity over
`MvPolynomial (Var ι κ) ℤ`, where `2` is left-regular, evaluates to the entries of `A` and
`P`. -/
theorem pfaffianAux_mul_mul_ofFn {ι κ : Type*} [Fintype ι] [LinearOrder ι]
    (A : Matrix ι ι R) (hAs : ∀ i j, A i j = -A j i) (hAd : ∀ i, A i i = 0)
    (P : Matrix ι κ R) {n : ℕ} (v : Fin n → κ) :
    pfaffianAux (Pᵀ * A * P) (List.ofFn v) =
      ∑ s : Set.powersetCard ι n,
        (Matrix.of fun r c : Fin n =>
            P ((s : Finset ι).orderEmbOfFin (Set.powersetCard.card_eq s) r) (v c)).det *
          pfaffianAux A ((s : Finset ι).sort (· ≤ ·)) := by
  let φ : MvPolynomial (Var ι κ) ℤ →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R)
    (Sum.elim (fun p => A p.1 p.2) (fun p => P p.1 p.2))
  have hA : (genA ι κ).map φ = A := by
    ext i j
    simp only [map_apply, genA, of_apply]
    split_ifs with h1 h2
    · simp [φ]
    · rw [map_neg]
      simp only [φ, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, Sum.elim_inl]
      rw [hAs i j]
    · have hij : i = j := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
      subst hij
      rw [map_zero, hAd]
  have hP : (genP ι κ).map φ = P := by
    ext i k
    simp [φ, genP]
  have hL : ((genP ι κ)ᵀ * genA ι κ * genP ι κ).map φ = Pᵀ * A * P := by
    rw [Matrix.map_mul, Matrix.map_mul, transpose_map, hA, hP]
  calc pfaffianAux (Pᵀ * A * P) (List.ofFn v)
      = φ (pfaffianAux ((genP ι κ)ᵀ * genA ι κ * genP ι κ) (List.ofFn v)) :=
        (congrArg (pfaffianAux · _) hL.symm).trans (map_pfaffianAux φ _ _).symm
    _ = _ := by
        rw [pfaffianAux_mul_mul_ofFn_of_isLeftRegular _ genA_skew isLeftRegular_two, map_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [map_mul, RingHom.map_det]
        congr 1
        · congr 1
          ext r c
          simp [φ, genP]
        · exact (map_pfaffianAux φ _ _).trans (congrArg (pfaffianAux · _) hA)

/-- Minor summation for a list of column indices over every commutative ring: for alternating
`A` and `P : Matrix ι κ R`, the Pfaffian of `Pᵀ * A * P` on the list `l` is the sum over the
`l.length`-element subsets `L` of `ι` of the minor of `P` on the rows `L` in increasing order
and the columns `l` in list order, times the Pfaffian of `A` on `L` in increasing order. -/
theorem pfaffianAux_mul_mul_eq_sum {ι κ : Type*} [Fintype ι]
    [LinearOrder ι] (A : Matrix ι ι R) (hAs : ∀ i j, A i j = -A j i) (hAd : ∀ i, A i i = 0)
    (P : Matrix ι κ R) (l : List κ) :
    pfaffianAux (Pᵀ * A * P) l =
      ∑ L ∈ ((univ : Finset ι).powersetCard l.length).attach,
        (Matrix.of fun (r c : Fin l.length) =>
            P (L.1.orderEmbOfFin (mem_powersetCard.mp L.2).2 r) (l.get c)).det *
          pfaffianAux A (L.1.sort (· ≤ ·)) := by
  have h := pfaffianAux_mul_mul_ofFn A hAs hAd P l.get
  rw [List.ofFn_get] at h
  rw [h, ← Finset.univ_eq_attach]
  exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun L => by
    simp [Set.powersetCard.mem_iff, Finset.mem_powersetCard]) _ _ fun _ => rfl

/-- For an alternating matrix `A` over every commutative ring, the Pfaffian of the Gram form
`x ⬝ᵥ (A *ᵥ y)` on the list of `n` vectors of `ι → R` is alternating and multilinear in the
vectors, with no hypothesis on `2`. Additivity and homogeneity are those of
`pfaffianAlternatingMap`. For a repeated vector, the Gram form is `Pᵀ * A * P` at the matrix `P`
whose column at a vector `x` is `x`; minor summation `pfaffianAux_mul_mul_ofFn`, in a linear order
of `ι` chosen inside the proof, writes the Pfaffian as a sum of minors with two equal columns, and
each minor is `0`. -/
def pfaffianAlternatingMapOfAlt {ι : Type*} [Fintype ι] (A : Matrix ι ι R)
    (hAs : ∀ i j, A i j = -A j i) (hAd : ∀ i, A i i = 0) (n : ℕ) :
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
  map_eq_zero_of_eq' v i j hij hne := by
    let : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
    change pfaffianAux (fun x y => x ⬝ᵥ (A *ᵥ y)) (List.ofFn v) = 0
    have e : pfaffianAux ((Matrix.of fun (a : ι) (x : ι → R) => x a)ᵀ * A *
          Matrix.of fun (a : ι) (x : ι → R) => x a) (List.ofFn v) =
        pfaffianAux (fun x y => x ⬝ᵥ (A *ᵥ y)) (List.ofFn v) := by
      congr 1
      funext x y
      rw [Matrix.mul_assoc]
      rfl
    rw [← e, pfaffianAux_mul_mul_ofFn A hAs hAd _ v]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [det_zero_of_column_eq hne fun r => by simp only [of_apply, hij], zero_mul]

/-- The value of `pfaffianAlternatingMapOfAlt` at `n` vectors is the Pfaffian of the Gram form on
their list. -/
theorem pfaffianAlternatingMapOfAlt_apply {ι : Type*} [Fintype ι] (A : Matrix ι ι R)
    (hAs : ∀ i j, A i j = -A j i) (hAd : ∀ i, A i i = 0) {n : ℕ} (v : Fin n → ι → R) :
    pfaffianAlternatingMapOfAlt A hAs hAd n v =
      pfaffianAux (fun x y => x ⬝ᵥ (A *ᵥ y)) (List.ofFn v) := rfl

/-- Congruence over every commutative ring: for alternating `A` and any `P` of size `n`,
`Pf (Pᵀ * A * P) = det P * Pf A`. It is the minor summation on the list of all indices, where
the only `n`-element subset is the whole index set. -/
theorem pfaffian_transpose_mul_mul {n : ℕ}
    (A P : Matrix (Fin n) (Fin n) R) (hAs : ∀ i j, A i j = -A j i) (hAd : ∀ i, A i i = 0) :
    pfaffian (Pᵀ * A * P) = P.det * pfaffian A := by
  have h := pfaffianAux_mul_mul_ofFn A hAs hAd P (id : Fin n → Fin n)
  rw [List.ofFn_id] at h
  let s0 : Set.powersetCard (Fin n) n := ⟨univ, by simp [Set.powersetCard.mem_iff]⟩
  rw [pfaffian, h, Fintype.sum_eq_single s0 ?_]
  swap
  · intro s hs
    exact absurd (Subtype.ext (eq_univ_of_card _ ((Set.powersetCard.card_eq s).trans
      (Fintype.card_fin n).symm))) hs
  have he : ⇑((s0 : Finset (Fin n)).orderEmbOfFin (Set.powersetCard.card_eq s0)) = id :=
    (orderEmbOfFin_unique _ (fun x => mem_univ x) strictMono_id).symm
  have hM : (Matrix.of fun r c : Fin n =>
      P ((s0 : Finset (Fin n)).orderEmbOfFin (Set.powersetCard.card_eq s0) r) (id c)) = P := by
    ext r c
    simp only [of_apply, he, id]
  rw [hM]
  exact congrArg (P.det * pfaffianAux A ·) (Fin.sort_univ n)

/-- An instance over `ZMod 2`, a ring in which `2` is not left-regular: two columns of a
`4 × 2` matrix. -/
example (A : Matrix (Fin 4) (Fin 4) (ZMod 2)) (P : Matrix (Fin 4) (Fin 2) (ZMod 2))
    (hAs : ∀ i j, A i j = -A j i) (hAd : ∀ i, A i i = 0) :
    pfaffianAux (Pᵀ * A * P) [0, 1] =
      ∑ L ∈ ((univ : Finset (Fin 4)).powersetCard 2).attach,
        (Matrix.of fun (r c : Fin 2) =>
            P (L.1.orderEmbOfFin (mem_powersetCard.mp L.2).2 r)
              (([0, 1] : List (Fin 2)).get c)).det *
          pfaffianAux A (L.1.sort (· ≤ ·)) :=
  pfaffianAux_mul_mul_eq_sum A hAs hAd P [0, 1]

end Matrix
