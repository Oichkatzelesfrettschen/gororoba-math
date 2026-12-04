/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.LinearAlgebra.PfaffianBlockSpecialization

/-!
# The Pfaffian adjugate and the six-block Schur identity in its form

Convention: as in `GororobaMath.LinearAlgebra.PfaffianBlock`, a matrix is alternating when
`A i j = -A j i` and `A i i = 0` for all indices, and `pfaffianAux A l` is the Pfaffian on the
indices of the list `l` in list order. `pfAdj B` is the matrix of signed complementary Pfaffians
of a square matrix `B`: its entry `(i, j)` with `i ≠ j` is `(-1) ^ (i + j + [j < i])` times the
Pfaffian of `B` on the increasing list of the indices other than `i` and `j`, and its diagonal is
`0`. The sign is the one of the expansion of the Pfaffian along a row, so that
`B * pfAdj B = Pf(B) • 1` for alternating `B`.

## Main results

* `Matrix.mul_pfAdj_six`: for alternating `B` of size `6` over any commutative ring,
  `B * pfAdj B = Pf(B) • 1`, entry by entry from the fifteen-term expansion of `Pf(B)` and the
  three-term expansions of the complementary Pfaffians.
* `Matrix.adjugate_eq_pfaffian_smul_pfAdj_six`: for alternating `B` of size `6` over any
  commutative ring, `adjugate B = Pf(B) • pfAdj B`.
* `Matrix.schur_pfaffian_six_pfAdj`: for alternating `B` of size `6`, any `X` and any `D` over
  any commutative ring, `Pf_4(Pf(B) • D + Xᵀ * pfAdj B * X) = Pf(B) * Pf_10(T)` on four
  complement indices `a, b, c, d` of any type, read in that order and possibly repeated.

Over a domain with `Pf(B) ≠ 0` the second result follows from the first, since `B` times the
difference of the two sides is `0` and `det B = Pf(B) ^ 2` cancels. The generic alternating matrix
over `MvPolynomial (Idx × Idx) ℤ` of `GororobaMath.LinearAlgebra.PfaffianBlockSpecialization` is
such a case, and evaluation at the entries of any alternating `B` carries its identity to every
commutative ring, a singular `B` included.

The third result is the Schur identity of `Matrix.schur_pfaffian_six_universal` with the factor
`Pf(B) ^ 2` removed from both sides: `det B • D + Xᵀ * adjugate B * X = Pf(B) • W` for
`W = Pf(B) • D + Xᵀ * pfAdj B * X`. It comes from `Matrix.schur_cleared_of_mul` with
`c = Pf(B)` and `M = pfAdj B * X`, whose hypothesis `B * M = c • X` is the first result: at the
generic matrix it reads `Pf(B) ^ 4 * Pf_10(T) = Pf(B) ^ 3 * Pf_4(W)`, `Pf(B) ^ 3` cancels, and
evaluation carries the identity to every commutative ring. Both sides read `D` only above its
diagonal, so the alternating matrix that agrees with `D` there leaves them unchanged, and `D`
is arbitrary. The identity is specific to `pfAdj`: with an arbitrary `A` such that
`B * A = Pf(B) • 1` in its place it fails at `B = 0`, which the example at the end records.
-/

@[expose] public section

namespace Matrix

variable {R : Type*} [CommRing R]

/-- The matrix of signed complementary Pfaffians: the entry `(i, j)` with `i ≠ j` is
`(-1) ^ (i + j + [j < i])` times the Pfaffian of `B` on the indices other than `i` and `j` in
increasing order, and the diagonal is `0`. -/
def pfAdj {n : ℕ} (B : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => if i = j then 0 else
    (-1) ^ ((i : ℕ) + j + if j < i then 1 else 0) *
      pfaffianAux (fun a b => B a b) (((List.finRange n).erase i).erase j)

/-- For alternating `B` of size `6` over any commutative ring, `B * pfAdj B = Pf(B) • 1`: the
diagonal entries are the expansions of `Pf(B)` along a row, and each entry off the diagonal is
the expansion of a Pfaffian with a repeated row, which cancels term by term. -/
theorem mul_pfAdj_six (B : Matrix (Fin 6) (Fin 6) R) (hBs : ∀ i j, B i j = -B j i)
    (hBd : ∀ i, B i i = 0) : B * pfAdj B = pfaffian B • 1 := by
  have e : pfaffian B = _ := pfaffianAux_six B
  rw [e]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp +decide [mul_apply, Fin.sum_univ_succ, pfAdj, pfaffianAux_four,
      show List.finRange 6 = [0, 1, 2, 3, 4, 5] from rfl, hBd, hBs 1 0, hBs 2 0, hBs 3 0,
      hBs 4 0, hBs 5 0, hBs 2 1, hBs 3 1, hBs 4 1, hBs 5 1, hBs 3 2, hBs 4 2, hBs 5 2, hBs 4 3,
      hBs 5 3, hBs 5 4] <;>
    ring

/-- A ring homomorphism carries the Pfaffian adjugate to the Pfaffian adjugate of the mapped
entries. -/
theorem map_pfAdj {S : Type*} [CommRing S] (f : R →+* S) {n : ℕ} (B : Matrix (Fin n) (Fin n) R) :
    (pfAdj B).map f = pfAdj (B.map f) := by
  ext i j
  simp only [map_apply, pfAdj, of_apply]
  split_ifs <;> simp only [map_zero, map_mul, map_pow, map_neg, map_one, map_pfaffianAux]

namespace PfaffianAdjugate

open SchurUniversal MvPolynomial

/-- Evaluation of the integer polynomials in the variables of `SchurUniversal.gen` at the
entries of `T`. -/
noncomputable def evalAt (T : Matrix Idx Idx R) : MvPolynomial (Idx × Idx) ℤ →+* R :=
  MvPolynomial.eval₂Hom (Int.castRingHom R) fun p => T p.1 p.2

/-- At an alternating `T`, the evaluation carries the generic alternating matrix to `T`. -/
theorem map_gen_evalAt (T : Matrix Idx Idx R) (hTs : ∀ a b, T a b = -T b a)
    (hTd : ∀ a, T a a = 0) : gen.map (evalAt T) = T := by
  ext a b
  simp only [map_apply, gen, of_apply]
  split_ifs with h1 h2
  · simp only [evalAt, coe_eval₂Hom, eval₂_X]
  · simp only [evalAt, map_neg, coe_eval₂Hom, eval₂_X]
    rw [hTs a b]
  · have hab : a = b := finSumFinEquiv.injective (le_antisymm (not_lt.mp h2) (not_lt.mp h1))
    subst hab
    rw [map_zero, hTd]

/-- The leading block of the generic matrix is alternating. -/
theorem gen_toBlocks₁₁_skew (i j : Fin 6) : gen.toBlocks₁₁ i j = -gen.toBlocks₁₁ j i :=
  gen_skew (Sum.inl i) (Sum.inl j)

/-- The leading block of the generic matrix is zero on its diagonal. -/
theorem gen_toBlocks₁₁_diag (i : Fin 6) : gen.toBlocks₁₁ i i = 0 :=
  gen_diag (Sum.inl i)

/-- The adjugate of the generic leading block `B` is `Pf(B) • pfAdj B`: `B` times their
difference is `det B • 1 - Pf(B) ^ 2 • 1 = 0`, so `det B` times the difference is `0`, and
`det B = Pf(B) ^ 2` is not zero in the integer polynomial ring. -/
theorem adjugate_gen :
    gen.toBlocks₁₁.adjugate = pfaffian gen.toBlocks₁₁ • pfAdj gen.toBlocks₁₁ := by
  have hdet := det_eq_pfaffian_sq_fin_six _ gen_toBlocks₁₁_skew gen_toBlocks₁₁_diag
  have hY : gen.toBlocks₁₁ * (gen.toBlocks₁₁.adjugate -
      pfaffian gen.toBlocks₁₁ • pfAdj gen.toBlocks₁₁) = 0 := by
    rw [Matrix.mul_sub, mul_adjugate, Matrix.mul_smul,
      mul_pfAdj_six _ gen_toBlocks₁₁_skew gen_toBlocks₁₁_diag, smul_smul, hdet, sq, sub_self]
  have h0 : gen.toBlocks₁₁.det • (gen.toBlocks₁₁.adjugate -
      pfaffian gen.toBlocks₁₁ • pfAdj gen.toBlocks₁₁) = 0 := by
    rw [← Matrix.one_mul (gen.toBlocks₁₁.adjugate - _), ← smul_mul, ← adjugate_mul,
      Matrix.mul_assoc, hY, Matrix.mul_zero]
  have hne : gen.toBlocks₁₁.det ≠ 0 := by
    rw [hdet]
    exact pow_ne_zero 2 pfaffian_gen_ne_zero
  refine Matrix.ext fun i j => ?_
  have h := congrFun (congrFun h0 i) j
  rw [smul_apply, smul_eq_mul, sub_apply, zero_apply] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hne)

end PfaffianAdjugate

open PfaffianAdjugate SchurUniversal

/-- For alternating `B` of size `6` over any commutative ring, `adjugate B = Pf(B) • pfAdj B`:
the identity at the generic leading block, evaluated at the entries of `B`. -/
theorem adjugate_eq_pfaffian_smul_pfAdj_six (B : Matrix (Fin 6) (Fin 6) R)
    (hBs : ∀ i j, B i j = -B j i) (hBd : ∀ i, B i i = 0) :
    B.adjugate = pfaffian B • pfAdj B := by
  set T : Matrix Idx Idx R := fromBlocks B 0 0 0 with hT
  have hTs : ∀ a b, T a b = -T b a := by
    rintro (i | i) (j | j)
    · simp only [hT, fromBlocks_apply₁₁]
      exact hBs i j
    · simp only [hT, fromBlocks_apply₁₂, fromBlocks_apply₂₁, zero_apply, neg_zero]
    · simp only [hT, fromBlocks_apply₁₂, fromBlocks_apply₂₁, zero_apply, neg_zero]
    · simp only [hT, fromBlocks_apply₂₂, zero_apply, neg_zero]
  have hTd : ∀ a, T a a = 0 := by
    rintro (i | i) <;> simp only [hT, fromBlocks_apply₁₁, fromBlocks_apply₂₂, hBd, zero_apply]
  have hB : gen.toBlocks₁₁.map (evalAt T) = B := by
    rw [show gen.toBlocks₁₁.map (evalAt T) = (gen.map (evalAt T)).toBlocks₁₁ from rfl,
      map_gen_evalAt T hTs hTd, hT, toBlocks_fromBlocks₁₁]
  have h := RingHom.map_adjugate (evalAt T) gen.toBlocks₁₁
  rw [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, hB, adjugate_gen,
    Matrix.map_smul' _ _ _ (map_mul _), map_pfAdj, hB, pfaffian, map_pfaffianAux_matrix, hB] at h
  exact h.symm

namespace PfaffianAdjugate

open SchurUniversal

/-- The generic identity in Pfaffian-adjugate form: the cleared Schur law with `c = Pf(B)` and
`M = pfAdj B * X` over the integer polynomial ring reads `Pf(B) ^ 4 * Pf_10(T) =
Pf(B) ^ 3 * Pf_4(W)`, and `Pf(B) ^ 3` cancels. -/
theorem generic_pfAdj :
    pfaffianAux (pfaffian gen.toBlocks₁₁ • gen.toBlocks₂₂ +
        gen.toBlocks₁₂ᵀ * pfAdj gen.toBlocks₁₁ * gen.toBlocks₁₂) [0, 1, 2, 3] =
      pfaffian gen.toBlocks₁₁ * pfaffianAux gen
        ((List.finRange 6).map Sum.inl ++ [Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3]) := by
  have hB : gen.toBlocks₁₁ᵀ = -gen.toBlocks₁₁ := Matrix.ext fun i j => by
    rw [transpose_apply, neg_apply, gen_toBlocks₁₁_skew j i]
  have hD : gen.toBlocks₂₂ᵀ = -gen.toBlocks₂₂ := Matrix.ext fun i j => by
    rw [transpose_apply, neg_apply]
    exact gen_skew (Sum.inr j) (Sum.inr i)
  have h := schur_cleared_of_mul (mul_right_injective₀ two_ne_zero_poly) gen.toBlocks₁₁
    gen.toBlocks₁₂ gen.toBlocks₂₂ hB hD (pfaffian gen.toBlocks₁₁)
    (pfAdj gen.toBlocks₁₁ * gen.toBlocks₁₂)
    (by rw [← Matrix.mul_assoc, mul_pfAdj_six _ gen_toBlocks₁₁_skew gen_toBlocks₁₁_diag,
      smul_mul, Matrix.one_mul]) [0, 1, 2, 3] rfl
  rw [fromBlocks_gen, ← Matrix.mul_assoc] at h
  have h' : pfaffian gen.toBlocks₁₁ ^ 4 * pfaffianAux gen
        ((List.finRange 6).map Sum.inl ++ [Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3]) =
      pfaffian gen.toBlocks₁₁ * pfaffian gen.toBlocks₁₁ ^ 2 *
        pfaffianAux (pfaffian gen.toBlocks₁₁ • gen.toBlocks₂₂ +
          gen.toBlocks₁₂ᵀ * pfAdj gen.toBlocks₁₁ * gen.toBlocks₁₂) [0, 1, 2, 3] := h
  refine mul_left_cancel₀ (pow_ne_zero 3 pfaffian_gen_ne_zero) ?_
  linear_combination (-1 : MvPolynomial (Idx × Idx) ℤ) * h'

/-- The identity for alternating `D` on `Fin 4`: the generic identity evaluated at the entries
of the alternating matrix `T = [[B, X], [-Xᵀ, D]]`. -/
private theorem fin4_pfAdj_of_alternating (B : Matrix (Fin 6) (Fin 6) R)
    (X : Matrix (Fin 6) (Fin 4) R) (D : Matrix (Fin 4) (Fin 4) R) (hBs : ∀ i j, B i j = -B j i)
    (hBd : ∀ i, B i i = 0) (hDs : ∀ i j, D i j = -D j i) (hDd : ∀ i, D i i = 0) :
    pfaffianAux (pfaffian B • D + Xᵀ * pfAdj B * X) [0, 1, 2, 3] =
      pfaffian B * pfaffianAux (fromBlocks B X (-Xᵀ) D)
        ((List.finRange 6).map Sum.inl ++ [Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3]) := by
  set T : Matrix Idx Idx R := fromBlocks B X (-Xᵀ) D with hT
  have hTs : ∀ a b, T a b = -T b a := by
    rintro (i | i) (j | j)
    · simp only [hT, fromBlocks_apply₁₁]
      exact hBs i j
    · simp only [hT, fromBlocks_apply₁₂, fromBlocks_apply₂₁, neg_apply, transpose_apply, neg_neg]
    · simp only [hT, fromBlocks_apply₁₂, fromBlocks_apply₂₁, neg_apply, transpose_apply]
    · simp only [hT, fromBlocks_apply₂₂]
      exact hDs i j
  have hTd : ∀ a, T a a = 0 := by
    rintro (i | i) <;> simp only [hT, fromBlocks_apply₁₁, fromBlocks_apply₂₂, hBd, hDd]
  have hG := map_gen_evalAt T hTs hTd
  have hB : gen.toBlocks₁₁.map (evalAt T) = B := by
    rw [show gen.toBlocks₁₁.map (evalAt T) = (gen.map (evalAt T)).toBlocks₁₁ from rfl, hG, hT,
      toBlocks_fromBlocks₁₁]
  have hX : gen.toBlocks₁₂.map (evalAt T) = X := by
    rw [show gen.toBlocks₁₂.map (evalAt T) = (gen.map (evalAt T)).toBlocks₁₂ from rfl, hG, hT,
      toBlocks_fromBlocks₁₂]
  have hD : gen.toBlocks₂₂.map (evalAt T) = D := by
    rw [show gen.toBlocks₂₂.map (evalAt T) = (gen.map (evalAt T)).toBlocks₂₂ from rfl, hG, hT,
      toBlocks_fromBlocks₂₂]
  have hPf : evalAt T (pfaffian gen.toBlocks₁₁) = pfaffian B := by
    rw [pfaffian, map_pfaffianAux_matrix, hB]
    rfl
  have hW : (pfaffian gen.toBlocks₁₁ • gen.toBlocks₂₂ +
      gen.toBlocks₁₂ᵀ * pfAdj gen.toBlocks₁₁ * gen.toBlocks₁₂).map (evalAt T) =
      pfaffian B • D + Xᵀ * pfAdj B * X := by
    rw [Matrix.map_add _ (map_add _), Matrix.map_smul' _ _ _ (map_mul _), Matrix.map_mul,
      Matrix.map_mul, transpose_map, hPf, hD, hX, map_pfAdj, hB]
  have h := congrArg (evalAt T) generic_pfAdj
  rw [map_mul, map_pfaffianAux_matrix, map_pfaffianAux_matrix, hW, hPf, hG] at h
  exact h

/-- The Pfaffian on a list reads the matrix only at pairs of its entries in list order. -/
private theorem congr_pairwise {ι : Type*} (A A' : ι → ι → R) (l : List ι)
    (h : l.Pairwise fun a b => A a b = A' a b) : pfaffianAux A l = pfaffianAux A' l := by
  suffices H : ∀ (n : ℕ) (l : List ι), l.length = n →
      (l.Pairwise fun a b => A a b = A' a b) → pfaffianAux A l = pfaffianAux A' l from
    H _ l rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro l hn h
  cases l with
  | nil => simp only [pfaffianAux_nil]
  | cons i rest =>
    rw [List.pairwise_cons] at h
    rw [pfaffianAux_cons, pfaffianAux_cons]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hlt : (rest.eraseIdx k).length < n := by
      have := List.length_eraseIdx_of_lt k.isLt
      simp only [List.length_cons] at hn
      omega
    rw [h.1 rest[k] (by simp only [Fin.getElem_fin, List.getElem_mem]),
      ih _ hlt (rest.eraseIdx k) rfl (h.2.sublist (List.eraseIdx_sublist rest k))]

/-- The alternating matrix that agrees with `D` above the diagonal. -/
private def tailAlt (D : Matrix (Fin 4) (Fin 4) R) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i j => if i < j then D i j else if j < i then -D j i else 0

private theorem tailAlt_of_lt (D : Matrix (Fin 4) (Fin 4) R) {i j : Fin 4} (h : i < j) :
    tailAlt D i j = D i j := by
  simp only [tailAlt, of_apply, h, ↓reduceIte]

private theorem tailAlt_skew (D : Matrix (Fin 4) (Fin 4) R) (i j : Fin 4) :
    tailAlt D i j = -tailAlt D j i := by
  simp only [tailAlt, of_apply]
  by_cases h1 : i < j
  · simp only [h1, ↓reduceIte, lt_asymm h1, neg_neg]
  · by_cases h2 : j < i
    · simp only [h1, h2, ↓reduceIte]
    · simp only [h1, h2, ↓reduceIte, neg_zero]

private theorem tailAlt_diag (D : Matrix (Fin 4) (Fin 4) R) (i : Fin 4) : tailAlt D i i = 0 := by
  simp only [tailAlt, of_apply, lt_self_iff_false, ↓reduceIte]

private theorem lt_pairwise_four : ([0, 1, 2, 3] : List (Fin 4)).Pairwise (· < ·) := by
  decide

private theorem lt_pairwise_ten :
    ((List.finRange 6).map Sum.inl ++ [Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3] :
      List (Fin 6 ⊕ Fin 4)).Pairwise (fun a b => finSumFinEquiv a < finSumFinEquiv b) := by
  rw [show List.finRange 6 = [0, 1, 2, 3, 4, 5] from rfl]
  decide

/-- The identity on `Fin 4` for any `D`: both sides read `D` only above the diagonal, so
`tailAlt D` in place of `D` changes neither. -/
private theorem fin4_pfAdj (B : Matrix (Fin 6) (Fin 6) R) (X : Matrix (Fin 6) (Fin 4) R)
    (D : Matrix (Fin 4) (Fin 4) R) (hBs : ∀ i j, B i j = -B j i) (hBd : ∀ i, B i i = 0) :
    pfaffianAux (pfaffian B • D + Xᵀ * pfAdj B * X) [0, 1, 2, 3] =
      pfaffian B * pfaffianAux (fromBlocks B X (-Xᵀ) D)
        ((List.finRange 6).map Sum.inl ++ [Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3]) := by
  have hW : pfaffianAux (pfaffian B • D + Xᵀ * pfAdj B * X) [0, 1, 2, 3] =
      pfaffianAux (pfaffian B • tailAlt D + Xᵀ * pfAdj B * X) [0, 1, 2, 3] :=
    congr_pairwise _ _ _ (lt_pairwise_four.imp fun hab => by
      simp only [add_apply, smul_apply, tailAlt_of_lt D hab])
  have hT : pfaffianAux (fromBlocks B X (-Xᵀ) D)
        ((List.finRange 6).map Sum.inl ++ [Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3]) =
      pfaffianAux (fromBlocks B X (-Xᵀ) (tailAlt D))
        ((List.finRange 6).map Sum.inl ++ [Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3]) := by
    refine congr_pairwise _ _ _ (lt_pairwise_ten.imp fun {a b} hab => ?_)
    rcases a with i | i <;> rcases b with j | j
    · simp only [fromBlocks_apply₁₁]
    · simp only [fromBlocks_apply₁₂]
    · simp only [fromBlocks_apply₂₁]
    · rw [fromBlocks_apply₂₂, fromBlocks_apply₂₂, tailAlt_of_lt D]
      simpa only [finSumFinEquiv_apply_right, Fin.lt_def, Fin.val_natAdd,
        Nat.add_lt_add_iff_left] using hab
  rw [hW, hT]
  exact fin4_pfAdj_of_alternating B X (tailAlt D) hBs hBd (tailAlt_skew D) (tailAlt_diag D)

end PfaffianAdjugate

/-- The six-block Schur identity in Pfaffian-adjugate form: for alternating `B` of size `6`, any
cross block `X` and any `D` over any commutative ring, the Pfaffian on four complement indices
`a, b, c, d` of `Pf(B) • D + Xᵀ * pfAdj B * X` is `Pf(B)` times the Pfaffian of
`T = [[B, X], [-Xᵀ, D]]` on the six leading indices followed by those four. The indices are read
in that order and may repeat, and `D` need be neither skew nor zero on its diagonal. -/
theorem schur_pfaffian_six_pfAdj {κ : Type*} (B : Matrix (Fin 6) (Fin 6) R)
    (X : Matrix (Fin 6) κ R) (D : Matrix κ κ R) (hBs : ∀ i j, B i j = -B j i)
    (hBd : ∀ i, B i i = 0) (a b c d : κ) :
    pfaffianAux (pfaffian B • D + Xᵀ * pfAdj B * X) [a, b, c, d] =
      pfaffian B * pfaffianAux (fromBlocks B X (-Xᵀ) D)
        ((List.finRange 6).map Sum.inl ++ [Sum.inr a, Sum.inr b, Sum.inr c, Sum.inr d]) := by
  let f : Fin 4 → κ := ![a, b, c, d]
  let g : Fin 6 ⊕ Fin 4 → Fin 6 ⊕ κ := Sum.map id f
  have h := PfaffianAdjugate.fin4_pfAdj B (X.submatrix id f) (D.submatrix f f) hBs hBd
  have hl : ([0, 1, 2, 3] : List (Fin 4)).map f = [a, b, c, d] := rfl
  have hm : ((List.finRange 6).map Sum.inl ++ [Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3] :
      List (Fin 6 ⊕ Fin 4)).map g =
      (List.finRange 6).map Sum.inl ++ [Sum.inr a, Sum.inr b, Sum.inr c, Sum.inr d] := rfl
  have eW : (fun i j => (pfaffian B • D + Xᵀ * pfAdj B * X) (f i) (f j)) =
      (pfaffian B • D.submatrix f f + (X.submatrix id f)ᵀ * pfAdj B * X.submatrix id f :
        Fin 4 → Fin 4 → R) := by
    funext i j
    simp only [add_apply, smul_apply, mul_apply, transpose_apply, submatrix_apply, id]
  have eT : (fun p q => fromBlocks B X (-Xᵀ) D (g p) (g q)) =
      (fromBlocks B (X.submatrix id f) (-(X.submatrix id f)ᵀ) (D.submatrix f f) :
        Fin 6 ⊕ Fin 4 → Fin 6 ⊕ Fin 4 → R) := by
    funext p q
    rcases p with i | i <;> rcases q with j | j <;>
      simp only [g, Sum.map_inl, Sum.map_inr, id, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
        fromBlocks_apply₂₁, fromBlocks_apply₂₂, submatrix_apply, neg_apply, transpose_apply]
  rw [← hl, ← hm, ← pfaffianAux_reindex_matrix, ← pfaffianAux_reindex_matrix, eW, eT]
  exact h

namespace PfaffianAdjugate

open SchurUniversal

/-- The cross block of the control below: columns `0` to `3` are `e_0` to `e_3`. -/
def ctrlE : Matrix (Fin 6) (Fin 4) ℤ :=
  !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0]

/-- Known-bad control: the identity fails with an arbitrary `A` such that `B * A = Pf(B) • 1` in
place of `pfAdj B`. At `B = 0` every `A` qualifies; at `A = stdBlocks 1 1 0`, the blocks
`J, J, 0`, with `X = ctrlE` and `D = 0`, the left side is the Pfaffian of the leading `4 × 4`
block of `A`, which is `1`, and the right side is `Pf(0) * Pf_10(T) = 0`. -/
example : (0 : Matrix (Fin 6) (Fin 6) ℤ) * stdBlocks (1 : ℤ) 1 0 =
      pfaffian (0 : Matrix (Fin 6) (Fin 6) ℤ) • 1 ∧
    pfaffianAux (pfaffian (0 : Matrix (Fin 6) (Fin 6) ℤ) • (0 : Matrix (Fin 4) (Fin 4) ℤ) +
        ctrlEᵀ * stdBlocks (1 : ℤ) 1 0 * ctrlE) [0, 1, 2, 3] ≠
      pfaffian (0 : Matrix (Fin 6) (Fin 6) ℤ) *
        pfaffianAux (fromBlocks 0 ctrlE (-ctrlEᵀ) (0 : Matrix (Fin 4) (Fin 4) ℤ))
          ((List.finRange 6).map Sum.inl ++ [Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3]) := by
  have h0 : pfaffian (0 : Matrix (Fin 6) (Fin 6) ℤ) = 0 := by decide
  refine ⟨by rw [h0, zero_smul, Matrix.zero_mul], ?_⟩
  rw [h0, zero_mul]
  decide

end PfaffianAdjugate

end Matrix
