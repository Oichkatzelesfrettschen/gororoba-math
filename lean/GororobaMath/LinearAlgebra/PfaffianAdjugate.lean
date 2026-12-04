/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.LinearAlgebra.PfaffianBlockSpecialization

/-!
# The Pfaffian adjugate of an alternating matrix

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

Over a domain with `Pf(B) ≠ 0` the second result follows from the first, since `B` times the
difference of the two sides is `0` and `det B = Pf(B) ^ 2` cancels. The generic alternating matrix
over `MvPolynomial (Idx × Idx) ℤ` of `GororobaMath.LinearAlgebra.PfaffianBlockSpecialization` is
such a case, and evaluation at the entries of any alternating `B` carries its identity to every
commutative ring, a singular `B` included.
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

end Matrix
