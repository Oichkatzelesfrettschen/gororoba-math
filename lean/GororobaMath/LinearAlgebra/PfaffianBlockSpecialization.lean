/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.LinearAlgebra.PfaffianBlock
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# The six-block Schur-Pfaffian identity over every commutative ring

Convention: as in `GororobaMath.LinearAlgebra.PfaffianBlock`, a matrix is alternating when
`A i j = -A j i` and `A i i = 0` for all indices, `pfaffianAux A l` is the Pfaffian on the indices
of the list `l` in list order, and `T = fromBlocks B X (-Xᵀ) D` carries a `6 × 6` block `B` on
its leading indices. `W = det B • D + Xᵀ * adjugate B * X` is the Schur numerator.

`Matrix.schur_pfaffian_six` cancels the cleared Schur law over a domain in which `2` and `Pf B`
are nonzero. The generic alternating matrix over `MvPolynomial (Idx × Idx) ℤ` reads 15 + 24 + 6
of its variables as independent entries, and its `Pf B` is nonzero because it evaluates to `1`
at three standard `2 × 2` blocks, so that cancellation holds there. Evaluation at the entries of
any alternating `T` carries the polynomial identity to every commutative ring, a singular `B`
and a ring in which `2` is a zero divisor included.

Both sides read `D` only above its diagonal: `pfaffianAux` on a list reads the matrix only at
pairs of entries in list order (`Matrix.pfaffianAux_congr_pairwise`), on `[0, 1, 2, 3]` and on
the complement indices of the leading list alike. The alternating matrix that agrees with `D`
above the diagonal therefore leaves both sides unchanged, and the identity holds for every `D`,
skew or not, with any diagonal.

## Main results

* `Matrix.pfaffianAux_congr_pairwise`: the Pfaffian on a list depends only on the entries at
  pairs of its entries in list order.
* `Matrix.schur_pfaffian_six_universal_fin4`: for alternating `B` of size `6` and any `D` of
  size `4` over any commutative ring, `Pf_4(W) = Pf(B) ^ 3 * Pf_10(T)`.
* `Matrix.schur_pfaffian_six_universal`: the same identity on four complement indices
  `a, b, c, d` of any type, read in that order and possibly repeated.
* The examples at the end instance the identity with a singular `B` over `ℤ`, over `ZMod 2`,
  over `ZMod 4` with `Pf B = 2`, and over `ℤ` with a `D` that is neither skew nor zero on its
  diagonal, and reject the identity with the Schur correction subtracted.
-/

@[expose] public section

namespace Matrix

open MvPolynomial

namespace SchurUniversal

/-- The indices of the generic matrix: six leading and four complement indices. -/
abbrev Idx := Fin 6 ⊕ Fin 4

/-- The generic alternating matrix on `Idx`: the variable of the pair `(a, b)` above the diagonal in
the order of `finSumFinEquiv`, its negative below it, and `0` on the diagonal. -/
noncomputable def gen : Matrix Idx Idx (MvPolynomial (Idx × Idx) ℤ) :=
  Matrix.of fun a b =>
    if finSumFinEquiv a < finSumFinEquiv b then X (a, b)
    else if finSumFinEquiv b < finSumFinEquiv a then -X (b, a) else 0

/-- `map_pfaffianAux` for a matrix, with the mapped entries as `Matrix.map`. -/
theorem map_pfaffianAux_matrix {ι R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (A : Matrix ι ι R) (l : List ι) : f (pfaffianAux A l) = pfaffianAux (A.map f) l :=
  map_pfaffianAux f A l

/-- `pfaffianAux_reindex` for a matrix and a list of any length. -/
theorem pfaffianAux_reindex_matrix {ι κ R : Type*} [CommRing R] (A : Matrix ι ι R) (g : κ → ι)
    (l : List κ) : pfaffianAux (fun a b => A (g a) (g b)) l = pfaffianAux A (l.map g) :=
  pfaffianAux_reindex A g l.length l rfl

theorem two_ne_zero_poly : (2 : MvPolynomial (Idx × Idx) ℤ) ≠ 0 := by
  intro h
  have h1 := congrArg (MvPolynomial.eval fun _ => (0 : ℤ)) h
  simp only [map_ofNat, map_zero, OfNat.ofNat_ne_zero] at h1

theorem gen_skew (a b : Idx) : gen a b = -gen b a := by
  simp only [gen, of_apply]
  by_cases h1 : finSumFinEquiv a < finSumFinEquiv b
  · simp only [h1, ↓reduceIte, lt_asymm h1, neg_neg]
  · by_cases h2 : finSumFinEquiv b < finSumFinEquiv a
    · simp only [h1, h2, ↓reduceIte]
    · simp only [h1, h2, ↓reduceIte, neg_zero]

theorem gen_diag (a : Idx) : gen a a = 0 := by
  simp only [gen, of_apply, lt_self_iff_false, ↓reduceIte]

theorem fromBlocks_gen :
    fromBlocks gen.toBlocks₁₁ gen.toBlocks₁₂ (-gen.toBlocks₁₂ᵀ) gen.toBlocks₂₂ = gen := by
  conv_rhs => rw [← fromBlocks_toBlocks gen]
  congr 1
  ext i j
  simp only [Matrix.neg_apply, transpose_apply, toBlocks₁₂, toBlocks₂₁, of_apply]
  rw [gen_skew (Sum.inr i) (Sum.inl j)]

/-- The leading block of the generic matrix has a nonzero Pfaffian: at three standard `2 × 2`
blocks it evaluates to `1`. -/
theorem pfaffian_gen_ne_zero : pfaffian gen.toBlocks₁₁ ≠ 0 := by
  intro h
  let v : Idx × Idx → ℤ := fun p =>
    if p = (Sum.inl 0, Sum.inl 1) ∨ p = (Sum.inl 2, Sum.inl 3) ∨ p = (Sum.inl 4, Sum.inl 5)
    then 1 else 0
  have h1 := congrArg (MvPolynomial.eval v) h
  rw [map_zero, pfaffian, map_pfaffianAux_matrix,
    show List.finRange 6 = [0, 1, 2, 3, 4, 5] from rfl] at h1
  change pfaffianAux (fun i j => gen.toBlocks₁₁.map (MvPolynomial.eval v) i j) _ = 0 at h1
  rw [pfaffianAux_six] at h1
  simp +decide [gen, toBlocks₁₁, v] at h1

/-- The generic identity, from the cancellation over the integer polynomial ring. -/
theorem generic :
    pfaffianAux (gen.toBlocks₁₁.det • gen.toBlocks₂₂ +
        gen.toBlocks₁₂ᵀ * gen.toBlocks₁₁.adjugate * gen.toBlocks₁₂) [0, 1, 2, 3] =
      pfaffian gen.toBlocks₁₁ ^ 3 * pfaffianAux gen
        ((List.finRange 6).map Sum.inl ++ [Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3]) := by
  have h := schur_pfaffian_six two_ne_zero_poly gen.toBlocks₁₁ gen.toBlocks₁₂ gen.toBlocks₂₂
    (fun i j => gen_skew (Sum.inl i) (Sum.inl j)) (fun i => gen_diag (Sum.inl i))
    (fun i j => gen_skew (Sum.inr i) (Sum.inr j)) pfaffian_gen_ne_zero 0 1 2 3
  rwa [fromBlocks_gen] at h

end SchurUniversal

open SchurUniversal

variable {R : Type*} [CommRing R]

/-- The Pfaffian on a list reads the matrix only at pairs of its entries in list order: `A` and
`A'` that agree at each such pair have the same Pfaffian on the list. The expansion along the
first index reads the head against each later entry, and the remainder keeps the list order. -/
theorem pfaffianAux_congr_pairwise {ι : Type*} (A A' : ι → ι → R) (l : List ι)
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

namespace SchurUniversal

/-- The alternating matrix that agrees with `D` above the diagonal: `D i j` for `i < j`, its
negative transpose below the diagonal, and `0` on it. -/
def upperAlt (D : Matrix (Fin 4) (Fin 4) R) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i j => if i < j then D i j else if j < i then -D j i else 0

theorem upperAlt_of_lt (D : Matrix (Fin 4) (Fin 4) R) {i j : Fin 4} (h : i < j) :
    upperAlt D i j = D i j := by
  simp only [upperAlt, of_apply, h, ↓reduceIte]

theorem upperAlt_skew (D : Matrix (Fin 4) (Fin 4) R) (i j : Fin 4) :
    upperAlt D i j = -upperAlt D j i := by
  simp only [upperAlt, of_apply]
  by_cases h1 : i < j
  · simp only [h1, ↓reduceIte, lt_asymm h1, neg_neg]
  · by_cases h2 : j < i
    · simp only [h1, h2, ↓reduceIte]
    · simp only [h1, h2, ↓reduceIte, neg_zero]

theorem upperAlt_diag (D : Matrix (Fin 4) (Fin 4) R) (i : Fin 4) : upperAlt D i i = 0 := by
  simp only [upperAlt, of_apply, lt_self_iff_false, ↓reduceIte]

/-- The list `[0, 1, 2, 3]` is increasing. -/
theorem pairwise_lt_four : ([0, 1, 2, 3] : List (Fin 4)).Pairwise (· < ·) := by
  decide

/-- The six leading indices followed by the complement indices `0, 1, 2, 3` are increasing in
the order of `finSumFinEquiv`, the order of `gen`. -/
theorem pairwise_lt_ten :
    ((List.finRange 6).map Sum.inl ++ [Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3] :
      List (Fin 6 ⊕ Fin 4)).Pairwise (fun a b => finSumFinEquiv a < finSumFinEquiv b) := by
  rw [show List.finRange 6 = [0, 1, 2, 3, 4, 5] from rfl]
  decide

/-- The identity of `Matrix.schur_pfaffian_six_universal_fin4` for alternating `D`: the generic
identity evaluated at the entries of the alternating matrix `T = [[B, X], [-Xᵀ, D]]`. -/
theorem fin4_of_alternating (B : Matrix (Fin 6) (Fin 6) R)
    (X : Matrix (Fin 6) (Fin 4) R) (D : Matrix (Fin 4) (Fin 4) R) (hBs : ∀ i j, B i j = -B j i)
    (hBd : ∀ i, B i i = 0) (hDs : ∀ i j, D i j = -D j i) (hDd : ∀ i, D i i = 0) :
    pfaffianAux (B.det • D + Xᵀ * B.adjugate * X) [0, 1, 2, 3] =
      pfaffian B ^ 3 * pfaffianAux (fromBlocks B X (-Xᵀ) D)
        ((List.finRange 6).map Sum.inl ++ [Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3]) := by
  set T : Matrix Idx Idx R := fromBlocks B X (-Xᵀ) D with hT
  have hTs : ∀ a b, T a b = -T b a := by
    rintro (i | i) (j | j)
    · simp only [hT, fromBlocks_apply₁₁]
      exact hBs i j
    · simp only [hT, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
        Matrix.neg_apply, transpose_apply, neg_neg]
    · simp only [hT, fromBlocks_apply₁₂, fromBlocks_apply₂₁, Matrix.neg_apply, transpose_apply]
    · simp only [hT, fromBlocks_apply₂₂]
      exact hDs i j
  have hTd : ∀ a, T a a = 0 := by
    rintro (i | i) <;> simp only [hT, fromBlocks_apply₁₁, fromBlocks_apply₂₂, hBd, hDd]
  let φ : MvPolynomial (Idx × Idx) ℤ →+* R :=
    MvPolynomial.eval₂Hom (Int.castRingHom R) fun p => T p.1 p.2
  have hφ : ∀ a b, φ (gen a b) = T a b := by
    intro a b
    simp only [gen, of_apply]
    split_ifs with h1 h2
    · simp only [φ, coe_eval₂Hom, eval₂_X]
    · simp only [φ, map_neg, coe_eval₂Hom, eval₂_X]
      rw [hTs a b]
    · have hab : a = b :=
        finSumFinEquiv.injective (le_antisymm (not_lt.mp h2) (not_lt.mp h1))
      subst hab
      rw [map_zero, hTd]
  have hB : gen.toBlocks₁₁.map φ = B := by
    ext i j
    simp only [map_apply, toBlocks₁₁, of_apply, hφ, hT, fromBlocks_apply₁₁]
  have hX : gen.toBlocks₁₂.map φ = X := by
    ext i j
    simp only [map_apply, toBlocks₁₂, of_apply, hφ, hT, fromBlocks_apply₁₂]
  have hD : gen.toBlocks₂₂.map φ = D := by
    ext i j
    simp only [map_apply, toBlocks₂₂, of_apply, hφ, hT, fromBlocks_apply₂₂]
  have hG : gen.map φ = T := by
    ext a b
    simp only [map_apply, hφ]
  have hdet : φ gen.toBlocks₁₁.det = B.det := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hB]
  have hadj : gen.toBlocks₁₁.adjugate.map φ = B.adjugate := by
    have := RingHom.map_adjugate φ gen.toBlocks₁₁
    rw [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, hB] at this
    exact this
  have hW : (gen.toBlocks₁₁.det • gen.toBlocks₂₂ +
      gen.toBlocks₁₂ᵀ * gen.toBlocks₁₁.adjugate * gen.toBlocks₁₂).map φ =
      B.det • D + Xᵀ * B.adjugate * X := by
    rw [Matrix.map_add _ (map_add φ), Matrix.map_smul' _ _ _ (map_mul φ), Matrix.map_mul,
      Matrix.map_mul, transpose_map, hdet, hD, hX, hadj]
  have h := congrArg φ generic
  rw [map_mul, map_pow, pfaffian, map_pfaffianAux_matrix, map_pfaffianAux_matrix,
    map_pfaffianAux_matrix] at h
  exact (congrArg (pfaffianAux · [0, 1, 2, 3]) hW).symm.trans (h.trans (by
    rw [← pfaffian]
    exact congrArg₂ (fun P Q => pfaffian P ^ 3 * pfaffianAux Q _) hB hG))

end SchurUniversal

/-- For alternating `B` of size `6` and any `D` of size `4` over any commutative ring, the
Pfaffian of `det B • D + Xᵀ * adjugate B * X` is `Pf B ^ 3` times the Pfaffian of
`T = [[B, X], [-Xᵀ, D]]`. Both sides read `D` only above the diagonal, so `upperAlt D` in
place of `D` changes neither, and `SchurUniversal.fin4_of_alternating` gives the identity at
`upperAlt D`. -/
theorem schur_pfaffian_six_universal_fin4 (B : Matrix (Fin 6) (Fin 6) R)
    (X : Matrix (Fin 6) (Fin 4) R) (D : Matrix (Fin 4) (Fin 4) R) (hBs : ∀ i j, B i j = -B j i)
    (hBd : ∀ i, B i i = 0) :
    pfaffianAux (B.det • D + Xᵀ * B.adjugate * X) [0, 1, 2, 3] =
      pfaffian B ^ 3 * pfaffianAux (fromBlocks B X (-Xᵀ) D)
        ((List.finRange 6).map Sum.inl ++ [Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3]) := by
  have hW : pfaffianAux (B.det • D + Xᵀ * B.adjugate * X) [0, 1, 2, 3] =
      pfaffianAux (B.det • upperAlt D + Xᵀ * B.adjugate * X) [0, 1, 2, 3] :=
    pfaffianAux_congr_pairwise _ _ _ (pairwise_lt_four.imp fun hab => by
      simp only [Matrix.add_apply, Matrix.smul_apply, upperAlt_of_lt D hab])
  have hT : pfaffianAux (fromBlocks B X (-Xᵀ) D)
        ((List.finRange 6).map Sum.inl ++ [Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3]) =
      pfaffianAux (fromBlocks B X (-Xᵀ) (upperAlt D))
        ((List.finRange 6).map Sum.inl ++ [Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3]) := by
    refine pfaffianAux_congr_pairwise _ _ _ (pairwise_lt_ten.imp fun {a b} hab => ?_)
    rcases a with i | i <;> rcases b with j | j
    · simp only [fromBlocks_apply₁₁]
    · simp only [fromBlocks_apply₁₂]
    · simp only [fromBlocks_apply₂₁]
    · rw [fromBlocks_apply₂₂, fromBlocks_apply₂₂, upperAlt_of_lt D]
      simpa only [finSumFinEquiv_apply_right, Fin.lt_def, Fin.val_natAdd,
        Nat.add_lt_add_iff_left] using hab
  rw [hW, hT]
  exact fin4_of_alternating B X (upperAlt D) hBs hBd (upperAlt_skew D) (upperAlt_diag D)

/-- The identity of `schur_pfaffian_six_universal_fin4` on four complement indices `a, b, c, d` of
any type, read in that order and possibly repeated, over any commutative ring: no domain, no
regularity of `2`, no condition on `Pf B` and none on `D`. -/
theorem schur_pfaffian_six_universal {κ : Type*} (B : Matrix (Fin 6) (Fin 6) R)
    (X : Matrix (Fin 6) κ R) (D : Matrix κ κ R) (hBs : ∀ i j, B i j = -B j i)
    (hBd : ∀ i, B i i = 0) (a b c d : κ) :
    pfaffianAux (B.det • D + Xᵀ * B.adjugate * X) [a, b, c, d] =
      pfaffian B ^ 3 * pfaffianAux (Matrix.fromBlocks B X (-Xᵀ) D)
        ((List.finRange 6).map Sum.inl ++ [Sum.inr a, Sum.inr b, Sum.inr c, Sum.inr d]) := by
  let f : Fin 4 → κ := ![a, b, c, d]
  let g : Fin 6 ⊕ Fin 4 → Fin 6 ⊕ κ := Sum.map id f
  have h := schur_pfaffian_six_universal_fin4 B (X.submatrix id f) (D.submatrix f f) hBs hBd
  have hl : ([0, 1, 2, 3] : List (Fin 4)).map f = [a, b, c, d] := rfl
  have hm : ((List.finRange 6).map Sum.inl ++ [Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3] :
      List (Fin 6 ⊕ Fin 4)).map g =
      (List.finRange 6).map Sum.inl ++ [Sum.inr a, Sum.inr b, Sum.inr c, Sum.inr d] := rfl
  have eW : (fun i j => (B.det • D + Xᵀ * B.adjugate * X) (f i) (f j)) =
      (B.det • D.submatrix f f + (X.submatrix id f)ᵀ * B.adjugate * X.submatrix id f :
        Fin 4 → Fin 4 → R) := by
    funext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, transpose_apply,
      submatrix_apply, id]
  have eT : (fun p q => fromBlocks B X (-Xᵀ) D (g p) (g q)) =
      (fromBlocks B (X.submatrix id f) (-(X.submatrix id f)ᵀ) (D.submatrix f f) :
        Fin 6 ⊕ Fin 4 → Fin 6 ⊕ Fin 4 → R) := by
    funext p q
    rcases p with i | i <;> rcases q with j | j <;>
      simp only [g, Sum.map_inl, Sum.map_inr, id, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
        fromBlocks_apply₂₁, fromBlocks_apply₂₂, submatrix_apply, Matrix.neg_apply, transpose_apply]
  rw [← hl, ← hm, ← pfaffianAux_reindex_matrix, ← pfaffianAux_reindex_matrix, eW, eT]
  exact h

namespace SchurUniversal

/-- Three standard `2 × 2` blocks with upper entries `p`, `q`, `r`. -/
def stdBlocks {R : Type*} [CommRing R] (p q r : R) : Matrix (Fin 6) (Fin 6) R :=
  !![0, p, 0, 0, 0, 0; -p, 0, 0, 0, 0, 0; 0, 0, 0, q, 0, 0; 0, 0, -q, 0, 0, 0;
    0, 0, 0, 0, 0, r; 0, 0, 0, 0, -r, 0]

theorem stdBlocks_skew {R : Type*} [CommRing R] (p q r : R) (i j : Fin 6) :
    stdBlocks p q r i j = -stdBlocks p q r j i := by
  fin_cases i <;> fin_cases j <;> simp [stdBlocks]

theorem stdBlocks_diag {R : Type*} [CommRing R] (p q r : R) (i : Fin 6) :
    stdBlocks p q r i i = 0 := by
  fin_cases i <;> simp [stdBlocks]

theorem pfaffian_stdBlocks {R : Type*} [CommRing R] (p q r : R) :
    pfaffian (stdBlocks p q r) = p * q * r := by
  rw [pfaffian, show List.finRange 6 = [0, 1, 2, 3, 4, 5] from rfl]
  change pfaffianAux (fun i j => stdBlocks p q r i j) _ = _
  rw [pfaffianAux_six]
  simp [stdBlocks, mul_assoc]

/-- A singular block over `ℤ`: `Pf B = 0`, and the identity holds without a hypothesis on it. -/
example (X : Matrix (Fin 6) (Fin 4) ℤ) (D : Matrix (Fin 4) (Fin 4) ℤ) :
    pfaffian (stdBlocks (1 : ℤ) 1 0) = 0 ∧
      pfaffianAux ((stdBlocks (1 : ℤ) 1 0).det • D +
          Xᵀ * (stdBlocks (1 : ℤ) 1 0).adjugate * X) [0, 1, 2, 3] =
        pfaffian (stdBlocks (1 : ℤ) 1 0) ^ 3 *
          pfaffianAux (fromBlocks (stdBlocks (1 : ℤ) 1 0) X (-Xᵀ) D)
            ((List.finRange 6).map Sum.inl ++ [Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3]) :=
  ⟨by rw [pfaffian_stdBlocks]; norm_num,
    schur_pfaffian_six_universal_fin4 _ X D (stdBlocks_skew _ _ _) (stdBlocks_diag _ _ _)⟩

/-- A ring of characteristic `2`, in which `2` is not left-regular. -/
example (X : Matrix (Fin 6) (Fin 4) (ZMod 2)) (D : Matrix (Fin 4) (Fin 4) (ZMod 2)) :
    pfaffianAux ((stdBlocks (1 : ZMod 2) 1 1).det • D +
        Xᵀ * (stdBlocks (1 : ZMod 2) 1 1).adjugate * X) [0, 1, 2, 3] =
      pfaffian (stdBlocks (1 : ZMod 2) 1 1) ^ 3 *
        pfaffianAux (fromBlocks (stdBlocks (1 : ZMod 2) 1 1) X (-Xᵀ) D)
          ((List.finRange 6).map Sum.inl ++ [Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3]) :=
  schur_pfaffian_six_universal_fin4 _ X D (stdBlocks_skew _ _ _) (stdBlocks_diag _ _ _)

/-- Over `ZMod 4`, blocks with upper entries `2, 1, 1` give `Pf B = 2`, a nonzero nonunit, so
`Pf B ^ 3 = 0`: the case that the cancellation over a domain cannot reach. -/
example (X : Matrix (Fin 6) (Fin 4) (ZMod 4)) (D : Matrix (Fin 4) (Fin 4) (ZMod 4)) :
    pfaffian (stdBlocks (2 : ZMod 4) 1 1) = 2 ∧ (2 : ZMod 4) ≠ 0 ∧ ¬IsUnit (2 : ZMod 4) ∧
      pfaffianAux ((stdBlocks (2 : ZMod 4) 1 1).det • D +
          Xᵀ * (stdBlocks (2 : ZMod 4) 1 1).adjugate * X) [0, 1, 2, 3] =
        pfaffian (stdBlocks (2 : ZMod 4) 1 1) ^ 3 *
          pfaffianAux (fromBlocks (stdBlocks (2 : ZMod 4) 1 1) X (-Xᵀ) D)
            ((List.finRange 6).map Sum.inl ++ [Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3]) :=
  ⟨by rw [pfaffian_stdBlocks]; decide, by decide, by decide,
    schur_pfaffian_six_universal_fin4 _ X D (stdBlocks_skew _ _ _) (stdBlocks_diag _ _ _)⟩

/-- A tail block that is neither skew nor zero on its diagonal: the entries `1` to `16` in row
order. -/
def countD : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, 2, 3, 4; 5, 6, 7, 8; 9, 10, 11, 12; 13, 14, 15, 16]

/-- The identity at `countD`, whose diagonal entry `countD 0 0 = 1` is nonzero and whose entries
`countD 0 1 = 2` and `countD 1 0 = 5` are not negatives of each other. -/
example (X : Matrix (Fin 6) (Fin 4) ℤ) :
    countD 0 0 ≠ 0 ∧ countD 0 1 ≠ -countD 1 0 ∧
      pfaffianAux ((stdBlocks (1 : ℤ) 1 1).det • countD +
          Xᵀ * (stdBlocks (1 : ℤ) 1 1).adjugate * X) [0, 1, 2, 3] =
        pfaffian (stdBlocks (1 : ℤ) 1 1) ^ 3 *
          pfaffianAux (fromBlocks (stdBlocks (1 : ℤ) 1 1) X (-Xᵀ) countD)
            ((List.finRange 6).map Sum.inl ++ [Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3]) :=
  ⟨by decide, by decide,
    schur_pfaffian_six_universal_fin4 _ X countD (stdBlocks_skew _ _ _) (stdBlocks_diag _ _ _)⟩

/-- The tail block of the reversed-sign control: the pair `0, 1`. -/
def ctrlD : Matrix (Fin 4) (Fin 4) ℤ := !![0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]

/-- The cross block of the reversed-sign control: columns `2` and `3` are `e_0` and `e_1`. -/
def ctrlX : Matrix (Fin 6) (Fin 4) ℤ :=
  !![0, 0, 1, 0; 0, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]

/-- Known-bad control: with the Schur correction subtracted, `det B • D - Xᵀ * adjugate B * X`,
the identity fails at the standard blocks, where `adjugate B = -B`. The tail block is nonzero,
since `Pf_4 (-M) = Pf_4 M` hides a sign change of a correction that stands alone. The final
`decide` evaluates two Pfaffians on four indices of integer matrices (the whole module builds in
3.1 s, Lean 4.35.0, x86-64 Linux); with the sign kept, the same steps give `Pf_4 = -1`, and
`decide` rejects the claim `Pf_4 = 1`. -/
example : pfaffianAux ((stdBlocks (1 : ℤ) 1 1).det • ctrlD -
      ctrlXᵀ * (stdBlocks (1 : ℤ) 1 1).adjugate * ctrlX) [0, 1, 2, 3] ≠
    pfaffian (stdBlocks (1 : ℤ) 1 1) ^ 3 *
      pfaffianAux (fromBlocks (stdBlocks (1 : ℤ) 1 1) ctrlX (-ctrlXᵀ) ctrlD)
        ((List.finRange 6).map Sum.inl ++ [Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3]) := by
  set J := stdBlocks (1 : ℤ) 1 1 with hJdef
  have hJs := stdBlocks_skew (1 : ℤ) 1 1
  have hJd := stdBlocks_diag (1 : ℤ) 1 1
  rw [← schur_pfaffian_six_universal_fin4 J ctrlX ctrlD hJs hJd]
  have hJJ : J * J = -1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hJdef, stdBlocks, Matrix.mul_apply, Fin.sum_univ_succ]
  have hdet : J.det = 1 := by
    rw [det_eq_pfaffian_sq_fin_six J hJs hJd, hJdef, pfaffian_stdBlocks]
    norm_num
  have hadj : J.adjugate = -J := by
    calc J.adjugate = (-J * J) * J.adjugate := by rw [neg_mul, hJJ, neg_neg, Matrix.one_mul]
      _ = -J * (J * J.adjugate) := by rw [Matrix.mul_assoc]
      _ = -J := by rw [mul_adjugate, hdet, one_smul, Matrix.mul_one]
  rw [hadj, hdet, hJdef]
  decide

end SchurUniversal

end Matrix
