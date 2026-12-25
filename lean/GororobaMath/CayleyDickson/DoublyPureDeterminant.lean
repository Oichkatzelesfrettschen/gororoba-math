/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.BorderedLeftMul
public import GororobaMath.CayleyDickson.StiefelEveryDimension
public import GororobaMath.CayleyDickson.StiefelRealZeroDivisor
public import GororobaMath.LinearAlgebra.PfaffianSquare
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.LinearAlgebra.Determinant

/-!
# The determinant of left multiplication by a doubly pure element

Let `y = mk p q` have pure halves at level `n = k + 1` and let `z = p + i q` be its complex
coordinates. Over a field with a square root of `-1`, left multiplication by `y` is conjugate to two
bordered skew matrices `A(z, w)` and `A(w, z)` with `w = p - i q`. Their determinants are squares of
Pfaffians, and the vector `z` lies in the kernel of `A(z, w)` whenever `w · z = 0`. On generic
coordinates this makes the Pfaffian cofactors proportional to the variables, with one common factor.

## Main results

* `Tower.cofactorPolynomial`: the homogeneous integer polynomial `f` of degree `2 ^ (n - 2) - 2`
  with `Pf A(z, w) = -(w · z) f(z)` for every `z` that is `0` at the index `0`
  (`Tower.borderedPfaffian_eq`).
* `Tower.det_mulLeft_real`: `det L_y = N⁴ |f(z)|⁴` with `N = |p|² + |q|²`, at every level `n ≥ 3`.
* `Tower.exists_mul_eq_zero_iff_cofactorValue`: `y ≠ 0` is a zero divisor exactly when `f(z) = 0`.
* `Tower.cofactorPolynomial_three`, `Tower.cofactorPolynomial_four`: `f = Q` at level 4 and
  `f = Q G` at level 5.
* `Tower.not_normPolynomial_dvd_cofactorPolynomial`: `Q` divides `f` at no level from 6 on.
-/

@[expose] public section

namespace CayleyDickson

namespace Tower

universe u

open Matrix MvPolynomial

section Bordered

variable {R : Type u} [CommRing R] {k : ℕ}

theorem borderedBV_self (z w : BitVec k → R) (m : BitVec k) : borderedBV z w m m = 0 := by
  simp [borderedBV]

theorem borderedBV_zero_left (z w : BitVec k → R) {e : BitVec k} (he : e ≠ 0#k) :
    borderedBV z w 0#k e = -w e := by
  simp [borderedBV, he.symm]

theorem borderedBV_zero_right (z w : BitVec k → R) {m : BitVec k} (hm : m ≠ 0#k) :
    borderedBV z w m 0#k = w m := by
  simp [borderedBV, hm]

theorem borderedBV_of_ne (z w : BitVec k → R) {m e : BitVec k} (hm : m ≠ 0#k) (he : e ≠ 0#k)
    (hme : m ≠ e) : borderedBV z w m e = (sign k (m ^^^ e) e : R) * z (m ^^^ e) := by
  simp [borderedBV, hm, he, hme]

theorem xor_ne_zero_of_ne {m e : BitVec k} (h : m ≠ e) : m ^^^ e ≠ 0#k := fun h0 =>
  h (by rw [← xor_xor_cancel_right' m e, h0, BitVec.zero_xor])

theorem borderedBV_skew (z w : BitVec k → R) (m e : BitVec k) :
    borderedBV z w m e = -borderedBV z w e m := by
  by_cases hme : m = e
  · rw [hme, borderedBV_self, neg_zero]
  by_cases hm : m = 0#k
  · rw [hm, borderedBV_zero_left z w fun h => hme (hm.trans h.symm),
      borderedBV_zero_right z w fun h => hme (hm.trans h.symm)]
  by_cases he : e = 0#k
  · rw [he, borderedBV_zero_left z w hm, borderedBV_zero_right z w hm, neg_neg]
  rw [borderedBV_of_ne z w hm he hme, borderedBV_of_ne z w he hm (Ne.symm hme),
    BitVec.xor_comm e m]
  have hx := xor_ne_zero_of_ne hme
  have h1 := sign_xor_right hx e
  rw [xor_xor_cancel_right'] at h1
  rw [h1]
  push_cast
  ring

theorem map_borderedBV {S : Type*} [CommRing S] (φ : R →+* S) (z w : BitVec k → R)
    (m e : BitVec k) : φ (borderedBV z w m e) = borderedBV (φ ∘ z) (φ ∘ w) m e := by
  unfold borderedBV
  split_ifs <;> simp

/-- The bordered matrix of level `k`. -/
def borderedMatrix (z w : BitVec k → R) : Matrix (BitVec k) (BitVec k) R :=
  Matrix.of (borderedBV z w)

/-- A vector `z` without a coordinate at `0` lies in the kernel of its bordered matrix when the
border is orthogonal to it. -/
theorem borderedMatrix_mulVec_self (z w : BitVec k → R) (hz : z 0#k = 0)
    (hw : ∑ e, w e * z e = 0) : borderedMatrix z w *ᵥ z = 0 := by
  ext m
  change ∑ e, borderedBV z w m e * z e = 0
  by_cases hm : m = 0#k
  · subst hm
    rw [← neg_zero, ← hw, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases he : e = 0#k
    · rw [he, hz]
      ring
    · rw [borderedBV_zero_left z w he]
      ring
  · refine Finset.sum_involution (fun e _ => m ^^^ e) (fun e _ => ?_) (fun e _ _ h => ?_)
      (fun _ _ => Finset.mem_univ _) (fun e _ => xor_xor_cancel_left m e)
    · by_cases he : e = 0#k
      · rw [he, hz, BitVec.xor_zero, borderedBV_self]
        ring
      by_cases hme : m = e
      · rw [hme, borderedBV_self, BitVec.xor_self, hz]
        ring
      have hx := xor_ne_zero_of_ne hme
      have hmx : m ≠ m ^^^ e := fun h => he (by
        have := congrArg (m ^^^ ·) h
        simp only [BitVec.xor_self, xor_xor_cancel_left] at this
        exact this.symm)
      rw [borderedBV_of_ne z w hm he hme, borderedBV_of_ne z w hm hx hmx, xor_xor_cancel_left,
        sign_swap hx he fun h => hm (by rw [← xor_xor_cancel_right' m e, h, BitVec.xor_self])]
      push_cast
      ring
    · exact hm (by rw [← xor_xor_cancel_right' m e, h, BitVec.xor_self])

/-- The indices `0, ..., 2 ^ k - 1` in increasing order. -/
def indexList (k : ℕ) : List (BitVec k) := (List.finRange (2 ^ k)).map BitVec.ofFin

theorem indexList_nodup (k : ℕ) : (indexList k).Nodup :=
  (List.nodup_finRange _).map fun a b h => by simpa using h

theorem length_indexList (k : ℕ) : (indexList k).length = 2 ^ k := by
  simp [indexList]

theorem indexList_eq (k : ℕ) : indexList k = 0#k :: (indexList k).tail := by
  have h : (indexList k).head? = some 0#k := by
    have h0 : 0 < (indexList k).length := by rw [length_indexList]; positivity
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h0]
    simp only [indexList, List.getElem_map, List.getElem_finRange]
    congr 1
  exact (List.cons_head?_tail h).symm

theorem ne_zero_of_mem_tail {e : BitVec k} (he : e ∈ (indexList k).tail) : e ≠ 0#k := by
  have h := indexList_nodup k
  rw [indexList_eq, List.nodup_cons] at h
  exact fun h0 => h.1 (h0 ▸ he)

/-- The Pfaffian of the bordered matrix, taken along `indexList k`. -/
def borderedPfaffian (z w : BitVec k → R) : R := pfaffianAux (borderedBV z w) (indexList k)

theorem det_borderedMatrix (z w : BitVec k → R) :
    (borderedMatrix z w).det = borderedPfaffian z w ^ 2 := by
  let g : Fin (2 ^ k) ≃ BitVec k := ⟨BitVec.ofFin, BitVec.toFin, fun _ => rfl, fun _ => rfl⟩
  have h := det_eq_pfaffian_sq ((borderedMatrix z w).submatrix g g)
    (fun i j => borderedBV_skew z w _ _) fun i => borderedBV_self z w _
  rw [det_submatrix_equiv_self] at h
  rw [h, borderedPfaffian, indexList, pfaffian]
  congr 1
  exact pfaffianAux_reindex (borderedBV z w) BitVec.ofFin _ _ rfl

/-- The cofactor of the bordered Pfaffian at position `i` of the border. -/
def borderedCofactor (z : BitVec k → R) (i : Fin (indexList k).tail.length) : R :=
  (-1) ^ (i : ℕ) * pfaffianAux (borderedBV z 0) ((indexList k).tail.eraseIdx i)

theorem borderedPfaffian_eq_sum (z w : BitVec k → R) :
    borderedPfaffian z w =
      -∑ i : Fin (indexList k).tail.length, w (indexList k).tail[i] * borderedCofactor z i := by
  conv_lhs => rw [borderedPfaffian, indexList_eq, pfaffianAux_cons]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : pfaffianAux (borderedBV z w) ((indexList k).tail.eraseIdx i) =
      pfaffianAux (borderedBV z 0) ((indexList k).tail.eraseIdx i) := by
    refine pfaffianAux_congr _ _ _ _ rfl fun a ha b hb => ?_
    have ha0 := ne_zero_of_mem_tail (List.mem_of_mem_eraseIdx ha)
    have hb0 := ne_zero_of_mem_tail (List.mem_of_mem_eraseIdx hb)
    simp [borderedBV, ha0, hb0]
  have h0 : borderedBV z w 0#k (indexList k).tail[i] = -w (indexList k).tail[i] :=
    borderedBV_zero_left z w (ne_zero_of_mem_tail (List.getElem_mem _))
  rw [h0, h, borderedCofactor]
  ring

theorem map_borderedCofactor {S : Type*} [CommRing S] (φ : R →+* S) (z : BitVec k → R)
    (i : Fin (indexList k).tail.length) :
    φ (borderedCofactor z i) = borderedCofactor (φ ∘ z) i := by
  have h := map_pfaffianAux φ (borderedBV z 0) ((indexList k).tail.eraseIdx i)
  rw [borderedCofactor, borderedCofactor, _root_.map_mul, _root_.map_pow, _root_.map_neg,
    _root_.map_one, h]
  congr 2
  ext a b
  rw [map_borderedBV]
  congr 1
  ext
  simp

end Bordered

section Homogeneous

variable {σ ι : Type*} {R : Type u} [CommRing R]

theorem isHomogeneous_pfaffianAux (A : ι → ι → MvPolynomial σ R) :
    ∀ (n : ℕ) (l : List ι), l.length = n → (∀ a ∈ l, ∀ b ∈ l, (A a b).IsHomogeneous 1) →
      (pfaffianAux A l).IsHomogeneous (n / 2)
  | 0, l, hl, _ => by
    rw [List.length_eq_zero_iff.1 hl, pfaffianAux_nil]
    exact isHomogeneous_one σ R
  | 1, l, hl, _ => by
    rw [pfaffianAux_eq_zero_of_odd A l (by rw [hl])]
    exact isHomogeneous_zero σ R _
  | n + 2, [], hl, _ => by simp at hl
  | n + 2, i :: rest, hl, hA => by
    rw [pfaffianAux_cons]
    have hr : rest.length = n + 1 := by simpa using hl
    refine IsHomogeneous.sum _ _ _ fun j _ => ?_
    have h1 : (A i rest[j]).IsHomogeneous 1 :=
      hA i (by simp) _ (List.mem_cons_of_mem _ (List.getElem_mem _))
    have h2 := isHomogeneous_pfaffianAux A n (rest.eraseIdx j)
      (by rw [List.length_eraseIdx_of_lt j.isLt, hr]; rfl)
      fun a ha b hb => hA a (List.mem_cons_of_mem _ (List.mem_of_mem_eraseIdx ha)) b
        (List.mem_cons_of_mem _ (List.mem_of_mem_eraseIdx hb))
    have h3 : ((-1 : MvPolynomial σ R) ^ (j : ℕ)).IsHomogeneous 0 := by
      have := (isHomogeneous_C σ (-1 : R)).pow (j : ℕ)
      simpa using this
    have h4 := (h3.mul h1).mul h2
    rwa [show 0 + 1 + n / 2 = (n + 2) / 2 by omega] at h4

theorem isHomogeneous_of_X_mul {i : σ} {f : MvPolynomial σ R} {n : ℕ}
    (h : (X i * f).IsHomogeneous (n + 1)) : f.IsHomogeneous n := by
  intro d hd
  have h1 : (X i * f).coeff (Finsupp.single i 1 + d) ≠ 0 := by rwa [coeff_X_mul]
  have h2 := h h1
  rw [_root_.map_add] at h2
  simp only [Finsupp.weight_single, Pi.one_apply, smul_eq_mul, mul_one] at h2
  omega

end Homogeneous

section Cofactor

variable {k : ℕ}

/-- The generic vector without a coordinate at `0`: the variable `X b` at every other index. -/
noncomputable def genericVector (k : ℕ) (b : BitVec k) : MvPolynomial (NonzeroIndex k) ℤ :=
  if h : b ≠ 0#k then X ⟨b, h⟩ else 0

theorem genericVector_zero : genericVector k 0#k = 0 := by simp [genericVector]

theorem genericVector_of_ne {b : BitVec k} (h : b ≠ 0#k) :
    genericVector k b = X (⟨b, h⟩ : NonzeroIndex k) := by simp [genericVector, h]

theorem borderedPfaffian_generic_eq_zero (hk : 1 ≤ k)
    (w : BitVec k → MvPolynomial (NonzeroIndex k) ℤ) (hw : ∑ e, w e * genericVector k e = 0) :
    borderedPfaffian (genericVector k) w = 0 := by
  have h1 : (1#k) ≠ 0#k := by
    intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.one_mod_eq_zero_iff, pow_eq_one_iff,
      OfNat.ofNat_ne_one, false_or] at this
    omega
  have h2 : (borderedMatrix (genericVector k) w).det = 0 := by
    refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨genericVector k, fun h => ?_,
      borderedMatrix_mulVec_self _ _ genericVector_zero hw⟩
    have h3 := congrFun h 1#k
    rw [genericVector_of_ne h1] at h3
    exact X_ne_zero _ h3
  rw [det_borderedMatrix] at h2
  exact pow_eq_zero_iff two_ne_zero |>.1 h2

theorem genericVector_mul_borderedCofactor (hk : 1 ≤ k) (i j : Fin (indexList k).tail.length) :
    genericVector k (indexList k).tail[j] * borderedCofactor (genericVector k) i =
      genericVector k (indexList k).tail[i] * borderedCofactor (genericVector k) j := by
  by_cases hij : i = j
  · rw [hij]
  have hnd : (indexList k).tail.Nodup := (indexList_nodup k).tail
  have hne : ∀ {a b : Fin (indexList k).tail.length}, a ≠ b →
      (indexList k).tail[a] ≠ (indexList k).tail[b] := fun {a b} hab h =>
    hab (Fin.ext ((hnd.getElem_inj_iff).1 h))
  let w : BitVec k → MvPolynomial (NonzeroIndex k) ℤ := fun e =>
    if e = (indexList k).tail[i] then genericVector k (indexList k).tail[j]
    else if e = (indexList k).tail[j] then -genericVector k (indexList k).tail[i] else 0
  have hw : ∑ e, w e * genericVector k e = 0 := by
    rw [Finset.sum_eq_add ((indexList k).tail[i]) ((indexList k).tail[j]) (hne hij)
      (fun e _ he => by
        simp only [w, he.1, he.2, ↓reduceIte, zero_mul])
      (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)]
    have e1 : w (indexList k).tail[i] = genericVector k (indexList k).tail[j] := ite_eq_left rfl
    have e2 : w (indexList k).tail[j] = -genericVector k (indexList k).tail[i] := by
      simp only [w, (hne hij).symm, ↓reduceIte]
    rw [e1, e2]
    ring
  have h := borderedPfaffian_generic_eq_zero hk w hw
  rw [borderedPfaffian_eq_sum, neg_eq_zero, Finset.sum_eq_add i j hij
    (fun e _ he => by simp only [w, hne he.1, hne he.2, ↓reduceIte, zero_mul])
    (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)] at h
  simp only [w, ↓reduceIte, (hne hij).symm] at h
  linear_combination h

theorem exists_cofactorPolynomial (hk : 2 ≤ k) : ∃ f : MvPolynomial (NonzeroIndex k) ℤ,
    f.IsHomogeneous (2 ^ (k - 1) - 2) ∧ ∀ i : Fin (indexList k).tail.length,
      borderedCofactor (genericVector k) i = genericVector k (indexList k).tail[i] * f := by
  have hlen : (indexList k).tail.length = 2 ^ k - 1 := by
    rw [List.length_tail, length_indexList]
  have h4 : 4 ≤ 2 ^ k := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hhalf : 2 ^ k = 2 * 2 ^ (k - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  let i₀ : Fin (indexList k).tail.length := ⟨0, by omega⟩
  let i₁ : Fin (indexList k).tail.length := ⟨1, by omega⟩
  have hT : ∀ i : Fin (indexList k).tail.length, (indexList k).tail[i] ≠ 0#k := fun i =>
    ne_zero_of_mem_tail (List.getElem_mem _)
  have hne : (indexList k).tail[i₀] ≠ (indexList k).tail[i₁] := fun h => by
    have := ((indexList_nodup k).tail.getElem_inj_iff).1 h
    simp [i₀, i₁] at this
  have h01 := genericVector_mul_borderedCofactor (by omega : 1 ≤ k) i₀ i₁
  rw [genericVector_of_ne (hT i₀), genericVector_of_ne (hT i₁)] at h01
  have hdvd : (X (⟨_, hT i₀⟩ : NonzeroIndex k) : MvPolynomial (NonzeroIndex k) ℤ) ∣
      borderedCofactor (genericVector k) i₀ := by
    have hp : Prime (X (⟨_, hT i₀⟩ : NonzeroIndex k) : MvPolynomial (NonzeroIndex k) ℤ) :=
      prime_X
    rcases hp.dvd_or_dvd (Dvd.intro _ h01.symm) with h | h
    · exact absurd (congrArg Subtype.val (X_dvd_X.1 h)) hne
    · exact h
  obtain ⟨f, hf⟩ := hdvd
  have hall : ∀ i, borderedCofactor (genericVector k) i =
      genericVector k (indexList k).tail[i] * f := fun i => by
    have h := genericVector_mul_borderedCofactor (by omega : 1 ≤ k) i i₀
    rw [genericVector_of_ne (hT i₀), hf] at h
    refine mul_left_cancel₀ (X_ne_zero (⟨_, hT i₀⟩ : NonzeroIndex k)) ?_
    rw [h]
    ring
  refine ⟨f, ?_, hall⟩
  have hdeg : (borderedCofactor (genericVector k) i₀).IsHomogeneous (2 ^ (k - 1) - 2 + 1) := by
    rw [borderedCofactor]
    have h1 := isHomogeneous_pfaffianAux (borderedBV (genericVector k) 0) _
      ((indexList k).tail.eraseIdx i₀) rfl fun a ha b hb => by
        have ha0 := ne_zero_of_mem_tail (List.mem_of_mem_eraseIdx ha)
        have hb0 := ne_zero_of_mem_tail (List.mem_of_mem_eraseIdx hb)
        by_cases hab : a = b
        · rw [hab, borderedBV_self]
          exact isHomogeneous_zero _ _ _
        rw [borderedBV_of_ne _ _ ha0 hb0 hab, genericVector_of_ne (xor_ne_zero_of_ne hab),
          ← _root_.map_intCast (C : ℤ →+* MvPolynomial (NonzeroIndex k) ℤ)]
        exact isHomogeneous_C_mul_X _ _
    have h2 : ((indexList k).tail.eraseIdx i₀).length / 2 = 2 ^ (k - 1) - 2 + 1 := by
      rw [List.length_eraseIdx_of_lt i₀.isLt]
      omega
    rw [h2] at h1
    simpa [i₀] using h1
  rw [hf] at hdeg
  exact isHomogeneous_of_X_mul hdeg

/-- The polynomial `f` with `Pf A(z, w) = -(w · z) f(z)`. -/
noncomputable def cofactorPolynomial (k : ℕ) (hk : 2 ≤ k) : MvPolynomial (NonzeroIndex k) ℤ :=
  (exists_cofactorPolynomial hk).choose

theorem isHomogeneous_cofactorPolynomial (hk : 2 ≤ k) :
    (cofactorPolynomial k hk).IsHomogeneous (2 ^ (k - 1) - 2) :=
  (exists_cofactorPolynomial hk).choose_spec.1

/-- The value of an integer polynomial at the coordinates of `z` away from the index `0`. -/
noncomputable def evalAt {R : Type u} [CommRing R] (z : BitVec k → R)
    (f : MvPolynomial (NonzeroIndex k) ℤ) : R := eval₂ (Int.castRingHom R) (fun b => z b.1) f

theorem borderedPfaffian_eq {R : Type u} [CommRing R] (hk : 2 ≤ k) (z w : BitVec k → R)
    (hz : z 0#k = 0) :
    borderedPfaffian z w = -(∑ e, w e * z e) * evalAt z (cofactorPolynomial k hk) := by
  let φ : MvPolynomial (NonzeroIndex k) ℤ →+* R :=
    eval₂Hom (Int.castRingHom R) fun b => z b.1
  have hφ : φ ∘ genericVector k = z := by
    ext b
    by_cases hb : b = 0#k
    · rw [Function.comp_apply, hb, genericVector_zero, _root_.map_zero, hz]
    · rw [Function.comp_apply, genericVector_of_ne hb]
      exact eval₂_X _ _ _
  have hc : ∀ i, borderedCofactor z i =
      z (indexList k).tail[i] * evalAt z (cofactorPolynomial k hk) := fun i => by
    have h := congrArg φ ((exists_cofactorPolynomial hk).choose_spec.2 i)
    rw [map_borderedCofactor, _root_.map_mul, hφ] at h
    rw [h]
    exact congrArg (· * _) (congrFun hφ _)
  have hsum : ∑ e, w e * z e =
      ∑ i : Fin (indexList k).tail.length, w (indexList k).tail[i] * z (indexList k).tail[i] := by
    have hnd := indexList_nodup k
    have huniv : (Finset.univ : Finset (BitVec k)) = (indexList k).toFinset := by
      ext b
      simp only [Finset.mem_univ, indexList, List.mem_toFinset, List.mem_map, List.mem_finRange,
        true_and, true_iff]
      exact ⟨b.toFin, rfl⟩
    refine Eq.trans ?_ (Fin.sum_univ_fun_getElem (indexList k).tail fun e => w e * z e).symm
    rw [huniv, List.sum_toFinset _ hnd]
    conv_lhs => rw [indexList_eq, List.map_cons, List.sum_cons, hz, mul_zero, zero_add]
  rw [borderedPfaffian_eq_sum, hsum, neg_mul, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hc]
  ring

end Cofactor

section Transport

/-- The determinant of a block matrix with zero diagonal blocks of one even size. -/
theorem det_fromBlocks_zero_diagonal {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (hn : Even (Fintype.card n)) (B C : Matrix n n R) :
    (fromBlocks 0 B C 0).det = B.det * C.det := by
  have h : fromBlocks 0 B C 0 =
      fromBlocks B 0 0 C * (fromBlocks 1 1 0 1 * fromBlocks (-1) 0 1 1 * fromBlocks 1 (-1) 0 1 :
        Matrix (n ⊕ n) (n ⊕ n) R) := by
    simp [fromBlocks_multiply]
  rw [h, det_mul, det_mul, det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₂₁,
    det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁, det_neg, hn.neg_one_pow]
  simp

variable {K : Type u} [Field K] [StarRing K] [TrivialStar K] {k : ℕ}

/-- The two coordinates `φ` for `ι` and `-ι` as a linear isomorphism onto two copies of the lower
level. -/
def phiEquiv (h2 : (2 : K) ≠ 0) (ι : K) (hι : ι * ι = -1) (k : ℕ) :
    Tower K (k + 1) ≃ₗ[K] Tower K k × Tower K k where
  toFun x := (phi ι x, phi (-ι) x)
  invFun u := mk ((2 : K)⁻¹ • (u.1 + u.2)) (star ((-(2 : K)⁻¹ * ι) • (u.1 - u.2)))
  map_add' x y := by
    rcases x with ⟨a, b⟩
    rcases y with ⟨c, d⟩
    change (a + c + ι • star (b + d), a + c + (-ι) • star (b + d)) = _
    refine Prod.ext ?_ ?_
    · change _ = (a + ι • star b) + (c + ι • star d)
      rw [star_add]
      module
    · change _ = (a + (-ι) • star b) + (c + (-ι) • star d)
      rw [star_add]
      module
  map_smul' r x := by
    rcases x with ⟨a, b⟩
    change (r • a + ι • star (r • b), r • a + (-ι) • star (r • b)) = _
    refine Prod.ext ?_ ?_
    · change _ = r • (a + ι • star b)
      rw [star_smul']
      module
    · change _ = r • (a + (-ι) • star b)
      rw [star_smul']
      module
  left_inv x := by
    rcases x with ⟨a, b⟩
    change mk ((2 : K)⁻¹ • ((a + ι • star b) + (a + (-ι) • star b)))
      (star ((-(2 : K)⁻¹ * ι) • ((a + ι • star b) - (a + (-ι) • star b)))) = mk a b
    have h1 : (2 : K)⁻¹ • ((a + ι • star b) + (a + (-ι) • star b)) = a := by
      rw [show (a + ι • star b) + (a + (-ι) • star b) = (2 : K) • a by module, smul_smul,
        inv_mul_cancel₀ h2, one_smul]
    have h3 : (-(2 : K)⁻¹ * ι) • ((a + ι • star b) - (a + (-ι) • star b)) = star b := by
      rw [show (a + ι • star b) - (a + (-ι) • star b) = (2 * ι) • star b by module, smul_smul,
        show -(2 : K)⁻¹ * ι * (2 * ι) = -((2 : K)⁻¹ * 2) * (ι * ι) by ring, hι,
        inv_mul_cancel₀ h2, neg_mul_neg, one_mul, one_smul]
    rw [h1, h3, star_star]
  right_inv u := by
    rcases u with ⟨u, v⟩
    have h3 : ι • (-(2 : K)⁻¹ * ι) • (u - v) = (2 : K)⁻¹ • (u - v) := by
      rw [smul_smul, show ι * (-(2 : K)⁻¹ * ι) = -(2 : K)⁻¹ * (ι * ι) by ring, hι, neg_mul_neg,
        mul_one]
    refine Prod.ext ?_ ?_
    · change (2 : K)⁻¹ • (u + v) + ι • star (star ((-(2 : K)⁻¹ * ι) • (u - v))) = u
      rw [star_star, h3, ← smul_add, show u + v + (u - v) = (2 : K) • u by module, smul_smul,
        inv_mul_cancel₀ h2, one_smul]
    · change (2 : K)⁻¹ • (u + v) + (-ι) • star (star ((-(2 : K)⁻¹ * ι) • (u - v))) = v
      rw [star_star, neg_smul, h3, ← sub_eq_add_neg, ← smul_sub,
        show u + v - (u - v) = (2 : K) • v by module, smul_smul, inv_mul_cancel₀ h2, one_smul]

/-- Over a field with `2 ≠ 0` and a square root `ι` of `-1`, left multiplication by `mk p q` with
pure `p` and `q` has the determinant of the two bordered matrices of `p + ι q` and `p - ι q`. -/
theorem det_mulLeft_eq_mul (h2 : (2 : K) ≠ 0) (ι : K) (hι : ι * ι = -1) (hk : 1 ≤ k)
    {p q : Tower K k} (hp : re k p = 0) (hq : re k q = 0) :
    LinearMap.det (mulLeft K (k + 1) (mk p q)) =
      (borderedMatrix (fun a => (basis K k).repr p a + ι * (basis K k).repr q a)
        (fun a => (basis K k).repr p a - ι * (basis K k).repr q a)).det *
      (borderedMatrix (fun a => (basis K k).repr p a - ι * (basis K k).repr q a)
        (fun a => (basis K k).repr p a + ι * (basis K k).repr q a)).det := by
  set z : BitVec k → K := fun a => (basis K k).repr p a + ι * (basis K k).repr q a with hz
  set w : BitVec k → K := fun a => (basis K k).repr p a - ι * (basis K k).repr q a with hw
  have hp0 : (basis K k).repr p 0#k = 0 := by rw [← re_eq_repr_zero, hp]
  have hq0 : (basis K k).repr q 0#k = 0 := by rw [← re_eq_repr_zero, hq]
  let e := phiEquiv h2 ι hι k
  let g : Tower K k × Tower K k →ₗ[K] Tower K k × Tower K k :=
    (e : Tower K (k + 1) →ₗ[K] _) ∘ₗ mulLeft K (k + 1) (mk p q) ∘ₗ (e.symm : _ →ₗ[K] _)
  have hg : LinearMap.det (mulLeft K (k + 1) (mk p q)) = LinearMap.det g :=
    (LinearMap.det_conj _ e).symm
  have key : ∀ (u : Tower K k × Tower K k) (m : BitVec k),
      (basis K k).repr (g u).1 m = ∑ a, borderedBV z w m a * (basis K k).repr u.2 a ∧
      (basis K k).repr (g u).2 m = ∑ a, borderedBV w z m a * (basis K k).repr u.1 a := by
    intro u m
    obtain ⟨x, rfl⟩ := e.surjective u
    rcases x with ⟨r, s⟩
    have hx : g (e (mk r s)) = e (mk p q * mk r s) := by
      simp [g, mulLeft_apply]
    change (basis K k).repr (g (e (mk r s))).1 m = _ ∧ (basis K k).repr (g (e (mk r s))).2 m = _
    rw [hx, mk_mul_mk]
    refine ⟨?_, ?_⟩
    · have h := phi_coord ι hι hp0 hq0 r s m
      refine h.trans (Finset.sum_congr rfl fun a _ => ?_)
      change _ = _ * (basis K k).repr (r + (-ι) • star s) a
      rw [neg_smul, ← sub_eq_add_neg]
    · have h := phi_coord (-ι) (by rw [neg_mul_neg, hι]) hp0 hq0 r s m
      refine h.trans (Finset.sum_congr rfl fun a _ => ?_)
      change _ = _ * (basis K k).repr (r + ι • star s) a
      rw [neg_smul, sub_neg_eq_add]
      simp only [neg_mul, sub_neg_eq_add, ← sub_eq_add_neg]
      rfl
  rw [hg, ← LinearMap.det_toMatrix ((basis K k).prod (basis K k))]
  have hM : LinearMap.toMatrix ((basis K k).prod (basis K k)) ((basis K k).prod (basis K k)) g =
      fromBlocks 0 (borderedMatrix z w) (borderedMatrix w z) 0 := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    rcases i with i | i <;> rcases j with j | j
    · rw [Module.Basis.prod_repr_inl, (key _ i).1]
      simp [Module.Basis.prod_apply]
    · rw [Module.Basis.prod_repr_inl, (key _ i).1]
      simp [Module.Basis.prod_apply, borderedMatrix, Finsupp.single_apply]
    · rw [Module.Basis.prod_repr_inr, (key _ i).2]
      simp [Module.Basis.prod_apply, borderedMatrix, Finsupp.single_apply]
    · rw [Module.Basis.prod_repr_inr, (key _ i).2]
      simp [Module.Basis.prod_apply]
  rw [hM, det_fromBlocks_zero_diagonal]
  rw [Fintype.card_congr BitVec.equivFin.toEquiv, Fintype.card_fin]
  exact (Nat.even_pow.2 ⟨even_two, by omega⟩)

/-- The determinant formula over a field with `2 ≠ 0` and a square root `ι` of `-1`:
`det L_y = (z · w)⁴ f(z)² f(w)²` for `y = mk p q` with pure halves, `z = p + ι q`, `w = p - ι q`. -/
theorem det_mulLeft_eq (h2 : (2 : K) ≠ 0) (ι : K) (hι : ι * ι = -1) (hk : 2 ≤ k)
    {p q : Tower K k} (hp : re k p = 0) (hq : re k q = 0) :
    LinearMap.det (mulLeft K (k + 1) (mk p q)) = (dot k p p + dot k q q) ^ 4 *
      evalAt (fun a => (basis K k).repr p a + ι * (basis K k).repr q a)
        (cofactorPolynomial k hk) ^ 2 *
      evalAt (fun a => (basis K k).repr p a - ι * (basis K k).repr q a)
        (cofactorPolynomial k hk) ^ 2 := by
  have hp0 : (basis K k).repr p 0#k = 0 := by rw [← re_eq_repr_zero, hp]
  have hq0 : (basis K k).repr q 0#k = 0 := by rw [← re_eq_repr_zero, hq]
  rw [det_mulLeft_eq_mul h2 ι hι (by omega) hp hq, det_borderedMatrix, det_borderedMatrix,
    borderedPfaffian_eq hk _ _ (by simp only [hp0, hq0]; ring),
    borderedPfaffian_eq hk _ _ (by simp only [hp0, hq0]; ring)]
  have hN : ∑ e, ((basis K k).repr p e - ι * (basis K k).repr q e) *
      ((basis K k).repr p e + ι * (basis K k).repr q e) = dot k p p + dot k q q := by
    rw [dot_eq_sum_repr, dot_eq_sum_repr, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    linear_combination (-(basis K k).repr q e * (basis K k).repr q e) * hι
  have hN' : ∑ e, ((basis K k).repr p e + ι * (basis K k).repr q e) *
      ((basis K k).repr p e - ι * (basis K k).repr q e) = dot k p p + dot k q q := by
    rw [← hN]
    exact Finset.sum_congr rfl fun e _ => mul_comm _ _
  rw [hN, hN']
  ring

end Transport

section Real

variable {k : ℕ}

/-- The complex coordinates `z = p + i q` of a doubly pure element `mk p q`. -/
noncomputable def complexCoordinate (p q : Tower ℝ k) (b : NonzeroIndex k) : ℂ :=
  ((basis ℝ k).repr p b.1 : ℂ) + Complex.I * ((basis ℝ k).repr q b.1 : ℂ)

/-- The value of the cofactor polynomial at the complex coordinates of `mk p q`. -/
noncomputable def cofactorValue (hk : 2 ≤ k) (p q : Tower ℝ k) : ℂ :=
  aeval (complexCoordinate p q) (cofactorPolynomial k hk)

theorem map_det_mulLeft {K L : Type*} [Field K] [StarRing K] [TrivialStar K] [Field L] [StarRing L]
    [TrivialStar L] (φ : K →+* L) (y : Tower K k) :
    φ (LinearMap.det (mulLeft K k y)) = LinearMap.det (mulLeft L k (map φ k y)) := by
  rw [← LinearMap.det_toMatrix (basis K k), ← LinearMap.det_toMatrix (basis L k), RingHom.map_det]
  congr 1
  ext i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, toMatrix_mulLeft_apply, toMatrix_mulLeft_apply,
    ← map_e φ, ← map_mul, repr_map]

/-- The determinant formula: `det L_y = N⁴ |f(z)|⁴` for a doubly pure `y = mk p q` of level
`k + 1`, with `N = |p|² + |q|²` and `z = p + i q`. -/
theorem det_mulLeft_real (hk : 2 ≤ k) {p q : Tower ℝ k} (hp : re k p = 0) (hq : re k q = 0) :
    LinearMap.det (mulLeft ℝ (k + 1) (mk p q)) =
      (dot k p p + dot k q q) ^ 4 * ‖cofactorValue hk p q‖ ^ 4 := by
  have h1 := map_det_mulLeft TrivStarComplex.ofReal (mk p q)
  have h2 : map TrivStarComplex.ofReal (k + 1) (mk p q) =
      mk (map TrivStarComplex.ofReal k p) (map TrivStarComplex.ofReal k q) := rfl
  rw [h2, det_mulLeft_eq TrivStarComplex.two_ne_zero' TrivStarComplex.I TrivStarComplex.I_mul_I hk
    (by rw [re_map, hp, _root_.map_zero]) (by rw [re_map, hq, _root_.map_zero]), dot_map, dot_map,
    ← _root_.map_add, ← _root_.map_pow] at h1
  have hz : evalAt (fun a => (basis TrivStarComplex k).repr (map TrivStarComplex.ofReal k p) a +
      TrivStarComplex.I * (basis TrivStarComplex k).repr (map TrivStarComplex.ofReal k q) a)
      (cofactorPolynomial k hk) = (cofactorValue hk p q : ℂ) := by
    simp only [repr_map]
    rfl
  have hw : evalAt (fun a => (basis TrivStarComplex k).repr (map TrivStarComplex.ofReal k p) a -
      TrivStarComplex.I * (basis TrivStarComplex k).repr (map TrivStarComplex.ofReal k q) a)
      (cofactorPolynomial k hk) = (starRingEnd ℂ) (cofactorValue hk p q) := by
    simp only [repr_map]
    have h3 := eval₂_comp_left (starRingEnd ℂ) (Int.castRingHom ℂ) (complexCoordinate p q)
      (cofactorPolynomial k hk)
    have h4 : (starRingEnd ℂ).comp (Int.castRingHom ℂ) = Int.castRingHom ℂ := RingHom.ext_int _ _
    rw [h4] at h3
    refine Eq.trans ?_ h3.symm
    have h5 : (starRingEnd ℂ) ∘ complexCoordinate p q = fun b : NonzeroIndex k =>
        ((basis ℝ k).repr p b.1 : ℂ) - Complex.I * ((basis ℝ k).repr q b.1 : ℂ) := by
      ext b
      simp [complexCoordinate, sub_eq_add_neg]
    rw [h5]
    rfl
  rw [hz, hw] at h1
  have h6 : ((LinearMap.det (mulLeft ℝ (k + 1) (mk p q)) : ℝ) : ℂ) =
      (((dot k p p + dot k q q) ^ 4 : ℝ) : ℂ) * cofactorValue hk p q ^ 2 *
        (starRingEnd ℂ) (cofactorValue hk p q) ^ 2 := h1
  apply Complex.ofReal_injective
  rw [h6, mul_assoc, ← mul_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  ring

/-- A nonzero doubly pure element is a zero divisor exactly when the cofactor polynomial vanishes at
its complex coordinates. -/
theorem exists_mul_eq_zero_iff_cofactorValue (hk : 2 ≤ k) {p q : Tower ℝ k} (hp : re k p = 0)
    (hq : re k q = 0) (hy : mk p q ≠ 0) :
    (∃ x : Tower ℝ (k + 1), x ≠ 0 ∧ mk p q * x = 0) ↔ cofactorValue hk p q = 0 := by
  have h1 : (∃ x : Tower ℝ (k + 1), x ≠ 0 ∧ mk p q * x = 0) ↔
      LinearMap.det (mulLeft ℝ (k + 1) (mk p q)) = 0 := by
    rw [← LinearMap.det_toMatrix (basis ℝ (k + 1)), ← Matrix.exists_mulVec_eq_zero_iff]
    constructor
    · rintro ⟨x, hx0, hx⟩
      refine ⟨(basis ℝ (k + 1)).repr x, fun h => hx0 ?_, ?_⟩
      · exact (basis ℝ (k + 1)).ext_elem fun b => by rw [_root_.map_zero]; exact congrFun h b
      · rw [LinearMap.toMatrix_mulVec_repr, mulLeft_apply, hx, _root_.map_zero]
        rfl
    · rintro ⟨v, hv0, hv⟩
      refine ⟨(basis ℝ (k + 1)).equivFun.symm v, fun h => hv0 ?_, ?_⟩
      · rwa [LinearEquiv.symm_apply_eq, _root_.map_zero] at h
      · refine (basis ℝ (k + 1)).equivFun.injective ?_
        have h2 := LinearMap.toMatrix_mulVec_repr (basis ℝ (k + 1)) (basis ℝ (k + 1))
          (mulLeft ℝ (k + 1) (mk p q)) ((basis ℝ (k + 1)).equivFun.symm v)
        have h3 : ((basis ℝ (k + 1)).repr ((basis ℝ (k + 1)).equivFun.symm v) :
            BitVec (k + 1) → ℝ) = v := (basis ℝ (k + 1)).equivFun.apply_symm_apply v
        rw [h3, hv] at h2
        rw [_root_.map_zero]
        exact h2.symm
  have hN : dot k p p + dot k q q ≠ 0 := by
    have h2 := dot_self_ne_zero (R := ℝ) (fun x => mul_self_nonneg x) hy
    rwa [dot_mk] at h2
  rw [h1, det_mulLeft_real hk hp hq]
  constructor
  · intro h
    have h2 := (mul_eq_zero.1 h).resolve_left (pow_ne_zero 4 hN)
    exact norm_eq_zero.1 ((pow_eq_zero_iff (by norm_num)).1 h2)
  · intro h
    rw [h]
    simp

end Real

section Shape

variable {k : ℕ}

/-- The quadratic form `Q(z) = ∑ z_b²` as a polynomial. -/
noncomputable def normPolynomial (k : ℕ) : MvPolynomial (NonzeroIndex k) ℤ := ∑ b, X b ^ 2

theorem evalAt_genericVector (f : MvPolynomial (NonzeroIndex k) ℤ) :
    evalAt (genericVector k) f = f := by
  have h1 : (fun b : NonzeroIndex k => genericVector k b.1) = X := by
    ext1 b
    exact genericVector_of_ne b.2
  have h2 : Int.castRingHom (MvPolynomial (NonzeroIndex k) ℤ) = C := RingHom.ext_int _ _
  rw [evalAt, h1, h2, eval₂_eta]

/-- The cofactor polynomial is determined by one value of the bordered Pfaffian. -/
theorem cofactorPolynomial_eq_of_borderedPfaffian (hk : 2 ≤ k) {b : BitVec k} (hb : b ≠ 0#k)
    {g : MvPolynomial (NonzeroIndex k) ℤ}
    (h : borderedPfaffian (genericVector k) (Pi.single b 1) = -(genericVector k b) * g) :
    cofactorPolynomial k hk = g := by
  rw [borderedPfaffian_eq hk _ _ genericVector_zero, evalAt_genericVector] at h
  have h1 : ∑ e, (Pi.single b 1 : BitVec k → MvPolynomial (NonzeroIndex k) ℤ) e *
      genericVector k e = genericVector k b := by
    simp [Pi.single_apply]
  rw [h1, neg_mul, neg_mul, neg_inj, genericVector_of_ne hb] at h
  exact mul_left_cancel₀ (X_ne_zero _) h

theorem aeval_normPolynomial (p q : Tower ℝ k) (hp : re k p = 0) (hq : re k q = 0) :
    aeval (complexCoordinate p q) (normPolynomial k) =
      ((dot k p p - dot k q q : ℝ) : ℂ) + 2 * Complex.I * ((dot k p q : ℝ) : ℂ) := by
  have hp0 : (basis ℝ k).repr p 0#k = 0 := by rw [← re_eq_repr_zero, hp]
  have hq0 : (basis ℝ k).repr q 0#k = 0 := by rw [← re_eq_repr_zero, hq]
  have hs : ∀ g : BitVec k → ℂ, g 0#k = 0 → ∑ b : NonzeroIndex k, g b.1 = ∑ b, g b := fun g hg => by
    rw [← Fintype.sum_subtype_add_sum_subtype (fun b : BitVec k => b ≠ 0#k) g]
    refine (add_eq_left.2 (Finset.sum_eq_zero fun b _ => ?_)).symm
    rw [not_not.1 b.2, hg]
  rw [normPolynomial, _root_.map_sum]
  simp only [_root_.map_pow, aeval_X, complexCoordinate]
  rw [hs (fun b => ((basis ℝ k).repr p b + Complex.I * (basis ℝ k).repr q b : ℂ) ^ 2)
    (by simp [hp0, hq0]), dot_eq_sum_repr, dot_eq_sum_repr, dot_eq_sum_repr]
  push_cast
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  linear_combination ((basis ℝ k).repr q b : ℂ) ^ 2 * Complex.I_sq

/-- From level 6 on (`k ≥ 5`) the quadratic form does not divide the cofactor polynomial. -/
theorem not_normPolynomial_dvd_cofactorPolynomial (hk : 5 ≤ k) :
    ¬ normPolynomial k ∣ cofactorPolynomial k (by omega) := by
  rintro ⟨g, hg⟩
  obtain ⟨p, q, hp, hq, hpp, hp0, hpq, h, -⟩ := exists_stiefel_invertible_real hk
  have hy : mk p q ≠ 0 := fun h0 => hp0 (by
    rw [(mk_inj (a := p) (b := q) (c := 0) (d := 0)).1 h0 |>.1, dot_zero_left])
  have h1 : cofactorValue (by omega) p q = 0 := by
    rw [cofactorValue, hg, _root_.map_mul, aeval_normPolynomial p q hp hq, hpp, hpq]
    simp
  obtain ⟨x, hx0, hx⟩ := (exists_mul_eq_zero_iff_cofactorValue (by omega) hp hq hy).2 h1
  exact hx0 (h x hx)

end Shape

section LowLevels

open PfaffianSixteen

theorem borderedPfaffian_four {R : Type u} [CommRing R] (z w : BitVec 4 → R) :
    borderedPfaffian z w =
      rhsv (fun n => z (BitVec.ofNat 4 n)) (fun n => w (BitVec.ofNat 4 n)) := by
  rw [← PfaffianSixteenSchur.pfaffian_sixteen, borderedPfaffian, indexList, pfaffian,
    ← pfaffianAux_reindex (borderedBV z w) BitVec.ofFin _ (List.finRange (2 ^ 4)) rfl]
  refine pfaffianAux_congr _ _ _ _ rfl fun a _ b _ => ?_
  rw [of_apply, borderedA_eq_borderedBV]
  congr 1 <;> exact BitVec.eq_of_toNat_eq (by simp)

/-- At level 5 (`k = 4`) the cofactor polynomial is `Q G`, with `Q` and `G` the forms `qv` and `gv`
of `PfaffianSixteen`. -/
theorem cofactorPolynomial_four : cofactorPolynomial 4 (by norm_num) =
    qv (fun n => genericVector 4 (BitVec.ofNat 4 n)) *
      gv (fun n => genericVector 4 (BitVec.ofNat 4 n)) := by
  refine cofactorPolynomial_eq_of_borderedPfaffian _ (b := 1#4) (by decide) ?_
  rw [borderedPfaffian_four, rhsv]
  have h : ∑ j ∈ Finset.range 15, genericVector 4 (BitVec.ofNat 4 (j + 1)) *
      (Pi.single 1#4 1 : BitVec 4 → MvPolynomial (NonzeroIndex 4) ℤ) (BitVec.ofNat 4 (j + 1)) =
        genericVector 4 1#4 := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j hj hj0
      have h1 : BitVec.ofNat 4 (j + 1) ≠ 1#4 := fun h => hj0 (by
        have h2 := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat, Finset.mem_range] at h2 hj
        omega)
      rw [Pi.single_eq_of_ne h1, mul_zero]
    · simp
  rw [h, mul_assoc]

/-- At level 4 (`k = 3`) the cofactor polynomial is the quadratic form `Q`. -/
theorem cofactorPolynomial_three : cofactorPolynomial 3 (by norm_num) = normPolynomial 3 := by
  refine cofactorPolynomial_eq_of_borderedPfaffian _ (b := 1#3) (by decide) ?_
  have hl : indexList 3 = [0#3, 1#3, 2#3, 3#3, 4#3, 5#3, 6#3, 7#3] := by decide
  have hw : ∀ e : BitVec 3, e ≠ 0#3 → e ≠ 1#3 → borderedBV (genericVector 3)
      (Pi.single 1#3 1) 0#3 e = 0 := fun e h0 h1 => by
    rw [borderedBV_zero_left _ _ h0, Pi.single_eq_of_ne h1, neg_zero]
  have hn : normPolynomial 3 = genericVector 3 1#3 ^ 2 + genericVector 3 2#3 ^ 2 +
      genericVector 3 3#3 ^ 2 + genericVector 3 4#3 ^ 2 + genericVector 3 5#3 ^ 2 +
      genericVector 3 6#3 ^ 2 + genericVector 3 7#3 ^ 2 := by
    have h1 : normPolynomial 3 = ∑ b : NonzeroIndex 3, genericVector 3 b.1 ^ 2 :=
      Finset.sum_congr rfl fun b _ => by rw [genericVector_of_ne b.2]
    have h2 := Fintype.sum_subtype_add_sum_subtype (fun b : BitVec 3 => b ≠ 0#3)
      fun b => genericVector 3 b ^ 2
    have h3 : ∑ b : {b : BitVec 3 // ¬ b ≠ 0#3}, genericVector 3 b.1 ^ 2 = 0 :=
      Finset.sum_eq_zero fun b _ => by rw [not_not.1 b.2, genericVector_zero]; ring
    rw [h3, add_zero] at h2
    have h4 : (Finset.univ : Finset (BitVec 3)) =
        {0#3, 1#3, 2#3, 3#3, 4#3, 5#3, 6#3, 7#3} := by decide
    rw [h1, h2, h4]
    simp only [Finset.mem_insert, BitVec.zero_eq_one_iff, OfNat.ofNat_ne_zero, BitVec.reduceEq,
      Finset.mem_singleton, or_self, not_false_eq_true, Finset.sum_insert, genericVector_zero,
      ne_eq, zero_pow, Finset.sum_singleton, zero_add]
    ring
  have hb : ∀ m e : BitVec 3, m ≠ 0#3 → e ≠ 0#3 → m ≠ e → borderedBV (genericVector 3)
      (Pi.single 1#3 1) m e = (sign 3 (m ^^^ e) e : MvPolynomial (NonzeroIndex 3) ℤ) *
        genericVector 3 (m ^^^ e) := fun m e hm he hme => borderedBV_of_ne _ _ hm he hme
  have h01 : borderedBV (genericVector 3) (Pi.single 1#3 1) 0#3 1#3 = -1 := by
    rw [borderedBV_zero_left _ _ (by decide), Pi.single_eq_same]
  rw [borderedPfaffian, hl, pfaffianAux_eight_indices, h01, hw 2#3 (by decide) (by decide),
    hw 3#3 (by decide) (by decide), hw 4#3 (by decide) (by decide), hw 5#3 (by decide) (by decide),
    hw 6#3 (by decide) (by decide), hw 7#3 (by decide) (by decide), pfaffianAux_six_indices, hn]
  rw [hb 2#3 3#3 (by decide) (by decide) (by decide),
    hb 2#3 4#3 (by decide) (by decide) (by decide),
    hb 2#3 5#3 (by decide) (by decide) (by decide), hb 2#3 6#3 (by decide) (by decide) (by decide),
    hb 2#3 7#3 (by decide) (by decide) (by decide), hb 3#3 4#3 (by decide) (by decide) (by decide),
    hb 3#3 5#3 (by decide) (by decide) (by decide), hb 3#3 6#3 (by decide) (by decide) (by decide),
    hb 3#3 7#3 (by decide) (by decide) (by decide), hb 4#3 5#3 (by decide) (by decide) (by decide),
    hb 4#3 6#3 (by decide) (by decide) (by decide), hb 4#3 7#3 (by decide) (by decide) (by decide),
    hb 5#3 6#3 (by decide) (by decide) (by decide), hb 5#3 7#3 (by decide) (by decide) (by decide),
    hb 6#3 7#3 (by decide) (by decide) (by decide)]
  simp only [show 2#3 ^^^ 3#3 = 1#3 by decide, show 2#3 ^^^ 4#3 = 6#3 by decide,
    show 2#3 ^^^ 5#3 = 7#3 by decide, show 2#3 ^^^ 6#3 = 4#3 by decide,
    show 2#3 ^^^ 7#3 = 5#3 by decide, show 3#3 ^^^ 4#3 = 7#3 by decide,
    show 3#3 ^^^ 5#3 = 6#3 by decide, show 3#3 ^^^ 6#3 = 5#3 by decide,
    show 3#3 ^^^ 7#3 = 4#3 by decide, show 4#3 ^^^ 5#3 = 1#3 by decide,
    show 4#3 ^^^ 6#3 = 2#3 by decide, show 4#3 ^^^ 7#3 = 3#3 by decide,
    show 5#3 ^^^ 6#3 = 3#3 by decide, show 5#3 ^^^ 7#3 = 2#3 by decide,
    show 6#3 ^^^ 7#3 = 1#3 by decide]
  simp only [show sign 3 1#3 3#3 = -1 by decide,
    show sign 3 6#3 4#3 = -1 by decide,
    show sign 3 7#3 5#3 = -1 by decide,
    show sign 3 4#3 6#3 = 1 by decide,
    show sign 3 5#3 7#3 = 1 by decide,
    show sign 3 7#3 4#3 = -1 by decide,
    show sign 3 6#3 5#3 = 1 by decide,
    show sign 3 5#3 6#3 = -1 by decide,
    show sign 3 4#3 7#3 = 1 by decide,
    show sign 3 1#3 5#3 = -1 by decide,
    show sign 3 2#3 6#3 = -1 by decide,
    show sign 3 3#3 7#3 = -1 by decide,
    show sign 3 3#3 6#3 = 1 by decide,
    show sign 3 2#3 7#3 = -1 by decide,
    show sign 3 1#3 7#3 = 1 by decide]
  push_cast
  ring

theorem map_gv {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (z : ℕ → R) :
    φ (gv z) = gv fun n => φ (z n) := by
  simp only [gv, qv, uv, vv, wv, _root_.map_sub, _root_.map_mul, _root_.map_pow, _root_.map_sum,
    map_ofNat]

theorem map_qv {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (z : ℕ → R) :
    φ (qv z) = qv fun n => φ (z n) := by
  simp only [qv, _root_.map_mul, _root_.map_sum]

/-- The complex coordinates of `mk p q` at level 5, indexed by `0, ..., 15`. -/
noncomputable def coordinateFive (p q : Tower ℝ 4) (n : ℕ) : ℂ :=
  ((basis ℝ 4).repr p (BitVec.ofNat 4 n) : ℂ) +
    Complex.I * ((basis ℝ 4).repr q (BitVec.ofNat 4 n) : ℂ)

theorem cofactorValue_four {p q : Tower ℝ 4} (hp : re 4 p = 0) (hq : re 4 q = 0) :
    cofactorValue (by norm_num) p q = qv (coordinateFive p q) * gv (coordinateFive p q) := by
  let φ : MvPolynomial (NonzeroIndex 4) ℤ →+* ℂ :=
    (aeval (complexCoordinate p q) : MvPolynomial (NonzeroIndex 4) ℤ →ₐ[ℤ] ℂ)
  have h : (fun n => φ (genericVector 4 (BitVec.ofNat 4 n))) = coordinateFive p q := by
    ext n
    by_cases hn : BitVec.ofNat 4 n = 0#4
    · rw [hn, genericVector_zero, _root_.map_zero, coordinateFive, hn, ← re_eq_repr_zero,
        ← re_eq_repr_zero, hp, hq]
      simp
    · rw [genericVector_of_ne hn]
      exact aeval_X _ _
  change φ (cofactorPolynomial 4 _) = _
  rw [cofactorPolynomial_four, _root_.map_mul, map_qv, map_gv, h]

/-- The determinant at level 5: `det L_y = N⁴ |Q(z) G(z)|⁴` for every doubly pure `y = mk p q`. -/
theorem det_mulLeft_level_five {p q : Tower ℝ 4} (hp : re 4 p = 0) (hq : re 4 q = 0) :
    LinearMap.det (mulLeft ℝ 5 (mk p q)) = (dot 4 p p + dot 4 q q) ^ 4 *
      ‖qv (coordinateFive p q) * gv (coordinateFive p q)‖ ^ 4 := by
  rw [← cofactorValue_four hp hq]
  exact det_mulLeft_real _ hp hq

/-- A nonzero doubly pure element of level 5 is a zero divisor exactly when `Q(z) G(z) = 0`. -/
theorem exists_mul_eq_zero_iff_level_five {p q : Tower ℝ 4} (hp : re 4 p = 0) (hq : re 4 q = 0)
    (hy : mk p q ≠ 0) : (∃ x : Tower ℝ 5, x ≠ 0 ∧ mk p q * x = 0) ↔
      qv (coordinateFive p q) * gv (coordinateFive p q) = 0 := by
  rw [← cofactorValue_four hp hq]
  exact exists_mul_eq_zero_iff_cofactorValue _ hp hq hy

end LowLevels

end Tower

end CayleyDickson
