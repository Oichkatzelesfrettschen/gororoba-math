/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.LinearAlgebra.PfaffianSchurReduction
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# The determinant of an alternating matrix is the square of its Pfaffian

`Matrix.det_eq_pfaffian_sq` states `A.det = pfaffian A ^ 2` for a skew matrix `A` with zero diagonal
of any size over any commutative ring, for the Pfaffian of `GororobaMath.LinearAlgebra.Pfaffian`.
Over a field in which `2 ≠ 0` the proof is an induction by two on the size: a nonzero entry in the
first row moves to the second place, the Pfaffian factors through `decouple`, and the determinant
factors through the Schur complement of the leading block of order two. The generic alternating
matrix over the integers lies in a field of characteristic zero and specializes to every other one.
-/

@[expose] public section

namespace Matrix

section Field

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem det_gram_eq_pfaffianAux_sq (ω : V → V → K)
    (hadd : ∀ x y z, ω (x + y) z = ω x z + ω y z) (hsmul : ∀ (c : K) x z, ω (c • x) z = c * ω x z)
    (hskew : ∀ x y, ω x y = -ω y x) (h2 : (2 : K) ≠ 0) :
    ∀ (n : ℕ) (v : Fin n → V),
      (Matrix.of fun i j => ω (v i) (v j)).det = pfaffianAux ω (List.ofFn v) ^ 2
  | 0, v => by simp [pfaffianAux_nil]
  | 1, v => by
    have h : ω (v 0) (v 0) = 0 := by
      have := hskew (v 0) (v 0)
      have h3 : 2 * ω (v 0) (v 0) = 0 := by linear_combination this
      exact (mul_eq_zero.1 h3).resolve_left h2
    simp [pfaffianAux_singleton, h]
  | n + 2, v => by
    have hself : ∀ x, ω x x = 0 := fun x => by
      have h3 : 2 * ω x x = 0 := by linear_combination hskew x x
      exact (mul_eq_zero.1 h3).resolve_left h2
    have hadd' : ∀ x y z, ω x (y + z) = ω x y + ω x z := fun x y z => by
      rw [hskew, hadd, hskew y x, hskew z x]
      ring
    have hsmul' : ∀ (c : K) x z, ω x (c • z) = c * ω x z := fun c x z => by
      rw [hskew, hsmul, hskew z x]
      ring
    have pivot : ∀ w : Fin (n + 2) → V, ω (w 0) (w 1) ≠ 0 →
        (Matrix.of fun i j => ω (w i) (w j)).det = pfaffianAux ω (List.ofFn w) ^ 2 := by
      intro w ha
      set a := ω (w 0) (w 1) with haa
      have ih := det_gram_eq_pfaffianAux_sq ω hadd hsmul hskew h2 n
        fun i => decouple ω (w 0) (w 1) (w i.succ.succ)
      have hl : List.ofFn w = w 0 :: w 1 :: List.ofFn fun i : Fin n => w i.succ.succ := by
        rw [List.ofFn_succ, List.ofFn_succ]
        rfl
      have hm : (List.ofFn fun i : Fin n => w i.succ.succ).map (decouple ω (w 0) (w 1)) =
          List.ofFn fun i => decouple ω (w 0) (w 1) (w i.succ.succ) := by
        rw [List.map_ofFn]
        rfl
      rw [hl, pfaffianAux_cons_cons_eq_mul_map_decouple ω hadd hsmul hskew h2 _ _ _ ha, hm,
        mul_pow, ← ih]
      let A : Matrix (Fin 2) (Fin 2) K := !![0, a; -a, 0]
      let A' : Matrix (Fin 2) (Fin 2) K := !![0, -a⁻¹; a⁻¹, 0]
      let B : Matrix (Fin 2) (Fin n) K := Matrix.of fun i j => ω (![w 0, w 1] i) (w j.succ.succ)
      let C : Matrix (Fin n) (Fin 2) K := Matrix.of fun i j => ω (w i.succ.succ) (![w 0, w 1] j)
      let D : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => ω (w i.succ.succ) (w j.succ.succ)
      let σ : Fin 2 ⊕ Fin n ≃ Fin (n + 2) := finSumFinEquiv.trans (finCongr (Nat.add_comm 2 n))
      have s0 : σ (Sum.inl 0) = 0 := rfl
      have s1 : σ (Sum.inl 1) = 1 := by
        ext
        simp [σ]
      have s2 : ∀ i : Fin n, σ (Sum.inr i) = i.succ.succ := fun i => by
        ext
        simp [σ]
      have hblock : (Matrix.of fun i j => ω (w i) (w j)).submatrix σ σ = fromBlocks A B C D := by
        ext i j
        rcases i with i | i <;> rcases j with j | j
        · fin_cases i <;> fin_cases j <;>
            simp [A, s0, s1, hself, haa, hskew (w 1) (w 0)]
        · fin_cases i <;> simp [B, s0, s1, s2]
        · fin_cases j <;> simp [C, s0, s1, s2]
        · simp [D, s2]
      have hAA' : A * A' = 1 := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [A, A', Matrix.mul_apply, Fin.sum_univ_two, ha]
      have hA'A : A' * A = 1 := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [A, A', Matrix.mul_apply, Fin.sum_univ_two, ha]
      let _ : Invertible A := ⟨A', hA'A, hAA'⟩
      have hinv : ⅟A = A' := rfl
      rw [← det_submatrix_equiv_self σ, hblock, det_fromBlocks₁₁, hinv]
      have hdet : A.det = a ^ 2 := by
        rw [det_fin_two]
        simp only [Fin.isValue, of_apply, cons_val', cons_val_zero, cons_val_fin_one, cons_val_one,
          mul_zero, mul_neg, sub_neg_eq_add, zero_add, A]
        ring
      have hS : D - C * A' * B = Matrix.of fun i j =>
          ω (decouple ω (w 0) (w 1) (w i.succ.succ)) (decouple ω (w 0) (w 1) (w j.succ.succ)) := by
        ext i j
        have e : (D - C * A' * B) i j = ω (w i.succ.succ) (w j.succ.succ) -
            (ω (w i.succ.succ) (w 1) * a⁻¹ * ω (w 0) (w j.succ.succ) -
              ω (w i.succ.succ) (w 0) * a⁻¹ * ω (w 1) (w j.succ.succ)) := by
          rw [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply,
            Matrix.mul_apply, Fin.sum_univ_two,
            Fin.sum_univ_two]
          change ω _ _ - ((ω _ (w 0) * 0 + ω _ (w 1) * a⁻¹) * ω (w 0) _ +
            (ω _ (w 0) * -a⁻¹ + ω _ (w 1) * 0) * ω (w 1) _) = _
          ring
        rw [e, of_apply]
        simp only [decouple, hadd, hadd', hsmul, hsmul']
        rw [hself, hself, hskew (w 1) (w 0), ← haa, hskew (w i.succ.succ) (w 0),
          hskew (w i.succ.succ) (w 1)]
        field_simp
        ring
      rw [hdet, hS]
    by_cases h0 : ∀ j : Fin (n + 2), ω (v 0) (v j) = 0
    · have hdet : (Matrix.of fun i j => ω (v i) (v j)).det = 0 :=
        det_eq_zero_of_row_eq_zero 0 h0
      have hpf : pfaffianAux ω (List.ofFn v) = 0 := by
        rw [List.ofFn_succ, pfaffianAux_cons]
        refine Finset.sum_eq_zero fun k _ => ?_
        have hk : (List.ofFn fun i : Fin (n + 1) => v i.succ)[k] =
            v (Fin.cast (by simp) k).succ := by
          simp only [Fin.getElem_fin, List.getElem_ofFn]
          rfl
        rw [hk, h0, mul_zero, zero_mul]
      rw [hdet, hpf]
      ring
    · push Not at h0
      obtain ⟨j, hj⟩ := h0
      have hj0 : j ≠ 0 := fun h => hj (by rw [h, hself])
      let τ : Equiv.Perm (Fin (n + 2)) := Equiv.swap 1 j
      have t0 : τ 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by simp) hj0.symm
      have t1 : τ 1 = j := Equiv.swap_apply_left _ _
      have h := pivot (v ∘ τ) (by simpa [t0, t1] using hj)
      have hd : (Matrix.of fun i j => ω ((v ∘ τ) i) ((v ∘ τ) j)).det =
          (Matrix.of fun i j => ω (v i) (v j)).det :=
        det_submatrix_equiv_self τ (Matrix.of fun i j => ω (v i) (v j))
      rw [hd] at h
      rw [h]
      have hperm := Equiv.Perm.ofFn_comp_perm τ v
      have hp := pfaffianAux_append_eq_or_eq_neg_of_perm ω hskew hperm []
      simp only [List.nil_append] at hp
      rcases hp with hp | hp <;> rw [hp]
      ring

end Field

/-- The determinant of a skew matrix with zero diagonal is the square of its Pfaffian, over every
commutative ring. -/
theorem det_eq_pfaffian_sq {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (hA : ∀ i j, A i j = -A j i) (hd : ∀ i, A i i = 0) : A.det = pfaffian A ^ 2 := by
  let P := MvPolynomial (Fin n × Fin n) ℤ
  let G : Matrix (Fin n) (Fin n) P := Matrix.of fun i j =>
    if i < j then MvPolynomial.X (i, j) else if j < i then -MvPolynomial.X (j, i) else 0
  have hG : ∀ i j, G i j = -G j i := fun i j => by
    simp only [G, of_apply]
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.asymm]
    · simp [h]
    · simp [h, h.asymm]
  have key : G.det = pfaffian G ^ 2 := by
    let F := FractionRing P
    let φ : P →+* F := algebraMap P F
    have hφ : Function.Injective φ := IsFractionRing.injective P F
    apply hφ
    rw [RingHom.map_det, map_pow]
    have : CharZero F := (RingHom.charZero_iff hφ).1 inferInstance
    let ω : (Fin n → F) → (Fin n → F) → F := fun x y => x ⬝ᵥ (φ.mapMatrix G) *ᵥ y
    have hGt : (φ.mapMatrix G)ᵀ = -φ.mapMatrix G := by
      ext i j
      simp only [transpose_apply, RingHom.mapMatrix_apply, map_apply]
      rw [hG j i, map_neg]
      rfl
    have h := det_gram_eq_pfaffianAux_sq ω (fun x y z => by simp [ω, add_dotProduct])
      (fun c x z => by simp [ω])
      (fun x y => by
        simp only [ω]
        rw [dotProduct_mulVec, ← mulVec_transpose, hGt, neg_mulVec, neg_dotProduct,
          dotProduct_comm]) two_ne_zero n
      fun i => Pi.single i 1
    have he : ∀ i j, ω (Pi.single i 1) (Pi.single j 1) = φ (G i j) := fun i j => by
      simp [ω, RingHom.mapMatrix_apply]
    have hm : (Matrix.of fun i j => ω (Pi.single i 1) (Pi.single j 1)) = φ.mapMatrix G := by
      ext i j
      rw [of_apply, he, RingHom.mapMatrix_apply, map_apply]
    rw [hm] at h
    have e : φ (pfaffian G) = pfaffianAux (fun a b => φ (G a b)) (List.finRange n) :=
      map_pfaffianAux φ _ _
    rw [h, e]
    congr 1
    rw [List.ofFn_eq_map, ← pfaffianAux_reindex ω (fun i : Fin n => Pi.single i (1 : F)) _ _ rfl]
    refine pfaffianAux_congr _ _ _ _ rfl fun a _ b _ => he a b
  let ev : P →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) fun p => A p.1 p.2
  have hev : ev.mapMatrix G = A := by
    ext i j
    simp only [RingHom.mapMatrix_apply, map_apply, G, of_apply]
    rcases lt_trichotomy i j with h | h | h
    · simp only [h, ↓reduceIte]
      exact MvPolynomial.eval₂_X _ _ _
    · subst h
      simp [hd]
    · simp only [h, h.asymm, ↓reduceIte, map_neg]
      rw [hA i j]
      exact congrArg _ (MvPolynomial.eval₂_X _ _ _)
  have h := congrArg ev key
  have e : ev (pfaffian G) = pfaffianAux (fun a b => ev (G a b)) (List.finRange n) :=
    map_pfaffianAux ev _ _
  rw [RingHom.map_det, map_pow, hev, e] at h
  rw [h, pfaffian]
  congr 1
  refine pfaffianAux_congr _ _ _ _ rfl fun a _ b _ => ?_
  exact congrFun (congrFun hev a) b

end Matrix
