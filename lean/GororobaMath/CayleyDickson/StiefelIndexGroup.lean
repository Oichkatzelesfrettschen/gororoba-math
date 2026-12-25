/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.CzMatrix
public import GororobaMath.CayleyDickson.SignPattern
public import GororobaMath.CayleyDickson.StiefelSupport
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Stiefel elements on one index group of order 16

A set of indices closed under exclusive or is an index group. A real Stiefel element `mk p q` is a
zero divisor, at every level from 5 on, when the nonzero coordinates of both halves and the newest
index of the level of the halves lie in one index group of order 16.

For `α = (a - ι b) / 2` and `β = (a + ι b) / 2` the kernel equation `u (u x) = ζ² x` of
`Tower.exists_annihilator_of_square` has the solution `x = (c, ι c)` for every `c` with
`β × (α × c) = -(α · β) c`. A twisted product of `α` and `β` solves that equation over the
polynomial ring, by the coefficient identity of `GororobaMath.CayleyDickson.SignPattern`, so its
determinant vanishes over every field.

## Main results

* `SignPattern.det_crossMatrix`: the determinant vanishes over every commutative ring.
* `Tower.exists_annihilator_of_index_group`: the annihilator over a field with a root of `-1`.
* `Tower.stiefel_zero_divisor_of_index_group`: the theorem over the real numbers.
-/

@[expose] public section

open Matrix Finsupp

universe u

namespace CayleyDickson

namespace SignPattern

section Kernel

open MvPolynomial

variable {R : Type u} [CommRing R]

/-- The matrix of `c ↦ (a c - c a) / 2` on the eight units, for `a` with coordinates `A`. -/
def crossMatrix (y : ℕ) (A : BitVec 3 → R) : Matrix (BitVec 3) (BitVec 3) R :=
  Matrix.of fun r e => (sg y (r ^^^ e).toNat e.toNat : R) * A (r ^^^ e)

/-- The inner product of the coordinates away from the index `0`. -/
def pureInner (A B : BitVec 3 → R) : R := ∑ i, if i ≠ 0#3 then A i * B i else 0

/-- The twisted product of two coordinate vectors. -/
def twistedProduct (y : ℕ) (A B : BitVec 3 → R) (f : BitVec 3) : R :=
  ∑ j, (tw y j.toNat (j ^^^ f).toNat : R) * (A j * B (j ^^^ f))

theorem sum_xor (a : BitVec 3) (g : BitVec 3 → R) : ∑ x, g (a ^^^ x) = ∑ x, g x := by
  have h : Function.Involutive fun x : BitVec 3 => a ^^^ x := fun x => by
    change a ^^^ (a ^^^ x) = x
    rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
  exact Equiv.sum_comp h.toPerm g

/-- The twisted product solves `b × (a × c) + (a · b) c = 0`: the identity of polynomials that the
coefficients `symCoef` express, over a domain where `4 ≠ 0`. -/
theorem crossMatrix_mulVec_twistedProduct [IsDomain R] (h4 : (4 : R) ≠ 0) {y : ℕ}
    (hy : y ∈ representatives) (A B : BitVec 3 → R) :
    (crossMatrix y B * crossMatrix y A + pureInner A B • (1 : Matrix (BitVec 3) (BitVec 3) R)) *ᵥ
      twistedProduct y A B = 0 := by
  ext r
  let L : BitVec 3 → BitVec 3 → BitVec 3 → BitVec 3 := fun i j m => r ^^^ (i ^^^ (j ^^^ m))
  let K : BitVec 3 → BitVec 3 → BitVec 3 → ℤ := fun i j m =>
    coef y r.toNat i.toNat j.toNat m.toNat
  let T : R := ∑ i, ∑ j, ∑ m, (K i j m : R) * (A i * A j * (B m * B (L i j m)))
  have hL : ∀ i j m, L i j (L i j m) = m := fun i j m => by
    have h : r ^^^ (i ^^^ (j ^^^ (r ^^^ (i ^^^ (j ^^^ m))))) =
        (r ^^^ r) ^^^ (i ^^^ i) ^^^ (j ^^^ j) ^^^ m := by ac_rfl
    change r ^^^ (i ^^^ (j ^^^ (r ^^^ (i ^^^ (j ^^^ m))))) = m
    rw [h]
    simp only [BitVec.xor_self, BitVec.zero_xor]
  have hLs : ∀ i j m, L j i m = L i j m := fun i j m => by
    change r ^^^ (j ^^^ (i ^^^ m)) = r ^^^ (i ^^^ (j ^^^ m))
    ac_rfl
  have hsub : ∀ (i j) (g : BitVec 3 → R), ∑ m, g (L i j m) = ∑ m, g m := fun i j g => by
    have h : ∀ m, L i j m = (r ^^^ i ^^^ j) ^^^ m := fun m => by
      change r ^^^ (i ^^^ (j ^^^ m)) = _
      ac_rfl
    simp only [h]
    exact sum_xor _ g
  have hT : T = ((crossMatrix y B * crossMatrix y A +
      pureInner A B • (1 : Matrix (BitVec 3) (BitVec 3) R)) *ᵥ twistedProduct y A B) r := by
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, ← Matrix.mulVec_mulVec]
    have e1 : (crossMatrix y B *ᵥ (crossMatrix y A *ᵥ twistedProduct y A B)) r =
        ∑ i, ∑ j, ∑ m, ((sg y (L i j m).toNat (i ^^^ (j ^^^ m)).toNat *
          sg y i.toNat (j ^^^ m).toNat * tw y j.toNat m.toNat : ℤ) : R) *
            (A i * A j * (B m * B (L i j m))) := by
      calc (crossMatrix y B *ᵥ (crossMatrix y A *ᵥ twistedProduct y A B)) r
          = ∑ e, ∑ f, ∑ j, ((sg y (r ^^^ e).toNat e.toNat : R) * B (r ^^^ e)) *
              (((sg y (e ^^^ f).toNat f.toNat : R) * A (e ^^^ f)) *
                ((tw y j.toNat (j ^^^ f).toNat : R) * (A j * B (j ^^^ f)))) := by
            simp only [Matrix.mulVec, dotProduct, crossMatrix, Matrix.of_apply, twistedProduct,
              Finset.mul_sum]
        _ = ∑ f, ∑ i, ∑ j, ((sg y (r ^^^ (f ^^^ i)).toNat (f ^^^ i).toNat : R) *
              B (r ^^^ (f ^^^ i))) * (((sg y ((f ^^^ i) ^^^ f).toNat f.toNat : R) *
                A ((f ^^^ i) ^^^ f)) *
                ((tw y j.toNat (j ^^^ f).toNat : R) * (A j * B (j ^^^ f)))) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun f _ => (sum_xor f _).symm
        _ = ∑ i, ∑ j, ∑ f, ((sg y (r ^^^ (f ^^^ i)).toNat (f ^^^ i).toNat : R) *
              B (r ^^^ (f ^^^ i))) * (((sg y ((f ^^^ i) ^^^ f).toNat f.toNat : R) *
                A ((f ^^^ i) ^^^ f)) *
                ((tw y j.toNat (j ^^^ f).toNat : R) * (A j * B (j ^^^ f)))) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [← sum_xor j]
            refine Finset.sum_congr rfl fun m _ => ?_
            have x1 : (j ^^^ m) ^^^ i = i ^^^ (j ^^^ m) := BitVec.xor_comm _ _
            have x2 : (i ^^^ (j ^^^ m)) ^^^ (j ^^^ m) = i := by
              rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
            have x3 : j ^^^ (j ^^^ m) = m := by
              rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
            rw [x1, x2, x3]
            push_cast
            ring
    have e2 : pureInner A B * twistedProduct y A B r = ∑ i, ∑ j, ∑ m,
        ((if i ≠ 0#3 ∧ j ^^^ m = r then tw y j.toNat m.toNat else 0 : ℤ) : R) *
          (A i * A j * (B m * B (L i j m))) := by
      rw [pureInner, twistedProduct, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single (j ^^^ r)]
      · have x1 : j ^^^ (j ^^^ r) = r := by
          rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
        have x2 : L i j (j ^^^ r) = i := by
          change r ^^^ (i ^^^ (j ^^^ (j ^^^ r))) = i
          rw [x1, BitVec.xor_comm i r, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
        rw [x2, x1]
        by_cases hi : i = 0#3
        · simp [hi]
        · simp only [ne_eq, hi, not_false_eq_true, and_self, ↓reduceIte]
          ring
      · intro m _ hm
        have hm' : j ^^^ m ≠ r := fun h => hm (by
          rw [← h, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor])
        simp [hm']
      · exact fun h => absurd (Finset.mem_univ _) h
    rw [e1, e2]
    simp only [← Finset.sum_add_distrib, ← add_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun m _ => ?_
    congr 1
    rw [← Int.cast_add]
    congr 1
    change coef y r.toNat i.toNat j.toNat m.toNat = _
    have hi : (i.toNat ≠ 0) = (i ≠ 0#3) := by
      rw [ne_eq, ne_eq, ← BitVec.toNat_inj]
      rfl
    have hf : (j.toNat ^^^ m.toNat = r.toNat) = (j ^^^ m = r) := by
      rw [← BitVec.toNat_xor, BitVec.toNat_inj]
    simp only [coef, hi, hf, L, BitVec.toNat_xor]
  have hsym : ∀ i j m, K i j m + K j i m + (K i j (L i j m) + K j i (L i j m)) = 0 :=
    fun i j m => by
      have h := symCoef_eq_zero y hy _ r.isLt _ i.isLt _ j.isLt _ m.isLt
      have h1 : (L i j m).toNat = r.toNat ^^^ i.toNat ^^^ j.toNat ^^^ m.toNat := by
        simp only [L, BitVec.toNat_xor, Nat.xor_assoc]
      simp only [K, h1]
      exact h
  have t2 : T = ∑ i, ∑ j, ∑ m, (K j i m : R) * (A i * A j * (B m * B (L i j m))) := by
    change ∑ i, ∑ j, ∑ m, (K i j m : R) * (A i * A j * (B m * B (L i j m))) = _
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun m _ => ?_
    rw [hLs i j m, mul_comm (A j)]
  have t3 : T = ∑ i, ∑ j, ∑ m, (K i j (L i j m) : R) * (A i * A j * (B m * B (L i j m))) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← hsub i j]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hL, mul_comm (B (L i j m))]
  have t4 : T = ∑ i, ∑ j, ∑ m, (K j i (L i j m) : R) * (A i * A j * (B m * B (L i j m))) := by
    rw [t2]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← hsub i j]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hL, mul_comm (B (L i j m))]
  have h0 : 4 * T = 0 := by
    have h : 4 * T = (∑ i, ∑ j, ∑ m, (K i j m : R) * (A i * A j * (B m * B (L i j m)))) +
        (∑ i, ∑ j, ∑ m, (K j i m : R) * (A i * A j * (B m * B (L i j m)))) +
        ((∑ i, ∑ j, ∑ m, (K i j (L i j m) : R) * (A i * A j * (B m * B (L i j m)))) +
          ∑ i, ∑ j, ∑ m, (K j i (L i j m) : R) * (A i * A j * (B m * B (L i j m)))) := by
      rw [← t2, ← t3, ← t4]
      change 4 * T = T + T + (T + T)
      ring
    rw [h]
    simp only [← Finset.sum_add_distrib, ← add_mul]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
      Finset.sum_eq_zero fun m _ => ?_
    have h1 := hsym i j m
    have h2 : (K i j m : R) + (K j i m : R) +
        ((K i j (L i j m) : R) + (K j i (L i j m) : R)) = 0 := by
      exact_mod_cast congrArg (Int.cast : ℤ → R) h1
    rw [h2, zero_mul]
  rw [← hT, Pi.zero_apply]
  exact (mul_eq_zero.1 h0).resolve_left h4

theorem map_crossMatrix {S : Type*} [CommRing S] (φ : R →+* S) (y : ℕ) (A : BitVec 3 → R) :
    φ.mapMatrix (crossMatrix y A) = crossMatrix y (φ ∘ A) := by
  ext i j
  simp [crossMatrix]

theorem map_pureInner {S : Type*} [CommRing S] (φ : R →+* S) (A B : BitVec 3 → R) :
    φ (pureInner A B) = pureInner (φ ∘ A) (φ ∘ B) := by
  rw [pureInner, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

/-- The determinant of `c ↦ b × (a × c) + (a · b) c` vanishes over every commutative ring: the
twisted product is a nonzero kernel vector over the polynomial ring. -/
theorem det_crossMatrix {y : ℕ} (hy : y ∈ representatives) (A B : BitVec 3 → R) :
    (crossMatrix y B * crossMatrix y A +
      pureInner A B • (1 : Matrix (BitVec 3) (BitVec 3) R)).det = 0 := by
  let P := MvPolynomial (Bool × BitVec 3) ℤ
  let XA : BitVec 3 → P := fun i => X (false, i)
  let XB : BitVec 3 → P := fun i => X (true, i)
  have generic : (crossMatrix y XB * crossMatrix y XA +
      pureInner XA XB • (1 : Matrix (BitVec 3) (BitVec 3) P)).det = 0 := by
    refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨twistedProduct y XA XB, fun h => ?_,
      crossMatrix_mulVec_twistedProduct (by
        have h := (C_injective (Bool × BitVec 3) ℤ).ne (by norm_num : (4 : ℤ) ≠ 0)
        rwa [C_0, show (C (4 : ℤ) : P) = 4 from rfl] at h) hy XA XB⟩
    have h1 := congrArg (eval₂Hom (RingHom.id ℤ) fun v : Bool × BitVec 3 =>
      if v = (false, 1#3) ∨ v = (true, 2#3) then (1 : ℤ) else 0) (congrFun h 3#3)
    rw [Pi.zero_apply, map_zero, twistedProduct, map_sum, Finset.sum_eq_single 1#3] at h1
    · exact tw_one_two y hy (by simpa [XA, XB] using h1)
    · intro j _ hj
      simp [XA, hj]
    · exact fun h => absurd (Finset.mem_univ _) h
  let φ : P →+* R := eval₂Hom (Int.castRingHom R) fun v => if v.1 then B v.2 else A v.2
  have hA : φ ∘ XA = A := by
    ext i
    exact eval₂_X _ _ _
  have hB : φ ∘ XB = B := by
    ext i
    exact eval₂_X _ _ _
  have h := congrArg φ generic
  rw [map_zero, RingHom.map_det, map_add, map_mul, map_crossMatrix, map_crossMatrix, hA, hB] at h
  rw [← h]
  congr 2
  ext i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul,
    smul_eq_mul, map_mul, map_pureInner, hA, hB, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

/-- For `a · b ≠ 0` over a field, `b × (a × c) = -(a · b) c` has a solution `c ≠ 0` without a
coordinate at `0`. -/
theorem exists_crossMatrix_kernel {K : Type u} [Field K] {y : ℕ} (hy : y ∈ representatives)
    {A B : BitVec 3 → K} (h0 : pureInner A B ≠ 0) : ∃ c : BitVec 3 → K, c ≠ 0 ∧ c 0#3 = 0 ∧
      crossMatrix y B *ᵥ (crossMatrix y A *ᵥ c) = -pureInner A B • c := by
  obtain ⟨c, hc0, hc⟩ := Matrix.exists_mulVec_eq_zero_iff.2 (det_crossMatrix hy A B)
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec] at hc
  have hc' : crossMatrix y B *ᵥ (crossMatrix y A *ᵥ c) = -pureInner A B • c := by
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left hc
  refine ⟨c, hc0, ?_, hc'⟩
  have h1 := congrFun hc' 0#3
  have h2 : (crossMatrix y B *ᵥ (crossMatrix y A *ᵥ c)) 0#3 = 0 := by
    change ∑ e, crossMatrix y B 0#3 e * (crossMatrix y A *ᵥ c) e = 0
    refine Finset.sum_eq_zero fun e _ => ?_
    have h3 : sg y (0#3 ^^^ e).toNat e.toNat = 0 := by
      revert e
      simp only [representatives, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [crossMatrix, Matrix.of_apply, h3, Int.cast_zero, zero_mul, zero_mul]
  rw [h2, Pi.smul_apply, smul_eq_mul] at h1
  exact (mul_eq_zero.1 h1.symm).resolve_left (neg_ne_zero.2 h0)

end Kernel

end SignPattern

namespace Tower

open SignPattern

section Units

variable {K : Type u} [Field K] [StarRing K] [TrivialStar K] {k : ℕ}

/-- The combination of the eight units `σ i e (φ i)` with the coordinates `c`. -/
def unitSum (φ : BitVec 3 → BitVec k) (σ : BitVec 3 → ℤ) (c : BitVec 3 → K) : Tower K k :=
  ∑ i, (c i * (σ i : K)) • e K k (φ i)

variable {φ : BitVec 3 → BitVec k} {σ : BitVec 3 → ℤ}

theorem sign_eq_one_or (p q : BitVec k) : sign k p q = 1 ∨ sign k p q = -1 := by
  unfold sign
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

omit [TrivialStar K] in
theorem e_mul_e_smul (p q : BitVec k) :
    e K k p * e K k q = (sign k p q : K) • e K k (p ^^^ q) := by
  rw [e_mul_e]
  unfold sign
  split_ifs <;> simp

/-- The signs of the eight units of an index group of order 8 are those of a representative. -/
theorem exists_unit_signs (hφ : Function.Injective φ) (hx : ∀ i j, φ (i ^^^ j) = φ i ^^^ φ j) :
    ∃ y ∈ representatives, ∃ σ : BitVec 3 → ℤ, σ 0#3 = 1 ∧ (∀ i, σ i = 1 ∨ σ i = -1) ∧
      ∀ i j, i ≠ 0#3 → j ≠ 0#3 → i ≠ j →
        sign k (φ i) (φ j) = σ i * σ j * σ (i ^^^ j) * sg y i.toNat j.toNat := by
  have h0 : φ 0#3 = 0#k := by
    have h := hx 0#3 0#3
    rwa [BitVec.xor_self, BitVec.xor_self] at h
  have hne : ∀ i, i ≠ 0#3 → φ i ≠ 0#k := fun i hi h => hi (hφ (h.trans h0.symm))
  refine exists_representative (s := fun i j => sign k (φ i) (φ j)) (fun i j => sign_eq_one_or _ _)
    (fun i j hi hj hij => sign_swap (hne i hi) (hne j hj) (hφ.ne hij)) fun i j hi hj hij => ?_
  rw [hx, BitVec.xor_comm (φ i), sign_xor_right (hne j hj),
    sign_swap (hne i hi) (hne j hj) (hφ.ne hij), neg_neg]

omit [TrivialStar K] in
theorem unitSum_add (c d : BitVec 3 → K) :
    unitSum φ σ (c + d) = unitSum φ σ c + unitSum φ σ d := by
  simp only [unitSum, Pi.add_apply, add_mul, add_smul, Finset.sum_add_distrib]

omit [TrivialStar K] in
theorem unitSum_smul (t : K) (c : BitVec 3 → K) :
    unitSum φ σ (t • c) = t • unitSum φ σ c := by
  simp only [unitSum, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul, mul_assoc]

omit [TrivialStar K] in
private theorem dot_sum_smul_left (c : BitVec 3 → K) (f : BitVec 3 → Tower K k) (v : Tower K k) :
    dot k (∑ i, c i • f i) v = ∑ i, c i * dot k (f i) v := by
  have h : ∀ s : Finset (BitVec 3),
      dot k (∑ i ∈ s, c i • f i) v = ∑ i ∈ s, c i * dot k (f i) v := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.sum_empty, dot_zero_left]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, dot_add_left, ih,
        dot_smul_left]
  exact h _

omit [TrivialStar K] in
theorem dot_unitSum (hφ : Function.Injective φ) (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    (c d : BitVec 3 → K) : dot k (unitSum φ σ c) (unitSum φ σ d) = ∑ i, c i * d i := by
  have hs : ∀ i, (σ i : K) * σ i = 1 := fun i => by
    rcases hσ i with h | h <;> rw [h] <;> simp
  rw [unitSum, unitSum, dot_sum_smul_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dot_comm, dot_sum_smul_left, Finset.sum_eq_single i]
  · rw [dot_e_e, ite_eq_left rfl]
    linear_combination c i * d i * hs i
  · intro j _ hj
    rw [dot_e_e, ite_eq_right (hφ.ne hj), mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The commutator of two combinations of the eight units is given by `crossMatrix`. -/
theorem unitSum_mul_sub_mul (hφ : Function.Injective φ) (hx : ∀ i j, φ (i ^^^ j) = φ i ^^^ φ j)
    {y : ℕ} (hy : y ∈ representatives) (h1 : σ 0#3 = 1) (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    (hs : ∀ i j, i ≠ 0#3 → j ≠ 0#3 → i ≠ j →
      sign k (φ i) (φ j) = σ i * σ j * σ (i ^^^ j) * sg y i.toNat j.toNat)
    (A c : BitVec 3 → K) : unitSum φ σ A * unitSum φ σ c - unitSum φ σ c * unitSum φ σ A =
      (2 : K) • unitSum φ σ (crossMatrix y A *ᵥ c) := by
  have h0 : φ 0#3 = 0#k := by
    have h := hx 0#3 0#3
    rwa [BitVec.xor_self, BitVec.xor_self] at h
  have hsq : ∀ i, (σ i : K) * σ i = 1 := fun i => by
    rcases hσ i with h | h <;> rw [h] <;> simp
  have sg0 : ∀ i j : BitVec 3, i = 0#3 ∨ j = 0#3 ∨ i = j → sg y i.toNat j.toNat = 0 := by
    simp only [representatives, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have unit : ∀ i j, (σ i : K) • e K k (φ i) * ((σ j : K) • e K k (φ j)) -
      (σ j : K) • e K k (φ j) * ((σ i : K) • e K k (φ i)) =
        (2 * (sg y i.toNat j.toNat : K)) • ((σ (i ^^^ j) : K) • e K k (φ (i ^^^ j))) := by
    intro i j
    by_cases hi : i = 0#3
    · rw [sg0 i j (Or.inl hi), hi, h0, e_zero, h1]
      simp
    by_cases hj : j = 0#3
    · rw [sg0 i j (Or.inr (Or.inl hj)), hj, h0, e_zero, h1]
      simp
    by_cases hij : i = j
    · rw [sg0 i j (Or.inr (Or.inr hij)), hij]
      simp
    have hj' : φ j ≠ 0#k := fun h => hj (hφ (h.trans h0.symm))
    have hi' : φ i ≠ 0#k := fun h => hi (hφ (h.trans h0.symm))
    have h := congrArg (Int.cast : ℤ → K) (hs i j hi hj hij)
    push_cast at h
    rw [smul_mul_assoc', mul_smul_comm', smul_mul_assoc', mul_smul_comm', e_mul_e_smul,
      e_mul_e_smul, sign_swap hi' hj' (hφ.ne hij), BitVec.xor_comm (φ j), ← hx]
    push_cast
    rw [h]
    simp only [smul_smul]
    rw [← sub_smul]
    congr 1
    linear_combination (2 * (sg y i.toNat j.toNat : K) * σ (i ^^^ j)) *
      ((σ j : K) * σ j * hsq i + hsq j)
  have expand : ∀ a b : BitVec 3 → K, unitSum φ σ a * unitSum φ σ b =
      ∑ i, ∑ j, (a i * b j) • ((σ i : K) • e K k (φ i) * ((σ j : K) • e K k (φ j))) := by
    intro a b
    rw [unitSum, unitSum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_smul (a i), mul_smul (b j), smul_mul_assoc', mul_smul_comm', smul_smul]
  rw [expand, expand, Finset.sum_comm (f := fun i j => (c i * A j) • _), ← Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib]
  calc _ = ∑ i, ∑ j, (A i * c j * (2 * (sg y i.toNat j.toNat : K)) * (σ (i ^^^ j) : K)) •
        e K k (φ (i ^^^ j)) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [mul_comm (c j), ← smul_sub, unit, smul_smul, smul_smul]
    _ = ∑ j, ∑ r, (A (j ^^^ r) * c j * (2 * (sg y (j ^^^ r).toNat j.toNat : K)) * (σ r : K)) •
        e K k (φ r) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        have h : Function.Involutive fun x : BitVec 3 => j ^^^ x := fun x => by
          change j ^^^ (j ^^^ x) = x
          rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
        rw [← Equiv.sum_comp h.toPerm]
        refine Finset.sum_congr rfl fun r _ => ?_
        have h3 : j ^^^ r ^^^ j = r := by
          rw [BitVec.xor_comm, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
        change (A (j ^^^ r) * c j * (2 * (sg y (j ^^^ r).toNat j.toNat : K)) *
          (σ (j ^^^ r ^^^ j) : K)) • e K k (φ (j ^^^ r ^^^ j)) = _
        rw [h3]
    _ = _ := by
        rw [Finset.sum_comm, unitSum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [← Finset.sum_smul, smul_smul]
        congr 1
        rw [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [crossMatrix, Matrix.of_apply, BitVec.xor_comm r j]
        ring

end Units

section Solution

variable {K : Type u} [Field K] [StarRing K] [TrivialStar K] {k : ℕ}

/-- For pure `α`, `β` and `c` with `β · c = 0`, the element `u = (α + β, ι (α - β))` acts on
`(c, ι c)` through `c ↦ β × (α × c)` alone. -/
theorem mul_mul_of_cross {ι t : K} (hι : ι * ι = -1) {α β c w : Tower K k} (hα : re k α = 0)
    (hβ : re k β = 0) (hc : re k c = 0) (hw : re k w = 0) (hβc : dot k β c = 0)
    (hαw : dot k α w = 0) (h1 : α * c - c * α = (2 : K) • w)
    (h2 : β * w - w * β = (2 : K) • (t • c)) :
    mk (α + β) (ι • (α - β)) * (mk (α + β) (ι • (α - β)) * mk c (ι • c)) =
      (4 * t) • mk c (ι • c) := by
  have a1 : c * β = -(β * c) := by
    rw [mul_eq_neg_mul_of_pure hc hβ (by rw [dot_comm, hβc])]
  have a2 : w * α = -(α * w) := by
    rw [mul_eq_neg_mul_of_pure hw hα (by rw [dot_comm, hαw])]
  have a3 : c * α = α * c - (2 : K) • w := by rw [← h1]; abel
  have a4 : w * β = β * w - (2 : K) • (t • c) := by rw [← h2]; abel
  have sc := star_eq_neg_of_re_eq_zero hc
  have sw := star_eq_neg_of_re_eq_zero hw
  have hi : ∀ x y : Tower K k, (ι • x) * (ι • y) = -(x * y) := fun x y => by
    rw [smul_mul_assoc', mul_smul_comm', smul_smul, hι, neg_one_smul]
  have s1 : mk (α + β) (ι • (α - β)) * mk c (ι • c) = mk ((2 : K) • w) (ι • (-(2 : K) • w)) := by
    rw [mk_mul_mk, star_smul', sc, hi, smul_mul_assoc', smul_mul_assoc', ← smul_add]
    congr 1
    · simp only [mul_sub, add_mul, neg_mul, a1, a3]
      module
    · congr 1
      simp only [mul_add, mul_neg, sub_mul, a1, a3]
      module
  have s2 : star (ι • (-(2 : K) • w)) = ι • ((2 : K) • w) := by
    rw [star_smul', star_smul', sw]
    module
  have s3 : star ((2 : K) • w) = -(2 : K) • w := by
    rw [star_smul', sw]
    module
  rw [s1, mk_mul_mk, s2, s3, hi, smul_mul_assoc' ι, smul_mul_assoc' ι, ← smul_add, smul_mk]
  congr 1
  · simp only [mul_sub, add_mul, smul_mul_assoc', mul_smul_comm', a2, a4]
    module
  · rw [smul_comm (4 * t) ι]
    congr 1
    simp only [mul_add, sub_mul, smul_mul_assoc', mul_smul_comm', a2, a4]
    module

variable {φ : BitVec 3 → BitVec k}

/-- An isotropic `p + ι q` whose part orthogonal to the newest unit `i` lies on the units of one
index group of order 16 through `i`, with nonzero coordinate `ζ` at `i`, gives a zero divisor. -/
theorem exists_annihilator_of_index_group (h2 : (2 : K) ≠ 0) {ι ζ : K} (hι : ι * ι = -1)
    (hζ : ζ ≠ 0) (hφ : Function.Injective φ) (hx : ∀ i j, φ (i ^^^ j) = φ i ^^^ φ j)
    {p q : Tower K (k + 1)} (hp : re (k + 1) p = 0) (hq : re (k + 1) q = 0) {a b : Tower K k}
    (hz : p + ι • q = ζ • newest K k + mk a b) (ha : re k a = 0) (hb : re k b = 0)
    (haφ : ∀ i ∉ Set.range φ, (basis K k).repr a i = 0)
    (hbφ : ∀ i ∉ Set.range φ, (basis K k).repr b i = 0)
    (hzz : dot (k + 1) (p + ι • q) (p + ι • q) = 0) :
    ∃ x : Tower K (k + 1 + 1), x ≠ 0 ∧ mk p q * x = 0 := by
  obtain ⟨y, hy, σ, h1, hσ, hs⟩ := exists_unit_signs hφ hx
  have h0 : φ 0#3 = 0#k := by
    have h := hx 0#3 0#3
    rwa [BitVec.xor_self, BitVec.xor_self] at h
  have hsq : ∀ i, (σ i : K) * σ i = 1 := fun i => by
    rcases hσ i with h | h <;> rw [h] <;> simp
  have repr_unitSum : ∀ (c : BitVec 3 → K) (b : BitVec k), (basis K k).repr (unitSum φ σ c) b =
      ∑ i, c i * σ i * if φ i = b then 1 else 0 := fun c b => by
    rw [unitSum, _root_.map_sum, sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [_root_.map_smul, smul_apply, repr_e, smul_eq_mul]
  have re_unitSum : ∀ c : BitVec 3 → K, re k (unitSum φ σ c) = c 0#3 := fun c => by
    rw [re_eq_repr_zero, repr_unitSum, Finset.sum_eq_single 0#3]
    · rw [h0, h1]
      simp
    · intro i _ hi
      rw [ite_eq_right fun h => hi (hφ (h.trans h0.symm)), mul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  have span : ∀ v : Tower K k, (∀ i ∉ Set.range φ, (basis K k).repr v i = 0) →
      ∃ c, v = unitSum φ σ c := fun v hv => by
    refine ⟨fun i => (basis K k).repr v (φ i) * σ i, (basis K k).ext_elem fun b => ?_⟩
    rw [repr_unitSum]
    by_cases hb : b ∈ Set.range φ
    · obtain ⟨j, rfl⟩ := hb
      rw [Finset.sum_eq_single j]
      · rw [ite_eq_left rfl]
        linear_combination -(basis K k).repr v (φ j) * hsq j
      · intro i _ hi
        rw [ite_eq_right (hφ.ne hi), mul_zero]
      · exact fun h => absurd (Finset.mem_univ _) h
    · rw [hv b hb]
      exact (Finset.sum_eq_zero fun i _ => by
        rw [ite_eq_right fun h => hb ⟨i, h⟩, mul_zero]).symm
  obtain ⟨a', rfl⟩ := span a haφ
  obtain ⟨b', rfl⟩ := span b hbφ
  rw [re_unitSum] at ha hb
  obtain ⟨A, B, hAB, hAB', hA0, hB0⟩ : ∃ A B : BitVec 3 → K, a' = A + B ∧
      b' = ι • (A + (-1 : K) • B) ∧ A 0#3 = 0 ∧ B 0#3 = 0 := by
    refine ⟨(2 : K)⁻¹ • (a' + (-ι) • b'), (2 : K)⁻¹ • (a' + ι • b'), ?_, ?_, ?_, ?_⟩
    · ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination (-a' i) * inv_mul_cancel₀ h2
    · ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination (-b' i) * inv_mul_cancel₀ h2 + (2 * (2 : K)⁻¹ * b' i) * hι
    · simp [ha, hb]
    · simp [ha, hb]
  have hu : mk (unitSum φ σ a') (unitSum φ σ b') =
      mk (unitSum φ σ A + unitSum φ σ B) (ι • (unitSum φ σ A - unitSum φ σ B)) := by
    rw [hAB', unitSum_smul, unitSum_add, unitSum_smul, neg_one_smul, ← sub_eq_add_neg]
    congr 1
    rw [← unitSum_add, ← hAB]
  have hin : pureInner A B = ∑ i, A i * B i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i = 0#3
    · simp [hi, hA0]
    · simp [hi]
  have hperp : Perp (mk (unitSum φ σ a') (unitSum φ σ b')) :=
    perp_iff_halves.2 ⟨by rw [re_unitSum, ha], by rw [re_unitSum, hb]⟩
  have hnn : dot (k + 1) (newest K k) (newest K k) = 1 := by
    have h := dot_newest_mul_newest_mul (1 : Tower K (k + 1)) 1
    rwa [mul_one, dot_one_right, re_one] at h
  have hζ2 : ζ * ζ = 4 * -pureInner A B := by
    rw [hz, dot_add_left, dot_add_right, dot_add_right, dot_smul_left, dot_smul_right, hnn,
      dot_smul_left, hperp.2, dot_comm (k + 1) (mk _ _), dot_smul_left, hperp.2, dot_mk,
      dot_unitSum hφ hσ, dot_unitSum hφ hσ, ← Finset.sum_add_distrib] at hzz
    have h : ∑ i, (a' i * a' i + b' i * b' i) = 4 * pureInner A B := by
      rw [hin, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hAB', hAB]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination (A i - B i) * (A i - B i) * hι
    rw [h] at hzz
    linear_combination hzz
  have ht : pureInner A B ≠ 0 := fun h => by
    rw [h, neg_zero, mul_zero] at hζ2
    exact hζ (mul_self_eq_zero.1 hζ2)
  obtain ⟨c, hc0, hc1, hc⟩ := exists_crossMatrix_kernel hy ht
  set α := unitSum φ σ A
  set β := unitSum φ σ B
  set γ := unitSum φ σ c with hγ
  set w := unitSum φ σ (crossMatrix y A *ᵥ c)
  have hα : re k α = 0 := by rw [re_unitSum, hA0]
  have hβ : re k β = 0 := by rw [re_unitSum, hB0]
  have hγ0 : re k γ = 0 := by rw [re_unitSum, hc1]
  have m1 : α * γ - γ * α = (2 : K) • w := unitSum_mul_sub_mul hφ hx hy h1 hσ hs A c
  have m2 : β * w - w * β = (2 : K) • (-pureInner A B • γ) := by
    rw [unitSum_mul_sub_mul hφ hx hy h1 hσ hs B, hc, unitSum_smul]
  have skew : ∀ a d : Tower K k, dot k a (a * d - d * a) = 0 := fun a d => by
    rw [sub_eq_add_neg, dot_add_right, dot_neg_right, dot_comm k a (a * d), dot_comm k a (d * a),
      dot_mul_self_left, dot_mul_self_right, add_neg_cancel]
  have hαw : dot k α w = 0 := by
    have h := skew α γ
    rw [m1, dot_smul_right] at h
    exact (mul_eq_zero.1 h).resolve_left h2
  have hβγ : dot k β γ = 0 := by
    have h := skew β w
    rw [m2, dot_smul_right, dot_smul_right] at h
    exact ((mul_eq_zero.1 h).resolve_left h2 |> mul_eq_zero.1).resolve_left (neg_ne_zero.2 ht)
  have hw : re k w = 0 := by
    have h := congrArg (re k) m1
    rw [sub_eq_add_neg, re_add, re_neg, re_mul_comm γ α, add_neg_cancel, re_smul] at h
    exact (mul_eq_zero.1 h.symm).resolve_left h2
  have hγne : γ ≠ 0 := fun h => hc0 (by
    ext i
    have h3 := dot_unitSum hφ hσ c (Pi.single i 1)
    rw [← hγ, h, dot_zero_left] at h3
    simpa [Pi.single_apply] using h3.symm)
  rw [hu] at hz hperp
  refine exists_annihilator_of_square h2 hι hζ hp hq hz hperp hzz (x := mk γ (ι • γ))
    (perp_iff_halves.2 ⟨hγ0, by rw [re_smul, hγ0, mul_zero]⟩) (fun h => hγne (mk_inj.1 h).1)
    ?_ ?_ ?_
  · rw [dot_mk, dot_smul_left, dot_smul_right, dot_add_left, sub_eq_add_neg, dot_add_left,
      dot_neg_left, hβγ]
    linear_combination dot k α γ * hι
  · rw [newest, mk_mul_mk, zero_mul, one_mul, mul_zero, zero_add, zero_sub, dot_mk, star_smul',
      mul_one, star_eq_neg_of_re_eq_zero (by rw [sub_eq_add_neg, re_add, re_neg, hα, hβ]; ring),
      star_eq_neg_of_re_eq_zero (by rw [re_add, hα, hβ, add_zero])]
    simp only [dot_neg_left, dot_smul_left, dot_smul_right, dot_add_left, sub_eq_add_neg, hβγ]
    ring
  · rw [mul_mul_of_cross hι hα hβ hγ0 hw hβγ hαw m1 m2, hζ2]

end Solution

section IndexGroup

variable {k : ℕ}

/-- The index map of three indices: the exclusive or of those selected by the bits. -/
def spanIndex (b₀ b₁ b₂ : BitVec k) (i : BitVec 3) : BitVec k :=
  (if i.getLsbD 0 then b₀ else 0#k) ^^^
    ((if i.getLsbD 1 then b₁ else 0#k) ^^^ (if i.getLsbD 2 then b₂ else 0#k))

theorem spanIndex_xor (b₀ b₁ b₂ : BitVec k) (i j : BitVec 3) :
    spanIndex b₀ b₁ b₂ (i ^^^ j) = spanIndex b₀ b₁ b₂ i ^^^ spanIndex b₀ b₁ b₂ j := by
  have h : ∀ (x y : Bool) (b : BitVec k), (if (x ^^ y) = true then b else 0#k) =
      (if x = true then b else 0#k) ^^^ (if y = true then b else 0#k) := fun x y b => by
    cases x <;> cases y <;> simp
  simp only [spanIndex, BitVec.getLsbD_xor, h]
  ac_rfl

/-- An index group of order 16 that holds the newest index is the preimage of the span of three
indices under the removal of the top bit. -/
theorem exists_spanIndex {H : Finset (BitVec (k + 1))} (hH : H.card = 16)
    (hx : ∀ a ∈ H, ∀ b ∈ H, a ^^^ b ∈ H) (hs : BitVec.cons true 0#k ∈ H) :
    ∃ φ : BitVec 3 → BitVec k, Function.Injective φ ∧ (∀ i j, φ (i ^^^ j) = φ i ^^^ φ j) ∧
      ∀ h ∈ H, h.setWidth k ∈ Set.range φ := by
  have low : ∀ (t : Bool) (b : BitVec k), (BitVec.cons t b).setWidth k = b := fun t b =>
    BitVec.setWidth_cons
  have dec : ∀ h : BitVec (k + 1), h = BitVec.cons h.msb (h.setWidth k) := fun h =>
    (BitVec.cons_msb_setWidth h).symm
  have flip : ∀ (t : Bool) (b : BitVec k), BitVec.cons t b ∈ H → ∀ t', BitVec.cons t' b ∈ H := by
    intro t b h t'
    by_cases ht : t' = t
    · rwa [ht]
    · have h1 := hx _ h _ hs
      rw [BitVec.cons_xor_cons, BitVec.xor_zero] at h1
      have h2 : ∀ t t' : Bool, t' ≠ t → (t ^^ true) = t' := by decide
      rwa [h2 t t' ht] at h1
  let pre : Finset (BitVec k) → Finset (BitVec (k + 1)) := fun T =>
    T.image (BitVec.cons true) ∪ T.image (BitVec.cons false)
  have card_pre : ∀ T, (pre T).card ≤ 2 * T.card := fun T => by
    have h1 := Finset.card_union_le (T.image (BitVec.cons true)) (T.image (BitVec.cons false))
    have h2 := Finset.card_image_le (s := T) (f := BitVec.cons true)
    have h3 := Finset.card_image_le (s := T) (f := BitVec.cons false)
    change (T.image (BitVec.cons true) ∪ T.image (BitVec.cons false)).card ≤ _
    omega
  have mem_pre : ∀ T h, h.setWidth k ∈ T → h ∈ pre T := fun T h hT => by
    rw [dec h]
    cases h.msb
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hT)
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hT)
  have pick : ∀ T : Finset (BitVec k), T.card < 8 →
      ∃ b, b ∉ T ∧ ∀ t, BitVec.cons t b ∈ H := fun T hT => by
    obtain ⟨h, hh, hT'⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := pre T) (t := H) (by have := card_pre T; omega)
    refine ⟨h.setWidth k, fun h1 => hT' (mem_pre T h h1), ?_⟩
    rw [dec h] at hh
    exact flip _ _ hh
  obtain ⟨b₀, h₀, m₀⟩ := pick {0#k} (by
    rw [Finset.card_singleton]
    norm_num)
  obtain ⟨b₁, h₁, m₁⟩ := pick {0#k, b₀} (by
    have := Finset.card_le_two (a := 0#k) (b := b₀)
    omega)
  obtain ⟨b₂, h₂, m₂⟩ := pick {0#k, b₀, b₁, b₀ ^^^ b₁} (by
    have := Finset.card_le_four (a := 0#k) (b := b₀) (c := b₁) (d := b₀ ^^^ b₁)
    omega)
  simp only [Finset.mem_singleton, Finset.mem_insert, not_or] at h₀ h₁ h₂
  have key : ∀ i, spanIndex b₀ b₁ b₂ i = 0#k → i = 0#3 := by
    have cases8 : ∀ i : BitVec 3, i = 0#3 ∨ i = 1#3 ∨ i = 2#3 ∨ i = 3#3 ∨ i = 4#3 ∨ i = 5#3 ∨
      i = 6#3 ∨ i = 7#3 := by decide
    have e01 : b₀ ^^^ b₁ ≠ 0#k := fun h => h₁.2 (BitVec.xor_eq_zero_iff.1 h).symm
    have e02 : b₀ ^^^ b₂ ≠ 0#k := fun h => h₂.2.1 (BitVec.xor_eq_zero_iff.1 h).symm
    have e12 : b₁ ^^^ b₂ ≠ 0#k := fun h => h₂.2.2.1 (BitVec.xor_eq_zero_iff.1 h).symm
    have e012 : b₀ ^^^ (b₁ ^^^ b₂) ≠ 0#k := fun h => h₂.2.2.2 (by
      rw [← BitVec.xor_assoc] at h
      exact (BitVec.xor_eq_zero_iff.1 h).symm)
    intro i hi
    rcases cases8 i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · exact absurd (by simpa [spanIndex] using hi) h₀
    · exact absurd (by simpa [spanIndex] using hi) h₁.1
    · exact absurd (by simpa [spanIndex] using hi) e01
    · exact absurd (by simpa [spanIndex] using hi) h₂.1
    · exact absurd (by simpa [spanIndex] using hi) e02
    · exact absurd (by simpa [spanIndex] using hi) e12
    · exact absurd (by simpa [spanIndex] using hi) e012
  have inj : Function.Injective (spanIndex b₀ b₁ b₂) := fun i j hij => by
    have h := key (i ^^^ j) (by rw [spanIndex_xor, hij, BitVec.xor_self])
    exact BitVec.xor_eq_zero_iff.1 h
  refine ⟨spanIndex b₀ b₁ b₂, inj, spanIndex_xor b₀ b₁ b₂, fun h hh => ?_⟩
  have zero : ∀ t, BitVec.cons t 0#k ∈ H := flip true 0#k hs
  have sub : ∀ i t, BitVec.cons t (spanIndex b₀ b₁ b₂ i) ∈ H := fun i t => by
    have part : ∀ (x : Bool) (b : BitVec k), (∀ t, BitVec.cons t b ∈ H) →
        ∀ t, BitVec.cons t (if x = true then b else 0#k) ∈ H := fun x b hb t => by
      cases x
      · simpa using zero t
      · simpa using hb t
    have add : ∀ a b : BitVec k, BitVec.cons t a ∈ H → BitVec.cons false b ∈ H →
        BitVec.cons t (a ^^^ b) ∈ H := fun a b ha hb => by
      have h1 := hx _ ha _ hb
      rwa [BitVec.cons_xor_cons, Bool.xor_false] at h1
    have add' : ∀ a b : BitVec k, BitVec.cons false a ∈ H → BitVec.cons false b ∈ H →
        BitVec.cons false (a ^^^ b) ∈ H := fun a b ha hb => by
      have h1 := hx _ ha _ hb
      rwa [BitVec.cons_xor_cons, Bool.xor_false] at h1
    exact add _ _ (part _ b₀ m₀ t) (add' _ _ (part _ b₁ m₁ false) (part _ b₂ m₂ false))
  let full : Finset (BitVec (k + 1)) :=
    (Finset.univ : Finset (Bool × BitVec 3)).image fun u =>
      BitVec.cons u.1 (spanIndex b₀ b₁ b₂ u.2)
  have hfull : full.card = 16 := by
    rw [Finset.card_image_of_injective]
    · rfl
    · rintro ⟨t, i⟩ ⟨t', i'⟩ h1
      have h2 := congrArg (fun v => v.setWidth k) h1
      have h3 := congrArg BitVec.msb h1
      simp only [low, BitVec.msb_cons] at h2 h3
      rw [inj h2, h3]
  have heq : full = H := Finset.eq_of_subset_of_card_le (fun v hv => by
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hv
    exact sub u.2 u.1) (by rw [hfull, hH])
  rw [← heq] at hh
  obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hh
  exact ⟨u.2, (low _ _).symm⟩

end IndexGroup

section Real

open TrivStarComplex

/-- The coordinates of `(a, b)` are those of `a` at top bit `0` and those of `b` at top bit `1`. -/
theorem repr_mk_cons {R : Type u} [CommRing R] [StarRing R] {k : ℕ} (a b : Tower R k)
    (s : BitVec k ⊕ BitVec k) : (basis R (k + 1)).repr (mk a b) (sumEquiv k s) =
      Sum.elim ((basis R k).repr a) ((basis R k).repr b) s := by
  change ((((basis R k).prod (basis R k)).map (linearEquivProd (Tower R k) R).symm).reindex
    (sumEquiv k)).repr (CayleyDickson.mk a b) (sumEquiv k s) = _
  rw [Module.Basis.repr_reindex_apply, Equiv.symm_apply_apply]
  cases s <;> rfl

/-- A real Stiefel element whose two halves have their coordinates in one index group of order 16
that holds the newest index is a zero divisor, at every level from 5 on. -/
theorem stiefel_zero_divisor_of_index_group {k : ℕ} {p q : Tower ℝ (k + 1)}
    (hp : re (k + 1) p = 0) (hq : re (k + 1) q = 0) (hpp : dot (k + 1) p p = dot (k + 1) q q)
    (hpq : dot (k + 1) p q = 0) {H : Finset (BitVec (k + 1))} (hH : H.card = 16)
    (hx : ∀ a ∈ H, ∀ b ∈ H, a ^^^ b ∈ H) (hs : BitVec.cons true 0#k ∈ H)
    (hpH : ∀ b ∉ H, (basis ℝ (k + 1)).repr p b = 0)
    (hqH : ∀ b ∉ H, (basis ℝ (k + 1)).repr q b = 0) :
    ∃ x : Tower ℝ (k + 1 + 1), x ≠ 0 ∧ mk p q * x = 0 := by
  have hk : 2 ≤ k := by
    by_contra h
    have h1 := Finset.card_le_univ H
    rw [Fintype.card_congr BitVec.equivFin.toEquiv, Fintype.card_fin, hH] at h1
    have h2 : 2 ^ (k + 1) ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  obtain ⟨φ, hφ, hφx, hφH⟩ := exists_spanIndex hH hx hs
  obtain ⟨p₁, p₂, rfl⟩ : ∃ a b : Tower ℝ k, p = mk a b := ⟨_, _, rfl⟩
  obtain ⟨q₁, q₂, rfl⟩ : ∃ a b : Tower ℝ k, q = mk a b := ⟨_, _, rfl⟩
  rw [re_mk] at hp hq
  by_cases h0 : re k p₂ = 0 ∧ re k q₂ = 0
  · exact stiefel_zero_divisor_of_perp hk (perp_iff_halves.2 ⟨hp, h0.1⟩)
      (perp_iff_halves.2 ⟨hq, h0.2⟩) hpp hpq
  have hlow : ∀ i ∉ Set.range φ, ∀ t, BitVec.cons t i ∉ H := fun i hi t h => hi (by
    have h1 := hφH _ h
    rwa [BitVec.setWidth_cons] at h1)
  let C := TrivStarComplex
  let P₁ := map ofReal k p₁
  let P₂ := map ofReal k p₂
  let Q₁ := map ofReal k q₁
  let Q₂ := map ofReal k q₂
  let ζ : TrivStarComplex := re k (P₂ + I • Q₂)
  have hζ : ζ ≠ 0 := fun h => by
    have h' : ofReal (re k p₂) + I * ofReal (re k q₂) = 0 := by
      rw [← h]
      change _ = re k (P₂ + I • Q₂)
      rw [re_add, re_smul, re_map, re_map]
    have h1 := congrArg reC h'
    have h2 := congrArg imC h'
    rw [reC_add_I_mul, reC_zero] at h1
    rw [imC_add_I_mul, imC_zero] at h2
    exact h0 ⟨h1, h2⟩
  have repr0 : ∀ (u v : Tower ℝ k) (i : BitVec k), (basis ℝ k).repr u i = 0 →
      (basis ℝ k).repr v i = 0 →
      (basis TrivStarComplex k).repr (map ofReal k u + I • map ofReal k v) i = 0 :=
    fun u v i hu hv => by
      rw [_root_.map_add, _root_.map_smul, add_apply, smul_apply, repr_map, repr_map, hu, hv,
        _root_.map_zero, smul_zero, add_zero]
  have halves : ∀ (u v : Tower ℝ k) (i : BitVec k),
      (basis ℝ (k + 1)).repr (mk u v) (BitVec.cons false i) = (basis ℝ k).repr u i ∧
      (basis ℝ (k + 1)).repr (mk u v) (BitVec.cons true i) = (basis ℝ k).repr v i :=
    fun u v i => ⟨repr_mk_cons u v (Sum.inl i), repr_mk_cons u v (Sum.inr i)⟩
  have hφ0 : φ 0#3 = 0#k := by
    have h := hφx 0#3 0#3
    rwa [BitVec.xor_self, BitVec.xor_self] at h
  obtain ⟨x, hx0, hx1⟩ := exists_annihilator_of_index_group (K := TrivStarComplex) two_ne_zero'
    I_mul_I hζ hφ hφx (p := mk P₁ P₂) (q := mk Q₁ Q₂) (a := P₁ + I • Q₁)
    (b := P₂ + I • Q₂ - ζ • 1) (by rw [re_mk, re_map, hp, _root_.map_zero])
    (by rw [re_mk, re_map, hq, _root_.map_zero])
    (by
      rw [newest, smul_mk, smul_mk, mk_add_mk, mk_add_mk, smul_zero, zero_add, add_sub_cancel])
    (by rw [re_add, re_smul, re_map, re_map, hp, hq, _root_.map_zero, mul_zero, add_zero])
    (by rw [sub_eq_add_neg, re_add, re_neg, re_smul, re_one, mul_one, add_neg_cancel])
    (fun i hi => repr0 p₁ q₁ i (by rw [← (halves p₁ p₂ i).1, hpH _ (hlow i hi false)])
      (by rw [← (halves q₁ q₂ i).1, hqH _ (hlow i hi false)]))
    (fun i hi => by
      have h1 := repr0 p₂ q₂ i (by rw [← (halves p₁ p₂ i).2, hpH _ (hlow i hi true)])
        (by rw [← (halves q₁ q₂ i).2, hqH _ (hlow i hi true)])
      have h2 : (0#k : BitVec k) ≠ i := fun h => hi ⟨0#3, hφ0.trans h⟩
      rw [_root_.map_sub, sub_apply, h1, ← e_zero, _root_.map_smul, smul_apply, repr_e,
        ite_eq_right h2, smul_zero, sub_zero])
    (by
      have h1 : mk P₁ P₂ = map ofReal (k + 1) (mk p₁ p₂) := rfl
      have h2 : mk Q₁ Q₂ = map ofReal (k + 1) (mk q₁ q₂) := rfl
      rw [h1, h2]
      simp only [dot_add_left, dot_add_right, dot_smul_left, dot_smul_right, dot_map]
      rw [dot_comm (k + 1) (mk q₁ q₂) (mk p₁ p₂), hpq, hpp, _root_.map_zero]
      linear_combination ofReal (dot (k + 1) (mk q₁ q₂) (mk q₁ q₂)) * I_mul_I)
  exact exists_real_annihilator (y := mk (mk p₁ p₂) (mk q₁ q₂)) hx0 hx1

end Real

end Tower

end CayleyDickson
