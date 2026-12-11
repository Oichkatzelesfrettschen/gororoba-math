/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.SquareZero
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Counts of square-zero elements and idempotents over odd finite fields

The change of variables (x,y) to (x+y,x-y) counts the fibers of a difference
of squares. Two more square coordinates then multiply the character term
by the field size times the quadratic character of -1.
-/

public section

open Finset
namespace CayleyDickson.Tower
section
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private theorem roots (hc : ringChar F ≠ 2) (t : F) :
    (∑ x : F, if x ^ 2 = t then (1 : ℤ) else 0) = quadraticChar F t + 1 := by
  rw [sum_boole, ← quadraticChar_card_sqrts hc]
  congr 2
  ext x
  simp

private theorem difference (h : (2 : F) ≠ 0) (hc : ringChar F ≠ 2) (t : F) :
    ∑ x : F, quadraticChar F (x ^ 2 - t) =
      (if t = 0 then (Fintype.card F : ℤ) else 0) - 1 := by
  let e : F × F ≃ F × F :=
    { toFun := fun p => (p.1 + p.2, p.1 - p.2)
      invFun := fun p => ((p.1 + p.2) / 2, (p.1 - p.2) / 2)
      left_inv := by rintro ⟨x,y⟩; ext <;> dsimp <;> field_simp <;> ring
      right_inv := by rintro ⟨x,y⟩; ext <;> dsimp <;> field_simp <;> ring }
  have he := Fintype.sum_equiv e
    (fun p => if p.2 ^ 2 = p.1 ^ 2 - t then (1 : ℤ) else 0)
    (fun p => if p.1 * p.2 = t then (1 : ℤ) else 0) (by
      rintro ⟨x,y⟩
      dsimp [e]
      simp only [show (x + y) * (x - y) = x ^ 2 - y ^ 2 by ring,
        eq_sub_iff_add_eq, add_comm, eq_comm])
  have inner (x : F) : (∑ y : F, if x * y = t then (1 : ℤ) else 0) =
      1 + if x = 0 then (if t = 0 then (Fintype.card F : ℤ) else 0) - 1 else 0 := by
    by_cases hx : x = 0
    · subst x
      by_cases ht : t = 0 <;> simp [ht, eq_comm]
    · simp [hx, mul_comm x, ← eq_div_iff hx]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at he
  simp only [roots hc, inner, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
    mul_one, sum_ite_eq', mem_univ, ite_true] at he
  omega

private def count (n : ℕ) (t : F) : ℤ :=
  ∑ f : Fin n → F, if ∑ i, f i ^ 2 = t then 1 else 0

private theorem step (n : ℕ) (t : F) :
    count (n + 1) t = ∑ x : F, count n (t - x ^ 2) := by
  unfold count
  rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (n+1) => F), Fintype.sum_prod_type]
  apply Fintype.sum_congr
  intro x
  apply Fintype.sum_congr
  intro f
  simp [Fin.sum_univ_succ, Fin.consEquiv, eq_sub_iff_add_eq']

private theorem oddCount (h : (2 : F) ≠ 0) (hc : ringChar F ≠ 2) (k : ℕ) (t : F) :
    count (2*k+1) t = (Fintype.card F : ℤ) ^ (2*k) +
      ((Fintype.card F : ℤ) * quadraticChar F (-1)) ^ k * quadraticChar F t := by
  induction k generalizing t with
  | zero =>
    rw [show 2 * 0 + 1 = 0 + 1 by rfl, step]
    simp only [count, Finset.sum_empty, Finset.univ_eq_empty, Fintype.sum_unique]
    simp only [show ∀ x : F, (0 : F) = t - x ^ 2 ↔ x ^ 2 = t by
      intro x; rw [eq_comm, sub_eq_zero, eq_comm]]
    rw [roots hc]; simp [add_comm]
  | succ k ih =>
    have aux (z : F) : ∑ y : F, quadraticChar F (z - y ^ 2) =
        quadraticChar F (-1) * ((if z = 0 then (Fintype.card F : ℤ) else 0) - 1) := by
      rw [← difference h hc z, mul_sum]
      apply Fintype.sum_congr
      intro y
      rw [← map_mul, show (-1 : F) * (y ^ 2 - z) = z - y ^ 2 by ring]
    have hz : (∑ x : F, if t - x ^ 2 = 0 then (Fintype.card F : ℤ) else 0) =
        (quadraticChar F t + 1) * Fintype.card F := by
      rw [← roots hc, sum_mul]
      simp only [ite_mul, sub_eq_zero, one_mul, zero_mul]; simp [eq_comm]
    rw [show 2*(k+1)+1 = 2*k+1+1+1 by omega, step]
    simp only [step (2*k+1), ih, sum_add_distrib, ← mul_sum, aux, sum_sub_distrib,
      hz, sum_const, card_univ, nsmul_eq_mul]
    rw [show 2*(k+1) = 2*k+2 by omega, pow_add, pow_succ _ k]
    ring


variable [StarRing F]

private theorem slice (n : ℕ) (a : F) :
    (Nat.card {x : Tower F n // re n x = a ∧ dot n x x = 0} : ℤ) =
      count (2 ^ n - 1) (-(a ^ 2)) := by
  classical
  let S := {i : BitVec n // i ≠ 0#n}
  have size : Fintype.card S = 2 ^ n - 1 := by
    unfold S
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    congr 1
    exact (Fintype.card_congr (show BitVec n ≃ Fin (2^n) from
      ⟨BitVec.toFin, BitVec.ofFin, BitVec.ofFin_toFin, BitVec.toFin_ofFin⟩))
      |>.trans (Fintype.card_fin _)
  let e := Fintype.equivFinOfCardEq size
  let coords : Tower F n ≃ F × (Fin (2^n-1) → F) :=
    (basis F n).equivFun.toEquiv.trans
      ((Equiv.piSplitAt (0#n) (fun _ => F)).trans
      (Equiv.prodCongr (Equiv.refl F) (Equiv.arrowCongr e (Equiv.refl F))))
  have first (x : Tower F n) : re n x = (coords x).1 := by
    change re n x = (basis F n).repr x 0#n
    have h1 : (1 : Tower F n) = CayleyDickson.Tower.e F n 0#n := by simp
    rw [← dot_one_right, dot_eq_sum_repr, h1]
    simp only [repr_e, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte]
  have norm (x : Tower F n) :
      dot n x x = (coords x).1 ^ 2 + ∑ i, (coords x).2 i ^ 2 := by
    rw [dot_eq_sum_repr, ← add_sum_erase _ _ (mem_univ (0#n))]
    rw [sum_subtype _ (p := (· ≠ 0#n)) (fun i => by simp)] <;> try infer_instance
    congr 1
    · exact (sq _).symm
    · symm
      apply Fintype.sum_equiv e.symm
      intro i
      exact sq _
  let iso : {x : Tower F n // re n x = a ∧ dot n x x = 0} ≃
      {f : Fin (2^n-1) → F // ∑ i, f i ^ 2 = -(a ^ 2)} :=
    { toFun := fun x => ⟨(coords x.val).2, by
        have h := x.property
        rw [first, norm] at h
        exact (eq_neg_of_add_eq_zero_right h.2).trans (congrArg (fun b => -(b^2)) h.1)⟩
      invFun := fun f => ⟨coords.symm (a, f.val), by
        rw [first, norm, coords.apply_symm_apply]
        simp [f.property]⟩
      left_inv := fun x => by
        apply Subtype.ext
        apply coords.injective
        rw [coords.apply_symm_apply]
        exact Prod.ext ((first x.val).symm.trans x.property.1).symm rfl
      right_inv := fun f => by
        apply Subtype.ext
        simp }
  rw [Nat.card_congr iso, Nat.card_eq_fintype_card, Fintype.card_subtype, count, sum_boole]

end

variable {F : Type*} [Field F] [Finite F] [StarRing F] [TrivialStar F]

private theorem exponents (n : ℕ) (hn : 2 ≤ n) :
    2 ^ n - 2 = 2 * (2 ^ (n - 1) - 1) ∧
    2 ^ n - 1 = 2 * (2 ^ (n - 1) - 1) + 1 ∧ Odd (2 ^ (n - 1) - 1) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm 2, Nat.add_sub_assoc (by decide : 1 ≤ 2), pow_add, pow_add]
  have : 0 < 2 ^ m := by positivity
  refine ⟨by omega, by omega, 2^m - 1, by omega⟩

/-- Square-zero elements over any finite field of odd characteristic. -/
theorem card_square_zero_odd (h : (2 : F) ≠ 0) (n : ℕ) (hn : 2 ≤ n) :
    Nat.card {x : Tower F n // x * x = 0} = Nat.card F ^ (2 ^ n - 2) := by
  classical
  let := Fintype.ofFinite F
  have hc : ringChar F ≠ 2 := by
    intro he
    apply h
    simpa [he] using CharP.cast_eq_zero F (ringChar F)
  obtain ⟨hs,ht,_⟩ := exponents n hn
  apply Int.ofNat_inj.mp
  rw [Nat.card_congr (Equiv.subtypeEquivRight (mul_self_eq_zero_iff h)), slice,
    ht, oddCount h hc, hs]
  simp [Nat.card_eq_fintype_card]

/-- Idempotents other than zero and one over any finite field of odd characteristic. -/
theorem card_nontrivial_idempotents_odd (h : (2 : F) ≠ 0) (n : ℕ) (hn : 2 ≤ n) :
    Nat.card {x : Tower F n // x * x = x ∧ x ≠ 0 ∧ x ≠ 1} =
      Nat.card F ^ (2 ^ n - 2) + Nat.card F ^ (2 ^ (n - 1) - 1) := by
  classical
  let := Fintype.ofFinite F
  have hc : ringChar F ≠ 2 := by
    intro he
    apply h
    simpa [he] using CharP.cast_eq_zero F (ringChar F)
  have iff' (x : Tower F n) :
      (x * x = x ∧ x ≠ 0 ∧ x ≠ 1) ↔ re n x = (2 : F)⁻¹ ∧ dot n x x = 0 := by
    have half : 2 * re n x = 1 ↔ re n x = (2 : F)⁻¹ := by
      conv_rhs => rw [← mul_right_inj' h, mul_inv_cancel₀ h]
    rw [mul_self_eq_self_iff, half]
    constructor
    · rintro ⟨hx,h0,h1⟩
      exact (hx.resolve_left h0).resolve_left h1
    · rintro ⟨ha,hb⟩
      refine ⟨Or.inr (Or.inr ⟨ha,hb⟩), ?_, ?_⟩
      · rintro rfl
        rw [re_zero] at ha
        exact inv_ne_zero h ha.symm
      · rintro rfl
        rw [re_one] at ha
        have he := half.mpr (by rw [re_one]; exact ha)
        rw [re_one, mul_one, one_add_one_eq_two.symm, add_eq_left] at he
        exact one_ne_zero he
  obtain ⟨hs,ht,ho⟩ := exponents n hn
  apply Int.ofNat_inj.mp
  rw [Nat.card_congr (Equiv.subtypeEquivRight iff'), slice, ht, oddCount h hc, hs,
    ← neg_one_mul ((2 : F)⁻¹ ^ 2), map_mul, quadraticChar_sq_one' (inv_ne_zero h), mul_one, mul_pow]
  obtain ⟨m,hm⟩ := ho
  rw [hm, pow_succ (quadraticChar F (-1)), pow_mul (quadraticChar F (-1)),
    quadraticChar_sq_one (neg_ne_zero.mpr one_ne_zero)]
  simp only [one_pow, one_mul, mul_assoc, ← sq (quadraticChar F (-1)),
    quadraticChar_sq_one (neg_ne_zero.mpr (one_ne_zero : (1 : F) ≠ 0)), mul_one,
    Nat.card_eq_fintype_card,
    Nat.cast_add, Nat.cast_pow]

end CayleyDickson.Tower
