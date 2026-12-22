/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.ParameterTowerLaws
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Square-zero elements and idempotents at nonzero doubling parameters

Convention: `ParamTower γ n` is the tower of `GororobaMath.CayleyDickson.ParameterTower`, with the
product `(a, b) (c, d) = (a c + γ k • (star d b), d a + b star c)` from level `k` to level `k + 1`,
over a finite field `F` with `q` elements and `2 ≠ 0`, whose star is the identity. The parameters
`γ 0, ..., γ (n - 1)` are nonzero and otherwise arbitrary; `χ` is the quadratic character.

A diagonal form in `2 k + 1` variables with nonzero coefficients of product `d` takes the value `t`
at `q ^ (2 k) + q ^ k χ((-1) ^ k d) χ(t)` points (`card_diagonal_fiber`). The norm restricted to
`re x = 0` is such a form in `2 ^ n - 1` variables. The product of its coefficients is a square for
`n ≥ 2` (`ParamTower.prod_weight`), since each `-γ i` occurs `2 ^ (n - 1)` times, so the counts lose
the parameters. At `n = 1` the product is `-γ 0` and the idempotent count is `1 + χ(γ 0)`.

A zero parameter is outside the statements: with the parameter vectors `(1, 0)` and `(0, 1)` over
the field of three elements the norm is degenerate, and 18 idempotents other than `0` and `1` stand
against the formula's 12 (exhaustive enumeration of gororoba-quantum's findings row A5-763).

## Main results

* `card_diagonal_fiber`: the point count of a diagonal quadric in an odd number of variables.
* `ParamTower.card_square_zero`: `q ^ (2 ^ n - 2)` square-zero elements for `n ≥ 2`.
* `ParamTower.card_nontrivial_idempotents`: `q ^ (2 ^ n - 2) + q ^ (2 ^ (n - 1) - 1)` idempotents
  other than `0` and `1` for `n ≥ 2`.
* `ParamTower.card_nontrivial_idempotents_one`: `1 + χ(γ 0)` of them at `n = 1`.
-/

public section

open Finset

namespace CayleyDickson

section Diagonal

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private theorem card_root (hc : ringChar F ≠ 2) {a : F} (ha : a ≠ 0) (t : F) :
    (∑ x : F, if a * x ^ 2 = t then (1 : ℤ) else 0) =
      quadraticChar F a * quadraticChar F t + 1 := by
  have hq : quadraticChar F (a⁻¹ * t) = quadraticChar F a * quadraticChar F t := by
    rw [show a⁻¹ * t = a⁻¹ ^ 2 * (a * t) by field_simp, map_mul,
      quadraticChar_sq_one' (inv_ne_zero ha), one_mul, map_mul]
  rw [sum_boole, ← hq, ← quadraticChar_card_sqrts hc]
  congr 2
  ext x
  simp [eq_inv_mul_iff_mul_eq₀ ha]

private theorem sum_char_sq_sub (h : (2 : F) ≠ 0) (hc : ringChar F ≠ 2) (t : F) :
    ∑ x : F, quadraticChar F (x ^ 2 - t) =
      (if t = 0 then (Fintype.card F : ℤ) else 0) - 1 := by
  let e : F × F ≃ F × F :=
    { toFun := fun p => (p.1 + p.2, p.1 - p.2)
      invFun := fun p => ((p.1 + p.2) / 2, (p.1 - p.2) / 2)
      left_inv := by rintro ⟨x, y⟩; ext <;> dsimp <;> field_simp <;> ring
      right_inv := by rintro ⟨x, y⟩; ext <;> dsimp <;> field_simp <;> ring }
  have he := Fintype.sum_equiv e
    (fun p => if p.2 ^ 2 = p.1 ^ 2 - t then (1 : ℤ) else 0)
    (fun p => if p.1 * p.2 = t then (1 : ℤ) else 0) (by
      rintro ⟨x, y⟩
      dsimp [e]
      simp only [show (x + y) * (x - y) = x ^ 2 - y ^ 2 by ring,
        eq_sub_iff_add_eq, add_comm, eq_comm])
  have inner (x : F) : (∑ y : F, if x * y = t then (1 : ℤ) else 0) =
      1 + if x = 0 then (if t = 0 then (Fintype.card F : ℤ) else 0) - 1 else 0 := by
    by_cases hx : x = 0
    · subst x
      by_cases ht : t = 0 <;> simp [ht, eq_comm]
    · simp [hx, mul_comm x, ← eq_div_iff hx]
  have roots (t : F) : (∑ x : F, if x ^ 2 = t then (1 : ℤ) else 0) = quadraticChar F t + 1 := by
    simpa using card_root hc one_ne_zero t
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at he
  simp only [roots, inner, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
    mul_one, sum_ite_eq', mem_univ, ite_true] at he
  omega

private theorem sum_char_sub_mul_sq (h : (2 : F) ≠ 0) (hc : ringChar F ≠ 2) {b : F} (hb : b ≠ 0)
    (z : F) : ∑ y : F, quadraticChar F (z - b * y ^ 2) =
      quadraticChar F (-b) * ((if z = 0 then (Fintype.card F : ℤ) else 0) - 1) := by
  have hz : (z / b = 0) = (z = 0) := by simp [hb]
  have h1 := sum_char_sq_sub h hc (z / b)
  simp only [hz] at h1
  rw [← h1, mul_sum]
  apply Fintype.sum_congr
  intro y
  rw [← map_mul]
  congr 1
  field_simp
  ring

private def fiberCount (n : ℕ) (c : Fin n → F) (t : F) : ℤ :=
  ∑ f : Fin n → F, if ∑ i, c i * f i ^ 2 = t then 1 else 0

private theorem fiberCount_succ (n : ℕ) (c : Fin (n + 1) → F) (t : F) :
    fiberCount (n + 1) c t = ∑ x : F, fiberCount n (fun i => c i.succ) (t - c 0 * x ^ 2) := by
  unfold fiberCount
  rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (n + 1) => F), Fintype.sum_prod_type]
  apply Fintype.sum_congr
  intro x
  apply Fintype.sum_congr
  intro f
  simp [Fin.sum_univ_succ, Fin.consEquiv, eq_sub_iff_add_eq']

private theorem fiberCount_odd (h : (2 : F) ≠ 0) (hc : ringChar F ≠ 2) : ∀ (k : ℕ)
    (c : Fin (2 * k + 1) → F) (_ : ∀ i, c i ≠ 0) (t : F),
    fiberCount (2 * k + 1) c t = (Fintype.card F : ℤ) ^ (2 * k) +
      (Fintype.card F : ℤ) ^ k * (quadraticChar F ((-1) ^ k * ∏ i, c i) * quadraticChar F t)
  | 0, c, h0, t => by
    change fiberCount (0 + 1) c t = _
    rw [fiberCount_succ]
    simp only [fiberCount, Finset.univ_eq_empty, Finset.sum_empty, Fintype.sum_unique]
    simp only [show ∀ x : F, (0 : F) = t - c 0 * x ^ 2 ↔ c 0 * x ^ 2 = t by
      intro x; rw [eq_comm, sub_eq_zero, eq_comm]]
    rw [card_root hc (h0 0)]
    simp [add_comm]
  | k + 1, c, h0, t => by
    change fiberCount (2 * k + 1 + 1 + 1) c t = _
    have ih := fiberCount_odd h hc k (fun i => c i.succ.succ) (fun i => h0 _)
    have hp : ∏ i, c i = c 0 * (c (Fin.succ 0) * ∏ i : Fin (2 * k + 1), c i.succ.succ) := by
      change ∏ i : Fin (2 * k + 1 + 1 + 1), c i = _
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    have hz : (∑ x : F, if t - c 0 * x ^ 2 = 0 then (Fintype.card F : ℤ) else 0) =
        (quadraticChar F (c 0) * quadraticChar F t + 1) * Fintype.card F := by
      rw [← card_root hc (h0 0), sum_mul]
      simp only [ite_mul, sub_eq_zero, one_mul, zero_mul]
      simp only [eq_comm]
    rw [fiberCount_succ]
    simp only [fiberCount_succ (2 * k + 1), ih, sum_add_distrib, ← mul_sum,
      sum_char_sub_mul_sq h hc (h0 (Fin.succ 0)), sum_sub_distrib, hz, sum_const, card_univ,
      nsmul_eq_mul]
    rw [hp, show (-1 : F) ^ (k + 1) * (c 0 * (c (Fin.succ 0) *
        ∏ i : Fin (2 * k + 1), c i.succ.succ)) =
      ((-1) ^ k * ∏ i : Fin (2 * k + 1), c i.succ.succ) * -c (Fin.succ 0) * c 0 by ring,
      map_mul _ _ (c 0), map_mul _ _ (-c (Fin.succ 0))]
    ring

/-- Over a finite field with `q` elements and `2 ≠ 0`, a diagonal form in `2 k + 1` variables with
nonzero coefficients `c i` takes the value `t` at `q ^ (2 k) + q ^ k χ((-1) ^ k ∏ c i) χ(t)` points.
-/
theorem card_diagonal_fiber (h : (2 : F) ≠ 0) {ι : Type*} [Fintype ι] {k : ℕ}
    (hι : Fintype.card ι = 2 * k + 1) (c : ι → F) (h0 : ∀ i, c i ≠ 0) (t : F) :
    (Nat.card {f : ι → F // ∑ i, c i * f i ^ 2 = t} : ℤ) = (Fintype.card F : ℤ) ^ (2 * k) +
      (Fintype.card F : ℤ) ^ k *
        (quadraticChar F ((-1) ^ k * ∏ i, c i) * quadraticChar F t) := by
  classical
  have hc : ringChar F ≠ 2 := by
    intro he
    apply h
    simpa [he] using CharP.cast_eq_zero F (ringChar F)
  let e := Fintype.equivFinOfCardEq hι
  have hcard : (Nat.card {f : ι → F // ∑ i, c i * f i ^ 2 = t} : ℤ) =
      fiberCount (2 * k + 1) (fun i => c (e.symm i)) t := by
    rw [fiberCount, sum_boole, Nat.card_congr (Equiv.subtypeEquiv
      (Equiv.arrowCongr e (Equiv.refl F))
      (q := fun f => ∑ i, c (e.symm i) * f i ^ 2 = t) fun f => by
        rw [← e.symm.sum_comp]
        rfl), Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hcard, fiberCount_odd h hc k _ (fun i => h0 _), e.symm.prod_comp]

end Diagonal

namespace ParamTower

private theorem card_bitVec' (n : ℕ) : Fintype.card (BitVec n) = 2 ^ n :=
  (Fintype.card_congr (show BitVec n ≃ Fin (2 ^ n) from
    ⟨BitVec.toFin, BitVec.ofFin, BitVec.ofFin_toFin, BitVec.toFin_ofFin⟩)).trans
    (Fintype.card_fin _)

private theorem weight_sumEquiv {R : Type*} [CommRing R] (γ : ℕ → R) (n : ℕ) (q : BitVec n) :
    weight γ (n + 1) (Tower.sumEquiv n (Sum.inl q)) = weight γ n q ∧
      weight γ (n + 1) (Tower.sumEquiv n (Sum.inr q)) = -γ n * weight γ n q := by
  change weight γ (n + 1) (BitVec.cons false q) = _ ∧ weight γ (n + 1) (BitVec.cons true q) = _
  rw [weight_of_not_msb (by simp), weight_of_msb (by simp), BitVec.setWidth_cons,
    BitVec.setWidth_cons]
  exact ⟨rfl, rfl⟩

/-- The product of the coefficients of the norm of level `n + 1`: a square once `n ≥ 1`. -/
theorem prod_weight {R : Type*} [CommRing R] (γ : ℕ → R) (n : ℕ) :
    ∏ p, weight γ (n + 1) p = (-γ n) ^ 2 ^ n * (∏ p, weight γ n p) ^ 2 := by
  rw [← (Tower.sumEquiv n).prod_comp, Fintype.prod_sum_type]
  simp only [(weight_sumEquiv γ n _).1, (weight_sumEquiv γ n _).2, prod_mul_distrib, prod_const,
    card_univ, card_bitVec']
  ring

theorem weight_ne_zero {R : Type*} [CommRing R] [IsDomain R] {γ : ℕ → R} :
    ∀ {n : ℕ} (_ : ∀ i < n, γ i ≠ 0) (p : BitVec n), weight γ n p ≠ 0
  | 0, _, _ => one_ne_zero
  | n + 1, h, p => by
    have ih := weight_ne_zero (fun i hi => h i (Nat.lt_succ_of_lt hi)) (p.setWidth n)
    cases hp : p.msb
    · rwa [weight_of_not_msb hp]
    · rw [weight_of_msb hp]
      exact mul_ne_zero (neg_ne_zero.2 (h n (Nat.lt_succ_self n))) ih

section Slice

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [StarRing F]

/-- The elements with `re x = a` and `N(x) = 0` at a level of dimension `2 k + 2`. -/
private theorem card_slice (h : (2 : F) ≠ 0) {γ : ℕ → F} {n k : ℕ} (hγ : ∀ i < n, γ i ≠ 0)
    (hk : 2 ^ n = 2 * k + 2) (a : F) :
    (Nat.card {x : ParamTower γ n // re x = a ∧ normSq x = 0} : ℤ) =
      (Fintype.card F : ℤ) ^ (2 * k) + (Fintype.card F : ℤ) ^ k *
        (quadraticChar F ((-1) ^ k * ∏ p, weight γ n p) * quadraticChar F (-(a ^ 2))) := by
  classical
  let S := {i : BitVec n // i ≠ 0#n}
  have size : Fintype.card S = 2 * k + 1 := by
    unfold S
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, card_bitVec']
    omega
  let coords : ParamTower γ n ≃ F × (S → F) :=
    (basis γ n).equivFun.toEquiv.trans (Equiv.piSplitAt (0#n) (fun _ => F))
  have first (x : ParamTower γ n) : re x = (coords x).1 := re_eq_repr x
  have norm (x : ParamTower γ n) :
      normSq x = (coords x).1 ^ 2 + ∑ i : S, weight γ n i.1 * (coords x).2 i ^ 2 := by
    rw [normSq_eq_sum_repr, ← add_sum_erase _ _ (mem_univ (0#n)), weight_zero, one_mul]
    rw [sum_subtype _ (p := (· ≠ 0#n)) (fun i => by simp)]
    rfl
  have prod : ∏ i : S, weight γ n i.1 = ∏ p, weight γ n p := by
    rw [← mul_prod_erase _ _ (mem_univ (0#n)), weight_zero, one_mul]
    rw [prod_subtype _ (p := (· ≠ 0#n)) (fun i => by simp)]
  let iso : {x : ParamTower γ n // re x = a ∧ normSq x = 0} ≃
      {f : S → F // ∑ i : S, weight γ n i.1 * f i ^ 2 = -(a ^ 2)} :=
    { toFun := fun x => ⟨(coords x.val).2, by
        have h := x.property
        rw [first, norm] at h
        exact (eq_neg_of_add_eq_zero_right h.2).trans (congrArg (fun b => -(b ^ 2)) h.1)⟩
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
  rw [Nat.card_congr iso, card_diagonal_fiber h size _ (fun i => weight_ne_zero hγ i.1), prod]

end Slice

variable {F : Type*} [Field F] [Finite F] [StarRing F] [TrivialStar F] {γ : ℕ → F} {n : ℕ}

omit [Finite F] in
private theorem nontrivial_idempotent_iff (h : (2 : F) ≠ 0) (x : ParamTower γ n) :
    (x * x = x ∧ x ≠ 0 ∧ x ≠ 1) ↔ re x = (2 : F)⁻¹ ∧ normSq x = 0 := by
  have half : 2 * re x = 1 ↔ re x = (2 : F)⁻¹ := by
    conv_rhs => rw [← mul_right_inj' h, mul_inv_cancel₀ h]
  rw [mul_self_eq_self_iff, half]
  constructor
  · rintro ⟨hx, h0, h1⟩
    exact (hx.resolve_left h0).resolve_left h1
  · rintro ⟨ha, hb⟩
    refine ⟨Or.inr (Or.inr ⟨ha, hb⟩), ?_, ?_⟩
    · rintro rfl
      rw [map_zero] at ha
      exact inv_ne_zero h ha.symm
    · rintro rfl
      rw [re_one] at ha
      have he := half.mpr (by rw [re_one]; exact ha)
      rw [re_one, mul_one, one_add_one_eq_two.symm, add_eq_left] at he
      exact one_ne_zero he

/-- Over a finite field with `q` elements and `2 ≠ 0`, level `n ≥ 2` at nonzero parameters has
`q ^ (2 ^ n - 2)` square-zero elements. -/
theorem card_square_zero (h : (2 : F) ≠ 0) (hn : 2 ≤ n) (hγ : ∀ i < n, γ i ≠ 0) :
    Nat.card {x : ParamTower γ n // x * x = 0} = Nat.card F ^ (2 ^ n - 2) := by
  classical
  let := Fintype.ofFinite F
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hk : 2 ^ (m + 2) = 2 * (2 ^ (m + 1) - 1) + 2 := by
    have : 0 < 2 ^ (m + 1) := by positivity
    rw [pow_succ 2 (m + 1)]
    omega
  apply Int.ofNat_inj.mp
  rw [Nat.card_congr (Equiv.subtypeEquivRight (mul_self_eq_zero_iff h)), card_slice h hγ hk,
    show 2 ^ (m + 2) - 2 = 2 * (2 ^ (m + 1) - 1) by omega]
  simp [Nat.card_eq_fintype_card]

/-- Over a finite field with `q` elements and `2 ≠ 0`, level `n ≥ 2` at nonzero parameters has
`q ^ (2 ^ n - 2) + q ^ (2 ^ (n - 1) - 1)` idempotents other than `0` and `1`. -/
theorem card_nontrivial_idempotents (h : (2 : F) ≠ 0) (hn : 2 ≤ n) (hγ : ∀ i < n, γ i ≠ 0) :
    Nat.card {x : ParamTower γ n // x * x = x ∧ x ≠ 0 ∧ x ≠ 1} =
      Nat.card F ^ (2 ^ n - 2) + Nat.card F ^ (2 ^ (n - 1) - 1) := by
  classical
  let := Fintype.ofFinite F
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hpos : 0 < 2 ^ m := by positivity
  have hk : 2 ^ (m + 2) = 2 * (2 ^ (m + 1) - 1) + 2 := by
    rw [pow_succ 2 (m + 1), pow_succ 2 m]
    omega
  have hodd : 2 ^ (m + 1) - 1 = 2 * (2 ^ m - 1) + 1 := by
    rw [pow_succ]
    omega
  have hsq : ((-1) ^ (2 ^ (m + 1) - 1) * ∏ p, weight γ (m + 2) p) * -((2 : F)⁻¹ ^ 2) =
      ((-1) ^ (2 ^ m - 1) * (-γ (m + 1)) ^ 2 ^ m * (∏ p, weight γ (m + 1) p) * 2⁻¹) ^ 2 := by
    rw [prod_weight, hodd, pow_succ (-1 : F), pow_succ 2 m, pow_mul (-γ (m + 1)),
      pow_mul' (-1 : F) 2]
    ring
  have hne : (-1) ^ (2 ^ m - 1) * (-γ (m + 1)) ^ 2 ^ m * (∏ p, weight γ (m + 1) p) *
      (2 : F)⁻¹ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
      (pow_ne_zero _ (neg_ne_zero.2 (hγ (m + 1) (Nat.lt_succ_self _)))))
      (prod_ne_zero_iff.2 fun p _ => weight_ne_zero (fun i hi => hγ i (Nat.lt_succ_of_lt hi)) p))
      (inv_ne_zero h)
  apply Int.ofNat_inj.mp
  rw [Nat.card_congr (Equiv.subtypeEquivRight (nontrivial_idempotent_iff h)),
    card_slice h hγ hk, ← map_mul, hsq, quadraticChar_sq_one' hne, mul_one,
    show 2 ^ (m + 2) - 2 = 2 * (2 ^ (m + 1) - 1) by omega]
  simp [Nat.card_eq_fintype_card]

/-- At level 1 the parameter shows: `1 + χ(γ 0)` idempotents other than `0` and `1`. -/
theorem card_nontrivial_idempotents_one {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [StarRing F] [TrivialStar F] {γ : ℕ → F} (h : (2 : F) ≠ 0) (hγ : γ 0 ≠ 0) :
    (Nat.card {x : ParamTower γ 1 // x * x = x ∧ x ≠ 0 ∧ x ≠ 1} : ℤ) =
      1 + quadraticChar F (γ 0) := by
  have hγ' : ∀ i < 1, γ i ≠ 0 := fun i hi => by rwa [Nat.lt_one_iff.1 hi]
  have hw : ∏ p, weight γ 1 p = -γ 0 := by
    rw [prod_weight, Fintype.prod_subsingleton _ 0#0, weight_zero]
    ring
  rw [Nat.card_congr (Equiv.subtypeEquivRight (nontrivial_idempotent_iff h)),
    card_slice h hγ' (k := 0) rfl, hw, ← map_mul,
    show (-1) ^ 0 * -γ 0 * -((2 : F)⁻¹ ^ 2) = (2 : F)⁻¹ ^ 2 * γ 0 by ring, map_mul,
    quadraticChar_sq_one' (inv_ne_zero h)]
  simp

private theorem two_ne_zero_zmod_five : (2 : ZMod 5) ≠ 0 := by decide

/-- The parameter `2` over the field of five elements is neither a square nor the negative of a
square, so no vector of parameters `1` and `-1` covers it: level 2 has 25 square-zero elements and
30 idempotents other than `0` and `1`. -/
example [StarRing (ZMod 5)] [TrivialStar (ZMod 5)] [Fact (Nat.Prime 5)] :
    Nat.card {x : ParamTower (fun _ => (2 : ZMod 5)) 2 // x * x = 0} = 25 ∧
      Nat.card {x : ParamTower (fun _ => (2 : ZMod 5)) 2 //
        x * x = x ∧ x ≠ 0 ∧ x ≠ 1} = 30 := by
  rw [card_square_zero two_ne_zero_zmod_five le_rfl fun _ _ => two_ne_zero_zmod_five,
    card_nontrivial_idempotents two_ne_zero_zmod_five le_rfl fun _ _ => two_ne_zero_zmod_five,
    Nat.card_zmod]
  norm_num

end ParamTower

end CayleyDickson
