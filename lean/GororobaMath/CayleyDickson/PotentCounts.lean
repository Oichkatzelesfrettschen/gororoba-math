/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.OddFieldCounts
public import GororobaMath.CayleyDickson.ParameterTowerCounts
public import GororobaMath.CayleyDickson.SignTableCounts
public import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.LinearCombination

/-!
# Powers, tripotents and the forced kernel of a null element

Convention: `Tower F k` is the `k`-fold Cayley-Dickson double of `F` with the identity as star,
`Tower.re` the coordinate of `1` and `Tower.dot k x x` the norm `N(x)`. Powers are the left
powers `x (x (... x))`.

The left powers of `x` are the images of the powers of `X` under the linear map `Tower.polyEval x`,
which sends `X p` to `x` times the image of `p`. The quadratic law makes that map vanish on every
multiple of `X² - 2 re(x) X + N(x)`, and a remainder of degree below two is a combination of `1` and
`x`. For `x` outside the multiples of `1` the equation `x ^ m = x` is therefore the divisibility of
`X ^ m - X` by that quadratic, at every level and with no associativity.

## Main results

* `Tower.mul_star_mul_unit`: `x (star x h) = N(x) h` for the newest doubling unit `h`, so `star x`
  and `star x h` lie in the kernel of left multiplication by `x` when `N(x) = 0`
  (`Tower.mul_star_mul_unit_eq_zero`).
* `Tower.leftPow_eq_self_iff_dvd`: the divisibility criterion.
* `Tower.card_re_norm`: the elements with `re x = a` and `N(x) = b` over a finite field of odd
  characteristic number `q ^ (D - 2) + q ^ (D / 2 - 1) χ(a² - b)`, `D = 2 ^ n`, `n ≥ 2`.
* `Tower.mul_mul_self_eq_self_iff`: the solutions of `x (x x) = x` over a field with `2 ≠ 0`.
* `Tower.card_nonscalar_tripotents`: they are three times as many as the idempotents other than `0`
  and `1`, apart from the three scalars `0`, `1` and `-1`.
-/

@[expose] public section

namespace CayleyDickson

namespace Tower

open Polynomial

section Ring

variable {R : Type*} [CommRing R] [StarRing R] [TrivialStar R] {k : ℕ}

/-- `x (star x h) = N(x) h` for the newest doubling unit `h = (0, 1)`, at every positive level. -/
theorem mul_star_mul_unit (x : Tower R (k + 1)) :
    x * (star x * mk 0 1) = dot (k + 1) x x • mk (0 : Tower R k) 1 := by
  obtain ⟨a, b⟩ := x
  have ha := (mul_star_eq_dot k a).2
  have hb := (mul_star_eq_dot k b).1
  change (⟨a, b⟩ : CayleyDickson (Tower R k)) *
      (star (⟨a, b⟩ : CayleyDickson (Tower R k)) * (⟨0, 1⟩ : CayleyDickson (Tower R k))) =
    (⟨(dot k a a + dot k b b) • (0 : Tower R k), (dot k a a + dot k b b) • (1 : Tower R k)⟩ :
      CayleyDickson (Tower R k))
  have h1 : star (⟨a, b⟩ : CayleyDickson (Tower R k)) * (⟨0, 1⟩ : CayleyDickson (Tower R k)) =
      ⟨b, star a⟩ := by
    ext <;> simp
  rw [h1]
  ext
  · simp
  · simp only [mul_im, ha, hb, add_smul]

/-- At a null `x` the vector `star x h` lies in the kernel of left multiplication by `x`. The vector
`star x` does by `Tower.mul_star_eq_dot`. -/
theorem mul_star_mul_unit_eq_zero {x : Tower R (k + 1)} (hx : dot (k + 1) x x = 0) :
    x * (star x * mk 0 1) = 0 := by
  rw [mul_star_mul_unit, hx, zero_smul]

/-- The linear map `R[X] → Tower R k` that sends `X ^ m` to the left power `Tower.leftPow x m`. -/
noncomputable def polyEval (x : Tower R k) : R[X] →ₗ[R] Tower R k :=
  (basisMonomials R).constr R (leftPow x)

omit [TrivialStar R] in
theorem polyEval_monomial (x : Tower R k) (m : ℕ) (a : R) :
    polyEval x (monomial m a) = a • leftPow x m := by
  have h : monomial m a = a • basisMonomials R m := by
    rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  rw [h, map_smul, polyEval, Module.Basis.constr_basis]

theorem polyEval_X_mul (x : Tower R k) (p : R[X]) : polyEval x (X * p) = x * polyEval x p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add, map_add, map_add, hp, hq, mul_add]
  | monomial m a =>
    rw [X_mul_monomial, polyEval_monomial, polyEval_monomial, mul_smul_comm', leftPow]

/-- The quadratic `X² - 2 re(x) X + N(x)`. -/
noncomputable def quad (x : Tower R k) : R[X] :=
  X ^ 2 - C (2 * re k x) * X + C (dot k x x)

theorem polyEval_quad (x : Tower R k) : polyEval x (quad x) = 0 := by
  have h : quad x = monomial 2 1 - monomial 1 (2 * re k x) + monomial 0 (dot k x x) := by
    rw [quad, X_pow_eq_monomial, C_mul_X_eq_monomial, monomial_zero_left]
  rw [h, map_add, map_sub, polyEval_monomial, polyEval_monomial, polyEval_monomial]
  simp only [leftPow, mul_one, one_smul]
  rw [mul_self_eq_smul_sub x]
  abel

theorem polyEval_mul_quad (x : Tower R k) (p : R[X]) : polyEval x (p * quad x) = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [add_mul, map_add, hp, hq, add_zero]
  | monomial m a =>
    induction m with
    | zero => rw [monomial_zero_left, ← smul_eq_C_mul, map_smul, polyEval_quad, smul_zero]
    | succ m ih => rw [← X_mul_monomial, mul_assoc, polyEval_X_mul, ih, mul_zero]

omit [StarRing R] [TrivialStar R] in
theorem quad_monic (x : Tower R k) : (quad x).Monic := by
  unfold quad
  monicity!

end Ring

section Field

variable {F : Type*} [Field F] [StarRing F] [TrivialStar F] {k : ℕ}

/-- For `x` outside the multiples of `1` the kernel of `polyEval x` is the ideal of `quad x`. -/
theorem polyEval_eq_zero_iff_dvd {x : Tower F k} (hx : ∀ c : F, x ≠ c • (1 : Tower F k))
    (p : F[X]) : polyEval x p = 0 ↔ quad x ∣ p := by
  constructor
  · intro h
    have hm := quad_monic x
    have hdeg : (quad x).natDegree = 2 := by
      unfold quad
      compute_degree!
    have hr : polyEval x (p %ₘ quad x) = 0 := by
      have hs := congrArg (polyEval x) (modByMonic_add_div p (quad x))
      rwa [map_add, mul_comm (quad x), polyEval_mul_quad, add_zero, h] at hs
    have hlt : (p %ₘ quad x).natDegree < 2 := by
      rw [← hdeg]
      exact natDegree_modByMonic_lt p hm fun h1 => by simp [h1] at hdeg
    obtain ⟨a, b, hab⟩ := exists_eq_X_add_C_of_natDegree_le_one (Nat.lt_succ_iff.mp hlt)
    have hz : a • x + b • (1 : Tower F k) = 0 := by
      rw [hab, C_mul_X_eq_monomial, ← monomial_zero_left, map_add, polyEval_monomial,
        polyEval_monomial] at hr
      simpa only [leftPow, mul_one] using hr
    have ha : a = 0 := by
      by_contra ha
      refine hx (-(a⁻¹ * b)) ?_
      have h2 := congrArg (a⁻¹ • ·) (eq_neg_of_add_eq_zero_left hz)
      simp only [smul_smul, inv_mul_cancel₀ ha, one_smul, smul_neg] at h2
      rw [h2, neg_smul]
    have hb : b = 0 := by
      have h3 := congrArg (re k) hz
      rw [ha, zero_smul, zero_add, re_smul, re_one, mul_one, re_zero] at h3
      exact h3
    rw [← modByMonic_eq_zero_iff_dvd hm, hab, ha, hb]
    simp
  · rintro ⟨q, rfl⟩
    rw [mul_comm, polyEval_mul_quad]

/-- Outside the multiples of `1`, `x ^ m = x` exactly when `X² - 2 re(x) X + N(x)` divides
`X ^ m - X`. -/
theorem leftPow_eq_self_iff_dvd {x : Tower F k} (hx : ∀ c : F, x ≠ c • (1 : Tower F k)) (m : ℕ) :
    leftPow x m = x ↔ quad x ∣ X ^ m - X := by
  rw [← polyEval_eq_zero_iff_dvd hx, map_sub, X_pow_eq_monomial, ← monomial_one_one_eq_X,
    polyEval_monomial, polyEval_monomial, one_smul, one_smul, sub_eq_zero]
  simp only [leftPow, mul_one]

/-- The third power is a combination of `x` and `1`. -/
theorem mul_mul_self (x : Tower F k) : x * (x * x) =
    (4 * re k x ^ 2 - dot k x x) • x - (2 * re k x * dot k x x) • (1 : Tower F k) := by
  rw [mul_self_eq_smul_sub x, mul_sub, mul_smul_comm', mul_smul_comm', mul_one,
    mul_self_eq_smul_sub x, smul_sub, smul_smul, smul_smul]
  module

/-- Over a field with `2 ≠ 0` the solutions of `x (x x) = x` are `0`, `1`, `-1` and the elements
with `(re x, N(x))` equal to `(0, -1)`, `(1/2, 0)` or `(-1/2, 0)`. -/
theorem mul_mul_self_eq_self_iff (h2 : (2 : F) ≠ 0) (x : Tower F k) :
    x * (x * x) = x ↔ (x = 0 ∨ x = 1 ∨ x = -1) ∨ (re k x = 0 ∧ dot k x x = -1) ∨
      (re k x = 2⁻¹ ∧ dot k x x = 0) ∨ (re k x = -2⁻¹ ∧ dot k x x = 0) := by
  constructor
  · intro h
    by_cases hc : 4 * re k x ^ 2 - dot k x x = 1
    · right
      have h0 : 2 * re k x * dot k x x = 0 := by
        have h1 := congrArg (re k) h
        rw [mul_mul_self, hc, one_smul, re_sub, re_smul, re_one, mul_one] at h1
        linear_combination -h1
      rcases mul_eq_zero.mp h0 with ha | hN
      · have ha' := (mul_eq_zero.mp ha).resolve_left h2
        refine Or.inl ⟨ha', ?_⟩
        rw [ha'] at hc
        linear_combination -hc
      · right
        have hf : (2 * re k x - 1) * (2 * re k x + 1) = 0 := by
          rw [hN] at hc
          linear_combination hc
        rcases mul_eq_zero.mp hf with h3 | h3
        · refine Or.inl ⟨?_, hN⟩
          rw [← mul_right_inj' h2, mul_inv_cancel₀ h2]
          linear_combination h3
        · refine Or.inr ⟨?_, hN⟩
          rw [← mul_right_inj' h2, mul_neg, mul_inv_cancel₀ h2]
          linear_combination h3
    · left
      have hx : x = re k x • (1 : Tower F k) := by
        refine eq_re_smul_one_of_smul_eq (c := 2 * re k x - (4 * re k x ^ 2 - dot k x x - 1))
          (d := 2 * re k x * dot k x x) ?_ ?_
        · intro h3
          exact hc (by linear_combination h3)
        · rw [mul_mul_self, sub_eq_iff_eq_add] at h
          have h4 : (4 * re k x ^ 2 - dot k x x - 1) • x =
              (2 * re k x * dot k x x) • (1 : Tower F k) := by
            rw [sub_smul, one_smul, h]
            abel
          rw [← h4]
          congr 1
          ring
      have ha : re k x * (re k x - 1) * (re k x + 1) = 0 := by
        have h5 := h
        rw [hx, smul_one_mul_smul_one, smul_mul_assoc', one_mul, smul_smul] at h5
        have h6 := congrArg (re k) h5
        rw [re_smul, re_smul, re_one] at h6
        linear_combination h6
      rcases mul_eq_zero.mp ha with h7 | h7
      · rcases mul_eq_zero.mp h7 with h8 | h8
        · exact Or.inl (by rw [hx, h8, zero_smul])
        · exact Or.inr (Or.inl (by rw [hx, sub_eq_zero.mp h8, one_smul]))
      · exact Or.inr (Or.inr (by rw [hx, eq_neg_of_add_eq_zero_left h7, neg_smul, one_smul]))
  · rintro ((rfl | rfl | rfl) | ⟨ha, hN⟩ | ⟨ha, hN⟩ | ⟨ha, hN⟩)
    · rw [zero_mul]
    · rw [one_mul, one_mul]
    · rw [neg_mul_neg, one_mul, mul_one]
    · rw [mul_mul_self, ha, hN]
      simp
    · have h4 : (4 : F) * 2⁻¹ ^ 2 = 1 := by
        rw [show (4 : F) = 2 ^ 2 by norm_num, ← mul_pow, mul_inv_cancel₀ h2, one_pow]
      rw [mul_mul_self, ha, hN, sub_zero, h4, mul_zero, zero_smul, one_smul, sub_zero]
    · have h4 : (4 : F) * (-2⁻¹) ^ 2 = 1 := by
        rw [neg_sq, show (4 : F) = 2 ^ 2 by norm_num, ← mul_pow, mul_inv_cancel₀ h2, one_pow]
      rw [mul_mul_self, ha, hN, sub_zero, h4, mul_zero, zero_smul, one_smul, sub_zero]

end Field

section Finite

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [StarRing F]

/-- Over a finite field with `q` elements and `2 ≠ 0` the elements of level `n ≥ 2` with
`re x = a` and `N(x) = b` number `q ^ (2 ^ n - 2) + q ^ (2 ^ (n - 1) - 1) χ(a² - b)`. -/
theorem card_re_norm (h2 : (2 : F) ≠ 0) {n : ℕ} (hn : 2 ≤ n) (a b : F) :
    (Nat.card {x : Tower F n // re n x = a ∧ dot n x x = b} : ℤ) =
      (Fintype.card F : ℤ) ^ (2 ^ n - 2) +
        (Fintype.card F : ℤ) ^ (2 ^ (n - 1) - 1) * quadraticChar F (a ^ 2 - b) := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hp : 0 < 2 ^ m := by positivity
  have hD : 2 ^ (2 + m) = 4 * 2 ^ m := by rw [pow_add]; norm_num
  have hH : 2 ^ (2 + m - 1) = 2 * 2 ^ m := by
    rw [show 2 + m - 1 = m + 1 by omega, pow_succ, mul_comm]
  let S := {i : BitVec (2 + m) // i ≠ 0#(2 + m)}
  have size : Fintype.card S = 2 * (2 * 2 ^ m - 1) + 1 := by
    unfold S
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq,
      Fintype.card_congr BitVec.equivFin.toEquiv, Fintype.card_fin, hD]
    omega
  let coords : Tower F (2 + m) ≃ F × (S → F) :=
    (basis F (2 + m)).equivFun.toEquiv.trans (Equiv.piSplitAt (0#(2 + m)) (fun _ => F))
  have first (x : Tower F (2 + m)) : re (2 + m) x = (coords x).1 := re_eq_repr_zero x
  have norm (x : Tower F (2 + m)) :
      dot (2 + m) x x = (coords x).1 ^ 2 + ∑ i, (1 : F) * (coords x).2 i ^ 2 := by
    rw [dot_eq_sum_repr, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0#(2 + m)))]
    rw [Finset.sum_subtype _ (p := (· ≠ 0#(2 + m))) (fun i => by simp)] <;> try infer_instance
    congr 1
    · exact (sq _).symm
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [one_mul]
      exact (sq _).symm
  let iso : {x : Tower F (2 + m) // re (2 + m) x = a ∧ dot (2 + m) x x = b} ≃
      {f : S → F // ∑ i, (1 : F) * f i ^ 2 = b - a ^ 2} :=
    { toFun := fun x => ⟨(coords x.val).2, by
        have h := x.property
        rw [first, norm] at h
        linear_combination h.2 - ((coords x.val).1 + a) * h.1⟩
      invFun := fun f => ⟨coords.symm (a, f.val), by
        rw [first, norm, coords.apply_symm_apply]
        exact ⟨rfl, by rw [f.property]; ring⟩⟩
      left_inv := fun x => by
        apply Subtype.ext
        apply coords.injective
        rw [coords.apply_symm_apply]
        exact Prod.ext ((first x.val).symm.trans x.property.1).symm rfl
      right_inv := fun f => by
        apply Subtype.ext
        simp }
  have hodd : (-1 : F) ^ (2 * 2 ^ m - 1) = -1 :=
    Odd.neg_one_pow ⟨2 ^ m - 1, by omega⟩
  rw [Nat.card_congr iso, card_diagonal_fiber h2 size _ (fun _ => one_ne_zero), hodd, ← map_mul,
    hD, hH, show 2 * (2 * 2 ^ m - 1) = 4 * 2 ^ m - 2 by omega]
  congr 3
  simp

omit [Fintype F] [DecidableEq F] in
/-- Over a finite field with `2 ≠ 0`, level `n ≥ 2`: the solutions of `x (x x) = x` other than `0`,
`1` and `-1` are three times as many as the idempotents other than `0` and `1`. -/
theorem card_nonscalar_tripotents [Finite F] [TrivialStar F] (h2 : (2 : F) ≠ 0) {n : ℕ}
    (hn : 2 ≤ n) :
    Nat.card {x : Tower F n // x * (x * x) = x ∧ x ≠ 0 ∧ x ≠ 1 ∧ x ≠ -1} =
      3 * Nat.card {x : Tower F n // x * x = x ∧ x ≠ 0 ∧ x ≠ 1} := by
  classical
  let := Fintype.ofFinite F
  have : Finite (Tower F n) := Module.finite_of_finite F
  let := Fintype.ofFinite (Tower F n)
  have key (a b c : F) (hc : c ≠ 0) (h : a ^ 2 - b = c ^ 2) :
      (Finset.univ.filter fun x : Tower F n => re n x = a ∧ dot n x x = b).card =
        Nat.card {x : Tower F n // x * x = x ∧ x ≠ 0 ∧ x ≠ 1} := by
    have h1 := card_re_norm h2 hn a b
    rw [h, quadraticChar_sq_one' hc, mul_one, Nat.card_eq_fintype_card, Fintype.card_subtype] at h1
    rw [card_nontrivial_idempotents_odd h2 n hn, Nat.card_eq_fintype_card]
    exact_mod_cast h1
  have hinv : (2 : F)⁻¹ ≠ 0 := inv_ne_zero h2
  have hsplit : (Finset.univ.filter fun x : Tower F n =>
      x * (x * x) = x ∧ x ≠ 0 ∧ x ≠ 1 ∧ x ≠ -1) =
      (Finset.univ.filter fun x : Tower F n => re n x = 0 ∧ dot n x x = -1) ∪
        ((Finset.univ.filter fun x : Tower F n => re n x = 2⁻¹ ∧ dot n x x = 0) ∪
          (Finset.univ.filter fun x : Tower F n => re n x = -2⁻¹ ∧ dot n x x = 0)) := by
    have hdn : dot n (-1 : Tower F n) (-1) = 1 := by
      rw [dot_neg_left, dot_neg_right, neg_neg, dot_one_right, re_one]
    have hd1 : dot n (1 : Tower F n) 1 = 1 := by rw [dot_one_right, re_one]
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    rw [mul_mul_self_eq_self_iff h2]
    constructor
    · rintro ⟨h | h, h0, h1, h3⟩
      · exact (h.elim h0 fun h => h.elim h1 h3).elim
      · exact h
    · intro h
      refine ⟨Or.inr h, ?_, ?_, ?_⟩
      · rintro rfl
        rw [re_zero, dot_zero_left] at h
        rcases h with h | h | h
        · exact one_ne_zero (neg_eq_zero.mp h.2.symm)
        · exact hinv h.1.symm
        · exact hinv (neg_eq_zero.mp h.1.symm)
      · rintro rfl
        rw [re_one, hd1] at h
        rcases h with h | h | h
        · exact one_ne_zero h.1
        · exact one_ne_zero h.2
        · exact one_ne_zero h.2
      · rintro rfl
        rw [hdn] at h
        rcases h with h | h | h
        · refine h2 ?_
          linear_combination h.2
        · exact one_ne_zero h.2
        · exact one_ne_zero h.2
  have hhalf : (2 : F)⁻¹ ≠ -2⁻¹ := fun h => by
    have h3 : (2 : F) * 2⁻¹ = 0 := by linear_combination h
    exact one_ne_zero ((mul_inv_cancel₀ h2).symm.trans h3)
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hsplit, Finset.card_union_of_disjoint,
    Finset.card_union_of_disjoint, key 0 (-1) 1 one_ne_zero (by ring),
    key 2⁻¹ 0 2⁻¹ hinv (by ring), key (-2⁻¹) 0 2⁻¹ hinv (by ring)]
  · ring
  · rw [Finset.disjoint_filter]
    exact fun x _ h h' => hhalf (h.1.symm.trans h'.1)
  · rw [Finset.disjoint_union_right, Finset.disjoint_filter, Finset.disjoint_filter]
    exact ⟨fun x _ h h' => hinv (h'.1.symm.trans h.1),
      fun x _ h h' => hinv (neg_eq_zero.mp (h'.1.symm.trans h.1))⟩

end Finite

end Tower

end CayleyDickson
