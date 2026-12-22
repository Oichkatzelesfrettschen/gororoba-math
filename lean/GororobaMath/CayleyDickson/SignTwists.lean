/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.SignBent
public import Mathlib.Tactic.IntervalCases

/-!
# Sign twists of the Cayley-Dickson sign table

The sign of `e p * e q` in the tower of level `k` is `(-1)^(negSign k p q)`, with `D = 2^k` units.
This file counts the index pairs on which that bit differs from a simpler one, and compares the
mean basis associator sign with the uniform weight of the basis triples.

A linear triple twist is the bit `σ + a·p + b·q + c·(p ^^^ q)` over `F_2`: a global sign and one
character on each of the two factors and on the product index. A row twist is one bit `ε r` for each
row `r` of the translate table, whose entry at column `p` is the sign of `e p * e (r ^^^ p)`.

## Main results

* `Tower.two_mul_card_linearTwist_ne`: twice the mismatch count of a linear triple twist is
  `4^k - (-1)^σ * signWalsh k (a ^^^ c) (b ^^^ c)`.
* `Tower.two_mul_card_linearTwist_ne_eq_or`: the count is `D (D - 1) / 2` or `D (D + 1) / 2`, by
  bentness (`Tower.signWalsh_values`).
* `Tower.two_mul_card_linearTwist_zero`: the zero twist attains `D (D - 1) / 2`, so that is the
  minimum over all linear triple twists.
* `Tower.le_two_mul_card_rowTwist_ne`, `Tower.two_mul_card_rowTwist_diag`: for `k ≥ 1` the least
  mismatch count of a row twist is `(D^2 - 3 D + 4) / 2`, attained by negating row `0` alone. The
  count is a minimum over row twists; it states nothing about the number of multiplications a
  product schedule needs.
* `Tower.sq_sum_assocPhase_lt_pow_three`: `S^2 < D^3` strictly for `n ≥ 10`.
* `Tower.pow_three_lt_sq_sum_assocPhase_iff`: with `n = k + 1` doublings, `D = 2^n` and `S` the
  sum of the `D^3` basis associator signs, `D^3 < S^2` holds exactly when `n ≤ 9`. Dividing by
  `D^6`, the squared mean sign `(S / D^3)^2` exceeds the uniform weight `1 / D^3` up to nine
  doublings and falls below it from the tenth on.
-/

@[expose] public section

namespace CayleyDickson

namespace Tower

open Finset

/-- Two Boolean functions differ on half of the number of points minus their sign correlation. -/
private theorem two_mul_card_ne_eq_sub_sum {α : Type*} [Fintype α] (f g : α → Bool) :
    2 * ((univ.filter fun t => f t ≠ g t).card : ℤ) =
      Fintype.card α - ∑ t, intSign (f t) * intSign (g t) := by
  have h : ∀ t, intSign (f t) * intSign (g t) = 1 - 2 * (if f t ≠ g t then 1 else 0) := by
    intro t
    cases f t <;> cases g t <;> rfl
  simp only [h, sum_sub_distrib, ← mul_sum, sum_boole, sum_const, card_univ, nsmul_eq_mul, mul_one]
  ring

private theorem card_bitVec_prod (k : ℕ) :
    (Fintype.card (BitVec k × BitVec k) : ℤ) = 4 ^ k := by
  rw [Fintype.card_prod, card_bitVec]
  push_cast
  rw [← mul_pow]
  norm_num

/-- The mismatch count of a linear triple twist through the Walsh transform of the sign table. -/
theorem two_mul_card_linearTwist_ne (k : ℕ) (σ : Bool) (a b c : BitVec k) :
    2 * ((univ.filter fun t : BitVec k × BitVec k => negSign k t.1 t.2 ≠
        (σ ^^ (parity k a t.1 ^^ parity k b t.2 ^^ parity k c (t.1 ^^^ t.2)))).card : ℤ) =
      4 ^ k - intSign σ * signWalsh k (a ^^^ c) (b ^^^ c) := by
  have hs : ∑ t : BitVec k × BitVec k, intSign (negSign k t.1 t.2) *
        intSign (σ ^^ (parity k a t.1 ^^ parity k b t.2 ^^ parity k c (t.1 ^^^ t.2))) =
      intSign σ * signWalsh k (a ^^^ c) (b ^^^ c) := by
    rw [signWalsh, Fintype.sum_prod_type, mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun q _ => ?_
    simp only [parity_xor_left, parity_xor_right, intSign_xor]
    ring
  rw [two_mul_card_ne_eq_sub_sum, card_bitVec_prod, hs]

/-- A linear triple twist differs from the sign table on `D (D - 1) / 2` or `D (D + 1) / 2` of the
`D^2` index pairs. -/
theorem two_mul_card_linearTwist_ne_eq_or (k : ℕ) (σ : Bool) (a b c : BitVec k) :
    2 * ((univ.filter fun t : BitVec k × BitVec k => negSign k t.1 t.2 ≠
          (σ ^^ (parity k a t.1 ^^ parity k b t.2 ^^ parity k c (t.1 ^^^ t.2)))).card : ℤ) =
        4 ^ k - 2 ^ k ∨
      2 * ((univ.filter fun t : BitVec k × BitVec k => negSign k t.1 t.2 ≠
          (σ ^^ (parity k a t.1 ^^ parity k b t.2 ^^ parity k c (t.1 ^^^ t.2)))).card : ℤ) =
        4 ^ k + 2 ^ k := by
  rw [two_mul_card_linearTwist_ne]
  rcases (signWalsh_values k).2.2 (a ^^^ c) (b ^^^ c) with h | h <;> rw [h] <;> cases σ <;>
    simp only [intSign_false, intSign_true] <;>
    first
      | exact Or.inl (by linarith)
      | exact Or.inr (by linarith)

/-- The zero twist differs from the sign table on `D (D - 1) / 2` index pairs: the number of
negative signs. -/
theorem two_mul_card_linearTwist_zero (k : ℕ) :
    2 * ((univ.filter fun t : BitVec k × BitVec k => negSign k t.1 t.2 ≠
        (false ^^ (parity k 0#k t.1 ^^ parity k 0#k t.2 ^^ parity k 0#k (t.1 ^^^ t.2)))).card : ℤ) =
      4 ^ k - 2 ^ k := by
  rw [two_mul_card_linearTwist_ne k false 0#k 0#k 0#k, BitVec.xor_self, (signWalsh_values k).1,
    intSign_false, one_mul]

/-- The mismatch count of a row twist through the row sums of the translate table. -/
theorem two_mul_card_rowTwist_ne (k : ℕ) (ε : BitVec k → Bool) :
    2 * ((univ.filter fun t : BitVec k × BitVec k =>
        negSign k t.2 (t.1 ^^^ t.2) ≠ ε t.1).card : ℤ) =
      4 ^ k - ∑ r, intSign (ε r) * rowSum k r := by
  rw [two_mul_card_ne_eq_sub_sum, card_bitVec_prod, Fintype.sum_prod_type]
  congr 1
  refine sum_congr rfl fun r _ => ?_
  rw [rowSum, mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [sign_eq_intSign, mul_comm]

/-- Every row twist misses at least `(D^2 - 3 D + 4) / 2` entries. -/
theorem le_two_mul_card_rowTwist_ne (k : ℕ) (hk : 1 ≤ k) (ε : BitVec k → Bool) :
    4 ^ k - 3 * 2 ^ k + 4 ≤ 2 * ((univ.filter fun t : BitVec k × BitVec k =>
      negSign k t.2 (t.1 ^^^ t.2) ≠ ε t.1).card : ℤ) := by
  have hle : ∑ r, intSign (ε r) * rowSum k r ≤ ∑ r, |rowSum k r| := by
    refine sum_le_sum fun r _ => ?_
    cases ε r
    · rw [intSign_false, one_mul]
      exact le_abs_self _
    · rw [intSign_true, neg_one_mul]
      exact neg_le_abs _
  rw [sum_abs_rowSum k hk] at hle
  rw [two_mul_card_rowTwist_ne]
  linarith

/-- Negating row `0` alone attains `(D^2 - 3 D + 4) / 2` mismatches. -/
theorem two_mul_card_rowTwist_diag (k : ℕ) (hk : 1 ≤ k) :
    2 * ((univ.filter fun t : BitVec k × BitVec k =>
        negSign k t.2 (t.1 ^^^ t.2) ≠ decide (t.1 = 0#k)).card : ℤ) =
      4 ^ k - 3 * 2 ^ k + 4 := by
  have h2 : (2 : ℤ) ≤ 2 ^ k := by
    calc (2 : ℤ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
  have heq : ∑ r : BitVec k, intSign (decide (r = 0#k)) * rowSum k r = ∑ r, |rowSum k r| := by
    refine sum_congr rfl fun r _ => ?_
    by_cases h : r = 0#k
    · subst h
      rw [decide_eq_true rfl, intSign_true, neg_one_mul, rowSum_zero,
        abs_of_nonpos (by linarith)]
    · rw [decide_eq_false h, intSign_false, one_mul, rowSum_of_ne k r h]
      norm_num
  rw [two_mul_card_rowTwist_ne k (fun r => decide (r = 0#k)), heq, sum_abs_rowSum k hk]
  ring

/-- The squared mean basis associator sign at `n = k + 1` doublings exceeds `1 / D^3`, with
`D = 2^n`, exactly for `n ≤ 9`; the inequality is stated with denominators cleared. -/
theorem pow_three_lt_sq_sum_assocPhase_iff (k : ℕ) :
    ((2 : ℤ) ^ (k + 1)) ^ 3 <
        (∑ t : BitVec (k + 1) × BitVec (k + 1) × BitVec (k + 1),
          intSign (assocPhase t.1 t.2.1 t.2.2)) ^ 2 ↔
      k + 1 ≤ 9 := by
  rw [sum_intSign_assocPhase]
  constructor
  · intro h
    by_contra hk
    have hD : (1024 : ℤ) ≤ 2 ^ (k + 1) := by
      calc (1024 : ℤ) = 2 ^ 10 := by norm_num
        _ ≤ 2 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    generalize (2 : ℤ) ^ (k + 1) = D at h hD
    nlinarith [mul_nonneg (sq_nonneg D) (by linarith : (0 : ℤ) ≤ D - 784)]
  · intro hk
    have hk8 : k ≤ 8 := by omega
    interval_cases k <;> norm_num

/-- From the tenth doubling on, the squared mean basis associator sign is strictly below
`1 / D^3`. -/
theorem sq_sum_assocPhase_lt_pow_three (k : ℕ) (hk : 9 ≤ k) :
    (∑ t : BitVec (k + 1) × BitVec (k + 1) × BitVec (k + 1),
        intSign (assocPhase t.1 t.2.1 t.2.2)) ^ 2 < ((2 : ℤ) ^ (k + 1)) ^ 3 := by
  rw [sum_intSign_assocPhase]
  have hD : (1024 : ℤ) ≤ 2 ^ (k + 1) := by
    calc (1024 : ℤ) = 2 ^ 10 := by norm_num
      _ ≤ 2 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  generalize (2 : ℤ) ^ (k + 1) = D at hD ⊢
  nlinarith [mul_nonneg (sq_nonneg D) (by linarith : (0 : ℤ) ≤ D - 784)]

end Tower

end CayleyDickson
