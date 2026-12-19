/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.Ring.Divisibility.Basic

/-!
# First-order lifts and the power rule

Convention. `R` is a commutative ring and `ξ : R` satisfies `ξ ^ 2 = 0`, so
`R` holds first-order jets `z + ξ * y` with value `z` and first-order
coefficient `y`. A second lift of an element `a` is `a - ξ * b`; in the source
the scalar lift of the uniformizer is `p` and its Teichmüller lift is
`[p♭] = p - ξ`, with `ξ = p - [p♭]` generating the kernel of `θ` on
`A_inf`, and the ring is `A_inf[1/p] / (ξ ^ 2)`.

Source: OpenAI, *The Erdős–Mollin–Walsh conjecture and gaps in powerful
progressions* (December 14, 2026), `build/main.tex` lines 461-506 (Concept
`def:first`, the binomial display `p^m=[p^\flat]^m+\xi\,m p^{m-1}` and the
squaring display), and Concept `def:ring` at lines 880-888; the jet product
`x_1x_2=z_1z_2+\xi z_1y_2+\xi y_1z_2+\xi^2 y_1y_2` at line 5505.

The results are ring identities and one divisibility in `R`. They do not
formalize `A_inf`, `θ`, or the injectivity of multiplication by `ξ` on
`ℂ_p`, which the source uses to cancel `ξ` (lines 472-474).
-/

@[expose] public section

namespace FirstOrderLift

variable {R : Type*} [CommRing R]

/-- The product of two jets, before truncation (source line 5505). -/
theorem jet_mul (ξ z₁ y₁ z₂ y₂ : R) :
    (z₁ + ξ * y₁) * (z₂ + ξ * y₂) =
      z₁ * z₂ + ξ * (z₁ * y₂ + y₁ * z₂) + ξ ^ 2 * (y₁ * y₂) := by
  ring

/-- With `ξ ^ 2 = 0` the first-order coefficient of a product obeys the
Leibniz rule: values multiply and coefficients combine as `z₁ y₂ + y₁ z₂`. -/
theorem jet_mul_of_sq_eq_zero {ξ : R} (h : ξ ^ 2 = 0) (z₁ y₁ z₂ y₂ : R) :
    (z₁ + ξ * y₁) * (z₂ + ξ * y₂) = z₁ * z₂ + ξ * (z₁ * y₂ + y₁ * z₂) := by
  rw [jet_mul, h, zero_mul, add_zero]

/-- The power rule for a shifted lift at positive exponents. -/
theorem sub_pow_succ_of_sq_eq_zero {ξ : R} (h : ξ ^ 2 = 0) (a : R) (m : ℕ) :
    (a - ξ) ^ (m + 1) = a ^ (m + 1) - ((m + 1 : ℕ) : R) * a ^ m * ξ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih]
    push_cast
    linear_combination ((m : R) + 1) * a ^ m * h

/-- The power rule `(a - ξ) ^ m = a ^ m - m a ^ (m - 1) ξ` at every exponent. -/
theorem sub_pow_of_sq_eq_zero {ξ : R} (h : ξ ^ 2 = 0) (a : R) (m : ℕ) :
    (a - ξ) ^ m = a ^ m - (m : R) * a ^ (m - 1) * ξ := by
  cases m with
  | zero => simp
  | succ m => simpa using sub_pow_succ_of_sq_eq_zero h a m

/-- The binomial display of the source: with `t = p - ξ` the Teichmüller lift,
`p ^ m = t ^ m + ξ * (m * p ^ (m - 1))`. The first-order coefficient of the
difference of the two lifts of `p ^ m` is `m p ^ (m - 1)`. -/
theorem pow_eq_teichmuller_add {ξ : R} (h : ξ ^ 2 = 0) {p t : R} (ht : t = p - ξ)
    (m : ℕ) : p ^ m = t ^ m + ξ * ((m : R) * p ^ (m - 1)) := by
  rw [ht, sub_pow_of_sq_eq_zero h]
  ring

/-- The squaring display of the source. Suppose `η ^ 2 = p ^ r * c` and that
the lifts `η - ξ b`, `p - ξ` and `c - ξ u` satisfy the same relation. Then the
first-order coefficients satisfy `ξ * (2 η b) = ξ * (r p ^ (r - 1) c + p ^ r u)`.
Cancelling `ξ` needs the injectivity the source proves on `ℂ_p`. -/
theorem square_first_order {ξ : R} (h : ξ ^ 2 = 0) {η p c b u : R} {r : ℕ}
    (hη : η ^ 2 = p ^ r * c)
    (hlift : (η - ξ * b) ^ 2 = (p - ξ) ^ r * (c - ξ * u)) :
    ξ * (2 * η * b) = ξ * ((r : R) * p ^ (r - 1) * c + p ^ r * u) := by
  rw [sub_pow_of_sq_eq_zero h] at hlift
  linear_combination (b ^ 2 - (r : R) * p ^ (r - 1) * u) * h - hlift + hη

/-- The separator, in every commutative ring. Let `p ∤ c` and `r ≥ 1`. The first-order
coefficient `r p ^ (r - 1) c + p ^ r u` is divisible by `p` exactly when
`r ≠ 1`: a factor of multiplicity one leaves a coefficient prime to `p`, a
square or higher power keeps a factor `p` (source line 488: "At
multiplicity two, even the first-order term retains a factor of `p`"). The
source takes `p > 3` prime; the divisibility needs neither hypothesis. -/
theorem dvd_first_order_iff {p c u : R} (hc : ¬ p ∣ c) {r : ℕ} (hr : 0 < r) :
    p ∣ (r : R) * p ^ (r - 1) * c + p ^ r * u ↔ r ≠ 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  rcases k with _ | k
  · simp only [zero_add, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, pow_one,
      ne_eq, not_true_eq_false, iff_false]
    intro hd
    exact hc ((dvd_add_left (dvd_mul_right _ u)).mp hd)
  · simp only [Nat.add_sub_cancel, ne_eq, Nat.add_eq_right, Nat.add_one_ne_zero,
      not_false_eq_true, iff_true]
    exact dvd_add (Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self _ (Nat.succ_ne_zero k)) _) _)
      (Dvd.dvd.mul_right (dvd_pow_self _ (by omega)) _)

end FirstOrderLift
