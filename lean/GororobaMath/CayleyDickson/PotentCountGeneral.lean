/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.PotentCounts

/-!
# The number of solutions of `x ^ m = x` over a finite field

Convention: `Tower F n` is the `n`-fold Cayley-Dickson double of `F` with the identity as star, and
powers are the left powers `Tower.leftPow`. The solutions split into the multiples `c • 1` with
`c ^ m = c` and the elements outside the multiples of `1`, which `Tower.leftPow_eq_self_iff_dvd`
sorts by the pair `(re x, N(x))`.

## Main results

* `Tower.card_nonscalar_re_norm`: the elements outside the multiples of `1` with `re x = a` and
  `N(x) = b`.
* `Tower.card_leftPow_eq_self`: the number of `x` with `x ^ m = x`, for every `m`.
-/

@[expose] public section

namespace CayleyDickson

namespace Tower

open Polynomial

section Scalar

variable {R : Type*} [CommRing R] [StarRing R] [TrivialStar R] {k : ℕ}

/-- The left powers of a multiple of `1` are the powers of its coefficient. -/
theorem leftPow_smul_one (c : R) (m : ℕ) :
    leftPow (c • (1 : Tower R k)) m = c ^ m • (1 : Tower R k) := by
  induction m with
  | zero => rw [leftPow, pow_zero, one_smul]
  | succ m ih => rw [leftPow, ih, smul_mul_assoc', one_mul, smul_smul, pow_succ']

omit [TrivialStar R] in
/-- The norm of a multiple of `1` is the square of its coefficient. -/
theorem dot_smul_one_self (c : R) :
    dot k (c • (1 : Tower R k)) (c • (1 : Tower R k)) = c ^ 2 := by
  rw [dot_smul_left, dot_smul_right, dot_one_right, re_one, mul_one, sq]

end Scalar

section Finite

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [StarRing F] [TrivialStar F]

omit [TrivialStar F] in
/-- Over a finite field with `q` elements and `2 ≠ 0`, at level `n ≥ 2`, the elements outside the
multiples of `1` with `re x = a` and `N(x) = b` number
`q ^ (2 ^ n - 2) + q ^ (2 ^ (n - 1) - 1) χ(a² - b)`, less one when `a² = b`. -/
theorem card_nonscalar_re_norm (h2 : (2 : F) ≠ 0) {n : ℕ} (hn : 2 ≤ n) (a b : F) :
    (Nat.card {x : Tower F n // (re n x = a ∧ dot n x x = b) ∧
        ∀ c : F, x ≠ c • (1 : Tower F n)} : ℤ) =
      (Fintype.card F : ℤ) ^ (2 ^ n - 2) +
        (Fintype.card F : ℤ) ^ (2 ^ (n - 1) - 1) * quadraticChar F (a ^ 2 - b) -
          if a ^ 2 = b then 1 else 0 := by
  classical
  have : Finite (Tower F n) := Module.finite_of_finite F
  let := Fintype.ofFinite (Tower F n)
  rw [← card_re_norm h2 hn a b, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Fintype.card_subtype]
  have hs : ((Finset.univ.filter fun x : Tower F n => re n x = a ∧ dot n x x = b).filter
      fun x => ¬ ∀ c : F, x ≠ c • (1 : Tower F n)) =
      if a ^ 2 = b then {a • (1 : Tower F n)} else ∅ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not]
    constructor
    · rintro ⟨⟨ha, hb⟩, c, rfl⟩
      rw [re_smul, re_one, mul_one] at ha
      rw [dot_smul_one_self, ha] at hb
      rw [ite_eq_left hb, ha, Finset.mem_singleton]
    · intro hx
      split_ifs at hx with hab
      · rw [Finset.mem_singleton] at hx
        subst hx
        exact ⟨⟨by rw [re_smul, re_one, mul_one], by rw [dot_smul_one_self, hab]⟩, a, rfl⟩
      · exact absurd hx (Finset.notMem_empty x)
  have h := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun x : Tower F n => re n x = a ∧ dot n x x = b)
    (fun x => ∀ c : F, x ≠ c • (1 : Tower F n))
  rw [hs, Finset.filter_filter] at h
  rw [← h]
  split_ifs <;> simp

open scoped Classical in
/-- Over a finite field with `q` elements and `2 ≠ 0`, at level `n ≥ 2` and for every `m`, the
solutions of `x ^ m = x` are counted by the solutions in `F` and, for each pair `(a, b)` with
`X² - 2 a X + b` dividing `X ^ m - X`, by the elements outside the multiples of `1` with
`re x = a` and `N(x) = b` (`Tower.card_nonscalar_re_norm`). -/
theorem card_leftPow_eq_self (h2 : (2 : F) ≠ 0) {n : ℕ} (hn : 2 ≤ n) (m : ℕ) :
    (Nat.card {x : Tower F n // leftPow x m = x} : ℤ) =
      (Nat.card {c : F // c ^ m = c} : ℤ) +
        ∑ p : F × F with (X ^ 2 - C (2 * p.1) * X + C p.2 : F[X]) ∣ X ^ m - X,
          ((Fintype.card F : ℤ) ^ (2 ^ n - 2) +
            (Fintype.card F : ℤ) ^ (2 ^ (n - 1) - 1) * quadraticChar F (p.1 ^ 2 - p.2) -
              if p.1 ^ 2 = p.2 then 1 else 0) := by
  have : Finite (Tower F n) := Module.finite_of_finite F
  let := Fintype.ofFinite (Tower F n)
  have hinj : Function.Injective fun c : F => c • (1 : Tower F n) := fun c d h => by
    have h1 := congrArg (re n) h
    simpa only [re_smul, re_one, mul_one] using h1
  have hs : ((Finset.univ.filter fun x : Tower F n => leftPow x m = x).filter
      fun x => ¬ ∀ c : F, x ≠ c • (1 : Tower F n)) =
      (Finset.univ.filter fun c : F => c ^ m = c).image fun c => c • (1 : Tower F n) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not,
      Finset.mem_image]
    constructor
    · rintro ⟨hx, c, rfl⟩
      rw [leftPow_smul_one] at hx
      exact ⟨c, hinj hx, rfl⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨by rw [leftPow_smul_one, hc], c, rfl⟩
  have hf := Finset.card_eq_sum_card_fiberwise (f := fun x : Tower F n => (re n x, dot n x x))
    (s := Finset.univ.filter fun x : Tower F n =>
      leftPow x m = x ∧ ∀ c : F, x ≠ c • (1 : Tower F n))
    (t := Finset.univ.filter fun p : F × F =>
      (X ^ 2 - C (2 * p.1) * X + C p.2 : F[X]) ∣ X ^ m - X) (by
      intro x hx
      have hx' := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (leftPow_eq_self_iff_dvd hx'.2 m).mp hx'.1⟩))
  have h := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun x : Tower F n => leftPow x m = x)
    (fun x => ∀ c : F, x ≠ c • (1 : Tower F n))
  rw [hs, Finset.card_image_of_injective _ hinj, Finset.filter_filter, hf] at h
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Fintype.card_subtype, ← h, Nat.cast_add, Nat.cast_sum, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← card_nonscalar_re_norm h2 hn p.1 p.2, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 2
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff]
  constructor
  · rintro ⟨⟨_, hx⟩, hab⟩
    exact ⟨hab, hx⟩
  · rintro ⟨hab, hx⟩
    refine ⟨⟨(leftPow_eq_self_iff_dvd hx m).mpr ?_, hx⟩, hab⟩
    rw [quad, hab.1, hab.2]
    exact (Finset.mem_filter.mp hp).2

end Finite

end Tower

end CayleyDickson
