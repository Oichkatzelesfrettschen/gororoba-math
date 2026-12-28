/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.ParameterTower
public import GororobaMath.CayleyDickson.SquareZero

/-!
# Laws of the tower with doubling parameters

Convention: `ParamTower γ k` is the tower of `GororobaMath.CayleyDickson.ParameterTower` over a
commutative ring `R` whose star is the identity, with the product
`(a, b) (c, d) = (a c + γ k • (star d b), d a + b star c)` from level `k` to level `k + 1`. The
parameters are arbitrary elements of `R` unless a statement restricts them.

## Main results

* `ParamTower.mul_assoc_two`: level 2 is associative, `level2_associative` of the functor
  `SplitTower` in `rocq/quantum/SplitDoublingTower.v`.
* `ParamTower.star_mul_mul_of_assoc`: the double of an associative level satisfies
  `star x * (x * y) = N(x) • y`.
* `ParamTower.mul_mul_self_left_three`, `ParamTower.mul_mul_self_right_three`: level 3 is
  alternative, `level3_left_alternative` and `level3_right_alternative` of the same functor.
* `ParamTower.exists_mul_eq_zero`: over a nontrivial ring, a parameter `γ j` that is a square gives
  every level `k > j` nonzero `a`, `b` with `a * b = 0` and `b * a = 0`. The parameter `1` at levels
  2 and 3 is `level2_split_zero_divisor` and `level3_split_zero_divisor` of the same functor, and
  `ParamTower.not_forall_injective_mul` is `level2_not_division` and `level3_not_division`.
* `ParamTower.mul_self_eq_zero_iff`, `ParamTower.mul_self_eq_self_iff`: over a ring without zero
  divisors, the square-zero elements (with `2 ≠ 0`) and the idempotents through `re` and the norm.
-/

@[expose] public section

namespace CayleyDickson

namespace ParamTower

universe u

variable {R : Type u} [CommRing R] [StarRing R] [TrivialStar R] {γ : ℕ → R} {k : ℕ}

/-! ### Level 2 -/

/-- The element `(a, b)` of level 1. -/
def ofPair (a b : R) : ParamTower γ 1 := mk (k := 0) a b

omit [CommRing R] [StarRing R] [TrivialStar R] in
theorem exists_ofPair (x : ParamTower γ 1) : ∃ a b : R, x = ofPair a b := exists_mk x

omit [CommRing R] [StarRing R] [TrivialStar R] in
theorem ofPair_inj {a b c d : R} :
    (ofPair a b : ParamTower γ 1) = ofPair c d ↔ a = c ∧ b = d := mk_inj

theorem ofPair_mul (a b c d : R) :
    (ofPair a b : ParamTower γ 1) * ofPair c d =
      ofPair (a * c + γ 0 * (d * b)) (d * a + b * c) := by
  change ofPair (a * c + γ 0 * (star d * b)) (d * a + b * star c) = _
  rw [star_trivial, star_trivial]

theorem ofPair_star (a b : R) : star (ofPair a b : ParamTower γ 1) = ofPair a (-b) := by
  change ofPair (star a) (-b) = _
  rw [star_trivial]

omit [TrivialStar R] in
theorem ofPair_add (a b c d : R) :
    (ofPair a b : ParamTower γ 1) + ofPair c d = ofPair (a + c) (b + d) := rfl

omit [TrivialStar R] in
theorem ofPair_smul (r a b : R) :
    r • (ofPair a b : ParamTower γ 1) = ofPair (r * a) (r * b) := rfl

/-- The product of level 2 is associative at every parameter vector. -/
theorem mul_assoc_two (x y z : ParamTower γ 2) : x * y * z = x * (y * z) := by
  obtain ⟨p, q, rfl⟩ := exists_mk x
  obtain ⟨p', q', rfl⟩ := exists_mk y
  obtain ⟨p'', q'', rfl⟩ := exists_mk z
  obtain ⟨a0, a1, rfl⟩ := exists_ofPair p
  obtain ⟨a2, a3, rfl⟩ := exists_ofPair q
  obtain ⟨b0, b1, rfl⟩ := exists_ofPair p'
  obtain ⟨b2, b3, rfl⟩ := exists_ofPair q'
  obtain ⟨c0, c1, rfl⟩ := exists_ofPair p''
  obtain ⟨c2, c3, rfl⟩ := exists_ofPair q''
  simp only [mk_mul_mk, ofPair_star, ofPair_mul, ofPair_smul, ofPair_add, mk_inj, ofPair_inj]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> ring

/-! ### Level 3 -/

/-- If level `k` is associative, then `star x * (x * y) = N(x) • y` at level `k + 1`. -/
theorem star_mul_mul_of_assoc (h : ∀ x y z : ParamTower γ k, x * y * z = x * (y * z))
    (x y : ParamTower γ (k + 1)) : star x * (x * y) = normSq x • y := by
  obtain ⟨a, b, rfl⟩ := exists_mk x
  obtain ⟨c, d, rfl⟩ := exists_mk y
  have h1 : star a * (a * c) = normSq a • c := by
    rw [← h, (mul_star_eq_normSq a).2, smul_mul_assoc, one_mul]
  have h2 : c * star b * b = normSq b • c := by
    rw [h, (mul_star_eq_normSq b).2, mul_smul_comm, mul_one]
  have h3 : d * a * star a = normSq a • d := by
    rw [h, (mul_star_eq_normSq a).1, mul_smul_comm, mul_one]
  have h4 : b * (star b * d) = normSq b • d := by
    rw [← h, (mul_star_eq_normSq b).1, smul_mul_assoc, one_mul]
  rw [star_mk, mk_mul_mk, mk_mul_mk, normSq_mk, smul_mk, mk_inj]
  simp only [star_add, star_mul, star_smul', star_star, mul_add, add_mul, mul_neg, neg_mul,
    mul_smul_comm, smul_add, smul_neg, h1, h2, h3, h4, h (star a) (star d) b, h b (star c),
    sub_smul, mul_smul]
  constructor <;> abel

/-- If level `k` is associative, then level `k + 1` is left alternative. -/
theorem mul_mul_self_left_of_assoc (h : ∀ x y z : ParamTower γ k, x * y * z = x * (y * z))
    (x y : ParamTower γ (k + 1)) : x * (x * y) = x * x * y := by
  have hs := star_mul_mul_of_assoc h x y
  rw [star_eq_smul_one_sub, sub_mul, smul_mul_assoc, one_mul, sub_eq_iff_eq_add] at hs
  rw [mul_self_eq_smul_sub, sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul, hs]
  abel

/-- If level `k` is associative, then level `k + 1` is right alternative. -/
theorem mul_mul_self_right_of_assoc (h : ∀ x y z : ParamTower γ k, x * y * z = x * (y * z))
    (x y : ParamTower γ (k + 1)) : y * x * x = y * (x * x) := by
  apply star_injective
  simp only [star_mul]
  exact mul_mul_self_left_of_assoc h (star x) (star y)

/-- Level 3 is left alternative at every parameter vector. -/
theorem mul_mul_self_left_three (x y : ParamTower γ 3) : x * (x * y) = x * x * y :=
  mul_mul_self_left_of_assoc mul_assoc_two x y

/-- Level 3 is right alternative at every parameter vector. -/
theorem mul_mul_self_right_three (x y : ParamTower γ 3) : y * x * x = y * (x * x) :=
  mul_mul_self_right_of_assoc mul_assoc_two x y

/-! ### Zero divisors at a square parameter -/

section Nontrivial

variable [Nontrivial R]

omit [TrivialStar R] in
theorem one_ne_zero' : (1 : ParamTower γ k) ≠ 0 := fun h => by
  have h1 := congrArg re h
  rw [re_one, map_zero] at h1
  exact one_ne_zero h1

/-- If `γ j = u * u` and `j < k`, then level `k` has nonzero `a`, `b` with `a * b = 0` and
`b * a = 0`: at level `j + 1` the pair is `(u, 1)`, `(u, -1)`, and the first half carries it upward.
-/
theorem exists_mul_eq_zero {j : ℕ} {u : R} (hu : γ j = u * u) : ∀ {k : ℕ}, j < k →
    ∃ a b : ParamTower γ k, a ≠ 0 ∧ b ≠ 0 ∧ a * b = 0 ∧ b * a = 0
  | k + 1, hj => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hlt | rfl
    · obtain ⟨a, b, ha, hb, hab, hba⟩ := exists_mul_eq_zero hu hlt
      refine ⟨mk a 0, mk b 0, fun h => ha (mk_inj.1 h).1, fun h => hb (mk_inj.1 h).1, ?_, ?_⟩
      · rw [mk_mul_mk, hab, star_zero, zero_mul, zero_mul, zero_mul, smul_zero, add_zero]
        rfl
      · rw [mk_mul_mk, hba, star_zero, zero_mul, zero_mul, zero_mul, smul_zero, add_zero]
        rfl
    · have h1 : (u • (1 : ParamTower γ j)) * (u • (1 : ParamTower γ j)) =
          γ j • (1 : ParamTower γ j) := by
        rw [smul_mul_assoc, one_mul, smul_smul, hu]
      refine ⟨mk (u • 1) 1, mk (u • 1) (-1), fun h => one_ne_zero' (mk_inj.1 h).2,
        fun h => one_ne_zero' (neg_eq_zero.1 (mk_inj.1 h).2), ?_, ?_⟩
      · rw [mk_mul_mk, h1, star_neg, star_one, star_smul', star_one, mul_one, one_mul, neg_mul,
          one_mul, smul_neg, add_neg_cancel, neg_add_cancel]
        rfl
      · rw [mk_mul_mk, h1, star_one, star_smul', star_one, one_mul, one_mul, neg_mul,
          one_mul, smul_neg, add_neg_cancel, add_neg_cancel]
        rfl

/-- With a square parameter `γ j`, `j < k`, neither left nor right multiplication by every nonzero
element of level `k` is injective, so the level is not a division algebra. -/
theorem not_forall_injective_mul {j : ℕ} {u : R} (hu : γ j = u * u) (hj : j < k) :
    (¬ ∀ a : ParamTower γ k, a ≠ 0 → Function.Injective fun x => a * x) ∧
      ¬ ∀ a : ParamTower γ k, a ≠ 0 → Function.Injective fun x => x * a := by
  obtain ⟨a, b, ha, hb, hab, hba⟩ := exists_mul_eq_zero hu hj
  exact ⟨fun h => hb (h a ha (hab.trans (mul_zero a).symm)),
    fun h => hb (h a ha (hba.trans (zero_mul a).symm))⟩

end Nontrivial

/-! ### Square-zero elements and idempotents -/

theorem smul_one_mul_smul_one (a : R) :
    a • (1 : ParamTower γ k) * a • (1 : ParamTower γ k) = (a * a) • (1 : ParamTower γ k) := by
  rw [smul_mul_assoc, one_mul, smul_smul]

/-- The coordinate of `1` in `x * x`. -/
theorem re_mul_self (x : ParamTower γ k) : re (x * x) = 2 * re x * re x - normSq x := by
  rw [mul_self_eq_smul_sub, map_sub, map_smul, map_smul, re_one, smul_eq_mul, smul_eq_mul, mul_one]

variable [NoZeroDivisors R]

/-- Over a ring without zero divisors and with `2 ≠ 0`, `x * x = 0` exactly when `re x = 0` and
`N(x) = 0`, at every parameter vector. -/
theorem mul_self_eq_zero_iff (h2 : (2 : R) ≠ 0) (x : ParamTower γ k) :
    x * x = 0 ↔ re x = 0 ∧ normSq x = 0 := by
  refine ⟨fun h => ?_, fun ⟨h1, h2'⟩ => ?_⟩
  · have hre := re_mul_self x
    rw [h, map_zero] at hre
    have ha : re x = 0 := by
      by_contra ha
      have hlin : (2 * re x - 0) • x = normSq x • (1 : ParamTower γ k) := by
        have hq := mul_self_eq_smul_sub x
        rw [h, eq_comm, sub_eq_zero] at hq
        rw [sub_zero, hq]
      have hx : x = re x • (1 : ParamTower γ k) :=
        Tower.eq_re_smul_one_of_smul_eq (k := k) (x := x)
          (by rw [sub_zero]; exact mul_ne_zero h2 ha) hlin
      have hsq : x * x = (re x * re x) • (1 : ParamTower γ k) := by
        conv_lhs => rw [hx]
        exact smul_one_mul_smul_one _
      have h3 := congrArg re (hsq.symm.trans h)
      rw [map_smul, re_one, smul_eq_mul, mul_one, map_zero] at h3
      exact ha (mul_self_eq_zero.mp h3)
    refine ⟨ha, ?_⟩
    rw [ha] at hre
    linear_combination hre
  · rw [mul_self_eq_smul_sub, h1, h2', mul_zero, zero_smul, zero_smul, sub_zero]

/-- Over a ring without zero divisors, `x * x = x` exactly when `x` is `0` or `1`, or `2 re x = 1`
and `N(x) = 0`, at every parameter vector. -/
theorem mul_self_eq_self_iff (x : ParamTower γ k) :
    x * x = x ↔ x = 0 ∨ x = 1 ∨ (2 * re x = 1 ∧ normSq x = 0) := by
  refine ⟨fun h => ?_, ?_⟩
  · have hlin : (2 * re x - 1) • x = normSq x • (1 : ParamTower γ k) := by
      have hq := mul_self_eq_smul_sub x
      rw [h, eq_sub_iff_add_eq] at hq
      rw [sub_smul, one_smul, ← hq]
      abel
    by_cases hc : 2 * re x - 1 = 0
    · rw [hc, zero_smul] at hlin
      have hd := congrArg re hlin
      rw [map_zero, map_smul, re_one, smul_eq_mul, mul_one] at hd
      exact Or.inr (Or.inr ⟨by linear_combination hc, hd.symm⟩)
    · have hx : x = re x • (1 : ParamTower γ k) :=
        Tower.eq_re_smul_one_of_smul_eq (k := k) (x := x) hc hlin
      have hsq : x * x = (re x * re x) • (1 : ParamTower γ k) := by
        conv_lhs => rw [hx]
        exact smul_one_mul_smul_one _
      have h3 := congrArg re (hsq.symm.trans h)
      rw [map_smul, re_one, smul_eq_mul, mul_one] at h3
      have h4 : re x * (re x - 1) = 0 := by linear_combination h3
      rcases mul_eq_zero.mp h4 with h0 | h0
      · left
        rw [hx, h0, zero_smul]
      · right; left
        rw [hx, sub_eq_zero.mp h0, one_smul]
  · rintro (h | h | ⟨ha, hd⟩)
    · rw [h, mul_zero]
    · rw [h, mul_one]
    · rw [mul_self_eq_smul_sub, ha, hd, one_smul, zero_smul, sub_zero]

end ParamTower

end CayleyDickson
