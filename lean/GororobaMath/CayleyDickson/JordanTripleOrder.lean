/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.JordanTripleIdentity
public import GororobaMath.CayleyDickson.RingTowerI

/-!
# A nonalternative subalgebra of the sedenions with the Jordan triple identity

Convention: `tripleProduct x y z = x * star y * z + z * star y * x`, and `JordanTripleOn S` is the
Jordan triple identity for arguments in `S` (`GororobaMath.CayleyDickson.JordanTripleIdentity`).
`R` is a commutative ring whose star is the identity, with `i * i = -1`.

Write `v a b c d` for `a (e 0 + i e 1) + b (e 10 - i e 11) + c (e 12 - i e 13) + d (e 6 - i e 7)` in
`Tower R 4`. These elements form a subalgebra whose product is
`v a b c d * v a' b' c' d' = 2 v (a a') (a b') (a c') (a d' + c b' - b c')`. It satisfies the Jordan
triple identity, and its product is alternative exactly when `4 = 0`. The order hypothesis of
`Tower.jordanTripleOn_iff_isAlternative` therefore excludes a square root of `-1` for a reason.

## Main results

* `Tower.jordanTripleOn_nullSubalgebra`: the identity on the subalgebra.
* `Tower.isAlternative_nullSubalgebra_iff`: its product is alternative exactly when `4 = 0`.
* `Tower.exists_jordanTripleOn_not_isAlternative`: when `4 ≠ 0` its product is not alternative.
* `Tower.zmod5_exists_jordanTripleOn_not_isAlternative`: the case `ZMod 5`, `i = 2`.
-/

@[expose] public section

namespace CayleyDickson

namespace Tower

universe u

variable {R : Type u} [CommRing R] [StarRing R] (i : R)

/-- `a (e 0 + i e 1) + b (e 10 - i e 11) + c (e 12 - i e 13) + d (e 6 - i e 7)` in `Tower R 4`. -/
def nullVec (a b c d : R) : Tower R 4 :=
  mk (mk (mk (ofPair a (i * a)) (ofPair 0 0)) (mk (ofPair 0 0) (ofPair d (-(i * d)))))
    (mk (mk (ofPair 0 0) (ofPair b (-(i * b)))) (mk (ofPair c (-(i * c))) (ofPair 0 0)))

omit [StarRing R] in
theorem nullVec_inj {a b c d a' b' c' d' : R} :
    nullVec i a b c d = nullVec i a' b' c' d' ↔ a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  simp only [nullVec, mk_inj, ofPair_inj]
  constructor
  · rintro ⟨⟨⟨⟨ha, _⟩, _⟩, _, hd, _⟩, ⟨_, hb, _⟩, ⟨hc, _⟩, _⟩
    exact ⟨ha, hb, hc, hd⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    simp only [and_self]

theorem nullVec_add (a b c d a' b' c' d' : R) :
    nullVec i a b c d + nullVec i a' b' c' d' =
      nullVec i (a + a') (b + b') (c + c') (d + d') := by
  simp only [nullVec, mk_add_mk, ofPair_add, mk_inj, ofPair_inj]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> grind

theorem nullVec_smul (r a b c d : R) :
    r • nullVec i a b c d = nullVec i (r * a) (r * b) (r * c) (r * d) := by
  simp only [nullVec, smul_mk, ofPair_smul, mk_inj, ofPair_inj]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> grind

theorem nullVec_zero : nullVec i 0 0 0 0 = 0 := by
  simp only [nullVec, mul_zero, neg_zero, ofPair_zero, ← zero_eq_mk]

theorem nullVec_sub (a b c d a' b' c' d' : R) :
    nullVec i a b c d - nullVec i a' b' c' d' =
      nullVec i (a - a') (b - b') (c - c') (d - d') := by
  simp only [nullVec, mk_sub_mk, ofPair_sub, mk_inj, ofPair_inj]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> grind

section Trivial

variable [TrivialStar R] {i}

theorem nullVec_mul (hi : i * i = -1) (a b c d a' b' c' d' : R) :
    nullVec i a b c d * nullVec i a' b' c' d' =
      nullVec i (2 * (a * a')) (2 * (a * b')) (2 * (a * c'))
        (2 * (a * d' + c * b' - b * c')) := by
  simp only [nullVec, mk_mul_mk, star_mk, ofPair_star, ofPair_mul, ofPair_sub, ofPair_add,
    ofPair_neg, mk_add_mk, mk_sub_mk, neg_mk, mk_inj, ofPair_inj]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> grind

/-- Every triple product of the subalgebra is a multiple of `e 6 - i e 7`. -/
theorem tripleProduct_nullVec (hi : i * i = -1) (a b c d a' b' c' d' a'' b'' c'' d'' : R) :
    tripleProduct (nullVec i a b c d) (nullVec i a' b' c' d') (nullVec i a'' b'' c'' d'') =
      nullVec i 0 0 0 (4 * (a * (b' * c'' - c' * b'') + a'' * (b' * c - c' * b))) := by
  have hre : re 4 (nullVec i a' b' c' d') = a' := rfl
  simp only [tripleProduct, star_eq_smul_one_sub (nullVec i a' b' c' d'), hre, mul_sub, sub_mul,
    mul_smul_comm', mul_one, nullVec_mul hi, nullVec_smul, nullVec_sub,
    nullVec_add, nullVec_inj]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- The elements `nullVec i a b c d` as a subalgebra. -/
def nullSubalgebra (hi : i * i = -1) : NonUnitalSubalgebra R (Tower R 4) where
  carrier := {x | ∃ a b c d, x = nullVec i a b c d}
  add_mem' := by
    rintro _ _ ⟨a, b, c, d, rfl⟩ ⟨a', b', c', d', rfl⟩
    exact ⟨_, _, _, _, nullVec_add i a b c d a' b' c' d'⟩
  zero_mem' := ⟨0, 0, 0, 0, (nullVec_zero i).symm⟩
  mul_mem' := by
    rintro _ _ ⟨a, b, c, d, rfl⟩ ⟨a', b', c', d', rfl⟩
    exact ⟨_, _, _, _, nullVec_mul hi a b c d a' b' c' d'⟩
  smul_mem' := by
    rintro r _ ⟨a, b, c, d, rfl⟩
    exact ⟨_, _, _, _, nullVec_smul i r a b c d⟩

/-- The subalgebra satisfies the Jordan triple identity: each of the four nested triple products
has a multiple of `e 6 - i e 7` among its arguments, and vanishes. -/
theorem jordanTripleOn_nullSubalgebra (hi : i * i = -1) :
    JordanTripleOn (nullSubalgebra hi : Set (Tower R 4)) := by
  rintro _ ⟨a₀, a₁, a₂, a₃, rfl⟩ _ ⟨b₀, b₁, b₂, b₃, rfl⟩ _ ⟨x₀, x₁, x₂, x₃, rfl⟩
    _ ⟨y₀, y₁, y₂, y₃, rfl⟩ _ ⟨z₀, z₁, z₂, z₃, rfl⟩
  simp only [tripleProduct_nullVec hi, nullVec_sub, nullVec_add, nullVec_inj]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- The product of the subalgebra is alternative exactly when `4 = 0`. -/
theorem isAlternative_nullSubalgebra_iff (hi : i * i = -1) :
    IsAlternative (nullSubalgebra hi) ↔ (4 : R) = 0 := by
  constructor
  · intro hS
    have h := congrArg Subtype.val (hS.left_alt
      (⟨nullVec i 1 1 0 0, 1, 1, 0, 0, rfl⟩ : nullSubalgebra hi)
      ⟨nullVec i 0 0 1 0, 0, 0, 1, 0, rfl⟩)
    simp only [NonUnitalSubalgebra.coe_mul, nullVec_mul hi, nullVec_inj] at h
    linear_combination -h.2.2.2
  · intro h4
    constructor
    · rintro ⟨_, a, b, c, d, rfl⟩ ⟨_, a', b', c', d', rfl⟩
      apply Subtype.ext
      simp only [NonUnitalSubalgebra.coe_mul, nullVec_mul hi, nullVec_inj]
      exact ⟨by ring, by ring, by ring, by linear_combination (a * c * b' - a * b * c') * h4⟩
    · rintro ⟨_, a, b, c, d, rfl⟩ ⟨_, a', b', c', d', rfl⟩
      apply Subtype.ext
      simp only [NonUnitalSubalgebra.coe_mul, nullVec_mul hi, nullVec_inj]
      exact ⟨by ring, by ring, by ring, by linear_combination (a * c * b' - a * b * c') * h4⟩

/-- Over a commutative ring with the identity as star in which `i * i = -1` and `4 ≠ 0`, a
subalgebra of the sedenions satisfies the Jordan triple identity without being alternative: at
`x = (e 0 + i e 1) + (e 10 - i e 11)` and `y = e 12 - i e 13` the products `(x x) y` and `x (x y)`
differ by `4 (e 6 - i e 7)`. -/
theorem exists_jordanTripleOn_not_isAlternative (hi : i * i = -1) (h4 : (4 : R) ≠ 0) :
    ∃ S : NonUnitalSubalgebra R (Tower R 4),
      JordanTripleOn (S : Set (Tower R 4)) ∧ ¬ IsAlternative S :=
  ⟨nullSubalgebra hi, jordanTripleOn_nullSubalgebra hi,
    fun hS => h4 ((isAlternative_nullSubalgebra_iff hi).1 hS)⟩

/-- The case `ZMod 5` with `i = 2`. -/
theorem zmod5_exists_jordanTripleOn_not_isAlternative [StarRing (ZMod 5)]
    [TrivialStar (ZMod 5)] :
    ∃ S : NonUnitalSubalgebra (ZMod 5) (Tower (ZMod 5) 4),
      JordanTripleOn (S : Set (Tower (ZMod 5) 4)) ∧ ¬ IsAlternative S :=
  exists_jordanTripleOn_not_isAlternative (i := (2 : ZMod 5)) (by decide) (by decide)

end Trivial

end Tower

end CayleyDickson
