/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.Alternative
public import GororobaMath.CayleyDickson.AnnihilatorSymmetry
public import GororobaMath.CayleyDickson.FlexibleLaw
public import GororobaMath.CompositionAlgebra.Nonassociative.Alternative.Moufang
public import Mathlib.Algebra.Algebra.NonUnitalSubalgebra

/-!
# The Jordan triple identity of a star product and the alternative laws

Convention: `tripleProduct x y z = x * star y * z + z * star y * x`, twice the triple product
`{x, y, z} = ((x y*) z + (z y*) x) / 2`. Each term of the Jordan triple identity

`{a, b, {x, y, z}} = {{a, b, x}, y, z} - {x, {b, a, y}, z} + {x, y, {a, b, z}}`

holds two nested triple products, so the factor `2` multiplies both sides by `4`, and the identity
is stated without division. `JordanTripleOn S` is the identity for arguments in the set `S`.
`Tower R k` is the `k`-fold Cayley-Dickson double of `GororobaMath.CayleyDickson.Tower`.

## Main results

* `IsAlternative.triple_identity`: the identity with `star` removed, in every alternative ring, with
  no hypothesis on `2`. It is a sum of eight instances of the linearized right Moufang identity and
  the linearized flexible law with coefficients `1` and `-1`.
* `jordanTripleOn_univ_of_isAlternative`: every alternative star ring satisfies the identity.
* `mul_mul_self_left_of_tripleProduct`: in a flexible star ring with unit in which `4 u = 0` forces
  `u = 0`, the identity at `(y, 1, x, 1, x)` gives `x * (x * y) = x * x * y`.
* `Tower.jordanTripleOn_iff_isAlternative`: over a linearly ordered field with the identity as
  star, a subalgebra of `Tower R k`, with or without unit, satisfies the identity exactly when its
  product is alternative.
* `Tower.jordanTripleOn_univ_iff`: `Tower R k` satisfies it exactly when `k ≤ 3`.
-/

@[expose] public section

universe u

namespace IsAlternative

variable {α : Type u} [NonUnitalNonAssocRing α] [IsAlternative α]

/-- The flexible law linearized in its outer argument. -/
theorem flexible_linearized (x y z : α) :
    x * y * z + z * y * x = x * (y * z) + z * (y * x) := by
  have h := flexible (x + z) y
  simp only [add_mul, mul_add, flexible x y, flexible z y] at h
  rw [← sub_eq_zero] at h ⊢
  rw [← h]
  abel

/-- The right Moufang identity linearized in its repeated argument. -/
theorem right_moufang_linearized (x y z c : α) :
    c * x * y * z + c * z * y * x = c * (x * (y * z)) + c * (z * (y * x)) := by
  have h := right_moufang (x + z) y c
  simp only [add_mul, mul_add, right_moufang x y c, right_moufang z y c] at h
  rw [← sub_eq_zero] at h ⊢
  rw [← h]
  abel

/-- The Jordan triple identity of `(x y) z + (z y) x` in an alternative ring, with the arguments
that carry `star` in `tripleProduct` written as free variables. -/
theorem triple_identity (a b x y z : α) :
    a * b * (x * y * z + z * y * x) + (x * y * z + z * y * x) * b * a =
      ((a * b * x + x * b * a) * y * z + z * y * (a * b * x + x * b * a)) -
        (x * (y * (a * b) + b * (a * y)) * z + z * (y * (a * b) + b * (a * y)) * x) +
        (x * y * (a * b * z + z * b * a) + (a * b * z + z * b * a) * y * x) := by
  have h₁ := sub_eq_zero.2 (right_moufang_linearized a b x (z * y))
  have h₂ := sub_eq_zero.2 (right_moufang_linearized a b z (x * y))
  have h₃ := sub_eq_zero.2 (right_moufang_linearized x y z (a * b))
  have h₄ := congrArg (z * y * ·) (sub_eq_zero.2 (flexible_linearized a b x))
  have h₅ := congrArg (x * y * ·) (sub_eq_zero.2 (flexible_linearized a b z))
  have h₆ := congrArg (a * b * ·) (sub_eq_zero.2 (flexible_linearized x y z))
  have h₇ := congrArg (· * z) (sub_eq_zero.2 (right_moufang_linearized b a y x))
  have h₈ := congrArg (· * x) (sub_eq_zero.2 (right_moufang_linearized b a y z))
  simp only [mul_zero, zero_mul] at h₄ h₅ h₆ h₇ h₈
  have h : _ = (0 : α) + 0 - 0 - 0 - 0 + 0 - 0 - 0 :=
    congrArg₂ (· - ·) (congrArg₂ (· - ·) (congrArg₂ (· + ·) (congrArg₂ (· - ·) (congrArg₂ (· - ·)
      (congrArg₂ (· - ·) (congrArg₂ (· + ·) h₁ h₂) h₃) h₄) h₅) h₆) h₇) h₈
  simp only [add_zero, sub_zero] at h
  rw [← sub_eq_zero, ← h]
  simp only [mul_add, add_mul, mul_sub, sub_mul]
  abel

end IsAlternative

namespace CayleyDickson

section StarRing

/-- Twice the triple product `((x y*) z + (z y*) x) / 2` of a star product. -/
def tripleProduct {A : Type*} [Mul A] [Add A] [Star A] (x y z : A) : A :=
  x * star y * z + z * star y * x

/-- The Jordan triple identity of `tripleProduct` for arguments in `S`. -/
def JordanTripleOn {A : Type*} [Mul A] [AddGroup A] [Star A] (S : Set A) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
    tripleProduct a b (tripleProduct x y z) =
      tripleProduct (tripleProduct a b x) y z - tripleProduct x (tripleProduct b a y) z +
        tripleProduct x y (tripleProduct a b z)

/-- Every alternative star ring satisfies the Jordan triple identity. -/
theorem jordanTripleOn_univ_of_isAlternative {A : Type u} [NonUnitalNonAssocRing A] [StarRing A]
    [IsAlternative A] : JordanTripleOn (Set.univ : Set A) := by
  intro a _ b _ x _ y _ z _
  simpa only [tripleProduct, star_add, star_mul, star_star] using
    IsAlternative.triple_identity a (star b) x (star y) z

/-- In a flexible star ring with unit in which `4 u = 0` forces `u = 0`, the Jordan triple identity
at `(y, 1, x, 1, x)` is the left alternative law for `x` and `y`: the difference of its two sides
is `4 ((x x) y - x (x y))`. -/
theorem mul_mul_self_left_of_tripleProduct {A : Type u} [NonAssocRing A] [StarRing A]
    (hflex : ∀ u v : A, u * v * u = u * (v * u)) (h4 : ∀ u : A, (4 : ℕ) • u = 0 → u = 0) {x y : A}
    (h : tripleProduct y 1 (tripleProduct x 1 x) =
      tripleProduct (tripleProduct y 1 x) 1 x - tripleProduct x (tripleProduct 1 y 1) x +
        tripleProduct x 1 (tripleProduct y 1 x)) :
    x * (x * y) = x * x * y := by
  have hf : x * x * y + y * x * x = x * (x * y) + y * (x * x) := by
    have h' := hflex (x + y) x
    simp only [add_mul, mul_add, hflex y x, hflex x x] at h'
    rw [← sub_eq_zero] at h' ⊢
    rw [← h']
    abel
  have hxy := hflex x y
  simp only [tripleProduct, star_one, mul_one, one_mul, star_add, star_star, mul_add, add_mul,
    ← hxy] at h
  refine (sub_eq_zero.1 (h4 _ ?_)).symm
  rw [← sub_eq_zero] at h hf
  have hs : _ = (0 : A) + (0 + 0) := congrArg₂ (· + ·) h (congrArg₂ (· + ·) hf hf)
  simp only [add_zero] at hs
  rw [← hs]
  abel

end StarRing

namespace Tower

variable {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [StarRing R]
  [TrivialStar R] {k : ℕ}

/-- A subalgebra of the tower that holds a nonzero element holds the unit. -/
theorem one_mem_of_ne_zero (S : NonUnitalSubalgebra R (Tower R k)) {x : Tower R k} (hx : x ∈ S)
    (h0 : x ≠ 0) : (1 : Tower R k) ∈ S := by
  have hd : dot k x x ≠ 0 := dot_self_ne_zero mul_self_nonneg h0
  have h : dot k x x • (1 : Tower R k) = (2 * re k x) • x - x * x := by
    rw [mul_self_eq_smul_sub x, sub_sub_cancel]
  have hm : dot k x x • (1 : Tower R k) ∈ S := by
    rw [h]
    exact sub_mem (S.smul_mem _ hx) (S.mul_mem hx hx)
  have h1 : (dot k x x)⁻¹ • (dot k x x • (1 : Tower R k)) ∈ S := S.smul_mem _ hm
  rwa [smul_smul, inv_mul_cancel₀ hd, one_smul] at h1

/-- Every subalgebra of the tower is closed under conjugation. -/
theorem star_mem_of_mem (S : NonUnitalSubalgebra R (Tower R k)) {x : Tower R k} (hx : x ∈ S) :
    star x ∈ S := by
  by_cases h0 : x = 0
  · rwa [h0, star_zero, ← h0]
  · rw [star_eq_smul_one_sub]
    exact sub_mem (S.smul_mem _ (one_mem_of_ne_zero S hx h0)) hx

omit [TrivialStar R] in
theorem eq_zero_of_four_nsmul (u : Tower R k) (h : (4 : ℕ) • u = 0) : u = 0 := by
  have h' : (4 : R) • u = 0 := by
    rw [← h, ← Nat.cast_smul_eq_nsmul R]
    norm_num
  exact (smul_eq_zero.1 h').resolve_left four_ne_zero

/-- Over a linearly ordered field with the identity as star, a subalgebra of `Tower R k`, with or
without unit, satisfies the Jordan triple identity exactly when its product is alternative. -/
theorem jordanTripleOn_iff_isAlternative (S : NonUnitalSubalgebra R (Tower R k)) :
    JordanTripleOn (S : Set (Tower R k)) ↔ IsAlternative S := by
  constructor
  · intro h
    have left : ∀ x ∈ S, ∀ y ∈ S, x * (x * y) = x * x * y := by
      intro x hx y hy
      by_cases h0 : x = 0
      · simp only [h0, zero_mul]
      · have h1 := one_mem_of_ne_zero S hx h0
        exact mul_mul_self_left_of_tripleProduct mul_mul_self_eq' eq_zero_of_four_nsmul
          (h y hy 1 h1 x hx 1 h1 x hx)
    refine ⟨fun x y => Subtype.ext (left x x.2 y y.2), fun x y => Subtype.ext ?_⟩
    have hs := congrArg star
      (left (star x.1) (star_mem_of_mem S x.2) (star y.1) (star_mem_of_mem S y.2))
    simpa only [star_mul, star_star, NonUnitalSubalgebra.coe_mul] using hs
  · intro _ a ha b hb x hx y hy z hz
    have h := congrArg Subtype.val (IsAlternative.triple_identity (⟨a, ha⟩ : S)
      ⟨star b, star_mem_of_mem S hb⟩ ⟨x, hx⟩ ⟨star y, star_mem_of_mem S hy⟩ ⟨z, hz⟩)
    simp only [tripleProduct, star_add, star_mul, star_star]
    exact h

/-- Over a linearly ordered field with the identity as star, `Tower R k` satisfies the Jordan triple
identity exactly at the levels `k ≤ 3`. -/
theorem jordanTripleOn_univ_iff : JordanTripleOn (Set.univ : Set (Tower R k)) ↔ k ≤ 3 := by
  constructor
  · intro h
    by_contra hk
    obtain ⟨x, y, hxy⟩ := exists_left_alternative_ne (R := R) two_ne_zero k (by omega)
    exact hxy (mul_mul_self_left_of_tripleProduct mul_mul_self_eq' eq_zero_of_four_nsmul
      (h y trivial 1 trivial x trivial 1 trivial x trivial)).symm
  · intro hk
    have : IsAlternative (Tower R k) :=
      ⟨left_alternative_of_le_three hk, right_alternative_of_le_three hk⟩
    exact jordanTripleOn_univ_of_isAlternative

end Tower

end CayleyDickson
