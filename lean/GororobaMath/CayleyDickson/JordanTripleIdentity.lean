/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.Alternative
public import GororobaMath.CayleyDickson.AnnihilatorSymmetry
public import GororobaMath.CayleyDickson.FlexibleLaw
public import GororobaMath.CayleyDickson.OctonionMoufangLoop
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
* `tripleProduct_sub_eq_associator`: in a flexible star ring with unit the two sides of the identity
  at `(y, 1, x, 1, z)` differ by `2 (A(x, z, y) + A(z, x, y))`, with `A` the associator.
* `Tower.jordanTripleOn_univ_iff`: over a commutative ring with the identity as star in which
  `4 ≠ 0`, `Tower R k` satisfies the identity exactly when `k ≤ 3`.
* `Tower.jordanTripleOn_iff_isAlternative`: over an ordered field with the identity as star, a
  subalgebra of `Tower R k`, with or without unit, satisfies the identity exactly when its product
  is alternative.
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

/-- The flexible law, polarized: the associator changes sign when its outer arguments swap. -/
theorem associator_add_associator_swap {A : Type u} [NonUnitalNonAssocRing A]
    (hflex : ∀ u v : A, u * v * u = u * (v * u)) (x y z : A) :
    associator x y z + associator z y x = 0 := by
  have h := hflex (x + z) y
  simp only [add_mul, mul_add, hflex x y, hflex z y] at h
  rw [← sub_eq_zero] at h
  rw [← h]
  simp only [associator]
  abel

/-- In a flexible star ring with unit the two sides of the Jordan triple identity at
`(y, 1, x, 1, z)` differ by `2 (A(x, z, y) + A(z, x, y))`, with `A` the associator. At `z = x` this
is `4 ((x x) y - x (x y))`. -/
theorem tripleProduct_sub_eq_associator {A : Type u} [NonAssocRing A] [StarRing A]
    (hflex : ∀ u v : A, u * v * u = u * (v * u)) (x y z : A) :
    tripleProduct y 1 (tripleProduct x 1 z) -
        (tripleProduct (tripleProduct y 1 x) 1 z - tripleProduct x (tripleProduct 1 y 1) z +
          tripleProduct x 1 (tripleProduct y 1 z)) =
      2 • (associator x z y + associator z x y) := by
  have h₁ := associator_add_associator_swap hflex x y z
  have h₂ := associator_add_associator_swap hflex y x z
  have h₃ := associator_add_associator_swap hflex y z x
  have hs : _ = (0 : A) - 0 - 0 := congrArg₂ (· - ·) (congrArg₂ (· - ·) h₁ h₂) h₃
  simp only [sub_zero] at hs
  rw [← sub_eq_zero, ← hs]
  simp only [tripleProduct, associator, star_one, mul_one, one_mul, star_add, star_star, mul_add,
    add_mul]
  abel

end StarRing

namespace Tower

section Levels

variable {R : Type u} [CommRing R] [StarRing R] [TrivialStar R] {k : ℕ}

omit [TrivialStar R] in
/-- The associators at `e 1`, `e 10`, `e 4` that the failure from level 4 reads: `A(e 1, e 10, e 4)`
is `2 e 15` and `A(e 10, e 1, e 4)` vanishes. -/
theorem associator_witness_polarized :
    associator (e R 4 1#4) (e R 4 10#4) (e R 4 4#4) +
      associator (e R 4 10#4) (e R 4 1#4) (e R 4 4#4) = (2 : ℤ) • e R 4 15#4 := by
  rw [associator_e_e_e, associator_e_e_e, show basisAssocCoeff 4 1#4 10#4 4#4 = 2 by decide,
    show basisAssocCoeff 4 10#4 1#4 4#4 = 0 by decide,
    show (1#4 ^^^ 10#4 ^^^ 4#4) = 15#4 by decide, zero_smul, add_zero]

/-- Over a commutative ring with the identity as star in which `4 ≠ 0`, `Tower R k` satisfies the
Jordan triple identity exactly at the levels `k ≤ 3`. -/
theorem jordanTripleOn_univ_iff (h4 : (4 : R) ≠ 0) :
    JordanTripleOn (Set.univ : Set (Tower R k)) ↔ k ≤ 3 := by
  constructor
  · intro h
    by_contra hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ k by omega)
    have h₁ := tripleProduct_sub_eq_associator mul_mul_self_eq' (lift 4 m (e R 4 1#4))
      (lift 4 m (e R 4 4#4)) (lift 4 m (e R 4 10#4))
    rw [sub_eq_zero.2 (h _ trivial _ trivial _ trivial _ trivial _ trivial), ← lift_associator,
      ← lift_associator, ← lift_add, associator_witness_polarized, two_nsmul, ← lift_add,
      ← lift_zero 4 m] at h₁
    have h₂ := lift_injective 4 m h₁
    have h₃ : (4 : R) • e R 4 15#4 = 0 := by
      rw [show (4 : R) = 2 + 2 by norm_num, add_smul, two_smul, ← two_zsmul (e R 4 15#4)]
      exact h₂.symm
    have h₄ := congrArg (dot 4 · (e R 4 15#4)) h₃
    simp only [dot_smul_left, dot_e_self, dot_zero_left, mul_one] at h₄
    exact h4 h₄
  · intro hk
    have : IsAlternative (Tower R k) :=
      ⟨left_alternative_of_le_three hk, right_alternative_of_le_three hk⟩
    exact jordanTripleOn_univ_of_isAlternative

end Levels

section Subalgebra

variable {R : Type u} [Field R] [PartialOrder R] [IsOrderedAddMonoid R] [StarRing R]
  [TrivialStar R] {k : ℕ}

/-- A subalgebra of the tower that holds a nonzero element holds the unit. -/
theorem one_mem_of_ne_zero (hsq : ∀ r : R, 0 ≤ r * r) (S : NonUnitalSubalgebra R (Tower R k))
    {x : Tower R k} (hx : x ∈ S) (h0 : x ≠ 0) : (1 : Tower R k) ∈ S := by
  have hd : dot k x x ≠ 0 := dot_self_ne_zero hsq h0
  have h : dot k x x • (1 : Tower R k) = (2 * re k x) • x - x * x := by
    rw [mul_self_eq_smul_sub x, sub_sub_cancel]
  have hm : dot k x x • (1 : Tower R k) ∈ S := by
    rw [h]
    exact sub_mem (S.smul_mem _ hx) (S.mul_mem hx hx)
  have h1 : (dot k x x)⁻¹ • (dot k x x • (1 : Tower R k)) ∈ S := S.smul_mem _ hm
  rwa [smul_smul, inv_mul_cancel₀ hd, one_smul] at h1

/-- Every subalgebra of the tower is closed under conjugation. -/
theorem star_mem_of_mem (hsq : ∀ r : R, 0 ≤ r * r) (S : NonUnitalSubalgebra R (Tower R k))
    {x : Tower R k} (hx : x ∈ S) : star x ∈ S := by
  by_cases h0 : x = 0
  · rwa [h0, star_zero, ← h0]
  · rw [star_eq_smul_one_sub]
    exact sub_mem (S.smul_mem _ (one_mem_of_ne_zero hsq S hx h0)) hx

/-- Over a partially ordered field with nonnegative squares and the identity as star, a subalgebra
of `Tower R k`, with or without unit, satisfies the Jordan triple identity exactly when its product
is alternative. The proof reads the unit of the subalgebra from an element of nonzero norm.

Without the order the statement fails. Over the complex numbers with the identity as star, the span
of `e 0 + i e 1`, `e 10 - i e 11`, `e 12 - i e 13` and `e 6 - i e 7` in `Tower ℂ 4` is closed under
the product and satisfies the identity, and its product is not alternative (exact computation, not
formalized here). -/
theorem jordanTripleOn_iff_isAlternative (hsq : ∀ r : R, 0 ≤ r * r)
    (S : NonUnitalSubalgebra R (Tower R k)) :
    JordanTripleOn (S : Set (Tower R k)) ↔ IsAlternative S := by
  constructor
  · intro h
    have h1 : (0 : R) ≤ 1 := by simpa only [mul_one] using hsq 1
    have h2 : (2 : R) ≠ 0 := by
      rw [← one_add_one_eq_two]
      exact fun h' => one_ne_zero ((add_eq_zero_iff_of_nonneg_left h1 h1).1 h').1
    have h4 : ∀ u : Tower R k, 2 • (u + u) = 0 → u = 0 := by
      intro u hu
      have hu' : ((2 : R) * 2) • u = 0 := by
        rw [← hu, mul_smul, two_smul R u, two_smul R (u + u), two_nsmul]
      exact (smul_eq_zero.1 hu').resolve_left (mul_ne_zero h2 h2)
    have left : ∀ x ∈ S, ∀ y ∈ S, x * (x * y) = x * x * y := by
      intro x hx y hy
      by_cases h0 : x = 0
      · simp only [h0, zero_mul]
      · have hu := one_mem_of_ne_zero hsq S hx h0
        have hd := tripleProduct_sub_eq_associator mul_mul_self_eq' x y x
        rw [sub_eq_zero.2 (h y hy 1 hu x hx 1 hu x hx)] at hd
        exact (sub_eq_zero.1 (h4 _ hd.symm)).symm
    refine ⟨fun x y => Subtype.ext (left x x.2 y y.2), fun x y => Subtype.ext ?_⟩
    have hs := congrArg star
      (left (star x.1) (star_mem_of_mem hsq S x.2) (star y.1) (star_mem_of_mem hsq S y.2))
    simpa only [star_mul, star_star, NonUnitalSubalgebra.coe_mul] using hs
  · intro _ a ha b hb x hx y hy z hz
    have h := congrArg Subtype.val (IsAlternative.triple_identity (⟨a, ha⟩ : S)
      ⟨star b, star_mem_of_mem hsq S hb⟩ ⟨x, hx⟩ ⟨star y, star_mem_of_mem hsq S hy⟩ ⟨z, hz⟩)
    simp only [tripleProduct, star_add, star_mul, star_star]
    exact h

end Subalgebra

end Tower

end CayleyDickson
