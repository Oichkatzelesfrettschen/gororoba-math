/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CompositionAlgebra.Nonassociative.Alternative.Moufang
public import Mathlib.Tactic.LinearCombination

/-!
# The Jordan triple identity of an alternative ring

Convention: `IsAlternative` is the mixin of `Alternative/Defs.lean`, and a product without
parentheses associates to the left. The triple product is `(x y) z + (z y) x`. The identity is the
Jordan triple identity of `(x y*) z + (z y*) x` for an involution `*`, with the arguments that carry
the involution written as free variables, so it mentions no involution.

## Main results

* `IsAlternative.flexible_linearized`, `IsAlternative.right_moufang_linearized`: the flexible law
  and the right Moufang identity, linearized in the repeated argument with no hypothesis on `2`.
* `IsAlternative.triple_identity`: the identity in every alternative ring, as a sum of eight
  instances of the two linearized laws with coefficients `1` and `-1`.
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
  simp only [mul_zero, zero_mul, mul_add, add_mul, mul_sub, sub_mul] at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ ⊢
  linear_combination (norm := abel) h₁ + h₂ - h₃ - h₄ - h₅ + h₆ - h₇ - h₈

end IsAlternative
