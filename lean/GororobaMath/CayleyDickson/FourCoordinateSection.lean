/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Std

/-!
# Four-coordinate section of the level-five zero-divisor equations

Use (a,b)(c,d) = (ac - conj(d)b, da + b conj(c)) with outermost high bit.
The connection to multiplication in Tower uses the separate integer census.
The scalar identities here do not identify the Tower Gram operator in Lean.

Use the recursive basis in the order 1, 10, 18, 25 with coefficients a, c, b, d.
In complex coordinates the two octonion vectors start with (a, ib) and (id, c).
The quadric is a² + c² - b² - d². The quartic factors into four linear forms.
Their pair products restrict the quadric to each hyperplane and locate the
intersection. The identities below are polynomial, including at the origin.
-/

@[expose] public section

namespace CayleyDickson.FourCoordinate

variable {R : Type _} [Lean.Grind.CommRing R]

def quadric (a c b d : R) : R := a^2 + c^2 - b^2 - d^2

/-- The complex bilinear Gram determinant on the two octonion vectors. -/
def delta (a c b d : R) : R :=
  (a^2 - b^2) * (c^2 - d^2) + (a*d + b*c)^2

theorem delta_square (a c b d : R) : delta a c b d = (a*c + b*d)^2 := by
  unfold delta
  grind

theorem quartic_factors (a c b d : R) :
    quadric a c b d ^ 2 - 4 * delta a c b d =
      (a+c+b-d) * (a+c-b+d) * (a-c+b+d) * (a-c-b-d) := by
  rw [delta_square]
  unfold quadric
  grind

theorem quadric_pairs (a c b d : R) :
    2 * quadric a c b d =
      (a+c+b-d) * (a+c-b+d) + (a-c+b+d) * (a-c-b-d) := by
  unfold quadric
  grind

theorem norm_forms (a c b d : R) :
    (a+c+b-d)^2 + (a+c-b+d)^2 + (a-c+b+d)^2 + (a-c-b-d)^2 =
      4 * (a^2+c^2+b^2+d^2) := by
  grind

/-- The sum of squares of the two upper off-diagonal terms in Gram blocks 0 and 3. -/
theorem gram_radius (a c b d : R) :
    (2 * (a*b + c*d))^2 + (2 * (a*d - b*c))^2 =
      (a^2+c^2+b^2+d^2)^2 - quadric a c b d ^ 2 := by
  unfold quadric
  grind

/-- Over a field, Q = G = 0 forces one vanishing form in each pair. -/
theorem intersection {K : Type _} [Lean.Grind.Field K] (a c b d : K)
    (onQuadric : quadric a c b d = 0) :
    quadric a c b d ^ 2 - 4 * delta a c b d = 0 ↔
      (a+c+b-d = 0 ∨ a+c-b+d = 0) ∧ (a-c+b+d = 0 ∨ a-c-b-d = 0) := by
  rw [quartic_factors]
  have paired := quadric_pairs a c b d
  rw [onQuadric] at paired
  grind

/-- In characteristic different from two, the two factors vanish precisely on
the quadric with vanishing bilinear Gram determinant. -/
theorem vesica {K : Type _} [Lean.Grind.Field K] (a c b d : K)
    (four : (4 : K) ≠ 0) (onQuadric : quadric a c b d = 0) :
    delta a c b d = 0 ↔
      (a+c+b-d = 0 ∨ a+c-b+d = 0) ∧ (a-c+b+d = 0 ∨ a-c-b-d = 0) := by
  rw [← intersection a c b d onQuadric, onQuadric]
  grind

end CayleyDickson.FourCoordinate
