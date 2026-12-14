/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.Relativity.StaticLapse

/-!
# Local trace sources on the two-ended Cataldo exterior

The input profiles use unit throat radius and the trace convention
−ρ + p + 2q. The four constant coefficients multiply the squared Weyl
tensor, Euler density, scalar curvature Laplacian and a radial flux term.
The obstruction concerns the prescribed geometry and these profiles.
-/

@[expose] public section
namespace Relativity.ExteriorTrace

/-- Matching after multiplication by r⁸(3r+1)², positive on the exterior. -/
def matchesAt (w e b m r : ℝ) : Prop :=
  48 * w * r ^ 4 + 8 / 3 * e * (6 * r ^ 3 - 2 * r ^ 2 - 5 * r - 1) * (3 * r + 1)
    - 8 * b * r * (18 * r ^ 3 - 14 * r ^ 2 - 8 * r - 1) + m * r ^ 4 * (3 * r + 1) ^ 2 =
    4 * r ^ 5 * (3 * r + 1)

/-- Five radii already contradict constant-coefficient matching. -/
theorem obstruction (w e b m : ℝ) (h : ∀ r : ℝ, 1 ≤ r → matchesAt w e b m r) : False := by
  unfold matchesAt at h
  linarith only [h 1 le_rfl, h 2 (by norm_num), h 3 (by norm_num),
    h 4 (by norm_num), h 5 (by norm_num)]

/-- The four sectionals A, X, C and D carry a common factor r⁴(3r+1).
The radial Laplacian terms carry its square. Their polynomial inputs
come from the prescribed mass function and redshift. -/
def sectionalMatch (w e box flux r : ℝ) : Prop :=
  let A := (6 * r ^ 2 - 7 * r - 1) / 3
  let X := -(r - 1) * (3 * r + 1) / 3
  let C := -(r + 1) * (3 * r + 1) / 3
  let D := (2 * r + 1) * (3 * r + 1) / 3
  let lap := -8 * r * (r - 1) * (30 * r ^ 2 + 15 * r + 2) +
    4 * r * (r + 1 + (r - 1) * (6 * r + 3)) * (4 * r + 1)
  let density := D + 2 * C
  let radial := -D - 2 * X
  let angular := -A - X - C
  w * (4 / 3) * (A - X - C + D) ^ 2 + e * 8 * (A * D + 2 * X * C) +
    box * lap + flux * r ^ 4 * (3 * r + 1) ^ 2 =
    (-density + radial + 2 * angular) * r ^ 4 * (3 * r + 1)

theorem reduction (w e box flux r : ℝ) :
    sectionalMatch w e box flux r ↔ matchesAt w e box flux r := by
  unfold sectionalMatch matchesAt
  dsimp
  constructor <;> intro h <;> linear_combination h

theorem sectionalObstruction (w e box flux : ℝ)
    (h : ∀ r : ℝ, 1 ≤ r → sectionalMatch w e box flux r) : False :=
  obstruction w e box flux (fun r hr => (reduction w e box flux r).mp (h r hr))

/-- Product cylinders constrain one linear combination of the quadratic
action coefficients. Equal unit curvatures on both factors supply a
second combination. The inputs are local action densities. -/
theorem identify (a b u v : ℝ) (cylinder : 4 * a + 2 * b = u)
    (product : 16 * a + 4 * b = v) :
    a = (v - 2 * u) / 8 ∧ b = u - v / 4 := by
  constructor <;> linarith

/-- The compact coordinate satisfies 1/r = 1 − x². The lapse equation
uses the value and derivatives of the trial profile 2 − x² for zero
trace. The mass function stays fixed at 2/3 + 1/(3r). -/
theorem zeroTraceLapse (x : ℝ) (hx : x ^ 2 ≤ 1) :
    1 ≤ 2 - x ^ 2 ∧
    ((4 - x ^ 2) / 3) * (-2) - x / 3 * (-2 * x) = -(4 / 3) * (2 - x ^ 2) ∧
    (x ^ 2 = 1 → 2 - x ^ 2 = 1) := by
  refine ⟨by linarith, by ring, ?_⟩
  intro h
  rw [h]
  norm_num

end Relativity.ExteriorTrace
