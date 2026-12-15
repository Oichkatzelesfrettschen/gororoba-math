/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Std

/-!
# Selector history under balanced exposure

Integer coordinates use a common denominator. Each arm measures both
prepared bits equally often. The slot model refers to submitted positions.
-/

@[expose] public section

namespace KernelMap.SelectorEcho

/-- The sum and signed difference recover both conditional count changes. -/
theorem invert (zero one : Int) :
    (zero + one) + (zero - one) = 2 * zero ∧
    (zero + one) - (zero - one) = 2 * one := by omega

/-- An equal increase in both errors leaves their asymmetry unchanged. -/
theorem commonShift (zero one increment : Int) :
    (zero + increment) - (one + increment) = zero - one ∧
    (zero + increment) + (one + increment) = zero + one + 2 * increment := by omega

/-- The idle arm splits the observed total into two operational contrasts. -/
theorem split (base idle pulse : Int) :
    pulse - base = (pulse - idle) + (idle - base) := by omega

/-- A shared duration term cancels. A differential schedule term remains. -/
theorem matched (base duration drive tx ti : Int) :
    (base + duration + drive + tx) - (base + duration + ti) =
    drive + (tx - ti) := by omega

/-- Mirroring equalizes the sum of any affine slot nuisance across arms. -/
theorem mirror (a b last i j : Int) :
    (a + b*i) + (a + b*(last-i)) = (a + b*j) + (a + b*(last-j)) := by
  simp only [Int.mul_sub]
  omega

/-- Even a mirrored schedule can alias quadratic drift. -/
theorem curvature :
    (0:Int)^2 + 5^2 - (1^2 + 4^2) = 8 := by decide

/-- An unrestricted differential nuisance admits every proposed drive effect. -/
theorem aliasing (observed proposed : Int) :
    ∃ nuisance : Int, observed = proposed + nuisance :=
  ⟨observed - proposed, by omega⟩

end KernelMap.SelectorEcho
