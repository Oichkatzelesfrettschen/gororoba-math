/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.KernelMap.GramDecision

/-!
# Selector reversal and two distinct projections

The two selector bits flip together. The eight parity bins permute by
XOR 6 because masks 5 and 9 reverse and mask 3 stays fixed. The two
orientations of one histogram are deterministic functions of one sample.
The final identity instead takes two separately measured counts.
-/

@[expose] public section

namespace KernelMap.GramDecision

/-- Simultaneous selector reversal preserves both scores and reverses both contrasts. -/
theorem reverse_sectors (z : Bins) :
    let r : Bins := ⟨z.g, z.h, z.e, z.f, z.c, z.d, z.a, z.b⟩
    r.agreement = z.agreement ∧ r.vote = z.vote ∧
      r.common = -z.common ∧ r.differential = -z.differential := by
  unfold Bins.agreement Bins.equal Bins.opposite Bins.vote Bins.common Bins.differential
  dsimp
  omega

/-- The original threshold has two orientations. Their average is agreement. -/
theorem selector_average (z : Bins) (n x y : Int)
    (hn : n = z.equal + z.opposite) (he : x + y = z.equal) :
    (8 * x - 3 * n) + (8 * y - 3 * n) = 2 * z.agreement ∧
    (8 * x - 3 * n) - z.agreement = 4 * (x - y) := by
  unfold Bins.agreement
  omega

/-- The midpoint minimizes the worst absolute discrepancy to either orientation.
At the optimal radius the admissible integer interval is a singleton. -/
theorem unique_center (a b m c r : Int) (h : a + b = 2 * m)
    (ha : -r ≤ a - c ∧ a - c ≤ r) (hb : -r ≤ b - c ∧ b - c ≤ r) :
    max (a - b) (b - a) ≤ 2 * r ∧
    (max (a - b) (b - a) = 2 * r → c = m) := by
  omega

/-- Average squared error over the two orientations at any fixed target. -/
theorem reversal_risk (m u t : Int) :
    (m + u - t) ^ 2 + (m - u - t) ^ 2 = 2 * (m - t) ^ 2 + 2 * u ^ 2 := by
  grind

/-- Paired odd energy exceeds paired even energy exactly for opposite strict signs. -/
theorem odd_dominance (a b : Int) :
    (a + b) ^ 2 < (a - b) ^ 2 ↔ a * b < 0 := by
  have h : (a + b) ^ 2 - (a - b) ^ 2 = 4 * (a * b) := by grind
  omega

end KernelMap.GramDecision
