/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.AlignedPairEndpoints

/-!
# Challenge: the total of the aligned-pair counts over a level

This file restates, with `sorry` as each proof, the headline theorems that
`GororobaMath.CayleyDickson.AlignedPairTotal` proves and that the "Lean library" table of `README.md` names, together
with the definitions that `GororobaMath.CayleyDickson.AlignedPairTotal` introduces and those statements use.
It imports the library module that the solution module itself imports, so the earlier definitions
(`Tower`, `negSign`, `alignedPairCount`, ...) are the library's own; a restated definition copies
the solution's text and must elaborate to the same constant. `lake comparator --config` with the
JSON file beside this one checks that each named theorem of the solution module has the statement
written here and depends only on `propext`, `Classical.choice` and `Quot.sound`. No library
module imports this file, and the admission gate does not build it.
-/

@[expose] public section

namespace CayleyDickson

namespace Tower

/-- The ordered pairs of nonzero distinct indices of level `k`. -/
def nonzeroDistinctPairs (k : ℕ) : Finset (BitVec k × BitVec k) :=
  Finset.univ.filter fun p => p.1 ≠ 0#k ∧ p.2 ≠ 0#k ∧ p.1 ≠ p.2

/-- The sum of `N k i j` over the ordered pairs of nonzero distinct indices of level `k`. -/
def alignedPairTotal (k : ℕ) : ℕ :=
  ∑ p ∈ nonzeroDistinctPairs k, alignedPairCount k p.1 p.2

/-- The four top-bit cases of the recursion give the total of level `k + 1` from the number of
nonzero distinct pairs of level `k`. -/
theorem alignedPairTotal_succ_add (k : ℕ) :
    alignedPairTotal (k + 1) + 8 * ((2 ^ k - 1) * (2 ^ k - 2)) =
      2 * 2 ^ k * ((2 ^ k - 1) * (2 ^ k - 2)) := by
  sorry

/-- The total over the ordered pairs of nonzero distinct indices of level `k + 1`:
`2 * (2 ^ k - 1) * (2 ^ k - 2) * (2 ^ k - 4)`. -/
theorem alignedPairTotal_succ (k : ℕ) :
    alignedPairTotal (k + 1) = 2 * (2 ^ k - 1) * (2 ^ k - 2) * (2 ^ k - 4) := by
  sorry

end Tower

end CayleyDickson
