/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GramQuarticEntries0
public import GororobaMath.CayleyDickson.GramQuarticEntries1
public import GororobaMath.CayleyDickson.GramQuarticEntries2
public import GororobaMath.CayleyDickson.GramQuarticEntries3

/-!
# Challenge: the level-five Gram quartic is at most 88, with equality

This file restates, with `sorry` as each proof, the headline theorems that the solution
module proves and that the "Lean library" table of `README.md` names. It imports the
library modules that the solution module imports. `lake comparator --config` with the
JSON file beside this one checks that each named theorem of the solution module has the
statement written here and depends only on `propext`, `Classical.choice` and
`Quot.sound`. No library module imports this file, and the admission gate does not
build it.
-/

@[expose] public section

namespace CayleyDickson.Tower

/-- `trace (M_a ^ 2) ≤ 88 |a| ^ 4` at level five. The Rocq partner is `recursive_bound` of the
module `RecursiveGram` in `rocq/quantum/A5QuarticOperator.v`; the coordinate original is
`trace_square_le` of the module `PathionGram` in `rocq/quantum/A5QuarticMaximum.v`. -/
theorem trace_gram_mul_gram_le_five (a : Tower ℝ 5) :
    (gram a * gram a).trace ≤ 88 * dot 5 a a ^ 2 := by
  sorry

/-- The bound `88` is attained by a unit at level five. The Rocq partner is `recursive_unit_maximum`
of the module `RecursiveGram` in `rocq/quantum/A5QuarticOperator.v`; the coordinate original is
`unit_witness_attains` of the module `PathionGram` in `rocq/quantum/A5QuarticMaximum.v`. -/
theorem exists_trace_gram_mul_gram_eq_five :
    ∃ a : Tower ℝ 5, dot 5 a a = 1 ∧ (gram a * gram a).trace = 88 := by
  sorry

end CayleyDickson.Tower
