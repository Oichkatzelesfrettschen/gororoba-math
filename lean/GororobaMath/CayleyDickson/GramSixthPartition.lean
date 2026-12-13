/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GramSixthGroup0
public import GororobaMath.CayleyDickson.GramSixthGroup1
public import GororobaMath.CayleyDickson.GramSixthGroup2
public import GororobaMath.CayleyDickson.GramSixthGroup3
public import GororobaMath.CayleyDickson.GramSixthGroup4
public import GororobaMath.CayleyDickson.GramSixthGroup5
public import GororobaMath.CayleyDickson.GramSixthGroup6
public import GororobaMath.CayleyDickson.GramSixthGroup7
public import GororobaMath.CayleyDickson.GramSixthGroup8
public import GororobaMath.CayleyDickson.GramSixthGroup9
public import GororobaMath.CayleyDickson.GramSixthGroup10

/-! Generate with ci/gram_sixth.py --write. -/

@[expose] public section
namespace CayleyDickson.Tower.Projection.Sixth

private theorem slices (i : Fin 11) : ∀ j k, slice i j k := by
  fin_cases i
  · exact group0
  · exact group1
  · exact group2
  · exact group3
  · exact group4
  · exact group5
  · exact group6
  · exact group7
  · exact group8
  · exact group9
  · exact group10

theorem coverage : ∀ i j k l m, verified (pairing i j k l m) = true :=
  fun i j k => (slices i j k).1

theorem numerator :
    (∑ i, ∑ j, ∑ k, ∑ l, ∑ m, units (route (pairing i j k l m))) =
      3989937924 := by
  change (∑ i, ∑ j, ∑ k, subtotal i j k) = _
  have eq : subtotal = targets := funext fun i => funext fun j => funext fun k =>
    (slices i j k).2
  rw [eq]
  decide

end CayleyDickson.Tower.Projection.Sixth
