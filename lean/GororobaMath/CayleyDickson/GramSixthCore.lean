/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GramSixthBase
public import GororobaMath.CayleyDickson.GramSixthRows0
public import GororobaMath.CayleyDickson.GramSixthRows1
public import GororobaMath.CayleyDickson.GramSixthRows2
public import GororobaMath.CayleyDickson.GramSixthRows3
public import GororobaMath.CayleyDickson.GramSixthRows4
public import GororobaMath.CayleyDickson.GramSixthRows5
public import GororobaMath.CayleyDickson.GramSixthRows6
public import GororobaMath.CayleyDickson.GramSixthRows7
public import GororobaMath.CayleyDickson.GramSixthRows8

/-!
# Nine irreducible sixth-order walks

The orientation of each column identifies its bit with the corresponding
row of the assignment average. The root contains exactly the edge forms.
-/

@[expose] public section
open Filter Topology
namespace CayleyDickson.Tower.Projection.Sixth

def tables : Fin 9 → Mask.Tree := ![
  Core0.table, Core1.table, Core2.table, Core3.table, Core4.table,
  Core5.table, Core6.table, Core7.table, Core8.table]

theorem checks (i : Fin 9) :
    (tables i).all (Mask.valid (walk (reps i)) keep (tables i) scale) = true := by
  rw [← Packed.test_eq _ _ column _ _ (fun r a => (masks r a).2.trans (masks r a).1.symm)]
  fin_cases i
  · exact Core0.checked
  · exact Core1.checked
  · exact Core2.checked
  · exact Core3.checked
  · exact Core4.checked
  · exact Core5.checked
  · exact Core6.checked
  · exact Core7.checked
  · exact Core8.checked

set_option maxRecDepth 4096 in
theorem starts : ∀ i,
    ((tables i).find (roots i)).isSome = true ∧
    ((tables i).data (roots i)).1 = amounts i ∧
    1#7 = finish 1#7 ((reps i).map axes) ∧
    ∀ a : BitVec 7, Mask.bits (roots i) a =
      decide (a ∈ ((walk (reps i)).flatMap fun (a,b,c) => [a,b,c]).toFinset) := by
  decide

theorem full_limit (i : Fin 9) :
    Tendsto (term (reps i)) atTop (𝓝 ((amounts i : ℝ) / scale)) := by
  obtain ⟨hs,hv,hc,hm⟩ := starts i
  have h := Mask.limit (walk (reps i)) keep (tables i) scale (by decide) (checks i) _ hs
  rw [hv, show (Mask.row keep : Fin 128 → BitVec 7 → Bool) = dot from
    funext fun r => funext fun a => (masks r a).1] at h
  refine h.congr fun n => ?_
  have e := mean_replay (walk (reps i)) dot n
    ((walk (reps i)).flatMap fun (a,b,c) => [a,b,c]).toFinset
    (Mask.bits (roots i)) 1 (fun a _ => hm a)
  rw [term_row, mean_walk _ _ _ hc dot linear]
  simpa only [one_mul, walk] using e

end CayleyDickson.Tower.Projection.Sixth
