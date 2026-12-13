/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GramFifthPartition
public import GororobaMath.CayleyDickson.GramFifthRows

/-!
# Identification of the four signed walk averages with the quotient
-/

@[expose] public section

open Filter Topology

namespace CayleyDickson.Tower.Projection.Fifth
open CayleyDickson.Tower.Projection.Quotient

def tables : Fin 4 → Mask.Tree := ![table0,table1,table2,table3]

def roots : Fin 4 → ℕ := ![root0,root1,root2,root3]

def initial (i : Fin 4) := color (tables i) (roots i)

theorem aligned_all (i : Fin 4) :
    (tables i).all (aligned (walk (representative i)) keep (tables i) blocks) = true := by
  fin_cases i
  · exact align0
  · exact align1
  · exact align2
  · exact align3

theorem starts : ∀ i,
    (tables i).ordered 0 (2^64) = true ∧
    ((tables i).find (roots i)).isSome = true ∧
    (blocks (initial i)).value = amounts i ∧
    1#6 = finish 1#6 ((representative i).map axes) ∧
    ∀ a : BitVec 6, Mask.bits (roots i) a =
      decide (a ∈ ((walk (representative i)).flatMap fun (a,b,c) => [a,b,c]).toFinset) := by
  decide

theorem finite_core (i : Fin 4) (n : ℕ) :
    term (representative i) n =
      ((transfer blocks scale equations).step^[n] (fun _ => 1)) (initial i) := by
  obtain ⟨_, hs, _, hc, hm⟩ := starts i
  have h := agreement _ keep _ blocks scale equations (aligned_all i) n _ hs 1
  rw [show (Mask.row keep : Fin 64 → BitVec 6 → Bool) = dot from
    funext fun r => funext (masks r)] at h
  have e := mean_replay (walk (representative i)) dot n
    ((walk (representative i)).flatMap fun (a,b,c) => [a,b,c]).toFinset
    (Mask.bits (roots i)) 1 (fun a _ => hm a)
  rw [term_row, mean_walk _ _ _ hc dot linear]
  simpa only [one_mul, walk, axes, initial] using e.symm.trans h

/-- The two negative cores have the same mean for every tower level. -/
theorem negative_pair (n : ℕ) : term word2 n = term word3 n := by
  change term (representative 2) n = term (representative 3) n
  rw [finite_core, finite_core, show initial 2 = initial 3 by decide]

theorem full_limit (i : Fin 4) :
    Tendsto (term (representative i)) atTop (𝓝 ((amounts i : ℝ) / scale)) := by
  have h := Quotient.limit blocks scale equations (by decide) (initial i)
  rw [(starts i).2.2.1] at h
  exact h.congr fun n => (finite_core i n).symm

end CayleyDickson.Tower.Projection.Fifth
