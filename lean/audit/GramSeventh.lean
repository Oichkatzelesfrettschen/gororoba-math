/- SPDX-License-Identifier: Apache-2.0 -/
import GororobaMath.CayleyDickson.GramCanonical

open CayleyDickson.Tower.Projection
open CayleyDickson.Tower.Projection.Seventh

private def selectOne : Row := fun i => decide (i = 1)

example : pairing 1 0 0 0 0 0 = [1,2,1,2,3,3,4,4,5,5,6,6,7,7] := by decide
example : value 1 0 0 0 0 0 = 0 := by
  apply same_parity 1 0 0 0 0 0 [] [2] [2,3,3,4,4,5,5,6,6,7,7] 1 <;> decide

example : terminal (dot selectOne) false 1#8 ((pairing 1 0 0 0 0 0).map axes) = true := by decide
example : terminal (dot selectOne) false 1#8 ((pairing 0 0 0 0 0 0).map axes) = false := by decide
example : terminal (dot selectOne) false 1#8 ((pairing 2 0 0 0 0 0).map axes) = false := by decide

example : pairing 0 0 0 0 0 0 = [1,1,2,2,3,3,4,4,5,5,6,6,7,7] := by decide
example : pairing 2 0 0 0 0 0 = [1,2,2,1,3,3,4,4,5,5,6,6,7,7] := by decide

example : ¬ survives (pairing 1 0 0 0 0 0) := by
  intro h
  have ht := h selectOne
  exact Bool.noConfusion ((by decide :
    terminal (dot selectOne) false 1#8 ((pairing 1 0 0 0 0 0).map axes) = true).symm.trans ht)

example : survives (pairing 0 0 0 0 0 0) := by
  intro r
  have pair (j a : BitVec 8) (w : List (BitVec 8)) :
      terminal (dot r) false j (a :: a :: w) = terminal (dot r) false j w := by
    rw [terminal_cons _ (linear r), terminal_cons _ (linear r), linear]
    simp only [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor, Bool.not_not]
    cases dot r a <;> cases dot r j <;> simp
  rw [show pairing 0 0 0 0 0 0 = [1,1,2,2,3,3,4,4,5,5,6,6,7,7] by decide]
  simp only [List.map_cons, List.map_nil, pair]
  rfl

example : Nat.card Survivor = 5040 := survivor_count

example : moment = ∑ v : CayleyDickson.Tower.Projection.Seventh.Ordering, canonicalValue v :=
  canonical_sum

example : canonical ⟨[2,1,3,4,5,6,7], List.Perm.swap _ _ _⟩ =
    pairing 2 0 0 0 0 0 := by decide
