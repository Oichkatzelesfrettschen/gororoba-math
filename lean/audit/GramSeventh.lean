/- SPDX-License-Identifier: Apache-2.0 -/
import GororobaMath.CayleyDickson.GramCanonical
import GororobaMath.CayleyDickson.GramSeventhFold
import GororobaMath.CayleyDickson.GramDigitFold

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

-- Opposite signs cancel the value. Both rows still contribute population.
example : Packed.scan 2 (fun _ : Fin 2 => some (7,3)) 2 le_rfl = some (0,6) := by decide
example : Packed.scan 2 (fun _ : Fin 2 => none) 2 le_rfl = none := by decide
example : Packed.scan 2 ![some (7,3), none] 2 le_rfl = none := by decide
example : Packed.scan 2 ![none, some (7,3)] 2 le_rfl = none := by decide
example : Packed.scan 2 ![some (7,3), some (-2,4)] 2 le_rfl = some (9,7) := by decide

example : (mask 128).testBit 128 = false := by decide
example : (mask 128).testBit 127 = true := by decide
example : (mask 0).testBit 256 = false := by decide
example : (column 129).testBit 129 = false := by decide
example : (column 129).testBit 128 = true := by decide
example : fastAccepts mask column = accepts := numbered_accepts

private def emptyState : Mask.Tree := .node .empty 0 commonScale 0 .empty
example : Packed.fused ([] : List (Edge (BitVec 8))) (fun _ : Fin 2 => 0)
    column emptyState commonScale 0 = true := by decide
example : Packed.fused ([] : List (Edge (BitVec 8))) (fun _ : Fin 2 => 0)
    column .empty commonScale 0 = false := by decide
example : fastAccepts mask column [] 0 .empty = false := by decide

private def sparse : Mask.Tree :=
  .node (.node .empty 0 5 0 .empty) 9 (-7) 2 (.node .empty 13 0 4 .empty)

example : Packed.findKey sparse (6 &&& 9) = some (5,0) := by decide +kernel
example : Packed.findKey sparse (13 &&& 11) = some (-7,2) := by decide +kernel
example : Packed.findKey sparse (13 &&& 3) = none := by decide +kernel
example : Packed.scan 2 (fun i : Fin 2 => Packed.findKey sparse (13 &&& ![11,9] i))
    2 le_rfl = some (0,4) := by decide +kernel

-- The parent has weight four. The two children saturate its population bound.
private def signedPair (masks : Fin 2 → ℕ) : Bool :=
  Packed.fused [(0#8,0#8,0#8)] masks (fun _ => 2) sparse 5 13

example : Packed.findKey sparse (15 &&& 13) = some (0,4) := by decide +kernel
example : signedPair ![11,9] = true := by decide +kernel
example : signedPair ![3,1] = false := by decide +kernel
example : Packed.scan 2 (fun i : Fin 2 => Packed.findKey sparse (13 &&& ![3,1] i))
    2 le_rfl = none := by decide +kernel

-- All 256 rows attain the upper bias boundary at the terminal state.
example : Digit.check [] mask column emptyState commonScale 0 = true := by decide +kernel
example : Digit.check [] mask column .empty commonScale 0 = false := by decide +kernel
example : Digit.charge 5 true (some (5,0)) = 1 := by decide +kernel
example : Digit.charge 5 false (some (6,1)) = 0 := by decide +kernel
example : Digit.charge 5 true (some (-6,1)) = 0 := by decide +kernel

private def digitPair (masks : Fin 256 → ℕ) : Bool :=
  Digit.check [(0#8,0#8,0#8)] masks (fun _ => 2^128-1) sparse 5 13

example : digitPair (fun _ => 9) = false := by decide +kernel
example : digitPair (fun _ => 1) = false := by decide +kernel

private def balanced (p : ℕ) : Mask.Tree :=
  .node .empty 9 (-5) p (.node .empty 13 0 4 .empty)

private def balancedCheck (p : ℕ) (masks : Fin 256 → ℕ) : Bool :=
  Digit.check [(0#8,0#8,0#8)] masks (fun _ => 2^128-1) (balanced p) 5 13

example : balancedCheck 2 (fun _ => 9) = true := by decide +kernel
example : balancedCheck 3 (fun _ => 9) = false := by decide +kernel
example : balancedCheck 2 (fun i => if i.val % 128 = 0 then 1 else 9) = false := by decide +kernel

-- A parent below -d would clip to the same biased value as -d.
private def lowerBoundary (v : ℤ) : Mask.Tree :=
  .node .empty 9 (-5) 2 (.node .empty 13 v 4 .empty)

example : Digit.check [] (fun _ => 9) column (lowerBoundary (-5)) 5 13 = true := by decide +kernel
example : Digit.check [] (fun _ => 9) column (lowerBoundary (-6)) 5 13 = false := by decide +kernel
example : Digit.check [] mask column (.node .empty 0 0 0 .empty) 0 0 = false := by decide +kernel
