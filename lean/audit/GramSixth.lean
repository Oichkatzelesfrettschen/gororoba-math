/- SPDX-License-Identifier: Apache-2.0 -/
import GororobaMath.CayleyDickson.GramSixthMean

open CayleyDickson.Tower.Projection
open CayleyDickson.Tower.Projection.Sixth

private def removeZero : Mask.Tree → Mask.Tree
  | .empty => .empty
  | .node l k v p r => if k = 0 then r else .node (removeZero l) k v p r

-- The empty child contributes zero in aggregate. Its membership still matters.
set_option maxRecDepth 4096 in
example : Core0.check 2 = true := by decide
example : 2 &&& keep 1 = 0 := by decide
example : (Core0.table.data 2).1 = 0 := by decide
example : (Core0.table.data 0).1 = scale := by decide
example : Packed.test (walk word0) keep column (removeZero Core0.table) scale 2 = false := by
  decide
set_option maxRecDepth 4096 in
example : Packed.test (walk word0) keep column Core0.table (scale + 1) 0 = false := by
  decide

private def corrupt (a : BitVec 7) := if a = 1 then column a ^^^ 4 else column a
example : (corrupt 1).testBit 2 ≠ dot 2 1 := by decide
set_option maxRecDepth 4096 in
example : Packed.test (walk word0) keep corrupt Core0.table scale 0 = false := by decide
example : Mask.row (fun r => keep r ^^^ 2) 0 1#7 ≠ dot 0 1 := by decide
example : (Core2.table.data (roots 2)).1 ≠ -amounts 2 := by decide
example : ∀ k : Fin 12, normalized (word1.reverse.rotate k.val) ≠ normalized word1 := by
  decide
example : verifies word1.reverse (.full true 0 id 1) = true := by decide
example : verifies word1.reverse (.full false 0 id 1) = false := by decide
example : verifies word1 (.full false 0 id 0) = false := by decide
example : verifies word1 (.full false 0 (fun _ => 0) 1) = false := by decide
example : verifies word1 (.reject 2) = false := by decide
example : verifies [1,2,1,2,3,3,4,4,5,5,6,6] (.reject 2) = true := by decide
example : verifies [1,2,1,2,3,3,4,4,5,5,6] (.reject 2) = false := by decide

private def short : Fifth.Word := [1,1,2,2,3,3,4,4,5,5]
private def wrapped : Word := [6,1,1,2,2,3,3,4,4,5,5,6]
example : verifies wrapped (.shorten 11 id short) = true := by decide
example : verifies wrapped (.shorten 0 id short) = false := by decide
