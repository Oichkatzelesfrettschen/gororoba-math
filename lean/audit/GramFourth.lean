/- SPDX-License-Identifier: Apache-2.0 -/
import GororobaMath.CayleyDickson.GramFourth

open CayleyDickson.Tower.Projection
open CayleyDickson.Tower.Projection.Fourth

private def replaceZero (z : Mask.Tree) : Mask.Tree → Mask.Tree
  | .empty => .empty
  | .node l k v p r => if k = 0 then z else .node (replaceZero z l) k v p r

private def changeZero (v : ℤ) (p : ℕ) :=
  replaceZero (.node .empty 0 v p .empty) table

example : Mask.valid walk keep table scale 0 = true := by decide
example : Mask.valid walk keep (changeZero (scale - 1) 0) scale 0 = false := by decide
example : Mask.valid walk keep (changeZero scale 1) scale 0 = false := by decide
example : Mask.valid walk keep (replaceZero .empty table) scale 2 = false := by decide
example : Mask.valid walk keep table 0 0 = false := by decide
example : Mask.Tree.ordered 0 (2^32) (.node table root numerator 12 .empty) = false := by
  decide
example : Mask.row (fun r => keep r ^^^ 2) 0 1#5 ≠ dot 0 1#5 := by decide
