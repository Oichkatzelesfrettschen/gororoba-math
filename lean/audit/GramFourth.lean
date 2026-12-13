/- SPDX-License-Identifier: Apache-2.0 -/
import GororobaMath.CayleyDickson.GramFourthMean

open CayleyDickson.Tower.Projection
open CayleyDickson.Tower.Projection.Fourth

private def alter (s : ℕ) (f : Mask.Tree → ℤ → ℕ → Mask.Tree → Mask.Tree) :
    Mask.Tree → Mask.Tree
  | .empty => .empty
  | .node l k v p r =>
    if s = k then f l v p r
    else if s < k then .node (alter s f l) k v p r else .node l k v p (alter s f r)

private def changeZero (v : ℤ) (p : ℕ) :=
  alter 0 (fun l _ _ r => .node l 0 v p r) table

example : Mask.valid walk keep table scale 0 = true := by decide
example : Mask.valid walk keep table scale 2 = true := by decide
example : Mask.valid walk keep (changeZero (scale - 1) 0) scale 0 = false := by decide
example : Mask.valid walk keep (changeZero scale 1) scale 0 = false := by decide
example : Mask.valid walk keep (changeZero 0 0) 0 0 = false := by decide
example : Mask.valid walk keep (changeZero (-1) 0) (-1) 0 = false := by decide
example : Mask.valid walk keep (alter 0 (fun _ _ _ r => r) table) scale 2 = false := by decide
example : Mask.valid walk keep
    (alter 2 (fun l v p r => .node l 2 (v + 1) p r) table) scale 2 = false := by decide
example : Mask.valid ([] : List (Edge (BitVec 5))) keep table scale 2 = false := by decide
example : Mask.Tree.ordered 0 (2^32) (.node table root numerator 12 .empty) = false := by
  decide
example : Mask.row (fun r => keep r ^^^ 2) 0 1#5 ≠ dot 0 1#5 := by decide
example : (trivialWords ++ triangles ++ cores).Nodup ∧
    (trivialWords ++ triangles ++ cores).length = 24 := by decide
