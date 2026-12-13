/- SPDX-License-Identifier: Apache-2.0 -/
import GororobaMath.CayleyDickson.GramFifthMean

open CayleyDickson.Tower.Projection
open CayleyDickson.Tower.Projection.Fifth
open CayleyDickson.Tower.Projection.Quotient

private def removeZero : Mask.Tree → Mask.Tree
  | .empty => .empty
  | .node l k v p r => if k = 0 then r else .node (removeZero l) k v p r

private def witness := (table0.data 2).1.toNat
private def source := blocks (color table0 2)

-- The empty child has both signs. Removing it preserves the grouped sum.
set_option maxRecDepth 4096 in
example : (∑ r : Row, if 2 &&& keep r = 0 then Mask.sign (walk word0) keep 2 r else 0) = 0 := by
  decide
example : 2 &&& keep 1 = 0 := by decide
example : matchesRow (walk word0) keep table0 source witness 2 1 = true := by decide
example : matchesRow (walk word0) keep (removeZero table0) source witness 2 1 = false := by
  decide
example : matchesRow (walk word0) keep table0 source (witness ^^^ 64) 2 1 = false := by
  decide
example : matchesRow (walk word0) keep table0
    { source with moves := source.moves ^^^ (1 <<< (9 * (slot witness 1).val)) }
    witness 2 1 = false := by decide
example : matchesRow (walk word0) keep table0
    { source with moves := source.moves ^^^ (2 <<< (9 * (slot witness 1).val)) }
    witness 2 1 = false := by decide
example : ¬ valid blocks (scale + 1) 0 := by decide
example : ¬ valid (fun i => { blocks i with weight := (blocks i).weight + 1 }) scale 0 := by
  decide
example : ¬ valid (fun i => { blocks i with value := (blocks i).value + 1 }) scale 1 := by
  decide
example : verifies word2 (.full 0 id 2) = true := by decide
example : verifies word2 (.full 0 id 3) = false := by decide
example : verifies word2 (.full 0 (fun _ => 0) 2) = false := by decide
example : verifies word2 (.reject 2) = false := by decide

-- Flipping only the inverse entry preserves the forward child and sign.
private def badInverse := witness ^^^ (1 <<< (384 + 6 * (slot witness 1).val))
example : slot badInverse 1 = slot witness 1 := by decide
example : matchesRow (walk word0) keep table0 source badInverse 2 1 = false := by decide

-- A cyclic shift of the labels moves the trace origin.
example : permutes (fun i => i + 1) = false := by decide

private def short : List (Fin 5) := [1,1,2,2,3,3,4,4]
private def wrapped : Word := [5,1,1,2,2,3,3,4,4,5]
example : verifies wrapped (.shorten 9 id short) = true := by decide
example : verifies wrapped (.shorten 0 id short) = false := by decide
example : verifies [1,2,1,2,3,3,4,4,5,5] (.reject 2) = true := by decide
example : verifies [1,2,1,2,3,3,4,4,5] (.reject 2) = false := by decide

-- The antipodal word repeats its first half under every relabeling.
example (k : ℕ) (f : Fin 6 → Fin 6) : word2.rotate k ≠ word3.map f := by
  have h : ∀ i : Fin 10, (word2.rotate i.val).take 5 ≠ (word2.rotate i.val).drop 5 := by
    decide
  have hn := h ⟨k % word2.length, Nat.mod_lt _ (by decide : 0 < word2.length)⟩
  change (word2.rotate (k % word2.length)).take 5 ≠
    (word2.rotate (k % word2.length)).drop 5 at hn
  rw [List.rotate_mod] at hn
  intro e
  rw [e] at hn
  exact hn rfl
