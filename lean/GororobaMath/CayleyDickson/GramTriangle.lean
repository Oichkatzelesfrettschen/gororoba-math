/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GramCertificate

/-!
# Signed transition table for the word abcabc

Generate with ci/gram_transfer.py --emit-triangle. Bit zero starts the walk.
The three labels use bits one through three. Each row assigns those four bits.
-/

@[expose] public section

open Filter Topology

namespace CayleyDickson.Tower.Projection

def triangle := edges false 1#4 [2, 4, 8, 2, 4, 8]

def triangleRow (r : Fin 16) (a : BitVec 4) : Bool :=
  (a[0] && r.val.testBit 0) ^^ (a[1] && r.val.testBit 1) ^^
  (a[2] && r.val.testBit 2) ^^ (a[3] && r.val.testBit 3)

def triangleStart := (triangle.flatMap fun (a,b,c) => [a,b,c]).toFinset

def triangleTable : Table (BitVec 4) where
  states := {∅,
    {8},
    {4},
    {4, 8},
    {2},
    {2, 8},
    {2, 4},
    {2, 4, 8},
    {1},
    {9},
    {1, 8, 9},
    {13},
    {8, 13},
    {1, 4},
    {4, 9, 13},
    {1, 13},
    {1, 4, 8, 9, 13},
    {3},
    {3, 8},
    {7},
    {15},
    {7, 8, 15},
    {3, 4, 7},
    {4, 15},
    {3, 15},
    {3, 4, 7, 8, 15},
    {1, 2, 3},
    {2, 9},
    {3, 9},
    {1, 2, 3, 8, 9},
    {2, 7},
    {2, 13, 15},
    {7, 13},
    {2, 7, 8, 13, 15},
    {1, 7},
    {9, 15},
    {1, 15},
    {7, 9},
    {1, 7, 8, 9, 15},
    {3, 13},
    {3, 8, 13},
    {1, 2, 3, 4, 7},
    {2, 4, 9, 13, 15},
    {1, 4, 15},
    {3, 4, 7, 9, 13},
    {1, 2, 3, 13, 15},
    {2, 7, 9},
    {1, 7, 13},
    {3, 9, 15},
    {1, 2, 3, 4, 7, 8, 9, 13, 15}}
  scale := 21
  value s :=
    if s = ∅ then 21 else
    if s = {4, 8} then 7 else
    if s = {2, 8} then 7 else
    if s = {2, 4} then 7 else
    if s = {2, 4, 8} then 6 else
    if s = {8, 13} then 7 else
    if s = {1, 4} then 7 else
    if s = {1, 13} then 7 else
    if s = {3, 8} then 7 else
    if s = {4, 15} then 7 else
    if s = {3, 15} then 7 else
    if s = {2, 9} then 7 else
    if s = {3, 9} then 7 else
    if s = {2, 7} then 7 else
    if s = {7, 13} then 7 else
    if s = {1, 7} then 7 else
    if s = {9, 15} then 7 else
    if s = {1, 15} then 7 else
    if s = {7, 9} then 7 else
    if s = {3, 13} then 7 else
    if s = {3, 8, 13} then -6 else
    if s = {1, 4, 15} then -6 else
    if s = {2, 7, 9} then -6 else
    if s = {1, 7, 13} then 6 else
    if s = {3, 9, 15} then 6 else
    0

/-- The 50 states give 800 row checks. The initial kernel run took 11.93 seconds. -/
theorem triangle_valid : accepts triangle triangleRow triangleTable = true ∧
    triangleStart ∈ triangleTable.states ∧ triangleTable.value triangleStart = 0 := by
  decide +kernel

theorem triangle_limit : Tendsto (fun n : ℕ =>
    ((averageStep triangle triangleRow)^[n] (fun _ => 1)) triangleStart) atTop (𝓝 0) := by
  have h := certificate_limit triangle triangleRow triangleTable triangle_valid.1
    triangleStart triangle_valid.2.1
  simpa only [triangle_valid.2.2, Int.cast_zero, zero_div] using h

end CayleyDickson.Tower.Projection
