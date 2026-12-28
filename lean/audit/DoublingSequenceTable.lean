/- SPDX-License-Identifier: Apache-2.0 -/
import GororobaMath.CayleyDickson.DoublingSequences

/-!
Prints the structure constants of `CayleyDickson.Tower.seqMul` over `ℤ`:
`lake env lean --run audit/DoublingSequenceTable.lean SEQ...` takes sequences of the digits `0` to
`3` and writes, for each, the line `seq SEQ` and then one line `p q c_0 … c_(D-1)` for each pair of
basis units, the coordinates of `e_p e_q`. `ci/compare_doubling_sequences.sh` compares the output
with `built` of `scripts/cd_doubling_formulas.py` of a gororoba-quantum checkout.
-/

open CayleyDickson Tower

def coords : (n : Nat) → Tower Int n → List Int
  | 0, x => [x]
  | n + 1, ⟨a, b⟩ => coords n a ++ coords n b

def table (digits : List (Fin 4)) : List String :=
  let n := digits.length
  let f : Fin n → Fin 4 := fun k => digits.get k
  (List.range (2 ^ n)).flatMap fun p => (List.range (2 ^ n)).map fun q =>
    String.intercalate " " ((toString p :: toString q :: []) ++
      (coords n (seqMul n f (e Int n (BitVec.ofNat n p)) (e Int n (BitVec.ofNat n q)))).map toString)

def digit (c : Char) : Option (Fin 4) :=
  if h : c.isDigit = true ∧ c.toNat - '0'.toNat < 4 then some ⟨c.toNat - '0'.toNat, h.2⟩ else none

def parse (s : String) : Option (List (Fin 4)) :=
  s.toList.mapM digit

def main (args : List String) : IO UInt32 := do
  for arg in args do
    match parse arg with
    | some ds =>
      IO.println s!"seq {arg}"
      for line in table ds do
        IO.println line
    | none =>
      IO.eprintln s!"DoublingSequenceTable: {arg} is not a sequence of the digits 0 to 3"
      return 2
  return 0
