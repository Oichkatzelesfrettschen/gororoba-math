/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GramMask

/-!
# Simultaneous evaluation of the doubling signs

Bit r of a column is the dot product with row r. Each state evaluates
the edge formula once across all rows. The child equations retain
every row, including those of opposite sign at the same child.
-/

@[expose] public section
namespace CayleyDickson.Tower.Projection.Packed
open Mask

variable {m n : ℕ}

def signs (col : BitVec m → ℕ) (s : ℕ) : List (Edge (BitVec m)) → ℕ
  | [] => 0
  | (a,b,c) :: w =>
    let p := col a
    let q := col b
    let f := if bits s b then p &&& q
      else if bits s a || bits s c then p ^^^ (p &&& q) else p ||| q
    f ^^^ signs col s w

theorem bit (col : BitVec m → ℕ) (s r : ℕ) (w : List (Edge (BitVec m))) :
    (signs col s w).testBit r = parity (flip (bits s) (fun a => (col a).testBit r)) w := by
  induction w with
  | nil => simp [signs, parity]
  | cons e w ih =>
    obtain ⟨a,b,c⟩ := e
    have aux : ∀ p q : Bool, (p ^^ (p && q)) = (p && !q) := by decide
    simp only [signs, Nat.testBit_xor, ih, parity, flip]
    split_ifs <;> simp [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, aux]

def test (w : List (Edge (BitVec m))) (keep : Fin n → ℕ) (col : BitVec m → ℕ)
    (t : Tree) (d : ℤ) (s : ℕ) : Bool :=
  let z := signs col s w
  decide (0 < d ∧
    (∀ r, (t.find (s &&& keep r)).isSome = true) ∧
    2 * (∑ r, (t.data (s &&& keep r)).2) ≤ n * (t.data s).2 ∧
    (∑ r, (if z.testBit r.val then -1 else 1 : ℤ) * (t.data (s &&& keep r)).1) =
      (t.data s).1 * n ∧
    |d - (t.data s).1| ≤ 2 * ((t.data s).2 : ℤ) * d)

theorem test_eq (w : List (Edge (BitVec m))) (keep : Fin n → ℕ) (col : BitVec m → ℕ)
    (t : Tree) (d : ℤ)
    (h : ∀ (r : Fin n) a, (col a).testBit r.val = row keep r a) :
    test w keep col t d = valid w keep t d := by
  funext s
  have hs (r : Fin n) : (signs col s w).testBit r.val = parity (flip (bits s) (row keep r)) w := by
    rw [bit, show (fun a => (col a).testBit r.val) = row keep r from funext (h r)]
  simp only [test, valid, Fintype.card_fin, Mask.sign, hs]

end CayleyDickson.Tower.Projection.Packed
