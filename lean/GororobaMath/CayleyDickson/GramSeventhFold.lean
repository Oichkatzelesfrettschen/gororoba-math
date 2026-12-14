/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GramSeventhTransfer
public import GororobaMath.CayleyDickson.GramChildFold

/-!
# Numbered rows for seventh-order transfer

The starting vertex occupies bit zero. Bits one through seven assign the
seven labels. The column of a form reads its dot products in row order.
-/

@[expose] public section
namespace CayleyDickson.Tower.Projection.Seventh

def numbered (i : Fin 256) : Row := fun j => i.val.testBit j.val

theorem numbered_injective : Function.Injective numbered := by
  intro i j h
  have eq : (BitVec.ofFin i : BitVec 8) = BitVec.ofFin j := by
    apply BitVec.eq_of_getElem_eq_iff.mpr
    intro k hk
    rw [BitVec.getElem_eq_testBit_toNat, BitVec.getElem_eq_testBit_toNat]
    exact congrFun h ⟨k,hk⟩
  exact Fin.ext (congrArg BitVec.toNat eq)

noncomputable def numbering : Fin 256 ≃ Row :=
  Equiv.ofBijective numbered (by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨numbered_injective, by simp [Row]⟩)

def fastAccepts (masks : Fin 256 → ℕ) (cols : BitVec 8 → ℕ)
    (w : Word) (z : ℤ) (t : Mask.Tree) : Bool :=
  decide (1#8 = finish 1#8 (w.map axes)) &&
    (t.find (root w)).isSome && decide ((t.data (root w)).1 = z) &&
    t.all (Packed.fused (walk w) masks cols t commonScale)

theorem fastAccepts_eq (masks : Fin 256 → ℕ) (cols : BitVec 8 → ℕ)
    (hm : ∀ i, masks i = keep (numbered i))
    (hc : ∀ (i : Fin 256) a, (cols a).testBit i.val = dot (numbered i) a) :
    fastAccepts masks cols = accepts := by
  have h (i : Fin 256) (a : BitVec 8) : (cols a).testBit i.val = Mask.row masks i a := by
    rw [hc, ← read_row]
    simp only [Mask.row, hm]
  funext w z t
  rw [fastAccepts, Packed.fused_valid numbering keep masks cols hm h]
  rfl

theorem verified_of_fast (masks : Fin 256 → ℕ) (cols : BitVec 8 → ℕ)
    (hm : ∀ i, masks i = keep (numbered i))
    (hc : ∀ (i : Fin 256) a, (cols a).testBit i.val = dot (numbered i) a)
    (tables : Fin 43 → Mask.Tree)
    (ok : ∀ i, fastAccepts masks cols (representatives i) (amounts i) (tables i) = true) :
    Verified tables := by
  rw [fastAccepts_eq masks cols hm hc] at ok
  exact ok

def stripe (j : Fin 8) : ℕ :=
  let b := 2 ^ (2 ^ j.val)
  ((2^256 - 1) / (b + 1)) * b

/-- The 8 × 256 stripe bits check in a 7 s module run with Lean 4.35.0. -/
theorem stripe_bit : ∀ (j : Fin 8) (i : Fin 256),
    (stripe j).testBit i.val = numbered i j := by decide +kernel

def selected (a : BitVec 8) (j : Fin 8) : ℕ :=
  if a.toNat.testBit j.val then stripe j else 0

def column (a : BitVec 8) : ℕ :=
  selected a 0 ^^^ selected a 1 ^^^ selected a 2 ^^^ selected a 3 ^^^
  selected a 4 ^^^ selected a 5 ^^^ selected a 6 ^^^ selected a 7

theorem selected_bit (a : BitVec 8) (j : Fin 8) (i : Fin 256) :
    (selected a j).testBit i.val = (a.toNat.testBit j.val && numbered i j) := by
  unfold selected
  split <;> rename_i h <;> simp [h, stripe_bit]

theorem column_bit (i : Fin 256) (a : BitVec 8) :
    (column a).testBit i.val = dot (numbered i) a := by
  simp only [column, Nat.testBit_xor, selected_bit, dot, BitVec.getElem_eq_testBit_toNat]
  rfl

def mask (i : Fin 256) : ℕ := ((2^256 - 1) ^^^ column (BitVec.ofFin i)) % 2^256

theorem mask_eq (i : Fin 256) : mask i = keep (numbered i) := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [mask, Nat.testBit_mod_two_pow]
  by_cases hk : k < 256
  · let a : BitVec 8 := BitVec.ofFin ⟨k,hk⟩
    have e := read_form (fun b => !dot (numbered i) b) a
    change (keep (numbered i)).testBit k = _ at e
    rw [e, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, decide_eq_true hk,
      show (column (BitVec.ofFin i)).testBit k = dot (numbered ⟨k,hk⟩) (BitVec.ofFin i)
        from column_bit ⟨k,hk⟩ _]
    simp [a, dot, numbered, BitVec.getElem_eq_testBit_toNat, Bool.and_comm]
  · rw [keep, encodeForms, BitVec.testBit_toNat, BitVec.getLsbD_of_ge _ _ (by
      rw [List.length_ofFn]
      exact Nat.le_of_not_lt hk)]
    simp [hk]

theorem numbered_accepts : fastAccepts mask column = accepts :=
  fastAccepts_eq mask column mask_eq column_bit

end CayleyDickson.Tower.Projection.Seventh
