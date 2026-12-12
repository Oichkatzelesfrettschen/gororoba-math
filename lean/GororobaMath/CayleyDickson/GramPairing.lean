/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Data.Fintype.Prod

/-!
# Opposite-parity pairings and two-trace closure

The two copies of the index type are the even and odd positions. A pairing
that switches parity is an involution carrying each copy to the other.
For two traces, use an additive label group and single out one crossing
label. In a binary vector space subtraction and addition agree.
-/

@[expose] public section

namespace GramLimit

/-- The two maps exchange the parity classes. Their compositions close each pair. -/
structure Pairing (ι : Type*) where
  even : ι → ι
  odd : ι → ι
  closeEven : Function.LeftInverse odd even
  closeOdd : Function.RightInverse odd even

/-- Read the odd partners of the even positions. -/
def parityEquiv (ι : Type*) : Pairing ι ≃ Equiv.Perm ι where
  toFun p := ⟨p.even, p.odd, p.closeEven, p.closeOdd⟩
  invFun p := ⟨p, p.symm, p.symm_apply_apply, p.apply_symm_apply⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (k : ℕ) : Fintype (Pairing (Fin k)) :=
  Fintype.ofEquiv _ (parityEquiv (Fin k)).symm

theorem pairing_card (k : ℕ) :
    Fintype.card (Pairing (Fin k)) = Nat.factorial k := by
  rw [Fintype.card_congr (parityEquiv (Fin k)), Fintype.card_perm, Fintype.card_fin]

theorem seventh_card : Fintype.card (Pairing (Fin 7)) = 5040 := by
  rw [pairing_card]
  decide

variable {X G : Type*} [AddGroup G]

/-- The other labels determine the pivot, including assignments with repetitions. -/
def closureEquiv (rest : X → G) :
    {p : X × G // p.2 + rest p.1 = 0} ≃ X where
  toFun p := p.val.1
  invFun x := ⟨(x, -rest x), neg_add_cancel _⟩
  left_inv p := by
    apply Subtype.ext
    exact Prod.ext rfl (eq_neg_of_add_eq_zero_left p.property).symm
  right_inv _ := rfl

theorem closure_card [Fintype X] [Fintype G] [DecidableEq G] (rest : X → G) :
    Fintype.card {p : X × G // p.2 + rest p.1 = 0} * Fintype.card G =
      Fintype.card (X × G) := by
  rw [Fintype.card_congr (closureEquiv rest), Fintype.card_prod]

end GramLimit
