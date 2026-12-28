/- SPDX-License-Identifier: Apache-2.0 -/
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/-
Notice of modification (Apache-2.0 section 4(b)): one section taken from
https://github.com/TauCetiProject/TauCeti at commit 98f1a4b6, file
TauCeti/Data/Fin/Basic.lean.
Changed on 2026-12-22 for Lean 4.38.0-rc2 and Mathlib v4.38.0-rc2: the other declarations are
left out.
The notices of the source are in docs/upstream-ports.md.
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Algebra.Group.Units.Equiv

/-! # The three indices of a triple

An index of `Fin 3` other than `i` is `i + 1` or `i + 2`, and the shifts by one and two compose
cyclically, so a sum over `Fin 3` may start at any index.
-/

public section

namespace TauCeti

/-! ### Cyclic index arithmetic in `Fin 3` -/

/-- **A distinct index of `Fin 3` is one of the two shifts of the other.** -/
theorem eq_add_one_or_eq_add_two_fin_three {i j : Fin 3} (h : i ≠ j) : i = j + 1 ∨ i = j + 2 := by
  revert h; revert i j; decide

/-- **Two functions on `Fin 3` agreeing at an index and at its two shifts are equal.** -/
theorem funext_fin_three {α : Sort*} {f g : Fin 3 → α} (i : Fin 3) (h₀ : f i = g i)
    (h₁ : f (i + 1) = g (i + 1)) (h₂ : f (i + 2) = g (i + 2)) : f = g := by
  funext j
  obtain rfl | hj := eq_or_ne j i
  · exact h₀
  obtain rfl | rfl := eq_add_one_or_eq_add_two_fin_three hj
  exacts [h₁, h₂]

/-- **Shifting an index of `Fin 3` by one twice is shifting it by two.** -/
theorem add_one_add_one_fin_three (j : Fin 3) : j + 1 + 1 = j + 2 := by revert j; decide

/-- **Shifting an index of `Fin 3` by one and then by two returns to it.** -/
theorem add_one_add_two_fin_three (j : Fin 3) : j + 1 + 2 = j := by revert j; decide

/-- **Shifting an index of `Fin 3` by two and then by one returns to it.** -/
theorem add_two_add_one_fin_three (j : Fin 3) : j + 2 + 1 = j := by revert j; decide

/-- **Shifting an index of `Fin 3` by two twice is shifting it by one.** -/
theorem add_two_add_two_fin_three (j : Fin 3) : j + 2 + 2 = j + 1 := by revert j; decide

/-- **A sum over `Fin 3` read off starting from an arbitrary index.** -/
theorem sum_fin_three_rotate {M : Type*} [AddCommMonoid M] (f : Fin 3 → M) (j : Fin 3) :
    ∑ m, f m = f j + f (j + 1) + f (j + 2) := by
  have h : ∑ m : Fin 3, f (j + m) = ∑ m : Fin 3, f m :=
    Fintype.sum_equiv (Equiv.addLeft j) _ _ fun _ => rfl
  rw [← h, Fin.sum_univ_three, add_zero]

end TauCeti
