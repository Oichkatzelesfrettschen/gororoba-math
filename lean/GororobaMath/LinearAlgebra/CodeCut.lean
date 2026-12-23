/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.ZMod.Basic
public import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Subgroup flattenings over arbitrary fields

A nonempty row is a coset of the vertical kernel. Two intersecting rows
therefore coincide. Representatives give an identity minor even when a
block size vanishes in the coefficient field.
-/

@[expose] public section

noncomputable section
namespace CodeCut

variable {A B : Type} [AddCommGroup A] [AddCommGroup B]
variable (C : AddSubgroup (A × B))

def support (a : A) : Set B := {b | (a, b) ∈ C}
abbrev left := Set.range (fun p : C => p.val.1)
abbrev right := Set.range (fun p : C => p.val.2)
abbrev labels := Set.range (fun p : C => support C p.val.1)

private theorem same {x y : A} {b : B} (h : (x, b) ∈ C) (g : (y, b) ∈ C) :
    support C x = support C y := by
  have go {u v : A} (p : (u, b) ∈ C) (q : (v, b) ∈ C) : support C u ⊆ support C v := by
    intro z hz
    change (u, z) ∈ C at hz
    simpa [support] using C.add_mem (C.sub_mem q p) hz
  exact Set.Subset.antisymm (go h g) (go g h)

private def rep (l : labels C) : C := l.property.choose
private theorem rep_eq (l : labels C) : support C (rep C l).val.1 = l.val :=
  l.property.choose_spec

private def origin (a : left C) : B := a.property.choose.val.2

private theorem base (a : left C) : (a.val, origin C a) ∈ C := by
  have h := a.property.choose.property
  rw [← a.property.choose_spec]
  exact h

private def shift (a : A) (b : B) (h : (a, b) ∈ C) : support C 0 ≃ support C a where
  toFun z := ⟨b + z.val, by
    have hz : (0, z.val) ∈ C := z.property
    simpa [support] using C.add_mem h hz⟩
  invFun z := ⟨z.val - b, by
    have hz : (a, z.val) ∈ C := z.property
    simpa [support] using C.sub_mem hz h⟩
  left_inv z := by ext; simp
  right_inv z := by ext; simp

private def overLeft : (a : left C) × support C a.val ≃ C where
  toFun x := ⟨(x.1.val, x.2.val), x.2.property⟩
  invFun p := ⟨⟨p.val.1, p, rfl⟩, ⟨p.val.2, p.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def overLabels : (l : labels C) × support C (rep C l).val.1 ≃ right C := by
  let f : ((l : labels C) × support C (rep C l).val.1) → right C :=
    fun x => ⟨x.2.val, ⟨((rep C x.1).val.1, x.2.val), x.2.property⟩, rfl⟩
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨l, b⟩ ⟨m, d⟩ h
    have e : b.val = d.val := congrArg Subtype.val h
    have g : ((rep C m).val.1, b.val) ∈ C := e.symm ▸
      (show ((rep C m).val.1, d.val) ∈ C from d.property)
    have eq : l = m := Subtype.ext ((rep_eq C l).symm.trans
      ((same C b.property g).trans (rep_eq C m)))
    subst m
    exact congrArg (Sigma.mk l) (Subtype.ext e)
  · rintro ⟨b, p, rfl⟩
    let l : labels C := ⟨support C p.val.1, p, rfl⟩
    have h : p.val.2 ∈ support C (rep C l).val.1 := by
      rw [rep_eq]
      exact p.property
    exact ⟨⟨l, ⟨_, h⟩⟩, rfl⟩

theorem cardinality :
    Nat.card C * Nat.card (labels C) = Nat.card (left C) * Nat.card (right C) := by
  have h := Nat.card_congr ((Equiv.sigmaEquivProd (left C) (support C 0)).symm.trans
    ((Equiv.sigmaCongrRight (fun a => shift C a.val (origin C a) (base C a))).trans (overLeft C)))
  have g := Nat.card_congr ((Equiv.sigmaEquivProd (labels C) (support C 0)).symm.trans
    ((Equiv.sigmaCongrRight (fun l => shift C _ _ (rep C l).property)).trans (overLabels C)))
  rw [Nat.card_prod] at h g
  rw [← h, ← g]
  ac_rfl

variable (K : Type) [Field K] [Finite A] [Fintype B]

open Classical in
def flatten : Matrix A B K := Matrix.of fun a b => if (a, b) ∈ C then 1 else 0

theorem rank_labels : (flatten C K).rank = Nat.card (labels C) := by
  classical
  let := Fintype.ofFinite (labels C)
  rw [Nat.card_eq_fintype_card]
  let L : Matrix A (labels C) K := Matrix.of fun a l => if support C a = l.val then 1 else 0
  let R : Matrix (labels C) B K := Matrix.of fun l b => if b ∈ l.val then 1 else 0
  have eq : flatten C K = L * R := by
    ext a b
    simp only [flatten, Matrix.of_apply, Matrix.mul_apply, L, R]
    split
    next h =>
      let l : labels C := ⟨support C a, ⟨(a, b), h⟩, rfl⟩
      rw [Finset.sum_eq_single l]
      · simp [l, support, h]
      · intro j _ ne
        have hn : support C a ≠ j.val := fun e => ne (Subtype.ext e.symm)
        simp [hn]
      · simp
    next h =>
      symm
      apply Finset.sum_eq_zero
      intro l _
      by_cases e : support C a = l.val
      · have hb : b ∉ l.val := by rw [← e]; exact h
        simp [hb]
      · simp [e]
  refine le_antisymm (by rw [eq]; exact (L.rank_mul_le_left R).trans L.rank_le_card_width) ?_
  have id : (flatten C K).submatrix (fun l => (rep C l).val.1)
      (fun l => (rep C l).val.2) = 1 := by
    ext l m
    have e : ((rep C l).val.1, (rep C m).val.2) ∈ C ↔ l = m := by
      constructor
      · intro h
        exact Subtype.ext ((rep_eq C l).symm.trans
          ((same C h (rep C m).property).trans (rep_eq C m)))
      · rintro rfl
        exact (rep C l).property
    simp [flatten, Matrix.one_apply, e]
  simpa only [id, Matrix.rank_one] using (flatten C K).rank_submatrix_le_of_finite_width
    (fun l => (rep C l).val.1) (fun l => (rep C l).val.2)

theorem rank_quotient : (flatten C K).rank =
    Nat.card (left C) * Nat.card (right C) / Nat.card C := by
  rw [rank_labels]
  exact Nat.eq_div_of_mul_eq_right Nat.card_pos.ne' (cardinality C)

section Example

abbrev Bit := ZMod 2

/-- The three prefix flattenings of (a,b,a,a+b). -/
def first : Matrix Bit (Bit × Bit × Bit) K :=
  Matrix.of fun a t => if t.2.1 = a ∧ t.2.2 = a + t.1 then 1 else 0

def middle : Matrix (Bit × Bit) (Bit × Bit) K :=
  Matrix.of fun p t => if t = (p.1, p.1 + p.2) then 1 else 0

def lastCut : Matrix (Bit × Bit × Bit) Bit K :=
  Matrix.of fun p t => if p.2.2 = p.1 ∧ t = p.1 + p.2.1 then 1 else 0

private theorem rowRank {α β : Type} [Fintype α] [Fintype β] [DecidableEq α]
    (M : Matrix α β K) (f : α → β) (h : M.submatrix id f = 1) : M.rank = Fintype.card α :=
  le_antisymm M.rank_le_card_height (by
    simpa only [h, Matrix.rank_one] using M.rank_submatrix_le_of_finite_width id f)

theorem prefix_ranks : (first K).rank = 2 ∧ (middle K).rank = 4 ∧ (lastCut K).rank = 2 := by
  have a : (first K).rank = Fintype.card Bit := by
    apply rowRank K _ (fun i => (0, i, i))
    ext i j
    simp [first, Matrix.one_apply, eq_comm]
  have b : (middle K).rank = Fintype.card (Bit × Bit) := by
    apply rowRank K _ (fun i => (i.1, i.1 + i.2))
    ext ⟨i, j⟩ ⟨u, v⟩
    simp only [middle, Matrix.submatrix_apply, id_eq, Matrix.of_apply, eq_comm, Prod.mk.injEq,
      Matrix.one_apply]
    grind
  have c : (lastCut K).rank = Fintype.card Bit := by
    rw [← Matrix.rank_transpose]
    apply rowRank K _ (fun i => (0, i, 0))
    ext i j
    simp [lastCut, Matrix.one_apply, Function.swap]
  simp [a, b, c, Bit, ZMod.card]

end Example
end CodeCut
