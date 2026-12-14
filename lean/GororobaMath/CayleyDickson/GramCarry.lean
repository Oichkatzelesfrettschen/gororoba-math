/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GramSeventh

/-!
# Terminal signs from the two endpoint lists

Two consecutive steps contribute the second step bit and the binary
carries of both additions. The parity of the carries ignores order.
Matching the odd endpoints to the even endpoints therefore cancels the
second-step bits for every row simultaneously.
-/

@[expose] public section

namespace CayleyDickson.Tower.Projection

variable {m : ℕ} (r : BitVec m → Bool)

def carries (b : Bool) : List (BitVec m) → Bool
  | [] => false
  | p :: w => (b && r p) ^^ carries (b ^^ r p) w

theorem carries_perm {v w : List (BitVec m)} (h : v.Perm w) (b : Bool) :
    carries r b v = carries r b w := by
  induction h generalizing b with
  | nil => rfl
  | cons p _ ih => rw [carries, carries, ih]
  | swap p q w =>
    simp only [carries]
    cases b <;> cases r p <;> cases r q <;> simp
  | trans _ _ a c => exact (a b).trans (c b)

def interleave {α : Type*} : List α → List α → List α
  | p :: u, q :: v => p :: q :: interleave u v
  | _, _ => []

theorem interleave_perm {α : Type*} (u v : List α) (h : u.length = v.length) :
    (interleave u v).Perm (u ++ v) := by
  induction u generalizing v with
  | nil => cases v <;> simp_all [interleave]
  | cons p u ih =>
    cases v with
    | nil => simp at h
    | cons q v =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      exact List.Perm.cons p (((ih v h).cons q).trans List.perm_middle.symm)

theorem carries_twice (u : List (BitVec m)) (b : Bool) :
    carries r b (interleave u u) = bitsum r u := by
  induction u generalizing b with
  | nil => rfl
  | cons p u ih =>
    simp only [interleave, carries, bitsum, ih]
    cases b <;> cases r p <;> simp

variable (lin : ∀ a b, r (a ^^^ b) = (r a ^^ r b))

include lin

theorem terminal_interleave (u v : List (BitVec m)) (h : u.length = v.length)
    (t : Bool) (j : BitVec m) :
    terminal r t j (interleave u v) = (bitsum r v ^^ carries r (r j) (interleave u v)) := by
  induction u generalizing v t j with
  | nil =>
    cases v with
    | nil => rfl
    | cons => simp at h
  | cons p u ih =>
    cases v with
    | nil => simp at h
    | cons q v =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      rw [interleave, terminal_cons r lin, terminal_cons r lin, ih v h, bitsum, carries, carries]
      simp only [lin]
      have combine (a b c d : Bool) :
          ((a || c) ^^ ((b || (a ^^ c)) ^^ (d ^^ carries r (b ^^ (a ^^ c)) (interleave u v)))) =
          ((b ^^ d) ^^ ((c && a) ^^ (((c ^^ a) && b) ^^
            carries r ((c ^^ a) ^^ b) (interleave u v)))) := by
        cases a <;> cases b <;> cases c <;> cases d <;> simp
      exact combine _ _ _ _

theorem terminal_bijection (u v : List (BitVec m)) (h : v.Perm u)
    (t : Bool) (j : BitVec m) : terminal r t j (interleave u v) = false := by
  have len := h.length_eq.symm
  have perm := (interleave_perm u v len).trans
    (((List.Perm.refl u).append h).trans (interleave_perm u u rfl).symm)
  rw [terminal_interleave r lin u v len, bitsum_perm _ h, carries_perm _ perm, carries_twice]
  simp

omit lin in
theorem map_interleave {α β : Type*} (f : α → β) (u v : List α) :
    (interleave u v).map f = interleave (u.map f) (v.map f) := by
  induction u generalizing v with
  | nil => rfl
  | cons a u ih => cases v <;> simp [interleave, ih]

omit lin in
theorem split_endpoints {α : Type*} (w : List α) (k : ℕ) (len : w.length = 2 * k) :
    ∃ u v, u.length = k ∧ v.length = k ∧ w = interleave u v := by
  induction k generalizing w with
  | zero =>
    simp only [Nat.mul_zero, List.length_eq_zero_iff] at len
    exact ⟨[], [], rfl, rfl, len⟩
  | succ k ih =>
    match w with
    | [] => simp at len
    | [_] => simp only [List.length_cons, List.length_nil] at len; omega
    | a :: b :: w =>
      obtain ⟨u,v,hu,hv,rfl⟩ := ih w (by simp only [List.length_cons] at len; omega)
      exact ⟨a :: u, b :: v, by simp [hu], by simp [hv], rfl⟩

omit lin
namespace Seventh

theorem survivor_iff (w : Word) (hw : w.Perm (labels7 ++ labels7)) :
    survives w ↔ ∃ u v : Word, u.Perm labels7 ∧ v.Perm labels7 ∧ w = interleave u v := by
  constructor
  · intro ok
    obtain ⟨u,v,hu,hv,rfl⟩ := split_endpoints w 7 (by rw [hw.length_eq]; rfl)
    have len := hu.trans hv.symm
    have perm := (interleave_perm u v len).symm.trans hw
    have d : ((interleave u v).map axes).Perm
        (interleave (labels7.map axes) (labels7.map axes)) := by
      apply (hw.map axes).trans
      rw [List.map_append]
      exact (interleave_perm _ _ rfl).symm
    have sub : labels7 ⊆ v := by
      intro a ha
      by_contra absent
      let bit : Row := fun b => decide (a = b)
      have zero (s : Word) (hs : a ∉ s) : bitsum (dot bit) (s.map axes) = false := by
        induction s with
        | nil => rfl
        | cons b s ih =>
          simp only [List.mem_cons, not_or] at hs
          have h : dot bit (axes b) = false := (read_axis bit b).symm.trans (decide_eq_false hs.1)
          simp [bitsum, h, ih hs.2]
      have one : bitsum (dot bit) (labels7.map axes) = true := by
        have test : ∀ i : Fin 8, i ∈ labels7 →
            bitsum (dot (fun b => decide (i = b))) (labels7.map axes) = true := by decide
        exact test a ha
      have eq := ok bit
      rw [map_interleave] at eq d
      rw [terminal_interleave _ (linear bit) _ _ (by simpa using len), carries_perm _ d,
        carries_twice, zero v absent, one] at eq
      contradiction
    have pv := ((List.subperm_of_subset (by decide : labels7.Nodup) sub).perm_of_length_le
      (by rw [hv]; decide)).symm
    have pu := (List.perm_append_right_iff labels7).mp
      (((List.Perm.refl u).append pv.symm).trans perm)
    exact ⟨u,v,pu,pv,rfl⟩
  · rintro ⟨u,v,pu,pv,rfl⟩ row
    rw [map_interleave]
    exact terminal_bijection _ (linear row) _ _ ((pv.trans pu.symm).map axes) _ _

end Seventh
end CayleyDickson.Tower.Projection
