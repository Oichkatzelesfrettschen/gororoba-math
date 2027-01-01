/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.AssociatorPhase
public import GororobaMath.CayleyDickson.NonAssociative
public import Mathlib.Algebra.Free
public import Mathlib.Data.Nat.Choose.Basic

/-!
# The sign of a bracketed product under one more doubling

Convention: a bracketing is a binary tree `t : FreeMagma ι`, and `p : ι → BitVec k` gives each leaf
the index of a basis element of `Tower R k`. `BitVec.cons P q` is the index of level `k + 1` whose
top bit `P` selects the second half of the last double. A Bool phase reads `true` as the sign `-1`,
and `Nat.bodd n` is `true` when `n` is odd.

A bracketing is `Generic` at `p` when each of its nodes multiplies two distinct nonzero indices.
Appending the top bits `b : ι → Bool` to the leaves of a generic bracketing changes its sign by the
parity of `w.choose 2 + ∑ depth(l) b(l)`, where the sum runs over the leaves, `depth(l)` is the
number of nodes above the leaf and `w` is the number of leaves with top bit 1. The first term is the
second elementary symmetric function of the top bits, which every bracketing of the same leaves
shares, so two bracketings differ only through the depths of their leaves mod 2.

## Main results

* `Tower.freeMagmaLift_e_eq`: the bracketed product of basis elements is `± e (bracketIndex p t)`,
  with the sign `bracketSign p t`.
* `Tower.freeMagmaLift_e_eq_iff`: when `2 ≠ 0`, two bracketings of one index have the same product
  exactly when their signs agree; when `2 = 0` the two signs coincide.
* `Tower.Generic.cons`: a generic bracketing stays generic, so the results below apply again at
  every later doubling.
* `Tower.bracketSign_cons`: the sign at level `k + 1` by the leaf depths.
* `Tower.bracketSign_xor_cons_of_choose_two`: the relative sign of two generic bracketings changes
  by the parity of the two depth sums, when their `w.choose 2` have one parity.
* `Tower.bracketSign_xor_cons`: the same for two bracketings of the same leaves.
* `Tower.bracketSign_xor_cons_of_depth_parity`: it keeps its value when every leaf has the same
  depth mod 2 in both.
-/

@[expose] public section

namespace CayleyDickson

namespace Tower

universe u v

variable {ι : Type v} {k : ℕ}

/-- The leaves of a bracketing from left to right, each with the number of nodes above it. -/
def leafDepths : FreeMagma ι → List (ι × ℕ)
  | .of i => [(i, 0)]
  | .mul s t => (leafDepths s ++ leafDepths t).map fun l => (l.1, l.2 + 1)

/-- The number of leaves in the list whose top bit is 1. -/
def topCount (b : ι → Bool) (l : List (ι × ℕ)) : ℕ := (l.map fun x => (b x.1).toNat).sum

/-- The sum of the depths of the leaves in the list whose top bit is 1. -/
def topDepth (b : ι → Bool) (l : List (ι × ℕ)) : ℕ := (l.map fun x => x.2 * (b x.1).toNat).sum

/-- The index of the bracketed product: the XOR of the indices of the leaves. -/
def bracketIndex (p : ι → BitVec k) : FreeMagma ι → BitVec k
  | .of i => p i
  | .mul s t => bracketIndex p s ^^^ bracketIndex p t

/-- The sign of the bracketed product of basis elements: the sum of the signs of its nodes. -/
def bracketSign (p : ι → BitVec k) : FreeMagma ι → Bool
  | .of _ => false
  | .mul s t =>
    bracketSign p s ^^ bracketSign p t ^^ negSign k (bracketIndex p s) (bracketIndex p t)

/-- Every node of the bracketing multiplies two distinct nonzero indices. -/
def Generic (p : ι → BitVec k) : FreeMagma ι → Prop
  | .of _ => True
  | .mul s t => Generic p s ∧ Generic p t ∧
      bracketIndex p s ≠ 0#k ∧ bracketIndex p t ≠ 0#k ∧ bracketIndex p s ≠ bracketIndex p t

theorem topCount_mul (b : ι → Bool) (s t : FreeMagma ι) :
    topCount b (leafDepths (.mul s t)) = topCount b (leafDepths s) + topCount b (leafDepths t) := by
  simp only [topCount, leafDepths, List.map_append, List.map_map, List.sum_append,
    Function.comp_def]

theorem topDepth_mul (b : ι → Bool) (s t : FreeMagma ι) :
    topDepth b (leafDepths (.mul s t)) =
      topDepth b (leafDepths s) + topDepth b (leafDepths t) +
        (topCount b (leafDepths s) + topCount b (leafDepths t)) := by
  have h : ∀ l : List (ι × ℕ),
      (l.map fun x => (x.2 + 1) * (b x.1).toNat).sum = topDepth b l + topCount b l := by
    intro l
    simp only [topDepth, topCount, add_mul, one_mul, List.sum_map_add]
  simp only [topDepth, topCount, leafDepths, List.map_append, List.map_map, List.sum_append,
    Function.comp_def] at h ⊢
  rw [h, h]
  omega

private theorem choose_two_add (m n : ℕ) : (m + n).choose 2 = m.choose 2 + n.choose 2 + m * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, Nat.choose_succ_succ' (m + n) 1, Nat.choose_succ_succ' n 1, ih,
      Nat.choose_one_right, Nat.choose_one_right]
    ring

/-- The bracketed product of basis elements is a basis element up to sign. When `2 = 0` the two
signs give one element; otherwise `freeMagmaLift_e_eq_iff` recovers the sign. -/
theorem freeMagmaLift_e_eq (R : Type u) [NonAssocRing R] [StarRing R] (p : ι → BitVec k)
    (t : FreeMagma ι) :
    FreeMagma.lift (fun i => e R k (p i)) t =
      if bracketSign p t then -e R k (bracketIndex p t) else e R k (bracketIndex p t) := by
  induction t using FreeMagma.recOnMul with
  | ih1 i =>
    simp only [FreeMagma.lift_of, bracketSign, bracketIndex, Bool.false_eq_true, ↓reduceIte]
  | ih2 s t hs ht =>
    rw [map_mul, hs, ht]
    change _ = if (bracketSign p s ^^ bracketSign p t ^^
      negSign k (bracketIndex p s) (bracketIndex p t)) then
        -e R k (bracketIndex p s ^^^ bracketIndex p t)
      else e R k (bracketIndex p s ^^^ bracketIndex p t)
    cases bracketSign p s <;> cases bracketSign p t <;>
      cases h : negSign k (bracketIndex p s) (bracketIndex p t) <;> simp [e_mul_e, h]

/-- When `2 ≠ 0`, two bracketings with the same index have the same product exactly when their signs
agree. -/
theorem freeMagmaLift_e_eq_iff {R : Type u} [NonAssocRing R] [StarRing R] (h2 : (2 : R) ≠ 0)
    {p : ι → BitVec k} {s t : FreeMagma ι} (h : bracketIndex p s = bracketIndex p t) :
    FreeMagma.lift (fun i => e R k (p i)) s = FreeMagma.lift (fun i => e R k (p i)) t ↔
      bracketSign p s = bracketSign p t := by
  have hn := e_ne_neg_e h2 k (bracketIndex p t)
  rw [freeMagmaLift_e_eq, freeMagmaLift_e_eq, h]
  cases bracketSign p s <;> cases bracketSign p t <;> simp [hn, hn.symm]

/-- The index depends only on the leaves, in any order. -/
theorem bracketIndex_eq_of_perm (p : ι → BitVec k) {s t : FreeMagma ι}
    (h : ((leafDepths s).map Prod.fst).Perm ((leafDepths t).map Prod.fst)) :
    bracketIndex p s = bracketIndex p t := by
  have append : ∀ l m : List ι, (l ++ m).foldr (fun i w => p i ^^^ w) 0#k =
      l.foldr (fun i w => p i ^^^ w) 0#k ^^^ m.foldr (fun i w => p i ^^^ w) 0#k := by
    intro l m
    induction l with
    | nil => simp only [List.nil_append, List.foldr_nil, BitVec.zero_xor]
    | cons i l ih => simp only [List.cons_append, List.foldr_cons, ih, BitVec.xor_assoc]
  have fold : ∀ t : FreeMagma ι, bracketIndex p t =
      ((leafDepths t).map Prod.fst).foldr (fun i w => p i ^^^ w) 0#k := by
    intro t
    induction t using FreeMagma.recOnMul with
    | ih1 i => simp [bracketIndex, leafDepths]
    | ih2 s t hs ht =>
      change bracketIndex p s ^^^ bracketIndex p t = _
      rw [hs, ht, ← append]
      simp only [leafDepths, List.map_map, List.map_append, Function.comp_def]
  have : LeftCommutative fun (i : ι) (w : BitVec k) => p i ^^^ w :=
    ⟨fun i j w => by rw [← BitVec.xor_assoc, BitVec.xor_comm (p i), BitVec.xor_assoc]⟩
  rw [fold, fold]
  exact h.foldr_eq _

/-- The top bit of the product is the parity of the top bits of the leaves. -/
theorem bracketIndex_cons (p : ι → BitVec k) (b : ι → Bool) (t : FreeMagma ι) :
    bracketIndex (fun i => BitVec.cons (b i) (p i)) t =
      BitVec.cons (Nat.bodd (topCount b (leafDepths t))) (bracketIndex p t) := by
  induction t using FreeMagma.recOnMul with
  | ih1 i => cases h : b i <;> simp [bracketIndex, topCount, leafDepths, h]
  | ih2 s t hs ht =>
    change bracketIndex _ s ^^^ bracketIndex _ t = BitVec.cons
      (Nat.bodd (topCount b (leafDepths (.mul s t)))) (bracketIndex p s ^^^ bracketIndex p t)
    rw [hs, ht, topCount_mul, Nat.bodd_add, BitVec.cons_xor_cons]

/-- Genericity survives a doubling, whatever the top bits. -/
theorem Generic.cons {p : ι → BitVec k} (b : ι → Bool) {t : FreeMagma ι} (h : Generic p t) :
    Generic (fun i => BitVec.cons (b i) (p i)) t := by
  induction t using FreeMagma.recOnMul with
  | ih1 i => trivial
  | ih2 s t hs ht =>
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
    refine ⟨hs h₁, ht h₂, ?_, ?_, ?_⟩
    · rw [bracketIndex_cons, Ne, cons_eq_zero_iff]
      exact fun h => h₃ h.2
    · rw [bracketIndex_cons, Ne, cons_eq_zero_iff]
      exact fun h => h₄ h.2
    · rw [bracketIndex_cons, bracketIndex_cons]
      intro h
      apply h₅
      simpa using congrArg (BitVec.setWidth k) h

/-- **The depth law.** One more doubling changes the sign of a generic bracketing by the parity of
`w.choose 2` plus the depths of the leaves with top bit 1, where `w` counts those leaves. -/
theorem bracketSign_cons {p : ι → BitVec k} (b : ι → Bool) {t : FreeMagma ι} (h : Generic p t) :
    bracketSign (fun i => BitVec.cons (b i) (p i)) t =
      (bracketSign p t ^^
        Nat.bodd ((topCount b (leafDepths t)).choose 2 + topDepth b (leafDepths t))) := by
  induction t using FreeMagma.recOnMul with
  | ih1 i => cases h : b i <;> simp [bracketSign, topCount, topDepth, leafDepths, h]
  | ih2 s t hs ht =>
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
    change (bracketSign _ s ^^ bracketSign _ t ^^
        negSign (k + 1) (bracketIndex _ s) (bracketIndex _ t)) =
      ((bracketSign p s ^^ bracketSign p t ^^ negSign k (bracketIndex p s) (bracketIndex p t)) ^^
        Nat.bodd ((topCount b (leafDepths (.mul s t))).choose 2 +
          topDepth b (leafDepths (.mul s t))))
    rw [hs h₁, ht h₂, bracketIndex_cons, bracketIndex_cons, negSign_cons_eq, commPhase_eq,
      decide_eq_true (show _ ∧ _ ∧ _ from ⟨h₃, h₄, h₅⟩), decide_eq_true h₄, topCount_mul,
      topDepth_mul, choose_two_add]
    simp only [Nat.bodd_add, Nat.bodd_mul]
    generalize Nat.bodd (topCount b (leafDepths s)) = P
    generalize Nat.bodd (topCount b (leafDepths t)) = Q
    generalize Nat.bodd ((topCount b (leafDepths s)).choose 2) = c₁
    generalize Nat.bodd ((topCount b (leafDepths t)).choose 2) = c₂
    generalize Nat.bodd (topDepth b (leafDepths s)) = d₁
    generalize Nat.bodd (topDepth b (leafDepths t)) = d₂
    generalize bracketSign p s = x
    generalize bracketSign p t = y
    generalize negSign k _ _ = z
    revert P Q c₁ c₂ d₁ d₂ x y z
    decide

/-- The number of leaves with top bit 1 depends only on the leaves, in any order. -/
theorem topCount_eq_of_perm (b : ι → Bool) {l m : List (ι × ℕ)}
    (h : (l.map Prod.fst).Perm (m.map Prod.fst)) : topCount b l = topCount b m := by
  have h' := (h.map fun i => (b i).toNat).sum_eq
  simpa only [topCount, List.map_map, Function.comp_def] using h'

/-- The relative sign of two generic bracketings changes under one more doubling by the parity of
the two depth sums, as soon as the numbers of leaves with top bit 1 give `w.choose 2` of one
parity. -/
theorem bracketSign_xor_cons_of_choose_two {p : ι → BitVec k} (b : ι → Bool) {s t : FreeMagma ι}
    (hs : Generic p s) (ht : Generic p t)
    (h : Nat.bodd ((topCount b (leafDepths s)).choose 2) =
      Nat.bodd ((topCount b (leafDepths t)).choose 2)) :
    (bracketSign (fun i => BitVec.cons (b i) (p i)) s ^^
        bracketSign (fun i => BitVec.cons (b i) (p i)) t) =
      ((bracketSign p s ^^ bracketSign p t) ^^
        Nat.bodd (topDepth b (leafDepths s) + topDepth b (leafDepths t))) := by
  rw [bracketSign_cons b hs, bracketSign_cons b ht]
  simp only [Nat.bodd_add]
  rw [h]
  generalize Nat.bodd (Nat.choose _ 2) = c
  generalize Nat.bodd (topDepth b (leafDepths s)) = d₁
  generalize Nat.bodd (topDepth b (leafDepths t)) = d₂
  generalize bracketSign p s = x
  generalize bracketSign p t = y
  revert c d₁ d₂ x y
  decide

/-- The relative sign of two generic bracketings of the same leaves, in any order, changes under one
more doubling by the parity of the two depth sums. -/
theorem bracketSign_xor_cons {p : ι → BitVec k} (b : ι → Bool) {s t : FreeMagma ι}
    (hs : Generic p s) (ht : Generic p t)
    (h : ((leafDepths s).map Prod.fst).Perm ((leafDepths t).map Prod.fst)) :
    (bracketSign (fun i => BitVec.cons (b i) (p i)) s ^^
        bracketSign (fun i => BitVec.cons (b i) (p i)) t) =
      ((bracketSign p s ^^ bracketSign p t) ^^
        Nat.bodd (topDepth b (leafDepths s) + topDepth b (leafDepths t))) :=
  bracketSign_xor_cons_of_choose_two b hs ht (by rw [topCount_eq_of_perm b h])

/-- The depth sum mod 2 reads the depths mod 2. -/
theorem bodd_topDepth (b : ι → Bool) (l : List (ι × ℕ)) :
    Nat.bodd (topDepth b l) = Nat.bodd (topDepth b (l.map fun x => (x.1, x.2 % 2))) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [topDepth, List.map_cons, List.sum_cons, Nat.bodd_add, Nat.bodd_mul] at ih ⊢
    rw [ih, Nat.mod_two_of_bodd]
    cases Nat.bodd x.2 <;> rfl

/-- **Frozen signs.** Two generic bracketings of the same leaves in which every leaf has the same
depth mod 2 keep their relative sign under one more doubling, whatever the top bits. -/
theorem bracketSign_xor_cons_of_depth_parity {p : ι → BitVec k} (b : ι → Bool) {s t : FreeMagma ι}
    (hs : Generic p s) (ht : Generic p t)
    (h : ((leafDepths s).map fun x => (x.1, x.2 % 2)).Perm
      ((leafDepths t).map fun x => (x.1, x.2 % 2))) :
    (bracketSign (fun i => BitVec.cons (b i) (p i)) s ^^
        bracketSign (fun i => BitVec.cons (b i) (p i)) t) =
      (bracketSign p s ^^ bracketSign p t) := by
  have h₁ : ((leafDepths s).map Prod.fst).Perm ((leafDepths t).map Prod.fst) := by
    simpa only [List.map_map, Function.comp_def] using h.map Prod.fst
  have h₂ : Nat.bodd (topDepth b (leafDepths s)) = Nat.bodd (topDepth b (leafDepths t)) := by
    rw [bodd_topDepth b (leafDepths s), bodd_topDepth b (leafDepths t)]
    exact congrArg Nat.bodd (h.map fun x : ι × ℕ => x.2 * (b x.1).toNat).sum_eq
  rw [bracketSign_xor_cons b hs ht h₁, Nat.bodd_add, h₂, Bool.xor_self, Bool.xor_false]

end Tower

end CayleyDickson
