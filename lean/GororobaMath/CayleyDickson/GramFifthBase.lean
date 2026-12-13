/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GramFourthMean
public import GororobaMath.CayleyDickson.GramFifthData
public import Mathlib.Data.List.Rotate

/-!
# Assignment and cyclic reduction for five pairs

The six coordinates include the starting vertex. Rotation acts on the
trace and relabeling acts on the whole space of assignments.
-/

@[expose] public section

open Filter Topology GramLimit
namespace CayleyDickson.Tower.Projection.Fifth

def dot (r : Fin 64) (a : BitVec 6) : Bool :=
  (a[0] && r.val.testBit 0) ^^ (a[1] && r.val.testBit 1) ^^
  (a[2] && r.val.testBit 2) ^^ (a[3] && r.val.testBit 3) ^^ (a[4] && r.val.testBit 4) ^^
  (a[5] && r.val.testBit 5)

/-- The mask table has 4096 entries. The containing module builds in 240 s. -/
theorem masks : ∀ r a, Mask.row keep r a = dot r a := by
  decide +kernel

theorem linear (i : Fin 64) (a b : BitVec 6) :
    dot i (a ^^^ b) = (dot i a ^^ dot i b) := by
  simp only [dot, BitVec.getElem_xor, Bool.and_xor_distrib_right]
  have mix : ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by decide
  have step {x a b c d : Bool} (h : x = (a ^^ b)) :
      (x ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by rw [h, mix]
  repeat' apply step
  rfl

def axes : Fin 6 → BitVec 6 := ![1, 2, 4, 8, 16, 32]

noncomputable def coordinates : Fin 64 ≃ (Fin 6 → Bool) :=
  Equiv.ofBijective (fun r i => dot r (axes i)) (by
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · intro a b h
      have aux : ∀ a b : Fin 64, (∀ i, dot a (axes i) = dot b (axes i)) → a = b := by
        decide
      exact aux a b (congrFun h)
    · simp)

def toggle (r : Fin 64) : Equiv.Perm (Fin 64) where
  toFun i := r ^^^ i
  invFun i := r ^^^ i
  left_inv := by decide +revert
  right_inv := by decide +revert

theorem changeRow (i : Fin 64) : ∃ e : Equiv.Perm (Fin 64),
    ∀ k a, dot (e k) a = (dot i a ^^ dot k a) := by
  refine ⟨toggle i, ?_⟩
  intro k a
  have symm : ∀ r s : Fin 64, dot r s.val = dot s r.val := by decide
  have h := linear a.toFin (BitVec.ofFin i) (BitVec.ofFin k)
  have aux (r : Fin 64) : dot r a = dot a.toFin (BitVec.ofFin r) := by
    simpa using symm r a.toFin
  rw [aux, aux, aux]
  have hx : ∀ i k : Fin 64,
      (BitVec.ofFin (toggle i k) : BitVec 6) = (BitVec.ofFin i ^^^ BitVec.ofFin k) := by
    decide
  rw [hx]
  exact h

noncomputable def term (w : List (Fin 6)) (n : ℕ) : ℝ :=
  (∑ x : Fin 6 → BitVec n, signedWalk false (x 0) (x 0) (w.map x)) / (64 : ℝ) ^ n

theorem term_row (w : List (Fin 6)) (n : ℕ) :
    term w n = rowMean dot (grow false 1#6 (w.map axes) (fun _ => 0#0)) n := by
  have h := assignment_walk dot axes coordinates (fun _ _ => rfl) false 0 w n
  rw [Fintype.card_fin, Nat.cast_ofNat] at h
  exact h.symm

def pairing (i : Fin 9) (j : Fin 7) (k : Fin 5) (l : Fin 3) : List (Fin 6) :=
  1 :: (2 :: (3 :: (4 :: [5, 5].insertIdx l 4).insertIdx k 3).insertIdx j 2).insertIdx i 1

theorem sum6 {X : Type*} [Fintype X] (f : (Fin 6 → X) → ℝ) :
    ∑ x, f x = ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, f ![a, b, c, d, e, g] := by
  simp only [← (Fin.consEquiv fun _ : Fin (_+1) => X).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fintype.sum_unique]
  repeat' first | apply Finset.sum_congr rfl | intro
  congr 1

theorem expansion (n : ℕ) :
    (∑ a, contractions (BitVec n) 5 (signedWalk false a a)) / 64^n =
      ∑ i, ∑ j, ∑ k, ∑ l, term (pairing i j k l) n := by
  simp only [term, ← Finset.sum_div, sum6]
  have expand (f : List (BitVec n) → ℝ) :
      contractions (BitVec n) 5 f =
        ∑ a, ∑ i : Fin 9, ∑ b, ∑ j : Fin 7, ∑ c, ∑ k : Fin 5,
          ∑ d, ∑ l : Fin 3, ∑ e, ∑ h : Fin 1,
            f (a :: (b :: (c :: (d :: (e :: [].insertIdx h e).insertIdx l d).insertIdx k c
              ).insertIdx j b).insertIdx i a) := by rfl
  simp only [expand]
  congr 1
  have move {k : ℕ} (f : BitVec n → Fin k → ℝ) :
      (∑ a, ∑ i, f a i) = ∑ i, ∑ a, f a i := Finset.sum_comm
  simp (config := {maxSteps := 500000}) only [move]
  repeat' first | apply Finset.sum_congr rfl | intro
  have single (f : Fin 1 → ℝ) : ∑ i, f i = f 0 := Fin.sum_univ_one f
  rw [single]
  repeat' first | apply Finset.sum_congr rfl | intro
  simp only [pairing, List.map_cons, List.map_insertIdx, List.map_nil]
  rfl

theorem sumLoop (w : List (Fin 6)) (n : ℕ) (hz : 0 ∉ w) :
    term w n = (∑ a : BitVec n, ∑ b, ∑ c, ∑ d, ∑ f,
      loopSum (w.map ![0, a, b, c, d, f])) / (64 : ℝ)^n := by
  rw [term, sum6]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f _
  apply Finset.sum_congr rfl
  intro e _
  have h : w.map ![e, a, b, c, d, f] = w.map ![0, a, b, c, d, f] := by
    apply List.map_congr_left
    intro i hi
    fin_cases i
    · exact (hz hi).elim
    all_goals rfl
  rw [h]
  rfl

theorem cyclic {n : ℕ} (w v : List (BitVec n)) (hw : w.Perm (v ++ v)) (k : ℕ) :
    loopSum (w.rotate k) = loopSum w := by
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
    cases w with
    | nil => simp
    | cons p w =>
      rw [List.rotate_cons_succ, ih _ ((List.perm_append_singleton p w).trans hw)]
      exact loop_rotate p w v hw

def labels5 : List (Fin 6) := [1,2,3,4,5]

theorem turn (w : List (Fin 6)) (hw : w.Perm (labels5 ++ labels5)) (k n : ℕ) :
    term (w.rotate k) n = term w n := by
  have hz : 0 ∉ w := fun h => (by decide : (0 : Fin 6) ∉ labels5 ++ labels5) (hw.mem_iff.mp h)
  rw [sumLoop _ _ (by simpa using hz), sumLoop _ _ hz]
  congr 1
  have aux (f : Fin 6 → BitVec n) :
      loopSum ((w.rotate k).map f) = loopSum (w.map f) := by
    rw [List.map_rotate]
    apply cyclic _ (labels5.map f)
    rw [← List.map_append]
    exact hw.map f
  simp only [aux]

theorem rename (w : List (Fin 6)) (f : Fin 6 → Fin 6) (hf : Function.Injective f)
    (h0 : f 0 = 0) (n : ℕ) : term (w.map f) n = term w n := by
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
  let a : Equiv.Perm (Fin 6 → BitVec n) :=
    ⟨fun x => x ∘ e, fun x => x ∘ e.symm, by intro x; ext; simp, by intro x; ext; simp⟩
  unfold term
  congr 1
  refine Fintype.sum_equiv a _ _ fun x => ?_
  change signedWalk false (x 0) (x 0) _ =
    signedWalk false (x (f 0)) (x (f 0)) (w.map (x ∘ f))
  rw [h0, List.map_map]

theorem contract (p : Fin 6) (w : List (Fin 6)) (n : ℕ) :
    term (p :: p :: w) n = term w n := by
  unfold term
  congr 1
  exact Finset.sum_congr rfl fun x _ =>
    cancel_inside false (x p) (x 0) (x 0) [] (w.map x)

theorem lower (w : List (Fin 5)) (n : ℕ) :
    term (w.map Fin.castSucc) n = Fourth.term w n := by
  have card : Fintype.card (BitVec n) = 2^n :=
    Fintype.card_congr (labels n) |>.trans (Fintype.card_fin _)
  rw [term, Fourth.term, ← (Fin.snocEquiv fun _ : Fin 6 => BitVec n).sum_comp,
    Fintype.sum_prod_type]
  have aux (a : BitVec n) (x : Fin 5 → BitVec n) :
      (Fin.snocEquiv (fun _ : Fin 6 => BitVec n) (a,x)) ∘ Fin.castSucc = x := by
    funext i
    simp [Fin.snocEquiv]
  have zero (a : BitVec n) (x : Fin 5 → BitVec n) :
      Fin.snocEquiv (fun _ : Fin 6 => BitVec n) (a,x) 0 = x 0 :=
    congrFun (aux a x) 0
  simp only [List.map_map, aux, zero, Finset.sum_const, Finset.card_univ, card,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [show (64:ℝ)^n = 2^n * 32^n by rw [← mul_pow]; norm_num]
  field_simp

end CayleyDickson.Tower.Projection.Fifth
