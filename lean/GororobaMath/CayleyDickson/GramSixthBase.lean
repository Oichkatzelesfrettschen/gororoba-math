/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GramFifthMean
public import GororobaMath.CayleyDickson.GramSixthData
public import Mathlib.Data.List.Rotate

/-!
# Assignment and cyclic reduction for six pairs

The seven coordinates include the starting vertex. Rotation acts on the
trace and relabeling acts on the whole space of assignments.
-/

@[expose] public section

open Filter Topology GramLimit
namespace CayleyDickson.Tower.Projection.Sixth

def dot (r : Fin 128) (a : BitVec 7) : Bool :=
  (a[0] && r.val.testBit 0) ^^ (a[1] && r.val.testBit 1) ^^
  (a[2] && r.val.testBit 2) ^^ (a[3] && r.val.testBit 3) ^^ (a[4] && r.val.testBit 4) ^^
  (a[5] && r.val.testBit 5) ^^ (a[6] && r.val.testBit 6)

/-- The 16384 row-form pairs take 11.09 s including imports. -/
theorem masks : ∀ (r : Fin 128) (a : BitVec 7),
    Mask.row keep r a = dot r a ∧ (column a).testBit r.val = dot r a := by
  decide +kernel

theorem linear (i : Fin 128) (a b : BitVec 7) :
    dot i (a ^^^ b) = (dot i a ^^ dot i b) := by
  simp only [dot, BitVec.getElem_xor, Bool.and_xor_distrib_right]
  have mix : ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by decide
  have step {x a b c d : Bool} (h : x = (a ^^ b)) :
      (x ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by rw [h, mix]
  repeat' apply step
  rfl

set_option maxRecDepth 4096 in
noncomputable def coordinates : Fin 128 ≃ (Fin 7 → Bool) :=
  Equiv.ofBijective (fun r i => dot r (axes i)) (by
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · intro a b h
      have aux : ∀ a b : Fin 128, (∀ i, dot a (axes i) = dot b (axes i)) → a = b := by
        decide
      exact aux a b (congrFun h)
    · simp)

set_option maxRecDepth 4096 in
def toggle (r : Fin 128) : Equiv.Perm (Fin 128) where
  toFun i := r ^^^ i
  invFun i := r ^^^ i
  left_inv := by decide +revert
  right_inv := by decide +revert

set_option maxRecDepth 4096 in
theorem changeRow (i : Fin 128) : ∃ e : Equiv.Perm (Fin 128),
    ∀ k a, dot (e k) a = (dot i a ^^ dot k a) := by
  refine ⟨toggle i, ?_⟩
  intro k a
  have symm : ∀ r s : Fin 128, dot r s.val = dot s r.val := by decide
  have h := linear a.toFin (BitVec.ofFin i) (BitVec.ofFin k)
  have aux (r : Fin 128) : dot r a = dot a.toFin (BitVec.ofFin r) := by
    simpa using symm r a.toFin
  rw [aux, aux, aux]
  have hx : ∀ i k : Fin 128,
      (BitVec.ofFin (toggle i k) : BitVec 7) = (BitVec.ofFin i ^^^ BitVec.ofFin k) := by
    decide
  rw [hx]
  exact h

noncomputable def term (w : List (Fin 7)) (n : ℕ) : ℝ :=
  (∑ x : Fin 7 → BitVec n, signedWalk false (x 0) (x 0) (w.map x)) / (128 : ℝ) ^ n

theorem term_row (w : List (Fin 7)) (n : ℕ) :
    term w n = rowMean dot (grow false 1#7 (w.map axes) (fun _ => 0#0)) n := by
  have h := assignment_walk dot axes coordinates (fun _ _ => rfl) false 0 w n
  rw [Fintype.card_fin, Nat.cast_ofNat] at h
  exact h.symm

def pairing (i : Fin 11) (j : Fin 9) (k : Fin 7) (l : Fin 5) (m : Fin 3) : Word :=
  1 :: (2 :: (3 :: (4 :: (5 :: [6, 6].insertIdx m 5).insertIdx l 4).insertIdx k 3
    ).insertIdx j 2).insertIdx i 1

theorem sum7 {X : Type*} [Fintype X] (f : (Fin 7 → X) → ℝ) :
    ∑ x, f x = ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, ∑ h, f ![a, b, c, d, e, g, h] := by
  simp only [← (Fin.consEquiv fun _ : Fin (_+1) => X).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fintype.sum_unique]
  repeat' first | apply Finset.sum_congr rfl | intro
  congr 1

set_option maxHeartbeats 800000 in
-- The six-pair expansion uses 543820 heartbeats.
theorem expansion (n : ℕ) :
    (∑ a, contractions (BitVec n) 6 (signedWalk false a a)) / 128^n =
      ∑ i, ∑ j, ∑ k, ∑ l, ∑ m, term (pairing i j k l m) n := by
  simp (config := {maxSteps := 4000000}) only [term, ← Finset.sum_div, sum7]
  have expand (f : List (BitVec n) → ℝ) :
      contractions (BitVec n) 6 f =
        ∑ a, ∑ i : Fin 11, ∑ b, ∑ j : Fin 9, ∑ c, ∑ k : Fin 7,
          ∑ d, ∑ l : Fin 5, ∑ e, ∑ m : Fin 3, ∑ g, ∑ h : Fin 1,
            f (a :: (b :: (c :: (d :: (e :: (g :: [].insertIdx h g).insertIdx m e
              ).insertIdx l d).insertIdx k c).insertIdx j b).insertIdx i a) := by rfl
  conv_lhs => simp (config := {maxSteps := 4000000}) only [expand]
  congr 1
  have move {k : ℕ} (f : BitVec n → Fin k → ℝ) :
      (∑ a, ∑ i, f a i) = ∑ i, ∑ a, f a i := Finset.sum_comm
  simp (config := {maxSteps := 4000000}) only [move]
  repeat' first | apply Finset.sum_congr rfl | intro
  have single (f : Fin 1 → ℝ) : ∑ i, f i = f 0 := Fin.sum_univ_one f
  rw [single]
  repeat' first | apply Finset.sum_congr rfl | intro
  simp only [pairing, List.map_cons, List.map_insertIdx, List.map_nil]
  rfl

set_option maxHeartbeats 500000 in
-- Exchanging seven coordinate sums uses 277400 heartbeats.
theorem sumLoop (w : List (Fin 7)) (n : ℕ) (hz : 0 ∉ w) :
    term w n = (∑ a : BitVec n, ∑ b, ∑ c, ∑ d, ∑ f, ∑ g,
      loopSum (w.map ![0, a, b, c, d, f, g])) / (128 : ℝ)^n := by
  rw [term, sum7]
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
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro g _
  apply Finset.sum_congr rfl
  intro e _
  have h : w.map ![e, a, b, c, d, f, g] = w.map ![0, a, b, c, d, f, g] := by
    apply List.map_congr_left
    intro i hi
    fin_cases i
    · exact (hz hi).elim
    all_goals rfl
  rw [h]
  rfl

def labels6 : List (Fin 7) := [1,2,3,4,5,6]

set_option maxHeartbeats 500000 in
-- Rotating the seven-coordinate sum uses 372842 heartbeats.
theorem turn (w : List (Fin 7)) (hw : w.Perm (labels6 ++ labels6)) (k n : ℕ) :
    term (w.rotate k) n = term w n := by
  have hz : 0 ∉ w := fun h => (by decide : (0 : Fin 7) ∉ labels6 ++ labels6) (hw.mem_iff.mp h)
  rw [sumLoop _ _ (by simpa using hz), sumLoop _ _ hz]
  congr 1
  have aux (f : Fin 7 → BitVec n) :
      loopSum ((w.rotate k).map f) = loopSum (w.map f) := by
    rw [List.map_rotate]
    apply Fifth.cyclic _ (labels6.map f)
    rw [← List.map_append]
    exact hw.map f
  simp only [aux]

set_option maxHeartbeats 500000 in
-- Reversing the seven-coordinate sum uses 267546 heartbeats.
theorem mirror (w : Word) (hw : w.Perm (labels6 ++ labels6)) (n : ℕ) :
    term w.reverse n = term w n := by
  have hz : 0 ∉ w := fun h => (by decide : (0 : Fin 7) ∉ labels6 ++ labels6) (hw.mem_iff.mp h)
  rw [sumLoop _ _ (by simpa using hz), sumLoop _ _ hz]
  congr 1
  have aux (f : Fin 7 → BitVec n) : loopSum (w.reverse.map f) = loopSum (w.map f) := by
    rw [List.map_reverse, loop_reverse _ (by rw [List.length_map, hw.length_eq]; decide)]
  simp only [aux]

theorem rename (w : List (Fin 7)) (f : Fin 7 → Fin 7) (hf : Function.Injective f)
    (h0 : f 0 = 0) (n : ℕ) : term (w.map f) n = term w n := by
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
  let a : Equiv.Perm (Fin 7 → BitVec n) :=
    ⟨fun x => x ∘ e, fun x => x ∘ e.symm, by intro x; ext; simp, by intro x; ext; simp⟩
  unfold term
  congr 1
  refine Fintype.sum_equiv a _ _ fun x => ?_
  change signedWalk false (x 0) (x 0) _ =
    signedWalk false (x (f 0)) (x (f 0)) (w.map (x ∘ f))
  rw [h0, List.map_map]

theorem contract (p : Fin 7) (w : List (Fin 7)) (n : ℕ) :
    term (p :: p :: w) n = term w n := by
  unfold term
  congr 1
  exact Finset.sum_congr rfl fun x _ =>
    cancel_inside false (x p) (x 0) (x 0) [] (w.map x)

theorem lower (w : List (Fin 6)) (n : ℕ) :
    term (w.map Fin.castSucc) n = Fifth.term w n := by
  have card : Fintype.card (BitVec n) = 2^n :=
    Fintype.card_congr (labels n) |>.trans (Fintype.card_fin _)
  rw [term, Fifth.term, ← (Fin.snocEquiv fun _ : Fin 7 => BitVec n).sum_comp,
    Fintype.sum_prod_type]
  have aux (a : BitVec n) (x : Fin 6 → BitVec n) :
      (Fin.snocEquiv (fun _ : Fin 7 => BitVec n) (a,x)) ∘ Fin.castSucc = x := by
    funext i
    simp [Fin.snocEquiv]
  have zero (a : BitVec n) (x : Fin 6 → BitVec n) :
      Fin.snocEquiv (fun _ : Fin 7 => BitVec n) (a,x) 0 = x 0 :=
    congrFun (aux a x) 0
  simp only [List.map_map, aux, zero, Finset.sum_const, Finset.card_univ, card,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [show (128:ℝ)^n = 2^n * 64^n by rw [← mul_pow]; norm_num]
  field_simp

end CayleyDickson.Tower.Projection.Sixth
