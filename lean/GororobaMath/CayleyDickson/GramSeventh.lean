/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GramSixthMean
public import GororobaMath.CayleyDickson.GramOverlap
public import GororobaMath.CayleyDickson.GramFiber

/-!
# Convergence of the seventh Gram moment

The eight coordinates include the starting vertex. The trace bit separates each
vertex from zero throughout the walk.
-/

@[expose] public section

open Filter Topology GramLimit
namespace CayleyDickson.Tower.Projection.Seventh

abbrev Word := List (Fin 8)

def axes : Fin 8 → BitVec 8 := ![1,2,4,8,16,32,64,128]

abbrev Row := Fin 8 → Bool

def dot (r : Row) (a : BitVec 8) : Bool :=
  (a[0] && r 0) ^^ (a[1] && r 1) ^^
  (a[2] && r 2) ^^ (a[3] && r 3) ^^ (a[4] && r 4) ^^
  (a[5] && r 5) ^^ (a[6] && r 6) ^^ (a[7] && r 7)

theorem linear (i : Row) (a b : BitVec 8) :
    dot i (a ^^^ b) = (dot i a ^^ dot i b) := by
  simp only [dot, BitVec.getElem_xor, Bool.and_xor_distrib_right]
  have mix : ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by decide
  have step {x a b c d : Bool} (h : x = (a ^^ b)) :
      (x ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by rw [h, mix]
  repeat' apply step
  rfl

def coordinates : Row ≃ (Fin 8 → Bool) := Equiv.refl _

theorem read_axis (r : Row) (i : Fin 8) : coordinates r i = dot r (axes i) := by
  fin_cases i <;> simp [coordinates, dot, axes, BitVec.getElem_eq_testBit_toNat, Nat.testBit]

def toggle (r : Row) : Equiv.Perm Row where
  toFun i a := r a ^^ i a
  invFun i a := r a ^^ i a
  left_inv i := by funext a; simp
  right_inv i := by funext a; simp

theorem changeRow (i : Row) : ∃ e : Equiv.Perm Row,
    ∀ k a, dot (e k) a = (dot i a ^^ dot k a) := by
  refine ⟨toggle i, ?_⟩
  intro k a
  simp only [dot, toggle, Equiv.coe_fn_mk, Bool.and_xor_distrib_left]
  have mix : ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by decide
  have step {x a b c d : Bool} (h : x = (a ^^ b)) :
      (x ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by rw [h, mix]
  repeat' apply step
  rfl

theorem zero_continuation (w : List (Edge (BitVec 8))) (s : Finset (BitVec 8))
    (ht : ∀ r, parity (flip (fun _ => false) (dot r)) w = false)
    (x : Row) (hf : ∀ a ∈ s, dot x a = false) (hn : factor w dot s x = -1)
    (f : Finset (BitVec 8) → ℝ) (n : ℕ) :
    ((averageStep w dot)^[n + 1] f) s = 0 := by
  obtain ⟨e, he⟩ := changeRow x
  exact cancel_iterate w dot x e he ht s hf hn f n

noncomputable def term (w : List (Fin 8)) (n : ℕ) : ℝ :=
  (∑ x : Fin 8 → BitVec n, signedWalk false (x 0) (x 0) (w.map x)) / (256 : ℝ) ^ n

theorem term_row (w : List (Fin 8)) (n : ℕ) :
    term w n = rowMean dot (grow false 1#8 (w.map axes) (fun _ => 0#0)) n := by
  have h := assignment_walk dot axes coordinates read_axis false 0 w n
  rw [show Fintype.card Row = 256 by simp [Row], Nat.cast_ofNat] at h
  exact h.symm

def pairing (i : Fin 13) (j : Fin 11) (k : Fin 9) (l : Fin 7) (m : Fin 5) (p : Fin 3) : Word :=
  1 :: (2 :: (3 :: (4 :: (5 :: (6 :: [7, 7].insertIdx p 6).insertIdx m 5
    ).insertIdx l 4).insertIdx k 3).insertIdx j 2).insertIdx i 1

theorem sum8 {X : Type*} [Fintype X] (f : (Fin 8 → X) → ℝ) :
    ∑ x, f x = ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, ∑ h, ∑ u, f ![a, b, c, d, e, g, h, u] := by
  simp only [← (Fin.consEquiv fun _ : Fin (_+1) => X).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fintype.sum_unique]
  repeat' first | apply Finset.sum_congr rfl | intro
  congr 1

set_option maxHeartbeats 3200000 in
-- The seven-pair expansion uses 2321320 heartbeats.
theorem expansion (n : ℕ) :
    (∑ a, contractions (BitVec n) 7 (signedWalk false a a)) / 256^n =
      ∑ i, ∑ j, ∑ k, ∑ l, ∑ m, ∑ p, term (pairing i j k l m p) n := by
  simp (config := {maxSteps := 4000000}) only [term, ← Finset.sum_div, sum8]
  have expand (f : List (BitVec n) → ℝ) :
      contractions (BitVec n) 7 f =
        ∑ a, ∑ i : Fin 13, ∑ b, ∑ j : Fin 11, ∑ c, ∑ k : Fin 9,
          ∑ d, ∑ l : Fin 7, ∑ e, ∑ m : Fin 5, ∑ g, ∑ p : Fin 3, ∑ h, ∑ u : Fin 1,
            f (a :: (b :: (c :: (d :: (e :: (g :: (h :: [].insertIdx u h).insertIdx p g
              ).insertIdx m e).insertIdx l d).insertIdx k c).insertIdx j b).insertIdx i a) := by rfl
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

def labels7 : Word := [1,2,3,4,5,6,7]

theorem doubled {v w : Word} (h : w.Perm (v ++ v)) (x : Fin 8)
    (i : Fin (2 * v.length + 1)) :
    (x :: w.insertIdx i x).Perm ((x :: v) ++ (x :: v)) := by
  have hi : i.val ≤ w.length := by
    rw [h.length_eq, List.length_append]
    omega
  apply List.Perm.cons
  exact ((List.perm_insertIdx x w hi).trans (h.cons x)).trans List.perm_middle.symm

theorem paired (i : Fin 13) (j : Fin 11) (k : Fin 9) (l : Fin 7) (m : Fin 5) (p : Fin 3) :
    (pairing i j k l m p).Perm (labels7 ++ labels7) := by
  have h : ([7,7] : Word).Perm ([7] ++ [7]) := List.Perm.refl _
  exact doubled (doubled (doubled (doubled (doubled (doubled h 6 p) 5 m) 4 l) 3 k) 2 j) 1 i

def first : Row := fun i => decide (0 = i)

theorem separates (w : Word) (hw : 0 ∉ w) (t : Bool) (j : BitVec 8) (hj : dot first j = true) :
    ∀ a ∈ (edges t j (w.map axes)).flatMap (fun (a,b,c) => [a,b,c]), ∃ r, dot r a = true := by
  induction w generalizing t j with
  | nil => simp [edges]
  | cons x w ih =>
    simp only [List.mem_cons, not_or] at hw
    have hx : dot first (axes x) = false ∧ ∃ r, dot r (axes x) = true := by
      exact ⟨by rw [← read_axis]; exact decide_eq_false hw.1,
        ⟨fun _ => true, (read_axis (fun _ => true) x).symm⟩⟩
    have step : dot first (axes x ^^^ j) = true := by simp [linear, hx.1, hj]
    have hb : dot first (if t then axes x ^^^ j else j) = true := by split <;> assumption
    intro a ha
    simp only [List.map_cons, edges, List.flatMap_cons, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at ha
    rcases ha with (rfl | rfl | rfl) | ha
    · exact hx.2
    · exact ⟨first, hb⟩
    · exact ⟨first, by rw [linear, hx.1, hb]; rfl⟩
    · exact ih hw.2 _ _ step a ha

theorem converges (w : Word) (hw : w.Perm (labels7 ++ labels7)) :
    ∃ x, Tendsto (term w) atTop (𝓝 x) ∧
      ((∃ r, terminal (dot r) false 1#8 (w.map axes) = true) → x = 0) := by
  have h : (w.map axes).Perm (labels7.map axes ++ labels7.map axes) := by
    rw [← List.map_append]
    exact hw.map axes
  have hc : 1#8 = finish 1#8 (w.map axes) := by
    rw [finish_perm _ _ h]
    decide
  have hw0 : 0 ∉ w := fun he => (by decide : (0 : Fin 8) ∉ labels7 ++ labels7) (hw.mem_iff.mp he)
  obtain ⟨x,hx,hz⟩ := paired_limit dot linear changeRow _ _ _ h hc false
    (separates w hw0 false _ rfl)
  exact ⟨x, hx.congr fun n => (term_row _ n).symm, hz⟩

noncomputable def value (i : Fin 13) (j : Fin 11) (k : Fin 9) (l : Fin 7) (m : Fin 5) (p : Fin 3) :=
  (converges _ (paired i j k l m p)).choose

noncomputable def moment : ℝ := ∑ i, ∑ j, ∑ k, ∑ l, ∑ m, ∑ p, value i j k l m p

theorem vanishes (i : Fin 13) (j : Fin 11) (k : Fin 9) (l : Fin 7) (m : Fin 5) (p : Fin 3)
    (r : Row) (h : terminal (dot r) false 1#8 ((pairing i j k l m p).map axes) = true) :
    value i j k l m p = 0 :=
  (converges _ (paired i j k l m p)).choose_spec.2 ⟨r, h⟩

def survives (w : Word) : Prop := ∀ r, terminal (dot r) false 1#8 (w.map axes) = false

open scoped Classical in
theorem surviving_sum :
    moment = ∑ i, ∑ j, ∑ k, ∑ l, ∑ m,
      ∑ p with survives (pairing i j k l m p), value i j k l m p := by
  unfold moment
  repeat' first | apply Finset.sum_congr rfl | intro
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro p hp h
  by_contra hn
  apply h
  refine Finset.mem_filter.mpr ⟨hp, ?_⟩
  intro r
  apply Bool.eq_false_iff.mpr
  exact fun hr => hn (vanishes _ _ _ _ _ _ r hr)

theorem same_parity (i : Fin 13) (j : Fin 11) (k : Fin 9) (l : Fin 7) (m : Fin 5) (p : Fin 3)
    (u v w : Word) (a : Fin 8) (ha : a ≠ 0) (hu : a ∉ u) (hv : a ∉ v) (hw : a ∉ w)
    (shape : pairing i j k l m p = u ++ a :: (v ++ a :: w)) (odd : v.length % 2 = 1) :
    value i j k l m p = 0 := by
  let r : Row := fun b => decide (a = b)
  have avoids (s : Word) (hs : a ∉ s) : ∀ b ∈ s.map axes, dot r b = false := by
    intro b hb
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
    rw [← read_axis]
    exact decide_eq_false (show a ≠ c from fun eq => hs (eq.symm ▸ hc))
  have start : dot r 1#8 = false := by
    change dot r (axes 0) = false
    rw [← read_axis]
    exact decide_eq_false ha
  have hit : dot r (axes a) = true := by
    rw [← read_axis]
    exact decide_eq_true (show a = a from rfl)
  apply vanishes i j k l m p r
  simp only [shape, List.map_append, List.map_cons]
  rw [terminal_chord _ (linear r) _ _ _ _ _ _ hit start (avoids u hu) (avoids v hv)
    (avoids w hw), List.length_map, odd]
  rfl

theorem seventh_limit : Tendsto (target 7) atTop (𝓝 moment) := by
  have h := tendsto_finsetSum Finset.univ fun i _ =>
    tendsto_finsetSum Finset.univ fun j _ =>
      tendsto_finsetSum Finset.univ fun k _ =>
        tendsto_finsetSum Finset.univ fun l _ =>
          tendsto_finsetSum Finset.univ fun m _ =>
            tendsto_finsetSum Finset.univ fun p _ =>
              (converges _ (paired i j k l m p)).choose_spec.1
  let f := fun t : ℝ =>
    1 / ((1 + 2*t) * (1 + 4*t) * (1 + 6*t) * (1 + 8*t) * (1 + 10*t) * (1 + 12*t))
  have hc : ContinuousAt f 0 := by
    unfold f
    fun_prop (disch := norm_num)
  have ht := hc.tendsto.comp (tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num))
  rw [show f 0 = 1 by norm_num [f]] at ht
  have hh := ht.mul h
  rw [one_mul] at hh
  refine hh.congr fun n => ?_
  rw [← expansion, target, mean_contractions]
  simp only [Function.comp_apply, f, sphereDen, Nat.cast_pow, Nat.cast_ofNat,
    Nat.cast_zero, mul_zero, add_zero, one_mul, Nat.cast_one, mul_one, one_div, inv_pow]
  rw [show (256:ℝ)^n = (2^n)^8 by rw [← pow_mul, mul_comm n, pow_mul]; norm_num]
  field_simp
  ring

end CayleyDickson.Tower.Projection.Seventh
namespace CayleyDickson.Tower
open MeasureTheory SphereMoment
open scoped Finset

theorem uniform_seventh_limit :
    Tendsto (fun n => ∫ x, (gram (unitOperand n x) ^ 7).trace / 2 ^ n
      ∂uniformSphere (Ambient n)) atTop (𝓝 Projection.Seventh.moment) :=
  Projection.Seventh.seventh_limit.congr fun n => (uniform_mean n 7).symm

theorem almost_sure_seventh_limit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (u : ∀ n : ℕ, Ω → Surface (Ambient n))
    (law : ∀ n, MeasurePreserving (u n) P (uniformSphere (Ambient n))) :
    ∀ᵐ x ∂P, Tendsto (fun n => (gram (unitOperand n (u n x)) ^ 7).trace / 2 ^ n)
      atTop (𝓝 Projection.Seventh.moment) := by
  filter_upwards [trace_concentration u law] with x hx
  simpa only [Pi.add_apply, sub_add_cancel, zero_add] using
    (hx 7).add Projection.Seventh.seventh_limit

theorem tail_of_seventh_value {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (u : ∀ n : ℕ, Ω → Surface (Ambient n))
    (law : ∀ n, MeasurePreserving (u n) P (uniformSphere (Ambient n)))
    (h7 : Projection.Seventh.moment = 5019681961 / 9035415) :
    ∀ᵐ x ∂P, ∀ᶠ n in atTop,
      1 / 10 ^ 154 ≤ (#{i | 43933 / 10000 <
        (gram_isHermitian (unitOperand n (u n x))).eigenvalues i} : ℝ) / 2 ^ n := by
  exact tail_of_one_limit u law (h7 ▸ Projection.Seventh.seventh_limit)

end CayleyDickson.Tower
