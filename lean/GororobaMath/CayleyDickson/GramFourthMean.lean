/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GramFourth
public import GororobaMath.CayleyDickson.GramThird
public import GororobaMath.CayleyDickson.GramSymmetry

/-!
# Fourth sphere moment

The three partner choices give 105 pairings. Separate the 81 negative-character
cases from the 14 reducible words, eight triangles and two rotations of the core.
-/

@[expose] public section

open Filter Topology GramLimit
namespace CayleyDickson.Tower.Projection.Fourth

def axes : Fin 5 → BitVec 5 := ![1, 2, 4, 8, 16]

noncomputable def coordinates : Fin 32 ≃ (Fin 5 → Bool) :=
  Equiv.ofBijective (fun r i => dot r (axes i)) (by
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · intro a b h
      have aux : ∀ a b : Fin 32, (∀ i, dot a (axes i) = dot b (axes i)) → a = b := by
        decide
      exact aux a b (congrFun h)
    · simp)

def toggle (r : Fin 32) : Equiv.Perm (Fin 32) where
  toFun i := r ^^^ i
  invFun i := r ^^^ i
  left_inv := by decide +revert
  right_inv := by decide +revert

theorem changeRow (i : Fin 32) : ∃ e : Equiv.Perm (Fin 32),
    ∀ k a, dot (e k) a = (dot i a ^^ dot k a) := by
  refine ⟨toggle i, ?_⟩
  intro k a
  have symm : ∀ r s : Fin 32, dot r s.val = dot s r.val := by decide
  have h := linear a.toFin (BitVec.ofFin i) (BitVec.ofFin k)
  have aux (r : Fin 32) : dot r a = dot a.toFin (BitVec.ofFin r) := by
    simpa using symm r a.toFin
  rw [aux, aux, aux]
  have hx : ∀ i k : Fin 32,
      (BitVec.ofFin (toggle i k) : BitVec 5) = (BitVec.ofFin i ^^^ BitVec.ofFin k) := by
    decide
  rw [hx]
  exact h

noncomputable def term (w : List (Fin 5)) (n : ℕ) : ℝ :=
  (∑ x : Fin 5 → BitVec n, signedWalk false (x 0) (x 0) (w.map x)) / (32 : ℝ) ^ n

theorem term_row (w : List (Fin 5)) (n : ℕ) :
    term w n = rowMean dot (grow false 1#5 (w.map axes) (fun _ => 0#0)) n := by
  have h := assignment_walk dot axes coordinates (fun _ _ => rfl) false 0 w n
  rw [Fintype.card_fin, Nat.cast_ofNat] at h
  exact h.symm

def pairing (i : Fin 7) (j : Fin 5) (k : Fin 3) : List (Fin 5) :=
  1 :: (2 :: (3 :: [4, 4].insertIdx k 3).insertIdx j 2).insertIdx i 1

def trivialWords : List (List (Fin 5)) :=
  [[1,1,2,2,3,3,4,4], [1,1,2,2,3,4,4,3], [1,1,2,3,3,2,4,4], [1,1,2,3,3,4,4,2],
   [1,1,2,3,4,4,3,2], [1,2,2,1,3,3,4,4], [1,2,2,1,3,4,4,3], [1,2,2,3,3,1,4,4],
   [1,2,3,3,2,1,4,4], [1,2,2,3,3,4,4,1], [1,2,2,3,4,4,3,1], [1,2,3,3,2,4,4,1],
   [1,2,3,3,4,4,2,1], [1,2,3,4,4,3,2,1]]

def triangles : List (List (Fin 5)) :=
  [[1,1,2,3,4,2,3,4], [1,2,3,1,2,3,4,4], [1,2,3,1,2,4,4,3], [1,2,3,1,4,4,2,3],
   [1,2,2,3,4,1,3,4], [1,2,3,3,4,1,2,4], [1,2,3,4,4,1,2,3], [1,2,3,4,2,3,4,1]]

def cores : List (List (Fin 5)) := [[1,2,3,1,4,3,2,4], [1,2,3,4,2,1,4,3]]

theorem lost (i : Fin 7) (j : Fin 5) (k : Fin 3)
    (h : pairing i j k ∉ trivialWords) (ht : pairing i j k ∉ triangles)
    (hc : pairing i j k ∉ cores) :
    Tendsto (term (pairing i j k)) atTop (𝓝 0) := by
  have p : ((pairing i j k).map axes).Perm ([2,4,8,16] ++ [2,4,8,16]) := by
    clear h ht hc
    decide +revert
  have fin : 1#5 = finish 1#5 ((pairing i j k).map axes) := by
    clear h ht hc
    decide +revert
  have sep : ∀ a ∈ (edges false 1#5 ((pairing i j k).map axes)).flatMap
      (fun (a, b, c) => [a, b, c]), ∃ r, dot r a = true := by
    clear h ht hc
    decide +revert
  have neg : ∃ r, terminal (dot r) false 1#5 ((pairing i j k).map axes) = true := by
    clear p fin sep
    decide +revert
  obtain ⟨x, hx, hz⟩ := paired_limit dot linear changeRow _ _ _ p fin false sep
  rw [hz neg] at hx
  exact hx.congr fun n => (term_row _ n).symm

theorem sum5 {X : Type*} [Fintype X] (f : (Fin 5 → X) → ℝ) :
    ∑ x, f x = ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f ![a, b, c, d, e] := by
  simp only [← (Fin.consEquiv fun _ : Fin (_+1) => X).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fintype.sum_unique]
  repeat' first | apply Finset.sum_congr rfl | intro
  congr 1

theorem expansion (n : ℕ) :
    (∑ a, contractions (BitVec n) 4 (signedWalk false a a)) / 32^n =
      ∑ i, ∑ j, ∑ k, term (pairing i j k) n := by
  simp only [contractions, term, ← Finset.sum_div, sum5]
  congr 1
  have move {k : ℕ} (f : BitVec n → Fin k → ℝ) :
      (∑ a, ∑ i, f a i) = ∑ i, ∑ a, f a i := Finset.sum_comm
  simp only [move]
  repeat' first | apply Finset.sum_congr rfl | intro
  have single (f : Fin (2*0+1) → ℝ) : ∑ i, f i = f 0 := Fin.sum_univ_one f
  rw [single]
  repeat' first | apply Finset.sum_congr rfl | intro
  simp only [pairing, List.map_cons, List.map_insertIdx, List.map_nil]
  rfl

variable {n : ℕ}

theorem drop0 (p : BitVec n) (w : List (BitVec n)) :
    loopSum (p :: p :: w) = loopSum (w) := by
  exact Finset.sum_congr rfl fun j _ => cancel_inside false p j j [] w

theorem drop1 (a0 p : BitVec n) (w : List (BitVec n)) :
    loopSum (a0 :: p :: p :: w) = loopSum (a0 :: w) := by
  exact Finset.sum_congr rfl fun j _ => cancel_inside false p j j [a0] w

theorem drop2 (a0 a1 p : BitVec n) (w : List (BitVec n)) :
    loopSum (a0 :: a1 :: p :: p :: w) = loopSum (a0 :: a1 :: w) := by
  exact Finset.sum_congr rfl fun j _ => cancel_inside false p j j [a0, a1] w

theorem drop3 (a0 a1 a2 p : BitVec n) (w : List (BitVec n)) :
    loopSum (a0 :: a1 :: a2 :: p :: p :: w) = loopSum (a0 :: a1 :: a2 :: w) := by
  exact Finset.sum_congr rfl fun j _ => cancel_inside false p j j [a0, a1, a2] w

theorem drop4 (a0 a1 a2 a3 p : BitVec n) (w : List (BitVec n)) :
    loopSum (a0 :: a1 :: a2 :: a3 :: p :: p :: w) = loopSum (a0 :: a1 :: a2 :: a3 :: w) := by
  exact Finset.sum_congr rfl fun j _ => cancel_inside false p j j [a0, a1, a2, a3] w

theorem drop5 (a0 a1 a2 a3 a4 p : BitVec n) (w : List (BitVec n)) :
    loopSum (a0 :: a1 :: a2 :: a3 :: a4 :: p :: p :: w) =
      loopSum (a0 :: a1 :: a2 :: a3 :: a4 :: w) := by
  exact Finset.sum_congr rfl fun j _ => cancel_inside false p j j [a0, a1, a2, a3, a4] w

theorem drop6 (a0 a1 a2 a3 a4 a5 p : BitVec n) (w : List (BitVec n)) :
    loopSum (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: p :: p :: w) =
      loopSum (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: w) := by
  exact Finset.sum_congr rfl fun j _ => cancel_inside false p j j [a0, a1, a2, a3, a4, a5] w

theorem sumLoop (w : List (Fin 5)) (n : ℕ) (hz : 0 ∉ w) :
    term w n = (∑ a : BitVec n, ∑ b, ∑ c, ∑ d,
      loopSum (w.map ![0, a, b, c, d])) / (32 : ℝ)^n := by
  rw [term, sum5]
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
  apply Finset.sum_congr rfl
  intro e _
  have h : w.map ![e, a, b, c, d] = w.map ![0, a, b, c, d] := by
    apply List.map_congr_left
    intro i hi
    fin_cases i
    · exact (hz hi).elim
    all_goals rfl
  rw [h]
  rfl

theorem trivial_limit (w : List (Fin 5)) (h : w ∈ trivialWords) :
    Tendsto (term w) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr fun n => ?_
  rw [sumLoop w n (by
    simp only [trivialWords, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)]
  have card : Fintype.card (BitVec n) = 2^n :=
    Fintype.card_congr (labels n) |>.trans (Fintype.card_fin _)
  have unit (a b c d : BitVec n) : loopSum (w.map ![0,a,b,c,d]) = (2:ℝ)^n := by
    simp only [trivialWords, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [List.map_cons, List.map_nil, drop0, drop1, drop2, drop3] <;>
      simp [loopSum, signedWalk, card]
  simp only [unit, Finset.sum_const, Finset.card_univ, card, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat]
  rw [show (32:ℝ)^n = (2^n)^5 by rw [← pow_mul, mul_comm n, pow_mul]; norm_num]
  field_simp

theorem triSum (n : ℕ) :
    (∑ a : BitVec n, ∑ b, ∑ c, loopSum [a,b,c,a,b,c]) / (16 : ℝ)^n =
    Third.term [1,2,3,1,2,3] n := by
  rw [Third.term, Third.sum4]
  congr 1
  symm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]
  rfl

theorem boundary (a b c d : BitVec n) :
    loopSum [a,b,c,d,b,c,d,a] = loopSum [b,c,d,b,c,d] := by
  have h : ([1,2,3,4,2,3,4,1] : List (Fin 5)).Perm ([1,2,3,4] ++ [1,2,3,4]) := by
    decide
  exact loop_cancel_boundary a [b,c,d,b,c,d] [a,b,c,d] (h.map ![0,a,b,c,d])

theorem triangle_limit (w : List (Fin 5)) (h : w ∈ triangles) :
    Tendsto (term w) atTop (𝓝 0) := by
  refine triangle_walk_limit.congr fun n => ?_
  have ht := Third.term_row [1,2,3,1,2,3] n
  change Third.term [1,2,3,1,2,3] n =
    rowMean triangleRow (grow false 1#4 [2,4,8,2,4,8] (fun _ => 0#0)) n at ht
  rw [← ht, ← triSum, sumLoop w n (by
    simp only [triangles, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)]
  have card : Fintype.card (BitVec n) = 2^n :=
    Fintype.card_congr (labels n) |>.trans (Fintype.card_fin _)
  have pow : (32:ℝ)^n = 2^n * 16^n := by rw [← mul_pow]; norm_num
  simp only [triangles, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [List.map_cons, List.map_nil, Matrix.cons_val, drop0, drop1, drop2, drop3, drop4,
      drop5, drop6, boundary, Finset.sum_const, Finset.card_univ, card, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat, ← Finset.mul_sum, pow] <;> field_simp

theorem rotate (a b c d : BitVec n) :
    loopSum [a,b,c,d,b,a,d,c] = loopSum [b,c,d,b,a,d,c,a] := by
  have h : ([1,2,3,4,2,1,4,3] : List (Fin 5)).Perm ([1,2,3,4] ++ [1,2,3,4]) := by
    decide
  exact (loop_rotate a [b,c,d,b,a,d,c] [a,b,c,d] (h.map ![0,a,b,c,d])).symm

theorem core_limit (w : List (Fin 5)) (h : w ∈ cores) :
    Tendsto (term w) atTop (𝓝 (23 / 155)) := by
  have main : Tendsto (term [1,2,3,1,4,3,2,4]) atTop (𝓝 (23 / 155)) :=
    walk_limit.congr fun n => (term_row [1,2,3,1,4,3,2,4] n).symm
  simp only [cores, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl
  · exact main
  refine main.congr fun n => ?_
  rw [sumLoop _ n (by decide), sumLoop _ n (by decide)]
  congr 1
  symm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro d _
  exact rotate d a b c

def units (w : List (Fin 5)) : ℕ :=
  if w ∈ trivialWords then 155 else if w ∈ cores then 23 else 0

theorem each_limit (i : Fin 7) (j : Fin 5) (k : Fin 3) :
    Tendsto (term (pairing i j k)) atTop (𝓝 ((units (pairing i j k) : ℝ) / 155)) := by
  unfold units
  split
  next h =>
    simpa using trivial_limit _ h
  next h =>
    split
    next hc => simpa using core_limit _ hc
    next hc =>
      by_cases ht : pairing i j k ∈ triangles
      · simpa using triangle_limit _ ht
      · simpa using lost i j k h ht hc

theorem numerator_sum : (∑ i, ∑ j, ∑ k, units (pairing i j k)) = 2216 := by
  decide

theorem fourth_limit : Tendsto (target 4) atTop (𝓝 (2216 / 155)) := by
  have h := tendsto_finsetSum Finset.univ fun i _ =>
    tendsto_finsetSum Finset.univ fun j _ =>
      tendsto_finsetSum Finset.univ fun k _ => each_limit i j k
  simp only [← Finset.sum_div, ← Nat.cast_sum, numerator_sum, Nat.cast_ofNat] at h
  let f := fun t : ℝ => 1 / ((1 + 2*t) * (1 + 4*t) * (1 + 6*t))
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
  rw [show (32:ℝ)^n = (2^n)^5 by rw [← pow_mul, mul_comm n, pow_mul]; norm_num]
  field_simp
  ring

end CayleyDickson.Tower.Projection.Fourth

namespace CayleyDickson.Tower

open MeasureTheory SphereMoment
open scoped Finset

theorem uniform_mean (n k : ℕ) :
    (∫ x, (gram (unitOperand n x) ^ k).trace / 2 ^ n ∂uniformSphere (Ambient n)) =
      target k n := by
  have h := trace_integral (EuclideanSpace.basisFun (Fin (2 ^ n)) ℝ) (labels n) k
  change (∫ x, (gram (unitOperand n x) ^ k).trace / 2 ^ n ∂sphereMeasure (Ambient n)) =
    (sphereMeasure (Ambient n)).real Set.univ * target k n at h
  rw [uniformSphere, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul, h]
  exact inv_mul_cancel_left₀ sphereMeasure_real_univ_pos.ne' _

theorem uniform_fourth_limit :
    Tendsto (fun n => ∫ x, (gram (unitOperand n x) ^ 4).trace / 2 ^ n
      ∂uniformSphere (Ambient n)) atTop (𝓝 (2216 / 155)) :=
  Projection.Fourth.fourth_limit.congr fun n => (uniform_mean n 4).symm

theorem fourth_excess : Tendsto (fun n => target 4 n - 14) atTop (𝓝 (46 / 155)) := by
  convert Projection.Fourth.fourth_limit.sub_const 14 using 2
  norm_num

theorem tail_of_three_limits {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (u : ∀ n : ℕ, Ω → Surface (Ambient n))
    (law : ∀ n, MeasurePreserving (u n) P (uniformSphere (Ambient n)))
    (h5 : Tendsto (target 5) atTop (𝓝 (87970 / 1953)))
    (h6 : Tendsto (target 6) atTop (𝓝 (63332348 / 413385)))
    (h7 : Tendsto (target 7) atTop (𝓝 (5019681961 / 9035415))) :
    ∀ᵐ x ∂P, ∀ᶠ n in atTop,
      1 / 10 ^ 154 ≤ (#{i | 43933 / 10000 <
        (gram_isHermitian (unitOperand n (u n x))).eigenvalues i} : ℝ) / 2 ^ n := by
  exact tail_of_four_limits u law Projection.Fourth.fourth_limit h5 h6 h7

end CayleyDickson.Tower
