/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GramCharacter
public import GororobaMath.CayleyDickson.TwoTermRecursion
public import GororobaMath.CayleyDickson.GramSecond
public import GororobaMath.CayleyDickson.GramContraction

/-!
# The third mean of the recursive Gram matrix

Splitting off the top bit of every label identifies the uniform sum
over assignments with the uniform row recurrence. In degree six the
two partner positions have five and three choices. Five terms cancel
in adjacent pairs. Nine have nontrivial terminal character. The last
term uses the crossing triangle certificate.
-/

@[expose] public section

open Filter Topology
namespace CayleyDickson.Tower.Projection
variable {A R I : Type*} [Fintype R]

theorem row_last (row : R → A → Bool) (f : List (A → Bool) → ℝ) (n : ℕ) :
    rowMean row f (n + 1) =
    (∑ r, rowMean row (fun rs => f (rs ++ [row r])) n) / Fintype.card R := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [rowMean]
    conv_lhs => simp only [ih, List.cons_append, ← Finset.sum_div]
    conv_rhs => simp only [rowMean, List.cons_append, ← Finset.sum_div]
    rw [Finset.sum_comm]

noncomputable def accumulate (F : ∀ n : ℕ, (I → BitVec n) → ℝ)
    (basis : I → A) {n : ℕ} (x : I → BitVec n) : List (A → Bool) → ℝ
  | [] => F n x
  | r :: rs => accumulate F basis (fun i => BitVec.cons (r (basis i)) (x i)) rs

theorem accumulate_last (F : ∀ n : ℕ, (I → BitVec n) → ℝ)
    (b : I → A) {n : ℕ} (x : I → BitVec n) (rs : List (A → Bool)) (r : A → Bool) :
    accumulate F b x (rs ++ [r]) =
      accumulate (fun k y => F (k+1) fun i => BitVec.cons (r (b i)) (y i)) b x rs := by
  induction rs generalizing n with
  | nil => rfl
  | cons a rs ih =>
    rw [List.cons_append, accumulate, accumulate, ih]

variable [Fintype I] [DecidableEq I]

def assignEquiv (e : R ≃ (I → Bool)) (n : ℕ) :
    R × (I → BitVec n) ≃ (I → BitVec (n + 1)) :=
  (e.prodCongr (Equiv.refl _)).trans
    ((Equiv.arrowProdEquivProdArrow I (fun _ => Bool) (fun _ => BitVec n)).symm.trans
      (Equiv.arrowCongr (Equiv.refl I) (consEquiv n)))

theorem assignment_mean (row : R → A → Bool) (b : I → A)
    (e : R ≃ (I → Bool)) (he : ∀ r i, e r i = row r (b i))
    (F : ∀ n : ℕ, (I → BitVec n) → ℝ) (n : ℕ) :
    rowMean row (accumulate F b (fun _ => 0#0)) n =
      (∑ x, F n x) / (Fintype.card R : ℝ) ^ n := by
  induction n generalizing F with
  | zero =>
    have hu : Subsingleton (BitVec 0) :=
      ⟨fun a b => by exact BitVec.eq_of_toNat_eq (by omega)⟩
    let _ : Unique (I → BitVec 0) := ⟨⟨fun _ => 0#0⟩, fun _ => Subsingleton.elim _ _⟩
    rw [Fintype.sum_unique, pow_zero, div_one]
    rfl
  | succ n ih =>
    rw [row_last, ← Equiv.sum_comp (assignEquiv e n), Fintype.sum_prod_type, pow_succ, ← div_div]
    simp only [accumulate_last, ih, ← Finset.sum_div]
    have eq (r : R) (x : I → BitVec n) : assignEquiv e n (r, x) =
        fun i => BitVec.cons (row r (b i)) (x i) := by
      funext i
      rw [← he]
      rfl
    simp only [eq]

omit [Fintype I] [DecidableEq I] in
theorem accumulate_walk {m n : ℕ} (t : Bool) (i : I) (w : List I) (b : I → BitVec m)
    (x : BitVec m → BitVec n) (rs : List (BitVec m → Bool)) :
    accumulate (fun _ y => signedWalk t (y i) (y i) (w.map y)) b (x ∘ b) rs =
      grow t (b i) (w.map b) x rs := by
  induction rs generalizing n with
  | nil => simp [accumulate, grow]
  | cons r rs ih =>
    rw [accumulate, grow]
    exact ih (extend x r)

theorem assignment_walk {m : ℕ} (row : R → BitVec m → Bool) (b : I → BitVec m)
    (e : R ≃ (I → Bool)) (he : ∀ r i, e r i = row r (b i))
    (t : Bool) (i : I) (w : List I) (n : ℕ) :
    rowMean row (grow t (b i) (w.map b) (fun _ => 0#0)) n =
      (∑ x : I → BitVec n, signedWalk t (x i) (x i) (w.map x)) / (Fintype.card R : ℝ) ^ n := by
  rw [← assignment_mean row b e he (fun _ y => signedWalk t (y i) (y i) (w.map y))]
  apply rowMean_congr
  intro rs _
  exact (accumulate_walk t i w b (fun _ => 0#0) rs).symm

end CayleyDickson.Tower.Projection

namespace CayleyDickson.Tower.Projection.Third

def axes : Fin 4 → BitVec 4 := ![1, 2, 4, 8]

noncomputable def coordinates : Fin 16 ≃ (Fin 4 → Bool) :=
  Equiv.ofBijective (fun r i => triangleRow r (axes i)) (by
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · intro a b h
      have aux : ∀ a b : Fin 16,
          (∀ i, triangleRow a (axes i) = triangleRow b (axes i)) → a = b := by decide
      exact aux a b (congrFun h)
    · simp)

def rowToggle (r : Fin 16) : Equiv.Perm (Fin 16) where
  toFun i := (r ^^^ i)
  invFun i := (r ^^^ i)
  left_inv := by decide +revert
  right_inv := by decide +revert

theorem changeRow (i : Fin 16) : ∃ e : Equiv.Perm (Fin 16),
    ∀ k a, triangleRow (e k) a = (triangleRow i a ^^ triangleRow k a) := by
  refine ⟨rowToggle i, ?_⟩
  intro k a
  have aux : ∀ i k : Fin 16, ∀ a : BitVec 4,
      triangleRow (i ^^^ k) a = (triangleRow i a ^^ triangleRow k a) := by decide
  exact aux i k a

theorem rowLinear (i : Fin 16) (a b : BitVec 4) :
    triangleRow i (a ^^^ b) = (triangleRow i a ^^ triangleRow i b) := by
  simp only [triangleRow, BitVec.getElem_xor]
  generalize i.val.testBit 0 = x
  generalize i.val.testBit 1 = y
  generalize i.val.testBit 2 = z
  generalize i.val.testBit 3 = u
  cases x <;> cases y <;> cases z <;> cases u <;> simp [Bool.xor_left_comm, Bool.xor_comm]

noncomputable def term (w : List (Fin 4)) (n : ℕ) : ℝ :=
  (∑ x : Fin 4 → BitVec n, signedWalk false (x 0) (x 0) (w.map x)) / (16 : ℝ) ^ n

theorem term_row (w : List (Fin 4)) (n : ℕ) :
    term w n = rowMean triangleRow (grow false 1#4 (w.map axes) (fun _ => 0#0)) n := by
  have h := assignment_walk triangleRow axes coordinates (fun _ _ => rfl) false 0 w n
  rw [Fintype.card_fin, Nat.cast_ofNat] at h
  exact h.symm

theorem vanish (w : List (Fin 4))
    (p : (w.map axes).Perm ([2, 4, 8] ++ [2, 4, 8]))
    (hc : 1#4 = finish 1#4 (w.map axes))
    (sep : ∀ a ∈ (edges false 1#4 (w.map axes)).flatMap (fun (a, b, c) => [a, b, c]),
      ∃ i, triangleRow i a = true)
    (neg : ∃ i, terminal (triangleRow i) false 1#4 (w.map axes) = true) :
    Tendsto (term w) atTop (𝓝 0) := by
  obtain ⟨x, hx, hz⟩ := paired_limit triangleRow rowLinear changeRow _ _ _ p hc false sep
  rw [hz neg] at hx
  exact hx.congr fun n => (term_row w n).symm

def word (i : Fin 5) (j : Fin 3) : List (Fin 4) :=
  1 :: (2 :: [3, 3].insertIdx j 2).insertIdx i 1

def value (i : Fin 5) (j : Fin 3) : ℝ :=
  if (i = 0 ∧ j ≠ 1) ∨ (i = 2 ∧ j = 0) ∨ (i = 4 ∧ j ≠ 1) then 1 else 0

theorem lost (i : Fin 5) (j : Fin 3)
    (h : ¬((i = 0 ∧ j ≠ 1) ∨ (i = 2 ∧ j = 0) ∨ (i = 4 ∧ j ≠ 1)))
    (ne : (i, j) ≠ (2, 1)) :
    Tendsto (term (word i j)) atTop (𝓝 0) := by
  apply vanish
  · clear h ne
    decide +revert
  · clear h ne
    decide +revert
  · clear h ne
    decide +revert
  · decide +revert

theorem kept (i : Fin 5) (j : Fin 3)
    (h : (i = 0 ∧ j ≠ 1) ∨ (i = 2 ∧ j = 0) ∨ (i = 4 ∧ j ≠ 1))
    (n : ℕ) (x : Fin 4 → BitVec n) :
    signedWalk false (x 0) (x 0) ((word i j).map x) = 1 := by
  have aux (p q : BitVec n) : signedWalk false (x 0) (x 0) [p, q, q, p] = 1 := by
    rw [show [p, q, q, p] = [p] ++ q :: q :: [p] from rfl, cancel_inside]
    rw [List.singleton_append, cancel_pair]
    simp [signedWalk]
  rcases h with ⟨rfl, hj⟩ | ⟨rfl, rfl⟩ | ⟨rfl, hj⟩
  · fin_cases j
    · change signedWalk false (x 0) (x 0) [x 1, x 1, x 2, x 2, x 3, x 3] = 1
      rw [cancel_pair, cancel_pair, cancel_pair]
      simp [signedWalk]
    · exact (hj rfl).elim
    · change signedWalk false (x 0) (x 0) [x 1, x 1, x 2, x 3, x 3, x 2] = 1
      rw [cancel_pair, aux]
  · change signedWalk false (x 0) (x 0) ([x 1] ++ x 2 :: x 2 :: [x 1, x 3, x 3]) = 1
    rw [cancel_inside, List.singleton_append, cancel_pair, cancel_pair]
    simp [signedWalk]
  · fin_cases j
    · change signedWalk false (x 0) (x 0) ([x 1] ++ x 2 :: x 2 :: [x 3, x 3, x 1]) = 1
      rw [cancel_inside, List.singleton_append, aux]
    · exact (hj rfl).elim
    · change signedWalk false (x 0) (x 0) ([x 1, x 2] ++ x 3 :: x 3 :: [x 2, x 1]) = 1
      rw [cancel_inside]
      exact aux _ _

theorem each_limit (i : Fin 5) (j : Fin 3) :
    Tendsto (term (word i j)) atTop (𝓝 (value i j)) := by
  unfold value
  split
  next h =>
    refine tendsto_const_nhds.congr fun n => ?_
    have card : Fintype.card (BitVec n) = 2^n :=
      Fintype.card_congr (labels n) |>.trans (Fintype.card_fin _)
    simp only [term, kept i j h, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      card, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
    rw [← pow_mul, mul_comm n, pow_mul]
    norm_num
  next h =>
    by_cases he : (i, j) = (2, 1)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      refine triangle_walk_limit.congr fun n => ?_
      exact (term_row (word 2 1) n).symm
    exact lost i j h he

open GramLimit

theorem sum4 {X : Type*} [Fintype X] (f : (Fin 4 → X) → ℝ) :
    ∑ x, f x = ∑ a, ∑ b, ∑ c, ∑ d, f ![a, b, c, d] := by
  simp only [← (Fin.consEquiv fun _ : Fin (_+1) => X).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fintype.sum_unique]
  repeat' first | apply Finset.sum_congr rfl | intro
  congr 1

theorem expansion (n : ℕ) :
    (∑ a, contractions (BitVec n) 3 (signedWalk false a a)) / 16^n =
      ∑ i, ∑ j, term (word i j) n := by
  simp only [contractions, term, ← Finset.sum_div, sum4]
  congr 1
  have move {k : ℕ} (f : BitVec n → Fin k → ℝ) :
      (∑ a, ∑ i, f a i) = ∑ i, ∑ a, f a i := Finset.sum_comm
  simp only [move]
  repeat' first | apply Finset.sum_congr rfl | intro
  have single (f : Fin (2*0+1) → ℝ) : ∑ i, f i = f 0 := Fin.sum_univ_one f
  rw [single]
  repeat' first | apply Finset.sum_congr rfl | intro
  simp only [word, List.map_cons, List.map_insertIdx, List.map_nil]
  rfl

theorem third_limit : Tendsto (target 3) atTop (𝓝 5) := by
  have h := tendsto_finsetSum Finset.univ fun i _ =>
    tendsto_finsetSum Finset.univ fun j _ => each_limit i j
  have hv : (∑ i, ∑ j, value i j) = 5 := by
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
    norm_num [value]
  rw [hv] at h
  let f := fun t : ℝ => 1 / ((1 + 2*t) * (1 + 4*t))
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
  rw [show (16:ℝ)^n = (2^n)^4 by rw [← pow_mul, mul_comm n, pow_mul]; norm_num]
  field_simp
  ring
end CayleyDickson.Tower.Projection.Third

namespace CayleyDickson.Tower
open GramLimit MeasureTheory SphereMoment
open scoped Finset

theorem tail_of_four_limits {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (u : ∀ n : ℕ, Ω → Surface (Ambient n))
    (law : ∀ n, MeasurePreserving (u n) P (uniformSphere (Ambient n)))
    (h4 : Tendsto (target 4) atTop (𝓝 (2216 / 155)))
    (h5 : Tendsto (target 5) atTop (𝓝 (87970 / 1953)))
    (h6 : Tendsto (target 6) atTop (𝓝 (63332348 / 413385)))
    (h7 : Tendsto (target 7) atTop (𝓝 (5019681961 / 9035415))) :
    ∀ᵐ x ∂P, ∀ᶠ n in atTop,
      1 / 10 ^ 154 ≤ (#{i | 43933 / 10000 <
        (gram_isHermitian (unitOperand n (u n x))).eigenvalues i} : ℝ) / 2 ^ n := by
  exact tail_of_five_limits u law Projection.Third.third_limit h4 h5 h6 h7

end CayleyDickson.Tower
