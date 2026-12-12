/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GramCrossing
public import GororobaMath.CayleyDickson.SphereIntegral

/-!
# Integrating signed Gram walks

Index the orthonormal coordinates by a bijection with the recursive basis.
The weight of a word counts all occurrences, including repeated labels.
-/

@[expose] public section

open GramLimit MeasureTheory Module SphereMoment
open scoped RealInnerProductSpace

noncomputable section

namespace CayleyDickson.Tower

variable {n d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (b : OrthonormalBasis (Fin d) ℝ E) (e : BitVec n ≃ Fin d)

def operand (x : Surface E) : Tower ℝ n :=
  (basis ℝ n).equivFun.symm fun p => ⟪b (e p), (x : E)⟫

theorem operand_coeff (x : Surface E) (p : BitVec n) :
    coefficient (operand b e x) p = ⟪b (e p), (x : E)⟫ := by
  rw [coefficient, operand, ← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]

def visits : List (BitVec n) → Fin d → ℕ
  | [] => fun _ => 0
  | p :: w => inc (visits w) (e p)

theorem coord_prod (x : Surface E) (w : List (BitVec n)) :
    monomial (operand b e x) w = ∏ j, ⟪b j, (x : E)⟫ ^ visits e w j := by
  induction w with
  | nil => simp [monomial, visits]
  | cons p w ih =>
    rw [visits, inc_prod (fun j m => ⟪b j, (x : E)⟫ ^ m) (fun j _ => ⟪b j, (x : E)⟫)
      (fun j m => pow_succ _ _) _ _, ← ih, mul_comm]
    simp [monomial, operand_coeff]

theorem monomial_continuous (w : List (BitVec n)) :
    Continuous fun x : Surface E => monomial (operand b e x) w := by
  simp only [coord_prod]
  exact continuous_finsetProd _ fun j _ => (continuous_inner_coe (b j)).pow _

def wordWeight (m : Fin d → ℕ) : ℝ :=
  if ∀ j, m j % 2 = 0 then
    (∏ j, pairCount (m j / 2)) / sphereDen d (∑ j, m j / 2)
  else 0

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem integrate_word (w : List (BitVec n)) :
    (∫ x : Surface E, monomial (operand b e x) w ∂sphereMeasure E) =
      (sphereMeasure E).real Set.univ * wordWeight (visits e w) := by
  have hd : 0 < d := Nat.pos_of_ne_zero fun h => by
    have hl := (e 0).isLt
    omega
  simp only [coord_prod]
  generalize visits e w = m
  unfold wordWeight
  split
  · rename_i hm
    let a := fun j => m j / 2
    have eq (j : Fin d) : m j = 2 * a j := by
      dsimp only [a]
      have := hm j
      omega
    have pos : 0 < sphereDen d (∑ j, a j) :=
      lt_of_lt_of_le (by positivity) (radial_power d _)
    rw [← mul_div_assoc, eq_div_iff pos.ne', mul_comm]
    conv_lhs => enter [2, 2, x, 2, j]; rw [eq j]
    exact surface_even b a
  · rename_i hm
    push Not at hm
    obtain ⟨i, hi⟩ := hm
    rw [mul_zero]
    exact surface_odd b m i (Nat.odd_iff.mpr (by omega))

theorem integrate_words (k : ℕ) (f : List (BitVec n) → Surface E → ℝ)
    (hf : ∀ w, Integrable (f w) (sphereMeasure E)) :
    Integrable (fun x => words n k fun w => f w x) (sphereMeasure E) ∧
    (∫ x, words n k (fun w => f w x) ∂sphereMeasure E) =
      words n k fun w => ∫ x, f w x ∂sphereMeasure E := by
  induction k generalizing f with
  | zero => exact ⟨hf [], rfl⟩
  | succ k ih =>
    have step (p q : BitVec n) := ih (fun w => f (p :: q :: w)) (fun w => hf _)
    simp only [words]
    refine ⟨integrable_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ =>
      (step p q).1, ?_⟩
    rw [integral_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => (step p q).1]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [integral_finsetSum _ fun q _ => (step p q).1]
    exact Finset.sum_congr rfl fun q _ => (step p q).2

def traceSum (k : ℕ) (f : List (BitVec n) → ℝ) :=
  (∑ j, words n k fun w => f w * signedWalk false j j w) / 2 ^ n

theorem traceSum_scale (k : ℕ) (f : List (BitVec n) → ℝ) (c : ℝ) :
    traceSum k (fun w => c * f w) = c * traceSum k f := by
  simp only [traceSum, mul_assoc, words_scale, ← Finset.mul_sum, mul_div_assoc]

theorem trace_eq_sum (a : Tower ℝ n) (k : ℕ) :
    (gram a ^ k).trace / 2 ^ n = traceSum k (monomial a) := by
  rw [← gramMeasure_power, spectral_walk]
  rfl

theorem integrate_sum (k : ℕ) (f : List (BitVec n) → Surface E → ℝ)
    (hf : ∀ w, Integrable (f w) (sphereMeasure E)) :
    Integrable (fun x => traceSum k fun w => f w x) (sphereMeasure E) ∧
    (∫ x, traceSum k (fun w => f w x) ∂sphereMeasure E) =
      traceSum k fun w => ∫ x, f w x ∂sphereMeasure E := by
  have step (j : BitVec n) := integrate_words k
    (fun w x => f w x * signedWalk false j j w) (fun w => (hf w).mul_const _)
  refine ⟨(integrable_finsetSum _ fun j _ => (step j).1).div_const _, ?_⟩
  simp only [traceSum, integral_div]
  rw [integral_finsetSum _ fun j _ => (step j).1]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(step j).2]
  simp only [integral_mul_const]

theorem trace_integral (k : ℕ) :
    (∫ x : Surface E, (gram (operand b e x) ^ k).trace / 2 ^ n ∂sphereMeasure E) =
      (sphereMeasure E).real Set.univ * traceSum k (fun w => wordWeight (visits e w)) := by
  simp only [trace_eq_sum]
  rw [(integrate_sum k (fun w x => monomial (operand b e x) w)
    (fun w => integrable_of_continuous (monomial_continuous b e w))).2]
  simp only [integrate_word, traceSum_scale]

theorem double_integral (k l : ℕ) :
    (∫ x : Surface E, ((gram (operand b e x) ^ k).trace / 2 ^ n) *
      ((gram (operand b e x) ^ l).trace / 2 ^ n) ∂sphereMeasure E) =
      (sphereMeasure E).real Set.univ * traceSum l (fun v =>
        traceSum k fun w => wordWeight (visits e (v ++ w))) := by
  let f := fun (v w : List (BitVec n)) (x : Surface E) => monomial (operand b e x) (v ++ w)
  have hi (v : List (BitVec n)) := integrate_sum k (f v)
    (fun w => integrable_of_continuous (monomial_continuous b e (v ++ w)))
  have eq (x : Surface E) : ((gram (operand b e x) ^ k).trace / 2 ^ n) *
      ((gram (operand b e x) ^ l).trace / 2 ^ n) =
      traceSum l fun v => traceSum k fun w => f v w x := by
    simp only [f, monomial, List.map_append, List.prod_append, traceSum_scale, trace_eq_sum]
    rw [← traceSum_scale]
    congr 1
    funext v
    exact mul_comm _ _
  simp only [eq]
  rw [(integrate_sum l (fun v x => traceSum k fun w => f v w x) (fun v => (hi v).1)).2]
  simp only [(hi _).2]
  simp only [f, integrate_word, traceSum_scale]

end CayleyDickson.Tower
