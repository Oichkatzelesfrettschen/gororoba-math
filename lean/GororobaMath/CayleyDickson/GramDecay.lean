/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GramWeights
public import GororobaMath.CayleyDickson.GramOverlap

/-!
# Bounds for the first two moments of a normalized trace

The Gaussian comparison charges each crossing to a pair of marked
positions. The dimension enters only through the remaining free letters.
-/

@[expose] public section

open GramLimit

noncomputable section

namespace CayleyDickson.Tower

variable {n d : ℕ} (e : BitVec n ≃ Fin d)

theorem dim_eq : Fintype.card (BitVec n) = 2 ^ n := by
  rw [Fintype.card_congr BitVec.equivFin.toEquiv, Fintype.card_fin]

theorem pair_pos (k : ℕ) : 0 < pairCount k := by
  induction k with
  | zero => simp [pairCount]
  | succ k ih => rw [pairCount]; positivity

theorem mean_upper (k : ℕ) : meanSum e k ≤ pairCount k := by
  have hd : Fintype.card (BitVec n) = d := by rw [Fintype.card_congr e, Fintype.card_fin]
  have hp : 0 < (d : ℝ) := by rw [← hd, dim_eq]; positivity
  rw [mean_wick, inv_mul_le_iff₀ (lt_of_lt_of_le (by positivity) (radial_power d k))]
  apply trace_upper
  intro j
  refine le_trans (total_mono _ _ wick fun w _ => ?_) ?_
  · exact mul_le_of_le_one_right (wick_nonneg _) ((le_abs_self _).trans (walk_le _ _ _ _))
  rw [wick_total, hd]
  exact mul_le_mul_of_nonneg_right (radial_power _ _) (pair_pos _).le

def excess (k : ℕ) (n : ℕ) :=
  (traceSum (n := n) k fun v => traceSum k fun w => wick (v ++ w)) -
    traceSum (n := n) k wick ^ 2

theorem excess_bound (k m : ℕ) (h : 2 * k = m + 1) :
    excess k n ≤ (m + 1 : ℝ) ^ 2 * ((2 : ℝ) ^ n) ^ m * pairCount m := by
  have eq : excess k n = traceSum (n := n) k (fun v =>
      traceSum k fun w => wick (v ++ w) - wick v * wick w) := by
    simp only [trace_sub, traceSum_scale]
    have c : (fun v : List (BitVec n) => wick v * traceSum (n := n) k wick) =
        (fun v => traceSum (n := n) k wick * wick v) := funext fun _ => mul_comm _ _
    rw [c, traceSum_scale, excess, sq]
  rw [eq]
  apply trace_upper
  intro j
  refine le_trans (total_mono _ _ (fun v => total (2 * k) (cover j v)) fun v _ => ?_) ?_
  · rw [mul_comm, ← traceSum_scale]
    apply trace_upper
    intro l
    refine total_mono _ _ _ fun w _ => ?_
    rw [mul_assoc, mul_comm (signedWalk false j j v)]
    exact term_bound j l v w
  rw [h, cover_total, ← two_mul m, wick_total, dim_eq, Nat.cast_pow, Nat.cast_ofNat, mul_assoc]

theorem variance_comparison (k : ℕ) :
    varianceSum e k ≤ (sphereDen d (k + k))⁻¹ * excess k n := by
  rw [varianceSum, double_wick, mean_wick, excess, mul_sub, mul_pow]
  apply sub_le_sub_left
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have hd : 0 < d := Nat.pos_of_ne_zero fun h => by have := (e 0).isLt; omega
  rw [inv_pow, sq]
  exact inv_anti₀ (mul_pos (lt_of_lt_of_le (by positivity) (radial_power d k))
    (lt_of_lt_of_le (by positivity) (radial_power d k))) (radial_mul d k k)

def varianceConstant (k : ℕ) := (2 * (k : ℝ)) ^ 2 * pairCount (2 * k - 1)

theorem variance_upper (k : ℕ) :
    varianceSum e k ≤ varianceConstant k * (1 / 2) ^ n := by
  refine (variance_comparison e k).trans ?_
  have hd : d = 2 ^ n := by rw [← dim_eq, Fintype.card_congr e, Fintype.card_fin]
  rw [hd]
  have hp : 0 < sphereDen (2 ^ n) (k + k) :=
    lt_of_lt_of_le (by positivity) (radial_power _ _)
  rw [inv_mul_le_iff₀ hp]
  cases k with
  | zero =>
    simp [excess, traceSum, words, signedWalk, wick, gaussian, varianceConstant,
      pairCount, dim_eq, sphereDen]
  | succ k =>
    let m := 2 * (k + 1) - 1
    have hm : 2 * (k + 1) = m + 1 := by unfold m; omega
    refine (excess_bound _ _ hm).trans ?_
    have hc : 0 ≤ varianceConstant (k + 1) * (1 / 2) ^ n := by
      unfold varianceConstant
      exact mul_nonneg (mul_nonneg (sq_nonneg _) (pair_pos _).le) (by positivity)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (radial_power _ _) hc)
    have he : (m : ℝ) + 1 = 2 * ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hm.symm
    rw [← two_mul (k + 1), hm, pow_succ, Nat.cast_pow, Nat.cast_ofNat, one_div,
      inv_pow, varianceConstant, he]
    change _ ≤ _ * ((_ * pairCount m) * _)
    field_simp
    exact le_of_eq (by ring)

end CayleyDickson.Tower
