/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.Analysis.CataldoMoments

/-!
# The compact Frobenius equation

The Euler derivative multiplies each coefficient by its index.
The indicial power accounts for the constant part of the potential.
-/

@[expose] public section
open Filter Topology Complex Set
namespace GororobaMath.Cataldo
noncomputable section

def regSeries (a : ℕ → ℝ) (t : ℝ) := ∑' n : ℕ, a n * t ^ n
def regMoment (a : ℕ → ℝ) (t : ℝ) := ∑' n : ℕ, (n : ℝ) * a n * t ^ n

theorem summable_reg {a : ℕ → ℝ} {K t : ℝ} (ha : ∀ n, |a n| * (3 / 4 : ℝ) ^ n ≤ K)
    (ht : 0 < t) (hr : t < 3 / 4) : Summable (fun n : ℕ => a n * t^n) := by
  simpa only [pow_zero, one_mul] using summable_moment ha 0 ht.le hr

theorem recurrence_cauchy_product {s K t : ℝ} {p a : ℕ → ℝ}
    (hp : ∀ k : ℕ, |p k| ≤ 32 * ((k : ℝ) + 1))
    (ha : ∀ n : ℕ, |a n| * (3 / 4 : ℝ) ^ n ≤ K)
    (rec : CompactRecurrence s p a) (ht : 0 < t) (hr : t < 3 / 4) :
    (2*s-1) * regMoment a t + compactMoment a 2 t =
      (∑' k : ℕ, p (k + 1) * t ^ (k + 1)) * regSeries a t := by
  have ht1 : ‖t‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos ht]; linarith
  have hp1 : Summable (fun k : ℕ => ‖p (k+1) * t^(k+1)‖) := by
    have g := hasSum_geometric_of_norm_lt_one ht1
    have h := hasSum_coe_mul_geometric_of_norm_lt_one ht1
    have d := ((h.summable.add (g.summable.mul_left 2)).mul_left (32*t))
    refine d.of_nonneg_of_le (fun _ => norm_nonneg _) fun k => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos ht]
    apply le_trans (mul_le_mul_of_nonneg_right (hp _) (by positivity))
    simp only [Nat.cast_add, Nat.cast_one, pow_succ]
    ring_nf
    exact le_rfl
  have h1 : Summable (fun n : ℕ => (n : ℝ) * a n * t^n) := by
    simpa only [pow_one] using summable_moment ha 1 ht.le hr
  have dm := h1.mul_left (2*s-1)
  have d2 := summable_moment ha 2 ht.le hr
  unfold regMoment compactMoment regSeries
  rw [← tsum_mul_left, ← dm.tsum_add d2, (dm.add d2).tsum_eq_zero_add,
    tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hp1 (summable_reg ha ht hr).norm]
  simp only [Nat.cast_zero, zero_mul, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add]
  apply tsum_congr
  intro n
  calc
    _ = ((n+1 : ℕ) * (((n+1 : ℕ) : ℝ)-1+2*s) * a (n+1)) * t^(n+1) := by ring
    _ = _ := by
      rw [rec.2 _ (Nat.succ_pos n), Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k hk
      have hk' : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      rw [Nat.succ_sub_one]
      conv_lhs => rw [show n+1 = k+1+(n-k) by omega, pow_add]
      ring

def frobValue (s : ℝ) (a : ℕ → ℝ) (t : ℝ) := t ^ s * regSeries a t
def frobSlope (s : ℝ) (a : ℕ → ℝ) (t : ℝ) :=
  t ^ (s - 1) * (s * regSeries a t + regMoment a t)

theorem frob_derivatives {s K t : ℝ} {a : ℕ → ℝ}
    (ha : ∀ n, |a n| * (3 / 4 : ℝ) ^ n ≤ K) (ht : 0 < t) (hr : t < 3 / 4) :
    HasDerivAt (frobValue s a) (frobSlope s a t) t ∧
    HasDerivAt (frobSlope s a) (t^(s-2) * (s*(s-1)*regSeries a t +
      ((2*s-1)*regMoment a t + compactMoment a 2 t))) t := by
  have hv : HasDerivAt (regSeries a) (regMoment a t / t) t := by
    have e := hasDerivAt_moment ha 0 ht hr
    unfold compactMoment at e
    simp only [pow_zero, one_mul, zero_add, pow_one] at e
    exact e
  have hw : HasDerivAt (regMoment a) (compactMoment a 2 t / t) t := by
    have e := hasDerivAt_moment ha 1 ht hr
    unfold compactMoment at e
    simp only [pow_one] at e
    exact e
  have pow (v : ℝ) := Real.hasDerivAt_rpow_const (p := v) (Or.inl ht.ne')
  constructor
  · apply ((pow s).mul hv).congr_deriv
    unfold frobSlope
    rw [Real.rpow_sub_one ht.ne']
    ring
  · apply ((pow (s-1)).mul ((hv.const_mul s).add hw)).congr_deriv
    simp only [Pi.add_apply]
    rw [show s-2 = s-1-1 by ring, Real.rpow_sub_one ht.ne' (s-1)]
    ring

end
end GororobaMath.Cataldo
