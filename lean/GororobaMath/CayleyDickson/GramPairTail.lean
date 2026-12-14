/- SPDX-License-Identifier: Apache-2.0 -/
module
public import GororobaMath.CayleyDickson.GramMeanWindow

/-! # Tail approximation from pairing growth

At order k = 8 T² the growth factor 2^k cancels the exponential
decay in the Taylor estimate. The integrated remainder still contains
a divisor 2k. This gives the required geometric rate in the scale index.
-/

@[expose] public section
open MeasureTheory Filter Topology Set GramLimit
namespace CayleyDickson.Tower.Projection.AllOrders

theorem pairing_ratio (k : ℕ) (hk : 8 ≤ k) (t : ℝ) (ht : 8 * t ^ 2 = k) :
    t^(2*k) * (2*4^k * (4^k + 2^k * (k.factorial : ℝ))) /
      (((2*k).factorial : ℝ) * (2*k)) ≤ 3 / k := by
  have ha : (4 : ℝ)^k ≤ 2 * k.factorial := by exact_mod_cast fourPow k hk
  have hb : (k.factorial : ℝ) * (k : ℝ)^k ≤ (2*k).factorial := by
    have h := Nat.factorial_mul_pow_sub_le_factorial (n := k) (m := 2*k) (by omega)
    rw [show 2*k-k = k by omega] at h
    exact_mod_cast h
  have he : 2^k * (4 : ℝ)^k * t^(2*k) = (k : ℝ)^k := by
    rw [pow_mul, ← mul_pow, ← mul_pow, show 2 * 4 * t^2 = k by linarith]
  have hp : (8 : ℝ) ≤ k := by exact_mod_cast hk
  have hx : (k.factorial : ℝ) ≤ 2^k * k.factorial :=
    le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  have ht0 : 0 ≤ t^(2*k) := by rw [pow_mul]; positivity
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ t^(2*k) * (2*4^k * (3*(2^k * k.factorial))) * k := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) ht0) (by positivity)
    _ = 3 * ((k.factorial : ℝ) * (2^k * 4^k * t^(2*k)) * (2*k)) := by ring
    _ ≤ _ := by rw [he]; gcongr

theorem pairing_error (n : ℕ) :
    Integrable (pairError (8*(8^n)^2) (8^n)) (limitingLaw : Measure ℝ) ∧
    |∫ x, pairError (8*(8^n)^2) (8^n) x ∂(limitingLaw : Measure ℝ)| ≤ (1/4 : ℝ)^n := by
  let k := 8 * (8^n)^2
  have hk : 8 ≤ k := (orderRate n).1
  have hm := (represents.moment k).trans_le (represents.growth k)
  have h := meanTaylorBound represents.support represents.finite _ k hk (8^n)
    (by positivity) hm
  refine ⟨h.1, h.2.trans ((pairing_ratio k hk _ (by unfold k; push_cast; rfl)).trans ?_)⟩
  unfold k
  push_cast
  rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have he : (4 : ℝ)^n ≤ (8^n)^2 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; gcongr; norm_num
  exact mul_le_mul (by norm_num) he (by positivity) (by norm_num)

theorem tail_of_window (w : Window (limitingLaw : Measure ℝ)) :
    let A := momentMass moments
    (∀ n, |(limitingLaw : Measure ℝ).real (Ioi 4) - A n| ≤ 50 * (1/4 : ℝ)^n) ∧
    Summable (fun n => |A (n+1) - A n|) ∧
    HasSum (fun n => A (n+1) - A n) ((limitingLaw : Measure ℝ).real (Ioi 4) - A 0) := by
  have h (n : ℕ) : partialMass (limitingLaw : Measure ℝ) n = momentMass moments n := by
    rw [← show (fun i : ℕ => ∫ x : ℝ, x^i ∂(limitingLaw : Measure ℝ)) = moments from
      funext represents.moment]
    exact readoutOfMoments represents.support represents.finite _ _ (by positivity)
  simpa only [h] using seriesOfError pairing_error kernelEstimate w

theorem tail_of_mean (h : MeanCompression) :
    (limitingLaw : Measure ℝ) {4} = 0 ∧
    ∀ n, |(limitingLaw : Measure ℝ).real (Ioi 4) - momentMass moments n| ≤
      50 * (1/4 : ℝ)^n :=
  ⟨(limiting_window h).noAtom, (tail_of_window (limiting_window h)).1⟩

theorem empirical_tail (h : MeanCompression) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (v : ∀ n : ℕ, Ω → Surface (Ambient n))
    (law : ∀ n, MeasurePreserving (v n) P (uniformSphere (Ambient n))) :
    ∀ᵐ x ∂P, Tendsto (fun n => (gramLaw (unitOperand n (v n x)) : Measure ℝ).real (Ioi 4))
      atTop (𝓝 ((limitingLaw : Measure ℝ).real (Ioi 4))) :=
  (empirical_limit v law).mono fun _ hw => (limiting_window h).strictTailLimit hw

end CayleyDickson.Tower.Projection.AllOrders
