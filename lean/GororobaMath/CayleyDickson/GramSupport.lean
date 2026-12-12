/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GramConcentration
public import GororobaMath.CayleyDickson.GramTail

/-!
# From trace moments to a uniform spectral tail

The input measures have unit mass in the intended application. The conclusion
also holds for finite measures satisfying the same hypotheses. The target moments
and squared error bounds are inputs, independent of a choice of coupling.
-/

@[expose] public section

namespace GramLimit

open MeasureTheory Filter Topology

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Raw moment of the random spectral measure at level n. -/
noncomputable def moment (μ : ℕ → Ω → Measure ℝ) (k n : ℕ) (x : Ω) : ℝ :=
  ∫ y : ℝ, y ^ k ∂μ n x

/-- In the Gram application, take a to be the mean moments. Only an upper
bound is needed at order eight. No limiting measure is assumed. -/
theorem almostSureTail (P : Measure Ω) (μ : ℕ → Ω → Measure ℝ)
    [∀ n x, IsFiniteMeasure (μ n x)] (a : ℕ → ℕ → ℝ) (C : ℕ → ℝ)
    (hi : ∀ n x k, k ≤ 8 → Integrable (fun y : ℝ => y ^ (k : ℕ)) (μ n x))
    (hs : ∀ k ≤ 8, ∀ n, Integrable (fun x => (moment μ k n x - a k n) ^ 2) P)
    (hv : ∀ k ≤ 8, ∀ n, (∫ x, (moment μ k n x - a k n) ^ 2 ∂P) ≤ C k * (1 / 2) ^ n)
    (h0 : Tendsto (a 0) atTop (𝓝 (1)))
    (h1 : Tendsto (a 1) atTop (𝓝 (1)))
    (h2 : Tendsto (a 2) atTop (𝓝 (2)))
    (h3 : Tendsto (a 3) atTop (𝓝 (5)))
    (h4 : Tendsto (a 4) atTop (𝓝 (2216 / 155)))
    (h5 : Tendsto (a 5) atTop (𝓝 (87970 / 1953)))
    (h6 : Tendsto (a 6) atTop (𝓝 (63332348 / 413385)))
    (h7 : Tendsto (a 7) atTop (𝓝 (5019681961 / 9035415)))
    (h8 : ∀ n, a 8 n ≤ 2027025) :
    ∀ᵐ x ∂P, ∀ᶠ n in atTop,
      1 / 10 ^ 154 ≤ (μ n x).real (Set.Ioi (43933 / 10000)) := by
  have hall : ∀ᵐ x ∂P, ∀ k : Fin 9,
      Tendsto (fun n => moment μ k n x - a k n) atTop (𝓝 0) := by
    apply ae_all_iff.mpr
    intro k
    exact concentrate P (moment μ k) (a k) (C k)
      (hs k (Nat.le_of_lt_succ k.isLt)) (hv k (Nat.le_of_lt_succ k.isLt))
  filter_upwards [hall] with x hx
  have conv (k : Fin 9) (v : ℝ) (h : Tendsto (a k) atTop (𝓝 v)) :
      Tendsto (fun n => moment μ k n x) atTop (𝓝 v) := by
    simpa only [sub_add_cancel, zero_add] using (hx k).add h
  have he : ∀ᶠ n in atTop, moment μ 8 n x ≤ 2027026 := by
    filter_upwards [(hx 8).eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with n hn
    change moment μ 8 n x - a 8 n < 1 at hn
    linarith only [hn, h8 n]
  exact eventual_tail (fun n => μ n x) (fun n => hi n x) he
    (conv 0 _ h0) (conv 1 _ h1) (conv 2 _ h2) (conv 3 _ h3)
    (conv 4 _ h4) (conv 5 _ h5) (conv 6 _ h6) (conv 7 _ h7)

end GramLimit
