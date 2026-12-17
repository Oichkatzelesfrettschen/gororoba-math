/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.Analysis.CataldoSecant

@[expose] public section
open Filter Topology Complex Set
namespace GororobaMath.Cataldo
open Physical
noncomputable section

private lemma analyticAt_quadratic_remainder {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) :
    ∃ M : ℝ, ∀ᶠ k : ℂ in 𝓝 0, ‖g k - g 0 - k * deriv g 0‖ ≤ M * ‖k‖ ^ 2 := by
  obtain ⟨C, hC⟩ := hg.deriv.differentiableAt.isBigO_sub.bound
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (hg.eventually_analyticAt.and hC)
  refine ⟨max C 0, Metric.eventually_nhds_iff.mpr ⟨r, hr, fun k hk => ?_⟩⟩
  let h : ℂ → ℂ := fun z => g z - g 0 - z * deriv g 0
  have hd : ∀ z ∈ Metric.closedBall (0 : ℂ) ‖k‖,
      HasDerivAt h (deriv g z - deriv g 0) z := by
    intro z hz
    have hz' : dist z 0 < r := by
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      rw [dist_zero_right]
      exact lt_of_le_of_lt hz (by simpa [dist_zero_right] using hk)
    simpa [h, one_mul] using!
      ((hball hz').1.differentiableAt.hasDerivAt.sub_const (g 0)).sub
        ((hasDerivAt_id z).mul_const (deriv g 0))
  have hle := (convex_closedBall (0 : ℂ) ‖k‖).norm_image_sub_le_of_norm_deriv_le
    (x := k) (y := 0) (C := max C 0 * ‖k‖)
    (fun z hz => (hd z hz).differentiableAt)
    (fun z hz => by
      rw [(hd z hz).deriv]
      have hz' : dist z 0 < r := by
        rw [Metric.mem_closedBall, dist_zero_right] at hz
        rw [dist_zero_right]
        exact lt_of_le_of_lt hz (by simpa [dist_zero_right] using hk)
      have h1 : ‖deriv g z - deriv g 0‖ ≤ C * ‖z‖ := by
        simpa [sub_zero] using (hball hz').2
      have h2 : C * ‖z‖ ≤ max C 0 * ‖z‖ :=
        mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg z)
      have h3 : max C 0 * ‖z‖ ≤ max C 0 * ‖k‖ := by
        rw [Metric.mem_closedBall, dist_zero_right] at hz
        exact mul_le_mul_of_nonneg_left hz (le_max_right C 0)
      exact h1.trans (h2.trans h3))
    (by simp [Metric.mem_closedBall, dist_zero_right])
    (Metric.mem_closedBall_self (norm_nonneg k))
  rw [norm_sub_rev]
  simpa [h, pow_two, mul_assoc] using hle

theorem moving_window_jet {C μ : ℝ} (lo : 327 / 100 ≤ C) (hi : C ≤ 105 / 32)
    (hm : 2 < μ) (eq : μ ^ 2 = 6 + (C - 4) ^ 2 / 64) :
    let b := -121 / 9 + 2 * C / 9 - C ^ 2 / 32
    let c := 2014 / 81 - 43 * C / 216 + 3 * C ^ 2 / 64
    let γ : ℝ := -c / (2 * μ * (μ ^ 2 - 1)) - 2 * (4 / 3) * b / (μ * (4 * μ ^ 2 - 1)) +
      3 * b ^ 2 / (2 * μ * (μ ^ 2 - 1) * (4 * μ ^ 2 - 1))
    ∀ᶠ ρ : ℂ in 𝓝[≠] 0, ∃ H D G E : Bidisk, ∃ R : ℂ → ℂ,
      ContinuousAt R 0 ∧ R 0 = D (2, 2) / ρ^4 ∧ 2 * R 0 = (γ : ℂ) ∧
      (∀ u : ℝ → ℂ, Tendsto u (𝓝[>] 0) (𝓝 (rotated 1)) →
        Tendsto (fun k : ℝ => 2 * ((k : ℂ) * u k) ^ 2 * R ((k : ℂ) * u k) *
          log ((k : ℂ) * u k) / ((logScale k : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 (-(γ : ℂ) / 3))) ∧
      SelectedColumn (2 * μ) C ρ H D ∧
      SelectedColumn (-(2 * μ)) C ρ G E ∧
      ∀ᶠ a : ℝ in 𝓝[>] 0, ∃ S : ℂ → RayOp,
        AnalyticAt ℂ (connectionRatio μ ρ H D G E a S) 0 ∧
        connectionRatio μ ρ H D G E a S 0 =
          2 ^ (-2 * (μ : ℂ)) * Gamma (-↑μ) / Gamma μ ∧
        HasDerivAt (connectionRatio μ ρ H D G E a S)
          (whittakerRatio μ 0 * (2 / 3 * Real.pi * tan (Real.pi * (μ : ℂ)))) 0 ∧
        (∀ᶠ r : ℝ in atTop, ∀ᶠ k : ℂ in 𝓝 0,
          normalization μ ρ H D G E a S k ≠ 0 ∧
          readSeries (point ρ k r) D = k^2 * R k ∧
          readSeries (point ρ k r) D = -readSeries (point ρ k r) E) ∧
        ∃ M : ℝ, ∀ᶠ k : ℂ in 𝓝 0,
          ‖connectionRatio μ ρ H D G E a S k -
            connectionRatio μ ρ H D G E a S 0 -
            k * deriv (connectionRatio μ ρ H D G E a S) 0‖ ≤ M * ‖k‖ ^ 2 := by
  intro b c γ
  filter_upwards [moving_window lo hi hm eq] with ρ hρ
  rcases hρ with ⟨_, H, D, G, E, R, hRc, hD, hR0, _, _, _, hSelH, hSelG, ha⟩
  refine ⟨H, D, G, E, R, hRc, hD, hR0, fun u hu => ?_, hSelH, hSelG, ?_⟩
  · have hk0 : Tendsto (fun k : ℝ => (k : ℂ)) (𝓝[>] 0) (𝓝 0) := by
      simpa using! (continuous_ofReal.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    have hku0 : Tendsto (fun k : ℝ => (k : ℂ) * u k) (𝓝[>] 0) (𝓝 0) := by
      simpa using hk0.mul hu
    have hr : Tendsto (fun k : ℝ => 2 * R ((k : ℂ) * u k)) (𝓝[>] 0) (𝓝 (γ : ℂ)) :=
      hR0 ▸ (hRc.tendsto.comp hku0).const_mul 2
    exact path_phase (R := fun k => R ((k : ℂ) * u k)) hu hr
  · filter_upwards [ha] with a ⟨S, _, hAn, hVal, hDeriv, data⟩
    refine ⟨S, hAn, hVal, hDeriv, ?_, analyticAt_quadratic_remainder hAn⟩
    filter_upwards [data] with r ⟨_, _, small, _⟩
    filter_upwards [small] with k hk
    exact ⟨hk.1, hk.2.1, hk.2.2.1⟩

end
end GororobaMath.Cataldo
