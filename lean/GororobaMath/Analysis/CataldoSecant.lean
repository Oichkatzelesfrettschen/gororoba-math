/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.Analysis.CataldoContact
public import GororobaMath.Analysis.CataldoTransfer

/-!
# Vertical imaginary secant estimate for analytic projection coefficients

For `A : ℂ × ℂ → ℂ × ℂ` analytic at `(C, 0)`, `Q p := (A p).2`, and
`q := (fderiv ℂ Q (C, 0) (0, 1)).re`, the constant `q` equals the real part of the
energy derivative `deriv (fun w => Q (C, w)) 0`, and the vertical imaginary secant
`((Q (c, z + Y * I)).im - (Q (c, z)).im) / Y` differs from `q` by `O(k ^ 2)` on
any `B * k ^ 2`-scaled neighborhood of `(C, 0)`.
-/

@[expose] public section
open Filter Topology Complex Set
namespace GororobaMath.Cataldo
noncomputable section

/-- The real part of the energy derivative of `(A (C, ·)).2` at `0` equals
`(fderiv ℂ (fun p => (A p).2) (C, 0) (0, 1)).re`. -/
theorem energy_deriv_re {C : ℂ} {A : ℂ × ℂ → ℂ × ℂ} (hA : AnalyticAt ℂ A (C, 0)) :
    (deriv (fun w : ℂ => (A (C, w)).2) 0).re =
      (fderiv ℂ (fun p => (A p).2) (C, 0) (0, 1)).re := by
  have hQ : DifferentiableAt ℂ (fun p : ℂ × ℂ => (A p).2) (C, 0) :=
    (((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt (A (C, 0))).comp hA).differentiableAt
  have hL : HasDerivAt (fun w : ℂ => (C, w)) (0, 1) 0 :=
    (hasDerivAt_const (0 : ℂ) C).prodMk (hasDerivAt_id (0 : ℂ))
  exact congrArg Complex.re (hQ.hasFDerivAt.comp_hasDerivAt 0 hL).deriv

/-- Uniform `O(k ^ 2)` error bound for the vertical imaginary secant of `Q p := (A p).2`
near `(C, 0)` with scale factor `B`. -/
theorem imaginary_secant_bound {C : ℂ} {A : ℂ × ℂ → ℂ × ℂ}
    (hA : AnalyticAt ℂ A (C, 0)) (B : ℝ) :
    let Q : ℂ × ℂ → ℂ := fun p => (A p).2
    let q : ℝ := (fderiv ℂ Q (C, 0) (0, 1)).re
    ∃ M r : ℝ, 0 < r ∧
      ∀ {c z : ℂ} {k Y : ℝ}, 0 < k → 0 < Y → k ^ 2 < r →
        ‖c - C‖ ≤ B * k ^ 2 → ‖z‖ ≤ B * k ^ 2 → Y ≤ B * k ^ 2 →
        |((Q (c, z + Y * I)).im - (Q (c, z)).im) / Y - q| ≤ k ^ 2 * M := by
  intro Q q
  have hQ : AnalyticAt ℂ Q (C, 0) :=
    ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt (A (C, 0))).comp hA
  obtain ⟨L, hL⟩ := hQ.fderiv.differentiableAt.isBigO_sub.bound
  have hev : ∀ᶠ p in 𝓝 (C, (0 : ℂ)),
      DifferentiableAt ℂ Q p ∧ ‖fderiv ℂ Q p - fderiv ℂ Q (C, 0)‖ ≤ L * ‖p - (C, 0)‖ :=
    (hQ.eventually_analyticAt.mono fun _ hp => hp.differentiableAt).and hL
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  let b : ℝ := max B 0
  let r : ℝ := δ / (2 * b + 1)
  let M : ℝ := max L 0 * (2 * b)
  have hb0 : 0 ≤ b := le_max_right B 0
  have hden : 0 < 2 * b + 1 := by linarith
  refine ⟨M, r, div_pos hδ hden, ?_⟩
  intro c z k Y hk hY hkr hcB hzB hYB
  let F : ℝ → ℝ := fun y => (Q (c, z + (y : ℂ) * I)).im - (Q (c, z)).im
  let D : ℝ → ℝ := fun y => (fderiv ℂ Q (c, z + (y : ℂ) * I) (0, 1)).re
  have hseg : ∀ y ∈ Icc 0 Y,
      ‖(c, z + (y : ℂ) * I) - (C, 0)‖ ≤ 2 * b * k ^ 2 ∧
      dist (c, z + (y : ℂ) * I) (C, 0) < δ := by
    intro y hy
    have hnorm : ‖(c, z + (y : ℂ) * I) - (C, 0)‖ ≤ 2 * b * k ^ 2 := by
      simp only [Prod.mk_sub_mk, sub_zero]
      rw [Prod.norm_def]
      refine max_le ?_ ?_
      · exact hcB.trans (by nlinarith [le_max_left B 0, sq_nonneg k])
      · have h1 : ‖z + (y : ℂ) * I‖ ≤ ‖z‖ + y := by
          calc ‖z + (y : ℂ) * I‖ ≤ ‖z‖ + ‖(y : ℂ) * I‖ := norm_add_le _ _
            _ = ‖z‖ + y := by simp [abs_of_nonneg hy.1]
        nlinarith [le_max_left B 0, sq_nonneg k, hy.2]
    have hdist : dist (c, z + (y : ℂ) * I) (C, 0) < δ := by
      rw [dist_eq_norm]
      have hkr' : (2 * b + 1) * k ^ 2 < δ := (lt_div_iff₀' hden).mp hkr
      nlinarith [sq_nonneg k]
    exact ⟨hnorm, hdist⟩
  have hderiv : ∀ y ∈ Icc 0 Y, HasDerivAt F (D y) y := by
    intro y hy
    have hp := hball (hseg y hy).2
    have hγ : HasDerivAt (fun t : ℝ => (c, z + (t : ℂ) * I)) (0, I) y := by
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 y := by
        simpa using! Complex.ofRealCLM.hasDerivAt (x := y)
      have h2 : HasDerivAt (fun t : ℝ => z + (t : ℂ) * I) I y := by
        simpa using (h1.mul_const I).const_add z
      exact (hasDerivAt_const y c).prodMk h2
    have hQγ := (hp.1.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt y hγ
    have hIm := Complex.imCLM.hasFDerivAt.comp_hasDerivAt y hQγ
    have him : Complex.imCLM (fderiv ℂ Q (c, z + (y : ℂ) * I) (0, I)) = D y := by
      have hsmul : ((0 : ℂ), I) = I • ((0 : ℂ), (1 : ℂ)) := by simp
      change (fderiv ℂ Q (c, z + (y : ℂ) * I) (0, I)).im = D y
      rw [hsmul, map_smul, smul_eq_mul]
      simp [D]
    change HasDerivAt (fun t : ℝ => (Q (c, z + (t : ℂ) * I)).im)
      (Complex.imCLM (fderiv ℂ Q (c, z + (y : ℂ) * I) (0, I))) y at hIm
    rw [him] at hIm
    exact hIm.sub_const (Q (c, z)).im
  have hc : ContinuousOn F (Icc 0 Y) := fun y hy => (hderiv y hy).continuousAt.continuousWithinAt
  have hd : ∀ y ∈ Ioo 0 Y, HasDerivAt F (D y) y := fun y hy => hderiv y (Ioo_subset_Icc_self hy)
  have hb : ∀ y ∈ Ioo 0 Y, |D y - q| ≤ k ^ 2 * M := by
    intro y hy
    have hsy := hseg y (Ioo_subset_Icc_self hy)
    have hp := hball hsy.2
    have hsub : D y - q =
        ((fderiv ℂ Q (c, z + (y : ℂ) * I) - fderiv ℂ Q (C, 0)) (0, 1)).re := by
      simp [D, q]
    rw [hsub]
    calc |((fderiv ℂ Q (c, z + (y : ℂ) * I) - fderiv ℂ Q (C, 0)) (0, 1)).re|
        ≤ ‖(fderiv ℂ Q (c, z + (y : ℂ) * I) - fderiv ℂ Q (C, 0)) (0, 1)‖ :=
          Complex.abs_re_le_norm _
      _ ≤ ‖fderiv ℂ Q (c, z + (y : ℂ) * I) - fderiv ℂ Q (C, 0)‖ * ‖((0 : ℂ), (1 : ℂ))‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℂ Q (c, z + (y : ℂ) * I) - fderiv ℂ Q (C, 0)‖ := by simp [Prod.norm_def]
      _ ≤ L * ‖(c, z + (y : ℂ) * I) - (C, 0)‖ := hp.2
      _ ≤ max L 0 * (2 * b * k ^ 2) :=
          mul_le_mul (le_max_left L 0) hsy.1 (norm_nonneg _) (le_max_right L 0)
      _ = k ^ 2 * M := by ring
  obtain ⟨d, hFY, hdM⟩ := slope_error hY hk (by simp [F]) hc hd hb
  have hquot : ((Q (c, z + Y * I)).im - (Q (c, z)).im) / Y - q = k ^ 2 * d := by
    change F Y / Y - q = k ^ 2 * d
    rw [hFY, mul_div_cancel_left₀ _ hY.ne', add_sub_cancel_left]
  rw [hquot, abs_mul, abs_of_pos (pow_pos hk 2)]
  exact mul_le_mul_of_nonneg_left hdM (sq_nonneg k)

/-- Real base data remove the constant term from the imaginary secant. -/
theorem projected_secant {C ε : ℂ} {H G : ℂ × ℂ → Bidisk} {a b : ℝ}
    {y v u w : ℂ × ℂ → ℂ} {A B : ℂ × ℂ → ℂ × ℂ}
    (coeff : ProjectedCoefficients C ε H G a b y v u w A B) (L : ℝ) :
    let Q := fun p => (A p).2
    let q := (deriv (fun z : ℂ => Q (C, z)) 0).re
    ∃ M r : ℝ, 0 < r ∧
      ∀ {c z : ℂ} {k Y : ℝ}, 0 < k → 0 < Y → k ^ 2 < r →
        ‖c - C‖ ≤ L * k ^ 2 → ‖z‖ ≤ L * k ^ 2 → Y ≤ L * k ^ 2 →
        (Q (c, z)).im = 0 → |(Q (c, z + Y * I)).im / Y - q| ≤ k ^ 2 * M := by
  intro Q q
  obtain ⟨M, r, hr, bound⟩ := imaginary_secant_bound coeff.1 L
  refine ⟨M, r, hr, ?_⟩
  intro c z k Y hk hy hkr hc hz hY hreal
  have h := bound hk hy hkr hc hz hY
  rw [hreal, sub_zero] at h
  unfold q Q
  rw [energy_deriv_re coeff.1]
  exact h

end
end GororobaMath.Cataldo
