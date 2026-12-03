/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib

/-!
# Cataldo's Casimir-like wormholes (arXiv:2611.20168v1)

Machine-checked algebraic and measure-theoretic proofs of the exact identities
in Mauricio Cataldo, *"Casimir-like wormholes"* (`arXiv:2611.20168v1`, 2026).

Scope: this module certifies exact identities and a coordinate-volume integral
for Cataldo's specified static metric; it does not supply a physical matter
source, a microscopic field realization, or a dynamical stability proof.

Key theorems:

* `Relativity.CataldoWormhole.traversable_w3_trace_pos`: the regular `ω = 3`
  exterior has a strictly positive stress-energy trace
  `κ T(r) = 4 r₀^2 / (r^3 (3 r + r₀)) > 0` at every finite exterior radius
  `r ≥ r₀ > 0` (`p_t(r₀) / ρ(r₀) = -5 / 2`). Any source that is exactly
  traceless throughout the exterior cannot be the sole source of this model,
  leaving the physical-source question open.
* `Relativity.CataldoWormhole.flareOut_iff`: for `ω ≠ 0`, the throat flare-out
  condition `b'(r₀) = -1 / ω < 1` holds if and only if `0 < ω ∨ ω < -1`,
  excluding quintessence, dark energy, and `ω = -1` (Table 1, eq. 48).
* `Relativity.CataldoWormhole.radialPressure_independent_of_omega`: combining
  `p_r = ω ρ` with the horizon-absence condition `A = -r₀^2 / ω` cancels `ω`
  identically (eq. 45).
* `Relativity.CataldoWormhole.nearOrigin_pt_over_rho_at_three`: on the general
  singular branch, the near-origin ratio `(ω^2 - 4 ω - 1) / 4` equals `-1` at
  `ω = 3` (eq. 26).
* `Relativity.CataldoWormhole.einstein_tt_w3`, `einstein_rr_w3`,
  `einstein_thth_w3`, and `bianchi_w3`: for `ω = 3`, `r₀ > 0`, and `r > 0`,
  Cataldo's shape function `b(r) = 2 r₀ / 3 + r₀^2 / (3 r)` and redshift
  derivatives `φ'(r) = r₀ / (r (3 r + r₀))`,
  `φ''(r) = -r₀ (6 r + r₀) / (r^2 (3 r + r₀)^2)` satisfy the three Einstein
  field equations (eqs. 7-9) and the Bianchi hydrostatic equation (eq. 10)
  identically.
* `Relativity.CataldoWormhole.coordNullEnergyIntegral_two_sides_w3`: integrating
  `ρ + p_r` with the coordinate volume measure `4 π r^2 dr` over both exterior
  ends `(r₀, ∞)` of the `ω = 3` solution equals `-(4 / 3) * (c^4 / G) * r₀`
  (Cataldo eqs. 42-43, 65-70). This is strictly the coordinate-volume
  null-energy integral, not proper-volume exotic mass.
-/

@[expose] public section

namespace Relativity.CataldoWormhole

open MeasureTheory Filter

/-- Shape function of Cataldo's traversable `ω = 3` wormhole (eq. 62). -/
noncomputable def shapeW3 (r0 r : ℝ) : ℝ :=
  (2 * r0) / 3 + r0 ^ 2 / (3 * r)

/-- First radial derivative of `shapeW3` (eq. 46 at `ω = 3`). -/
noncomputable def shapeDerivW3 (r0 r : ℝ) : ℝ :=
  -(r0 ^ 2) / (3 * r ^ 2)

/-- First radial derivative of the `ω = 3` redshift function `φ(r) = ln(3 r / (3 r + r₀))`. -/
noncomputable def phiDerivW3 (r0 r : ℝ) : ℝ :=
  r0 / (r * (3 * r + r0))

/-- Second radial derivative of the `ω = 3` redshift function. -/
noncomputable def phiDeriv2W3 (r0 r : ℝ) : ℝ :=
  -(r0 * (6 * r + r0)) / (r ^ 2 * (3 * r + r0) ^ 2)

/-- Scaled energy density `κ ρ(r)` for the traversable `ω = 3` wormhole (eq. 59). -/
noncomputable def kappaRhoW3 (r0 r : ℝ) : ℝ :=
  -(r0 ^ 2) / (3 * r ^ 4)

/-- Scaled radial pressure `κ p_r(r)` for the traversable `ω = 3` wormhole (eq. 60). -/
noncomputable def kappaPrW3 (r0 r : ℝ) : ℝ :=
  -(r0 ^ 2) / r ^ 4

/-- Scaled transverse pressure `κ p_t(r)` for the traversable `ω = 3` wormhole (eq. 61). -/
noncomputable def kappaPtW3 (r0 r : ℝ) : ℝ :=
  r0 ^ 2 * (9 * r + r0) / (3 * r ^ 4 * (3 * r + r0))

/-- Throat condition `b(r₀) = r₀` for `shapeW3`. -/
theorem shapeW3_throat {r0 : ℝ} (hr0 : r0 ≠ 0) : shapeW3 r0 r0 = r0 := by
  unfold shapeW3
  field_simp
  ring

/-- Flare-out sign classification (Cataldo Table 1, eq. 48): for `ω ≠ 0`,
`b'(r₀) = -1 / ω < 1` holds iff `0 < ω ∨ ω < -1`. -/
theorem flareOut_iff {ω : ℝ} (hω : ω ≠ 0) : -(1 : ℝ) / ω < 1 ↔ 0 < ω ∨ ω < -1 := by
  constructor
  · intro h
    rcases lt_or_gt_of_ne hω with hneg | hpos
    · right
      have h1 : -(1 : ℝ) > ω := by
        have := (div_lt_iff_of_neg hneg).mp h
        linarith
      linarith
    · left
      exact hpos
  · intro h
    rcases h with hpos | hlt
    · have : -(1 : ℝ) / ω < 0 := div_neg_of_neg_of_pos (by norm_num) hpos
      linarith
    · have hneg : ω < 0 := by linarith
      rw [div_lt_iff_of_neg hneg]
      linarith

/-- Radial NEC violation equivalence at the throat (Cataldo eq. 50): for `ω ≠ 0`,
`-(1 + ω) / ω < 0` holds iff `0 < ω ∨ ω < -1`. -/
theorem radialNecViolated_iff {ω : ℝ} (hω : ω ≠ 0) :
    -(1 + ω) / ω < 0 ↔ 0 < ω ∨ ω < -1 := by
  have hrew : -(1 + ω) / ω = -(1 : ℝ) / ω - 1 := by
    field_simp
    ring
  rw [hrew, sub_lt_zero]
  exact flareOut_iff hω

/-- Radial pressure independence of `ω` (Cataldo eq. 45). -/
theorem radialPressure_independent_of_omega {ω r0 κ r : ℝ} (hω : ω ≠ 0) :
    ω * (-(r0 ^ 2) / (κ * ω * r ^ 4)) = -(r0 ^ 2) / (κ * r ^ 4) := by
  by_cases hκ : κ = 0
  · simp [hκ]
  · by_cases hr : r = 0
    · simp [hr]
    · field_simp

/-- Near-origin transverse pressure ratio on the singular branch at `ω = 3` (eq. 26). -/
theorem nearOrigin_pt_over_rho_at_three :
    ((3 : ℝ) ^ 2 - 4 * 3 - 1) / 4 = -1 := by
  norm_num

/-- At the traversable `ω = 3` throat `r = r₀ > 0`, `p_t(r₀) / ρ(r₀) = -5 / 2` (not `-1`). -/
theorem throat_pt_over_rho_w3 {r0 : ℝ} (hr0 : 0 < r0) :
    kappaPtW3 r0 r0 / kappaRhoW3 r0 r0 = -(5 : ℝ) / 2 := by
  unfold kappaPtW3 kappaRhoW3
  have hr0_ne : r0 ≠ 0 := ne_of_gt hr0
  have h4 : 3 * r0 + r0 ≠ 0 := by linarith
  field_simp
  ring

/-- Stress-energy trace identity for the traversable `ω = 3` wormhole:
`κ (-ρ + p_r + 2 p_t) = 4 r₀^2 / (r^3 (3 r + r₀)) > 0` for all `r > 0, r₀ > 0`. -/
theorem traversable_w3_trace {r0 r : ℝ} (hr0 : 0 < r0) (hr : 0 < r) :
    -kappaRhoW3 r0 r + kappaPrW3 r0 r + 2 * kappaPtW3 r0 r =
      4 * r0 ^ 2 / (r ^ 3 * (3 * r + r0)) := by
  unfold kappaRhoW3 kappaPrW3 kappaPtW3
  have hr_ne : r ≠ 0 := ne_of_gt hr
  have h3 : 3 * r + r0 ≠ 0 := by linarith
  field_simp
  ring

/-- Strict positivity of the `ω = 3` stress-energy trace on the entire wormhole exterior `r > 0`. -/
theorem traversable_w3_trace_pos {r0 r : ℝ} (hr0 : 0 < r0) (hr : 0 < r) :
    0 < -kappaRhoW3 r0 r + kappaPrW3 r0 r + 2 * kappaPtW3 r0 r := by
  rw [traversable_w3_trace hr0 hr]
  positivity

/-- Exact Einstein `(t, t)` equation (eq. 7) for the traversable `ω = 3` wormhole. -/
theorem einstein_tt_w3 {r0 r : ℝ} (hr : r ≠ 0) :
    shapeDerivW3 r0 r / r ^ 2 = kappaRhoW3 r0 r := by
  unfold shapeDerivW3 kappaRhoW3
  field_simp

/-- Exact Einstein `(r, r)` equation (eq. 8) for the traversable `ω = 3` wormhole. -/
theorem einstein_rr_w3 {r0 r : ℝ} (hr0 : 0 < r0) (hr : 0 < r) :
    (2 * r * (r - shapeW3 r0 r) * phiDerivW3 r0 r - shapeW3 r0 r) / r ^ 3 = kappaPrW3 r0 r := by
  unfold shapeW3 phiDerivW3 kappaPrW3
  have hr_ne : r ≠ 0 := ne_of_gt hr
  have h3 : 3 * r + r0 ≠ 0 := by linarith
  field_simp
  ring

/-- Exact Einstein `(θ, θ)` equation (eq. 9) for the traversable `ω = 3` wormhole. -/
theorem einstein_thth_w3 {r0 r : ℝ} (hr0 : 0 < r0) (hr : 0 < r) :
    (r ^ 2 * (r - shapeW3 r0 r) * phiDeriv2W3 r0 r +
      (r * (r - shapeW3 r0 r) * phiDerivW3 r0 r - (shapeDerivW3 r0 r * r - shapeW3 r0 r) / 2) *
        (phiDerivW3 r0 r * r + 1)) / r ^ 3 = kappaPtW3 r0 r := by
  unfold shapeW3 shapeDerivW3 phiDerivW3 phiDeriv2W3 kappaPtW3
  have hr_ne : r ≠ 0 := ne_of_gt hr
  have h3 : 3 * r + r0 ≠ 0 := by linarith
  field_simp
  ring

/-- Exact Bianchi / hydrostatic equilibrium identity (eq. 10) for the traversable `ω = 3` wormhole:
`κ p_r'(r) = (2 / r)(κ p_t - κ p_r) - (κ ρ + κ p_r) φ'(r)`. -/
theorem bianchi_w3 {r0 r : ℝ} (hr0 : 0 < r0) (hr : 0 < r) :
    4 * r0 ^ 2 / r ^ 5 =
      (2 / r) * (kappaPtW3 r0 r - kappaPrW3 r0 r) -
        (kappaRhoW3 r0 r + kappaPrW3 r0 r) * phiDerivW3 r0 r := by
  unfold kappaRhoW3 kappaPrW3 kappaPtW3 phiDerivW3
  have hr_ne : r ≠ 0 := ne_of_gt hr
  have h3 : 3 * r + r0 ≠ 0 := by linarith
  field_simp
  ring

/-- Free-fall throat kinematics at `ω = 3` (Cataldo eq. 76 and Ford-Roman eq. 53):
`γ = 4 / 3` gives `β^2 = 7 / 16` and boosted energy-density ratio `ρ' / ρ = 37 / 9`. -/
theorem freeFall_kinematics_w3 :
    (1 : ℝ) - 1 / ((4 : ℝ) / 3) ^ 2 = 7 / 16 ∧
      ((4 : ℝ) / 3) ^ 2 * (1 + 3 * (7 / 16)) = 37 / 9 := by
  constructor <;> norm_num

/-- Exact one-sided coordinate-volume null-energy integral for `ω = 3` (Cataldo eqs. 42-43, 65-70):
integrating `4 π r^2 (ρ + p_r)` over `(r₀, ∞)` equals `-(2 / 3) * (c^4 / G) * r₀`. -/
theorem coordNullEnergyIntegral_one_side_w3 {r0 c G : ℝ} (hr0 : 0 < r0) (hc : c ≠ 0) (hG : G ≠ 0) :
    ∫ r in Set.Ioi r0,
        4 * Real.pi * r ^ 2 *
          ((-(r0 ^ 2) / ((8 * Real.pi * G / c ^ 4) * 3 * r ^ 4)) +
            (-(r0 ^ 2) / ((8 * Real.pi * G / c ^ 4) * r ^ 4))) =
      -(2 / 3 : ℝ) * (c ^ 4 / G) * r0 := by
  have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  set C0 : ℝ := (2 / 3 : ℝ) * (c ^ 4 / G) * r0 ^ 2
  have hint_eq :
      Set.EqOn
        (fun r : ℝ =>
          4 * Real.pi * r ^ 2 *
            ((-(r0 ^ 2) / ((8 * Real.pi * G / c ^ 4) * 3 * r ^ 4)) +
              (-(r0 ^ 2) / ((8 * Real.pi * G / c ^ 4) * r ^ 4))))
        (fun r : ℝ => -(C0) * r ^ (-2 : ℤ))
        (Set.Ioi r0) := by
    intro r hr
    have hr_pos : 0 < r := lt_trans hr0 hr
    have hr_ne : r ≠ 0 := ne_of_gt hr_pos
    simp only [C0, zpow_neg, zpow_two]
    field_simp
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hint_eq]
  have hderiv :
      ∀ r ∈ Set.Ici r0, HasDerivAt (fun x : ℝ => C0 / x) (-(C0) * r ^ (-2 : ℤ)) r := by
    intro r hr
    have hr_pos : 0 < r := lt_of_lt_of_le hr0 hr
    have hr_ne : r ≠ 0 := ne_of_gt hr_pos
    have h1 : HasDerivAt (fun x : ℝ => C0 * x⁻¹) (C0 * (-(r ^ 2)⁻¹)) r :=
      (hasDerivAt_inv hr_ne).const_mul C0
    convert h1 using 1
    · ext x
      simp [div_eq_mul_inv]
    · simp only [zpow_neg, zpow_two]
      ring
  have htend : Tendsto (fun x : ℝ => C0 / x) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hbound : IntegrableOn (fun r : ℝ => -(C0) * r ^ (-2 : ℤ)) (Set.Ioi r0) := by
    have hpow : IntegrableOn (fun r : ℝ => r ^ (-2 : ℝ)) (Set.Ioi r0) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) hr0
    have hmul : IntegrableOn (fun r : ℝ => -(C0) * r ^ (-2 : ℝ)) (Set.Ioi r0) :=
      hpow.const_mul (-(C0))
    refine hmul.congr_fun (fun r hr => ?_) measurableSet_Ioi
    have hr_pos : 0 < r := lt_trans hr0 hr
    have hrz : r ^ (-2 : ℝ) = r ^ (-2 : ℤ) := by
      have : (-2 : ℝ) = ((-2 : ℤ) : ℝ) := by norm_num
      rw [this, Real.rpow_intCast]
    dsimp only
    rw [hrz]
  have hint :=
    integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hbound htend
  rw [hint]
  have hr0_ne : r0 ≠ 0 := ne_of_gt hr0
  simp only [C0]
  field_simp
  ring

/-- Exact two-sided coordinate-volume null-energy integral for `ω = 3` (Cataldo eqs. 42-43, 65-70):
integrating `ρ + p_r` with coordinate measure `4 π r^2 dr` over both exterior ends yields
`-(4 / 3) * (c^4 / G) * r₀`. Labeled strictly as the coordinate-volume null-energy integral,
not proper-volume exotic mass. -/
theorem coordNullEnergyIntegral_two_sides_w3 {r0 c G : ℝ} (hr0 : 0 < r0) (hc : c ≠ 0) (hG : G ≠ 0) :
    2 * (∫ r in Set.Ioi r0,
        4 * Real.pi * r ^ 2 *
          ((-(r0 ^ 2) / ((8 * Real.pi * G / c ^ 4) * 3 * r ^ 4)) +
            (-(r0 ^ 2) / ((8 * Real.pi * G / c ^ 4) * r ^ 4)))) =
      -(4 / 3 : ℝ) * (c ^ 4 / G) * r0 := by
  rw [coordNullEnergyIntegral_one_side_w3 hr0 hc hG]
  ring

end Relativity.CataldoWormhole
