/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib

/-!
# Cataldo's Casimir-like wormholes (arXiv:2611.20168v1)

Machine-checked algebraic, differential, and measure-theoretic proofs of the
exact identities in Mauricio Cataldo, *"Casimir-like wormholes"*
(`arXiv:2611.20168v1`, 2026).

Convention: static spherically symmetric Morris-Thorne line element in signature
`(-, +, +, +)`:
`ds^2 = -e^(2 φ(r)) c^2 dt^2 + dr^2 / (1 - b(r) / r) + r^2 (dθ^2 + sin^2 θ dφ_ang^2)`,
with orthonormal stress-energy tensor `T^μ_ν = diag(-ρ, p_r, p_t, p_t)` and
Einstein coupling `κ = 8 π G / c^4`. The physical wormhole exterior is
`r ≥ r₀ > 0`; algebraic identities that remain valid on `r > 0` state their
domain explicitly.

Scope: this module certifies exact identities, derivative relations, and
coordinate-volume and proper-volume integrals for Cataldo's specified static
metric; it supplies neither a physical matter source nor a microscopic field
realization nor a dynamical stability proof.

Key theorems:

* `Relativity.CataldoWormhole.shapeW3_hasDerivAt`, `phiW3_hasDerivAt`,
  `phiDerivW3_hasDerivAt`, and `kappaPrW3_hasDerivAt`: direct `HasDerivAt`
  proofs tying the explicit shape function `b(r) = 2 r₀ / 3 + r₀^2 / (3 r)`,
  redshift function `φ(r) = ln(3 r / (3 r + r₀))`, and radial pressure
  `κ p_r(r) = -r₀^2 / r^4` to their derivatives.
* `Relativity.CataldoWormhole.einstein_tt_w3`, `einstein_rr_w3`,
  `einstein_thth_w3`, and `bianchi_w3`: for `ω = 3`, `r₀ > 0`, and `r > 0`,
  `shapeW3` and `phiW3` satisfy the three orthonormal Morris-Thorne Einstein
  equations (eqs. 7-9) and the Bianchi radial conservation equation (eq. 10)
  expressed through Mathlib's `deriv`.
* `Relativity.CataldoWormhole.traversable_w3_trace_pos` and
  `traversable_omega_trace_not_everywhere_zero`: the regular `ω = 3` exterior
  has strictly positive trace `κ T(r) = 4 r₀^2 / (r^3 (3 r + r₀)) > 0` at every
  finite exterior radius `r ≥ r₀ > 0` (`p_t(r₀) / ρ(r₀) = -5 / 2`), and across
  the entire traversable range `0 < ω ∨ ω < -1` no regular branch has an
  identically vanishing exterior trace. Any source that is exactly traceless
  throughout the exterior cannot be the sole source of this model.
* `Relativity.CataldoWormhole.flareOut_iff`: for `ω ≠ 0`, the throat flare-out
  condition `b'(r₀) = -1 / ω < 1` holds if and only if `0 < ω ∨ ω < -1`,
  excluding quintessence, dark energy, and `ω = -1` (Table 1, eq. 48).
* `Relativity.CataldoWormhole.coordNullEnergyIntegral_two_sides_w3` and
  `properNullEnergyIntegral_two_sides_w3`: integrating `ρ + p_r` over both
  exterior ends `(r₀, ∞)` of the `ω = 3` solution yields
  `-(4 / 3) * (c^4 / G) * r₀` under the coordinate-volume measure `4 π r^2 dr`
  (one-sided `-(2 / 3)` in Cataldo eqs. 42-43, 65-70; two-mouth factor of `2`
  following Visser, Kar, and Dadhich `arXiv:gr-qc/0301003`) and
  `-(4 * π / (3 * √3)) * (c^4 / G) * r₀` under the proper-volume measure
  `4 π r^2 dr / √(1 - b(r) / r)`, establishing the exact proper-to-coordinate
  ratio `π / √3`.
-/

@[expose] public section

namespace Relativity.CataldoWormhole

open MeasureTheory Filter

/-- Einstein gravitational coupling `κ = 8 π G / c^4`. -/
noncomputable def einsteinKappa (c G : ℝ) : ℝ :=
  8 * Real.pi * G / c ^ 4

/-- Shape function of Cataldo's traversable `ω = 3` wormhole (eq. 62). -/
noncomputable def shapeW3 (r0 r : ℝ) : ℝ :=
  (2 * r0) / 3 + r0 ^ 2 / (3 * r)

/-- First radial derivative of `shapeW3` (eq. 46 at `ω = 3`). -/
noncomputable def shapeDerivW3 (r0 r : ℝ) : ℝ :=
  -(r0 ^ 2) / (3 * r ^ 2)

/-- Redshift function of Cataldo's traversable `ω = 3` wormhole (eq. 63):
`φ(r) = ln(3 r / (3 r + r₀))`. -/
noncomputable def phiW3 (r0 r : ℝ) : ℝ :=
  Real.log (3 * r / (3 * r + r0))

/-- First radial derivative of `phiW3`. -/
noncomputable def phiDerivW3 (r0 r : ℝ) : ℝ :=
  r0 / (r * (3 * r + r0))

/-- Second radial derivative of `phiW3`. -/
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

/-- General regular-branch scaled energy density `κ ρ(ω, r)` (eqs. 44-45). -/
noncomputable def kappaRhoOmega (ω r0 r : ℝ) : ℝ :=
  -(r0 ^ 2) / (ω * r ^ 4)

/-- General regular-branch scaled radial pressure `κ p_r(r) = ω κ ρ(ω, r)` (eq. 45). -/
noncomputable def kappaPrOmega (r0 r : ℝ) : ℝ :=
  -(r0 ^ 2) / r ^ 4

/-- General regular-branch scaled transverse pressure `κ p_t(ω, r)` (eq. 47). -/
noncomputable def kappaPtOmega (ω r0 r : ℝ) : ℝ :=
  r0 ^ 2 * (4 * ω ^ 2 * r + (1 + 4 * ω - ω ^ 2) * r0) /
    (4 * ω * r ^ 4 * (ω * r + r0))

/-- Orthonormal Lorentz boost `β^2 = 1 - 1 / γ^2` for radial free-fall velocity. -/
noncomputable def lorentzBetaSq (γ : ℝ) : ℝ :=
  1 - 1 / γ ^ 2

/-- Boosted orthonormal energy-density ratio `ρ' / ρ = γ^2 (1 + ω β^2)` for
radial equation of state `p_r = ω ρ` (Ford and Roman, *Phys. Rev. D* 53, 5496,
1996, `arXiv:gr-qc/9510071v1`, eq. 53). -/
noncomputable def boostedDensityRatio (ω γ : ℝ) : ℝ :=
  γ ^ 2 * (1 + ω * lorentzBetaSq γ)

/-- Throat condition `b(r₀) = r₀` for `shapeW3` on the physical domain `r₀ > 0`. -/
theorem shapeW3_throat {r0 : ℝ} (hr0 : 0 < r0) : shapeW3 r0 r0 = r0 := by
  unfold shapeW3
  have hr0_ne : r0 ≠ 0 := ne_of_gt hr0
  field_simp
  ring

/-- Exterior regularity `b(r) < r` for `shapeW3` on `r > r₀ > 0`. -/
theorem shapeW3_lt_self {r0 r : ℝ} (hr0 : 0 < r0) (hr : r0 < r) : shapeW3 r0 r < r := by
  unfold shapeW3
  have hr_pos : 0 < r := lt_trans hr0 hr
  have hdiff : r - ((2 * r0) / 3 + r0 ^ 2 / (3 * r)) = (r - r0) * (3 * r + r0) / (3 * r) := by
    have hr_ne : r ≠ 0 := ne_of_gt hr_pos
    field_simp
    ring
  have hpos : 0 < (r - r0) * (3 * r + r0) / (3 * r) := by
    have h1 : 0 < r - r0 := sub_pos.mpr hr
    have h2 : 0 < 3 * r + r0 := by linarith
    positivity
  linarith

/-- Exact radial derivative of `shapeW3` for all `r ≠ 0`. -/
theorem shapeW3_hasDerivAt {r0 r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (shapeW3 r0) (shapeDerivW3 r0 r) r := by
  unfold shapeW3 shapeDerivW3
  have h1 : HasDerivAt (fun x : ℝ => (r0 ^ 2 / 3) * x⁻¹)
      ((r0 ^ 2 / 3) * (-(r ^ 2)⁻¹)) r :=
    (hasDerivAt_inv hr).const_mul (r0 ^ 2 / 3)
  have h2 := h1.const_add ((2 * r0) / 3)
  convert h2 using 1
  · ext x
    ring
  · field_simp

/-- Throat flare-out derivative `b'(r₀) = -1 / 3` for `shapeW3` at `r₀ > 0`. -/
theorem shapeDerivW3_throat {r0 : ℝ} (hr0 : 0 < r0) :
    deriv (shapeW3 r0) r0 = -(1 : ℝ) / 3 := by
  rw [(shapeW3_hasDerivAt (ne_of_gt hr0)).deriv]
  unfold shapeDerivW3
  have hr0_ne : r0 ≠ 0 := ne_of_gt hr0
  field_simp

/-- Exact first radial derivative of `phiW3` for `r₀ > 0` and `r > 0`. -/
theorem phiW3_hasDerivAt {r0 r : ℝ} (hr0 : 0 < r0) (hr : 0 < r) :
    HasDerivAt (phiW3 r0) (phiDerivW3 r0 r) r := by
  unfold phiW3 phiDerivW3
  have hr_ne : r ≠ 0 := ne_of_gt hr
  have h3_pos : 0 < 3 * r + r0 := by linarith
  have h3_ne : 3 * r + r0 ≠ 0 := ne_of_gt h3_pos
  have hnum : HasDerivAt (fun x : ℝ => 3 * x) 3 r := by
    simpa using (hasDerivAt_id r).const_mul (3 : ℝ)
  have hden : HasDerivAt (fun x : ℝ => 3 * x + r0) 3 r := by
    simpa using hnum.add_const r0
  have hquot : HasDerivAt (fun x : ℝ => 3 * x / (3 * x + r0))
      ((3 * (3 * r + r0) - 3 * r * 3) / (3 * r + r0) ^ 2) r :=
    hnum.div hden h3_ne
  have harg_ne : 3 * r / (3 * r + r0) ≠ 0 := by positivity
  have hlog := hquot.log harg_ne
  convert hlog using 1
  field_simp
  ring

/-- Exact second radial derivative of `phiW3` for `r₀ > 0` and `r > 0`. -/
theorem phiDerivW3_hasDerivAt {r0 r : ℝ} (hr0 : 0 < r0) (hr : 0 < r) :
    HasDerivAt (phiDerivW3 r0) (phiDeriv2W3 r0 r) r := by
  unfold phiDerivW3 phiDeriv2W3
  have hr_ne : r ≠ 0 := ne_of_gt hr
  have h3_ne : 3 * r + r0 ≠ 0 := by linarith
  have hden_ne : r * (3 * r + r0) ≠ 0 := mul_ne_zero hr_ne h3_ne
  have h3d : HasDerivAt (fun x : ℝ => 3 * x + r0) 3 r := by
    simpa using ((hasDerivAt_id r).const_mul (3 : ℝ)).add_const r0
  have hden : HasDerivAt (fun x : ℝ => x * (3 * x + r0))
      (1 * (3 * r + r0) + r * 3) r :=
    (hasDerivAt_id r).mul h3d
  have hq : HasDerivAt (fun x : ℝ => r0 / (x * (3 * x + r0)))
      ((0 * (r * (3 * r + r0)) - r0 * (1 * (3 * r + r0) + r * 3)) / (r * (3 * r + r0)) ^ 2) r :=
    (hasDerivAt_const r r0).div hden hden_ne
  convert hq using 1
  field_simp
  ring

/-- Exact radial derivative of `kappaPrW3` for `r ≠ 0`. -/
theorem kappaPrW3_hasDerivAt {r0 r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (kappaPrW3 r0) (4 * r0 ^ 2 / r ^ 5) r := by
  unfold kappaPrW3
  have hpow : HasDerivAt (fun x : ℝ => x ^ 4) (4 * r ^ 3) r := by
    simpa using hasDerivAt_pow 4 r
  have hpow_ne : r ^ 4 ≠ 0 := pow_ne_zero 4 hr
  have hq : HasDerivAt (fun x : ℝ => -(r0 ^ 2) / x ^ 4)
      ((0 * r ^ 4 - -(r0 ^ 2) * (4 * r ^ 3)) / (r ^ 4) ^ 2) r :=
    (hasDerivAt_const r (-(r0 ^ 2))).div hpow hpow_ne
  convert hq using 1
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

/-- Radial pressure independence of `ω` (Cataldo eq. 45) on the physical
nondegenerate domain `ω ≠ 0`, `κ ≠ 0`, `r ≠ 0`. -/
theorem radialPressure_independent_of_omega {ω r0 κ r : ℝ}
    (hω : ω ≠ 0) (hκ : κ ≠ 0) (hr : r ≠ 0) :
    ω * (-(r0 ^ 2) / (κ * ω * r ^ 4)) = -(r0 ^ 2) / (κ * r ^ 4) := by
  field_simp

/-- Algebraic evaluation of Cataldo's singular-branch near-origin transverse
pressure coefficient `(ω^2 - 4 ω - 1) / 4` (eq. 26) at `ω = 3`. -/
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
`κ (-ρ + p_r + 2 p_t) = 4 r₀^2 / (r^3 (3 r + r₀))` for all `r₀ > 0`, `r > 0`. -/
theorem traversable_w3_trace {r0 r : ℝ} (hr0 : 0 < r0) (hr : 0 < r) :
    -kappaRhoW3 r0 r + kappaPrW3 r0 r + 2 * kappaPtW3 r0 r =
      4 * r0 ^ 2 / (r ^ 3 * (3 * r + r0)) := by
  unfold kappaRhoW3 kappaPrW3 kappaPtW3
  have hr_ne : r ≠ 0 := ne_of_gt hr
  have h3 : 3 * r + r0 ≠ 0 := by linarith
  field_simp
  ring

/-- Strict positivity of the `ω = 3` stress-energy trace on the entire exterior `r > 0`. -/
theorem traversable_w3_trace_pos {r0 r : ℝ} (hr0 : 0 < r0) (hr : 0 < r) :
    0 < -kappaRhoW3 r0 r + kappaPrW3 r0 r + 2 * kappaPtW3 r0 r := by
  rw [traversable_w3_trace hr0 hr]
  positivity

/-- General regular-branch stress-energy trace identity across all `ω ≠ 0`
away from the redshift pole `ω r + r₀ = 0`:
`κ T(ω, r) = r₀^2 (ω + 1) (2 ω r + (3 - ω) r₀) / (2 ω r^4 (ω r + r₀))`. -/
theorem traversable_omega_trace {ω r0 r : ℝ} (hω : ω ≠ 0) (hr : r ≠ 0) (hden : ω * r + r0 ≠ 0) :
    -kappaRhoOmega ω r0 r + kappaPrOmega r0 r + 2 * kappaPtOmega ω r0 r =
      r0 ^ 2 * (ω + 1) * (2 * ω * r + (3 - ω) * r0) / (2 * ω * r ^ 4 * (ω * r + r0)) := by
  unfold kappaRhoOmega kappaPrOmega kappaPtOmega
  field_simp
  ring

/-- Specialization check: at `ω = 3`, `kappaPtOmega 3` equals `kappaPtW3`. -/
theorem kappaPtOmega_three {r0 r : ℝ} (hr0 : 0 < r0) (hr : 0 < r) :
    kappaPtOmega 3 r0 r = kappaPtW3 r0 r := by
  unfold kappaPtOmega kappaPtW3
  have hr_ne : r ≠ 0 := ne_of_gt hr
  have h3 : 3 * r + r0 ≠ 0 := by linarith
  field_simp
  ring

/-- No traversable regular Cataldo branch (`0 < ω ∨ ω < -1`) is everywhere
traceless on its exterior `r ≥ r₀ > 0`: for every such `ω` and `r₀ > 0`, there
exists an exterior radius `r ≥ r₀` with `ω r + r₀ ≠ 0` and strictly nonzero
trace `κ T(ω, r) ≠ 0`. -/
theorem traversable_omega_trace_not_everywhere_zero {ω r0 : ℝ}
    (hω : 0 < ω ∨ ω < -1) (hr0 : 0 < r0) :
    ∃ r : ℝ, r0 ≤ r ∧ ω * r + r0 ≠ 0 ∧
      -kappaRhoOmega ω r0 r + kappaPrOmega r0 r + 2 * kappaPtOmega ω r0 r ≠ 0 := by
  rcases hω with hpos | hlt
  · refine ⟨r0, le_rfl, ?_, ?_⟩
    · nlinarith
    · have hden : ω * r0 + r0 ≠ 0 := by nlinarith
      rw [traversable_omega_trace (ne_of_gt hpos) (ne_of_gt hr0) hden]
      have hnum : r0 ^ 2 * (ω + 1) * (2 * ω * r0 + (3 - ω) * r0) =
          r0 ^ 3 * (ω + 1) * (ω + 3) := by ring
      rw [hnum]
      have h1 : 0 < r0 ^ 3 * (ω + 1) * (ω + 3) := by positivity
      have h2 : 0 < 2 * ω * r0 ^ 4 * (ω * r0 + r0) := by
        have hwr : 0 < ω * r0 + r0 := by nlinarith
        positivity
      exact ne_of_gt (div_pos h1 h2)
  · set r : ℝ := (1 - ω) * r0
    have hω_ne : ω ≠ 0 := by linarith
    have hr_ge : r0 ≤ r := by
      have : 1 ≤ 1 - ω := by linarith
      nlinarith
    have hr_pos : 0 < r := lt_of_lt_of_le hr0 hr_ge
    have hden_neg : ω * r + r0 < 0 := by
      have : ω * r + r0 = (1 + ω - ω ^ 2) * r0 := by ring
      rw [this]
      have hpoly : 1 + ω - ω ^ 2 < 0 := by nlinarith
      nlinarith
    have hden : ω * r + r0 ≠ 0 := ne_of_lt hden_neg
    refine ⟨r, hr_ge, hden, ?_⟩
    rw [traversable_omega_trace hω_ne (ne_of_gt hr_pos) hden]
    have hlin : 2 * ω * r + (3 - ω) * r0 = (3 + ω - 2 * ω ^ 2) * r0 := by ring
    have hpoly2 : 3 + ω - 2 * ω ^ 2 < 0 := by nlinarith
    have hlin_neg : 2 * ω * r + (3 - ω) * r0 < 0 := by rw [hlin]; nlinarith
    have hnum_pos : 0 < r0 ^ 2 * (ω + 1) * (2 * ω * r + (3 - ω) * r0) := by
      have hw1 : ω + 1 < 0 := by linarith
      have hr2 : 0 < r0 ^ 2 := by positivity
      have hprod : 0 < (ω + 1) * (2 * ω * r + (3 - ω) * r0) := mul_pos_of_neg_of_neg hw1 hlin_neg
      nlinarith
    have hden_pos : 0 < 2 * ω * r ^ 4 * (ω * r + r0) := by
      have hwr4 : 0 < r ^ 4 := by positivity
      have hw_neg : 2 * ω * r ^ 4 < 0 := by nlinarith
      exact mul_pos_of_neg_of_neg hw_neg hden_neg
    exact ne_of_gt (div_pos hnum_pos hden_pos)

/-- Exact orthonormal Morris-Thorne Einstein energy-density equation (eq. 7)
for `shapeW3`, using Mathlib's `deriv`: `b'(r) / r^2 = κ ρ(r)`. -/
theorem einstein_tt_w3 {r0 r : ℝ} (hr : r ≠ 0) :
    deriv (shapeW3 r0) r / r ^ 2 = kappaRhoW3 r0 r := by
  rw [(shapeW3_hasDerivAt hr).deriv]
  unfold shapeDerivW3 kappaRhoW3
  field_simp

/-- Exact orthonormal Morris-Thorne Einstein radial-pressure equation (eq. 8)
for `shapeW3` and `phiW3`, using Mathlib's `deriv`. -/
theorem einstein_rr_w3 {r0 r : ℝ} (hr0 : 0 < r0) (hr : 0 < r) :
    (2 * r * (r - shapeW3 r0 r) * deriv (phiW3 r0) r - shapeW3 r0 r) / r ^ 3 =
      kappaPrW3 r0 r := by
  rw [(phiW3_hasDerivAt hr0 hr).deriv]
  unfold shapeW3 phiDerivW3 kappaPrW3
  have hr_ne : r ≠ 0 := ne_of_gt hr
  have h3 : 3 * r + r0 ≠ 0 := by linarith
  field_simp
  ring

/-- Exact orthonormal Morris-Thorne Einstein transverse-pressure equation (eq. 9)
for `shapeW3` and `phiW3`, using Mathlib's `deriv`. -/
theorem einstein_thth_w3 {r0 r : ℝ} (hr0 : 0 < r0) (hr : 0 < r) :
    (r ^ 2 * (r - shapeW3 r0 r) * deriv (phiDerivW3 r0) r +
      (r * (r - shapeW3 r0 r) * deriv (phiW3 r0) r -
          (deriv (shapeW3 r0) r * r - shapeW3 r0 r) / 2) *
        (deriv (phiW3 r0) r * r + 1)) / r ^ 3 = kappaPtW3 r0 r := by
  have hr_ne : r ≠ 0 := ne_of_gt hr
  rw [(phiDerivW3_hasDerivAt hr0 hr).deriv, (phiW3_hasDerivAt hr0 hr).deriv,
    (shapeW3_hasDerivAt hr_ne).deriv]
  unfold shapeW3 shapeDerivW3 phiDerivW3 phiDeriv2W3 kappaPtW3
  have h3 : 3 * r + r0 ≠ 0 := by linarith
  field_simp
  ring

/-- Exact Bianchi / radial hydrostatic conservation identity (eq. 10) for `ω = 3`,
using Mathlib's `deriv`:
`κ p_r'(r) = (2 / r)(κ p_t - κ p_r) - (κ ρ + κ p_r) φ'(r)`. -/
theorem bianchi_w3 {r0 r : ℝ} (hr0 : 0 < r0) (hr : 0 < r) :
    deriv (kappaPrW3 r0) r =
      (2 / r) * (kappaPtW3 r0 r - kappaPrW3 r0 r) -
        (kappaRhoW3 r0 r + kappaPrW3 r0 r) * deriv (phiW3 r0) r := by
  have hr_ne : r ≠ 0 := ne_of_gt hr
  rw [(kappaPrW3_hasDerivAt hr_ne).deriv, (phiW3_hasDerivAt hr0 hr).deriv]
  unfold kappaRhoW3 kappaPrW3 kappaPtW3 phiDerivW3
  have h3 : 3 * r + r0 ≠ 0 := by linarith
  field_simp
  ring

/-- Exact evaluation of the radial free-fall Lorentz factor and boosted energy
density ratio at the `ω = 3` throat (`γ = e^(-φ(r₀)) = 4 / 3`, Cataldo eq. 76;
Ford and Roman `arXiv:gr-qc/9510071v1`, eq. 53):
`β^2 = 7 / 16` and `ρ' / ρ = 37 / 9`. -/
theorem freeFall_kinematics_w3 {r0 : ℝ} (hr0 : 0 < r0) :
    Real.exp (-phiW3 r0 r0) = 4 / 3 ∧
      lorentzBetaSq (4 / 3) = 7 / 16 ∧
      boostedDensityRatio 3 (4 / 3) = 37 / 9 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold phiW3
    have harg : 3 * r0 / (3 * r0 + r0) = 3 / 4 := by
      have hr0_ne : r0 ≠ 0 := ne_of_gt hr0
      have h4 : 3 * r0 + r0 ≠ 0 := by linarith
      field_simp
      ring
    rw [harg, Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  · unfold lorentzBetaSq
    norm_num
  · unfold boostedDensityRatio lorentzBetaSq
    norm_num

/-- Exact one-sided coordinate-volume null-energy integral for `ω = 3` (Cataldo
eqs. 42-43, 65-70): integrating `4 π r^2 (ρ + p_r)` over `(r₀, ∞)` equals
`-(2 / 3) * (c^4 / G) * r₀`. -/
theorem coordNullEnergyIntegral_one_side_w3 {r0 c G : ℝ}
    (hr0 : 0 < r0) (hc : c ≠ 0) (hG : G ≠ 0) :
    ∫ r in Set.Ioi r0,
        4 * Real.pi * r ^ 2 *
          ((kappaRhoW3 r0 r + kappaPrW3 r0 r) / einsteinKappa c G) =
      -(2 / 3 : ℝ) * (c ^ 4 / G) * r0 := by
  have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  set C0 : ℝ := (2 / 3 : ℝ) * (c ^ 4 / G) * r0 ^ 2
  have hint_eq :
      Set.EqOn
        (fun r : ℝ =>
          4 * Real.pi * r ^ 2 *
            ((kappaRhoW3 r0 r + kappaPrW3 r0 r) / einsteinKappa c G))
        (fun r : ℝ => -(C0) * r ^ (-2 : ℤ))
        (Set.Ioi r0) := by
    intro r hr
    have hr_pos : 0 < r := lt_trans hr0 hr
    have hr_ne : r ≠ 0 := ne_of_gt hr_pos
    simp only [C0, kappaRhoW3, kappaPrW3, einsteinKappa, zpow_neg, zpow_two]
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
    refine hmul.congr_fun (fun r _ => ?_) measurableSet_Ioi
    have hrz : r ^ (-2 : ℝ) = r ^ (-2 : ℤ) := by
      have : (-2 : ℝ) = ((-2 : ℤ) : ℝ) := by norm_num
      rw [this, Real.rpow_intCast]
    dsimp only
    rw [hrz]
  have hint := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hbound htend
  rw [hint]
  have hr0_ne : r0 ≠ 0 := ne_of_gt hr0
  simp only [C0]
  field_simp
  ring

/-- Exact two-sided coordinate-volume null-energy integral for `ω = 3`:
multiplying the one-sided integral (Cataldo eqs. 42-43, 65-70) by the two-mouth
factor `2` (Visser, Kar, and Dadhich `arXiv:gr-qc/0301003`) yields
`-(4 / 3) * (c^4 / G) * r₀`. Labeled strictly as the coordinate-volume
null-energy integral, not proper-volume exotic mass. -/
theorem coordNullEnergyIntegral_two_sides_w3 {r0 c G : ℝ}
    (hr0 : 0 < r0) (hc : c ≠ 0) (hG : G ≠ 0) :
    2 * (∫ r in Set.Ioi r0,
        4 * Real.pi * r ^ 2 *
          ((kappaRhoW3 r0 r + kappaPrW3 r0 r) / einsteinKappa c G)) =
      -(4 / 3 : ℝ) * (c ^ 4 / G) * r0 := by
  rw [coordNullEnergyIntegral_one_side_w3 hr0 hc hG]
  ring

/-- Strict negativity of the two-sided coordinate-volume null-energy integral
on the physical domain `r₀ > 0`, `c ≠ 0`, `G > 0`. -/
theorem coordNullEnergyIntegral_two_sides_w3_neg {r0 c G : ℝ}
    (hr0 : 0 < r0) (hc : c ≠ 0) (hG : 0 < G) :
    2 * (∫ r in Set.Ioi r0,
        4 * Real.pi * r ^ 2 *
          ((kappaRhoW3 r0 r + kappaPrW3 r0 r) / einsteinKappa c G)) < 0 := by
  rw [coordNullEnergyIntegral_two_sides_w3 hr0 hc (ne_of_gt hG)]
  have hc4 : 0 < c ^ 4 := by
    have : 0 < c ^ 2 := sq_pos_of_ne_zero hc
    nlinarith [sq_nonneg (c ^ 2)]
  have hpos : 0 < (4 / 3 : ℝ) * (c ^ 4 / G) * r0 := by positivity
  linarith

/-- Exact one-sided proper-volume null-energy integral for `ω = 3`:
integrating `4 π r^2 (ρ + p_r) / √(1 - b(r) / r)` over `(r₀, ∞)` equals
`-(2 * Real.pi / (3 * √3)) * (c^4 / G) * r₀`, which is `π / √3` times the
one-sided coordinate-volume integral. -/
theorem properNullEnergyIntegral_one_side_w3 {r0 c G : ℝ}
    (hr0 : 0 < r0) (hc : c ≠ 0) (hG : G ≠ 0) :
    ∫ r in Set.Ioi r0,
        4 * Real.pi * r ^ 2 *
          ((kappaRhoW3 r0 r + kappaPrW3 r0 r) / einsteinKappa c G) /
            Real.sqrt (1 - shapeW3 r0 r / r) =
      -(2 * Real.pi / (3 * Real.sqrt 3)) * (c ^ 4 / G) * r0 := by
  have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  have hr0_ne : r0 ≠ 0 := ne_of_gt hr0
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt3_ne : Real.sqrt 3 ≠ 0 := ne_of_gt hsqrt3_pos
  set C1 : ℝ := (2 * Real.sqrt 3 / 3) * (c ^ 4 / G) * r0
  set g0 : ℝ → ℝ := fun r => r0 / (r * Real.sqrt ((r - r0) * (3 * r + r0)))
  have hint_eq :
      Set.EqOn
        (fun r : ℝ =>
          4 * Real.pi * r ^ 2 *
            ((kappaRhoW3 r0 r + kappaPrW3 r0 r) / einsteinKappa c G) /
              Real.sqrt (1 - shapeW3 r0 r / r))
        (fun r : ℝ => (-C1) * g0 r) (Set.Ioi r0) := by
    intro r hr
    have hr_gt : r0 < r := hr
    have hr_pos : 0 < r := lt_trans hr0 hr_gt
    have hr_ne : r ≠ 0 := ne_of_gt hr_pos
    have hrad : 1 - shapeW3 r0 r / r = ((r - r0) * (3 * r + r0)) / (3 * r ^ 2) := by
      unfold shapeW3
      field_simp
      ring
    have hnum_pos : 0 < (r - r0) * (3 * r + r0) := by
      have h1 : 0 < r - r0 := sub_pos.mpr hr_gt
      have h2 : 0 < 3 * r + r0 := by linarith
      exact mul_pos h1 h2
    have hsqrt_eq : Real.sqrt (1 - shapeW3 r0 r / r) =
        Real.sqrt ((r - r0) * (3 * r + r0)) / (Real.sqrt 3 * r) := by
      rw [hrad, Real.sqrt_div (le_of_lt hnum_pos),
        show Real.sqrt (3 * r ^ 2) = Real.sqrt 3 * r by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (le_of_lt hr_pos)]]
    have hsqrt_rad_ne : Real.sqrt ((r - r0) * (3 * r + r0)) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr hnum_pos)
    dsimp only [g0, C1, kappaRhoW3, kappaPrW3, einsteinKappa]
    rw [hsqrt_eq]
    field_simp
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hint_eq, integral_const_mul]
  have hint_pos : ∫ r in Set.Ioi r0, g0 r = Real.pi / 3 := by
    set F0 : ℝ → ℝ := fun r => -Real.arcsin ((r + r0) / (2 * r))
    have hderiv0 : ∀ r ∈ Set.Ioi r0, HasDerivAt F0 (g0 r) r := by
      intro r hr
      have hr_gt : r0 < r := hr
      have hr_pos : 0 < r := lt_trans hr0 hr_gt
      have hr_ne : r ≠ 0 := ne_of_gt hr_pos
      have hu_num : HasDerivAt (fun x : ℝ => x + r0) 1 r := (hasDerivAt_id r).add_const r0
      have hu_den : HasDerivAt (fun x : ℝ => 2 * x) 2 r := by
        simpa using (hasDerivAt_id r).const_mul (2 : ℝ)
      have hu : HasDerivAt (fun x : ℝ => (x + r0) / (2 * x))
          ((1 * (2 * r) - (r + r0) * 2) / (2 * r) ^ 2) r :=
        hu_num.div hu_den (by positivity)
      have hu_lt1 : (r + r0) / (2 * r) < 1 := by
        rw [div_lt_one (by positivity)]
        linarith
      have hu_gt_neg1 : -1 < (r + r0) / (2 * r) := by
        have : 0 < (r + r0) / (2 * r) := by positivity
        linarith
      have harcsin := (Real.hasDerivAt_arcsin (ne_of_gt hu_gt_neg1) (ne_of_lt hu_lt1)).comp r hu
      have hneg := harcsin.neg
      have h1mu : 1 - ((r + r0) / (2 * r)) ^ 2 = ((r - r0) * (3 * r + r0)) / (4 * r ^ 2) := by
        field_simp
        ring
      have hnum_pos : 0 < (r - r0) * (3 * r + r0) := by
        have h1 : 0 < r - r0 := sub_pos.mpr hr_gt
        have h2 : 0 < 3 * r + r0 := by linarith
        exact mul_pos h1 h2
      have hsqrt_1mu : Real.sqrt (1 - ((r + r0) / (2 * r)) ^ 2) =
          Real.sqrt ((r - r0) * (3 * r + r0)) / (2 * r) := by
        rw [h1mu, Real.sqrt_div (le_of_lt hnum_pos)]
        have h4 : (4 : ℝ) * r ^ 2 = (2 * r) ^ 2 := by ring
        rw [h4, Real.sqrt_sq (by positivity)]
      have hsqrt_rad_ne : Real.sqrt ((r - r0) * (3 * r + r0)) ≠ 0 :=
        ne_of_gt (Real.sqrt_pos.mpr hnum_pos)
      have hval :
          -(1 / Real.sqrt (1 - ((r + r0) / (2 * r)) ^ 2) *
            ((1 * (2 * r) - (r + r0) * 2) / (2 * r) ^ 2)) = g0 r := by
        dsimp only [g0]
        rw [hsqrt_1mu]
        field_simp
        ring
      rw [← hval]
      exact hneg
    have hnonneg : ∀ r ∈ Set.Ioi r0, 0 ≤ g0 r := by
      intro r hr
      have hr_gt : r0 < r := hr
      have hr_pos : 0 < r := lt_trans hr0 hr_gt
      have h1 : 0 < r - r0 := sub_pos.mpr hr_gt
      have h2 : 0 < 3 * r + r0 := by linarith
      dsimp only [g0]
      positivity
    have hcont0 : ContinuousOn F0 (Set.Ici r0) := by
      refine ContinuousOn.neg ?_
      refine Real.continuous_arcsin.comp_continuousOn ?_
      refine ContinuousOn.div (continuousOn_id.add continuousOn_const)
        (continuousOn_const.mul continuousOn_id) ?_
      intro x hx
      have hx_ge : r0 ≤ x := hx
      have hx_pos : 0 < x := lt_of_lt_of_le hr0 hx_ge
      positivity
    have hlim0_top : Tendsto F0 atTop (nhds (-(Real.pi / 6))) := by
      have hu_top : Tendsto (fun x : ℝ => (x + r0) / (2 * x)) atTop (nhds (1 / 2 : ℝ)) := by
        have hrew : (fun x : ℝ => (x + r0) / (2 * x)) =ᶠ[atTop]
            (fun x : ℝ => (1 / 2 : ℝ) + (r0 / 2) / x) := by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
          have hx_ne : x ≠ 0 := ne_of_gt hx
          field_simp
        refine Tendsto.congr' hrew.symm ?_
        have hadd := (tendsto_const_nhds (x := (1 / 2 : ℝ))).add
          ((tendsto_const_nhds (x := r0 / 2)).div_atTop tendsto_id)
        simpa [add_zero] using hadd
      have harcsin_top : Tendsto (fun x : ℝ => Real.arcsin ((x + r0) / (2 * x)))
          atTop (nhds (Real.pi / 6)) := by
        have h := (Real.continuous_arcsin.tendsto (1 / 2 : ℝ)).comp hu_top
        have hval : Real.arcsin (1 / 2 : ℝ) = Real.pi / 6 := by
          rw [Real.arcsin_eq_iff_eq_sin]
          · exact Real.sin_pi_div_six.symm
          · constructor <;> linarith [Real.pi_pos]
        rw [hval] at h
        exact h
      exact harcsin_top.neg
    have hI := integral_Ioi_of_hasDerivAt_of_nonneg (hcont0 r0 le_rfl) hderiv0 hnonneg hlim0_top
    have hval0 : F0 r0 = -(Real.pi / 2) := by
      dsimp only [F0]
      have h1 : (r0 + r0) / (2 * r0) = 1 := by field_simp; ring
      rw [h1, Real.arcsin_one]
    rw [hI, hval0]
    ring
  rw [hint_pos]
  dsimp only [C1]
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  field_simp
  nlinarith [hsq3]

/-- Exact two-sided proper-volume null-energy integral for `ω = 3`:
integrating `ρ + p_r` with the proper spatial volume measure
`4 π r^2 dr / √(1 - b(r) / r)` over both exterior ends yields
`-(4 * π / (3 * √3)) * (c^4 / G) * r₀`. -/
theorem properNullEnergyIntegral_two_sides_w3 {r0 c G : ℝ}
    (hr0 : 0 < r0) (hc : c ≠ 0) (hG : G ≠ 0) :
    2 * (∫ r in Set.Ioi r0,
        4 * Real.pi * r ^ 2 *
          ((kappaRhoW3 r0 r + kappaPrW3 r0 r) / einsteinKappa c G) /
            Real.sqrt (1 - shapeW3 r0 r / r)) =
      -(4 * Real.pi / (3 * Real.sqrt 3)) * (c ^ 4 / G) * r0 := by
  rw [properNullEnergyIntegral_one_side_w3 hr0 hc hG]
  ring

/-- Exact proper-to-coordinate null-energy integral ratio for `ω = 3`:
the proper-volume integral equals `π / √3` times the coordinate-volume integral. -/
theorem proper_to_coord_nullEnergy_ratio_w3 {r0 c G : ℝ}
    (hr0 : 0 < r0) (hc : c ≠ 0) (hG : G ≠ 0) :
    (2 * (∫ r in Set.Ioi r0,
        4 * Real.pi * r ^ 2 *
          ((kappaRhoW3 r0 r + kappaPrW3 r0 r) / einsteinKappa c G) /
            Real.sqrt (1 - shapeW3 r0 r / r))) /
      (2 * (∫ r in Set.Ioi r0,
        4 * Real.pi * r ^ 2 *
          ((kappaRhoW3 r0 r + kappaPrW3 r0 r) / einsteinKappa c G))) =
      Real.pi / Real.sqrt 3 := by
  rw [properNullEnergyIntegral_two_sides_w3 hr0 hc hG,
    coordNullEnergyIntegral_two_sides_w3 hr0 hc hG]
  have hr0_ne : r0 ≠ 0 := ne_of_gt hr0
  have hsqrt3_ne : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  field_simp

end Relativity.CataldoWormhole
