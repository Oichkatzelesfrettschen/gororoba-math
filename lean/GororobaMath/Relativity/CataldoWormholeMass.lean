/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib
public import GororobaMath.Relativity.CataldoWormhole

/-!
# Cataldo's Casimir-like wormholes for general `ω`: mass, null energy, tidal and transit identities

Successor of `GororobaMath.Relativity.CataldoWormhole`, which certifies the `ω = 3` solution of
Mauricio Cataldo, *"Casimir-like wormholes"* (`arXiv:2611.20168v1`, 2026). This module states the
general-`ω` regular branch `b(r) = r₀ - r₀ (r - r₀) / (ω r)`,
`e^(2 φ) = (ω r / (ω r + r₀))^(ω - 1)` (eq. 46 and its redshift), with `κ = 8 π G / c^4`.

Scope: exact identities of the static metric. A matter source, a microscopic field model and a
dynamical stability statement lie outside it.

Key theorems:

* `shapeOmega_tendsto` and `twoGM_div_c2_eq_limit`: `b(r) → r₀ (ω - 1) / ω`, so the ADM mass is
  `M = c^2 r₀ (ω - 1) / (2 G ω)`; `admMassOmega_neg_of_regimeIII`, `admMassOmega_pos_of_one_lt`
  and `admMassOmega_pos_of_neg` give its sign.
* `coordNullEnergyIntegral_one_side_omega`: integrating `4 π r^2 (ρ + p_r)` over `(r₀, ∞)` gives
  `-(1 + ω) c^4 r₀ / (2 G ω)` for every `ω > 0`.
* `coordNullEnergy_eq_signed_mass` (signed, `ω ≠ 1`), `abs_coordNullEnergy_eq` (magnitudes after the
  signed identity), `coordNullEnergy_regimeIII_signs`, and `admMassOmega_one` with
  `coordNullEnergyOmega_one` (the Ellis-Bronnikov case `ω = 1`, where `M = 0` and the integral is
  `-c^4 r₀ / G`).
* `shapeOmega_eq_zero_iff` and `regimeIII_zero_beyond_throat`: for `0 < ω < 1` the shape function
  vanishes exactly at `r_max = r₀ / (1 - ω) > r₀`.
* `garattiniLambda_eq_one_iff`: the Casimir amplitude ratio `90 r₀^2 / (ω π^3 l_P^2)` equals `1`
  exactly at `r₀ = √(ω π^3 / 90) l_P`.
* `radialTidal_throat` and `throatBound_iff`: the throat value of the radial tidal coefficient is
  `-(ω - 1) / (4 ω r₀^2)`, and a bound `c^2 K / r₀^2 ≤ g` is `c √(K / g) ≤ r₀`.
* `gammaSq_from_infinity`, `gammaSq_lt_one_of_regimeIII` and `one_lt_gammaSq`: release from rest at
  infinity reaches the throat with `γ^2 = ((ω + 1) / ω)^(ω - 1)`, below `1` for `0 < ω < 1`.
* `transit_fourth_power` and `transit_fourth_power_omega`: with `r_s^2 = G M / g` and
  `T = π √(r_s^3 / (2 G M))`, `T^4 = π^4 G M / (4 g^3)`, linear in `r₀`.
-/

@[expose] public section

namespace Relativity.CataldoWormhole

open Filter

/-- Shape function of the regular branch for general `ω` (eq. 46). -/
noncomputable def shapeOmega (ω r0 r : ℝ) : ℝ :=
  r0 - r0 * (r - r0) / (ω * r)

/-- First radial derivative of `shapeOmega`. -/
noncomputable def shapeDerivOmega (ω r0 r : ℝ) : ℝ :=
  -(r0 ^ 2) / (ω * r ^ 2)

/-- Redshift function `φ(r) = ((ω - 1) / 2) ln(ω r / (ω r + r₀))`. -/
noncomputable def phiOmega (ω r0 r : ℝ) : ℝ :=
  (ω - 1) / 2 * Real.log (ω * r / (ω * r + r0))

/-- First radial derivative of `phiOmega`. -/
noncomputable def phiDerivOmega (ω r0 r : ℝ) : ℝ :=
  (ω - 1) / 2 * (r0 / (r * (ω * r + r0)))

/-- ADM mass `M = c^2 r₀ (ω - 1) / (2 G ω)` read from `b(∞) = 2 G M / c^2`. -/
noncomputable def admMassOmega (c G ω r0 : ℝ) : ℝ :=
  c ^ 2 * r0 * (ω - 1) / (2 * G * ω)

/-- One-sided coordinate-volume null-energy integral `-(1 + ω) c^4 r₀ / (2 G ω)` (eq. 67 in SI). -/
noncomputable def coordNullEnergyOmega (c G ω r0 : ℝ) : ℝ :=
  -((1 + ω) * c ^ 4 * r0) / (2 * G * ω)

/-- Garattini amplitude ratio `Λ = A / A_C = 90 r₀^2 / (ω π^3 l_P^2)`. -/
noncomputable def garattiniLambda (ω r0 lP : ℝ) : ℝ :=
  90 * r0 ^ 2 / (ω * Real.pi ^ 3 * lP ^ 2)

/-- Throat condition `b(r₀) = r₀`. -/
theorem shapeOmega_throat {ω r0 : ℝ} : shapeOmega ω r0 r0 = r0 := by
  simp [shapeOmega]

/-- Factorization `1 - b / r = (r - r₀) (r + r₀ / ω) / r^2`. -/
theorem one_sub_shapeOmega_div {ω r0 r : ℝ} (hω : ω ≠ 0) (hr : r ≠ 0) :
    1 - shapeOmega ω r0 r / r = (r - r0) * (r + r0 / ω) / r ^ 2 := by
  unfold shapeOmega
  field_simp
  ring

/-- Exact radial derivative of `shapeOmega` for `r ≠ 0`. -/
theorem shapeOmega_hasDerivAt {ω r0 r : ℝ} (hω : ω ≠ 0) (hr : r ≠ 0) :
    HasDerivAt (shapeOmega ω r0) (shapeDerivOmega ω r0 r) r := by
  have h1 : HasDerivAt (fun x : ℝ => (r0 ^ 2 / ω) * x⁻¹) ((r0 ^ 2 / ω) * (-(r ^ 2)⁻¹)) r :=
    (hasDerivAt_inv hr).const_mul (r0 ^ 2 / ω)
  have h2 := h1.const_add (r0 - r0 / ω)
  have hev : shapeOmega ω r0 =ᶠ[nhds r] fun x : ℝ => (r0 - r0 / ω) + (r0 ^ 2 / ω) * x⁻¹ := by
    filter_upwards [eventually_ne_nhds hr] with x hx
    unfold shapeOmega
    field_simp
    ring
  refine (h2.congr_of_eventuallyEq hev).congr_deriv ?_
  unfold shapeDerivOmega
  field_simp

/-- Einstein `tt` equation `κ ρ = b' / r^2` on the regular branch (eqs. 44-46). -/
theorem einstein_tt_omega {ω r0 r : ℝ} (hω : ω ≠ 0) (hr : r ≠ 0) :
    shapeDerivOmega ω r0 r / r ^ 2 = kappaRhoOmega ω r0 r := by
  unfold shapeDerivOmega kappaRhoOmega
  field_simp

/-- Flare-out value `b'(r₀) = -1 / ω`. -/
theorem shapeDerivOmega_throat {ω r0 : ℝ} (hr0 : r0 ≠ 0) :
    shapeDerivOmega ω r0 r0 = -1 / ω := by
  unfold shapeDerivOmega
  rcases eq_or_ne ω 0 with hω | hω
  · simp [hω]
  · field_simp

/-- Exact radial derivative of `phiOmega` on `r > 0` for `ω > 0`, `r₀ > 0`. -/
theorem phiOmega_hasDerivAt {ω r0 r : ℝ} (hω : 0 < ω) (hr0 : 0 < r0) (hr : 0 < r) :
    HasDerivAt (phiOmega ω r0) (phiDerivOmega ω r0 r) r := by
  have hden : 0 < ω * r + r0 := by positivity
  have hnum : 0 < ω * r := by positivity
  have hn : HasDerivAt (fun x : ℝ => ω * x) ω r := by
    simpa using (hasDerivAt_id r).const_mul ω
  have hd : HasDerivAt (fun x : ℝ => ω * x + r0) ω r := hn.add_const r0
  have hq := hn.div hd (ne_of_gt hden)
  have hlog := hq.log (ne_of_gt (div_pos hnum hden))
  have h := hlog.const_mul ((ω - 1) / 2)
  have hr' : r ≠ 0 := ne_of_gt hr
  have hω' : ω ≠ 0 := ne_of_gt hω
  have hden' : ω * r + r0 ≠ 0 := ne_of_gt hden
  convert h using 1
  · funext y
    simp only [phiOmega, Pi.div_apply]
  · simp only [Pi.div_apply]
    unfold phiDerivOmega
    field_simp
    ring

/-- `b(r) → r₀ (ω - 1) / ω` as `r → ∞`. -/
theorem shapeOmega_tendsto {ω r0 : ℝ} (hω : ω ≠ 0) :
    Tendsto (shapeOmega ω r0) atTop (nhds (r0 * (ω - 1) / ω)) := by
  have hlim : Tendsto (fun x : ℝ => (r0 - r0 / ω) + (r0 ^ 2 / ω) / x) atTop
      (nhds ((r0 - r0 / ω) + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
  have hval : (r0 - r0 / ω) + 0 = r0 * (ω - 1) / ω := by
    field_simp
    ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  unfold shapeOmega
  field_simp
  ring

/-- The ADM mass reproduces the asymptotic shape: `2 G M / c^2 = lim b = r₀ (ω - 1) / ω`. -/
theorem twoGM_div_c2_eq_limit {c G ω r0 : ℝ} (hc : c ≠ 0) (hG : G ≠ 0) (hω : ω ≠ 0) :
    2 * G * admMassOmega c G ω r0 / c ^ 2 = r0 * (ω - 1) / ω := by
  unfold admMassOmega
  field_simp

/-- Regime III (`0 < ω < 1`) carries negative ADM mass. -/
theorem admMassOmega_neg_of_regimeIII {c G ω r0 : ℝ} (hc : c ≠ 0) (hG : 0 < G) (hr0 : 0 < r0)
    (h0 : 0 < ω) (h1 : ω < 1) : admMassOmega c G ω r0 < 0 := by
  unfold admMassOmega
  have hc2 : 0 < c ^ 2 := by positivity
  apply div_neg_of_neg_of_pos
  · exact mul_neg_of_pos_of_neg (mul_pos hc2 hr0) (by linarith)
  · positivity

/-- `ω > 1` carries positive ADM mass. -/
theorem admMassOmega_pos_of_one_lt {c G ω r0 : ℝ} (hc : c ≠ 0) (hG : 0 < G) (hr0 : 0 < r0)
    (h1 : 1 < ω) : 0 < admMassOmega c G ω r0 := by
  unfold admMassOmega
  have hc2 : 0 < c ^ 2 := by positivity
  have hω : 0 < ω := by linarith
  apply div_pos
  · exact mul_pos (mul_pos hc2 hr0) (by linarith)
  · positivity

/-- `ω < 0` (the phantom branch `ω < -1` included) carries positive ADM mass. -/
theorem admMassOmega_pos_of_neg {c G ω r0 : ℝ} (hc : c ≠ 0) (hG : 0 < G) (hr0 : 0 < r0)
    (h0 : ω < 0) : 0 < admMassOmega c G ω r0 := by
  unfold admMassOmega
  have hc2 : 0 < c ^ 2 := by positivity
  apply div_pos_of_neg_of_neg
  · exact mul_neg_of_pos_of_neg (mul_pos hc2 hr0) (by linarith)
  · have h2G : 0 < 2 * G := by positivity
    exact mul_neg_of_pos_of_neg h2G h0

/-- Exact one-sided coordinate-volume null-energy integral for every `ω > 0`: integrating
`4 π r^2 (ρ + p_r)` over `(r₀, ∞)` equals `-(1 + ω) c^4 r₀ / (2 G ω)`. -/
theorem coordNullEnergyIntegral_one_side_omega {ω r0 c G : ℝ}
    (hω : 0 < ω) (hr0 : 0 < r0) (hc : c ≠ 0) (hG : G ≠ 0) :
    ∫ r in Set.Ioi r0,
        4 * Real.pi * r ^ 2 *
          ((kappaRhoOmega ω r0 r + kappaPrOmega r0 r) / einsteinKappa c G) =
      coordNullEnergyOmega c G ω r0 := by
  have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  have hω0 : ω ≠ 0 := ne_of_gt hω
  set C0 : ℝ := (1 + ω) * c ^ 4 * r0 ^ 2 / (2 * G * ω)
  have hint_eq :
      Set.EqOn
        (fun r : ℝ =>
          4 * Real.pi * r ^ 2 *
            ((kappaRhoOmega ω r0 r + kappaPrOmega r0 r) / einsteinKappa c G))
        (fun r : ℝ => -(C0) * r ^ (-2 : ℤ))
        (Set.Ioi r0) := by
    intro r hr
    have hr_pos : 0 < r := lt_trans hr0 hr
    have hr_ne : r ≠ 0 := ne_of_gt hr_pos
    simp only [C0, kappaRhoOmega, kappaPrOmega, einsteinKappa, zpow_neg, zpow_two]
    field_simp
    ring
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hint_eq]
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
  have hbound :
      MeasureTheory.IntegrableOn (fun r : ℝ => -(C0) * r ^ (-2 : ℤ)) (Set.Ioi r0) := by
    have hpow : MeasureTheory.IntegrableOn (fun r : ℝ => r ^ (-2 : ℝ)) (Set.Ioi r0) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) hr0
    have hmul :
        MeasureTheory.IntegrableOn (fun r : ℝ => -(C0) * r ^ (-2 : ℝ)) (Set.Ioi r0) :=
      hpow.const_mul (-(C0))
    refine hmul.congr_fun (fun r _ => ?_) measurableSet_Ioi
    have hrz : r ^ (-2 : ℝ) = r ^ (-2 : ℤ) := by
      have : (-2 : ℝ) = ((-2 : ℤ) : ℝ) := by norm_num
      rw [this, Real.rpow_intCast]
    dsimp only
    rw [hrz]
  have hint := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hbound htend
  rw [hint]
  have hr0_ne : r0 ≠ 0 := ne_of_gt hr0
  simp only [C0, coordNullEnergyOmega]
  field_simp
  ring

/-- Signed identity `I_V = -((1 + ω) / (ω - 1)) M c^2` for `ω ≠ 0, 1`. -/
theorem coordNullEnergy_eq_signed_mass {c G ω r0 : ℝ} (hG : G ≠ 0) (hω0 : ω ≠ 0)
    (hω1 : ω ≠ 1) :
    coordNullEnergyOmega c G ω r0 = -((1 + ω) / (ω - 1)) * admMassOmega c G ω r0 * c ^ 2 := by
  have h1 : ω - 1 ≠ 0 := sub_ne_zero.mpr hω1
  unfold coordNullEnergyOmega admMassOmega
  field_simp

/-- Magnitudes taken after the signed identity: `|I_V| = |(1 + ω) / (ω - 1)| |M| c^2`. -/
theorem abs_coordNullEnergy_eq {c G ω r0 : ℝ} (hG : G ≠ 0) (hω0 : ω ≠ 0) (hω1 : ω ≠ 1) :
    |coordNullEnergyOmega c G ω r0| =
      |(1 + ω) / (ω - 1)| * |admMassOmega c G ω r0| * c ^ 2 := by
  rw [coordNullEnergy_eq_signed_mass hG hω0 hω1, abs_mul, abs_mul, abs_neg,
    abs_of_nonneg (sq_nonneg c)]

/-- In regime III the ratio `(1 + ω) / (ω - 1)` and the mass are both negative while
`I_V < 0`, so an unsigned reading of the ratio flips the sign of `I_V`. -/
theorem coordNullEnergy_regimeIII_signs {c G ω r0 : ℝ} (hc : c ≠ 0) (hG : 0 < G) (hr0 : 0 < r0)
    (h0 : 0 < ω) (h1 : ω < 1) :
    (1 + ω) / (ω - 1) < 0 ∧ admMassOmega c G ω r0 < 0 ∧ coordNullEnergyOmega c G ω r0 < 0 := by
  refine ⟨div_neg_of_pos_of_neg (by linarith) (by linarith),
    admMassOmega_neg_of_regimeIII hc hG hr0 h0 h1, ?_⟩
  unfold coordNullEnergyOmega
  have h1ω : 0 < 1 + ω := by linarith
  have hnum : 0 < (1 + ω) * c ^ 4 * r0 := by positivity
  apply div_neg_of_neg_of_pos
  · linarith
  · positivity

/-- At `ω = 1` (Ellis-Bronnikov) the ADM mass vanishes. -/
theorem admMassOmega_one {c G r0 : ℝ} : admMassOmega c G 1 r0 = 0 := by
  simp [admMassOmega]

/-- At `ω = 1` the null-energy integral stays finite: `I_V = -c^4 r₀ / G`. -/
theorem coordNullEnergyOmega_one {c G r0 : ℝ} (hG : G ≠ 0) :
    coordNullEnergyOmega c G 1 r0 = -(c ^ 4 * r0) / G := by
  unfold coordNullEnergyOmega
  field_simp
  ring

/-- The shape function vanishes exactly at `r = r₀ / (1 - ω)`. -/
theorem shapeOmega_eq_zero_iff {ω r0 r : ℝ} (hr0 : r0 ≠ 0) (hω : ω ≠ 0) (h1 : ω ≠ 1)
    (hr : r ≠ 0) : shapeOmega ω r0 r = 0 ↔ r = r0 / (1 - ω) := by
  have h1' : 1 - ω ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  unfold shapeOmega
  rw [sub_eq_zero, eq_div_iff (mul_ne_zero hω hr), eq_div_iff h1']
  constructor
  · intro h
    have h' : ω * r = r - r0 := mul_left_cancel₀ hr0 h
    linear_combination -h'
  · intro h
    linear_combination (-r0) * h

/-- For `0 < ω < 1` the zero `r_max = r₀ / (1 - ω)` lies beyond the throat. -/
theorem regimeIII_zero_beyond_throat {ω r0 : ℝ} (hr0 : 0 < r0) (h0 : 0 < ω) (h1 : ω < 1) :
    r0 < r0 / (1 - ω) ∧ shapeOmega ω r0 (r0 / (1 - ω)) = 0 := by
  have hpos : 0 < 1 - ω := by linarith
  have hlt : r0 < r0 / (1 - ω) := by
    rw [lt_div_iff₀ hpos]
    nlinarith
  exact ⟨hlt, (shapeOmega_eq_zero_iff (ne_of_gt hr0) (ne_of_gt h0) (ne_of_lt h1)
    (ne_of_gt (lt_trans hr0 hlt))).mpr rfl⟩

/-- Garattini's amplitude ratio equals `1` exactly at `r₀ = √(ω π^3 / 90) l_P`. -/
theorem garattiniLambda_eq_one_iff {ω r0 lP : ℝ} (hω : 0 < ω) (hr0 : 0 < r0) (hlP : 0 < lP) :
    garattiniLambda ω r0 lP = 1 ↔ r0 = Real.sqrt (ω * Real.pi ^ 3 / 90) * lP := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have ha : 0 ≤ ω * Real.pi ^ 3 / 90 := by positivity
  have hden : ω * Real.pi ^ 3 * lP ^ 2 ≠ 0 := by positivity
  unfold garattiniLambda
  rw [div_eq_one_iff_eq hden]
  constructor
  · intro h
    have hsq : r0 ^ 2 = (ω * Real.pi ^ 3 / 90) * lP ^ 2 := by linarith
    calc r0 = Real.sqrt (r0 ^ 2) := (Real.sqrt_sq hr0.le).symm
      _ = Real.sqrt (ω * Real.pi ^ 3 / 90) * Real.sqrt (lP ^ 2) := by
          rw [hsq, Real.sqrt_mul ha]
      _ = Real.sqrt (ω * Real.pi ^ 3 / 90) * lP := by rw [Real.sqrt_sq hlP.le]
  · intro h
    have hs : Real.sqrt (ω * Real.pi ^ 3 / 90) ^ 2 = ω * Real.pi ^ 3 / 90 := Real.sq_sqrt ha
    rw [h, mul_pow, hs]
    ring

/-- Throat value of the radial tidal coefficient `(b' r - b) φ' / (2 r^2)` (the terms that carry
`1 - b / r` vanish at the throat): `-(ω - 1) / (4 ω r₀^2)`. -/
theorem radialTidal_throat {ω r0 : ℝ} (hω : 0 < ω) (hr0 : 0 < r0) :
    (shapeDerivOmega ω r0 r0 * r0 - shapeOmega ω r0 r0) * phiDerivOmega ω r0 r0 / (2 * r0 ^ 2) =
      -(ω - 1) / (4 * ω * r0 ^ 2) := by
  have h1 : ω + 1 ≠ 0 := by positivity
  have h2 : ω * r0 + r0 ≠ 0 := by positivity
  have hr0' : r0 ≠ 0 := ne_of_gt hr0
  have hω' : ω ≠ 0 := ne_of_gt hω
  unfold shapeDerivOmega shapeOmega phiDerivOmega
  field_simp
  ring

/-- A throat tidal bound `c^2 K / r₀^2 ≤ g` is the radius bound `c √(K / g) ≤ r₀`. -/
theorem throatBound_iff {K c g r0 : ℝ} (hK : 0 ≤ K) (hc : 0 ≤ c) (hg : 0 < g) (hr0 : 0 < r0) :
    c ^ 2 * K / r0 ^ 2 ≤ g ↔ c * Real.sqrt (K / g) ≤ r0 := by
  have hr2 : 0 < r0 ^ 2 := by positivity
  have hKg : 0 ≤ K / g := div_nonneg hK hg.le
  have hlhs : 0 ≤ c * Real.sqrt (K / g) := mul_nonneg hc (Real.sqrt_nonneg _)
  have hsq : (c * Real.sqrt (K / g)) ^ 2 = c ^ 2 * K / g := by
    rw [mul_pow, Real.sq_sqrt hKg]
    ring
  rw [← sq_le_sq₀ hlhs hr0.le, hsq, div_le_iff₀ hr2, div_le_iff₀ hg]
  constructor <;> intro h <;> linarith

/-- Release from rest at infinity reaches the throat with
`γ^2 = e^(-2 φ(r₀)) = ((ω + 1) / ω)^(ω - 1)`. -/
theorem gammaSq_from_infinity {ω r0 : ℝ} (hω : 0 < ω) (hr0 : 0 < r0) :
    Real.exp (-2 * phiOmega ω r0 r0) = ((ω + 1) / ω) ^ (ω - 1) := by
  have hq : ω * r0 / (ω * r0 + r0) = ((ω + 1) / ω)⁻¹ := by
    have h1 : ω + 1 ≠ 0 := by positivity
    have h2 : ω * r0 + r0 ≠ 0 := by positivity
    have hr0' : r0 ≠ 0 := ne_of_gt hr0
    have hω' : ω ≠ 0 := ne_of_gt hω
    field_simp
  rw [Real.rpow_def_of_pos (by positivity), phiOmega, hq, Real.log_inv]
  congr 1
  ring

/-- For `0 < ω < 1`, `γ^2 < 1`: the throat is a potential hill that a traveler released from rest
at infinity never reaches. -/
theorem gammaSq_lt_one_of_regimeIII {ω : ℝ} (h0 : 0 < ω) (h1 : ω < 1) :
    ((ω + 1) / ω) ^ (ω - 1) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg ((one_lt_div h0).mpr (by linarith)) (by linarith)

/-- For `ω > 1`, `γ^2 > 1`. -/
theorem one_lt_gammaSq {ω : ℝ} (h1 : 1 < ω) : 1 < ((ω + 1) / ω) ^ (ω - 1) :=
  Real.one_lt_rpow ((one_lt_div (by linarith)).mpr (by linarith)) (by linarith)

/-- Transit law: with the station at `r_s^2 = G M / g` and the Newtonian fall time
`T = π √(r_s^3 / (2 G M))`, `T^4 = π^4 G M / (4 g^3)`. -/
theorem transit_fourth_power {T rs G M g : ℝ} (hG : 0 < G) (hM : 0 < M) (hg : 0 < g)
    (hrs0 : 0 < rs) (hrs : rs ^ 2 = G * M / g)
    (hT : T = Real.pi * Real.sqrt (rs ^ 3 / (2 * G * M))) :
    T ^ 4 = Real.pi ^ 4 * G * M / (4 * g ^ 3) := by
  have h2 : T ^ 2 = Real.pi ^ 2 * (rs ^ 3 / (2 * G * M)) := by
    rw [hT, mul_pow, Real.sq_sqrt (by positivity)]
  have hrs6 : rs ^ 6 = (G * M / g) ^ 3 := by rw [← hrs]; ring
  have hG' : G ≠ 0 := ne_of_gt hG
  have hM' : M ≠ 0 := ne_of_gt hM
  have hg' : g ≠ 0 := ne_of_gt hg
  calc T ^ 4 = (T ^ 2) ^ 2 := by ring
    _ = Real.pi ^ 4 * rs ^ 6 / (4 * (G * M) ^ 2) := by
        rw [h2]
        field_simp
        ring
    _ = Real.pi ^ 4 * G * M / (4 * g ^ 3) := by
        rw [hrs6]
        field_simp

/-- With the ADM mass of the regular branch, `T^4 = (π^4 c^2 (ω - 1) / (8 ω g^3)) r₀`: the transit
time scales as `r₀^(1/4)`. -/
theorem transit_fourth_power_omega {T rs c G ω r0 g : ℝ} (hc : c ≠ 0) (hG : 0 < G)
    (hr0 : 0 < r0) (h1 : 1 < ω) (hg : 0 < g) (hrs0 : 0 < rs)
    (hrs : rs ^ 2 = G * admMassOmega c G ω r0 / g)
    (hT : T = Real.pi * Real.sqrt (rs ^ 3 / (2 * G * admMassOmega c G ω r0))) :
    T ^ 4 = Real.pi ^ 4 * c ^ 2 * (ω - 1) / (8 * ω * g ^ 3) * r0 := by
  rw [transit_fourth_power hG (admMassOmega_pos_of_one_lt hc hG hr0 h1) hg hrs0 hrs hT]
  have hω : ω ≠ 0 := by
    have : 0 < ω := by linarith
    exact ne_of_gt this
  have hG' : G ≠ 0 := ne_of_gt hG
  have hg' : g ≠ 0 := ne_of_gt hg
  unfold admMassOmega
  field_simp
  ring

end Relativity.CataldoWormhole
