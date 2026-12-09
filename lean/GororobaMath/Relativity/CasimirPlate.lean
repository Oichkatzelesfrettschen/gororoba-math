/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib
public import GororobaMath.Relativity.CataldoWormholeMass

/-!
# Ideal parallel-plate Casimir stress and the Casimir amplitude of the wormhole ansatz

Convention: two ideal perfectly conducting plates at separation `a > 0`, with the reduced Planck
constant `ħ`, the speed of light `c` and Newton's constant `G` as real parameters. The energy per
unit plate area is `E(a) = -π^2 ħ c / (720 a^3)` (Brown and Maclay, *Phys. Rev.* 184, 1272, 1969),
the energy density between the plates is `ρ = E / a`, and the normal pressure is `p = -dE/da`. The
diagonal stress tensor is listed in the slots (energy density, normal pressure, parallel pressure,
parallel pressure), with the parallel pressure `p_∥ = -ρ`. The Einstein coupling is
`κ = 8 π G / c^4` (`Relativity.CataldoWormhole.einsteinKappa`) and the squared Planck length is
`l_P^2 = ħ G / c^3`.

Scope: exact identities of the ideal plate formula and of its amplitude substituted into the
`κ ρ = A / r^4` ansatz of `GororobaMath.Relativity.CataldoWormholeMass`. Finite conductivity,
temperature, plate geometry beyond the ideal infinite plates and the derivation of `E(a)` from the
quantized field lie outside it.

Key theorems:

* `energyPerArea_hasDerivAt` and `normalPressure_eq_neg_deriv`: `-dE/da = -π^2 ħ c / (240 a^4)`.
* `normalPressure_eq_three_mul_density`, `stress_trace_eq_zero` and `stressDiag_eq_smul`: `p = 3 ρ`,
  the trace `-ρ + p + 2 p_∥` vanishes, and the tensor is `ρ · diag(1, 3, -1, -1)`.
* `casimirAmplitude_eq` and `kappa_mul_density`: `κ (-π^2 ħ c / 720) = -π^3 l_P^2 / 90`, and
  `κ ρ(a) = A_Cas / a^4`.
* `amplitudeRatio_eq_garattiniLambda`: for the traversable amplitude `A = -r₀^2 / ω` with `ω ≠ 0`,
  `l_P ≠ 0` and `c ≠ 0`,
  `A / A_Cas = 90 r₀^2 / (ω π^3 l_P^2)`, the ratio `Relativity.CataldoWormhole.garattiniLambda`.
* `densityMatch_iff`: at `ω = 3` the plate density magnitude meets the throat density,
  `κ |ρ(a)| = r₀^2 / (3 r₀^4)`, exactly when `a^4 = (π^3 / 30) l_P^2 r₀^2`.
* `densityMatch_iff_garattiniLambda`: for `ω > 0`, `κ |ρ(a)| = r₀^2 / (ω r₀^4)` exactly when
  `(r₀ / a)^4 = Λ`.
* `garattiniLambda_eq_areaCount`: for `ω ≠ 0` and `l_P ≠ 0`,
  `Λ = (90 / (ω π^4)) · (4 π r₀^2 / (4 l_P^2))`, the throat area in units of `4 l_P^2` times
  `90 / (ω π^4)`.
* `garattiniLambda_mul_lPsq`: `Λ l_P^2 = (90 / (ω π^3)) r₀^2`, an identity of the definition of `Λ`.
  If a model sets a species count `N = Λ` and takes the cutoff area to be `N l_P^2`, that area
  equals `(90 / (ω π^3)) r₀^2`; the theorem contains neither premise.
-/

@[expose] public section

namespace Relativity.CasimirPlate

open Relativity.CataldoWormhole

/-- Casimir energy per unit plate area `E(a) = -π^2 ħ c / (720 a^3)`. -/
noncomputable def energyPerArea (hbar c a : ℝ) : ℝ :=
  -(Real.pi ^ 2 * hbar * c) / (720 * a ^ 3)

/-- Energy density between the plates `ρ(a) = E(a) / a`. -/
noncomputable def density (hbar c a : ℝ) : ℝ :=
  energyPerArea hbar c a / a

/-- Normal pressure `p(a) = -π^2 ħ c / (240 a^4)`, which `energyPerArea_hasDerivAt` identifies with
`-dE/da`. -/
noncomputable def normalPressure (hbar c a : ℝ) : ℝ :=
  -(Real.pi ^ 2 * hbar * c) / (240 * a ^ 4)

/-- Pressure parallel to the plates, `p_∥ = -ρ`. -/
noncomputable def parallelPressure (hbar c a : ℝ) : ℝ :=
  -density hbar c a

/-- Diagonal of the plate stress tensor in the slots (energy density, normal, parallel,
parallel). -/
noncomputable def stressDiag (hbar c a : ℝ) : Fin 4 → ℝ :=
  ![density hbar c a, normalPressure hbar c a, parallelPressure hbar c a,
    parallelPressure hbar c a]

/-- Squared Planck length `l_P^2 = ħ G / c^3`. -/
noncomputable def planckLengthSq (hbar c G : ℝ) : ℝ :=
  hbar * G / c ^ 3

/-- Casimir amplitude of the ansatz `κ ρ = A / r^4`: `A_Cas = κ · (-π^2 ħ c / 720)`. -/
noncomputable def casimirAmplitude (hbar c G : ℝ) : ℝ :=
  einsteinKappa c G * (-(Real.pi ^ 2 * hbar * c) / 720)

/-- The normal pressure is minus the derivative of the energy per area. -/
theorem energyPerArea_hasDerivAt (hbar c : ℝ) {a : ℝ} (ha : a ≠ 0) :
    HasDerivAt (energyPerArea hbar c) (-normalPressure hbar c a) a := by
  have h := ((hasDerivAt_pow 3 a).inv (pow_ne_zero 3 ha)).const_mul
    (-(Real.pi ^ 2 * hbar * c) / 720)
  have hf : energyPerArea hbar c = fun x => -(Real.pi ^ 2 * hbar * c) / 720 * (x ^ 3)⁻¹ := by
    funext x
    unfold energyPerArea
    ring
  rw [hf]
  convert h using 1
  unfold normalPressure
  field_simp
  ring

/-- `p(a) = -dE/da` stated through `deriv`. -/
theorem normalPressure_eq_neg_deriv (hbar c : ℝ) {a : ℝ} (ha : a ≠ 0) :
    normalPressure hbar c a = -deriv (energyPerArea hbar c) a := by
  rw [(energyPerArea_hasDerivAt hbar c ha).deriv, neg_neg]

/-- Closed form of the energy density, `ρ(a) = -π^2 ħ c / (720 a^4)`. -/
theorem density_eq (hbar c : ℝ) {a : ℝ} (ha : a ≠ 0) :
    density hbar c a = -(Real.pi ^ 2 * hbar * c) / (720 * a ^ 4) := by
  unfold density energyPerArea
  field_simp

/-- The normal pressure is three times the energy density. -/
theorem normalPressure_eq_three_mul_density (hbar c : ℝ) {a : ℝ} (ha : a ≠ 0) :
    normalPressure hbar c a = 3 * density hbar c a := by
  rw [density_eq hbar c ha]
  unfold normalPressure
  field_simp
  ring

/-- The trace `-ρ + p + 2 p_∥` of the plate stress tensor vanishes. -/
theorem stress_trace_eq_zero (hbar c : ℝ) {a : ℝ} (ha : a ≠ 0) :
    -density hbar c a + normalPressure hbar c a + 2 * parallelPressure hbar c a = 0 := by
  rw [normalPressure_eq_three_mul_density hbar c ha]
  unfold parallelPressure
  ring

/-- The plate stress tensor is `ρ · diag(1, 3, -1, -1)`. -/
theorem stressDiag_eq_smul (hbar c : ℝ) {a : ℝ} (ha : a ≠ 0) :
    stressDiag hbar c a = density hbar c a • ![1, 3, -1, -1] := by
  funext i
  fin_cases i <;>
    simp [stressDiag, parallelPressure, normalPressure_eq_three_mul_density hbar c ha, mul_comm]

/-- The Casimir amplitude in Planck units: `κ (-π^2 ħ c / 720) = -π^3 l_P^2 / 90`. -/
theorem casimirAmplitude_eq (hbar G : ℝ) {c : ℝ} (hc : c ≠ 0) :
    casimirAmplitude hbar c G = -(Real.pi ^ 3 * planckLengthSq hbar c G) / 90 := by
  unfold casimirAmplitude einsteinKappa planckLengthSq
  field_simp
  ring

/-- The plate density obeys the ansatz `κ ρ(a) = A_Cas / a^4`. -/
theorem kappa_mul_density (hbar c G : ℝ) {a : ℝ} (ha : a ≠ 0) :
    einsteinKappa c G * density hbar c a = casimirAmplitude hbar c G / a ^ 4 := by
  rw [density_eq hbar c ha]
  unfold casimirAmplitude
  field_simp

/-- For the traversable amplitude `A = -r₀^2 / ω` with `ω ≠ 0`, and `l_P^2 = ħ G / c^3` with
`l_P ≠ 0`, the ratio `A / A_Cas` is
Garattini's `Λ = 90 r₀^2 / (ω π^3 l_P^2)`. -/
theorem amplitudeRatio_eq_garattiniLambda (hbar G ω r0 lP : ℝ) {c : ℝ} (hc : c ≠ 0) (hω : ω ≠ 0)
    (hlP0 : lP ≠ 0) (hlP : lP ^ 2 = planckLengthSq hbar c G) :
    (-(r0 ^ 2) / ω) / casimirAmplitude hbar c G = garattiniLambda ω r0 lP := by
  have hπ := Real.pi_ne_zero
  rw [casimirAmplitude_eq hbar G hc, ← hlP]
  unfold garattiniLambda
  field_simp

/-- Density matching at `ω = 3`: the Einstein coupling times the plate density magnitude,
`κ |ρ(a)|`, equals the throat value `r₀^2 / (3 r₀^4)` exactly when
`a^4 = (π^3 / 30) l_P^2 r₀^2`. -/
theorem densityMatch_iff (G : ℝ) {hbar c a r0 : ℝ} (hhbar : 0 < hbar) (hc : 0 < c) (ha : 0 < a)
    (hr0 : r0 ≠ 0) :
    einsteinKappa c G * |density hbar c a| = r0 ^ 2 / (3 * r0 ^ 4) ↔
      a ^ 4 = Real.pi ^ 3 / 30 * planckLengthSq hbar c G * r0 ^ 2 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hneg : density hbar c a < 0 := by
    rw [density_eq hbar c ha.ne']
    apply div_neg_of_neg_of_pos
    · have : 0 < Real.pi ^ 2 * hbar * c := by positivity
      linarith
    · positivity
  have key : einsteinKappa c G * |density hbar c a| =
      Real.pi ^ 3 * planckLengthSq hbar c G / (90 * a ^ 4) := by
    rw [abs_of_neg hneg, density_eq hbar c ha.ne']
    unfold einsteinKappa planckLengthSq
    field_simp
    ring
  rw [key, div_eq_div_iff (by positivity) (by positivity)]
  constructor
  · intro h
    apply mul_left_cancel₀ (show (90 * r0 ^ 2 : ℝ) ≠ 0 by positivity)
    linear_combination -h
  · intro h
    rw [h]
    ring

/-- Density matching for a general `ω > 0`: `κ |ρ(a)| = r₀^2 / (ω r₀^4)` exactly when
`(r₀ / a)^4 = Λ`, Garattini's ratio `Relativity.CataldoWormhole.garattiniLambda`. -/
theorem densityMatch_iff_garattiniLambda (G : ℝ) {hbar c ω a r0 lP : ℝ} (hhbar : 0 < hbar)
    (hc : 0 < c) (hω : 0 < ω) (ha : 0 < a) (hr0 : 0 < r0) (hlP0 : lP ≠ 0)
    (hlP : lP ^ 2 = planckLengthSq hbar c G) :
    einsteinKappa c G * |density hbar c a| = r0 ^ 2 / (ω * r0 ^ 4) ↔
      (r0 / a) ^ 4 = garattiniLambda ω r0 lP := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hneg : density hbar c a < 0 := by
    rw [density_eq hbar c ha.ne']
    apply div_neg_of_neg_of_pos
    · have : 0 < Real.pi ^ 2 * hbar * c := by positivity
      linarith
    · positivity
  have key : einsteinKappa c G * |density hbar c a| = Real.pi ^ 3 * lP ^ 2 / (90 * a ^ 4) := by
    rw [abs_of_neg hneg, density_eq hbar c ha.ne', hlP]
    unfold einsteinKappa planckLengthSq
    field_simp
    ring
  have hl2 : 0 < lP ^ 2 := by positivity
  unfold garattiniLambda
  rw [key, div_pow, div_eq_div_iff (by positivity) (by positivity),
    div_eq_div_iff (by positivity) (by positivity)]
  constructor <;> intro h <;> linear_combination h

/-- Garattini's ratio as an area count, for `ω ≠ 0` and `l_P ≠ 0`:
`Λ = (90 / (ω π^4)) · (4 π r₀^2 / (4 l_P^2))`. -/
theorem garattiniLambda_eq_areaCount (r0 : ℝ) {ω lP : ℝ} (hω : ω ≠ 0) (hlP : lP ≠ 0) :
    garattiniLambda ω r0 lP =
      90 / (ω * Real.pi ^ 4) * (4 * Real.pi * r0 ^ 2 / (4 * lP ^ 2)) := by
  have hπ := Real.pi_ne_zero
  unfold garattiniLambda
  field_simp

/-- `Λ l_P^2 = (90 / (ω π^3)) r₀^2`, an identity of the definition of `Λ`. If a model sets a
species count `N = Λ` and takes the cutoff area to be `N l_P^2`, that area equals
`(90 / (ω π^3)) r₀^2`; neither premise is part of the theorem. -/
theorem garattiniLambda_mul_lPsq {ω r0 lP : ℝ} (hω : ω ≠ 0) (hlP : lP ≠ 0) :
    garattiniLambda ω r0 lP * lP ^ 2 = 90 / (ω * Real.pi ^ 3) * r0 ^ 2 := by
  have hπ := Real.pi_ne_zero
  unfold garattiniLambda
  field_simp

end Relativity.CasimirPlate
