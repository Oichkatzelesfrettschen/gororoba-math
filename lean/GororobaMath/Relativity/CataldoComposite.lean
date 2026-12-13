/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.Relativity.CataldoWormhole

/-!
# Stress balance and controlled radial transit

The orthonormal entries below absorb the Einstein coupling except in the area law.
A tangential entry occurs twice. The source split specifies algebraic stress types.
The total obeys the radial Bianchi equation. Each sector can exchange momentum.
-/

@[expose] public section

namespace Relativity.CataldoWormhole

noncomputable section

/-- Energy density, radial pressure and either transverse pressure. -/
structure Stress where
  density : ℝ
  radial : ℝ
  transverse : ℝ

/-- The planar, radial electric and negative vacuum magnitudes are p, e and b. -/
def composite (p e b : ℝ) : Stress :=
  ⟨-p / 3 + e - b, -p - e + b, p / 3 + e + b⟩

/-- The two extra sectors have zero radial null contraction for all magnitudes. -/
theorem null_budget (p e b : ℝ) :
    (composite p e b).density + (composite p e b).radial = -4 * p / 3 := by
  unfold composite
  dsimp
  ring

/-- Matching all three entries determines every coefficient, including the planar one. -/
theorem throat_split (P p e b : ℝ) :
    composite p e b = ⟨-P / 3, -P, 5 * P / 6⟩ ↔
      p = P ∧ e = P / 4 ∧ b = P / 4 := by
  simp only [composite, Stress.mk.injEq]
  constructor
  · rintro ⟨h, i, j⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨by ring, by ring, by ring⟩

/-- Radial tension times κ = 8πG/c⁴ at areal radius r, in inverse square meters. -/
def tension (a r : ℝ) : ℝ := a ^ 2 / r ^ 4

/-- Each extra sector supplies half the transverse shortfall. -/
def sector (a r : ℝ) : ℝ := tension a r * r / (3 * r + a)

/-- The exterior extension agrees component by component with the static solution. -/
theorem exterior_split {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    composite (tension a r) (sector a r) (sector a r) =
      ⟨kappaRhoW3 a r, kappaPrW3 a r, kappaPtW3 a r⟩ := by
  have hd : 0 < 3 * r + a := by positivity
  simp only [composite, sector, tension, kappaRhoW3, kappaPrW3, kappaPtW3, Stress.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- The full stress cancels the radial divergence throughout the exterior. -/
theorem composite_bianchi {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    let T := composite (tension a r) (sector a r) (sector a r)
    deriv (kappaPrW3 a) r + (T.density + T.radial) * deriv (phiW3 a) r +
      2 / r * (T.radial - T.transverse) = 0 := by
  dsimp only
  rw [exterior_split ha hr, bianchi_w3 ha hr]
  dsimp only
  ring

/-- With e = b, separate conservation would require both b' = 0 and e' = -4e/r.
Their divergences sum to a strictly negative quantity even without fixing the derivative. -/
theorem exchange_required {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (d : ℝ) :
    (-d - 4 * sector a r / r) + d < 0 := by
  have h : 0 < 4 * sector a r / r := by unfold sector tension; positivity
  linarith

/-- Scalar surface integral of the pressure magnitude, in unscaled units. -/
theorem area_law {c G a : ℝ} (hc : 0 < c) (hG : 0 < G) (ha : 0 < a) :
    4 * Real.pi * a ^ 2 * (tension a a / einsteinKappa c G) = c ^ 4 / G / 2 := by
  unfold tension einsteinKappa
  have hp := Real.pi_pos
  field_simp
  ring

/-- All budgets share a sampling functional. The assumed lower bound on field
density is -B. The apparatus contributes density m and radial pressure s.
The necessary amplification bound survives arbitrary transverse cancellation. -/
theorem sampled_budget {P p gain m s B : ℝ} (hp : 0 < p)
    (hcap : gain * p / 3 ≤ B)
    (hmatch : -4 * (gain * p) / 3 + m + s ≤ -4 * P / 3) :
    (P + 3 * (m + s) / 4) / p ≤ gain ∧ P + 3 * (m + s) / 4 ≤ 3 * B := by
  exact ⟨(div_le_iff₀ hp).mpr (by linarith), by linarith⟩

/-- For fixed area and thickness, the normal response ratio Q and active mass
ratio D determine when common support mass s reverses the per-mass ranking. -/
theorem support_threshold {D Q s : ℝ} (hD : 0 < D) (hQ : 1 < Q) (hs : 0 ≤ s) :
    Q / (D + s) ≤ 1 / (1 + s) ↔ s ≤ (D - Q) / (Q - 1) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity), le_div_iff₀ (by linarith : 0 < Q - 1)]
  constructor <;> intro h <;> linarith

/-- A closure displacement x and speed v obey x'' = -(k-g)x - d v.
The attractive load gradient g reduces stiffness. -/
theorem perturbation_energy {k g d x v : ℝ} (hk : g < k) (hd : 0 ≤ d) :
    0 ≤ (k - g) * x ^ 2 + v ^ 2 ∧
    (k - g) * x * v + v * (-(k - g) * x - d * v) ≤ 0 := by
  have h := sub_pos.mpr hk
  exact ⟨by positivity, by nlinarith [mul_nonneg hd (sq_nonneg v)]⟩

/-- An inward radial path in signed proper distance crosses once at positive time. -/
theorem crossing {L v : ℝ} (hL : 0 < L) (hv : 0 < v) :
    0 < L / v ∧ ∀ t : ℝ, (L - v * t = 0 ↔ t = L / v) := by
  refine ⟨by positivity, fun t => ?_⟩
  rw [eq_div_iff hv.ne']
  constructor <;> intro h <;> linarith

/-- In the static metric a constant proper-distance speed per coordinate time
below 3c/4 gives a timelike tangent at every r ≥ a, including the throat. -/
theorem controlled_transit {a r c v : ℝ} (ha : 0 < a) (hr : a ≤ r)
    (hc : 0 < c) (hv : 0 ≤ v) (hlimit : v < 3 * c / 4) :
    -(Real.exp (phiW3 a r) * c) ^ 2 + v ^ 2 < 0 := by
  have hp : 0 < r := ha.trans_le hr
  rw [phiW3, Real.exp_log (by positivity)]
  have hl : (3 : ℝ) / 4 ≤ 3 * r / (3 * r + a) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have h : v < 3 * r / (3 * r + a) * c := by
    linarith [mul_le_mul_of_nonneg_right hl hc.le]
  nlinarith

/-- A ten-meter-per-second local crossing cannot be free fall from rest at infinity. -/
theorem slow_crossing {a : ℝ} (ha : 0 < a) :
    (10 / 299792458 : ℝ) ^ 2 < lorentzBetaSq (Real.exp (-phiW3 a a)) := by
  obtain ⟨h, h', _⟩ := freeFall_kinematics_w3 ha
  rw [h, h']
  norm_num

/-- A planar stress scaled to match the radial pressure has a nonzero residual
in the radial conservation equation. The exchange cancels it pointwise. -/
theorem planar_divergence {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    deriv (kappaPrW3 a) r +
      (kappaRhoW3 a r + kappaPrW3 a r) * deriv (phiW3 a) r +
      2 / r * (kappaPrW3 a r - tension a r / 3) = 4 * sector a r / r := by
  have ht := congrArg Stress.transverse (exterior_split ha hr)
  change tension a r / 3 + sector a r + sector a r = kappaPtW3 a r at ht
  rw [bianchi_w3 ha hr, ← ht]
  ring

/-- Under linear response the mechanical energy has a nonpositive derivative.
The positive stiffness margin excludes the zero restoring mode. -/
theorem mechanical_decay {x v : ℝ → ℝ} {k g d t : ℝ}
    (hk : g < k) (hd : 0 ≤ d)
    (hx : HasDerivAt x (v t) t)
    (hv : HasDerivAt v (-(k - g) * x t - d * v t) t) :
    deriv (fun u => (k - g) * x u ^ 2 + v u ^ 2) t ≤ 0 := by
  change deriv ((fun y => (k - g) * (x ^ 2) y) + v ^ 2) t ≤ 0
  rw [(((hx.pow 2).const_mul (k - g)).add (hv.pow 2)).deriv]
  push_cast
  nlinarith [(perturbation_energy (x := x t) (v := v t) hk hd).2]

/-- Necessary tests under a common sampling convention. A planar field with
pressure gain contributes density -gain p / 3. The other two fields cancel in
the radial null budget. The sampling bound B is an input from a state model.
The support contributes both rest energy and radial stress. -/
theorem admissibility {P p gain e b m s B k g d x v : ℝ}
    (hp : 0 < p) (hq : -B ≤ (composite (gain * p) e b).density)
    (hcancel : e = b)
    (hmatch : (composite (gain * p) e b).density + m +
      ((composite (gain * p) e b).radial + s) = -4 * P / 3)
    (hk : g < k) (hd : 0 ≤ d) :
    (P + 3 * (m + s) / 4) / p ≤ gain ∧
    P + 3 * (m + s) / 4 ≤ 3 * B ∧
    (k - g) * x * v + v * (-(k - g) * x - d * v) ≤ 0 := by
  have hnull := null_budget (gain * p) e b
  have hcap : gain * p / 3 ≤ B := by
    simp only [composite] at hq
    linarith
  obtain ⟨h₁, h₂⟩ := sampled_budget (P := P) (m := m) (s := s) hp hcap (by linarith)
  exact ⟨h₁, h₂, (perturbation_energy hk hd).2⟩

/-- The two sign changes occur in order for a finite axial vehicle.
L is the initial nose distance and D is the nose to tail length. -/
theorem body_transit {L D v : ℝ} (hL : 0 < L) (hD : 0 < D) (hv : 0 < v) :
    0 < L / v ∧ L / v < (L + D) / v ∧
    ∀ t : ℝ, (L - v * t ≤ 0 ∧ 0 ≤ L + D - v * t) ↔
      t ∈ Set.Icc (L / v) ((L + D) / v) := by
  refine ⟨div_pos hL hv, (div_lt_div_iff_of_pos_right hv).mpr (by linarith), fun t => ?_⟩
  rw [Set.mem_Icc, div_le_iff₀ hv, le_div_iff₀ hv]
  constructor <;> rintro ⟨h, i⟩ <;> constructor <;> linarith

/-- The static orthonormal radial curvature expression, in inverse length squared.
The second term survives even at zero radial speed. -/
def radialCurvature (a r : ℝ) : ℝ :=
  (1 - shapeW3 a r / r) * (phiDeriv2W3 a r + phiDerivW3 a r ^ 2) +
    (shapeW3 a r - r * shapeDerivW3 a r) * phiDerivW3 a r / (2 * r ^ 2)

/-- Evaluation of the supplied curvature formula at the regular throat. -/
theorem radial_tide {a : ℝ} (ha : 0 < a) :
    radialCurvature a a = 1 / (6 * a ^ 2) := by
  rw [radialCurvature, shapeW3_throat ha, div_self ha.ne', sub_self, zero_mul, zero_add]
  unfold shapeDerivW3 phiDerivW3
  have h : 0 < 3 * a + a := by positivity
  field_simp
  ring

/-- Linear radial deviation across a two-meter separation exceeds the specified
0.1 meter per second squared budget at a fifty-meter throat in SI units. -/
theorem radial_budget_fails :
    (1 : ℝ) / 10 < 299792458 ^ 2 * radialCurvature 50 50 * 2 := by
  rw [radial_tide (by norm_num : (0 : ℝ) < 50)]
  norm_num

/-- Each added sector has a nonzero divergence. With the prescribed profile
the vacuum divergence is q' and the electric divergence is -q' - 4q/r.
The signs follow from the logarithmic slope between -4/r and -3/r. -/
theorem sector_exchange {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    deriv (sector a) r < 0 ∧
      -deriv (sector a) r - 4 * sector a r / r < 0 := by
  have hd : 0 < 3 * r + a := by positivity
  have slope : HasDerivAt (sector a)
      (-(3 / r + 3 / (3 * r + a)) * sector a r) r := by
    have hden : HasDerivAt (fun x : ℝ => x ^ 3 * (3 * x + a))
        (3 * r ^ 2 * (3 * r + a) + r ^ 3 * 3) r := by
      simpa using! (hasDerivAt_pow 3 r).mul (((hasDerivAt_id' r).const_mul 3).add_const a)
    have h := (hasDerivAt_const r (a ^ 2)).div hden
      (by positivity : r ^ 3 * (3 * r + a) ≠ 0)
    have he : sector a = fun x => a ^ 2 / (x ^ 3 * (3 * x + a)) := by
      funext x
      by_cases hx : x = 0
      · simp [sector, tension, hx]
      by_cases hy : 3 * x + a = 0
      · simp [sector, hy]
      unfold sector tension
      field_simp
    rw [he]
    convert h using 1
    dsimp
    field_simp
    ring
  rw [slope.deriv]
  have hq : 0 < sector a r := by unfold sector tension; positivity
  have hs : 3 / (3 * r + a) < 1 / r := by
    rw [div_lt_div_iff₀ hd hr]
    linarith
  constructor
  · exact mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) hq
  · convert sub_neg.mpr (mul_lt_mul_of_pos_right hs hq) using 1
    ring

/-- Radial boosts preserve the curvature of the time-radial plane.
The two frame vectors have components (γ, γβ) and (γβ, γ).
The alternating curvature tensor transforms with the squared determinant. -/
theorem radial_boost {γ β : ℝ} (hn : γ ^ 2 * (1 - β ^ 2) = 1) (K : ℝ) :
    (γ * γ - (γ * β) * (γ * β)) ^ 2 * K = K := by
  have hd : γ * γ - (γ * β) * (γ * β) = 1 := by linarith
  rw [hd, one_pow, one_mul]

/-- Sampling the radial null contraction commutes with the split for any
real linear functional on histories. A physical inequality requires its
own admissible sampler and bound, with the same normalization throughout. -/
theorem sampled_null (W : (ℝ → ℝ) →ₗ[ℝ] ℝ) (p e b m s : ℝ → ℝ) :
    W (fun t => (composite (p t) (e t) (b t)).density +
      (composite (p t) (e t) (b t)).radial + m t + s t) =
      (-4 / 3) * W p + W m + W s := by
  have he : (fun t => (composite (p t) (e t) (b t)).density +
      (composite (p t) (e t) (b t)).radial + m t + s t) =
      ((-4 / 3 : ℝ) • p + m + s) := by
    funext t
    simp only [null_budget, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [he, map_add, map_add, map_smul, smul_eq_mul]

end
end Relativity.CataldoWormhole
