/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.Relativity.CataldoComposite
public import GororobaMath.Relativity.GaugeTransit

/-!
# Proper radial tides and the stress required at a critical sphere

The proper coordinate satisfies r′² = 1 − b/r. A regular turning point
inherits r″ by continuity from nearby moving points. The radial and
transverse entries below use R₀ᵢ₀ᵢ in the radial observer frame.
The finite separation estimate integrates local curvature bounds along
a segment. It leaves the material constitutive law open.
-/

@[expose] public section

open Filter Topology
namespace Relativity.CataldoWormhole
noncomputable section

def acceleration (a r : ℝ) := (shapeW3 a r - r * shapeDerivW3 a r) / (2 * r ^ 2)

theorem proper_acceleration {a x : ℝ} {r : ℝ → ℝ} (hr : 0 < r x)
    (hc : ContinuousAt (deriv (deriv r)) x)
    (reg : ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ r t ∧ DifferentiableAt ℝ (deriv r) t)
    (speed : ∀ᶠ t in 𝓝 x, deriv r t ^ 2 = 1 - shapeW3 a (r t) / r t)
    (moving : ∃ᶠ t in 𝓝 x, deriv r t ≠ 0) :
    deriv (deriv r) x = acceleration a (r x) := by
  have d := reg.self_of_nhds.1
  have ev : ∃ᶠ t in 𝓝 x, deriv (deriv r) t = acceleration a (r t) := by
    apply (moving.and_eventually ((eventually_eventually_nhds.mpr speed).and
      ((d.continuousAt.eventually_ne hr.ne').and reg))).mono
    rintro t ⟨ht, he, hn, h⟩
    have dr := h.1.hasDerivAt
    have dv := h.2.hasDerivAt
    have df := (((shapeW3_hasDerivAt (r0 := a) hn).comp t dr).div dr hn).const_sub 1
    have eq := (dv.pow 2).unique (df.congr_of_eventuallyEq he)
    simp only [Function.comp_apply] at eq
    unfold acceleration
    field_simp at eq ⊢
    apply mul_right_cancel₀ ht
    linear_combination eq
  have c : ContinuousAt (fun t => acceleration a (r t)) x := by
    have h := d.continuousAt
    unfold acceleration shapeW3 shapeDerivW3
    fun_prop (disch := positivity)
  by_contra hne
  exact ev (((hc.sub c).eventually_ne (sub_ne_zero.mpr hne)).mono
    fun t ht he => ht (sub_eq_zero.mpr he))

theorem proper_lapse {a x : ℝ} {r : ℝ → ℝ} (ha : 0 < a) (hr : 0 < r x)
    (dr : DifferentiableAt ℝ r x)
    (dv : HasDerivAt (deriv r) (acceleration a (r x)) x)
    (speed : deriv r x ^ 2 = 1 - shapeW3 a (r x) / r x) :
    HasDerivAt (fun t => phiDerivW3 a (r t) * deriv r t)
      (radialCurvature a (r x) - (phiDerivW3 a (r x) * deriv r x) ^ 2) x := by
  have h := ((phiDerivW3_hasDerivAt ha hr).comp x dr.hasDerivAt).mul dv
  convert h using 1 <;> try rfl
  simp only [Function.comp_apply, radialCurvature, acceleration, ← speed]
  ring

theorem radial_formula {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    radialCurvature a r = a * (a^2 + 7*a*r - 6*r^2) / (3*r^4*(a+3*r)) := by
  unfold radialCurvature shapeW3 shapeDerivW3 phiDerivW3 phiDeriv2W3
  rw [add_comm a (3*r)]
  have h : 0 < 3*r+a := by positivity
  field_simp
  ring

theorem radial_envelope {a r : ℝ} (ha : 0 < a) (hr : a ≤ r) :
    |radialCurvature a r| ≤ 1 / (6*a^2) := by
  have hp := ha.trans_le hr
  rw [radial_formula ha hp, abs_le]
  obtain ⟨t, ht, rfl⟩ := exists_nonneg_add_of_le hr
  constructor
  · rw [neg_div', div_le_div_iff₀ (by positivity) (by positivity), ← sub_nonneg]
    ring_nf
    positivity
  · rw [div_le_div_iff₀ (by positivity) (by positivity), ← sub_nonneg]
    ring_nf
    positivity

def transverse (a r γ β : ℝ) :=
  γ ^ 2 * ((1 - shapeW3 a r / r) * phiDerivW3 a r / r - β ^ 2 * acceleration a r / r)

theorem transverse_formula {a r γ β : ℝ} (ha : 0 < a) (hr : 0 < r)
    (boost : γ ^ 2 * (1 - β ^ 2) = 1) :
    transverse a r γ β = a * (r - (2*γ ^ 2 - 1)*a) / (3*r^4) := by
  unfold transverse
  rw [mul_sub, ← mul_div_assoc, ← mul_div_assoc, ← mul_assoc (γ ^ 2) (β ^ 2),
    show γ ^ 2 * β ^ 2 = γ ^ 2 - 1 by linarith]
  unfold acceleration shapeW3 shapeDerivW3 phiDerivW3
  have h : 0 < 3*r+a := by positivity
  field_simp
  ring

def envelope (a γ : ℝ) := max (1 / (6*a^2)) (2 * (γ ^ 2 - 1) / (3*a^2))

theorem transverse_envelope {a r γ β : ℝ} (ha : 0 < a) (hr : a ≤ r)
    (boost : γ ^ 2 * (1 - β ^ 2) = 1) : |transverse a r γ β| ≤ envelope a γ := by
  have hp := ha.trans_le hr
  have hg : 0 ≤ γ ^ 2 - 1 := by nlinarith [sq_nonneg (γ*β)]
  rw [transverse_formula ha hp boost, abs_le]
  constructor
  · apply le_trans (neg_le_neg (le_max_right _ _))
    rw [neg_div', div_le_div_iff₀ (by positivity) (by positivity)]
    have hpow := pow_le_pow_left₀ ha.le hr 4
    nlinarith only [mul_nonneg (sub_nonneg.mpr hpow) hg,
      mul_nonneg (pow_nonneg ha.le 3) (sub_nonneg.mpr hr)]
  · apply le_trans _ (le_max_left _ _)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    obtain ⟨t, ht, rfl⟩ := exists_nonneg_add_of_le hr
    have z := mul_nonneg (pow_nonneg ha.le 4) hg
    nlinarith only [z, pow_nonneg ha.le 4, mul_nonneg (pow_nonneg ha.le 3) ht,
      sq_nonneg (a*t), mul_nonneg ha.le (pow_nonneg ht 3), pow_nonneg ht 4]

theorem tidal_bound {a r γ β : ℝ} (ha : 0 < a) (hr : a ≤ r)
    (boost : γ ^ 2 * (1 - β ^ 2) = 1) (x y z : ℝ) :
    (radialCurvature a r * x)^2 + (transverse a r γ β * y)^2 +
      (transverse a r γ β * z)^2 ≤ envelope a γ ^ 2 * (x^2 + y^2 + z^2) := by
  have bound {K : ℝ} (h : |K| ≤ envelope a γ) (u : ℝ) :
      (K*u)^2 ≤ envelope a γ ^ 2 * u^2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr (h.trans (le_abs_self _))) (sq_nonneg _)
  have b := transverse_envelope ha hr boost
  rw [mul_add, mul_add]
  exact add_le_add (add_le_add (bound ((radial_envelope ha hr).trans (le_max_left _ _)) x)
    (bound b y)) (bound b z)

theorem throat_maximum {a γ β : ℝ} (ha : 0 < a) (boost : γ ^ 2 * (1 - β ^ 2) = 1) :
    max |radialCurvature a a| |transverse a a γ β| = envelope a γ := by
  have hg : 0 ≤ γ ^ 2 - 1 := by nlinarith [sq_nonneg (γ*β)]
  rw [radial_tide ha, transverse_formula ha ha boost, abs_of_pos (by positivity),
    show a * (a - (2*γ ^ 2 - 1)*a) / (3*a^4) = -(2*(γ ^ 2 - 1)/(3*a^2)) by field_simp; ring,
    abs_neg, abs_of_nonneg (by positivity)]
  rfl


theorem radial_dominates {a γ : ℝ} (ha : 0 < a) :
    envelope a γ = 1 / (6*a^2) ↔ γ^2 ≤ 5 / 4 := by
  rw [envelope, max_eq_left_iff, div_le_div_iff₀ (by positivity) (by positivity)]
  constructor
  · intro h
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos ha)
    linarith
  · intro h
    nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg a)]

theorem segment_bound {a L γ β : ℝ} (ha : 0 < a) (hl : 0 ≤ L)
    (boost : γ ^ 2 * (1 - β ^ 2) = 1) {r : ℝ → ℝ}
    (hr : ∀ s ∈ Set.Icc 0 L, a ≤ r s)
    (f : ℝ → ℝ) (hf : IntervalIntegrable f MeasureTheory.volume 0 L) (entry : ∀ s ∈ Set.Icc 0 L,
      f s = radialCurvature a (r s) ∨ f s = transverse a (r s) γ β) :
    |∫ s in (0 : ℝ)..L, f s| ≤ envelope a γ * L := by
  have boundNorm :=
    intervalIntegral.abs_integral_le_integral_abs (μ := MeasureTheory.volume) (f := f) hl
  apply boundNorm.trans
  have h := intervalIntegral.integral_mono_on hl hf.abs
    (intervalIntegrable_const (c := envelope a γ)) (fun t ht => by
      rcases entry t ht with e | e
      · rw [e]
        exact (radial_envelope ha (hr t ht)).trans (le_max_left _ _)
      · rw [e]
        exact transverse_envelope ha (hr t ht) boost)
  simpa [mul_comm] using h

theorem electric_flux_failure {a r s : ℝ} (ha : 0 < a) (hr : 0 < r) (hs : r < s) :
    r^4 * sector a r < s^4 * sector a s := by
  have pos := hr.trans hs
  have h (x : ℝ) (hx : 0 < x) :
      x^4 * sector a x = a^2 * x / (3*x+a) := by
    unfold sector tension
    field_simp
  rw [h r hr, h s pos, div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_pos (pow_pos ha 3) (sub_pos.mpr hs)]

/-- A nonnegative apparatus null load increases the minimum sampling
budget. The bound concerns the planar component in Einstein units. -/
theorem reject_sample {P p gain m s B : ℝ} (hload : 0 ≤ m + s)
    (low : 3 * B < P) (cap : gain * p / 3 ≤ B) :
    -4 * (gain * p) / 3 + m + s > -4 * P / 3 := by
  by_contra! h
  linarith

/-- A positive definite two-mode elastic energy requires the squared
cross response to stay below the product of the diagonal stiffnesses. -/
theorem coupled_modes {K B g : ℝ} (hk : 0 < K) :
    (∀ x y : ℝ, x ≠ 0 ∨ y ≠ 0 → 0 < K*x^2 + 2*g*x*y + B*y^2) ↔ g^2 < K*B := by
  constructor
  · intro h
    have e := h (-g) K (.inr hk.ne')
    apply lt_of_mul_lt_mul_left _ hk.le
    linarith
  · intro h x y hxy
    by_cases hy : y = 0
    · rw [hy]
      simpa using mul_pos hk (sq_pos_of_ne_zero (hxy.resolve_right (not_not.mpr hy)))
    apply pos_of_mul_pos_right _ hk.le
    linarith only [sq_nonneg (K*x+g*y),
      mul_pos (sub_pos.mpr h) (sq_pos_of_ne_zero hy)]

/-- The prescribed electric stress determines a radial gauge coupling
at fixed nonzero displacement charge. This reconstructs a background
profile. A dynamical field must still generate that profile. -/
def dielectric (a q r : ℝ) := q^2 * (3 + a / r) / (2*a^2)

theorem electric_profile {a q r : ℝ} (ha : 0 < a) (hr : 0 < r) (Z : ℝ) :
    2 * Z * r^4 * sector a r = q^2 ↔ Z = dielectric a q r := by
  have hd : 0 < 3*r+a := by positivity
  have h : 2 * dielectric a q r * r^4 * sector a r = q^2 := by
    unfold dielectric sector tension
    field_simp
  constructor
  · intro e
    have hp : 0 < sector a r := by unfold sector tension; positivity
    apply mul_right_cancel₀ (show 2*r^4*sector a r ≠ 0 by positivity)
    linarith
  · rintro rfl
    exact h

theorem sector_transfer {a r q : ℝ} (ha : 0 < a) (hr : 0 < r) (hq : q ≠ 0) :
    0 < dielectric a q r ∧
    (-deriv (sector a) r - 4 * sector a r / r) =
      sector a r * deriv (dielectric a q) r / dielectric a q r ∧
    4 * sector a r / r + (-deriv (sector a) r - 4 * sector a r / r) +
      deriv (sector a) r = 0 := by
  have dz : HasDerivAt (dielectric a q) (-(q^2)/(2*a*r^2)) r := by
    have d := ((((hasDerivAt_const r a).div (hasDerivAt_id' r) hr.ne').const_add 3).const_mul
      (q^2)).div_const (2*a^2)
    convert d using 1 <;> try rfl
    field_simp
    ring
  have ds : HasDerivAt (sector a)
      (-(3 / r + 3 / (3*r+a)) * sector a r) r := by
    have d := (((hasDerivAt_const r (a^2)).div (hasDerivAt_pow 4 r)
      (by positivity)).mul (hasDerivAt_id' r)).div
        (((hasDerivAt_id' r).const_mul 3).add_const a) (by positivity)
    convert d using 1 <;> try rfl
    simp only [Pi.div_apply, Pi.mul_apply]
    unfold sector tension
    have hp : 0 < 3*r+a := by positivity
    field_simp
    ring
  rw [dz.deriv, ds.deriv]
  unfold dielectric
  refine ⟨by positivity, ?_, by ring⟩
  have hp : 0 < 3*r+a := by positivity
  field_simp
  ring

def scalarPotential (a r : ℝ) := tension a r / 3 - sector a r

theorem reconstructed_source {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (s V E : ℝ) :
    (s + V + E = kappaRhoW3 a r ∧ s - V - E = kappaPrW3 a r ∧
      -s - V + E = kappaPtW3 a r) ↔
    s = -2 * tension a r / 3 ∧ V = scalarPotential a r ∧ E = sector a r := by
  rw [Relativity.GaugeTransit.fieldInversion]
  have h := exterior_split ha hr
  simp only [composite, Stress.mk.injEq] at h
  unfold scalarPotential
  obtain ⟨e, p, t⟩ := h
  constructor <;> rintro ⟨x, y, z⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩

theorem canonical_exclusion {a r : ℝ} (ha : 0 < a) (hr : 0 < r) {s : ℝ}
    (hs : 0 ≤ s) (V E : ℝ) :
    ¬ (s + V + E = kappaRhoW3 a r ∧ s - V - E = kappaPrW3 a r ∧
      -s - V + E = kappaPtW3 a r) := by
  intro matchStress
  have hp : 0 < tension a r := by unfold tension; positivity
  linarith [((reconstructed_source ha hr s V E).mp matchStress).1]

/-- With a negative kinetic sign, the scalar gradient obeys
r²φ′ = constant in proper distance. Multiplying the scalar equation
by φ′ leaves the lapse term and two derivatives along the radius.
The equality below gives their coefficient of dr/dℓ. -/
theorem scalar_balance {a r q : ℝ} (ha : 0 < a) (hr : 0 < r) (hq : q ≠ 0) :
    (4 * tension a r / 3) * phiDerivW3 a r + deriv (scalarPotential a) r -
      sector a r * deriv (dielectric a q) r / dielectric a q r = 0 := by
  have dp : HasDerivAt (tension a) (-(4 * tension a r) / r) r := by
    have d := (hasDerivAt_const r (a^2)).div (hasDerivAt_pow 4 r) (by positivity)
    convert d using 1 <;> try rfl
    unfold tension
    field_simp
    ring
  have de : DifferentiableAt ℝ (sector a) r := by
    unfold sector tension
    fun_prop (disch := positivity)
  have dv := (dp.div_const 3).sub de.hasDerivAt
  have val : deriv (scalarPotential a) r =
      -(4 * tension a r) / r / 3 - deriv (sector a) r := dv.deriv
  rw [val, ← (sector_transfer ha hr hq).2.1]
  unfold phiDerivW3 sector
  have hd : 0 < 3*r+a := by positivity
  field_simp
  ring

end
end Relativity.CataldoWormhole
