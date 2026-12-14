/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.Relativity.CataldoComposite
public import GororobaMath.Relativity.GaugeTransit

/-!
# Field-line stress and the Cataldo exterior

The orthonormal longitudinal entries absorb the flux density. The transverse
entry assumes the field-dependent worldsheet scale in arXiv:2609.33511v2,
equations (4.21)-(4.23). The local axial response uses equation (5.17) of
arXiv:2610.09847v2. The drift choice adds a constitutive assumption.
-/

@[expose] public section
namespace Relativity.FermionLift
open CataldoWormhole
noncomputable section

/-- The two transverse entries share the negative worldsheet trace. -/
def lift (e p : ℝ) : Stress := ⟨e, p, (e - p) / 2⟩

def trace4 (s : Stress) : ℝ := -s.density + s.radial + 2 * s.transverse

theorem liftedTrace (e p : ℝ) : trace4 (lift e p) = 0 := by
  simp only [trace4, lift]
  ring

/-- The zero-pin cell has the same algebraic stress type. -/
theorem cell (K E : ℝ) :
    let s := lift (K + E) (K - E)
    (s.density, s.radial, s.transverse) = GaugeTransit.response K E 0 := by
  simp only [lift, GaugeTransit.response, Prod.mk.injEq]
  exact ⟨by ring, True.intro, by ring⟩

/-- Add a radial Maxwell field and a vacuum component of density -b. -/
def total (e p m b : ℝ) : Stress :=
  ⟨e + m - b, p - m + b, (lift e p).transverse + m + b⟩

theorem budgets (e p m b : ℝ) :
    trace4 (total e p m b) = 4 * b ∧
    (total e p m b).density + (total e p m b).radial = e + p := by
  simp only [trace4, total, lift]
  constructor <;> ring

/-- The full exterior fixes both budgets even when individual sectors exchange momentum. -/
theorem exteriorFit {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (e p m b : ℝ) :
    total e p m b = ⟨kappaRhoW3 a r, kappaPrW3 a r, kappaPtW3 a r⟩ ↔
      b = sector a r ∧ e + p = -4 * tension a r / 3 ∧
      m = sector a r - tension a r / 3 - e := by
  rw [← exterior_split ha hr]
  simp only [total, lift, composite, Stress.mk.injEq]
  constructor <;> rintro ⟨h, i, j⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩

theorem vacuumRequired {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (e p m : ℝ) :
    total e p m 0 ≠ ⟨kappaRhoW3 a r, kappaPrW3 a r, kappaPtW3 a r⟩ := by
  intro h
  have hb := ((exteriorFit ha hr e p m 0).mp h).1
  have hs : 0 < sector a r := by unfold sector tension; positivity
  exact (ne_of_gt hs) hb.symm

/-- One component of the tilt in the axial gauge sector. -/
def tilt (s q h b : ℝ) : ℝ := h + 2 * s / q * b

theorem invariant {q : ℝ} (hq : q ≠ 0) (s h b z : ℝ) :
    tilt s q (h + s * z) (b - q * z / 2) = tilt s q h b := by
  unfold tilt
  field_simp
  ring

/-- A pure gauge tests one matrix entry but leaves the coefficient k free. -/
theorem closure {q : ℝ} (hq : q ≠ 0) (s P A B : ℝ) :
    s * A - q * B / 2 = P * s ↔
      ∃ k : ℝ, A = P + k ∧ B = 2 * s / q * k := by
  constructor
  · intro h
    refine ⟨A - P, by ring, ?_⟩
    field_simp
    linarith
  · rintro ⟨k, rfl, rfl⟩
    field_simp
    ring

/-- In the drift prescription the pressure drops out of the diagonal split. -/
theorem driftSplit (e p P : ℝ) : (p - P) - (-e - P) = e + p := by ring

/-- The angular force amplitude fixes the Hall current away from the poles. -/
theorem hall {q sinθ : ℝ} (hq : q ≠ 0) (hs : sinθ ≠ 0) (Y F J : ℝ) :
    q * sinθ * J / 2 = Y * F ↔ J = 2 * Y * F / (q * sinθ) := by
  field_simp

/-- The two null budgets on the Ellis profile impose a positive lower
bound on the Ricci-squared coefficient in throat-radius units.
The hypotheses supply the center value and twice the line integral over π. -/
theorem ricciFloor (x y : ℝ) (center : 0 ≤ -2 - 8 * x)
    (line : 0 ≤ -2 + 5 * x + 3 * y) : 13 / 12 ≤ y := by
  linarith

/-- A trace and a tensor slope determine the coefficients of R² and Ricci². -/
theorem responseInverse (x y s t : ℝ) :
    s = 6 * x + 2 * y ∧ t = -y ↔ x = (s + 2 * t) / 6 ∧ y = -t := by
  constructor <;> rintro ⟨h, i⟩ <;> constructor <;> linarith

/-- In natural units Q counts flux quanta, G is the squared gauge coupling,
and a is the sphere radius. Equations (2.2), (3.4), (4.12) and (4.23) of
arXiv:2609.33511v2 give the assumed leading coefficients at the center. -/
theorem commonFlux {Q G a : ℝ} (hq : 0 < Q) (hg : 0 < G) (ha : 0 < a) :
    3 * (Q / (96 * Real.pi ^ 2 * a ^ 4)) =
      G / (4 * Real.pi ^ 2 * Q) * (Q ^ 2 / (8 * G * a ^ 4)) := by
  have hp := Real.pi_pos
  field_simp
  ring

/-- Transplant only the leading central ratios. The two geometries have
different field equations. A positive target forces order-one backreaction. -/
theorem centerTransfer {P : ℝ} (hp : 0 < P) (A m b α : ℝ) :
    total (-2 * A) (-4 * A) m b = ⟨-P / 3, -P, 5 * P / 6⟩ ∧
      3 * A = α * m ↔
    A = 2 * P / 9 ∧ m = 13 * P / 36 ∧ b = P / 4 ∧ α = 24 / 13 := by
  simp only [total, lift, Stress.mk.injEq]
  constructor
  · rintro ⟨⟨h, i, j⟩, k⟩
    have hm : m = 13 * P / 36 := by linarith
    refine ⟨by linarith, hm, by linarith, ?_⟩
    rw [hm] at k
    apply mul_right_cancel₀ hp.ne'
    linarith
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨⟨by ring, by ring, by ring⟩, by ring⟩

/-- A stationary homogeneous state on the same conformal cylinder has
energy at least the vacuum value if its flat energy obeys the cylinder
ground bound. The trace fixes p = e - 2A. Both are input assumptions.
A bound on total energy alone gives no such pointwise inequality. -/
theorem cylinderFloor {P A e m b α : ℝ} (hp : 0 < P)
    (ground : -2 * A ≤ e) (hm : 0 ≤ m) (flux : 3 * A = α * m)
    (fit : total e (e - 2 * A) m b = ⟨-P / 3, -P, 5 * P / 6⟩) :
    24 / 13 ≤ α := by
  simp only [total, lift, Stress.mk.injEq] at fit
  obtain ⟨i, j, k⟩ := fit
  have ha : 2 * P / 9 ≤ A := by linarith
  have pos : 0 < m := by
    rcases hm.eq_or_lt with h | h
    · rw [← h, mul_zero] at flux
      linarith
    · exact h
  apply le_of_mul_le_mul_right _ pos
  linarith

end
end Relativity.FermionLift
