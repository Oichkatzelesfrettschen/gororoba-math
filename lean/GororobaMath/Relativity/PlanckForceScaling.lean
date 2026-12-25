/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# The force scale `c ^ 4 / G`

Identities between positive real parameters. `h` stands for the reduced Planck constant.
They are algebra on the definitions below: none asserts that a force of this size acts,
or that an interaction has a given coupling at the Planck length.
-/

@[expose] public section

namespace Relativity.PlanckForceScaling

noncomputable section

/-- The force scale built from the speed `c` and the gravitational constant `G`. -/
def force (c G : ℝ) : ℝ := c ^ 4 / G

/-- The Planck mass. -/
def mass (h c G : ℝ) : ℝ := √(h * c / G)

/-- The Planck length. -/
def length (h c G : ℝ) : ℝ := √(h * G / c ^ 3)

variable {h c G : ℝ}

theorem mass_pos (hh : 0 < h) (hc : 0 < c) (hG : 0 < G) : 0 < mass h c G := by
  unfold mass; positivity

theorem length_pos (hh : 0 < h) (hc : 0 < c) (hG : 0 < G) : 0 < length h c G := by
  unfold length; positivity

theorem mass_sq (hh : 0 < h) (hc : 0 < c) (hG : 0 < G) : mass h c G ^ 2 = h * c / G :=
  Real.sq_sqrt (by positivity)

theorem length_sq (hh : 0 < h) (hc : 0 < c) (hG : 0 < G) :
    length h c G ^ 2 = h * G / c ^ 3 :=
  Real.sq_sqrt (by positivity)

/-- The Planck mass is `c ^ 2 / G` times the Planck length. -/
theorem mass_eq (hh : 0 < h) (hc : 0 < c) (hG : 0 < G) :
    mass h c G = c ^ 2 / G * length h c G := by
  have hl := length_pos hh hc hG
  refine (sq_eq_sq₀ (mass_pos hh hc hG).le (by positivity)).mp ?_
  rw [mul_pow, mass_sq hh hc hG, length_sq hh hc hG]
  field_simp

/-- Planck energy over Planck length is the force scale for every positive value of `h`. -/
theorem energy_div_length (hh : 0 < h) (hc : 0 < c) (hG : 0 < G) :
    mass h c G * c ^ 2 / length h c G = force c G := by
  have hl := length_pos hh hc hG
  rw [mass_eq hh hc hG, force]
  field_simp

/-- The value of the inverse-square law `g * h * c / r ^ 2` at the Planck length is `g` times the force
scale. -/
theorem coupled_force (g : ℝ) (hh : 0 < h) (hc : 0 < c) (hG : 0 < G) :
    g * h * c / length h c G ^ 2 = g * force c G := by
  rw [length_sq hh hc hG, force]
  field_simp

/-- It equals the force scale exactly at unit coupling. -/
theorem coupled_force_eq_iff (g : ℝ) (hh : 0 < h) (hc : 0 < c) (hG : 0 < G) :
    g * h * c / length h c G ^ 2 = force c G ↔ g = 1 := by
  have hf : force c G ≠ 0 := by unfold force; positivity
  rw [coupled_force g hh hc hG]
  exact ⟨fun e => mul_right_cancel₀ hf (by rw [e, one_mul]), fun e => by rw [e, one_mul]⟩

/-- Newtonian attraction of two masses `m` at the Planck length is the force scale exactly
at the Planck mass. -/
theorem newton_eq_iff {m : ℝ} (hm : 0 < m) (hh : 0 < h) (hc : 0 < c) (hG : 0 < G) :
    G * m ^ 2 / length h c G ^ 2 = force c G ↔ m = mass h c G := by
  rw [← sq_eq_sq₀ hm.le (mass_pos hh hc hG).le, mass_sq hh hc hG, length_sq hh hc hG, force]
  constructor
  · intro e; field_simp at e ⊢; linarith
  · intro e; rw [e]; field_simp

/-- The localization energy `h ^ 2 / (2 m L ^ 2)` per Planck length `L` is half the force scale
exactly at the Planck mass. -/
theorem localization_eq_iff {m : ℝ} (hm : 0 < m) (hh : 0 < h) (hc : 0 < c) (hG : 0 < G) :
    h ^ 2 / (2 * m * length h c G ^ 3) = force c G / 2 ↔ m = mass h c G := by
  have hl := length_pos hh hc hG
  have key : h ^ 2 / (2 * m * length h c G ^ 3) = force c G / 2 * (mass h c G / m) := by
    have e : length h c G ^ 3 = length h c G ^ 2 * length h c G := by ring
    rw [e, mass_eq hh hc hG, force]
    have e2 := length_sq hh hc hG
    have e3 : length h c G ^ 2 * length h c G ^ 2 = (h * G / c ^ 3) ^ 2 := by rw [e2]; ring
    field_simp
    field_simp at e3
    linarith
  have hf : force c G / 2 ≠ 0 := by unfold force; positivity
  rw [key]
  constructor
  · intro e
    have : mass h c G / m = 1 := mul_left_cancel₀ hf (by rw [e, mul_one])
    exact ((div_eq_one_iff_eq hm.ne').mp this).symm
  · intro e; rw [← e, div_self hm.ne', mul_one]

/-- Rest energy over radius is half the force scale exactly at the Schwarzschild radius,
whatever the mass. -/
theorem horizon_iff {M R : ℝ} (hR : 0 < R) (hc : 0 < c) (hG : 0 < G) :
    M * c ^ 2 / R = force c G / 2 ↔ R = 2 * G * M / c ^ 2 := by
  unfold force
  constructor
  · intro e
    field_simp at e ⊢
    linarith
  · intro e
    field_simp at e ⊢
    linarith

/-- The Newtonian attraction of two equal masses whose centers are two Schwarzschild radii apart is
one sixteenth of the force scale, whatever the mass. -/
theorem touching_horizons {M : ℝ} (hM : 0 < M) (hc : 0 < c) (hG : 0 < G) :
    G * M ^ 2 / (2 * (2 * G * M / c ^ 2)) ^ 2 = force c G / 16 := by
  unfold force
  field_simp
  norm_num

/-- The critical density for the expansion rate `H`. -/
def criticalDensity (H G : ℝ) : ℝ := 3 * H ^ 2 / (8 * Real.pi * G)

/-- A Euclidean ball of radius `c / H` at `w` times the critical density has rest energy over radius
equal to `w / 2` times the force scale, for every positive expansion rate `H`. -/
theorem hubble_ball (w : ℝ) {H : ℝ} (hH : 0 < H) (hc : 0 < c) (hG : 0 < G) :
    w * criticalDensity H G * (4 / 3 * Real.pi * (c / H) ^ 3) * c ^ 2 / (c / H) =
      w * (force c G / 2) := by
  have := Real.pi_pos
  unfold criticalDensity force
  field_simp
  ring

/-- Replacing `c` by `c / n` divides the force scale by `n ^ 4`. -/
theorem force_medium {n : ℝ} (hn : 0 < n) (hG : 0 < G) :
    force (c / n) G = force c G / n ^ 4 := by
  unfold force
  field_simp

end

end Relativity.PlanckForceScaling
