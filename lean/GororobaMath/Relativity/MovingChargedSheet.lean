/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Energy flux beside a sliding charged sheet

`e` is the vacuum permittivity and `c` the speed of light. A sheet of surface charge `s` slides
along itself at the signed speed `v`. Both fields vanish behind it, as they do when an opposite
sheet slides with it at the same velocity. In front, the electric field is `s / e` and the magnetic
field is `v / c ^ 2` times that. An isolated sheet has half of each field on either side, so its
flux and energy density are a quarter of the values here; the ratio of the two is the same. The
model has no edge, curvature or acceleration.

The last three theorems concern a free massive body instead: `m₀` is its rest mass, `m` its
relativistic mass at speed `v`, its momentum is `m * v` and its energy `m * c ^ 2`.
-/

@[expose] public section

namespace Relativity.MovingChargedSheet

noncomputable section

/-- Electric field beside the sheet. -/
def electric (s e : ℝ) : ℝ := s / e

/-- Magnetic field beside the sheet. -/
def magnetic (s e c v : ℝ) : ℝ := v / c ^ 2 * electric s e

/-- Component of the energy flux along the direction of positive `v`, `e * c ^ 2 * E * B`. -/
def flux (s e c v : ℝ) : ℝ := e * c ^ 2 * electric s e * magnetic s e c v

/-- Energy density of both fields. -/
def energy (s e c v : ℝ) : ℝ :=
  e * (electric s e ^ 2 + c ^ 2 * magnetic s e c v ^ 2) / 2

variable {s e c v : ℝ}

/-- The flux is `s ^ 2 / e` times the speed. -/
theorem flux_eq (he : 0 < e) (hc : 0 < c) : flux s e c v = s ^ 2 / e * v := by
  unfold flux magnetic electric
  field_simp

/-- Below the speed of light the size of the flux stays below `s ^ 2 * c / e`. -/
theorem abs_flux_lt (hs : s ≠ 0) (he : 0 < e) (hc : 0 < c) (hv : |v| < c) :
    |flux s e c v| < s ^ 2 / e * c := by
  have p : 0 < s ^ 2 / e := by positivity
  rw [flux_eq he hc, abs_mul, abs_of_pos p]
  exact mul_lt_mul_of_pos_left hv p

/-- The gap between `c` times the energy density and the size of the flux is a square. -/
theorem gap (he : 0 < e) (hc : 0 < c) :
    c * energy s e c v - |flux s e c v| = s ^ 2 * (c - |v|) ^ 2 / (2 * e * c) := by
  have p : 0 ≤ s ^ 2 / e := by positivity
  have q : |v| ^ 2 = v ^ 2 := sq_abs v
  rw [flux_eq he hc, abs_mul, abs_of_nonneg p]
  unfold energy magnetic electric
  field_simp
  linear_combination (-s ^ 2) * q

/-- The size of the flux equals `c` times the energy density, as for a plane wave, only at the speed
of light. -/
theorem abs_flux_eq_wave_iff (hs : s ≠ 0) (he : 0 < e) (hc : 0 < c) :
    |flux s e c v| = c * energy s e c v ↔ |v| = c := by
  have g := gap (s := s) (v := v) he hc
  have d : (2 * e * c) ≠ 0 := by positivity
  constructor
  · intro h
    rw [h, sub_self, eq_comm, div_eq_zero_iff] at g
    have q := (mul_eq_zero.mp (g.resolve_right d)).resolve_left (pow_ne_zero 2 hs)
    linarith [pow_eq_zero_iff (two_ne_zero) |>.mp q]
  · intro h
    rw [h, sub_self, zero_pow two_ne_zero, mul_zero, zero_div] at g
    linarith

/-- A massive body with relativistic mass `m`, momentum `m * v` and energy `m * c ^ 2` never
satisfies `c ^ 2 / (a ^ 2 + b ^ 2) = E ^ 2` for `a = v / (p * c)` and
`b = (c - v) * m / (m₀ * E)`. -/
theorem termwise_assignment_inconsistent {m m₀ : ℝ} (hm : 0 < m) (h₀ : 0 < m₀) (hc : 0 < c)
    (hv : 0 < v) (rel : m ^ 2 * (c ^ 2 - v ^ 2) = m₀ ^ 2 * c ^ 2) :
    c ^ 2 / ((v / (m * v * c)) ^ 2 + ((c - v) * m / (m₀ * (m * c ^ 2))) ^ 2) ≠ (m * c ^ 2) ^ 2 := by
  intro h
  have pos : 0 < (v / (m * v * c)) ^ 2 + ((c - v) * m / (m₀ * (m * c ^ 2))) ^ 2 := by positivity
  rw [div_eq_iff pos.ne'] at h
  have expand : (m * c ^ 2) ^ 2 *
      ((v / (m * v * c)) ^ 2 + ((c - v) * m / (m₀ * (m * c ^ 2))) ^ 2) =
      c ^ 2 + (m * (c - v) / m₀) ^ 2 := by
    field_simp
  rw [expand] at h
  have z : (m * (c - v) / m₀) ^ 2 = 0 := by linarith
  have z1 : m * (c - v) / m₀ = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp z
  have z2 : m * (c - v) = 0 := by
    rcases div_eq_zero_iff.mp z1 with h | h
    · exact h
    · exact absurd h h₀.ne'
  have z3 : c - v = 0 := (mul_eq_zero.mp z2).resolve_left hm.ne'
  have cv : v = c := by linarith
  rw [cv] at rel
  have : 0 < m₀ ^ 2 * c ^ 2 := by positivity
  nlinarith

/-- The hypotheses hold together at three fifths of the speed of light. -/
example : (1 : ℝ) ^ 2 / ((3 / 5 / (5 / 4 * (3 / 5) * 1)) ^ 2 +
    ((1 - 3 / 5) * (5 / 4) / (1 * (5 / 4 * 1 ^ 2))) ^ 2) ≠ (5 / 4 * 1 ^ 2) ^ 2 :=
  termwise_assignment_inconsistent (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

/-- For momentum `p`, the expression `p ^ 2 * c ^ 2 * (m ^ 2 / m₀ ^ 2) * ((c - v) / v)` is
`v / (c + v)` times the squared energy, so it equals the squared energy at no positive speed. -/
theorem rearranged_energy {m m₀ : ℝ} (h₀ : m₀ ≠ 0) (hc : 0 < c) (hv : 0 < v)
    (rel : m ^ 2 * (c ^ 2 - v ^ 2) = m₀ ^ 2 * c ^ 2) :
    (m * v) ^ 2 * c ^ 2 * (m ^ 2 / m₀ ^ 2) * ((c - v) / v) = (m * c ^ 2) ^ 2 * (v / (c + v)) := by
  have hs : c + v ≠ 0 := by positivity
  have k : m ^ 2 * (c - v) / m₀ ^ 2 = c ^ 2 / (c + v) := by
    rw [div_eq_div_iff (pow_ne_zero 2 h₀) hs]
    linear_combination rel
  calc (m * v) ^ 2 * c ^ 2 * (m ^ 2 / m₀ ^ 2) * ((c - v) / v)
      = m ^ 2 * v * c ^ 2 * (m ^ 2 * (c - v) / m₀ ^ 2) := by field_simp
    _ = (m * c ^ 2) ^ 2 * (v / (c + v)) := by rw [k]; field_simp

/-- Between zero and `c`, the relation `m ^ 2 / m₀ ^ 2 = c ^ 2 * (c - v) / v ^ 3` holds at one speed
alone, the positive root of `v ^ 2 + c * v = c ^ 2`, which is `(√5 - 1) / 2` times `c`. -/
theorem second_assignment_iff {m m₀ : ℝ} (h₀ : m₀ ≠ 0) (hv : 0 < v) (hvc : v < c)
    (rel : m ^ 2 * (c ^ 2 - v ^ 2) = m₀ ^ 2 * c ^ 2) :
    m ^ 2 / m₀ ^ 2 = c ^ 2 * (c - v) / v ^ 3 ↔ v ^ 2 + c * v = c ^ 2 := by
  have hc : 0 < c := hv.trans hvc
  have d : (c - v) * (c + v) ≠ 0 := mul_ne_zero (by linarith) (by positivity)
  have k : m ^ 2 / m₀ ^ 2 = c ^ 2 / ((c - v) * (c + v)) := by
    rw [div_eq_div_iff (pow_ne_zero 2 h₀) d]
    linear_combination rel
  rw [k, div_eq_div_iff d (pow_ne_zero 3 hv.ne')]
  constructor
  · intro e
    have z : c ^ 3 * (v ^ 2 + c * v - c ^ 2) = 0 := by linear_combination e
    linarith [(mul_eq_zero.mp z).resolve_left (pow_ne_zero 3 hc.ne')]
  · intro e
    linear_combination c ^ 3 * e

end

end Relativity.MovingChargedSheet
