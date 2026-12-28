/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Loss of a moving charged body, if its surface energy flux left it

`e` is the vacuum permittivity and `c` the speed of light. A surface patch of area `a` and charge
density `s` that moves at speed `v` has the flux `s ^ 2 / e * v`
(`Relativity.MovingChargedSheet.flux_eq`). The first two theorems concern the direction of that
flux. The later ones examine the hypothesis that a fraction `f` of it leaves the body and that the
motion pays for it.

These are identities and inequalities of the hypothesis. They state no measured value, and
`shellRatio` takes the radiated power of a rigid shell as a definition; Maxwell's equations are not
formalized here. `loss` is linear in the signed speed `v`; for a body that swings to and fro, `v`
stands for the magnitude of the speed.
-/

@[expose] public section

namespace Relativity.MovingChargeLoss

noncomputable section

open Finset Matrix

/-- Where the electric field is normal to the surface, the energy flux has no normal component,
whatever the magnetic field is. -/
theorem normal_field_flux (k : ℝ) (n B : Fin 3 → ℝ) : (k • n) ⨯₃ B ⬝ᵥ n = 0 := by
  simp only [cross_apply, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val]
  ring

/-- Pressure and tension of a static electric field. -/
def stress (e : ℝ) (E : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (e * (E ⬝ᵥ E) / 2) • 1 - e • vecMulVec E E

/-- To first order in the velocity `v`, a moving static field has the magnetic field
`v ⨯₃ E / c ^ 2`, and its energy flux `e * c ^ 2 * E ⨯₃ B` is its energy density and its stress,
both applied to `v`. -/
theorem flux_eq_energy_add_stress (e : ℝ) (E v : Fin 3 → ℝ) :
    e • E ⨯₃ (v ⨯₃ E) = (e * (E ⬝ᵥ E) / 2) • v + stress e E *ᵥ v := by
  ext i
  fin_cases i <;>
    simp only [cross_apply, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Matrix.cons_val,
      cons_val_one, cons_val_zero, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.smul_apply,
      smul_eq_mul, dotProduct, Fin.sum_univ_three, stress, Pi.add_apply, mulVec, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, vecMulVec_apply,
      ↓reduceIte, zero_ne_one, one_ne_zero, zero_sub, neg_mul, Fin.reduceEq] <;> ring

variable {ι : Type*}

/-- Power lost by patches of density `s i` and area `a i` that all move at speed `v`. -/
def loss (I : Finset ι) (s a : ι → ℝ) (f e v : ℝ) : ℝ :=
  ∑ i ∈ I, f * (s i ^ 2 / e * v) * a i

/-- The force that does work at the rate `loss` on a body of speed `v`. It holds no `v`. -/
def drag (I : Finset ι) (s a : ι → ℝ) (f e : ℝ) : ℝ :=
  f * (∑ i ∈ I, s i ^ 2 * a i) / e

/-- The loss is a force independent of the speed, times the speed. -/
theorem loss_eq_drag_mul (I : Finset ι) (s a : ι → ℝ) (f e v : ℝ) :
    loss I s a f e v = drag I s a f e * v := by
  unfold loss drag
  rw [mul_sum, sum_div, sum_mul]
  exact sum_congr rfl fun i _ => by ring

/-- For any distribution of the charge over the area, the drag is at least the drag of the same net
charge spread evenly over the same area. -/
theorem net_charge_le_drag (I : Finset ι) (s a : ι → ℝ) {f e : ℝ} (hf : 0 ≤ f) (he : 0 < e)
    (ha : ∀ i ∈ I, 0 ≤ a i) (hA : 0 < ∑ i ∈ I, a i) :
    f * (∑ i ∈ I, s i * a i) ^ 2 / (e * ∑ i ∈ I, a i) ≤ drag I s a f e := by
  have k : (∑ i ∈ I, s i * a i) ^ 2 ≤ (∑ i ∈ I, a i) * ∑ i ∈ I, s i ^ 2 * a i :=
    sum_sq_le_sum_mul_sum_of_sq_le_mul I ha (fun i hi => mul_nonneg (sq_nonneg _) (ha i hi))
      fun i _ => le_of_eq (by ring)
  unfold drag
  rw [div_le_div_iff₀ (mul_pos he hA) he]
  calc f * (∑ i ∈ I, s i * a i) ^ 2 * e
      ≤ f * ((∑ i ∈ I, a i) * ∑ i ∈ I, s i ^ 2 * a i) * e := by gcongr
    _ = f * (∑ i ∈ I, s i ^ 2 * a i) * (e * ∑ i ∈ I, a i) := by ring

/-- A sphere of charge `q` and radius `r` has the total flux `2 * U * v / r`, where
`U = q ^ 2 / (8 * π * e * r)` is its electrostatic energy. -/
theorem sphere_flux_eq_energy {q r e : ℝ} (v : ℝ) (hr : r ≠ 0) (he : e ≠ 0) :
    (q / (4 * Real.pi * r ^ 2)) ^ 2 / e * v * (4 * Real.pi * r ^ 2) =
      2 * (q ^ 2 / (8 * Real.pi * e * r)) * v / r := by
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- Mean power radiated by a rigid uniform shell shaken at peak speed `v`, over its peak flux times
its area, to first order in `v / c`; `x` is the wave number times the radius. -/
def shellRatio (v c x : ℝ) : ℝ := v / (3 * c) * Real.sin x ^ 2

/-- At no frequency does the shell radiate more than `v / (3 * c)` of the flux. -/
theorem shellRatio_le {v c : ℝ} (hv : 0 ≤ v) (hc : 0 < c) (x : ℝ) :
    shellRatio v c x ≤ v / (3 * c) :=
  mul_le_of_le_one_right (by positivity) (Real.sin_sq_le_one x)

/-- The shell radiates nothing at this order exactly when `x` is a multiple of `π`. -/
theorem shellRatio_eq_zero_iff {v c : ℝ} (hv : 0 < v) (hc : 0 < c) (x : ℝ) :
    shellRatio v c x = 0 ↔ ∃ n : ℤ, (n : ℝ) * Real.pi = x := by
  have p : v / (3 * c) ≠ 0 := by positivity
  rw [shellRatio, mul_eq_zero, or_iff_right p, sq_eq_zero_iff, Real.sin_eq_zero_iff]

/-- Greatest output of an electret generator with electret thickness `d`, gap `g`, relative
permittivities `e₁` and `e₂`, and overlap area changing at the rate `w * v`. -/
def generatorPower (s e e₁ e₂ g d w v : ℝ) : ℝ :=
  s ^ 2 / (4 * e * e₁ / d * (e₁ * g / (e₂ * d) + 1)) * (w * v)

/-- With the gap closed it is half of the field energy carried through the edge area `w * d`, not
through the face of the film. -/
theorem generatorPower_closed {s e e₁ e₂ d w v : ℝ} (he : e ≠ 0) (h₁ : e₁ ≠ 0) (hd : d ≠ 0) :
    generatorPower s e e₁ e₂ 0 d w v = 1 / 2 * (s ^ 2 / (2 * e * e₁)) * (w * d) * v := by
  unfold generatorPower
  rw [mul_zero, zero_div, zero_add, mul_one]
  field_simp
  ring

/-- The hypotheses of `net_charge_le_drag` hold together, and an uneven charge gives a strict
inequality. -/
example : (1 : ℝ) * (∑ i : Fin 2, (![1, 0] i) * (1 : ℝ)) ^ 2 / (1 * ∑ _i : Fin 2, (1 : ℝ)) <
    drag univ (![1, 0] : Fin 2 → ℝ) (fun _ => 1) 1 1 := by
  norm_num [drag, Fin.sum_univ_two]

end

end Relativity.MovingChargeLoss
