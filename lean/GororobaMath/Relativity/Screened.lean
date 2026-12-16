/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.Relativity.DiracAction

/-!
# Static screening and a cold two-ended constraint

The scalar is the displacement-shifted boson in a reduced electric
model. The cold trace equations apply after screening, with zero
magnetic flux. The two endpoint conditions specify different fluxes.
-/

@[expose] public section
namespace Relativity.Screened
open Filter Topology
noncomputable section

/-- A positive electric susceptibility and zero boundary work screen
the shifted scalar on both ends and throughout the interior. -/
theorem screening (u j N V : ℝ → ℝ)
    (pos : ∀ x, 0 < N x) (mass : ∀ x, 0 < V x)
    (du : ∀ x, HasDerivAt u (j x / N x) x)
    (dj : ∀ x, HasDerivAt j (V x * u x) x)
    (left : Tendsto (u * j) atBot (𝓝 0)) (right : Tendsto (u * j) atTop (𝓝 0)) :
    ∀ x, u x = 0 := by
  have d := fun x => (du x).mul (dj x)
  have mono : Monotone (u * j) := by
    apply monotone_of_deriv_nonneg (fun x => (d x).differentiableAt)
    intro x
    rw [(d x).deriv]
    have h := pos x
    have k := mass x
    field_simp
    nlinarith [mul_nonneg (mul_pos h k).le (sq_nonneg (u x))]
  have zero : u * j = fun _ => 0 := by
    funext x
    exact le_antisymm (ge_of_tendsto right ((eventually_ge_atTop x).mono
      fun _ t => mono t)) (le_of_tendsto left ((eventually_le_atBot x).mono
      fun _ t => mono t))
  intro x
  have e := (d x).deriv
  rw [zero, deriv_const] at e
  have h := pos x
  field_simp at e
  by_contra bad
  nlinarith [mul_pos (mul_pos h (mass x)) (sq_pos_of_ne_zero bad)]

/-- The minimum constraint excludes the critical sphere without
division by the coefficient that vanishes there. -/
theorem minimum (r a b h k : ℝ) (radius : 0 < r) (flare : 0 ≤ b)
    (radial : a * h ^ 2 = 1) (angular : r * k + b = 0)
    (nullEq : r * b + a * (k - h ^ 2) = 0) : a < r ^ 2 := by
  have eq : (r ^ 2 - a) * b = r := by
    linear_combination r * nullEq - a * angular + r * radial
  by_contra! le
  exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr le) flare).not_gt
    (by rw [eq]; exact radius)

/-- The screened cold equations have incompatible limits for any
moving profile with a regular positive global minimum. -/
theorem cold (r v h : ℝ → ℝ) (a t s : ℝ) (ha : 0 < a)
    (radius : 0 < r t) (least : ∀ x, r t ≤ r x) (rest : v t = 0)
    (flare : 0 ≤ deriv v t) (moving : v s ≠ 0)
    (dr : ∀ x, HasDerivAt r (v x) x) (dv : Differentiable ℝ v)
    (dh : Differentiable ℝ h)
    (radial : a * h t ^ 2 = 1)
    (angular : r t * (deriv h t + h t ^ 2) + deriv v t = 0)
    (nullEq : ∀ x, r x * (deriv v x - h x * v x) + a * deriv h x = 0)
    (left : Tendsto (fun x => Real.exp (-(r x ^ 2) / (2 * a)) *
      (r x * v x + a * h x)) atBot (𝓝 0))
    (right : Tendsto (fun x => Real.exp (-(r x ^ 2) / (2 * a)) *
      (r x * v x + a * h x)) atTop (𝓝 0)) : False := by
  have e := nullEq t
  rw [rest] at e
  have bound := minimum _ _ _ _ _ radius flare radial angular (by linarith)
  have neg (x : ℝ) : 1 - r x ^ 2 / a < 0 := by
    have bigger : a < r x ^ 2 := bound.trans_le (by nlinarith [least x])
    exact sub_neg.mpr ((lt_div_iff₀ ha).mpr (by linarith))
  refine DiracAction.twoEnds _ (fun x => Real.exp (-(r x ^ 2) / (2 * a)))
    (fun x => 1 - r x ^ 2 / a) v (fun _ => 0) ?_ (fun _ => Real.exp_pos _)
    (fun x => (neg x).le) (fun _ => le_rfl) left right s (neg s) moving
  intro x
  convert (((dr x).pow 2).neg.div_const (2 * a)).exp.mul
    (((dr x).mul (dv x).hasDerivAt).add ((dh x).hasDerivAt.const_mul a)) using 1
  simp only [Pi.neg_apply, Pi.pow_apply, Pi.add_apply, Pi.mul_apply]
  field_simp
  linear_combination -2 * a * nullEq x

end
end Relativity.Screened
