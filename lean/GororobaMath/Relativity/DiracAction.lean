/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.Relativity.NullBalance

/-!
# Magnetic curvature terms and two-ended null balance

The reduction assumes a static spherical metric and fixed magnetic flux.
The anomaly comparison uses a separate cold two-dimensional sector.
The field equations and endpoint conditions enter as hypotheses.
-/

@[expose] public section
namespace Relativity.DiracAction
open Filter Topology
noncomputable section

/-- Divide the curvature contractions by the magnetic field squared.
The variables denote base curvature, sphere sectional curvature and
the base Laplacian of radius divided by radius. -/
theorem contractions (b k l : ℝ) :
    5 * 2 * (b + 2 * k - 4 * l) - 26 * 2 * (k - l) + 2 * 4 * k =
      10 * b - 24 * k + 12 * l := by ring

/-- Removing the divergence of r⁻³ grad r leaves the kinetic
coefficient equal to the second derivative of the curvature coupling. -/
theorem kinetic (r d : ℝ) (hr : 0 < r) :
    HasDerivAt (fun x => 2 * x - 20 * d/x ^ 3)
      (2 + (24 + 3 * 12) * d/r ^ 4) r := by
  convert ((hasDerivAt_id' r).const_mul 2).sub
    ((hasDerivAt_const r (20 * d)).div ((hasDerivAt_id' r).pow 3)
      (by change r ^ 3 ≠ 0; positivity)) using 1
  simp only [Pi.pow_apply]
  field_simp
  ring

/-- A regular magnetic branch fixes the signed ratio of radial speed
to lapse. Opposite signs at any pair of points contradict the equation. -/
theorem magnetic (v N X : ℝ → ℝ)
    (pos : ∀ s, 0 < N s) (reg : ∀ s, X s ≠ 0)
    (dv : Differentiable ℝ v) (dn : Differentiable ℝ N)
    (eqn : ∀ s, X s * (deriv v s - deriv N s / N s * v s) = 0)
    (l r : ℝ) (left : v l < 0) (right : 0 < v r) : False := by
  have d : ∀ s, HasDerivAt (v / N) 0 s := by
    intro s
    have e := (mul_eq_zero.mp (eqn s)).resolve_left (reg s)
    have p := pos s
    convert (dv s).hasDerivAt.div (dn s).hasDerivAt p.ne' using 1
    field_simp at e ⊢
    nlinarith
  have same := is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt)
    (fun s => (d s).deriv) l r
  exact (ne_of_lt (lt_trans (div_neg_of_neg_of_pos left (pos l))
    (div_pos right (pos r)))) same

/-- Electric contractions enter the first correction to the Routhian
after fixing displacement and evaluating at the Maxwell value. -/
theorem electric (b k l : ℝ) :
    -10 * (b + 2 * k - 4 * l) + 26 * (b - 2 * l) - 4 * b =
      12 * b - 20 * k - 12 * l := by ring

/-- An integrating factor absorbs the electric kinetic mismatch.
A positive factor preserves the signs of the radial velocity. -/
theorem charged (v N I p q : ℝ → ℝ)
    (pos : ∀ s, 0 < N s) (reg : ∀ s, p s ≠ 0) (ip : ∀ s, 0 < I s)
    (dv : Differentiable ℝ v) (dn : Differentiable ℝ N)
    (di : ∀ s, HasDerivAt I (I s * q s * v s / p s) s)
    (eqn : ∀ s, p s * (deriv v s - deriv N s / N s * v s) = -q s * v s ^ 2)
    (l r : ℝ) (left : v l < 0) (right : 0 < v r) : False := by
  apply magnetic (I * v) N p pos reg
    (Differentiable.mul (fun s => (di s).differentiableAt) dv) dn _
    l r (mul_neg_of_pos_of_neg (ip l) left) (mul_pos (ip r) right)
  intro s
  rw [deriv_mul (di s).differentiableAt (dv s), (di s).deriv, Pi.mul_apply]
  have e := eqn s
  have n := pos s
  have a := reg s
  field_simp at e ⊢
  linear_combination I s * e

/-- X is the curvature coupling along the orbit, p its radius derivative,
v the proper speed, h the lapse gradient and m the extra null load. -/
theorem weighted (X p v h : ℝ → ℝ) (s a z m : ℝ) (ha : 0 < a)
    (dx : HasDerivAt X (p s * v s) s)
    (balance : HasDerivAt (fun x => p x * v x / 2 + a * h x)
      (z * v s ^ 2 / 2 + h s * p s * v s / 2 - m) s) :
    HasDerivAt (fun x => Real.exp (-X x / (2 * a)) * (p x * v x / 2 + a * h x))
      (Real.exp (-X s / (2 * a)) * ((z / 2 - p s ^ 2/(4 * a)) * v s ^ 2 - m)) s := by
  convert (dx.neg.div_const (2*a)).exp.mul balance using 1
  simp only [Pi.neg_apply]
  field_simp
  ring

/-- Equal endpoint limits exclude even one strict loss when the
weighted flux has a nonpositive derivative everywhere. -/
theorem twoEnds (F w c v m : ℝ → ℝ)
    (d : ∀ x, HasDerivAt F (w x * (c x * v x ^ 2 - m x)) x)
    (weight : ∀ x, 0 < w x) (bound : ∀ x, c x ≤ 0) (load : ∀ x, 0 ≤ m x)
    (left : Tendsto F atBot (𝓝 0)) (right : Tendsto F atTop (𝓝 0))
    (s : ℝ) (strict : c s < 0) (motion : v s ≠ 0) : False := by
  have anti : Antitone F := by
    apply antitone_of_deriv_nonpos (fun x => (d x).differentiableAt)
    intro x
    rw [(d x).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (weight x).le
      (sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg (bound x)
        (sq_nonneg _)).trans (load x)))
  have zero : F = fun _ => 0 := by
    funext x
    exact le_antisymm (ge_of_tendsto left ((eventually_le_atBot x).mono
      fun _ u => anti u)) (le_of_tendsto right ((eventually_ge_atTop x).mono
      fun _ u => anti u))
  have neg : deriv F s < 0 := by
    rw [(d s).deriv]
    exact mul_neg_of_pos_of_neg (weight s) (sub_neg.mpr
      ((mul_neg_of_neg_of_pos strict (sq_pos_of_ne_zero motion)).trans_le (load s)))
  rw [zero, deriv_const] at neg
  exact lt_irrefl _ neg

end
end Relativity.DiracAction
