/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib

/-!
# Mixed radial response of massless charged channels

Use optical distance and a common positive susceptibility k. The model
supplies transport along each null characteristic. The source-free
static Maxwell closure supplies the displacement equation separately.
-/

@[expose] public section
namespace Relativity.MixedRadial

open Filter Topology

/-- A change of chiral current u by t times v changes the squared
current by a term linear in the bias and a quadratic remainder. -/
theorem nullVariation (u v t : ℝ) :
    (u + t * v) ^ 2 - u ^ 2 = t * (2 * u * v) + t ^ 2 * v ^ 2 := by
  ring

/-- With characteristic time as parameter and dy/dt = s, j is the bias current and h its variation.
The sign s selects the propagation direction. The two electric fields
act on the perturbed and background currents respectively. -/
theorem mixedWard (j h : ℝ → ℝ) (x s k E e : ℝ) (hk : 0 < k)
    (hj : HasDerivAt j (s * k * E) x) (hh : HasDerivAt h (s * k * e) x) :
    HasDerivAt (fun y => j y * h y / (2 * k))
      (s * (E * h x + e * j x) / 2) x := by
  have H := (hj.mul hh).div_const (2 * k)
  convert H using 1
  field_simp

/-- The static characteristic law reduces to the same spatial
derivative for either direction. -/
theorem staticDirection (s k E d : ℝ) (hs : s ^ 2 = 1)
    (transport : s * d = s * k * E) : d = k * E := by
  linear_combination s * transport + (k * E - d) * hs

/-- Two unequally biased flavors carry extra energy. The aggregate
formula is exact when the current per susceptibility agrees. -/
theorem flavorRemainder (u v a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    u ^ 2 / (4 * a) + v ^ 2 / (4 * b) - (u + v) ^ 2 / (4 * (a + b)) =
      (b * u - a * v) ^ 2 / (4 * a * b * (a + b)) := by
  have hab : 0 < a + b := add_pos ha hb
  field_simp
  ring

/-- For a strictly positive screening profile V the static equation
D″ = V D admits only zero displacement when D D′ tends to zero at
both infinities. The boundary hypotheses permit distinct ends. -/
theorem staticScreening (D P V : ℝ → ℝ) (hv : ∀ x, 0 < V x)
    (hd : ∀ x, HasDerivAt D (P x) x)
    (hp : ∀ x, HasDerivAt P (V x * D x) x)
    (hl : Tendsto (fun y => D y * P y) atBot (𝓝 0))
    (hr : Tendsto (fun y => D y * P y) atTop (𝓝 0)) :
    ∀ x, D x = 0 := by
  let f := fun y => D y * P y
  have hf (x : ℝ) : HasDerivAt f (P x ^ 2 + V x * D x ^ 2) x := by
    convert (hd x).mul (hp x) using 1
    ring
  have hm : Monotone f := by
    apply monotone_of_deriv_nonneg (fun x => (hf x).differentiableAt)
    intro x
    rw [(hf x).deriv]
    exact add_nonneg (sq_nonneg _) (mul_nonneg (hv x).le (sq_nonneg _))
  have hz : f = fun _ => 0 := by
    funext x
    exact le_antisymm (ge_of_tendsto hr ((eventually_ge_atTop x).mono fun _ hy => hm hy))
      (le_of_tendsto hl ((eventually_le_atBot x).mono fun _ hy => hm hy))
  intro x
  have he := (hf x).deriv
  rw [hz, deriv_const] at he
  by_contra hn
  exact (ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg (P x))
    (mul_pos (hv x) (sq_pos_of_ne_zero hn)))) he.symm

end Relativity.MixedRadial
