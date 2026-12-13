/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.Analysis.CataldoWigner
public import GororobaMath.Analysis.CataldoWidth
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Scaled radial flux and the running width

The affine pullback contributes one inverse frequency per derivative.
The flux form cancels the first derivatives of the two factors.
-/

@[expose] public section

open Filter Topology

namespace GororobaMath.Cataldo

/-- At y = κ(x−h), the flux is w² times the derivative of the quotient.
The potential V is the static potential at x. The datum W is v′(y)/w(y).
The relation v = w′ at y alone leaves v′(y) independent of w″(y). -/
theorem scaled_flux (u p w v : ℂ → ℂ) (κ h a y V W : ℂ)
    (hk : κ ≠ 0) (hw : w y ≠ 0)
    (hu : HasDerivAt u (p (y / κ + h)) (y / κ + h))
    (hp : HasDerivAt p ((κ ^ 2 * (1 + a / (y / κ + h)) + V) * u (y / κ + h))
      (y / κ + h))
    (hw' : HasDerivAt w (v y) y) (hv : HasDerivAt v (W * w y) y) :
    let f := fun t => u (t / κ + h) / w t
    let flux := fun t => w t * (p (t / κ + h) / κ) - v t * u (t / κ + h)
    let S := 1 + a * κ / (y + h * κ) + V / κ ^ 2 - W
    HasDerivAt f (flux y / w y ^ 2) y ∧ HasDerivAt flux (w y ^ 2 * S * f y) y := by
  have hx := ((hasDerivAt_id' y).div_const κ).add_const h
  have hU := hu.comp y hx
  have hP := (hp.comp y hx).div_const κ
  have he : a / (y / κ + h) = a * κ / (y + h * κ) := by
    rw [show y / κ + h = (y + h * κ) / κ by field_simp, div_div_eq_mul_div]
  dsimp only
  constructor
  · convert hU.div hw' hw using 1 <;> try rfl
    simp only [Function.comp_apply]
    ring
  · convert (hw'.mul hP).sub (hv.mul hU) using 1 <;> try rfl
    simp only [Function.comp_apply]
    rw [he]
    field_simp
    ring

/-- Local first-order data identify the flux with the squared carrier
times the actual quotient derivative throughout a neighborhood. -/
theorem flux_derivative (u p w v : ℂ → ℂ) (κ h a y V W : ℂ)
    (hk : κ ≠ 0) (hw : w y ≠ 0)
    (hu : ∀ᶠ t in 𝓝 y, HasDerivAt u (p (t / κ + h)) (t / κ + h))
    (hp : HasDerivAt p ((κ ^ 2 * (1 + a / (y / κ + h)) + V) * u (y / κ + h))
      (y / κ + h))
    (hw' : ∀ᶠ t in 𝓝 y, HasDerivAt w (v t) t) (hv : HasDerivAt v (W * w y) y) :
    let f := fun t => u (t / κ + h) / w t
    let S := 1 + a * κ / (y + h * κ) + V / κ ^ 2 - W
    HasDerivAt (fun t => w t ^ 2 * deriv f t) (w y ^ 2 * S * f y) y := by
  have hd := (scaled_flux u p w v κ h a y V W hk hw hu.self_of_nhds hp
    hw'.self_of_nhds hv).2
  apply hd.congr_of_eventuallyEq
  filter_upwards [hu, hw', hw'.self_of_nhds.continuousAt.eventually_ne hw] with t hut hwt ht
  have hx := ((hasDerivAt_id' t).div_const κ).add_const h
  have hf := (hut.comp t hx).div hwt ht
  change w t ^ 2 * deriv ((u ∘ fun x => x / κ + h) / w) t = _
  rw [hf.deriv]
  simp only [Function.comp_apply]
  field_simp

/-- A local logarithmic derivative gives the Coulomb term and both
inverse-square contributions to the carrier potential. -/
theorem coulomb_curvature (w : ℂ → ℂ) (b y : ℂ) (hy : y ≠ 0)
    (hw : HasDerivAt w ((-1 - b / y) * w y) y) :
    HasDerivAt (fun t => (-1 - b / t) * w t)
      ((1 + 2 * b / y + (b + b ^ 2) / y ^ 2) * w y) y := by
  have h := (hasDerivAt_const y (-1 : ℂ)).sub
    ((hasDerivAt_const y b).div (hasDerivAt_id' y) hy)
  convert h.mul hw using 1
  simp only [Pi.sub_apply, Pi.div_apply]
  field_simp
  ring

/-- At the physical running power the coefficient comes from the
translated recurrence. A continuous first correction in k² suffices for
the phase limit. The zero and amplitude estimates remain hypotheses. -/
theorem running_width (Y d ν μ : ℝ → ℝ) (Q T e : ℝ → ℂ)
    (A : ℂ) (q r B m a b c h D P R γ : ℝ) (hq : q ≠ 0) (ha : A.im ≠ 0)
    (hm : 2 < m) (shift : (4 * m ^ 2 - 1) * h = 2 * b)
    (tail : D = c - 3 * b * h / 2)
    (left : 4 * (1 - m) * P = D) (right : 4 * (1 + m) * R = 1)
    (diag : m * γ = -a * h + P + D * R)
    (g : ℝ → ℝ) (hg : ContinuousAt g 0) (hg0 : g 0 = γ)
    (hν : ∀ᶠ k in 𝓝[>] (0 : ℝ), ν k = μ k - k ^ 2 * g (k ^ 2) / 6)
    (hb : ∀ᶠ k in 𝓝[>] (0 : ℝ), |(e k).im / A.im| ≤ B ∧ |d k / q| ≤ B)
    (hz : ∀ᶠ k in 𝓝[>] (0 : ℝ), Q k + T k = 0)
    (hs : ∀ᶠ k in 𝓝[>] (0 : ℝ), (Q k).im = Y k * (q + k ^ 2 * d k))
    (ht : ∀ᶠ k in 𝓝[>] (0 : ℝ), T k = (↑(k ^ (2 * μ k)) : ℂ) *
      ((1 + Complex.I * (r : ℂ) * k) * A * (Real.exp (carrierLog ν μ k) : ℂ) +
        (k : ℂ) ^ 2 * e k)) :
    Tendsto (fun k => (Y k / k ^ (2 * μ k) / (-A.im / q) - 1 - (r * A.re / A.im) * k) /
      (k ^ 2 * Real.log k)) (𝓝[>] 0)
      (𝓝 ((c / (2 * m * (m ^ 2 - 1)) + 2 * a * b / (m * (4 * m ^ 2 - 1)) -
        3 * b ^ 2 / (2 * m * (m ^ 2 - 1) * (4 * m ^ 2 - 1))) / 3)) := by
  have hcoef := wigner_log m a b c h D P R γ hm shift tail left right diag
  have he : c / (2 * m * (m ^ 2 - 1)) + 2 * a * b / (m * (4 * m ^ 2 - 1)) -
      3 * b ^ 2 / (2 * m * (m ^ 2 - 1) * (4 * m ^ 2 - 1)) = -γ := by
    rw [hcoef]
    ring
  rw [he]
  refine boundary_width Y (fun k => k ^ (2 * μ k)) d ν μ Q T e A q r γ B hq ha ?_ hb ?_ hs ht
  · have h0 : Tendsto (fun k : ℝ => k ^ 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using! (continuousAt_id.pow 2 : ContinuousAt (fun k : ℝ => k ^ 2) 0).continuousWithinAt
        (s := Set.Ioi 0) |>.tendsto
    have hl := hg.tendsto.comp h0
    rw [hg0] at hl
    apply hl.congr'
    filter_upwards [hν, self_mem_nhdsWithin] with k hk hk0
    have hp : 0 < k := hk0
    simp only [Function.comp_apply, hk]
    field_simp
    ring
  · filter_upwards [hz, self_mem_nhdsWithin] with k hk hk0
    exact ⟨(Real.rpow_pos_of_pos hk0 _).ne', hk⟩

/-- The Whittaker rotation contributes a tangent. Taking imaginary
parts supplies its reciprocal through the amplitude phase. -/
theorem rotation_slope (A : ℂ) (L θ r a : ℝ) (hc : Real.cos θ ≠ 0)
    (ha : A.im ≠ 0) (hr : r = a * Real.pi / (2 * Real.sqrt 3) * Real.tan θ)
    (hx : A.re = L * Real.cos θ) (hy : A.im = L * Real.sin θ) :
    r * A.re / A.im = a * Real.pi / (2 * Real.sqrt 3) := by
  rw [hr, hx, Real.tan_eq_sin_div_cos]
  apply (div_eq_iff ha).mpr
  rw [hy]
  field_simp

end GororobaMath.Cataldo
