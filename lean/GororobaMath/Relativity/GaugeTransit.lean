/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib

/-! # Flux twists, cell responses and ultrastatic throat constraints

The orbital model supplies a sign on electric configurations. Its hopping
edges across a seam flip this sign. The pressure model assumes independent
longitudinal and transverse strains and a metric-independent flux pin.
The geometry uses the unit-lapse, unit-H specialization of equation (71)
of Mironov, Rubakov and Volkova, arXiv:2212.05969.
-/

@[expose] public section
namespace Relativity.GaugeTransit
noncomputable section

/-- A diagonal involution preserves the eigenvalue equation when the matrix
entries acquire the product of the endpoint signs. -/
theorem signedEigen {ι : Type} [Fintype ι] (A : Matrix ι ι ℝ)
    (s v : ι → ℝ) (μ : ℝ) (hs : ∀ i, s i * s i = 1)
    (hv : ∀ i, ∑ j, A i j * v j = μ * v i) (i : ι) :
    ∑ j, (s i * A i j * s j) * (s j * v j) = μ * (s i * v i) := by
  calc
    _ = ∑ j, s i * (A i j * v j) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_assoc, ← mul_assoc (s j), hs j, one_mul, mul_assoc]
    _ = _ := by rw [← Finset.mul_sum, hv]; ring

/-- The seam and Wilson loop terms both reverse sign. -/
theorem twist (s t bulk seam pin : ℝ)
    (h : s * t * bulk = bulk) (j : s * t * seam = -seam)
    (w : s * t * pin = -pin) :
    s * t * (bulk + seam + pin) = bulk - seam - pin := by
  rw [mul_add, mul_add, h, j, w]
  ring

/-- K, E and U denote hopping, electric and pin energies per volume.
The output is density, longitudinal pressure and either transverse pressure. -/
def response (K E U : ℝ) : ℝ × ℝ × ℝ := (K + E + U, K - E, E)

theorem trace (K E U : ℝ) :
    let t := response K E U;
    -t.1 + t.2.1 + 2 * t.2.2 = -U := by
  simp only [response]
  ring

theorem sourceFit (K E U P q : ℝ) :
    response K E U = (-P / 3, -P, P / 3 + 2 * q) ↔
    K = -2 * P / 3 + 2 * q ∧ E = P / 3 + 2 * q ∧ U = -4 * q := by
  simp only [response, Prod.mk.injEq]
  constructor <;> rintro ⟨a, b, c⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩

theorem unpinnedFails (K E P q : ℝ) (hq : 0 < q) :
    response K E 0 ≠ (-P / 3, -P, P / 3 + 2 * q) := by
  intro h
  obtain ⟨_, _, hU⟩ := (sourceFit K E 0 P q).mp h
  linarith

/-- The change from the paper's radial coordinate to proper distance uses
R_l squared = B J' squared and R_ll = B J'' + B' J' / 2. -/
theorem properFactor (B dB J dJ ddJ : ℝ) :
    B * (dJ ^ 2 + J * ddJ) + dB * J * dJ / 2 =
      B * dJ ^ 2 + J * (B * ddJ + dB * dJ / 2) := by ring

/-- At a minimum F = a R_ll. For traversal weight w = gamma squared
times speed squared times transverse separation, the budget bounds a². -/
theorem throatBudget {F a w limit : ℝ} (ha : 0 < a) (hw : 0 < w)
    (hF : 1 < F) (hlimit : w * F / a ^ 2 ≤ limit) :
    w < limit * a ^ 2 := by
  have h := (div_le_iff₀ (by positivity : 0 < a ^ 2)).mp hlimit
  linarith [mul_lt_mul_of_pos_left hF hw]

theorem angularCone {x y : ℝ} (_hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 1 < x * y) :
    1 < x ∨ 1 < y := by
  by_contra! h
  have hxy := mul_le_mul h.1 h.2 hy (by norm_num : (0 : ℝ) ≤ 1)
  nlinarith

/-- Equal logarithmic length and area changes freeze the electric and pin
terms. Testing both strained Hamiltonians on the unstrained ground state
bounds the symmetric energy difference even at a degeneracy. -/
theorem strainBound {K B t plus minus : ℝ} (ht : 0 < t)
    (hp : plus ≤ K / t + B) (hm : minus ≤ K * t + B) :
    plus + minus - 2 * (K + B) ≤ K * (t - 1) ^ 2 / t := by
  have h : K / t + B + (K * t + B) - 2 * (K + B) = K * (t - 1) ^ 2 / t := by
    field_simp
    ring
  linarith

/-- A throat fit fixes K = -P/6. A passive support must at least cover
the trial-state deficit on this one strain path. -/
theorem requiredSupport {K E U P t plus minus S : ℝ} (hP : 0 < P)
    (fit : response K E U = (-P / 3, -P, P / 3 + 2 * (P / 4)))
    (ht : 0 < t) (hne : t ≠ 1)
    (hp : plus ≤ K / t + (E + U)) (hm : minus ≤ K * t + (E + U))
    (stable : 0 ≤ plus + minus - 2 * (K + (E + U)) + S) :
    0 < P * (t - 1) ^ 2 / (6 * t) ∧ P * (t - 1) ^ 2 / (6 * t) ≤ S := by
  have hK := ((sourceFit K E U P (P / 4)).mp fit).1
  have hsq : 0 < (t - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have h := strainBound ht hp hm
  have he : K * (t - 1) ^ 2 / t = -(P * (t - 1) ^ 2 / (6 * t)) := by
    rw [hK]
    ring
  exact ⟨by positivity, by linarith⟩

/-- A trial state with reversed hopping and unchanged remaining energy
excludes an ultrastatic effective Einstein source above the unit margin. -/
theorem ultrastaticObstruction {K E U F P : ℝ} (hP : 0 < P) (hF : 1 < F)
    (trial : K + E + U ≤ -K + E + U) :
    response K E U ≠ ((1 - 2 * F) * P, -P, F * P) := by
  intro fit
  simp only [response, Prod.mk.injEq] at fit
  linarith [fit.2.1, fit.2.2, mul_lt_mul_of_pos_right hF hP]

/-- At a smooth minimum use F = a R'' and z = a^2 N'' / N in proper
distance. The effective Einstein pressures are -P and (F+z)P. The extra
sector contributes sr and st. A radial tidal budget gives z >= -eps. -/
theorem sectorFloor {K E U F z P sr st eps : ℝ} (hP : 0 < P)
    (trial : K + E + U ≤ -K + E + U)
    (radial : K - E + sr = -P) (angular : E + st = (F + z) * P)
    (budget : -eps ≤ z) :
    (F - 1 - eps) * P ≤ sr + st := by
  linarith [mul_le_mul_of_nonneg_right budget hP.le]

/-- A sole ring must pay the full excess in radial lapse curvature. -/
theorem lapseCost {K E U F z P : ℝ} (hP : 0 < P)
    (trial : K + E + U ≤ -K + E + U)
    (radial : K - E = -P) (angular : E = (F + z) * P) :
    z ≤ 1 - F := by
  apply le_of_mul_le_mul_right _ hP
  linarith

/-- Static radial scalar gradient energy s, potential v and radial
Maxwell energy m in the orthonormal frame determine both null sums. -/
theorem fieldInversion (s v m rho pr pt : ℝ) :
    (s + v + m = rho ∧ s - v - m = pr ∧ -s - v + m = pt) ↔
    (2 * s = rho + pr ∧ 2 * m = rho + pt ∧ 2 * v = -pr - pt) := by
  constructor <;> rintro ⟨a, b, c⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩

end
end Relativity.GaugeTransit
