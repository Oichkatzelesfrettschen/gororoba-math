/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.Relativity.VacuumExchange

/-!
# Necessary conditions for a positive static lapse

Use proper radial distance and a source whose trace is 4 B.
The field equations and derivative tests at a maximum enter as hypotheses.
The finite certificate applies to symmetric discretizations.
-/

@[expose] public section
namespace Relativity.StaticLapse

/-- At an interior maximum of r² N, the static equations require a steep radial
slope. Here d and e are the first and second derivatives of r, while
u and v are those of N. The last two hypotheses are the derivative tests
for the product r² N. -/
theorem slopeAtMaximum (r d e N u v B ρ : ℝ) (hr : 0 < r) (hn : 0 < N)
    (constraint : r ^ 2 * ρ = 1 - d ^ 2 - 2 * r * e)
    (lapse : r ^ 2 * v + 2 * r * d * u = N * r ^ 2 * (ρ + 2 * B))
    (first : r ^ 2 * u + 2 * r * d * N = 0)
    (second : r ^ 2 * v + 4 * r * d * u + 2 * (d ^ 2 + r * e) * N ≤ 0) :
    1 + 2 * B * r ^ 2 ≤ 3 * d ^ 2 := by
  have h : r * u + 2 * d * N = 0 := by
    apply (mul_eq_zero.mp (show r * (r * u + 2 * d * N) = 0 by linarith)).resolve_left hr.ne'
  apply le_of_mul_le_mul_left _ hn
  linear_combination second - lapse - N * constraint - 2 * d * h

/-- At a static extremum the radial null combination fixes the flare. -/
theorem radialFlare (r d e ρ p : ℝ) (hr : 0 < r) (hd : d = 0)
    (constraint : r ^ 2 * ρ = 1 - d ^ 2 - 2 * r * e)
    (radial : r ^ 2 * p = -1) :
    0 < e ↔ ρ + p < 0 := by
  subst d
  have h : r ^ 2 * (ρ + p) = -(2 * r * e) := by
    linear_combination constraint + radial
  constructor
  · intro he
    by_contra! h0
    linarith [mul_nonneg (sq_nonneg r) h0, mul_pos (show 0 < 2 * r by positivity) he]
  · intro h0
    by_contra! he
    linarith [mul_neg_of_pos_of_neg (pow_pos hr 2) h0,
      mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2 * r by positivity) he]

/-- A strictly negative test image excludes a positive vector in the
kernel of a finite symmetric operator, by pairing the two images. -/
theorem finiteExclusion {ι : Type} [Fintype ι] [Nonempty ι]
    (A : ι → ι → ℝ) (f N : ι → ℝ)
    (symm : ∀ i j, A i j = A j i)
    (test : ∀ i, ∑ j, A i j * f j < 0) (hn : ∀ i, 0 < N i)
    (sol : ∀ i, ∑ j, A i j * N j = 0) : False := by
  have h : ∑ i, N i * (∑ j, A i j * f j) < 0 :=
    Finset.sum_neg (fun i _ => mul_neg_of_pos_of_neg (hn i) (test i)) Finset.univ_nonempty
  simp_rw [Finset.mul_sum] at h
  rw [Finset.sum_comm] at h
  have col (j : ι) : ∑ i, N i * (A i j * f j) = 0 := by
    calc
      _ = ∑ i, A j i * N i * f j := by
        apply Finset.sum_congr rfl
        intro i _
        rw [symm i j]
        ring
      _ = 0 := by rw [← Finset.sum_mul, sol, zero_mul]
  simp [col] at h

end Relativity.StaticLapse
