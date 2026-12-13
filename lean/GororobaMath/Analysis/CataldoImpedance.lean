/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Bounds for the Cataldo radial impedance

The analytic estimates supply the real inputs. The center correction uses the
pointwise quadratic bound at modulus `m`. The two Cauchy estimates use the
larger modulus `1.27 m` on the surrounding disk.
-/

@[expose] public section

namespace GororobaMath.Cataldo

/-- The normalized Newton majorant at distance `r` from the linear predictor. -/
noncomputable def newtonMajorant (m r : ℝ) : ℝ :=
  21 / 1000 * m - r + 730 / (139 / 100) * r ^ 2 / 2

/-- The center step, derivative, curvature and sign at the inner radius. -/
theorem newton_disk (m : ℝ) (hm : 0 < m) (hu : m ≤ 223 / 100000) :
    13 * m ^ 2 / (139 / 100) < 21 / 1000 * m ∧
    157 / 100 - 13 * (127 / 100 * m) ^ 2 / (27 / 100 * m) > 139 / 100 ∧
    2 * 13 * (127 / 100 * m) ^ 2 / ((245 / 1000 * m) ^ 2) < 730 ∧
    newtonMajorant m (m / 40) < 0 := by
  have hs := mul_le_mul_of_nonneg_right hu hm.le
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith
  · field_simp
    nlinarith
  · field_simp
    nlinarith
  · unfold newtonMajorant
    nlinarith

/-- The transverse error and the parallel loss share a Picard tail. -/
theorem subtracted_connection (tail amplitude err : ℝ)
    (ht : tail < 1 / 1000000) (ha : 1 - 52501 * tail ≤ amplitude)
    (he : 0 ≤ err) (hp : err * amplitude ≤ 25000000 * tail) :
    94 / 100 < amplitude ∧ err ≤ 25000000 * tail / (1 - 52501 * tail) := by
  refine ⟨by linarith, (le_div_iff₀ (by linarith : 0 < 1 - 52501 * tail)).2 ?_⟩
  exact (mul_le_mul_of_nonneg_left ha he).trans hp

/-- Dropping the nonnegative inverse term covers every exterior datum. -/
theorem exterior_disk (energy inverse normSq distance radius : ℝ)
    (hp : 0 < energy) (hi : 0 ≤ inverse) (hn : 0 ≤ normSq) (hd : 0 ≤ distance)
    (hb : distance * (energy + inverse * normSq) ≤ 9 * radius / 4) :
    distance ≤ 9 * radius / (4 * energy) := by
  apply (le_div_iff₀ (by linarith : 0 < 4 * energy)).2
  linarith [mul_nonneg hd (mul_nonneg hi hn)]

/-- The vertical edge test uses the principal root with nonnegative real part. -/
theorem vertical_edge (u v a : ℝ) (hu : 0 ≤ u) (ha : 0 < a) :
    u < a ↔ (2 * u * v) ^ 2 < 4 * a ^ 2 * (a ^ 2 - (u ^ 2 - v ^ 2)) := by
  have hf : 0 < 4 * (a ^ 2 + v ^ 2) := by nlinarith [sq_nonneg v]
  conv_rhs => rw [← sub_pos]
  rw [← sub_pos, show
    4 * a ^ 2 * (a ^ 2 - (u ^ 2 - v ^ 2)) - (2 * u * v) ^ 2 =
      (a - u) * ((a + u) * (4 * (a ^ 2 + v ^ 2))) by ring]
  exact (mul_pos_iff_of_pos_right (mul_pos (by linarith : 0 < a + u) hf)).symm

end GororobaMath.Cataldo
