/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib

/-!
# Cone deficit and the Wen-Zee excess at a photonic cone tip

Schine, Ryou, Gromov, Sommer and Simon, *Nature* 534, 671 (2016) (`arXiv:1511.07381v1`,
Fig. 1d and p. 5), fold the transverse plane of a nonplanar optical resonator into a 120 degree
wedge whose edges are identified: a cone of total angle `2 π / 3`. The Gauss-Bonnet curvature
concentrated at the tip is the deficit `2 π - θ`, and the deficit divided by `2 π` is the
coefficient `2 / 3` of the Wen-Zee excess `δN = (2 / 3) s - c / 3` of the lowest Landau level.

Scope: exact arithmetic of the cone and of the excess formula at `s = 1 / 2`. The measured
excess and the effective-geometry reading of the resonator are evidence of the source, not
statements here.

Key theorems: `wedge_deficit`, `wedge_deficit_fraction`, `wenZee_half_spin`.
-/

@[expose] public section

namespace Relativity.ConeDeficit

/-- Gauss-Bonnet curvature concentrated at the tip of a cone of total angle `θ`. -/
noncomputable def coneDeficit (θ : ℝ) : ℝ :=
  2 * Real.pi - θ

/-- Wen-Zee excess `δN = (2 / 3) s - c / 3` at a cone of deficit `4 π / 3`. -/
noncomputable def wenZeeExcess (s c : ℝ) : ℝ :=
  2 / 3 * s - c / 3

/-- The 120 degree wedge leaves deficit `4 π / 3`. -/
theorem wedge_deficit : coneDeficit (2 * Real.pi / 3) = 4 * Real.pi / 3 := by
  unfold coneDeficit
  ring

/-- Its deficit is `2 / 3` of a full turn, the Wen-Zee coefficient. -/
theorem wedge_deficit_fraction : coneDeficit (2 * Real.pi / 3) / (2 * Real.pi) = 2 / 3 := by
  rw [wedge_deficit]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- At `s = 1 / 2` the excess reads `1 / 3`, `0` and `-1 / 3` for `c = 0, 1, 2`. -/
theorem wenZee_half_spin :
    wenZeeExcess (1 / 2) 0 = 1 / 3 ∧ wenZeeExcess (1 / 2) 1 = 0 ∧
      wenZeeExcess (1 / 2) 2 = -1 / 3 := by
  unfold wenZeeExcess
  norm_num

end Relativity.ConeDeficit
