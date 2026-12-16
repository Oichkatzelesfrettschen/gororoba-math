/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.Relativity.Asymmetric

/-!
# Fixed magnetic flux and optical stress

The reference spectra supply two scalar projections of a local curvature
polynomial. Their coefficients describe a subtraction convention.
A separate pair of physical responses fixes the finite gravitational terms.
-/

@[expose] public section
namespace Relativity.OpticalStress
open Filter Topology

/-- Unit three-sphere and unit two-sphere times a line separate the two
curvature invariants in an ultrastatic product. -/
theorem backgrounds (A B X Y : ℝ)
    (sphere : 36 * A + 12 * B = X) (cylinder : 4 * A + 2 * B = Y) :
    A = X / 12 - Y / 2 ∧ B = 3 * Y / 2 - X / 6 := by
  constructor <;> linarith

/-- Sectional curvatures k,k,l give Ricci eigenvalues 2k,k+l,k+l.
The heat coefficients on the two reference spaces fix the bulk term. -/
theorem curvature (A B k l : ℝ)
    (sphere : 36 * A + 12 * B = 0) (cylinder : 4 * A + 2 * B = -1 / 15) :
    A * (4*k + 2*l)^2 + B * ((2*k)^2 + 2*(k+l)^2) = -(k-l)^2 / 15 := by
  obtain ⟨ha, hb⟩ := backgrounds A B _ _ sphere cylinder
  rw [ha, hb]
  ring

/-- Area variation of the integrated magnetic term after angular integration.
The charge n stays fixed while the radius changes logarithmically. -/
theorem magnetic (b : ℝ → ℝ) (x f n : ℝ) (hb : 0 < b x)
    (db : HasDerivAt b (f * b x) x) :
    HasDerivAt (fun y => n^2 / (24 * Real.pi * b y ^ 2))
      (-(n^2 * f) / (12 * Real.pi * b x ^ 2)) x := by
  have hp := Real.pi_pos
  convert ((hasDerivAt_const x (n^2)).div ((db.pow 2).const_mul (24 * Real.pi))
    (show 24 * Real.pi * b x ^ 2 ≠ 0 by positivity)) using 1
  simp only [Pi.pow_apply]
  field_simp
  ring

/-- A single scalar response leaves a line of finite local actions.
A transverse measurement separates the line. -/
theorem calibration (A B S T : ℝ) (scalar : 36 * A + 12 * B = S)
    (tensor : B / 4 = T) :
    A = S / 36 - 4*T / 3 ∧ B = 4*T := by
  constructor <;> linarith

/-- Uniform error envelopes imply a joint limit on the product filter.
Numerical agreement on a finite rectangle does not supply these premises. -/
theorem joint (F : ℕ × ℕ → ℝ) (r p : ℕ → ℝ) (target : ℝ)
    (radial : Tendsto r atTop (𝓝 0)) (angular : Tendsto p atTop (𝓝 0))
    (bound : ∀ i j, |F (i, j) - target| ≤ r i + p j) :
    Tendsto F atTop (𝓝 target) := by
  have hr : Tendsto (fun x : ℕ × ℕ => r x.1) atTop (𝓝 0) :=
    radial.comp (show Tendsto (fun x : ℕ × ℕ => x.1) atTop atTop from
      tendsto_atTop.2 fun b => (eventually_ge_atTop (b,b)).mono fun _ h => h.1)
  have hp : Tendsto (fun x : ℕ × ℕ => p x.2) atTop (𝓝 0) :=
    angular.comp (show Tendsto (fun x : ℕ × ℕ => x.2) atTop atTop from
      tendsto_atTop.2 fun b => (eventually_ge_atTop (b,b)).mono fun _ h => h.2)
  have hs := hr.add hp
  rw [zero_add] at hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (show Tendsto (fun x => target - (r x.1 + p x.2)) atTop (𝓝 target) by
      simpa using (tendsto_const_nhds (x := target)).sub hs)
    (show Tendsto (fun x => target + (r x.1 + p x.2)) atTop (𝓝 target) by
      simpa using (tendsto_const_nhds (x := target)).add hs) ?_ ?_
  · rintro ⟨i,j⟩
    exact sub_le_comm.mp (by linarith [(abs_le.mp (bound i j)).1])
  · rintro ⟨i,j⟩
    exact sub_le_iff_le_add'.mp (abs_le.mp (bound i j)).2

/-- Recorded billionths at heat time 1/25. The enclosing width includes truncation. -/
theorem sample25 :
    ([980325427, 980325427, 980325427, 980325427, 980325427, 980325427,
      981500596, 981500596, 981500596, 981500596, 981500596, 981500596] : List ℕ).all
      (fun x => decide (980325427 ≤ x ∧ x < 981500597)) = true ∧
    100 * (981500597 - 980325427 : ℕ) < 980325427 := by decide

/-- Recorded billionths at heat time 1/50. The enclosing width includes truncation. -/
theorem sample50 :
    ([1007764375, 1007764375, 1007764375, 1007764375, 1007764375, 1007764375,
      1008939543, 1008939543, 1008939543, 1008939543, 1008939543, 1008939543] : List ℕ).all
      (fun x => decide (1007764375 ≤ x ∧ x < 1008939544)) = true ∧
    100 * (1008939544 - 1007764375 : ℕ) < 1007764375 := by decide

/-- Recorded billionths at heat time 1/100. The enclosing width includes truncation. -/
theorem sample100 :
    ([1022833881, 1022833890, 1022833890, 1022833881, 1022833890, 1022833890,
      1024009049, 1024009058, 1024009058, 1024009049, 1024009058, 1024009058] : List ℕ).all
      (fun x => decide (1022833881 ≤ x ∧ x < 1024009059)) = true ∧
    100 * (1024009059 - 1022833881 : ℕ) < 1022833881 := by decide

/-- Recorded billionths at heat time 1/200. The enclosing width includes truncation. -/
theorem sample200 :
    ([1030613174, 1030920189, 1030928717, 1030613174, 1030920189, 1030928717,
      1031788342, 1032095357, 1032103886, 1031788342, 1032095357, 1032103886] : List ℕ).all
      (fun x => decide (1030613174 ≤ x ∧ x < 1032103887)) = true ∧
    100 * (1032103887 - 1030613174 : ℕ) < 1030613174 := by decide

end Relativity.OpticalStress
