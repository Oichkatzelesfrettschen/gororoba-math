/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.Relativity.VacuumExchange

/-!
# Two scalar directions at a reflection-symmetric center

The basis vectors are the initial second spatial and temporal derivatives.
The kinetic Gram form and potential Hessian below describe the scalar block.
The effective field-line anomaly and the reduced fourth derivatives are
inputs. The metric and gauge perturbations require a separate spectrum.
-/

@[expose] public section
namespace Relativity.ScalarPair
noncomputable section

/-- Kinetic bilinear form for the spatial and temporal directions. -/
def gram (u v x y : ℝ) : ℝ := 5 / 8 * u * x + 24 * (u + v) * (x + y)

/-- Hessian of the physical potential. -/
def mass (u v : ℝ) : ℝ := (u ^ 2 + v ^ 2) / 4 + u * v / 384

/-- Negative vacuum magnitude. Its negative enters the potential. -/
def vacuum (u v : ℝ) : ℝ := 1 / 4 - 5 / 8 * u - mass u v / 2

theorem kineticPositive (u v : ℝ) (h : u ≠ 0 ∨ v ≠ 0) :
    0 < gram u v u v := by
  unfold gram
  by_cases hu : u = 0
  · have hv := h.resolve_left (not_not.mpr hu)
    subst u
    nlinarith [sq_pos_of_ne_zero hv]
  · nlinarith [sq_pos_of_ne_zero hu, sq_nonneg (u + v)]

theorem massFloor (u v : ℝ) :
    191 / 768 * (u ^ 2 + v ^ 2) ≤ mass u v := by
  unfold mass
  nlinarith [sq_nonneg (u + v)]

/-- Every real nonzero generalized mode has positive squared frequency. -/
theorem mode (u v k ω₂ : ℝ) (h : u ≠ 0 ∨ v ≠ 0)
    (eig : (ω₂ - k ^ 2) * gram u v u v = mass u v) : k ^ 2 < ω₂ := by
  have hp : 0 < mass u v := by
    rcases h with hu | hv
    · nlinarith [massFloor u v, sq_pos_of_ne_zero hu, sq_nonneg v]
    · nlinarith [massFloor u v, sq_pos_of_ne_zero hv, sq_nonneg u]
  exact sub_pos.mp (pos_of_mul_pos_left (eig.symm ▸ hp) (kineticPositive u v h).le)

/-- The center acceleration follows from the initial spatial curvature
and the gradient of the vacuum coefficient in the kinetic metric. -/
theorem acceleration (x y : ℝ) :
    gram 0 1 x y = gram 1 0 x y - 5 / 8 * x := by
  unfold gram
  ring

/-- The kinetic divergence cancels the directional potential gradient
when the covariant wave equations hold. -/
theorem exchange (u v x y a b : ℝ)
    (eq₁ : gram a b 1 0 = 5 / 8 + u / 4 + v / 768)
    (eq₂ : gram a b 0 1 = v / 4 + u / 768) :
    gram a b x y + deriv (fun t => vacuum (u + t * x) (v + t * y)) 0 = 0 := by
  have hx := ((hasDerivAt_id' (0 : ℝ)).mul_const x).const_add u
  have hy := ((hasDerivAt_id' (0 : ℝ)).mul_const y).const_add v
  have dh := ((hasDerivAt_const (0 : ℝ) (1 / 4 : ℝ)).sub
    (hx.const_mul (5 / 8))).sub (((((hx.pow 2).add (hy.pow 2)).div_const 4).add
      ((hx.mul hy).div_const 384)).div_const 2)
  have he : HasDerivAt (fun t => vacuum (u + t * x) (v + t * y)) _ 0 := dh
  rw [he.deriv]
  norm_num
  unfold gram at *
  linear_combination x * eq₁ + y * eq₂

/-- Reduced derivatives of the mismatch b minus the Cataldo sector.
P,Q,Z are the Hessian entries, z is the squared acceleration norm,
and R is the fourth spatial derivative of the areal radius. -/
def jetMatch (P Q Z z R : ℝ) : Prop :=
  1536 * P - 768 * Q - 96 * z + 1921 = 0 ∧
  192 * P - 21 * R - 192 * Z + 227 = 0

/-- With initial derivatives (1,0) and (0,1), the leading scalar
mixed stress and the two fourth-order residual coefficients. -/
theorem mixedFlux (t x : ℝ) : gram 0 t x 0 = 24 * t * x := by
  unfold gram
  ring

/-- J,D are r_xxtt and r_tttt. Q,U are the first scalar's corresponding
derivatives. The hypotheses are the reduced Einstein and wave equations
in the two-field basis, with the initial vacuum profile matched. -/
theorem fourth (R J D Q U : ℝ) (hj : J = R - 231 / 40)
    (hd : D = R + 5 / 8) (hq : Q = 3 * R / 2 - 4159 / 480)
    (hu : U = 3 * R / 2 - 124 / 15) :
    -5 / 8 * Q - 1 / 768 + 15 / 16 * J = 0 ∧
    (-5 / 8 * U - 3 / 4 + D / 2) / 24 = (227 - 21 * R) / 1152 := by
  constructor <;> linarith

theorem joint : jetMatch (1 / 4) (1 / 768) (1 / 4) (gram 0 1 0 1) (227 / 21) := by
  norm_num [jetMatch, gram]

theorem single (P R : ℝ) (h : jetMatch P 0 0 0 R) :
    P = -1921 / 1536 ∧ R = -5 / 8 := by
  unfold jetMatch at h
  constructor <;> linarith [h.1, h.2]

/-- A positive scalar kinetic block leaves the negative null requirement
with the other fields. -/
theorem nullBudget (u v f : ℝ)
    (h : f + gram u v u v = -4 / 3) : f ≤ -4 / 3 := by
  unfold gram at h
  nlinarith [sq_nonneg u, sq_nonneg (u + v)]

end
end Relativity.ScalarPair
