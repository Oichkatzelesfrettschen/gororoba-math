/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.Relativity.RadialBounds

/-!
# Affine focusing, trace matching and a two-ended scalar control

Use scaled stress κT with signature (−,+,+,+). The null tangent has
affine parameter. The trace test uses the areal radius of the static
Cataldo exterior. The scalar control uses a different metric.
-/

@[expose] public section
namespace Relativity.NullBalance

open Set MeasureTheory CataldoWormhole
noncomputable section

/-- The radial null Einstein equation gives an exact finite interval
budget including the endpoint expansions. No arm symmetry enters. -/
theorem focusing (r v K : ℝ → ℝ) (a b : ℝ)
    (pos : ∀ x, 0 < r x) (dr : ∀ x, HasDerivAt r (v x) x)
    (dv : ∀ x, HasDerivAt v (-(K x * r x) / 2) x)
    (ck : Continuous K) :
    (∫ x in a..b, K x) = 2 * (v a / r a - v b / r b) -
      2 * ∫ x in a..b, (v x / r x) ^ 2 := by
  have cq : Continuous (fun x => v x / r x) :=
    (continuous_iff_continuousAt.mpr fun x => (dv x).continuousAt).div
      (continuous_iff_continuousAt.mpr fun x => (dr x).continuousAt) (fun x => (pos x).ne')
  have d : ∀ x ∈ uIcc a b, HasDerivAt (v / r)
      (-1 / 2 * K x - (v x / r x) ^ 2) x := by
    intro x _
    convert (dv x).div (dr x) (pos x).ne' using 1
    have h := pos x
    field_simp
  have i := (ck.intervalIntegrable (μ := volume) a b).const_mul (-1 / 2 : ℝ)
  have j : IntervalIntegrable (fun x => (v x / r x) ^ 2) volume a b :=
    (cq.pow 2).intervalIntegrable (μ := volume) a b
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt d (i.sub j)
  rw [intervalIntegral.integral_sub i j, intervalIntegral.integral_const_mul,
    Pi.div_apply, Pi.div_apply] at e
  linarith

/-- A fixed core with positive integrated squared expansion gives a
strict bound on the limiting total, even when the endpoint term vanishes.
The cutoff sequence may approach its two ends at different rates. -/
theorem globalBudget {I B : ℝ} (total edge square : ℕ → ℝ)
    (law : ∀ n, total n = 2 * edge n - 2 * square n)
    (core : ∀ n, B ≤ square n) (hb : 0 < B)
    (tail : Filter.Tendsto edge Filter.atTop (nhds 0))
    (limit : Filter.Tendsto total Filter.atTop (nhds I)) :
    I ≤ -2 * B ∧ I < 0 := by
  have t := (tail.const_mul 2).sub_const (2 * B)
  have le := le_of_tendsto_of_tendsto limit t
    (Filter.Eventually.of_forall fun n => by
      change total n ≤ 2 * edge n - 2 * B
      linarith [law n, core n])
  constructor <;> linarith

/-- Scaled trace times the fourth power of radius. -/
def traceWeight (a r : ℝ) :=
  r ^ 4 * (-kappaRhoW3 a r + kappaPrW3 a r + 2 * kappaPtW3 a r)

theorem traceValue {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    traceWeight a r = 4 * a ^ 2 * r / (3 * r + a) := by
  unfold traceWeight kappaRhoW3 kappaPrW3 kappaPtW3
  field_simp
  ring

/-- Two shells eliminate any common inverse-fourth coefficient. The
remaining scaled trace must vary by at least a³/(7r). -/
theorem traceGap {a r : ℝ} (ha : 0 < a) (hr : a ≤ r) :
    a ^ 3 / (7 * r) ≤ traceWeight a (2 * r) - traceWeight a r := by
  have p := ha.trans_le hr
  rw [traceValue ha (by positivity), traceValue ha p]
  have h := mul_le_mul (show 3 * r + a ≤ 4 * r by linarith)
    (show 3 * (2 * r) + a ≤ 7 * r by linarith) (by positivity) (by positivity)
  field_simp
  nlinarith

/-- A bounded r⁻⁶ remainder on two shells fails at sufficiently large
radius, even with a freely chosen common r⁻⁴ trace coefficient. -/
theorem traceTest {a r M b : ℝ} (ha : 0 < a) (hr : a ≤ r)
    (inner : |traceWeight a r - b| ≤ M / r ^ 2)
    (outer : |traceWeight a (2 * r) - b| ≤ M / (2 * r) ^ 2) :
    4 * a ^ 3 * r ≤ 35 * M := by
  have p := ha.trans_le hr
  have h : a ^ 3 / (7 * r) ≤ M / (2 * r) ^ 2 + M / r ^ 2 := by
    linarith [traceGap ha hr, (abs_le.mp outer).2, (abs_le.mp inner).1]
  field_simp at h
  linarith

/-- For a massless ghost scalar, let R = sqrt(x² + a²), v = R′,
d = R″ and s = a/R². The normalization absorbs the scalar coupling.
The three static ultrastatic equations and the scalar flux agree. -/
theorem ellis {a x R : ℝ} (hr : 0 < R) (shape : R ^ 2 = x ^ 2 + a ^ 2) :
    let v := x / R
    let d := a ^ 2 / R ^ 3
    let s := a / R ^ 2
    (1 - v ^ 2 - 2 * R * d) / R ^ 2 = -s ^ 2 ∧
      (v ^ 2 - 1) / R ^ 2 = -s ^ 2 ∧ d / R = s ^ 2 ∧ R ^ 2 * s = a := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> linarith

/-- Unit throat radial master quadratic form. -/
def form (x u v : ℝ) := v ^ 2 - 3 / (1 + x ^ 2) ^ 2 * u ^ 2

def shift (x : ℝ) := 3 * x / (2 * (1 + x ^ 2))

/-- Complete the square with S = 3x/(2(1+x²)). The derivative term
integrates to a boundary value. The remainder is a square. -/
theorem squareForm (x u v : ℝ) :
    form x u v + 25 / 16 * u ^ 2 +
      (3 * (1 - x ^ 2) / (2 * (1 + x ^ 2) ^ 2) * u ^ 2 + 2 * shift x * u * v) =
      (v + shift x * u) ^ 2 + ((5 * x ^ 2 - 1) * u / (4 * (1 + x ^ 2))) ^ 2 := by
  unfold form shift
  field_simp
  ring

/-- A finite interval lower bound keeps the boundary term explicit. -/
theorem lowerForm (u v : ℝ → ℝ) (a b : ℝ) (ab : a ≤ b)
    (du : ∀ x, HasDerivAt u (v x) x) (cv : Continuous v) :
    shift a * u a ^ 2 - shift b * u b ^ 2 ≤
      ∫ x in a..b, form x (u x) (v x) + 25 / 16 * u x ^ 2 := by
  let D := fun x => 3 * (1 - x ^ 2) / (2 * (1 + x ^ 2) ^ 2) * u x ^ 2 +
    2 * shift x * u x * v x
  have cu : Continuous u := continuous_iff_continuousAt.mpr fun x => (du x).continuousAt
  have cd : Continuous D := by unfold D shift; fun_prop (disch := intros; positivity)
  have cf : Continuous (fun x => form x (u x) (v x) + 25 / 16 * u x ^ 2) := by
    unfold form
    fun_prop (disch := intros; positivity)
  have d : ∀ x ∈ uIcc a b, HasDerivAt (fun t => shift t * u t ^ 2) (D x) x := by
    intro x _
    have ds : HasDerivAt shift (3 * (1 - x ^ 2) / (2 * (1 + x ^ 2) ^ 2)) x := by
      unfold shift
      convert ((hasDerivAt_id' x).const_mul 3).div
        ((((hasDerivAt_id' x).pow 2).const_add 1).const_mul 2) (by dsimp; positivity) using 1
      norm_num
      field_simp
      ring
    convert ds.mul ((du x).pow 2) using 1
    unfold D
    norm_num
    ring
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt d
    (cd.intervalIntegrable (μ := volume) a b)
  have n : 0 ≤ ∫ x in a..b, (form x (u x) (v x) + 25 / 16 * u x ^ 2) + D x := by
    apply intervalIntegral.integral_nonneg ab
    intro x _
    unfold D
    rw [squareForm]
    positivity
  rw [intervalIntegral.integral_add (cf.intervalIntegrable a b) (cd.intervalIntegrable a b),
    e] at n
  linarith

/-- The trial field 1/(1+x²) attains quotient −11/8 in the full-line
limit. The primitive gives the exact correction on a finite interval. -/
theorem trialPrimitive (x : ℝ) :
    HasDerivAt (fun y : ℝ => -y * (39 + 11 * y ^ 2) / (24 * (1 + y ^ 2) ^ 3))
      (form x (1 / (1 + x ^ 2)) (-2 * x / (1 + x ^ 2) ^ 2) +
        11 / 8 * (1 / (1 + x ^ 2)) ^ 2) x := by
  have h := hasDerivAt_id' x
  convert (h.neg.mul (((h.pow 2).const_mul 11).const_add 39)).div
    ((((h.pow 2).const_add 1).pow 3).const_mul 24) (by dsimp; positivity) using 1
  unfold form
  norm_num
  field_simp
  ring

/-- Spherical control in G = c = 1 units. A flat interior and the
ordinary exterior branch give the mass jump mγ − m²/(2R).
s is the derivative of elastic energy with radius, L the local power
of outgoing null exhaust. The supplied acceleration includes recoil. -/
theorem shellBalance (R m γ : ℝ → ℝ) (t v s L : ℝ)
    (hr : 0 < R t) (hm : 0 < m t) (hv : HasDerivAt R v t)
    (mass : HasDerivAt m (s * v - L) t)
    (boost : HasDerivAt γ (v / m t *
      (-(γ t - m t / R t) * s - m t ^ 2 / (2 * R t ^ 2) - L)) t) :
    HasDerivAt (fun x => m x * γ x - m x ^ 2 / (2 * R x))
      (-L * (γ t - m t / R t + v)) t := by
  convert (mass.mul boost).sub ((mass.pow 2).div (hv.const_mul 2)
    (by dsimp; positivity)) using 1
  norm_num
  field_simp
  ring

/-- Outside the marginal sphere the escaping power has the same sign
as the local power. The outgoing null coordinate supplies another
factor of the redshift in power per unit retarded time. -/
theorem escapePower {γ v z L : ℝ} (branch : 0 < γ - z)
    (outside : v ^ 2 < (γ - z) ^ 2) (light : 0 < L) :
    -L * (γ - z + v) < 0 ∧ -L * (γ - z + v) ^ 2 < 0 := by
  have pos : 0 < γ - z + v := by
    by_contra! h
    nlinarith
  exact ⟨mul_neg_of_neg_of_pos (neg_lt_zero.mpr light) pos,
    mul_neg_of_neg_of_pos (neg_lt_zero.mpr light) (by positivity)⟩

end
end Relativity.NullBalance
