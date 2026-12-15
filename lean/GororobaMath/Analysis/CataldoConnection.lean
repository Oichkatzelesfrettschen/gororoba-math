/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.Analysis.CataldoColumn
public import GororobaMath.Analysis.CataldoInfinity

/-!
# The outgoing determinant ratio at fixed radius

The two signed Wronskians share the carrier and have opposite
orientation. Their quotient cancels the common normalization.
-/

@[expose] public section

open Complex Filter Topology
namespace GororobaMath.Cataldo

noncomputable section

private def SameJet (f g : ℂ → ℂ) : Prop :=
  f 0 = g 0 ∧ ∃ c : ℂ, HasDerivAt f c 0 ∧ HasDerivAt g c 0

private theorem SameJet.self {f : ℂ → ℂ} (hf : DifferentiableAt ℂ f 0) : SameJet f f :=
  ⟨rfl, _, hf.hasDerivAt, hf.hasDerivAt⟩

private theorem SameJet.of_sub {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (he : f 0 = g 0) (h : HasDerivAt (fun k => f k - g k) 0 0) : SameJet f g := by
  have d := hf.differentiableAt.hasDerivAt
  refine ⟨he, _, d, ?_⟩
  simpa using (d.fun_sub h)

private theorem SameJet.mul {f g u v : ℂ → ℂ} (a : SameJet f g) (b : SameJet u v) :
    SameJet (fun k => f k * u k) (fun k => g k * v k) := by
  obtain ⟨e, _, h, i⟩ := a
  obtain ⟨d, _, j, l⟩ := b
  refine ⟨by simp only [e, d], _, h.mul j, ?_⟩
  rw [e, d]
  exact i.mul l

private theorem SameJet.sub {f g u v : ℂ → ℂ} (a : SameJet f g) (b : SameJet u v) :
    SameJet (fun k => f k - u k) (fun k => g k - v k) := by
  obtain ⟨e, _, h, i⟩ := a
  obtain ⟨d, _, j, l⟩ := b
  exact ⟨by simp only [e, d], _, h.sub j, i.sub l⟩

private theorem SameJet.div {f g u v : ℂ → ℂ} (a : SameJet f g) (b : SameJet u v)
    (hn : v 0 ≠ 0) : SameJet (fun k => f k / u k) (fun k => g k / v k) := by
  obtain ⟨e, _, h, i⟩ := a
  obtain ⟨d, _, j, l⟩ := b
  refine ⟨by simp only [e, d], _, h.div j (d.trans_ne hn), ?_⟩
  rw [e, d]
  exact i.div l hn

def connectionMinor (a : ℝ) (v : ℝ → ℂ) (f : ℂ → ℂ) (κ : ℂ) :=
  decay κ a * v a * deriv f a -
    decay κ a * (deriv v a - drag κ a * v a) * f a

private theorem minor_jet {a : ℝ} (ha : 0 < a) {u v : ℂ → ℝ → ℂ}
    (h : SameJet (fun k => u k a) (fun k => v k a))
    (d : SameJet (fun k => deriv (u k) a) (fun k => deriv (v k) a))
    {μ ρ : ℂ} {H D : Bidisk} (j : ColumnAgreement μ ρ H D a) :
    SameJet (fun k => connectionMinor a (u k) (signedColumn μ ρ H D k) k)
      (fun k => connectionMinor a (v k) (coulombColumn μ k) k) := by
  obtain ⟨b, c, _, e, l, r, s⟩ := j
  have hd : DifferentiableAt ℂ (fun k => decay k a) 0 := by
    unfold decay whittakerShift
    fun_prop (disch := first | exact ofReal_ne_zero.mpr ha.ne' | exact ofReal_mem_slitPlane.mpr ha)
  have hg : DifferentiableAt ℂ (fun k => drag k a) 0 := by
    unfold drag whittakerShift
    fun_prop
  have f := SameJet.of_sub (g := fun k => coulombColumn μ k a) b e l
  have g := SameJet.of_sub (g := fun k => deriv (coulombColumn μ k) a) c r s
  have p := SameJet.self hd
  exact ((p.mul h).mul g).sub ((p.mul (d.sub ((SameJet.self hg).mul h))).mul f)

def signedMinor (μ ρ : ℂ) (H D : Bidisk) (a : ℝ) (T : ℂ → RayOp) (k : ℂ) :=
  connectionMinor a (rayValue a (resolved T k)) (signedColumn μ ρ H D k) k

def connectionRatio (μ ρ : ℂ) (H D G E : Bidisk) (a : ℝ) (T : ℂ → RayOp) (k : ℂ) :=
  -(signedMinor (-μ) ρ G E a T k / signedMinor μ ρ H D a T k)

private theorem minor_analytic {μ ρ : ℂ} {H D : Bidisk} {a : ℝ} (ha : 0 < a)
    {T : ℂ → RayOp} (j : ColumnAgreement μ ρ H D a)
    (b : AnalyticAt ℂ (fun k => rayValue a (resolved T k) a) 0)
    (c : AnalyticAt ℂ (fun k => deriv (rayValue a (resolved T k)) a) 0) :
    AnalyticAt ℂ (signedMinor μ ρ H D a T) 0 := by
  have hd : AnalyticAt ℂ (fun k => decay k a) 0 := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    refine Eventually.of_forall fun k => ?_
    unfold decay whittakerShift
    fun_prop (disch := first | exact ofReal_ne_zero.mpr ha.ne' | exact ofReal_mem_slitPlane.mpr ha)
  have hg : AnalyticAt ℂ (fun k => drag k a) 0 := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    refine Eventually.of_forall fun k => ?_
    unfold drag whittakerShift
    fun_prop
  exact ((hd.mul b).mul j.2.1).sub ((hd.mul (c.sub (hg.mul b))).mul j.1)

theorem connection_comparison {μ C ρ : ℂ} {H D G E : Bidisk} {a : ℝ}
    (hb : indicialBase C ≠ 0) (hm : μ ^ 2 = indicialBase C + 1 / 4)
    (lo : 4.90 ≤ 2 * μ.re) (hi : 2 * μ.re ≤ 4.91) (ha : 0 < a)
    (jp : ColumnAgreement μ ρ H D a) (jn : ColumnAgreement (-μ) ρ G E a) :
    ∃ T : ℂ → RayOp,
      (∀ᶠ k in 𝓝 0, RowAction C (physicalShift C) (a / 2) k (T k) ∧
        IsUnit (1 - T k) ∧ signedMinor μ ρ H D a T k ≠ 0 ∧
        signedMinor (-μ) ρ G E a T k ≠ 0) ∧
      AnalyticAt ℂ (signedMinor μ ρ H D a T) 0 ∧
      AnalyticAt ℂ (connectionRatio μ ρ H D G E a T) 0 ∧
      connectionRatio μ ρ H D G E a T 0 = 2 ^ (-2 * μ) * Gamma (-μ) / Gamma μ ∧
      HasDerivAt (connectionRatio μ ρ H D G E a T)
        (whittakerRatio μ 0 * (2 / 3 * Real.pi * tan (Real.pi * μ))) 0 := by
  obtain ⟨T, S, he, hv, e, d⟩ := outgoing_comparison hb ha
  let u := fun k => rayValue a (resolved T k)
  let v := fun k => rayValue a (resolved S k)
  obtain ⟨b, _, c, _, f, g⟩ := d a le_rfl
  have h : SameJet (fun k => u k a) (fun k => v k a) :=
    ⟨congrFun e a, _, b.differentiableAt.hasDerivAt, f⟩
  have h' : SameJet (fun k => deriv (u k) a) (fun k => deriv (v k) a) :=
    ⟨congrArg (fun w => deriv w a) e, _, c.differentiableAt.hasDerivAt, g⟩
  let m := fun ν k => connectionMinor a (v k) (coulombColumn ν k) k
  have p : SameJet (signedMinor μ ρ H D a T) (m μ) := minor_jet ha h h' jp
  have n : SameJet (signedMinor (-μ) ρ G E a T) (m (-μ)) := minor_jet ha h h' jn
  have nz : μ ≠ 0 := by intro hz; rw [hz, zero_re] at lo; norm_num at lo
  have nz' := mul_ne_zero (two_ne_zero (α := ℂ)) nz
  obtain ⟨_, _, coeff, neutral, slope⟩ := whittaker_identification lo hi
  have w : ∀ᶠ k in 𝓝 (0 : ℂ), m μ k ≠ 0 ∧ m (-μ) k ≠ 0 ∧
      -(m (-μ) k / m μ k) = whittakerRatio μ k := by
    filter_upwards [hv, Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 0.03)]
      with k hk ht
    have hn : ‖k‖ < 0.03 := by simpa [Metric.mem_ball] using ht
    have ray : RaySolution C k a (v k) := ⟨hk.2.1, hk.2.2⟩
    obtain ⟨l, r⟩ := signed_growth lo hi hn
    have x : m μ k = whittakerCoeff (-μ) k * (2 * μ) :=
      (ray_wronskian hm ha ray le_rfl l).trans (growing_factor nz k)
    have y : m (-μ) k = whittakerCoeff μ k * (2 * -μ) := by
      have t := (ray_wronskian (ν := -μ) (by rw [neg_sq, hm]) ha ray le_rfl r).trans
        (growing_factor (neg_ne_zero.mpr nz) k)
      rw [neg_neg] at t
      exact t
    obtain ⟨_, a₀, b₀, _⟩ := coeff k hn
    rw [x, y, mul_neg]
    refine ⟨mul_ne_zero a₀ nz', mul_ne_zero b₀ (neg_ne_zero.mpr nz'), ?_⟩
    unfold whittakerRatio
    field_simp
  obtain ⟨x, y, _⟩ := w.self_of_nhds
  have q := n.div p x
  have eq : (fun k => -(m (-μ) k / m μ k)) =ᶠ[𝓝 0] whittakerRatio μ :=
    w.mono fun _ h => h.2.2
  refine ⟨T, ?_, minor_analytic (T := T) ha jp b c, ?_, ?_, ?_⟩
  · obtain ⟨ep, _, hp, _⟩ := p
    obtain ⟨en, _, hn, _⟩ := n
    filter_upwards [he, hp.continuousAt.eventually_ne (ep.trans_ne x),
      hn.continuousAt.eventually_ne (en.trans_ne y)] with k t a b
    exact ⟨t.1, t.2.2.1, a, b⟩
  · exact ((minor_analytic (T := T) ha jn b c).div
      (minor_analytic (T := T) ha jp b c) (p.1.trans_ne x)).neg
  · exact (congrArg Neg.neg q.1).trans (eq.eq_of_nhds.trans neutral)
  · obtain ⟨_, _, h₁, h₂⟩ := q
    exact (h₂.neg.unique (slope.congr_of_eventuallyEq eq)) ▸ h₁.neg

def signedWronskian (μ ρ : ℂ) (H D G E : Bidisk) (a : ℝ) (k : ℂ) :=
  let L := signedColumn (-μ) ρ G E k
  let U := signedColumn μ ρ H D k
  L a * deriv U a - deriv L a * U a

theorem signed_basis {μ ρ : ℂ} {H D G E : Bidisk} {a : ℝ}
    (ha : 0 < a) (hn : μ ≠ 0) (hp : Gamma (1 + 2 * μ) ≠ 0)
    (hm : Gamma (1 + 2 * -μ) ≠ 0)
    (jp : ColumnAgreement μ ρ H D a) (jn : ColumnAgreement (-μ) ρ G E a) :
    signedWronskian μ ρ H D G E a 0 = 2 * μ ∧
      ∀ᶠ k in 𝓝 0, signedWronskian μ ρ H D G E a k ≠ 0 := by
  obtain ⟨b, c, _, e, _, r, _⟩ := jp
  obtain ⟨d, f, _, l, _, s, _⟩ := jn
  have he : signedWronskian μ ρ H D G E a 0 = 2 * μ := by
    unfold signedWronskian
    dsimp only
    rw [e, r, l, s]
    exact column_wronskian μ 0 ha hp hm
  have h : AnalyticAt ℂ (signedWronskian μ ρ H D G E a) 0 :=
    (d.mul c).sub (f.mul b)
  exact ⟨he, h.continuousAt.eventually_ne (he.trans_ne (mul_ne_zero two_ne_zero hn))⟩

theorem connection_data {μ ρ : ℂ} {H D G E : Bidisk} {a : ℝ} {k : ℂ} {T : ℂ → RayOp}
    (hw : signedWronskian μ ρ H D G E a k ≠ 0)
    (hm : signedMinor μ ρ H D a T k ≠ 0) :
    let L := signedColumn (-μ) ρ G E k
    let U := signedColumn μ ρ H D k
    let g := connectionRatio μ ρ H D G E a T k
    let v := rayValue a (resolved T k)
    let x := decay k a * v a
    let y := decay k a * (deriv v a - drag k a * v a)
    (x, y) ≠ (0, 0) ∧ (L a + g * U a, deriv L a + g * deriv U a) ≠ (0, 0) ∧
      ∃ c : ℂ, c = signedMinor μ ρ H D a T k / signedWronskian μ ρ H D G E a k ∧
      c ≠ 0 ∧ x = c * (L a + g * U a) ∧
        y = c * (deriv L a + g * deriv U a) := by
  intro L U g v x y
  change L a * deriv U a - deriv L a * U a ≠ 0 at hw
  change x * deriv U a - y * U a ≠ 0 at hm
  have hg : g = -((x * deriv L a - y * L a) / (x * deriv U a - y * U a)) := rfl
  refine ⟨?_, ?_, (x * deriv U a - y * U a) / (L a * deriv U a - deriv L a * U a), rfl,
    div_ne_zero hm hw, ?_, ?_⟩
  · intro h
    obtain ⟨hx, hy⟩ := Prod.mk.inj h
    exact hm (by rw [hx, hy]; ring)
  · intro h
    obtain ⟨hx, hy⟩ := Prod.mk.inj h
    exact hw (by linear_combination deriv U a * hx - U a * hy)
  · rw [div_mul_eq_mul_div, eq_div_iff hw]
    rw [← neg_div, eq_div_iff hm] at hg
    linear_combination -U a * hg
  · rw [div_mul_eq_mul_div, eq_div_iff hw]
    rw [← neg_div, eq_div_iff hm] at hg
    linear_combination -deriv U a * hg

theorem inner_data_ne_zero {s : ℂ} {H D Q G E T : Bidisk} {p : ℂ × ℂ}
    {z r : ℂ} (hr : r ≠ 0) (hn : determinant s H D Q G E T p z ≠ 0) (c : ℂ) :
    let L := logColumn (-s) G E p z
    let U := logColumn s H D p z
    let A := logSlope (-s) G E T p z
    let B := logSlope s H D Q p z
    (exp (z / 2) * L + c * (exp (z / 2) * U),
      exp (z / 2) / r * (A + L / 2) + c * (exp (z / 2) / r * (B + U / 2))) ≠ (0, 0) := by
  intro L U A B h
  obtain ⟨hx, hy⟩ := Prod.mk.inj h
  apply radial_determinant s H D Q G E T p z r hr hn
  change exp (z / 2) * U * (exp (z / 2) / r * (A + L / 2)) -
    exp (z / 2) / r * (B + U / 2) * (exp (z / 2) * L) = 0
  linear_combination exp (z / 2) * U * hy - exp (z / 2) / r * (B + U / 2) * hx

theorem inner_vectors {μ C : ℝ} (lo : 327 / 100 ≤ C) (hi : C ≤ 328 / 100)
    (hm : 2 < μ) (hiμ : μ ^ 2 = 6 + (C - 4) ^ 2 / 64) (hb : indicialBase C ≠ 0) :
    ∀ᶠ ρ : ℂ in 𝓝[≠] 0, ∃ u H D G E Q T : Bidisk,
      PhysicalSeries C ρ u ∧ ColumnAt (2 * μ) u H D ∧ ColumnAt (-(2 * μ)) u G E ∧
      ∀ᶠ r : ℝ in atTop, ∀ᶠ κ : ℂ in 𝓝 0,
        let p := ((r : ℂ)⁻¹ / ρ, κ * r / ρ)
        let L := logColumn (-(2 * μ)) G E p 0
        let U := logColumn (2 * μ) H D p 0
        let A := logSlope (-(2 * μ)) G E T p 0
        let B := logSlope (2 * μ) H D Q p 0
        HasDerivAt (logColumn (-(2 * μ)) G E p) A 0 ∧
          HasDerivAt (logColumn (2 * μ) H D p) B 0 ∧
          ∀ c : ℂ, (L + c * U,
            (r : ℂ)⁻¹ * (A + L / 2) + c * ((r : ℂ)⁻¹ * (B + U / 2))) ≠ (0, 0) := by
  filter_upwards [small_resonance lo hi hm hiμ hb] with ρ h
  obtain ⟨u, H, D, G, E, Q, T, hu, hp, hn, _, _, _, _, _, e⟩ := h
  refine ⟨u, H, D, G, E, Q, T, hu, hp, hn, ?_⟩
  filter_upwards [e, eventually_gt_atTop 0] with r f hr
  filter_upwards [f] with κ d
  refine ⟨d.2.2.1, d.2.1, fun c => ?_⟩
  simpa using inner_data_ne_zero (ofReal_ne_zero.mpr hr.ne') d.1 c

end

end GororobaMath.Cataldo
