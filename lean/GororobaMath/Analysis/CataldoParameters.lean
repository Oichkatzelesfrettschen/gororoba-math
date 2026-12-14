/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.Analysis.CataldoTranslation
public import GororobaMath.Analysis.CataldoSymmetry

/-!
# Analytic dependence in the coefficient norm

A weighted backward shift removes one degree at a time. Its resolvent
recovers evaluation by reading the constant mode. The same operator
inversion constructs the three reciprocal factors of the input.
-/

@[expose] public section

open Filter Topology
open scoped lp

namespace GororobaMath.Cataldo

noncomputable section

abbrev BidiskOp := Bidisk →L[ℂ] Bidisk

theorem bidisk_basis_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f g : Bidisk →L[ℂ] F} (h : ∀ i, f (monomial i) = g (monomial i)) : f = g := by
  apply lp.ext_continuousLinearMap (by simp)
  intro i
  apply ContinuousLinearMap.ext
  intro c
  have hs : lp.single (E := fun _ : ℕ × ℕ => ℂ) 1 i c = c • monomial i := by
    ext j
    by_cases hj : j = i
    · simp [hj, monomial]
    · simp [monomial, Pi.single_eq_of_ne hj]
  change f (lp.single 1 i c) = g (lp.single 1 i c)
  rw [hs, map_smul, map_smul, h]

private theorem lift_basis (K : ℕ × ℕ → Bidisk) (h : ∀ i, ‖K i‖ ≤ 1) (i) :
    liftFamily K h (monomial i) = K i := by
  change ∑' j, monomial i j • K j = K i
  rw [tsum_eq_single i]
  · simp [monomial]
  · intro j hj
    simp [monomial, Pi.single_eq_of_ne hj]

def lowerT (i : ℕ × ℕ) := if i.1 = 0 then (0 : Bidisk) else monomial (i.1 - 1, i.2)
def lowerY (i : ℕ × ℕ) :=
  if i.1 = 0 ∧ i.2 ≠ 0 then monomial (0, i.2 - 1) else (0 : Bidisk)

def peel (p : ℂ × ℂ) : BidiskOp :=
  p.1 • liftFamily lowerT (B := 1) (by intro i; unfold lowerT; split <;> simp [mono_norm]) +
  p.2 • liftFamily lowerY (B := 1) (by intro i; unfold lowerY; split <;> simp [mono_norm])

def readZero := lp.evalCLM ℂ (fun _ : ℕ × ℕ => ℂ) 1 (0, 0)

/-- Evaluation as an analytic operator near the origin. -/
def readSeries (p : ℂ × ℂ) : Bidisk →L[ℂ] ℂ :=
  readZero.comp (Ring.inverse (1 - peel p))

private theorem peel_analytic : AnalyticAt ℂ peel 0 := by
  exact (analyticAt_fst.smul analyticAt_const).add (analyticAt_snd.smul analyticAt_const)

theorem read_analytic : AnalyticAt ℂ readSeries 0 := by
  have hi : AnalyticAt ℂ Ring.inverse ((fun p => (1 : BidiskOp) - peel p) 0) := by
    simpa [peel] using (analyticAt_inverse (𝕜 := ℂ) (1 : BidiskOpˣ))
  have ha : AnalyticAt ℂ (fun p => (1 : BidiskOp) - peel p) 0 := analyticAt_const.sub peel_analytic
  exact ((ContinuousLinearMap.compL ℂ Bidisk Bidisk ℂ readZero).analyticAt _).comp
    (hi.fun_comp (f := fun p => (1 : BidiskOp) - peel p) (x := (0 : ℂ × ℂ)) ha)

private theorem basis_sum (i : ℕ × ℕ) (t y : ℂ) :
    HasSum (fun j : ℕ × ℕ => monomial i j * (t ^ j.1 * y ^ j.2)) (t ^ i.1 * y ^ i.2) := by
  apply (hasSum_ite_eq i (t ^ i.1 * y ^ i.2)).congr_fun
  intro j
  by_cases h : i = j
  · subst j
    simp [monomial]
  · simp [monomial, Ne.symm h]

theorem read_sum : ∀ᶠ p : ℂ × ℂ in 𝓝 0, ∀ u : Bidisk,
    HasSum (fun i : ℕ × ℕ => u i * (p.1 ^ i.1 * p.2 ^ i.2)) (readSeries p u) := by
  have hu : ∀ᶠ p in 𝓝 (0 : ℂ × ℂ), IsUnit (1 - peel p) :=
    (analyticAt_const.sub peel_analytic).continuousAt.eventually
      (Units.isOpen.eventually_mem (by simp [peel]))
  filter_upwards [hu, Metric.ball_mem_nhds (0 : ℂ × ℂ) zero_lt_one] with p hp hn u
  rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff] at hn
  obtain ⟨ev, he, _, _⟩ := bidisk_evaluation _ _ hn.1.le hn.2.le
  have eval (i) := (he (monomial i)).unique (basis_sum i _ _)
  have eq : ev.comp (1 - peel p) = readZero := by
    apply bidisk_basis_eq
    have z (i) : readZero (monomial i) = if (0,0) = i then 1 else 0 := by
      change monomial i (0, 0) = _
      simp [monomial, Pi.single_apply]
    rintro ⟨_ | m, n⟩
    · cases n <;> simp [peel, lift_basis, lowerT, lowerY, eval, z, pow_succ, mul_comm]
    · simp only [peel, ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_add,
        ContinuousLinearMap.comp_smulₛₗ, RingHom.id_apply, sub_apply,
        ContinuousLinearMap.comp_apply, one_apply_eq_self, eval, pow_succ, add_apply,
        smul_apply, lift_basis, lowerT, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        add_tsub_cancel_right, smul_eq_mul, lowerY, ne_eq, false_and, map_zero, mul_zero,
        add_zero, z, Prod.mk.injEq, Nat.right_eq_add]
      ring
  have inv : (1 - peel p) (Ring.inverse (1 - peel p) u) = u := by
    change ((1 - peel p) * Ring.inverse (1 - peel p)) u = u
    rw [Ring.isUnit_iff_mul_inverse_cancel.mp hp]
    rfl
  rw [readSeries, ← eq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, inv]
  exact he u

abbrev ClosureScale := ℂ × ℂ

private def Rep (x : ClosureScale) (F : ClosureScale → ℂ → ℂ → ℂ) : Prop :=
  ∃ u : ClosureScale → Bidisk, AnalyticAt ℂ u x ∧ u x = F x 0 0 • monomial (0, 0) ∧
    ∀ᶠ p in 𝓝 x, ∀ t y : ℂ, ‖t‖ ≤ 1 → ‖y‖ ≤ 1 →
      HasSum (fun i : ℕ × ℕ => u p i * (t ^ i.1 * y ^ i.2)) (F p t y)

variable {x : ClosureScale} {F G : ClosureScale → ℂ → ℂ → ℂ}

private theorem single_rep {f : ClosureScale → ℂ} (h : AnalyticAt ℂ f x) :
    Rep x (fun p _ _ => f p) := by
  refine ⟨fun p => f p • monomial (0, 0), h.smul analyticAt_const, rfl, ?_⟩
  exact Eventually.of_forall fun p t y _ _ => by
    simpa [mul_assoc] using (basis_sum (0, 0) t y).mul_left (f p)

private theorem Rep.add (h : Rep x F) (k : Rep x G) :
    Rep x (fun p t y => F p t y + G p t y) := by
  obtain ⟨u, hu, h₀, he⟩ := h
  obtain ⟨v, hv, v₀, ve⟩ := k
  refine ⟨fun p => u p + v p, hu.add hv, by simp [h₀, v₀, add_smul], ?_⟩
  filter_upwards [he, ve] with p hp hq t y ht hy
  simpa [add_mul] using (hp t y ht hy).add (hq t y ht hy)

private theorem Rep.mul (h : Rep x F) (k : Rep x G) :
    Rep x (fun p t y => F p t y * G p t y) := by
  obtain ⟨u, hu, h₀, he⟩ := h
  obtain ⟨v, hv, v₀, ve⟩ := k
  refine ⟨fun p => cauchyProduct (u p) (v p),
    (cauchyProduct.analyticAt_bilinear _).comp (hu.prod hv), ?_, ?_⟩
  · simp [h₀, v₀, cauchy_monomial, mul_smul, smul_comm (G x 0 0) (F x 0 0)]
  filter_upwards [he, ve] with p hp hq t y ht hy
  obtain ⟨ev, e, _, m⟩ := bidisk_evaluation _ _ ht hy
  rw [(hp t y ht hy).unique (e _), (hq t y ht hy).unique (e _), ← m]
  exact e _

private theorem Rep.pow (h : Rep x F) (n : ℕ) :
    Rep x (fun p t y => F p t y ^ n) := by
  induction n with
  | zero => simpa using single_rep (x := x) (analyticAt_const (v := (1 : ℂ)))
  | succ n ih => simpa only [pow_succ] using ih.mul h

private theorem Rep.recip (h : Rep x F) (hz : F x 0 0 = 0) :
    Rep x (fun p t y => (1 + F p t y)⁻¹) := by
  obtain ⟨u, hu, h₀, he⟩ := h
  rw [hz, zero_smul] at h₀
  let A := fun p => (1 : BidiskOp) + cauchyProduct (u p)
  have ha : AnalyticAt ℂ A x := analyticAt_const.add ((cauchyProduct.analyticAt _).comp hu)
  have ha₀ : A x = 1 := by simp [A, h₀]
  have hi : AnalyticAt ℂ Ring.inverse (A x) := by
    rw [ha₀]
    exact analyticAt_inverse (𝕜 := ℂ) (1 : BidiskOpˣ)
  let e := monomial (0, 0)
  let v := fun p => Ring.inverse (A p) e
  have hv : AnalyticAt ℂ v x := ((ContinuousLinearMap.apply ℂ Bidisk e).analyticAt _).comp
    (hi.comp ha)
  refine ⟨v, hv, by simp [v, ha₀, hz, e], ?_⟩
  have unit : ∀ᶠ p in 𝓝 x, IsUnit (A p) :=
    ha.continuousAt.eventually (Units.isOpen.eventually_mem (by simp [ha₀]))
  filter_upwards [he, unit] with p hp hu' t y ht hy
  obtain ⟨ev, ee, _, m⟩ := bidisk_evaluation _ _ ht hy
  have eq : v p + cauchyProduct (u p) (v p) = e := by
    change (A p * Ring.inverse (A p)) e = e
    rw [Ring.isUnit_iff_mul_inverse_cancel.mp hu']
    rfl
  have ev₀ : ev e = 1 := by simpa using (ee e).unique (basis_sum (0, 0) t y)
  have a := congrArg ev eq
  rw [map_add, m, ev₀, ← (hp t y ht hy).unique (ee _)] at a
  have b : ev (v p) = (1 + F p t y)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [mul_add, mul_one, mul_comm (ev _)]
    exact a
  rw [← b]
  exact ee _

private theorem physical_rep {C : ℂ} (hb : indicialBase C ≠ 0) :
    Rep (C, 0) (fun p t y =>
      translatedTail p.1 (physicalShift p.1) (p.2 * t) (p.2 * y)) := by
  let x : ClosureScale := (C, 0)
  have hf : AnalyticAt ℂ (fun p : ClosureScale => p.1) x := analyticAt_fst
  have ht : Rep x (fun p t _ => p.2 * t) := by
    refine ⟨fun p => p.2 • monomial (1, 0), analyticAt_snd.smul analyticAt_const,
      by simp [x], ?_⟩
    exact Eventually.of_forall fun p t y _ _ => by
      simpa [mul_assoc] using (basis_sum (1, 0) t y).mul_left p.2
  have hy : Rep x (fun p _ y => p.2 * y) := by
    refine ⟨fun p => p.2 • monomial (0, 1), analyticAt_snd.smul analyticAt_const,
      by simp [x], ?_⟩
    exact Eventually.of_forall fun p t y _ _ => by
      simpa [mul_assoc] using (basis_sum (0, 1) t y).mul_left p.2
  have h : AnalyticAt ℂ (fun p : ClosureScale => physicalShift p.1) x :=
    AnalyticAt.comp (g := physicalShift) (shift_analytic hb) analyticAt_fst
  have r := single_rep h
  have hw := (single_rep (x := x) (analyticAt_const (v := (1 : ℂ)))).add (r.mul ht)
  have hn : Rep x (fun p t _ =>
      exteriorNumerator p.1 (p.2 * t) (1 + physicalShift p.1 * (p.2 * t))) := by
    have c₁ := single_rep (show AnalyticAt ℂ
      (fun p : ClosureScale => 576 * p.1 + 14208) x by fun_prop)
    have c₂ := single_rep (show AnalyticAt ℂ
      (fun p : ClosureScale => 144 * p.1 ^ 2 - 912 * p.1 + 55936) x by fun_prop)
    have c₃ := single_rep (show AnalyticAt ℂ
      (fun p : ClosureScale => 216 * p.1 ^ 2 - 1872 * p.1 + 75456) x by fun_prop)
    have c₄ := single_rep (show AnalyticAt ℂ
      (fun p : ClosureScale => 81 * p.1 ^ 2 - 648 * p.1 + 31104) x by fun_prop)
    exact (((((single_rep (analyticAt_const (v := (2880 : ℂ)))).mul (ht.pow 4)).add
      ((c₁.mul (ht.pow 3)).mul hw)).add ((c₂.mul (ht.pow 2)).mul (hw.pow 2))).add
      ((c₃.mul ht).mul (hw.pow 3))).add (c₄.mul (hw.pow 4))
  have p₀ := (r.mul ht).recip (by simp)
  have p₁ := ((single_rep (h.add (analyticAt_const (v := 1)))).mul ht).recip (by simp)
  have p₂ := ((single_rep (h.add (analyticAt_const (v := 4 / 3)))).mul ht).recip (by simp)
  have b := single_rep (show AnalyticAt ℂ (fun p : ClosureScale => -indicialBase p.1) x by
    unfold indicialBase
    fun_prop)
  have k (v : ℂ) := single_rep (x := x) (analyticAt_const (v := v))
  exact ((((((k (1 / 5184)).mul hn).mul (p₀.pow 2)).mul (p₁.pow 2)).mul (p₂.pow 2)).add b).add
    ((hy.pow 2).mul ((k 1).add (((k (4 / 3)).mul ht).mul p₀)))

/-- The closure and complex scale vary together. Every norm tolerance
admits a common neighborhood in both variables. -/
theorem physical_coefficients {C : ℂ} (hb : indicialBase C ≠ 0) :
    ∃ u : ClosureScale → Bidisk, AnalyticAt ℂ u (C, 0) ∧ u (C, 0) = 0 ∧
      Tendsto u (𝓝 (C, 0)) (𝓝 0) ∧
      ∀ᶠ p in 𝓝 (C, (0 : ℂ)), ∀ t y : ℂ, ‖t‖ ≤ 1 → ‖y‖ ≤ 1 →
        HasSum (fun i : ℕ × ℕ => u p i * (t ^ i.1 * y ^ i.2))
          (translatedTail p.1 (physicalShift p.1) (p.2 * t) (p.2 * y)) := by
  obtain ⟨u, hu, hz, he⟩ := physical_rep hb
  simp only [zero_mul, translated_origin, zero_smul] at hz
  exact ⟨u, hu, hz, hz ▸ hu.continuousAt.tendsto, he⟩

end

end GororobaMath.Cataldo
