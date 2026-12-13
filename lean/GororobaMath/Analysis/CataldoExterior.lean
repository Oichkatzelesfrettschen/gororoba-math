/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Tactic.Abel

/-!
# Analytic exterior columns

Moving the linear forcing to the target leaves the identity as the derivative
of the augmented map. Its analytic inverse solves the two coupled equations
in a Banach space with bounded bilinear multiplication.
The scaled potential is an independent parameter.
-/

@[expose] public section

open Filter Topology

namespace GororobaMath.Cataldo

private theorem invert_near_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {F : E → E}
    (ha : AnalyticAt ℂ F 0) (hz : F 0 = 0)
    (hd : HasFDerivAt F (ContinuousLinearMap.id ℂ E) 0) :
    ∃ G : E → E, AnalyticAt ℂ G 0 ∧ G 0 = 0 ∧
      (∀ᶠ x in 𝓝 0, F (G x) = x) ∧ (∀ᶠ x in 𝓝 0, G (F x) = x) := by
  let i := ContinuousLinearEquiv.refl ℂ E
  have h : HasStrictFDerivAt F i.toContinuousLinearMap 0 := by
    have hs := ha.hasStrictFDerivAt
    rw [hd.fderiv] at hs
    exact hs
  let R := h.toOpenPartialHomeomorph F
  have h0 : 0 ∈ R.source := h.mem_toOpenPartialHomeomorph_source
  obtain ⟨p, hp⟩ := ha
  have h1 : p 1 = (continuousMultilinearCurryFin1 ℂ E E).symm i := by
    apply (continuousMultilinearCurryFin1 ℂ E E).injective
    rw [LinearIsometryEquiv.apply_symm_apply, ← hp.fderiv_eq, hd.fderiv]
    rfl
  have hg : AnalyticAt ℂ R.symm (F 0) :=
    (R.hasFPowerSeriesAt_symm h0 hp h1).analyticAt
  have ht : F 0 ∈ R.target := R.map_source h0
  have hinv : R.symm (F 0) = 0 := R.left_inv h0
  rw [hz] at hg ht hinv
  refine ⟨R.symm, hg, hinv, ?_, ?_⟩
  · filter_upwards [R.open_target.mem_nhds ht] with x hx using R.right_inv hx
  · filter_upwards [R.open_source.mem_nhds h0] with x hx using R.left_inv hx

section Columns

variable {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup A] [NormedSpace ℂ A]

variable (mul : A →L[ℂ] A →L[ℂ] A)

private theorem bilinear {u v : E → A}
    (hu : AnalyticAt ℂ u 0) (hv : AnalyticAt ℂ v 0) :
    AnalyticAt ℂ (fun x => mul (u x) (v x)) 0 :=
  (mul.analyticAt_bilinear _).comp (hu.prod hv)

private theorem vanish_product {u v : E → A}
    (hu : AnalyticAt ℂ u 0) (hv : AnalyticAt ℂ v 0)
    (u0 : u 0 = 0) (v0 : v 0 = 0) :
    HasFDerivAt (fun x => mul (u x) (v x)) (0 : E →L[ℂ] A) 0 := by
  have h := ((mul.analyticAt _).comp hu).hasStrictFDerivAt.hasFDerivAt.clm_apply
    hv.hasStrictFDerivAt.hasFDerivAt
  convert! h using 1
  · ext
    simp [Function.comp_def, u0, v0]

/-- Augment the unknown column and exponent with the input potential.
In the column equations the second multiplier composes the inverse
with the logarithmic derivative and acts directly on h. The diagonal
multiplier includes division by twice the unperturbed exponent. -/
noncomputable def columnMap (a b j : A →L[ℂ] A) (n : ℂ) (x : A × A × A) :
    A × A × A :=
  let u := x.1
  let h := x.2.1
  let d := x.2.2
  x + (0, mul (d + d) (b h) + mul (n • d + mul d d) (a h) - a (mul u h), j (mul d d - mul u h))

private theorem column_regular (a b j : A →L[ℂ] A) (n : ℂ) :
    AnalyticAt ℂ (columnMap mul a b j n) 0 ∧
    HasFDerivAt (columnMap mul a b j n) (ContinuousLinearMap.id ℂ _) 0 := by
  let X := A × A × A
  have u : AnalyticAt ℂ (fun x : X => x.1) 0 := analyticAt_fst
  have h : AnalyticAt ℂ (fun x : X => x.2.1) 0 := analyticAt_fst.comp analyticAt_snd
  have d : AnalyticAt ℂ (fun x : X => x.2.2) 0 := analyticAt_snd.comp analyticAt_snd
  have bh := (b.analyticAt _).comp h
  have ah := (a.analyticAt _).comp h
  have e := ((analyticAt_const (v := n)).smul d).add (bilinear mul d d)
  constructor
  · exact analyticAt_id.add ((analyticAt_const (v := (0 : A))).prod
      (((bilinear mul (d.add d) bh).add (bilinear mul e ah))
        |>.sub ((a.analyticAt _).comp (bilinear mul u h)) |>.prod
        ((j.analyticAt _).comp ((bilinear mul d d).sub (bilinear mul u h)))))
  · have first := vanish_product mul (d.add d) bh (by simp) (by simp)
    have second := vanish_product mul e ah (by simp) (by simp)
    have uh := vanish_product mul u h rfl rfl
    have dd := vanish_product mul d d rfl rfl
    have r := (first.add second).sub ((a.hasFDerivAt).comp 0 uh)
    have s := (j.hasFDerivAt).comp 0 (dd.sub uh)
    have out := (hasFDerivAt_id (𝕜 := ℂ) (0 : X)).add
      ((hasFDerivAt_const (𝕜 := ℂ) (0 : A) (0 : X)).prodMk (r.prodMk s))
    convert! out using 1
    · ext <;> simp [X]

/-- For all sufficiently small potentials the two column equations have
an analytic solution vanishing at zero. The same inverse recovers every
nearby input, which gives local uniqueness. -/
theorem exterior_columns [CompleteSpace A] (a b j : A →L[ℂ] A) (n : ℂ) :
    ∃ G : A × A × A → A × A × A, AnalyticAt ℂ G 0 ∧ G 0 = 0 ∧
      (∀ᶠ x in 𝓝 0, G (columnMap mul a b j n x) = x) ∧
      ∀ᶠ u in 𝓝 0, let x := G (u, a u, j u)
                     let h := x.2.1
                     let d := x.2.2
                     x.1 = u ∧
                       h = a (u + mul u h) - mul (d + d) (b h) - mul (n • d + mul d d) (a h) ∧
                       d = j (u + mul u h - mul d d) := by
  obtain ⟨ha, hd⟩ := column_regular mul a b j n
  obtain ⟨G, hg, hz, hr, hl⟩ :=
    invert_near_zero ha (by simp [columnMap]) hd
  refine ⟨G, hg, hz, hl, ?_⟩
  have ht : Tendsto (fun u => (u, a u, j u)) (𝓝 0) (𝓝 0) := by
    have c : Continuous (fun u => (u, a u, j u)) := by fun_prop
    simpa using! c.tendsto 0
  filter_upwards [ht.eventually hr] with u hu
  generalize G (u, a u, j u) = x at *
  obtain ⟨v, h, d⟩ := x
  simp only [columnMap, Prod.mk_add_mk, add_zero, Prod.mk.injEq, map_sub] at hu
  obtain ⟨rfl, hh, hd'⟩ := hu
  refine ⟨rfl, ?_, ?_⟩
  · rw [map_add a]
    rw [← hh]
    abel
  · simp only [map_sub, map_add]
    rw [← hd']
    abel

end Columns

end GororobaMath.Cataldo
