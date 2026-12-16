/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.Analysis.CataldoMatching

/-!
# Analytic transport across a finite radial interval

The affine change x = a + (b − a)t maps either orientation to the unit
interval. The Volterra kernel contains the squared interval length.
The initial slope carries one signed length and the final slope divides
by that same length. Analyticity concerns stiffness and energy jointly.
-/

@[expose] public section
open Complex Filter Topology Set
namespace GororobaMath.Cataldo
open Physical
noncomputable section

def stepKernel (V : TailData) (x : UnitPoint) (t : ℝ) :=
  (max (x.1 - t) 0 : ℝ) * IccExtend zero_le_one V t

theorem segment_operator (V : TailData) :
    ∃ T : TailData →L[ℂ] TailData, VolterraBound T ‖V‖ ∧
      ∀ f x, T f x = ∫ t in (0 : ℝ)..x.1, stepKernel V x t * IccExtend zero_le_one f t := by
  have h : KernelSolution (stepKernel V) ‖V‖ 0 := by
    apply solve_kernel _ _ (norm_nonneg _)
    · intro x
      exact (continuous_ofReal.comp ((continuous_const.sub continuous_id).max continuous_const)).mul
        (continuous_IccExtend_iff.mpr V.continuous)
    · intro t _
      unfold stepKernel
      fun_prop
    · intro x t ht
      unfold stepKernel
      rw [norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
      have le : max (x.val - t) 0 ≤ 1 :=
        max_le ((sub_le_self _ ht.1.le).trans x.2.2) zero_le_one
      exact (mul_le_of_le_one_left (norm_nonneg _) le).trans (V.norm_coe_le_norm _)
    · intro x t ht
      simp [stepKernel, max_eq_right (sub_nonpos.mpr ht.1.le)]
  obtain ⟨T,b,e,_⟩ := h
  exact ⟨T,b,e⟩

theorem segment_solution {p : ℂ × ℂ} {V g : ℂ × ℂ → TailData}
    (hv : AnalyticAt ℂ V p) (hg : AnalyticAt ℂ g p) :
    ∃ F : ℂ × ℂ → TailData, AnalyticAt ℂ F p ∧ ∀ b, ∀ f : TailData,
      (∀ x : UnitPoint, f x = g b x + ∫ t in (0 : ℝ)..x.1,
        stepKernel (V b) x t * IccExtend zero_le_one f t) ↔ f = F b := by
  obtain ⟨J,_,ej⟩ := segment_operator 1
  let m : TailData →L[ℂ] TailData →L[ℂ] TailData := ContinuousLinearMap.mul ℂ TailData
  let T := fun b => J.comp (m (V b))
  have h (b) : VolterraBound (T b) ‖V b‖ ∧ ∀ f x, T b f x =
      ∫ t in (0 : ℝ)..x.1, stepKernel (V b) x t * IccExtend zero_le_one f t := by
    obtain ⟨A,bnd,eq⟩ := segment_operator (V b)
    have e : T b = A := by
      ext f x
      change J (V b * f) x = A f x
      rw [ej,eq]
      apply intervalIntegral.integral_congr
      intro t _
      simp [stepKernel,IccExtend,mul_assoc]
    rw [e]
    exact ⟨bnd,eq⟩
  have atT : AnalyticAt ℂ T p := by
    let B := ContinuousLinearMap.compL ℂ TailData TailData TailData J
    have am : AnalyticAt ℂ m (V p) := by apply ContinuousLinearMap.analyticAt
    have aB : AnalyticAt ℂ B (m (V p)) := by apply ContinuousLinearMap.analyticAt
    exact aB.comp (f := fun b => m (V b)) (am.comp hv)
  have unit := volterra_unit (norm_nonneg _) (h p).1
  have inv : AnalyticAt ℂ Ring.inverse (1 - T p) :=
    analyticAt_inverse (𝕜 := ℂ) (A := TailData →L[ℂ] TailData) unit.unit
  have app : AnalyticAt ℂ (fun q : (TailData →L[ℂ] TailData) × TailData => q.1 q.2)
      (Ring.inverse (1 - T p),g p) := by
    exact ContinuousLinearMap.analyticAt_bilinear (𝕜 := ℂ) (E := TailData →L[ℂ] TailData)
      (F := TailData) (G := TailData) (ContinuousLinearMap.id ℂ _) _
  have i := inv.comp (f := fun b => 1 - T b) (analyticAt_const.sub atT)
  refine ⟨fun b => Ring.inverse (1 - T b) (g b),
    app.comp (f := fun b => (Ring.inverse (1 - T b),g b)) (i.prod hg),?_⟩
  intro b f
  rw [← (outgoing_solution (norm_nonneg _) (h b).1 (g b)).2 f]
  exact ⟨fun e => ContinuousMap.ext fun x => by rw [e x,← (h b).2]; rfl,
    fun e x => by rw [← (h b).2]; exact congrArg (fun v : TailData => v x) e⟩

def segmentPrimitive (F : TailData) (x : ℝ) :=
  ∫ t in (0 : ℝ)..x, IccExtend zero_le_one F t

def segmentPosition (y v : ℂ) (F : TailData) (x : ℝ) :=
  y + x * v + (x * segmentPrimitive F x -
    ∫ t in (0 : ℝ)..x, (t : ℂ) * IccExtend zero_le_one F t)

theorem segment_equation {V f : TailData} {y v : ℂ}
    (h : ∀ x : UnitPoint, f x = y + x.val * v + ∫ t in (0 : ℝ)..x.1,
      stepKernel V x t * IccExtend zero_le_one f t) :
    let Y := segmentPosition y v (V * f)
    let P := fun x => v + segmentPrimitive (V * f) x
    Y 0 = y ∧ P 0 = v ∧ ∀ x : UnitPoint, Y x = f x ∧
      HasDerivAt Y (P x) x ∧ HasDerivAt P (V x * Y x) x := by
  let F := IccExtend zero_le_one (V * f)
  have c : Continuous F := continuous_IccExtend_iff.mpr (V * f).continuous
  have d : Continuous (fun t : ℝ => (t : ℂ) * F t) := continuous_ofReal.mul c
  refine ⟨by simp [segmentPosition],by simp [segmentPrimitive],?_⟩
  intro x
  have eq : segmentPosition y v (V * f) x = f x := by
    rw [h x,segmentPosition,segmentPrimitive,← intervalIntegral.integral_const_mul]
    have cp : Continuous (fun t => (x.val : ℂ) * F t) := continuous_const.mul c
    rw [← intervalIntegral.integral_sub
      (cp.intervalIntegrable _ _) (d.intervalIntegrable _ _)]
    congr 1
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le x.2.1] at ht
    simp [stepKernel,max_eq_left (sub_nonneg.mpr ht.2),F,IccExtend,sub_mul,mul_assoc]
  have prim : HasDerivAt (segmentPrimitive (V * f)) (F x) x :=
    intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _)
      (c.stronglyMeasurableAtFilter _ _) c.continuousAt
  have mom : HasDerivAt (fun r => ∫ t in (0 : ℝ)..r, (t : ℂ) * F t) (x.val * F x) x :=
    intervalIntegral.integral_hasDerivAt_right (d.intervalIntegrable _ _)
      (d.stronglyMeasurableAtFilter _ _) d.continuousAt
  refine ⟨eq,?_,?_⟩
  · have dx := Complex.ofRealCLM.hasDerivAt (x := (x : ℝ))
    convert ((dx.mul_const v).const_add y).add ((dx.mul prim).sub mom) using 1
    · rfl
    · simp
  · rw [eq]
    have e : F x = V x * f x := by
      unfold F
      rw [IccExtend_of_mem _ _ x.property]
      rfl
    rw [← e]
    exact prim.const_add v

theorem segment_end {p : ℂ × ℂ} {V : ℂ × ℂ → TailData} {y v : ℂ × ℂ → ℂ}
    (hv : AnalyticAt ℂ V p) (hy : AnalyticAt ℂ y p) (hd : AnalyticAt ℂ v p) :
    ∃ Y P : ℂ × ℂ → ℝ → ℂ, AnalyticAt ℂ (fun b => Y b 1) p ∧
      AnalyticAt ℂ (fun b => P b 1) p ∧ ∀ b, Y b 0 = y b ∧ P b 0 = v b ∧
      ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt (Y b) (P b x) x ∧
        HasDerivAt (P b) (IccExtend zero_le_one (V b) x * Y b x) x := by
  let X : TailData := ⟨fun x => x.val,by fun_prop⟩
  let g := fun b => y b • (1 : TailData) + v b • X
  have ag : AnalyticAt ℂ g p := (hy.smul analyticAt_const).add (hd.smul analyticAt_const)
  obtain ⟨f,af,eq⟩ := segment_solution hv ag
  let Y := fun b => segmentPosition (y b) (v b) (V b * f b)
  let P := fun b x => v b + segmentPrimitive (V b * f b) x
  have data (b) : Y b 0 = y b ∧ P b 0 = v b ∧ ∀ x : UnitPoint, Y b x = f b x ∧
      HasDerivAt (Y b) (P b x) x ∧ HasDerivAt (P b) (V b x * Y b x) x := by
    apply segment_equation
    intro x
    simpa [g,X,smul_eq_mul,mul_comm (v b)] using (eq b (f b)).mpr rfl x
  refine ⟨Y,P,?_,?_,?_⟩
  · let t : UnitPoint := ⟨1,zero_le_one,le_rfl⟩
    have e : (fun b => Y b 1) = fun b => f b t := funext fun b => ((data b).2.2 t).1
    rw [e]
    exact ((ContinuousMap.evalCLM ℂ (M := ℂ) t).analyticAt _).comp af
  · have c (w : TailData) : Continuous (IccExtend zero_le_one w) :=
      continuous_IccExtend_iff.mpr w.continuous
    let L : TailData →L[ℂ] ℂ := LinearMap.mkContinuous
      { toFun := fun w => segmentPrimitive w 1
        map_add' := by
          intro w u
          unfold segmentPrimitive
          rw [← intervalIntegral.integral_add ((c w).intervalIntegrable _ _)
            ((c u).intervalIntegrable _ _)]
          rfl
        map_smul' := by
          intro k w
          change segmentPrimitive (k • w) 1 = k • segmentPrimitive w 1
          unfold segmentPrimitive
          rw [← intervalIntegral.integral_smul]
          rfl } 1 (by
        intro w
        change ‖∫ t in (0 : ℝ)..1, IccExtend zero_le_one w t‖ ≤ 1 * ‖w‖
        refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one
          (g := fun _ => ‖w‖) (Eventually.of_forall fun _ _ => w.norm_coe_le_norm _)
          intervalIntegrable_const).trans ?_
        simp)
    have al : AnalyticAt ℂ L (V p * f p) := by apply ContinuousLinearMap.analyticAt
    exact hd.add (al.comp (f := fun b => V b * f b) (hv.mul af))
  · intro b
    refine ⟨(data b).1,(data b).2.1,fun x hx => ?_⟩
    rw [IccExtend_of_mem _ _ hx]
    exact ((data b).2.2 ⟨x,hx⟩).2

def segmentV (C z x : ℂ) :=
  exteriorNumerator C 1 x / (576 * (x + 1) ^ 2 * (3 * x + 4) ^ 2 * x ^ 2) +
    z / 3 * (1 + 4 / 3 / x)

theorem segment_family (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (p : ℂ × ℂ) :
    ∃ V : ℂ × ℂ → TailData, AnalyticAt ℂ V p ∧ ∀ q, ∀ t : UnitPoint,
      V q t = ((b - a : ℝ) : ℂ) ^ 2 * segmentV q.1 q.2 (↑(a + (b - a) * t.val) : ℂ) := by
  let x := fun t : UnitPoint => (↑(a + (b - a) * t.val) : ℂ)
  have pos (t : UnitPoint) : 0 < (x t).re := by
    simp only [x, ofReal_re]
    rcases le_total a b with h | h
    · exact add_pos_of_pos_of_nonneg ha (mul_nonneg (sub_nonneg.mpr h) t.2.1)
    · nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr t.2.2)]
  have n (t) : x t ≠ 0 := slitPlane_ne_zero (Or.inl (pos t))
  have o (t) : x t + 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at this
    linarith [pos t]
  have r (t) : 3 * x t + 4 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    norm_num at this
    linarith [pos t]
  let S (C z : ℂ) : TailData :=
    ⟨fun t => ((b - a : ℝ) : ℂ) ^ 2 * segmentV C z (x t), by
      have cx : Continuous x := by unfold x; fun_prop
      unfold segmentV exteriorNumerator
      fun_prop (disch := first | apply n | apply o | apply r | intro t; simp [n,o,r])⟩
  let V := fun q : ℂ × ℂ =>
    (1 - q.1 ^ 2 - q.2) • S 0 0 + ((q.1 ^ 2 + q.1) / 2) • S 1 0 +
      ((q.1 ^ 2 - q.1) / 2) • S (-1) 0 + q.2 • S 0 1
  refine ⟨V,?_,?_⟩
  · have u : AnalyticAt ℂ (fun q : ℂ × ℂ => q.1) p := analyticAt_fst
    have v : AnalyticAt ℂ (fun q : ℂ × ℂ => q.2) p := analyticAt_snd
    exact (((((analyticAt_const.sub (u.pow 2)).sub v).smul analyticAt_const).add
      (((u.pow 2).add u).div_const.smul analyticAt_const)).add
      (((u.pow 2).sub u).div_const.smul analyticAt_const)).add (v.smul analyticAt_const)
  · intro q t
    change V q t = ((b - a : ℝ) : ℂ) ^ 2 * segmentV q.1 q.2 (x t)
    simp only [V,S,ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul,
      ContinuousMap.coe_mk]
    generalize x t = X
    unfold segmentV exteriorNumerator
    ring

theorem segment_transport {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b)
    {p : ℂ × ℂ} {y v : ℂ × ℂ → ℂ} (hy : AnalyticAt ℂ y p) (hv : AnalyticAt ℂ v p) :
    ∃ Y P : ℂ × ℂ → ℝ → ℂ, AnalyticAt ℂ (fun q => Y q b) p ∧
      AnalyticAt ℂ (fun q => P q b) p ∧ ∀ q, Y q a = y q ∧ P q a = v q ∧
      ∀ k : ℂ, q.2 = 3 * k ^ 2 → ∀ x ∈ uIcc a b, HasDerivAt (Y q) (P q x) x ∧
        HasDerivAt (P q) (radialPotential q.1 0 k x * Y q x) x := by
  obtain ⟨V,av,eq⟩ := segment_family a b ha hb p
  let d := b - a
  have nd : d ≠ 0 := sub_ne_zero.mpr hne.symm
  have nc : (d : ℂ) ≠ 0 := ofReal_ne_zero.mpr nd
  obtain ⟨F,G,af,ag,sol⟩ := segment_end av hy ((analyticAt_const (v := (d : ℂ))).mul hv)
  let t := fun x : ℝ => (x - a) / d
  have ta : t a = 0 := by simp [t]
  have tb : t b = 1 := div_self nd
  refine ⟨fun q x => F q (t x),fun q x => G q (t x) / d,by simpa only [tb] using af,
    by simp only [tb]; exact ag.div_const,?_⟩
  intro q
  obtain ⟨i,j,h⟩ := sol q
  dsimp only
  refine ⟨by rwa [ta],by rw [ta,j]; simp [nc],?_⟩
  intro k hk x hx
  have mem : t x ∈ Icc (0 : ℝ) 1 := by
    rw [mem_uIcc] at hx
    unfold t d
    rcases hx with h | h
    · have lt := hne.lt_of_le (h.1.trans h.2)
      exact ⟨div_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr lt.le),
        (div_le_one (sub_pos.mpr lt)).mpr (by linarith)⟩
    · have lt := hne.symm.lt_of_le (h.1.trans h.2)
      exact ⟨div_nonneg_of_nonpos (sub_nonpos.mpr h.2) (sub_nonpos.mpr lt.le),
        (div_le_iff_of_neg (sub_neg.mpr lt)).mpr (by linarith)⟩
  have back : a + (b - a) * t x = x := by
    change a + d * ((x - a) / d) = x
    field_simp
    ring
  have dt : HasDerivAt t (1 / d) x := ((hasDerivAt_id' x).sub_const a).div_const d
  obtain ⟨df,dg⟩ := h (t x) mem
  rw [IccExtend_of_mem _ _ mem,eq q ⟨t x,mem⟩] at dg
  simp only [back,hk,segmentV] at dg
  constructor
  · convert df.scomp x dt using 1
    · rfl
    simp [Complex.real_smul,div_eq_mul_inv,mul_comm]
  · convert (dg.scomp x dt).div_const (d : ℂ) using 1
    · rfl
    simp only [radialPotential,add_zero,real_smul,ofReal_div,ofReal_one]
    change _ = _ / (d : ℂ)
    unfold d at *
    field_simp

theorem throat_transport (C z : ℂ) {a : ℝ} (ha : 0 < a) :
    ∃ ε : ℂ, ε ≠ 0 ∧ ∃ H G : ℂ × ℂ → Bidisk, ∃ δ : ℝ, 0 < δ ∧
      (∀ᶠ p in 𝓝 (C,z), throatFactor ε (H p) 0 = 1 ∧ throatFactor ε (G p) 0 = 1 ∧
        ∀ k : ℂ, p.2 = 3 * k ^ 2 →
        ∀ x ∈ halfDisk δ,
          let f := throatMode (3 / 2) ε (H p)
          let g := throatMode (-(3 / 2)) ε (G p)
          HasDerivAt f (deriv f x) x ∧ HasDerivAt g (deriv g x) x ∧
          HasDerivAt (deriv f) (radialPotential p.1 0 k x * f x) x ∧
          HasDerivAt (deriv g) (radialPotential p.1 0 k x * g x) x ∧
          f x * deriv g x - deriv f x * g x = 3 / 2) ∧
      ∀ᶠ b : ℝ in 𝓝[>] 0, b < a ∧ (b : ℂ) ∈ halfDisk δ ∧
        ∀ y v : ℂ × ℂ → ℂ, AnalyticAt ℂ y (C,z) → AnalyticAt ℂ v (C,z) →
        ∃ Y P : ℂ × ℂ → ℝ → ℂ, ∃ A : ℂ × ℂ → ℂ × ℂ, AnalyticAt ℂ A (C,z) ∧
          (∀ q, Y q a = y q ∧ P q a = v q ∧
            ∀ k : ℂ, q.2 = 3 * k ^ 2 → ∀ x ∈ Icc b a, HasDerivAt (Y q) (P q x) x ∧
              HasDerivAt (P q) (radialPotential q.1 0 k x * Y q x) x) ∧
          ∀ᶠ p in 𝓝 (C,z), ∀ S Q : ℂ,
            let f := throatMode (3 / 2) ε (H p)
            let g := throatMode (-(3 / 2)) ε (G p)
            (S * f b + Q * g b = Y p b ∧ S * deriv f b + Q * deriv g b = P p b) ↔
              (S,Q) = A p := by
  obtain ⟨ε,he,H,G,δ,hd,col,coord⟩ := throat_coordinates C z
  refine ⟨ε,he,H,G,δ,hd,col,?_⟩
  have lim : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  filter_upwards [lim.eventually coord,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ha),mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd)]
    with b co pos ba bd
  have hb : 0 < b := pos
  refine ⟨ba,⟨hb,by simpa [norm_real,Real.norm_eq_abs,abs_of_pos hb] using bd⟩,?_⟩
  intro y v ay av
  obtain ⟨Y,P,u,w,ode⟩ := segment_transport ha hb (ne_of_gt ba) ay av
  obtain ⟨A,aa,h⟩ := co (ofReal_mem_slitPlane.mpr hb) _ _ u w
  refine ⟨Y,P,A,aa,?_,h⟩
  rwa [uIcc_of_ge ba.le] at ode

end
end GororobaMath.Cataldo
