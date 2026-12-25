/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Algebra.MvPolynomial.Division
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.RingTheory.Polynomial.RationalRoot
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# The real dimension of complex polynomial cones

The zero cone of one nonzero polynomial in `m ≥ 2` complex variables has Hausdorff dimension
`2 m - 2` in every neighborhood of each of its points, and its section with the quadric
`∑ z_j² = 0` has dimension `2 m - 4` for `m ≥ 3` unless the polynomial vanishes on the whole
quadric. Each statement assumes that the cone holds a nonzero point. On the sphere of the
vectors of norm `√2` each dimension drops by one.

The upper bounds cover a zero set by countably many differentiable images of subsets of `ℝ ^ d`:
where a partial derivative does not vanish, the set is a graph, and the points where all of them
vanish lie in the zero set of a polynomial of smaller degree. The lower bounds project the zeros of
a holomorphic function near one of them onto an open set, by the maximum modulus principle. The
quadric reduces to one polynomial by solving it for one coordinate.

## Main results

* `PolynomialZeroSet.PureConeDim`: the local form of pure dimension for a cone.
* `PolynomialZeroSet.pureConeDim_zeroSet`: one polynomial.
* `PolynomialZeroSet.pureConeDim_quadric_section`: one polynomial on the quadric.
-/

@[expose] public section

open Set Module Filter Topology MvPolynomial

namespace PolynomialZeroSet

section Cover

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- `S` lies in countably many images of subsets of `ℝ ^ d` under differentiable maps. -/
def SmoothCover (d : ℕ) (S : Set E) : Prop :=
  ∃ (φ : ℕ → (Fin d → ℝ) → E) (t : ℕ → Set (Fin d → ℝ)),
    (∀ n, DifferentiableOn ℝ (φ n) (t n)) ∧ S ⊆ ⋃ n, φ n '' t n

theorem SmoothCover.mono {d : ℕ} {S T : Set E} (h : SmoothCover d T) (hST : S ⊆ T) :
    SmoothCover d S := by
  obtain ⟨φ, t, h1, h2⟩ := h
  exact ⟨φ, t, h1, hST.trans h2⟩

theorem SmoothCover.dimH_le {d : ℕ} {S : Set E} (h : SmoothCover d S) : dimH S ≤ d := by
  obtain ⟨φ, t, h1, h2⟩ := h
  refine (dimH_mono h2).trans ?_
  rw [dimH_iUnion]
  refine iSup_le fun n => ((h1 n).dimH_image_le).trans ?_
  exact (dimH_mono (subset_univ _)).trans (by rw [Real.dimH_univ_pi_fin])

theorem SmoothCover.iUnion {d : ℕ} {J : Type*} [Countable J] {S : J → Set E}
    (h : ∀ j, SmoothCover d (S j)) : SmoothCover d (⋃ j, S j) := by
  choose φ t h1 h2 using h
  rcases isEmpty_or_nonempty J with hJ | hJ
  · exact ⟨fun _ _ => 0, fun _ => ∅, fun _ => differentiableOn_empty, by simp⟩
  obtain ⟨e, he⟩ := exists_surjective_nat (J × ℕ)
  refine ⟨fun n => φ (e n).1 (e n).2, fun n => t (e n).1 (e n).2, fun n => h1 _ _, ?_⟩
  refine iUnion_subset fun j => (h2 j).trans (iUnion_subset fun m => ?_)
  obtain ⟨n, hn⟩ := he (j, m)
  refine subset_iUnion_of_subset n ?_
  change _ ⊆ φ (e n).1 (e n).2 '' t (e n).1 (e n).2
  rw [hn]

theorem SmoothCover.image {d : ℕ} {S T : Set E} (h : SmoothCover d S) {ψ : E → F}
    (hψ : DifferentiableOn ℝ ψ T) (hST : S ⊆ T) : SmoothCover d (ψ '' S) := by
  obtain ⟨φ, t, h1, h2⟩ := h
  refine ⟨fun n => ψ ∘ φ n, fun n => t n ∩ φ n ⁻¹' T, fun n =>
    hψ.comp ((h1 n).mono inter_subset_left) fun x hx => hx.2, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨n, y, hy, rfl⟩ := mem_iUnion.1 (h2 hx)
  exact mem_iUnion.2 ⟨n, y, ⟨hy, hST hx⟩, rfl⟩

theorem SmoothCover.of_image {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {d : ℕ} (hd : finrank ℝ P = d) {φ : P → E} {t : Set P}
    (h : DifferentiableOn ℝ φ t) : SmoothCover d (φ '' t) := by
  let e : (Fin d → ℝ) ≃L[ℝ] P := ContinuousLinearEquiv.ofFinrankEq (by simp [hd])
  refine ⟨fun _ => φ ∘ e, fun _ => e ⁻¹' t, fun _ =>
    h.comp e.differentiable.differentiableOn fun x hx => hx, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact mem_iUnion.2 ⟨0, e.symm x, by simpa using hx, by simp⟩

theorem SmoothCover.prod_line {d : ℕ} {S : Set E} (h : SmoothCover d S) :
    SmoothCover (d + 1) ((univ : Set ℝ) ×ˢ S) := by
  obtain ⟨φ, t, h1, h2⟩ := h
  have ht : Differentiable ℝ fun x : Fin (d + 1) → ℝ => (fun i => x i.succ : Fin d → ℝ) :=
    differentiable_pi.2 fun i => differentiable_apply _
  refine ⟨fun n x => (x 0, φ n fun i => x i.succ), fun n => {x | (fun i => x i.succ) ∈ t n},
    fun n => (differentiable_apply (0 : Fin (d + 1))).differentiableOn.prodMk
      ((h1 n).comp ht.differentiableOn fun x hx => hx), ?_⟩
  rintro ⟨r, z⟩ ⟨-, hz⟩
  obtain ⟨n, y, hy, rfl⟩ := mem_iUnion.1 (h2 hz)
  exact mem_iUnion.2 ⟨n, Fin.cons r y, by simpa using hy, by simp⟩

theorem SmoothCover.of_local [SecondCountableTopology E] {d : ℕ} {S : Set E}
    (h : ∀ x ∈ S, ∃ U ∈ 𝓝 x, SmoothCover d (S ∩ U)) : SmoothCover d S := by
  choose U hU hc using h
  obtain ⟨c, hcc, hcu⟩ := TopologicalSpace.countable_cover_nhds
    (f := fun x : S => Subtype.val ⁻¹' U x.1 x.2)
    fun x => continuous_subtypeVal.continuousAt.preimage_mem_nhds (hU x.1 x.2)
  have := hcc.to_subtype
  refine (SmoothCover.iUnion fun x : c => hc x.1.1 x.1.2).mono fun x hx => ?_
  have h1 : (⟨x, hx⟩ : S) ∈ ⋃ y ∈ c, Subtype.val ⁻¹' U y.1 y.2 := by rw [hcu]; trivial
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 h1
  exact mem_iUnion.2 ⟨⟨y, hy⟩, hx, hxy⟩

end Cover

section Hypersurface

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem contDiff_eval (f : MvPolynomial ι ℂ) : ContDiff ℂ ⊤ fun z : ι → ℂ => eval z f :=
  (AnalyticOnNhd.eval_mvPolynomial (𝕜 := ℂ) f).contDiff

/-- The coordinate `j` as a continuous linear form. -/
noncomputable abbrev coordForm (j : ι) : (ι → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj j

/-- The linear form with the partial derivatives of `f` at `z` as coefficients. -/
noncomputable def gradForm (f : MvPolynomial ι ℂ) (z : ι → ℂ) : (ι → ℂ) →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => ∑ j, eval z (pderiv j f) * v j
      map_add' := fun v w => by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
        exact Finset.sum_congr rfl fun j _ => by ring }

omit [DecidableEq ι] in
theorem gradForm_apply (f : MvPolynomial ι ℂ) (z v : ι → ℂ) :
    gradForm f z v = ∑ j, eval z (pderiv j f) * v j := rfl

omit [DecidableEq ι] in
theorem hasFDerivAt_eval (f : MvPolynomial ι ℂ) (z : ι → ℂ) :
    HasFDerivAt (fun z : ι → ℂ => eval z f) (gradForm f z) z := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a =>
    have h : (fun z : ι → ℂ => eval z (C a)) = fun _ => a := funext fun z => eval_C a
    rw [h]
    refine (hasFDerivAt_const a z).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    rw [gradForm_apply]
    simp
  | add p q hp hq =>
    have h : (fun z : ι → ℂ => eval z (p + q)) = fun z => eval z p + eval z q :=
      funext fun z => _root_.map_add _ p q
    rw [h]
    refine (hp.fun_add hq).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    change gradForm p z v + gradForm q z v = _
    simp only [gradForm_apply, _root_.map_add, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have h : (fun z : ι → ℂ => eval z (p * X i)) = fun z => eval z p * z i :=
      funext fun z => by rw [_root_.map_mul, eval_X]
    rw [h]
    have hX : HasFDerivAt (fun z : ι → ℂ => z i) (coordForm i) z := (coordForm i).hasFDerivAt
    refine (hp.fun_mul hX).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    have h1 : ∑ j, eval z (p * pderiv j (X i)) * v j = eval z p * v i := by
      rw [Finset.sum_eq_single i]
      · rw [pderiv_X_self, mul_one]
      · intro j _ hj
        rw [pderiv_X_of_ne hj.symm, mul_zero, _root_.map_zero, zero_mul]
      · exact fun h => absurd (Finset.mem_univ _) h
    simp only [gradForm_apply, pderiv_mul, _root_.map_add, add_mul, Finset.sum_add_distrib, h1]
    change eval z p * v i + z i * gradForm p z v = _
    rw [add_comm, gradForm_apply, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [_root_.map_mul, eval_X]
    ring

omit [Fintype ι] [DecidableEq ι] in
/-- A nonzero partial derivative has smaller total degree. -/
theorem totalDegree_pderiv_lt {f : MvPolynomial ι ℂ} {i : ι} (h : pderiv i f ≠ 0) :
    (pderiv i f).totalDegree < f.totalDegree := by
  obtain ⟨m, hm, hm'⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.2 h)
    fun s : ι →₀ ℕ => s.sum fun _ e => e
  have h1 : f.coeff (m + Finsupp.single i 1) ≠ 0 := fun h0 => by
    rw [mem_support_iff, coeff_pderiv, h0, zero_mul] at hm
    exact hm rfl
  have h2 := le_totalDegree (mem_support_iff.2 h1)
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at h2
  rw [totalDegree, hm']
  omega

/-- A polynomial whose partial derivatives all vanish is constant. -/
theorem eq_C_of_pderiv_eq_zero {f : MvPolynomial ι ℂ} (h : ∀ i, pderiv i f = 0) :
    f = C (f.coeff 0) := by
  ext m
  rw [coeff_C]
  split_ifs with hm
  · rw [hm]
  obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
    by_contra h0
    push Not at h0
    exact hm (Finsupp.ext fun i => h0 i)
  have h1 := congrArg (coeffAddMonoidHom (R := ℂ) (m - Finsupp.single i 1)) (h i)
  have h2 : m - Finsupp.single i 1 + Finsupp.single i 1 = m :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi))
  rw [_root_.map_zero, coeffAddMonoidHom_apply, coeff_pderiv, h2] at h1
  exact (mul_eq_zero.1 h1).resolve_right (Nat.cast_add_one_ne_zero _)

/-- Near a zero at which one partial derivative does not vanish, the zero set of a polynomial is a
graph over the other coordinates. -/
theorem smoothCover_near {d : ℕ} (hd : d + 2 = 2 * Fintype.card ι) (f : MvPolynomial ι ℂ)
    {i : ι} {x : ι → ℂ} (hi : eval x (pderiv i f) ≠ 0) :
    ∃ U ∈ 𝓝 x, SmoothCover d ({z | eval z f = 0} ∩ U) := by
  let F : (ι → ℂ) → ι → ℂ := fun z j => if j = i then eval z f else z j
  let D : (ι → ℂ) →L[ℂ] ℂ := gradForm f x
  let A : (ι → ℂ) →L[ℂ] ι → ℂ := ContinuousLinearMap.pi fun j =>
    if j = i then D else coordForm j
  have hF : ContDiff ℂ 1 F := contDiff_pi.2 fun j => by
    by_cases hj : j = i
    · simp only [F, hj, ↓reduceIte]
      exact (contDiff_eval f).of_le le_top
    · simp only [F, hj, ↓reduceIte]
      exact (coordForm j).contDiff
  have hA : HasFDerivAt F A x := hasFDerivAt_pi.2 fun j => by
    by_cases hj : j = i
    · simp only [hj, ↓reduceIte]
      exact hasFDerivAt_eval f x
    · simp only [hj, ↓reduceIte]
      exact (coordForm j).hasFDerivAt
  have hinj : Function.Injective A := (injective_iff_map_eq_zero _).2 fun v hv => by
    have h1 : ∀ j, j ≠ i → v j = 0 := fun j hj => by
      have h := congrFun hv j
      simpa [A, hj] using h
    have h2 : ∑ j, eval x (pderiv j f) * v j = 0 := by
      have h := congrFun hv i
      simpa [A, D, gradForm_apply] using h
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [h1 j hj, mul_zero])
      (fun h => absurd (Finset.mem_univ _) h)] at h2
    ext j
    by_cases hj : j = i
    · rw [hj]
      exact (mul_eq_zero.1 h2).resolve_left hi
    · exact h1 j hj
  let e : (ι → ℂ) ≃L[ℂ] ι → ℂ :=
    (LinearEquiv.ofInjectiveEndo A.toLinearMap hinj).toContinuousLinearEquiv
  have he : (e : (ι → ℂ) →L[ℂ] ι → ℂ) = A := by
    ext v j
    rfl
  have hFe : HasFDerivAt F (e : (ι → ℂ) →L[ℂ] ι → ℂ) x := by rwa [he]
  let g := (hF.contDiffAt (x := x)).toOpenPartialHomeomorph F hFe one_ne_zero
  have hxs : x ∈ g.source := ContDiffAt.mem_toOpenPartialHomeomorph_source _ hFe one_ne_zero
  have hg : ContDiffAt ℂ 1 g.symm (F x) :=
    ContDiffAt.to_localInverse (hF.contDiffAt (x := x)) hFe one_ne_zero
  have hgd : ∀ᶠ w in 𝓝 (F x), DifferentiableAt ℂ g.symm w :=
    (hg.eventually (by simp)).mono fun w hw => hw.differentiableAt one_ne_zero
  let J : ({j // j ≠ i} → ℂ) → ι → ℂ := fun u j => if h : j = i then 0 else u ⟨j, h⟩
  have hJ : Differentiable ℝ J := differentiable_pi.2 fun j => by
    by_cases hj : j = i
    · simpa only [J, hj, ↓reduceDIte] using differentiable_const (0 : ℂ)
    · simpa only [J, hj, ↓reduceDIte] using
        (differentiable_apply (𝕜 := ℝ) (⟨j, hj⟩ : {j // j ≠ i}))
  have hdim : finrank ℝ ({j // j ≠ i} → ℂ) = d := by
    rw [finrank_pi_fintype, Finset.sum_const, Complex.finrank_real_complex, Finset.card_univ,
      Fintype.card_subtype_compl, Fintype.card_subtype_eq, smul_eq_mul]
    omega
  refine ⟨g.source ∩ F ⁻¹' {w | DifferentiableAt ℂ g.symm w},
    inter_mem (g.open_source.mem_nhds hxs) (hF.continuous.continuousAt.preimage_mem_nhds hgd),
    (SmoothCover.of_image hdim (φ := g.symm ∘ J)
      (t := {u | DifferentiableAt ℂ g.symm (J u)}) fun u hu =>
        ((hu.restrictScalars ℝ).comp u (hJ u)).differentiableWithinAt).mono ?_⟩
  rintro z ⟨hz0, hzs, hzd⟩
  have hJz : J (fun j => z j.1) = F z := by
    ext j
    by_cases hj : j = i
    · simpa only [J, F, hj, ↓reduceDIte, ↓reduceIte] using hz0.symm
    · simp only [J, F, hj, ↓reduceDIte, ↓reduceIte]
  refine ⟨fun j => z j.1, ?_, ?_⟩
  · change DifferentiableAt ℂ g.symm (J fun j => z j.1)
    rw [hJz]
    exact hzd
  · change g.symm (J fun j => z j.1) = z
    rw [hJz]
    exact g.left_inv hzs

/-- The zero set of a nonzero polynomial in `m` complex variables lies in countably many smooth
images of subsets of `ℝ ^ (2 m - 2)`. -/
theorem smoothCover_zeroSet {d : ℕ} (hd : d + 2 = 2 * Fintype.card ι) {f : MvPolynomial ι ℂ}
    (hf : f ≠ 0) : SmoothCover d {z | eval z f = 0} := by
  induction hn : f.totalDegree using Nat.strong_induction_on generalizing f with
  | _ n ih =>
    by_cases h0 : ∀ i, pderiv i f = 0
    · have h1 := eq_C_of_pderiv_eq_zero h0
      have h2 : {z : ι → ℂ | eval z f = 0} = ∅ := eq_empty_of_forall_notMem fun z hz => hf (by
        rw [mem_ofPred_eq, h1, eval_C] at hz
        rw [h1, hz, C_0])
      rw [h2]
      exact ⟨fun _ _ => 0, fun _ => ∅, fun _ => differentiableOn_empty, empty_subset _⟩
    push Not at h0
    obtain ⟨i, hi⟩ := h0
    have h1 := ih _ (hn ▸ totalDegree_pderiv_lt hi) hi rfl
    have h2 : SmoothCover d {z | eval z f = 0 ∧ eval z (pderiv i f) ≠ 0} :=
      SmoothCover.of_local fun x hx => by
        obtain ⟨U, hU, hc⟩ := smoothCover_near hd f hx.2
        exact ⟨U, hU, hc.mono fun z hz => ⟨hz.1.1, hz.2⟩⟩
    refine (SmoothCover.iUnion (J := Bool) (S := fun b => if b then
      {z | eval z (pderiv i f) = 0} else {z | eval z f = 0 ∧ eval z (pderiv i f) ≠ 0})
      fun b => ?_).mono fun z hz => ?_
    · cases b
      · simpa using h2
      · simpa using h1
    · by_cases hzi : eval z (pderiv i f) = 0
      · exact mem_iUnion.2 ⟨true, by simpa using hzi⟩
      · exact mem_iUnion.2 ⟨false, by simpa using ⟨hz, hzi⟩⟩

end Hypersurface

section Lower

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]

/-- The zeros of a holomorphic function near a zero `x` project onto a neighborhood along every
direction `v` on which the function does not vanish identically near `x`. -/
theorem image_zeros_mem_nhds {h : E → ℂ} {O U : Set E} {x v : E} (hO : IsOpen O) (hxO : x ∈ O)
    (hd : DifferentiableOn ℂ h O) (hx : h x = 0) (hv : ¬ ∀ᶠ t in 𝓝 (0 : ℂ), h (x + t • v) = 0)
    {L : E →L[ℂ] G} (hL : Function.Surjective L) (hLv : L v = 0) (hU : U ∈ 𝓝 x) :
    L '' ({y | h y = 0} ∩ U) ∈ 𝓝 (L x) := by
  obtain ⟨W, hWU, hWo, hxW⟩ := mem_nhds_iff.1 hU
  have hOW : IsOpen (O ∩ W) := hO.inter hWo
  have hdW : DifferentiableOn ℂ h (O ∩ W) := hd.mono inter_subset_left
  have hcont : Continuous fun p : E × ℂ => p.1 + p.2 • v := by fun_prop
  have hline : ∀ y : E, Differentiable ℂ fun t : ℂ => y + t • v := fun y => by fun_prop
  have hana : AnalyticAt ℂ (fun t : ℂ => h (x + t • v)) 0 := by
    refine DifferentiableOn.analyticAt (s := (fun t : ℂ => x + t • v) ⁻¹' (O ∩ W))
      (hdW.comp (hline x).differentiableOn fun t ht => ht)
      ((hline x).continuous.continuousAt.preimage_mem_nhds (hOW.mem_nhds ?_))
    simpa using And.intro hxO hxW
  have hne := hana.eventually_eq_zero_or_eventually_ne_zero.resolve_left hv
  have hin : ∀ᶠ t in 𝓝 (0 : ℂ), x + t • v ∈ O ∩ W :=
    (hline x).continuous.continuousAt.preimage_mem_nhds (hOW.mem_nhds (by
      simpa using And.intro hxO hxW))
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
    (hin.and (eventually_nhdsWithin_iff.1 hne))
  have hsph : ∀ t ∈ Metric.sphere (0 : ℂ) r, h (x + t • v) ≠ 0 := fun t ht =>
    (hball (Metric.sphere_subset_closedBall ht)).2 fun h0 => by
      rw [mem_singleton_iff.1 h0, mem_sphere_zero_iff_norm, norm_zero] at ht
      exact hr.ne ht
  have hcontAt : ∀ t ∈ Metric.closedBall (0 : ℂ) r,
      ContinuousAt (fun p : E × ℂ => h (p.1 + p.2 • v)) (x, t) := fun t ht =>
    ContinuousAt.comp (f := fun p : E × ℂ => p.1 + p.2 • v) (g := h)
      ((hdW.differentiableAt (hOW.mem_nhds (hball ht).1)).continuousAt) hcont.continuousAt
  obtain ⟨t₀, ht₀, hmin⟩ := (isCompact_sphere (0 : ℂ) r).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 hr.le) (f := fun t => ‖h (x + t • v)‖) fun t ht =>
      ((hcontAt t (Metric.sphere_subset_closedBall ht)).comp
        (f := fun t : ℂ => (x, t)) (by fun_prop)).norm.continuousWithinAt
  set c := ‖h (x + t₀ • v)‖ with hc
  have hc0 : 0 < c := norm_pos_iff.2 (hsph t₀ ht₀)
  have ev1 : ∀ᶠ y in 𝓝 x, ∀ t ∈ Metric.closedBall (0 : ℂ) r, y + t • v ∈ O ∩ W :=
    (isCompact_closedBall (0 : ℂ) r).eventually_forall_of_forall_eventually fun t ht =>
      hcont.continuousAt.preimage_mem_nhds (hOW.mem_nhds (hball ht).1)
  have ev2 : ∀ᶠ y in 𝓝 x, ∀ t ∈ Metric.sphere (0 : ℂ) r, c / 2 < ‖h (y + t • v)‖ :=
    (isCompact_sphere (0 : ℂ) r).eventually_forall_of_forall_eventually fun t ht =>
      (hcontAt t (Metric.sphere_subset_closedBall ht)).norm.eventually_const_lt (by
        have h1 : c ≤ ‖h (x + t • v)‖ := hmin ht
        change c / 2 < ‖h (x + t • v)‖
        linarith)
  have ev3 : ∀ᶠ y in 𝓝 x, ‖h y‖ < c / 2 :=
    (hdW.differentiableAt (hOW.mem_nhds ⟨hxO, hxW⟩)).continuousAt.norm.eventually_lt_const (by
      change ‖h x‖ < c / 2
      rw [hx, norm_zero]
      linarith)
  have hopen := (ContinuousLinearMap.isOpenMap L hL).image_mem_nhds (ev1.and (ev2.and ev3))
  refine mem_of_superset hopen ?_
  rintro _ ⟨y, ⟨h1, h2, h3⟩, rfl⟩
  obtain ⟨t, ht, hzero⟩ : ∃ t ∈ Metric.closedBall (0 : ℂ) r, h (y + t • v) = 0 := by
    by_contra hcon
    push Not at hcon
    have hinv : DifferentiableOn ℂ (fun t : ℂ => (h (y + t • v))⁻¹)
        (Metric.closedBall (0 : ℂ) r) := fun t ht =>
      ((DifferentiableAt.comp (f := fun t : ℂ => y + t • v) (g := h) t
        (hdW.differentiableAt (hOW.mem_nhds (h1 t ht))) (hline y t)).inv
          (hcon t ht)).differentiableWithinAt
    have hbound := Complex.norm_le_of_forall_mem_frontier_norm_le (C := (c / 2)⁻¹)
      Metric.isBounded_ball (hinv.diffContOnCl_ball subset_rfl) (fun t ht => by
        rw [frontier_ball _ hr.ne'] at ht
        rw [norm_inv]
        exact inv_anti₀ (by linarith) (h2 t ht).le)
      (subset_closure (Metric.mem_ball_self hr))
    rw [zero_smul, add_zero, norm_inv] at hbound
    have h0 : h y ≠ 0 := by simpa using hcon 0 (Metric.mem_closedBall_self hr.le)
    have h4 := (inv_le_inv₀ (norm_pos_iff.2 h0) (by linarith : 0 < c / 2)).1 hbound
    linarith
  exact ⟨y + t • v, ⟨hzero, hWU (h1 t ht).2⟩, by rw [_root_.map_add, _root_.map_smul, hLv,
    smul_zero, add_zero]⟩

omit [CompleteSpace E] in
/-- A holomorphic function on a ball that does not vanish identically has a direction on which it
does not vanish identically near the center. -/
theorem exists_direction {h : E → ℂ} {x : E} {r : ℝ} (hd : DifferentiableOn ℂ h (Metric.ball x r))
    (hne : ∃ y ∈ Metric.ball x r, h y ≠ 0) : ∃ v, ¬ ∀ᶠ t in 𝓝 (0 : ℂ), h (x + t • v) = 0 := by
  obtain ⟨y, hy, hy0⟩ := hne
  refine ⟨y - x, fun hev => hy0 ?_⟩
  have hr : 0 < r := dist_nonneg.trans_lt (Metric.mem_ball.1 hy)
  have hline : Differentiable ℂ fun t : ℂ => x + t • (y - x) := by fun_prop
  let T : Set ℂ := (fun t : ℂ => x + t • (y - x)) ⁻¹' Metric.ball x r
  have hTo : IsOpen T := Metric.isOpen_ball.preimage hline.continuous
  have hTc : Convex ℝ T := by
    intro a ha b hb p q hp hq hpq
    have h1 := (convex_ball x r) ha hb hp hq hpq
    have h2 : x + (p • a + q • b) • (y - x) =
        p • (x + a • (y - x)) + q • (x + b • (y - x)) := by
      have h3 : x = p • x + q • x := by rw [← add_smul, hpq, one_smul]
      nth_rw 1 [h3]
      rw [add_smul, smul_add, smul_add, smul_assoc, smul_assoc]
      abel
    change x + (p • a + q • b) • (y - x) ∈ Metric.ball x r
    rwa [h2]
  have hana : AnalyticOnNhd ℂ (fun t : ℂ => h (x + t • (y - x))) T :=
    (hd.comp hline.differentiableOn fun t ht => ht).analyticOnNhd hTo
  have h0 : (0 : ℂ) ∈ T := by simpa [T] using hr
  have h1 : (1 : ℂ) ∈ T := by simpa [T] using hy
  have h2 := hana.eqOn_zero_of_preconnected_of_eventuallyEq_zero hTc.isPreconnected h0 hev h1
  simpa using h2

end Lower

section Projection

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The projection of `κ → ℂ` along a nonzero vector onto the other coordinates. -/
theorem exists_projection {v : κ → ℂ} (hv : v ≠ 0) : ∃ (k : κ)
    (L : (κ → ℂ) →L[ℂ] {l // l ≠ k} → ℂ), Function.Surjective L ∧ L v = 0 ∧
      ∀ w, L w = 0 → ∃ c : ℂ, w = c • v := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hv
  rw [Pi.zero_apply] at hk
  let L₀ : (κ → ℂ) →ₗ[ℂ] {l // l ≠ k} → ℂ :=
    { toFun := fun w l => w l.1 - w k / v k * v l.1
      map_add' := fun w w' => by
        ext l
        simp only [Pi.add_apply]
        ring
      map_smul' := fun c w => by
        ext l
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  refine ⟨k, LinearMap.toContinuousLinearMap L₀, fun u => ?_, ?_, fun w hw => ⟨w k / v k, ?_⟩⟩
  · refine ⟨fun l => if h : l = k then 0 else u ⟨l, h⟩, ?_⟩
    ext l
    change (if h : l.1 = k then 0 else u ⟨l.1, h⟩) - (if h : k = k then 0 else u ⟨k, h⟩) / v k *
      v l.1 = u l
    simp [l.2]
  · ext l
    change v l.1 - v k / v k * v l.1 = 0
    rw [div_self hk]
    ring
  · ext l
    by_cases hl : l = k
    · rw [hl, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hk]
    · have h := congrFun hw ⟨l, hl⟩
      change w l - w k / v k * v l = 0 at h
      rw [Pi.smul_apply, smul_eq_mul]
      exact sub_eq_zero.1 h

theorem finrank_ne (k : κ) : finrank ℝ ({l // l ≠ k} → ℂ) + 2 = 2 * Fintype.card κ := by
  have h : 0 < Fintype.card κ := Fintype.card_pos_iff.2 ⟨k⟩
  rw [finrank_pi_fintype, Finset.sum_const, Complex.finrank_real_complex, Finset.card_univ,
    Fintype.card_subtype_compl, Fintype.card_subtype_eq, smul_eq_mul]
  omega

end Projection

section Cone

variable {ι : Type*} [Fintype ι]

/-- The sum of the squared absolute values of the coordinates. -/
noncomputable def sqNorm (z : ι → ℂ) : ℝ := ∑ j, ((z j).re ^ 2 + (z j).im ^ 2)

theorem differentiable_sqNorm : Differentiable ℝ (sqNorm : (ι → ℂ) → ℝ) := by
  have h1 : ∀ j, Differentiable ℝ fun z : ι → ℂ => (z j).re := fun j =>
    Complex.reCLM.differentiable.comp (differentiable_apply j)
  have h2 : ∀ j, Differentiable ℝ fun z : ι → ℂ => (z j).im := fun j =>
    Complex.imCLM.differentiable.comp (differentiable_apply j)
  exact Differentiable.fun_sum fun j _ => ((h1 j).pow 2).add ((h2 j).pow 2)

theorem sqNorm_smul (c : ℂ) (z : ι → ℂ) : sqNorm (c • z) = ‖c‖ ^ 2 * sqNorm z := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sqNorm, sqNorm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im]
  ring

theorem sqNorm_pos {z : ι → ℂ} (hz : z ≠ 0) : 0 < sqNorm z := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hz
  refine Finset.sum_pos' (fun j _ => by positivity) ⟨j, Finset.mem_univ _, ?_⟩
  have h := Complex.normSq_pos.2 hj
  rw [Complex.normSq_apply] at h
  nlinarith

variable {C : Set (ι → ℂ)}

/-- A cone is covered in two dimensions more than its slices `z j = 1`. -/
theorem smoothCover_cone {d : ℕ} (hC : ∀ c : ℂ, c ≠ 0 → ∀ z ∈ C, c • z ∈ C)
    (h : ∀ j, SmoothCover d (C ∩ {z | z j = 1})) : SmoothCover (d + 1 + 1) C := by
  have h1 : ∀ j, SmoothCover (d + 1 + 1) (C ∩ {z | z j ≠ 0}) := fun j => by
    have hm : Differentiable ℝ fun p : ℝ × ℝ × (ι → ℂ) =>
        ((p.1 : ℂ) + p.2.1 * Complex.I) • p.2.2 := by
      have e1 : Differentiable ℝ fun p : ℝ × ℝ × (ι → ℂ) => (p.1 : ℂ) :=
        Complex.ofRealCLM.differentiable.comp differentiable_fst
      have e2 : Differentiable ℝ fun p : ℝ × ℝ × (ι → ℂ) => (p.2.1 : ℂ) :=
        Complex.ofRealCLM.differentiable.comp (differentiable_fst.comp differentiable_snd)
      exact (e1.add (e2.mul_const _)).smul (differentiable_snd.comp differentiable_snd)
    refine (((h j).prod_line.prod_line).image hm.differentiableOn (subset_univ _)).mono ?_
    rintro z ⟨hz, hzj⟩
    refine ⟨((z j).re, (z j).im, (z j)⁻¹ • z), ⟨mem_univ _, mem_univ _,
      hC _ (inv_ne_zero hzj) z hz, ?_⟩, ?_⟩
    · change (z j)⁻¹ * z j = 1
      exact inv_mul_cancel₀ hzj
    · change (((z j).re : ℂ) + (z j).im * Complex.I) • (z j)⁻¹ • z = z
      rw [Complex.re_add_im, smul_smul, mul_inv_cancel₀ hzj, one_smul]
  have h0 : SmoothCover (d + 1 + 1) ({0} : Set (ι → ℂ)) :=
    ⟨fun _ _ => 0, fun _ => univ, fun _ => differentiableOn_const 0, by simp⟩
  refine (SmoothCover.iUnion (J := Option ι) (S := fun o => o.elim {0} fun j => C ∩ {z | z j ≠ 0})
    fun o => ?_).mono fun z hz => ?_
  · cases o with
    | none => exact h0
    | some j => exact h1 j
  · by_cases hz0 : z = 0
    · exact mem_iUnion.2 ⟨none, hz0⟩
    · obtain ⟨j, hj⟩ := Function.ne_iff.1 hz0
      exact mem_iUnion.2 ⟨some j, hz, hj⟩

/-- The vectors of a fixed norm in a cone are covered in one dimension more than its slices. -/
theorem smoothCover_cone_sphere {d : ℕ} (hC : ∀ c : ℂ, c ≠ 0 → ∀ z ∈ C, c • z ∈ C)
    (h : ∀ j, SmoothCover d (C ∩ {z | z j = 1})) :
    SmoothCover (d + 1) (C ∩ {z | sqNorm z = 2}) := by
  have h1 : ∀ j, SmoothCover (d + 1) ((C ∩ {z | sqNorm z = 2}) ∩ {z | z j ≠ 0}) := fun j => by
    let ψ : ℝ × (ι → ℂ) → ι → ℂ := fun p =>
      (((√(2 / sqNorm p.2) : ℝ) : ℂ) * Complex.exp (p.1 * Complex.I)) • p.2
    have hψ : DifferentiableOn ℝ ψ (univ ×ˢ (C ∩ {z | z j = 1})) := fun p hp => by
      have hp0 : 0 < sqNorm p.2 := sqNorm_pos fun h0 => by
        have h2 : p.2 j = 1 := hp.2.2
        rw [h0, Pi.zero_apply] at h2
        exact zero_ne_one h2
      have e0 : DifferentiableAt ℝ (fun p : ℝ × (ι → ℂ) => sqNorm p.2) p :=
        (differentiable_sqNorm.comp differentiable_snd) p
      have e0' : DifferentiableAt ℝ (fun p : ℝ × (ι → ℂ) => 2 / sqNorm p.2) p := by
        simp only [div_eq_mul_inv]
        exact (e0.fun_inv hp0.ne').const_mul 2
      have e1 : DifferentiableAt ℝ (fun p : ℝ × (ι → ℂ) => √(2 / sqNorm p.2)) p :=
        e0'.sqrt (by positivity)
      have e2 : DifferentiableAt ℝ (fun p : ℝ × (ι → ℂ) => ((√(2 / sqNorm p.2) : ℝ) : ℂ)) p :=
        Complex.ofRealCLM.differentiableAt.comp p e1
      have e3 : DifferentiableAt ℝ (fun p : ℝ × (ι → ℂ) => (p.1 : ℂ) * Complex.I) p :=
        (Complex.ofRealCLM.differentiableAt.comp p differentiableAt_fst).mul_const _
      exact ((e2.mul e3.cexp).smul differentiableAt_snd).differentiableWithinAt
    refine (((h j).prod_line).image hψ subset_rfl).mono ?_
    rintro z ⟨⟨hz, hz2⟩, hzj⟩
    refine ⟨(Complex.arg (z j), (z j)⁻¹ • z), ⟨mem_univ _, hC _ (inv_ne_zero hzj) z hz,
      inv_mul_cancel₀ hzj⟩, ?_⟩
    change (((√(2 / sqNorm ((z j)⁻¹ • z)) : ℝ) : ℂ) * Complex.exp (Complex.arg (z j) * Complex.I)) •
      (z j)⁻¹ • z = z
    have h3 : 2 / sqNorm ((z j)⁻¹ • z) = ‖z j‖ ^ 2 := by
      have h4 : sqNorm z = 2 := hz2
      have h5 : ‖z j‖ ≠ 0 := norm_ne_zero_iff.2 hzj
      rw [sqNorm_smul, h4, norm_inv]
      field_simp
    rw [h3, Real.sqrt_sq (norm_nonneg _), Complex.norm_mul_exp_arg_mul_I, smul_smul,
      mul_inv_cancel₀ hzj, one_smul]
  refine (SmoothCover.iUnion h1).mono fun z hz => ?_
  have hz0 : z ≠ 0 := fun h0 => by
    have h2 : sqNorm z = 2 := hz.2
    rw [h0] at h2
    simp [sqNorm] at h2
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hz0
  exact mem_iUnion.2 ⟨j, hz, hj⟩

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℝ G]

/-- A set whose parts near `x` project onto neighborhoods of `M x` in `G` has at least the real
dimension of `G` near `x`. -/
theorem finrank_le_dimH {S : Set (ι → ℂ)} {M : (ι → ℂ) →L[ℂ] G} {x : ι → ℂ}
    (h : M '' S ∈ 𝓝 (M x)) : (finrank ℝ G : ENNReal) ≤ dimH S := by
  rw [← Real.dimH_of_mem_nhds h]
  exact (M.restrictScalars ℝ).lipschitzWith.dimH_image_le S

/-- The same for the vectors of fixed norm in a cone, with one dimension less. -/
theorem finrank_le_dimH_sphere (hC : ∀ c : ℂ, c ≠ 0 → ∀ z ∈ C, c • z ∈ C)
    {M : (ι → ℂ) →L[ℂ] G} {x : ι → ℂ} (hx : sqNorm x = 2) (hMx : M x ≠ 0)
    (h : ∀ U ∈ 𝓝 x, M '' (C ∩ U) ∈ 𝓝 (M x)) {U : Set (ι → ℂ)} (hU : U ∈ 𝓝 x) {d : ℕ}
    (hd : d + 1 = finrank ℝ G) : (d : ENNReal) ≤ dimH ((C ∩ {z | sqNorm z = 2}) ∩ U) := by
  obtain ⟨l, hl⟩ := SeparatingDual.exists_eq_one (R := ℝ) hMx
  let M' : (ι → ℂ) →L[ℝ] G := M.restrictScalars ℝ
  let ρ : (ι → ℂ) → ℝ := fun z => √(2 / sqNorm z)
  let ν : (ι → ℂ) → ι → ℂ := fun z => ((ρ z : ℝ) : ℂ) • z
  have hρ : ContinuousAt ρ x := by
    refine (continuousAt_const.div differentiable_sqNorm.continuous.continuousAt ?_).sqrt
    rw [hx]
    exact two_ne_zero
  have hν : ContinuousAt ν x :=
    (Complex.continuous_ofReal.continuousAt.comp hρ).smul continuousAt_id
  have hνx : ν x = x := by
    change ((√(2 / sqNorm x) : ℝ) : ℂ) • x = x
    rw [hx, div_self two_ne_zero, Real.sqrt_one, Complex.ofReal_one, one_smul]
  have hU₀ : {z | ν z ∈ U ∧ 0 < sqNorm z} ∈ 𝓝 x :=
    inter_mem (hν.preimage_mem_nhds (by rwa [hνx]))
      (differentiable_sqNorm.continuous.continuousAt.eventually_const_lt (by rw [hx]; norm_num))
  have hK := h _ hU₀
  let K : Submodule ℝ G := LinearMap.ker (l : G →ₗ[ℝ] ℝ)
  let i : K → G := fun k => M x + k
  have hi : Isometry i := (isometry_add_left (M x)).comp isometry_subtypeVal
  have hK0 : i ⁻¹' (M '' (C ∩ {z | ν z ∈ U ∧ 0 < sqNorm z})) ∈ 𝓝 (0 : K) := by
    refine hi.continuous.continuousAt.preimage_mem_nhds ?_
    simpa [i] using hK
  have hKd : finrank ℝ K = d := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (l : G →ₗ[ℝ] ℝ)
    have h2 : LinearMap.range (l : G →ₗ[ℝ] ℝ) = ⊤ :=
      LinearMap.range_eq_top.2 fun r => ⟨r • M x, by simp [hl]⟩
    rw [h2, finrank_top, finrank_self] at h1
    change 1 + finrank ℝ K = _ at h1
    omega
  let ψ : (ι → ℂ) → G := fun s => (l (M' s))⁻¹ • M' s
  let T : Set (ι → ℂ) := ((C ∩ {z | sqNorm z = 2}) ∩ U) ∩ {s | l (M' s) ≠ 0}
  have hψ : DifferentiableOn ℝ ψ T := fun s hs => by
    have h1 : DifferentiableAt ℝ (fun s => l (M' s)) s := (l.comp M').differentiableAt
    exact ((h1.inv hs.2).smul M'.differentiableAt).differentiableWithinAt
  have hsub : i '' (i ⁻¹' (M '' (C ∩ {z | ν z ∈ U ∧ 0 < sqNorm z}))) ⊆ ψ '' T := by
    rintro _ ⟨k, ⟨z, ⟨hzC, hzU, hz0⟩, hMz⟩, rfl⟩
    have hρ0 : ρ z ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    have hlz : l (M z) = 1 := by
      have hk : l (k : G) = 0 := k.2
      rw [hMz]
      change l (M x + k) = 1
      rw [_root_.map_add, hl, hk, add_zero]
    have hMν : M' (ν z) = ρ z • M z := by
      change M (((ρ z : ℝ) : ℂ) • z) = _
      rw [_root_.map_smul, Complex.coe_smul]
    have hlν : l (M' (ν z)) = ρ z := by
      rw [hMν, _root_.map_smul, hlz, smul_eq_mul, mul_one]
    refine ⟨ν z, ⟨⟨⟨hC _ (Complex.ofReal_ne_zero.2 hρ0) z hzC, ?_⟩, hzU⟩, ?_⟩, ?_⟩
    · change sqNorm (((ρ z : ℝ) : ℂ) • z) = 2
      rw [sqNorm_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by positivity),
        div_mul_cancel₀ _ hz0.ne']
    · change l (M' (ν z)) ≠ 0
      rwa [hlν]
    · change (l (M' (ν z)))⁻¹ • M' (ν z) = i k
      rw [hlν, hMν, smul_smul, inv_mul_cancel₀ hρ0, one_smul, hMz]
  calc (d : ENNReal) = dimH (i ⁻¹' (M '' (C ∩ {z | ν z ∈ U ∧ 0 < sqNorm z}))) := by
        rw [Real.dimH_of_mem_nhds hK0, hKd]
    _ = dimH (i '' (i ⁻¹' (M '' (C ∩ {z | ν z ∈ U ∧ 0 < sqNorm z})))) := (hi.dimH_image _).symm
    _ ≤ dimH (ψ '' T) := dimH_mono hsub
    _ ≤ dimH T := hψ.dimH_image_le
    _ ≤ _ := dimH_mono inter_subset_left

end Cone

section Slice

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The vector with the coordinate `a` at `i` and the coordinates `w` elsewhere. -/
def insertAt (i : ι) (a : ℂ) (w : {j // j ≠ i} → ℂ) : ι → ℂ :=
  fun j => if h : j = i then a else w ⟨j, h⟩

omit [Fintype ι] in
theorem insertAt_same (i : ι) (a : ℂ) (w : {j // j ≠ i} → ℂ) : insertAt i a w i = a := by
  simp [insertAt]

omit [Fintype ι] in
theorem insertAt_of_ne {i : ι} (a : ℂ) (w : {j // j ≠ i} → ℂ) (j : {j // j ≠ i}) :
    insertAt i a w j.1 = w j := by simp [insertAt, j.2]

omit [Fintype ι] in
theorem insertAt_restrict (i : ι) (z : ι → ℂ) : insertAt i (z i) (fun j => z j.1) = z := by
  ext j
  by_cases hj : j = i
  · rw [hj, insertAt_same]
  · exact insertAt_of_ne (z i) (fun j => z j.1) ⟨j, hj⟩

omit [Fintype ι] in
theorem smul_insertAt (i : ι) (c a : ℂ) (w : {j // j ≠ i} → ℂ) :
    c • insertAt i a w = insertAt i (c * a) (c • w) := by
  ext j
  by_cases hj : j = i
  · rw [hj, Pi.smul_apply, insertAt_same, insertAt_same, smul_eq_mul]
  · rw [Pi.smul_apply, insertAt_of_ne a w ⟨j, hj⟩, insertAt_of_ne _ _ ⟨j, hj⟩, Pi.smul_apply]

theorem sum_insertAt_sq (i : ι) (a : ℂ) (w : {j // j ≠ i} → ℂ) :
    ∑ j, insertAt i a w j ^ 2 = a ^ 2 + ∑ j, w j ^ 2 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), insertAt_same]
  congr 1
  rw [Finset.sum_subtype (p := fun j => j ≠ i) (Finset.univ.erase i) (by simp)]
  exact Finset.sum_congr rfl fun j _ => by rw [insertAt_of_ne]

/-- The polynomial with the coordinate `i` set to `1`. -/
noncomputable def slice (i : ι) (f : MvPolynomial ι ℂ) : MvPolynomial {j // j ≠ i} ℂ :=
  eval₂ C (fun j => if h : j = i then 1 else X ⟨j, h⟩) f

omit [Fintype ι] in
theorem eval_slice (i : ι) (f : MvPolynomial ι ℂ) (w : {j // j ≠ i} → ℂ) :
    eval w (slice i f) = eval (insertAt i 1 w) f := by
  have h := eval₂_comp_left (eval w) C (fun j => if h : j = i then 1 else X ⟨j, h⟩) f
  have h1 : (eval w).comp C = RingHom.id ℂ := RingHom.ext fun a => eval_C a
  have h2 : (eval w) ∘ (fun j => if h : j = i then 1 else X ⟨j, h⟩) = insertAt i 1 w := by
    ext j
    by_cases hj : j = i
    · simp [hj, insertAt]
    · simp [hj, insertAt]
  rw [h1, h2] at h
  exact h

/-- The slice `z i = 1` of the zero set of a polynomial that does not vanish on it. -/
theorem smoothCover_slice {d : ℕ} (hd : d + 4 = 2 * Fintype.card ι) (i : ι)
    {f : MvPolynomial ι ℂ} (hf : ∃ z : ι → ℂ, z i = 1 ∧ eval z f ≠ 0) :
    SmoothCover d {z | eval z f = 0 ∧ z i = 1} := by
  have hs : slice i f ≠ 0 := fun h0 => by
    obtain ⟨z, hz, hzf⟩ := hf
    have h := eval_slice i f fun j => z j.1
    rw [h0, _root_.map_zero, ← hz, insertAt_restrict] at h
    exact hzf h.symm
  have hcard : d + 2 = 2 * Fintype.card {j // j ≠ i} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    omega
  have hdiff : Differentiable ℝ (insertAt i 1) := differentiable_pi.2 fun j => by
    by_cases hj : j = i
    · simpa only [insertAt, hj, ↓reduceDIte] using differentiable_const (1 : ℂ)
    · simpa only [insertAt, hj, ↓reduceDIte] using
        (differentiable_apply (𝕜 := ℝ) (⟨j, hj⟩ : {j // j ≠ i}))
  refine ((smoothCover_zeroSet hcard hs).image hdiff.differentiableOn (subset_univ _)).mono ?_
  rintro z ⟨hz, hzi⟩
  refine ⟨fun j => z j.1, ?_, ?_⟩
  · change eval _ (slice i f) = 0
    rw [eval_slice, ← hzi, insertAt_restrict]
    exact hz
  · rw [← hzi, insertAt_restrict]

omit [DecidableEq ι] in
/-- A polynomial that vanishes on a ball is zero. -/
theorem eq_zero_of_eval_ball {f : MvPolynomial ι ℂ} {x : ι → ℂ} {r : ℝ} (hr : 0 < r)
    (h : ∀ z ∈ Metric.ball x r, eval z f = 0) : f = 0 := by
  have h1 := AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℂ) (AnalyticOnNhd.eval_mvPolynomial f)
    (AnalyticOnNhd.eval_mvPolynomial (0 : MvPolynomial ι ℂ)) (z₀ := x)
    (Filter.mem_of_superset (Metric.ball_mem_nhds x hr) fun z hz => by
      change eval z f = eval z 0
      rw [h z hz, _root_.map_zero])
  exact MvPolynomial.funext fun z => congrFun h1 z

end Slice

section LocalDimension

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The local form of the statement that a cone `S` has pure real dimension `d + 1`: every
neighborhood of each of its points holds a part of that Hausdorff dimension, and every neighborhood
of a point of norm `√2` holds a part of dimension `d` on that sphere. -/
def PureConeDim (d : ℕ) (S : Set (ι → ℂ)) : Prop :=
  (∀ x ∈ S, ∀ U ∈ 𝓝 x, dimH (S ∩ U) = (d + 1 : ℕ)) ∧
    ∀ x ∈ S ∩ {z | sqNorm z = 2}, ∀ U ∈ 𝓝 x, dimH ((S ∩ {z | sqNorm z = 2}) ∩ U) = d

omit [DecidableEq ι] in
theorem pureConeDim_of_projection {d e : ℕ} (hd : d = e + 1) {S : Set (ι → ℂ)}
    (hC : ∀ c : ℂ, c ≠ 0 → ∀ z ∈ S, c • z ∈ S) (hne : ∃ z ∈ S, z ≠ 0)
    (h : ∀ j, SmoothCover e (S ∩ {z | z j = 1}))
    (hproj : ∀ x ∈ S, x ≠ 0 → ∃ (κ : Type) (_ : Fintype κ) (M : (ι → ℂ) →L[ℂ] κ → ℂ),
      finrank ℝ (κ → ℂ) = d + 1 ∧ M x ≠ 0 ∧ ∀ U ∈ 𝓝 x, M '' (S ∩ U) ∈ 𝓝 (M x)) :
    PureConeDim d S := by
  subst hd
  have lower : ∀ x ∈ S, x ≠ 0 → ∀ U ∈ 𝓝 x, ((e + 1 + 1 : ℕ) : ENNReal) ≤ dimH (S ∩ U) :=
    fun x hx hx0 U hU => by
      obtain ⟨κ, _, M, hκ, -, hM⟩ := hproj x hx hx0
      rw [← hκ]
      exact finrank_le_dimH (hM U hU)
  refine ⟨fun x hx U hU => le_antisymm
    ((smoothCover_cone hC h).mono inter_subset_left).dimH_le ?_, fun x hx U hU => le_antisymm
      ((smoothCover_cone_sphere hC h).mono inter_subset_left).dimH_le ?_⟩
  · by_cases hx0 : x = 0
    · obtain ⟨z, hz, hz0⟩ := hne
      obtain ⟨V, hVU, hVo, hxV⟩ := mem_nhds_iff.1 hU
      have hcont : Continuous fun c : ℂ => c • z := by fun_prop
      have h0 : V ∈ 𝓝 ((0 : ℂ) • z) := by
        rw [zero_smul, ← hx0]
        exact hVo.mem_nhds hxV
      have h2 : ∀ᶠ c in 𝓝 (0 : ℂ), c • z ∈ V := hcont.continuousAt.preimage_mem_nhds h0
      have h1 : ∀ᶠ c in 𝓝[≠] (0 : ℂ), c • z ∈ V := h2.filter_mono nhdsWithin_le_nhds
      obtain ⟨c, hcV, hc0⟩ := (h1.and self_mem_nhdsWithin).exists
      refine (lower (c • z) (hC c hc0 z hz) (smul_ne_zero hc0 hz0) V (hVo.mem_nhds hcV)).trans ?_
      exact dimH_mono (inter_subset_inter_right _ hVU)
    · exact lower x hx hx0 U hU
  · have hx0 : x ≠ 0 := fun h0 => by
      have h2 : sqNorm x = 2 := hx.2
      rw [h0] at h2
      simp [sqNorm] at h2
    obtain ⟨κ, _, M, hκ, hMx, hM⟩ := hproj x hx.1 hx0
    exact finrank_le_dimH_sphere hC hx.2 hMx hM hU hκ.symm

end LocalDimension

section Hypercone

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- A nonzero polynomial whose zero set is a cone vanishes identically on no slice `z j = 1`. -/
theorem exists_slice_ne_zero {f : MvPolynomial ι ℂ} (hf : f ≠ 0)
    (hC : ∀ c : ℂ, c ≠ 0 → ∀ z : ι → ℂ, eval z f = 0 → eval (c • z) f = 0) (j : ι) :
    ∃ z : ι → ℂ, z j = 1 ∧ eval z f ≠ 0 := by
  by_contra h
  push Not at h
  refine mul_ne_zero (X_ne_zero (R := ℂ) j) hf (MvPolynomial.funext fun z => ?_)
  rw [_root_.map_mul, eval_X, _root_.map_zero]
  by_cases hz : z j = 0
  · rw [hz, zero_mul]
  · have h1 := hC (z j) hz _ (h ((z j)⁻¹ • z) (inv_mul_cancel₀ hz))
    rw [smul_smul, mul_inv_cancel₀ hz, one_smul] at h1
    rw [h1, mul_zero]

/-- The zero cone of a nonzero polynomial in `m` variables has pure real dimension `2 m - 2`. -/
theorem pureConeDim_zeroSet {e : ℕ} (he : e + 4 = 2 * Fintype.card ι) {f : MvPolynomial ι ℂ}
    (hf : f ≠ 0) (hC : ∀ c : ℂ, c ≠ 0 → ∀ z : ι → ℂ, eval z f = 0 → eval (c • z) f = 0)
    (hne : ∃ z : ι → ℂ, eval z f = 0 ∧ z ≠ 0) :
    PureConeDim (e + 1) {z : ι → ℂ | eval z f = 0} := by
  refine pureConeDim_of_projection rfl hC hne
    (fun j => smoothCover_slice he j (exists_slice_ne_zero hf hC j)) fun x hx hx0 => ?_
  have hd : Differentiable ℂ fun z : ι → ℂ => eval z f :=
    (contDiff_eval f).differentiable (by simp)
  obtain ⟨v, hv⟩ := exists_direction (x := x) (r := 1) hd.differentiableOn (by
    by_contra h
    push Not at h
    exact hf (eq_zero_of_eval_ball one_pos h))
  have hv0 : v ≠ 0 := fun h0 => hv (Filter.Eventually.of_forall fun t => by
    rw [h0, smul_zero, add_zero]
    exact hx)
  obtain ⟨k, L, hL, hLv, hLk⟩ := exists_projection hv0
  refine ⟨{l // l ≠ k}, inferInstance, L, by have := finrank_ne k; omega, fun h0 => hv ?_,
    fun U hU => image_zeros_mem_nhds isOpen_univ (mem_univ x) hd.differentiableOn hx hv hL hLv hU⟩
  obtain ⟨c, hc⟩ := hLk x h0
  have hc0 : c ≠ 0 := fun h1 => hx0 (by rw [hc, h1, zero_smul])
  have h1 : ∀ᶠ t in 𝓝 (0 : ℂ), 1 + t * c⁻¹ ≠ 0 :=
    ContinuousAt.eventually_ne (by fun_prop) (by simp)
  filter_upwards [h1] with t ht
  have h2 : x + t • v = (1 + t * c⁻¹) • x := by
    rw [add_smul, one_smul, mul_smul]
    congr 2
    rw [hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  rw [h2]
  exact hC _ ht x hx

end Hypercone

section QuadricSection

/-- Four differentiable branches of the square root that together give every nonzero number. -/
theorem exists_sqrt_branches : ∃ (s : Bool × Bool → ℂ → ℂ) (D : Bool × Bool → Set ℂ),
    (∀ b, IsOpen (D b)) ∧ (∀ b c, s b c ^ 2 = c) ∧
      (∀ b, ∀ c ∈ D b, DifferentiableAt ℂ (s b) c) ∧
        ∀ a : ℂ, a ≠ 0 → ∃ b, a ^ 2 ∈ D b ∧ s b (a ^ 2) = a := by
  have sq : ∀ c : ℂ, (c ^ ((2 : ℕ) : ℂ)⁻¹) ^ 2 = c := fun c =>
    Complex.cpow_nat_inv_pow c two_ne_zero
  let r : Bool → ℂ → ℂ := fun b c =>
    if b then c ^ ((2 : ℕ) : ℂ)⁻¹ else Complex.I * (-c) ^ ((2 : ℕ) : ℂ)⁻¹
  have hr : ∀ b c, r b c ^ 2 = c := fun b c => by
    cases b
    · change (Complex.I * (-c) ^ ((2 : ℕ) : ℂ)⁻¹) ^ 2 = c
      rw [mul_pow, sq, Complex.I_sq]
      ring
    · exact sq c
  refine ⟨fun b c => (if b.1 then 1 else -1) * r b.2 c,
    fun b => if b.2 then Complex.slitPlane else {c | -c ∈ Complex.slitPlane}, fun b => ?_,
    fun b c => ?_, fun b c hc => ?_, fun a ha => ?_⟩
  · rcases b with ⟨b₁, _ | _⟩
    · change IsOpen {c | -c ∈ Complex.slitPlane}
      exact Complex.isOpen_slitPlane.preimage continuous_neg
    · exact Complex.isOpen_slitPlane
  · rw [mul_pow, hr]
    cases b.1 <;> simp
  · refine DifferentiableAt.const_mul ?_ _
    rcases b with ⟨b₁, _ | _⟩
    · have h1 : -c ∈ Complex.slitPlane := hc
      have h2 : DifferentiableAt ℂ (fun c : ℂ => (-c) ^ ((2 : ℕ) : ℂ)⁻¹) c :=
        differentiableAt_id.neg.cpow (differentiableAt_const _) h1
      exact h2.const_mul Complex.I
    · have h1 : c ∈ Complex.slitPlane := hc
      exact differentiableAt_id.cpow (differentiableAt_const _) h1
  · have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
    obtain ⟨b₂, hb₂⟩ : ∃ b₂ : Bool,
        a ^ 2 ∈ (if b₂ then Complex.slitPlane else {c | -c ∈ Complex.slitPlane}) := by
      by_cases h : a ^ 2 ∈ Complex.slitPlane
      · exact ⟨true, by simpa using h⟩
      · refine ⟨false, ?_⟩
        rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at h
        have h1 : (a ^ 2).re ≠ 0 := fun h0 => ha2 (Complex.ext h0 h.2)
        have h2 : -a ^ 2 ∈ Complex.slitPlane := by
          rw [Complex.mem_slitPlane_iff, Complex.neg_re]
          exact Or.inl (neg_pos.2 (lt_of_le_of_ne h.1 h1))
        simpa using h2
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hr b₂ (a ^ 2)) with h | h
    · exact ⟨(true, b₂), hb₂, by simpa using h⟩
    · exact ⟨(false, b₂), hb₂, by simp [h]⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- On the quadric `∑ z_j² = 0` a polynomial is linear in one coordinate. -/
theorem exists_linear_form (i : ι) (f : MvPolynomial ι ℂ) :
    ∃ a b : MvPolynomial {j // j ≠ i} ℂ, ∀ (c : ℂ) (w : {j // j ≠ i} → ℂ),
      c ^ 2 = -∑ j, w j ^ 2 → eval (insertAt i c w) f = eval w a + c * eval w b := by
  induction f using MvPolynomial.induction_on with
  | C r => exact ⟨C r, 0, fun c w _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨a, b, h1⟩ := hp
    obtain ⟨a', b', h2⟩ := hq
    refine ⟨a + a', b + b', fun c w hc => ?_⟩
    rw [_root_.map_add, h1 c w hc, h2 c w hc, _root_.map_add, _root_.map_add]
    ring
  | mul_X p j hp =>
    obtain ⟨a, b, h1⟩ := hp
    by_cases hj : j = i
    · refine ⟨-(∑ j, X j ^ 2) * b, a, fun c w hc => ?_⟩
      rw [_root_.map_mul, h1 c w hc, eval_X, hj, insertAt_same, _root_.map_mul, _root_.map_neg,
        _root_.map_sum]
      simp only [_root_.map_pow, eval_X]
      rw [← hc]
      ring
    · refine ⟨a * X ⟨j, hj⟩, b * X ⟨j, hj⟩, fun c w hc => ?_⟩
      rw [_root_.map_mul, h1 c w hc, eval_X, insertAt_of_ne c w ⟨j, hj⟩, _root_.map_mul,
        _root_.map_mul, eval_X]
      ring

omit [Fintype ι] [DecidableEq ι] in
/-- Minus a sum of squares of two or more variables is no square. -/
theorem sum_sq_ne_neg_sq {κ : Type} [Fintype κ] [DecidableEq κ] {j k : κ} (hjk : j ≠ k)
    (s : MvPolynomial κ ℂ) : s ^ 2 + ∑ l, X l ^ 2 ≠ 0 := by
  intro h
  have h0 : eval 0 s = 0 := by
    have h1 := congrArg (eval 0) h
    simpa using h1
  have hs : ¬ IsUnit s := fun hu => (hu.map (eval (0 : κ → ℂ))).ne_zero h0
  have hd : ∀ l, X l = s * -pderiv l s := fun l => by
    have h1 := congrArg (pderiv l) h
    have h2 : ∑ m, pderiv l (X m ^ 2 : MvPolynomial κ ℂ) = 2 * X l := by
      rw [Finset.sum_eq_single l]
      · rw [pderiv_pow, pderiv_X_self]
        simp
      · intro m _ hm
        rw [pderiv_pow, pderiv_X_of_ne hm, mul_zero]
      · exact fun h => absurd (Finset.mem_univ _) h
    rw [_root_.map_add, _root_.map_sum, h2, pderiv_pow, _root_.map_zero] at h1
    have h3 : (2 : MvPolynomial κ ℂ) ≠ 0 := by
      have h4 := (C_injective κ ℂ).ne (two_ne_zero : (2 : ℂ) ≠ 0)
      rwa [C_0, show (C (2 : ℂ) : MvPolynomial κ ℂ) = 2 from map_ofNat C 2] at h4
    refine mul_left_cancel₀ h3 ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at h1
    linear_combination h1
  have irr : ∀ l, IsUnit (-pderiv l s) := fun l =>
    ((prime_X (R := ℂ) (i := l)).irreducible.isUnit_or_isUnit (hd l)).resolve_left hs
  have h1 : (X j : MvPolynomial κ ℂ) ∣ X k := by
    have h2 : (X j : MvPolynomial κ ℂ) ∣ s := by
      rw [hd j]
      exact (irr j).mul_right_dvd.2 dvd_rfl
    exact h2.trans (hd k ▸ dvd_mul_right _ _)
  exact hjk (X_dvd_X.1 h1)

/-- The product of the two values of a polynomial over a point of the quadric is a nonzero
polynomial in the other coordinates, unless the polynomial vanishes on the whole quadric. -/
theorem exists_norm_polynomial (hι : 3 ≤ Fintype.card ι) {f : MvPolynomial ι ℂ}
    (hf : ∃ z : ι → ℂ, ∑ j, z j ^ 2 = 0 ∧ eval z f ≠ 0) (i : ι) :
    ∃ g : MvPolynomial {j // j ≠ i} ℂ, g ≠ 0 ∧ ∀ (c : ℂ) (w : {j // j ≠ i} → ℂ),
      c ^ 2 = -∑ j, w j ^ 2 →
        eval w g = eval (insertAt i c w) f * eval (insertAt i (-c) w) f := by
  obtain ⟨a, b, hab⟩ := exists_linear_form i f
  refine ⟨a ^ 2 + (∑ j, X j ^ 2) * b ^ 2, fun h => ?_, fun c w hc => ?_⟩
  · obtain ⟨z, hz, hzf⟩ := hf
    by_cases hb : b = 0
    · have ha : a = 0 := by simpa [hb] using h
      have h1 : z i ^ 2 = -∑ j : {j // j ≠ i}, z j.1 ^ 2 := by
        have h2 := sum_insertAt_sq i (z i) fun j => z j.1
        rw [insertAt_restrict, hz] at h2
        exact eq_neg_of_add_eq_zero_left h2.symm
      have h3 := hab (z i) (fun j => z j.1) h1
      rw [insertAt_restrict, ha, hb, _root_.map_zero, mul_zero, add_zero] at h3
      exact hzf h3
    · have h1 : b ^ 2 ∣ a ^ 2 := ⟨-∑ j, X j ^ 2, by linear_combination h⟩
      obtain ⟨s, hs⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff two_ne_zero).1 h1
      have h2 : b ^ 2 * (s ^ 2 + ∑ j, X j ^ 2) = 0 := by
        rw [hs] at h
        linear_combination h
      have hcard : 1 < Fintype.card {j // j ≠ i} := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
        omega
      obtain ⟨j, k, hjk⟩ := Fintype.exists_pair_of_one_lt_card hcard
      exact sum_sq_ne_neg_sq hjk s ((mul_eq_zero.1 h2).resolve_left (pow_ne_zero 2 hb))
  · rw [hab c w hc, hab (-c) w (by rw [neg_sq, hc]), _root_.map_add, _root_.map_mul,
      _root_.map_pow, _root_.map_pow, _root_.map_sum]
    simp only [_root_.map_pow, eval_X]
    linear_combination (eval w b) ^ 2 * hc

/-- The cone `∑ z_j² = 0`, `f = 0` in `m` complex variables has pure real dimension `2 m - 4`,
unless `f` vanishes on the whole quadric. -/
theorem pureConeDim_quadric_section {e : ℕ} (he : e + 6 = 2 * Fintype.card ι)
    {f : MvPolynomial ι ℂ} (hf : ∃ z : ι → ℂ, ∑ j, z j ^ 2 = 0 ∧ eval z f ≠ 0)
    (hC : ∀ c : ℂ, c ≠ 0 → ∀ z : ι → ℂ, eval z f = 0 → eval (c • z) f = 0)
    (hne : ∃ z : ι → ℂ, (∑ j, z j ^ 2 = 0 ∧ eval z f = 0) ∧ z ≠ 0) :
    PureConeDim (e + 1) {z : ι → ℂ | ∑ j, z j ^ 2 = 0 ∧ eval z f = 0} := by
  have hι : 3 ≤ Fintype.card ι := by omega
  have hscale : ∀ {κ : Type} [Fintype κ] (c : ℂ) (w : κ → ℂ),
      ∑ j, (c • w) j ^ 2 = c ^ 2 * ∑ j, w j ^ 2 := fun c w => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [Pi.smul_apply, smul_eq_mul, mul_pow]
  have hCV : ∀ c : ℂ, c ≠ 0 → ∀ z ∈ {z : ι → ℂ | ∑ j, z j ^ 2 = 0 ∧ eval z f = 0},
      c • z ∈ {z : ι → ℂ | ∑ j, z j ^ 2 = 0 ∧ eval z f = 0} := fun c hc z hz =>
    ⟨by rw [hscale, hz.1, mul_zero], hC c hc z hz.2⟩
  obtain ⟨s, D, hDo, hs2, hsd, hsa⟩ := exists_sqrt_branches
  have hq : ∀ {κ : Type} [Fintype κ], Differentiable ℂ fun w : κ → ℂ => -∑ j, w j ^ 2 :=
    fun {κ} _ => (Differentiable.fun_sum fun j _ => (differentiable_apply j).fun_pow 2).fun_neg
  have hψ : ∀ (i : ι) (b : Bool × Bool) (w : {j // j ≠ i} → ℂ), -∑ j, w j ^ 2 ∈ D b →
      DifferentiableAt ℂ (fun w : {j // j ≠ i} → ℂ => insertAt i (s b (-∑ j, w j ^ 2)) w) w :=
    fun i b w hw => differentiableAt_pi.2 fun j => by
      by_cases hj : j = i
      · simp only [insertAt, hj, ↓reduceDIte]
        exact DifferentiableAt.comp (g := s b) w (hsd b _ hw) (hq w)
      · simp only [insertAt, hj, ↓reduceDIte]
        exact differentiableAt_apply _ _
  have hrest : ∀ (i : ι) (z : ι → ℂ), ∑ j, z j ^ 2 = 0 →
      z i ^ 2 = -∑ j : {j // j ≠ i}, z j.1 ^ 2 := fun i z hz => by
    have h2 := sum_insertAt_sq i (z i) fun j => z j.1
    rw [insertAt_restrict, hz] at h2
    exact eq_neg_of_add_eq_zero_left h2.symm
  refine pureConeDim_of_projection rfl hCV hne (fun j => ?_) fun x hx hx0 => ?_
  · have piece : ∀ p : {i // i ≠ j} × (Bool × Bool), SmoothCover e
        ({z : ι → ℂ | (∑ j, z j ^ 2 = 0 ∧ eval z f = 0) ∧ z j = 1} ∩
          {z | z p.1.1 ^ 2 ∈ D p.2 ∧ s p.2 (z p.1.1 ^ 2) = z p.1.1}) := by
      rintro ⟨⟨i, hij⟩, b⟩
      obtain ⟨g, hg0, hg⟩ := exists_norm_polynomial hι hf i
      have hgC : ∀ c : ℂ, c ≠ 0 → ∀ w : {j // j ≠ i} → ℂ, eval w g = 0 → eval (c • w) g = 0 := by
        intro c hc w hw
        have h1 := hs2 (true, true) (-∑ j, w j ^ 2)
        set a := s (true, true) (-∑ j, w j ^ 2)
        rw [hg a w h1] at hw
        rw [hg (c * a) (c • w) (by rw [mul_pow, h1, hscale]; ring), ← mul_neg, ← smul_insertAt,
          ← smul_insertAt]
        rcases mul_eq_zero.1 hw with h | h
        · rw [hC c hc _ h, zero_mul]
        · rw [hC c hc _ h, mul_zero]
      have hcard : e + 4 = 2 * Fintype.card {j // j ≠ i} := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
        omega
      have h1 := smoothCover_slice hcard ⟨j, hij.symm⟩ (exists_slice_ne_zero hg0 hgC ⟨j, hij.symm⟩)
      refine ((h1.mono (inter_subset_left (t := {w | -∑ j, w j ^ 2 ∈ D b}))).image
        (ψ := fun w => insertAt i (s b (-∑ j, w j ^ 2)) w) (T := {w | -∑ j, w j ^ 2 ∈ D b})
        (fun w hw => ((hψ i b w hw).restrictScalars ℝ).differentiableWithinAt)
        inter_subset_right).mono ?_
      rintro z ⟨⟨⟨hz, hzf⟩, hzj⟩, hzD, hzs⟩
      change z i ^ 2 ∈ D b at hzD
      change s b (z i ^ 2) = z i at hzs
      have h2 := hrest i z hz
      refine ⟨fun j => z j.1, ⟨⟨?_, hzj⟩, ?_⟩, ?_⟩
      · rw [hg (z i) _ h2, insertAt_restrict, hzf, zero_mul]
      · change -∑ j : {j // j ≠ i}, z j.1 ^ 2 ∈ D b
        rwa [← h2]
      · change insertAt i (s b (-∑ j : {j // j ≠ i}, z j.1 ^ 2)) (fun j => z j.1) = z
        rw [← h2, hzs, insertAt_restrict]
    refine (SmoothCover.iUnion piece).mono ?_
    rintro z ⟨⟨hz, hzf⟩, hzj⟩
    obtain ⟨i, hi⟩ : ∃ i : {i // i ≠ j}, z i.1 ≠ 0 := by
      by_contra h
      push Not at h
      have h1 := hrest j z hz
      rw [Finset.sum_eq_zero fun i _ => by rw [h i, zero_pow two_ne_zero]] at h1
      have h2 : z j = 1 := hzj
      rw [h2] at h1
      norm_num at h1
    obtain ⟨b, hb⟩ := hsa _ hi
    exact mem_iUnion.2 ⟨(i, b), ⟨⟨hz, hzf⟩, hzj⟩, hb⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hx0
    rw [Pi.zero_apply] at hi
    obtain ⟨b, hbD, hbs⟩ := hsa _ hi
    obtain ⟨g, hg0, hg⟩ := exists_norm_polynomial hι hf i
    let R : (ι → ℂ) →L[ℂ] {j // j ≠ i} → ℂ := ContinuousLinearMap.pi fun j => coordForm j.1
    let ψ : ({j // j ≠ i} → ℂ) → ι → ℂ := fun w => insertAt i (s b (-∑ j, w j ^ 2)) w
    let O : Set ({j // j ≠ i} → ℂ) := {w | -∑ j, w j ^ 2 ∈ D b}
    have hOo : IsOpen O := (hDo b).preimage hq.continuous
    have hx2 : x i ^ 2 = -∑ j, R x j ^ 2 := hrest i x hx.1
    have hxO : R x ∈ O := by
      change -∑ j, R x j ^ 2 ∈ D b
      rwa [← hx2]
    have hψx : ψ (R x) = x := by
      change insertAt i (s b (-∑ j, R x j ^ 2)) (R x) = x
      rw [← hx2, hbs]
      exact insertAt_restrict i x
    have hψV : ∀ w, ∑ j, ψ w j ^ 2 = 0 := fun w => by
      change ∑ j, insertAt i (s b (-∑ j, w j ^ 2)) w j ^ 2 = 0
      rw [sum_insertAt_sq, hs2]
      ring
    have hRψ : ∀ w, R (ψ w) = w := fun w => funext fun j => insertAt_of_ne _ w j
    let h : ({j // j ≠ i} → ℂ) → ℂ := fun w => eval (ψ w) f
    have hhd : DifferentiableOn ℂ h O := fun w hw =>
      (DifferentiableAt.comp (g := fun z : ι → ℂ => eval z f) w
        ((contDiff_eval f).differentiable (by simp) _)
        (hψ i b w hw)).differentiableWithinAt
    have hhx : h (R x) = 0 := by
      change eval (ψ (R x)) f = 0
      rw [hψx]
      exact hx.2
    obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.1 hOo _ hxO
    obtain ⟨v, hv⟩ := exists_direction (hhd.mono hrO) (by
      by_contra hcon
      push Not at hcon
      refine hg0 (eq_zero_of_eval_ball (x := R x) hr fun w hw => ?_)
      have h1 : eval (insertAt i (s b (-∑ j, w j ^ 2)) w) f = 0 := hcon w hw
      rw [hg _ w (hs2 b _), h1, zero_mul])
    have hv0 : v ≠ 0 := fun h0 => hv (Filter.Eventually.of_forall fun t => by
      rw [h0, smul_zero, add_zero]
      exact hhx)
    obtain ⟨k, L, hL, hLv, hLk⟩ := exists_projection hv0
    refine ⟨{l // l ≠ k}, inferInstance, L.comp R, ?_, fun h0 => hv ?_, fun U hU => ?_⟩
    · have h1 := finrank_ne k
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq] at h1
      omega
    · obtain ⟨c, hc⟩ := hLk (R x) h0
      have hRx0 : R x ≠ 0 := fun h1 => hi (by
        rw [h1] at hx2
        simpa using hx2)
      have hc0 : c ≠ 0 := fun h1 => hRx0 (by rw [hc, h1, zero_smul])
      have hline : ∀ t : ℂ, R x + t • v = (1 + t * c⁻¹) • R x := fun t => by
        rw [add_smul, one_smul, mul_smul]
        congr 2
        rw [hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
      have e1 : ∀ᶠ t in 𝓝 (0 : ℂ), 1 + t * c⁻¹ ≠ 0 :=
        ContinuousAt.eventually_ne (by fun_prop) (by simp)
      have hcont : ContinuousAt (fun t : ℂ => s b (-∑ j, (R x + t • v) j ^ 2)) 0 := by
        have h1 : ContinuousAt (fun t : ℂ => -∑ j, (R x + t • v) j ^ 2) 0 := by fun_prop
        refine ContinuousAt.comp (g := s b) ?_ h1
        refine (hsd b _ ?_).continuousAt
        rw [zero_smul, add_zero]
        exact hxO
      have e2 : ∀ᶠ t in 𝓝 (0 : ℂ),
          s b (-∑ j, (R x + t • v) j ^ 2) + (1 + t * c⁻¹) * x i ≠ 0 := by
        refine ContinuousAt.eventually_ne (hcont.add (by fun_prop)) ?_
        rw [zero_smul, add_zero, ← hx2, hbs, zero_mul, add_zero, one_mul, ← two_mul]
        exact mul_ne_zero two_ne_zero hi
      filter_upwards [e1, e2] with t h1 h2
      have h3 : s b (-∑ j, (R x + t • v) j ^ 2) = (1 + t * c⁻¹) * x i := by
        have h4 := hs2 b (-∑ j, (R x + t • v) j ^ 2)
        have h5 : -∑ j, (R x + t • v) j ^ 2 = ((1 + t * c⁻¹) * x i) ^ 2 := by
          rw [hline, hscale, mul_pow, hx2]
          ring
        rw [h5] at h4
        rw [← h5] at h4
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 (h4.trans h5) with h6 | h6
        · exact h6
        · exact absurd (by rw [h6]; ring) h2
      change eval (insertAt i (s b (-∑ j, (R x + t • v) j ^ 2)) (R x + t • v)) f = 0
      rw [h3, hline, ← smul_insertAt]
      have h6 : insertAt i (x i) (R x) = x := insertAt_restrict i x
      rw [h6]
      exact hC _ h1 x hx.2
    · have hU' : ψ ⁻¹' U ∈ 𝓝 (R x) :=
        (hψ i b _ hxO).continuousAt.preimage_mem_nhds (by
          change U ∈ 𝓝 (ψ (R x))
          rwa [hψx])
      refine mem_of_superset (image_zeros_mem_nhds hOo hxO hhd hhx hv hL hLv hU') ?_
      rintro _ ⟨w, ⟨hw0, hwU⟩, rfl⟩
      refine ⟨ψ w, ⟨⟨hψV w, hw0⟩, hwU⟩, ?_⟩
      change L (R (ψ w)) = L w
      rw [hRψ]

end QuadricSection

end PolynomialZeroSet
