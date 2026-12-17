/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GramTrace
public import GororobaMath.CayleyDickson.GramScore
public import GororobaMath.CayleyDickson.GramRadial
public import GororobaMath.CayleyDickson.GramWindowTest

/-! # A common trace reference for a whole Gaussian block -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Topology Module
open scoped RealInnerProductSpace
namespace GramLimit

abbrev normalVector (n : ℕ) := Measure.pi (fun _ : Fin n => gaussianReal 0 1)

variable {n : ℕ}

theorem one_coordinate (F g : (Fin (n + 1) → ℝ) → ℝ) (i : Fin (n + 1))
    (hm : Measurable F) (hg : Measurable g)
    {C K : ℝ} (bf : ∀ z, ‖F z‖ ≤ C) (bg : ∀ z, ‖g z‖ ≤ K)
    (hd : ∀ z, HasDerivAt (fun t : ℝ => F (z + t • Pi.single i 1)) (g z) 0) :
    Integrable (fun z => z i * g z) (normalVector (n + 1)) ∧
    Integrable (fun z => (z i ^ 2 - 1) * F z) (normalVector (n + 1)) ∧
    ∫ z, z i * g z ∂normalVector (n + 1) =
      ∫ z, (z i ^ 2 - 1) * F z ∂normalVector (n + 1) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm
  have he : MeasurePreserving e ((gaussianReal 0 1).prod (normalVector n))
      (normalVector (n + 1)) := MeasurePreserving.symm _
    (measurePreserving_piFinSuccAbove (fun _ => gaussianReal 0 1) i)
  have hv := measurePreserving_eval (fun _ : Fin (n + 1) => gaussianReal 0 1) i
  have hx : MemLp id 2 (gaussianReal 0 1) := memLp_id_gaussianReal' _ (by simp)
  have hz : MemLp (fun z => z i) 2 (normalVector (n + 1)) := hx.comp_measurePreserving hv
  have a := (hz.integrable (by norm_num)).mul_bdd hg.aestronglyMeasurable
    (Eventually.of_forall bg)
  have b := (hz.integrable_sq.sub (integrable_const (1 : ℝ))).mul_bdd
    hm.aestronglyMeasurable (Eventually.of_forall bf)
  refine ⟨a, b, ?_⟩
  rw [← he.integral_comp' (fun z => z i * g z), ← he.integral_comp' (fun z => (z i^2-1) * F z),
    integral_prod_symm (fun z => e z i * g (e z)) ((he.integrable_comp a.1).mpr a),
    integral_prod_symm (fun z => (e z i ^ 2 - 1) * F (e z)) ((he.integrable_comp b.1).mpr b)]
  apply integral_congr_ae
  filter_upwards with w
  have key (x : ℝ) : e (x,w) i = x := Fin.insertNth_apply_same (α := fun _ => ℝ) i x w
  simp only [key]
  refine radial_coordinate (fun x => F (e (x,w))) (fun x => g (e (x,w))) ?_
    (hg.comp (he.measurable.comp (measurable_id.prodMk measurable_const)))
    (fun x => bf _) (fun x => bg _)
  intro x
  have shift (t : ℝ) : e (t,w) = e (x,w) + (t-x) • Pi.single i (1 : ℝ) := by
    apply funext
    refine i.forall_iff_succAbove.mpr ⟨?_, fun k => ?_⟩
    · simp [key]
    · have h (s : ℝ) : e (s,w) (i.succAbove k) = w k :=
        Fin.insertNth_apply_succAbove (α := fun _ => ℝ) i s w k
      simp [h]
  have h := hd (e (x,w))
  rw [← sub_self x] at h
  rw [show (fun t => F (e (t,w))) = (fun t => F (e (x,w) + (t-x) • Pi.single i 1)) from
    funext fun t => congrArg F (shift t)]
  simpa only [Function.comp_def, mul_one] using
    h.comp (h := fun t => t - x) x ((hasDerivAt_id' x).sub_const x)


theorem block_parts (F : (Fin (n + 1) → ℝ) → ℝ)
    (g : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ)
    (hm : Measurable F) {C : ℝ} (bf : ∀ z, ‖F z‖ ≤ C)
    (bg : ∀ i, ∃ K : ℝ, ∀ z, ‖g i z‖ ≤ K)
    (hd : ∀ i z, HasDerivAt (fun t : ℝ => F (z + t • Pi.single i 1)) (g i z) 0) :
    ∫ z, ∑ i, z i * g i z ∂normalVector (n + 1) =
      ∫ z, ((∑ i, (z i)^2) - Fintype.card (Fin (n + 1))) * F z ∂normalVector (n + 1) := by
  have mg (i) : Measurable (g i) := by
    refine measurable_of_tendsto_metrizable' (𝓝[≠] (0 : ℝ))
      (f := fun h z => h⁻¹ • (F (z + (0+h) • Pi.single i 1) - F (z + (0:ℝ) • Pi.single i 1)))
      (fun h => ?_) ?_
    · fun_prop
    · exact tendsto_pi_nhds.mpr fun z => hasDerivAt_iff_tendsto_slope_zero.mp (hd i z)
  choose K hK using bg
  have p (i) := one_coordinate F (g i) i hm (mg i) bf (hK i) (hd i)
  have he (z : Fin (n + 1) → ℝ) :
      ((∑ i, (z i)^2) - Fintype.card (Fin (n + 1))) * F z =
        ∑ i, (z i ^ 2 - 1) * F z := by
    rw [← sum_mul, sum_sub_distrib]
    simp
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => (p i).1),
    integral_finsetSum _ (fun i _ => (p i).2.1)]
  exact sum_congr rfl fun i _ => (p i).2.2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {A B : E →ₗ[ℝ] E}

/-- The derivative as a linear function of its perturbation. -/
def response (a : A.IsSymmetric) (f : ℝ → ℝ) : (E →ₗ[ℝ] E) →ₗ[ℝ] ℝ where
  toFun D := ∑ i, f (a.eigenvalues rfl i) *
    ⟪a.eigenvectorBasis rfl i, D (a.eigenvectorBasis rfl i)⟫
  map_add' _ _ := by simp only [LinearMap.add_apply, inner_add_right, mul_add, sum_add_distrib]
  map_smul' _ _ := by
    simp only [LinearMap.smul_apply, real_inner_smul_right, RingHom.id_apply, smul_eq_mul,
      mul_sum]
    exact sum_congr rfl fun i _ => by ring

theorem response_bound (a : A.IsSymmetric) {f : ℝ → ℝ} (unit : ∀ s, |f s| ≤ 1)
    (D : E →ₗ[ℝ] E) :
    ‖response a f D‖ ≤ ∑ _i : Fin (finrank ℝ E), ‖D.toContinuousLinearMap‖ := by
  rw [Real.norm_eq_abs]
  simp only [response, LinearMap.coe_mk, AddHom.coe_mk]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  let v := a.eigenvectorBasis rfl i
  have hv : ‖v‖ = 1 := (a.eigenvectorBasis rfl).orthonormal.1 i
  rw [abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (unit _)).trans ?_
  refine (abs_real_inner_le_norm v (D v)).trans ?_
  have h := D.toContinuousLinearMap.le_opNorm v
  rw [hv, one_mul]
  rw [hv, mul_one] at h
  exact h

private theorem congr_primitive (a : A.IsSymmetric) (b : B.IsSymmetric)
    (h : A = B) (f : ℝ → ℝ) : primitiveSum a f = primitiveSum b f := by
  subst B
  rfl

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem primitive_continuous (P : V →ₗ[ℝ] E →ₗ[ℝ] E)
    (sym : ∀ z, (A + P z).IsSymmetric) {f : ℝ → ℝ} {L : ℝ} (hf : Integrable f)
    (hL : 0 ≤ L) (lip : ∀ s t, |f t - f s| ≤ L * |t - s|) :
    Continuous (fun z => primitiveSum (sym z) f) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let u := (sym x).eigenvectorBasis rfl
  let D (v : E) : V →ₗ[ℝ] E := (LinearMap.applyₗ v).comp P
  let R := (response (sym x) f).comp P
  let b (z : V) := L * ∑ i, ‖D (u i) z - D (u i) x‖ ^ 2
  have hb : Continuous b := by
    have hc (v : E) := (D v).continuous_of_finiteDimensional
    unfold b
    fun_prop
  have ht : Tendsto b (𝓝 x) (𝓝 0) := by
    simpa [b] using (hb.tendsto x)
  have e (z : V) :
      ‖primitiveSum (sym z) f - primitiveSum (sym x) f - (R z - R x)‖ ≤ b z := by
    have h := trace_error (sym x) (sym z) hf hL lip
    have eq : A + P z - (A + P x) = P z - P x := by abel
    have r : R z - R x = response (sym x) f (P z - P x) :=
      (map_sub (response (sym x) f) (P z) (P x)).symm
    rw [Real.norm_eq_abs, r]
    simp only [eq, LinearMap.sub_apply] at h
    exact h
  have hc := (squeeze_zero_norm e ht).add
    ((R.continuous_of_finiteDimensional.tendsto x).sub_const (R x))
  rw [ContinuousAt, ← tendsto_sub_nhds_zero_iff]
  simpa only [sub_self, add_zero, sub_add_cancel] using hc

/-- Linearity bounds every primitive difference by C. Center the enclosing
interval of length C at its midpoint before integration by parts. -/
theorem block_response (P : (Fin (n + 1) → ℝ) →ₗ[ℝ] E →ₗ[ℝ] E)
    (sym : ∀ z, (A + P z).IsSymmetric) {f : ℝ → ℝ} {L : ℝ} (hf : Integrable f)
    (hL : 0 ≤ L) (lip : ∀ s t, |f t - f s| ≤ L * |t - s|) (unit : ∀ s, |f s| ≤ 1)
    (r : ℕ) (rank : ∀ z, finrank ℝ (P z).range ≤ r) :
    |∫ z, response (sym z) f (P z) ∂normalVector (n + 1)| ≤
      Real.sqrt (2 * (↑(n + 1) : ℝ)) * ((r * ∫ t, |f t|) / 2) := by
  let G := fun z => primitiveSum (sym z) f
  let C := (r : ℝ) * ∫ t, |f t|
  let M := sSup (Set.range G)
  let F := fun z => G z - (M - C / 2)
  let basis (i : Fin (n+1)) : Fin (n+1) → ℝ := Pi.single i 1
  let g := fun i z => response (sym z) f (P (basis i))
  have hdiam (z w : Fin (n + 1) → ℝ) : |G z - G w| ≤ C := by
    have p := primitive_rank (sym z) (sym w) hf
    have he : (A + P z - (A + P w)).range = (P (z - w)).range := by
      have hsub : A + P z - (A + P w) = P (z - w) := by
        rw [map_sub]
        abel
      rw [hsub]
    rw [he] at p
    exact p.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast rank (z - w))
      (integral_nonneg fun _ => abs_nonneg _))
  have hbdd : BddAbove (Set.range G) := by
    refine ⟨G 0 + C, ?_⟩
    rintro _ ⟨z, rfl⟩
    linarith [(abs_sub_le_iff.mp (hdiam z 0)).1]
  have hle (z) : G z ≤ M := le_csSup hbdd (Set.mem_range_self z)
  have hge (z) : M ≤ G z + C := by
    refine csSup_le (Set.range_nonempty G) ?_
    rintro _ ⟨w, rfl⟩
    linarith [(abs_sub_le_iff.mp (hdiam w z)).1]
  have hm : Measurable F :=
    ((primitive_continuous P sym hf hL lip).sub continuous_const).measurable
  have bf (z) : ‖F z‖ ≤ C / 2 := by
    rw [Real.norm_eq_abs, abs_le]
    unfold F
    exact ⟨by linarith [hge z], by linarith [hle z]⟩
  have bg (i) : ∃ K : ℝ, ∀ z, ‖g i z‖ ≤ K :=
    ⟨_, fun z => response_bound (sym z) unit (P (basis i))⟩
  have hd (i z) : HasDerivAt (fun t : ℝ => F (z + t • basis i)) (g i z) 0 := by
    have eq (t : ℝ) : A + P (z + t • basis i) = A + P z + t • P (basis i) := by
      rw [map_add, map_smul, add_assoc]
    have s (t : ℝ) : (A + P z + t • P (basis i)).IsSymmetric := by
      rw [← eq]
      exact sym _
    have he : (fun t : ℝ => F (z + t • basis i)) =
        fun t => primitiveSum (s t) f - (M - C / 2) :=
      funext fun t => congrArg (· - (M - C / 2))
        (congr_primitive _ _ (eq t) f)
    have hg : response (s 0) f (P (basis i)) = g i z := by
      have aux {U V : E →ₗ[ℝ] E} (a : U.IsSymmetric) (b : V.IsSymmetric) (h : U = V) :
          response a f = response b f := by subst V; rfl
      exact congrArg (fun w : (E →ₗ[ℝ] E) →ₗ[ℝ] ℝ => w (P (basis i)))
        (aux (s 0) (sym z) (by rw [zero_smul, add_zero]))
    rw [he, ← hg]
    exact (primitive_deriv _ _ s hf hL lip 0).sub_const _
  have hz (z : Fin (n+1) → ℝ) : ∑ i, z i * g i z = response (sym z) f (P z) := by
    have h (i) : z i • basis i = Pi.single i (z i) := by
      ext j
      by_cases hj : j = i
      · simp [basis, hj]
      · simp [basis, Pi.single_eq_of_ne hj]
    calc
      _ = response (sym z) f (P (∑ i, z i • basis i)) := by
        simp only [map_sum, map_smul, smul_eq_mul, g]
      _ = _ := by simp_rw [h, univ_sum_single]
  have hp := block_parts F g hm bf bg hd
  simp_rw [hz] at hp
  rw [hp]
  have hc : 0 ≤ C / 2 := div_nonneg (mul_nonneg (by positivity)
    (integral_nonneg fun _ => abs_nonneg _)) (by norm_num)
  simpa only [Fintype.card_fin] using score_bound F (C / 2) hc
    (fun z => by rw [← Real.norm_eq_abs]; exact bf z)

/-- Two real coordinates per retained label and a test of total mass at most
4δ give the paired coefficient, uniformly over the complementary matrix A. -/
theorem pair_response (P : (Fin (n + 1) → ℝ) →ₗ[ℝ] E →ₗ[ℝ] E)
    (sym : ∀ z, (A + P z).IsSymmetric) {f : ℝ → ℝ} {L m δ : ℝ} (hf : Integrable f)
    (hL : 0 ≤ L) (lip : ∀ s t, |f t - f s| ≤ L * |t - s|) (unit : ∀ s, |f s| ≤ 1)
    (r : ℕ) (rank : ∀ z, finrank ℝ (P z).range ≤ r)
    (dim : (n : ℝ) + 1 ≤ 2 * m) (mass : ∫ t, |f t| ≤ 4 * δ) :
    |∫ z, response (sym z) f (P z) ∂normalVector (n + 1)| ≤
      4 * δ * Real.sqrt m * r := by
  have hm : 0 ≤ m := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hs : Real.sqrt (2 * (↑(n + 1) : ℝ)) ≤ 2 * Real.sqrt m := by
    apply Real.sqrt_le_iff.mpr
    rw [mul_pow, Real.sq_sqrt hm]
    push_cast
    exact ⟨by positivity, by linarith⟩
  refine (block_response P sym hf hL lip unit r rank).trans ?_
  calc
    _ ≤ 2 * Real.sqrt m * ((r * (4 * δ)) / 2) :=
      mul_le_mul hs
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left mass (by positivity))
          (by norm_num))
        (div_nonneg (mul_nonneg (by positivity) (integral_nonneg fun _ => abs_nonneg _))
          (by norm_num))
        (by positivity)
    _ = _ := by ring

/-- Young's inequality absorbs the diagonal contribution before averaging.
The energy can be computed in any fixed basis, even at multiple eigenvalues. -/
theorem window_balance {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : A.IsSymmetric) (b : B.IsSymmetric) (U : OrthonormalBasis κ ℝ E)
    (P : ι → E →ₗ[ℝ] E) (split : A = B + ∑ i, P i)
    (f : ℝ → ℝ) (unit : ∀ s, |f s| ≤ 1)
    (support : ∀ s, 3 / 2 * |f s| ≤ s * f s) :
    ∑ j, |f (a.eigenvalues rfl j)| ≤
      (∑ i, response a f (P i)) + (∑ k, ‖B (U k)‖ ^ 2) / 2 := by
  let v := a.eigenvectorBasis rfl
  have energy : ∑ j, ‖B (v j)‖ ^ 2 = ∑ k, ‖B (U k)‖ ^ 2 := by
    simp_rw [← real_inner_self_eq_norm_sq]
    conv_lhs => enter [2, j]; rw [← U.sum_inner_mul_inner]
    conv_rhs => enter [2, k]; rw [← v.sum_inner_mul_inner]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
    rw [b (v j) (U k), ← b (U k) (v j), mul_comm]
  have balance : ∑ j, |f (a.eigenvalues rfl j)| ≤
      response a f A - response a f B + (∑ j, ‖B (v j)‖ ^ 2) / 2 := by
    simp only [response, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← sum_sub_distrib, sum_div, ← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    let x := a.eigenvalues rfl j
    have h : A (v j) = x • v j := by
      simpa only [RCLike.ofReal_real_eq_id, id_eq] using a.apply_eigenvectorBasis rfl j
    have hv : ‖v j‖ = 1 := v.orthonormal.1 j
    have he : ⟪v j, A (v j)⟫ = x := by
      rw [h, real_inner_smul_right, real_inner_self_eq_norm_sq, hv, one_pow, mul_one]
    have bd := abs_real_inner_le_norm (v j) (B (v j))
    rw [hv, one_mul] at bd
    have sq := pow_le_pow_left₀ (abs_nonneg _) bd 2
    rw [sq_abs] at sq
    change |f x| ≤ f x * ⟪v j, A (v j)⟫ - f x * ⟪v j, B (v j)⟫ + ‖B (v j)‖ ^ 2 / 2
    rw [he]
    nlinarith [support x, sq_nonneg (f x - ⟪v j, B (v j)⟫),
      mul_le_mul_of_nonneg_left (unit x) (abs_nonneg (f x)), sq_abs (f x)]
  have eq : response a f A = response a f B + ∑ i, response a f (P i) := by
    exact (congrArg (response a f) split).trans (by rw [map_add, map_sum])
  rw [eq, add_sub_cancel_left, energy] at balance
  exact balance

/-- Each block may use a different splitting of the probability space.
The complement may couple every other block. Only its independence from
the selected coordinates enters the estimate. -/
theorem mean_window {ι κ Ω Y : Type*} [Fintype ι] [Fintype κ]
    [MeasurableSpace Ω] [MeasurableSpace Y] (μ : Measure Ω)
    (ν : Measure Y) [IsProbabilityMeasure ν]
    (H D : Ω → E →ₗ[ℝ] E) (sym : ∀ ω, (H ω).IsSymmetric)
    (sd : ∀ ω, (D ω).IsSymmetric) (U : OrthonormalBasis κ ℝ E)
    (T : ι → Ω → E →ₗ[ℝ] E) (split : ∀ ω, H ω = D ω + ∑ i, T i ω)
    (e : ι → Y × (Fin (n + 1) → ℝ) ≃ᵐ Ω)
    (law : ∀ i, MeasurePreserving (e i) (ν.prod (normalVector (n + 1))) μ)
    (P : ι → (Fin (n + 1) → ℝ) →ₗ[ℝ] E →ₗ[ℝ] E)
    (block : ∀ i y z, T i (e i (y, z)) = P i z)
    (affine : ∀ i y z, H (e i (y, z)) = H (e i (y, 0)) + P i z)
    {m δ ρ N : ℝ} (hr : 0 ≤ ρ) (hw : ρ < δ) (hu : δ ≤ 1 / 2)
    (r : ι → ℕ) (rank : ∀ i z, finrank ℝ (P i z).range ≤ r i)
    (dim : (n : ℝ) + 1 ≤ 2 * m)
    (total : ∑ i, (r i : ℝ) ≤ N)
    (hi : ∀ i, Integrable (fun ω => response (sym ω) (signedWindow ρ δ) (T i ω)) μ)
    (hd : Integrable (fun ω => ∑ k, ‖D ω (U k)‖ ^ 2) μ)
    (energy : ∫ ω, ∑ k, ‖D ω (U k)‖ ^ 2 ∂μ ≤ N / m) :
    ∃ G : Ω → ℝ, Measurable G ∧ Integrable G μ ∧
      (∀ᵐ ω ∂μ, (∑ j, if |2 - (|(sym ω).eigenvalues rfl j|)| ≤ ρ then (1 : ℝ) else 0) ≤ G ω) ∧
      ∫ ω, G ω ∂μ ≤
      4 * δ * Real.sqrt m * N + N / m / 2 := by
  let f := signedWindow ρ δ
  obtain ⟨hf, mass, lip, unit, support, flat⟩ := window_test hr hw hu
  have hL : 0 ≤ 2 / (δ - ρ) := div_nonneg (by norm_num) (sub_nonneg.mpr hw.le)
  let c := fun i ω => response (sym ω) f (T i ω)
  have cost (i) : ∫ ω, c i ω ∂μ ≤ 4 * δ * Real.sqrt m * r i := by
    have h : Integrable (c i ∘ (e i)) (ν.prod (normalVector (n + 1))) :=
      ((law i).integrable_comp (hi i).1).mpr (hi i)
    rw [← (law i).integral_comp' (c i), integral_prod (fun p => c i (e i p)) h]
    refine (integral_mono h.integral_prod_left (integrable_const
      (4 * δ * Real.sqrt m * r i)) (fun y => ?_)).trans_eq ?_
    · have s (z) : (H (e i (y, 0)) + P i z).IsSymmetric := by
        rw [← affine]
        exact sym _
      have eq (z) : c i (e i (y, z)) = response (s z) f (P i z) := by
        have aux {A B : E →ₗ[ℝ] E} (a : A.IsSymmetric) (b : B.IsSymmetric) (h : A = B) :
            response a f = response b f := by subst B; rfl
        unfold c
        rw [block, aux _ (s z) (affine i y z)]
      change (∫ z, c i (e i (y, z)) ∂normalVector (n + 1)) ≤ _
      simp_rw [eq]
      exact (le_abs_self _).trans (pair_response _ s hf hL lip unit _ (rank i) dim mass)
    · simp
  have hδ : 0 ≤ δ := by linarith [(integral_nonneg fun t => abs_nonneg (f t)).trans mass]
  have hs : Integrable (fun ω => ∑ i, c i ω) μ := integrable_finsetSum _ fun i _ => hi i
  let R := fun ω => (∑ i, c i ω) + (∑ k, ‖D ω (U k)‖ ^ 2) / 2
  have hR : Integrable R μ := hs.add (hd.div_const 2)
  have h := hR.aestronglyMeasurable
  refine ⟨h.mk R, h.measurable_mk, hR.congr h.ae_eq_mk, ?_, ?_⟩
  · filter_upwards [h.ae_eq_mk] with ω hω
    rw [← hω]
    refine le_trans (sum_le_sum fun j _ => ?_)
      (window_balance (sym ω) (sd ω) U (fun i => T i ω) (split ω) f unit support)
    split
    · exact (flat _ ‹_›).ge
    · exact abs_nonneg _
  rw [← integral_congr_ae h.ae_eq_mk]
  unfold R
  rw [integral_add hs (hd.div_const 2), integral_div, integral_finsetSum _ (fun i _ => hi i)]
  apply add_le_add _ (by gcongr)
  refine (sum_le_sum fun i _ => cost i).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left total (by positivity)

end GramLimit
