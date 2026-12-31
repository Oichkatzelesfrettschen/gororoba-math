/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GramGaussianMoments
public import GororobaMath.CayleyDickson.GramTangentTrace
public import GororobaMath.CayleyDickson.GramMeanWindow

/-! # A shifted lower bound for the moments of the limiting Gram law

Left multiplication by a Gaussian operand of level `h + 3` splits by the two low bits of the operand
label. The labels with nonzero low bits act on each Walsh frequency `t` as a cross product with a
complex vector `z_t` of three amplitudes, whose Gram matrix has the eigenvalues `0`, `|z_t|²` and
`|z_t|²`. The labels with zero low bits are independent of them and add `1 / 4` to the mean squared
length of the image of each unit vector. Tangent lines of the power then bound the mean trace.

## Main results

* `GramLimit.gaussian_trace_bound`: the bound for the Gaussian operand at every level from three on.
* `GramLimit.shifted_moments`: for the moments `m_k` of the limiting law,
  `m_k ≥ 1 / 4 + (1 + ∑ j ≤ k, k.choose j (j + 2)!) / 4 ^ (k + 1)`.
* `GramLimit.factorial_moments`: `m_k ≥ (k + 2)! / 4 ^ (k + 1)`.
-/

@[expose] public section
noncomputable section
open Finset Module MeasureTheory ProbabilityTheory CayleyDickson CayleyDickson.Tower
open GramLimit.High GramLimit.Reflection Filter
open scoped InnerProductSpace Topology
namespace GramLimit

variable {h : ℕ}

theorem low_ne : ∀ i, lowLabel i ≠ 0#2 := by decide

theorem low_injective : Function.Injective lowLabel := by decide

theorem sum_low {M : Type*} [AddCommMonoid M] (f : BitVec 2 → M) :
    ∑ b, f b = f 0#2 + ∑ i, f (lowLabel i) := by
  rw [show (univ : Finset (BitVec 2)) = {0#2, 1#2, 2#2, 3#2} by decide,
    sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton,
    Fin.sum_univ_three, add_assoc]
  rfl

section Waves

/-- A coordinate array read as a complex vector. -/
def spread (f : BitVec 2 → Bits h → ℂ) : EuclideanSpace ℂ (BitVec (2 + h)) :=
  WithLp.toLp 2 fun p => f ((idxEquiv 2 h).symm p).1 ((idxEquiv 2 h).symm p).2

theorem spread_apply (f : BitVec 2 → Bits h → ℂ) (b : BitVec 2) (v : Bits h) :
    spread f (idx b h v) = f b v := by
  have e : (idxEquiv 2 h).symm (idx b h v) = (b, v) := (idxEquiv 2 h).symm_apply_apply (b, v)
  change f ((idxEquiv 2 h).symm (idx b h v)).1 ((idxEquiv 2 h).symm (idx b h v)).2 = _
  rw [e]

theorem sum_idx {M : Type*} [AddCommMonoid M] (f : BitVec (2 + h) → M) :
    ∑ p, f p = ∑ b, ∑ v, f (idx b h v) := by
  rw [← Fintype.sum_prod_type']
  exact (Equiv.sum_comp (idxEquiv 2 h) f).symm

theorem char_real (t v : Bits h) : star (binaryChar t v) = binaryChar t v := by
  unfold binaryChar
  rw [star_prod]
  exact prod_congr rfl fun i _ => by unfold bitSign; split <;> simp

theorem phase_star (v : Bits h) : phaseI h v * star (phaseI h v) = 1 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, phase_norm]
  simp

theorem scale_ne (h : ℕ) : scale h ≠ 0 := by simp [scale]

theorem scale_star (h : ℕ) : star (scale h) = scale h := by simp [scale]

theorem wave_ortho (s t : Bits h) :
    ∑ v, binaryChar s v * binaryChar t v = if s = t then (2 : ℂ) ^ h else 0 := by
  simp_rw [fun v => symmetric v s, fun v => symmetric v t]
  exact ortho s t

/-- The input that carries the vector `e` at the frequency `t`. -/
def planeWave (t : Bits h) (e : Triple) (b : BitVec 2) (v : Bits h) : ℂ :=
  ∑ i, if b = lowLabel i then e i * (star (phaseI h v) * binaryChar t v / scale h) else 0

theorem planeWave_zero (t : Bits h) (e : Triple) (v : Bits h) : planeWave t e 0#2 v = 0 :=
  sum_eq_zero fun i _ => ite_eq_right (low_ne i).symm

theorem planeWave_low (t : Bits h) (e : Triple) (i : Fin 3) (v : Bits h) :
    planeWave t e (lowLabel i) v = e i * (star (phaseI h v) * binaryChar t v / scale h) := by
  unfold planeWave
  rw [sum_eq_single i (fun j _ hj => ite_eq_right fun e => hj (low_injective e).symm) (by simp),
    ite_eq_left rfl]

theorem inputs_planeWave (t s : Bits h) (e : Triple) :
    inputs (planeWave t e) s = if s = t then e else 0 := by
  ext i
  change walsh (fun v => phaseI h v * planeWave t e (lowLabel i) v) s = _
  have c (v : Bits h) : binaryChar s v * (phaseI h v * planeWave t e (lowLabel i) v) =
      e i / scale h * (binaryChar s v * binaryChar t v) := by
    rw [planeWave_low]
    linear_combination (binaryChar s v * e i * binaryChar t v / scale h) * phase_star v
  unfold walsh
  simp only [c]
  rw [← mul_sum, wave_ortho]
  split
  · rw [← scale_sq]
    field_simp [scale_ne h]
  · simp

theorem planeWave_inner (t s : Bits h) (e f : Triple) :
    ⟪spread (planeWave t e), spread (planeWave s f)⟫_ℂ = if t = s then ⟪e, f⟫_ℂ else 0 := by
  rw [PiLp.inner_apply, sum_idx, sum_low]
  simp only [spread_apply, planeWave_zero, inner_zero_left, sum_const_zero, zero_add, planeWave_low]
  have c (i : Fin 3) (v : Bits h) :
      ⟪e i * (star (phaseI h v) * binaryChar t v / scale h),
        f i * (star (phaseI h v) * binaryChar s v / scale h)⟫_ℂ =
      ⟪e i, f i⟫_ℂ / (scale h * scale h) * (binaryChar t v * binaryChar s v) := by
    have r := char_real t v
    have q := scale_star h
    have p := phase_star v
    simp only [RCLike.inner_apply, map_mul, map_div₀, Complex.star_def, Complex.conj_conj]
      at r q p ⊢
    rw [r, q]
    linear_combination (f i * (starRingEnd ℂ) (e i) * binaryChar t v * binaryChar s v /
      (scale h * scale h)) * p
  simp only [c, ← mul_sum, wave_ortho]
  split
  · rw [PiLp.inner_apply]
    refine sum_congr rfl fun i _ => ?_
    rw [scale_sq]
    field_simp
  · simp

/-- The coordinate vectors with zero low bits, and a frame of three waves at each frequency. -/
def adapted (e : Bits h → OrthonormalBasis (Fin 3) ℂ Triple) :
    Bits h ⊕ Bits h × Fin 3 → EuclideanSpace ℂ (BitVec (2 + h)) :=
  Sum.elim (fun x => EuclideanSpace.single (idx 0#2 h x) 1)
    fun p => spread (planeWave p.1 (e p.1 p.2))

theorem adapted_orthonormal (e : Bits h → OrthonormalBasis (Fin 3) ℂ Triple) :
    Orthonormal ℂ (adapted e) := by
  classical
  rw [orthonormal_iff_ite]
  rintro (x | ⟨t, m⟩) (y | ⟨s, n⟩)
  · simp only [adapted, Sum.elim_inl, EuclideanSpace.inner_single_left, map_one, one_mul,
      PiLp.single_apply, Sum.inl.injEq]
    have i : idx 0#2 h x = idx 0#2 h y ↔ x = y :=
      ⟨fun q => congrArg Prod.snd ((index_bijective 2 h).1 (a₁ := (0#2, x)) (a₂ := (0#2, y)) q),
        fun q => q ▸ rfl⟩
    simp only [i]
  · simp only [adapted, Sum.elim_inl, Sum.elim_inr, EuclideanSpace.inner_single_left, map_one,
      one_mul, spread_apply, planeWave_zero, reduceCtorEq, ite_false]
  · simp only [adapted, Sum.elim_inl, Sum.elim_inr, EuclideanSpace.inner_single_right, one_mul,
      spread_apply, planeWave_zero, map_zero, reduceCtorEq, ite_false]
  · simp only [adapted, Sum.elim_inr, planeWave_inner, Sum.inr.injEq, Prod.mk.injEq]
    by_cases q : t = s
    · subst q
      rw [ite_eq_left rfl, orthonormal_iff_ite.1 (e t).orthonormal]
      simp
    · simp [q]

def adaptedBasis (e : Bits h → OrthonormalBasis (Fin 3) ℂ Triple) :
    OrthonormalBasis (Bits h ⊕ Bits h × Fin 3) ℂ (EuclideanSpace ℂ (BitVec (2 + h))) :=
  OrthonormalBasis.mk (adapted_orthonormal e) (by
    rw [(adapted_orthonormal e).linearIndependent.span_eq_top_of_card_eq_finrank']
    rw [finrank_euclideanSpace, Fintype.card_sum, Fintype.card_prod, card_bits, Fintype.card_fin,
      Fintype.card_congr BitVec.equivFin.toEquiv, Fintype.card_fin, pow_add]
    ring)

theorem adaptedBasis_apply (e : Bits h → OrthonormalBasis (Fin 3) ℂ Triple) (i) :
    adaptedBasis e i = adapted e i := by
  rw [adaptedBasis, OrthonormalBasis.coe_mk]

theorem cmul_spread (a : Tower ℝ (2 + h)) (f : BitVec 2 → Bits h → ℂ) (hf : ∀ v, f 0#2 v = 0)
    (c : BitVec 2) (x : Bits h) : cmul a (spread f) (idx c h x) = retained a f c x := by
  rw [cmul_apply, sum_idx]
  unfold retained
  refine sum_congr rfl fun b _ => ?_
  simp only [spread_apply]
  split
  · rename_i hb
    subst hb
    simp [hf]
  · rfl

/-- On a wave the retained rows of an operand without zero low labels act by the cross product. -/
theorem cross_le_cmul (a : Tower ℝ (2 + h)) (ha : ∀ u, coeff a 0#2 u = 0) (t : Bits h)
    (e : Triple) :
    ‖cross (amplitudes (coeff a) t) e‖ ^ 2 ≤ ‖cmul a (spread (planeWave t e))‖ ^ 2 := by
  let f := planeWave t e
  have walshNorm (r : Bits h → ℂ) : ∑ x, ‖r x‖ ^ 2 =
      ∑ s, ‖walsh (fun x => r x / phaseI h x) s‖ ^ 2 := by
    have p := parseval (fun x => r x / phaseI h x) (fun x => r x / phaseI h x)
    have q (z : ℂ) : star z * z = (↑(‖z‖ ^ 2) : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [q, ← Complex.ofReal_sum, Complex.ofReal_inj] at p
    rw [p]
    simp only [norm_div, phase_norm, div_one]
  have key : ∑ i, ∑ x, ‖retained a f (lowLabel i) x‖ ^ 2 =
      ‖cross (amplitudes (coeff a) t) e‖ ^ 2 := by
    have wn (i : Fin 3) : ∑ x, ‖retained a f (lowLabel i) x‖ ^ 2 =
        ∑ s, ‖cross (amplitudes (coeff a) s) (inputs f s) i‖ ^ 2 := by
      rw [walshNorm]
      simp only [retained_action a _ ha]
    simp only [wn, f]
    rw [sum_comm]
    have n (s : Bits h) (w : Triple) : ∑ i, ‖cross (amplitudes (coeff a) s) w i‖ ^ 2 =
        ‖cross (amplitudes (coeff a) s) w‖ ^ 2 := (EuclideanSpace.norm_sq_eq _).symm
    simp only [n, inputs_planeWave]
    rw [sum_eq_single t (fun s _ hs => by simp [hs]) (by simp), ite_eq_left rfl]
  rw [EuclideanSpace.norm_sq_eq (cmul a _), sum_idx, sum_low, ← key]
  simp only [cmul_spread a f (planeWave_zero t e), f]
  exact le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _)

/-- A frame of the three low labels whose first vector spans the kernel of the cross product. -/
theorem exists_frame (z : Triple) : ∃ e : OrthonormalBasis (Fin 3) ℂ Triple,
    ‖cross z (e 0)‖ ^ 2 = 0 ∧ ‖cross z (e 1)‖ ^ 2 = ‖z‖ ^ 2 ∧ ‖cross z (e 2)‖ ^ 2 = ‖z‖ ^ 2 := by
  by_cases hz : z = 0
  · refine ⟨EuclideanSpace.basisFun (Fin 3) ℂ, ?_, ?_, ?_⟩ <;>
      simp [cross_energy, hz]
  have nz : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
  let v : Fin 3 → Triple := fun _ => (‖z‖⁻¹ : ℂ) • z
  have hv : Orthonormal ℂ (({0} : Set (Fin 3)).domRestrict v) := by
    refine ⟨fun i => ?_, fun i j hij => absurd (Subsingleton.elim i j) hij⟩
    change ‖(‖z‖⁻¹ : ℂ) • z‖ = 1
    rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ nz]
  obtain ⟨e, he⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have e0 : e 0 = (‖z‖⁻¹ : ℂ) • z := he 0 rfl
  have ze : z = (‖z‖ : ℂ) • e 0 := by
    rw [e0, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 nz), one_smul]
  have ip (m : Fin 3) : ⟪z, e m⟫_ℂ = if 0 = m then (‖z‖ : ℂ) else 0 := by
    conv_lhs => rw [ze]
    rw [inner_smul_left, orthonormal_iff_ite.1 e.orthonormal, Complex.conj_ofReal]
    split <;> simp
  refine ⟨e, ?_, ?_, ?_⟩ <;> rw [cross_energy, ip, e.orthonormal.1] <;> simp

end Waves

section Mean

/-- The mean of a squared affine form in independent standard normal coordinates. -/
theorem affine_square {ι : Type*} [Fintype ι] (r : ℝ) (c : ι → ℝ) :
    Integrable (fun y : ι → ℝ => (r + ∑ i, y i * c i) ^ 2)
      (Measure.pi fun _ => gaussianReal 0 1) ∧
    ∫ y : ι → ℝ, (r + ∑ i, y i * c i) ^ 2 ∂Measure.pi (fun _ => gaussianReal 0 1) =
      r ^ 2 + ∑ i, c i ^ 2 := by
  let μ := fun _ : ι => gaussianReal 0 1
  let S := fun y : ι → ℝ => ∑ i, y i * c i
  have m1 : MemLp (fun x : ℝ => x) 2 (gaussianReal 0 1) := memLp_id_gaussianReal' _ (by simp)
  have mi (i : ι) : MemLp (fun x : ℝ => x * c i) 2 (gaussianReal 0 1) := m1.mul_const _
  have hS : MemLp S 2 (Measure.pi μ) := memLp_finsetSum _ fun i _ =>
    (mi i).comp_measurePreserving (measurePreserving_eval μ i)
  have ev (i : ι) : ∫ y : ι → ℝ, y i * c i ∂Measure.pi μ = 0 := by
    have p := measurePreserving_eval μ i
    have q := integral_map p.measurable.aemeasurable (f := fun x : ℝ => x * c i)
      (by rw [p.map_eq]; exact (mi i).aestronglyMeasurable)
    rw [p.map_eq] at q
    change ∫ y : ι → ℝ, (fun x : ℝ => x * c i) (Function.eval i y) ∂Measure.pi μ = 0
    rw [← q, integral_mul_const, integral_id_gaussianReal, zero_mul]
  have i1 : Integrable S (Measure.pi μ) := hS.integrable (by norm_num)
  have i2 : Integrable (fun y => S y ^ 2) (Measure.pi μ) := hS.integrable_sq
  have ii (i : ι) : Integrable (fun y : ι → ℝ => y i * c i) (Measure.pi μ) :=
    ((mi i).comp_measurePreserving (measurePreserving_eval μ i)).integrable (by norm_num)
  have s1 : ∫ y, S y ∂Measure.pi μ = 0 := by
    simp only [S]
    rw [integral_finsetSum _ fun i _ => ii i]
    exact sum_eq_zero fun i _ => ev i
  have s2 : ∫ y, S y ^ 2 ∂Measure.pi μ = ∑ i, c i ^ 2 := by
    have v := variance_sum_pi (μ := μ) (X := fun i x => x * c i) mi
    have w : (∑ i, fun ω : ι → ℝ => ω i * c i) = S := by
      ext y
      simp [S]
    rw [w, variance_eq_sub hS, s1] at v
    have u (i : ι) : Var[fun x : ℝ => x * c i; gaussianReal 0 1] = c i ^ 2 := by
      rw [variance_mul_const, variance_fun_id_gaussianReal]
      simp
    simp only [μ, u] at v
    simpa using v
  have eq (y : ι → ℝ) : (r + ∑ i, y i * c i) ^ 2 = r ^ 2 + 2 * r * S y + S y ^ 2 := by
    simp only [S]
    ring
  simp only [eq]
  have i0 : Integrable (fun y => r ^ 2 + 2 * r * S y) (Measure.pi μ) :=
    (integrable_const _).add (i1.const_mul _)
  refine ⟨i0.add i2, ?_⟩
  rw [integral_add i0 i2,
    integral_add (integrable_const _) (i1.const_mul _), integral_const_mul, s1, s2]
  simp

/-- The mean of an affine function of an integrable function. -/
theorem mean_affine {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf : Integrable f μ) (a b c : ℝ) :
    Integrable (fun x => a + b * (f x - c)) μ ∧
    ∫ x, a + b * (f x - c) ∂μ = a + b * (∫ x, f x ∂μ - c) := by
  have i1 : Integrable (fun x => f x - c) μ := hf.sub (integrable_const _)
  refine ⟨(integrable_const _).add (i1.const_mul _), ?_⟩
  rw [integral_add (integrable_const _) (i1.const_mul _), integral_const_mul,
    integral_sub hf (integrable_const _)]
  simp

theorem affine_norm {ι κ : Type*} [Fintype ι] [Fintype κ] (w : EuclideanSpace ℂ κ)
    (c : ι → EuclideanSpace ℂ κ) :
    Integrable (fun y : ι → ℝ => ‖w + ∑ i, y i • c i‖ ^ 2)
      (Measure.pi fun _ => gaussianReal 0 1) ∧
    ∫ y : ι → ℝ, ‖w + ∑ i, y i • c i‖ ^ 2 ∂Measure.pi (fun _ => gaussianReal 0 1) =
      ‖w‖ ^ 2 + ∑ i, ‖c i‖ ^ 2 := by
  have sq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have eq (y : ι → ℝ) : ‖w + ∑ i, y i • c i‖ ^ 2 =
      ∑ j, (((w j).re + ∑ i, y i * (c i j).re) ^ 2 + ((w j).im + ∑ i, y i * (c i j).im) ^ 2) := by
    rw [EuclideanSpace.norm_sq_eq]
    refine sum_congr rfl fun j _ => ?_
    rw [sq]
    simp [WithLp.ofLp_sum]
  simp only [eq]
  have t (j : κ) : Integrable (fun y : ι → ℝ => ((w j).re + ∑ i, y i * (c i j).re) ^ 2 +
      ((w j).im + ∑ i, y i * (c i j).im) ^ 2) (Measure.pi fun _ => gaussianReal 0 1) :=
    (affine_square (w j).re fun i => (c i j).re).1.add
      (affine_square (w j).im fun i => (c i j).im).1
  refine ⟨integrable_finsetSum _ fun j _ => t j, ?_⟩
  rw [integral_finsetSum _ fun j _ => t j]
  have u (j : κ) := integral_add (affine_square (w j).re fun i => (c i j).re).1
    (affine_square (w j).im fun i => (c i j).im).1
  simp only [u, (affine_square _ _).2, EuclideanSpace.norm_sq_eq, sq, sum_add_distrib]
  rw [sum_comm (f := fun (j : κ) (i : ι) => (c i j).re ^ 2),
    sum_comm (f := fun (j : κ) (i : ι) => (c i j).im ^ 2)]
  ring

/-- Replacing the row at zero by an independent copy keeps the law of the array. -/
theorem resample_law (h : ℕ) :
    MeasurePreserving (fun p : Draw 2 h × (Bits (h + 1) → ℝ) => Function.update p.1 0#2 p.2)
      ((arrayLaw 2 h).prod (normals h)) (arrayLaw 2 h) := by
  classical
  have hm : Measurable (fun p : Draw 2 h × (Bits (h + 1) → ℝ) =>
      Function.update p.1 0#2 p.2) := by
    refine Measurable.of_eval fun b => ?_
    by_cases hb : b = 0#2
    · subst hb
      simpa using measurable_snd
    · simp only [Function.update_of_ne hb]
      exact (measurable_pi_apply b).comp measurable_fst
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have e : (fun p : Draw 2 h × (Bits (h + 1) → ℝ) => Function.update p.1 0#2 p.2) ⁻¹'
      Set.univ.pi s = (Set.univ.pi (Function.update s 0#2 Set.univ)) ×ˢ s 0#2 := by
    ext p
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
    constructor
    · intro q
      refine ⟨fun b => ?_, by simpa using q 0#2⟩
      by_cases hb : b = 0#2
      · subst hb
        simp
      · simpa [Function.update_of_ne hb] using q b
    · rintro ⟨q, r⟩ b
      by_cases hb : b = 0#2
      · subst hb
        simpa using r
      · simpa [Function.update_of_ne hb] using q b
  rw [e, Measure.prod_prod, arrayLaw, Measure.pi_pi]
  rw [← Finset.mul_prod_erase univ (fun b => normals h (s b)) (mem_univ 0#2),
    ← Finset.mul_prod_erase univ (fun b => normals h (Function.update s 0#2 Set.univ b))
      (mem_univ 0#2), Function.update_self, measure_univ, one_mul, mul_comm]
  congr 1

/-- Averaging over the row at zero first. -/
theorem resample_integral {F : Draw 2 h → ℝ} (hF : Integrable F (arrayLaw 2 h)) :
    (∀ᵐ g ∂arrayLaw 2 h, Integrable (fun y => F (Function.update g 0#2 y)) (normals h)) ∧
    Integrable (fun g => ∫ y, F (Function.update g 0#2 y) ∂normals h) (arrayLaw 2 h) ∧
    ∫ g, ∫ y, F (Function.update g 0#2 y) ∂normals h ∂arrayLaw 2 h =
      ∫ g, F g ∂arrayLaw 2 h := by
  have p := resample_law h
  have i : Integrable (fun q : Draw 2 h × (Bits (h + 1) → ℝ) => F (Function.update q.1 0#2 q.2))
      ((arrayLaw 2 h).prod (normals h)) := p.integrable_comp_of_integrable hF
  refine ⟨i.prod_right_ae, i.integral_prod_left, ?_⟩
  rw [← integral_prod _ i]
  have q := integral_map p.measurable.aemeasurable (f := F)
    (by rw [p.map_eq]; exact hF.aestronglyMeasurable)
  rw [p.map_eq] at q
  exact q.symm

end Mean

section Amplitudes

/-- The squared length of the three amplitudes at one frequency. -/
def energyAt (t : Bits (h + 1)) (g : Draw 2 h) : ℝ :=
  ‖amplitudes (coeff (gaussLin 2 (h + 1) g)) t‖ ^ 2

theorem energyAt_nonneg (t : Bits (h + 1)) (g : Draw 2 h) : 0 ≤ energyAt t g := sq_nonneg _

theorem coeff_gauss (g : Draw 2 h) : coeff (gaussLin 2 (h + 1) g) =
    fun b u => (g b u : ℂ) / scale (2 + (h + 1)) := by
  funext b u
  rw [gaussLin_coeff, scale, Complex.ofReal_div]

theorem energyAt_eq (t : Bits (h + 1)) (g : Draw 2 h) : energyAt t g =
    ∑ i, ‖amplitude (fun b u => (g b u : ℂ) / scale (2 + (h + 1))) (lowLabel i) t‖ ^ 2 := by
  rw [energyAt, coeff_gauss, EuclideanSpace.norm_sq_eq]
  rfl

theorem energyAt_update (t : Bits (h + 1)) (g : Draw 2 h) (y : Bits (h + 1) → ℝ) :
    energyAt t (Function.update g 0#2 y) = energyAt t g := by
  simp only [energyAt_eq, amplitude, Function.update_of_ne (low_ne _)]

theorem energyAt_flip (t : Bits (h + 1)) (ht : t 0 = 0) (g : Draw 2 h) :
    energyAt (flip t) g = energyAt t g := by
  simp only [energyAt_eq]
  refine sum_congr rfl fun i _ => ?_
  have e (s : Bits (h + 1)) : amplitude (fun b u => (g b u : ℂ) / scale (2 + (h + 1)))
      (lowLabel i) s = amplitude (fun b u => (g b u : ℂ)) (lowLabel i) s /
        scale (2 + (h + 1)) := by
    simp only [amplitude, sum_div]
    exact sum_congr rfl fun u _ => by ring
  rw [e, e, (frequency_pair g (lowLabel i) (low_ne i) t ht).2, norm_div, norm_div, norm_star]

theorem energyAt_pair (t : Bits (h + 1)) (ht : t 0 = 0) (g : Draw 2 h) : energyAt t g =
    (∑ l, ((assemble (pairOrder t 2)).symm fun a => row a (g a)).2 l ^ 2) / 8 := by
  let z := ((assemble (pairOrder t 2)).symm fun a => row a (g a)).2
  have s3 : ‖scale (2 + 1)‖ ^ 2 = 8 := by
    rw [scale, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by positivity)]
    norm_num
  let e := Fintype.equivFinOfCardEq (pair_size 2)
  have n (i : {i : BitVec 2 // i ≠ 0#2}) :
      ‖pairAmplitude z i‖ ^ 2 = (z (e (i, false)) ^ 2 + z (e (i, true)) ^ 2) / 8 := by
    rw [pairAmplitude, norm_div, div_pow, s3, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    congr 1
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  let q : Fin 3 ≃ {i : BitVec 2 // i ≠ 0#2} :=
    Equiv.ofBijective (fun i => ⟨lowLabel i, low_ne i⟩) (by decide)
  have r (i : Fin 3) :
      ‖amplitude (fun b u => (g b u : ℂ) / scale (2 + (h + 1))) (lowLabel i) t‖ ^ 2 =
        ‖pairAmplitude z (q i)‖ ^ 2 := by rw [← amplitude_read t ht g (q i)]; rfl
  rw [energyAt_eq]
  simp only [r]
  rw [Equiv.sum_comp q fun i => ‖pairAmplitude z i‖ ^ 2]
  simp only [n]
  rw [← sum_div, ← Equiv.sum_comp e, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, add_comm]
  rfl

theorem energyAt_moment (t : Bits (h + 1)) (j : ℕ) :
    Integrable (fun g => energyAt t g ^ j) (arrayLaw 2 h) ∧
    ∫ g, energyAt t g ^ j ∂arrayLaw 2 h = (j + 2).factorial / (2 * 4 ^ j) := by
  wlog ht : t 0 = 0 generalizing t
  · have f : flip t 0 = 0 := flip_rep t ht
    have w := this (flip t) f
    have e (g : Draw 2 h) : energyAt (flip t) g = energyAt t g := by
      rw [← energyAt_flip (flip t) f, High.flip_flip]
    simpa only [e] using w
  have p := measurePreserving_snd.comp (pair_law (h := h) t 2)
  let G := fun z : Fin (pairDim 2) → ℝ => ((∑ l, z l ^ 2) / 8) ^ j
  have six := six_moment (ι := Fin (pairDim 2)) (by simp [pairDim]) j
  have val : ∫ z, G z ∂normalVector (pairDim 2) = (j + 2).factorial / (2 * 4 ^ j) := by
    simp only [G, div_pow]
    rw [integral_div, six, show (8 : ℝ) = 2 * 4 by norm_num, mul_pow]
    field_simp
  have int : Integrable G (normalVector (pairDim 2)) :=
    Integrable.of_integral_ne_zero (by rw [val]; positivity)
  have e : (fun g => energyAt t g ^ j) =
      G ∘ (Prod.snd ∘ fun g : Draw 2 h =>
        (assemble (pairOrder t 2)).symm fun a => row a (g a)) := by
    funext g
    simp only [energyAt_pair t ht, G, Function.comp_apply]
  rw [e]
  refine ⟨p.integrable_comp_of_integrable int, ?_⟩
  have m := integral_map p.measurable.aemeasurable (f := G)
    (by rw [p.map_eq]; exact int.aestronglyMeasurable)
  rw [p.map_eq] at m
  exact m.symm.trans val

theorem energyAt_shifted (t : Bits (h + 1)) (k : ℕ) :
    Integrable (fun g => (energyAt t g + 1 / 4) ^ k) (arrayLaw 2 h) ∧
    ∫ g, (energyAt t g + 1 / 4) ^ k ∂arrayLaw 2 h =
      (∑ j ∈ range (k + 1), (k.choose j * (j + 2).factorial : ℝ)) / (2 * 4 ^ k) := by
  simp only [add_pow]
  have i (j : ℕ) := ((energyAt_moment t j).1.mul_const ((1 / 4 : ℝ) ^ (k - j))).mul_const
    (k.choose j : ℝ)
  refine ⟨integrable_finsetSum _ fun j _ => i j, ?_⟩
  rw [integral_finsetSum _ fun j _ => i j, sum_div]
  refine sum_congr rfl fun j hj => ?_
  rw [integral_mul_const, integral_mul_const, (energyAt_moment t j).2, one_div, inv_pow]
  have q : (4 : ℝ) ^ k = 4 ^ j * 4 ^ (k - j) := by
    rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (mem_range.1 hj))]
  rw [q]
  field_simp

end Amplitudes

section Bound

theorem gauss_coefficient_sq (g : Draw 2 h) : ∑ p, coefficient (gaussLin 2 (h + 1) g) p ^ 2 =
    ∑ b, ∑ u, g b u ^ 2 / 2 ^ (2 + (h + 1)) := by
  rw [sum_idx]
  refine sum_congr rfl fun b _ => sum_congr rfl fun u _ => ?_
  rw [gaussLin_coefficient, div_pow, Real.sq_sqrt (by positivity)]

theorem gauss_coefficient_mean :
    Integrable (fun g : Draw 2 h => ∑ p, coefficient (gaussLin 2 (h + 1) g) p ^ 2)
      (arrayLaw 2 h) ∧
    ∫ g : Draw 2 h, ∑ p, coefficient (gaussLin 2 (h + 1) g) p ^ 2 ∂arrayLaw 2 h = 1 := by
  simp only [gauss_coefficient_sq]
  have i (b : BitVec 2) (u : Bits (h + 1)) := (gaussian_entry (h := h) b u).1.div_const
    ((2 : ℝ) ^ (2 + (h + 1)))
  refine ⟨integrable_finsetSum _ fun b _ => integrable_finsetSum _ fun u _ => i b u, ?_⟩
  rw [integral_finsetSum _ fun b _ => integrable_finsetSum _ fun u _ => i b u]
  have s (b : BitVec 2) : ∫ g : Draw 2 h, ∑ u, g b u ^ 2 / 2 ^ (2 + (h + 1)) ∂arrayLaw 2 h =
      1 / 4 := by
    rw [integral_finsetSum _ fun u _ => i b u]
    simp only [integral_div, (gaussian_entry _ _).2, sum_const, card_univ, card_bits, nsmul_eq_mul]
    rw [pow_add 2 2 (h + 1)]
    push_cast
    field_simp
    norm_num
  simp only [s, sum_const, card_univ, Fintype.card_congr BitVec.equivFin.toEquiv, Fintype.card_fin]
  norm_num

/-- The mean over the row at zero adds a quarter to the squared length of each image. -/
theorem zero_row_mean (g : Draw 2 h) (v : EuclideanSpace ℂ (BitVec (2 + (h + 1)))) (hv : ‖v‖ = 1) :
    Integrable (fun y => ‖cmul (gaussLin 2 (h + 1) (Function.update g 0#2 y)) v‖ ^ 2) (normals h) ∧
    ∫ y, ‖cmul (gaussLin 2 (h + 1) (Function.update g 0#2 y)) v‖ ^ 2 ∂normals h =
      ‖cmul (gaussLin 2 (h + 1) (Function.update g 0#2 0)) v‖ ^ 2 + 1 / 4 := by
  classical
  let E := fun x : Bits (h + 1) => gaussLin 2 (h + 1) (Pi.single 0#2 (Pi.single x 1))
  have split (y : Bits (h + 1) → ℝ) : cmul (gaussLin 2 (h + 1) (Function.update g 0#2 y)) v =
      cmul (gaussLin 2 (h + 1) (Function.update g 0#2 0)) v + ∑ x, y x • cmul (E x) v := by
    have u : Function.update g 0#2 y = Function.update g 0#2 0 +
        ∑ x, y x • (Pi.single 0#2 (Pi.single x 1) : Draw 2 h) := by
      funext b w
      rw [Pi.add_apply, Pi.add_apply, Finset.sum_apply, Finset.sum_apply]
      by_cases hb : b = 0#2
      · subst hb
        simp [Pi.single_apply]
      · simp [Function.update_of_ne hb, Pi.single_eq_of_ne hb]
    have l (s : Finset (Bits (h + 1))) :
        cmul (∑ x ∈ s, y x • E x) v = ∑ x ∈ s, y x • cmul (E x) v := by
      induction s using Finset.induction_on with
      | empty =>
        have z := cmul_smul 0 (0 : Tower ℝ (2 + (h + 1))) v
        rw [zero_smul, zero_smul] at z
        simpa using z
      | insert x s hx ih => rw [sum_insert hx, sum_insert hx, cmul_add, cmul_smul, ih]
    rw [u, map_add, map_sum, cmul_add, ← l]
    simp only [map_smul, E]
  have one (x : Bits (h + 1)) : ‖cmul (E x) v‖ ^ 2 = 1 / 2 ^ (2 + (h + 1)) := by
    rw [cmul_basis (idx 0#2 (h + 1) x) (1 / Real.sqrt (2 ^ (2 + (h + 1)))) (fun q => ?_) v, hv,
      one_pow, mul_one, div_pow, one_pow, Real.sq_sqrt (by positivity)]
    obtain ⟨⟨b, u⟩, rfl⟩ := (idxEquiv 2 (h + 1)).surjective q
    change coefficient (E x) (idx b (h + 1) u) =
      if idx b (h + 1) u = idx 0#2 (h + 1) x then _ else _
    have i : idx b (h + 1) u = idx 0#2 (h + 1) x ↔ b = 0#2 ∧ u = x :=
      ⟨fun q => Prod.mk.inj ((index_bijective 2 (h + 1)).1 (a₁ := (b, u)) (a₂ := (0#2, x)) q),
        fun q => by rw [q.1, q.2]⟩
    simp only [i, E, gaussLin_coefficient]
    by_cases hb : b = 0#2
    · subst hb
      by_cases hu : u = x <;> simp [hu]
    · simp [hb]
  have a := affine_norm (cmul (gaussLin 2 (h + 1) (Function.update g 0#2 0)) v)
    fun x => cmul (E x) v
  have fs : (fun y => ‖cmul (gaussLin 2 (h + 1) (Function.update g 0#2 y)) v‖ ^ 2) = fun y =>
      ‖cmul (gaussLin 2 (h + 1) (Function.update g 0#2 0)) v + ∑ x, y x • cmul (E x) v‖ ^ 2 :=
    funext fun y => by rw [split y]
  rw [fs]
  refine ⟨a.1, a.2.trans ?_⟩
  simp only [one, sum_const, card_univ, card_bits, nsmul_eq_mul]
  rw [pow_add 2 2 (h + 1)]
  push_cast
  field_simp
  ring

/-- The lower bound for a fixed value of the rows with nonzero low bits. -/
theorem conditional_bound (k : ℕ) (g : Draw 2 h)
    (hF : Integrable (fun y => (gram (gaussLin 2 (h + 1) (Function.update g 0#2 y)) ^
      (k + 1)).trace) (normals h)) :
    ∑ t : Bits (h + 1), ((1 / 4) ^ (k + 1) + 2 * (energyAt t g + 1 / 4) ^ (k + 1)) +
      ∫ y, ∑ _x : Bits (h + 1), (1 + (k + 1) *
        (∑ p, coefficient (gaussLin 2 (h + 1) (Function.update g 0#2 y)) p ^ 2 - 1)) ∂normals h ≤
    ∫ y, (gram (gaussLin 2 (h + 1) (Function.update g 0#2 y)) ^ (k + 1)).trace ∂normals h := by
  classical
  let op := fun y => gaussLin 2 (h + 1) (Function.update g 0#2 y)
  let z := fun t => amplitudes (coeff (op 0)) t
  choose e e0 e1 e2 using fun t => exists_frame (z t)
  let c : Bits (h + 1) × Fin 3 → ℝ := fun p => ‖cross (z p.1) (e p.1 p.2)‖ ^ 2 + 1 / 4
  let v := fun p : Bits (h + 1) × Fin 3 => spread (planeWave p.1 (e p.1 p.2))
  have hc (p) : 0 ≤ c p := by positivity
  have hv (p) : ‖v p‖ = 1 := (adapted_orthonormal e).1 (Sum.inr p)
  have hz (u) : coeff (op 0) 0#2 u = 0 := by simp [op, coeff_gauss]
  let A := fun y => ∑ _x : Bits (h + 1), (1 + ((k : ℝ) + 1) * (∑ p, coefficient (op y) p ^ 2 - 1))
  let B := fun y => ∑ p, (c p ^ (k + 1) + (k + 1) * c p ^ k * (‖cmul (op y) (v p)‖ ^ 2 - c p))
  have point (y) : A y + B y ≤ (gram (op y) ^ (k + 1)).trace := by
    have t := tangent_trace (op y) (adaptedBasis e) (Sum.elim (fun _ => 1) c)
      (by rintro (x | p); exacts [zero_le_one, hc p]) k
    rw [Fintype.sum_sum_type] at t
    simpa [adaptedBasis_apply, adapted, cmul_single, A, B, v] using t
  have iB (p) : Integrable (fun y => c p ^ (k + 1) + (k + 1) * c p ^ k *
      (‖cmul (op y) (v p)‖ ^ 2 - c p)) (normals h) :=
    (mean_affine (zero_row_mean g (v p) (hv p)).1 _ _ _).1
  have iA : Integrable A (normals h) := by
    refine integrable_finsetSum _ fun _ _ => (mean_affine ?_ _ _ _).1
    simp only [op, gauss_coefficient_sq]
    refine integrable_finsetSum _ fun b _ => integrable_finsetSum _ fun u _ => ?_
    by_cases hb : b = 0#2
    · subst hb
      simp only [Function.update_self]
      have q : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) := gaussian_power 2
      exact ((measurePreserving_eval (fun _ : Bits (h + 1) => gaussianReal 0 1)
        u).integrable_comp_of_integrable q).div_const _
    · simp only [Function.update_of_ne hb]
      exact integrable_const _
  have mB : ∑ t : Bits (h + 1), ((1 / 4) ^ (k + 1) + 2 * (energyAt t g + 1 / 4) ^ (k + 1)) ≤
      ∫ y, B y ∂normals h := by
    have w (p) : c p ^ (k + 1) ≤ ∫ y, c p ^ (k + 1) + (k + 1) * c p ^ k *
        (‖cmul (op y) (v p)‖ ^ 2 - c p) ∂normals h := by
      have m := zero_row_mean g (v p) (hv p)
      rw [(mean_affine m.1 _ _ _).2, m.2]
      have q := cross_le_cmul (op 0) hz p.1 (e p.1 p.2)
      have r : 0 ≤ ((k : ℝ) + 1) * c p ^ k := mul_nonneg (by positivity) (pow_nonneg (hc p) k)
      refine le_add_of_nonneg_right (mul_nonneg r ?_)
      simp only [c]
      linarith
    rw [integral_finsetSum _ fun p _ => iB p]
    refine le_trans (le_of_eq ?_) (sum_le_sum fun p _ => w p)
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun t _ => ?_
    have s : energyAt t g = ‖z t‖ ^ 2 := (energyAt_update t g 0).symm
    simp only [Fin.sum_univ_three, c, e0, e1, e2, s]
    ring
  calc _ ≤ ∫ y, B y ∂normals h + ∫ y, A y ∂normals h := add_le_add_left mB _
    _ = ∫ y, A y + B y ∂normals h := by
        rw [integral_add iA (integrable_finsetSum _ fun p _ => iB p), add_comm]
    _ ≤ _ := integral_mono (iA.add (integrable_finsetSum _ fun p _ => iB p)) hF point

/-- The right side of the bound at order `k`. -/
def shiftedBound (k : ℕ) : ℝ :=
  1 / 4 + (1 + ∑ j ∈ range (k + 1), (k.choose j * (j + 2).factorial : ℝ)) / 4 ^ (k + 1)

theorem trace_integrable (k : ℕ) :
    Integrable (fun g : Draw 2 h => (gram (gaussLin 2 (h + 1) g) ^ k).trace) (arrayLaw 2 h) ∧
    ∫ g : Draw 2 h, (gram (gaussLin 2 (h + 1) g) ^ k).trace / 2 ^ (2 + (h + 1)) ∂arrayLaw 2 h =
      sphereDen (2 ^ (2 + (h + 1))) k / (2 ^ (2 + (h + 1))) ^ k *
        CayleyDickson.Tower.target k (2 + (h + 1)) := by
  have p := draw_law (k := 2) (h := h) rfl
  have hop (x : Fin (2 ^ (2 + (h + 1))) → ℝ) (q : BitVec (2 + (h + 1))) :
      coefficient (gaussLin 2 (h + 1) (drawOf rfl x)) q =
        x (labels _ q) / Real.sqrt ((2 ^ (2 + (h + 1)) : ℕ) : ℝ) := by
    obtain ⟨⟨b, u⟩, rfl⟩ := (idxEquiv 2 (h + 1)).surjective q
    refine (gaussLin_coefficient _ b u).trans ?_
    push_cast
    rfl
  have t := gaussian_trace (labels (2 + (h + 1))) k
    (fun x => gaussLin 2 (h + 1) (drawOf rfl x)) hop
  let F := fun g : Draw 2 h => (gram (gaussLin 2 (h + 1) g) ^ k).trace / 2 ^ (2 + (h + 1))
  have m : Measurable F := by
    simp only [F, trace_eq_sum, traceSum]
    refine Measurable.div_const (Finset.measurable_sum _ fun j _ => ?_) _
    have w (r : ℕ) (u : List (BitVec (2 + (h + 1)))) : Measurable fun g : Draw 2 h =>
        words (2 + (h + 1)) r fun w => monomial (gaussLin 2 (h + 1) g) (u ++ w) *
          signedWalk false j j (u ++ w) := by
      induction r generalizing u with
      | zero =>
        simp only [words, List.append_nil]
        refine Measurable.mul_const ?_ _
        induction u with
        | nil => simp [monomial]
        | cons q u ih =>
          have c : Measurable fun g : Draw 2 h => coefficient (gaussLin 2 (h + 1) g) q := by
            obtain ⟨⟨b, v⟩, rfl⟩ := (idxEquiv 2 (h + 1)).surjective q
            change Measurable fun g : Draw 2 h =>
              coefficient (gaussLin 2 (h + 1) g) (idx b (h + 1) v)
            simp only [gaussLin_coefficient]
            fun_prop
          simp only [monomial, List.map_cons, List.prod_cons] at ih ⊢
          exact c.mul ih
      | succ r ih =>
        simp only [words]
        refine Finset.measurable_sum _ fun p _ => Finset.measurable_sum _ fun q _ => ?_
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using ih (u ++ [p, q])
    simpa using w k []
  have i : Integrable F (arrayLaw 2 h) :=
    (p.integrable_comp m.aestronglyMeasurable).1 t.1
  have e := integral_map p.measurable.aemeasurable (f := F)
    (by rw [p.map_eq]; exact m.aestronglyMeasurable)
  rw [p.map_eq] at e
  refine ⟨?_, e.trans (t.2.trans (by push_cast; rfl))⟩
  have n := i.mul_const ((2 : ℝ) ^ (2 + (h + 1)))
  refine n.congr (ae_of_all _ fun g => ?_)
  simp only [F]
  field_simp

/-- The bound for the normalized mean trace of a Gaussian operand. -/
theorem gaussian_trace_bound (k h : ℕ) : shiftedBound (k + 1) ≤
    ∫ g : Draw 2 h, (gram (gaussLin 2 (h + 1) g) ^ (k + 1)).trace / 2 ^ (2 + (h + 1))
      ∂arrayLaw 2 h := by
  have hF := (trace_integrable (h := h) (k + 1)).1
  obtain ⟨ra, ri, re⟩ := resample_integral hF
  let N := fun g : Draw 2 h => ∑ _x : Bits (h + 1), (1 + ((k : ℝ) + 1) *
    (∑ p, coefficient (gaussLin 2 (h + 1) g) p ^ 2 - 1))
  have cm := gauss_coefficient_mean (h := h)
  have iN1 : Integrable (fun g : Draw 2 h => 1 + ((k : ℝ) + 1) *
      (∑ p, coefficient (gaussLin 2 (h + 1) g) p ^ 2 - 1)) (arrayLaw 2 h) :=
    (mean_affine cm.1 _ _ _).1
  have iN : Integrable N (arrayLaw 2 h) := integrable_finsetSum _ fun _ _ => iN1
  have vN : ∫ g, N g ∂arrayLaw 2 h = 2 ^ (h + 1) := by
    rw [integral_finsetSum _ fun _ _ => iN1, (mean_affine cm.1 _ _ _).2, cm.2]
    simp [ZMod.card]
  obtain ⟨-, ni, ne⟩ := resample_integral iN
  let P := fun g : Draw 2 h => ∑ t : Bits (h + 1),
    ((1 / 4 : ℝ) ^ (k + 1) + 2 * (energyAt t g + 1 / 4) ^ (k + 1))
  have iP1 (t : Bits (h + 1)) : Integrable (fun g : Draw 2 h =>
      (1 / 4 : ℝ) ^ (k + 1) + 2 * (energyAt t g + 1 / 4) ^ (k + 1)) (arrayLaw 2 h) :=
    (integrable_const _).add ((energyAt_shifted t (k + 1)).1.const_mul _)
  have iP : Integrable P (arrayLaw 2 h) := integrable_finsetSum _ fun t _ => iP1 t
  have vP : ∫ g, P g ∂arrayLaw 2 h = 2 ^ (h + 1) * ((1 + ∑ j ∈ range (k + 1 + 1),
      ((k + 1).choose j * (j + 2).factorial : ℝ)) / 4 ^ (k + 1)) := by
    rw [integral_finsetSum _ fun t _ => iP1 t]
    have u (t : Bits (h + 1)) : ∫ g : Draw 2 h, ((1 / 4 : ℝ) ^ (k + 1) +
        2 * (energyAt t g + 1 / 4) ^ (k + 1)) ∂arrayLaw 2 h = (1 + ∑ j ∈ range (k + 1 + 1),
          ((k + 1).choose j * (j + 2).factorial : ℝ)) / 4 ^ (k + 1) := by
      rw [integral_add (integrable_const _) ((energyAt_shifted t (k + 1)).1.const_mul 2),
        integral_const_mul, (energyAt_shifted t (k + 1)).2, integral_const, probReal_univ, one_smul,
        one_div, inv_pow]
      field_simp
    simp only [u, sum_const, card_univ, card_bits, nsmul_eq_mul]
    push_cast
    rfl
  have key : 2 ^ (h + 1) * ((1 + ∑ j ∈ range (k + 1 + 1),
      ((k + 1).choose j * (j + 2).factorial : ℝ)) / 4 ^ (k + 1)) + 2 ^ (h + 1) ≤
      ∫ g : Draw 2 h, (gram (gaussLin 2 (h + 1) g) ^ (k + 1)).trace ∂arrayLaw 2 h := by
    rw [← vP, ← vN, ← ne, ← integral_add iP ni, ← re]
    exact integral_mono_ae (iP.add ni) ri (ra.mono fun g hg => conditional_bound k g hg)
  rw [integral_div, le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) key
  rw [shiftedBound, pow_succ 4 (k + 1), show (2 : ℝ) ^ (2 + (h + 1)) = 4 * 2 ^ (h + 1) by
    rw [pow_add]; norm_num]
  field_simp
  ring

end Bound

section Limit

open CayleyDickson.Tower.Projection.AllOrders SphereMoment

theorem den_limit (k : ℕ) :
    Tendsto (fun n : ℕ => sphereDen (2 ^ n) k / ((2 : ℝ) ^ n) ^ k) atTop (𝓝 1) := by
  induction k with
  | zero => simp [sphereDen]
  | succ k ih =>
    have p : Tendsto (fun n : ℕ => 1 + 2 * (k : ℝ) * (1 / 2) ^ n) atTop (𝓝 1) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul (2 * (k : ℝ))).const_add 1
    have m := ih.mul p
    rw [mul_one] at m
    refine m.congr fun n => ?_
    rw [sphereDen, pow_succ, one_div, inv_pow]
    push_cast
    field_simp

/-- The moments of the limiting law of the Gram spectra exceed the shifted Gaussian moments. -/
theorem shifted_moments (k : ℕ) : shiftedBound k ≤ moments k := by
  have lim : Tendsto (fun n => CayleyDickson.Tower.target k n) atTop (𝓝 (moments k)) :=
    (target_limit k).choose_spec
  cases k with
  | zero =>
    have one : moments 0 = 1 := tendsto_nhds_unique lim
      (by simp only [target_small _ 0 (Nat.zero_le 1)]; exact tendsto_const_nhds)
    rw [one, shiftedBound]
    norm_num
  | succ k =>
    have m := (den_limit (k + 1)).mul lim
    rw [one_mul] at m
    have s : Tendsto (fun h : ℕ => 2 + (h + 1)) atTop atTop :=
      tendsto_atTop_mono (fun h => (by omega : h ≤ 2 + (h + 1))) tendsto_id
    refine ge_of_tendsto (m.comp s) (Eventually.of_forall fun h => ?_)
    exact (gaussian_trace_bound k h).trans_eq (trace_integrable (h := h) (k + 1)).2

/-- The moments grow at least as `(k + 2)! / 4 ^ (k + 1)`. -/
theorem factorial_moments (k : ℕ) : ((k + 2).factorial : ℝ) / 4 ^ (k + 1) ≤ moments k := by
  refine le_trans ?_ (shifted_moments k)
  have s : ((k + 2).factorial : ℝ) ≤
      ∑ j ∈ range (k + 1), (k.choose j * (j + 2).factorial : ℝ) := by
    refine le_trans (le_of_eq ?_) (single_le_sum
      (f := fun j => (k.choose j * (j + 2).factorial : ℝ))
      (fun j _ => by positivity) (self_mem_range_succ k))
    simp
  have q : ((k + 2).factorial : ℝ) / 4 ^ (k + 1) ≤ (1 + ∑ j ∈ range (k + 1),
      (k.choose j * (j + 2).factorial : ℝ)) / 4 ^ (k + 1) := by
    gcongr
    linarith
  rw [shiftedBound]
  linarith

end Limit

end GramLimit
end
