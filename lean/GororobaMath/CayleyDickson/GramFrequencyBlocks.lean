/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GramResponse
public import GororobaMath.CayleyDickson.GramDilation
public import GororobaMath.CayleyDickson.MorenoKernel
public import GororobaMath.CayleyDickson.AnnihilatorSymmetry
public import GororobaMath.CayleyDickson.PureDoublingTransport

/-! # Frequency blocks of the Gaussian retained dilation

The Gaussian operand is read from transformed coordinates: the row with low
label zero stays as drawn and every other row passes through the inverse of
`parts`. A draw supported on the cells of one frequency pair gives an operand
with zero real part, so its retained matrix is skew, and its Walsh amplitudes
vanish off that pair. The retained product then depends on an input only
through two real coordinates per nonzero label, which bounds the rank of the
dilation by twice the pair dimension. The low-zero row carries the diagonal
energy of `GramRemainder`.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory CayleyDickson CayleyDickson.Tower Finset Module
open scoped Matrix
namespace GramLimit.High

/-- A kernel inclusion bounds the rank by the dimension of the target. -/
theorem finrank_range_le_of_ker {V W U : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    [AddCommGroup U] [Module ℝ U]
    (f : V →ₗ[ℝ] W) (g : V →ₗ[ℝ] U) (hker : LinearMap.ker f ≤ LinearMap.ker g) :
    finrank ℝ (LinearMap.range g) ≤ finrank ℝ W := by
  have h1 := LinearMap.finrank_range_add_finrank_ker f
  have h2 := LinearMap.finrank_range_add_finrank_ker g
  have h3 := Submodule.finrank_mono hker
  have h4 := Submodule.finrank_le (LinearMap.range f)
  omega

section Skew
variable {k h : ℕ}

theorem leftMatrix_add {n : ℕ} (a b : Tower ℝ n) :
    leftMatrix (a + b) = leftMatrix a + leftMatrix b := by
  have e : mulLeft ℝ n (a + b) = mulLeft ℝ n a + mulLeft ℝ n b :=
    LinearMap.ext fun y => by simp [add_mul]
  simp only [leftMatrix, e, map_add]

theorem leftMatrix_smul {n : ℕ} (c : ℝ) (a : Tower ℝ n) :
    leftMatrix (c • a) = c • leftMatrix a := by
  have e : mulLeft ℝ n (c • a) = c • mulLeft ℝ n a :=
    LinearMap.ext fun y => smul_mul_assoc' c a y
  simp only [leftMatrix, e, map_smul]

/-- A retained block of a pure operand is skew. -/
theorem retainedMatrix_transpose (a : Tower ℝ (k + h)) (ha : re (k + h) a = 0) :
    (retainedMatrix a)ᵀ = -retainedMatrix a := by
  have hs := toMatrix_mulLeft_neg (star_eq_neg_of_re_eq_zero ha)
  unfold retainedMatrix
  rw [Matrix.transpose_submatrix]
  change ((LinearMap.toMatrix (basis ℝ (k + h)) (basis ℝ (k + h))
      (mulLeft ℝ (k + h) a))ᵀ).submatrix _ _ = _
  rw [hs]
  rfl

/-- The two real coordinates of the Walsh wave of each nonzero-label row at `t`. -/
def readPair (t : Bits h) (v : RetainedIdx k h → ℝ) : PairIndex k → ℝ :=
  fun i => if i.2 then (wave (fun x => v (i.1, x)) t).im else (wave (fun x => v (i.1, x)) t).re

theorem wave_add (x y : Bits h → ℝ) (t : Bits h) : wave (x + y) t = wave x t + wave y t := by
  simp [wave, walsh, mul_add, sum_add_distrib, add_div]

theorem wave_smul (c : ℝ) (x : Bits h → ℝ) (t : Bits h) : wave (c • x) t = c * wave x t := by
  simp only [wave, walsh, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, ← mul_div_assoc,
    mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

/-- `readPair` as a real linear map. -/
def readPairLin (t : Bits h) : (RetainedIdx k h → ℝ) →ₗ[ℝ] (PairIndex k → ℝ) where
  toFun := readPair t
  map_add' v w := by
    funext i
    have e : (fun x => v (i.1, x) + w (i.1, x)) = (fun x => v (i.1, x)) + fun x => w (i.1, x) :=
      rfl
    simp only [readPair, Pi.add_apply]
    rw [e, wave_add]
    by_cases hi : i.2 = true <;> simp [hi]
  map_smul' c v := by
    funext i
    have e : (fun x => c * v (i.1, x)) = c • fun x => v (i.1, x) := rfl
    simp only [readPair, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [e, wave_smul]
    by_cases hi : i.2 = true <;> simp [hi]

/-- An operand whose zero-label coefficients vanish and whose amplitudes vanish off the pair
`{t, flip t}` annihilates every input with zero pair coordinates. -/
theorem retained_kernel (a : Tower ℝ (k + h)) (t : Bits h)
    (zero : ∀ u, coeff a 0#k u = 0)
    (support : ∀ b, b ≠ 0#k → ∀ s, s ≠ t → s ≠ flip t → amplitude (coeff a) b s = 0)
    (v : RetainedIdx k h → ℝ) (hv : readPair t v = 0) :
    retainedMatrix a *ᵥ v = 0 := by
  let g : BitVec k → Bits h → ℂ := fun b u => if hb : b = 0#k then 0 else (v (⟨b, hb⟩, u) : ℂ)
  have hwave (b : {b : BitVec k // b ≠ 0#k}) : wave (fun x => v (b, x)) t = 0 := by
    apply Complex.ext
    · simpa [readPair] using congrFun hv (b, false)
    · simpa [readPair] using congrFun hv (b, true)
  have hre : restrictTest g = fun p => ((v p : ℝ) : ℂ) := by
    funext p
    obtain ⟨⟨b, hb⟩, u⟩ := p
    simp [restrictTest, g, hb]
  funext p
  obtain ⟨⟨c, hc⟩, x⟩ := p
  have hcx := retainedMatrix_mulVec_complex a g c hc x
  rw [retained_eq a g c hc x] at hcx
  simp only [zero, mul_zero, zero_mul, sum_const_zero, add_zero] at hcx
  have hw : ∀ s, walsh (fun y => slice (coeff a) g c y / phaseI h y) s = 0 := by
    intro s
    rw [block_action (coeff a) g c hc s]
    refine sum_eq_zero fun b _ => ?_
    split
    · rfl
    · rename_i hb
      rw [not_or] at hb
      have hcb : c ^^^ b ≠ 0#k := mt BitVec.xor_eq_zero_iff.mp (Ne.symm hb.2)
      by_cases hs : s = t ∨ s = flip t
      · have e : (fun u => phaseI h u * g b u) =
            fun u => phaseI h u * ((v (⟨b, hb.1⟩, u) : ℝ) : ℂ) := by
          funext u
          simp [g, hb.1]
        have hz : walsh (fun u => phaseI h u * g b u) s = 0 := by
          rw [e]
          change wave (fun x => v (⟨b, hb.1⟩, x)) s = 0
          rcases hs with rfl | rfl
          · exact hwave _
          · rw [wave_flip, hwave, star_zero]
        rw [hz, mul_zero]
      · rw [not_or] at hs
        rw [support _ hcb s hs.1 hs.2, mul_zero, zero_mul]
  have hslice (y : Bits h) : slice (coeff a) g c y = 0 := by
    have hi := involution (fun y => slice (coeff a) g c y / phaseI h y) y
    have hzero : walsh (walsh (fun y => slice (coeff a) g c y / phaseI h y)) y = 0 := by
      rw [show walsh (fun y => slice (coeff a) g c y / phaseI h y) = fun _ => 0 from funext hw]
      simp [walsh]
    rw [hzero] at hi
    exact (div_eq_zero_iff.mp hi.symm).resolve_right (phase_ne y)
  rw [hslice, hre] at hcx
  have key : (((retainedMatrix a *ᵥ v) (⟨c, hc⟩, x) : ℝ) : ℂ) =
      ((retainedMatrix a).map Complex.ofReal *ᵥ fun p => ((v p : ℝ) : ℂ)) (⟨c, hc⟩, x) := by
    simp [Matrix.mulVec, dotProduct]
  rw [hcx] at key
  exact_mod_cast key

private theorem sum_elim_ofLp' (w : EuclideanSpace ℝ (DilationIdx k h)) :
    Sum.elim (fun p => WithLp.ofLp w (Sum.inl p)) (fun p => WithLp.ofLp w (Sum.inr p)) =
      WithLp.ofLp w := by
  funext x
  cases x <;> rfl

/-- The pair coordinates of both halves of a dilation vector. -/
def readDilation (t : Bits h) :
    EuclideanSpace ℝ (DilationIdx k h) →ₗ[ℝ] (PairIndex k → ℝ) × (PairIndex k → ℝ) :=
  (LinearMap.prod (readPairLin (k := k) t ∘ₗ LinearMap.funLeft ℝ ℝ Sum.inl)
      (readPairLin (k := k) t ∘ₗ LinearMap.funLeft ℝ ℝ Sum.inr)) ∘ₗ
    (WithLp.linearEquiv 2 ℝ (DilationIdx k h → ℝ)).toLinearMap

/-- The rank of a frequency-pair dilation is at most twice the pair dimension. -/
theorem dilation_rank (a : Tower ℝ (k + h)) (ha : re (k + h) a = 0) (t : Bits h)
    (zero : ∀ u, coeff a 0#k u = 0)
    (support : ∀ b, b ≠ 0#k → ∀ s, s ≠ t → s ≠ flip t → amplitude (coeff a) b s = 0) :
    finrank ℝ (LinearMap.range (dilationLin a)) ≤ 2 * pairDim k := by
  have hdim : finrank ℝ ((PairIndex k → ℝ) × (PairIndex k → ℝ)) = 2 * pairDim k := by
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, pair_size]
    ring
  rw [← hdim]
  refine finrank_range_le_of_ker (readDilation t) _ fun w hw => ?_
  rw [LinearMap.mem_ker] at hw ⊢
  have hl : readPair t (fun p => WithLp.ofLp w (Sum.inl p)) = 0 := congrArg Prod.fst hw
  have hr : readPair t (fun p => WithLp.ofLp w (Sum.inr p)) = 0 := congrArg Prod.snd hw
  have kl := retained_kernel a t zero support _ hl
  have kr := retained_kernel a t zero support _ hr
  apply congrArg (WithLp.toLp 2)
  change dilationMatrix a *ᵥ WithLp.ofLp w = 0
  rw [← sum_elim_ofLp' w, dilationMatrix_mulVec, retainedMatrix_transpose a ha,
    Matrix.neg_mulVec, kl, kr, neg_zero]
  funext x
  cases x <;> rfl

end Skew

section Gaussian
variable {k h : ℕ}

/-- The binary index split as an equivalence. -/
def idxEquiv (k h : ℕ) : BitVec k × Bits h ≃ BitVec (k + h) :=
  Equiv.ofBijective _ (index_bijective k h)

/-- The tower element with coefficient `g b u / √(2^(k+h))` at `idx b h u`. -/
def gaussLin (k h : ℕ) : (BitVec k → Bits h → ℝ) →ₗ[ℝ] Tower ℝ (k + h) where
  toFun g := (basis ℝ (k + h)).equivFun.symm fun p =>
    g ((idxEquiv k h).symm p).1 ((idxEquiv k h).symm p).2 / Real.sqrt (2 ^ (k + h))
  map_add' g g' := by
    rw [← map_add]
    congr 1
    funext p
    simp [add_div]
  map_smul' c g := by
    rw [← map_smul]
    congr 1
    funext p
    simp [mul_div_assoc]

theorem gaussLin_coefficient (g : BitVec k → Bits h → ℝ) (b : BitVec k) (u : Bits h) :
    coefficient (gaussLin k h g) (idx b h u) = g b u / Real.sqrt (2 ^ (k + h)) := by
  have e : (idxEquiv k h).symm (idx b h u) = (b, u) :=
    (idxEquiv k h).symm_apply_apply (b, u)
  rw [coefficient, gaussLin, LinearMap.coe_mk, AddHom.coe_mk, ← Basis.equivFun_apply,
    LinearEquiv.apply_symm_apply, e]

theorem gaussLin_coeff (g : BitVec k → Bits h → ℝ) (b : BitVec k) (u : Bits h) :
    coeff (gaussLin k h g) b u = ((g b u / Real.sqrt (2 ^ (k + h)) : ℝ) : ℂ) := by
  rw [coeff, gaussLin_coefficient]

theorem gaussLin_re (g : BitVec k → Bits h → ℝ) (hg : ∀ u, g 0#k u = 0) :
    re (k + h) (gaussLin k h g) = 0 := by
  rw [re_eq_repr_zero]
  obtain ⟨⟨b, u⟩, e⟩ := (idxEquiv k h).surjective 0#(k + h)
  change idx b h u = 0#(k + h) at e
  have hb : b = 0#k := by
    by_contra hb
    exact idx_ne b hb u e
  subst hb
  rw [← e]
  change coefficient (gaussLin k h g) (idx 0#k h u) = 0
  rw [gaussLin_coefficient, hg, zero_div]

/-- A Walsh zero of a row gives a zero amplitude of the operand. -/
theorem gaussLin_amplitude (g : BitVec k → Bits h → ℝ) (b : BitVec k) (s : Bits h)
    (hw : wave (g b) s = 0) : amplitude (coeff (gaussLin k h g)) b s = 0 := by
  have hs : scale h ≠ 0 := by simp [scale]
  have hsum : ∑ u, binaryChar s u * (phaseI h u * (g b u : ℂ)) = 0 := by
    have e := hw
    unfold wave walsh at e
    exact (div_eq_zero_iff.mp e).resolve_right hs
  have e (u : Bits h) : binaryChar s u * (phaseI h u * coeff (gaussLin k h g) b u) =
      binaryChar s u * (phaseI h u * (g b u : ℂ)) / ((Real.sqrt (2 ^ (k + h)) : ℝ) : ℂ) := by
    rw [gaussLin_coeff, Complex.ofReal_div]
    ring
  unfold amplitude
  rw [sum_congr rfl fun u _ => e u, ← sum_div, hsum, zero_div]

end Gaussian

section Rows
variable {h : ℕ}

/-- The inverse of `mixing`. -/
def mixingEquiv (h : ℕ) : Space h ≃ₗᵢ[ℝ] Space h :=
  LinearIsometryEquiv.ofSurjective (mixing h)
    (LinearMap.surjective_of_injective (f := (mixing h).toLinearMap) (mixing h).injective)

/-- The inverse of `parts` as a linear map. -/
def unparts (h : ℕ) : (Bits (h + 1) → ℝ) →ₗ[ℝ] (Bits (h + 1) → ℝ) :=
  (WithLp.linearEquiv 2 ℝ (Bits (h + 1) → ℝ)).toLinearMap ∘ₗ
    (mixingEquiv h).symm.toLinearEquiv.toLinearMap ∘ₗ
      (WithLp.linearEquiv 2 ℝ (Bits (h + 1) → ℝ)).symm.toLinearMap

theorem parts_unparts (y : Bits (h + 1) → ℝ) : parts (unparts h y) = y := by
  have e := (mixingEquiv h).apply_symm_apply (WithLp.toLp 2 y)
  exact congrArg WithLp.ofLp e

theorem wave_zero_of_parts (x : Bits (h + 1) → ℝ) (s : Bits (h + 1))
    (h1 : parts x s = 0) (h2 : parts x (flip s) = 0) : wave x s = 0 := by
  have e := energy x s
  rw [h1, h2] at e
  have : ‖wave x s‖ ^ 2 = 0 := by linarith
  exact norm_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this)

variable {k : ℕ}

/-- Raw rows from transformed rows: the zero row stays and every other row is unmixed. -/
def rowInv (k h : ℕ) : Draw k h →ₗ[ℝ] Draw k h :=
  LinearMap.pi fun b => if b = 0#k then LinearMap.proj b else unparts h ∘ₗ LinearMap.proj b

theorem rowInv_zero (w : Draw k h) : rowInv k h w 0#k = w 0#k := by
  simp [rowInv]

theorem rowInv_ne (w : Draw k h) (b : BitVec k) (hb : b ≠ 0#k) :
    rowInv k h w b = unparts h (w b) := by
  simp [rowInv, hb]

theorem row_rowInv (w : Draw k h) (b : BitVec k) : row b (rowInv k h w b) = w b := by
  by_cases hb : b = 0#k
  · subst hb
    rw [rowInv_zero]
    simp [row]
  · rw [rowInv_ne w b hb]
    simp [row, hb, parts_unparts]

theorem rowInv_row (g : Draw k h) : rowInv k h (fun b => row b (g b)) = g := by
  funext b
  by_cases hb : b = 0#k
  · subst hb
    rw [rowInv_zero]
    simp [row]
  · rw [rowInv_ne _ b hb]
    have hp : parts (unparts h (parts (g b))) = parts (g b) := parts_unparts _
    have hinj : Function.Injective (parts (h := h)) := by
      intro x y e
      have := congrArg (WithLp.toLp 2) e
      exact congrArg WithLp.ofLp ((mixing h).injective this)
    simp only [row, hb, ↓reduceIte]
    exact hinj hp

end Rows

section Blocks
variable {k h : ℕ}

/-- Representative frequencies: first bit zero. -/
abbrev Rep (h : ℕ) := {t : Bits (h + 1) // t 0 = 0}

theorem flip_zero (t : Bits (h + 1)) : flip t 0 = t 0 + 1 := rfl

theorem flip_rep (u : Bits (h + 1)) (hu : ¬u 0 = 0) : flip u 0 = 0 := by
  rw [flip_zero]
  rcases bitCases (u 0) with e | e
  · exact absurd e hu
  · rw [e]
    decide

/-- The representative of the pair containing `u`. -/
def rep (u : Bits (h + 1)) : Rep h :=
  if hu : u 0 = 0 then ⟨u, hu⟩ else ⟨flip u, flip_rep u hu⟩

theorem pair_iff_mk (t : Bits (h + 1)) (ht : t 0 = 0) (u : Bits (h + 1)) :
    (u = t ∨ u = flip t) ↔ (⟨t, ht⟩ : Rep h) = rep u := by
  have one : (0 : ZMod 2) + 1 ≠ 0 := by decide
  unfold rep
  split
  · rename_i hu
    constructor
    · intro e
      rcases e with e | e
      · exact Subtype.ext e.symm
      · exfalso
        rw [e, flip_zero, ht] at hu
        exact one hu
    · intro e
      exact Or.inl (congrArg Subtype.val e).symm
  · rename_i hu
    constructor
    · intro e
      rcases e with e | e
      · exact absurd (by rw [e]; exact ht) hu
      · apply Subtype.ext
        change t = flip u
        rw [e, flip_flip]
    · intro e
      have e' : t = flip u := congrArg Subtype.val e
      exact Or.inr (by rw [e', flip_flip])

theorem pair_iff (t : Rep h) (u : Bits (h + 1)) : (u = t.1 ∨ u = flip t.1) ↔ t = rep u := by
  obtain ⟨t, ht⟩ := t
  exact pair_iff_mk t ht u

theorem card_rep (h : ℕ) : Fintype.card (Rep h) = 2 ^ h := by
  rw [← card_bits h]
  refine Fintype.card_congr
    ⟨fun t => Fin.tail t.1, fun v => ⟨Fin.cons 0 v, rfl⟩, fun t => ?_, fun v => rfl⟩
  apply Subtype.ext
  change Fin.cons 0 (Fin.tail t.1) = t.1
  conv_rhs => rw [← Fin.cons_self_tail t.1]
  rw [t.2]

/-- The row with low label zero. -/
def maskZero (k h : ℕ) : Draw k h →ₗ[ℝ] Draw k h :=
  LinearMap.pi fun b => if b = 0#k then LinearMap.proj b else 0

theorem maskZero_apply (w : Draw k h) (b : BitVec k) (u : Bits (h + 1)) :
    maskZero k h w b u = if b = 0#k then w b u else 0 := by
  unfold maskZero
  by_cases hb : b = 0#k <;> simp [hb]

/-- The cells of the frequency pair `{t, flip t}` with nonzero low label. -/
def IsPair (t : Bits (h + 1)) (c : Cell k h) : Prop := c.1 ≠ 0#k ∧ (c.2 = t ∨ c.2 = flip t)

instance (t : Bits (h + 1)) (c : Cell k h) : Decidable (IsPair t c) := by
  unfold IsPair
  infer_instance

/-- Restriction to the cells of one frequency pair. -/
def maskPair (t : Bits (h + 1)) : Draw k h →ₗ[ℝ] Draw k h :=
  LinearMap.pi fun b => LinearMap.pi fun u =>
    if IsPair t (b, u) then LinearMap.proj u ∘ₗ LinearMap.proj b else 0

theorem maskPair_apply (t : Bits (h + 1)) (w : Draw k h) (b : BitVec k) (u : Bits (h + 1)) :
    maskPair t w b u = if IsPair t (b, u) then w b u else 0 := by
  unfold maskPair
  by_cases hb : IsPair t (b, u) <;> simp [hb]

theorem mask_split (w : Draw k h) : w = maskZero k h w + ∑ t : Rep h, maskPair t.1 w := by
  funext b u
  simp only [Pi.add_apply, Finset.sum_apply, maskZero_apply, maskPair_apply, IsPair]
  by_cases hb : b = 0#k
  · simp [hb]
  · simp only [hb, ↓reduceIte, ne_eq, not_false_eq_true, true_and, zero_add, pair_iff]
    rw [Finset.sum_ite_eq']
    simp

/-- `dilationLin` as a linear function of the operand. -/
def dilLin (k h : ℕ) : Tower ℝ (k + h) →ₗ[ℝ]
    (EuclideanSpace ℝ (DilationIdx k h) →ₗ[ℝ] EuclideanSpace ℝ (DilationIdx k h)) where
  toFun := dilationLin
  map_add' a b := by
    simp only [dilationLin, ← map_add]
    congr 1
    ext (i | i) (j | j) <;> simp [dilationMatrix, retainedMatrix, leftMatrix_add]
  map_smul' c a := by
    simp only [dilationLin, RingHom.id_apply, ← map_smul]
    congr 1
    ext (i | i) (j | j) <;> simp [dilationMatrix, retainedMatrix, leftMatrix_smul]

/-- The dilation of the Gaussian operand read from transformed coordinates. -/
def gaussDil (k h : ℕ) : Draw k h →ₗ[ℝ]
    (EuclideanSpace ℝ (DilationIdx k (h + 1)) →ₗ[ℝ] EuclideanSpace ℝ (DilationIdx k (h + 1))) :=
  dilLin k (h + 1) ∘ₗ gaussLin k (h + 1) ∘ₗ rowInv k h

theorem pairDim_pos (hk : 1 ≤ k) : 1 ≤ pairDim k := by
  have : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  unfold pairDim
  omega

/-- `pairOrder` with the pair block written as a successor. -/
def blockOrder (hk : 1 ≤ k) (t : Bits (h + 1)) :
    Fin (restDim k h) ⊕ Fin (pairDim k - 1 + 1) ≃ Cell k h :=
  (Equiv.sumCongr (Equiv.refl _) (finCongr (Nat.sub_add_cancel (pairDim_pos hk)))).trans
    (pairOrder t k)

theorem blockOrder_pairCell (hk : 1 ≤ k) (t : Bits (h + 1)) (i : PairIndex k) :
    blockOrder hk t (Sum.inr ((finCongr (Nat.sub_add_cancel (pairDim_pos hk))).symm
      (Fintype.equivFinOfCardEq (pair_size k) i))) = pairCell t i := by
  have e := (pair_partition t k).choose_spec i
  simp only [blockOrder, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
    Equiv.apply_symm_apply]
  exact e

theorem isPair_pairCell (t : Bits (h + 1)) (i : PairIndex k) : IsPair t (pairCell t i) := by
  obtain ⟨i, b⟩ := i
  refine ⟨i.2, ?_⟩
  cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem isPair_iff (hk : 1 ≤ k) (t : Bits (h + 1)) (c : Cell k h) :
    IsPair t c ↔ ∃ j, (blockOrder hk t).symm c = Sum.inr j := by
  constructor
  · rintro ⟨hb, hu⟩
    let i : PairIndex k := (⟨c.1, hb⟩, decide (c.2 ≠ t))
    have hc : pairCell t i = c := by
      apply Prod.ext
      · rfl
      · by_cases e : c.2 = t
        · simp [pairCell, i, e]
        · change (if decide (c.2 ≠ t) = true then flip t else t) = c.2
          rw [decide_eq_true e]
          exact (hu.resolve_left e).symm
    refine ⟨(finCongr (Nat.sub_add_cancel (pairDim_pos hk))).symm
      (Fintype.equivFinOfCardEq (pair_size k) i), ?_⟩
    rw [Equiv.symm_apply_eq, blockOrder_pairCell, hc]
  · rintro ⟨j, hj⟩
    rw [Equiv.symm_apply_eq] at hj
    let j' := finCongr (Nat.sub_add_cancel (pairDim_pos hk)) j
    let i := (Fintype.equivFinOfCardEq (pair_size k)).symm j'
    have e := blockOrder_pairCell hk t i
    simp only [i, Equiv.apply_symm_apply, j', Equiv.symm_apply_apply] at e
    rw [hj, e]
    exact isPair_pairCell t i

theorem assemble_val {na nb : ℕ} (p : Fin na ⊕ Fin nb ≃ Cell k h) (y : Fin na → ℝ)
    (z : Fin nb → ℝ) (c : Cell k h) :
    assemble p (y, z) c.1 c.2 = Sum.elim y z (p.symm c) := by
  have e := assemble_cell p y z (p.symm c)
  rwa [Equiv.apply_symm_apply] at e

theorem outside_zero (hk : 1 ≤ k) (t : Bits (h + 1)) (y : Fin (restDim k h) → ℝ)
    (c : Cell k h) (hc : IsPair t c) : assemble (blockOrder hk t) (y, 0) c.1 c.2 = 0 := by
  obtain ⟨j, hj⟩ := (isPair_iff hk t c).mp hc
  rw [assemble_val, hj]
  rfl

theorem inside_zero (hk : 1 ≤ k) (t : Bits (h + 1)) (z : Fin (pairDim k - 1 + 1) → ℝ)
    (c : Cell k h) (hc : ¬IsPair t c) : assemble (blockOrder hk t) (0, z) c.1 c.2 = 0 := by
  rw [assemble_val]
  rcases e : (blockOrder hk t).symm c with j | j
  · rfl
  · exact absurd ((isPair_iff hk t c).mpr ⟨j, e⟩) hc

/-- The selected coordinates as a linear map into the array. -/
def embedZ {na nb : ℕ} (p : Fin na ⊕ Fin nb ≃ Cell k h) : (Fin nb → ℝ) →ₗ[ℝ] Draw k h where
  toFun z := assemble p (0, z)
  map_add' z z' := by
    funext b u
    simp only [Pi.add_apply]
    rw [show b = (b, u).1 from rfl, show u = (b, u).2 from rfl, assemble_val, assemble_val,
      assemble_val]
    rcases (p.symm (b, u)) with j | j <;> simp
  map_smul' c z := by
    funext b u
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [show b = (b, u).1 from rfl, show u = (b, u).2 from rfl, assemble_val, assemble_val]
    rcases (p.symm (b, u)) with j | j <;> simp

theorem flip_injective : Function.Injective (flip (h := h)) := fun x y e => by
  rw [← flip_flip x, e, flip_flip]

/-- Every frequency-pair block has rank at most twice the pair dimension. -/
theorem block_rank (hk : 1 ≤ k) (t : Bits (h + 1)) (z : Fin (pairDim k - 1 + 1) → ℝ) :
    finrank ℝ (LinearMap.range (gaussDil k h (embedZ (blockOrder hk t) z))) ≤
      2 * pairDim k := by
  let w := assemble (blockOrder hk t) (0, z)
  let g := rowInv k h w
  have w0 (b : BitVec k) (u : Bits (h + 1)) (hc : ¬IsPair t (b, u)) : w b u = 0 :=
    inside_zero hk t z (b, u) hc
  have g0 (u : Bits (h + 1)) : g 0#k u = 0 := by
    change rowInv k h w 0#k u = 0
    rw [rowInv_zero]
    exact w0 0#k u fun hp => hp.1 rfl
  change finrank ℝ (LinearMap.range (dilationLin (gaussLin k (h + 1) g))) ≤ _
  refine dilation_rank _ (gaussLin_re g g0) t (fun u => by rw [gaussLin_coeff, g0, zero_div,
    Complex.ofReal_zero]) fun b hb s h1 h2 => gaussLin_amplitude g b s ?_
  have hp : parts (g b) = w b := by
    change parts (rowInv k h w b) = w b
    rw [rowInv_ne w b hb, parts_unparts]
  refine wave_zero_of_parts _ s ?_ ?_
  · rw [hp]
    exact w0 b s fun hc => hc.2.elim h1 h2
  · rw [hp]
    refine w0 b (flip s) fun hc => hc.2.elim (fun e => h2 ?_) (fun e => h1 (flip_injective e))
    rw [← e, flip_flip]

end Blocks

section Energy
variable {k h : ℕ}

theorem sign_sq (n : ℕ) (p q : BitVec n) : ((sign n p q : ℤ) : ℝ) ^ 2 = 1 := by
  unfold sign
  split <;> simp

theorem frobenius_basis {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) :
    ∑ j, ‖Matrix.toEuclideanLin M (EuclideanSpace.basisFun n ℝ j)‖ ^ 2 =
      ∑ j, ∑ i, M i j ^ 2 := by
  refine sum_congr rfl fun j _ => ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  refine sum_congr rfl fun i _ => ?_
  simp [Matrix.ofLp_toLpLin]

theorem dilation_frobenius {k h : ℕ} (a : Tower ℝ (k + h)) :
    ∑ j, ‖dilationLin a (EuclideanSpace.basisFun (DilationIdx k h) ℝ j)‖ ^ 2 =
      2 * ∑ p, ∑ q, retainedMatrix a p q ^ 2 := by
  rw [dilationLin, frobenius_basis]
  simp only [Fintype.sum_sum_type, dilationMatrix, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.zero_apply, Matrix.transpose_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, sum_const_zero, zero_add, add_zero]
  rw [Finset.sum_comm (f := fun j i => retainedMatrix a i j ^ 2)]
  ring

theorem retained_zero_frobenius (w : Draw k h) :
    ∑ p, ∑ q, retainedMatrix (gaussLin k (h + 1) (maskZero k h w)) p q ^ 2 =
      diagonalEnergy (univ.filter (· ≠ 0#k)) w := by
  have hd : Real.sqrt (2 ^ (k + (h + 1))) ^ 2 = 2 ^ (k + (h + 1)) := Real.sq_sqrt (by positivity)
  have entry_sq (c b : BitVec k) (x v : Bits (h + 1)) :
      leftMatrix (gaussLin k (h + 1) (maskZero k h w)) (idx c (h + 1) x) (idx b (h + 1) v) ^ 2 =
        if b = c then w 0#k (x + v) ^ 2 / 2 ^ (k + (h + 1)) else 0 := by
    rw [entry, idx_xor, mul_pow, sign_sq, mul_one, gaussLin_coefficient, maskZero_apply, div_pow,
      hd]
    by_cases e : b = c
    · subst e
      simp
    · have hcb : c ^^^ b ≠ 0#k := mt BitVec.xor_eq_zero_iff.mp (Ne.symm e)
      simp [hcb, e]
  simp only [Fintype.sum_prod_type, retainedMatrix, Matrix.submatrix_apply, retainedEmb, entry_sq]
  unfold diagonalEnergy
  simp_rw [diagonal_sq]
  rw [Finset.sum_subtype (univ.filter (· ≠ 0#k)) (p := fun c => c ≠ 0#k) (by simp)]
  refine sum_congr rfl fun c _ => ?_
  have inner (x : Bits (h + 1)) :
      (∑ b : {b : BitVec k // b ≠ 0#k}, ∑ v : Bits (h + 1),
        if (b : BitVec k) = c then w 0#k (x + v) ^ 2 / 2 ^ (k + (h + 1)) else 0) =
        ∑ v : Bits (h + 1), w 0#k (x + v) ^ 2 / 2 ^ (k + (h + 1)) := by
    rw [Finset.sum_eq_single c (fun b _ hb => by simp [Subtype.coe_ne_coe.mpr hb]) (by simp)]
    simp
  rw [sum_congr rfl fun x _ => inner x]
  exact Finset.sum_comm

theorem card_nonzero (k : ℕ) : (univ.filter (· ≠ 0#k)).card = 2 ^ k - 1 := by
  rw [Finset.filter_ne', Finset.card_erase_of_mem (mem_univ _), card_univ,
    Fintype.card_congr BitVec.equivFin.toEquiv, Fintype.card_fin]

theorem zero_energy (k h : ℕ) :
    Integrable (fun w => ∑ j, ‖(gaussDil k h ∘ₗ maskZero k h) w
        (EuclideanSpace.basisFun (DilationIdx k (h + 1)) ℝ j)‖ ^ 2) (arrayLaw k h) ∧
    ∫ w, ∑ j, ‖(gaussDil k h ∘ₗ maskZero k h) w
        (EuclideanSpace.basisFun (DilationIdx k (h + 1)) ℝ j)‖ ^ 2 ∂arrayLaw k h =
      2 * (((2 ^ k - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (h + 1) / 2 ^ k) := by
  have hr (w : Draw k h) : rowInv k h (maskZero k h w) = maskZero k h w := by
    funext b
    by_cases hb : b = 0#k
    · subst hb
      rw [rowInv_zero]
    · rw [rowInv_ne _ b hb]
      have hz : maskZero k h w b = 0 := funext fun u => by rw [maskZero_apply]; simp [hb]
      rw [hz, map_zero]
  have eq (w : Draw k h) :
      ∑ j, ‖(gaussDil k h ∘ₗ maskZero k h) w
        (EuclideanSpace.basisFun (DilationIdx k (h + 1)) ℝ j)‖ ^ 2 =
        2 * diagonalEnergy (univ.filter (· ≠ 0#k)) w := by
    change ∑ j, ‖dilationLin (gaussLin k (h + 1) (rowInv k h (maskZero k h w)))
      (EuclideanSpace.basisFun (DilationIdx k (h + 1)) ℝ j)‖ ^ 2 = _
    rw [hr, dilation_frobenius, retained_zero_frobenius]
  simp_rw [eq]
  refine ⟨(diagonal_mean _ h).1.const_mul 2, ?_⟩
  rw [integral_const_mul, (diagonal_mean _ h).2, card_nonzero]

end Energy

section Window
variable {k h : ℕ}

/-- The Gaussian mean window for the retained dilation of a Gaussian operand. -/
theorem frequency_window (hk : 1 ≤ k) {δ ρ : ℝ} (hr : 0 ≤ ρ) (hw : ρ < δ) (hu : δ ≤ 1 / 2) :
    ∃ G : Draw k h → ℝ, Measurable G ∧ Integrable G (arrayLaw k h) ∧
      (∀ᵐ w ∂arrayLaw k h,
        (∑ j, if |2 - (|(dilationLin_isSymmetric (gaussLin k (h + 1) (rowInv k h w))).eigenvalues
            rfl j|)| ≤ ρ then (1 : ℝ) else 0) ≤ G w) ∧
      ∫ w, G w ∂arrayLaw k h ≤
        4 * δ * Real.sqrt (2 ^ k) * (2 ^ (h + 2) * ((2 ^ k - 1 : ℕ) : ℝ)) +
          2 ^ (h + 2) * ((2 ^ k - 1 : ℕ) : ℝ) / 2 ^ k / 2 := by
  let E := EuclideanSpace ℝ (DilationIdx k (h + 1))
  let D := gaussDil k h ∘ₗ maskZero k h
  let T : Rep h → Draw k h →ₗ[ℝ] E →ₗ[ℝ] E := fun t => gaussDil k h ∘ₗ maskPair t.1
  let p : Rep h → Fin (restDim k h) ⊕ Fin (pairDim k - 1 + 1) ≃ Cell k h :=
    fun t => blockOrder hk t.1
  let P : Rep h → (Fin (pairDim k - 1 + 1) → ℝ) →ₗ[ℝ] E →ₗ[ℝ] E :=
    fun t => gaussDil k h ∘ₗ embedZ (p t)
  have hpow : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  refine gaussian_mean_window (gaussDil k h) D
    (fun w => dilationLin_isSymmetric (gaussLin k (h + 1) (rowInv k h w)))
    (fun w => dilationLin_isSymmetric _) (EuclideanSpace.basisFun _ ℝ) T
    (fun t w => dilationLin_isSymmetric _) ?_ p P ?_ ?_ (fun t z => rfl) hr hw hu
    (fun _ => 2 * pairDim k) ?_ ?_ ?_ ?_
  · intro w
    conv_lhs => rw [mask_split w]
    rw [map_add, map_sum]
    rfl
  · intro t y
    have hz : maskPair t.1 (assemble (p t) (y, 0)) = 0 := by
      funext b u
      rw [maskPair_apply]
      split
      · exact outside_zero hk t.1 y (b, u) ‹_›
      · rfl
    change gaussDil k h (maskPair t.1 (assemble (p t) (y, 0))) = 0
    rw [hz, map_zero]
  · intro t z
    have hz : maskPair t.1 (assemble (p t) (0, z)) = assemble (p t) (0, z) := by
      funext b u
      rw [maskPair_apply]
      split
      · rfl
      · exact (inside_zero hk t.1 z (b, u) ‹_›).symm
    change gaussDil k h (maskPair t.1 (assemble (p t) (0, z))) = _
    rw [hz]
    rfl
  · intro t z
    exact block_rank hk t.1 z
  · have hd : pairDim k - 1 + 1 ≤ 2 * 2 ^ k := by
      rw [Nat.sub_add_cancel (pairDim_pos hk)]
      unfold pairDim
      omega
    have := (Nat.cast_le (α := ℝ)).mpr hd
    push_cast at this
    exact this
  · simp only [sum_const, card_univ, card_rep, nsmul_eq_mul]
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    push_cast [pairDim, Nat.cast_sub h1]
    rw [pow_add]
    ring_nf
    exact le_rfl
  · rw [(zero_energy k h).2]
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [pow_succ, pow_succ]
    apply le_of_eq
    field_simp
    ring

end Window

end GramLimit.High
end
