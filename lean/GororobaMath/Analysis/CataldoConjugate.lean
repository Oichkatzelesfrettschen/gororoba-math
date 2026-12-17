/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.Analysis.CataldoSymmetry

/-!
# Complex conjugation of the normalized exterior columns

Coefficientwise conjugation of a bidisk family is conjugate-linear and
commutes with the Cauchy product. The column multipliers of a real gap
have real symbols.
Local recovery near zero therefore identifies the conjugated solution
at a conjugated input, and a real input near zero gives real columns.
The translated tail has real coefficients at real stiffness and
translation, so small positive real first scales and small real second
scales admit a real and even common input.
-/

@[expose] public section

open Filter Topology ComplexConjugate

namespace GororobaMath.Cataldo

private theorem basis_ext' {A B : Bidisk →L[ℂ] Bidisk}
    (eq : ∀ i, A (monomial i) = B (monomial i)) : A = B := by
  apply lp.ext_continuousLinearMap (by simp)
  intro i
  apply ContinuousLinearMap.ext
  intro c
  have hs : lp.single (E := fun _ : ℕ × ℕ => ℂ) 1 i c = c • monomial i := by
    ext j
    by_cases hj : j = i
    · simp [hj, monomial]
    · simp [monomial, Pi.single_eq_of_ne hj]
  change A (lp.single 1 i c) = B (lp.single 1 i c)
  rw [hs, map_smul, map_smul, eq]

theorem star_monomial (i : ℕ × ℕ) : star (monomial i) = monomial i := by
  ext j
  rw [lp.star_apply]
  by_cases hj : j = i
  · simp [hj, monomial]
  · simp [monomial, Pi.single_eq_of_ne hj]

/-- Conjugate a complex-linear operator on both sides. -/
noncomputable def conjOp (A : Bidisk →L[ℂ] Bidisk) : Bidisk →L[ℂ] Bidisk where
  toFun x := star (A (star x))
  map_add' x y := by simp only [star_add, map_add]
  map_smul' c x := by
    simp only [star_smul, map_smul, RingHom.id_apply, star_star]
  cont := continuous_star.comp (A.continuous.comp continuous_star)

theorem conjOp_apply (A : Bidisk →L[ℂ] Bidisk) (x : Bidisk) :
    conjOp A x = star (A (star x)) := rfl

theorem star_product (f g : Bidisk) :
    star (cauchyProduct f g) = cauchyProduct (star f) (star g) := by
  have one (i) : conjOp (cauchyProduct (monomial i)) = cauchyProduct (monomial i) := by
    apply basis_ext'
    intro j
    rw [conjOp_apply, star_monomial, cauchy_monomial, star_monomial]
  have both : conjOp (cauchyProduct.flip g) = cauchyProduct.flip (star g) := by
    apply basis_ext'
    intro i
    have h := DFunLike.congr_fun (one i) (star g)
    rw [conjOp_apply, star_star] at h
    rw [conjOp_apply, star_monomial, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.flip_apply, h]
  have h := DFunLike.congr_fun both (star f)
  rw [conjOp_apply, star_star, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.flip_apply] at h
  exact h

/-- A diagonal operator with real symbols commutes with conjugation. -/
private theorem commute_star (A : Bidisk →L[ℂ] Bidisk)
    (diag : ∀ i, ∃ c : ℂ, conj c = c ∧ A (monomial i) = c • monomial i) (u : Bidisk) :
    star (A u) = A (star u) := by
  have he : conjOp A = A := by
    apply basis_ext'
    intro i
    obtain ⟨c, hc, hA⟩ := diag i
    rw [conjOp_apply, star_monomial, hA, star_smul, star_monomial, show star c = c from hc]
  have h := DFunLike.congr_fun he (star u)
  rwa [conjOp_apply, star_star] at h

private theorem conj_real {c : ℂ} (r : ℝ) (h : c = r) : conj c = c := by
  rw [h, Complex.conj_ofReal]

/-- Near zero, the conjugated branch is the same normalized branch at the
conjugated input when the gap is real. -/
theorem star_branch {s : ℝ} {H D : Bidisk → Bidisk} (hb : ColumnBranch (s : ℂ) H D) :
    ∀ᶠ u in 𝓝 0, H (star u) = star (H u) ∧ D (star u) = star (D u) := by
  obtain ⟨a, b, j, act, ha, hd, h0, d0, recov, sol⟩ := hb
  have sym (i : ℕ × ℕ) :
      conj (((((i.2 : ℤ) - i.1 : ℤ) : ℂ) + s)⁻¹) = ((((i.2 : ℤ) - i.1 : ℤ) : ℂ) + s)⁻¹ :=
    conj_real ((((i.2 : ℤ) - i.1 : ℤ) : ℝ) + s)⁻¹
      (by rw [Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_intCast])
  have ca := commute_star a (fun i => ⟨_, by simp only [map_div₀, sym, map_intCast],
    (act i).1⟩)
  have cb := commute_star b (fun i => ⟨_, by split_ifs <;> simp only [map_zero, sym],
    (act i).2.1⟩)
  have cj := commute_star j (fun i => ⟨_, by split_ifs <;> simp only [map_zero, sym],
    (act i).2.2⟩)
  have hs : star (s : ℂ) = s := Complex.conj_ofReal s
  have lim : Tendsto (fun u => (star u, star (H u), star (D u))) (𝓝 0) (𝓝 0) := by
    have hc : ContinuousAt (fun u => (star u, star (H u), star (D u))) 0 :=
      continuous_star.continuousAt.prodMk
        ((continuous_star.continuousAt.comp ha.continuousAt).prodMk
          (continuous_star.continuousAt.comp hd.continuousAt))
    simpa [h0, d0] using! hc.tendsto
  filter_upwards [lim.eventually recov, sol] with u hr hu
  obtain ⟨hh, dd, _, _⟩ := hu
  have h := congrArg star hh
  have d := congrArg star dd
  simp only [star_sub, star_add, star_smul, hs, ca, cb, cj, star_product] at h d
  apply Prod.mk.inj
  apply hr
  simp only [columnMap, Prod.mk_add_mk, add_zero, Prod.mk.injEq, map_sub]
  refine ⟨trivial, ?_, ?_⟩
  · rw [map_add a] at h
    nth_rw 1 [h]
    abel
  · rw [map_sub j, map_add j] at d
    nth_rw 1 [d]
    abel

/-- On a sufficiently small neighborhood of zero, real inputs give real
columns. -/
theorem real_branch {s : ℝ} {H D : Bidisk → Bidisk} (hb : ColumnBranch (s : ℂ) H D) :
    ∀ᶠ u in 𝓝 0, star u = u → star (H u) = H u ∧ star (D u) = D u := by
  filter_upwards [star_branch hb] with u hu e
  rw [e] at hu
  exact ⟨hu.1.symm, hu.2.symm⟩

theorem star_reflect (u : Bidisk) : star (reflectY u) = reflectY (star u) := by
  ext i
  rw [lp.star_apply, reflect_mode, reflect_mode, lp.star_apply, star_mul', star_pow,
    star_neg, star_one]

/-- Average a coefficient family with its conjugate. -/
noncomputable def conjAverage (u : Bidisk) : Bidisk := (1 / 2 : ℂ) • (u + star u)

private theorem half_real : star (1 / 2 : ℂ) = 1 / 2 := by
  rw [star_div₀, star_one, star_ofNat]

theorem star_conjAverage (u : Bidisk) : star (conjAverage u) = conjAverage u := by
  rw [conjAverage, star_smul, half_real, star_add, star_star, add_comm]

theorem reflect_conjAverage (u : Bidisk) : reflectY (conjAverage u) = conjAverage (reflectY u) := by
  rw [conjAverage, conjAverage, map_smul, map_add, star_reflect]

theorem conj_translated (C h t y : ℂ) :
    conj (translatedTail C h t y) = translatedTail (conj C) (conj h) (conj t) (conj y) := by
  simp only [translatedTail, pole, exteriorNumerator, indicialBase, map_add, map_mul, map_pow,
    map_inv₀, map_div₀, map_one, map_ofNat, map_neg, map_sub]

private theorem real_sum {u : Bidisk} {F : ℂ → ℂ → ℂ} {t y : ℂ}
    (hF : conj (F (conj t) (conj y)) = F t y)
    (hp : HasSum (fun i : ℕ × ℕ => u i * (t ^ i.1 * y ^ i.2)) (F t y))
    (hc : HasSum (fun i : ℕ × ℕ => u i * (conj t ^ i.1 * conj y ^ i.2)) (F (conj t) (conj y))) :
    HasSum (fun i : ℕ × ℕ => conjAverage u i * (t ^ i.1 * y ^ i.2)) (F t y) := by
  have hs := Complex.hasSum_conj'.mpr hc
  rw [hF] at hs
  have h := (hp.add hs).mul_left (1 / 2)
  rw [show (1 / 2 : ℂ) * (F t y + F t y) = F t y by ring] at h
  apply h.congr_fun
  intro i
  simp only [conjAverage, lp.coeFn_smul, Pi.smul_apply, lp.coeFn_add, Pi.add_apply,
    smul_eq_mul, lp.star_apply, Complex.star_def, map_mul, map_pow, Complex.conj_conj]
  ring

/-- For real stiffness 327/100 ≤ C ≤ 105/32, the root μ of
μ² = 6 + (C − 4)²/64 and a real translation h, every sufficiently small
positive first scale ρ admits a family v of common inputs of both signed
branches that tends to zero, such that for every sufficiently small real
second scale ε the input v ε is real and even with zero constant
coefficient. Both normalized corrections and both exponent corrections
are then real and even, and the input represents the translated tail on
the closed bidisk. -/
theorem translated_reality {C μ : ℝ} (lo : 327 / 100 ≤ C) (hi : C ≤ 105 / 32)
    (hm : μ ^ 2 = 6 + (C - 4) ^ 2 / 64) (h : ℝ) :
    ∃ H D G E, ColumnBranch (↑(2 * μ : ℝ)) H D ∧ ColumnBranch (↑(2 * -μ : ℝ)) G E ∧
    ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∃ v : ℝ → Bidisk, Tendsto v (𝓝 0) (𝓝 0) ∧
      ∀ᶠ ε : ℝ in 𝓝 0,
        let u := v ε
        star u = u ∧ reflectY u = u ∧ u (0, 0) = 0 ∧
        ColumnAt (↑(2 * μ : ℝ)) u (H u) (D u) ∧ ColumnAt (↑(2 * -μ : ℝ)) u (G u) (E u) ∧
        star (H u) = H u ∧ star (D u) = D u ∧ star (G u) = G u ∧ star (E u) = E u ∧
        reflectY (H u) = H u ∧ reflectY (D u) = D u ∧
        reflectY (G u) = G u ∧ reflectY (E u) = E u ∧
        ∀ t y : ℂ, ‖t‖ ≤ 1 → ‖y‖ ≤ 1 →
          HasSum (fun i : ℕ × ℕ => u i * (t ^ i.1 * y ^ i.2))
            (translatedTail C h (ρ * ε * t) (ρ * ε * y)) := by
  obtain ⟨H, D, G, E, hp, hn, hr⟩ := translated_parity lo hi hm (h : ℂ)
  refine ⟨H, D, G, E, hp, hn, ?_⟩
  filter_upwards [hr] with ρ hρ
  obtain ⟨w, lim, ev⟩ := hρ
  have hc0 : Tendsto (fun ε : ℝ => (ε : ℂ)) (𝓝 0) (𝓝 0) := by
    simpa using Complex.continuous_ofReal.tendsto 0
  obtain ⟨v, hvdef⟩ : ∃ v : ℝ → Bidisk, v = fun ε : ℝ => conjAverage (w (ε : ℂ)) := ⟨_, rfl⟩
  have hv : Tendsto v (𝓝 0) (𝓝 0) := by
    have hc : Continuous conjAverage := by unfold conjAverage; fun_prop
    rw [hvdef]
    simpa only [show conjAverage 0 = 0 by simp [conjAverage]]
      using! (hc.tendsto 0).comp (lim.comp hc0)
  refine ⟨v, hv, ?_⟩
  filter_upwards [hc0.eventually ev, hv.eventually hp.eventually, hv.eventually hn.eventually,
    hv.eventually (reflect_branch hp), hv.eventually (reflect_branch hn),
    hv.eventually (real_branch hp), hv.eventually (real_branch hn)] with ε he p n a b c d
  obtain ⟨heven, h00, -, -, -, -, -, -, sum⟩ := he
  have hreal : star (v ε) = v ε := by rw [hvdef]; exact star_conjAverage _
  have hrefl : reflectY (v ε) = v ε := by
    rw [hvdef]
    beta_reduce
    rw [reflect_conjAverage, heven]
  rw [hrefl] at a b
  obtain ⟨c1, c2⟩ := c hreal
  obtain ⟨d1, d2⟩ := d hreal
  refine ⟨hreal, hrefl, ?_, p, n, c1, c2, d1, d2, a.1.symm, a.2.symm, b.1.symm, b.2.symm, ?_⟩
  · rw [hvdef]
    simp only [conjAverage, lp.coeFn_smul, Pi.smul_apply, lp.coeFn_add, Pi.add_apply,
      lp.star_apply, h00, star_zero, add_zero, smul_zero]
  · intro t y ht hy
    rw [hvdef]
    beta_reduce
    apply real_sum (F := fun t y => translatedTail C h (ρ * ε * t) (ρ * ε * y))
    · simp only [conj_translated, map_mul, Complex.conj_ofReal, Complex.conj_conj]
    · exact sum t y ht hy
    · exact sum (conj t) (conj y) (by rwa [Complex.norm_conj]) (by rwa [Complex.norm_conj])

end GororobaMath.Cataldo
