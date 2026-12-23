/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.Analysis.CataldoPotential

/-!
# Reflection of the normalized exterior columns

The sign of the second coordinate is a multiplicative character of
bidegree addition. The column multipliers preserve each monomial line.
Local recovery therefore identifies the reflected solution.
-/

@[expose] public section

open Filter Topology
open scoped lp

namespace GororobaMath.Cataldo

theorem basis_ext {A B : Bidisk →L[ℂ] Bidisk}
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

noncomputable def reflectedMonomial (i : ℕ × ℕ) : Bidisk :=
  (-1 : ℂ) ^ i.2 • monomial i

theorem reflected_bound (i) : ‖reflectedMonomial i‖ ≤ 1 := by
  simp [reflectedMonomial, norm_smul, mono_norm]

/-- Pull a coefficient family back along (t,y) ↦ (t,−y). -/
noncomputable def reflectY : Bidisk →L[ℂ] Bidisk := liftFamily reflectedMonomial reflected_bound

theorem reflect_mode (u : Bidisk) (i : ℕ × ℕ) :
    reflectY u i = (-1 : ℂ) ^ i.2 * u i := by
  let e := lp.evalCLM ℂ (fun _ : ℕ × ℕ => ℂ) 1 i
  change e (∑' j, u j • reflectedMonomial j) = _
  rw [e.map_tsum (lift_summable reflectedMonomial reflected_bound u), tsum_eq_single i]
  · change (u i • reflectedMonomial i) i = _
    simp [reflectedMonomial, monomial, mul_comm]
  · intro j hj
    change (u j • reflectedMonomial j) i = 0
    simp [reflectedMonomial, monomial, Pi.single_eq_of_ne (Ne.symm hj)]

private theorem reflect_basis (i : ℕ × ℕ) :
    reflectY (monomial i) = (-1 : ℂ) ^ i.2 • monomial i := by
  ext j
  rw [reflect_mode]
  by_cases h : j = i
  · simp [h]
  · simp [monomial, Pi.single_eq_of_ne h]

theorem reflect_product (f g : Bidisk) :
    reflectY (cauchyProduct f g) = cauchyProduct (reflectY f) (reflectY g) := by
  have one (i) : reflectY.comp (cauchyProduct (monomial i)) =
      (cauchyProduct (reflectY (monomial i))).comp reflectY := by
    apply basis_ext
    intro j
    simp only [ContinuousLinearMap.comp_apply, reflect_basis, cauchy_monomial,
      map_smul, smul_apply, Prod.snd_add, pow_add, mul_smul]
    exact smul_comm _ _ _
  have both : reflectY.comp (cauchyProduct.flip g) =
      (cauchyProduct.flip (reflectY g)).comp reflectY := by
    apply basis_ext
    intro i
    exact DFunLike.congr_fun (one i) g
  exact DFunLike.congr_fun both f

private theorem commute (A : Bidisk →L[ℂ] Bidisk)
    (diag : ∀ i, ∃ c : ℂ, A (monomial i) = c • monomial i) (u : Bidisk) :
    reflectY (A u) = A (reflectY u) := by
  have he : reflectY.comp A = A.comp reflectY := by
    apply basis_ext
    intro i
    obtain ⟨c, hc⟩ := diag i
    simp only [ContinuousLinearMap.comp_apply, hc, map_smul, reflect_basis]
    exact smul_comm _ _ _
  exact DFunLike.congr_fun he u

/-- The reflected branch is the same normalized branch at the reflected
input. The recovery neighborhood controls the reflected triple. -/
theorem reflect_branch {s : ℂ} {H D : Bidisk → Bidisk} (hb : ColumnBranch s H D) :
    ∀ᶠ u in 𝓝 0, H (reflectY u) = reflectY (H u) ∧ D (reflectY u) = reflectY (D u) := by
  obtain ⟨a, b, j, act, ha, hd, h0, d0, recov, sol⟩ := hb
  have ca := commute a (fun i => ⟨_, (act i).1⟩)
  have cb := commute b (fun i => ⟨_, (act i).2.1⟩)
  have cj := commute j (fun i => ⟨_, (act i).2.2⟩)
  have lim : Tendsto (fun u => (reflectY u, reflectY (H u), reflectY (D u))) (𝓝 0) (𝓝 0) := by
    have hc : ContinuousAt (fun u => (reflectY u, reflectY (H u), reflectY (D u))) 0 :=
      reflectY.continuous.continuousAt.prodMk
        ((reflectY.continuous.continuousAt.comp ha.continuousAt).prodMk
          (reflectY.continuous.continuousAt.comp hd.continuousAt))
    simpa [h0, d0] using! hc.tendsto
  filter_upwards [lim.eventually recov, sol] with u hr hu
  obtain ⟨hh, dd, _, _⟩ := hu
  have h := congrArg reflectY hh
  have d := congrArg reflectY dd
  simp only [map_sub reflectY, map_add reflectY, map_smul reflectY,
    ca, cb, cj, reflect_product] at h d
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

/-- Average the two coefficient families before solving the equations.
This avoids assuming uniqueness of a bidisk expansion from its values. -/
noncomputable def evenPart (u : Bidisk) : Bidisk := (1 / 2 : ℂ) • (u + reflectY u)

theorem even_fixed (u : Bidisk) : reflectY (evenPart u) = evenPart u := by
  have twice : reflectY (reflectY u) = u := by
    ext i
    rw [reflect_mode, reflect_mode, ← mul_assoc, ← mul_pow]
    simp
  rw [evenPart, map_smul, map_add, twice, add_comm]

private theorem even_sum {u : Bidisk} {t y z : ℂ}
    (hp : HasSum (fun i : ℕ × ℕ => u i * (t ^ i.1 * y ^ i.2)) z)
    (hn : HasSum (fun i : ℕ × ℕ => u i * (t ^ i.1 * (-y) ^ i.2)) z) :
    HasSum (fun i : ℕ × ℕ => evenPart u i * (t ^ i.1 * y ^ i.2)) z := by
  have h := (hp.add hn).mul_left (1 / 2)
  rw [show (1 / 2 : ℂ) * (z + z) = z by ring] at h
  apply h.congr_fun
  intro i
  simp only [evenPart, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_add, Pi.add_apply,
    smul_eq_mul, reflect_mode, neg_eq_neg_one_mul y, mul_pow]
  ring

private theorem scaled_even (C h : ℂ) :
    ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∃ v : ℂ → Bidisk, Tendsto v (𝓝 0) (𝓝 0) ∧
      ∀ᶠ ε : ℂ in 𝓝 0, reflectY (v ε) = v ε ∧ v ε (0, 0) = 0 ∧
        ∀ t y : ℂ, ‖t‖ ≤ 1 → ‖y‖ ≤ 1 →
          HasSum (fun i : ℕ × ℕ => v ε i * (t ^ i.1 * y ^ i.2))
            (translatedTail C h (ρ * ε * t) (ρ * ε * y)) := by
  filter_upwards [translated_scaling C h] with ρ hr
  obtain ⟨u, lim, ev⟩ := hr
  refine ⟨fun ε => evenPart (scaledTail u ε), ?_, ?_⟩
  · have hc : Continuous evenPart := by unfold evenPart; fun_prop
    simpa only [show evenPart 0 = 0 by simp [evenPart]] using! (hc.tendsto 0).comp lim
  have unit : ∀ᶠ ε : ℂ in 𝓝 0, ‖ε‖ < 1 :=
    continuous_norm.continuousAt.eventually (gt_mem_nhds (by simp))
  filter_upwards [unit] with ε he
  refine ⟨even_fixed _, ?_, fun t y ht hy => even_sum (ev ε t y he.le ht hy) ?_⟩
  · simp only [evenPart, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_add, Pi.add_apply,
      reflect_mode, scaled_mode u he.le, ite_eq_left (show ((0, 0) : ℕ × ℕ) = 0 from rfl)]
    simp
  simpa only [mul_neg, translated_even] using ev ε t (-y) he.le ht (by simpa)

/-- For both signs the normalized correction and the exponent correction
are even in y. The common input represents the translated rational tail
on the closed bidisk after both scalings. -/
theorem translated_parity {C μ : ℝ} (lo : 327 / 100 ≤ C) (hi : C ≤ 105 / 32)
    (hm : μ ^ 2 = 6 + (C - 4) ^ 2 / 64) (h : ℂ) :
    ∃ H D G E, ColumnBranch (↑(2 * μ : ℝ)) H D ∧ ColumnBranch (↑(2 * -μ : ℝ)) G E ∧
    ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∃ v : ℂ → Bidisk, Tendsto v (𝓝 0) (𝓝 0) ∧
      ∀ᶠ ε : ℂ in 𝓝 0,
        let u := v ε
        reflectY u = u ∧ u (0, 0) = 0 ∧
        ColumnAt (↑(2 * μ : ℝ)) u (H u) (D u) ∧ ColumnAt (↑(2 * -μ : ℝ)) u (G u) (E u) ∧
        reflectY (H u) = H u ∧ reflectY (D u) = D u ∧
        reflectY (G u) = G u ∧ reflectY (E u) = E u ∧
        ∀ t y : ℂ, ‖t‖ ≤ 1 → ‖y‖ ≤ 1 →
          HasSum (fun i : ℕ × ℕ => u i * (t ^ i.1 * y ^ i.2))
            (translatedTail C h (ρ * ε * t) (ρ * ε * y)) := by
  obtain ⟨H, D, G, E, hp, hn, _⟩ := translated_columns lo hi hm h
  refine ⟨H, D, G, E, hp, hn, ?_⟩
  filter_upwards [scaled_even C h] with ρ hr
  obtain ⟨v, lim, ev⟩ := hr
  refine ⟨v, lim, ?_⟩
  filter_upwards [ev, lim.eventually hp.eventually, lim.eventually hn.eventually,
    lim.eventually (reflect_branch hp), lim.eventually (reflect_branch hn)] with ε he p n a b
  rw [he.1] at a b
  exact ⟨he.1, he.2.1, p, n, a.1.symm, a.2.symm, b.1.symm, b.2.symm, he.2.2⟩

end GororobaMath.Cataldo
