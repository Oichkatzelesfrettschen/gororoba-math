/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.Analysis.CataldoParameters
public import Mathlib.Tactic.Module

/-!
# Moving the indicial gap

Recenter the gap from s to s + 2δ by adding sδ + δ² to the
potential and subtracting δ from the solved exponent correction.
The off-diagonal resolvent absorbs the extra weight term.
-/

@[expose] public section

open Filter Topology
open scoped lp

namespace GororobaMath.Cataldo

noncomputable section

local notation "e₀" => monomial (0, 0)
local infixl:72 " ⋆ " => cauchyProduct

private theorem left_one (v : Bidisk) : e₀ ⋆ v = v := by
  have eq : cauchyProduct e₀ = (1 : BidiskOp) := by
    apply bidisk_basis_eq
    intro i
    simp [cauchy_monomial, show ((0,0) : ℕ × ℕ) = 0 from rfl]
  rw [eq]
  rfl

private theorem right_one (v : Bidisk) : v ⋆ e₀ = v := by
  have eq : cauchyProduct.flip e₀ = (1 : BidiskOp) := by
    apply bidisk_basis_eq
    intro i
    change monomial i ⋆ e₀ = monomial i
    simp [cauchy_monomial, show ((0,0) : ℕ × ℕ) = 0 from rfl]
  exact DFunLike.congr_fun eq v

private theorem shifted_equations (a b j : BidiskOp) (s δ : ℂ) (u h d : Bidisk)
    (ha : a e₀ = 0) (hj : s • j e₀ = e₀)
    (hh : let D := d + δ • e₀
          let U := u + (s * δ + δ ^ 2) • e₀
          h = a (U + U ⋆ h) - (D + D) ⋆ (b h) - (s • D + D ⋆ D) ⋆ (a h))
    (hd : let D := d + δ • e₀
          let U := u + (s * δ + δ ^ 2) • e₀
          D = j (U + U ⋆ h - D ⋆ D)) (hz : j h = 0) :
    h + (2 * δ) • b h = a (u + u ⋆ h) - (d + d) ⋆ (b h) -
      ((s + 2 * δ) • d + d ⋆ d) ⋆ (a h) ∧
    d + (2 * δ) • j d = j (u + u ⋆ h - d ⋆ d) := by
  simp only [map_add, add_apply, map_smul, smul_apply,
    left_one, right_one, ha, hz, map_sub, smul_zero, smul_add] at hh hd ⊢
  constructor
  · conv_lhs => lhs; rw [hh]
    module
  · have he : δ • e₀ = (δ * s) • j e₀ := by rw [mul_smul, hj]
    rw [he] at hd
    have dd := eq_sub_of_add_eq hd
    conv_lhs => lhs; rw [dd]
    module

private def Symbols (s : ℂ) (a b j : BidiskOp) : Prop :=
  ∀ i : ℕ × ℕ, let k := (i.2 : ℤ) - i.1
               let v := (((k : ℂ) + s)⁻¹ : ℂ)
               a (monomial i) = (v / k) • monomial i ∧
               b (monomial i) = (if k = 0 then 0 else v) • monomial i ∧
               j (monomial i) = (if k = 0 then v else 0) • monomial i

private def Gap (s : ℂ) := ∀ k : ℤ, 1 / 20 ≤ ‖(k : ℂ) + s‖

private theorem nz {s : ℂ} (h : Gap s) (k : ℤ) : (k : ℂ) + s ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (h k))

private theorem symbol_shift {s δ : ℂ} {a b j A B J : BidiskOp}
    (hs : Gap s) (ht : Gap (s + 2 * δ))
    (hm : Symbols s a b j) (hn : Symbols (s + 2 * δ) A B J) :
    (1 + (2 * δ) • b : BidiskOp).comp A = a ∧
    (1 + (2 * δ) • b : BidiskOp).comp B = b ∧
    (1 + (2 * δ) • j : BidiskOp).comp J = j := by
  have eq (k : ℤ) : ((k : ℂ) + (s + 2 * δ))⁻¹ +
      (2 * δ) * (((k : ℂ) + (s + 2 * δ))⁻¹ * ((k : ℂ) + s)⁻¹) = ((k : ℂ) + s)⁻¹ := by
    field_simp [nz hs k, nz ht k]
    ring
  have eq' (k : ℤ) : ((k : ℂ) + (s + 2 * δ))⁻¹ / k +
      (2 * δ) * (((k : ℂ) + (s + 2 * δ))⁻¹ / k * ((k : ℂ) + s)⁻¹) =
        ((k : ℂ) + s)⁻¹ / k := by
    simpa only [add_div, mul_div_assoc, div_mul_eq_mul_div] using
      congrArg (fun z : ℂ => z / k) (eq k)
  refine ⟨?_, ?_, ?_⟩ <;> apply bidisk_basis_eq <;> intro i
  · rw [ContinuousLinearMap.comp_apply, (hn i).1, (hm i).1]
    by_cases h : (i.2 : ℤ) - i.1 = 0
    · simp [h]
    simp only [add_apply, smul_apply, map_smul b, (hm i).2.1, ite_eq_right h,
      one_apply_eq_self, smul_smul, ← add_smul, eq']
  · rw [ContinuousLinearMap.comp_apply, (hn i).2.1]
    by_cases h : (i.2 : ℤ) - i.1 = 0
    · simp [h, (hm i).2.1]
    simp only [add_apply, smul_apply, map_smul b, (hm i).2.1, ite_eq_right h,
      one_apply_eq_self, smul_smul, ← add_smul, eq]
  · rw [ContinuousLinearMap.comp_apply, (hn i).2.2]
    by_cases h : (i.2 : ℤ) - i.1 = 0
    · simp only [add_apply, smul_apply, map_smul j, (hm i).2.2, ite_eq_left h,
        one_apply_eq_self, smul_smul, ← add_smul, eq]
    simp [h, (hm i).2.2]

private theorem unit_inj {L : BidiskOp} (h : IsUnit L) : Function.Injective L := by
  apply Function.LeftInverse.injective (g := fun x => Ring.inverse L x)
  intro u
  change (Ring.inverse L * L) u = u
  rw [(Ring.isUnit_iff_inverse_mul_cancel _).mp h]
  rfl

private theorem transport {s δ : ℂ} {a b j : BidiskOp}
    (hs : Gap s) (ht : Gap (s + 2 * δ)) (hm : Symbols s a b j)
    (hb : IsUnit (1 + (2 * δ) • b : BidiskOp)) (hj : IsUnit (1 + (2 * δ) • j : BidiskOp))
    {u h d : Bidisk}
    (hh : let D := d + δ • e₀
          let U := u + (s * δ + δ ^ 2) • e₀
          h = a (U + U ⋆ h) - (D + D) ⋆ (b h) - (s • D + D ⋆ D) ⋆ (a h))
    (hd : let D := d + δ • e₀
          let U := u + (s * δ + δ ^ 2) • e₀
          D = j (U + U ⋆ h - D ⋆ D)) (hz : j h = 0) (hf : s • j (d + δ • e₀) = d + δ • e₀) :
    ColumnAt (s + 2 * δ) u h d := by
  have sn : s ≠ 0 := by simpa using nz hs 0
  have ha : a e₀ = 0 := by simp [(hm (0, 0)).1]
  have h₀ : s • j e₀ = e₀ := by simp [(hm (0, 0)).2.2, smul_smul, sn]
  have fix : s • j d = d := by
    rw [map_add, map_smul, smul_add, smul_comm s δ, h₀] at hf
    exact add_right_cancel hf
  obtain ⟨qh, qd⟩ := shifted_equations a b j s δ u h d ha h₀ hh hd hz
  obtain ⟨A, B, J, hn, _⟩ := bidisk_columns _ ht
  obtain ⟨hA, hB, hJ⟩ := symbol_shift hs ht hm hn
  let L : BidiskOp := 1 + (2 * δ) • b
  have Lm (i : ℕ × ℕ) :
      L (monomial i) = (1 + 2 * δ *
        (if (i.2 : ℤ) - i.1 = 0 then 0 else (((i.2 : ℤ) - i.1 : ℤ) + s)⁻¹)) • monomial i := by
    simp [L, (hm i).2.1, smul_smul, add_smul]
  have jm (i : ℕ × ℕ) : j (monomial i) =
      (if (i.2 : ℤ) - i.1 = 0 then s⁻¹ else 0) • monomial i := by
    rw [(hm i).2.2]
    split
    next h => simp [h]
    next => rfl
  have cm (z : Bidisk) (fz : s • j z = z) (w : Bidisk) :
      L (z ⋆ w) = z ⋆ (L w) := by
    rw [← fz, map_smul cauchyProduct, smul_apply, map_smul L, smul_apply]
    rw [diagonal_commutes L j (fun k => 1 + 2 * δ * (if k = 0 then 0 else ((k : ℂ) + s)⁻¹))
      Lm (fun i => ⟨_, jm i⟩)]
  have dd : j (d ⋆ d) = d ⋆ (j d) := by
    have aux (z : Bidisk) : j ((s • j d) ⋆ z) = (s • j d) ⋆ (j z) := by
      simp only [map_smul cauchyProduct, smul_apply, map_smul j,
        diagonal_commutes j j (fun k => if k = 0 then s⁻¹ else 0) jm (fun i => ⟨_, jm i⟩)]
    simpa only [fix] using aux d
  have X : h = A (u + u ⋆ h) - (d + d) ⋆ (B h) - ((s + 2 * δ) • d + d ⋆ d) ⋆ (A h) := by
    apply unit_inj hb
    change L h = L _
    have p (z) : L (A z) = a z := DFunLike.congr_fun hA z
    have q (z) : L (B z) = b z := DFunLike.congr_fun hB z
    rw [map_sub, map_sub, cm _ (by rw [map_add, smul_add, fix]),
      cm _ (by rw [map_add, map_smul, dd, smul_add, smul_comm s, fix, ← map_smul, fix]),
      p, p, q]
    exact qh
  have Y : d = J (u + u ⋆ h - d ⋆ d) := by
    apply unit_inj hj
    exact qd.trans (DFunLike.congr_fun hJ _).symm
  refine ⟨A, B, J, hn, X, Y, column_normalization A B J _ ?_ u h d X Y ?_⟩
  · intro i
    refine ⟨_, (hn i).1, (hn i).2.1, ?_⟩
    rw [(hn i).2.2]
    split
    next e => simp [e]
    next => rfl
  · simpa using nz ht 0

/-- At either sign of the indicial root, the gap variable is independent
of the translated input. -/
def MovingColumn (s : ℂ) (H D : ℂ × Bidisk → Bidisk) : Prop :=
  AnalyticAt ℂ H (s, 0) ∧ AnalyticAt ℂ D (s, 0) ∧ H (s, 0) = 0 ∧ D (s, 0) = 0 ∧
    ∀ᶠ p in 𝓝 (s, (0 : Bidisk)), ColumnAt p.1 p.2 (H p) (D p) ∧
      (reflectY p.2 = p.2 → reflectY (H p) = H p ∧ reflectY (D p) = D p)

theorem moving_gap {C μ : ℝ} (lo : 327 / 100 ≤ C) (hi : C ≤ 105 / 32)
    (hm : μ ^ 2 = 6 + (C - 4) ^ 2 / 64) :
    ∃ H D, MovingColumn (↑(2 * μ : ℝ)) H D := by
  let s : ℂ := ↑(2 * μ : ℝ)
  have hs : Gap s := neutral_gap lo hi hm (by norm_num [s])
  obtain ⟨a, b, j, act, H, D, hH, hD, h₀, d₀, recov, sol⟩ := bidisk_columns s hs
  have br : ColumnBranch s H D := ⟨a, b, j, act, hH, hD, h₀, d₀, recov, sol⟩
  let x : ℂ × Bidisk := (s, 0)
  let δ := fun p : ℂ × Bidisk => (p.1 - s) / 2
  let U := fun p : ℂ × Bidisk => p.2 + (s * δ p + δ p ^ 2) • e₀
  have d : AnalyticAt ℂ δ x := (analyticAt_fst.sub analyticAt_const).div
    analyticAt_const (by norm_num)
  have du : AnalyticAt ℂ U x := analyticAt_snd.add
    (((analyticAt_const.mul d).add (d.pow 2)).smul analyticAt_const)
  have z : U x = 0 := by simp [U, δ, x]
  have hU : Tendsto U (𝓝 x) (𝓝 0) := z ▸ du.continuousAt.tendsto
  have unit (B : BidiskOp) : ∀ᶠ p in 𝓝 x, IsUnit (1 + (2 * δ p) • B : BidiskOp) := by
    have h : AnalyticAt ℂ (fun p => (1 + (2 * δ p) • B : BidiskOp)) x :=
      analyticAt_const.add ((analyticAt_const.mul d).smul analyticAt_const)
    exact h.continuousAt.eventually (Units.isOpen.eventually_mem (by
      change IsUnit (1 + (2 * δ x) • B : BidiskOp)
      have he : (0 : ℂ) • B = (0 : BidiskOp) := by
        apply ContinuousLinearMap.ext
        intro v
        rw [smul_apply, zero_smul]
        rfl
      rw [show 2 * δ x = 0 by simp [δ, x], he, add_zero]
      exact isUnit_one))
  have hn : ∀ᶠ p in 𝓝 x, Gap p.1 := by
    have hf : Continuous (fun p : ℂ × Bidisk => ‖p.1 - s‖) := by fun_prop
    have hl : ∀ᶠ p in 𝓝 x, ‖p.1 - s‖ < 4 / 100 :=
      hf.continuousAt.eventually (gt_mem_nhds (by norm_num [x]))
    filter_upwards [hl] with p hp using neutral_gap lo hi hm hp.le
  refine ⟨fun p => H (U p), fun p => D (U p) - δ p • e₀, ?_, ?_, ?_, ?_, ?_⟩
  · exact (show AnalyticAt ℂ H (U x) by rw [z]; exact hH).fun_comp du
  · exact ((show AnalyticAt ℂ D (U x) by rw [z]; exact hD).fun_comp du).sub
      (d.smul analyticAt_const)
  · exact (congrArg H z).trans h₀
  · change D (U x) - δ x • e₀ = 0
    simp [z, d₀, δ, x]
  filter_upwards [hU.eventually sol, hU.eventually (reflect_branch br), unit b, unit j, hn]
    with p hp hr hb hj ht
  constructor
  · have e : s + 2 * δ p = p.1 := by unfold δ; ring
    rw [← e] at ht ⊢
    obtain ⟨hh, hd, hz, hf⟩ := hp
    apply transport hs ht act hb hj
    · simp only [sub_add_cancel]
      exact hh
    · simp only [sub_add_cancel]
      exact hd
    · exact hz
    · rw [sub_add_cancel]
      exact hf
  · intro he
    have rz : reflectY e₀ = e₀ := by
      ext i
      rw [reflect_mode]
      by_cases h : i = (0, 0)
      · simp [h]
      simp [monomial, Pi.single_eq_of_ne h]
    have eq : reflectY (U p) = U p := by simp [U, he, rz]
    rw [eq] at hr
    exact ⟨hr.1.symm, by rw [map_sub, map_smul, rz, ← hr.2]⟩

/-- Parameters are the gap, the closure and scale, and the two
coordinates of the unit bidisk. -/
abbrev ColumnPoint := ℂ × ClosureScale × (ℂ × ℂ)

def columnValue (u : ClosureScale → Bidisk) (F : ℂ × Bidisk → Bidisk)
    (p : ColumnPoint) : ℂ := readSeries p.2.2 (F (p.1, u p.2.1))

def JointValue (C s : ℂ) (u : ClosureScale → Bidisk) (F : ℂ × Bidisk → Bidisk) : Prop :=
  let x : ColumnPoint := (s, (C, 0), 0)
  AnalyticAt ℂ (columnValue u F) x ∧
    ∀ᶠ p in 𝓝 x, HasSum (fun i : ℕ × ℕ =>
      F (p.1, u p.2.1) i * (p.2.2.1 ^ i.1 * p.2.2.2 ^ i.2)) (columnValue u F p)

private theorem joint {C s : ℂ} {u : ClosureScale → Bidisk} {F : ℂ × Bidisk → Bidisk}
    (hu : AnalyticAt ℂ u (C, 0)) (hz : u (C, 0) = 0)
    (hf : AnalyticAt ℂ F (s, 0)) : JointValue C s u F := by
  let x : ColumnPoint := (s, (C, 0), 0)
  have hp : AnalyticAt ℂ (fun p : ColumnPoint => p.2.1) x :=
    analyticAt_fst.comp analyticAt_snd
  have he : AnalyticAt ℂ (fun p : ColumnPoint => p.2.2) x :=
    analyticAt_snd.comp analyticAt_snd
  have hi : AnalyticAt ℂ (fun p : ColumnPoint => (p.1, u p.2.1)) x :=
    analyticAt_fst.prod (hu.fun_comp (f := fun p : ColumnPoint => p.2.1) hp)
  have hr : AnalyticAt ℂ (fun p : ColumnPoint => readSeries p.2.2) x :=
    read_analytic.fun_comp (f := fun p : ColumnPoint => p.2.2) he
  have hF : AnalyticAt ℂ F (x.1, u x.2.1) := by simpa [x, hz]
  have hg := hF.fun_comp (f := fun p : ColumnPoint => (p.1, u p.2.1)) hi
  let app : Bidisk →L[ℂ] (Bidisk →L[ℂ] ℂ) →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ
  refine ⟨(app.analyticAt_bilinear _).comp (hg.prod hr), ?_⟩
  filter_upwards [he.continuousAt.tendsto.eventually read_sum] with p h using h _

private theorem reflect_input {u : Bidisk} {t y z : ℂ}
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

/-- Both signs use the same even coefficient family. The complex gap,
closure, scale and evaluation coordinates vary independently. -/
theorem joint_columns {C μ : ℝ} (lo : 327 / 100 ≤ C) (hi : C ≤ 105 / 32)
    (hm : μ ^ 2 = 6 + (C - 4) ^ 2 / 64) :
    ∃ u : ClosureScale → Bidisk, AnalyticAt ℂ u (C, 0) ∧ u (C, 0) = 0 ∧
      Tendsto u (𝓝 (C, (0 : ℂ))) (𝓝 0) ∧
      (∀ᶠ p : ClosureScale in 𝓝 (C, 0), reflectY (u p) = u p ∧ u p (0, 0) = 0 ∧
        ∀ t y : ℂ, ‖t‖ ≤ 1 → ‖y‖ ≤ 1 →
          HasSum (fun i : ℕ × ℕ => u p i * (t ^ i.1 * y ^ i.2))
            (translatedTail p.1 (physicalShift p.1) (p.2 * t) (p.2 * y))) ∧
      ∀ m : ℝ, m = μ ∨ m = -μ →
        let s := ((2 * m : ℝ) : ℂ)
        ∃ H D, MovingColumn s H D ∧ JointValue C s u H ∧ JointValue C s u D ∧
          ∀ᶠ p : ℂ × ClosureScale in 𝓝 (s, (C, 0)),
            ColumnAt p.1 (u p.2) (H (p.1, u p.2)) (D (p.1, u p.2)) ∧
            reflectY (H (p.1, u p.2)) = H (p.1, u p.2) ∧
            reflectY (D (p.1, u p.2)) = D (p.1, u p.2) := by
  have hb := real_base_ne_zero C
  obtain ⟨v, hv, hz, _, he⟩ := physical_coefficients hb
  let u := fun p => evenPart (v p)
  have hu : AnalyticAt ℂ u (C, 0) :=
    (analyticAt_const (v := (1 / 2 : ℂ))).smul (hv.add ((reflectY.analyticAt _).comp hv))
  have z : u (C, 0) = 0 := by simp [u, hz, evenPart]
  have lim : Tendsto u (𝓝 (C, (0 : ℂ))) (𝓝 0) := z ▸ hu.continuousAt.tendsto
  refine ⟨u, hu, z, lim, ?_, ?_⟩
  · filter_upwards [he] with p hp
    have ev (t y : ℂ) (ht : ‖t‖ ≤ 1) (hy : ‖y‖ ≤ 1) :=
      reflect_input (hp t y ht hy) (by
        simpa only [mul_neg, translated_even] using hp t (-y) ht (by simpa))
    refine ⟨even_fixed _, ?_, ev⟩
    have h := ev 0 0 (by simp) (by simp)
    simp only [mul_zero, translated_origin] at h
    change evenPart (v p) (0, 0) = 0
    rw [← h.tsum_eq, tsum_eq_single (0, 0)]
    · simp
    · rintro ⟨i, j⟩ hij
      by_cases hi : i = 0
      · have hj : j ≠ 0 := by rintro rfl; exact hij (by simp [hi])
        simp [zero_pow hj]
      simp [zero_pow hi]
  intro m h
  have hμ : m ^ 2 = 6 + (C - 4) ^ 2 / 64 := by
    rcases h with rfl | rfl <;> simpa using hm
  obtain ⟨H, D, hM⟩ := moving_gap lo hi hμ
  let s := ((2 * m : ℝ) : ℂ)
  refine ⟨H, D, hM, joint hu z hM.1, joint hu z hM.2.1, ?_⟩
  have hlim : Tendsto (fun p : ℂ × ClosureScale => (p.1, u p.2))
      (𝓝 (s, (C, 0))) (𝓝 (s, 0)) :=
    (continuous_fst.tendsto (s, ((C : ℂ), (0 : ℂ)))).prodMk_nhds
      (lim.comp (continuous_snd.tendsto (s, ((C : ℂ), (0 : ℂ)))))
  filter_upwards [hlim.eventually hM.2.2.2.2] with p hp
  exact ⟨hp.1, hp.2 (even_fixed _)⟩

end

end GororobaMath.Cataldo
