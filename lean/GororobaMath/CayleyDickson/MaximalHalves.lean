/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.CommonKernelParity
public import GororobaMath.CayleyDickson.ScaledPairAnnihilator

/-!
# Maximal annihilators descend to both halves

Biss, Dugger and Isaksen, arXiv:math/0511691v1, Lemma 15.1.
The common kernel has even dimension. Its codimension in either
annihilator therefore belongs to the two-element set {0, 2}.
-/

@[expose] public section

namespace CayleyDickson.Tower

open Module

private theorem axis_gap {k : ℕ} (hk : 3 ≤ k) (a : Tower ℝ k) (ha : a ≠ 0)
    {r s : ℝ} (hrs : r ^ 2 + s ^ 2 ≠ 0) :
    finrank ℝ (LinearMap.ker (mulLeft ℝ (k + 1) (mk (r • a) (s • a)))) +
      4 * (k + 1) < 2 ^ (k + 1) + 4 := by
  rw [finrank_ker_mulLeft_mk_smul (fun t => mul_self_nonneg t) a hrs, pow_succ]
  have := finrank_ker_mulLeft_add_le (by omega) a ha
  omega

/-- At levels at least four, equality in the real annihilator bound forces
both halves to be nonzero maximizers. Their common kernel loses zero or
two dimensions in either half. -/
theorem maximal_annihilator_halves {k : ℕ} (hk : 3 ≤ k) {a b : Tower ℝ k}
    (hne : mk a b ≠ 0)
    (htop : finrank ℝ (LinearMap.ker (mulLeft ℝ (k + 1) (mk a b))) +
      4 * (k + 1) = 2 ^ (k + 1) + 4) :
    a ≠ 0 ∧ b ≠ 0 ∧
    finrank ℝ (LinearMap.ker (mulLeft ℝ k a)) + 4 * k = 2 ^ k + 4 ∧
    finrank ℝ (LinearMap.ker (mulLeft ℝ k b)) + 4 * k = 2 ^ k + 4 ∧
    ∃ d : ℕ, (d = 0 ∨ d = 2) ∧
      finrank ℝ (↥(LinearMap.ker (mulLeft ℝ k a) ⊓ LinearMap.ker (mulLeft ℝ k b) :
        Submodule ℝ (Tower ℝ k))) + d + 4 * k = 2 ^ k + 4 := by
  have ha : a ≠ 0 := by
    rintro rfl
    have hb : b ≠ 0 := by rintro rfl; exact hne rfl
    have h := axis_gap hk b hb (r := 0) (s := 1) (by norm_num)
    rw [zero_smul, one_smul, htop] at h
    exact (lt_irrefl _ h)
  have hb : b ≠ 0 := by
    rintro rfl
    have h := axis_gap hk a ha (r := 1) (s := 0) (by norm_num)
    rw [one_smul, zero_smul, htop] at h
    exact (lt_irrefl _ h)
  obtain _ | j := k
  · omega
  have hsq : ∀ t : ℝ, 0 ≤ t * t := fun t => mul_self_nonneg t
  have lower := finrank_ker_mulLeft_mk_le_sub_two_add_inf hsq hne
  have parity := even_finrank_ker_mulLeft_inf hsq a b
  have left := finrank_ker_mulLeft_add_le (by omega) a ha
  have right := finrank_ker_mulLeft_add_le (by omega) b hb
  have da := four_dvd_finrank_ker_mulLeft_of_ne_zero (by omega) ha
  have db := four_dvd_finrank_ker_mulLeft_of_ne_zero (by omega) hb
  have dp : 4 ∣ 2 ^ (j + 1) := by
    have h := pow_dvd_pow (2 : ℕ) (show 2 ≤ j + 1 by omega)
    simpa using h
  let A := LinearMap.ker (mulLeft ℝ (j + 1) a)
  let B := LinearMap.ker (mulLeft ℝ (j + 1) b)
  have la := Submodule.finrank_mono (show A ⊓ B ≤ A from inf_le_left)
  have lb := Submodule.finrank_mono (show A ⊓ B ≤ B from inf_le_right)
  dsimp only [A, B] at la lb
  rw [pow_succ 2 (j + 1)] at htop
  obtain ⟨m, hm⟩ := parity
  have hp : 2 ≤ 2 ^ (j + 1) := by
    have := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega : 1 ≤ j + 1)
    simpa using this
  refine ⟨ha, hb, by omega, by omega, ?_⟩
  by_cases h : finrank ℝ (↥(LinearMap.ker (mulLeft ℝ (j + 1) a) ⊓
      LinearMap.ker (mulLeft ℝ (j + 1) b) : Submodule ℝ (Tower ℝ (j + 1)))) +
      4 * (j + 1) = 2 ^ (j + 1) + 4
  · exact ⟨0, Or.inl rfl, by omega⟩
  · exact ⟨2, Or.inr rfl, by omega⟩

/-- Reflection exchanges the graph parameters. Thus an element killed by
both signed doubles uses one parameter from each original kernel. -/
theorem opposite_graph_bound {j : ℕ} (hj : 1 ≤ j) {a b : Tower ℝ (j + 1)}
    (ha : a ≠ 0) (hb : b ≠ 0) (ha1 : dot _ a 1 = 0) (hb1 : dot _ b 1 = 0)
    (hai : dot _ a (mk (0 : Tower ℝ j) 1) = 0) (hbi : dot _ b (mk (0 : Tower ℝ j) 1) = 0) :
    let i := mk (0 : Tower ℝ j) 1
    finrank ℝ (↥(LinearMap.ker (mulLeft ℝ (j + 1 + 1) (mk a (i * a))) ⊓
      LinearMap.ker (mulLeft ℝ (j + 1 + 1) (mk b (-(i * b)))) :
        Submodule ℝ (Tower ℝ (j + 1 + 1)))) ≤
    finrank ℝ (LinearMap.ker (mulLeft ℝ (j + 1) a)) +
      finrank ℝ (LinearMap.ker (mulLeft ℝ (j + 1) b)) := by
  intro i
  let X := LinearMap.ker (mulLeft ℝ (j + 1) a)
  let Y := LinearMap.ker (mulLeft ℝ (j + 1) b)
  let Φ : X × Y →ₗ[ℝ] Tower ℝ (j + 1 + 1) :=
    (CayleyDickson.linearEquivProd (Tower ℝ (j + 1)) ℝ).symm.toLinearMap ∘ₗ
      LinearMap.prod (X.subtype ∘ₗ LinearMap.fst ℝ X Y + Y.subtype ∘ₗ LinearMap.snd ℝ X Y)
        (mulLeft ℝ (j + 1) i ∘ₗ
          (X.subtype ∘ₗ LinearMap.fst ℝ X Y - Y.subtype ∘ₗ LinearMap.snd ℝ X Y))
  refine le_trans (Submodule.finrank_mono (t := LinearMap.range Φ) ?_) ?_
  · intro z hz
    obtain ⟨x, y, hx, _, _, _, _, rfl⟩ := (isotropic_kernel_iff hj ha ha1 hai z).mp hz.1
    obtain ⟨u, v, hu, _, _, _, _, e⟩ := (isotropic_kernel_neg_iff hj hb hb1 hbi _).mp hz.2
    change mk (x + y) (-(i * (x - y))) = mk (u + v) (i * (u - v)) at e
    rw [add_comm x y, ← mul_neg, neg_sub] at e
    have hy : y = u := (isotropic_sum_unique e).1
    exact ⟨(⟨x, hx⟩, ⟨y, show b * y = 0 by rw [hy, hu]⟩), rfl⟩
  · exact (LinearMap.finrank_range_le Φ).trans_eq Module.finrank_prod

private theorem pair_round {j : ℕ} {p q : Tower ℝ (j + 1 + 1)} (hp : p ≠ 0)
    (h : finrank ℝ (↥(LinearMap.ker (mulLeft ℝ (j + 1 + 1) p) ⊓
      LinearMap.ker (mulLeft ℝ (j + 1 + 1) q) : Submodule ℝ (Tower ℝ (j + 1 + 1)))) +
        8 * (j + 1) ≤ 2 * 2 ^ (j + 1) + 8) :
    finrank ℝ (LinearMap.ker (mulLeft ℝ (j + 1 + 1 + 1) (mk p q))) + 8 * (j + 1 + 1 + 1) ≤
      2 ^ (j + 1 + 1 + 1) + 20 := by
  have hn : mk p q ≠ 0 := fun e => hp (congrArg (reHalf ℝ (j + 1 + 1)) e)
  have hu := finrank_ker_mulLeft_mk_le_sub_two_add_inf (fun t : ℝ => mul_self_nonneg t) hn
  have hd := four_dvd_finrank_ker_mulLeft_of_ne_zero (by omega : 1 ≤ j + 1 + 1) hn
  have he : 2 ≤ 2 ^ (j + 1 + 1) := by
    rw [pow_succ]
    have : 1 ≤ 2 ^ (j + 1) := Nat.one_le_two_pow
    omega
  rw [pow_succ 2 (j + 1 + 1), pow_succ 2 (j + 1)]
  rw [pow_succ 2 (j + 1)] at hu he
  omega

/-- BDI Lemma 15.2, in both orders. The common-kernel estimate gives
a constant of 22. Divisibility by four reduces it to 20. -/
theorem opposite_annihilator_bounds {j : ℕ} (hj : 1 ≤ j) {a b : Tower ℝ (j + 1)}
    (ha : a ≠ 0) (hb : b ≠ 0) (ha1 : dot _ a 1 = 0) (hb1 : dot _ b 1 = 0)
    (hai : dot _ a (mk (0 : Tower ℝ j) 1) = 0) (hbi : dot _ b (mk (0 : Tower ℝ j) 1) = 0) :
    let i := mk (0 : Tower ℝ j) 1
    let p := mk a (i * a)
    let q := mk b (-(i * b))
    finrank ℝ (LinearMap.ker (mulLeft ℝ (j + 3) (mk p q))) + 8 * (j + 3) ≤
      2 ^ (j + 3) + 20 ∧
    finrank ℝ (LinearMap.ker (mulLeft ℝ (j + 3) (mk q p))) + 8 * (j + 3) ≤
      2 ^ (j + 3) + 20 := by
  intro i p q
  have hp : p ≠ 0 := fun e => ha (congrArg (reHalf ℝ (j + 1)) e)
  have hq : q ≠ 0 := fun e => hb (congrArg (reHalf ℝ (j + 1)) e)
  have h := opposite_graph_bound hj ha hb ha1 hb1 hai hbi
  have h₁ := finrank_ker_mulLeft_add_le (by omega) a ha
  have h₂ := finrank_ker_mulLeft_add_le (by omega) b hb
  constructor
  · apply pair_round hp
    unfold p q i
    omega
  · apply pair_round hq
    rw [inf_comm]
    unfold p q i
    omega

/-- The opposite-sign estimate separates the two branches starting at
level five. At level four the two numerical bounds agree. -/
theorem opposite_annihilator_strict {j : ℕ} (hj : 2 ≤ j) {a b : Tower ℝ (j + 1)}
    (ha : a ≠ 0) (hb : b ≠ 0) (ha1 : dot _ a 1 = 0) (hb1 : dot _ b 1 = 0)
    (hai : dot _ a (mk (0 : Tower ℝ j) 1) = 0) (hbi : dot _ b (mk (0 : Tower ℝ j) 1) = 0) :
    let i := mk (0 : Tower ℝ j) 1
    let p := mk a (i * a)
    let q := mk b (-(i * b))
    finrank ℝ (LinearMap.ker (mulLeft ℝ (j + 3) (mk p q))) + 4 * (j + 3) <
      2 ^ (j + 3) + 4 ∧
    finrank ℝ (LinearMap.ker (mulLeft ℝ (j + 3) (mk q p))) + 4 * (j + 3) <
      2 ^ (j + 3) + 4 := by
  obtain ⟨hp, hq⟩ := opposite_annihilator_bounds (by omega) ha hb ha1 hb1 hai hbi
  dsimp only
  constructor <;> omega

end CayleyDickson.Tower
