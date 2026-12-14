/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.ComplexAxis
public import GororobaMath.CayleyDickson.ComplexPairKernel
public import GororobaMath.CayleyDickson.CommonKernelParity

/-!
# Common graph parameters and BDI Lemma 15.5
-/

@[expose] public section

namespace CayleyDickson.Tower
namespace ComplexAxis

open Module

variable {j : ℕ}

def orthogonal (a : Tower ℝ (j + 1)) : Submodule ℝ (Tower ℝ (j + 1)) where
  carrier := {x | Perp a x}
  add_mem' := by
    intro x y hx hy
    change Perp a x at hx
    change Perp a y at hy
    change Perp a (x + y)
    simp [Perp, dot_add_left, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2,
      hy.1, hy.2.1, hy.2.2.1, hy.2.2.2]
  zero_mem' := by
    change Perp a 0
    simp [Perp, dot_zero_left]
  smul_mem' := by
    intro r x hx
    change Perp a x at hx
    change Perp a (r • x)
    simp [Perp, dot_smul_left, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2]

noncomputable abbrev ann {k : ℕ} (x : Tower ℝ k) := LinearMap.ker (mulLeft ℝ k x)

noncomputable def graph (X Y : Submodule ℝ (Tower ℝ (j + 1))) :
    X × Y →ₗ[ℝ] Tower ℝ (j + 2) :=
  (CayleyDickson.linearEquivProd (Tower ℝ (j + 1)) ℝ).symm.toLinearMap ∘ₗ
    LinearMap.prod (X.subtype ∘ₗ LinearMap.fst ℝ X Y + Y.subtype ∘ₗ LinearMap.snd ℝ X Y)
      (mulLeft ℝ (j + 1) (I j) ∘ₗ
        (X.subtype ∘ₗ LinearMap.fst ℝ X Y - Y.subtype ∘ₗ LinearMap.snd ℝ X Y))

theorem graph_dim (X Y : Submodule ℝ (Tower ℝ (j + 1))) :
    finrank ℝ (LinearMap.range (graph X Y)) = finrank ℝ X + finrank ℝ Y := by
  have hi : Function.Injective (graph X Y) := by
    intro z w h
    change mk (z.1.1 + z.2.1) (I j * (z.1.1 - z.2.1)) =
      mk (w.1.1 + w.2.1) (I j * (w.1.1 - w.2.1)) at h
    obtain ⟨hx, hy⟩ := isotropic_sum_unique h
    exact Prod.ext (Subtype.ext hx) (Subtype.ext hy)
  exact (LinearMap.finrank_range_of_inj hi).trans Module.finrank_prod

theorem graph_eq {a : Tower ℝ (j + 1)} (hj : 1 ≤ j)
    (ha : a ≠ 0) (ha1 : dot _ a 1 = 0) (hai : dot _ a (I j) = 0) :
    ann (mk a (I j * a)) = LinearMap.range (graph (ann a) (orthogonal a)) := by
  apply SetLike.ext
  intro z
  change mk a (I j * a) * z = 0 ↔ _
  rw [isotropic_kernel_iff hj ha ha1 hai]
  constructor
  · rintro ⟨x, y, hx, h1, hi, hy, hu, rfl⟩
    exact ⟨(⟨x, hx⟩, ⟨y, show Perp a y from ⟨h1, hi, hy, hu⟩⟩), rfl⟩
  · rintro ⟨⟨x, y⟩, rfl⟩
    have hy : Perp a y.1 := y.2
    exact ⟨x.1, y.1, x.2, hy.1, hy.2.1, hy.2.2.1, hy.2.2.2, rfl⟩

theorem graph_inter (X Y U V : Submodule ℝ (Tower ℝ (j + 1))) :
    LinearMap.range (graph X Y) ⊓ LinearMap.range (graph U V) =
      LinearMap.range (graph (X ⊓ U) (Y ⊓ V)) := by
  apply le_antisymm
  · rintro z ⟨⟨⟨x, y⟩, rfl⟩, ⟨⟨u, v⟩, e⟩⟩
    change mk (u.1 + v.1) (I j * (u.1 - v.1)) =
      mk (x.1 + y.1) (I j * (x.1 - y.1)) at e
    obtain ⟨h, g⟩ := isotropic_sum_unique e
    exact ⟨(⟨x.1, x.2, h ▸ u.2⟩, ⟨y.1, y.2, g ▸ v.2⟩), rfl⟩
  · rintro z ⟨⟨x, y⟩, rfl⟩
    exact ⟨⟨(⟨x.1, x.2.1⟩, ⟨y.1, y.2.1⟩), rfl⟩, ⟨(⟨x.1, x.2.2⟩, ⟨y.1, y.2.2⟩), rfl⟩⟩

/-- The loss of two dimensions can occur in the lower annihilator or
the perpendicular summand. Evenness of the first loss suffices. -/
theorem small_loss {a b : Tower ℝ (j + 1)} (hj : 1 ≤ j)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (ha1 : dot _ a 1 = 0) (hai : dot _ a (I j) = 0)
    (hb1 : dot _ b 1 = 0) (hbi : dot _ b (I j) = 0)
    (loss : finrank ℝ (ann (mk a (I j * a))) ≤
      finrank ℝ (↥(ann (mk a (I j * a)) ⊓ ann (mk b (I j * b)) :
        Submodule ℝ (Tower ℝ (j + 2)))) + 2) :
    ann a ≤ ann b ∨ ∃ r s : ℝ, b = cs r s * a := by
  rw [graph_eq hj ha ha1 hai, graph_eq hj hb hb1 hbi, graph_inter,
    graph_dim, graph_dim] at loss
  have hA := Submodule.finrank_mono (show ann a ⊓ ann b ≤ ann a from inf_le_left)
  have hP := Submodule.finrank_mono
    (show orthogonal a ⊓ orthogonal b ≤ orthogonal a from inf_le_left)
  have hsq : ∀ t : ℝ, 0 ≤ t * t := fun t => mul_self_nonneg t
  have he : Even (finrank ℝ (↥(ann a ⊓ ann b : Submodule ℝ (Tower ℝ (j + 1))))) :=
    even_finrank_ker_mulLeft_inf hsq a b
  have hd : 4 ∣ finrank ℝ (ann a) := four_dvd_finrank_ker_mulLeft_of_ne_zero hj ha
  by_cases h : finrank ℝ (ann a) ≤ finrank ℝ
      (↥(ann a ⊓ ann b : Submodule ℝ (Tower ℝ (j + 1))))
  · left
    exact inf_eq_left.mp (Submodule.eq_of_le_of_finrank_le inf_le_left h)
  · right
    apply (perp_iff ha ha1 hai hb1 hbi).mp
    change orthogonal a ≤ orthogonal b
    apply inf_eq_left.mp
    apply Submodule.eq_of_le_of_finrank_le inf_le_left
    obtain ⟨m, hm⟩ := he
    omega

noncomputable def branch (positive : Bool) (a : Tower ℝ (j + 1)) : Tower ℝ (j + 2) :=
  mk a (if positive then I j * a else -(I j * a))

theorem branch_mul {a : Tower ℝ (j + 1)} (ha1 : dot _ a 1 = 0) (hai : dot _ a (I j) = 0)
    (positive : Bool) (r s : ℝ) :
    branch positive (cs r s * a) =
      cs r (if positive then s else -s) * branch positive a := by
  have hp : star a = -a := star_eq_neg_of_re_eq_zero (by rwa [← dot_one_right])
  have hi : star (I j) = -I j := by
    unfold I
    rw [star_mk, neg_mk, star_zero, neg_zero]
  have hq : star (I j * a) = -(I j * a) := by
    apply star_eq_neg_of_re_eq_zero
    rw [← dot_one_right, dot_mul_left_of_star_eq_neg hi, mul_one, hai, neg_zero]
  have hn : star (-(I j * a)) = - -(I j * a) := by rw [star_neg, hq]
  cases positive <;>
    simp only [branch, Bool.false_eq_true, ↓reduceIte, cs, add_mul, smul_mul_assoc',
      one_mul, mul_add, mul_smul_comm', I, iota_mul_mk_of_star_eq_neg hp hq,
      iota_mul_mk_of_star_eq_neg hp hn, iota_mul_iota_mul] <;>
    rw [smul_mk, smul_mk, add_mk, mk_inj] <;> constructor <;> module

theorem branch_le_iff {a b : Tower ℝ (j + 1)} (hj : 1 ≤ j)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (ha1 : dot _ a 1 = 0) (hai : dot _ a (I j) = 0)
    (hb1 : dot _ b 1 = 0) (hbi : dot _ b (I j) = 0) (positive : Bool) :
    ann (branch positive a) ≤ ann (branch positive b) ↔ ∃ r s : ℝ, b = cs r s * a := by
  cases positive
  · rw [← isotropic_le_iff hj ha hb ha1 hai hb1 hbi]
    have h (x : Tower ℝ (j + 1)) (z : Tower ℝ (j + 2)) :
        z ∈ ann (branch false x) ↔ reflect z ∈ ann (mk x (I j * x)) := by
      let w : Tower ℝ (j + 2) := reflect z
      change mk x (-(I j * x)) * z = 0 ↔ mk x (I j * x) * w = 0
      rw [mul_eq_zero_iff_reflect_mul_reflect]
      change mk x (- -(I j * x)) * w = 0 ↔ _
      rw [neg_neg]
    constructor
    · intro e z hz
      have hr : reflect (reflect z) = z := reflect_reflect (A := Tower ℝ (j + 1)) z
      rw [← hr] at hz ⊢
      exact (h b _).mp (e ((h a _).mpr hz))
    · exact fun e z hz => (h b z).mpr (e ((h a z).mp hz))
  · exact isotropic_le_iff hj ha hb ha1 hai hb1 hbi

/-- BDI Lemma 15.5. The inner doubles have a common sign. A loss
of at most two in the outer positive graphs forces proportionality
over the complex axis of the intermediate level. -/
theorem nested {p q : Tower ℝ (j + 1)} (hj : 1 ≤ j) (positive : Bool)
    (hp : p ≠ 0) (hq : q ≠ 0)
    (hp1 : dot _ p 1 = 0) (hpi : dot _ p (I j) = 0)
    (hq1 : dot _ q 1 = 0) (hqi : dot _ q (I j) = 0) :
    let a := branch positive p
    let b := branch positive q
    finrank ℝ (ann (branch true a)) ≤
      finrank ℝ (↥(ann (branch true a) ⊓ ann (branch true b) :
        Submodule ℝ (Tower ℝ (j + 3)))) + 2 →
    ∃ r s : ℝ, b = cs r s * a := by
  intro a b loss
  have pure (x : Tower ℝ (j + 1)) (hx1 : dot _ x 1 = 0) (hxi : dot _ x (I j) = 0) :
      dot _ (branch positive x) 1 = 0 ∧
      dot _ (branch positive x) (I (j + 1)) = 0 := by
    have hi : star (I j) = -I j := by
      unfold I
      rw [star_mk, neg_mk, star_zero, neg_zero]
    have h : dot _ (I j * x) 1 = 0 := by
      rw [dot_mul_left_of_star_eq_neg hi, mul_one, hxi, neg_zero]
    constructor
    · rw [one_eq_mk, branch, dot_mk, hx1, dot_zero_right, zero_add]
    · change dot _ (branch positive x) (mk (0 : Tower ℝ (j + 1)) 1) = 0
      rw [branch, dot_mk, dot_zero_right, zero_add]
      split
      · exact h
      · rw [dot_neg_left, h, neg_zero]
  have ha : a ≠ 0 := fun e => hp (congrArg (reHalf ℝ (j + 1)) e)
  have hb : b ≠ 0 := fun e => hq (congrArg (reHalf ℝ (j + 1)) e)
  obtain ⟨ha1, hai⟩ := pure p hp1 hpi
  obtain ⟨hb1, hbi⟩ := pure q hq1 hqi
  rcases small_loss (j := j + 1) (by omega) ha hb ha1 hai hb1 hbi loss with h | h
  · obtain ⟨r, s, rfl⟩ := (branch_le_iff hj hp hq hp1 hpi hq1 hqi positive).mp h
    exact ⟨r, _, branch_mul hp1 hpi positive r s⟩
  · exact h

/-- The complex balance in BDI 10.1 determines the final sign once
proportionality and maximality hold. -/
theorem maximal_proportional {a b : Tower ℝ (j + 1)} (hj : 2 ≤ j)
    (ha : a ≠ 0) (ha1 : dot _ a 1 = 0) (hai : dot _ a (I j) = 0)
    (prop : ∃ r s : ℝ, b = cs r s * a)
    (top : finrank ℝ (ann (mk a b)) + 4 * (j + 2) = 2 ^ (j + 2) + 4) :
    b = I j * a ∨ b = -(I j * a) := by
  obtain ⟨p, q, rfl⟩ : ∃ p q : Tower ℝ j, a = mk p q := ⟨_, _, rfl⟩
  rw [dot_one_right, re_mk] at ha1
  unfold I at hai
  rw [dot_mk, dot_zero_right, zero_add, dot_one_right] at hai
  obtain ⟨r, s, rfl⟩ := prop
  have e : (1 : ℝ) ^ 2 - 0 ^ 2 + (r ^ 2 - s ^ 2) = 0 ∧
      2 * (1 * 0 + r * s) = 0 := by
    by_contra! h
    have hn := finrank_ker_mk_cs (star_eq_neg_of_re_eq_zero ha1) (star_eq_neg_of_re_eq_zero hai)
      (r := 1) (s := 0) (u := r) (v := s) (or_iff_not_imp_left.mpr fun he => h (not_ne_iff.mp he))
    have hu := finrank_ker_mulLeft_add_le (by omega) _ ha
    rw [show (cs 1 0 : Tower ℝ (j + 1)) = 1 by simp [cs], one_mul] at hn
    unfold ann at top
    rw [hn, pow_succ 2 (j + 1)] at top
    omega
  have hr : r = 0 := by
    rcases mul_eq_zero.mp (show r * s = 0 by linarith [e.2]) with h | h
    · exact h
    · nlinarith [e.1]
  have hs : s = 1 ∨ s = -1 := by
    have : (s - 1) * (s + 1) = 0 := by nlinarith [e.1]
    rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> linarith
  rcases hs with h | h <;> simp [hr, h, cs, I]

/-- Reflect both operands and the common argument simultaneously. -/
theorem reflect_common {k : ℕ} (a b : Tower ℝ (k + 1)) :
    finrank ℝ (↥(ann a ⊓ ann b : Submodule ℝ (Tower ℝ (k + 1)))) =
    finrank ℝ (↥(ann (k := k + 1) (reflect a) ⊓ ann (k := k + 1) (reflect b) :
      Submodule ℝ (Tower ℝ (k + 1)))) := by
  let e : Tower ℝ (k + 1) ≃ₗ[ℝ] Tower ℝ (k + 1) :=
    { toFun := reflect
      invFun := reflect
      left_inv := reflect_reflect
      right_inv := reflect_reflect
      map_add' := reflect_add
      map_smul' := by
        intro r x
        obtain ⟨p, q, rfl⟩ : ∃ p q : Tower ℝ k, x = mk p q := ⟨_, _, rfl⟩
        change reflect (r • mk p q) = r • mk p (-q)
        rw [smul_mk, smul_mk, smul_neg]
        rfl }
  have h : (ann a ⊓ ann b).map e.toLinearMap =
      ann (e a) ⊓ ann (e b) := by
    apply SetLike.ext
    intro x
    rw [Submodule.mem_map_equiv, Submodule.mem_inf, Submodule.mem_inf]
    have H (w : Tower ℝ (k + 1)) : e.symm x ∈ ann w ↔ x ∈ ann (e w) := by
      change w * e.symm x = 0 ↔ e w * x = 0
      rw [mul_eq_zero_iff_reflect_mul_reflect]
      change e w * e (e.symm x) = 0 ↔ _
      rw [e.apply_symm_apply]
    exact and_congr (H a) (H b)
  exact (e.submoduleMap _).finrank_eq.trans (congrArg (fun S : Submodule ℝ (Tower ℝ (k + 1)) =>
    finrank ℝ S) h)

theorem small_loss_signed {a b : Tower ℝ (j + 1)} (hj : 1 ≤ j)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (ha1 : dot _ a 1 = 0) (hai : dot _ a (I j) = 0)
    (hb1 : dot _ b 1 = 0) (hbi : dot _ b (I j) = 0) (positive : Bool)
    (loss : finrank ℝ (ann (branch positive a)) ≤
      finrank ℝ (↥(ann (branch positive a) ⊓ ann (branch positive b) :
        Submodule ℝ (Tower ℝ (j + 2)))) + 2) :
    ann a ≤ ann b ∨ ∃ r s : ℝ, b = cs r s * a := by
  apply small_loss hj ha hb ha1 hai hb1 hbi
  cases positive
  · rw [reflect_common (k := j + 1), show finrank ℝ (ann (mk a (I j * a))) =
        finrank ℝ (ann (branch false a)) from finrank_ker_reflect a (I j * a)]
    exact loss
  · exact loss

end ComplexAxis
end CayleyDickson.Tower
