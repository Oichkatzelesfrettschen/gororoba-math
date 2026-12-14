/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.IsotropicIntersection
public import GororobaMath.CayleyDickson.MaximalHalves

/-!
# Reduction of BDI Proposition 15.6 to levels four and five

Classified j concerns level j + 2. Rigid j concerns level j + 1.
The induction advances both statements together.
-/

@[expose] public section

namespace CayleyDickson.Tower
namespace ComplexAxis

open Module

variable {j : ℕ}

/-- Equality in the annihilator bound for a nonzero operand. -/
def Maximal {k : ℕ} (a : Tower ℝ k) : Prop :=
  a ≠ 0 ∧ finrank ℝ (ann a) + 4 * k = 2 ^ k + 4

def Classified (j : ℕ) : Prop :=
  ∀ x : Tower ℝ (j + 2), Maximal x →
    ∃ (a : Tower ℝ (j + 1)) (s : Bool), Maximal a ∧ x = branch s a

def Rigid (j : ℕ) : Prop :=
  ∀ a b : Tower ℝ (j + 1), Maximal a → Maximal b → ann a ≤ ann b →
    ∃ r s : ℝ, b = cs r s * a

theorem Maximal.pure {a : Tower ℝ (j + 1)} (h : Maximal a) (hj : 3 ≤ j) :
    dot _ a 1 = 0 ∧ dot _ a (I j) = 0 := by
  have hp : 4 * (j + 1) < 2 ^ (j + 1) + 4 := by
    clear h a
    induction j, hj using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      rw [pow_succ 2 (n + 1)]
      omega
  have hn : 0 < finrank ℝ (ann a) := by have := h.2; omega
  have := Module.nontrivial_of_finrank_pos hn
  obtain ⟨y, hy⟩ := exists_ne (0 : ann a)
  exact dot_one_eq_zero_and_dot_mk_zero_one_of_mul_eq_zero
    (fun t : ℝ => mul_self_nonneg t) (show a * y.1 = 0 from y.2)
    (fun e => hy (Subtype.ext e))

theorem Maximal.split {a b : Tower ℝ (j + 1)} (h : Maximal (mk a b)) (hj : 2 ≤ j) :
    Maximal a ∧ Maximal b ∧ finrank ℝ (ann a) ≤
      finrank ℝ (↥(ann a ⊓ ann b : Submodule ℝ (Tower ℝ (j + 1)))) + 2 := by
  obtain ⟨ha, hb, ea, eb, d, hd, e⟩ :=
    maximal_annihilator_halves (by omega) h.1 h.2
  refine ⟨⟨ha, ea⟩, ⟨hb, eb⟩, ?_⟩
  unfold ann
  omega

theorem rigid_of_classified (hj : 3 ≤ j) (cl : Classified j) : Rigid (j + 1) := by
  intro x y hx hy h
  obtain ⟨a, s, ha, rfl⟩ := cl x hx
  obtain ⟨b, t, hb, rfl⟩ := cl y hy
  obtain ⟨ha1, hai⟩ := ha.pure hj
  obtain ⟨hb1, hbi⟩ := hb.pure hj
  have hu := opposite_graph_bound (by omega) ha.1 hb.1 ha1 hb1 hai hbi
  have hv := opposite_graph_bound (by omega) hb.1 ha.1 hb1 ha1 hbi hai
  dsimp only at hu hv
  have hs : s = t := by
    have da := ha.2
    have db := hb.2
    have dx := hx.2
    rw [pow_succ 2 (j + 1)] at dx
    cases s <;> cases t
    · rfl
    · rw [inf_comm] at hv
      change finrank ℝ (↥(ann (branch false a) ⊓ ann (branch true b) :
        Submodule ℝ (Tower ℝ (j + 1 + 1)))) ≤ finrank ℝ (ann b) + finrank ℝ (ann a) at hv
      rw [inf_eq_left.mpr h] at hv
      linarith only [hv, dx, da, db, hj]
    · change finrank ℝ (↥(ann (branch true a) ⊓ ann (branch false b) :
        Submodule ℝ (Tower ℝ (j + 1 + 1)))) ≤ finrank ℝ (ann a) + finrank ℝ (ann b) at hu
      rw [inf_eq_left.mpr h] at hu
      linarith only [hu, dx, da, db, hj]
    · rfl
  subst t
  obtain ⟨r, u, rfl⟩ :=
    (branch_le_iff (by omega) ha.1 hb.1 ha1 hai hb1 hbi s).mp h
  exact ⟨r, _, branch_mul ha1 hai s r u⟩

/-- An induction step with the lower rigidity input made explicit. -/
theorem classify_step (hj : 3 ≤ j) (cl : Classified j) (rig : Rigid j) :
    Classified (j + 1) := by
  intro x hx
  obtain ⟨u, v, rfl⟩ : ∃ u v : Tower ℝ (j + 2), x = mk u v := ⟨_, _, rfl⟩
  obtain ⟨hu, hv, loss⟩ := Maximal.split (j := j + 1) hx (by omega)
  obtain ⟨a, s, ha, rfl⟩ := cl u hu
  obtain ⟨b, t, hb, rfl⟩ := cl v hv
  obtain ⟨ha1, hai⟩ := ha.pure hj
  obtain ⟨hb1, hbi⟩ := hb.pure hj
  have hs : s = t := by
    cases s <;> cases t
    · rfl
    · exact False.elim ((ne_of_lt
        (opposite_annihilator_strict (by omega) hb.1 ha.1 hb1 ha1 hbi hai).2) hx.2)
    · exact False.elim ((ne_of_lt
        (opposite_annihilator_strict (by omega) ha.1 hb.1 ha1 hb1 hai hbi).1) hx.2)
    · rfl
  subst t
  have prop : ∃ r u : ℝ, b = cs r u * a := by
    rcases small_loss_signed (by omega) ha.1 hb.1 ha1 hai hb1 hbi s loss with h | h
    · exact rig a b ha hb h
    · exact h
  have prop' : ∃ r u : ℝ, branch s b = cs r u * branch s a := by
    obtain ⟨r, u, rfl⟩ := prop
    exact ⟨r, _, branch_mul ha1 hai s r u⟩
  obtain ⟨hu1, hui⟩ := Maximal.pure (j := j + 1) hu (by omega)
  rcases maximal_proportional (j := j + 1) (by omega) hu.1 hu1 hui prop' hx.2 with h | h
  · exact ⟨_, true, hu, by rw [h]; rfl⟩
  · exact ⟨_, false, hu, by rw [h]; rfl⟩

/-- The tower recursion reduces to classification at level five and
rigidity at level four. Higher rigidity follows from classification. -/
theorem classify_from_five (base : Classified 3) (four : Rigid 3) (hj : 3 ≤ j) :
    Classified j ∧ Rigid j := by
  induction j, hj using Nat.le_induction with
  | base => exact ⟨base, four⟩
  | succ n hn ih =>
    exact ⟨classify_step hn ih.1 ih.2, rigid_of_classified hn ih.1⟩

end ComplexAxis
end CayleyDickson.Tower
