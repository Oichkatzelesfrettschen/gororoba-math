/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.DihedralAction

/-!
# Descent through one real doubling

A diagonal lift preserves the lower subalgebra and fixes the new unit.
The converse uses the expansion of a pair as a sum of two lower terms,
with the new unit on the right of the second term.
-/

@[expose] public section
noncomputable section
namespace CayleyDickson.Tower.Symmetry

variable {k : ℕ}

def PreservesLower (f : GroupAt (k + 1)) : Prop :=
  ∀ x : Tower ℝ k, ∃ y, f (mk x 0) = mk y 0

theorem diagonal_iff (f : automorphisms (k + 1)) :
    (∃ g : automorphisms k, f.val = diagonal g) ↔
      PreservesLower f.val ∧ f.val (mk 0 1) = mk 0 1 := by
  constructor
  · rintro ⟨g, e⟩
    rw [e]
    refine ⟨fun x => ⟨g.val x, ?_⟩, ?_⟩ <;>
      simp only [diagonal_mk, _root_.map_zero, preserves_one]
  rintro ⟨hl, hu⟩
  choose u h using hl
  have inj : Function.Injective (fun x : Tower ℝ k => mk x 0) :=
    fun _ _ e => (mk_inj.mp e).1
  let l : Tower ℝ k →ₗ[ℝ] Tower ℝ k :=
    { toFun := u
      map_add' := by
        intro x y
        apply inj
        simpa only [add_mk, add_zero, h] using _root_.map_add f.val (mk x 0) (mk y 0)
      map_smul' := by
        intro t x
        apply inj
        change mk (u (t • x)) 0 = mk (t • u x) 0
        simpa only [smul_mk, smul_zero, h] using _root_.map_smul f.val t (mk x 0) }
  have il : Function.Injective l := by
    intro x y e
    apply inj
    apply f.val.injective
    rw [h, h, show u x = u y from e]
  let g := LinearEquiv.ofBijective l
    ⟨il, (LinearMap.injective_iff_surjective (f := l)).mp il⟩
  have gm : g ∈ automorphisms k := by
    intro x y
    change u (x * y) = u x * u y
    apply inj
    have t := f.property (mk x 0) (mk y 0)
    rw [h, h] at t
    simpa only [mk_mul_mk, mul_zero, zero_mul, sub_zero, add_zero, h] using t
  refine ⟨⟨g, gm⟩, ?_⟩
  ext ⟨x,y⟩
  change f.val (mk x y) = mk (u x) (u y)
  have split (a b : Tower ℝ k) : mk a b = mk a 0 + mk b 0 * mk 0 1 := by
    simp [mk_mul_mk, add_mk]
  rw [split x y, _root_.map_add, f.property (mk y 0) _, h, h, hu, ← split]

theorem rotation_unit (k : ℕ) :
    rotation k (mk 0 1) = mk 0 1 := by
  change (2 : ℝ)⁻¹ • orderThree (Real.sqrt 3) (mk (0 : Tower ℝ k) 1) = mk 0 1
  simp only [orderThree_mk, re_zero, re_one, mul_zero, mul_one, zero_smul, smul_zero,
    sub_zero, add_zero, zero_add, sub_self, smul_mk, mk_inj]
  constructor
  · trivial
  · module

theorem rotation_mixes (k : ℕ) : ¬PreservesLower (rotation (k + 1)) := by
  intro h
  obtain ⟨y, hy⟩ := h (mk 0 1)
  change (2 : ℝ)⁻¹ • orderThree (Real.sqrt 3) (mk (mk (0 : Tower ℝ k) 1) 0) =
    mk y 0 at hy
  simp only [orderThree_mk, re_mk, re_zero, mul_zero, zero_smul, zero_sub, smul_zero,
    add_zero, sub_zero, sub_self, smul_mk, smul_neg, mk_inj, neg_eq_zero] at hy
  have z := (mk_inj.mp (show mk (0 : Tower ℝ k) ((2 : ℝ)⁻¹ • Real.sqrt 3 • (1 : Tower ℝ k))
    = mk 0 0 from hy.2)).2
  have t := congrArg (re k) z
  simp [re_smul, re_one, re_zero] at t

def symmetry (k : ℕ) (g : DihedralGroup 3) : automorphisms (k + 2) :=
  ⟨action k g, action_mul k g⟩

theorem product_range (f : automorphisms (k + 2)) :
    f ∈ Set.range (product k) ↔ ∃ g : DihedralGroup 3,
      PreservesLower (f * (symmetry k g)⁻¹).val ∧
        (f * (symmetry k g)⁻¹).val (mk 0 1) = mk 0 1 := by
  constructor
  · rintro ⟨⟨u,g⟩, rfl⟩
    refine ⟨g, (diagonal_iff _).mp ⟨u, ?_⟩⟩
    change diagonal u * action k g * (action k g)⁻¹ = diagonal u
    rw [mul_inv_cancel_right]
  rintro ⟨g, hg⟩
  obtain ⟨u, hu⟩ := (diagonal_iff _).mpr hg
  refine ⟨(u,g), Subtype.ext ?_⟩
  change diagonal u * action k g = f.val
  rw [← hu]
  exact inv_mul_cancel_right f.val (action k g)

theorem unit_insufficient (k : ℕ) :
    ∃ f : automorphisms (k + 2), f.val (mk 0 1) = mk 0 1 ∧
      ¬∃ g : automorphisms (k + 1), f.val = diagonal g := by
  let f : automorphisms (k + 2) := ⟨rotation (k + 1), rotation_mul⟩
  exact ⟨f, rotation_unit _, fun h => rotation_mixes k ((diagonal_iff f).mp h).1⟩

end CayleyDickson.Tower.Symmetry
