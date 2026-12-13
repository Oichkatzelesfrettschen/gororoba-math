/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.DerivationProfile
public import GororobaMath.CayleyDickson.AssociatorUnrestricted
public import GororobaMath.CayleyDickson.AnnihilatorSymmetry

/-!
# The ordered three-term operator

Flexibility reduces the third term to the reverse of the second.
The trace form identifies reversal of the inputs with transposition.
-/

@[expose] public section

namespace CayleyDickson.Tower.Historical

variable {k : ℕ}

theorem associator_adjoint {R : Type*} [CommRing R] [StarRing R] [TrivialStar R]
    (a b x y : Tower R k) :
    dot k (associator a b x) y = dot k x (associator b a y) := by
  have h : associator (star b) (star a) y = associator b a y := by
    rw [star_eq_smul_one_sub b, star_eq_smul_one_sub a]
    simp only [associator_sub_left, associator_sub_mid, associator_smul_left,
      associator_smul_mid, associator_one_left, associator_one_mid, smul_zero,
      sub_zero, zero_sub, neg_neg]
  conv_rhs => rw [← h]
  rw [associator, associator, dot_sub_left, dot_sub_right,
    (dot_mul_adjoint k (a * b) x y).1, star_mul,
    (dot_mul_adjoint k a (b * x) y).1, (dot_mul_adjoint k b x (star a * y)).1]

variable (a b x y : Tower ℝ k)

theorem ordered_apply :
    threeTermAt k a b x = associator a b x - associator b a x - associator b a x := by
  change _ + associator x a b = _
  simp only [associator_eq_neg_associator_rev x a b, sub_eq_add_neg]

theorem ordered_adjoint :
    dot k (threeTermAt k a b x) y = dot k x (threeTermAt k b a y) := by
  simp only [ordered_apply, dot_sub_left, dot_sub_right, associator_adjoint]

theorem ordered_difference :
    threeTermAt k a b - threeTermAt k b a = (3 : ℝ) • alternatingAt k a b := by
  apply LinearMap.ext
  intro z
  rw [LinearMap.sub_apply, ordered_apply, ordered_apply, LinearMap.smul_apply, alternating_apply]
  module

theorem ordered_polarization :
    threeTermAt k a b + threeTermAt k b a =
      threeTermAt k (a + b) (a + b) - threeTermAt k a a - threeTermAt k b b := by
  apply LinearMap.ext
  intro z
  simp only [LinearMap.add_apply, LinearMap.sub_apply, ordered_apply,
    associator_add_left, associator_add_mid]
  abel

noncomputable def orderedPart (k : ℕ) (s : ℝ) : Submodule ℝ (Module.End ℝ (Tower ℝ k)) :=
  Submodule.span ℝ (Set.range fun p : Tower ℝ k × Tower ℝ k =>
    threeTermAt k p.1 p.2 + s • threeTermAt k p.2 p.1)

private theorem part_symmetry {s : ℝ} (hs : s * s = 1)
    {T : Module.End ℝ (Tower ℝ k)} (h : T ∈ orderedPart k s) :
    dot k (T x) y = s * dot k x (T y) := by
  unfold orderedPart at h
  induction h using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨p, rfl⟩ := hz
    simp only [LinearMap.add_apply, LinearMap.smul_apply, dot_add_left, dot_add_right,
      dot_smul_left, dot_smul_right, ordered_adjoint]
    rw [mul_add, ← mul_assoc, hs, one_mul, add_comm]
  | zero => simp [dot_zero_left, dot_zero_right]
  | add f g _ _ hf hg => rw [LinearMap.add_apply, LinearMap.add_apply, dot_add_left,
      dot_add_right, hf, hg, mul_add]
  | smul r f _ hf =>
    rw [LinearMap.smul_apply, LinearMap.smul_apply, dot_smul_left, dot_smul_right, hf]
    ring

theorem parts_disjoint (k : ℕ) : Disjoint (orderedPart k 1) (orderedPart k (-1)) := by
  apply Submodule.disjoint_def.mpr
  intro T hp hm
  apply LinearMap.ext
  intro z
  change T z = 0
  apply eq_zero_of_dot_self_eq_zero (fun t => mul_self_nonneg t)
  have p := part_symmetry z (T z) (by norm_num : (1 : ℝ) * 1 = 1) hp
  have m := part_symmetry z (T z) (by norm_num : (-1 : ℝ) * -1 = 1) hm
  linarith

noncomputable def orderedSpan (k : ℕ) : Submodule ℝ (Module.End ℝ (Tower ℝ k)) :=
  Submodule.span ℝ (Set.range fun p : Tower ℝ k × Tower ℝ k =>
    threeTermAt k p.1 p.2)

private theorem part_le (k : ℕ) (s : ℝ) : orderedPart k s ≤ orderedSpan k := by
  apply Submodule.span_le.mpr
  rintro _ ⟨p, rfl⟩
  exact Submodule.add_mem _ (Submodule.subset_span ⟨p, rfl⟩)
    (Submodule.smul_mem _ s (Submodule.subset_span ⟨p.swap, rfl⟩))

theorem ordered_span_eq (k : ℕ) : orderedSpan k = orderedPart k 1 ⊔ orderedPart k (-1) := by
  apply le_antisymm _ (sup_le (part_le k 1) (part_le k (-1)))
  apply Submodule.span_le.mpr
  rintro _ ⟨p, rfl⟩
  have h (s : ℝ) : threeTermAt k p.1 p.2 + s • threeTermAt k p.2 p.1 ∈ orderedPart k s :=
    Submodule.subset_span ⟨p, rfl⟩
  apply Submodule.mem_sup.mpr
  refine ⟨_, Submodule.smul_mem _ (1 / 2 : ℝ) (h 1), _,
    Submodule.smul_mem _ (1 / 2 : ℝ) (h (-1)), ?_⟩
  module

theorem ordered_finrank (k : ℕ) :
    Module.finrank ℝ (orderedSpan k) =
      Module.finrank ℝ (orderedPart k 1) + Module.finrank ℝ (orderedPart k (-1)) := by
  rw [ordered_span_eq, ← Submodule.finrank_sup_add_finrank_inf_eq,
    (parts_disjoint k).eq_bot, finrank_bot, add_zero]

end CayleyDickson.Tower.Historical
