/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GramHalves
public import GororobaMath.CayleyDickson.AssociatorSpace

/-!
# Second projection of a maximal kernel

Combine the second coordinate y with c b for c in the kernel of a.
The two terms are orthogonal. If b is perpendicular to that kernel,
both terms are pure, leaving one additional dimension for the real axis.
-/

@[expose] public section
namespace CayleyDickson.Tower.GramExtremum
open Module

variable {k : ℕ} {a b : Tower ℝ k}

private theorem separate (ha : star a = -a) (hb : star b = -b) (hx : mk a b ≠ 0)
    {c x y : Tower ℝ k} (hc : a * c = 0) (h : mk a b * mk x y = 0)
    (he : c * b + y = 0) : b * c = 0 ∧ y = 0 := by
  have hs := fun t : ℝ => mul_self_nonneg t
  have hy := star_eq_neg_of_re_eq_zero (re_snd_eq_zero_of_mk_mul_mk hs hx h)
  rw [mk_mul_mk, zero_eq_mk, mk_inj, hy, neg_mul, sub_neg_eq_add] at h
  have hz := congrArg (fun z => dot k z c) h.1
  change dot k (a * x + y * b) c = dot k 0 c at hz
  rw [dot_add_left, dot_mul_left_of_star_eq_neg ha, hc, dot_zero_right,
    dot_mul_right_of_star_eq_neg hb, dot_zero_left, eq_neg_of_add_eq_zero_left he,
    dot_neg_right, neg_neg, neg_zero, zero_add] at hz
  have h0 : y = 0 := by
    by_contra hn
    exact dot_self_ne_zero hs hn hz
  rw [h0, add_zero] at he
  exact ⟨mul_eq_zero_rev hs he, h0⟩

theorem projection_rank (ha : star a = -a) (hb : star b = -b) (hx : mk a b ≠ 0)
    (ho : ∀ c, a * c = 0 → dot k c b = 0) :
    finrank ℝ (LinearMap.ker (mulLeft ℝ k a)) +
      finrank ℝ (LinearMap.ker (mulLeft ℝ (k + 1) (mk a b))) + 1 ≤
    2 ^ k + 2 * finrank ℝ (↥(LinearMap.ker (mulLeft ℝ k a) ⊓
      LinearMap.ker (mulLeft ℝ k b))) := by
  let A := LinearMap.ker (mulLeft ℝ k a)
  let N := LinearMap.ker (mulLeft ℝ (k + 1) (mk a b))
  let S := A ⊓ LinearMap.ker (mulLeft ℝ k b)
  let f : A × N →ₗ[ℝ] Tower ℝ k :=
    (mulRight ℝ k b ∘ₗ A.subtype).coprod (imHalf ℝ k ∘ₗ N.subtype)
  have hs := fun t : ℝ => mul_self_nonneg t
  have hr : LinearMap.range f ≠ ⊤ := by
    intro h
    obtain ⟨⟨c,z⟩,he⟩ := (show (1 : Tower ℝ k) ∈ LinearMap.range f by rw [h]; trivial)
    have hy := re_snd_eq_zero_of_mk_mul_mk hs hx
      (show mk a b * mk (reHalf ℝ k z.val) (imHalf ℝ k z.val) = 0 from z.property)
    change c.val * b + imHalf ℝ k z.val = 1 at he
    let _ : Nontrivial (Tower ℝ k) :=
      Module.nontrivial_of_finrank_pos (by rw [finrank_eq]; positivity)
    apply dot_self_ne_zero hs (one_ne_zero : (1 : Tower ℝ k) ≠ 0)
    calc
      dot k 1 1 = dot k (c.val * b + imHalf ℝ k z.val) 1 := by rw [he]
      _ = 0 := by
        rw [dot_add_left, dot_mul_right_of_star_eq_neg hb, one_mul, ho _ c.property,
          dot_one_right, hy, neg_zero, zero_add]
  have split (z : LinearMap.ker f) :
      b * z.val.1.val = 0 ∧ imHalf ℝ k z.val.2.val = 0 :=
    separate ha hb hx (x := reHalf ℝ k z.val.2.val) z.val.1.property z.val.2.property z.property
  let g : LinearMap.ker f →ₗ[ℝ] S × S :=
    { toFun := fun z =>
        (⟨z.val.1.val, z.val.1.property, (split z).1⟩,
         ⟨reHalf ℝ k z.val.2.val, by
           have hz : mk a b * z.val.2.val = 0 := z.val.2.property
           rw [eq_mk_zero_of_imHalf_eq_zero (split z).2] at hz
           exact mul_eq_zero_of_mk_mul_mk_zero hs hx hz⟩)
      map_add' := by intros; exact Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
      map_smul' := by intros; exact Prod.ext (Subtype.ext rfl) (Subtype.ext rfl) }
  have hg : Function.Injective g := by
    intro z w e
    have h : reHalf ℝ k z.val.2.val = reHalf ℝ k w.val.2.val :=
      congrArg Subtype.val (congrArg Prod.snd e)
    have hc : z.val.1.val = w.val.1.val := congrArg (fun p : S × S => p.1.val) e
    refine Subtype.ext (Prod.ext (Subtype.ext hc)
      (Subtype.ext ?_))
    rw [eq_mk_zero_of_imHalf_eq_zero (split z).2, eq_mk_zero_of_imHalf_eq_zero (split w).2, h]
  have h₁ := LinearMap.finrank_le_finrank_of_injective hg
  have h₂ := LinearMap.finrank_range_add_finrank_ker f
  have h₃ := Submodule.finrank_lt hr
  rw [Module.finrank_prod] at h₁ h₂
  rw [finrank_eq] at h₃
  change finrank ℝ A + finrank ℝ N + 1 ≤ 2 ^ k + 2 * finrank ℝ S
  omega

private theorem rank_arithmetic (d n r s p : ℕ) (hd : Even d) (hs : Even s)
    (ha : r + (12 + 4 * n) = d) (hp : p + (12 + 4 * (n + 1)) = d * 2)
    (hr : r + p + 1 ≤ d + 2 * s) : r ≤ s := by
  obtain ⟨_,hd⟩ := hd
  obtain ⟨_,hs⟩ := hs
  omega

set_option maxHeartbeats 600000 in
-- Comparing the child kernels at equivalent tower indices exhausts 200000 heartbeats.
theorem equal_kernels {n : ℕ} {u v : Tower ℝ (n + 4)} (hx : mk u v ≠ 0)
    (h : MaxKernel (n + 1) (mk u v)) (ho : ∀ c, u * c = 0 → dot _ c v = 0) :
    LinearMap.ker (mulLeft ℝ (n + 4) u) = LinearMap.ker (mulLeft ℝ (n + 4) v) := by
  obtain ⟨hu,hv,ha,hb,_⟩ := halves hx h
  have h₁ := (pure_halves hu ha).1
  have h₂ := (pure_halves hv hb).1
  rw [dot_one_right] at h₁ h₂
  have bound := projection_rank (star_eq_neg_of_re_eq_zero h₁)
    (star_eq_neg_of_re_eq_zero h₂) hx ho
  have hp := even_finrank_ker_mulLeft_inf (fun x : ℝ => mul_self_nonneg x) u v
  have hd : Even (2 ^ (n + 4) : ℕ) := by
    rw [pow_succ, Nat.mul_two]
    exact ⟨_, rfl⟩
  unfold MaxKernel at h ha hb
  rw [pow_succ] at h
  have le := rank_arithmetic _ _ _ _ _ hd hp ha h bound
  have eq := Submodule.eq_of_le_of_finrank_eq inf_le_left
    (le_antisymm (Submodule.finrank_mono inf_le_left) le)
  exact Submodule.eq_of_le_of_finrank_eq (inf_eq_left.mp eq)
    (Nat.add_right_cancel (ha.trans hb.symm))

end CayleyDickson.Tower.GramExtremum
