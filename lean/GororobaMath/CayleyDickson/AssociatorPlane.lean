/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.QuaternionPlane
public import GororobaMath.CayleyDickson.AntiAssociator
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-!
# Associator spaces of doubled quaternionic pairs

Biss, Dugger and Isaksen, arXiv math/0511691v1, Lemmas 8.4 through
8.10. The real pair hypotheses use the local identities of QuaternionPlane.

The second coordinate satisfies a commutator equation. Testing it
against the quaternion plane forces orthogonality to that plane.
On the complement two anticommutations recover the associator.
-/

@[expose] public section

namespace CayleyDickson.Tower.QuaternionPair

variable {k : ℕ} {a b x y : Tower ℝ k}

theorem first_mem : a ∈ LinearMap.range (embed a b) :=
  ⟨e ℝ 2 1, by rw [embed_e]; rfl⟩

theorem second_mem : b ∈ LinearMap.range (embed a b) :=
  ⟨e ℝ 2 2, by rw [embed_e]; rfl⟩

theorem closed (h : QuaternionPair a b) {u v : Tower ℝ k}
    (hu : u ∈ LinearMap.range (embed a b)) (hv : v ∈ LinearMap.range (embed a b)) :
    u * v ∈ LinearMap.range (embed a b) := by
  obtain ⟨s, rfl⟩ := hu
  obtain ⟨t, rfl⟩ := hv
  exact ⟨s * t, h.embed_mul s t⟩

theorem commutator_perp (h : QuaternionPair a b) (e : y * a * b = y * b * a) :
    y ∈ perp a b := by
  have ba := mul_comm_neg_of_dot_eq_zero h.right_pure h.left_pure
    ((dot_comm k b a).trans h.orthogonal)
  have test (z : Tower ℝ k) (hz : z ∈ LinearMap.range (embed a b)) :
      dot k y (z * (a * b)) = 0 := by
    have eq := congrArg (fun w => dot k w z) e
    change dot k (y * a * b) z = dot k (y * b * a) z at eq
    rw [(dot_mul_adjoint k _ b z).2, (dot_mul_adjoint k _ a z).2,
      (dot_mul_adjoint k y a _).2, (dot_mul_adjoint k y b _).2,
      star_eq_neg_of_re_eq_zero h.left_pure, star_eq_neg_of_re_eq_zero h.right_pure,
      mul_neg, mul_neg, mul_neg, mul_neg, neg_mul, neg_mul, neg_neg, neg_neg,
      h.associative hz second_mem first_mem, h.associative hz first_mem second_mem,
      ba, mul_neg, dot_neg_right] at eq
    linarith
  intro q
  have hc := h.closed first_mem second_mem
  have hq : embed a b q ∈ LinearMap.range (embed a b) := ⟨q, rfl⟩
  have hz := test _ (h.closed hq hc)
  rw [h.associative hq hc hc, mul_self_eq_neg_smul_of_re_eq_zero h.product_pure,
    h.product_unit, one_smul, mul_neg, mul_one, dot_neg_right, neg_eq_zero] at hz
  exact hz

private theorem perp_reverse {u v : Tower ℝ k} (hu : u ∈ perp a b)
    (hv : v ∈ LinearMap.range (embed a b)) (hp : re k v = 0) :
    u * v = -(v * u) := by
  have hz : re k u = 0 := by
    rw [← dot_one_right, ← embed_one (a := a) (b := b)]
    exact hu _
  obtain ⟨q, rfl⟩ := hv
  exact mul_comm_neg_of_dot_eq_zero hz hp (hu q)

theorem commutator_iff (h : QuaternionPair a b) :
    y * a * b = y * b * a ↔ y ∈ assocSpace ℝ k a b ⊓ perp a b := by
  have aux (hy : y ∈ perp a b) :
      y * a * b = y * b * a ↔ y ∈ assocSpace ℝ k a b := by
    rw [perp_reverse hy first_mem h.left_pure, neg_mul,
      perp_reverse (h.perp_stable second_mem hy).2 first_mem h.left_pure,
      neg_inj, mem_assocSpace]
  constructor
  · intro e
    have hy := h.commutator_perp e
    exact ⟨(aux hy).mp e, hy⟩
  · exact fun hy => (aux hy.2).mpr hy.1

theorem doubled_iff (h : QuaternionPair a b) :
    Tower.mk x y ∈ assocSpace ℝ (k + 1) (Tower.mk a 0) (Tower.mk b 0) ↔
      x ∈ assocSpace ℝ k a b ∧ y ∈ assocSpace ℝ k a b ⊓ perp a b := by
  simp only [mem_assocSpace, mk_mul_mk, star_zero, zero_mul, mul_zero, add_zero,
    sub_zero, zero_add, star_eq_neg_of_re_eq_zero h.right_pure, mul_neg,
    neg_mul, mk_inj, neg_inj, h.commutator_iff]

theorem plane_le_assoc (h : QuaternionPair a b) :
    LinearMap.range (embed a b) ≤ assocSpace ℝ k a b := by
  intro z hz
  exact mem_assocSpace.mpr (h.associative first_mem hz second_mem)

noncomputable def splitEquiv (S T : Submodule ℝ (Tower ℝ k))
    (U : Submodule ℝ (Tower ℝ (k + 1)))
    (he : ∀ x y, Tower.mk x y ∈ U ↔ x ∈ S ∧ y ∈ T) :
    (S × T) ≃ₗ[ℝ] U where
  toFun p := ⟨Tower.mk p.1.val p.2.val, (he _ _).mpr ⟨p.1.property, p.2.property⟩⟩
  invFun v :=
    let t := (he (CayleyDickson.re v.val) (CayleyDickson.im v.val)).mp v.property
    (⟨CayleyDickson.re v.val, t.1⟩, ⟨CayleyDickson.im v.val, t.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem doubled_finrank (h : QuaternionPair a b) :
    Module.finrank ℝ (assocSpace ℝ (k + 1) (Tower.mk a 0) (Tower.mk b 0)) =
      2 * Module.finrank ℝ (assocSpace ℝ k a b) - 4 := by
  let H := LinearMap.range (embed a b)
  let A := assocSpace ℝ k a b
  have hd : Module.finrank ℝ H = 4 := by
    unfold H
    rw [LinearMap.finrank_range_of_inj h.injective, finrank_eq]
    decide
  have hs : H ⊔ (A ⊓ perp a b) = A := by
    unfold H A
    rw [inf_comm, ← sup_inf_assoc_of_le _ h.plane_le_assoc, h.complementary.sup_eq_top, top_inf_eq]
  have hi : H ⊓ (A ⊓ perp a b) = ⊥ :=
    (h.complementary.disjoint.mono_right inf_le_right).eq_bot
  have eq := Submodule.finrank_sup_add_finrank_inf_eq H (A ⊓ perp a b)
  rw [hs, hi, hd, finrank_bot] at eq
  rw [← (splitEquiv _ _ _ (fun _ _ => h.doubled_iff)).finrank_eq, Module.finrank_prod]
  dsimp [A] at eq
  omega

theorem anti_perp (h : QuaternionPair a b) : antiAssocSpace ℝ k a b ≤ perp a b := by
  intro u hu
  have test (z : Tower ℝ k) (hz : z ∈ LinearMap.range (embed a b)) :
      dot k u (a * (z * b)) = 0 := by
    have eq := congrArg (fun w => dot k w z) (mem_antiAssocSpace.mp hu)
    simp only [dot_add_left, dot_zero_left,
      dot_mul_left_of_star_eq_neg (star_eq_neg_of_re_eq_zero h.left_pure),
      dot_mul_right_of_star_eq_neg (star_eq_neg_of_re_eq_zero h.right_pure),
      neg_neg, h.associative first_mem hz second_mem] at eq
    linarith
  intro q
  have hq : embed a b q ∈ LinearMap.range (embed a b) := ⟨q, rfl⟩
  have ht := h.closed first_mem hq
  have hz := test _ (h.closed ht second_mem)
  rw [h.associative ht second_mem second_mem, mul_self_eq_neg_smul_of_re_eq_zero h.right_pure,
    h.right_unit, one_smul, mul_neg, mul_one, mul_neg, ← h.associative first_mem first_mem hq,
    mul_self_eq_neg_smul_of_re_eq_zero h.left_pure, h.left_unit, one_smul, neg_mul,
    one_mul, neg_neg] at hz
  exact hz

theorem anti_commutator_iff (h : QuaternionPair a b) :
    y * a * b + y * b * a = 0 ↔
      y ∈ antiAssocSpace ℝ k a b ⊔ LinearMap.range (embed a b) := by
  have hz (z : Tower ℝ k) (hz : z ∈ LinearMap.range (embed a b)) :
      z * a * b + z * b * a = 0 := by
    rw [h.associative hz first_mem second_mem, h.associative hz second_mem first_mem,
      mul_comm_neg_of_dot_eq_zero h.left_pure h.right_pure h.orthogonal, mul_neg, neg_add_cancel]
  have aux (u z : Tower ℝ k) (hu : u ∈ perp a b) (hv : z ∈ LinearMap.range (embed a b)) :
      (u + z) * a * b + (u + z) * b * a = 0 ↔ u ∈ antiAssocSpace ℝ k a b := by
    rw [add_mul, add_mul, add_mul, add_mul, add_add_add_comm, hz z hv, add_zero,
      perp_reverse hu first_mem h.left_pure, neg_mul,
      perp_reverse (h.perp_stable second_mem hu).2 first_mem h.left_pure, ← neg_add,
      neg_eq_zero, mem_antiAssocSpace]
  constructor
  · have hm : y ∈ perp a b ⊔ LinearMap.range (embed a b) := by
      rw [sup_comm, h.complementary.sup_eq_top]
      trivial
    obtain ⟨u, hu, z, hv, rfl⟩ := Submodule.mem_sup.mp hm
    exact fun e => Submodule.mem_sup.mpr ⟨u, (aux u z hu hv).mp e, z, hv, rfl⟩
  · intro e
    obtain ⟨u, hu, z, hv, rfl⟩ := Submodule.mem_sup.mp e
    exact (aux u z (h.anti_perp hu) hv).mpr hu

theorem anti_doubled_iff (h : QuaternionPair a b) :
    Tower.mk x y ∈ antiAssocSpace ℝ (k + 1) (Tower.mk a 0) (Tower.mk b 0) ↔
    x ∈ antiAssocSpace ℝ k a b ∧ y ∈ antiAssocSpace ℝ k a b ⊔ LinearMap.range (embed a b) := by
  rw [mem_antiAssocSpace, mem_antiAssocSpace, ← h.anti_commutator_iff]
  simp only [mk_mul_mk, star_zero, zero_mul, mul_zero, add_zero, sub_zero, zero_add,
    star_eq_neg_of_re_eq_zero h.right_pure, mul_neg, neg_mul]
  change Tower.mk (a * x * b + a * (x * b)) (-(y * a * b) + -(y * b * a)) = Tower.mk 0 0 ↔ _
  rw [mk_inj, ← neg_add, neg_eq_zero]

theorem anti_doubled_finrank (h : QuaternionPair a b) :
    Module.finrank ℝ (antiAssocSpace ℝ (k + 1) (Tower.mk a 0) (Tower.mk b 0)) =
      2 * Module.finrank ℝ (antiAssocSpace ℝ k a b) + 4 := by
  have hd : Module.finrank ℝ (LinearMap.range (embed a b)) = 4 := by
    rw [LinearMap.finrank_range_of_inj h.injective, finrank_eq]
    decide
  have hi := (h.complementary.disjoint.symm.mono_left h.anti_perp).eq_bot
  have eq := Submodule.finrank_sup_add_finrank_inf_eq (antiAssocSpace ℝ k a b)
    (LinearMap.range (embed a b))
  rw [hi, hd, finrank_bot] at eq
  rw [← (splitEquiv _ _ _ (fun _ _ => h.anti_doubled_iff)).finrank_eq, Module.finrank_prod]
  omega

noncomputable def firstPlane (a : Tower ℝ k) := Submodule.span ℝ ({1, a} : Set (Tower ℝ k))
noncomputable def secondPlane (a b : Tower ℝ k) := Submodule.span ℝ ({b, a * b} : Set (Tower ℝ k))

theorem plane_sum (h : QuaternionPair a b) :
    firstPlane a ⊔ secondPlane a b = LinearMap.range (embed a b) := by
  apply le_antisymm
  · refine sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ (rfl | hx)
      · exact ⟨1, embed_one⟩
      · rw [Set.mem_singleton_iff] at hx
        exact hx.symm ▸ first_mem (a := a) (b := b)
    · rintro _ (rfl | hx)
      · exact second_mem
      · rw [Set.mem_singleton_iff] at hx
        rw [hx]
        exact h.closed first_mem second_mem
  · rintro _ ⟨q,rfl⟩
    rw [← (basis ℝ 2).sum_repr q, map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [map_smul, basis_apply, embed_e]
    apply Submodule.smul_mem
    have cases4 : ∀ j : BitVec 2, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
    rcases cases4 i with rfl | rfl | rfl | rfl
    · exact le_sup_left (a := firstPlane a) (b := secondPlane a b)
        (show (1 : Tower ℝ k) ∈ firstPlane a from Submodule.subset_span (by simp))
    · exact le_sup_left (a := firstPlane a) (b := secondPlane a b)
        (show a ∈ firstPlane a from Submodule.subset_span (by simp))
    · exact le_sup_right (a := firstPlane a) (b := secondPlane a b)
        (show b ∈ secondPlane a b from Submodule.subset_span (by simp))
    · exact le_sup_right (a := firstPlane a) (b := secondPlane a b)
        (show a * b ∈ secondPlane a b from Submodule.subset_span (by simp))

theorem first_comm (hx : x ∈ firstPlane a) : a * x = x * a := by
  obtain ⟨s,t,rfl⟩ := Submodule.mem_span_pair.mp hx
  rw [mul_add, add_mul, mul_smul_comm', mul_smul_comm', smul_mul_assoc', smul_mul_assoc',
    mul_one, one_mul]

theorem second_neg (h : QuaternionPair a b) (hx : x ∈ secondPlane a b) :
    a * x = -(x * a) := by
  obtain ⟨s,t,rfl⟩ := Submodule.mem_span_pair.mp hx
  have da : dot k a (a * b) = 0 := by rw [dot_comm, dot_mul_self_left, h.right_pure, mul_zero]
  rw [mul_add, add_mul, mul_smul_comm', mul_smul_comm', smul_mul_assoc', smul_mul_assoc',
    mul_comm_neg_of_dot_eq_zero h.left_pure h.product_pure da,
    mul_comm_neg_of_dot_eq_zero h.left_pure h.right_pure h.orthogonal,
    smul_neg, smul_neg, neg_add]

private theorem first_le (h : QuaternionPair a b) :
    firstPlane a ≤ LinearMap.range (embed a b) := by rw [← h.plane_sum]; exact le_sup_left

private theorem second_le (h : QuaternionPair a b) :
    secondPlane a b ≤ LinearMap.range (embed a b) := by rw [← h.plane_sum]; exact le_sup_right

private theorem kill (h : QuaternionPair a b) (hx : x ∈ LinearMap.range (embed a b))
    (he : b * (a * x) + b * (a * x) = 0) : x = 0 := by
  have z : b * (a * x) = 0 := by
    rw [← two_smul ℝ] at he
    exact (smul_eq_zero.mp he).resolve_left (by norm_num)
  have z' := congrArg (fun v => a * (b * v)) z
  change a * (b * (b * (a * x))) = a * (b * 0) at z'
  rw [mul_zero, mul_zero, ← h.associative second_mem second_mem (h.closed first_mem hx),
    mul_self_eq_neg_smul_of_re_eq_zero h.right_pure, h.right_unit, one_smul,
    neg_mul, one_mul, mul_neg, ← h.associative first_mem first_mem hx,
    mul_self_eq_neg_smul_of_re_eq_zero h.left_pure, h.left_unit, one_smul,
    neg_mul, one_mul, neg_neg] at z'
  exact z'

theorem planes_disjoint (h : QuaternionPair a b) :
    Disjoint (firstPlane a) (secondPlane a b) := by
  apply Submodule.disjoint_def.mpr
  intro z hz hw
  apply h.kill (h.first_le hz)
  have hn : a * z = -(a * z) := (h.second_neg hw).trans (congrArg Neg.neg (first_comm hz).symm)
  rw [← mul_add, eq_neg_iff_add_eq_zero.mp hn, mul_zero]

private theorem split_kernel (h : QuaternionPair a b)
    (S T U : Submodule ℝ (Tower ℝ k)) (f : Tower ℝ k → Tower ℝ k)
    (hs : S ⊔ T = LinearMap.range (embed a b)) (hu : U ≤ perp a b)
    (add : ∀ x y, f (x + y) = f x + f y)
    (zero : ∀ x ∈ S, f x = 0)
    (inj : ∀ x ∈ T, f x ∈ LinearMap.range (embed a b) ∧ (f x = 0 → x = 0))
    (rest : ∀ x ∈ perp a b, f x ∈ perp a b ∧ (f x = 0 ↔ x ∈ U)) :
    f x = 0 ↔ x ∈ U ⊔ S := by
  constructor
  · have hx : x ∈ (S ⊔ T) ⊔ perp a b := by rw [hs, h.complementary.sup_eq_top]; trivial
    obtain ⟨z,hz,p,hp,rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨s,hs',t,ht,rfl⟩ := Submodule.mem_sup.mp hz
    rw [add, add, zero s hs', zero_add]
    intro he
    have et : f t = 0 := Submodule.disjoint_def.mp h.complementary.disjoint
      (f t) (inj t ht).1 ((eq_neg_of_add_eq_zero_left he).symm ▸ (perp a b).neg_mem (rest p hp).1)
    rw [et, zero_add] at he
    rw [(inj t ht).2 et, add_zero, add_comm]
    exact Submodule.mem_sup.mpr ⟨p,(rest p hp).2.mp he,s,hs',rfl⟩
  · intro hx
    obtain ⟨p,hp,s,hs',rfl⟩ := Submodule.mem_sup.mp hx
    rw [add, zero s hs', add_zero]
    exact (rest p (hu hp)).2.mpr hp

private theorem left_on_plane (h : QuaternionPair a b) (hx : x ∈ LinearMap.range (embed a b)) :
    b * x * a = b * (x * a) ∧ a * (b * x) = -(b * (a * x)) := by
  constructor
  · exact h.associative second_mem hx first_mem
  rw [← h.associative first_mem second_mem hx, ← h.associative second_mem first_mem hx,
    mul_comm_neg_of_dot_eq_zero h.left_pure h.right_pure h.orthogonal, neg_mul]

private theorem left_on_perp (h : QuaternionPair a b) (hx : x ∈ perp a b) :
    b * (a * x) = -(a * x * b) ∧ b * x * a = a * (x * b) ∧
    b * (x * a) = a * x * b ∧ a * (b * x) = -(a * (x * b)) := by
  have hc := perp_reverse (h.perp_stable first_mem hx).1 second_mem h.right_pure
  have hd := perp_reverse (h.perp_stable second_mem hx).2 first_mem h.left_pure
  have hb := perp_reverse hx second_mem h.right_pure
  have ha := perp_reverse hx first_mem h.left_pure
  rw [← neg_eq_iff_eq_neg] at hb hc
  rw [← hb, ← hc, ha, mul_neg, ← hc, neg_neg, neg_mul, hd, neg_neg, mul_neg]
  exact ⟨rfl,rfl,rfl,rfl⟩

private theorem block_inj (h : QuaternionPair a b) (hx : x ∈ LinearMap.range (embed a b)) :
    b * (a * x) + b * (a * x) ∈ LinearMap.range (embed a b) ∧
      (b * (a * x) + b * (a * x) = 0 → x = 0) :=
  ⟨Submodule.add_mem _ (h.closed second_mem (h.closed first_mem hx))
    (h.closed second_mem (h.closed first_mem hx)), h.kill hx⟩

theorem mixed_left (h : QuaternionPair a b) :
    b * (a * x) = b * x * a ↔ x ∈ antiAssocSpace ℝ k a b ⊔ firstPlane a := by
  rw [← sub_eq_zero]
  apply h.split_kernel _ _ _ (fun z => b * (a * z) - b * z * a) h.plane_sum h.anti_perp
  · intros; simp only [mul_add, add_mul]; abel
  · intro z hz
    rw [(h.left_on_plane (h.first_le hz)).1, first_comm hz, sub_self]
  · intro z hz
    rw [(h.left_on_plane (h.second_le hz)).1, ← neg_eq_iff_eq_neg.mpr (h.second_neg hz),
      mul_neg, sub_neg_eq_add]
    exact h.block_inj (h.second_le hz)
  · intro z hz
    have hp := h.left_on_perp hz
    rw [hp.1, hp.2.1, sub_eq_add_neg, ← neg_add, neg_eq_zero, mem_antiAssocSpace]
    exact ⟨Submodule.neg_mem _ (Submodule.add_mem _
      (h.perp_stable second_mem (h.perp_stable first_mem hz).1).2
      (h.perp_stable first_mem (h.perp_stable second_mem hz).2).1), Iff.rfl⟩

theorem mixed_right (h : QuaternionPair a b) :
    b * (y * a) = a * (b * y) ↔ y ∈ antiAssocSpace ℝ k a b ⊔ secondPlane a b := by
  rw [← sub_eq_zero]
  apply h.split_kernel _ _ _ (fun z => b * (z * a) - a * (b * z))
    ((sup_comm _ _).trans h.plane_sum) h.anti_perp
  · intros; simp only [mul_add, add_mul]; abel
  · intro z hz
    rw [(h.left_on_plane (h.second_le hz)).2, h.second_neg hz, mul_neg, neg_neg, sub_self]
  · intro z hz
    rw [(h.left_on_plane (h.first_le hz)).2, ← first_comm hz, sub_neg_eq_add]
    exact h.block_inj (h.first_le hz)
  · intro z hz
    have hp := h.left_on_perp hz
    rw [hp.2.2.1, hp.2.2.2, sub_neg_eq_add, mem_antiAssocSpace]
    exact ⟨Submodule.add_mem _
      (h.perp_stable second_mem (h.perp_stable first_mem hz).1).2
      (h.perp_stable first_mem (h.perp_stable second_mem hz).2).1, Iff.rfl⟩

theorem anti_mixed_left (h : QuaternionPair a b) :
    b * (a * x) + b * x * a = 0 ↔ x ∈ (assocSpace ℝ k a b ⊓ perp a b) ⊔ secondPlane a b := by
  apply h.split_kernel _ _ _ (fun z => b * (a * z) + b * z * a)
    ((sup_comm _ _).trans h.plane_sum) inf_le_right
  · intros; simp only [mul_add, add_mul]; abel
  · intro z hz
    rw [(h.left_on_plane (h.second_le hz)).1, h.second_neg hz, mul_neg, neg_add_cancel]
  · intro z hz
    rw [(h.left_on_plane (h.first_le hz)).1, ← first_comm hz]
    exact h.block_inj (h.first_le hz)
  · intro z hz
    have hp := h.left_on_perp hz
    rw [hp.1, hp.2.1, Submodule.mem_inf, mem_assocSpace, neg_add_eq_zero]
    exact ⟨Submodule.add_mem _
      (Submodule.neg_mem _ (h.perp_stable second_mem (h.perp_stable first_mem hz).1).2)
      (h.perp_stable first_mem (h.perp_stable second_mem hz).2).1, by simp [hz, eq_comm]⟩

theorem anti_mixed_right (h : QuaternionPair a b) :
    b * (y * a) + a * (b * y) = 0 ↔ y ∈ (assocSpace ℝ k a b ⊓ perp a b) ⊔ firstPlane a := by
  rw [← neg_eq_zero]
  apply h.split_kernel _ _ _ (fun z => -(b * (z * a) + a * (b * z))) h.plane_sum inf_le_right
  · intros; simp only [mul_add, add_mul]; abel
  · intro z hz
    rw [(h.left_on_plane (h.first_le hz)).2, first_comm hz, add_neg_cancel, neg_zero]
  · intro z hz
    rw [(h.left_on_plane (h.second_le hz)).2, neg_add, neg_neg, ← mul_neg,
      ← h.second_neg hz]
    exact h.block_inj (h.second_le hz)
  · intro z hz
    have hp := h.left_on_perp hz
    rw [hp.2.2.1, hp.2.2.2, Submodule.mem_inf, mem_assocSpace, neg_eq_zero, add_neg_eq_zero]
    exact ⟨Submodule.neg_mem _ (Submodule.add_mem _
      (h.perp_stable second_mem (h.perp_stable first_mem hz).1).2
      (Submodule.neg_mem _ (h.perp_stable first_mem (h.perp_stable second_mem hz).2).1)),
      by simp [hz]⟩

theorem mixed_iff (h : QuaternionPair a b) :
    Tower.mk x y ∈ assocSpace ℝ (k + 1) (Tower.mk a 0) (Tower.mk 0 b) ↔
    x ∈ antiAssocSpace ℝ k a b ⊔ firstPlane a ∧
    y ∈ antiAssocSpace ℝ k a b ⊔ secondPlane a b := by
  rw [mem_assocSpace, ← h.mixed_left, ← h.mixed_right]
  simp only [mk_mul_mk, star_zero, zero_mul, mul_zero, add_zero, sub_zero,
    star_eq_neg_of_re_eq_zero h.right_pure, neg_mul, zero_sub, neg_neg, mk_inj, and_comm]

theorem anti_mixed_iff (h : QuaternionPair a b) :
    Tower.mk x y ∈ antiAssocSpace ℝ (k + 1) (Tower.mk a 0) (Tower.mk 0 b) ↔
    x ∈ (assocSpace ℝ k a b ⊓ perp a b) ⊔ secondPlane a b ∧
    y ∈ (assocSpace ℝ k a b ⊓ perp a b) ⊔ firstPlane a := by
  rw [mem_antiAssocSpace, ← h.anti_mixed_left, ← h.anti_mixed_right]
  simp only [mk_mul_mk, star_zero, zero_mul, mul_zero, add_zero, sub_zero,
    star_eq_neg_of_re_eq_zero h.right_pure, neg_mul, zero_sub, neg_neg]
  change Tower.mk (b * (y * a) + a * (b * y)) (b * (a * x) + b * x * a) = Tower.mk 0 0 ↔ _
  rw [mk_inj, and_comm]

private theorem sum_dimensions (h : QuaternionPair a b) {U : Submodule ℝ (Tower ℝ k)}
    (hu : U ≤ perp a b) :
    Module.finrank ℝ ↥(U ⊔ firstPlane a) + Module.finrank ℝ ↥(U ⊔ secondPlane a b) =
    2 * Module.finrank ℝ U + 4 := by
  have hd : Module.finrank ℝ (LinearMap.range (embed a b)) = 4 := by
    rw [LinearMap.finrank_range_of_inj h.injective, finrank_eq]
    decide
  have ds := h.complementary.disjoint.symm.mono_left hu
  have e := Submodule.finrank_sup_add_finrank_inf_eq (firstPlane a) (secondPlane a b)
  rw [h.plane_sum, h.planes_disjoint.eq_bot, hd, finrank_bot] at e
  have f := Submodule.finrank_sup_add_finrank_inf_eq U (firstPlane a)
  have g := Submodule.finrank_sup_add_finrank_inf_eq U (secondPlane a b)
  rw [(ds.mono_right h.first_le).eq_bot, finrank_bot] at f
  rw [(ds.mono_right h.second_le).eq_bot, finrank_bot] at g
  omega

theorem mixed_finrank (h : QuaternionPair a b) :
    Module.finrank ℝ (assocSpace ℝ (k + 1) (Tower.mk a 0) (Tower.mk 0 b)) =
      2 * Module.finrank ℝ (antiAssocSpace ℝ k a b) + 4 := by
  rw [← (splitEquiv _ _ _ (fun _ _ => h.mixed_iff)).finrank_eq, Module.finrank_prod]
  exact h.sum_dimensions h.anti_perp

theorem anti_mixed_finrank (h : QuaternionPair a b) :
    Module.finrank ℝ (antiAssocSpace ℝ (k + 1) (Tower.mk a 0) (Tower.mk 0 b)) =
      2 * Module.finrank ℝ (assocSpace ℝ k a b) - 4 := by
  have eq := h.doubled_finrank
  rw [← (splitEquiv _ _ _ (fun _ _ => h.doubled_iff)).finrank_eq, Module.finrank_prod] at eq
  rw [← (splitEquiv _ _ _ (fun _ _ => h.anti_mixed_iff)).finrank_eq, Module.finrank_prod,
    add_comm, h.sum_dimensions inf_le_right]
  have hd : 4 ≤ Module.finrank ℝ (assocSpace ℝ k a b) := by
    have he := Submodule.finrank_mono h.plane_le_assoc
    rw [LinearMap.finrank_range_of_inj h.injective, finrank_eq] at he
    exact he
  omega

theorem octonion_anti {a b : Tower ℝ 3} (h : QuaternionPair a b) :
    antiAssocSpace ℝ 3 a b = perp a b := by
  apply le_antisymm h.anti_perp
  intro z hz
  have hx := mem_perp.mp hz
  have hz0 : re 3 z = 0 := by rw [← dot_one_right]; exact hx 0
  have hb : dot 3 b (a * z) = 0 := by
    rw [dot_comm]; exact mem_perp.mp (h.perp_stable first_mem hz).1 2
  have e := mul_mul_eq_neg_mul_mul h.left_pure hz0 h.right_pure
    ((dot_comm 3 a z).trans (hx 1)) ((dot_comm 3 b a).trans h.orthogonal)
    ((dot_comm 3 b z).trans (hx 2)) hb
  rw [mem_antiAssocSpace, e, add_neg_cancel]

theorem octonion_assoc {a b : Tower ℝ 3} (h : QuaternionPair a b) :
    assocSpace ℝ 3 a b = LinearMap.range (embed a b) := by
  apply le_antisymm _ h.plane_le_assoc
  intro z hz
  have hm : z ∈ LinearMap.range (embed a b) ⊔ perp a b := by
    rw [h.complementary.sup_eq_top]; trivial
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hm
  have ha := mem_assocSpace.mp
    ((assocSpace ℝ 3 a b).add_mem_iff_right (h.plane_le_assoc hu) |>.mp hz)
  rw [← h.octonion_anti, mem_antiAssocSpace, ← ha, ← two_smul ℝ] at hv
  have he := (smul_eq_zero.mp hv).resolve_left (by norm_num)
  have eq := congrArg (fun w => a * (w * b)) he
  change a * (a * v * b * b) = a * (0 * b) at eq
  rw [zero_mul, mul_zero, right_alternative_three,
    mul_self_eq_neg_smul_of_re_eq_zero h.right_pure, h.right_unit, one_smul,
    mul_neg, mul_one, mul_neg, left_alternative_three,
    mul_self_eq_neg_smul_of_re_eq_zero h.left_pure, h.left_unit, one_smul,
    neg_mul, one_mul, neg_neg] at eq
  rwa [eq, add_zero]

theorem kernel_split (h : QuaternionPair a b) (L : Module.End ℝ (Tower ℝ k))
    (hl : L ∈ Algebra.adjoin ℝ ({mulLeft ℝ k a, mulLeft ℝ k b,
      mulRight ℝ k a, mulRight ℝ k b} : Set (Module.End ℝ (Tower ℝ k)))) :
    LinearMap.ker L = (LinearMap.ker L ⊓ LinearMap.range (embed a b)) ⊔
      (LinearMap.ker L ⊓ perp a b) := by
  have stable (S : Submodule ℝ (Tower ℝ k))
      (hs : ∀ u ∈ LinearMap.range (embed a b), ∀ z ∈ S, u * z ∈ S ∧ z * u ∈ S) :
      ∀ z ∈ S, L z ∈ S := by
    induction hl using Algebra.adjoin_induction with
    | mem f hf =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
      rcases hf with rfl | rfl | rfl | rfl
      · exact fun z hz => (hs _ first_mem z hz).1
      · exact fun z hz => (hs _ second_mem z hz).1
      · exact fun z hz => (hs _ first_mem z hz).2
      · exact fun z hz => (hs _ second_mem z hz).2
    | algebraMap r =>
      rw [Algebra.algebraMap_eq_smul_one]
      exact fun z hz => S.smul_mem r hz
    | add f g _ _ hf hg => exact fun z hz => S.add_mem (hf z hz) (hg z hz)
    | mul f g _ _ hf hg => exact fun z hz => hf _ (hg z hz)
  apply le_antisymm _ (sup_le inf_le_left inf_le_left)
  intro z hz
  have hm : z ∈ LinearMap.range (embed a b) ⊔ perp a b := by
    rw [h.complementary.sup_eq_top]; trivial
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hm
  rw [LinearMap.mem_ker, map_add] at hz
  have eu := stable _ (fun _ hw _ ht => ⟨h.closed hw ht, h.closed ht hw⟩) u hu
  have ev := stable _ (fun _ hw _ ht => h.perp_stable hw ht) v hv
  have e : L u = 0 := Submodule.disjoint_def.mp h.complementary.disjoint _ eu
    ((eq_neg_of_add_eq_zero_left hz).symm ▸ (perp a b).neg_mem ev)
  rw [e, zero_add] at hz
  exact Submodule.mem_sup.mpr ⟨u,⟨e,hu⟩,v,⟨hz,hv⟩,rfl⟩

theorem kernel_disjoint (h : QuaternionPair a b) (L : Module.End ℝ (Tower ℝ k)) :
    Disjoint (LinearMap.ker L ⊓ LinearMap.range (embed a b))
      (LinearMap.ker L ⊓ perp a b) :=
  h.complementary.disjoint.mono inf_le_right inf_le_right

theorem doubled_bracketings (hb : star b = -b) :
    let A := Tower.mk a 0
    let X := Tower.mk x y
    let B := Tower.mk b 0
    let C := Tower.mk 0 b
    A * X * B - A * (X * B) = Tower.mk (a * x * b - a * (x * b)) (y * b * a - y * a * b) ∧
    A * X * C - A * (X * C) = Tower.mk (b * (y * a) - a * (b * y)) (b * (a * x) - b * x * a) ∧
    A * X * B + A * (X * B) = Tower.mk (a * x * b + a * (x * b)) (-(y * b * a) - y * a * b) ∧
    A * X * C + A * (X * C) = Tower.mk (b * (y * a) + a * (b * y)) (b * (a * x) + b * x * a) := by
  simp only [mk_mul_mk, star_zero, zero_mul, mul_zero, add_zero, sub_zero, zero_add,
    hb, neg_mul, mul_neg, zero_sub, neg_neg]
  refine ⟨?_,rfl,?_,rfl⟩
  · change Tower.mk _ (-(y * a * b) - -(y * b * a)) = _
    rw [neg_sub_neg]
    rfl
  · change Tower.mk (a * x * b + a * (x * b)) (-(y * a * b) + -(y * b * a)) = _
    rw [add_comm (-(y * a * b)), sub_eq_add_neg]

end CayleyDickson.Tower.QuaternionPair
