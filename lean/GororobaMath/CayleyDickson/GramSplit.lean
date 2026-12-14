/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GramHalves
public import GororobaMath.CayleyDickson.SingularKernel

/-!
# Splitting a large annihilator by opposite quarter turns

Restrict the parent kernel by six real linear conditions. Its two
rotated coordinates then lie in the kernels of the two rotated halves.
The child nullity bound forces one rotated half to vanish.
-/

@[expose] public section
namespace CayleyDickson.Tower.GramExtremum
open Module

variable {j : ℕ} {p q r s u v w z : Tower ℝ j}

private theorem anti (hp : star p = -p) (hz : star z = -z) (h : dot j z p = 0) :
    p * z + z * p = 0 := by
  rw [mul_add_mul_of_star_eq_neg hp hz, dot_comm, h, mul_zero, zero_smul]

theorem split_one
    (hp : star p = -p) (hq : star q = -q) (hr : star r = -r) (hs : star s = -s)
    (hu : star u = -u) (hv : star v = -v) (hw : star w = -w) (hz : star z = -z)
    (h : mk (mk p q) (mk r s) * mk (mk u v) (mk w z) = 0)
    (hpz : dot j z p = 0) (hqw : dot j w q = 0)
    (hsw : dot j w s = 0) (hrz : dot j z r = 0) :
    (mk p q + J j * mk r s) * (mk u v + J j * mk w z) = 0 := by
  rw [mk_mul_mk, star_mk_of_pure hw, star_mk_of_pure hu, neg_mul, mul_neg,
    zero_eq_mk, mk_inj] at h
  simp only [mk_mul_mk, hu, hv, neg_mk, add_mk, sub_mk, hp, hq, hr, hs, neg_mul, mul_neg,
    zero_eq_mk, mk_inj] at h
  rw [iota_mul_mk_of_star_eq_neg hr hs, iota_mul_mk_of_star_eq_neg hw hz,
    add_mk, add_mk, mk_mul_mk, zero_eq_mk, mk_inj]
  simp only [add_mul, mul_add, star_add, star_neg, hu, hv, hw, hz, neg_mul, mul_neg]
  obtain ⟨⟨a,b⟩,c,d⟩ := h
  constructor
  · calc
      _ = (p * u - -(v * q) - -(w * r - -(s * z))) +
          (q * w + -(z * p) + -(v * r + -(s * u))) +
          (p * z + z * p) - (q * w + w * q) := by abel
      _ = 0 := by rw [a, d, anti hp hz hpz, anti hq hw hqw]; abel
  · calc
      _ = (v * p + -(q * u) - -(s * w + -(z * r))) -
          (w * p - -(q * z) + -(r * u - -(v * s))) +
          (r * z + z * r) - (s * w + w * s) := by abel
      _ = 0 := by rw [b, c, anti hr hz hrz, anti hs hw hsw]; abel

private abbrev Six := (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)

private noncomputable def cuts (p q r s : Tower ℝ j) : Tower ℝ (j + 2) →ₗ[ℝ] Six :=
  let x := reHalf ℝ (j + 1)
  let y := imHalf ℝ (j + 1)
  let v := imHalf ℝ j ∘ₗ x
  let w := reHalf ℝ j ∘ₗ y
  let z := imHalf ℝ j ∘ₗ y
  ((dotLin j 1 ∘ₗ v).prod (dotLin j 1 ∘ₗ z)).prod
    (((dotLin j p ∘ₗ z).prod (dotLin j q ∘ₗ w)).prod
      ((dotLin j s ∘ₗ w).prod (dotLin j r ∘ₗ z)))

private theorem split_both
    (hp : star p = -p) (hq : star q = -q) (hr : star r = -r) (hs : star s = -s)
    (ha : mk (mk p q) (mk r s) ≠ 0)
    (h : mk (mk p q) (mk r s) * mk (mk u v) (mk w z) = 0)
    (hc : cuts p q r s (mk (mk u v) (mk w z)) = 0) :
    (mk p q + J j * mk r s) * (mk u v + J j * mk w z) = 0 ∧
    (mk p q - J j * mk r s) * (mk u v - J j * mk w z) = 0 := by
  change ((dot j v 1, dot j z 1), (dot j z p, dot j w q), (dot j w s, dot j z r)) =
    ((0,0), (0,0), (0,0)) at hc
  simp only [Prod.mk.injEq, dot_one_right] at hc
  obtain ⟨⟨hv,hz⟩,⟨hpz,hqw⟩,hsw,hrz⟩ := hc
  have hw := re_snd_eq_zero_of_mk_mul_mk (fun t : ℝ => mul_self_nonneg t) ha h
  have hu : re j u = 0 := by
    by_cases e : mk (mk u v) (mk w z) = 0
    · rw [zero_eq_mk, mk_inj, zero_eq_mk, mk_inj] at e
      rw [e.1.1, re_zero]
    exact (re_halves_eq_zero_of_mk_mul_eq_zero (fun t : ℝ => mul_self_nonneg t) h ha e).2.2.1
  have up := star_eq_neg_of_re_eq_zero hu
  have vp := star_eq_neg_of_re_eq_zero hv
  have wp := star_eq_neg_of_re_eq_zero (show re j w = 0 from hw)
  have zp := star_eq_neg_of_re_eq_zero hz
  refine ⟨split_one hp hq hr hs up vp wp zp h hpz hqw hsw hrz, ?_⟩
  have h' : mk (mk p q) (-(mk r s)) * mk (mk u v) (-(mk w z)) = 0 := by
    rw [mk_mul_mk, zero_eq_mk, mk_inj] at h
    rw [mk_mul_mk, star_neg, neg_mul, mul_neg, neg_neg, neg_mul, neg_mul, ← neg_add,
      h.1, h.2, neg_zero, ← zero_eq_mk]
  rw [sub_eq_add_neg, sub_eq_add_neg, ← mul_neg, ← mul_neg, neg_mk, neg_mk]
  exact split_one hp hq (by rw [star_neg, hr]) (by rw [star_neg, hs]) up vp
    (by rw [star_neg, wp]) (by rw [star_neg, zp]) h'
    (by rw [dot_neg_left, hpz, neg_zero]) (by rw [dot_neg_left, hqw, neg_zero])
    (by rw [dot_neg_left, dot_neg_right, hsw, neg_zero, neg_zero])
    (by rw [dot_neg_left, dot_neg_right, hrz, neg_zero, neg_zero])

theorem split_rank
    (hp : star p = -p) (hq : star q = -q) (hr : star r = -r) (hs : star s = -s)
    (ha : mk (mk p q) (mk r s) ≠ 0) :
    finrank ℝ (LinearMap.ker (mulLeft ℝ (j + 2) (mk (mk p q) (mk r s)))) ≤
      finrank ℝ (LinearMap.ker (mulLeft ℝ (j + 1) (mk p q + J j * mk r s))) +
      finrank ℝ (LinearMap.ker (mulLeft ℝ (j + 1) (mk p q - J j * mk r s))) + 6 := by
  let N := LinearMap.ker (mulLeft ℝ (j + 2) (mk (mk p q) (mk r s)))
  let A := LinearMap.ker (mulLeft ℝ (j + 1) (mk p q + J j * mk r s))
  let B := LinearMap.ker (mulLeft ℝ (j + 1) (mk p q - J j * mk r s))
  let f := cuts p q r s ∘ₗ N.subtype
  let t := N.subtype ∘ₗ (LinearMap.ker f).subtype
  let x := reHalf ℝ (j + 1) ∘ₗ t
  let y := imHalf ℝ (j + 1) ∘ₗ t
  let v := mulLeft ℝ (j + 1) (J j) ∘ₗ y
  have hh (a : LinearMap.ker f) : x a + v a ∈ A ∧ x a - v a ∈ B :=
    split_both (u := reHalf ℝ j (x a)) (v := imHalf ℝ j (x a))
      (w := reHalf ℝ j (y a)) (z := imHalf ℝ j (y a))
      hp hq hr hs ha a.val.property a.property
  let g := ((x + v).codRestrict A fun a => (hh a).1).prod
    ((x - v).codRestrict B fun a => (hh a).2)
  have hg : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a e
    have he : x a + v a = 0 ∧ x a - v a = 0 :=
      ⟨congrArg Subtype.val (congrArg Prod.fst e), congrArg Subtype.val (congrArg Prod.snd e)⟩
    have hx : x a = 0 := by
      apply eq_zero_of_smul_eq_zero (by norm_num : (2 : ℝ) ≠ 0)
      rw [two_smul]
      exact (congrArg (fun z => x a + z) (sub_eq_zero.mp he.2)).trans he.1
    have hv : J j * y a = 0 := (sub_eq_zero.mp he.2).symm.trans hx
    have hy : y a = 0 := neg_eq_zero.mp (by rw [← iota_mul_iota_mul, hv, mul_zero])
    refine Subtype.ext (Subtype.ext ?_)
    change mk (x a) (y a) = 0
    rw [hx, hy, ← zero_eq_mk]
  have h₁ := LinearMap.finrank_le_finrank_of_injective hg
  have h₂ := LinearMap.finrank_range_add_finrank_ker f
  have h₃ := Submodule.finrank_le (LinearMap.range f)
  rw [Module.finrank_prod] at h₁
  simp only [Six, Module.finrank_prod, Module.finrank_self] at h₃
  change finrank ℝ N ≤ finrank ℝ A + finrank ℝ B + 6
  rw [← h₂, Nat.add_comm (finrank ℝ (LinearMap.range f))]
  exact Nat.add_le_add h₁ h₃

private theorem pure_parts {n : ℕ} {p q : Tower ℝ (n + 3)}
    (hne : mk p q ≠ 0) (h : MaxKernel n (mk p q)) :
    star p = -p ∧ star q = -q := by
  obtain ⟨hp,hq⟩ := pure_halves hne h
  rw [dot_one_right, re_mk] at hp
  rw [dot_mk, dot_zero_right, zero_add, dot_one_right] at hq
  exact ⟨star_eq_neg_of_re_eq_zero hp, star_eq_neg_of_re_eq_zero hq⟩

set_option maxHeartbeats 800000 in
-- Lean 4.35.0 uses 258602 heartbeats to compare the child and parent kernels.
theorem maximal_turn {n : ℕ} {a b : Tower ℝ (n + 4)}
    (hx : mk a b ≠ 0) (h : MaxKernel (n + 1) (mk a b)) :
    b = J (n + 3) * a ∨ b = -(J (n + 3) * a) := by
  obtain ⟨ha,hb,ka,kb,_⟩ := halves hx h
  have rank : finrank ℝ (LinearMap.ker (mulLeft ℝ (n + 5) (mk a b))) ≤
      finrank ℝ (LinearMap.ker (mulLeft ℝ (n + 4) (a + J (n + 3) * b))) +
      finrank ℝ (LinearMap.ker (mulLeft ℝ (n + 4) (a - J (n + 3) * b))) + 6 := by
    obtain ⟨p,q,rfl⟩ : ∃ p q : Tower ℝ (n + 3), a = mk p q := ⟨_,_,rfl⟩
    obtain ⟨r,s,rfl⟩ : ∃ r s : Tower ℝ (n + 3), b = mk r s := ⟨_,_,rfl⟩
    obtain ⟨hp,hq⟩ := pure_parts ha ka
    obtain ⟨hr,hs⟩ := pure_parts hb kb
    exact split_rank hp hq hr hs hx
  by_cases e : a + J (n + 3) * b = 0
  · left
    rw [eq_neg_of_add_eq_zero_left e, mul_neg, iota_mul_iota_mul, neg_neg]
  by_cases f : a - J (n + 3) * b = 0
  · right
    rw [sub_eq_zero.mp f, iota_mul_iota_mul, neg_neg]
  have h₁ := finrank_ker_mulLeft_add_le (by omega : 2 ≤ n + 4) _ e
  have h₂ := finrank_ker_mulLeft_add_le (by omega : 2 ≤ n + 4) _ f
  change finrank ℝ (LinearMap.ker (mulLeft ℝ (n + 5) (mk a b))) +
    (12 + 4 * (n + 1)) = 2 ^ (n + 5) at h
  rw [pow_succ] at h
  omega

theorem maximal_iff_quartic (n : ℕ) (x : Tower ℝ (n + 4)) (hu : dot _ x x = 1) :
    MaxKernel n x ↔ 12 * moment x = (2 ^ (n + 4) : ℝ) ^ 2 + 32 := by
  refine converse_of_complex ?_ n x hu
  intro j a b he hk
  have hx : mk a b ≠ 0 := by
    intro e
    rw [e, dot_zero_left] at he
    exact zero_ne_one he
  rcases maximal_turn hx hk with h|h
  · exact ⟨0,1,by simpa [cs, J] using h⟩
  · exact ⟨0,-1,by simpa [cs, J, neg_mul] using h⟩

theorem nullity_iff_maximum (n : ℕ) (x : Tower ℝ (n + 3)) (hu : dot _ x x = 1) :
    finrank ℝ (LinearMap.ker (mulLeft ℝ (n + 3) x)) + (8 + 4 * n) = 2 ^ (n + 3) ↔
    12 * (gram x * gram x).trace = (2 ^ (n + 3) : ℝ) ^ 2 + 32 := by
  refine ⟨?_, GramClip.nullity n x hu⟩
  cases n with
  | zero =>
    intro _
    change 12 * moment x = _
    rw [moment_eq]
    have hh (i : BitVec 3) : dot _ (gramEnd x (e ℝ 3 i)) (gramEnd x (e ℝ 3 i)) = 1 := by
      rw [gramEnd_apply, star_mul_mul_of_le_three le_rfl, hu, one_smul, dot_e_e, ite_eq_left rfl]
    simp_rw [hh]
    rw [Finset.sum_const, Finset.card_univ, card_bitVec]
    norm_num
  | succ n =>
    rw [show 8 + 4 * (n + 1) = 12 + 4 * n by omega]
    exact (maximal_iff_quartic n x hu).mp

end CayleyDickson.Tower.GramExtremum
