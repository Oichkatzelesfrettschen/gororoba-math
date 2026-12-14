/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.LevelFive
public import GororobaMath.CayleyDickson.GramSplit

/-!
# Nullity at level five with a nonzero common annihilator

The quarter turns in GramSplit need only two scalar conditions when the
norm difference and doubled inner product do not both vanish. In the
balanced case a corrected rotation supplies a vector outside the two
kernel graphs. Divisibility by four separates the smaller nullities.
-/

@[expose] public section
namespace CayleyDickson.Tower.ComplexAxis
open Module

/-- The norm and orthogonality tests in the middle case of BDI 14.6. -/
def Balanced {k : ℕ} (a b : Tower ℝ k) := dot k a a = dot k b b ∧ dot k a b = 0

variable {j : ℕ} {a b x y : Tower ℝ (j + 1)}

private theorem sq (r : ℝ) : 0 ≤ r * r := mul_self_nonneg r

/-- The two imaginary coefficients detect imbalance. The scalar coefficient
of the second half lies on the last adjoined unit. -/
theorem turn_product (ha : dot _ a 1 = 0) (hi : dot _ a (I j) = 0)
    (hb : dot _ b 1 = 0) (hk : dot _ b (I j) = 0) :
    mk a b * mk (I j * a) (I j * b) =
      mk ((dot _ a a - dot _ b b) • I j)
        ((2 * dot _ (I j * a) b) • 1 + (-2 * dot _ a b) • I j) := by
  obtain ⟨p,q,rfl⟩ : ∃ p q : Tower ℝ j, a = mk p q := ⟨_,_,rfl⟩
  obtain ⟨r,s,rfl⟩ : ∃ r s : Tower ℝ j, b = mk r s := ⟨_,_,rfl⟩
  simp only [I, one_eq_mk j, dot_mk, dot_zero_right, add_zero, zero_add,
    dot_one_right] at ha hi hb hk
  have hp := star_eq_neg_of_re_eq_zero ha
  have hq := star_eq_neg_of_re_eq_zero hi
  have hr := star_eq_neg_of_re_eq_zero hb
  have hs := star_eq_neg_of_re_eq_zero hk
  rw [iota_mul_mk_of_star_eq_neg hp hq, iota_mul_mk_of_star_eq_neg hr hs]
  simp only [I, one_eq_mk j, mk_mul_mk, star_mk, star_neg, hp, hq, hr, hs, dot_mk,
    dot_neg_left, neg_neg, mul_neg, neg_mul, add_mk, sub_mk, smul_mk,
    smul_zero, add_zero, mk_inj, mul_self_of_star_eq_neg hp, mul_self_of_star_eq_neg hq,
    mul_self_of_star_eq_neg hr, mul_self_of_star_eq_neg hs]
  have e := mul_add_mul_of_star_eq_neg hp hs
  have f := mul_add_mul_of_star_eq_neg hq hr
  have g := mul_add_mul_of_star_eq_neg hp hr
  have h := mul_add_mul_of_star_eq_neg hq hs
  refine ⟨⟨by abel, by module⟩, ?_, ?_⟩
  · linear_combination (norm := module) e - f
  · linear_combination (norm := module) g + h

private theorem im_pure (hne : mk a b ≠ 0) (h : mk a b * mk x y = 0) :
    dot _ x 1 = 0 ∧ dot _ y 1 = 0 := by
  have H := dot_one_eq_zero_and_dot_mk_zero_one_of_mul_eq_zero_right sq hne h
  simpa only [one_eq_mk (j + 1), dot_mk, dot_zero_right, add_zero, zero_add] using H

private theorem cut_eq (hne : mk a b ≠ 0) (ha : dot _ a 1 = 0) (hi : dot _ a (I j) = 0)
    (hb : dot _ b 1 = 0) (hk : dot _ b (I j) = 0) (h : mk a b * mk x y = 0) :
    (dot _ a a - dot _ b b) * dot _ x (I j) +
      (-2 * dot _ a b) * dot _ y (I j) = 0 := by
  have hs : star (mk a b) = -mk a b :=
    star_mk_of_pure (star_eq_neg_of_re_eq_zero (by rwa [← dot_one_right])) _
  have e := dot_mul_left_of_star_eq_neg hs (mk (I j * a) (I j * b)) (mk x y)
  rw [turn_product ha hi hb hk, h, dot_zero_right, neg_zero, dot_mk, dot_add_left,
    dot_smul_left, dot_smul_left, dot_smul_left, dot_comm _ 1 y, (im_pure hne h).2,
    mul_zero, zero_add, dot_comm _ (I j) x, dot_comm _ (I j) y] at e
  exact e

theorem unbalanced_cuts (hne : mk a b ≠ 0) (ha : dot _ a 1 = 0) (hi : dot _ a (I j) = 0)
    (hb : dot _ b 1 = 0) (hk : dot _ b (I j) = 0) (hu : ¬ Balanced a b)
    (h : mk a b * mk x y = 0) : dot _ x (I j) = 0 ∧ dot _ y (I j) = 0 := by
  obtain ⟨hx,hy⟩ := im_pure hne h
  rw [dot_one_right] at hx hy
  have e := mul_iota_mul_eq_zero_of_mul_eq_zero sq h
  rw [iota_mul_mk_of_star_eq_neg (star_eq_neg_of_re_eq_zero hx)
    (star_eq_neg_of_re_eq_zero hy)] at e
  have H := cut_eq hne ha hi hb hk h
  have K := cut_eq hne ha hi hb hk e
  rw [dot_neg_left] at K
  let p := dot _ a a - dot _ b b
  let q := -2 * dot _ a b
  have ne : p ^ 2 + q ^ 2 ≠ 0 := by
    intro he
    have ep : p = 0 := by nlinarith [sq_nonneg q]
    have eq : q = 0 := by nlinarith [sq_nonneg p]
    exact hu ⟨sub_eq_zero.mp ep, (mul_eq_zero.mp eq).resolve_left (by norm_num)⟩
  constructor
  · apply (mul_eq_zero.mp (show (p ^ 2 + q ^ 2) * dot _ x (I j) = 0 from ?_)).resolve_left ne
    unfold p q
    linear_combination (dot _ a a - dot _ b b) * H - (-2 * dot _ a b) * K
  · apply (mul_eq_zero.mp (show (p ^ 2 + q ^ 2) * dot _ y (I j) = 0 from ?_)).resolve_left ne
    unfold p q
    linear_combination (-2 * dot _ a b) * H + (dot _ a a - dot _ b b) * K

variable {p q r s u v w z : Tower ℝ j}

private theorem split_pair
    (hp : star p = -p) (hq : star q = -q) (hr : star r = -r) (hs : star s = -s)
    (hu : star u = -u) (hv : star v = -v) (hw : star w = -w) (hz : star z = -z)
    (h : mk (mk p q) (mk r s) * mk (mk u v) (mk w z) = 0)
    (hpz : dot j z p = dot j w q) (hrz : dot j z r = dot j w s) :
    (mk p q + I j * mk r s) * (mk u v + I j * mk w z) = 0 := by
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
      _ = 0 := by rw [a, d, mul_add_mul_of_star_eq_neg hp hz, mul_add_mul_of_star_eq_neg hq hw,
          dot_comm j p z, dot_comm j q w, hpz]; abel
  · calc
      _ = (v * p + -(q * u) - -(s * w + -(z * r))) -
          (w * p - -(q * z) + -(r * u - -(v * s))) +
          (r * z + z * r) - (s * w + w * s) := by abel
      _ = 0 := by rw [b, c, mul_add_mul_of_star_eq_neg hr hz, mul_add_mul_of_star_eq_neg hs hw,
          dot_comm j r z, dot_comm j s w, hrz]; abel

private noncomputable def cuts (p q r s : Tower ℝ j) : Tower ℝ (j + 2) →ₗ[ℝ] ℝ × ℝ :=
  let w := reHalf ℝ j ∘ₗ imHalf ℝ (j + 1)
  let z := imHalf ℝ j ∘ₗ imHalf ℝ (j + 1)
  ((dotLin j p ∘ₗ z) - (dotLin j q ∘ₗ w)).prod ((dotLin j r ∘ₗ z) - (dotLin j s ∘ₗ w))

private theorem split_both
    (hp : star p = -p) (hq : star q = -q) (hr : star r = -r) (hs : star s = -s)
    (ha : mk (mk p q) (mk r s) ≠ 0) (un : ¬ Balanced (mk p q) (mk r s))
    (h : mk (mk p q) (mk r s) * mk (mk u v) (mk w z) = 0)
    (hc : cuts p q r s (mk (mk u v) (mk w z)) = 0) :
    (mk p q + I j * mk r s) * (mk u v + I j * mk w z) = 0 ∧
    (mk p q - I j * mk r s) * (mk u v - I j * mk w z) = 0 := by
  change (dot j z p - dot j w q, dot j z r - dot j w s) = ((0,0) : ℝ × ℝ) at hc
  obtain ⟨hpz,hrz⟩ := Prod.mk.inj hc
  have pure (a : Tower ℝ j) (h : star a = -a) : dot j a 1 = 0 := by
    have H := dot_mul_left_of_star_eq_neg h 1 1
    rw [mul_one, dot_comm j 1 a] at H
    linarith
  have e := unbalanced_cuts ha
    (by rw [one_eq_mk j, dot_mk, pure p hp, dot_zero_right, add_zero])
    (by rw [I, dot_mk, dot_zero_right, pure q hq, add_zero])
    (by rw [one_eq_mk j, dot_mk, pure r hr, dot_zero_right, add_zero])
    (by rw [I, dot_mk, dot_zero_right, pure s hs, add_zero]) un h
  simp only [I, dot_mk, dot_zero_right, zero_add, dot_one_right] at e
  obtain ⟨hv,hz⟩ := e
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
  refine ⟨split_pair hp hq hr hs up vp wp zp h (sub_eq_zero.mp hpz) (sub_eq_zero.mp hrz), ?_⟩
  have h' : mk (mk p q) (-(mk r s)) * mk (mk u v) (-(mk w z)) = 0 := by
    rw [mk_mul_mk, zero_eq_mk, mk_inj] at h
    rw [mk_mul_mk, star_neg, neg_mul, mul_neg, neg_neg, neg_mul, neg_mul, ← neg_add,
      h.1, h.2, neg_zero, ← zero_eq_mk]
  rw [sub_eq_add_neg, sub_eq_add_neg, ← mul_neg, ← mul_neg, neg_mk, neg_mk]
  exact split_pair hp hq (by rw [star_neg, hr]) (by rw [star_neg, hs]) up vp
    (by rw [star_neg, wp]) (by rw [star_neg, zp]) h'
    (by rw [dot_neg_left, dot_neg_left, sub_eq_zero.mp hpz])
    (by simp only [dot_neg_left, dot_neg_right, neg_neg, sub_eq_zero.mp hrz])

/-- Unlike the six conditions in the general split estimate,
the unbalanced kernel needs only two differences of inner products. -/
theorem unbalanced_rank
    (hp : star p = -p) (hq : star q = -q) (hr : star r = -r) (hs : star s = -s)
    (ha : mk (mk p q) (mk r s) ≠ 0) (un : ¬ Balanced (mk p q) (mk r s)) :
    finrank ℝ (LinearMap.ker (mulLeft ℝ (j + 2) (mk (mk p q) (mk r s)))) ≤
      finrank ℝ (LinearMap.ker (mulLeft ℝ (j + 1) (mk p q + I j * mk r s))) +
      finrank ℝ (LinearMap.ker (mulLeft ℝ (j + 1) (mk p q - I j * mk r s))) + 2 := by
  let N := LinearMap.ker (mulLeft ℝ (j + 2) (mk (mk p q) (mk r s)))
  let A := LinearMap.ker (mulLeft ℝ (j + 1) (mk p q + I j * mk r s))
  let B := LinearMap.ker (mulLeft ℝ (j + 1) (mk p q - I j * mk r s))
  let f := cuts p q r s ∘ₗ N.subtype
  let t := N.subtype ∘ₗ (LinearMap.ker f).subtype
  let x := reHalf ℝ (j + 1) ∘ₗ t
  let y := imHalf ℝ (j + 1) ∘ₗ t
  let v := mulLeft ℝ (j + 1) (I j) ∘ₗ y
  have hh (a : LinearMap.ker f) : x a + v a ∈ A ∧ x a - v a ∈ B :=
    split_both (u := reHalf ℝ j (x a)) (v := imHalf ℝ j (x a))
      (w := reHalf ℝ j (y a)) (z := imHalf ℝ j (y a))
      hp hq hr hs ha un a.val.property a.property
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
    have hv : I j * y a = 0 := (sub_eq_zero.mp he.2).symm.trans hx
    have hy : y a = 0 := neg_eq_zero.mp (by rw [← iota_mul_iota_mul, hv, mul_zero])
    refine Subtype.ext (Subtype.ext ?_)
    change mk (x a) (y a) = 0
    rw [hx, hy, ← zero_eq_mk]
  have h₁ := LinearMap.finrank_le_finrank_of_injective hg
  have h₂ := LinearMap.finrank_range_add_finrank_ker f
  have h₃ := Submodule.finrank_le (LinearMap.range f)
  rw [Module.finrank_prod] at h₁
  simp only [Module.finrank_prod, Module.finrank_self] at h₃
  change finrank ℝ N ≤ finrank ℝ A + finrank ℝ B + 2
  rw [← h₂, Nat.add_comm (finrank ℝ (LinearMap.range f))]
  exact Nat.add_le_add h₁ h₃

variable {w p q x : Tower ℝ (j + 1)}

def Chain (w : Tower ℝ (j + 1)) :=
  ∀ {a b z}, a ≠ 0 → w * a = 0 → w * b = 0 → a * z = 0 → dot (j + 1) b z = 0

private theorem killI (h : w * a = 0) : w * (I j * a) = 0 :=
  mul_iota_mul_eq_zero_of_mul_eq_zero sq h

private theorem pure_pair (hw : w ≠ 0) (h : w * a = 0) :
    dot (j + 1) a 1 = 0 ∧ dot (j + 1) a (I j) = 0 :=
  dot_one_eq_zero_and_dot_mk_zero_one_of_mul_eq_zero_right sq (k := j) hw h

private theorem across (hc : Chain w) (hw : w ≠ 0) (hp : p ≠ 0) (h : w * p = 0)
    (g : w * q = 0) (hx : p * x = 0) :
    mk q (I j * q) * mk x (-(I j * x)) = 0 := by
  obtain ⟨hq,hi⟩ := pure_pair hw g
  obtain ⟨h1,h2⟩ := pure_pair hp hx
  exact mk_mul_iota_mul_mk_neg_iota_mul_eq_zero hq hi h1 h2
    (by rw [dot_comm]; exact hc hp h g hx)
    (by rw [dot_comm]; exact hc hp h (killI g) hx)

private theorem along (hw : w ≠ 0) (h : w * p = 0) (hx : p * x = 0) :
    mk p (I j * p) * mk x (I j * x) = 0 := by
  obtain ⟨r,s,rfl⟩ : ∃ r s : Tower ℝ j, p = mk r s := ⟨_,_,rfl⟩
  obtain ⟨h1,h2⟩ := pure_pair hw h
  rw [dot_one_right, re_mk] at h1
  rw [I, dot_mk, dot_zero_right, zero_add, dot_one_right] at h2
  exact mk_mul_iota_mul_mk_iota_mul_eq_zero sq (star_eq_neg_of_re_eq_zero h1)
    (star_eq_neg_of_re_eq_zero h2) hx

private theorem add_branches (a b : Tower ℝ (j + 1)) :
    mk (a - I j * b) (I j * (a - I j * b)) + mk (a + I j * b) (-(I j * (a + I j * b))) =
      (2 : ℝ) • mk a b := by
  rw [two_smul, mk_add_mk, mk_add_mk, mk_inj, mul_sub, mul_add, iota_mul_iota_mul]
  constructor <;> abel

private theorem included (hc : Chain w) (hw : w ≠ 0) (ha : w * a = 0) (hb : w * b = 0)
    (hp : a - I j * b ≠ 0) (hq : a + I j * b ≠ 0) :
    LinearMap.range (graph (j := j) (ann (a - I j * b)) (ann (a + I j * b))) ≤ ann (mk a b) := by
  let p := a - I j * b
  let q := a + I j * b
  have H : w * p = 0 := by unfold p; rw [mul_sub, ha, killI hb, sub_zero]
  have G : w * q = 0 := by unfold q; rw [mul_add, ha, killI hb, add_zero]
  rintro _ ⟨⟨⟨x,hx⟩,⟨y,hy⟩⟩,rfl⟩
  change p * x = 0 at hx
  change q * y = 0 at hy
  have e : mk q (-(I j * q)) * mk x (I j * x) = 0 := by
    rw [mul_eq_zero_iff_reflect_mul_reflect]
    change mk q (- -(I j * q)) * mk x (-(I j * x)) = 0
    rw [neg_neg]
    exact across hc hw hp H G hx
  have f : mk q (-(I j * q)) * mk y (-(I j * y)) = 0 := by
    rw [mul_eq_zero_iff_reflect_mul_reflect]
    change mk q (- -(I j * q)) * mk y (- -(I j * y)) = 0
    rw [neg_neg, neg_neg]
    exact along hw G hy
  change mk a b * mk (x + y) (I j * (x - y)) = 0
  apply eq_zero_of_smul_eq_zero (by norm_num : (2 : ℝ) ≠ 0)
  rw [← smul_mul_assoc', ← add_branches, mul_sub (I j) x y, sub_eq_add_neg (I j * x), ← mk_add_mk]
  change (mk p (I j * p) + mk q (-(I j * q))) * _ = 0
  rw [add_mul, mul_add, mul_add, along hw H hx, across hc hw hq G H hy, e, f, add_zero,
    add_zero]

private theorem extra (ha : dot _ a 1 = 0) (hb : dot _ b 1 = 0)
    (hne : mk a b ≠ 0) (h : mk a b * mk (I j * a) (I j * b) =
      mk 0 ((2 * dot _ (I j * a) b) • 1)) :
    ∃ (c : ℝ) (t : ann (mk a b)), reHalf ℝ (j + 1) t.val = I j * a - c • b := by
  rw [dot_one_right] at ha hb
  have A := star_eq_neg_of_re_eq_zero ha
  have B := star_eq_neg_of_re_eq_zero hb
  let X := mk a b
  let c := (2 * dot _ (I j * a) b) / dot _ X X
  have e : X * (I (j + 1) * X) = dot _ X X • I (j + 1) := by
    have e := mul_iota_mul_of_pure A B X
    change X * (I (j + 1) * X) = -(I (j + 1) * (X * X)) at e
    have f : star X = -X := star_mk_of_pure A _
    rw [e, mul_self_of_star_eq_neg f, mul_smul_comm', mul_one, neg_smul, neg_neg]
  have g : X * (mk (I j * a) (I j * b) - c • (I (j + 1) * X)) = 0 := by
    have N : dot _ X X ≠ 0 := dot_self_ne_zero sq hne
    rw [mul_sub, mul_smul_comm', e, smul_smul, show c * dot _ X X = _ from div_mul_cancel₀ _ N]
    change mk a b * _ - _ = _
    rw [h, I, smul_mk, smul_zero, sub_self]
  refine ⟨c, ⟨_,g⟩, ?_⟩
  change reHalf ℝ (j + 1) (mk (I j * a) (I j * b) - c • (I (j + 1) * mk a b)) = _
  rw [iota_mul_mk_of_star_eq_neg A B]
  rfl

private theorem outside (hc : Chain w) (ha : w * a = 0) (hb : w * b = 0)
    (hp : a - I j * b ≠ 0) (hq : a + I j * b ≠ 0)
    (hn : dot _ a a = dot _ b b) (c : ℝ) (t : Tower ℝ (j + 2))
    (ht : reHalf ℝ (j + 1) t = I j * a - c • b) :
    t ∉ LinearMap.range (graph (ann (a - I j * b)) (ann (a + I j * b))) := by
  rintro ⟨⟨⟨x,hx⟩,⟨y,hy⟩⟩,rfl⟩
  change x + y = I j * a - c • b at ht
  have h : w * (I j * a - c • b) = 0 := by
    rw [mul_sub, killI ha, mul_smul_comm', hb, smul_zero, sub_zero]
  have H : w * (a - I j * b) = 0 := by rw [mul_sub, ha, killI hb, sub_zero]
  have G : w * (a + I j * b) = 0 := by rw [mul_add, ha, killI hb, add_zero]
  have ex := hc hp H h (show (a - I j * b) * x = 0 from hx)
  have ey := hc hq G h (show (a + I j * b) * y = 0 from hy)
  have e : I j * a = c • b := by
    apply sub_eq_zero.mp
    apply eq_zero_of_dot_self_eq_zero sq
    nth_rw 2 [← ht]
    rw [dot_add_right, ex, ey, add_zero]
  have nb : b ≠ 0 := by
    intro f
    rw [f, mul_zero, sub_zero] at hp
    rw [f, dot_zero_left] at hn
    exact dot_self_ne_zero sq hp hn
  have E := GramExtremum.jdot a a
  change dot _ (I j * a) (I j * a) = _ at E
  rw [e, hn, dot_smul_left, dot_smul_right] at E
  have eq : (c - 1) * (c + 1) = 0 := by
    apply (mul_eq_zero.mp (show _ * dot _ b b = 0 from ?_)).resolve_right (dot_self_ne_zero sq nb)
    linear_combination E
  have f := congrArg (fun y => I j * y) e
  change I j * (I j * a) = I j * (c • b) at f
  rw [iota_mul_iota_mul, mul_smul_comm'] at f
  rcases mul_eq_zero.mp eq with e1 | e2
  · rw [sub_eq_zero.mp e1, one_smul] at f
    exact hq (by rw [← f, add_neg_cancel])
  · rw [eq_neg_of_add_eq_zero_left e2, neg_one_smul, neg_inj] at f
    exact hp (sub_eq_zero.mpr f)

private theorem short_rank (hne : mk a b ≠ 0) (ha : dot _ a 1 = 0) (hi : dot _ a (I j) = 0)
    (hb : dot _ b 1 = 0) (hk : dot _ b (I j) = 0) (hu : ¬ Balanced a b) :
    finrank ℝ (ann (mk a b)) ≤
      finrank ℝ (ann (a + I j * b)) + finrank ℝ (ann (a - I j * b)) + 2 := by
  obtain ⟨p,q,rfl⟩ : ∃ p q : Tower ℝ j, a = mk p q := ⟨_,_,rfl⟩
  obtain ⟨r,s,rfl⟩ : ∃ r s : Tower ℝ j, b = mk r s := ⟨_,_,rfl⟩
  simp only [I, one_eq_mk j, dot_mk, dot_zero_right, add_zero, zero_add,
    dot_one_right] at ha hi hb hk
  exact unbalanced_rank (star_eq_neg_of_re_eq_zero ha) (star_eq_neg_of_re_eq_zero hi)
    (star_eq_neg_of_re_eq_zero hb) (star_eq_neg_of_re_eq_zero hk) hne hu

private theorem strict_graph (hc : Chain w) (hw : w ≠ 0) (ha : w * a = 0) (hb : w * b = 0)
    (hne : mk a b ≠ 0) (hp : a - I j * b ≠ 0) (hq : a + I j * b ≠ 0)
    (h : Balanced a b) :
    finrank ℝ (ann (a - I j * b)) + finrank ℝ (ann (a + I j * b)) <
      finrank ℝ (ann (mk a b)) := by
  obtain ⟨ha1,hai⟩ := pure_pair hw ha
  obtain ⟨hb1,hbi⟩ := pure_pair hw hb
  have e := turn_product ha1 hai hb1 hbi
  rw [h.1, sub_self, zero_smul, h.2, mul_zero, zero_smul, add_zero] at e
  obtain ⟨c,t,ht⟩ := extra ha1 hb1 hne e
  rw [← graph_dim]
  apply Submodule.finrank_lt_finrank_of_lt
  exact lt_of_le_of_ne (included hc hw ha hb hp hq)
    (fun he => outside hc ha hb hp hq h.1 c t.val ht (he.symm ▸ t.property))

private theorem four {w p : Tower ℝ 4} (hw : w ≠ 0) (hp : p ≠ 0) (h : w * p = 0) :
    finrank ℝ (ann p) = 4 := by
  obtain ⟨r,s,rfl⟩ : ∃ r s : Tower ℝ 3, p = mk r s := ⟨_,_,rfl⟩
  obtain ⟨u,v,rfl⟩ : ∃ u v : Tower ℝ 3, w = mk u v := ⟨_,_,rfl⟩
  exact (finrank_ker_mulLeft_mk_eq_four_iff sq hp).mpr
    (criterion_of_mk_mul_mk_eq_zero sq hp hw (mul_eq_zero_rev sq h))

/-- BDI Theorem 14.6 for the two nonsigned cases, including a zero half. -/
theorem smaller_nullity {a b w : Tower ℝ 4} (hw : w ≠ 0) (ha : w * a = 0) (hb : w * b = 0)
    (hne : mk a b ≠ 0) (hn : b ≠ I 3 * a) (hm : b ≠ -(I 3 * a)) :
    (Balanced a b → finrank ℝ (ann (mk a b)) = 12) ∧
    (¬ Balanced a b → finrank ℝ (ann (mk a b)) = 8) := by
  have hp : a - I 3 * b ≠ 0 := by
    intro h
    apply hm
    rw [sub_eq_zero.mp h, iota_mul_iota_mul, neg_neg]
  have hq : a + I 3 * b ≠ 0 := by
    intro h
    apply hn
    rw [eq_neg_of_add_eq_zero_left h, mul_neg, iota_mul_iota_mul, neg_neg]
  have hc : Chain (j := 3) w := fun ha => chain_orthogonal hw ha
  have dp := four hw hp (by rw [mul_sub, ha, killI hb, sub_zero])
  have dq := four hw hq (by rw [mul_add, ha, killI hb, add_zero])
  have dv : 4 ∣ finrank ℝ (ann (mk a b)) :=
    four_dvd_finrank_ker_mulLeft_of_ne_zero (k := 4) (by decide) hne
  constructor
  · intro h
    have lo := strict_graph hc hw ha hb hne hp hq h
    rw [dp,dq] at lo
    change 4 + 4 < finrank ℝ (ann (mk a b)) at lo
    have up : finrank ℝ (ann (mk a b)) + 20 ≤ 36 :=
      finrank_ker_mulLeft_add_le (n := 5) (by decide) _ hne
    have neq : finrank ℝ (ann (mk a b)) ≠ 16 := by
      intro he
      have m : Maximal (mk a b) := ⟨hne, by rw [he]; decide⟩
      obtain ⟨u,s,_,e⟩ := classified_three _ m
      have f : a = u := (mk_inj.mp e).1
      subst u
      cases s
      · exact hm (mk_inj.mp e).2
      · exact hn (mk_inj.mp e).2
    omega
  · intro h
    have lo := Submodule.finrank_mono (included hc hw ha hb hp hq)
    rw [graph_dim] at lo
    obtain ⟨ha1,hai⟩ := pure_pair hw ha
    obtain ⟨hb1,hbi⟩ := pure_pair hw hb
    have up := short_rank hne ha1 hai hb1 hbi h
    rw [dp,dq] at lo up
    change 4 + 4 ≤ finrank ℝ (ann (mk a b)) at lo
    change finrank ℝ (ann (mk a b)) ≤ 4 + 4 + 2 at up
    omega

open Classical in
/-- BDI Theorem 14.6. The nonzero common vector is given in the
intersection of the two left kernels. Test the signed cases first. -/
theorem level_five_nullity {a b w : Tower ℝ 4} (hw : w ≠ 0) (ha : a * w = 0)
    (hb : b * w = 0) (hne : mk a b ≠ 0) :
    finrank ℝ (ann (mk a b)) =
      if b = I 3 * a ∨ b = -(I 3 * a) then 16 else if Balanced a b then 12 else 8 := by
  classical
  have A := mul_eq_zero_rev sq ha
  have B := mul_eq_zero_rev sq hb
  split
  · next h =>
      have na : a ≠ 0 := by
        rintro rfl
        apply hne
        rcases h with h | h
        · rw [h, mul_zero]; rfl
        · rw [h, mul_zero, neg_zero]; rfl
      have mx : Maximal a := ⟨na, by rw [four hw na A]; decide⟩
      have top : Maximal (mk a b) := by
        apply (maximal_iff_branch (j := 3) (by decide) _).mpr
        rcases h with h | h
        · exact ⟨a,true,mx,by rw [h]; rfl⟩
        · exact ⟨a,false,mx,by rw [h]; rfl⟩
      have H : finrank ℝ (ann (mk a b)) + 20 = 36 := top.2
      omega
  · next h =>
      obtain ⟨hn,hm⟩ := not_or.mp h
      have e := smaller_nullity hw A B hne hn hm
      split
      · exact e.1 ‹_›
      · exact e.2 ‹_›

end CayleyDickson.Tower.ComplexAxis
