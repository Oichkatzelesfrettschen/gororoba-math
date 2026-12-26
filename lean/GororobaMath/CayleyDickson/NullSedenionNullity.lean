/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.NullSedenionRank
public import GororobaMath.CayleyDickson.OctonionAssociatorPfaffian

/-!
# The nullity of a null sedenion

Convention: `Tower K k` is the Cayley-Dickson tower of `GororobaMath.CayleyDickson.Tower` over a
field `K` with `2 ≠ 0` whose star is the identity, `x = (a, b)` is a sedenion with `N(x) = 0`,
`a' = a - re a` and `b' = b - re b` are the pure parts, `L_x` is left multiplication by `x` and
`Y = ker (L_x L_x*)`, whose dimension is `2 dim assocSpace K 3 a b`
(`Tower.finrank_ker_mulLeft_comp_star_mk`).

For `re a ≠ 0` the nullity is `dim assocSpace K 3 a b`
(`Tower.finrank_ker_mulLeft_mk_eq_finrank_assocSpace`). Let `re a = 0`, so `x* = -x`. Polarizing the
closed form of `x (x* w)` gives, for `y = (p, q)` and `w = (c, d)`,

    x (y* w) + y (x* w) = 2 dot(x, y) w - ([a, d*, q] + [p, d*, b], [b, c*, p] + [q, c*, a]).

For `w` in `ker L_x` the associators vanish when `y` is `(a, 0)`, `(b, 0)` or `(0, 1)`, and
`x* w = 0`. So if one of `N(a)`, `dot a b`, `re b` is nonzero, `w` is the image under `L_x` of
a multiple of `y* w`, which lies in `Y`; hence `L_x` maps `Y` onto `ker L_x` and
`dim Y = 2 dim ker L_x`. The operands left are those with `a` and `b` pure and
`N(a) = N(b) = dot a b = 0`. There, when `1`, `a`, `b`, `a b` are independent, the halves of a
kernel element lie in their span, and comparing coefficients leaves the four generators `(a, b)`,
`(b, -a)`, `(a b, 0)`, `(0, a b)`.

So the nullity is `4` whenever `1`, `a'`, `b'`, `a' b'` are independent, and `6` when `1`, `a'`,
`b'` are independent, `a' b'` lies in their span and one of `re a`, `re b`, `N(a)`, `dot a b` is
nonzero. These are the rows of nullity `4` and `6` of rows A5-794 and A5-798 of
gororoba-quantum. The last condition cannot be dropped: over `F_3`, `F_5` and `F_7`
every sampled operand of the second kind with `a`, `b` pure and `N(a) = N(b) = dot a b = 0` has
nullity `8`, a finite check in `docs/archive/reviews/null-sedenion-nullity/checks.py` and not a
proof.

## Main results

* `Tower.finrank_ker_mulLeft_comp_star_of_re_eq_zero`: `dim Y = 2 dim ker L_x` for pure `x` at
  every level, given one `y` with `dot x y ≠ 0` and `x (y* w) = 2 dot(x, y) w` on `ker L_x`.
* `Tower.finrank_ker_mulLeft_mk_eq_finrank_assocSpace_of_re_eq_zero`: the nullity is
  `dim assocSpace K 3 a b` when `re a = 0` and one of `N(a)`, `dot a b`, `re b` is nonzero.
* `Tower.finrank_ker_mulLeft_mk_eq_four`: the nullity `4`.
* `Tower.finrank_ker_mulLeft_mk_eq_six`: the nullity `6`.
-/

@[expose] public section

open Module

namespace CayleyDickson

namespace Tower

variable {K : Type*} [Field K] [StarRing K] [TrivialStar K]

omit [TrivialStar K] in
private theorem mk_add_mk_add_mk (x₁ x₂ y₁ y₂ z₁ z₂ : Tower K 3) :
    mk x₁ x₂ + mk y₁ y₂ + mk z₁ z₂ = mk (x₁ + y₁ + z₁) (x₂ + y₂ + z₂) := rfl

omit [TrivialStar K] in
private theorem polarize {k : ℕ} {x y z w p q r s : Tower K k} (hz : z = x + y)
    (hs : s = p + q + r) (h : z * (star z * w) = dot k z z • w - s)
    (hx : x * (star x * w) = dot k x x • w - p) (hy : y * (star y * w) = dot k y y • w - q) :
    x * (star y * w) + y * (star x * w) = (2 * dot k x y) • w - r := by
  subst hz hs
  simp only [star_add, add_mul, mul_add, dot_add_left, dot_add_right] at h
  rw [dot_comm k y x] at h
  linear_combination (norm := module) h - hx - hy

omit [TrivialStar K] in
private theorem associator_add_add (a p u b q : Tower K 3) :
    associator (a + p) u (b + q) = associator a u b + associator p u q +
      (associator a u q + associator p u b) := by
  simp only [associator, add_mul, mul_add]
  abel

theorem mk_mul_star_mul_mk_polar (a b p q c d : Tower K 3) :
    mk a b * (star (mk p q) * mk c d) + mk p q * (star (mk a b) * mk c d) =
      (2 * dot 4 (mk a b) (mk p q)) • mk c d -
        mk (associator a (star d) q + associator p (star d) b)
          (associator b (star c) p + associator q (star c) a) := by
  have hs : mk (associator (a + p) (star d) (b + q)) (associator (b + q) (star c) (a + p)) =
      mk (associator a (star d) b) (associator b (star c) a) +
        mk (associator p (star d) q) (associator q (star c) p) +
        mk (associator a (star d) q + associator p (star d) b)
          (associator b (star c) p + associator q (star c) a) := by
    rw [mk_add_mk_add_mk, associator_add_add, associator_add_add]
  exact polarize (k := 3 + 1) (mk_add_mk a b p q).symm hs (mk_mul_star_mul_mk (a + p) (b + q) c d)
    (mk_mul_star_mul_mk a b c d) (mk_mul_star_mul_mk p q c d)

/-- At every level, `dim ker (L_x L_x*) = 2 dim ker L_x` for pure `x` once some `y` with
`dot x y ≠ 0` satisfies `x (y* w) = 2 dot(x, y) w` on `ker L_x`. -/
theorem finrank_ker_mulLeft_comp_star_of_re_eq_zero (h2 : (2 : K) ≠ 0) {k : ℕ} {x y : Tower K k}
    (hx : re k x = 0) (hdot : dot k x y ≠ 0)
    (hy : ∀ w, x * w = 0 → x * (star y * w) = (2 * dot k x y) • w) :
    finrank K (LinearMap.ker (mulLeft K k x ∘ₗ mulLeft K k (star x))) =
      2 * finrank K (LinearMap.ker (mulLeft K k x)) := by
  have hstar : star x = -x := star_eq_neg_of_re_eq_zero hx
  set Y := LinearMap.ker (mulLeft K k x ∘ₗ mulLeft K k (star x)) with hY
  have hmem : ∀ v, v ∈ Y ↔ x * (x * v) = 0 := by
    intro v
    rw [hY, LinearMap.mem_ker, LinearMap.comp_apply, mulLeft_apply, mulLeft_apply, hstar, neg_mul,
      mul_neg, neg_eq_zero]
  have hle : LinearMap.ker (mulLeft K k x) ≤ Y := by
    intro v hv
    rw [LinearMap.mem_ker, mulLeft_apply] at hv
    rw [hmem, hv, mul_zero]
  have hrange : LinearMap.range ((mulLeft K k x).domRestrict Y) =
      LinearMap.ker (mulLeft K k x) := by
    apply le_antisymm
    · rintro _ ⟨⟨v, hv⟩, rfl⟩
      rw [LinearMap.mem_ker, LinearMap.domRestrict_apply, mulLeft_apply, mulLeft_apply]
      exact (hmem v).1 hv
    · intro w hw
      rw [LinearMap.mem_ker, mulLeft_apply] at hw
      have hc : 2 * dot k x y ≠ 0 := mul_ne_zero h2 hdot
      have hxy := hy w hw
      refine ⟨⟨(2 * dot k x y)⁻¹ • (star y * w), ?_⟩, ?_⟩
      · rw [hmem, mul_smul_comm', hxy, smul_smul, inv_mul_cancel₀ hc, one_smul, hw]
      · rw [LinearMap.domRestrict_apply, mulLeft_apply, mul_smul_comm', hxy, smul_smul,
          inv_mul_cancel₀ hc, one_smul]
  have hrn := LinearMap.finrank_range_add_finrank_ker ((mulLeft K k x).domRestrict Y)
  rw [hrange, LinearMap.ker_domRestrict,
    LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe hle)] at hrn
  omega

private theorem finrank_ker_mulLeft_comp_star_of_halves (h2 : (2 : K) ≠ 0) {k : ℕ}
    {x y : Tower K (k + 1)} (hx : re (k + 1) x = 0) (hdot : dot (k + 1) x y ≠ 0)
    (hy : ∀ c d : Tower K k, x * mk c d = 0 →
      x * (star y * mk c d) = (2 * dot (k + 1) x y) • mk c d) :
    finrank K (LinearMap.ker (mulLeft K (k + 1) x ∘ₗ mulLeft K (k + 1) (star x))) =
      2 * finrank K (LinearMap.ker (mulLeft K (k + 1) x)) := by
  refine finrank_ker_mulLeft_comp_star_of_re_eq_zero h2 hx hdot ?_
  rintro ⟨c, d⟩ hw
  exact hy c d hw

private theorem star_mul_eq_zero {k : ℕ} {x w : Tower K k} (hx : re k x = 0) (hw : x * w = 0) :
    star x * w = 0 := by
  rw [star_eq_neg_of_re_eq_zero hx, neg_mul, hw, neg_zero]

omit [TrivialStar K] in
private theorem eq_zero_of_mul_eq {k : ℕ} {x v w s : Tower K k} (h : x * v = (0 : K) • w - s)
    (hv : v = 0) : s = 0 := by
  rw [hv, mul_zero, zero_smul, zero_sub] at h
  exact neg_eq_zero.1 h.symm

/-- For `re a = 0` the halves of a kernel element of a null sedenion lie in the associator space. -/
theorem halves_mem_assocSpace {a b c d : Tower K 3} (hN : dot 4 (mk a b) (mk a b) = 0)
    (ha : re 3 a = 0) (hw : mk a b * mk c d = 0) :
    c ∈ assocSpace K 3 a b ∧ d ∈ assocSpace K 3 a b := by
  have h := mk_mul_star_mul_mk a b c d
  rw [hN] at h
  have h' := eq_zero_of_mul_eq (k := 3 + 1) h (star_mul_eq_zero (k := 3 + 1) ha hw)
  obtain ⟨h1, h3⟩ := (mk_inj (k := 3)).1 (h'.trans (zero_eq_mk 3))
  rw [associator_star_middle, neg_eq_zero] at h1 h3
  rw [associator_swap_outer, neg_eq_zero] at h3
  exact ⟨mem_assocSpace_iff_associator.2 h3, mem_assocSpace_iff_associator.2 h1⟩

omit [TrivialStar K] in
private theorem eq_smul_of_add_eq {k : ℕ} {u v w x s : Tower K k} {t : K}
    (h : u + x * v = t • w - s) (hv : v = 0) (hs : s = 0) : u = t • w := by
  rwa [hv, hs, mul_zero, add_zero, sub_zero] at h

private theorem mul_star_mul_eq_smul {a b : Tower K 3} (hN : dot 4 (mk a b) (mk a b) = 0)
    (ha : re 3 a = 0) (p q : Tower K 3) (hpq : ∀ u, associator a u b = 0 →
      associator a u q + associator p u b = 0 ∧ associator b u p + associator q u a = 0)
    (c d : Tower K 3) (hw : mk a b * mk c d = 0) :
    mk a b * (star (mk p q) * mk c d) = (2 * dot 4 (mk a b) (mk p q)) • mk c d := by
  obtain ⟨hc, hd⟩ := halves_mem_assocSpace hN ha hw
  rw [mem_assocSpace_iff_associator] at hc hd
  have hc' : associator a (star c) b = 0 := by rw [associator_star_middle, hc, neg_zero]
  have hd' : associator a (star d) b = 0 := by rw [associator_star_middle, hd, neg_zero]
  refine eq_smul_of_add_eq (k := 3 + 1) (mk_mul_star_mul_mk_polar a b p q c d)
    (star_mul_eq_zero (k := 3 + 1) ha hw) ?_
  rw [(hpq _ hd').1, (hpq _ hc').2]
  exact (zero_eq_mk 3).symm

private theorem associator_self_outer (v u : Tower K 3) : associator v u v = 0 := by
  have h := associator_add_swap_left_of_le_three (le_refl 3) v u v
  rwa [associator_self_right_of_le_three le_rfl, add_zero] at h

theorem finrank_ker_mulLeft_mk_eq_finrank_assocSpace_of_re_eq_zero (h2 : (2 : K) ≠ 0)
    {a b : Tower K 3} (hN : dot 4 (mk a b) (mk a b) = 0) (ha : re 3 a = 0)
    (h : dot 3 a a ≠ 0 ∨ dot 3 a b ≠ 0 ∨ re 3 b ≠ 0) :
    finrank K (LinearMap.ker (mulLeft K 4 (mk a b))) = finrank K (assocSpace K 3 a b) := by
  have key : ∀ p q : Tower K 3, dot 4 (mk a b) (mk p q) ≠ 0 → (∀ u, associator a u b = 0 →
      associator a u q + associator p u b = 0 ∧ associator b u p + associator q u a = 0) →
      finrank K (LinearMap.ker (mulLeft K 4 (mk a b))) = finrank K (assocSpace K 3 a b) := by
    intro p q hdot hpq
    have h1 := finrank_ker_mulLeft_comp_star_of_halves (k := 3) h2 (x := mk a b) ha hdot
      (mul_star_mul_eq_smul hN ha p q hpq)
    rw [finrank_ker_mulLeft_comp_star_mk hN] at h1
    exact (Nat.eq_of_mul_eq_mul_left two_pos h1).symm
  have hzl : ∀ u v : Tower K 3, associator 0 u v = 0 := fun u v => by simp [associator]
  have hzr : ∀ u v : Tower K 3, associator u v 0 = 0 := fun u v => by simp [associator]
  rcases h with h | h | h
  · refine key a 0 (by rwa [dot_mk, dot_zero_right, add_zero]) fun u hu => ?_
    rw [hzr, hzl, hu, associator_swap_outer a u b, hu, neg_zero, add_zero]
    exact ⟨rfl, rfl⟩
  · refine key b 0 (by rwa [dot_mk, dot_zero_right, add_zero]) fun u _ => ?_
    rw [hzr, hzl, associator_self_outer, add_zero]
    exact ⟨rfl, rfl⟩
  · refine key 0 1 (by rwa [dot_mk, dot_zero_right, zero_add, dot_one_right]) fun u _ => ?_
    rw [hzr, hzl]
    simp [associator]

theorem finrank_ker_mulLeft_mk_le_four_of_isotropic (h2 : (2 : K) ≠ 0) {a b : Tower K 3}
    (ha : re 3 a = 0) (hb : re 3 b = 0) (haa : dot 3 a a = 0) (hbb : dot 3 b b = 0)
    (hab : dot 3 a b = 0) (hind : LinearIndependent K ![1, a, b, a * b]) :
    finrank K (LinearMap.ker (mulLeft K 4 (mk a b))) ≤ 4 := by
  have hN : dot 4 (mk a b) (mk a b) = 0 := by rw [dot_mk, haa, hbb, add_zero]
  have sa : star a = -a := star_eq_neg_of_re_eq_zero ha
  have sb : star b = -b := star_eq_neg_of_re_eq_zero hb
  have a2 : a * a = 0 := by
    rw [mul_self_eq_smul_sub, ha, haa, mul_zero, zero_smul, zero_smul, sub_zero]
  have b2 : b * b = 0 := by
    rw [mul_self_eq_smul_sub, hb, hbb, mul_zero, zero_smul, zero_smul, sub_zero]
  have ba : b * a = -(a * b) := by
    have h := mul_self_eq_smul_sub (a + b)
    rw [re_add, ha, hb, dot_add_left, dot_add_right, dot_add_right, dot_comm 3 b a, haa, hbb, hab]
      at h
    simp only [add_mul, mul_add, a2, b2, add_zero, zero_add, mul_zero, zero_smul, sub_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  have aab : a * (a * b) = 0 := by rw [left_alternative_three, a2, zero_mul]
  have abb : a * b * b = 0 := by rw [right_alternative_three, b2, mul_zero]
  have aba : a * b * a = 0 := by
    have h : b * a * a = 0 := by rw [right_alternative_three, a2, mul_zero]
    rwa [ba, neg_mul, neg_eq_zero] at h
  have bab : b * (a * b) = 0 := by
    have h : b * (b * a) = 0 := by rw [left_alternative_three, b2, zero_mul]
    rwa [ba, mul_neg, neg_eq_zero] at h
  have sab : star (a * b) = -(a * b) := by rw [star_mul, sa, sb, neg_mul_neg, ba]
  have hle : LinearMap.ker (mulLeft K 4 (mk a b)) ≤
      Submodule.span K (Set.range ![mk a b, mk b (-a), mk (a * b) 0, mk 0 (a * b)]) := by
    rintro ⟨c, d⟩ hw
    change mk a b * mk c d = 0 at hw
    obtain ⟨hc, hd⟩ := halves_mem_assocSpace hN ha hw
    rw [assocSpace_eq_span h2 ha hb hind, Submodule.mem_span_range_iff_exists_fun] at hc hd
    obtain ⟨f, rfl⟩ := hc
    obtain ⟨g, rfl⟩ := hd
    simp only [Fin.sum_univ_four, Matrix.cons_val] at hw ⊢
    rw [mk_mul_mk, zero_eq_mk 3, mk_inj] at hw
    simp only [star_add, star_smul', star_one, sa, sb, sab, add_mul, mul_add, smul_mul_assoc',
      mul_smul_comm', mul_one, one_mul, neg_mul, mul_neg, a2, b2, ba, aab, abb, aba, bab,
      smul_neg, neg_zero, smul_zero, add_zero, neg_neg] at hw
    obtain ⟨hw1, hw2⟩ := hw
    have e1 := Fintype.linearIndependent_iff.1 hind ![0, f 0, -g 0, f 2 + g 1] (by
      simp only [Fin.sum_univ_four, Matrix.cons_val]
      linear_combination (norm := module) hw1)
    have e2 := Fintype.linearIndependent_iff.1 hind ![0, g 0, f 0, f 1 - g 2] (by
      simp only [Fin.sum_univ_four, Matrix.cons_val]
      linear_combination (norm := module) hw2)
    have f0 : f 0 = 0 := e1 1
    have g0 : g 0 = 0 := e2 1
    have f2 : f 2 = -g 1 := eq_neg_of_add_eq_zero_left (e1 3)
    have f1 : f 1 = g 2 := sub_eq_zero.1 (e2 3)
    refine (Submodule.mem_span_range_iff_exists_fun K).2 ⟨![g 2, -g 1, f 3, g 3], ?_⟩
    simp only [Fin.sum_univ_four, Matrix.cons_val]
    change _ = mk _ _
    rw [smul_mk, smul_mk, smul_mk, smul_mk, mk_add_mk, mk_add_mk, mk_add_mk, mk_inj, f0, g0, f1, f2]
    constructor <;> module
  exact (Submodule.finrank_mono hle).trans ((finrank_range_le_card _).trans (by simp))

theorem finrank_ker_mulLeft_mk_eq_four (h2 : (2 : K) ≠ 0) {a b : Tower K 3}
    (hN : dot 4 (mk a b) (mk a b) = 0)
    (hind : LinearIndependent K ![1, a - re 3 a • 1, b - re 3 b • 1,
      (a - re 3 a • 1) * (b - re 3 b • 1)]) :
    finrank K (LinearMap.ker (mulLeft K 4 (mk a b))) = 4 := by
  have hdim : finrank K (assocSpace K 3 a b) = 4 := by
    rw [← assocSpace_sub_re]
    exact finrank_assocSpace_eq_four h2 (re_sub_re_smul_one a) (re_sub_re_smul_one b) hind
  by_cases ha : re 3 a = 0
  · by_cases h : dot 3 a a ≠ 0 ∨ dot 3 a b ≠ 0 ∨ re 3 b ≠ 0
    · rw [finrank_ker_mulLeft_mk_eq_finrank_assocSpace_of_re_eq_zero h2 hN ha h, hdim]
    · push Not at h
      obtain ⟨haa, hab, hb⟩ := h
      have hbb : dot 3 b b = 0 := by rwa [dot_mk, haa, zero_add] at hN
      apply le_antisymm
      · rw [ha, hb] at hind
        simp only [zero_smul, sub_zero] at hind
        exact finrank_ker_mulLeft_mk_le_four_of_isotropic h2 ha hb haa hbb hab hind
      · refine four_le_finrank_ker_mulLeft_of_generic hN ?_
        rw [Fintype.linearIndependent_iff]
        intro g hg
        simp only [Fin.sum_univ_three, Matrix.cons_val] at hg
        have := Fintype.linearIndependent_iff.1 hind
          ![-(g 2 * re 3 ((a - re 3 a • 1) * (b - re 3 b • 1))), g 0, g 1, g 2] (by
            simp only [Fin.sum_univ_four, Matrix.cons_val]
            linear_combination (norm := module) hg)
        intro i
        fin_cases i
        exacts [this 1, this 2, this 3]
  · rw [finrank_ker_mulLeft_mk_eq_finrank_assocSpace h2 hN ha, hdim]

theorem finrank_ker_mulLeft_mk_eq_six (h2 : (2 : K) ≠ 0) {a b : Tower K 3}
    (hN : dot 4 (mk a b) (mk a b) = 0)
    (hind : LinearIndependent K ![1, a - re 3 a • 1, b - re 3 b • 1]) {l m : K}
    (hrow : (a - re 3 a • 1) * (b - re 3 b • 1) - re 3 ((a - re 3 a • 1) * (b - re 3 b • 1)) • 1 =
      l • (a - re 3 a • 1) + m • (b - re 3 b • 1))
    (h : re 3 a ≠ 0 ∨ dot 3 a a ≠ 0 ∨ dot 3 a b ≠ 0 ∨ re 3 b ≠ 0) :
    finrank K (LinearMap.ker (mulLeft K 4 (mk a b))) = 6 := by
  have hdim : finrank K (assocSpace K 3 a b) = 6 := by
    rw [← assocSpace_sub_re]
    exact finrank_assocSpace_eq_six h2 (re_sub_re_smul_one a) (re_sub_re_smul_one b) hind hrow
  by_cases ha : re 3 a = 0
  · rw [finrank_ker_mulLeft_mk_eq_finrank_assocSpace_of_re_eq_zero h2 hN ha
      (h.resolve_left (fun h' => h' ha)), hdim]
  · rw [finrank_ker_mulLeft_mk_eq_finrank_assocSpace h2 hN ha, hdim]

end Tower

end CayleyDickson
