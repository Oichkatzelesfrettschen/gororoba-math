/- SPDX-License-Identifier: Apache-2.0 -/
module
public import GororobaMath.CayleyDickson.GramClip
public import GororobaMath.CayleyDickson.ImaginarySquare

/-!
# Attainment of the quartic comparison

A unit operand perpendicular to the complex line lifts to a normalized
pair with its quarter turn. The graph in the kernel controls the mixed
block outside the four-dimensional span of the complex line, the operand
and its quarter turn. Summing the column bounds loses at most four squared
coordinates. The clipped upper bound forces equality at the next level.
-/

@[expose] public section
namespace CayleyDickson.Tower.GramExtremum
variable {k : ℕ}
theorem spin {p q : Tower ℝ k} (hp : star p = -p) (hq : star q = -q) :
    gramEnd (mk q (-p)) = gramEnd (mk p q) := by
  apply LinearMap.ext
  intro z
  obtain ⟨x,y,rfl⟩ : ∃ x y : Tower ℝ k, z = mk x y := ⟨_, _, rfl⟩
  simp only [gramEnd_apply, star_mk, mk_mul_mk, star_add, star_sub, star_mul, star_neg,
    star_star, hp, hq, neg_neg, mk_inj, add_mul, mul_sub, mul_neg, neg_mul]
  simp only [mul_mul_eq_mul_mul_of_star_eq_neg hp, mul_mul_eq_mul_mul_of_star_eq_neg hq]
  constructor
  · linear_combination (norm := abel) mul_mul_add_mul_mul_eq p (star y) q
  · linear_combination (norm := abel) mul_mul_add_mul_mul_eq p (star x) q

theorem gpair (a x y : Tower ℝ k) :
    dot k (gramEnd a x) y = dot k (a*x) (a*y) := by
  rw [gramEnd_apply, (dot_mul_adjoint _ (star a) _ _).1, star_star]

theorem gsymm (a x y : Tower ℝ k) :
    dot k (gramEnd a x) y = dot k x (gramEnd a y) := by
  rw [gpair, (dot_mul_adjoint _ a x _).1, gramEnd_apply]

theorem dot_one_one (k : ℕ) : dot k (1 : Tower ℝ k) 1 = 1 := by
  rw [dot_one_right, re_one]

noncomputable abbrev J (k : ℕ) := mk (0 : Tower ℝ k) 1

theorem jdot (x y : Tower ℝ (k + 1)) : dot _ (J k*x) (J k*y) = dot _ x y := by
  have hj : star (J k) = -J k := star_mk_of_pure (by simp) _
  rw [(dot_mul_adjoint _ (J k) x _).1, hj, neg_mul, iota_mul_iota_mul, neg_neg]

theorem diagpair (a b x y : Tower ℝ k) :
    dot _ (gramEnd (mk a b) (mk x 0)) (mk y 0) =
      dot k (gramEnd a x) y + dot k (gramEnd b x) y := by
  have hd (u : Tower ℝ k) :
      dot _ (b * star u) (b * star u) = dot _ (b * u) (b * u) := by
    rw [dot_mul_self_comm b, dot_star_mul_self, dot_mul_self_comm]
  rw [gpair, gpair, gpair, mk_mul_mk, mk_mul_mk]
  simp only [star_zero, zero_mul, sub_zero, zero_add, dot_mk]
  have h := hd (x+y)
  simp only [star_add, mul_add, dot_add_left, dot_add_right] at h
  linarith only [h, hd x, hd y, dot_comm _ (b*star x) (b*star y), dot_comm _ (b*x) (b*y)]

theorem projLower (a u v w z : Tower ℝ k)
    (hu : dot k u u = 1) (hv : dot k v v = 1) (hw : dot k w w = 1) (hz : dot k z z = 1)
    (uv : dot k u v = 0) (uw : dot k u w = 0) (uz : dot k u z = 0)
    (vw : dot k v w = 0) (vz : dot k v z = 0) (wz : dot k w z = 0)
    (b : Tower ℝ k)
    (h : ∀ y, dot k y u = 0 → dot k y v = 0 → dot k y w = 0 → dot k y z = 0 →
      dot k b y = dot k a y) :
    dot k a a ≤ dot k b b + (dot k a u)^2 + (dot k a v)^2 + (dot k a w)^2 + (dot k a z)^2 := by
  let y := a - dot k a u • u - dot k a v • v - dot k a w • w - dot k a z • z
  have he : dot k b y = dot k a y := by
    apply h <;> simp only [y, dot_sub_left, dot_smul_left, dot_comm k v u, dot_comm k w u,
      dot_comm k z u, dot_comm k w v, dot_comm k z v, dot_comm k z w, hu, hv, hw, hz,
      uv, uw, uz, vw, vz, wz] <;> ring
  have hn := dot_self_nonneg (fun r : ℝ => mul_self_nonneg r) k (b-y)
  rw [dot_sub_left, dot_sub_right k b b y, dot_sub_right k y b y, dot_comm k y b, he] at hn
  simp only [y, dot_sub_left, dot_sub_right, dot_smul_left, dot_smul_right, dot_comm k v u,
    dot_comm k w u, dot_comm k z u, dot_comm k w v, dot_comm k z v, dot_comm k z w,
    dot_comm k u a, dot_comm k v a, dot_comm k w a, dot_comm k z a, hu, hv, hw, hz,
    uv, uw, uz, vw, vz, wz] at hn
  linarith only [hn]

/-- Orthogonality to the four special directions puts the signed graph in the kernel. -/
theorem column {a : Tower ℝ (k + 1)} (ha : dot _ a a = 1)
    (h1 : dot _ a 1 = 0) (hj : dot _ a (J k) = 0)
    (x : Tower ℝ (k + 1)) :
    let b := J k*a
    let g := gramEnd (mk a b) (mk x 0)
    8 * dot _ (gramEnd a x) (gramEnd a x) -
      4 * ((dot _ x 1)^2 + (dot _ x (J k))^2 + (dot _ x a)^2 + (dot _ x b)^2) ≤
      dot _ g g := by
  intro b g
  obtain ⟨p,q,he⟩ : ∃ p q : Tower ℝ k, a = mk p q := ⟨_,_,rfl⟩
  have hp : star p = -p := by
    apply star_eq_neg_of_re_eq_zero
    rw [he, dot_one_right, re_mk] at h1
    exact h1
  have hq : star q = -q := by
    apply star_eq_neg_of_re_eq_zero
    rw [he, dot_mk, dot_zero_right, zero_add, dot_one_right] at hj
    exact hj
  have spin' : gramEnd b = gramEnd a := by
    unfold b
    rw [he, iota_mul_mk_of_star_eq_neg hp hq, spin hp hq]
  have hs : star (J k) = -J k := star_mk_of_pure (by simp) _
  have ha' : star a = -a := by rw [he, star_mk_of_pure hp]
  have hJ : dot _ (J k) (J k) = 1 := by
    simpa using (jdot (k := k) 1 1).trans (dot_one_one _)
  have hJa : dot _ (J k) b = 0 := by
    simpa [b, dot_comm _ 1 a] using (jdot (k := k) 1 a).trans ((dot_comm _ 1 a).trans h1)
  have hJ1 : dot _ (1 : Tower ℝ (k+1)) (J k) = 0 := by
    rw [dot_comm, dot_one_right, re_mk, re_zero]
  have h1b : dot _ (1 : Tower ℝ (k+1)) b = 0 := by
    rw [dot_comm, show b = J k*a from rfl, (dot_mul_adjoint _ _ _ _).1, hs, mul_one,
      dot_neg_right, hj, neg_zero]
  have hab : dot _ a b = 0 := by
    have he' := (dot_mul_adjoint _ (J k) a a).1
    rw [hs, neg_mul, dot_neg_right, dot_comm _ (J k*a) a] at he'
    exact eq_zero_of_neg_eq (by exact he'.symm)
  have hg1 : gramEnd a 1 = 1 := by
    rw [gramEnd_apply, mul_one, (mul_star_eq_dot _ a).2, ha, one_smul]
  have hga : gramEnd a a = a := by
    rw [gramEnd_apply, ha', neg_mul, mul_self_of_star_eq_neg ha', ha]
    simp
  have comm (y : Tower ℝ (k+1)) : gramEnd a (J k*y) = J k*(gramEnd a y) := by
    rw [gramEnd_apply, gramEnd_apply, ha', neg_mul, neg_mul, he]
    rw [mul_iota_mul_of_pure hp hq, mul_neg, mul_iota_mul_of_pure hp hq, mul_neg]
    abel
  have hgj : gramEnd a (J k) = J k := by simpa [hg1] using comm 1
  have hgb : gramEnd a b = b := by rw [show b = J k*a from rfl, comm, hga]
  obtain ⟨u,v,huv⟩ : ∃ u v : Tower ℝ (k+1), g = mk u v := ⟨_,_,rfl⟩
  have hu (y : Tower ℝ (k+1)) : dot _ u y = dot _ ((2:ℝ) • gramEnd a x) y := by
    have h' := diagpair a b x y
    change dot _ g _ = _ at h'
    rw [huv, dot_mk, dot_zero_right, add_zero, spin'] at h'
    rw [dot_smul_left, h']; ring
  have hu' : u = (2:ℝ) • gramEnd a x := by
    apply sub_eq_zero.mp
    apply eq_zero_of_dot_self_eq_zero (fun r : ℝ => mul_self_nonneg r)
    rw [dot_sub_left, hu, sub_self]
  have H := projLower u 1 (J k) a b (dot_one_one _) hJ ha ((jdot a a).trans ha)
    hJ1 ((dot_comm _ _ _).trans h1) h1b ((dot_comm _ _ _).trans hj) hJa hab (star (J k)*v)
  have H' : dot _ u u ≤ dot _ (star (J k)*v) (star (J k)*v) + (dot _ u 1)^2 +
      (dot _ u (J k))^2 + (dot _ u a)^2 + (dot _ u b)^2 := by
    apply H
    intro y h₁ h₂ h₃ h₄
    have hy := mk_mul_iota_mul_mk_neg_iota_mul_eq_zero h1 hj h₁ h₂ h₃ h₄
    have hz := gpair (mk a b) (mk x 0) (mk y (-(J k*y)))
    change dot _ g _ = _ at hz
    rw [huv, dot_mk, dot_neg_right, hy, dot_zero_right] at hz
    rw [(dot_mul_adjoint _ _ _ _).1, star_star]
    linarith
  rw [dot_star_mul_self, jdot, hu'] at H'
  rw [huv, dot_mk, hu']
  simp only [dot_smul_left, dot_smul_right, gsymm a x 1, gsymm a x (J k),
    gsymm a x a, gsymm a x b, hg1, hgj, hga, hgb] at H' ⊢
  linarith

noncomputable def moment (a : Tower ℝ k) := (gram a * gram a).trace

theorem parseval (x : Tower ℝ k) :
    (∑ i, (dot k (e ℝ k i) x)^2) = dot k x x := by
  rw [dot_eq_sum_repr (x := x) (y := x)]
  exact Finset.sum_congr rfl fun i _ => by rw [dot_comm, dot_e_right, sq]

theorem ge (x : Tower ℝ k) (i j : BitVec k) :
    gram x i j = dot k (gramEnd x (e ℝ k i)) (e ℝ k j) := by
  rw [gpair]
  simp only [gram, Matrix.mul_apply, Matrix.transpose_apply, LinearMap.toMatrix_apply,
    mulLeft_apply, basis_apply]
  rw [← dot_eq_sum_repr]

theorem row (a : Tower ℝ k) (i : BitVec k) :
    (∑ j, gram a i j ^ 2) = dot k (gramEnd a (e ℝ k i)) (gramEnd a (e ℝ k i)) := by
  rw [← parseval]
  exact Finset.sum_congr rfl fun j _ => by rw [ge, dot_comm]

theorem moment_eq (a : Tower ℝ k) :
    moment a = ∑ i, dot k (gramEnd a (e ℝ k i)) (gramEnd a (e ℝ k i)) := by
  simp only [moment, Matrix.trace, Matrix.diag, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← row]
  exact Finset.sum_congr rfl fun j _ => by
    rw [sq, ge a j i, ge a i j, gpair, gpair, dot_comm]

theorem halvesSum (f : BitVec (k + 1) → ℝ) :
    (∑ i, f i) = (∑ i, f (BitVec.cons false i)) + ∑ i, f (BitVec.cons true i) := by
  rw [← (consEquiv k).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  rfl

theorem moment_low (a b : Tower ℝ k) :
    moment (mk a b) = 2 * ∑ i, dot _ (gramEnd (mk a b) (mk (e ℝ k i) 0))
      (gramEnd (mk a b) (mk (e ℝ k i) 0)) := by
  let G := gram (mk a b)
  let F (s t : Bool) := ∑ i, ∑ j, G (BitVec.cons s i) (BitVec.cons t j)^2
  have hdiag : F false false = F true true := by
    have he := (GramPrefix.diagonalBlock a b false).trans (GramPrefix.diagonalBlock a b true).symm
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      congrArg (· ^ 2) (congrFun (congrFun he i) j)
  have hm : F false true = F true false := by
    unfold F G
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [ge, ge, gpair, gpair, dot_comm]
  have el (i : BitVec k) : e ℝ (k+1) (BitVec.cons false i) = mk (e ℝ k i) 0 := by
    rw [e_succ_of_not_msb (by simp)]
    simp
  have h (s : Bool) : (∑ i, ∑ j, G (BitVec.cons s i) j ^ 2) = F s false + F s true := by
    unfold F
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => halvesSum _
  rw [moment_eq, halvesSum]
  simp_rw [← el, ← row]
  unfold G at h
  rw [h, h]
  linarith

theorem lowerLift {a : Tower ℝ (k + 1)} (ha : dot _ a a = 1)
    (h1 : dot _ a 1 = 0) (hj : dot _ a (J k) = 0) :
    16 * moment a - 32 ≤ moment (mk a (J k*a)) := by
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ => column ha h1 hj (e ℝ (k+1) i)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, parseval,
    parseval, parseval, parseval, jdot, ha, dot_one_one] at hh
  have hJ : dot _ (J k) (J k) = 1 := by simpa using (jdot (k := k) 1 1).trans (dot_one_one _)
  rw [moment_low, moment_eq]
  linarith only [hh,hJ]

theorem scale_moment (r : ℝ) (x : Tower ℝ k) :
    moment (r • x) = r^4 * moment x := by
  rw [moment_eq, moment_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [gramEnd_apply, star_smul', smul_mul_assoc', mul_smul_comm', dot_smul_left,
    dot_smul_right]
  ring

/-- The normalized lift realizes the comparison at the next level. -/
theorem liftWitness (n : ℕ) (a : Tower ℝ (n + 3)) (ha : dot _ a a = 1)
    (h1 : dot _ a 1 = 0) (hj : dot _ a (J (n + 2)) = 0)
    (he : 12 * moment a = (2 ^ (n + 3) : ℝ) ^ 2 + 32) :
    let w := Real.sqrt (1/2) • mk a (J (n+2)*a)
    dot _ w w = 1 ∧ dot _ w 1 = 0 ∧ dot _ w (J (n+3)) = 0 ∧
    moment w = 4 * moment a - 8 ∧ 12 * moment w = (2^(n+4):ℝ)^2 + 32 := by
  intro w
  have hr : Real.sqrt (1/2)^2 = 1/2 := Real.sq_sqrt (by norm_num)
  have hw : dot _ w w = 1 := by
    unfold w
    rw [dot_smul_left, dot_smul_right, dot_mk, jdot, ha]; nlinarith
  have hJ : dot _ (J (n+2)*a) 1 = 0 := by
    have hs : star (J (n+2)) = -J (n+2) := star_mk_of_pure (by simp) _
    rw [(dot_mul_adjoint _ _ _ _).1, hs, mul_one, dot_neg_right, hj, neg_zero]
  have hl : 4 * moment a - 8 ≤ moment w := by
    unfold w
    rw [scale_moment, show Real.sqrt (1/2)^4 = 1/4 by
      rw [show 4 = 2*2 by rfl, pow_mul, hr]; norm_num]
    linarith only [lowerLift ha h1 hj]
  have hu : 12 * moment w ≤ (2^(n+4):ℝ)^2 + 32 := (GramClip.quartic (n+1) w hw).1
  refine ⟨hw, ?_, ?_, ?_, ?_⟩
  · unfold w
    rw [dot_smul_left, one_eq_mk, dot_mk, h1, dot_zero_right, add_zero, mul_zero]
  · unfold w J
    rw [dot_smul_left, dot_mk, dot_zero_right, hJ, zero_add, mul_zero]
  · rw [pow_succ (2:ℝ) (n+3)] at hu
    linarith only [hl,hu,he]
  · rw [pow_succ (2:ℝ) (n+3)] at hu ⊢
    linarith only [hl,hu,he]

/-- The first witness is the adjoined unit of the quaternion algebra embedded in dimension eight. -/
theorem exists_witness (n : ℕ) :
    ∃ a : Tower ℝ (n+3), dot _ a a = 1 ∧ dot _ a 1 = 0 ∧ dot _ a (J (n+2)) = 0 ∧
      12 * moment a = (2^(n+3):ℝ)^2 + 32 := by
  induction n with
  | zero =>
    let a := mk (J 1) (0 : Tower ℝ 2)
    have hJ : dot _ (J 1) (J 1) = 1 := by simpa using (jdot (k := 1) 1 1).trans (dot_one_one _)
    have ha : dot _ a a = 1 := by rw [dot_mk, hJ, dot_zero_left, add_zero]
    refine ⟨a,ha,?_,?_,?_⟩
    · rw [dot_one_right, re_mk, re_mk, re_zero]
    · rw [dot_mk, dot_zero_right, dot_zero_left, add_zero]
    · rw [moment_eq]
      have hh (i : BitVec 3) : dot _ (gramEnd a (e ℝ 3 i)) (gramEnd a (e ℝ 3 i)) = 1 := by
        rw [gramEnd_apply, star_mul_mul_of_le_three le_rfl, ha, one_smul, dot_e_e, ite_eq_left rfl]
      simp_rw [hh]
      rw [Finset.sum_const, Finset.card_univ, card_bitVec]
      norm_num
  | succ n ih =>
    obtain ⟨a,ha,h1,hj,he⟩ := ih
    obtain ⟨hw,hw1,hwj,_,hwq⟩ := liftWitness n a ha h1 hj he
    exact ⟨_,hw,hw1,hwj,hwq⟩

/-- The largest trace of the square of the Gram matrix on the unit sphere. -/
theorem maximum (n : ℕ) :
    IsGreatest {s : ℝ | ∃ a : Tower ℝ (n + 3), dot _ a a = 1 ∧ (gram a * gram a).trace = s}
      ((((2 : ℝ) ^ (n + 3)) ^ 2 + 32) / 12) := by
  constructor
  · obtain ⟨a, ha, _, _, he⟩ := exists_witness n
    refine ⟨a, ha, ?_⟩
    unfold moment at he
    linarith
  · rintro _ ⟨a, ha, rfl⟩
    linarith only [(GramClip.quartic n a ha).1]

end CayleyDickson.Tower.GramExtremum
