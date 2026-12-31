/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.LeftMulDeterminant
public import GororobaMath.CayleyDickson.LevelFiveCriterion
public import GororobaMath.CayleyDickson.PureKernelDot
public import GororobaMath.CayleyDickson.Strata

/-!
# The cofactor polynomial and the skew nullity along repeated doubling

Convention: the product of `Tower K k` is `(a, b) (c, d) = (a c - star d b, d a + b star c)` over
a field whose star is the identity, `Tower.dot` is the bilinear sum of the products of
corresponding coordinates, and `Tower.double j z` is `z` in the first half of `j` successive
doublings. The skew nullity of a pure `z` is the dimension of the kernel of `C_z`
(`Tower.czMatrix`), and `Tower.nullity` is that of left multiplication on the whole tower.

## Main results

* `Tower.cofactorAt_double`: with `Q = z . z`, `Q f(double j z) = ± (Q f(z)) ^ (2 ^ j)` for the
  cofactor polynomial `f` of each level.
* `Tower.cofactorAt_double_four`: from a sedenion `z`, where `f = Q G`, the value `j` levels up is
  `± Q ^ (2 ^ (j + 1) - 1) G ^ (2 ^ j)`.
* `Tower.finrank_pureKernel_eq_nullity_add_one`: if some kernel vector of `C_z` is not orthogonal
  to `z`, which holds for `Q ≠ 0`, the skew nullity is the nullity plus one.
* `Tower.nullity_eq_finrank_pureKernel_add_one`: if `z` is orthogonal to the kernel of `C_z`, the
  nullity is the skew nullity plus one. The two cases exhaust the pure elements.
* `Tower.finrank_pureKernel_mk_zero`, `Tower.finrank_pureKernel_mk_zero_of_orthogonal`: one
  doubling takes the skew nullity `h` to `2 h - 1` in the first case and to `2 h + 1` in the second.
* `Tower.finrank_pureKernel_double`, `Tower.finrank_pureKernel_double_of_orthogonal`: the closed
  forms after `j` doublings.
-/

@[expose] public section

namespace CayleyDickson

namespace Tower

universe u

open Module MvPolynomial PfaffianSixteen

section Ring

variable {R : Type u} [CommRing R] [StarRing R] [TrivialStar R] {k : ℕ}

/-- The element `z` in the first half of `j` successive doublings. -/
def double : (j : ℕ) → Tower R k → Tower R (k + j)
  | 0, z => z
  | j + 1, z => mk (double j z) 0

omit [TrivialStar R] in
theorem re_double {z : Tower R k} (hz : re k z = 0) : ∀ j, re (k + j) (double j z) = 0
  | 0 => hz
  | j + 1 => (re_mk (double j z) 0).trans (re_double hz j)

omit [TrivialStar R] in
theorem dot_double (z : Tower R k) :
    ∀ j, dot (k + j) (double j z) (double j z) = dot k z z
  | 0 => rfl
  | j + 1 => by
    change dot (k + j + 1) (mk (double j z) 0) (mk (double j z) 0) = dot k z z
    rw [dot_mk, dot_zero_left, add_zero, dot_double z j]

omit [TrivialStar R] in
/-- The first half of a kernel vector of `mk z 0` is a kernel vector of `z`. -/
theorem InPureKernel.fst {z a b : Tower R k} (h : InPureKernel (mk z 0) (mk a b)) :
    InPureKernel z a := by
  obtain ⟨h1, r, h⟩ := h
  rw [mk_mul_mk, one_eq_mk, smul_mk, smul_zero, mk_inj, mul_zero, sub_zero] at h
  exact ⟨h1, r, h.1⟩

omit [TrivialStar R] in
/-- Orthogonality of `z` to the kernel of `C_z` persists under doubling. -/
theorem dot_double_eq_zero {z : Tower R k} (ho : ∀ v, InPureKernel z v → dot k z v = 0) :
    ∀ j v, InPureKernel (double j z) v → dot (k + j) (double j z) v = 0
  | 0 => ho
  | j + 1 => by
    rintro ⟨a, b⟩ hv
    change dot (k + j + 1) (mk (double j z) 0) (mk a b) = 0
    rw [dot_mk, dot_zero_left, add_zero]
    exact dot_double_eq_zero ho j a (InPureKernel.fst hv)

/-- A pure `z` lies in the kernel of `C_z`. -/
theorem inPureKernel_self {z : Tower R k} (hz : re k z = 0) : InPureKernel z z := by
  refine ⟨hz, -dot k z z, ?_⟩
  have h := (mul_star_eq_dot k z).1
  rw [star_eq_neg_of_re_eq_zero hz, mul_neg] at h
  rw [neg_smul, ← h, neg_neg]

omit [TrivialStar R] in
theorem InPureKernel.mk_zero {z x : Tower R k} (h : InPureKernel z x) :
    InPureKernel (mk z 0) (mk x 0) := by
  obtain ⟨h1, r, h⟩ := h
  refine ⟨(re_mk x 0).trans h1, r, ?_⟩
  rw [mk_mul_mk, one_eq_mk, smul_mk, smul_zero, star_zero, zero_mul, sub_zero, zero_mul, zero_mul,
    add_zero, h]

omit [TrivialStar R] in
/-- A kernel vector that is not orthogonal to `z` persists under doubling. -/
theorem exists_dot_double_ne_zero {z : Tower R k} (hx : ∃ x, InPureKernel z x ∧ dot k z x ≠ 0) :
    ∀ j, ∃ x, InPureKernel (double j z) x ∧ dot (k + j) (double j z) x ≠ 0
  | 0 => hx
  | j + 1 => by
    obtain ⟨x, h, hd⟩ := exists_dot_double_ne_zero hx j
    refine ⟨mk x 0, h.mk_zero, ?_⟩
    change dot (k + j + 1) (mk (double j z) 0) (mk x 0) ≠ 0
    rwa [dot_mk, dot_zero_left, add_zero]

/-- On the kernel of `C_z` the product with `z` is the scalar `-(z . v)`. -/
theorem InPureKernel.mul_eq {z v : Tower R k} (hz : re k z = 0) (hv : InPureKernel z v) :
    z * v = (-dot k z v) • (1 : Tower R k) := by
  obtain ⟨-, r, h⟩ := hv
  have h1 := (dot_mul_adjoint k z v 1).1
  rw [h, star_eq_neg_of_re_eq_zero hz, mul_one, dot_neg_right, dot_smul_left, dot_one_right,
    re_one, mul_one, dot_comm] at h1
  rw [h, h1]

/-- The kernel of `C_z` as a submodule of the tower. -/
def pureKernel (z : Tower R k) : Submodule R (Tower R k) where
  carrier := {v | InPureKernel z v}
  add_mem' := InPureKernel.add
  zero_mem' := ⟨by rw [← dot_one_right, dot_zero_left], 0, by rw [mul_zero, zero_smul]⟩
  smul_mem' := by
    rintro c v ⟨hv, r, h⟩
    exact ⟨by rw [← dot_one_right, dot_smul_left, dot_one_right, hv, mul_zero], c * r,
      by rw [mul_smul_comm', h, smul_smul]⟩

theorem mem_pureKernel {z v : Tower R k} : v ∈ pureKernel z ↔ InPureKernel z v := Iff.rfl

end Ring

section Field

variable {K : Type u} [Field K]

/-- A linear form that does not vanish on `S` cuts out a subspace of one dimension less. -/
theorem finrank_eq_add_one_of_mem_iff {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {S T : Submodule K V} (f : V →ₗ[K] K)
    (hT : ∀ v, v ∈ T ↔ v ∈ S ∧ f v = 0) (hx : ∃ x ∈ S, f x ≠ 0) :
    finrank K S = finrank K T + 1 := by
  obtain ⟨x, hxS, hx⟩ := hx
  have h1 := LinearMap.finrank_range_add_finrank_ker (f.domRestrict S)
  have h2 : LinearMap.range (f.domRestrict S) = ⊤ :=
    LinearMap.range_eq_top.2 (LinearMap.surjective fun h =>
      hx (LinearMap.congr_fun h ⟨x, hxS⟩))
  have h3 : LinearMap.ker (f.domRestrict S) = T.comap S.subtype := by
    ext v
    rw [LinearMap.mem_ker, Submodule.mem_comap, LinearMap.domRestrict_apply, hT]
    exact ⟨fun h => ⟨v.2, h⟩, fun h => h.2⟩
  rw [h2, finrank_top, finrank_self, h3,
    (Submodule.comapSubtypeEquivOfLe fun v hv => ((hT v).1 hv).1).finrank_eq] at h1
  omega

variable [StarRing K] [TrivialStar K] {k : ℕ}

/-- The submodule `pureKernel z` has the dimension of the kernel of the matrix `C_z`. -/
theorem finrank_pureKernel (z : Tower K k) :
    finrank K (pureKernel z) = finrank K (LinearMap.ker (czMatrix z).mulVecLin) := by
  classical
  let F : Tower K k →ₗ[K] (NonzeroIndex k → K) := LinearMap.pi fun c => (basis K k).coord c.1
  have hF : ∀ v ∈ pureKernel z, F v ∈ LinearMap.ker (czMatrix z).mulVecLin :=
    fun v hv => by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      exact (inPureKernel_iff hv.1).1 hv
  refine (LinearEquiv.ofBijective (F.restrict hF) ⟨?_, ?_⟩).finrank_eq
  · rw [injective_iff_map_eq_zero]
    rintro ⟨v, hv⟩ h
    refine Subtype.ext ((basis K k).ext_elem fun c => ?_)
    rw [Submodule.coe_zero, _root_.map_zero, _root_.zero_apply]
    by_cases hc : c = 0#k
    · rw [hc, ← re_eq_repr_zero, hv.1]
    · exact congrFun (congrArg Subtype.val h) ⟨c, hc⟩
  · rintro ⟨w, hw⟩
    let v : Tower K k := ofVector fun c => if h : c = 0#k then 0 else w ⟨c, h⟩
    have h0 : re k v = 0 := by rw [re_eq_repr_zero, repr_ofVector, dite_eq_left rfl]
    have hv : F v = w := funext fun c => (repr_ofVector _ c.1).trans (dite_eq_right c.2)
    refine ⟨⟨v, (inPureKernel_iff h0).2 ?_⟩, Subtype.ext hv⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← hv] at hw
    exact hw

/-- If a kernel vector of `C_z` is not orthogonal to `z`, the skew nullity is the nullity plus
one. -/
theorem finrank_pureKernel_eq_nullity_add_one {z : Tower K k} (hz : re k z = 0)
    (hx : ∃ x, InPureKernel z x ∧ dot k z x ≠ 0) :
    finrank K (pureKernel z) = nullity K k z + 1 := by
  have sz := star_eq_neg_of_re_eq_zero hz
  obtain ⟨x, hx, hd⟩ := hx
  let f : Tower K k →ₗ[K] K :=
    { toFun := dot k z
      map_add' := dot_add_right k z
      map_smul' := fun c v => dot_smul_right k c z v }
  refine finrank_eq_add_one_of_mem_iff f (fun v => ?_) ⟨x, hx, hd⟩
  rw [LinearMap.mem_ker, mulLeft_apply]
  constructor
  · intro h
    have h1 := (dot_mul_adjoint k z v x).1
    rw [h, dot_zero_left, sz, neg_mul, dot_neg_right, hx.mul_eq hz, dot_smul_right,
      dot_one_right, neg_mul, neg_neg] at h1
    have hv : InPureKernel z v :=
      ⟨(mul_eq_zero.1 h1.symm).resolve_left hd, 0, by rw [h, zero_smul]⟩
    have h2 := (dot_mul_adjoint k z v 1).1
    rw [h, dot_zero_left, sz, mul_one, dot_neg_right, dot_comm] at h2
    exact ⟨hv, neg_eq_zero.1 h2.symm⟩
  · rintro ⟨hv, h⟩
    change dot k z v = 0 at h
    rw [hv.mul_eq hz, h, neg_zero, zero_smul]

/-- If the kernel of left multiplication by a pure `z` is pure, `1` lies in the range. -/
theorem exists_mul_eq_one_of_ker_pure {z : Tower K k} (hz : re k z = 0)
    (h : ∀ v, z * v = 0 → re k v = 0) : ∃ w, z * w = 1 := by
  by_contra hn
  have h1 : (1 : Tower K k) ∉ LinearMap.range (mulLeft K k z) := fun ⟨w, hw⟩ => hn ⟨w, hw⟩
  obtain ⟨f, hf, hr⟩ := Submodule.exists_le_ker_of_notMem h1
  let x : Tower K k := ofVector fun c => f (basis K k c)
  have hx : ∀ v, dot k x v = f v := fun v => by
    conv_rhs => rw [← (basis K k).sum_repr v]
    rw [dot_eq_sum_repr, map_sum]
    exact Finset.sum_congr rfl fun c _ => by
      rw [repr_ofVector, _root_.map_smul, smul_eq_mul, mul_comm]
  have h2 : z * x = 0 := (basis K k).ext_elem fun c => by
    have hc : f (z * e K k c) = 0 := LinearMap.mem_ker.1 (hr ⟨e K k c, rfl⟩)
    rw [← dot_e_right, (dot_mul_adjoint k z x _).1, star_eq_neg_of_re_eq_zero hz, neg_mul,
      dot_neg_right, hx, hc, neg_zero, _root_.map_zero, _root_.zero_apply]
  exact hf (by rw [← hx, dot_one_right, h x h2])

/-- If a pure `z` is orthogonal to the kernel of `C_z`, so that `z . z = 0`, the nullity is the
skew nullity plus one. -/
theorem nullity_eq_finrank_pureKernel_add_one {z : Tower K k} (hz : re k z = 0)
    (ho : ∀ v, InPureKernel z v → dot k z v = 0) :
    nullity K k z = finrank K (pureKernel z) + 1 := by
  refine finrank_eq_add_one_of_mem_iff ((basis K k).coord 0#k) (fun v => ?_) ?_
  · rw [LinearMap.mem_ker, mulLeft_apply, Module.Basis.coord_apply, ← re_eq_repr_zero]
    exact ⟨fun hv => ⟨by rw [hv.mul_eq hz, ho v hv, neg_zero, zero_smul], hv.1⟩,
      fun hv => ⟨hv.2, 0, by rw [hv.1, zero_smul]⟩⟩
  · by_contra hn
    obtain ⟨w, hw⟩ := exists_mul_eq_one_of_ker_pure hz fun v hv => by
      by_contra h
      exact hn ⟨v, LinearMap.mem_ker.2 hv, by rwa [Module.Basis.coord_apply, ← re_eq_repr_zero]⟩
    have h1 := dot_mul_self_right k z w
    rw [hw, hz, mul_zero, dot_comm, dot_one_right] at h1
    have h2 : InPureKernel z w := ⟨h1, 1, by rw [hw, one_smul]⟩
    have h3 := h2.mul_eq hz
    rw [ho w h2, neg_zero, zero_smul, hw] at h3
    have h4 := congrArg (re k) h3
    rw [re_one, ← dot_one_right, dot_zero_left] at h4
    exact one_ne_zero h4

/-- The nullity doubles with each doubling. -/
theorem nullity_double {z : Tower K k} (hz : re k z = 0) :
    ∀ j, nullity K (k + j) (double j z) = 2 ^ j * nullity K k z
  | 0 => (one_mul _).symm
  | j + 1 => by
    have h := nullity_mk_zero_of_star_eq_neg (star_eq_neg_of_re_eq_zero (re_double hz j))
    change nullity K (k + j + 1) (mk (double j z) 0) = _
    rw [h, nullity_double hz j, pow_succ]
    ring

/-- If a kernel vector of `C_z` is not orthogonal to `z`, `j` doublings take the skew nullity `h`
to `2 ^ j (h - 1) + 1`. For `z . z ≠ 0` the vector `z` is one (`inPureKernel_self`). -/
theorem finrank_pureKernel_double {z : Tower K k} (hz : re k z = 0)
    (hx : ∃ x, InPureKernel z x ∧ dot k z x ≠ 0) (j : ℕ) :
    finrank K (pureKernel (double j z)) + 2 ^ j = 2 ^ j * finrank K (pureKernel z) + 1 := by
  rw [finrank_pureKernel_eq_nullity_add_one hz hx, finrank_pureKernel_eq_nullity_add_one
    (re_double hz j) (exists_dot_double_ne_zero hx j), nullity_double hz]
  ring

/-- For `z` orthogonal to the kernel of `C_z`, `j` doublings take the skew nullity `h` to
`2 ^ j (h + 1) - 1`. -/
theorem finrank_pureKernel_double_of_orthogonal {z : Tower K k} (hz : re k z = 0)
    (ho : ∀ v, InPureKernel z v → dot k z v = 0) (j : ℕ) :
    finrank K (pureKernel (double j z)) + 1 = 2 ^ j * (finrank K (pureKernel z) + 1) := by
  rw [← nullity_eq_finrank_pureKernel_add_one hz ho, ← nullity_eq_finrank_pureKernel_add_one
    (re_double hz j) (dot_double_eq_zero ho j), nullity_double hz]

/-- One doubling takes the skew nullity `h` to `2 h - 1` if a kernel vector is not orthogonal to
`z`. -/
theorem finrank_pureKernel_mk_zero {z : Tower K k} (hz : re k z = 0)
    (hx : ∃ x, InPureKernel z x ∧ dot k z x ≠ 0) :
    finrank K (pureKernel (mk z 0)) + 1 = 2 * finrank K (pureKernel z) := by
  have h : finrank K (pureKernel (mk z 0)) + 2 ^ 1 = 2 ^ 1 * finrank K (pureKernel z) + 1 :=
    finrank_pureKernel_double hz hx 1
  omega

/-- One doubling takes the skew nullity `h` to `2 h + 1` for `z` orthogonal to the kernel. -/
theorem finrank_pureKernel_mk_zero_of_orthogonal {z : Tower K k} (hz : re k z = 0)
    (ho : ∀ v, InPureKernel z v → dot k z v = 0) :
    finrank K (pureKernel (mk z 0)) = 2 * finrank K (pureKernel z) + 1 := by
  have h : finrank K (pureKernel (mk z 0)) + 1 = 2 ^ 1 * (finrank K (pureKernel z) + 1) :=
    finrank_pureKernel_double_of_orthogonal hz ho 1
  omega

/-- The value of the cofactor polynomial of the level at the coordinates of `z`. -/
noncomputable def cofactorAt (hk : 2 ≤ k) (z : Tower K k) : K :=
  evalAt (fun b => (basis K k).repr z b) (cofactorPolynomial k hk)

/-- The determinant of left multiplication by a pure `z` is the square of `(z . z) f(z)`. -/
theorem det_mulLeft_eq_cofactorAt (hk : 2 ≤ k) {z : Tower K k} (hz : re k z = 0) :
    LinearMap.det (mulLeft K k z) = (dot k z z * cofactorAt hk z) ^ 2 := by
  have h := det_mulLeft_ofVector hk (fun b => (basis K k).repr z b) (by rw [← re_eq_repr_zero, hz])
  rwa [ofVector_repr, ← dot_eq_sum_repr] at h

theorem det_mulLeft_double (z : Tower K k) :
    ∀ j, LinearMap.det (mulLeft K (k + j) (double j z)) = LinearMap.det (mulLeft K k z) ^ 2 ^ j
  | 0 => (pow_one _).symm
  | j + 1 => by
    change LinearMap.det (mulLeft K (k + j + 1) (mk (double j z) 0)) = _
    rw [det_mulLeft_mk_zero, det_mulLeft_double z j, ← pow_mul, pow_succ]

/-- Along repeated doubling `Q f` is raised to the power `2 ^ j`, up to sign. -/
theorem cofactorAt_double (hk : 2 ≤ k) {z : Tower K k} (hz : re k z = 0) (j : ℕ) :
    dot k z z * cofactorAt (hk.trans (Nat.le_add_right k j)) (double j z) =
        (dot k z z * cofactorAt hk z) ^ 2 ^ j ∨
      dot k z z * cofactorAt (hk.trans (Nat.le_add_right k j)) (double j z) =
        -(dot k z z * cofactorAt hk z) ^ 2 ^ j := by
  refine sq_eq_sq_iff_eq_or_eq_neg.1 ?_
  have h := det_mulLeft_double z j
  rw [det_mulLeft_eq_cofactorAt (hk.trans (Nat.le_add_right k j)) (re_double hz j), dot_double,
    det_mulLeft_eq_cofactorAt hk hz] at h
  rw [h, ← pow_mul, ← pow_mul, mul_comm 2]

omit [TrivialStar K] in
/-- The form `qv` of the coordinates of a pure sedenion is its dot square. -/
theorem qv_repr {z : Tower K 4} (hz : re 4 z = 0) :
    qv (fun n => (basis K 4).repr z (BitVec.ofNat 4 n)) = dot 4 z z := by
  have hu : (Finset.univ : Finset (BitVec 4)) = (Finset.range 16).image (BitVec.ofNat 4) := by
    decide
  have hi : Set.InjOn (BitVec.ofNat 4) (Finset.range 16 : Set ℕ) := by
    intro a ha b hb h
    have ha' := Finset.mem_range.1 ha
    have hb' := Finset.mem_range.1 hb
    have h1 := congrArg BitVec.toNat h
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at h1
  rw [dot_eq_sum_repr, hu, Finset.sum_image hi, Finset.sum_range_succ', qv]
  change _ = _ + (basis K 4).repr z 0#4 * (basis K 4).repr z 0#4
  rw [← re_eq_repr_zero, hz, mul_zero, add_zero]

/-- From a pure sedenion `z` with `Q = z . z ≠ 0` the cofactor polynomial takes the value
`± Q ^ (2 ^ (j + 1) - 1) G ^ (2 ^ j)` after `j` doublings, with `G = Q ^ 2 - 4 (U V - W ^ 2)`. -/
theorem cofactorAt_double_four {z : Tower K 4} (hz : re 4 z = 0) (hq : dot 4 z z ≠ 0) (j : ℕ) :
    cofactorAt (by omega) (double j z) = dot 4 z z ^ (2 ^ (j + 1) - 1) *
        gv (fun n => (basis K 4).repr z (BitVec.ofNat 4 n)) ^ 2 ^ j ∨
      cofactorAt (by omega) (double j z) = -(dot 4 z z ^ (2 ^ (j + 1) - 1) *
        gv (fun n => (basis K 4).repr z (BitVec.ofNat 4 n)) ^ 2 ^ j) := by
  have h4 : cofactorAt (by norm_num) z =
      dot 4 z z * gv (fun n => (basis K 4).repr z (BitVec.ofNat 4 n)) := by
    rw [cofactorAt, evalAt_cofactorPolynomial_four (by rw [← re_eq_repr_zero, hz]), qv_repr hz]
  have hp : (dot 4 z z * cofactorAt (by norm_num) z) ^ 2 ^ j = dot 4 z z *
      (dot 4 z z ^ (2 ^ (j + 1) - 1) *
        gv (fun n => (basis K 4).repr z (BitVec.ofNat 4 n)) ^ 2 ^ j) := by
    rw [h4, ← mul_assoc (dot 4 z z) (_ ^ _), mul_pow_sub_one (by positivity), ← mul_assoc,
      mul_pow, ← sq, ← pow_mul, ← pow_succ']
  refine (cofactorAt_double (by norm_num) hz j).imp (fun h => ?_) (fun h => ?_)
  · exact mul_left_cancel₀ hq (h.trans hp)
  · exact mul_left_cancel₀ hq (h.trans (by rw [hp, mul_neg]))

end Field

end Tower

end CayleyDickson
