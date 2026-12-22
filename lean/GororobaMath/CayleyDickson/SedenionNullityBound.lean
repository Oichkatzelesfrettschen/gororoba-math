/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.Kaplansky
public import GororobaMath.CayleyDickson.PureDoublingTransport
public import GororobaMath.CayleyDickson.SingularKernel
public import GororobaMath.CayleyDickson.SplitKernelBlocks
public import GororobaMath.CayleyDickson.SplitNullCone
public import GororobaMath.CayleyDickson.StiefelRealZeroDivisor
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.LinearIndependent.BaseChange

/-!
# The nullity of a nonzero element of the sedenions over any field is at most ten

Convention: the product of `Tower K k` is the Cayley-Dickson product
`(p, q) (c, d) = (p c - star d q, d p + q star c)` of `GororobaMath.CayleyDickson.Basic`, with the
identity as the star of the field `K`, in which `2 ≠ 0`; `dot k` is the trace form, the sum of the
coordinate products, and an element is pure when `star x = -x`. The nullity of `z` is the dimension
of the kernel of left multiplication by `z`.

Over the reals the nullity of a nonzero element of level 4 is `0` or `4`. Over a field with
`I * I = -1` null elements exist and the nullity goes up to `10`, which is attained exactly at
`(p, I p)` and `(p, -I p)` with `p` pure, nonzero and null. The bound holds over every field in
which `2 ≠ 0`, since the nullity does not decrease under a field extension.

For pure `p` and `q` the nullity of `(p, q)` is the sum of the nullities of the blocks
`L p + I R q` and `L p - I R q` (`Tower.finrank_ker_mulLeft_mk_eq_add`). On the pure elements of its
kernel the first block is left multiplication by `a = p - I q` up to a multiple of `1`, so these
elements `x` satisfy `a x ∈ K 1`. At levels up to 3 the left inverse property
`star a * (a * x) = dot a a • x` puts such `x` on the line of `a` when `dot a a ≠ 0`, and in the
kernel of `L a` when `dot a a = 0` and `a ≠ 0`. At level 3 that kernel has dimension `4` and holds
an element with nonzero real part, so the block has nullity at most `4` whenever `a ≠ 0`. When
`a = 0` the block is a multiple of `x ↦ q x + x q`, whose kernel is the space orthogonal to `1` and
`q`, of dimension `6`. An element with a scalar part in `p` or `q` couples the blocks, and one half
of the coordinates of a kernel element then determines the other, so its nullity is at most `8`.

## Main results

* `Tower.two_mul_finrank_ker_kerBlock_le`, `Tower.finrank_ker_kerBlock_le_two`: the nullity of a
  block with `p - I q ≠ 0` at levels up to 3.
* `Tower.finrank_ker_kerBlock_add_two`: the nullity of a block with `p = I q`, at every level.
* `Tower.finrank_ker_mulLeft_mk_smul_self_of_null`,
  `Tower.finrank_ker_mulLeft_mk_smul_self_of_ne`: the nullity of `(p, I p)` is `10` for `p` null
  and `8` otherwise, for `p` pure and nonzero.
* `Tower.finrank_ker_mulLeft_mk_smul_self_ne_two_mul`: the one-block formula of the reals fails at
  `(p, I p)`; `Tower.exists_finrank_ker_mulLeft_eq_ten`: the value `10` occurs.
* `Tower.finrank_ker_mulLeft_le_ten_of_mul_self`, `Tower.finrank_ker_mulLeft_eq_ten_iff`: the bound
  and its equality case over a field with `I * I = -1`.
* `Tower.finrank_ker_mulLeft_le_finrank_ker_map`: the nullity does not decrease under a field
  extension, at every level.
* `Tower.finrank_ker_mulLeft_le_ten`: the bound over every field with `2 ≠ 0`.
-/

@[expose] public section

open Module

namespace CayleyDickson

namespace Tower

universe u v

section Coordinates

variable {R : Type u} [CommRing R] [StarRing R] [TrivialStar R] {k : ℕ}

/-- The element `x - re x` is pure. -/
theorem star_sub_re_smul_one (x : Tower R k) :
    star (x - re k x • (1 : Tower R k)) = -(x - re k x • (1 : Tower R k)) := by
  rw [star_sub, star_smul', star_one, star_eq_smul_one_sub x]
  module

end Coordinates

section Field

variable {K : Type u} [Field K] [StarRing K] [TrivialStar K] {k : ℕ}

theorem re_eq_zero_of_star_eq_neg (h2 : (2 : K) ≠ 0) {x : Tower K k} (hx : star x = -x) :
    re k x = 0 := by
  have h := congrArg (re k) (star_add_self k x)
  rw [hx, neg_add_cancel, re_zero, re_smul, re_one, mul_one] at h
  exact (mul_eq_zero.1 h.symm).resolve_left h2

omit [TrivialStar K] in
theorem mem_ker_dotLin_one {x : Tower K k} :
    x ∈ LinearMap.ker (dotLin k (1 : Tower K k)) ↔ re k x = 0 := by
  rw [LinearMap.mem_ker, dotLin_apply, dot_one_right]

omit [TrivialStar K] in
/-- A functional cuts the dimension of a subspace by at most one. -/
theorem finrank_le_finrank_inf_ker_add_one (S : Submodule K (Tower K k)) (f : Tower K k →ₗ[K] K) :
    finrank K S ≤ finrank K (S ⊓ LinearMap.ker f : Submodule K (Tower K k)) + 1 := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq S (LinearMap.ker f)
  have h2 := LinearMap.finrank_range_add_finrank_ker f
  have h3 : finrank K (LinearMap.range f) ≤ 1 :=
    (Submodule.finrank_le _).trans (finrank_self K).le
  have h4 := Submodule.finrank_le (S ⊔ LinearMap.ker f)
  omega

omit [TrivialStar K] in
/-- A functional that does not vanish on a subspace cuts its dimension by one. -/
theorem finrank_inf_ker_add_one {S : Submodule K (Tower K k)} {f : Tower K k →ₗ[K] K}
    {x : Tower K k} (hx : x ∈ S) (hf : f x ≠ 0) :
    finrank K (S ⊓ LinearMap.ker f : Submodule K (Tower K k)) + 1 = finrank K S := by
  refine le_antisymm ?_ (finrank_le_finrank_inf_ker_add_one S f)
  exact Submodule.finrank_lt_finrank_of_lt
    (lt_of_le_of_ne inf_le_left fun h => hf (LinearMap.mem_ker.1 (h.ge hx).2))

omit [TrivialStar K] in
theorem exists_dot_e_ne_zero {a : Tower K k} (ha : a ≠ 0) : ∃ i, dot k (e K k i) a ≠ 0 := by
  by_contra! h
  refine ha ((basis K k).ext_elem fun i => ?_)
  rw [← dot_e_right, dot_comm, h i, _root_.map_zero, Finsupp.zero_apply]

/-! ### The pure elements that left multiplication by a pure element sends to scalars -/

/-- The `x` of real part `0` with `a * x ∈ K 1`. -/
def scalarKer (a : Tower K k) : Submodule K (Tower K k) :=
  (Submodule.span K {(1 : Tower K k)}).comap (mulLeft K k a) ⊓
    LinearMap.ker (dotLin k (1 : Tower K k))

theorem exists_smul_eq_of_mem_scalarKer (hk : k ≤ 3) {a x : Tower K k} (ha : star a = -a)
    (hx : x ∈ scalarKer a) : ∃ s : K, s • (1 : Tower K k) = a * x ∧ -(s • a) = dot k a a • x := by
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 hx.1
  refine ⟨s, hs, ?_⟩
  rw [mulLeft_apply] at hs
  rw [← star_mul_mul_of_le_three hk a x, ← hs, ha, mul_smul_comm', mul_one, smul_neg]

theorem finrank_scalarKer_le_one (hk : k ≤ 3) {a : Tower K k} (ha : star a = -a)
    (hN : dot k a a ≠ 0) : finrank K (scalarKer a) ≤ 1 := by
  have h0 : a ≠ 0 := fun h => hN (by rw [h, dot_zero_left])
  rw [← finrank_span_singleton (K := K) h0]
  refine Submodule.finrank_mono fun x hx => ?_
  obtain ⟨s, -, hs⟩ := exists_smul_eq_of_mem_scalarKer hk ha hx
  refine Submodule.mem_span_singleton.2 ⟨(dot k a a)⁻¹ * -s, ?_⟩
  rw [mul_smul, neg_smul, hs, inv_smul_smul₀ hN]

theorem scalarKer_eq_of_null (hk : k ≤ 3) {a : Tower K k} (ha : star a = -a) (h0 : a ≠ 0)
    (hN : dot k a a = 0) :
    scalarKer a = LinearMap.ker (mulLeft K k a) ⊓ LinearMap.ker (dotLin k (1 : Tower K k)) := by
  ext x
  constructor
  · intro hx
    obtain ⟨s, hs, hs'⟩ := exists_smul_eq_of_mem_scalarKer hk ha hx
    rw [hN, zero_smul, neg_eq_zero, smul_eq_zero, or_iff_left h0] at hs'
    refine ⟨LinearMap.mem_ker.2 ?_, hx.2⟩
    rw [mulLeft_apply, ← hs, hs', zero_smul]
  · intro hx
    refine ⟨Submodule.mem_comap.2 ?_, hx.2⟩
    rw [LinearMap.mem_ker.1 hx.1]
    exact Submodule.zero_mem _

/-- At levels up to 3 the pure elements of the kernel of left multiplication by a pure, nonzero and
null element have dimension one less than half of `2 ^ k`. -/
theorem two_mul_finrank_pureKer_add_one (hk : k ≤ 3) (h2 : (2 : K) ≠ 0) {a : Tower K k}
    (ha : star a = -a) (h0 : a ≠ 0) (hN : dot k a a = 0) :
    2 * (finrank K (LinearMap.ker (mulLeft K k a) ⊓ LinearMap.ker (dotLin k (1 : Tower K k)) :
      Submodule K (Tower K k)) + 1) = 2 ^ k := by
  obtain ⟨i, hi⟩ := exists_dot_e_ne_zero h0
  rw [finrank_inf_ker_add_one (x := a * e K k i),
    two_mul_finrank_ker_mulLeft_of_dot_self_eq_zero hk h2 h0 hN]
  · have h := star_mul_mul_of_le_three hk a (e K k i)
    rwa [hN, zero_smul, ha, neg_mul, neg_eq_zero] at h
  · rw [dotLin_apply, dot_mul_left_of_star_eq_neg ha, mul_one]
    exact neg_ne_zero.2 hi

/-! ### The nullity of one block -/

theorem star_sub_smul_eq_neg (I : K) {p q : Tower K k} (hp : star p = -p) (hq : star q = -q) :
    star (p - I • q) = -(p - I • q) := by
  rw [star_sub, star_smul', hp, hq]
  module

theorem ker_kerBlock_inf_le (I : K) {p q : Tower K k} (hq : star q = -q) :
    LinearMap.ker (kerBlock I p q) ⊓ LinearMap.ker (dotLin k (1 : Tower K k)) ≤
      scalarKer (p - I • q) := by
  rintro x ⟨hx, hx1⟩
  refine ⟨?_, hx1⟩
  have h := LinearMap.mem_ker.1 hx
  rw [kerBlock_apply_of_star_eq_neg I hq
    (star_eq_neg_of_re_eq_zero (mem_ker_dotLin_one.1 hx1))] at h
  refine Submodule.mem_span_singleton.2 ⟨-(I * (2 * re k (q * x))), ?_⟩
  rw [mulLeft_apply, neg_smul]
  exact (eq_neg_of_add_eq_zero_left h).symm

/-- At levels up to 3 a block with `p - I q` nonzero and null has nullity at most half of
`2 ^ k`. -/
theorem two_mul_finrank_ker_kerBlock_le (hk : k ≤ 3) (h2 : (2 : K) ≠ 0) (I : K) {p q : Tower K k}
    (hp : star p = -p) (hq : star q = -q) (h0 : p - I • q ≠ 0)
    (hN : dot k (p - I • q) (p - I • q) = 0) :
    2 * finrank K (LinearMap.ker (kerBlock I p q)) ≤ 2 ^ k := by
  have ha := star_sub_smul_eq_neg I hp hq
  have h1 := finrank_le_finrank_inf_ker_add_one (LinearMap.ker (kerBlock I p q))
    (dotLin k (1 : Tower K k))
  have h3 := Submodule.finrank_mono (ker_kerBlock_inf_le I (p := p) hq)
  have h4 := two_mul_finrank_pureKer_add_one hk h2 ha h0 hN
  rw [← scalarKer_eq_of_null hk ha h0 hN] at h4
  omega

/-- At levels up to 3 a block with `p - I q` of nonzero norm has nullity at most `2`. -/
theorem finrank_ker_kerBlock_le_two (hk : k ≤ 3) (I : K) {p q : Tower K k}
    (hp : star p = -p) (hq : star q = -q) (hN : dot k (p - I • q) (p - I • q) ≠ 0) :
    finrank K (LinearMap.ker (kerBlock I p q)) ≤ 2 := by
  have h1 := finrank_le_finrank_inf_ker_add_one (LinearMap.ker (kerBlock I p q))
    (dotLin k (1 : Tower K k))
  have h3 := Submodule.finrank_mono (ker_kerBlock_inf_le I (p := p) hq)
  have h4 := finrank_scalarKer_le_one hk (star_sub_smul_eq_neg I hp hq) hN
  omega

/-- At level 3 a block with `p - I q ≠ 0` has nullity at most `4`. -/
theorem finrank_ker_kerBlock_le_four (h2 : (2 : K) ≠ 0) (I : K) {p q : Tower K 3}
    (hp : star p = -p) (hq : star q = -q) (h0 : p - I • q ≠ 0) :
    finrank K (LinearMap.ker (kerBlock I p q)) ≤ 4 := by
  by_cases hN : dot 3 (p - I • q) (p - I • q) = 0
  · have h := two_mul_finrank_ker_kerBlock_le le_rfl h2 I hp hq h0 hN
    omega
  · have h := finrank_ker_kerBlock_le_two le_rfl I hp hq hN
    omega

/-- The kernel of a block with `p = I q`, `q` pure and nonzero, is the space orthogonal to `1` and
`q`. -/
theorem ker_kerBlock_smul_eq (h2 : (2 : K) ≠ 0) {I : K} (hI : I * I = -1) {q : Tower K k}
    (hq : star q = -q) (h0 : q ≠ 0) :
    LinearMap.ker (kerBlock I (I • q) q) =
      LinearMap.ker (dotLin k (1 : Tower K k)) ⊓ LinearMap.ker (dotLin k q) := by
  have hI0 : I ≠ 0 := fun h => by simp [h] at hI
  ext x
  have hq0 := re_eq_zero_of_star_eq_neg h2 hq
  have hiff : x ∈ LinearMap.ker (kerBlock I (I • q) q) ↔
      (2 * re k x) • q - (2 * dot k x q) • (1 : Tower K k) = 0 := by
    rw [LinearMap.mem_ker, kerBlock_apply, smul_mul_assoc', ← smul_add, smul_eq_zero,
      or_iff_right hI0, mul_add_mul_of_re_eq_zero hq0, dot_comm]
  rw [hiff, Submodule.mem_inf, mem_ker_dotLin_one, LinearMap.mem_ker, dotLin_apply]
  constructor
  · intro h
    have hr := congrArg (re k) h
    rw [re_sub, re_smul, re_smul, re_one, hq0, mul_zero, zero_sub, mul_one, re_zero,
      neg_eq_zero] at hr
    rw [hr, zero_smul, sub_zero, smul_eq_zero, or_iff_left h0] at h
    exact ⟨(mul_eq_zero.1 h).resolve_left h2, (mul_eq_zero.1 hr).resolve_left h2⟩
  · rintro ⟨h, h'⟩
    rw [h, h', mul_zero, zero_smul, zero_smul, sub_zero]

/-- At every level a block with `p = I q`, `q` pure and nonzero, has nullity `2 ^ k - 2`. -/
theorem finrank_ker_kerBlock_add_two (h2 : (2 : K) ≠ 0) {I : K} (hI : I * I = -1) {q : Tower K k}
    (hq : star q = -q) (h0 : q ≠ 0) :
    finrank K (LinearMap.ker (kerBlock I (I • q) q)) + 2 = 2 ^ k := by
  have h1 := finrank_inf_ker_add_one (S := (⊤ : Submodule K (Tower K k)))
    (f := dotLin k (1 : Tower K k)) (x := 1) Submodule.mem_top (by
      rw [dotLin_apply, dot_one_right, re_one]
      exact one_ne_zero)
  rw [top_inf_eq, finrank_top, finrank_eq] at h1
  obtain ⟨i, hi⟩ := exists_dot_e_ne_zero h0
  have h3 := finrank_inf_ker_add_one (S := LinearMap.ker (dotLin k (1 : Tower K k)))
    (f := dotLin k q) (x := e K k i - re k (e K k i) • (1 : Tower K k))
    (mem_ker_dotLin_one.2 (re_eq_zero_of_star_eq_neg h2 (star_sub_re_smul_one _))) (by
      rw [_root_.map_sub, LinearMap.map_smul, dotLin_apply, dotLin_apply, dot_one_left,
        re_eq_zero_of_star_eq_neg h2 hq, smul_zero, sub_zero]
      exact hi)
  rw [ker_kerBlock_smul_eq h2 hI hq h0]
  omega

/-! ### The operands `(p, I p)` -/

theorem kerBlock_smul_self_apply {I : K} (hI : I * I = -1) (p x : Tower K k) :
    kerBlock I p (I • p) x = p * x - x * p := by
  rw [kerBlock_apply, mul_smul_comm', smul_smul, hI, neg_one_smul, sub_eq_add_neg]

omit [TrivialStar K] in
theorem sub_smul_smul_self {I : K} (hI : I * I = -1) (p : Tower K k) :
    p - I • (I • p) = (2 : K) • p := by
  rw [smul_smul, hI]
  module

theorem finrank_pureKer_kerBlock_smul_self_add_one {I : K} (hI : I * I = -1) (p : Tower K k) :
    finrank K (LinearMap.ker (kerBlock I p (I • p)) ⊓ LinearMap.ker (dotLin k (1 : Tower K k)) :
      Submodule K (Tower K k)) + 1 = finrank K (LinearMap.ker (kerBlock I p (I • p))) := by
  refine finrank_inf_ker_add_one (x := 1) ?_ ?_
  · rw [LinearMap.mem_ker, kerBlock_smul_self_apply hI, mul_one, one_mul, sub_self]
  · rw [dotLin_apply, dot_one_right, re_one]
    exact one_ne_zero

theorem star_smul_eq_neg (I : K) {p : Tower K k} (hp : star p = -p) : star (I • p) = -(I • p) := by
  rw [star_smul', hp, smul_neg]

/-- At levels up to 3 the commutator block `x ↦ p x - x p` of a pure, nonzero and null `p` has
nullity half of `2 ^ k`. -/
theorem two_mul_finrank_ker_kerBlock_smul_self (hk : k ≤ 3) (h2 : (2 : K) ≠ 0) {I : K}
    (hI : I * I = -1) {p : Tower K k} (hp : star p = -p) (h0 : p ≠ 0) (hN : dot k p p = 0) :
    2 * finrank K (LinearMap.ker (kerBlock I p (I • p))) = 2 ^ k := by
  refine le_antisymm (two_mul_finrank_ker_kerBlock_le hk h2 I hp (star_smul_eq_neg I hp) ?_ ?_) ?_
  · rw [sub_smul_smul_self hI]
    exact smul_ne_zero h2 h0
  · rw [sub_smul_smul_self hI, dot_smul_left, dot_smul_right, hN, mul_zero, mul_zero]
  · rw [← two_mul_finrank_pureKer_add_one hk h2 hp h0 hN,
      ← finrank_pureKer_kerBlock_smul_self_add_one hI p]
    have hle : LinearMap.ker (mulLeft K k p) ⊓ LinearMap.ker (dotLin k (1 : Tower K k)) ≤
        LinearMap.ker (kerBlock I p (I • p)) ⊓ LinearMap.ker (dotLin k (1 : Tower K k)) := by
      rintro x ⟨hx, hx1⟩
      refine ⟨LinearMap.mem_ker.2 ?_, hx1⟩
      have hpx : p * x = 0 := LinearMap.mem_ker.1 hx
      have hxp : x * p = 0 := by
        have h := congrArg star hpx
        rwa [star_mul, hp, star_eq_neg_of_re_eq_zero (mem_ker_dotLin_one.1 hx1), neg_mul_neg,
          star_zero] at h
      rw [kerBlock_smul_self_apply hI, hpx, hxp, sub_zero]
    have h := Submodule.finrank_mono hle
    omega

/-- At levels up to 3 the commutator block of a pure `p` of nonzero norm has nullity `2`. -/
theorem finrank_ker_kerBlock_smul_self_of_ne (hk : k ≤ 3) (h2 : (2 : K) ≠ 0) {I : K}
    (hI : I * I = -1) {p : Tower K k} (hp : star p = -p) (hN : dot k p p ≠ 0) :
    finrank K (LinearMap.ker (kerBlock I p (I • p))) = 2 := by
  have h0 : p ≠ 0 := fun h => hN (by rw [h, dot_zero_left])
  refine le_antisymm (finrank_ker_kerBlock_le_two hk I hp (star_smul_eq_neg I hp) ?_) ?_
  · rw [sub_smul_smul_self hI, dot_smul_left, dot_smul_right]
    exact mul_ne_zero h2 (mul_ne_zero h2 hN)
  · rw [← finrank_pureKer_kerBlock_smul_self_add_one hI p]
    have hle : Submodule.span K {p} ≤
        LinearMap.ker (kerBlock I p (I • p)) ⊓ LinearMap.ker (dotLin k (1 : Tower K k)) := by
      rw [Submodule.span_singleton_le_iff_mem]
      refine ⟨LinearMap.mem_ker.2 ?_, mem_ker_dotLin_one.2 (re_eq_zero_of_star_eq_neg h2 hp)⟩
      rw [kerBlock_smul_self_apply hI, sub_self]
    have h := Submodule.finrank_mono hle
    rw [finrank_span_singleton (K := K) h0] at h
    omega

/-- The nullity of `(p, I p)` at level 4 is `6` plus that of the commutator block. -/
theorem finrank_ker_mulLeft_mk_smul_self (h2 : (2 : K) ≠ 0) {I : K} (hI : I * I = -1)
    {p : Tower K 3} (hp : star p = -p) (h0 : p ≠ 0) :
    finrank K (LinearMap.ker (mulLeft K 4 (mk p (I • p)))) =
      finrank K (LinearMap.ker (kerBlock I p (I • p))) + 6 := by
  have hI0 : I ≠ 0 := fun h => by simp [h] at hI
  have h := finrank_ker_kerBlock_add_two h2 (I := -I) (by rw [neg_mul_neg, hI])
    (star_smul_eq_neg I hp) (smul_ne_zero hI0 h0)
  rw [smul_smul, neg_mul, hI, neg_neg, one_smul] at h
  rw [finrank_ker_mulLeft_mk_eq_add h2 hI hp (star_smul_eq_neg I hp)]
  omega

/-- The operand `(p, I p)` with `p` pure, nonzero and null has nullity `10`. -/
theorem finrank_ker_mulLeft_mk_smul_self_of_null (h2 : (2 : K) ≠ 0) {I : K} (hI : I * I = -1)
    {p : Tower K 3} (hp : star p = -p) (h0 : p ≠ 0) (hN : dot 3 p p = 0) :
    finrank K (LinearMap.ker (mulLeft K 4 (mk p (I • p)))) = 10 := by
  have h := two_mul_finrank_ker_kerBlock_smul_self le_rfl h2 hI hp h0 hN
  rw [finrank_ker_mulLeft_mk_smul_self h2 hI hp h0]
  omega

/-- The operand `(p, I p)` with `p` pure of nonzero norm has nullity `8`. -/
theorem finrank_ker_mulLeft_mk_smul_self_of_ne (h2 : (2 : K) ≠ 0) {I : K} (hI : I * I = -1)
    {p : Tower K 3} (hp : star p = -p) (hN : dot 3 p p ≠ 0) :
    finrank K (LinearMap.ker (mulLeft K 4 (mk p (I • p)))) = 8 := by
  have h0 : p ≠ 0 := fun h => hN (by rw [h, dot_zero_left])
  rw [finrank_ker_mulLeft_mk_smul_self h2 hI hp h0,
    finrank_ker_kerBlock_smul_self_of_ne le_rfl h2 hI hp hN]

/-- The one-block formula of the reals, nullity `2 * finrank ker (L p + I R q)`, fails over a field
with `I * I = -1`: at `(p, I p)` with `p` pure, nonzero and null the nullity is `10` and the blocks
have nullities `4` and `6`. -/
theorem finrank_ker_mulLeft_mk_smul_self_ne_two_mul (h2 : (2 : K) ≠ 0) {I : K} (hI : I * I = -1)
    {p : Tower K 3} (hp : star p = -p) (h0 : p ≠ 0) (hN : dot 3 p p = 0) :
    finrank K (LinearMap.ker (mulLeft K 4 (mk p (I • p)))) ≠
        2 * finrank K (LinearMap.ker (kerBlock I p (I • p))) ∧
      finrank K (LinearMap.ker (mulLeft K 4 (mk p (I • p)))) ≠
        2 * finrank K (LinearMap.ker (kerBlock (-I) p (I • p))) := by
  have h1 := two_mul_finrank_ker_kerBlock_smul_self le_rfl h2 hI hp h0 hN
  have h3 := finrank_ker_mulLeft_mk_smul_self_of_null h2 hI hp h0 hN
  have h4 := finrank_ker_mulLeft_mk_eq_add h2 hI hp (star_smul_eq_neg I hp)
  rw [h3] at h4 ⊢
  constructor <;> omega

/-- Over every field with `2 ≠ 0` and `I * I = -1` the nullity `10` occurs, at `(p, I p)` with
`p = e 1 + I e 2`. -/
theorem exists_finrank_ker_mulLeft_eq_ten (h2 : (2 : K) ≠ 0) {I : K} (hI : I * I = -1) :
    ∃ z : Tower K 4, finrank K (LinearMap.ker (mulLeft K 4 z)) = 10 := by
  have hs : ∀ j : BitVec 3, j ≠ 0#3 → star (e K 3 j) = -e K 3 j := fun j hj => by
    rw [star_e, ite_eq_right hj]
  have h11 : dot 3 (e K 3 1#3) (e K 3 1#3) = 1 := by rw [dot_e_e, ite_eq_left rfl]
  have h22 : dot 3 (e K 3 2#3) (e K 3 2#3) = 1 := by rw [dot_e_e, ite_eq_left rfl]
  have h12 : dot 3 (e K 3 1#3) (e K 3 2#3) = 0 := by rw [dot_e_e, ite_eq_right (by decide)]
  have h21 : dot 3 (e K 3 2#3) (e K 3 1#3) = 0 := by rw [dot_e_e, ite_eq_right (by decide)]
  refine ⟨_, finrank_ker_mulLeft_mk_smul_self_of_null h2 hI (p := e K 3 1#3 + I • e K 3 2#3)
    ?_ ?_ ?_⟩
  · rw [star_add, star_smul', hs _ (by decide), hs _ (by decide)]
    module
  · intro h
    have h' := congrArg (fun x => dot 3 x (e K 3 1#3)) h
    simp only [dot_add_left, dot_smul_left, h11, h21, dot_zero_left, mul_zero, add_zero] at h'
    exact one_ne_zero h'
  · simp only [dot_add_left, dot_add_right, dot_smul_left, dot_smul_right, h11, h12, h21, h22]
    linear_combination hI

/-! ### The bound -/

/-- An element `(a + p, b + q)` with scalars `a`, `b` that do not both vanish and pure `p`, `q` has
nullity at most `2 ^ k`, half of its dimension. -/
theorem finrank_ker_mulLeft_mk_add_le (h2 : (2 : K) ≠ 0) {I : K} (hI : I * I = -1) {a b : K}
    (hab : a ≠ 0 ∨ b ≠ 0) {p q : Tower K k} (hp : star p = -p) (hq : star q = -q) :
    finrank K (LinearMap.ker (mulLeft K (k + 1) (mk (a • 1 + p) (b • 1 + q)))) ≤ 2 ^ k := by
  have := invertibleOfNonzero h2
  have hI0 : I ≠ 0 := fun h => by simp [h] at hI
  have hne : a + I * b ≠ 0 ∨ a - I * b ≠ 0 := by
    by_contra! h
    have ha : a = 0 := (mul_eq_zero.1 (by linear_combination h.1 + h.2 : 2 * a = 0)).resolve_left h2
    have hb : b = 0 := by
      have h1 := h.1
      rw [ha, zero_add] at h1
      exact (mul_eq_zero.1 h1).resolve_left hI0
    exact hab.elim (· ha) (· hb)
  rw [← finrank_eq K k]
  rcases hne with h | h
  · refine LinearMap.finrank_le_finrank_of_injective
      (f := LinearMap.snd K _ _ ∘ₗ (splitCoord hI k).toLinearMap ∘ₗ Submodule.subtype _)
      ((injective_iff_map_eq_zero _).2 fun y hy => ?_)
    have hv : (splitCoord hI k y.1).2 = 0 := hy
    have h1 := ((mk_add_mul_eq_zero_iff hI a b hp hq y.1).1 y.2).1
    rw [hv, _root_.map_zero, add_zero, smul_eq_zero, or_iff_right h] at h1
    exact Subtype.ext ((splitCoord hI k).map_eq_zero_iff.1 (Prod.ext h1 hv))
  · refine LinearMap.finrank_le_finrank_of_injective
      (f := LinearMap.fst K _ _ ∘ₗ (splitCoord hI k).toLinearMap ∘ₗ Submodule.subtype _)
      ((injective_iff_map_eq_zero _).2 fun y hy => ?_)
    have hu : (splitCoord hI k y.1).1 = 0 := hy
    have h1 := ((mk_add_mul_eq_zero_iff hI a b hp hq y.1).1 y.2).2
    rw [hu, _root_.map_zero, zero_add, smul_eq_zero, or_iff_right h] at h1
    exact Subtype.ext ((splitCoord hI k).map_eq_zero_iff.1 (Prod.ext hu h1))

/-- A nonzero element of level 4 has nullity at most `8`, or it is `(p, I p)` or `(p, -I p)` with
`p` pure and nonzero. -/
theorem finrank_ker_mulLeft_le_eight_or (h2 : (2 : K) ≠ 0) {I : K} (hI : I * I = -1)
    {z : Tower K 4} (hz : z ≠ 0) :
    finrank K (LinearMap.ker (mulLeft K 4 z)) ≤ 8 ∨
      ∃ p : Tower K 3, star p = -p ∧ p ≠ 0 ∧ (z = mk p (I • p) ∨ z = mk p (-I • p)) := by
  obtain ⟨p, q, rfl⟩ : ∃ p q, z = mk p q := ⟨CayleyDickson.re (A := Tower K 3) z,
    CayleyDickson.im (A := Tower K 3) z, rfl⟩
  by_cases hab : re 3 p ≠ 0 ∨ re 3 q ≠ 0
  · left
    have h := finrank_ker_mulLeft_mk_add_le h2 hI hab (star_sub_re_smul_one p)
      (star_sub_re_smul_one q)
    rwa [add_sub_cancel, add_sub_cancel] at h
  · rw [not_or, not_not, not_not] at hab
    have hp := star_eq_neg_of_re_eq_zero hab.1
    have hq := star_eq_neg_of_re_eq_zero hab.2
    have hII : ∀ x : Tower K 3, I • (I • x) = -x := fun x => by rw [smul_smul, hI, neg_one_smul]
    by_cases h1 : p - I • q = 0
    · right
      have hpq := sub_eq_zero.1 h1
      have hqp : q = -I • p := by rw [hpq, neg_smul, hII, neg_neg]
      refine ⟨p, hp, fun h => hz ?_, Or.inr (by rw [← hqp])⟩
      rw [hqp, h, smul_zero]
      exact (zero_eq_mk 3).symm
    by_cases h3 : p - -I • q = 0
    · right
      have hpq := sub_eq_zero.1 h3
      have hqp : q = I • p := by rw [hpq, neg_smul, smul_neg, hII, neg_neg]
      refine ⟨p, hp, fun h => hz ?_, Or.inl (by rw [← hqp])⟩
      rw [hqp, h, smul_zero]
      exact (zero_eq_mk 3).symm
    left
    have h4 := finrank_ker_kerBlock_le_four h2 I hp hq h1
    have h5 := finrank_ker_kerBlock_le_four h2 (-I) hp hq h3
    rw [finrank_ker_mulLeft_mk_eq_add h2 hI hp hq]
    omega

/-- Over a field with `2 ≠ 0` and `I * I = -1` a nonzero element of level 4 has nullity at most
`10`. -/
theorem finrank_ker_mulLeft_le_ten_of_mul_self (h2 : (2 : K) ≠ 0) {I : K} (hI : I * I = -1)
    {z : Tower K 4} (hz : z ≠ 0) : finrank K (LinearMap.ker (mulLeft K 4 z)) ≤ 10 := by
  have hI' : -I * -I = -1 := by rw [neg_mul_neg, hI]
  rcases finrank_ker_mulLeft_le_eight_or h2 hI hz with h | ⟨p, hp, h0, rfl | rfl⟩
  · omega
  all_goals by_cases hN : dot 3 p p = 0
  · exact (finrank_ker_mulLeft_mk_smul_self_of_null h2 hI hp h0 hN).le
  · rw [finrank_ker_mulLeft_mk_smul_self_of_ne h2 hI hp hN]
    omega
  · exact (finrank_ker_mulLeft_mk_smul_self_of_null h2 hI' hp h0 hN).le
  · rw [finrank_ker_mulLeft_mk_smul_self_of_ne h2 hI' hp hN]
    omega

/-- Over a field with `2 ≠ 0` and `I * I = -1` the elements of level 4 with nullity `10` are
`(p, I p)` and `(p, -I p)` with `p` pure, nonzero and null. -/
theorem finrank_ker_mulLeft_eq_ten_iff (h2 : (2 : K) ≠ 0) {I : K} (hI : I * I = -1)
    (z : Tower K 4) :
    finrank K (LinearMap.ker (mulLeft K 4 z)) = 10 ↔
      ∃ p : Tower K 3, star p = -p ∧ p ≠ 0 ∧ dot 3 p p = 0 ∧
        (z = mk p (I • p) ∨ z = mk p (-I • p)) := by
  have hI' : -I * -I = -1 := by rw [neg_mul_neg, hI]
  constructor
  · intro h
    have hz : z ≠ 0 := by
      rintro rfl
      have h0 : mulLeft K 4 0 = 0 := LinearMap.ext fun y => zero_mul y
      rw [h0, LinearMap.ker_zero, finrank_top, finrank_eq] at h
      omega
    rcases finrank_ker_mulLeft_le_eight_or h2 hI hz with h8 | ⟨p, hp, h0, hzp⟩
    · omega
    refine ⟨p, hp, h0, ?_, hzp⟩
    by_contra hN
    rcases hzp with rfl | rfl
    · rw [finrank_ker_mulLeft_mk_smul_self_of_ne h2 hI hp hN] at h
      omega
    · rw [finrank_ker_mulLeft_mk_smul_self_of_ne h2 hI' hp hN] at h
      omega
  · rintro ⟨p, hp, h0, hN, rfl | rfl⟩
    · exact finrank_ker_mulLeft_mk_smul_self_of_null h2 hI hp h0 hN
    · exact finrank_ker_mulLeft_mk_smul_self_of_null h2 hI' hp h0 hN

end Field

/-! ### Extension of the field -/

section Extension

variable {K : Type u} {L : Type v} [Field K] [StarRing K] [TrivialStar K] [Field L] [StarRing L]
  [TrivialStar L] [Algebra K L] {k : ℕ}

omit [TrivialStar K] [TrivialStar L] in
theorem equivFun_map (x : Tower K k) :
    (basis L k).equivFun (map (algebraMap K L) k x) = algebraMap K L ∘ (basis K k).equivFun x := by
  funext i
  rw [Function.comp_apply, Basis.equivFun_apply, Basis.equivFun_apply, repr_map]

omit [TrivialStar K] [TrivialStar L] in
theorem map_algebraMap_ne_zero {x : Tower K k} (hx : x ≠ 0) : map (algebraMap K L) k x ≠ 0 := by
  intro h
  refine hx ((basis K k).equivFun.map_eq_zero_iff.1 (funext fun i => ?_))
  have hi := congrFun (equivFun_map (L := L) x) i
  rw [h, _root_.map_zero, Pi.zero_apply, Function.comp_apply] at hi
  exact (algebraMap K L).injective (hi.symm.trans (_root_.map_zero _).symm)

/-- The nullity of left multiplication does not decrease under an extension of the field. -/
theorem finrank_ker_mulLeft_le_finrank_ker_map (z : Tower K k) :
    finrank K (LinearMap.ker (mulLeft K k z)) ≤
      finrank L (LinearMap.ker (mulLeft L k (map (algebraMap K L) k z))) := by
  let b := finBasis K (LinearMap.ker (mulLeft K k z))
  have hb : LinearIndependent K fun i => (basis K k).equivFun (b i).1 :=
    (b.linearIndependent.map' (Submodule.subtype _) (Submodule.ker_subtype _)).map'
      (basis K k).equivFun.toLinearMap (LinearEquiv.ker _)
  have hL := (linearIndependent_algebraMap_comp_iff (S := L)).2 hb
  let w : Fin (finrank K (LinearMap.ker (mulLeft K k z))) →
      LinearMap.ker (mulLeft L k (map (algebraMap K L) k z)) := fun i =>
    ⟨map (algebraMap K L) k (b i).1, by
      have h : z * (b i).1 = 0 := (b i).2
      rw [LinearMap.mem_ker, mulLeft_apply, ← map_mul, h, map_zero]⟩
  have hw : LinearIndependent L w := by
    refine LinearIndependent.of_comp
      ((basis L k).equivFun.toLinearMap ∘ₗ Submodule.subtype _) ?_
    convert hL using 1
    funext i
    exact equivFun_map _
  simpa using hw.fintype_card_le_finrank

/-- Over every field with `2 ≠ 0` a nonzero element of level 4 has nullity at most `10`. -/
theorem finrank_ker_mulLeft_le_ten (h2 : (2 : K) ≠ 0) {z : Tower K 4} (hz : z ≠ 0) :
    finrank K (LinearMap.ker (mulLeft K 4 z)) ≤ 10 := by
  let : StarRing (AlgebraicClosure K) := starRingOfComm
  have : TrivialStar (AlgebraicClosure K) := ⟨fun _ => rfl⟩
  obtain ⟨I, hI⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : AlgebraicClosure K) two_pos
  have h2' : (2 : AlgebraicClosure K) ≠ 0 := by
    rw [← map_ofNat (algebraMap K (AlgebraicClosure K)) 2]
    exact (_root_.map_ne_zero _).2 h2
  exact (finrank_ker_mulLeft_le_finrank_ker_map (L := AlgebraicClosure K) z).trans
    (finrank_ker_mulLeft_le_ten_of_mul_self h2' (by rw [← sq, hI]) (map_algebraMap_ne_zero hz))

end Extension

end Tower

end CayleyDickson
