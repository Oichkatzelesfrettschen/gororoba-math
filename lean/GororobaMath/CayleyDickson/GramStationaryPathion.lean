/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.NumberTheory.Zsqrtd.Basic
public import GororobaMath.CayleyDickson.BaseChange
public import GororobaMath.CayleyDickson.NewestLiftStationary
public import GororobaMath.CayleyDickson.ScalarMutation

/-!
# Ten stationary values of the normalized Gram moment in dimension 32

Convention: the product, the trace form `dot`, the ratio `R x = trace ((gramEnd x) ^ 2) / |x| ^ 4`
and `Stationary` are those of `NewestLiftStationary.lean`; the basis element `e R 5 p` has the
index `p.toNat`.

`exists_stationary_ratio_five` states that each of 32, 40, 296/7, 488/11, 136/3, 48, 56, 304/5, 64
and 88 is the ratio of a stationary point of `Tower ℝ 5`. The module does not state that no other
value occurs.

Mechanism. The first variation of the moment at `w` along `v` is `4 * dot 5 (gradient w) v`
(`variation_eq_dot_gradient`), with `gradient w` a sum of tower products over the basis, and
`dot 5 (gradient w) w` is the moment (`dot_gradient_self`). The squared length and the gradient
commute with a ring homomorphism into `ℝ`, so one identity over a ring with decidable equality
proves stationarity and gives the ratio (`stationary_map`). The ring is `ℤ` for nine of the points
and `ℤ√3` for the point of value 296/7. The kernel times are of Lean 4.38.0-rc2.

`ci/gram_stationary_dim32.py` holds the same points, and one more of value 488/11 with coordinates
in `ℤ√2`, in an exact Python computation.
-/

@[expose] public section

namespace CayleyDickson.Tower.NewestLift

open GramExtremum

universe u

section Certificate

variable {R : Type u} [CommRing R] [StarRing R] {k : ℕ}

/-- The Gram operator `star x * (x * ·)` at the basis element of index `i`. -/
def gramColumn (x : Tower R k) (i : BitVec k) : Tower R k := star x * (x * e R k i)

/-- A quarter of the gradient of the moment: `variation w v = 4 * dot k (gradient w) v` over `ℝ`. -/
def gradient (x : Tower R k) : Tower R k := ∑ i, x * gramColumn x i * star (e R k i)

theorem dot_sum_left {ι : Type*} (s : Finset ι) (f : ι → Tower R k) (v : Tower R k) :
    dot k (∑ i ∈ s, f i) v = ∑ i ∈ s, dot k (f i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, dot_zero_left]
  | insert a s h ih => rw [Finset.sum_insert h, Finset.sum_insert h, dot_add_left, ih]

/-- The two halves of the first variation agree, since the Gram operator is symmetric. -/
theorem sum_dot_gramEnd_swap (w v : Tower ℝ k) :
    ∑ i, dot k (gramEnd w (e ℝ k i)) (star v * (w * e ℝ k i)) =
      ∑ i, dot k (gramEnd w (e ℝ k i)) (star w * (v * e ℝ k i)) := by
  have h := LinearMap.trace_mul_comm ℝ (mulLeft ℝ k (star w) * mulLeft ℝ k v) (gramEnd w)
  rw [trace_eq_sum_dot, trace_eq_sum_dot] at h
  refine (Finset.sum_congr rfl fun i _ => ?_).trans
    (h.trans (Finset.sum_congr rfl fun i _ => ?_))
  · change _ = dot k (star w * (v * gramEnd w (e ℝ k i))) (e ℝ k i)
    rw [(dot_mul_adjoint k (star w) _ _).1, star_star]
    exact (dot_mul_adjoint k v _ _).1.symm
  · change dot k (gramEnd w (star w * (v * e ℝ k i))) (e ℝ k i) = _
    rw [gsymm, dot_comm]

theorem variation_eq_dot_gradient (w v : Tower ℝ k) :
    variation w v = 4 * dot k (gradient w) v := by
  simp only [variation, gramPolar, dot_add_right, Finset.sum_add_distrib]
  rw [sum_dot_gramEnd_swap, gradient, dot_sum_left, ← two_mul, ← mul_assoc]
  norm_num only
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [gramEnd_apply, ← (dot_mul_adjoint k w _ _).1, dot_comm, (dot_mul_adjoint k v _ _).2, dot_comm,
    gramColumn]

/-- Euler's identity for the quartic moment. -/
theorem dot_gradient_self (w : Tower ℝ k) : dot k (gradient w) w = moment w := by
  rw [gradient, dot_sum_left, moment_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dot_comm, ← (dot_mul_adjoint k w _ _).2, dot_comm, (dot_mul_adjoint k w _ _).1, gramEnd_apply,
    gramColumn]

variable [TrivialStar R]

omit [StarRing R] [TrivialStar R] in
theorem dot_map (φ : R →+* ℝ) : ∀ (k : ℕ) (x y : Tower R k),
    dot k (map φ k x) (map φ k y) = φ (dot k x y)
  | 0, x, y => (_root_.map_mul φ (show R from x) (show R from y)).symm
  | k + 1, x, y => by
    obtain ⟨a, b⟩ := x
    obtain ⟨c, d⟩ := y
    change dot k (map φ k a) (map φ k c) + dot k (map φ k b) (map φ k d) =
      φ (dot k a c + dot k b d)
    rw [dot_map φ k, dot_map φ k, _root_.map_add]

omit [TrivialStar R] in
theorem map_sum (φ : R →+* ℝ) {ι : Type*} (s : Finset ι) (f : ι → Tower R k) :
    map φ k (∑ i ∈ s, f i) = ∑ i ∈ s, map φ k (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, map_zero]
  | insert a s h ih => rw [Finset.sum_insert h, Finset.sum_insert h, map_add, ih]

theorem gramColumn_map (φ : R →+* ℝ) (x : Tower R k) (i : BitVec k) :
    gramColumn (map φ k x) i = map φ k (gramColumn x i) := by
  rw [gramColumn, gramColumn, map_mul, map_mul, map_star, map_e]

theorem gradient_map (φ : R →+* ℝ) (x : Tower R k) :
    gradient (map φ k x) = map φ k (gradient x) := by
  rw [gradient, gradient, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_mul, map_star, map_e, gramColumn_map]

/-- An exact certificate over `R` gives a real stationary point: `n` is the squared length, and
`n • gradient x = m • x` is the equation `|x| ^ 2 ∇F = 4 F x`, whose pairing with `x` makes `m` the
moment. -/
theorem stationary_map (φ : R →+* ℝ) {x : Tower R k} {n m : R} (h0 : φ n ≠ 0)
    (hn : dot k x x = n) (hg : n • gradient x = m • x) :
    Stationary (map φ k x) ∧ ratio (map φ k x) = φ m / φ n ^ 2 := by
  have hd : dot k (map φ k x) (map φ k x) = φ n := by rw [dot_map, hn]
  have h (v : Tower ℝ k) : φ n * dot k (gradient (map φ k x)) v = φ m * dot k (map φ k x) v := by
    rw [← dot_smul_left, ← dot_smul_left, gradient_map, ← map_smul, ← map_smul, hg]
  have hm : moment (map φ k x) = φ m := by
    refine mul_left_cancel₀ h0 ?_
    rw [← dot_gradient_self, h, hd, mul_comm]
  refine ⟨(stationary_iff (hd ▸ h0)).mpr fun v => ?_, by rw [ratio, hm, hd]⟩
  rw [variation_eq_dot_gradient, hd, hm]
  linear_combination 4 * h v

end Certificate

section Points

/-- The element of level 5 with the listed coefficients. -/
def point (R : Type u) [CommRing R] [StarRing R] (l : List (BitVec 5 × R)) : Tower R 5 :=
  (l.map fun p => p.2 • e R 5 p.1).sum

/-- The certificate of a point with squared length `n` and moment `m`. -/
def Certificate {R : Type u} [CommRing R] [StarRing R] (x : Tower R 5) (n m : R) : Prop :=
  dot 5 x x = n ∧ n • gradient x = m • x

instance {R : Type u} [CommRing R] [StarRing R] [DecidableEq R] (x : Tower R 5) (n m : R) :
    Decidable (Certificate x n m) :=
  haveI (k : ℕ) : DecidableEq (Tower R k) := by
    induction k with
    | zero => exact inferInstanceAs (DecidableEq R)
    | succ k ih => exact inferInstanceAs (DecidableEq (CayleyDickson (Tower R k)))
  inferInstanceAs (Decidable (_ ∧ _))

theorem Certificate.exists_real {R : Type u} [CommRing R] [StarRing R] [TrivialStar R]
    {x : Tower R 5} {n m : R} (h : Certificate x n m) (φ : R →+* ℝ) {r : ℝ} (h0 : φ n ≠ 0)
    (hr : φ m / φ n ^ 2 = r) : ∃ y : Tower ℝ 5, Stationary y ∧ ratio y = r :=
  ⟨map φ 5 x, hr ▸ stationary_map φ h0 h.1 h.2⟩

/-- The ring `ℤ√3` with the identity as its star, in place of Mathlib's conjugation. -/
def SqrtThree : Type := ℤ√3

instance : CommRing SqrtThree := inferInstanceAs (CommRing (ℤ√3))

instance : DecidableEq SqrtThree := inferInstanceAs (DecidableEq (ℤ√3))

instance : StarRing SqrtThree := starRingOfComm

instance : TrivialStar SqrtThree := ⟨fun _ => rfl⟩

/-- The embedding of `ℤ√3` in `ℝ` that sends the root to `√3`. -/
noncomputable def SqrtThree.toReal : SqrtThree →+* ℝ :=
  Zsqrtd.lift ⟨√3, by rw [Real.mul_self_sqrt (by norm_num)]; norm_num⟩

/-- The point `-√3 e₁ + √3 e₂ + √3 e₉ + 2 e₂₅ + e₂₆` has squared length 14 and moment 8288:
128 level-5 products and 32 comparisons, 30 s in the kernel. -/
theorem certificate_296_7 : Certificate (point SqrtThree
    [(1, (⟨0, -1⟩ : ℤ√3)), (2, (⟨0, 1⟩ : ℤ√3)), (9, (⟨0, 1⟩ : ℤ√3)), (25, 2), (26, 1)])
    14 8288 := by
  decide +kernel

/-- Value 32 at an integer point: 128 level-5 products and 32 comparisons, 8 s in the kernel. -/
theorem certificate_32 : Certificate (point ℤ [(1, 1)]) 1 32 := by
  decide +kernel

/-- Value 40 at an integer point: 128 level-5 products and 32 comparisons, 8 s in the kernel. -/
theorem certificate_40 : Certificate (point ℤ [(1, 1), (26, 1)]) 2 160 := by
  decide +kernel

/-- Value 488/11 at an integer point: 128 level-5 products and 32 comparisons, 8 s in the kernel. -/
theorem certificate_488_11 : Certificate (point ℤ
    [(1, 4), (9, 3), (10, -3), (12, 3), (15, 1), (17, -3), (18, 3), (20, 1), (23, 3), (26, -4)])
    88 343552 := by
  decide +kernel

/-- Value 136/3 at an integer point: 128 level-5 products and 32 comparisons, 8 s in the kernel. -/
theorem certificate_136_3 : Certificate (point ℤ
    [(2, 1), (3, -2), (9, -1), (17, -1), (26, -1), (27, -2)]) 12 6528 := by
  decide +kernel

/-- Value 48 at an integer point: 128 level-5 products and 32 comparisons, 8 s in the kernel. -/
theorem certificate_48 : Certificate (point ℤ [(1, 1), (10, 1)]) 2 192 := by
  decide +kernel

/-- Value 56 at an integer point: 128 level-5 products and 32 comparisons, 8 s in the kernel. -/
theorem certificate_56 : Certificate (point ℤ [(1, 1), (18, 1)]) 2 224 := by
  decide +kernel

/-- Value 304/5 at an integer point: 128 level-5 products and 32 comparisons, 8 s in the kernel. -/
theorem certificate_304_5 : Certificate (point ℤ
    [(8, -2), (18, -1), (19, -1), (23, 1), (27, -1), (29, -1), (31, -1)]) 10 6080 := by
  decide +kernel

/-- Value 64 at an integer point: 128 level-5 products and 32 comparisons, 8 s in the kernel. -/
theorem certificate_64 : Certificate (point ℤ
    [(1, 1), (10, 1), (20, 1), (31, 1)]) 4 1024 := by
  decide +kernel

/-- Value 88 at an integer point: 128 level-5 products and 32 comparisons, 8 s in the kernel. -/
theorem certificate_88 : Certificate (point ℤ
    [(1, 1), (10, 1), (18, 1), (25, -1)]) 4 1408 := by
  decide +kernel

/-- Each of the ten values is the ratio of a stationary point in dimension 32. -/
theorem exists_stationary_ratio_five :
    ∀ r ∈ ({32, 40, 296 / 7, 488 / 11, 136 / 3, 48, 56, 304 / 5, 64, 88} : Set ℝ),
      ∃ x : Tower ℝ 5, Stationary x ∧ ratio x = r := by
  rintro r (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · exact certificate_32.exists_real (Int.castRingHom ℝ) (by norm_num) (by norm_num)
  · exact certificate_40.exists_real (Int.castRingHom ℝ) (by norm_num) (by norm_num)
  · exact certificate_296_7.exists_real SqrtThree.toReal
      (by rw [map_ofNat]; norm_num) (by rw [map_ofNat, map_ofNat]; norm_num)
  · exact certificate_488_11.exists_real (Int.castRingHom ℝ) (by norm_num) (by norm_num)
  · exact certificate_136_3.exists_real (Int.castRingHom ℝ) (by norm_num) (by norm_num)
  · exact certificate_48.exists_real (Int.castRingHom ℝ) (by norm_num) (by norm_num)
  · exact certificate_56.exists_real (Int.castRingHom ℝ) (by norm_num) (by norm_num)
  · exact certificate_304_5.exists_real (Int.castRingHom ℝ) (by norm_num) (by norm_num)
  · exact certificate_64.exists_real (Int.castRingHom ℝ) (by norm_num) (by norm_num)
  · exact certificate_88.exists_real (Int.castRingHom ℝ) (by norm_num) (by norm_num)

/-- The certificate rejects a changed moment; 8 s in the kernel. -/
theorem not_certificate_136_3 : ¬Certificate (point ℤ
    [(2, 1), (3, -2), (9, -1), (17, -1), (26, -1), (27, -2)]) 12 6529 := by
  decide +kernel

end Points

end CayleyDickson.Tower.NewestLift
