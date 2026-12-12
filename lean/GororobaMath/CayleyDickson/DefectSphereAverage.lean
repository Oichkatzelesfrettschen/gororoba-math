/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.Analysis.SphereMoments
public import GororobaMath.CayleyDickson.EuclideanTower
public import GororobaMath.CayleyDickson.AlignedPairTotal
public import GororobaMath.CayleyDickson.GramQuarticCoordinates
public import GororobaMath.CayleyDickson.TwoTermGramMoment

/-!
# The mean squared alternativity defect over the unit sphere

Convention: the product is that of `Tower ℝ k` with the basis `e` and the sign `Tower.negSign`;
`ofEuclidean` reads the Euclidean coordinate of index `p : BitVec k` as the coefficient of `e p`,
and an average over the unit sphere is the integral against `SphereMoment.sphereMeasure` divided
by its total mass `σ`.

For independent uniform unit vectors `a` and `b` of the real tower at level `k + 1`, with
`d = 2 ^ (k + 1)`, the mean of `|a (a b) - (a a) b| ^ 2` is
`(d - 2) (d - 4) (d - 8) / (d ^ 2 (d + 2))` (`integral_sphere_alternativityDefect`): `0` for the
doublings of the reals up to the octonions, and `7 / 24` for the sedenions.

The proof has two integrals. For fixed unit `a` the defect is the linear map `L_a L_a - L_(a a)`,
whose matrix is `1 - M_a` with `M_a = (L_a)ᵀ L_a` (`toMatrix_mulLeft_mul_self_sub_mulLeft`), so
the mean over `b` is `trace ((1 - M_a) ^ 2) / d = (trace (M_a ^ 2) - d) / d`, since
`trace M_a = d`. The mean of `trace (M_a ^ 2)` over `a` is a quartic sphere moment: the quartic
is a finite sum of products of four coordinate forms (`trace_gram_ofEuclidean_eq_sum`), so
`SphereMoment.quarticAverage_eq` evaluates it from its values `Q` at the basis vectors, `d`, and at
the sums and differences of two distinct basis vectors, `4 d + 8 N(i, j)` with `N` the aligned-pair
count (`sum_sq_twoTermGram`); a diagonal pair gives `Q (2 e_i) + Q 0 = 16 d`. The total of `N`
is `alignedPairTotal`, `2 (2 ^ k - 1) (2 ^ k - 2) (2 ^ k - 4)` at level `k + 1`
(`alignedPairTotal_succ`), and
`d (d + 2) ∫ trace (M_a ^ 2) = σ (d ^ 3 + 2 d ^ 2 + 4 T)` (`integral_sphere_trace_gram_mul_gram`)
with `σ` the total mass of the sphere.
-/

@[expose] public section

open MeasureTheory Metric Set Module Matrix
open scoped RealInnerProductSpace

namespace CayleyDickson.Tower

theorem finrank_euclidean_bitVec (k : ℕ) :
    finrank ℝ (EuclideanSpace ℝ (BitVec k)) = 2 ^ k := by
  rw [finrank_euclideanSpace, card_bitVec]

theorem dot_ofEuclidean {k : ℕ} (x y : EuclideanSpace ℝ (BitVec k)) :
    dot k (ofEuclidean x) (ofEuclidean y) = ⟪x, y⟫ := by
  rw [dot_eq_sum_repr, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [repr_ofEuclidean, repr_ofEuclidean, real_inner_eq_re_inner, RCLike.inner_apply,
    conj_trivial, RCLike.re_to_real]
  ring

theorem inner_basisFun {k : ℕ} (q : BitVec k) (x : EuclideanSpace ℝ (BitVec k)) :
    ⟪EuclideanSpace.basisFun (BitVec k) ℝ q, x⟫ = x q := by
  rw [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left, map_one, one_mul]

/-- The entry `(c, d)` of `M_a` is the trace form of the columns `a e_c` and `a e_d`. -/
theorem gram_apply {n : ℕ} (a : Tower ℝ n) (c d : BitVec n) :
    gram a c d = dot n (a * e ℝ n c) (a * e ℝ n d) := by
  simp only [gram, Matrix.mul_apply, Matrix.transpose_apply, LinearMap.toMatrix_apply,
    mulLeft_apply, basis_apply]
  rw [← dot_eq_sum_repr]

theorem trace_gram_mul_gram_eq_sum_sq {n : ℕ} (a : Tower ℝ n) :
    (gram a * gram a).trace = ∑ c, ∑ d, gram a c d ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  rw [sq, gram_apply a d c, gram_apply a c d, dot_comm]

theorem gram_e {n : ℕ} (p c d : BitVec n) : gram (e ℝ n p) c d = if c = d then 1 else 0 := by
  rw [gram_apply, dot_e_mul_e_e_mul_e_left]

theorem trace_gram_mul_gram_e {n : ℕ} (p : BitVec n) :
    (gram (e ℝ n p) * gram (e ℝ n p)).trace = 2 ^ n := by
  rw [trace_gram_mul_gram_eq_sum_sq]
  simp only [gram_e, ite_pow, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, card_bitVec,
    nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]

theorem trace_gram_mul_gram_twoTerm {n : ℕ} {i j : BitVec n} (hij : i ≠ j) (s : Bool) :
    (gram (twoTerm (R := ℝ) i j s) * gram (twoTerm (R := ℝ) i j s)).trace =
      4 * 2 ^ n + 8 * (alignedPairCount n i j : ℝ) := by
  rw [trace_gram_mul_gram_eq_sum_sq, ← sum_sq_twoTermGram hij s]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  rw [gram_apply, twoTermGram, dot_eq_sum_repr]

/-- The coordinate form `x ↦ c * x p` as a vector of the Euclidean space. -/
noncomputable def coordForm {k : ℕ} (c : ℝ) (p : BitVec k) : EuclideanSpace ℝ (BitVec k) :=
  c • EuclideanSpace.single p 1

theorem inner_coordForm {k : ℕ} (c : ℝ) (p : BitVec k) (x : EuclideanSpace ℝ (BitVec k)) :
    ⟪coordForm c p, x⟫ = c * x p := by
  rw [coordForm, real_inner_smul_left, EuclideanSpace.inner_single_left, map_one, one_mul]

/-- The index `((i, j), (r, r'))` of a term of `trace (M_a ^ 2)`. -/
abbrev QuarticIndex (k : ℕ) := (BitVec k × BitVec k) × (BitVec k × BitVec k)

/-- The coordinate form `x ↦ sign (r ^^^ c) c * x (r ^^^ c)` of column `c` and row `r` of `L_a`. -/
noncomputable def columnForm {k : ℕ} (r c : BitVec k) : EuclideanSpace ℝ (BitVec k) :=
  coordForm (sign k (r ^^^ c) c : ℝ) (r ^^^ c)

/-- `trace (M_a ^ 2)` as a sum of products of four coordinate forms. -/
theorem trace_gram_ofEuclidean_eq_sum {k : ℕ} (x : EuclideanSpace ℝ (BitVec k)) :
    (gram (ofEuclidean x) * gram (ofEuclidean x)).trace =
      ∑ t : QuarticIndex k, ⟪columnForm t.2.1 t.1.1, x⟫ * ⟪columnForm t.2.1 t.1.2, x⟫ *
        ⟪columnForm t.2.2 t.1.1, x⟫ * ⟪columnForm t.2.2 t.1.2, x⟫ := by
  rw [trace_gram_mul_gram_eq_sum]
  simp only [Fintype.sum_prod_type, columnForm, inner_coordForm, repr_ofEuclidean]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun r' _ => ?_
  ring

/-- The quartic `trace (M_a ^ 2)` as a function of the Euclidean coordinates. -/
noncomputable def gramQuartic {k : ℕ} (x : EuclideanSpace ℝ (BitVec k)) : ℝ :=
  (gram (ofEuclidean x) * gram (ofEuclidean x)).trace

theorem gramQuartic_smul {k : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (BitVec k)) :
    gramQuartic (c • x) = c ^ 4 * gramQuartic x := by
  simp only [gramQuartic, trace_gram_ofEuclidean_eq_sum, real_inner_smul_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  ring

theorem gramQuartic_basisFun {k : ℕ} (i : BitVec k) :
    gramQuartic (EuclideanSpace.basisFun (BitVec k) ℝ i) = 2 ^ k := by
  rw [gramQuartic, EuclideanSpace.basisFun_apply, ofEuclidean_single, trace_gram_mul_gram_e]

theorem gramQuartic_pair {k : ℕ} (i j : BitVec k) :
    gramQuartic (EuclideanSpace.basisFun (BitVec k) ℝ i + EuclideanSpace.basisFun (BitVec k) ℝ j) +
        gramQuartic (EuclideanSpace.basisFun (BitVec k) ℝ i -
          EuclideanSpace.basisFun (BitVec k) ℝ j) =
      8 * 2 ^ k + 16 * (alignedPairCount k i j : ℝ) + if i = j then 8 * 2 ^ k else 0 := by
  by_cases h : i = j
  · subst h
    rw [← two_smul ℝ, sub_self, gramQuartic_smul, gramQuartic_basisFun,
      ← zero_smul ℝ (EuclideanSpace.basisFun (BitVec k) ℝ i), gramQuartic_smul,
      alignedPairCount_self]
    simp only [↓reduceIte, Nat.cast_zero]
    ring
  · have hp : ofEuclidean (EuclideanSpace.basisFun (BitVec k) ℝ i +
        EuclideanSpace.basisFun (BitVec k) ℝ j) = twoTerm (R := ℝ) i j false := by
      rw [ofEuclidean_add, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_apply,
        ofEuclidean_single, ofEuclidean_single, twoTerm, bsign]
      simp
    have hm : ofEuclidean (EuclideanSpace.basisFun (BitVec k) ℝ i -
        EuclideanSpace.basisFun (BitVec k) ℝ j) = twoTerm (R := ℝ) i j true := by
      rw [ofEuclidean_sub, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_apply,
        ofEuclidean_single, ofEuclidean_single, twoTerm, bsign]
      simp [sub_eq_add_neg]
    rw [gramQuartic, gramQuartic, hp, hm, trace_gram_mul_gram_twoTerm h,
      trace_gram_mul_gram_twoTerm h]
    simp only [h, ↓reduceIte]
    ring

theorem sum_alignedPairCount (k : ℕ) :
    ∑ i : BitVec k, ∑ j : BitVec k, (alignedPairCount k i j : ℝ) = alignedPairTotal k := by
  rw [alignedPairTotal_eq_sum, Nat.cast_sum, Fintype.sum_prod_type]

/-- The quartic moment of `M_a` over the unit sphere at every level. -/
theorem integral_sphere_trace_gram_mul_gram (k : ℕ) :
    (2 : ℝ) ^ k * (2 ^ k + 2) *
        ∫ a : sphere (0 : EuclideanSpace ℝ (BitVec k)) 1,
          (gram (ofEuclidean (a : EuclideanSpace ℝ (BitVec k))) *
            gram (ofEuclidean (a : EuclideanSpace ℝ (BitVec k)))).trace
          ∂SphereMoment.sphereMeasure (EuclideanSpace ℝ (BitVec k)) =
      (SphereMoment.sphereMeasure (EuclideanSpace ℝ (BitVec k))).real univ *
        (((2 : ℝ) ^ k) ^ 3 + 2 * (2 ^ k) ^ 2 + 4 * (alignedPairTotal k : ℝ)) := by
  have h := SphereMoment.quarticAverage_eq (EuclideanSpace.basisFun (BitVec k) ℝ)
    gramQuartic (fun t : QuarticIndex k => columnForm t.2.1 t.1.1)
    (fun t => columnForm t.2.1 t.1.2) (fun t => columnForm t.2.2 t.1.1)
    (fun t => columnForm t.2.2 t.1.2) trace_gram_ofEuclidean_eq_sum
  rw [finrank_euclidean_bitVec] at h
  push_cast at h
  have hb : ∑ i : BitVec k, gramQuartic (EuclideanSpace.basisFun (BitVec k) ℝ i) =
      (2 : ℝ) ^ k * 2 ^ k := by
    simp only [gramQuartic_basisFun, Finset.sum_const, Finset.card_univ, card_bitVec,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hs : ∑ i : BitVec k, ∑ j : BitVec k,
      (gramQuartic (EuclideanSpace.basisFun (BitVec k) ℝ i +
          EuclideanSpace.basisFun (BitVec k) ℝ j) +
        gramQuartic (EuclideanSpace.basisFun (BitVec k) ℝ i -
          EuclideanSpace.basisFun (BitVec k) ℝ j)) =
      8 * ((2 : ℝ) ^ k) ^ 3 + 16 * (alignedPairTotal k : ℝ) + 8 * ((2 : ℝ) ^ k) ^ 2 := by
    simp only [gramQuartic_pair, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, card_bitVec, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat, sum_alignedPairCount]
    ring
  simp only [gramQuartic] at h hb hs
  rw [h, hb, hs]
  ring

/-- The matrix of the alternativity defect `y ↦ a (a y) - (a a) y` in the basis. -/
noncomputable def defectMatrix {k : ℕ} (a : Tower ℝ k) : Matrix (BitVec k) (BitVec k) ℝ :=
  LinearMap.toMatrix (basis ℝ k) (basis ℝ k) (mulLeft ℝ k a * mulLeft ℝ k a - mulLeft ℝ k (a * a))

theorem repr_defect {k : ℕ} (a : Tower ℝ k) (x : EuclideanSpace ℝ (BitVec k)) (p : BitVec k) :
    (basis ℝ k).repr (a * (a * ofEuclidean x) - a * a * ofEuclidean x) p =
      ∑ q, defectMatrix a p q * x q := by
  have hF : a * (a * ofEuclidean x) - a * a * ofEuclidean x =
      (mulLeft ℝ k a * mulLeft ℝ k a - mulLeft ℝ k (a * a)) (ofEuclidean x) := by
    simp only [LinearMap.sub_apply, Module.End.mul_apply, mulLeft_apply]
  rw [hF, ← LinearMap.toMatrix_mulVec_repr (basis ℝ k) (basis ℝ k)]
  simp only [defectMatrix, Matrix.mulVec, dotProduct, repr_ofEuclidean]

/-- The integral over `b` of the squared defect is `trace (Dᵀ D) σ / d` with `D` the defect matrix,
so its mean over `b` is `trace (Dᵀ D) / d`. -/
theorem integral_sphere_dot_defect {k : ℕ} (a : Tower ℝ k) :
    ∫ b : sphere (0 : EuclideanSpace ℝ (BitVec k)) 1,
        dot k (a * (a * ofEuclidean (b : EuclideanSpace ℝ (BitVec k))) -
            a * a * ofEuclidean (b : EuclideanSpace ℝ (BitVec k)))
          (a * (a * ofEuclidean (b : EuclideanSpace ℝ (BitVec k))) -
            a * a * ofEuclidean (b : EuclideanSpace ℝ (BitVec k)))
        ∂SphereMoment.sphereMeasure (EuclideanSpace ℝ (BitVec k)) =
      ((defectMatrix a)ᵀ * defectMatrix a).trace *
        ((SphereMoment.sphereMeasure (EuclideanSpace ℝ (BitVec k))).real univ /
          finrank ℝ (EuclideanSpace ℝ (BitVec k))) := by
  have hpt : ∀ b : sphere (0 : EuclideanSpace ℝ (BitVec k)) 1,
      dot k (a * (a * ofEuclidean (b : EuclideanSpace ℝ (BitVec k))) -
          a * a * ofEuclidean (b : EuclideanSpace ℝ (BitVec k)))
        (a * (a * ofEuclidean (b : EuclideanSpace ℝ (BitVec k))) -
          a * a * ofEuclidean (b : EuclideanSpace ℝ (BitVec k))) =
      ∑ q, ∑ q', ((defectMatrix a)ᵀ * defectMatrix a) q q' *
        (⟪EuclideanSpace.basisFun (BitVec k) ℝ q, (b : EuclideanSpace ℝ (BitVec k))⟫ *
          ⟪EuclideanSpace.basisFun (BitVec k) ℝ q', (b : EuclideanSpace ℝ (BitVec k))⟫) := by
    intro b
    rw [dot_eq_sum_repr]
    simp only [repr_defect, inner_basisFun, Matrix.mul_apply, Matrix.transpose_apply,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q' _ => Finset.sum_congr rfl fun p _ => ?_
    ring
  rw [integral_congr_ae (ae_of_all _ hpt)]
  exact SphereMoment.integral_quadratic (EuclideanSpace.basisFun (BitVec k) ℝ)
    fun q q' => ((defectMatrix a)ᵀ * defectMatrix a) q q'

/-- For a unit `a`, `trace (Dᵀ D) = trace (M_a ^ 2) - d`. -/
theorem trace_defectMatrix {k : ℕ} (a : Tower ℝ k) (ha : dot k a a = 1) :
    ((defectMatrix a)ᵀ * defectMatrix a).trace = (gram a * gram a).trace - 2 ^ k := by
  have hM : defectMatrix a = 1 - gram a := by
    rw [defectMatrix, toMatrix_mulLeft_mul_self_sub_mulLeft, ha, one_smul]
    rfl
  have hGt : (gram a)ᵀ = gram a := by
    rw [gram, Matrix.transpose_mul, Matrix.transpose_transpose]
  have htr : (gram a).trace = 2 ^ k := by
    rw [gram, trace_transpose_mul_toMatrix_mulLeft, ha, mul_one]
  rw [hM, Matrix.transpose_sub, Matrix.transpose_one, hGt]
  simp only [sub_mul, mul_sub, one_mul, mul_one, Matrix.trace_sub, Matrix.trace_one, htr,
    card_bitVec, Nat.cast_pow, Nat.cast_ofNat]
  ring

theorem alignedPairTotal_succ_real (k : ℕ) :
    (alignedPairTotal (k + 1) : ℝ) = 2 * (2 ^ k - 1) * (2 ^ k - 2) * (2 ^ k - 4) := by
  rw [alignedPairTotal_succ]
  rcases k with _ | _ | k
  · norm_num
  · norm_num
  · have h4 : 4 ≤ 2 ^ (k + 1 + 1) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (k + 1 + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h1 : 1 ≤ 2 ^ (k + 1 + 1) := le_trans (by norm_num) h4
    have h2 : 2 ≤ 2 ^ (k + 1 + 1) := le_trans (by norm_num) h4
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h1, Nat.cast_sub h2,
      Nat.cast_sub h4]
    push_cast
    ring

theorem continuous_gramQuartic (k : ℕ) :
    Continuous fun a : sphere (0 : EuclideanSpace ℝ (BitVec k)) 1 =>
      (gram (ofEuclidean (a : EuclideanSpace ℝ (BitVec k))) *
        gram (ofEuclidean (a : EuclideanSpace ℝ (BitVec k)))).trace := by
  simp only [trace_gram_ofEuclidean_eq_sum]
  fun_prop

/-- The mean of `|a (a b) - (a a) b| ^ 2` over independent uniform unit vectors `a` and `b` of the
real tower at level `k + 1` is `(d - 2) (d - 4) (d - 8) / (d ^ 2 (d + 2))` with `d = 2 ^ (k + 1)`;
it is `0` at `d = 2, 4, 8` and `7 / 24` at `d = 16`. -/
theorem integral_sphere_alternativityDefect (k : ℕ) :
    (∫ a : sphere (0 : EuclideanSpace ℝ (BitVec (k + 1))) 1,
        ∫ b : sphere (0 : EuclideanSpace ℝ (BitVec (k + 1))) 1,
          dot (k + 1)
            (ofEuclidean (a : EuclideanSpace ℝ (BitVec (k + 1))) *
                (ofEuclidean (a : EuclideanSpace ℝ (BitVec (k + 1))) *
                  ofEuclidean (b : EuclideanSpace ℝ (BitVec (k + 1)))) -
              ofEuclidean (a : EuclideanSpace ℝ (BitVec (k + 1))) *
                  ofEuclidean (a : EuclideanSpace ℝ (BitVec (k + 1))) *
                ofEuclidean (b : EuclideanSpace ℝ (BitVec (k + 1))))
            (ofEuclidean (a : EuclideanSpace ℝ (BitVec (k + 1))) *
                (ofEuclidean (a : EuclideanSpace ℝ (BitVec (k + 1))) *
                  ofEuclidean (b : EuclideanSpace ℝ (BitVec (k + 1)))) -
              ofEuclidean (a : EuclideanSpace ℝ (BitVec (k + 1))) *
                  ofEuclidean (a : EuclideanSpace ℝ (BitVec (k + 1))) *
                ofEuclidean (b : EuclideanSpace ℝ (BitVec (k + 1))))
          ∂SphereMoment.sphereMeasure (EuclideanSpace ℝ (BitVec (k + 1)))
        ∂SphereMoment.sphereMeasure (EuclideanSpace ℝ (BitVec (k + 1)))) /
      (SphereMoment.sphereMeasure (EuclideanSpace ℝ (BitVec (k + 1)))).real univ ^ 2 =
    ((2 : ℝ) ^ (k + 1) - 2) * (2 ^ (k + 1) - 4) * (2 ^ (k + 1) - 8) /
      ((2 ^ (k + 1)) ^ 2 * (2 ^ (k + 1) + 2)) := by
  set σ := (SphereMoment.sphereMeasure (EuclideanSpace ℝ (BitVec (k + 1)))).real univ with hσdef
  have hσ : 0 < σ := SphereMoment.sphereMeasure_real_univ_pos
  have hinner : ∀ a : sphere (0 : EuclideanSpace ℝ (BitVec (k + 1))) 1,
      ∫ b : sphere (0 : EuclideanSpace ℝ (BitVec (k + 1))) 1,
          dot (k + 1)
            (ofEuclidean (a : EuclideanSpace ℝ (BitVec (k + 1))) *
                (ofEuclidean (a : EuclideanSpace ℝ (BitVec (k + 1))) *
                  ofEuclidean (b : EuclideanSpace ℝ (BitVec (k + 1)))) -
              ofEuclidean (a : EuclideanSpace ℝ (BitVec (k + 1))) *
                  ofEuclidean (a : EuclideanSpace ℝ (BitVec (k + 1))) *
                ofEuclidean (b : EuclideanSpace ℝ (BitVec (k + 1))))
            (ofEuclidean (a : EuclideanSpace ℝ (BitVec (k + 1))) *
                (ofEuclidean (a : EuclideanSpace ℝ (BitVec (k + 1))) *
                  ofEuclidean (b : EuclideanSpace ℝ (BitVec (k + 1)))) -
              ofEuclidean (a : EuclideanSpace ℝ (BitVec (k + 1))) *
                  ofEuclidean (a : EuclideanSpace ℝ (BitVec (k + 1))) *
                ofEuclidean (b : EuclideanSpace ℝ (BitVec (k + 1))))
          ∂SphereMoment.sphereMeasure (EuclideanSpace ℝ (BitVec (k + 1))) =
        ((gram (ofEuclidean (a : EuclideanSpace ℝ (BitVec (k + 1)))) *
            gram (ofEuclidean (a : EuclideanSpace ℝ (BitVec (k + 1))))).trace - 2 ^ (k + 1)) *
          (σ / 2 ^ (k + 1)) := fun a => by
    have ha : dot (k + 1) (ofEuclidean (a : EuclideanSpace ℝ (BitVec (k + 1))))
        (ofEuclidean (a : EuclideanSpace ℝ (BitVec (k + 1)))) = 1 := by
      rw [dot_ofEuclidean, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere a, one_pow]
    rw [integral_sphere_dot_defect, trace_defectMatrix _ ha, finrank_euclidean_bitVec]
    push_cast
    rfl
  rw [integral_congr_ae (ae_of_all _ hinner), integral_mul_const,
    integral_sub (SphereMoment.integrable_of_continuous (continuous_gramQuartic (k + 1)))
      (integrable_const _), integral_const, smul_eq_mul]
  have h1 := integral_sphere_trace_gram_mul_gram (k + 1)
  rw [alignedPairTotal_succ_real, ← hσdef] at h1
  set I := ∫ a : sphere (0 : EuclideanSpace ℝ (BitVec (k + 1))) 1,
    (gram (ofEuclidean (a : EuclideanSpace ℝ (BitVec (k + 1)))) *
      gram (ofEuclidean (a : EuclideanSpace ℝ (BitVec (k + 1))))).trace
    ∂SphereMoment.sphereMeasure (EuclideanSpace ℝ (BitVec (k + 1)))
  have hm : (0 : ℝ) < 2 ^ k := by positivity
  have hI : I = σ * (((2 : ℝ) ^ (k + 1)) ^ 3 + 2 * (2 ^ (k + 1)) ^ 2 +
      4 * (2 * (2 ^ k - 1) * (2 ^ k - 2) * (2 ^ k - 4))) / (2 ^ (k + 1) * (2 ^ (k + 1) + 2)) := by
    rw [eq_div_iff (by positivity), ← h1]
    ring
  rw [hI, pow_succ]
  field_simp
  ring

/-- At level zero the tower is the reals, whose product is associative, so the double integral of
the squared defect is `0`, and with it the mean. -/
theorem integral_sphere_alternativityDefect_zero :
    ∫ a : sphere (0 : EuclideanSpace ℝ (BitVec 0)) 1,
        ∫ b : sphere (0 : EuclideanSpace ℝ (BitVec 0)) 1,
          dot 0
            (ofEuclidean (a : EuclideanSpace ℝ (BitVec 0)) *
                (ofEuclidean (a : EuclideanSpace ℝ (BitVec 0)) *
                  ofEuclidean (b : EuclideanSpace ℝ (BitVec 0))) -
              ofEuclidean (a : EuclideanSpace ℝ (BitVec 0)) *
                  ofEuclidean (a : EuclideanSpace ℝ (BitVec 0)) *
                ofEuclidean (b : EuclideanSpace ℝ (BitVec 0)))
            (ofEuclidean (a : EuclideanSpace ℝ (BitVec 0)) *
                (ofEuclidean (a : EuclideanSpace ℝ (BitVec 0)) *
                  ofEuclidean (b : EuclideanSpace ℝ (BitVec 0))) -
              ofEuclidean (a : EuclideanSpace ℝ (BitVec 0)) *
                  ofEuclidean (a : EuclideanSpace ℝ (BitVec 0)) *
                ofEuclidean (b : EuclideanSpace ℝ (BitVec 0)))
          ∂SphereMoment.sphereMeasure (EuclideanSpace ℝ (BitVec 0))
        ∂SphereMoment.sphereMeasure (EuclideanSpace ℝ (BitVec 0)) = 0 := by
  have h : ∀ x y : Tower ℝ 0, x * (x * y) - x * x * y = 0 := fun x y => by
    change (show ℝ from x) * ((show ℝ from x) * (show ℝ from y)) -
      (show ℝ from x) * (show ℝ from x) * (show ℝ from y) = (0 : ℝ)
    ring
  simp only [h, dot_zero_left, integral_zero]

end CayleyDickson.Tower
