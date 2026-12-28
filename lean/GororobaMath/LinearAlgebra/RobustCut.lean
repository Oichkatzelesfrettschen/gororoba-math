/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Tactic

/-!
# A robust rank bound for a fixed cut

In each multilinear term only the selected rows of the approximation
consume denominator bits. The common scaling works even when the
rank bound exceeds the order of the minor.
-/

@[expose] public section

open Matrix Finset
namespace RobustCut
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Dyadic denominators on the output and divisibility on the correction. -/
def Budgets {α β : Type} (Z G : Matrix α β ℝ) (b q : ℕ) : Prop :=
  (∀ i j, ∃ z : ℤ, Z i j = (2 ^ b : ℝ)⁻¹ * z) ∧
  (∀ i j, ∃ z : ℤ, G i j = (2 ^ q : ℝ) * z)

private def mix (Z G : Matrix ι ι ℝ) (s : Finset ι) : Matrix ι ι ℝ :=
  Matrix.of (s.piecewise Z G)

private theorem selected (Z G : Matrix ι ι ℝ) (s : Finset ι)
    (h : (mix Z G s).det ≠ 0) : s.card ≤ Z.rank := by
  have rows : LinearIndependent ℝ (Z.submatrix (Subtype.val : s → ι) id).row := by
    have e : (Z.submatrix (Subtype.val : s → ι) id).row =
        (fun i => mix Z G s i) ∘ (Subtype.val : s → ι) := by
      funext i j
      simp [mix, Finset.piecewise, i.property]
    rw [e]
    exact (linearIndependent_rows_of_det_ne_zero h).comp _ Subtype.val_injective
  simpa only [rows.rank_matrix, Fintype.card_coe] using
    Z.rank_submatrix_le_of_finite_width (Subtype.val : s → ι) id

private theorem scaled_term {Z G : Matrix ι ι ℝ} {b q R : ℕ}
    (h : Budgets Z G b q) (r : Z.rank ≤ R) (s : Finset ι) :
    ∃ z : ℤ, ((2 : ℝ) ^ (b + q)) ^ R * (mix Z G s).det =
      ((2 : ℝ) ^ q) ^ Fintype.card ι * z := by
  by_cases hn : (mix Z G s).det = 0
  · exact ⟨0, by simp [hn]⟩
  have le := (selected Z G s hn).trans r
  choose x hx using h.1
  choose y hy using h.2
  let A : Matrix ι ι ℤ := Matrix.of (s.piecewise x y)
  let t := fun i => if i ∈ s then (2 ^ b : ℝ)⁻¹ else 2 ^ q
  have e : mix Z G s = Matrix.of fun i j => t i * (Int.castRingHom ℝ).mapMatrix A i j := by
    ext i j
    by_cases hi : i ∈ s <;> simp [mix, t, A, Finset.piecewise, hi, hx, hy]
  have p : ∏ i, t i = ((2 ^ b : ℝ)⁻¹) ^ s.card * (2 ^ q : ℝ) ^ sᶜ.card := by
    unfold t
    rw [Finset.prod_ite]
    simp [show (univ.filter fun i => i ∉ s) = sᶜ by ext; simp]
  refine ⟨((2 : ℤ) ^ (b + q)) ^ (R - s.card) * A.det, ?_⟩
  rw [e, Matrix.det_mul_column, p, ← RingHom.map_det]
  simp only [Int.coe_castRingHom, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  conv_lhs => lhs; rhs; rw [← Nat.sub_add_cancel le]
  conv_rhs => lhs; rhs; rw [← Finset.card_add_card_compl s]
  rw [pow_add _ (R - s.card), pow_add _ s.card, pow_add (2 : ℝ) b, mul_pow, inv_pow]
  field_simp
  rw [mul_pow]
  ring

theorem det_lower {Z G : Matrix ι ι ℝ} {b q R : ℕ}
    (h : Budgets Z G b q) (r : Z.rank ≤ R) (hn : (Z + G).det ≠ 0) :
    ((2 : ℝ) ^ q) ^ Fintype.card ι ≤ ((2 : ℝ) ^ (b + q)) ^ R * |(Z + G).det| := by
  choose z hz using scaled_term h r
  have expansion : (Z + G).det = ∑ s : Finset ι, (mix Z G s).det :=
    (Matrix.detRowAlternating (R := ℝ) (n := ι)).toMultilinearMap.map_add_univ Z G
  have e : ((2 : ℝ) ^ (b + q)) ^ R * (Z + G).det =
      ((2 : ℝ) ^ q) ^ Fintype.card ι * ((∑ s, z s : ℤ) : ℝ) := by
    rw [expansion, Int.cast_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => hz i
  have ne : (∑ s, z s) ≠ 0 := by
    intro he
    rw [he, Int.cast_zero, mul_zero] at e
    exact (mul_ne_zero (by positivity) hn) e
  have big : (1:ℝ) ≤ |((∑ s, z s : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs ne
  have a := congrArg abs e
  rw [abs_mul, abs_of_pos (by positivity : 0 < ((2 : ℝ) ^ (b + q)) ^ R),
    abs_mul, abs_of_pos (by positivity : 0 < ((2 : ℝ) ^ q) ^ Fintype.card ι)] at a
  rw [a]
  exact le_mul_of_one_le_right (by positivity) big

/-- Squared Frobenius norm, indexed by columns first. -/
def energy {α β : Type} [Fintype α] [Fintype β] (E : Matrix α β ℝ) : ℝ :=
  ∑ j, ∑ i, E i j ^ 2

omit [DecidableEq ι] in
private theorem column_sq (M : Matrix ι ι ℝ) (j : ι) :
    (Mᴴ * M) j j = ∑ i, M i j ^ 2 := by
  simp [Matrix.mul_apply, sq]

omit [DecidableEq ι] in
private theorem trace_sq (M : Matrix ι ι ℝ) : (Mᴴ * M).trace = energy M := by
  simp only [Matrix.trace, Matrix.diag_apply, energy, column_sq]

theorem kernel_bound (B : Matrix ι ι ℝ) :
    (Fintype.card ι : ℝ) ≤ B.rank + energy (1 - B) := by
  let h := (Matrix.posSemidef_conjTranspose_mul_self B).isHermitian
  let U : Matrix ι ι ℝ := h.eigenvectorUnitary
  have u : Uᴴ * U = 1 := h.eigenvectorUnitary.property.1
  have v : U * Uᴴ = 1 := h.eigenvectorUnitary.property.2
  have diag : (B * U)ᴴ * (B * U) = Matrix.diagonal h.eigenvalues := by
    rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Uᴴ]
    simpa [Unitary.conjStarAlgAut_apply, U, Matrix.star_eq_conjTranspose] using
      h.conjStarAlgAut_star_eigenvectorUnitary
  have inv (E : Matrix ι ι ℝ) : energy (E * U) = energy E := by
    rw [← trace_sq, ← trace_sq, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.mul_assoc,
      v, Matrix.mul_one]
  have term (j : ι) : (1 : ℝ) ≤ (if h.eigenvalues j ≠ 0 then 1 else 0) +
      ∑ i, ((1 - B) * U) i j ^ 2 := by
    by_cases e : h.eigenvalues j ≠ 0
    · rw [ite_eq_left e]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have z := column_sq (B * U) j
    rw [diag, Matrix.diagonal_apply_eq, not_ne_iff.mp e] at z
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ((B * U) i j))).mp z.symm
    have hh (i : ι) : (B * U) i j = 0 := sq_eq_zero_iff.mp (hz i (mem_univ _))
    rw [ite_eq_right e, zero_add, Matrix.sub_mul, Matrix.one_mul]
    simp only [Matrix.sub_apply, hh, sub_zero, ← column_sq, u, Matrix.one_apply_eq, le_refl]
  rw [← inv (1 - B)]
  have rank : B.rank = ∑ j, if h.eigenvalues j ≠ 0 then 1 else 0 := by
    rw [← B.rank_conjTranspose_mul_self, h.rank_eq_card_non_zero_eigs,
      Fintype.card_subtype, Finset.card_filter]
  rw [rank]
  simpa [energy, Finset.sum_add_distrib] using Finset.sum_le_sum (s := univ) (fun j _ => term j)

private theorem independent_rows {α β : Type} [Finite α] [Fintype β] (M : Matrix α β ℝ) :
    ∃ f : Fin M.rank ↪ α, LinearIndependent ℝ (M.row ∘ f) := by
  obtain ⟨κ, a, inj, sp, lin⟩ := exists_linearIndependent' ℝ M.row
  let : Finite κ := Finite.of_injective _ inj
  let := Fintype.ofFinite κ
  have sz : Fintype.card κ = M.rank := by
    rw [← M.finrank_span_range_row, ← sp, ← Set.finrank]
    exact linearIndependent_iff_card_eq_finrank_span.mp lin
  let e := (Fintype.equivFinOfCardEq sz).symm
  exact ⟨⟨a ∘ e, inj.comp e.injective⟩, lin.comp e e.injective⟩

omit [DecidableEq ι] in
private theorem full_minor (B : Matrix ι ι ℝ) :
    ∃ f g : Fin B.rank ↪ ι, (B.submatrix f g).det ≠ 0 := by
  obtain ⟨f, hf⟩ := independent_rows B
  let M := B.submatrix f id
  have li : LinearIndependent ℝ M.row := hf
  have sz : Mᵀ.rank = B.rank := by rw [Matrix.rank_transpose, li.rank_matrix, Fintype.card_fin]
  obtain ⟨g, hg⟩ := independent_rows Mᵀ
  let e := finCongr sz.symm
  let g' := e.toEmbedding.trans g
  have col : LinearIndependent ℝ (B.submatrix f g').col := hg.comp e e.injective
  refine ⟨f, g', ?_⟩
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_col_iff_isUnit.mp col))

private theorem det_upper (M : Matrix ι ι ℝ) (n : 0 < Fintype.card ι)
    {x : ℝ} (hx : 0 ≤ x) (he : energy M ≤ Fintype.card ι * x ^ 2) :
    |M.det| ≤ x ^ Fintype.card ι := by
  have p := Matrix.posSemidef_conjTranspose_mul_self M
  let z := p.isHermitian.eigenvalues
  have h : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast n
  have av := Real.geom_mean_le_arith_mean univ (fun _ => (1 : ℝ)) z
    (fun _ _ => zero_le_one) (by simpa using h) (fun i _ => p.eigenvalues_nonneg i)
  have tr : ∑ i, z i = energy M := by
    rw [← trace_sq, p.isHermitian.trace_eq_sum_eigenvalues]
    simp [z]
  have de : ∏ i, z i = M.det ^ 2 := by
    have d := p.isHermitian.det_eq_prod_eigenvalues
    simpa [Matrix.det_mul, sq, z] using d.symm
  simp only [Real.rpow_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, one_mul, de, tr] at av
  have a := av.trans ((div_le_iff₀ h).mpr (by rwa [mul_comm]))
  have b := pow_le_pow_left₀ (by positivity) a (Fintype.card ι)
  rw [Real.rpow_inv_natCast_pow (sq_nonneg _) n.ne', ← pow_mul, mul_comm,
    pow_mul, ← sq_abs] at b
  exact le_of_sq_le_sq b (by positivity)

omit [DecidableEq ι] in
private theorem sub_energy {κ ν α β : Type} [Fintype κ] [Fintype ν] [Fintype α] [Fintype β]
    (M : Matrix α β ℝ) (f : κ ↪ α) (g : ν ↪ β) :
    energy (M.submatrix f g) ≤ energy M := by
  classical
  unfold energy
  refine Finset.sum_le_sum_of_injOn g g.injective.injOn (subset_univ _) ?_
    (fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  intro j _
  exact Finset.sum_le_sum_of_injOn f f.injective.injOn (subset_univ _)
    (fun _ _ => le_rfl) (fun _ _ _ => sq_nonneg _)

omit [Fintype ι] in
private theorem identity_minor [Finite ι] {κ : Type} [Fintype κ] (f g : κ ↪ ι) :
    energy ((1 : Matrix ι ι ℝ).submatrix f g) ≤ Fintype.card κ := by
  let := Fintype.ofFinite ι
  have h (j : κ) : ∑ i, ((1 : Matrix ι ι ℝ).submatrix f g i j) ^ 2 ≤ 1 := by
    calc
      _ ≤ ∑ a : ι, ((1 : Matrix ι ι ℝ) a (g j)) ^ 2 :=
        Finset.sum_le_sum_of_injOn f f.injective.injOn (subset_univ _)
          (fun _ _ => le_rfl) (fun _ _ _ => sq_nonneg _)
      _ = 1 := by simp [Matrix.one_apply, ite_pow]
  simpa [energy] using Finset.sum_le_sum (s := univ) (fun j _ => h j)

omit [DecidableEq ι] in
private theorem energy_sub (A E : Matrix ι ι ℝ) {x : ℝ} (hx : 0 ≤ x)
    (ha : energy A ≤ Fintype.card ι) (he : energy E ≤ Fintype.card ι * x ^ 2) :
    energy (A - E) ≤ Fintype.card ι * (1 + x) ^ 2 := by
  rcases hx.eq_or_lt with e | h
  · subst x
    have z : E = 0 := by
      ext i j
      have hn (j : ι) (_ : j ∈ univ) : 0 ≤ ∑ i, E i j ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have zero : energy E = 0 := le_antisymm (by simpa using he) (Finset.sum_nonneg hn)
      have col := (Finset.sum_eq_zero_iff_of_nonneg hn).mp zero j (mem_univ _)
      exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
        (fun a _ => sq_nonneg (E a j))).mp col i (mem_univ _))
    simpa [z] using ha
  have step : x * energy (A - E) ≤ x * (1 + x) * energy A + (1 + x) * energy E := by
    simp only [energy, Finset.mul_sum, ← Finset.sum_add_distrib, Matrix.sub_apply]
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => ?_
    nlinarith [sq_nonneg (x * A i j + E i j)]
  apply le_of_mul_le_mul_left _ h
  exact step.trans ((add_le_add (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ x * (1 + x)))
    (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 1 + x))).trans (by apply le_of_eq; ring))

theorem Budgets.restrict {α β κ ν : Type} {Z G : Matrix α β ℝ} {b q : ℕ}
    (h : Budgets Z G b q) (f : κ → α) (g : ν → β) :
    Budgets (Z.submatrix f g) (G.submatrix f g) b q :=
  ⟨fun i j => h.1 (f i) (g j), fun i j => h.2 (f i) (g j)⟩

private theorem logarithms {q b R s : ℕ} (hq : 0 < q) {x t : ℝ}
    (hx : 0 ≤ x) (nt : 0 ≤ t) (ht : t ≤ s)
    (bounds : ((2 : ℝ) ^ q) ^ s ≤ ((2 : ℝ) ^ (b + q)) ^ R * (1 + x) ^ s) :
    t * (q - Real.logb 2 (1 + x)) / (q + b) ≤ R := by
  have l := Real.log_le_log (by positivity) bounds
  rw [Real.log_mul (by positivity) (by positivity)] at l
  simp only [Real.log_pow, Nat.cast_add] at l
  have d : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply (div_le_iff₀ (by positivity : 0 < (q : ℝ) + b)).mpr
  by_cases pos : 0 ≤ (q : ℝ) - Real.logb 2 (1 + x)
  · refine (mul_le_mul_of_nonneg_right ht pos).trans ?_
    unfold Real.logb
    field_simp
    linarith
  · exact (mul_nonpos_of_nonneg_of_nonpos nt (le_of_not_ge pos)).trans (by positivity)

/-- Fixed-cut estimate on one identity block, with squared relative error. -/
theorem identity_bound {Z G : Matrix ι ι ℝ} {b q : ℕ} {ε : ℝ}
    (h : Budgets Z G b q) (hq : 0 < q) (he : 0 ≤ ε) (small : ε < 1)
    (err : energy (1 - (Z + G)) ≤ ε ^ 2 * Fintype.card ι) :
    (1 - ε ^ 2) * Fintype.card ι *
      (q - Real.logb 2 (1 + ε / Real.sqrt (1 - ε ^ 2))) / (q + b) ≤ Z.rank := by
  let B := Z + G
  let x := ε / Real.sqrt (1 - ε ^ 2)
  have pos : 0 < 1 - ε ^ 2 := by nlinarith
  have hx : 0 ≤ x := by unfold x; positivity
  have lower : (1 - ε ^ 2) * Fintype.card ι ≤ (B.rank : ℝ) := by
    have e : energy (1 - B) ≤ ε ^ 2 * Fintype.card ι := err
    linarith [kernel_bound B]
  by_cases hd : Fintype.card ι = 0
  · simp [hd]
  have rank : 0 < B.rank := by
    have : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd
    exact_mod_cast lt_of_lt_of_le (mul_pos pos this) lower
  obtain ⟨f, g, nz⟩ := full_minor B
  have a := det_lower (h.restrict f g) (Z.rank_submatrix_le_of_finite_width f g) nz
  have ratio : ε ^ 2 * Fintype.card ι ≤ (B.rank : ℝ) * x ^ 2 := by
    rw [show x ^ 2 = ε ^ 2 / (1 - ε ^ 2) by unfold x; rw [div_pow, Real.sq_sqrt pos.le],
      ← mul_div_assoc, le_div_iff₀ pos]
    nlinarith [mul_le_mul_of_nonneg_left lower (sq_nonneg ε)]
  have eb : energy ((1 - B).submatrix f g) ≤ Fintype.card (Fin B.rank) * x ^ 2 := by
    rw [Fintype.card_fin]
    exact (sub_energy _ _ _).trans (err.trans ratio)
  have ub := energy_sub _ _ hx (identity_minor f g) eb
  rw [show (1 : Matrix ι ι ℝ).submatrix f g - (1 - B).submatrix f g =
    B.submatrix f g by rw [Matrix.submatrix_sub]; simp] at ub
  have d := det_upper _ (by simpa using rank : 0 < Fintype.card (Fin B.rank))
    (by positivity : 0 ≤ 1 + x) ub
  rw [Fintype.card_fin] at a d
  exact logarithms hq hx (by positivity) lower
    (a.trans (mul_le_mul_of_nonneg_left d (by positivity)))

variable {A B : Type} [Fintype A] [Fintype B]

/-- The surviving rows and columns after deleting inconsistent labels.
The first coordinates record the assignments internal to each side. -/
def shared (A B ι : Type) [DecidableEq ι] : Matrix (A × ι) (B × ι) ℝ :=
  Matrix.of fun x y => if x.2 = y.2 then 1 else 0

omit [Fintype A] in
theorem shared_rank [Nonempty A] [Nonempty B] :
    (shared A B ι).rank = Fintype.card ι := by
  let a := Classical.arbitrary A
  let b := Classical.arbitrary B
  have sub : (shared A B ι).submatrix (Prod.mk a) (Prod.mk b) = 1 := by
    ext i j
    simp [shared, Matrix.one_apply]
  refine le_antisymm ?_ (by simpa only [sub, Matrix.rank_one] using
    (shared A B ι).rank_submatrix_le_of_finite_width (Prod.mk a) (Prod.mk b))
  let L : Matrix (A × ι) ι ℝ := Matrix.of fun x j => if x.2 = j then 1 else 0
  let R : Matrix ι (B × ι) ℝ := Matrix.of fun i y => if i = y.2 then 1 else 0
  have eq : shared A B ι = L * R := by
    ext x y
    simp [shared, L, R, Matrix.mul_apply]
  rw [eq]
  exact (L.rank_mul_le_left R).trans L.rank_le_card_width

omit [DecidableEq ι] in
private theorem blocks (E : Matrix (A × ι) (B × ι) ℝ) :
    energy E = ∑ t : B × A, energy (E.submatrix (Prod.mk t.2) (Prod.mk t.1)) := by
  simp only [energy, Fintype.sum_prod_type, Matrix.submatrix_apply]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem shared_energy : energy (shared A B ι) =
    (Fintype.card (B × A) : ℝ) * Fintype.card ι := by
  rw [blocks]
  have one (t : B × A) :
      energy ((shared A B ι).submatrix (Prod.mk t.2) (Prod.mk t.1)) = Fintype.card ι := by
    simp [energy, shared, ite_pow]
  simp only [one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Robust rank for a flattened product of shared indices. -/
theorem fixed_cut [Nonempty A] [Nonempty B]
    {Z G E : Matrix (A × ι) (B × ι) ℝ} {b q : ℕ} {ε : ℝ}
    (dec : shared A B ι = Z + G + E) (h : Budgets Z G b q) (hq : 0 < q)
    (he : 0 ≤ ε) (small : ε < 1) (err : energy E ≤ ε ^ 2 * energy (shared A B ι)) :
    (1 - ε ^ 2) * (shared A B ι).rank *
      (q - Real.logb 2 (1 + ε / Real.sqrt (1 - ε ^ 2))) / (q + b) ≤ Z.rank := by
  rw [shared_rank]
  rw [blocks E, shared_energy] at err
  have avg : ∑ t : B × A, energy (E.submatrix (Prod.mk t.2) (Prod.mk t.1)) ≤
      ∑ _t : B × A, ε ^ 2 * Fintype.card ι := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact err.trans (le_of_eq (by ring))
  obtain ⟨⟨v, u⟩, _, hu⟩ := Finset.exists_le_of_sum_le univ_nonempty avg
  have id : (1 : Matrix ι ι ℝ) -
      (Z.submatrix (Prod.mk u) (Prod.mk v) + G.submatrix (Prod.mk u) (Prod.mk v)) =
      E.submatrix (Prod.mk u) (Prod.mk v) := by
    ext i j
    have e := congrArg (fun M => M (u, i) (v, j)) dec
    simp only [shared, Matrix.of_apply, Matrix.add_apply] at e
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.add_apply, Matrix.submatrix_apply]
    exact sub_eq_of_eq_add' e
  exact (identity_bound (h.restrict (Prod.mk u) (Prod.mk v)) hq he small
    (by rw [id]; exact hu)).trans
    (by exact_mod_cast Z.rank_submatrix_le_of_finite_width (Prod.mk u) (Prod.mk v))


/-- Delete inconsistent rows and columns. Equality of energies ensures that
the retained block carries all target mass. -/
theorem padded_cut [Nonempty A] [Nonempty B]
    {α β : Type} [Fintype α] [Fintype β] (f : A × ι ↪ α) (g : B × ι ↪ β)
    {Y Z G E : Matrix α β ℝ} {b q : ℕ} {ε : ℝ}
    (shape : Y.submatrix f g = shared A B ι) (mass : energy Y = energy (shared A B ι))
    (dec : Y = Z + G + E) (h : Budgets Z G b q) (hq : 0 < q)
    (he : 0 ≤ ε) (small : ε < 1) (err : energy E ≤ ε ^ 2 * energy Y) :
    (1 - ε ^ 2) * Fintype.card ι *
      (q - Real.logb 2 (1 + ε / Real.sqrt (1 - ε ^ 2))) / (q + b) ≤ Z.rank := by
  rw [mass] at err
  rw [dec, Matrix.submatrix_add, Matrix.submatrix_add] at shape
  have cut := fixed_cut shape.symm (h.restrict f g) hq he small ((sub_energy E f g).trans err)
  rw [shared_rank] at cut
  exact cut.trans (by exact_mod_cast Z.rank_submatrix_le_of_finite_width f g)

-- Zero error with integral output retains every independent label.
example [Nonempty A] [Nonempty B] {Z G : Matrix (A × ι) (B × ι) ℝ}
    (dec : shared A B ι = Z + G) (h : Budgets Z G 0 1) :
    Fintype.card ι ≤ Z.rank := by
  have cut := fixed_cut (E := 0) (by rw [add_zero, dec]) h (by decide)
    (ε := 0) le_rfl (by norm_num) (by simp [energy])
  rw [shared_rank] at cut
  simpa using cut

-- The first principal minor of diag(1,2) + diag(0,-2) has order one.
-- Carry the ambient rank bound two into the determinant expansion.
example : ((2 : ℝ) ^ 1) ^ Fintype.card (Fin 1) ≤
    ((2 : ℝ) ^ (0 + 1 : ℕ)) ^ 2 * |((1 : Matrix (Fin 1) (Fin 1) ℝ) + 0).det| := by
  have h : Budgets (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 1 := by
    constructor
    · intro i j
      exact ⟨1, by simp [Matrix.one_apply, Subsingleton.elim i j]⟩
    · exact fun _ _ => ⟨0, by simp⟩
  exact det_lower h (by simp) (by simp)

-- Check the scalar comparison separately with the same ranks.
example : (1 : ℝ) * (1 - Real.logb 2 (1 + 0)) / (1 + 0) ≤ 2 := by
  simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using
    logarithms (q := 1) (b := 0) (s := 1) (R := 2) (x := 0) (t := 1)
      (by decide) le_rfl (by norm_num) (by norm_num) (by norm_num)

-- At x = 3 and q = 1 the numerator is negative, even rank zero passes.
example : (1 : ℝ) * (1 - Real.logb 2 (1 + 3)) / (1 + 0) ≤ 0 := by
  simpa only [Nat.cast_one, Nat.cast_zero] using
    logarithms (q := 1) (b := 0) (s := 1) (R := 0) (x := 3) (t := 1)
      (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end RobustCut
