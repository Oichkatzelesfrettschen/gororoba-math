/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GramWalshCompression
public import GororobaMath.CayleyDickson.GramFrequency
public import Mathlib.Analysis.Matrix.Spectrum

/-! # Strict block multiplicity and the Walsh action of zero-low labels -/

@[expose] public section
noncomputable section
open Matrix Polynomial Finset Complex CayleyDickson.Tower
open scoped ComplexConjugate
namespace GramLimit.Reflection

/-- Repeated roots count repeated directions even for the zero block. -/
theorem block_roots (z : Fin 3 → ℂ) :
    ((block z)ᴴ * block z).charpoly.roots =
      {0} + 2 • ({∑ i, z i * conj (z i)} : Multiset ℂ) := by
  have hp : ((block z)ᴴ * block z).charpoly =
      X * (X - C (∑ i, z i * conj (z i))) ^ 2 := by
    apply Polynomial.funext
    intro u
    rw [Matrix.eval_charpoly, eval_mul, eval_X, eval_pow, eval_sub, eval_X, eval_C,
      ← block_det, Matrix.smul_one_eq_diagonal, Matrix.scalar_apply]
  rw [hp, roots_mul (mul_ne_zero X_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _))),
    roots_X, roots_pow, roots_X_sub_C]

theorem block_count (z : Fin 3 → ℂ) (x : ℝ) (hx : 0 ≤ x) :
    ((univ : Finset (Fin 3)).filter fun i =>
      x < (isHermitian_conjTranspose_mul_self (block z)).eigenvalues i).card =
      if x < ∑ i, Complex.normSq (z i) then 2 else 0 := by
  have h := block_roots z
  rw [(isHermitian_conjTranspose_mul_self (block z)).roots_charpoly_eq_eigenvalues] at h
  have e := congrArg (fun s : Multiset ℂ => (s.filter (fun a => x < a.re)).card) h
  simp only [Multiset.filter_map, Multiset.card_map, Function.comp_def, Complex.ofReal_re,
    Multiset.filter_add, two_smul, Multiset.filter_singleton, zero_re, not_lt_of_ge hx,
    ↓reduceIte, Multiset.card_add, Complex.re_sum, Complex.mul_conj] at e
  split <;> rename_i he <;> simpa [he, Finset.card_def, Finset.filter_val] using e

end GramLimit.Reflection

namespace GramLimit.High
variable {k h : ℕ}

/-- The newest bit belongs to the mask precisely while the lower
operand bits are all zero. The low algebra has the identity label. -/
def prefixMask (k : ℕ) : (h : ℕ) → Bits h → Bits h
  | 0, _ => 0
  | n+1, u =>
    let p : Bits n := fun i => u i.succ
    Fin.cons (if idx (0#k) n p = 0#(k+n) then 1 else 0) (prefixMask k n p)

theorem residual (b : BitVec k) (hb : b ≠ 0#k) (u v : Bits h) :
    (sign (k+h) (idx (0#k) h u) (idx b h v) : ℂ) =
      phaseI h u * phaseI h v * phaseI h (u+v) * binaryChar (prefixMask k h u) v := by
  induction h with
  | zero => simp [idx, sign, negSign_zero_left, phaseI, binaryChar]
  | succ h ih =>
    let p : Bits h := fun i => u i.succ
    let q : Bits h := fun i => v i.succ
    let a := idx (0#k) h p
    let c := idx b h q
    have hne : a ≠ c := by
      unfold a c
      rw [Ne, ← BitVec.xor_eq_zero_iff, idx_xor]
      exact idx_ne _ (by simpa using hb) _
    have hc : c ≠ 0#(k+h) := idx_ne b hb q
    let m : ZMod 2 := if a = 0#(k+h) then 1 else 0
    have hs : (sign (k+h+1) (idx (0#k) (h+1) u) (idx b (h+1) v) : ℂ) =
        (if flag (u 0) || flag (v 0) then -1 else 1) *
        bitSign m (v 0) * sign (k+h) a c := by
      change (sign _ (BitVec.cons _ a) (BitVec.cons _ c) : ℂ) = _
      unfold sign
      rw [negSign_cons]
      cases hu : flag (u 0) <;> cases hn : negSign (k+h) a c <;>
        by_cases ha : a = 0#(k+h) <;> rcases bitCases (v 0) with hv | hv <;>
        simp [hc, hne, ha, m, bitSign, hv, flag]
    have hm : binaryChar (prefixMask k (h+1) u) v =
        bitSign m (v 0) * binaryChar (prefixMask k h p) q := by
      unfold binaryChar
      rw [Fin.prod_univ_succ]
      simp only [prefixMask, Fin.cons_zero, Fin.cons_succ]
      rfl
    refine hs.trans ?_
    rw [hm, show (sign (k+h) a c : ℂ) = _ from ih p q]
    simp only [phaseI, Pi.add_apply, flag_add]
    change _ = _ * (_ * phaseI h (p+q)) * _
    cases flag (u 0) <;> cases flag (v 0) <;>
      simp only [Bool.or_self, Bool.or_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
        neg_mul, one_mul, bne_self_eq_false, Bool.bne_true, Bool.bne_false, Bool.not_false,
        p, q] <;> ring_nf <;> simp [Complex.I_sq]

theorem prefix_ne (k : ℕ) (u : Bits (h + 1)) : prefixMask k (h+1) u ≠ 0 := by
  intro he
  have hlast : ∀ (n : ℕ) (v : Bits (n+1)), prefixMask k (n+1) v (Fin.last n) = 1 := by
    intro n
    induction n with
    | zero => intro v; simp [prefixMask, idx, Fin.last]
    | succ n ih =>
      intro v
      rw [show Fin.last (n+1) = (Fin.last n).succ from rfl, prefixMask, Fin.cons_succ]
      exact ih _
  have := hlast h u
  rw [he] at this
  exact zero_ne_one this

theorem prefix_involution (k : ℕ) (u r : Bits h) :
    r + prefixMask k h u + prefixMask k h u = r := by
  funext i
  simp only [Pi.add_apply, add_assoc]
  rw [show ∀ x : ZMod 2, x+x = 0 by decide, add_zero]

/-- After removing the row and column phases, a zero-low multiplication
label acts on a single Walsh matching. The two transform factors supply
the normalization by the number of high indices. -/
theorem matching (b : BitVec k) (hb : b ≠ 0#k) (u r s : Bits h) :
    (∑ v : Bits h, binaryChar r (u+v) *
      ((sign (k+h) (idx (0#k) h u) (idx b h v) : ℂ) / (phaseI h v * phaseI h (u+v))) *
      binaryChar s v) / (2 : ℂ)^h =
    if r + prefixMask k h u = s then binaryChar r u * phaseI h u else 0 := by
  have aux (v : Bits h) :
      binaryChar r (u+v) *
        ((sign (k+h) (idx (0#k) h u) (idx b h v) : ℂ) / (phaseI h v * phaseI h (u+v))) *
        binaryChar s v =
      binaryChar r u * phaseI h u * (binaryChar v (r + prefixMask k h u) * binaryChar v s) := by
    rw [residual b hb, binaryChar_add, binaryChar_add, symmetric v r,
        symmetric v (prefixMask k h u), symmetric v s]
    have hv := phase_ne v
    have huv := phase_ne (u+v)
    field_simp
  simp_rw [aux]
  rw [← mul_sum, ortho]
  split <;> simp

end GramLimit.High

namespace GramLimit.Frequency

/-- The row charges bound both orientations of every retained edge.
Only symmetry of the magnitudes is required. -/
theorem retained {ι : Type*} [Fintype ι] (c : ι → ι → ℝ) (a T W : ι → ℝ) (t : ℝ)
    (hc : ∀ i j, 0 ≤ c i j) (hs : ∀ i j, c i j = c j i)
    (hw : ∀ i, ∑ j, c i j ≤ W i) (ht : ∀ i, t + W i < T i)
    (ha : ∃ i, a i ≠ 0) :
    t * ∑ i, a i ^ 2 < (∑ i, T i * a i ^ 2) -
      ∑ i, ∑ j, c i j * a i * a j := by
  have hh : (∑ i, ∑ j, c i j * a j ^ 2) = ∑ i, ∑ j, c i j * a i ^ 2 := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hs j i]
  have lower : (∑ i, ∑ j, c i j * a i * a j) ≤ ∑ i, W i * a i ^ 2 := by
    have pair (i j : ι) := charge (a i) (a j) (c i j) (hc i j)
    have both : 2 * (∑ i, ∑ j, c i j * a i * a j) ≤
        (∑ i, ∑ j, c i j * a i ^ 2) + (∑ i, ∑ j, c i j * a j ^ 2) := by
      rw [mul_sum, ← sum_add_distrib]
      apply sum_le_sum
      intro i _
      rw [mul_sum, ← sum_add_distrib]
      exact sum_le_sum fun j _ => by simpa only [mul_assoc] using pair i j
    rw [hh] at both
    refine le_trans (show (∑ i, ∑ j, c i j * a i * a j) ≤
        ∑ i, ∑ j, c i j * a i ^ 2 by linarith) ?_
    exact sum_le_sum fun i _ => by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (hw i) (sq_nonneg _)
  refine lt_of_lt_of_le ?_ (sub_le_sub_left lower _)
  rw [mul_sum, ← sum_sub_distrib]
  apply sum_lt_sum
  · intro i _
    by_cases hi : a i = 0
    · simp [hi]
    exact (margin _ _ _ _ (ht i) hi).le
  obtain ⟨i, hi⟩ := ha
  exact ⟨i, mem_univ _, margin _ _ _ _ (ht i) hi⟩

end GramLimit.Frequency
