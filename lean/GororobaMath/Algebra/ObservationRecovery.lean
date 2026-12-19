/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.Order.Units
public import Mathlib.Algebra.GroupWithZero.Divisibility
public import Mathlib.Logic.Function.Basic

/-!
# Exact digit recovery through a scaled observation

Observe the residue of p^v * x modulo p^s and request the residue of
p^w * x modulo p^t, for arbitrary integer x and integer p > 1.
The exponents are natural numbers (zero means modulus one).
The criterion is both sufficient and necessary, including an observation
whose scale kills all of its digits. No primality assumption is needed.
The diagonal case is the scalar component of a Smith-coordinate analysis;
this file does not assert a Smith normal form algorithm.
-/

@[expose] public section

namespace ObservationRecovery

/-- The output digit block, nonnegative for `p ≠ 0`. -/
def observe (p : ℤ) (s v : ℕ) (x : ℤ) : ℤ :=
  (p ^ v * x) % p ^ s

private theorem scale_dvd_iff {p : ℤ} (hp : p ≠ 0) (s v : ℕ) (x : ℤ) :
    p ^ s ∣ p ^ v * x ↔ p ^ (s - v) ∣ x := by
  by_cases h : v ≤ s
  · have he : s = v + (s - v) := by omega
    conv_lhs => rw [he, pow_add]
    exact mul_dvd_mul_iff_left (pow_ne_zero v hp)
  · have hvs : s ≤ v := by omega
    have hd : p ^ s ∣ p ^ v * x :=
      (pow_dvd_pow p hvs).trans (dvd_mul_right _ _)
    have hz : s - v = 0 := Nat.sub_eq_zero_of_le hvs
    rw [hz, pow_zero]
    exact ⟨fun _ => one_dvd _, fun _ => hd⟩

/-- Two inputs agree exactly when their difference is divisible by the
unobscured modulus. This describes every fiber, for arbitrary signed inputs. -/
theorem observe_eq_iff {p : ℤ} (hp : p ≠ 0) (s v : ℕ) (x y : ℤ) :
    observe p s v x = observe p s v y ↔ p ^ (s - v) ∣ y - x := by
  change (p ^ v * x ≡ p ^ v * y [ZMOD p ^ s]) ↔ _
  rw [Int.modEq_iff_dvd, ← mul_sub, scale_dvd_iff hp]

/-- Reconstructing a target digit block is equivalent to the containment of
the observation's fibers in the target's fibers. The failure witness has
inputs 0 and p^(s-v). -/
theorem recoverable_iff {p : ℤ} (hp : 1 < p) (s v t w : ℕ) :
    Function.FactorsThrough (observe p t w) (observe p s v) ↔
      t - w ≤ s - v := by
  have hn : p ≠ 0 := by omega
  constructor
  · intro h
    have hobs : observe p s v 0 = observe p s v (p ^ (s - v)) := by
      rw [observe_eq_iff hn, sub_zero]
    have ht := (observe_eq_iff hn t w 0 (p ^ (s - v))).mp (h hobs)
    rw [sub_zero] at ht
    have hu : ¬ IsUnit p := by
      rw [Int.isUnit_iff_abs_eq, abs_of_pos (by omega : 0 < p)]
      omega
    exact (pow_dvd_pow_iff hn hu).mp ht
  · intro h x y hxy
    exact (observe_eq_iff hn t w x y).mpr
      ((pow_dvd_pow p h).trans ((observe_eq_iff hn s v x y).mp hxy))

/-- Decode on realizable observation values. Division by `p^v` is exact
there: the value is a multiple of `p^v` when `v ≤ s` and zero when
`v > s`. If `t ≤ w` the target is identically zero. -/
def decode (p : ℤ) (v t w : ℕ) (y : ℤ) : ℤ :=
  (p ^ w * (y / p ^ v)) % p ^ t

/-- The decoder recovers the target digits from the observation of every
integer `x` at the optimal precision. -/
theorem decode_observe {p : ℤ} (hp : 1 < p) (s v t w : ℕ)
    (h : t - w ≤ s - v) (x : ℤ) :
    decode p v t w (observe p s v x) = observe p t w x := by
  have hn : p ≠ 0 := by omega
  by_cases htw : t ≤ w
  · have hz : ∀ z : ℤ, observe p t w z = 0 := by
      intro z
      have hz' := (observe_eq_iff hn t w z 0).mpr (by
        rw [Nat.sub_eq_zero_of_le htw, pow_zero]
        exact one_dvd _)
      simpa [observe] using hz'
    exact (hz _).trans (hz x).symm
  · have hvs : v ≤ s := by omega
    have hv : 0 < p ^ v := pow_pos (by omega) _
    have he : s = v + (s - v) := by omega
    have hd : observe p s v x / p ^ v = x % p ^ (s - v) := by
      unfold observe
      conv_lhs => rw [he, pow_add, Int.mul_emod_mul_of_pos _ _ hv]
      exact Int.mul_ediv_cancel_left _ (ne_of_gt hv)
    change observe p t w (observe p s v x / p ^ v) = observe p t w x
    rw [hd]
    apply (recoverable_iff hp (s - v) 0 t w).mpr (by simpa using h)
    simp [observe]

/-- Independent coordinate observations: no cross-coordinate decoder can
recover a target that fails the scalar condition in even one coordinate. -/
theorem coordinate_recoverable_iff {ι : Type*}
    {p : ℤ} (hp : 1 < p) (s v t w : ι → ℕ) :
    Function.FactorsThrough
      (fun (x : ι → ℤ) i => observe p (t i) (w i) (x i))
      (fun (x : ι → ℤ) i => observe p (s i) (v i) (x i)) ↔
      ∀ i, t i - w i ≤ s i - v i := by
  classical
  constructor
  · intro h i
    apply (recoverable_iff hp (s i) (v i) (t i) (w i)).mp
    intro a b hab
    let x : ι → ℤ := fun j => if j = i then a else 0
    let y : ι → ℤ := fun j => if j = i then b else 0
    have hxy : (fun j => observe p (s j) (v j) (x j)) =
        (fun j => observe p (s j) (v j) (y j)) := by
      funext j
      by_cases hj : j = i
      · subst j
        simpa [x, y] using hab
      · simp [x, y, hj]
    simpa [x, y] using congrFun (h hxy) i
  · intro h x y hxy
    funext i
    exact (recoverable_iff hp (s i) (v i) (t i) (w i)).mpr (h i)
      (congrFun hxy i)

/-- Pointwise executable decoding, with the same necessary/sufficient
coordinate precision bound. -/
theorem coordinate_decode_observe {ι : Type*} {p : ℤ} (hp : 1 < p)
    (s v t w : ι → ℕ) (h : ∀ i, t i - w i ≤ s i - v i) (x : ι → ℤ) :
    (fun i => decode p (v i) (t i) (w i) (observe p (s i) (v i) (x i))) =
      (fun i => observe p (t i) (w i) (x i)) := by
  funext i
  exact decode_observe hp (s i) (v i) (t i) (w i) (h i) (x i)

end ObservationRecovery
