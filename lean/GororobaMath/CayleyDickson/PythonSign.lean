/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.Tower

/-!
# The loop of `cd_core.cd_sign`, transcribed

`PythonSign.cdSign` and `PythonSign.cdSignLoop` transcribe `cd_sign` of
`gororoba_quantum/cd_core.py` in gororoba-quantum over `Nat` indices and an `Int` sign.
The source is
the file with sha256
`3ca79d18217bf5803725a9726787cf73e170fdd0727f10156d82018cd605e4f0` at gororoba-quantum commit
`5dee678c385a7d6bc129f8e08bc1ca28cf4420e5`, lines 56 to 84:

```python
def cd_sign(dim: int, p: int, q: int) -> int:
    """Sign of e_p * e_q within a 2^k-dimensional Cayley-Dickson algebra."""
    _dimension(dim)
    p = _index(dim, p)
    q = _index(dim, q)
    sign = 1
    half = dim >> 1
    while half > 0:
        p_hi = p >= half
        q_hi = q >= half
        if not p_hi and not q_hi:
            pass
        elif not p_hi and q_hi:
            qh = q - half
            q = p
            p = qh
        elif p_hi and not q_hi:
            p -= half
            if q != 0:
                sign = -sign
        else:
            qh = q - half
            ph = p - half
            if qh == 0:
                return -sign
            p = qh
            q = ph
        half >>= 1
    return sign
```

The correspondence between the transcription and the Python text is read, not proved. The two
guards `_dimension` and `_index` are not transcribed: they raise unless `dim` is a power of two and
`0 ≤ p, q < dim`, and `cdSign_eq_sign` assumes these conditions. Each subtraction of the loop sits
under the branch condition `half ≤ ·`, so truncated `Nat` subtraction agrees with the integer one.
`rocq/quantum/CdSignPythonSemantics.v` takes the other route: it runs a big-step semantics on the
syntax tree read from the Python file (`cd_sign_returns_sigma`). `ci/compare_signs.sh` runs
`cd_sign` beside `Tower.sign` at finite levels.

## Main results

* `PythonSign.cdSign_eq_sign`: at every level `k` and all `p q < 2 ^ k`, `cdSign (2 ^ k) p q` is
  `Tower.sign k (BitVec.ofNat k p) (BitVec.ofNat k q)`.
-/

@[expose] public section

namespace CayleyDickson

namespace PythonSign

/-- The `while half > 0` loop with its state `(p, q, sign, half)`, returning the value of
`cd_sign`. -/
def cdSignLoop (p q : ℕ) (sign : ℤ) (half : ℕ) : ℤ :=
  if _h : half > 0 then
    let p_hi : Bool := decide (p ≥ half)
    let q_hi : Bool := decide (q ≥ half)
    if !p_hi && !q_hi then
      cdSignLoop p q sign (half >>> 1)
    else if !p_hi && q_hi then
      let qh := q - half
      let q := p
      let p := qh
      cdSignLoop p q sign (half >>> 1)
    else if p_hi && !q_hi then
      let p := p - half
      let sign := if q ≠ 0 then -sign else sign
      cdSignLoop p q sign (half >>> 1)
    else
      let qh := q - half
      let ph := p - half
      if qh = 0 then
        -sign
      else
        let p := qh
        let q := ph
        cdSignLoop p q sign (half >>> 1)
  else
    sign
termination_by half
decreasing_by all_goals (rw [Nat.shiftRight_eq_div_pow]; omega)

/-- `cd_sign` after its two guards: `sign = 1`, `half = dim >> 1`, then the loop. -/
def cdSign (dim p q : ℕ) : ℤ := cdSignLoop p q 1 (dim >>> 1)

theorem msb_ofNat_succ {k p : ℕ} (hp : p < 2 ^ (k + 1)) :
    (BitVec.ofNat (k + 1) p).msb = decide (2 ^ k ≤ p) := by
  rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp, Nat.add_sub_cancel]

theorem setWidth_ofNat_succ (k p : ℕ) :
    (BitVec.ofNat (k + 1) p).setWidth k = BitVec.ofNat k p := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  exact Nat.mod_mod_of_dvd p (pow_dvd_pow 2 (Nat.le_succ k))

theorem ofNat_sub_two_pow {k p : ℕ} (h : 2 ^ k ≤ p) :
    BitVec.ofNat k (p - 2 ^ k) = BitVec.ofNat k p := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, ← Nat.mod_eq_sub_mod h]

theorem ofNat_eq_zero_iff {k p : ℕ} (hp : p < 2 ^ k) : BitVec.ofNat k p = 0#k ↔ p = 0 := by
  rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp,
    Nat.zero_mod]

/-- The loop entered with `half = 2 ^ k >> 1` on indices below `2 ^ k` returns the accumulated sign
times the tower sign of level `k`. -/
theorem cdSignLoop_eq : ∀ (k p q : ℕ) (s : ℤ), p < 2 ^ k → q < 2 ^ k →
    cdSignLoop p q s (2 ^ k >>> 1) =
      s * Tower.sign k (BitVec.ofNat k p) (BitVec.ofNat k q)
  | 0, p, q, s, _, _ => by
    rw [cdSignLoop]
    simp [Tower.sign, Tower.negSign]
  | k + 1, p, q, s, hp, hq => by
    have hhalf : 2 ^ (k + 1) >>> 1 = 2 ^ k := by
      rw [Nat.shiftRight_eq_div_pow, pow_succ, pow_one, Nat.mul_div_cancel _ two_pos]
    have hpos : 2 ^ k > 0 := Nat.two_pow_pos k
    have two : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ, mul_two]
    have mp := msb_ofNat_succ hp
    have mq := msb_ofNat_succ hq
    rw [hhalf, cdSignLoop, dite_eq_left hpos]
    by_cases hph : 2 ^ k ≤ p <;> by_cases hqh : 2 ^ k ≤ q <;>
      simp only [hph, hqh, decide_true, decide_false, Bool.not_true, Bool.not_false,
        Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte] <;>
      simp only [hph, hqh, decide_true, decide_false] at mp mq
    · -- both indices in the upper half
      have hqlo : q - 2 ^ k < 2 ^ k := by omega
      have hplo : p - 2 ^ k < 2 ^ k := by omega
      rw [Tower.sign, Tower.negSign_of_msb_of_msb mp mq, setWidth_ofNat_succ,
        setWidth_ofNat_succ, ← ofNat_sub_two_pow hph, ← ofNat_sub_two_pow hqh]
      simp only [ofNat_eq_zero_iff hqlo]
      split_ifs with hz hn hn
      · ring
      · exact absurd rfl hn
      all_goals
        rw [cdSignLoop_eq k _ _ _ hqlo hplo, Tower.sign]
        simp [hn]
    · -- `p` upper, `q` lower
      have hplo : p - 2 ^ k < 2 ^ k := by omega
      have hql : q < 2 ^ k := by omega
      rw [cdSignLoop_eq k _ _ _ hplo hql, Tower.sign, Tower.sign,
        Tower.negSign_of_msb_of_not_msb mp mq, setWidth_ofNat_succ, setWidth_ofNat_succ,
        ← ofNat_sub_two_pow hph]
      simp only [ne_eq, ofNat_eq_zero_iff hql]
      by_cases hz : q = 0
      · simp [hz]
      · cases Tower.negSign k (BitVec.ofNat k (p - 2 ^ k)) (BitVec.ofNat k q) <;> simp [hz]
    · -- `p` lower, `q` upper
      have hqlo : q - 2 ^ k < 2 ^ k := by omega
      have hpl : p < 2 ^ k := by omega
      rw [cdSignLoop_eq k _ _ _ hqlo hpl, Tower.sign, Tower.sign,
        Tower.negSign_of_not_msb_of_msb mp mq, setWidth_ofNat_succ, setWidth_ofNat_succ,
        ← ofNat_sub_two_pow hqh]
    · -- both indices in the lower half
      have hpl : p < 2 ^ k := by omega
      have hql : q < 2 ^ k := by omega
      rw [cdSignLoop_eq k _ _ _ hpl hql, Tower.sign, Tower.sign,
        Tower.negSign_of_not_msb_of_not_msb mp mq, setWidth_ofNat_succ, setWidth_ofNat_succ]

/-- At every level `k` and all indices below `2 ^ k`, the transcribed `cd_sign` is the sign of the
Lean tower. -/
theorem cdSign_eq_sign (k p q : ℕ) (hp : p < 2 ^ k) (hq : q < 2 ^ k) :
    cdSign (2 ^ k) p q = Tower.sign k (BitVec.ofNat k p) (BitVec.ofNat k q) := by
  rw [cdSign, cdSignLoop_eq k p q 1 hp hq, _root_.one_mul]

end PythonSign

end CayleyDickson
