/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.Analysis.CataldoFixed

@[expose] public section
namespace GororobaMath.Cataldo.Fixed

def Box.recip (a : Box) : Box :=
  ⟨scale * scale / a.hi, -(-(scale * scale) / a.lo)⟩

def invOK (a r : Box) : Bool :=
  decide ((0 < a.lo ∧ 0 < r.lo ∧ 0 < r.hi ∧
        r.lo * a.hi ≤ scale * scale ∧ scale * scale ≤ r.hi * a.lo) ∨
      (a.hi < 0 ∧ r.lo < 0 ∧ r.hi < 0 ∧
        scale * scale ≤ r.lo * a.hi ∧ r.hi * a.lo ≤ scale * scale))

structure Params where
  a : Box
  b : Box
  d : Box
  e : Box
  r : Box
  s : Box

structure State where
  x : Box
  g : Box
  h : Box
  i : Box
  j : Box
  v : Box
  m : Box
  ok : Bool

def start : State :=
  ⟨.ofInt 1, .ofInt 0, .ofInt 0, .ofInt 0, .ofInt 0, .ofInt 1, .ofInt 0, true⟩

def step (p : Params) (n : ℕ) (q : State) : State :=
  let two := Box.ofInt 2
  let g := q.x.add q.g
  let h := ((two.mul q.x).add q.g).add q.h
  let i := p.r.mul (q.x.add q.i)
  let j := p.r.mul (((two.mul q.x).add q.i).add q.j)
  let k := Box.ofInt (n+1)
  let den := k.mul ((Box.ofInt n).add (two.mul p.s))
  let num := (((p.a.mul g).add (p.b.mul h)).add (p.d.mul i)).add (p.e.mul j)
  let x := num.mul den.recip
  let w := (Box.ofInt (2^(n+1))).recip
  let t := x.mul w
  ⟨x,g,h,i,j,q.v.add t,q.m.add (k.mul t),
    q.ok && invOK den den.recip && invOK (Box.ofInt (2^(n+1))) w &&
    (decide (24 ≤ n+1) || decide (-4*scale ≤ x.lo ∧ x.hi ≤ 4*scale))⟩

def run (p : Params) : ℕ → State
  | 0 => start
  | n+1 => step p n (run p n)

structure Inputs (p : Params) (A B D E r s : ℝ) : Prop where
  a : Covers p.a A
  b : Covers p.b B
  d : Covers p.d D
  e : Covers p.e E
  ratio : Covers p.r r
  exponent : Covers p.s s

structure Encloses (q : State) (u : CompactPrefix) : Prop where
  x : Covers q.x u.state.coeff
  g : Covers q.g u.state.simple
  h : Covers q.h u.state.double
  i : Covers q.i u.state.remoteSimple
  j : Covers q.j u.state.remoteDouble
  v : Covers q.v u.value
  m : Covers q.m u.moment

theorem previous_ok {p : Params} {n : ℕ} (h : (run p (n + 1)).ok = true) :
    (run p n).ok = true := by
  simp only [run, step, Bool.and_eq_true] at h
  exact h.1.1.1

theorem earlier_ok {p : Params} {n : ℕ} (h : (run p n).ok = true) :
    ∀ k ≤ n, (run p k).ok = true := by
  induction n with
  | zero => exact fun k hk => (Nat.eq_zero_of_le_zero hk).symm ▸ h
  | succ n ih =>
    intro k hk
    rcases hk.eq_or_lt with rfl|lt
    · exact h
    · exact ih (previous_ok h) _ (Nat.le_of_lt_succ lt)

theorem small_bounds {p : Params} {k : ℕ} (hk : k < 24) (h : (run p k).ok = true) :
    -4*scale ≤ (run p k).x.lo ∧ (run p k).x.hi ≤ 4*scale := by
  cases k with
  | zero => norm_num [run, start, Box.ofInt, scale]
  | succ n =>
    simp only [run, step, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    exact h.2.resolve_left (not_le.mpr hk)

theorem Covers.recip {a : Box} {x : ℝ} (ha : Covers a x) (hok : invOK a a.recip = true) :
    Covers a.recip x⁻¹ := by
  unfold invOK at hok
  exact ha.inv (of_decide_eq_true hok)

theorem Covers.denom {sBox : Box} {s : ℝ} (hs : Covers sBox s) (n : ℕ) :
    Covers ((Box.ofInt (n + 1)).mul ((Box.ofInt n).add ((Box.ofInt 2).mul sBox)))
      (((n : ℝ) + 1) * ((n : ℝ) + 2 * s)) := by
  have hk : Covers (Box.ofInt (n + 1)) ((n : ℝ) + 1) := by
    simpa using Covers.ofInt (n + 1)
  have hn : Covers (Box.ofInt n) (n : ℝ) := by
    simpa using Covers.ofInt n
  have h2 : Covers (Box.ofInt 2) (2 : ℝ) := by
    simpa using Covers.ofInt 2
  exact hk.mul (hn.add (h2.mul hs))

theorem Covers.pow_half (n : ℕ)
    (hok : invOK (Box.ofInt (2 ^ (n + 1))) (Box.ofInt (2 ^ (n + 1))).recip = true) :
    Covers (Box.ofInt (2 ^ (n + 1))).recip ((1 / 2 : ℝ) ^ (n + 1)) := by
  have hpow : Covers (Box.ofInt (2 ^ (n + 1))) ((2 : ℝ) ^ (n + 1)) := by
    simpa using Covers.ofInt (2 ^ (n + 1))
  have hinv := hpow.recip hok
  have heq : ((2 : ℝ) ^ (n + 1))⁻¹ = (1 / 2 : ℝ) ^ (n + 1) := by
    rw [one_div, inv_pow]
  rwa [heq] at hinv

theorem Inputs.advance {p : Params} {A B D E r s : ℝ} (hp : Inputs p A B D E r s)
    {q : State} {old : CompactPrefix} (n : ℕ) (hq : Encloses q old)
    (hok : (step p n q).ok = true) :
    let u := poleNext A B D E r s n old.state
    let term := u.coeff * (1 / 2 : ℝ) ^ (n + 1)
    Encloses (step p n q) ⟨u, old.value + term, old.moment + ((n : ℝ) + 1) * term⟩ := by
  simp only [step, Bool.and_eq_true] at hok
  have h2 : Covers (Box.ofInt 2) (2 : ℝ) := by simpa using Covers.ofInt 2
  have hk : Covers (Box.ofInt (n + 1)) ((n : ℝ) + 1) := by simpa using Covers.ofInt (n + 1)
  have hg : Covers (q.x.add q.g) (old.state.coeff + old.state.simple) :=
    hq.x.add hq.g
  have hh : Covers ((((Box.ofInt 2).mul q.x).add q.g).add q.h)
      (2 * old.state.coeff + old.state.simple + old.state.double) :=
    ((h2.mul hq.x).add hq.g).add hq.h
  have hi : Covers (p.r.mul (q.x.add q.i)) (r * (old.state.coeff + old.state.remoteSimple)) :=
    hp.ratio.mul (hq.x.add hq.i)
  have hj : Covers (p.r.mul ((((Box.ofInt 2).mul q.x).add q.i).add q.j))
      (r * (2 * old.state.coeff + old.state.remoteSimple + old.state.remoteDouble)) :=
    hp.ratio.mul (((h2.mul hq.x).add hq.i).add hq.j)
  have hnum := (((hp.a.mul hg).add (hp.b.mul hh)).add (hp.d.mul hi)).add (hp.e.mul hj)
  have hden := Covers.denom hp.exponent n
  have hden_inv := hden.recip hok.1.1.2
  have hx := hnum.mul hden_inv
  rw [← div_eq_mul_inv] at hx
  have hw := Covers.pow_half n hok.1.2
  have ht := hx.mul hw
  exact ⟨hx, hg, hh, hi, hj, hq.v.add ht, hq.m.add (hk.mul ht)⟩

theorem Inputs.encloses {p : Params} {A B D E r s : ℝ} (hp : Inputs p A B D E r s)
    (n : ℕ) (hok : (run p n).ok = true) :
    Encloses (run p n) (prefixWalk A B D E r s n) := by
  induction n with
  | zero =>
    have h0 : Covers (Box.ofInt 0) (0 : ℝ) := by simpa using Covers.ofInt 0
    have h1 : Covers (Box.ofInt 1) (1 : ℝ) := by simpa using Covers.ofInt 1
    exact ⟨h1, h0, h0, h0, h0, h1, h0⟩
  | succ n ih =>
    exact hp.advance n (ih (previous_ok hok)) hok
end GororobaMath.Cataldo.Fixed
