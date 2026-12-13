/- SPDX-License-Identifier: Apache-2.0 -/
module
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-! # Integer transfer of a recursive quartic witness

State 16*p+s stores label parities p and the nonzero vertex mask s.
The intended Gram expansion starts with two low bits and uses n+1 steps at dimension 8*2^n.
The Gram expansion requires a separate identification. -/

@[expose] public section
namespace GramWitnessTransfer

abbrev Vec := List (ℕ × ℤ)
def pack (a b c d : Bool) := a.toNat + 2*b.toNat + 4*c.toNat + 8*d.toNat

def flip (s : ℕ) (p q : Bool) (i j : ℕ) :=
  if s.testBit i then if s.testBit j then p || q else p && !q else p && q

def edge (s r : ℕ) : ℕ × ℤ :=
  let a := r.testBit 0
  let b := r.testBit 1
  let c := r.testBit 2
  let u := r.testBit 3
  let d := a ^^ b ^^ c
  let v := u ^^ a ^^ b
  let labels := pack a b c d
  let vertices := pack u v (u ^^ a) (u ^^ d)
  let f := flip s a u 0 2 ^^ flip s b v 1 2 ^^ flip s c v 1 3 ^^ flip s d u 0 3
  let t := (s / 16) &&& labels
  let g := t.testBit 0 ^^ t.testBit 1 ^^ t.testBit 2 ^^ t.testBit 3
  ((s ^^^ (16*labels)) ||| vertices, if f ^^ g then -1 else 1)

def start : Vec := [(12,1),(3,1),(15,2)]
def scale (a : ℤ) (w : Vec) : Vec := w.map fun (s,b) => (s,a*b)
def row (s : ℕ) := (List.range 16).map (edge s)
def advance (w : Vec) : Vec := w.flatMap fun (s,a) => scale a (row s)
def ev (w : Vec) (f : ℕ → ℤ) := (w.map (fun (s,a) => a * f s)).sum
def pull (f : ℕ → ℤ) (s : ℕ) := ev (row s) f

theorem app (w v : Vec) (f : ℕ → ℤ) : ev (w ++ v) f = ev w f + ev v f := by
  simp [ev]
theorem smul (a : ℤ) (w : Vec) (f : ℕ → ℤ) : ev (scale a w) f = a * ev w f := by
  induction w with
  | nil => simp [ev, scale]
  | cons p w ih =>
    obtain ⟨s,b⟩ := p
    unfold ev scale at *
    simp only [List.map_cons, List.sum_cons, ih, mul_add, mul_assoc]

theorem step (w : Vec) (f : ℕ → ℤ) : ev (advance w) f = ev w (pull f) := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    obtain ⟨s,a⟩ := p
    change ev (scale a (row s) ++ advance w) f = a * pull f s + ev w (pull f)
    rw [app, smul, ih]; rfl

def add (s : ℕ) (a : ℤ) : Vec → Vec
  | [] => [(s,a)]
  | (t,b)::w => if s = t then (s,a+b)::w else (t,b)::add s a w
def collect (w : Vec) := w.foldr (fun (s,a) => add s a) ([] : Vec)

theorem cons (s : ℕ) (a : ℤ) (w : Vec) (f : ℕ → ℤ) :
    ev ((s,a)::w) f = a*f s + ev w f := by simp [ev]
theorem insert (s : ℕ) (a : ℤ) (w : Vec) (f : ℕ → ℤ) :
    ev (add s a w) f = a * f s + ev w f := by
  induction w with
  | nil => exact cons _ _ _ _
  | cons p w ih =>
    obtain ⟨t,b⟩ := p
    rw [add]
    split
    next h => subst t; rw [cons,cons]; ring
    next => rw [cons,ih,cons]; ring

theorem collapse (w : Vec) (f : ℕ → ℤ) : ev (collect w) f = ev w f := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    obtain ⟨s,a⟩ := p
    change ev (add s a (collect w)) f = _
    rw [insert, ih, cons]

def x := collect (advance start)
def y := collect (advance x)
def residual := collect (advance y ++ scale (-20) y ++ scale 64 x)

/-- Check residual coefficients on reachable states using 16 rows per step. The two table proofs
share a 52 s module build on Lean 4.35.0. The state space has 256 keys. -/
theorem cancel : residual.all (fun p => p.2 == 0) = true := by decide +kernel

theorem zero_eval (w : Vec) (f : ℕ → ℤ) (h : w.all (fun p => p.2 == 0) = true) :
    ev w f = 0 := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    obtain ⟨s,a⟩ := p
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    rw [cons, h.1, ih h.2, zero_mul, add_zero]

theorem relation (f : ℕ → ℤ) : ev y (pull f) = 20 * ev y f - 64 * ev x f := by
  have h := zero_eval _ f cancel
  unfold residual at h
  rw [collapse, app, app, smul, smul, step] at h
  omega

def test : ℕ → ℕ → ℤ
  | 0 => fun s => if s < 16 then 1 else 0
  | n+1 => pull (test n)

def raw (n : ℕ) := ev x (test n)

theorem recurrence (n : ℕ) : raw (n+2) = 20 * raw (n+1) - 64 * raw n := by
  have hy (i : ℕ) : raw (i+1) = ev y (test i) := by
    unfold y
    rw [collapse, step]
    rfl
  rw [hy, hy]
  exact relation (test n)

/-- Check two initial outputs on the same 256-state transfer. The module build
measurement with the cancellation proof takes 52 s on Lean 4.35.0. -/
theorem base : raw 0 = 8 ∧ ev y (test 0) = 96 := by decide +kernel

theorem transfer_formula (n : ℕ) : 12 * raw n = 4 ^ n * ((8 * 2 ^ n)^2 + 32) := by
  have h (k : ℕ) : 12 * raw k = 64 * 16 ^ k + 32 * 4 ^ k ∧
      12 * raw (k+1) = 64 * 16 ^ (k+1) + 32 * 4 ^ (k+1) := by
    induction k with
    | zero =>
      have hx : raw 1 = ev y (test 0) := by unfold y; rw [collapse, step]; rfl
      rw [base.1, hx, base.2]
      norm_num
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have hi := ih.2
      have hj := ih.1
      rw [recurrence, pow_succ, pow_succ, pow_succ, pow_succ]
      rw [pow_succ, pow_succ] at hi
      omega
  rw [(h n).1, show (16 : ℤ) = 4 * 2^2 by norm_num, mul_pow, pow_right_comm (2 : ℤ) 2 n]
  ring

def run : ℕ → Vec → Vec
  | 0, w => w
  | n+1, w => run n (advance w)

theorem dual (n : ℕ) (w : Vec) : ev (run n w) (test 0) = ev w (test n) := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih => rw [run, ih, step, test]

theorem run_formula (n : ℕ) :
    12 * ev (run (n+1) start) (test 0) = 4 ^ n * ((8 * 2 ^ n)^2 + 32) := by
  rw [run, dual]
  have h := transfer_formula n
  unfold raw x at h
  rw [collapse] at h
  exact h

end GramWitnessTransfer
