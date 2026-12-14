/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GramSeventhPartition

/-!
# Seventh moment from finite integer tables

Bit a records the survival of form a. The root uses the actual edge forms
and every row mask keeps exactly the forms with zero dot product.
-/

@[expose] public section
open Filter Topology GramLimit MeasureTheory SphereMoment
namespace CayleyDickson.Tower.Projection.Seventh

def encodeForms (f : BitVec 8 → Bool) : ℕ :=
  (BitVec.ofBoolListLE (List.ofFn fun i : Fin (2^8) => f (BitVec.ofFin i))).toNat

theorem read_form (f : BitVec 8 → Bool) (a : BitVec 8) :
    Mask.bits (encodeForms f) a = f a := by
  have ha : a.toNat < 2^8 := a.isLt
  rw [Mask.bits, encodeForms, BitVec.testBit_toNat, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact ha), List.getElem_ofFn]
  rfl

def keep (r : Row) : ℕ := encodeForms fun a => !dot r a

theorem read_row : (Mask.row keep : Row → BitVec 8 → Bool) = dot := by
  funext r a
  simp only [Mask.row, keep, read_form, Bool.not_not]

def walk (w : Word) := edges false 1#8 (w.map axes)

def forms (w : Word) := ((walk w).flatMap fun (a,b,c) => [a,b,c]).toFinset

def root (w : Word) := encodeForms fun a => decide (a ∈ forms w)

theorem form_balance (i : Fin 43) (a : BitVec 8) (ha : a ∈ forms (representatives i)) :
    a ≠ 0#8 ∧ (∑ r : Row, if dot r a then 0 else 1 : ℕ) = 128 := by
  have hw : ∀ j, (0 : Fin 8) ∉ representatives j := by decide
  obtain ⟨x,hx⟩ := separates _ (hw i) false 1#8 rfl a (List.mem_toFinset.mp ha)
  constructor
  · rintro rfl
    simp [dot] at hx
  obtain ⟨e,he⟩ := changeRow x
  let f (r : Row) : ℕ := if dot r a then 0 else 1
  have pair (r : Row) : f (e r) + f r = 1 := by
    simp only [f, he, hx]
    cases dot r a <;> rfl
  have h : (∑ r, (f (e r) + f r)) = ∑ _r : Row, (1 : ℕ) :=
    Finset.sum_congr rfl fun r _ => pair r
  rw [Finset.sum_add_distrib, Equiv.sum_comp e f, Finset.sum_const, Finset.card_univ,
    show Fintype.card Row = 256 by simp [Row], smul_eq_mul, Nat.mul_one] at h
  change (∑ r, f r) = 128
  omega

def accepts (w : Word) (z : ℤ) (t : Mask.Tree) : Bool :=
  decide (1#8 = finish 1#8 (w.map axes)) &&
    (t.find (root w)).isSome && decide ((t.data (root w)).1 = z) &&
    t.all (Mask.valid (walk w) keep t commonScale)

theorem table_limit (w : Word) (z : ℤ) (t : Mask.Tree) (ok : accepts w z t = true) :
    Tendsto (term w) atTop (𝓝 ((z : ℝ) / commonScale)) := by
  simp only [accepts, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨hc, hs⟩, hv⟩, checks⟩ := ok
  have h := Mask.limit (walk w) keep t commonScale (by decide) checks _ hs
  rw [hv, read_row] at h
  refine h.congr fun n => ?_
  have e := mean_replay (walk w) dot n (forms w) (Mask.bits (root w)) 1
    (fun a _ => read_form _ a)
  rw [term_row, mean_walk _ _ _ hc dot linear]
  simpa only [one_mul, forms, walk] using e

def Verified (tables : Fin 43 → Mask.Tree) : Prop :=
  ∀ i, accepts (representatives i) (amounts i) (tables i) = true

theorem moment_of_tables (tables : Fin 43 → Mask.Tree) (ok : Verified tables) :
    moment = 5019681961 / 9035415 :=
  moment_of_full_limits fun i => table_limit (representatives i) (amounts i) (tables i) (ok i)

theorem tail_of_tables (tables : Fin 43 → Mask.Tree) (ok : Verified tables)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (u : ∀ n : ℕ, Ω → Surface (Ambient n))
    (law : ∀ n, MeasurePreserving (u n) P (uniformSphere (Ambient n))) :
    ∀ᵐ x ∂P, ∀ᶠ n in atTop,
      1 / 10 ^ 154 ≤ (Finset.card {i | 43933 / 10000 <
        (gram_isHermitian (unitOperand n (u n x))).eigenvalues i} : ℝ) / 2 ^ n :=
  tail_of_seventh_value u law (moment_of_tables tables ok)

end CayleyDickson.Tower.Projection.Seventh
