/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GramCanonical

/-!
# Seventh-order contraction and symmetry

An insertion code enumerates odd-position orderings with the even list fixed.
Each reduction checks a finite-word identity before it transports the limit.
The 43 full representative limits remain explicit inputs.
-/

@[expose] public section
open Filter Topology GramLimit
namespace CayleyDickson.Tower.Projection.Seventh

theorem loop_form (w : Word) (n : ℕ) (h : 0 ∉ w) :
    term w n = (∑ x : Fin 7 → BitVec n,
      loopSum (w.map (Fin.cons (0 : BitVec n) x))) / (256 : ℝ)^n := by
  rw [term, ← (Fin.consEquiv fun _ : Fin 8 => BitVec n).sum_comp,
    Fintype.sum_prod_type, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  unfold loopSum
  apply Finset.sum_congr rfl
  intro a _
  have eq : w.map (Fin.cons (α := fun _ : Fin 8 => BitVec n) a x) =
      w.map (Fin.cons (α := fun _ : Fin 8 => BitVec n) 0 x) := by
    apply List.map_congr_left
    intro i hi
    cases i using Fin.cases with
    | zero => exact (h hi).elim
    | succ => simp
  change signedWalk false a a _ = signedWalk false a a _
  rw [← eq]
  rfl

theorem turn (w v : Word) (hw : w.Perm (v ++ v)) (hz : 0 ∉ w) (k n : ℕ) :
    term (w.rotate k) n = term w n := by
  rw [loop_form _ _ (by simpa using hz), loop_form _ _ hz]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  rw [List.map_rotate]
  apply Fifth.cyclic _ (v.map (Fin.cons (0 : BitVec n) x))
  rw [← List.map_append]
  exact hw.map _

theorem mirror (w : Word) (hw : w.length % 2 = 0) (hz : 0 ∉ w) (n : ℕ) :
    term w.reverse n = term w n := by
  rw [loop_form _ _ (by simpa using hz), loop_form _ _ hz]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  rw [List.map_reverse, loop_reverse _ (by rw [List.length_map, hw])]

theorem contract (p : Fin 8) (w : Word) (n : ℕ) :
    term (p :: p :: w) n = term w n := by
  unfold term
  congr 1
  exact Finset.sum_congr rfl fun x _ =>
    cancel_inside false (x p) (x 0) (x 0) [] (w.map x)
theorem lower (w : List (Fin 7)) (n : ℕ) :
    term (w.map Fin.castSucc) n = Sixth.term w n := by
  have card : Fintype.card (BitVec n) = 2^n :=
    Fintype.card_congr (labels n) |>.trans (Fintype.card_fin _)
  rw [term, Sixth.term, ← (Fin.snocEquiv fun _ : Fin 8 => BitVec n).sum_comp,
    Fintype.sum_prod_type]
  have aux (a : BitVec n) (x : Fin 7 → BitVec n) :
      (Fin.snocEquiv (fun _ : Fin 8 => BitVec n) (a,x)) ∘ Fin.castSucc = x := by
    funext i
    simp [Fin.snocEquiv]
  have zero (a : BitVec n) (x : Fin 7 → BitVec n) :
      Fin.snocEquiv (fun _ : Fin 8 => BitVec n) (a,x) 0 = x 0 :=
    congrFun (aux a x) 0
  simp only [List.map_map, aux, zero, Finset.sum_const, Finset.card_univ, card,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [show (256:ℝ)^n = 2^n * 128^n by rw [← mul_pow]; norm_num]
  field_simp

abbrev OrderCode := Fin 7 × Fin 6 × Fin 5 × Fin 4 × Fin 3 × Fin 2

def arrangement (t : OrderCode) : Word :=
  ((((([7].insertIdx t.2.2.2.2.2 6).insertIdx t.2.2.2.2.1 5).insertIdx t.2.2.2.1 4
    ).insertIdx t.2.2.1 3).insertIdx t.2.1 2).insertIdx t.1 1

private theorem placed {u v : Word} (h : u.Perm v) (a : Fin 8) (i : Fin (v.length + 1)) :
    (u.insertIdx i a).Perm (a :: v) :=
  (List.perm_insertIdx a u (by rw [h.length_eq]; exact Nat.le_of_lt_succ i.isLt)).trans (h.cons a)

theorem arrangement_perm (t : OrderCode) : (arrangement t).Perm labels7 := by
  rcases t with ⟨i,j,k,l,m,p⟩
  have h : ([7] : Word).Perm [7] := List.Perm.refl _
  exact placed (placed (placed (placed (placed (placed h 6 p) 5 m) 4 l) 3 k) 2 j) 1 i

private theorem take_letter {w v : Word} {a : Fin 8} (h : w.Perm (a :: v)) :
    ∃ (i : Fin (v.length + 1)) (u : Word), u.Perm v ∧ w = u.insertIdx i a := by
  have ha := h.mem_iff.mpr List.mem_cons_self
  have lt := List.idxOf_lt_length_iff.mpr ha
  rw [h.length_eq, List.length_cons] at lt
  exact ⟨⟨_,lt⟩,_,by simpa using h.erase a, (insert_back ha).symm⟩

noncomputable def orderingEquiv : OrderCode ≃ Ordering :=
  Equiv.ofBijective (fun t => ⟨arrangement t, arrangement_perm t⟩) (by
    apply (Fintype.bijective_iff_surjective_and_card _).mpr
    constructor
    · rintro ⟨w,hw⟩
      change w.Perm [1,2,3,4,5,6,7] at hw
      obtain ⟨i,_,hi,rfl⟩ := take_letter hw
      obtain ⟨j,_,hj,rfl⟩ := take_letter hi
      obtain ⟨k,_,hk,rfl⟩ := take_letter hj
      obtain ⟨l,_,hl,rfl⟩ := take_letter hk
      obtain ⟨m,_,hm,rfl⟩ := take_letter hl
      obtain ⟨p,u,hp,rfl⟩ := take_letter hm
      have : u = [7] := by simpa using hp
      subst u
      exact ⟨(i,j,k,l,m,p),rfl⟩
    · rw [← Fintype.card_congr enumeration, Fintype.card_fin, List.length_permutations]
      simp [OrderCode, labels7]
      rfl)

def ordered (t : OrderCode) := interleave labels7 (arrangement t)

theorem ordered_perm (t : OrderCode) : (ordered t).Perm (labels7 ++ labels7) :=
  canonical_perm (orderingEquiv t)

def commonScale : ℤ := 19923090075

inductive Reduction where
  | short (k : ℕ) (f : Fin 8 → Fin 8) (v : Sixth.Word)
  | full (rev : Bool) (k : ℕ) (f : Fin 8 → Fin 8) (i : Fin 43)

variable (rep : Fin 43 → Word) (amount : Fin 43 → ℤ)

def Reduction.check (w : Word) : Reduction → Bool
  | .short k f v =>
    decide ((f 0 = 0 ∧ ∀ a b, f a = f b → a = b) ∧
      w.rotate k = ((7 : Fin 8) :: 7 :: v.map Fin.castSucc).map f ∧
      Sixth.verified v = true)
  | .full rev k f i =>
    decide ((f 0 = 0 ∧ ∀ a b, f a = f b → a = b) ∧
      (if rev then w.reverse else w).rotate k = (rep i).map f)

def Reduction.weight : Reduction → ℤ
  | .short _ _ v => Sixth.units (Sixth.route v) * 765
  | .full _ _ _ i => amount i

def FullLimits : Prop := ∀ i, Tendsto (term (rep i)) atTop (𝓝 ((amount i : ℝ) / commonScale))

theorem reduction_limit (h : FullLimits rep amount) (t : OrderCode) (a : Reduction)
    (ok : a.check rep (ordered t) = true) :
    Tendsto (term (ordered t)) atTop (𝓝 ((a.weight amount : ℝ) / commonScale)) := by
  have perm := ordered_perm t
  have zero : 0 ∉ ordered t :=
    fun he => (by decide : (0 : Fin 8) ∉ labels7 ++ labels7) (perm.mem_iff.mp he)
  cases a with
  | short k f v =>
    simp only [Reduction.check, decide_eq_true_eq] at ok
    obtain ⟨⟨hf,inj⟩,eq,hv⟩ := ok
    obtain ⟨hp,hr⟩ := Bool.and_eq_true_iff.mp hv
    let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp fun _ _ => inj _ _)
    have ratio (z : ℤ) : ((z * 765 : ℤ) : ℝ) / commonScale = z / (Sixth.scale : ℝ) := by
      push_cast
      norm_num [commonScale, Sixth.scale]
      ring
    rw [Reduction.weight, ratio]
    refine (Sixth.route_limit v (of_decide_eq_true hp) _ hr).congr fun n => ?_
    rw [← turn _ _ perm zero k, eq, show f = ⇑e from rfl, rename _ e hf, contract, lower]
  | full rev k f i =>
    simp only [Reduction.check, decide_eq_true_eq] at ok
    obtain ⟨⟨hf,inj⟩,eq⟩ := ok
    let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp fun _ _ => inj _ _)
    have p : (if rev then (ordered t).reverse else ordered t).Perm (labels7 ++ labels7) := by
      split
      · exact (List.reverse_perm _).trans perm
      · exact perm
    have hz : 0 ∉ (if rev then (ordered t).reverse else ordered t) :=
      fun he => zero (perm.mem_iff.mpr (p.mem_iff.mp he))
    refine (h i).congr fun n => ?_
    rw [← rename _ e hf, show (rep i).map e = _ from eq.symm, turn _ _ p hz]
    split
    · exact mirror _ (by rw [perm.length_eq]; decide) zero n
    · rfl

theorem moment_of_reductions (h : FullLimits rep amount) (route : OrderCode → Reduction)
    (ok : ∀ t, (route t).check rep (ordered t) = true)
    (total : ∑ t, (route t).weight amount = 5019681961 * 2205) :
    moment = 5019681961 / 9035415 := by
  rw [canonical_sum, ← orderingEquiv.sum_comp canonicalValue]
  have each (t : OrderCode) : canonicalValue (orderingEquiv t) =
      ((route t).weight amount : ℝ) / commonScale :=
    tendsto_nhds_unique (converges _ (canonical_perm (orderingEquiv t))).choose_spec.1
      (reduction_limit rep amount h t _ (ok t))
  simp only [each, ← Finset.sum_div, ← Int.cast_sum, total]
  norm_num [commonScale]

end CayleyDickson.Tower.Projection.Seventh
