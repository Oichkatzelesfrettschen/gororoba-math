/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.Clifford.SphereFields
public import GororobaMath.CayleyDickson.CommonKernelParity
public import GororobaMath.CayleyDickson.QuaternionModule
public import Mathlib.Algebra.QuaternionBasis

/-!
# Dimension obstruction for real Clifford actions

Four negative generators give a volume involution. Its positive space
carries a quaternion pair. Two blocks give commuting quaternion pairs,
whose matching products split twice more.
-/

@[expose] public section
namespace Clifford.RadonBound

open Module Quaternion
variable {V : Type} [AddCommGroup V] [Module ℝ V]

def stable (W : Submodule ℝ V) (A : End ℝ V) : Prop := ∀ x ∈ W, A x ∈ W
def anti (A B : End ℝ V) : Prop := A * B = -(B * A)

variable {W : Submodule ℝ V} {A B C D : End ℝ V}

theorem stable.mul (a : stable W A) (b : stable W B) : stable W (A * B) :=
  fun x h => a _ (b x h)

theorem anti.flip (h : anti A B) : anti B A := by
  unfold anti at *
  rw [h, neg_neg]

theorem anti.even (h : anti A C) (k : anti B C) : Commute (A * B) C := by
  change A * B * C = C * (A * B)
  rw [mul_assoc, k, mul_neg, ← mul_assoc, h, neg_mul, neg_neg, mul_assoc]

theorem anti.odd (h : anti A C) (k : Commute B C) : anti (A * B) C := by
  unfold anti at *
  rw [mul_assoc, k.eq, ← mul_assoc, h, neg_mul, mul_assoc]

theorem anti.square (h : anti A B) (a : A * A = -1) (b : B * B = -1) :
    A * B * (A * B) = -1 := by
  rw [← mul_assoc, mul_assoc A B A, h.flip, mul_neg, ← mul_assoc, a, neg_mul (1 : End ℝ V),
    one_mul, neg_neg, b]

private def fixed (W : Submodule ℝ V) (Q : End ℝ V) := W ⊓ Module.End.eigenspace Q 1

private theorem mem {x : V} : x ∈ fixed W A ↔ x ∈ W ∧ A x = x := by
  simp [fixed]

variable [FiniteDimensional ℝ V]

private theorem compare (a : stable W A) (aa : A * A = -1) (h : anti A B) :
    finrank ℝ (fixed W B) ≤ finrank ℝ (fixed W (-B)) := by
  have step (x : V) (hx : x ∈ fixed W B) : A x ∈ fixed W (-B) := by
    obtain ⟨hw, hx⟩ := mem.mp hx
    refine mem.mpr ⟨a _ hw, ?_⟩
    change -(B * A) x = _
    rw [← LinearMap.neg_apply, ← h, _root_.mul_apply_eq_comp, hx]
  let f := (A.comp (fixed W B).subtype).codRestrict (fixed W (-B)) (fun x => step x x.property)
  apply LinearMap.finrank_le_finrank_of_injective (f := f)
  intro x y e
  have he : A x.val = A y.val := congrArg Subtype.val e
  have t := congrArg A he
  rw [← _root_.mul_apply_eq_comp, ← _root_.mul_apply_eq_comp, aa] at t
  exact Subtype.ext (by simpa using t)

theorem halve (a : stable W A) (b : stable W B) (aa : A * A = -1) (bb : B * B = 1)
    (h : anti A B) :
    ∃ U : Submodule ℝ V, finrank ℝ W = 2 * finrank ℝ U ∧
      ∀ T, stable W T → Commute T B → stable U T := by
  refine ⟨fixed W B, ?_, ?_⟩
  · have eq : finrank ℝ (fixed W B) = finrank ℝ (fixed W (-B)) := by
      refine le_antisymm (compare a aa h) ?_
      have t := compare (B := -B) a aa (by unfold anti; rw [mul_neg, neg_mul, h])
      rwa [neg_neg] at t
    have top : fixed W B ⊔ fixed W (-B) = W := by
      refine le_antisymm (sup_le inf_le_left inf_le_left) ?_
      intro x hx
      have e : B (B x) = x := by rw [← _root_.mul_apply_eq_comp, bb, _root_.one_apply_eq_self]
      have hp : x + B x ∈ fixed W B := mem.mpr ⟨W.add_mem hx (b _ hx), by
        rw [map_add, e, add_comm]⟩
      have hm : x - B x ∈ fixed W (-B) := mem.mpr ⟨W.sub_mem hx (b _ hx), by
        rw [LinearMap.neg_apply, map_sub, e, neg_sub]⟩
      have u := Submodule.add_mem_sup hp hm
      rw [add_add_sub_cancel, ← two_smul ℝ x] at u
      exact (Submodule.smul_mem_iff _ (by norm_num : (2 : ℝ) ≠ 0)).mp u
    have bot : fixed W B ⊓ fixed W (-B) = ⊥ := by
      apply eq_bot_iff.mpr
      intro x hx
      have e := (mem.mp hx.2).2
      rw [LinearMap.neg_apply, (mem.mp hx.1).2] at e
      change x = 0
      have ex : (2 : ℝ) • x = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp e.symm
      exact (smul_eq_zero.mp ex).resolve_left (by norm_num)
    have t := Submodule.finrank_sup_add_finrank_inf_eq (fixed W B) (fixed W (-B))
    rw [top, bot, finrank_bot] at t
    omega
  · intro T t c x hx
    obtain ⟨hw, hx⟩ := mem.mp hx
    refine mem.mpr ⟨t _ hw, ?_⟩
    rw [← _root_.mul_apply_eq_comp, ← c.eq, _root_.mul_apply_eq_comp, hx]

structure Pair (W : Submodule ℝ V) (A B : End ℝ V) : Prop where
  left : stable W A
  right : stable W B
  sq : A * A = -1
  sq' : B * B = -1
  swap : anti A B

theorem Pair.rank (p : Pair W A B) : 4 ∣ finrank ℝ W := by
  let I := A.restrict p.left
  let J := B.restrict p.right
  let q : QuaternionAlgebra.Basis (End ℝ W) (-1 : ℝ) 0 (-1) :=
    { i := I
      j := J
      k := I * J
      i_mul_i := by
        simp only [neg_smul, one_smul, zero_smul, add_zero]
        ext x
        change (A * A) x.val = -x.val
        rw [p.sq]; rfl
      j_mul_j := by
        simp only [neg_smul, one_smul]
        ext x
        change (B * B) x.val = -x.val
        rw [p.sq']; rfl
      i_mul_j := rfl
      j_mul_i := by
        rw [zero_smul, zero_sub]
        ext x
        change (B * A) x.val = -(A * B) x.val
        rw [p.swap.flip]; rfl }
  let _ : Module ℍ[ℝ] W := Module.compHom W q.liftHom.toRingHom
  have : IsScalarTower ℝ ℍ[ℝ] W := ⟨fun r h v => by
    change (q.liftHom (r • h)) v = r • (q.liftHom h v)
    rw [map_smul, LinearMap.smul_apply]⟩
  exact Module.four_dvd_finrank_of_quaternion W

structure Action (W : Submodule ℝ V) (r : ℕ) (g : ℕ → End ℝ V) : Prop where
  keep : ∀ i, i < r → stable W (g i)
  sq : ∀ i, i < r → g i * g i = -1
  swap : ∀ i j, i < r → j < r → i ≠ j → anti (g i) (g j)

omit [FiniteDimensional ℝ V] in
private theorem together (h : Commute A B) (a : A * A = -1) (b : B * B = -1) :
    A * B * (A * B) = 1 := by
  rw [← mul_assoc, mul_assoc A B A, ← h.eq, ← mul_assoc, a, mul_assoc, b, neg_mul_neg, one_mul]

omit [FiniteDimensional ℝ V] in
private theorem shared (a : A * A = -1) (h : anti A B) (i : anti A C) (j : anti B C) :
    anti (A * B) (A * C) := by
  have e (T : End ℝ V) (t : anti A T) : A * T * A = T := by
    rw [mul_assoc, t.flip, mul_neg, ← mul_assoc, a, neg_mul, one_mul, neg_neg]
  unfold anti
  rw [← mul_assoc, e B h, ← mul_assoc (A * C), e C i, j]

variable {r : ℕ} {g : ℕ → End ℝ V}

theorem block (t : Action W (r + 4) g) :
    ∃ U : Submodule ℝ V, finrank ℝ W = 2 * finrank ℝ U ∧
      Pair U (g 0 * g 1) (g 0 * g 2) ∧ Action U r (fun i => g (i + 4)) ∧
      ∀ T, stable W T → (∀ j, j < 4 → Commute T (g j)) → stable U T := by
  have s (i j : ℕ) (hi : i < 4) (hj : j < 4) (ne : i ≠ j) :=
    t.swap i j (by omega) (by omega) ne
  have a := s 0 1 (by decide) (by decide) (by decide)
  have b := s 0 2 (by decide) (by decide) (by decide)
  have c := s 0 3 (by decide) (by decide) (by decide)
  have d := s 1 2 (by decide) (by decide) (by decide)
  have e := s 1 3 (by decide) (by decide) (by decide)
  have f := s 2 3 (by decide) (by decide) (by decide)
  have u := t.sq 0 (by omega)
  have v := t.sq 1 (by omega)
  have w := t.sq 2 (by omega)
  have z := t.sq 3 (by omega)
  have k (i : ℕ) (h : i < 4) := t.keep i (by omega)
  let Q := g 0 * g 1 * (g 2 * g 3)
  have q : Q * Q = 1 :=
    together ((b.even d).mul_right (c.even e)) (a.square u v) (f.square w z)
  have p (X Y : End ℝ V) (h : anti X Y) : anti (X * Y) X := by
    have ht := h.flip
    unfold anti at ht ⊢
    rw [mul_assoc, ht, mul_neg]
  have p' (X Y : End ℝ V) (h : anti X Y) : anti (X * Y) Y := h.odd (Commute.refl Y)
  have q0 : anti Q (g 0) := (p _ _ a).odd (b.flip.even c.flip)
  have q1 : anti Q (g 1) := (p' _ _ a).odd (d.flip.even e.flip)
  have q2 : anti Q (g 2) := by
    unfold Q
    rw [((b.even d).mul_right (c.even e)).eq]
    exact (p _ _ f).odd (b.even d)
  obtain ⟨U, dim, keep⟩ := halve (k 0 (by decide))
    (((k 0 (by decide)).mul (k 1 (by decide))).mul ((k 2 (by decide)).mul (k 3 (by decide))))
    u q q0.flip
  refine ⟨U, dim, ⟨keep _ ((k 0 (by decide)).mul (k 1 (by decide))) (q0.flip.even q1.flip),
    keep _ ((k 0 (by decide)).mul (k 2 (by decide))) (q0.flip.even q2.flip),
    a.square u v, b.square u w, shared u a b d⟩, ?_, ?_⟩
  · constructor
    · intro i hi
      have l (j : ℕ) (hj : j < 4) := t.swap j (i + 4) (by omega) (by omega) (by omega)
      exact keep _ (t.keep _ (by omega)) (((l 0 (by decide)).even (l 1 (by decide))).mul_left
        ((l 2 (by decide)).even (l 3 (by decide)))).symm
    · exact fun i hi => t.sq _ (by omega)
    · exact fun i j hi hj ne => t.swap _ _ (by omega) (by omega) (by omega)
  · intro T ht h
    exact keep T ht (((h 0 (by decide)).mul_right (h 1 (by decide))).mul_right
      ((h 2 (by decide)).mul_right (h 3 (by decide))))

theorem paired (p : Pair W A B) (q : Pair W C D)
    (ac : Commute A C) (ad : Commute A D) (bc : Commute B C) (bd : Commute B D) :
    ∃ U : Submodule ℝ V, finrank ℝ W = 4 * finrank ℝ U ∧
      ∀ T, stable W T → Commute T A → Commute T B → Commute T C → Commute T D → stable U T := by
  obtain ⟨Y, ey, y⟩ := halve p.right (p.left.mul q.left) p.sq' (together ac p.sq q.sq)
    (p.swap.odd bc.symm).flip
  have comm : Commute (B * D) (A * C) := by
    change B * D * (A * C) = A * C * (B * D)
    rw [← mul_assoc, mul_assoc B D A, ← ad.eq, ← mul_assoc, p.swap.flip,
      neg_mul, neg_mul, mul_assoc (A * B), q.swap.flip, mul_neg, neg_neg,
      ← mul_assoc, mul_assoc A B C, bc.eq, ← mul_assoc, mul_assoc]
  obtain ⟨U, eu, u⟩ := halve (y A p.left ((Commute.refl A).mul_right ac))
    (y _ (p.right.mul q.right) comm) p.sq (together bd p.sq' q.sq') (p.swap.flip.odd ad.symm).flip
  exact ⟨U, by omega, fun T t a b c d => u T (y T t (a.mul_right c)) (b.mul_right d)⟩

theorem eight (t : Action W (r + 8) g) :
    ∃ U : Submodule ℝ V, finrank ℝ W = 16 * finrank ℝ U ∧ Action U r (fun i => g (i + 8)) := by
  obtain ⟨Y, ey, p, tail, _⟩ := block (r := r + 4) t
  obtain ⟨Z, ez, q, rest, keep⟩ := block (r := r) tail
  have l (i j : ℕ) (hi : i < 4) (hj : j < r + 4) :=
    t.swap i (j + 4) (by omega) (by omega) (by omega)
  have c (i j : ℕ) (hi : i < 4) (hj : j < r + 4) :=
    (l 0 j (by decide) hj).even (l i j hi hj)
  have d (i j : ℕ) (hi : i < 4) (hj : j < 4) :=
    (c i 0 hi (by omega)).mul_right (c i j hi (by omega))
  have p' : Pair Z (g 0 * g 1) (g 0 * g 2) :=
    ⟨keep _ p.left (fun j hj => c 1 j (by decide) (by omega)),
      keep _ p.right (fun j hj => c 2 j (by decide) (by omega)), p.sq, p.sq', p.swap⟩
  obtain ⟨U, eu, u⟩ := paired p' q (d 1 1 (by decide) (by decide)) (d 1 2 (by decide) (by decide))
    (d 2 1 (by decide) (by decide)) (d 2 2 (by decide) (by decide))
  refine ⟨U, by omega, ?_, rest.sq, rest.swap⟩
  intro i hi
  have m (j : ℕ) (hj : j < 8) := t.swap j (i + 8) (by omega) (by omega) (by omega)
  exact u _ (rest.keep i hi) ((m 0 (by decide)).even (m 1 (by decide))).symm
    ((m 0 (by decide)).even (m 2 (by decide))).symm
    ((m 4 (by decide)).even (m 5 (by decide))).symm
    ((m 4 (by decide)).even (m 6 (by decide))).symm

private theorem small (c : ℕ) (hc : c < 4) (t : Action W (2 ^ c) g) :
    2 ^ (c + 1) ∣ finrank ℝ W := by
  interval_cases c
  · let I := (g 0).restrict (t.keep 0 (by decide))
    have sq : I * I = -1 := by
      ext x
      change (g 0 * g 0) x.val = -x.val
      rw [t.sq 0 (by decide)]; rfl
    exact even_iff_two_dvd.mp (even_finrank_of_mul_self_eq_neg_one
      (fun c => by nlinarith [sq_nonneg c]) I sq)
  · exact Pair.rank (A := g 0) (B := g 1)
      ⟨t.keep 0 (by decide), t.keep 1 (by decide), t.sq 0 (by decide), t.sq 1 (by decide),
        t.swap 0 1 (by decide) (by decide) (by decide)⟩
  · obtain ⟨U, eq, p, _⟩ := block (r := 0) t
    rw [eq]
    exact Nat.mul_dvd_mul_left 2 p.rank
  · obtain ⟨U, eq, _⟩ := eight (r := 0) t
    rw [eq]
    exact dvd_mul_right 16 _

theorem obstruction (c d : ℕ) (hc : c < 4) (t : Action W (2 ^ c + 8 * d) g) :
    2 ^ (4 * d + c + 1) ∣ finrank ℝ W := by
  induction d generalizing W g with
  | zero => simpa using small c hc (by simpa using t : Action W (2 ^ c) g)
  | succ d ih =>
    rw [Nat.mul_succ, ← add_assoc] at t
    obtain ⟨U, eq, s⟩ := eight t
    rw [eq, show 4 * (d + 1) + c + 1 = 4 + (4 * d + c + 1) by omega, pow_add]
    exact Nat.mul_dvd_mul_left 16 (ih s)

open CayleyDickson.Tower

/-- Real anticommuting complex structures satisfy the dimension bound
even without a skew-adjointness hypothesis. -/
theorem upper (hn : finrank ℝ V ≠ 0) (A : Fin r → End ℝ V)
    (sq : ∀ i, A i * A i = -1) (ac : ∀ i j, i ≠ j → anti (A i) (A j)) :
    r < hurwitzRadon (finrank ℝ V) := by
  by_contra! h
  let b := (finrank ℝ V).factorization 2
  let F (i : ℕ) := if hi : i < r then A ⟨i, hi⟩ else 0
  have t : Action ⊤ (hurwitzRadon (finrank ℝ V)) F := by
    refine ⟨fun _ _ _ _ => Submodule.mem_top, ?_, ?_⟩
    · intro i hi
      simp only [F, dite_eq_left (hi.trans_le h), sq]
    · intro i j hi hj e
      simp only [F, dite_eq_left (hi.trans_le h), dite_eq_left (hj.trans_le h)]
      exact ac _ _ (fun hij => e (congrArg Fin.val hij))
  have u := obstruction (b % 4) (b / 4) (by omega) t
  rw [finrank_top, Nat.prime_two.pow_dvd_iff_le_factorization hn] at u
  change 4 * (b / 4) + b % 4 + 1 ≤ b at u
  omega

open SphereFields Matrix

/-- Sharpness for real matrices in every positive dimension. -/
theorem sharp {n : ℕ} (hn : n ≠ 0) :
    IsGreatest {k | ∃ M : Fin k → Matrix (Fin n) (Fin n) ℝ,
      (∀ i, (M i)ᵀ = -M i) ∧ (∀ i, M i * M i = -1) ∧
      ∀ i j, i ≠ j → M i * M j = -(M j * M i)} (hurwitzRadon n - 1) := by
  constructor
  · obtain ⟨A, h⟩ := construction n
    refine ⟨fun i => (Int.castRingHom ℝ).mapMatrix (A i), ?_, ?_, ?_⟩
    · intro i
      rw [← map_neg, ← h.skew]; rfl
    · intro i
      rw [← map_mul, h.square, map_neg, map_one]
    · intro i j e
      rw [← map_mul, ← map_mul, h.anti i j e, map_neg]
  · rintro k ⟨M, _, sq, ac⟩
    have h := upper (V := Fin n → ℝ) (by simpa using hn) (fun i => toLin' (M i))
      (by
        intro i
        change (M i).mulVecLin ∘ₗ (M i).mulVecLin = _
        rw [← Matrix.mulVecLin_mul, sq]
        change toLin' (-1 : Matrix (Fin n) (Fin n) ℝ) = -1
        rw [map_neg]
        exact congrArg Neg.neg Matrix.mulVecLin_one)
      (by
        intro i j e
        change (M i).mulVecLin ∘ₗ (M j).mulVecLin = -((M j).mulVecLin ∘ₗ (M i).mulVecLin)
        rw [← Matrix.mulVecLin_mul, ← Matrix.mulVecLin_mul, ac i j e]
        change toLin' (-(M j * M i)) = _
        rw [map_neg]
        rfl)
    rw [finrank_pi, Fintype.card_fin] at h
    omega

end Clifford.RadonBound
