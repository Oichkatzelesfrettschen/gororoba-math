/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.BooleanAnf
public import GororobaMath.CayleyDickson.TwoTermRecursion

/-!
# The aligned pairs of two basis units form an initial segment

Indices are bit vectors with the top bit outermost. The signs are `Tower.negSign`, those of the
product `(a, b)(c, d) = (ac - d*b, da + bc*)` and the convention of `cd_core.cd_sign`.

For distinct nonzero indices `i` and `j` of level `k = m + 2` the pair `{x, partner i j x}` of the
operand `e i + e j` is aligned or not (`Tower.misaligned`), and `Tower.alignedPairCount k i j`
counts the aligned pairs. `Tower.exists_segment_coordinates` states that the count fixes the set up
to an affine map: an affine surjection `q` of the indices onto `BitVec (m + 1)`, whose fibers are
the pairs, sends the aligned indices exactly to the values below `alignedPairCount k i j`.

The proof carries a chart through the doubling (`Tower.SegmentChart`). The chart `f` is an affine
bijection of `BitVec (m + 2)` onto `BitVec m × Bool × Bool`. It places `0`, `i`, `j` and
`i ^^^ j` in the block over one value `c`, and the aligned indices are those over the values below
`c`. For `i` and `j` in the same half the aligned set of level `k + 1` is two copies of that of
level `k` (`Tower.misaligned_cons_same`). For different halves it is the complement of the aligned
set and the four special indices (`Tower.misaligned_cons_mixed`, `Tower.misaligned_special`), and
the complement of every bit turns the values above `c` into the values below its complement. In the
degenerate cases no index is aligned, and a linear chart with `c = 0` serves.

The set steps for two units in different halves are known for real Cayley-Dickson algebras in the
language of orthogonality graphs: S. Zhilina, *Orthogonality graphs of real Cayley-Dickson algebras,
Part II* (arXiv:2608.28163), Lemma 3.19 and Theorem 3.20. That paper does not state the affine form.

## Main results

* `Tower.segmentChart`: the chart exists for all distinct nonzero `i` and `j`.
* `Tower.exists_segment_coordinates`: the coordinates on pairs, with the count as the bound.
-/

@[expose] public section

namespace CayleyDickson

namespace Tower

private theorem bool_xor_right_cancel {a b c : Bool} (h : (a ^^ c) = (b ^^ c)) : a = b := by
  revert a b c
  decide

private theorem bool_xor_left_cancel {a b c : Bool} (h : (c ^^ a) = (c ^^ b)) : a = b := by
  revert a b c
  decide

/-- A linear injection onto `BitVec m × Bool` that sends a given nonzero vector to the unit of the
last coordinate. -/
theorem exists_linear_chart_one : ∀ (m : ℕ) (a : BitVec (m + 1)), a ≠ 0#(m + 1) →
    ∃ g : BitVec (m + 1) → BitVec m × Bool, Function.Injective g ∧
      (∀ x y, g (x ^^^ y) = ((g x).1 ^^^ (g y).1, (g x).2 ^^ (g y).2)) ∧ g a = (0#m, true)
  | 0, a, ha => by
    refine ⟨fun x => (0#0, x.msb), ?_, ?_, ?_⟩
    · intro x y h
      revert x y
      decide
    · intro x y
      simp
    · revert a
      decide
  | m + 1, a, ha => by
    obtain ⟨A, a', rfl⟩ : ∃ A a', a = BitVec.cons A a' :=
      ⟨a.msb, a.setWidth (m + 1), (BitVec.cons_msb_setWidth a).symm⟩
    by_cases h0 : a' = 0#(m + 1)
    · subst h0
      have hA : A = true := by
        cases A
        · exact absurd ((cons_eq_zero_iff false 0#(m + 1)).2 ⟨rfl, rfl⟩) ha
        · rfl
      subst hA
      refine ⟨fun x => (x.setWidth (m + 1), x.msb), ?_, ?_, ?_⟩
      · intro x y h
        simp only [Prod.mk.injEq] at h
        rw [← BitVec.cons_msb_setWidth x, ← BitVec.cons_msb_setWidth y, h.1, h.2]
      · intro x y
        simp
      · refine Prod.ext ?_ ?_
        · exact BitVec.setWidth_cons
        · exact BitVec.msb_cons
    · obtain ⟨g, hg, hl, ha'⟩ := exists_linear_chart_one m a' h0
      refine ⟨fun x => (BitVec.cons (x.msb ^^ (A && (g (x.setWidth (m + 1))).2))
        (g (x.setWidth (m + 1))).1, (g (x.setWidth (m + 1))).2), ?_, ?_, ?_⟩
      · intro x y h
        simp only [Prod.mk.injEq, cons_eq_cons_iff] at h
        obtain ⟨⟨h1, h2⟩, h3⟩ := h
        have h4 := hg (Prod.ext h2 h3)
        rw [h3] at h1
        rw [← BitVec.cons_msb_setWidth x, ← BitVec.cons_msb_setWidth y, h4,
          bool_xor_right_cancel h1]
      · intro x y
        simp only [BitVec.setWidth_xor, BitVec.msb_xor, hl, BitVec.cons_xor_cons, Prod.mk.injEq,
          cons_eq_cons_iff, and_true]
        cases x.msb <;> cases y.msb <;> cases A <;> cases (g (x.setWidth (m + 1))).2 <;>
          cases (g (y.setWidth (m + 1))).2 <;> rfl
      · simp [ha']

/-- A linear injection onto `BitVec m × Bool × Bool` that sends two given independent vectors to the
units of the two last coordinates. -/
theorem exists_linear_chart_two {m : ℕ} {i j : BitVec (m + 2)} (hi : i ≠ 0#(m + 2))
    (hj : j ≠ 0#(m + 2)) (hij : i ≠ j) :
    ∃ f : BitVec (m + 2) → BitVec m × Bool × Bool, Function.Injective f ∧
      (∀ x y, f (x ^^^ y) =
        ((f x).1 ^^^ (f y).1, (f x).2.1 ^^ (f y).2.1, (f x).2.2 ^^ (f y).2.2)) ∧
      f i = (0#m, true, false) ∧ f j = (0#m, false, true) := by
  obtain ⟨g, hg, gl, gi⟩ := exists_linear_chart_one (m + 1) i hi
  have g0 : g 0#(m + 2) = (0#(m + 1), false) := by
    have h := gl 0#(m + 2) 0#(m + 2)
    simpa using h
  have hb : (g j).1 ≠ 0#(m + 1) := by
    intro h
    rcases hs : (g j).2 with _ | _
    · exact hj (hg ((Prod.ext h hs).trans g0.symm))
    · exact hij (hg (gi.trans (Prod.ext h hs).symm))
  obtain ⟨h, hh, hl, hb'⟩ := exists_linear_chart_one m (g j).1 hb
  have h0 : h 0#(m + 1) = (0#m, false) := by
    have h' := hl 0#(m + 1) 0#(m + 1)
    simpa using h'
  refine ⟨fun x => ((h (g x).1).1, (g x).2 ^^ ((g j).2 && (h (g x).1).2), (h (g x).1).2),
    ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨h1, h2, h3⟩ := hxy
    rw [h3] at h2
    exact hg (Prod.ext (hh (Prod.ext h1 h3)) (bool_xor_right_cancel h2))
  · intro x y
    simp only [gl, hl, Prod.mk.injEq, true_and, and_true]
    cases (g x).2 <;> cases (g y).2 <;> cases (g j).2 <;> cases (h (g x).1).2 <;>
      cases (h (g y).1).2 <;> rfl
  · simp [gi, h0]
  · simp [hb']

/-- The coordinates that the doubling carries: an affine injection `f` that places `0`, `i` and `j`
over one value `c`, at the corners `(0, 0)`, `(1, 0)` and `(0, 1)`, and the aligned indices over the
values below `c`. -/
def SegmentChart (m : ℕ) (i j : BitVec (m + 2)) : Prop :=
  ∃ (f : BitVec (m + 2) → BitVec m × Bool × Bool) (c : BitVec m), Function.Injective f ∧
    (∀ x y z, f (x ^^^ y ^^^ z) = ((f x).1 ^^^ (f y).1 ^^^ (f z).1,
      (f x).2.1 ^^ (f y).2.1 ^^ (f z).2.1, (f x).2.2 ^^ (f y).2.2 ^^ (f z).2.2)) ∧
    f 0#(m + 2) = (c, false, false) ∧ f i = (c, true, false) ∧ f j = (c, false, true) ∧
    ∀ x, misaligned (m + 2) i j x = false ↔ (f x).1.toNat < c.toNat

/-- Without an aligned index the linear chart serves, with `c = 0`. -/
theorem segmentChart_of_misaligned {m : ℕ} {i j : BitVec (m + 2)} (hi : i ≠ 0#(m + 2))
    (hj : j ≠ 0#(m + 2)) (hij : i ≠ j) (h : ∀ x, misaligned (m + 2) i j x = true) :
    SegmentChart m i j := by
  obtain ⟨f, hf, fl, fi, fj⟩ := exists_linear_chart_two hi hj hij
  have f0 : f 0#(m + 2) = (0#m, false, false) := by
    have h' := fl 0#(m + 2) 0#(m + 2)
    simpa using h'
  refine ⟨f, 0#m, hf, ?_, f0, fi, fj, ?_⟩
  · intro x y z
    simp only [fl]
  · intro x
    simp [h x]

/-- The special indices `0`, `i`, `j` and `i ^^^ j` are those over `c`. -/
theorem special_iff_of_chart {m : ℕ} {i j : BitVec (m + 2)}
    {f : BitVec (m + 2) → BitVec m × Bool × Bool} {c : BitVec m} (hf : Function.Injective f)
    (fa : ∀ x y z, f (x ^^^ y ^^^ z) = ((f x).1 ^^^ (f y).1 ^^^ (f z).1,
      (f x).2.1 ^^ (f y).2.1 ^^ (f z).2.1, (f x).2.2 ^^ (f y).2.2 ^^ (f z).2.2))
    (f0 : f 0#(m + 2) = (c, false, false)) (fi : f i = (c, true, false))
    (fj : f j = (c, false, true)) (y : BitVec (m + 2)) :
    (y = 0#(m + 2) ∨ y = i ∨ y = j ∨ y = i ^^^ j) ↔ (f y).1 = c := by
  have fs : f (i ^^^ j) = (c, true, true) := by
    have h := fa i j 0#(m + 2)
    simpa [f0, fi, fj] using h
  constructor
  · rintro (rfl | rfl | rfl | rfl)
    · rw [f0]
    · rw [fi]
    · rw [fj]
    · rw [fs]
  · intro h
    rcases hu : (f y).2.1 with _ | _ <;> rcases hv : (f y).2.2 with _ | _
    · exact Or.inl (hf ((Prod.ext h (Prod.ext hu hv)).trans f0.symm))
    · exact Or.inr (Or.inr (Or.inl (hf ((Prod.ext h (Prod.ext hu hv)).trans fj.symm))))
    · exact Or.inr (Or.inl (hf ((Prod.ext h (Prod.ext hu hv)).trans fi.symm)))
    · exact Or.inr (Or.inr (Or.inr (hf ((Prod.ext h (Prod.ext hu hv)).trans fs.symm))))

/-- An operand with the term `e 0` has no aligned index. -/
theorem misaligned_zero_left {k : ℕ} {b : BitVec k} (hb : b ≠ 0#k) (y : BitVec k) :
    misaligned k 0#k b y = true := by
  have h : alignedCount k 0#k b = 0 := by
    rw [alignedCount_eq_two_mul (Ne.symm hb), alignedPairCount_zero_left]
  rw [alignedCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h
  simpa using h (Finset.mem_univ y)

/-- In different halves with independent low parts, an index is aligned exactly when its low part
is neither special nor aligned. -/
theorem misaligned_cons_ne_iff {k : ℕ} {a b : BitVec k} (ha : a ≠ 0#k) (hb : b ≠ 0#k)
    (hab : a ≠ b) (X : Bool) (y : BitVec k) :
    misaligned (k + 1) (BitVec.cons false a) (BitVec.cons true b) (BitVec.cons X y) = false ↔
      ¬(y = 0#k ∨ y = a ∨ y = b ∨ y = a ^^^ b) ∧ misaligned k a b y = true := by
  have low : ∀ y : BitVec k,
      misaligned (k + 1) (BitVec.cons false a) (BitVec.cons true b) (BitVec.cons false y) = false ↔
        ¬(y = 0#k ∨ y = a ∨ y = b ∨ y = a ^^^ b) ∧ misaligned k a b y = true := by
    intro y
    by_cases hs : y = 0#k ∨ y = a ∨ y = b ∨ y = a ^^^ b
    · simp [(misaligned_special ha hb hab hs).2, hs]
    · have hs' := hs
      simp only [not_or] at hs'
      rw [misaligned_cons_mixed ha hb hs'.1 hs'.2.1 hs'.2.2.1 hs'.2.2.2]
      simp [hs]
  cases X
  · exact low y
  · rw [← misaligned_partner (k + 1) _ _ (BitVec.cons true y), partner_cons]
    have hp : (true ^^ false ^^ true) = false := rfl
    rw [hp, low, misaligned_partner]
    refine and_congr (not_congr ?_) Iff.rfl
    simp only [partner_eq_iff, partner_zero, partner_self_left, partner_self_right, partner_xor]
    tauto

/-- In different halves with low parts `a = 0`, `b = 0` or `a = b`, no index is aligned. -/
theorem misaligned_cons_degenerate_all {k : ℕ} {a b : BitVec k} (h : a = 0#k ∨ b = 0#k ∨ a = b)
    (X : Bool) (y : BitVec k) :
    misaligned (k + 1) (BitVec.cons false a) (BitVec.cons true b) (BitVec.cons X y) = true := by
  cases X
  · exact misaligned_cons_degenerate h y
  · rw [← misaligned_partner (k + 1) _ _ (BitVec.cons true y), partner_cons]
    exact misaligned_cons_degenerate h _

/-- The new lowest bit of the first coordinate. It vanishes at `0`, `i` and `j`. -/
def chartBit (I J X : Bool) (w : Bool × Bool) : Bool := X ^^ (I && w.1) ^^ (J && w.2)

private theorem concat_eq_concat_iff {m : ℕ} {w w' : BitVec m} {b b' : Bool} :
    BitVec.concat w b = BitVec.concat w' b' ↔ w = w' ∧ b = b' := by
  constructor
  · intro h
    have h' := congrArg BitVec.toNat h
    simp only [BitVec.toNat_concat] at h'
    have hb := b.toNat_lt
    have hb' := b'.toNat_lt
    have h2 : b.toNat = b'.toNat := by omega
    refine ⟨BitVec.eq_of_toNat_eq (by omega), ?_⟩
    revert h2
    cases b <;> cases b' <;> simp
  · rintro ⟨rfl, rfl⟩
    rfl

/-- One doubling of a chart. The map `φ` is the identity for one half and the complement of every
bit for different halves. -/
theorem exists_chart_cons {m : ℕ} {a b : BitVec (m + 2)} (I J : Bool)
    {f : BitVec (m + 2) → BitVec m × Bool × Bool} {c : BitVec m} (hf : Function.Injective f)
    (fa : ∀ x y z, f (x ^^^ y ^^^ z) = ((f x).1 ^^^ (f y).1 ^^^ (f z).1,
      (f x).2.1 ^^ (f y).2.1 ^^ (f z).2.1, (f x).2.2 ^^ (f y).2.2 ^^ (f z).2.2))
    (f0 : f 0#(m + 2) = (c, false, false)) (fa' : f a = (c, true, false))
    (fb : f b = (c, false, true)) (φ : BitVec m → BitVec m) (hφ : Function.Injective φ)
    (φa : ∀ x y z, φ (x ^^^ y ^^^ z) = φ x ^^^ φ y ^^^ φ z)
    (hal : ∀ X y, misaligned (m + 3) (BitVec.cons I a) (BitVec.cons J b) (BitVec.cons X y) = false ↔
      (φ (f y).1).toNat < (φ c).toNat) :
    SegmentChart (m + 1) (BitVec.cons I a) (BitVec.cons J b) := by
  refine ⟨fun x => (BitVec.concat (φ (f (x.setWidth (m + 2))).1)
    (chartBit I J x.msb (f (x.setWidth (m + 2))).2), (f (x.setWidth (m + 2))).2),
    BitVec.concat (φ c) false, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y h
    simp only [Prod.mk.injEq, concat_eq_concat_iff] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have h4 := hf (Prod.ext (hφ h1) h3)
    rw [h3] at h2
    have h5 : x.msb = y.msb := by
      unfold chartBit at h2
      exact bool_xor_right_cancel (bool_xor_right_cancel h2)
    rw [← BitVec.cons_msb_setWidth x, ← BitVec.cons_msb_setWidth y, h4, h5]
  · intro x y z
    simp only [BitVec.setWidth_xor, BitVec.msb_xor, fa, φa, BitVec.concat_xor_concat,
      Prod.mk.injEq, and_true, concat_eq_concat_iff, true_and]
    unfold chartBit
    clear hal
    generalize (f (x.setWidth (m + 2))).2 = u
    generalize (f (y.setWidth (m + 2))).2 = v
    generalize (f (z.setWidth (m + 2))).2 = w
    generalize x.msb = X
    generalize y.msb = Y
    generalize z.msb = Z
    revert I J X Y Z u v w
    decide
  · have h0 : BitVec.setWidth (m + 2) 0#(m + 3) = 0#(m + 2) := by simp
    simp [h0, f0, chartBit]
  · simp [fa', chartBit]
  · simp [fb, chartBit]
  · intro x
    rw [← BitVec.cons_msb_setWidth x, hal]
    simp only [BitVec.setWidth_cons, BitVec.toNat_concat, Bool.toNat_false]
    have hb := (chartBit I J (BitVec.cons x.msb (x.setWidth (m + 2))).msb
      (f (x.setWidth (m + 2))).2).toNat_lt
    omega

theorem misaligned_two : ∀ i j x : BitVec 2, i ≠ 0#2 → j ≠ 0#2 → i ≠ j →
    misaligned 2 i j x = true := by
  decide

/-- The complement of every bit is injective. -/
private theorem complement_injective {m : ℕ} : Function.Injective fun w : BitVec m => ~~~w := by
  intro x y h
  have h' := congrArg (fun w : BitVec m => ~~~w) h
  simpa using h'

/-- Every two distinct nonzero indices have a segment chart. -/
theorem segmentChart : ∀ (m : ℕ) (i j : BitVec (m + 2)), i ≠ 0#(m + 2) → j ≠ 0#(m + 2) →
    i ≠ j → SegmentChart m i j
  | 0, i, j, hi, hj, hij =>
    segmentChart_of_misaligned hi hj hij fun x => misaligned_two i j x hi hj hij
  | m + 1, i, j, hi, hj, hij => by
    obtain ⟨I, a, rfl⟩ : ∃ I a, i = BitVec.cons I a :=
      ⟨i.msb, i.setWidth (m + 2), (BitVec.cons_msb_setWidth i).symm⟩
    obtain ⟨J, b, rfl⟩ : ∃ J b, j = BitVec.cons J b :=
      ⟨j.msb, j.setWidth (m + 2), (BitVec.cons_msb_setWidth j).symm⟩
    have split : ∀ x : BitVec (m + 3), x = BitVec.cons x.msb (x.setWidth (m + 2)) := fun x =>
      (BitVec.cons_msb_setWidth x).symm
    by_cases hIJ : I = J
    · subst hIJ
      have hab : a ≠ b := fun h => hij (by rw [h])
      by_cases ha : a = 0#(m + 2)
      · refine segmentChart_of_misaligned hi hj hij fun x => ?_
        rw [split x, misaligned_cons_same, ha, misaligned_zero_left fun h => hab (ha.trans h.symm)]
      by_cases hb : b = 0#(m + 2)
      · refine segmentChart_of_misaligned hi hj hij fun x => ?_
        rw [split x, misaligned_cons_same, misaligned_comm, hb, misaligned_zero_left ha]
      obtain ⟨f, c, hf, fa, f0, fa', fb, hal⟩ := segmentChart m a b ha hb hab
      refine exists_chart_cons I I hf fa f0 fa' fb id Function.injective_id (fun _ _ _ => rfl) ?_
      intro X y
      rw [misaligned_cons_same]
      exact hal y
    · have mixed : ∀ X y, misaligned (m + 3) (BitVec.cons I a) (BitVec.cons J b)
          (BitVec.cons X y) = misaligned (m + 3) (BitVec.cons false (if I then b else a))
            (BitVec.cons true (if I then a else b)) (BitVec.cons X y) := by
        intro X y
        cases I <;> cases J
        · exact absurd rfl hIJ
        · rfl
        · exact misaligned_comm _ _ _ _
        · exact absurd rfl hIJ
      by_cases hd : a = 0#(m + 2) ∨ b = 0#(m + 2) ∨ a = b
      · refine segmentChart_of_misaligned hi hj hij fun x => ?_
        rw [split x, mixed]
        refine misaligned_cons_degenerate_all ?_ _ _
        cases I
        · exact hd
        · rcases hd with h | h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h.symm)
      · simp only [not_or] at hd
        obtain ⟨ha, hb, hab⟩ := hd
        obtain ⟨f, c, hf, fa, f0, fa', fb, hal⟩ := segmentChart m a b ha hb hab
        refine exists_chart_cons I J hf fa f0 fa' fb (fun w => ~~~w) complement_injective ?_ ?_
        · intro x y z
          ext k hk
          simp only [BitVec.getElem_not, BitVec.getElem_xor]
          cases x[k] <;> cases y[k] <;> cases z[k] <;> rfl
        · intro X y
          have key : misaligned (m + 3) (BitVec.cons I a) (BitVec.cons J b) (BitVec.cons X y) =
              false ↔ ¬(y = 0#(m + 2) ∨ y = a ∨ y = b ∨ y = a ^^^ b) ∧
                misaligned (m + 2) a b y = true := by
            rw [mixed]
            cases I
            · exact misaligned_cons_ne_iff ha hb hab X y
            · refine (misaligned_cons_ne_iff hb ha (Ne.symm hab) X y).trans ?_
              simp only [misaligned_comm _ b a, BitVec.xor_comm b a]
              tauto
          rw [key, special_iff_of_chart hf fa f0 fa' fb, ← Bool.not_eq_false, hal,
            BitVec.toNat_not, BitVec.toNat_not, ← BitVec.toNat_inj]
          have h1 := (f y).1.isLt
          have h2 := c.isLt
          omega

/-- **The aligned pairs form an initial segment.** For distinct nonzero `i` and `j` an affine
surjection `q` onto `BitVec (m + 1)`, whose fibers are the pairs `{x, partner i j x}`, sends the
aligned indices exactly to the values below `alignedPairCount (m + 2) i j`. -/
theorem exists_segment_coordinates {m : ℕ} {i j : BitVec (m + 2)} (hi : i ≠ 0#(m + 2))
    (hj : j ≠ 0#(m + 2)) (hij : i ≠ j) :
    ∃ q : BitVec (m + 2) → BitVec (m + 1), Function.Surjective q ∧
      (∀ x y z, q (x ^^^ y ^^^ z) = q x ^^^ q y ^^^ q z) ∧
      (∀ x y, q x = q y ↔ x = y ∨ x = partner i j y) ∧
      ∀ x, misaligned (m + 2) i j x = false ↔ (q x).toNat < alignedPairCount (m + 2) i j := by
  obtain ⟨f, c, hf, fa, f0, fi, fj, hal⟩ := segmentChart m i j hi hj hij
  have hcard : Fintype.card (BitVec (m + 2)) = Fintype.card (BitVec m × Bool × Bool) := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_bool, card_bitVec, card_bitVec]
    ring
  have hb : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).2 ⟨hf, hcard⟩
  have hcount : alignedPairCount (m + 2) i j = 2 * c.toNat := by
    have h1 : alignedCount (m + 2) i j = 4 * c.toNat := by
      unfold alignedCount
      have h2 : (Finset.univ.filter fun x => misaligned (m + 2) i j x = false).card =
          (Finset.univ.filter fun w : BitVec m × Bool × Bool => w.1.toNat < c.toNat).card := by
        refine Finset.card_bij (fun x _ => f x) ?_ (fun _ _ _ _ h => hf h) ?_
        · intro x hx
          simpa [hal] using hx
        · intro w hw
          obtain ⟨x, rfl⟩ := hb.2 w
          exact ⟨x, by simpa [hal] using hw, rfl⟩
      have h3 : (Finset.univ.filter fun w : BitVec m × Bool × Bool => w.1.toNat < c.toNat) =
          (Finset.univ.filter fun w : BitVec m => w.toNat < c.toNat) ×ˢ Finset.univ := by
        ext w
        simp
      have h4 : (Finset.univ.filter fun w : BitVec m => w.toNat < c.toNat).card = c.toNat := by
        rw [← Finset.card_range c.toNat]
        refine Finset.card_bij (fun w _ => w.toNat) ?_ (fun _ _ _ _ h => BitVec.eq_of_toNat_eq h) ?_
        · intro w hw
          simpa using hw
        · intro n hn
          have hn' : n < c.toNat := by simpa using hn
          have hlt : n < 2 ^ m := hn'.trans c.isLt
          refine ⟨BitVec.ofNat m n, ?_, ?_⟩
          · simpa [Nat.mod_eq_of_lt hlt] using hn'
          · simp [Nat.mod_eq_of_lt hlt]
      rw [h2, h3, Finset.card_product, h4]
      simp [Finset.card_univ, mul_comm]
    have h5 := alignedCount_eq_two_mul hij
    omega
  have fp : ∀ y, f (partner i j y) = ((f y).1, !(f y).2.1, !(f y).2.2) := by
    intro y
    unfold partner
    rw [fa, fi, fj]
    simp
  refine ⟨fun x => BitVec.concat (f x).1 ((f x).2.1 ^^ (f x).2.2), ?_, ?_, ?_, ?_⟩
  · intro w
    obtain ⟨x, hx⟩ := hb.2 (BitVec.ofNat m (w.toNat / 2), decide (w.toNat % 2 = 1), false)
    refine ⟨x, BitVec.eq_of_toNat_eq ?_⟩
    have hw := w.isLt
    rw [pow_succ] at hw
    have hlt : w.toNat / 2 < 2 ^ m := by omega
    simp only [hx, BitVec.toNat_concat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Bool.xor_false]
    by_cases h : w.toNat % 2 = 1
    · simp only [h, decide_true, Bool.toNat_true]
      omega
    · simp only [h, decide_false, Bool.toNat_false]
      omega
  · intro x y z
    simp only [fa, BitVec.concat_xor_concat, concat_eq_concat_iff, true_and]
    cases (f x).2.1 <;> cases (f x).2.2 <;> cases (f y).2.1 <;> cases (f y).2.2 <;>
      cases (f z).2.1 <;> cases (f z).2.2 <;> rfl
  · intro x y
    simp only [concat_eq_concat_iff]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h3 : (f x).2.1 = (f y).2.1
      · refine Or.inl (hf (Prod.ext h1 (Prod.ext h3 ?_)))
        rw [h3] at h2
        exact bool_xor_left_cancel h2
      · have flip : ∀ u v u' v' : Bool, (u ^^ v) = (u' ^^ v') → u ≠ u' → u = !u' ∧ v = !v' := by
          decide
        have h4 := flip _ _ _ _ h2 h3
        refine Or.inr (hf ?_)
        rw [fp]
        exact Prod.ext h1 (Prod.ext h4.1 h4.2)
    · rintro (rfl | rfl)
      · exact ⟨rfl, rfl⟩
      · rw [fp]
        refine ⟨rfl, ?_⟩
        cases (f y).2.1 <;> cases (f y).2.2 <;> rfl
  · intro x
    rw [hal, hcount, BitVec.toNat_concat]
    have hb' := ((f x).2.1 ^^ (f x).2.2).toNat_lt
    omega

end Tower

end CayleyDickson
