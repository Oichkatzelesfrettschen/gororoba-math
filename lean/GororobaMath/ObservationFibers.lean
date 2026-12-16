/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring

/-!
# Recovering a property from observations

The decoder only receives attainable values. A supplementary linear channel may
have any finite dimensional output. Instrument constraints can raise its cost.
-/

public section

namespace ObservationFibers

variable {X Y Z W : Type*}

/-- States with one record agree on the target. -/
def Recovers (a : X → Y) (f : X → Z) : Prop :=
  ∀ x y, a x = a y → f x = f y

theorem decoder (a : X → Y) (f : X → Z) :
    Recovers a f ↔ ∃ g : Set.range a → Z, ∀ x, g ⟨a x, x, rfl⟩ = f x := by
  constructor
  · intro h
    refine ⟨fun y => f (Classical.choose y.property), fun x => ?_⟩
    exact h _ _ (Classical.choose_spec (show a x ∈ Set.range a from ⟨x, rfl⟩))
  · rintro ⟨g, hg⟩ x y h
    rw [← hg x, ← hg y]
    exact congrArg g (Subtype.ext h)

theorem downstream (a : X → Y) (b : Y → W) (f : X → Z)
    (h : Recovers (b ∘ a) f) : Recovers a f :=
  fun x y e => h x y (congrArg b e)

theorem joint (a : X → Y) (b : X → W) (f : X → Z) :
    Recovers (fun x => (a x, b x)) f ↔ ∀ x y, a x = a y → b x = b y → f x = f y := by
  simp only [Recovers, Prod.mk.injEq, and_imp]

/-- A single ambiguous observation gives a lower bound for any uniform error budget. -/
theorem midpoint_bound (a f : X → ℝ) (g : ℝ → ℝ) (x y : X) (ε r : ℝ)
    (close : |a x - a y| ≤ 2 * ε)
    (bound : ∀ t z, |z - a t| ≤ ε → |g z - f t| ≤ r) :
    |f x - f y| ≤ 2 * r := by
  let z := (a x + a y) / 2
  have hx := bound x z (by dsimp [z]; rw [abs_le]; constructor <;> linarith [abs_le.mp close])
  have hy := bound y z (by dsimp [z]; rw [abs_le]; constructor <;> linarith [abs_le.mp close])
  rw [abs_le]
  constructor <;> linarith [abs_le.mp hx, abs_le.mp hy]

section Linear

open Module LinearMap
variable {K V U T S : Type*} [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]
  [AddCommGroup T] [Module K T] [AddCommGroup S] [Module K S]

theorem linear_iff (a : V →ₗ[K] U) (l : V →ₗ[K] T) :
    Recovers a l ↔ ker a ≤ ker l := by
  constructor
  · intro h x hx
    exact mem_ker.mpr ((h x 0 ((mem_ker.mp hx).trans (map_zero a).symm)).trans (map_zero l))
  · intro h x y e
    exact sub_eq_zero.mp ((map_sub l x y).symm.trans
      (mem_ker.mp (h (mem_ker.mpr ((map_sub a x y).trans (sub_eq_zero.mpr e))))))

variable [FiniteDimensional K V]

/-- Restriction to the unseen subspace measures precisely the rank gained by stacking. -/
theorem rank_gain (a : V →ₗ[K] U) (l : V →ₗ[K] T) :
    finrank K (range (a.prod l)) = finrank K (range a) +
      finrank K (range (l.domRestrict (ker a))) := by
  let c := l.domRestrict (ker a)
  let d := (ker a).subtype.domRestrict (ker c)
  have hd : Function.Injective d := fun _ _ e => Subtype.ext (Subtype.ext e)
  have hr : range d = ker (a.prod l) := by
    rw [ker_prod]
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨z.val.property, z.property⟩
    · intro hx
      exact ⟨⟨⟨x, hx.1⟩, hx.2⟩, rfl⟩
  have eq := (LinearEquiv.ofInjective d hd).finrank_eq
  rw [hr] at eq
  have ha := a.finrank_range_add_finrank_ker
  have hl := c.finrank_range_add_finrank_ker
  have hp := (a.prod l).finrank_range_add_finrank_ker
  change _ = _ + finrank K (range c)
  omega

/-- Every sufficient supplementary channel pays at least the missing dimension. -/
theorem necessary [FiniteDimensional K S] (a : V →ₗ[K] U) (l : V →ₗ[K] T)
    (b : V →ₗ[K] S) (h : Recovers (a.prod b) l) :
    finrank K (range (l.domRestrict (ker a))) ≤ finrank K S := by
  have inc : ker (b.domRestrict (ker a)) ≤ ker (l.domRestrict (ker a)) := by
    intro x hx
    have hh := (linear_iff _ _).mp h
    rw [ker_prod] at hh
    exact hh (show x.val ∈ ker a ⊓ ker b from ⟨x.property, hx⟩)
  have h₁ := Submodule.finrank_mono inc
  have h₂ := (b.domRestrict (ker a)).finrank_range_add_finrank_ker
  have h₃ := (l.domRestrict (ker a)).finrank_range_add_finrank_ker
  have h₄ := (range (b.domRestrict (ker a))).finrank_le
  omega

omit [FiniteDimensional K V] in
/-- Extending the restricted target attains the lower bound on the whole state space. -/
theorem sufficient (a : V →ₗ[K] U) (l : V →ₗ[K] T) :
    ∃ b : V →ₗ[K] range (l.domRestrict (ker a)), Recovers (a.prod b) l := by
  obtain ⟨b, hb⟩ := (l.domRestrict (ker a)).rangeRestrict.exists_extend
  refine ⟨b, (linear_iff _ _).mpr ?_⟩
  rw [ker_prod]
  intro x hx
  have e := LinearMap.congr_fun hb (⟨x, hx.1⟩ : ker a)
  exact mem_ker.mpr (congrArg Subtype.val (e.symm.trans (mem_ker.mp hx.2)))

end Linear

/-- The aggregate radius curve identifies only the difference between mechanisms. -/
theorem growth_fiber (g l u v : X → ℝ) :
    (∀ x, g x - l x = u x - v x) ↔
      ∃ h : X → ℝ, (∀ x, u x = g x + h x) ∧ (∀ x, v x = l x + h x) := by
  constructor
  · intro he
    exact ⟨fun x => u x - g x, fun x => by ring, fun x => by linarith [he x]⟩
  · rintro ⟨h, hu, hv⟩ x
    rw [hu, hv]
    ring

/-- The three directed currents run from large to middle, middle to small and large to small. -/
def balance (j : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (-j.1 - j.2.2, j.1 - j.2.1, j.2.1 + j.2.2)

theorem pathway_fiber (a b c u v w : ℝ) :
    balance (a, b, c) = balance (u, v, w) ↔
      ∃ t : ℝ, u = a + t ∧ v = b + t ∧ w = c - t := by
  simp only [balance, Prod.mk.injEq]
  constructor
  · rintro ⟨h, k, _⟩
    exact ⟨u - a, by ring, by linarith, by linarith⟩
  · rintro ⟨t, rfl, rfl, rfl⟩
    exact ⟨by ring, by ring, by ring⟩

theorem one_edge : Recovers (fun j => (balance j, j.1)) id := by
  rintro ⟨a, b, c⟩ ⟨u, v, w⟩ e
  obtain ⟨t, ht, hv, hw⟩ := (pathway_fiber a b c u v w).mp (congrArg Prod.fst e)
  have ha : a = u := congrArg Prod.snd e
  exact Prod.ext ha (Prod.ext (show b = v by linarith) (show c = w by linarith))

/-- For equal priors the pointwise smaller mass gives the optimal error.
The decision at each outcome may randomize with probability d. -/
theorem testing {ι : Type*} [Fintype ι] (p q d : ι → ℝ)
    (hp : ∑ i, p i = 1) (hq : ∑ i, q i = 1) (hd : ∀ i, 0 ≤ d i ∧ d i ≤ 1) :
    (1 - (∑ i, |p i - q i|) / 2) / 2 = (∑ i, min (p i) (q i)) / 2 ∧
    (∑ i, min (p i) (q i)) / 2 ≤ (∑ i, (p i * d i + q i * (1 - d i))) / 2 := by
  constructor
  · have e : (∑ i, |p i - q i|) = ∑ i, (p i + q i - 2 * min (p i) (q i)) := by
      apply Finset.sum_congr rfl
      intro i _
      rcases le_total (p i) (q i) with h | h
      · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
        ring
      · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
        ring
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hp, hq] at e
    linarith
  · apply div_le_div_of_nonneg_right _ (by norm_num)
    apply Finset.sum_le_sum
    intro i _
    have h := mul_le_mul_of_nonneg_right (min_le_left (p i) (q i)) (hd i).1
    have k := mul_le_mul_of_nonneg_right (min_le_right (p i) (q i)) (sub_nonneg.mpr (hd i).2)
    linarith

/-- The outcome-wise likelihood decision attains the finite testing bound. -/
theorem attain {ι : Type*} [Fintype ι] (p q : ι → ℝ) :
    ∃ d : ι → ℝ, (∀ i, 0 ≤ d i ∧ d i ≤ 1) ∧
      (∑ i, (p i * d i + q i * (1 - d i))) = ∑ i, min (p i) (q i) := by
  refine ⟨fun i => if p i ≤ q i then 1 else 0, ?_, ?_⟩
  · intro i
    by_cases h : p i ≤ q i <;> simp [h]
  · apply Finset.sum_congr rfl
    intro i _
    by_cases h : p i ≤ q i
    · simp [h]
    · simp [h, min_eq_right (le_of_not_ge h)]

/-- Known positive selection on a finite population with exact recorded values.
The mass z normalizes the selected distribution. -/
theorem selection {ι : Type*} [Fintype ι] (p s obs : ι → ℝ) (z : ℝ)
    (hp : ∑ i, p i = 1) (hs : ∀ i, 0 < s i) (hz : 0 < z)
    (ho : ∀ i, obs i = s i * p i / z) (i : ι) :
    obs i / s i / (∑ j, obs j / s j) = p i := by
  have e (j : ι) : obs j / s j = p j / z := by
    rw [ho, div_right_comm, mul_div_cancel_left₀ _ (hs j).ne']
  simp_rw [e]
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, hp, one_mul, inv_inv, mul_assoc, inv_mul_cancel₀ hz.ne', mul_one]

/-- An invisible coordinate can change freely in an unnormalized count vector. -/
theorem excluded : ¬ Recovers (fun p : ℕ × ℕ => p.1) Prod.snd := by
  intro h
  exact Nat.zero_ne_one (h (100, 0) (100, 1) rfl)

end ObservationFibers
