/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Records of an observer who crosses a Cauchy horizon

An observer leaves a globally hyperbolic region at proper time `T` and carries a
record, such as one tidal component along a parallel axis. Each extension of the
region continues the record. The statements concern functions of one real variable;
no field equation enters.

* `iteratedDeriv_eq_of_eventuallyEq_left`: two smooth records with a common past
  have equal derivatives of every order at the crossing.
* `subsingleton_analyticAt`: among records with equal derivatives at the crossing
  that differ at times arbitrarily soon after it, at most one is real analytic there.
* `exists_branches`: every smooth record has a family of smooth continuations of its
  past, indexed by the real numbers, any two of which differ at every later time.
-/

@[expose] public section
namespace Relativity.HorizonRecords

open Filter Topology Set
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Smooth records with a common past have equal derivatives at the crossing. -/
theorem iteratedDeriv_eq_of_eventuallyEq_left {f g : ℝ → E} {T : ℝ}
    (hf : ContDiffAt ℝ ∞ f T) (hg : ContDiffAt ℝ ∞ g T) (h : f =ᶠ[𝓝[<] T] g) (n : ℕ) :
    iteratedDeriv n f T = iteratedDeriv n g T := by
  have key : iteratedDeriv n f =ᶠ[𝓝[<] T] iteratedDeriv n g := by
    obtain ⟨a, ha, hs⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 h
    filter_upwards [Ioo_mem_nhdsLT ha] with t ht
    exact Filter.EventuallyEq.iteratedDeriv_eq n
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) hs)
  have cont {u : ℝ → E} (hu : ContDiffAt ℝ ∞ u T) :
      Tendsto (iteratedDeriv n u) (𝓝[<] T) (𝓝 (iteratedDeriv n u T)) := by
    have h0 : ContinuousAt (iteratedFDeriv ℝ n u) T :=
      (hu.iteratedFDeriv_right (m := 0) (i := n) (by simp)).continuousAt
    rw [iteratedDeriv_eq_equiv_comp]
    exact ((LinearIsometryEquiv.continuous _).continuousAt.comp h0).tendsto.mono_left
      nhdsWithin_le_nhds
  exact tendsto_nhds_unique ((cont hf).congr' key) (cont hg)

/-- Analytic records with equal derivatives at a point agree near it. -/
theorem eventuallyEq_of_iteratedDeriv_eq [CompleteSpace E] {f g : ℝ → E} {T : ℝ}
    (hf : AnalyticAt ℝ f T) (hg : AnalyticAt ℝ g T)
    (h : ∀ n, iteratedDeriv n f T = iteratedDeriv n g T) : f =ᶠ[𝓝 T] g := by
  have top : analyticOrderAt (f - g) T = ⊤ := by
    refine ENat.eq_top_iff_forall_ge.2 fun n => ?_
    refine (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hf.sub hg)).2 fun i _ => ?_
    rw [iteratedDeriv_sub hf.contDiffAt hg.contDiffAt, h i, sub_self]
  filter_upwards [analyticOrderAt_eq_top.1 top] with t ht
  exact sub_eq_zero.1 ht

/-- At most one branch has a real analytic record at the crossing. -/
theorem subsingleton_analyticAt [CompleteSpace E] {ι : Type*} {F : ι → ℝ → E} {T : ℝ}
    (jets : ∀ i j n, iteratedDeriv n (F i) T = iteratedDeriv n (F j) T)
    (sep : Pairwise fun i j => ∃ᶠ t in 𝓝[>] T, F i t ≠ F j t) :
    {i | AnalyticAt ℝ (F i) T}.Subsingleton := by
  intro i hi j hj
  by_contra hij
  exact sep hij (((eventuallyEq_of_iteratedDeriv_eq hi hj (jets i j)).filter_mono
    nhdsWithin_le_nhds).mono fun t ht => not_not.2 ht)

/-- Every smooth record has a real line of smooth continuations of its past, any two
of which differ at every later time. When the record is analytic at the crossing,
every other member of the family fails to be analytic there. -/
theorem exists_branches (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (T : ℝ) :
    ∃ F : ℝ → ℝ → ℝ, F 0 = f ∧ (∀ c, ContDiff ℝ ∞ (F c)) ∧
      (∀ c, EqOn (F c) f (Iic T)) ∧
      (∀ c d, c ≠ d → ∀ t, T < t → F c t ≠ F d t) ∧
      (AnalyticAt ℝ f T → ∀ c, c ≠ 0 → ¬ AnalyticAt ℝ (F c) T) := by
  let F : ℝ → ℝ → ℝ := fun c t => f t + c * expNegInvGlue (t - T)
  have zero : F 0 = f := by
    funext t
    simp [F]
  have smooth (c : ℝ) : ContDiff ℝ ∞ (F c) :=
    hf.add (contDiff_const.mul (expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)))
  have past (c : ℝ) : EqOn (F c) f (Iic T) := fun t ht => by
    simp [F, expNegInvGlue.zero_of_nonpos (sub_nonpos.2 ht)]
  have differ (c d : ℝ) (hcd : c ≠ d) (t : ℝ) (ht : T < t) : F c t ≠ F d t := fun h =>
    hcd (mul_right_cancel₀ (expNegInvGlue.pos_of_pos (sub_pos.2 ht)).ne' (add_left_cancel h))
  refine ⟨F, zero, smooth, past, differ, fun han c hc hca => hc ?_⟩
  have left (c : ℝ) : F c =ᶠ[𝓝[<] T] f :=
    Filter.eventually_of_mem self_mem_nhdsWithin fun t ht => past c (le_of_lt ht)
  refine subsingleton_analyticAt (F := F) (T := T) (fun i j n =>
      iteratedDeriv_eq_of_eventuallyEq_left (smooth i).contDiffAt (smooth j).contDiffAt
        ((left i).trans (left j).symm) n)
    (fun i j hij => ?_) hca (by rwa [mem_ofPred_eq, zero])
  exact (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht => differ i j hij t ht).frequently

end Relativity.HorizonRecords
