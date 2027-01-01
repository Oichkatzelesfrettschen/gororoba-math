/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Records of an observer who crosses a Cauchy horizon

An observer leaves a globally hyperbolic region at proper time `T` and carries a
record, such as one tidal component along a parallel axis. Each extension of the
region continues the record. The statements concern functions of one real variable;
no field equation enters.

* `iteratedDeriv_eq_of_eventuallyEq_left`: two records with a common past that are
  `n` times continuously differentiable at the crossing have equal `n`th derivatives
  there.
* `subsingleton_of_determined`: a class of records in which the derivatives at the
  crossing determine the record near it holds at most one of several records with
  equal derivatives that differ at times arbitrarily soon after the crossing.
* `eventuallyEq_of_iteratedDeriv_eq`, `subsingleton_analyticAt`: the real analytic
  records form such a class.
* `exists_branches`: every smooth record has a family of smooth continuations of its
  past, indexed by the value space, any two of which differ at every later time. At
  most one member is analytic at the crossing.
-/

@[expose] public section
namespace Relativity.HorizonRecords

open Filter Topology Set
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Two records with a common past that are `n` times continuously differentiable at
the crossing have equal `n`th derivatives there. -/
theorem iteratedDeriv_eq_of_eventuallyEq_left {f g : ℝ → E} {T : ℝ} {n : ℕ}
    (hf : ContDiffAt ℝ n f T) (hg : ContDiffAt ℝ n g T) (h : f =ᶠ[𝓝[<] T] g) :
    iteratedDeriv n f T = iteratedDeriv n g T := by
  have key : iteratedDeriv n f =ᶠ[𝓝[<] T] iteratedDeriv n g := by
    obtain ⟨a, ha, hs⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 h
    filter_upwards [Ioo_mem_nhdsLT ha] with t ht
    exact Filter.EventuallyEq.iteratedDeriv_eq n
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) hs)
  have cont {u : ℝ → E} (hu : ContDiffAt ℝ n u T) :
      Tendsto (iteratedDeriv n u) (𝓝[<] T) (𝓝 (iteratedDeriv n u T)) := by
    have h0 : ContinuousAt (iteratedFDeriv ℝ n u) T :=
      (hu.iteratedFDeriv_right (m := 0) (i := n) (by simp)).continuousAt
    rw [iteratedDeriv_eq_equiv_comp]
    exact ((LinearIsometryEquiv.continuous _).continuousAt.comp h0).tendsto.mono_left
      nhdsWithin_le_nhds
  exact tendsto_nhds_unique ((cont hf).congr' key) (cont hg)

/-- Let `C` be a class of records in which the derivatives at `T` determine the
record near `T`. Among records with equal derivatives at `T` that differ at times
arbitrarily soon after `T`, at most one belongs to `C`. -/
theorem subsingleton_of_determined {ι : Type*} {F : ι → ℝ → E} {T : ℝ} {C : Set (ℝ → E)}
    (det : ∀ f ∈ C, ∀ g ∈ C, (∀ n, iteratedDeriv n f T = iteratedDeriv n g T) → f =ᶠ[𝓝 T] g)
    (jets : Pairwise fun i j => ∀ n, iteratedDeriv n (F i) T = iteratedDeriv n (F j) T)
    (sep : Pairwise fun i j => ∃ᶠ t in 𝓝[>] T, F i t ≠ F j t) :
    {i | F i ∈ C}.Subsingleton := by
  intro i hi j hj
  by_contra hij
  exact sep hij (((det _ hi _ hj (jets hij)).filter_mono nhdsWithin_le_nhds).mono
    fun t ht => not_not.2 ht)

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

/-- Among records with equal derivatives at `T` that differ at times arbitrarily soon
after `T`, at most one is real analytic at `T`. -/
theorem subsingleton_analyticAt [CompleteSpace E] {ι : Type*} {F : ι → ℝ → E} {T : ℝ}
    (jets : Pairwise fun i j => ∀ n, iteratedDeriv n (F i) T = iteratedDeriv n (F j) T)
    (sep : Pairwise fun i j => ∃ᶠ t in 𝓝[>] T, F i t ≠ F j t) :
    {i | AnalyticAt ℝ (F i) T}.Subsingleton :=
  subsingleton_of_determined (C := {f | AnalyticAt ℝ f T})
    (fun _ hf _ hg => eventuallyEq_of_iteratedDeriv_eq hf hg) jets sep

/-- Every smooth record has a family of smooth continuations of its past, indexed by
the value space, any two of which differ at every later time. At most one member is
analytic at the crossing. -/
theorem exists_branches [CompleteSpace E] (f : ℝ → E) (hf : ContDiff ℝ ∞ f) (T : ℝ) :
    ∃ F : E → ℝ → E, F 0 = f ∧ (∀ c, ContDiff ℝ ∞ (F c)) ∧
      (∀ c, EqOn (F c) f (Iic T)) ∧
      (∀ c d, c ≠ d → ∀ t, T < t → F c t ≠ F d t) ∧
      {c | AnalyticAt ℝ (F c) T}.Subsingleton := by
  let F : E → ℝ → E := fun c t => f t + expNegInvGlue (t - T) • c
  have smooth (c : E) : ContDiff ℝ ∞ (F c) :=
    hf.add ((expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)).smul contDiff_const)
  have past (c : E) : EqOn (F c) f (Iic T) := fun t ht => by
    simp [F, expNegInvGlue.zero_of_nonpos (sub_nonpos.2 ht)]
  have differ (c d : E) (hcd : c ≠ d) (t : ℝ) (ht : T < t) : F c t ≠ F d t := fun h =>
    hcd (smul_right_injective E (expNegInvGlue.pos_of_pos (sub_pos.2 ht)).ne' (add_left_cancel h))
  have left (c : E) : F c =ᶠ[𝓝[<] T] f :=
    Filter.eventually_of_mem self_mem_nhdsWithin fun t ht => past c (le_of_lt ht)
  refine ⟨F, by funext t; simp [F], smooth, past, differ,
    subsingleton_analyticAt (fun i j _ n => ?_) (fun i j hij => ?_)⟩
  · exact iteratedDeriv_eq_of_eventuallyEq_left ((smooth i).contDiffAt.of_le (by simp))
      ((smooth j).contDiffAt.of_le (by simp)) ((left i).trans (left j).symm)
  · exact (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht =>
      differ i j hij t ht).frequently

end Relativity.HorizonRecords
