/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.MaximalTopology
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Connected.TotallyDisconnected

/-! # Connected components of the unit maximal locus

Two simultaneous quarter-turns through a common perpendicular frame
join any two ordered frames. The discrete sign distinguishes the components.
-/

@[expose] public section
noncomputable section
namespace CayleyDickson.Tower.ComplexAxis

private theorem swap7 (u v : Seven) : inner7 u v = inner7 v u := by
  simp [inner7, mul_comm]

private theorem mix7 (a b : ℝ) (u v w : Seven) :
    inner7 (a • u + b • v) w = a * inner7 u w + b * inner7 v w := by
  simp [inner7, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]

private theorem normal7 (p : Fin 5 → Seven) :
    ∃ u : Seven, inner7 u u = 1 ∧ ∀ i, inner7 u (p i) = 0 := by
  let L : Seven →ₗ[ℝ] (Fin 5 → ℝ) :=
    { toFun := fun x i => inner7 x (p i)
      map_add' := by intros; ext; simp [inner7, add_mul, Finset.sum_add_distrib]
      map_smul' := by intros; ext; simp [inner7, mul_assoc, Finset.mul_sum] }
  obtain ⟨x, hx, hn⟩ := (L.ker.ne_bot_iff).mp
    (LinearMap.ker_ne_bot_of_finrank_lt (by simp [Seven]))
  have pos : 0 < inner7 x x := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
    exact Finset.sum_pos' (fun j _ => mul_self_nonneg (x j))
      ⟨i, Finset.mem_univ _, mul_self_pos.mpr hi⟩
  let c := (Real.sqrt (inner7 x x))⁻¹
  have sc (y : Seven) : inner7 (c • x) y = c * inner7 x y := by
    simp [inner7, mul_assoc, Finset.mul_sum]
  refine ⟨c • x, ?_, fun i => ?_⟩
  · rw [sc, swap7, sc, ← mul_assoc, show c * c = (inner7 x x)⁻¹ by
      unfold c; rw [← mul_inv, Real.mul_self_sqrt pos.le], inv_mul_cancel₀ pos.ne']
  · rw [sc, show inner7 x (p i) = 0 from congrFun (LinearMap.mem_ker.mp hx) i, mul_zero]

open scoped unitInterval

private def arc7 (t : I) (x y : Seven) : Seven :=
  Real.sqrt (1 - t.val) • x + Real.sqrt t.val • y

private theorem arc_dot (t : I) {x y z w : Seven} (h : inner7 x z = inner7 y w)
    (e : inner7 x w = 0) (f : inner7 y z = 0) :
    inner7 (arc7 t x y) (arc7 t z w) = inner7 x z := by
  unfold arc7
  rw [mix7, swap7 x _, mix7, swap7 y _, mix7, swap7 z x, swap7 w x, swap7 z y,
    swap7 w y, e, f, h, mul_zero, mul_zero, add_zero, zero_add, ← mul_assoc,
    ← mul_assoc (Real.sqrt t.val), Real.mul_self_sqrt (sub_nonneg.mpr t.property.2),
    Real.mul_self_sqrt t.property.1]
  ring

private theorem turn7 (p q : Frames)
    (a : inner7 q.val.1 p.val.1 = 0) (b : inner7 q.val.1 p.val.2 = 0)
    (c : inner7 q.val.2 p.val.1 = 0) (d : inner7 q.val.2 p.val.2 = 0) :
    Joined p q := by
  let path : I → Frames := fun t =>
    ⟨(arc7 t p.val.1 q.val.1, arc7 t p.val.2 q.val.2), by
      obtain ⟨i,j,k⟩ := p.property
      obtain ⟨l,m,n⟩ := q.property
      exact ⟨(arc_dot t (i.trans l.symm) ((swap7 _ _).trans a) a).trans i,
        (arc_dot t (j.trans m.symm) ((swap7 _ _).trans d) d).trans j,
        (arc_dot t (k.trans n.symm) ((swap7 _ _).trans c) b).trans k⟩⟩
  exact ⟨⟨⟨path, by unfold path arc7; fun_prop⟩, by simp [path, arc7],
    by simp [path, arc7]⟩⟩

theorem frames_joined (p q : Frames) : Joined p q := by
  obtain ⟨x, xx, hx⟩ := normal7 ![p.val.1,p.val.2,q.val.1,q.val.2,0]
  obtain ⟨y, yy, hy⟩ := normal7 ![p.val.1,p.val.2,q.val.1,q.val.2,x]
  let r : Frames := ⟨(x,y), xx, yy, (swap7 _ _).trans (hy 4)⟩
  exact (turn7 p r (hx 0) (hx 1) (hy 0) (hy 1)).trans
    (turn7 q r (hx 2) (hx 3) (hy 2) (hy 3)).symm

variable {m : ℕ}

/-- The discrete label is a complete invariant of connected components. -/
theorem maximal_component (x y : TopLocus (m + 4)) :
    y ∈ connectedComponent x ↔ (maximalHomeo m y).1 = (maximalHomeo m x).1 := by
  let e := maximalHomeo m
  constructor
  · intro h
    have c : Continuous (fun z => (e z).1) := e.continuous.fst
    exact Set.mem_singleton_iff.mp (c.image_connectedComponent_eq_singleton x ▸
      (show (e y).1 ∈ (fun z => (e z).1) '' connectedComponent x from ⟨y,h,rfl⟩))
  · intro h
    apply pathComponent_subset_component
    change Joined x y
    have j := (frames_joined (e x).2 (e y).2).map
      (f := fun p => e.symm ((e x).1,p)) (by fun_prop)
    change (e y).1 = (e x).1 at h
    rw [Prod.mk.eta, e.symm_apply_apply, ← h, Prod.mk.eta, e.symm_apply_apply] at j
    exact j

def initialFrame : Frames :=
  ⟨(![1,0,0,0,0,0,0], ![0,1,0,0,0,0,0]), by norm_num [inner7, Fin.sum_univ_succ]⟩

/-- Every sign occurs, witnessed by the same coordinate frame on each sheet. -/
def componentLabels (m : ℕ) : Fin (2 ^ m) ≃ ConnectedComponents (TopLocus (m + 4)) := by
  let e := maximalHomeo m
  let f := fun i => e.symm (i, initialFrame)
  have label (i) : (maximalHomeo m (f i)).1 = i := by simp [f,e]
  refine Equiv.ofBijective (fun i => ConnectedComponents.mk (f i)) ⟨?_, ?_⟩
  · intro i j h
    have q := (maximal_component (f j) (f i)).mp
      (connectedComponent_eq_iff_mem.mp (ConnectedComponents.coe_eq_coe.mp h))
    simpa only [label] using q
  · intro z
    obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe z
    exact ⟨(maximalHomeo m x).1, ConnectedComponents.coe_eq_coe.mpr
      (connectedComponent_eq_iff_mem.mpr ((maximal_component _ _).mpr (label _)))⟩

theorem maximal_component_count (m : ℕ) :
    Nat.card (ConnectedComponents (TopLocus (m + 4))) = 2 ^ m := by
  rw [Nat.card_congr (componentLabels m).symm, Nat.card_fin]

end CayleyDickson.Tower.ComplexAxis
