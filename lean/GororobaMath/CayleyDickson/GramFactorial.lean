/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GramAllOrders
public import GororobaMath.CayleyDickson.GramCarry

/-!
# Pairings with trivial terminal character at arbitrary order

The insertion slots encode unlabeled matchings. The two endpoint lists
of a surviving matching each contain every label once. Relabeling the
first list in order leaves one permutation in the second list.
-/

@[expose] public section
open Filter Topology GramLimit
namespace CayleyDickson.Tower.Projection.AllOrders.Pairing

variable {k : ℕ}

private theorem add_pair {v w : List (Fin k)} (h : w.Perm (v ++ v)) (x : Fin k)
    (i : Fin (2 * v.length + 1)) :
    (x :: w.insertIdx i x).Perm ((x :: v) ++ (x :: v)) := by
  have hi : i.val ≤ w.length := by
    rw [h.length_eq, List.length_append]
    omega
  apply List.Perm.cons
  exact ((List.perm_insertIdx x w hi).trans (h.cons x)).trans List.perm_middle.symm

private theorem insert_unique {u v : List (Fin k)} {a : Fin k} {i j : ℕ}
    (hu : a ∉ u) (hv : a ∉ v) (hi : i ≤ u.length) (hj : j ≤ v.length)
    (h : u.insertIdx i a = v.insertIdx j a) : i = j ∧ u = v := by
  induction u generalizing i j v with
  | nil =>
    cases i <;> simp at hi
    cases v <;> cases j <;> simp_all
  | cons b u ih =>
    cases v with
    | nil => cases j <;> cases i <;> simp_all
    | cons c v =>
      simp only [List.mem_cons, not_or] at hu hv
      cases i <;> cases j
      · simpa using h
      · simp_all
      · simp_all
      · simp only [List.insertIdx_succ_cons, List.cons.injEq] at h
        obtain ⟨rfl, he⟩ := h
        obtain ⟨rfl, rfl⟩ := ih hu.2 hv.2 (Nat.le_of_succ_le_succ hi)
          (Nat.le_of_succ_le_succ hj) he
        exact ⟨rfl,rfl⟩

theorem insert_back {a : Fin k} {u : List (Fin k)} (h : a ∈ u) :
    (u.erase a).insertIdx (u.idxOf a) a = u := by
  induction u with
  | nil => simp at h
  | cons b u ih =>
    by_cases eq : b = a
    · subst b; simp
    · rw [List.idxOf_cons_ne _ eq, List.erase_cons_tail (by simpa using eq),
        List.insertIdx_succ_cons, ih ((List.mem_cons.mp h).resolve_left (Ne.symm eq))]

private theorem peel {n : ℕ} {w s : List (Fin k)} (len : s.length = n + 1)
    (h : w.Perm (s ++ s)) :
    ∃ (a : Fin k) (i : Fin (2*n+1)) (u b : List (Fin k)),
      (a :: b).Perm s ∧ b.length = n ∧ u.Perm (b ++ b) ∧ w = a :: u.insertIdx i a := by
  have size := h.length_eq
  rw [List.length_append, len] at size
  cases w with
  | nil => simp at size
  | cons a w =>
    have ha : a ∈ s := by simpa using h.mem_iff.mp (List.mem_cons_self (a := a) (l := w))
    have p := List.perm_cons_erase ha
    have q := (h.trans (p.append p)).cons_inv
    have d := q.trans List.perm_middle
    have mem := d.mem_iff.mpr List.mem_cons_self
    have lt := List.idxOf_lt_length_iff.mpr mem
    simp only [List.length_cons] at size
    refine ⟨a, ⟨w.idxOf a, by omega⟩, w.erase a, s.erase a, p.symm, ?_, ?_, ?_⟩
    · have := p.length_eq
      simp only [List.length_cons] at this
      omega
    · simpa using d.erase a
    · rw [insert_back mem]

private theorem relabel {u v : List (Fin k)} (p : u.Perm v) (nd : u.Nodup) :
    ∃ e : Equiv.Perm (Fin k), u.map e = v ∧ ∀ a, a ∉ u → e a = a := by
  induction p with
  | nil => exact ⟨Equiv.refl _, rfl, fun _ _ => rfl⟩
  | cons a p ih =>
    obtain ⟨e,h,f⟩ := ih (List.nodup_cons.mp nd).2
    exact ⟨e, by rw [List.map_cons, h, f a (List.nodup_cons.mp nd).1],
      fun b hb => f b (fun h => hb (List.mem_cons_of_mem _ h))⟩
  | swap a b u =>
    simp only [List.nodup_cons, List.mem_cons, not_or] at nd
    have fix (x : Fin k) (hx : x ∈ u) : Equiv.swap a b x = x :=
      Equiv.swap_apply_of_ne_of_ne (by rintro rfl; exact nd.2.1 hx)
        (by rintro rfl; exact nd.1.2 hx)
    refine ⟨Equiv.swap a b, ?_, ?_⟩
    · simp [List.map_congr_left (g := id) fix]
    · intro x hx
      simp only [List.mem_cons, not_or] at hx
      exact Equiv.swap_apply_of_ne_of_ne hx.2.1 hx.1
  | trans p _ ih jh =>
    obtain ⟨e,h,f⟩ := ih nd
    obtain ⟨g,k,r⟩ := jh (p.nodup_iff.mp nd)
    exact ⟨e.trans g, by rw [Equiv.coe_trans, ← List.map_map, h, k],
      fun a ha => by rw [Equiv.trans_apply, f a ha, r a (mt p.mem_iff.mpr ha)]⟩

def nest : List (Fin k) → List ℕ → List (Fin k)
  | a :: u, i :: t => a :: (nest u t).insertIdx i a
  | _, _ => []

def Valid : List (Fin k) → List ℕ → Prop
  | [], [] => True
  | _ :: u, i :: t => i ≤ 2*u.length ∧ Valid u t
  | _, _ => False

private theorem nest_perm {u : List (Fin k)} {t : List ℕ} (ok : Valid u t) :
    (nest u t).Perm (u ++ u) := by
  induction u generalizing t with
  | nil => cases t <;> simp_all [Valid, nest]
  | cons a u ih =>
    cases t with
    | nil => exact False.elim ok
    | cons i t =>
      rw [nest]
      exact add_pair (ih ok.2) a ⟨i, Nat.lt_succ_of_le ok.1⟩

private theorem nest_inj {u v : List (Fin k)} {s t : List ℕ} (hu : u.Nodup) (hv : v.Nodup)
    (hs : Valid u s) (ht : Valid v t) (eq : nest u s = nest v t) : s = t := by
  induction u generalizing v s t with
  | nil => cases s <;> cases v <;> cases t <;> simp_all [Valid, nest]
  | cons a u ih =>
    cases s with
    | nil => exact False.elim hs
    | cons i s =>
      cases v with
      | nil => simp [nest] at eq
      | cons b v =>
        cases t with
        | nil => exact False.elim ht
        | cons j t =>
          simp only [nest, List.cons.injEq] at eq
          obtain ⟨rfl,h⟩ := eq
          rw [List.nodup_cons] at hu hv
          have left := nest_perm hs.2
          have right := nest_perm ht.2
          obtain ⟨rfl,he⟩ := insert_unique
            (by simp [left.mem_iff, hu.1]) (by simp [right.mem_iff, hv.1])
            (by rw [left.length_eq, List.length_append, ← two_mul]; exact hs.1)
            (by rw [right.length_eq, List.length_append, ← two_mul]; exact ht.1) h
          rw [ih hu.2 hv.2 hs.2 ht.2 he]


abbrev Code (k : ℕ) := {t : List ℕ // Valid (List.finRange k) t}

def word (t : Code k) := nest (List.finRange k) t.val

theorem doubled_word (t : Code k) : (word t).Perm (doubled k) := nest_perm t.property

private theorem valid_map {n : ℕ} (u : List (Fin k)) (f : Fin k → Fin n) (s : List ℕ) :
    Valid (u.map f) s ↔ Valid u s := by
  induction u generalizing s with
  | nil => cases s <;> simp [Valid]
  | cons a u ih => cases s <;> simp [Valid, ih]

private theorem map_nest {n : ℕ} (u : List (Fin k)) (f : Fin k → Fin n) (s : List ℕ) :
    (nest u s).map f = nest (u.map f) s := by
  induction u generalizing s with
  | nil => cases s <;> rfl
  | cons a u ih => cases s <;> simp [nest, List.map_insertIdx, ih]

private theorem unique_tuple {t r : Code k} {e f : Equiv.Perm (Fin k)}
    (eq : (word t).map e = (word r).map f) : t = r := by
  unfold word at eq
  rw [map_nest, map_nest] at eq
  exact Subtype.ext (nest_inj ((List.nodup_finRange k).map e.injective)
    ((List.nodup_finRange k).map f.injective) ((valid_map _ _ _).mpr t.property)
      ((valid_map _ _ _).mpr r.property) eq)

private theorem encode (s w : List (Fin k)) (h : w.Perm (s ++ s)) :
    ∃ u t, u.Perm s ∧ Valid u t ∧ nest u t = w := by
  induction n : s.length generalizing s w with
  | zero =>
    have hs := List.length_eq_zero_iff.mp n
    subst s
    have h : w = [] := List.perm_nil.mp h
    exact ⟨[], [], .refl _, trivial, by simp [nest, h]⟩
  | succ j ih =>
    obtain ⟨a,i,x,b,p,hb,hx,rfl⟩ := peel n h
    obtain ⟨u,t,hu,ht,rfl⟩ := ih b x hx hb
    exact ⟨a :: u, i.val :: t, (hu.cons a).trans p,
      ⟨by rw [hu.length_eq,hb]; exact Nat.le_of_lt_succ i.isLt,ht⟩,rfl⟩

private theorem represented (w : List (Fin k)) (h : w.Perm (doubled k)) :
    ∃ (t : Code k) (e : Equiv.Perm (Fin k)), (word t).map e = w := by
  obtain ⟨u,s,hu,hs,rfl⟩ := encode (List.finRange k) w h
  obtain ⟨e,he,_⟩ := relabel hu.symm (List.nodup_finRange k)
  have ok := (valid_map (List.finRange k) e s).mp (by rwa [he])
  exact ⟨⟨s,ok⟩,e,by simp only [word, map_nest, he]⟩

def label (i : Fin k) := axis i.succ

def survives (w : List (Fin k)) : Prop :=
  ∀ r, terminal (readRow r) false (axis (0 : Fin (k + 1))) (w.map label) = false

theorem label_read (r : Row (k + 1)) (i : Fin k) : readRow r (label i) = r i.succ :=
  (read_axis r i.succ).symm

/-- Reading the row supported on one label gives one plus the distance
between its two endpoints, modulo two. The start coordinate is separate. -/
theorem coefficient (a : Fin k) (u v w : List (Fin k))
    (hu : a ∉ u) (hv : a ∉ v) (hw : a ∉ w) :
    terminal (readRow (fun b => decide (a.succ = b))) false (axis (0 : Fin (k + 1)))
      ((u ++ a :: (v ++ a :: w)).map label) = (v.length % 2 == 1) := by
  let r : Row (k + 1) := fun b => decide (a.succ = b)
  have off (l : List (Fin k)) (h : a ∉ l) : ∀ b ∈ l.map label, readRow r b = false := by
    intro b hb
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
    have ne : a ≠ c := by rintro rfl; contradiction
    simp [label_read, r, ne]
  simp only [List.map_append, List.map_cons]
  rw [terminal_chord _ (linear r) _ _ _ _ _ _ (by simp [label_read, r])
    (by rw [← read_axis]; simp [r]) (off u hu) (off v hv) (off w hw), List.length_map]

theorem survivor_iff (w : List (Fin k)) (hw : w.Perm (doubled k)) :
    survives w ↔ ∃ u v : List (Fin k), u.Perm (List.finRange k) ∧
      v.Perm (List.finRange k) ∧ w = interleave u v := by
  constructor
  · intro ok
    obtain ⟨u,v,hu,hv,rfl⟩ := split_endpoints w k (by
      rw [hw.length_eq]; simp [doubled, two_mul])
    have len := hu.trans hv.symm
    have perm := (interleave_perm u v len).symm.trans hw
    have d := hw.map label
    rw [doubled, List.map_append] at d
    replace d := d.trans (interleave_perm _ _ rfl).symm
    have sub : List.finRange k ⊆ v := by
      intro a ha
      by_contra absent
      let bit : Row (k + 1) := fun b => decide (a.succ = b)
      have test (s : List (Fin k)) (nd : s.Nodup) :
          bitsum (readRow bit) (s.map label) = decide (a ∈ s) := by
        induction s with
        | nil => simp [bitsum]
        | cons b s ih =>
          rw [List.nodup_cons] at nd
          by_cases eq : a = b
          · subst b; simp [bitsum, label_read, bit, ih nd.2, nd.1]
          · simp [bitsum, label_read, bit, ih nd.2, eq]
      have zero (s : List (Fin k)) (hs : a ∉ s) :
          bitsum (readRow bit) (s.map label) = false := by
        induction s with
        | nil => rfl
        | cons b s ih =>
          simp only [List.mem_cons, not_or] at hs
          simp [bitsum, label_read, bit, hs.1, ih hs.2]
      have eq := ok bit
      rw [map_interleave] at eq d
      rw [terminal_interleave _ (linear bit) _ _ (by simpa using len), carries_perm _ d,
        carries_twice, zero v absent, test _ (List.nodup_finRange k)] at eq
      simp [ha] at eq
    have pv := ((List.subperm_of_subset (List.nodup_finRange k) sub).perm_of_length_le
      (by rw [hv,List.length_finRange])).symm
    have pu := (List.perm_append_right_iff (List.finRange k)).mp
      (((List.Perm.refl u).append pv.symm).trans perm)
    exact ⟨u,v,pu,pv,rfl⟩
  · rintro ⟨u,v,pu,pv,rfl⟩ row
    rw [map_interleave]
    exact terminal_bijection _ (linear row) _ _ ((pv.trans pu.symm).map label) _ _

abbrev Survivor (k : ℕ) := {t : Code k // survives (word t)}
abbrev Ordering (k : ℕ) := {v : List (Fin k) // v.Perm (List.finRange k)}

def canonical (v : Ordering k) := interleave (List.finRange k) v.val

theorem canonical_perm (v : Ordering k) :
    (canonical v).Perm ((List.finRange k) ++ (List.finRange k)) :=
  (interleave_perm _ _ v.property.length_eq.symm).trans ((List.Perm.refl _).append v.property)

def Matches (t : Survivor k) (v : Ordering k) : Prop :=
  ∃ e : Equiv.Perm (Fin k), (word t.val).map e = canonical v

theorem match_exists (t : Survivor k) : ∃ v, Matches t v := by
  obtain ⟨u,v,hu,hv,h⟩ := (survivor_iff _ (doubled_word t.val)).mp t.property
  obtain ⟨e,he,_⟩ := relabel hu (hu.nodup_iff.mpr (List.nodup_finRange k))
  have p := (hv.trans hu.symm).map e
  rw [he] at p
  exact ⟨⟨_,p⟩,e, by
    rw [h, map_interleave, he]; rfl⟩

private theorem split_unique {u v x y : List (Fin k)} (hu : u.length = v.length)
    (hx : x.length = y.length) (h : interleave u v = interleave x y) : u = x ∧ v = y := by
  induction u generalizing v x y with
  | nil => cases x <;> cases v <;> cases y <;> simp_all [interleave]
  | cons a u ih =>
    cases v with
    | nil => simp at hu
    | cons b v =>
      cases x with
      | nil => simp [interleave] at h
      | cons c x =>
        cases y with
        | nil => simp at hx
        | cons d y =>
          simp only [interleave, List.cons.injEq] at h
          obtain ⟨rfl,rfl,h⟩ := h
          obtain ⟨rfl,rfl⟩ := ih (Nat.succ.inj hu) (Nat.succ.inj hx) h
          exact ⟨rfl,rfl⟩

private theorem match_unique (t : Survivor k) {v w : Ordering k} (hv : Matches t v)
    (hw : Matches t w) : v = w := by
  obtain ⟨e,he⟩ := hv
  obtain ⟨f,hf⟩ := hw
  have eq : (canonical v).map (e.symm.trans f) = canonical w := by
    rw [← he, List.map_map]
    simpa [Function.comp_def] using hf
  unfold canonical at eq
  rw [map_interleave] at eq
  obtain ⟨hl,hr⟩ := split_unique (by simpa using v.property.length_eq.symm)
    w.property.length_eq.symm eq
  have fix (a : Fin k) (ha : a ∈ (List.finRange k)) : (e.symm.trans f) a = a := by
    have hmap : (List.finRange k).map (e.symm.trans f) = (List.finRange k).map id :=
      hl.trans (List.map_id _).symm
    exact List.map_inj_left.mp hmap a ha
  apply Subtype.ext
  rw [← hr]
  symm
  exact (List.map_congr_left (g := id) fun a ha => fix a (v.property.mem_iff.mp ha)).trans
    (List.map_id _)

noncomputable def pairingEquiv : Survivor k ≃ Ordering k :=
  Equiv.ofBijective (fun t => (match_exists t).choose) (by
    constructor
    · intro t s eq
      obtain ⟨e,he⟩ := (match_exists t).choose_spec
      obtain ⟨f,hf⟩ := (match_exists s).choose_spec
      exact Subtype.ext (unique_tuple (he.trans ((congrArg canonical eq).trans hf.symm)))
    · intro v
      obtain ⟨t,e,h⟩ := represented _ (canonical_perm v)
      have inv : word t = interleave ((List.finRange k).map e.symm) (v.val.map e.symm) := by
        rw [← map_interleave, ← show (word t).map e = interleave (List.finRange k) v.val from h]
        simp
      have p := (doubled_word t).map e
      unfold doubled at p
      rw [h] at p
      replace p := p.symm.trans (canonical_perm v)
      rw [List.map_append] at p
      have pe : ((List.finRange k).map e.symm).Perm (List.finRange k) := by
        have q := p.symm.map e.symm
        simp only [List.map_append, List.map_map, Equiv.symm_comp_self, List.map_id] at q
        exact List.perm_iff_count.mpr fun a => by
          have := List.perm_iff_count.mp q a
          simp only [List.count_append] at this
          omega
      have ok := (survivor_iff _ (doubled_word t)).mpr
        ⟨_,_,pe,(v.property.map e.symm).trans pe,inv⟩
      exact ⟨⟨t,ok⟩, match_unique ⟨t,ok⟩ (match_exists ⟨t,ok⟩).choose_spec ⟨e,h⟩⟩)

noncomputable def enumeration : Fin (List.finRange k).permutations.length ≃ Ordering k :=
  (List.Nodup.getEquiv _ (List.nodup_permutations (List.finRange k) (List.nodup_finRange k))).trans
    (Equiv.subtypeEquivRight fun _ => List.mem_permutations)


theorem survivor_count (k : ℕ) : Nat.card (Survivor k) = k.factorial := by
  rw [Nat.card_congr pairingEquiv, Nat.card_congr enumeration.symm, Nat.card_fin,
    List.length_permutations, List.length_finRange]

theorem counts :
    Nat.card (Survivor 4) = 24 ∧ Nat.card (Survivor 5) = 120 ∧
    Nat.card (Survivor 6) = 720 ∧ Nat.card (Survivor 7) = 5040 := by
  simp only [survivor_count]
  decide

def extend (i : Fin (2 * k + 1)) (t : Code k) : Code (k + 1) :=
  ⟨i.val :: t.val, by
    rw [List.finRange_succ, Valid, List.length_map, List.length_finRange]
    exact ⟨Nat.le_of_lt_succ i.isLt, (valid_map _ _ _).mpr t.property⟩⟩

noncomputable def slotEquiv (k : ℕ) : Fin (2 * k + 1) × Code k ≃ Code (k + 1) :=
  Equiv.ofBijective (fun p => extend p.1 p.2) (by
    constructor
    · rintro ⟨i,s⟩ ⟨j,t⟩ eq
      have h : i.val :: s.val = j.val :: t.val := congrArg Subtype.val eq
      obtain ⟨a,b⟩ := List.cons.inj h
      exact Prod.ext (Fin.ext a) (Subtype.ext b)
    · rintro ⟨s,hs⟩
      rw [List.finRange_succ] at hs
      cases s with
      | nil => exact False.elim hs
      | cons i s =>
        rw [Valid, List.length_map, List.length_finRange] at hs
        exact ⟨(⟨i,Nat.lt_succ_of_le hs.1⟩,⟨s,(valid_map _ _ _).mp hs.2⟩),rfl⟩)

instance : Unique (Code 0) where
  default := ⟨[],trivial⟩
  uniq := by
    rintro ⟨s,h⟩
    cases s with
    | nil => rfl
    | cons => exact False.elim h

noncomputable instance codeFintype (k : ℕ) : Fintype (Code k) := by
  induction k with
  | zero => infer_instance
  | succ k ih =>
    letI := ih
    exact Fintype.ofEquiv _ (slotEquiv k)

theorem expansion {X : Type} [Fintype X] (k : ℕ) (f : List X → ℝ) :
    contractions X k f = ∑ t : Code k, ∑ x : Fin k → X, f ((word t).map x) := by
  induction k generalizing f with
  | zero =>
    rw [contractions, Fintype.sum_unique, Fintype.sum_unique]
    rfl
  | succ k ih =>
    rw [contractions, ← (slotEquiv k).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [ih]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [cons_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun x _ => ?_
    have he : word (slotEquiv k (i,t)) = 0 :: ((word t).map Fin.succ).insertIdx i 0 := by
      change nest (List.finRange (k + 1)) (i.val :: t.val) = _
      rw [List.finRange_succ, nest, ← map_nest]
      rfl
    rw [he, List.map_cons, List.map_insertIdx, Fin.cons_zero, List.map_map]
    simp [Function.comp_def]

noncomputable def term (t : Code k) (n : ℕ) :=
  (∑ x : Fin k → BitVec n, ∑ j, signedWalk false j j ((word t).map x)) /
    ((2 : ℝ) ^ (k + 1)) ^ n

noncomputable def value (t : Code k) := (walk_limit k _ (doubled_word t)).choose

theorem converges (t : Code k) : Tendsto (term t) atTop (𝓝 (value t)) :=
  (walk_limit k _ (doubled_word t)).choose_spec

theorem value_le (t : Code k) : value t ≤ 1 := by
  apply le_of_tendsto (converges t)
  refine Eventually.of_forall fun n => ?_
  unfold term
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    _ ≤ ∑ _x : Fin k → BitVec n, ∑ _j : BitVec n, (1 : ℝ) :=
      Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
        le_trans (le_abs_self _) (walk_le _ _ _ _)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Fintype.card_pi,
        Finset.prod_const, Fintype.card_fin, dim_eq, Nat.cast_pow, Nat.cast_ofNat, one_mul]
      rw [← pow_succ, ← pow_mul, ← pow_mul, Nat.mul_comm]

theorem vanishes (t : Code k) (hs : ¬ survives (word t)) : value t = 0 := by
  let w := word t
  have hw := doubled_word t
  let v := ((List.finRange k).map Fin.succ).map axis
  let z := w.map Fin.succ
  let b := axis (0 : Fin (k + 1))
  have h : (z.map axis).Perm (v ++ v) := by
    simpa only [doubled, List.map_append] using (hw.map Fin.succ).map axis
  have hc : b = finish b (z.map axis) := by
    rw [finish_perm _ _ h, finish_append, ← finish_perm _ _ (List.reverse_perm v)
      (finish b v), finish_reverse]
  have hz : 0 ∉ z := by simp [z]
  have hb : readRow (first k) b = true := by rw [← read_axis]; simp [first]
  obtain ⟨a, ha, hv⟩ := paired_limit readRow linear changeRow _ _ _ h hc false
    (separates z hz false b hb)
  unfold survives at hs
  push Not at hs
  obtain ⟨r,hr⟩ := hs
  have zero : a = 0 := hv ⟨r, by rw [List.map_map]; exact Bool.eq_true_of_not_eq_false hr⟩
  refine (tendsto_nhds_unique (converges t) (ha.congr fun n => ?_)).trans zero
  unfold term
  change _ = (∑ x : Fin k → BitVec n, ∑ j, signedWalk false j j (w.map x)) / _
  have hr := assignment_walk readRow axis (Equiv.refl (Row (k + 1))) read_axis false 0 z n
  rw [hr, cons_sum, Finset.sum_comm]
  simp only [z, List.map_map, Fin.cons_zero,
    show ∀ (p : BitVec n) (x : Fin k → BitVec n),
      (Fin.cons p x : Fin (k + 1) → BitVec n) ∘ Fin.succ = x from
        fun p x => by funext j; simp]
  simp [Row]

theorem sum_values (k : ℕ) : moments k = ∑ t : Code k, value t := by
  have ha := tendsto_finsetSum Finset.univ (fun (t : Code k) _ => converges t)
  have ht := ((normalization k).inv₀ one_ne_zero).mul ha
  rw [inv_one, one_mul] at ht
  refine tendsto_nhds_unique (target_limit k).choose_spec (ht.congr fun n => ?_)
  simp only [term, ← Finset.sum_div]
  rw [target, mean_contractions, sum_contractions k (fun j => signedWalk false j j),
    expansion, inv_div, ← pow_mul (2 : ℝ) (k + 1) n, Nat.mul_comm (k + 1) n, pow_mul, pow_succ]
  simp only [div_eq_mul_inv]
  field_simp

theorem factorial_bound (k : ℕ) : moments k ≤ k.factorial := by
  classical
  let S := Finset.univ.filter (fun t : Code k => survives (word t))
  have hcard : S.card = k.factorial := by
    rw [← survivor_count]
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [sum_values, ← Finset.sum_subset (Finset.subset_univ S)
    (fun t _ h => vanishes t (by simpa [S] using h))]
  exact (Finset.sum_le_sum (s := S) fun t _ => value_le t).trans (by simp [hcard])


theorem factorial_law : FactorialLaw (limitingLaw : MeasureTheory.Measure ℝ) := by
  refine ⟨represents.support, represents.finite, fun k => ?_⟩
  rw [represents.moment]
  exact factorial_bound k

end CayleyDickson.Tower.Projection.AllOrders.Pairing
