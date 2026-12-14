/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GramCarry

/-!
# Canonical coordinates for the seventh moment

The partner index counts the letters before the second copy of the first
letter. Removing both copies recovers the shorter word and its indices.
-/

@[expose] public section
open Filter Topology
namespace CayleyDickson.Tower.Projection.Seventh

abbrev Tuple := Fin 13 × Fin 11 × Fin 9 × Fin 7 × Fin 5 × Fin 3

def word (t : Tuple) := pairing t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2

theorem doubled_word (t : Tuple) : (word t).Perm (labels7 ++ labels7) :=
  paired _ _ _ _ _ _

private theorem insert_unique {u v : Word} {a : Fin 8} {i j : ℕ}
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

theorem insert_back {a : Fin 8} {u : Word} (h : a ∈ u) :
    (u.erase a).insertIdx (u.idxOf a) a = u := by
  induction u with
  | nil => simp at h
  | cons b u ih =>
    by_cases eq : b = a
    · subst b; simp
    · rw [List.idxOf_cons_ne _ eq, List.erase_cons_tail (by simpa using eq),
        List.insertIdx_succ_cons, ih ((List.mem_cons.mp h).resolve_left (Ne.symm eq))]

private theorem peel {n : ℕ} {w s : Word} (len : s.length = n + 1)
    (h : w.Perm (s ++ s)) :
    ∃ (a : Fin 8) (i : Fin (2*n+1)) (u b : Word),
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

private theorem relabel {u v : Word} (p : u.Perm v) (nd : u.Nodup) :
    ∃ e : Equiv.Perm (Fin 8), u.map e = v ∧ ∀ a, a ∉ u → e a = a := by
  induction p with
  | nil => exact ⟨Equiv.refl _, rfl, fun _ _ => rfl⟩
  | cons a p ih =>
    obtain ⟨e,h,f⟩ := ih (List.nodup_cons.mp nd).2
    exact ⟨e, by rw [List.map_cons, h, f a (List.nodup_cons.mp nd).1],
      fun b hb => f b (fun h => hb (List.mem_cons_of_mem _ h))⟩
  | swap a b u =>
    simp only [List.nodup_cons, List.mem_cons, not_or] at nd
    have fix (x : Fin 8) (hx : x ∈ u) : Equiv.swap a b x = x :=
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

private def nest : Word → List ℕ → Word
  | a :: u, i :: t => a :: (nest u t).insertIdx i a
  | _, _ => []

private def Valid : Word → List ℕ → Prop
  | [], [] => True
  | _ :: u, i :: t => i ≤ 2*u.length ∧ Valid u t
  | _, _ => False

private theorem nest_perm {u : Word} {t : List ℕ} (ok : Valid u t) :
    (nest u t).Perm (u ++ u) := by
  induction u generalizing t with
  | nil => cases t <;> simp_all [Valid, nest]
  | cons a u ih =>
    cases t with
    | nil => exact False.elim ok
    | cons i t =>
      rw [nest]
      exact doubled (ih ok.2) a ⟨i, Nat.lt_succ_of_le ok.1⟩

private theorem nest_inj {u v : Word} {s t : List ℕ} (hu : u.Nodup) (hv : v.Nodup)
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

private def code (t : Tuple) : List ℕ :=
  [t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2, 0]

private theorem mapped (t : Tuple) (e : Equiv.Perm (Fin 8)) :
    (word t).map e = nest (labels7.map e) (code t) := by
  simp only [word, pairing, List.map_cons, List.map_insertIdx, List.map_nil]
  rfl

private theorem unique_tuple {t r : Tuple} {e f : Equiv.Perm (Fin 8)}
    (eq : (word t).map e = (word r).map f) : t = r := by
  rw [mapped, mapped] at eq
  have nd (g : Equiv.Perm (Fin 8)) : (labels7.map g).Nodup :=
    List.Nodup.map g.injective (by decide)
  have ok (s : Tuple) (g : Equiv.Perm (Fin 8)) : Valid (labels7.map g) (code s) := by
    rcases s with ⟨i,j,k,l,m,p⟩
    simp [Valid, labels7, code]
    omega
  have h := nest_inj (nd e) (nd f) (ok t e) (ok r f) eq
  rcases t with ⟨i,j,k,l,m,p⟩
  rcases r with ⟨a,b,c,d,x,y⟩
  simpa [code, Fin.ext_iff] using h

private theorem represented (w : Word) (h : w.Perm (labels7 ++ labels7)) :
    ∃ (t : Tuple) (e : Equiv.Perm (Fin 8)), e 0 = 0 ∧ (word t).map e = w := by
  obtain ⟨a,i,u,s,pa,la,ha,rfl⟩ := peel (n := 6) rfl h
  obtain ⟨b,j,v,r,pb,lb,hb,rfl⟩ := peel (n := 5) la ha
  obtain ⟨c,k,z,q,pc,lc,hc,rfl⟩ := peel (n := 4) lb hb
  obtain ⟨d,l,x,o,pd,ld,hd,rfl⟩ := peel (n := 3) lc hc
  obtain ⟨f,m,y,g,pf,lf,hf,rfl⟩ := peel (n := 2) ld hd
  obtain ⟨b',p,y',g',pg,lg,hg,rfl⟩ := peel (n := 1) lf hf
  obtain ⟨a',i',u',s',ph,lh,hh,rfl⟩ := peel (n := 0) lg hg
  have empty := List.length_eq_zero_iff.mp lh
  subst s'
  have empty := List.length_eq_zero_iff.mp hh.length_eq
  subst u'
  have perm : [a,b,c,d,f,b',a'].Perm labels7 :=
    (((((((ph.cons b').trans pg).cons f).trans pf).cons d).trans pd).cons c |>.trans pc
      |>.cons b |>.trans pb |>.cons a |>.trans pa)
  obtain ⟨e,he,fix⟩ := relabel perm.symm (by decide)
  refine ⟨(i,j,k,l,m,p), e, fix 0 (by decide), ?_⟩
  rw [mapped, he]
  have hi : i'.val = 0 := by omega
  rw [hi]
  rfl

abbrev Survivor := {t : Tuple // survives (word t)}
abbrev Ordering := {v : Word // v.Perm labels7}

def canonical (v : Ordering) := interleave labels7 v.val

theorem canonical_perm (v : Ordering) : (canonical v).Perm (labels7 ++ labels7) :=
  (interleave_perm _ _ v.property.length_eq.symm).trans ((List.Perm.refl _).append v.property)

def Matches (t : Survivor) (v : Ordering) : Prop :=
  ∃ e : Equiv.Perm (Fin 8), e 0 = 0 ∧ (word t.val).map e = canonical v

theorem match_exists (t : Survivor) : ∃ v, Matches t v := by
  obtain ⟨u,v,hu,hv,h⟩ := (survivor_iff _ (doubled_word t.val)).mp t.property
  obtain ⟨e,he,hfix⟩ := relabel hu (hu.nodup_iff.mpr (by decide))
  have p := (hv.trans hu.symm).map e
  rw [he] at p
  exact ⟨⟨_,p⟩,e,hfix 0 (mt hu.mem_iff.mp (by decide)), by
    rw [h, map_interleave, he]; rfl⟩

private theorem split_unique {u v x y : Word} (hu : u.length = v.length)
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

private theorem match_unique (t : Survivor) {v w : Ordering} (hv : Matches t v)
    (hw : Matches t w) : v = w := by
  obtain ⟨e,_,he⟩ := hv
  obtain ⟨f,_,hf⟩ := hw
  have eq : (canonical v).map (e.symm.trans f) = canonical w := by
    rw [← he, List.map_map]
    simpa [Function.comp_def] using hf
  unfold canonical at eq
  rw [map_interleave] at eq
  obtain ⟨hl,hr⟩ := split_unique (by simpa using v.property.length_eq.symm)
    w.property.length_eq.symm eq
  have fix (a : Fin 8) (ha : a ∈ labels7) : (e.symm.trans f) a = a := by
    have hmap : labels7.map (e.symm.trans f) = labels7.map id := hl.trans (List.map_id _).symm
    exact List.map_inj_left.mp hmap a ha
  apply Subtype.ext
  rw [← hr]
  symm
  exact (List.map_congr_left (g := id) fun a ha => fix a (v.property.mem_iff.mp ha)).trans
    (List.map_id _)

noncomputable def pairingEquiv : Survivor ≃ Ordering :=
  Equiv.ofBijective (fun t => (match_exists t).choose) (by
    constructor
    · intro t s eq
      obtain ⟨e,_,he⟩ := (match_exists t).choose_spec
      obtain ⟨f,_,hf⟩ := (match_exists s).choose_spec
      exact Subtype.ext (unique_tuple (he.trans ((congrArg canonical eq).trans hf.symm)))
    · intro v
      obtain ⟨t,e,he,h⟩ := represented _ (canonical_perm v)
      have inv : word t = interleave (labels7.map e.symm) (v.val.map e.symm) := by
        rw [← map_interleave, ← show (word t).map e = interleave labels7 v.val from h]
        simp
      have p := (doubled_word t).map e
      rw [h] at p
      replace p := p.symm.trans (canonical_perm v)
      rw [List.map_append] at p
      have pe : (labels7.map e.symm).Perm labels7 := by
        have q := p.symm.map e.symm
        simp only [List.map_append, List.map_map, Equiv.symm_comp_self, List.map_id] at q
        exact List.perm_iff_count.mpr fun a => by
          have := List.perm_iff_count.mp q a
          simp only [List.count_append] at this
          omega
      have ok := (survivor_iff _ (doubled_word t)).mpr
        ⟨_,_,pe,(v.property.map e.symm).trans pe,inv⟩
      exact ⟨⟨t,ok⟩, match_unique ⟨t,ok⟩ (match_exists ⟨t,ok⟩).choose_spec ⟨e,he,h⟩⟩)

noncomputable def enumeration : Fin labels7.permutations.length ≃ Ordering :=
  (List.Nodup.getEquiv _ (List.nodup_permutations labels7 (by decide))).trans
    (Equiv.subtypeEquivRight fun _ => List.mem_permutations)

noncomputable instance orderingFintype : Fintype Ordering := Fintype.ofEquiv _ enumeration

theorem survivor_count : Nat.card Survivor = 5040 := by
  rw [Nat.card_congr pairingEquiv, Nat.card_congr enumeration.symm, Nat.card_fin,
    List.length_permutations]
  rfl

theorem rename (w : Word) (e : Equiv.Perm (Fin 8)) (h0 : e 0 = 0) (n : ℕ) :
    term (w.map e) n = term w n := by
  let a : Equiv.Perm (Fin 8 → BitVec n) :=
    ⟨fun x => x ∘ e, fun x => x ∘ e.symm, by intro x; ext; simp, by intro x; ext; simp⟩
  unfold term
  congr 1
  refine Fintype.sum_equiv a _ _ fun x => ?_
  change signedWalk false (x 0) (x 0) _ =
    signedWalk false (x (e 0)) (x (e 0)) (w.map (x ∘ e))
  rw [h0, List.map_map]

noncomputable def canonicalValue (v : Ordering) := (converges _ (canonical_perm v)).choose

noncomputable def contribution (t : Tuple) :=
  value t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2

theorem pairingEquiv_matches (t : Survivor) : Matches t (pairingEquiv t) :=
  (match_exists t).choose_spec

theorem transport (t : Survivor) : contribution t.val = canonicalValue (pairingEquiv t) := by
  obtain ⟨e,h0,h⟩ := pairingEquiv_matches t
  apply tendsto_nhds_unique (f := term (word t.val)) (l := atTop)
    (converges _ (doubled_word t.val)).choose_spec.1
  apply (converges _ (canonical_perm (pairingEquiv t))).choose_spec.1.congr
  intro n
  rw [← h, rename _ e h0]

theorem canonical_sum : moment = ∑ v : Ordering, canonicalValue v := by
  classical
  have sum : moment = ∑ t : Tuple, contribution t := by
    simp only [Fintype.sum_prod_type, contribution, moment]
  rw [sum, ← Fintype.sum_subtype_add_sum_subtype (fun t => survives (word t)) contribution]
  have hz : (∑ t : {t : Tuple // ¬survives (word t)}, contribution t.val) = 0 := by
    apply Finset.sum_eq_zero
    rintro ⟨⟨i,j,k,l,m,p⟩,h⟩ _
    unfold survives at h
    push Not at h
    obtain ⟨r,hr⟩ := h
    exact vanishes i j k l m p r (by simpa [word] using hr)
  rw [hz, add_zero]
  exact Fintype.sum_equiv pairingEquiv _ _ transport

end CayleyDickson.Tower.Projection.Seventh
