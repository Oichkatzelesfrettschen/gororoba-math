(** The minimum number of separating dot products computes dimension.
    A nontrivial linear equation removes exactly one test. *)
From Stdlib Require Import Reals Lra Lia List Classical.
Require Import CdTowerReal CdAnnihilatorSymmetryReal GramTurn.
Import ListNotations.
Open Scope R_scope.

Definition detects k (P : cd k -> Prop) (ts : list (cd k)) :=
  forall x, P x -> (forall t, In t ts -> dot k x t = 0) -> x = zero k.

Definition rank_exact k (P : cd k -> Prop) (n : nat) :=
  (exists ts, detects k P ts /\ length ts = n) /\
  forall ts, detects k P ts -> (n <= length ts)%nat.

Definition linear k (P : cd k -> Prop) :=
  forall x y c, P x -> P y -> P (add k x (scale k c y)).

Lemma lower_cut k (P : cd k -> Prop) n (t : cd k) :
  rank_exact k P n ->
  forall ts, detects k (fun x => P x /\ dot k x t = 0) ts ->
    (n <= S (length ts))%nat.
Proof.
  intros [_ h] ts e. apply (h (t::ts)). intros x p d.
  apply e; [split; [exact p|apply d; now left]|].
  intros a i. apply d. now right.
Qed.

Lemma remove_test k (P : cd k -> Prop) ts t u :
  linear k P -> detects k P ts -> P u -> dot k u t <> 0 ->
  exists rest, detects k (fun x => P x /\ dot k x t = 0) rest /\
    S (length rest) = length ts.
Proof.
  intros lin det pu ne.
  assert (nz : u <> zero k) by (intro e; subst u; rewrite dot_zero_l in ne; contradiction).
  assert (found : exists a, In a ts /\ dot k u a <> 0).
  { apply NNPP. intro h. apply nz, det; [assumption|].
    intros a ha. apply NNPP. intro e. apply h. now exists a. }
  destruct found as [a [i ha]]. apply in_split in i. destruct i as [l [r ->]].
  set (f := fun b => add k b (scale k (- dot k u b / dot k u a) a)).
  exists (map f (l ++ r)). split.
  2: rewrite length_map, !length_app; cbn [length]; lia.
  intros x [px dx] test.
  set (c := - dot k x a / dot k u a).
  assert (z : add k x (scale k c u) = zero k).
  { apply det; [now apply lin|]. intros b hb.
    rewrite dot_add_l, dot_scale_l. apply in_app_or in hb.
    destruct (classic (a = b)) as [e|e].
    - subst b. unfold c. field. assumption.
    - assert (h : In b (l ++ r)).
      { apply in_or_app. cbn [In] in hb. tauto. }
      pose proof (test (f b) (in_map f _ _ h)) as d.
      unfold f in d. rewrite dot_add_r, dot_scale_r in d.
      replace (c * dot k u b) with (- dot k u b / dot k u a * dot k x a)
        by (unfold c; field; assumption). exact d. }
  assert (e : c = 0).
  { apply (f_equal (fun v => dot k v t)) in z. cbn beta in z.
    rewrite dot_add_l, dot_scale_l, dx, dot_zero_l in z.
    apply (Rmult_eq_reg_r (dot k u t)); lra. }
  rewrite e in z. apply ext. intros i _.
  apply (f_equal (fun v => coord k v i)) in z. cbn beta in z.
  autorewrite with coord in z |- *. lra.
Qed.

Lemma linear_cut k (P : cd k -> Prop) t : linear k P ->
    linear k (fun x => P x /\ dot k x t = 0).
Proof.
  intros l x y c [p a] [q b]. split; [now apply l|].
  rewrite dot_add_l, dot_scale_l, a,b. ring.
Qed.

Lemma rank_cut k (P : cd k -> Prop) n t u :
  linear k P -> rank_exact k P (S n) -> P u -> dot k u t <> 0 ->
  rank_exact k (fun x => P x /\ dot k x t = 0) n.
Proof.
  intros l h p d. split.
  - destruct h as [[ts [e len]] _].
    destruct (remove_test k P ts t u l e p d) as [r [a b]].
    exists r. split; [exact a|lia].
  - intros ts e. pose proof (lower_cut _ _ _ _ h ts e). lia.
Qed.

Lemma orth_lower k (P : cd k -> Prop) (v : nat -> cd k) n :
  linear k P ->
  (forall i, (i < n)%nat -> P (v i)) ->
  (forall i j, (i < n)%nat -> (j < n)%nat ->
    dot k (v i) (v j) = if Nat.eq_dec i j then 1 else 0) ->
  forall ts, detects k P ts -> (n <= length ts)%nat.
Proof.
  revert P. induction n as [|n ih]; intros P l p d ts e; [lia|].
  assert (ne : dot k (v n) (v n) <> 0).
  { rewrite d by lia. destruct (Nat.eq_dec n n); [lra|contradiction]. }
  destruct (remove_test k P ts (v n) (v n) l e (p n ltac:(lia)) ne) as [r [h len]].
  assert (b : (n <= length r)%nat).
  { eapply ih; [exact (linear_cut k P (v n) l)| | |exact h].
    - intros i hi. split; [apply p; lia|]. rewrite d by lia.
      destruct (Nat.eq_dec i n); [lia|reflexivity].
    - intros i j hi hj. apply d; lia. }
  lia.
Qed.

Fixpoint axis k : nat -> cd k :=
  match k as n return nat -> cd n with
  | O => fun _ => 1
  | S j => fun i => if Nat.ltb i (2^j)
      then (axis j i, zero j) else (zero j, axis j (i-2^j)%nat)
  end.

Lemma axis_dot k : forall i j, (i < 2^k)%nat -> (j < 2^k)%nat ->
  dot k (axis k i) (axis k j) = if Nat.eq_dec i j then 1 else 0.
Proof.
  induction k as [|k ih]; intros i j hi hj; cbn [Nat.pow] in hi,hj.
  - cbn [axis dot]. destruct (Nat.eq_dec i j); [ring|lia].
  - cbn [axis]. destruct (Nat.ltb i (2^k)) eqn:a, (Nat.ltb j (2^k)) eqn:b;
      cbn [dot fst snd]; rewrite ?dot_zero_l, ?dot_zero_r.
    all: repeat match goal with
      | h : Nat.ltb _ _ = true |- _ => apply Nat.ltb_lt in h
      | h : Nat.ltb _ _ = false |- _ => apply Nat.ltb_ge in h
      end.
    all: try rewrite ih by lia.
    all: repeat destruct Nat.eq_dec; try lia; ring.
Qed.

Lemma full_rank k : rank_exact k (fun _ => True) (2^k).
Proof.
  split.
  - exists (one k :: imaginary_tests k). split.
    + intros x _ d. apply imaginary_detect.
      * rewrite <- dot_one_r. apply d. now left.
      * intros t h. apply d. now right.
    + cbn [length]. pose proof (imaginary_count k). lia.
  - apply (orth_lower k _ (axis k)); [unfold linear; auto|auto|apply axis_dot].
Qed.

Lemma rank_positive k (P : cd k -> Prop) n :
  rank_exact k P (S n) -> exists x, P x /\ x <> zero k.
Proof.
  intros [_ h]. apply NNPP. intro e.
  assert (d : detects k P []).
  { intros x p _. apply NNPP. intro ne. apply e. now exists x. }
  specialize (h [] d). cbn [length] in h. lia.
Qed.

Lemma sum_lower k (P Q : cd k -> Prop) n m :
  linear k P -> linear k Q -> P (zero k) -> Q (zero k) ->
  rank_exact k P n -> rank_exact k Q m ->
  forall ts, detects (S k) (fun z => P (fst z) /\ Q (snd z)) ts ->
  (n + m <= length ts)%nat.
Proof.
  revert P. induction n as [|n ih]; intros P l j p q d f ts h.
  - destruct f as [_ lower]. change (m <= length ts)%nat. pose proof (length_map (fun z : cd (S k) => snd z) ts) as len.
    enough (detects k Q (map (fun z : cd (S k) => snd z) ts)) as det.
    { exact (eq_ind _ (fun n => (m <= n)%nat) (lower _ det) _ len). } intros y b e.
    assert (u : (zero k,y) = zero (S k)).
    { apply h; [exact (conj p b)|]. intros [s t] i.
      cbn [dot fst snd]. rewrite dot_zero_l, Rplus_0_l. apply e.
      exact (in_map (fun z : cd (S k) => snd z) _ _ i). }
    exact (f_equal snd u).
  - destruct (rank_positive _ _ _ d) as [x [a ne]].
    pose proof (dot_self_pos _ _ ne) as pos.
    set (A := fun z : cd (S k) => P (fst z) /\ Q (snd z)).
    assert (lin : linear (S k) A).
    { intros [u v] [w z] c [r s] [t b]. split; [exact (l u w c r t)|exact (j v z c s b)]. }
    assert (nz : dot (S k) (x,zero k) (x,zero k) <> 0).
    { cbn [dot fst snd]. rewrite dot_zero_l. lra. }
    destruct (remove_test (S k) A ts (x,zero k) (x,zero k) lin h (conj a q) nz)
      as [r [hr len]].
    assert (u : (n + m <= length r)%nat).
    { apply (ih _ (linear_cut k P x l) j (conj p (dot_zero_l _ _)) q
        (rank_cut k P n x x l d a ltac:(lra)) f).
      intros [v w] [[pv vx] qw] e. apply hr; [|exact e].
      split; [exact (conj pv qw)|]. cbn [dot fst snd].
      cbn [fst] in vx. rewrite dot_zero_r,vx. ring. }
    lia.
Qed.
