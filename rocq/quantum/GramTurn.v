(** Opposite rotations of a parent kernel vector in the real pair tower.
    The four orthogonality equations cancel the scalar error terms. *)
From Stdlib Require Import Reals Lia Lra List Classical.
Import ListNotations.
Require Import CdTowerReal CdAnnihilatorSymmetryReal.
Open Scope R_scope.


Lemma anti k a b : re k a = 0 -> re k b = 0 -> dot k b a = 0 ->
    mul k b a = scale k (-1) (mul k a b).
Proof.
  intros ha hb h.
  assert (hp : re k (mul k a b) = 0).
  { rewrite <- dot_one_r, adjoint_l, mul_one_r, (imaginary_conj k a ha),
      dot_scale_r, h. ring. }
  pose proof (imaginary_conj k (mul k a b) hp) as e.
  rewrite conj_mul, (imaginary_conj k a ha), (imaginary_conj k b hb),
    mul_scale_l, mul_scale_r in e.
  rewrite <- e. vec.
Qed.

Definition turn k (e : R) (p q r s : cd k) : cd (S k) :=
  (add k p (scale k e s), add k q (scale k (-e) r)).

Theorem split k (p q r s u v w z : cd k) e :
    e = 1 \/ e = -1 ->
    re k p = 0 -> re k q = 0 -> re k r = 0 -> re k s = 0 ->
    re k u = 0 -> re k v = 0 -> re k w = 0 -> re k z = 0 ->
    dot k z p = 0 -> dot k w q = 0 -> dot k w s = 0 -> dot k z r = 0 ->
    mul (S (S k)) ((p,q),(r,s)) ((u,v),(w,z)) = zero (S (S k)) ->
    mul (S k) (turn k e p q r s) (turn k e u v w z) = zero (S k).
Proof.
  intros he hp hq hr hs hu hv hw hz hpz hqw hsw hrz h.
  cbn [turn mul conjugate scale add fst snd zero] in h |- *.
  injection h as a b c d.
  revert a b c d.
  repeat first [rewrite conj_add | rewrite conj_scale |
    rewrite mul_add_l | rewrite mul_add_r | rewrite mul_scale_l | rewrite mul_scale_r |
    rewrite imaginary_conj by assumption | rewrite (anti k p z hp hz hpz) |
    rewrite (anti k q w hq hw hqw) | rewrite (anti k s w hs hw hsw) |
    rewrite (anti k r z hr hz hrz)].
  intros a b c d.
  f_equal; apply ext; intros i _;
    apply (f_equal (fun x => coord k x i)) in a,b,c,d;
    cbn beta in a,b,c,d; autorewrite with coord in a,b,c,d |- *;
    destruct he as [he|he]; subst e; lra.
Qed.

(** A nonzero parent forces the first coordinates of both halves
    of its kernel vector to be pure. Only six scalar cuts remain. *)
Theorem six_cuts k (p q r s u v w z : cd k) :
    ((p,q),(r,s)) <> zero (S (S k)) ->
    re k p = 0 -> re k q = 0 -> re k r = 0 -> re k s = 0 ->
    mul (S (S k)) ((p,q),(r,s)) ((u,v),(w,z)) = zero (S (S k)) ->
    re k v = 0 -> re k z = 0 ->
    dot k z p = 0 -> dot k w q = 0 -> dot k w s = 0 -> dot k z r = 0 ->
    forall e, e = 1 \/ e = -1 ->
      mul (S k) (turn k e p q r s) (turn k e u v w z) = zero (S k).
Proof.
  intros ne hp hq hr hs h hv hz hpz hqw hsw hrz e he.
  destruct (annihilator_orthogonal (S k) _ _ ne h) as [hu hw].
  rewrite dot_one_r in hu. rewrite dot_i_unit in hw.
  exact (split k p q r s u v w z e he hp hq hr hs hu hv hw hz hpz hqw hsw hrz h).
Qed.

Theorem turn_injective k (u v w z : cd k) :
    turn k 1 u v w z = zero (S k) ->
    turn k (-1) u v w z = zero (S k) ->
    ((u,v),(w,z)) = zero (S (S k)).
Proof.
  unfold turn. cbn [zero]. intros a b. injection a as a c. injection b as b d.
  enough (u = zero k /\ v = zero k /\ w = zero k /\ z = zero k) as [-> [-> [-> ->]]] by reflexivity.
  repeat split; apply ext; intros i _;
    apply (f_equal (fun x => coord k x i)) in a,b,c,d;
    cbn beta in a,b,c,d; autorewrite with coord in a,b,c,d |- *; lra.
Qed.

Theorem rank_gap (n d parent left right : nat) :
    (parent + 16 + 4*n = 2*d)%nat ->
    (left + 12 + 4*n <= d)%nat ->
    (right + 12 + 4*n <= d)%nat ->
    (left + right + 6 < parent)%nat.
Proof. lia. Qed.

(** A separating family of m dot products embeds the kernel in R^m.
    The minimum size expresses nullity in dual form. *)
Definition separates k (a : cd k) (tests : list (cd k)) :=
  forall x, mul k a x = zero k ->
    (forall t, In t tests -> dot k x t = 0) -> x = zero k.

Definition pull k (e : R) (t : cd (S k)) : cd (S (S k)) :=
  (t, (scale k (-e) (snd t), scale k e (fst t))).

Lemma pull_dot k e u v w z t :
    dot (S (S k)) ((u,v),(w,z)) (pull k e t) =
    dot (S k) (turn k e u v w z) t.
Proof.
  unfold pull, turn. cbn [dot fst snd].
  rewrite !dot_add_l, !dot_scale_l, !dot_scale_r. ring.
Qed.

Definition cuts k (p q r s : cd k) : list (cd (S (S k))) :=
  let o := zero k in
  [((o,one k),(o,o)); ((o,o),(o,one k));
   ((o,o),(o,p)); ((o,o),(q,o)); ((o,o),(s,o)); ((o,o),(o,r))].

Theorem combine_tests k (p q r s : cd k) l h :
    ((p,q),(r,s)) <> zero (S (S k)) ->
    re k p = 0 -> re k q = 0 -> re k r = 0 -> re k s = 0 ->
    separates (S k) (turn k 1 p q r s) l ->
    separates (S k) (turn k (-1) p q r s) h ->
    separates (S (S k)) ((p,q),(r,s))
      (cuts k p q r s ++ map (pull k 1) l ++ map (pull k (-1)) h).
Proof.
  intros ne hp hq hr hs hl hh [[u v] [w z]] hx ht.
  assert (hc : forall t, In t (cuts k p q r s) ->
    dot (S (S k)) ((u,v),(w,z)) t = 0).
  { intros t hi. apply ht, in_or_app. left. exact hi. }
  assert (both : forall e, e = 1 \/ e = -1 ->
      mul (S k) (turn k e p q r s) (turn k e u v w z) = zero (S k)).
  { apply (six_cuts k p q r s u v w z ne hp hq hr hs hx);
    unfold cuts in hc; cbn [In] in hc;
    repeat match type of hc with
    | forall t, ?a = t \/ _ -> _ =>
      let ha := fresh "cut" in
      pose proof (hc a (or_introl eq_refl)) as ha;
      cbn [dot fst snd] in ha;
      rewrite !dot_zero_r, ?dot_one_r in ha;
      let rest := constr:(fun t h => hc t (or_intror h)) in
      let hr' := fresh in pose proof rest as hr'; clear hc; rename hr' into hc
    end; lra. }
  apply turn_injective.
  - apply hl. apply both. now left.
    intros t hi. rewrite <- pull_dot. apply ht, in_or_app. right.
    apply in_or_app. left. now apply in_map.
  - apply hh. apply both. now right.
    intros t hi. rewrite <- pull_dot. apply ht, in_or_app. right.
    apply in_or_app. right. now apply in_map.
Qed.

Theorem maximal_turn k (p q r s : cd k) (parent child : nat) :
    ((p,q),(r,s)) <> zero (S (S k)) ->
    re k p = 0 -> re k q = 0 -> re k r = 0 -> re k s = 0 ->
    (forall l, separates (S (S k)) ((p,q),(r,s)) l -> (parent <= length l)%nat) ->
    (forall a, a <> zero (S k) ->
      exists l, separates (S k) a l /\ (length l <= child)%nat) ->
    (child + child + 6 < parent)%nat ->
    exists e, (e = 1 \/ e = -1) /\ (r,s) = (scale k e q, scale k (-e) p).
Proof.
  intros ne hp hq hr hs lower upper gap.
  assert (hz : exists e, (e = 1 \/ e = -1) /\ turn k e p q r s = zero (S k)).
  { destruct (classic (turn k 1 p q r s = zero (S k))) as [a|a].
    - exists 1. auto.
    - destruct (classic (turn k (-1) p q r s = zero (S k))) as [b|b].
      + exists (-1). auto.
      + destruct (upper _ a) as [l [hl ll]], (upper _ b) as [h [hh lh]].
        specialize (lower _ (combine_tests k p q r s l h ne hp hq hr hs hl hh)).
        rewrite !length_app, !length_map in lower. cbn [cuts length] in lower. lia. }
  destruct hz as [e [he h]]. exists e. split; [exact he|].
  unfold turn in h. cbn [zero] in h. injection h as a b.
  f_equal; apply ext; intros i _;
    apply (f_equal (fun x => coord k x i)) in a,b;
    cbn beta in a,b; autorewrite with coord in a,b |- *;
    destruct he as [he|he]; subst e; lra.
Qed.

(** The imaginary coordinates distinguish pure vectors. *)
Fixpoint imaginary_tests k : list (cd k) :=
  match k as n return list (cd n) with
  | O => []
  | S j =>
    map (fun t => (t, zero j)) (imaginary_tests j) ++
    map (fun t => (zero j, t)) (one j :: imaginary_tests j)
  end.

Lemma imaginary_count k :
    (length (imaginary_tests k) + 1 = 2^k)%nat.
Proof.
  induction k as [|j ih]; [reflexivity|].
  cbn [imaginary_tests]. rewrite length_app, !length_map.
  cbn [length Nat.pow]. lia.
Qed.

Lemma imaginary_detect k : forall x, re k x = 0 ->
    (forall t, In t (imaginary_tests k) -> dot k x t = 0) -> x = zero k.
Proof.
  induction k as [|j ih]; [intros x h _; exact h|].
  intros [x y] hx ht.
  assert (right : forall t, In t (one j :: imaginary_tests j) -> dot j y t = 0).
  { intros t hi. specialize (ht (zero j,t)).
    assert (h : In (zero j,t) (imaginary_tests (S j))).
    { cbn [imaginary_tests]. apply in_or_app. right.
      exact (in_map (fun a => (zero j,a)) _ t hi). }
    specialize (ht h). cbn [dot fst snd] in ht. rewrite dot_zero_r in ht. lra. }
  cbn [zero]. f_equal.
  - apply ih; [exact hx|]. intros t hi.
    specialize (ht (t,zero j)).
    assert (h : In (t,zero j) (imaginary_tests (S j))).
    { cbn [imaginary_tests]. apply in_or_app. left.
      exact (in_map (fun a => (a,zero j)) _ t hi). }
    specialize (ht h). cbn [dot fst snd] in ht. rewrite dot_zero_r in ht. lra.
  - apply ih.
    + rewrite <- dot_one_r. apply right. now left.
    + intros t hi. apply right. now right.
Qed.

Theorem common_vector k (a b : cd k) :
    (a,b) <> zero (S k) ->
    (forall l, separates (S k) (a,b) l -> (2^k <= length l)%nat) ->
    exists u, u <> zero k /\ mul k a u = zero k /\ mul k b u = zero k.
Proof.
  intros ne lower.
  apply NNPP. intro absent.
  pose (tests := map (fun t => (zero k,t)) (imaginary_tests k)).
  assert (hs : separates (S k) (a,b) tests).
  { intros [x y] h ht.
    destruct (annihilator_orthogonal k _ _ ne h) as [_ hy].
    rewrite dot_i_unit in hy.
    assert (yz : y = zero k).
    { apply imaginary_detect; [exact hy|]. intros t hi.
      specialize (ht _ (in_map (fun a => (zero k,a)) _ t hi)).
      cbn [dot fst snd] in ht. rewrite dot_zero_r in ht. lra. }
    subst y. cbn [mul fst snd zero] in h.
    rewrite conj_zero, mul_zero_l, scale_zero, mul_zero_l in h.
    injection h as ha hb.
    replace (add k (mul k a x) (zero k)) with (mul k a x) in ha by vec.
    replace (add k (zero k) (mul k b (conjugate k x))) with
      (mul k b (conjugate k x)) in hb by vec.
    pose proof (conj_right_zero k _ _ hb) as eb. rewrite conj_conj in eb.
    destruct (classic (x = zero k)) as [->|nx]; [reflexivity|].
    exfalso. apply absent. exists x. auto. }
  specialize (lower tests hs). unfold tests in lower.
  rewrite length_map in lower. pose proof (imaginary_count k). lia.
Qed.

Theorem large_turn k (p q r s : cd k) (parent child : nat) :
    ((p,q),(r,s)) <> zero (S (S k)) ->
    (forall l, separates (S (S k)) ((p,q),(r,s)) l -> (parent <= length l)%nat) ->
    (forall a, a <> zero (S k) ->
      exists l, separates (S k) a l /\ (length l <= child)%nat) ->
    (2^(S k) <= parent)%nat -> (child + child + 6 < parent)%nat ->
    exists e, (e = 1 \/ e = -1) /\ (r,s) = (scale k e q, scale k (-e) p).
Proof.
  intros ne lower upper big gap.
  destruct (common_vector (S k) (p,q) (r,s) ne
    (fun l h => Nat.le_trans _ _ _ big (lower l h))) as [u [nu [a b]]].
  destruct (lemma_9_5 k _ _ a nu) as [hp hq].
  destruct (lemma_9_5 k _ _ b nu) as [hr hs].
  rewrite dot_one_r in hp, hr. rewrite dot_i_unit in hq, hs.
  exact (maximal_turn k p q r s parent child ne hp hq hr hs lower upper gap).
Qed.

Lemma level_size n : (16 + 4*n <= 2^(n+4))%nat.
Proof.
  induction n as [|n ih]; [cbn; lia|].
  replace (S n + 4)%nat with (S (n+4)) by lia.
  rewrite Nat.pow_succ_r by lia. lia.
Qed.

Theorem tower_turn n (p q r s : cd (n+3)) :
    ((p,q),(r,s)) <> zero (S (S (n+3))) ->
    (forall l, separates (S (S (n+3))) ((p,q),(r,s)) l ->
      (2*2^(n+4) <= length l + 16 + 4*n)%nat) ->
    (forall a, a <> zero (S (n+3)) ->
      exists l, separates (S (n+3)) a l /\ (length l + 12 + 4*n <= 2^(n+4))%nat) ->
    exists e, (e = 1 \/ e = -1) /\
      (r,s) = (scale (n+3) e q, scale (n+3) (-e) p).
Proof.
  intros ne lower upper. pose proof (level_size n).
  apply (large_turn (n+3) p q r s (2*2^(n+4)-16-4*n)%nat (2^(n+4)-12-4*n)%nat ne).
  - intros l hl. specialize (lower l hl). lia.
  - intros a ha. destruct (upper a ha) as [l [hl len]]. exists l. split; [exact hl|lia].
  - replace (S (n+3)) with (n+4)%nat by lia. lia.
  - lia.
Qed.
