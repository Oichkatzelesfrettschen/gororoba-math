(** Rational circle coordinates rotate both members of a frame at once.
    The discrete labels classify connected components of the maximal locus. *)
From Stdlib Require Import Reals Lra Lia Classical List.
Require Import CdTowerReal CdAnnihilatorSymmetryReal GramTurn KernelTests
  NearbyFrames FrameKernel NearbyClassification.
Import ListNotations.
Open Scope R_scope.

Lemma perpendicular (l : list (cd 3)) (h : (length l < 8)%nat) :
    exists x, dot 3 x x = 1 /\ forall y, In y l -> dot 3 x y = 0.
Proof.
  assert (e : exists x, x <> zero 3 /\ forall y, In y l -> dot 3 x y = 0).
  { apply NNPP. intro n. apply (Nat.lt_irrefl 8).
    refine (Nat.le_lt_trans _ _ _ (proj2 (full_rank 3) l _) h).
    intros x _ p. apply NNPP. intro ne. apply n. exists x. auto. }
  destruct e as [x [ne z]].
  assert (p : 0 < dot 3 x x).
  { pose proof (dot_self_nonneg 3 x). destruct (Req_dec (dot 3 x x) 0); [|lra].
    now apply dot_self_zero in H0. }
  exists (scale 3 (/ sqrt (dot 3 x x)) x). split.
  - rewrite dot_scale_l, dot_scale_r.
    pose proof (sqrt_lt_R0 _ p). pose proof (sqrt_sqrt _ (Rlt_le _ _ p)).
    field_simplify; [replace (sqrt (dot 3 x x)^2) with (dot 3 x x) by nra; field; lra|lra].
  - intros y i. rewrite dot_scale_l, (z y i). ring.
Qed.

Definition cosine t := (1-t*t)/(1+t*t).
Definition sine t := (2*t)/(1+t*t).
Definition arc k t x y := add k (scale k (cosine t) x) (scale k (sine t) y).

Lemma circle t : cosine t * cosine t + sine t * sine t = 1.
Proof. unfold cosine,sine. field; nra. Qed.

Lemma arc_dot k t u x y z w :
  dot k x w = 0 -> dot k y z = 0 -> dot k x z = dot k y w ->
  dot k (arc k t x y) (arc k u z w) =
    (cosine t * cosine u + sine t * sine u) * dot k x z.
Proof.
  intros e f h. unfold arc. rewrite !dot_add_l,!dot_add_r,!dot_scale_l,!dot_scale_r,e,f,h.
  ring.
Qed.

Definition transverse (p q : cd 4) :=
  dot 3 (fst p) (fst q) = 0 /\ dot 3 (fst p) (snd q) = 0 /\
  dot 3 (snd p) (fst q) = 0 /\ dot 3 (snd p) (snd q) = 0.

Lemma common_frame (p q : cd 4) :
  exists r, frame r /\ transverse p r /\ transverse q r.
Proof.
  destruct (perpendicular [one 3; fst p; snd p; fst q; snd q] ltac:(simpl;lia))
    as [x [u h]].
  destruct (perpendicular [one 3; fst p; snd p; fst q; snd q;x] ltac:(simpl;lia))
    as [y [v g]].
  exists (x,y). unfold frame,transverse. cbn [fst snd].
  rewrite <- !dot_one_r. repeat split; try assumption;
    first [apply h; simpl; tauto | apply g; simpl; tauto |
      rewrite dot_comm; first [apply g | apply h]; simpl; tauto].
Qed.

Lemma arc_frame p q t : frame p -> frame q -> transverse p q -> frame (arc 4 t p q).
Proof.
  destruct p as [x y], q as [z w].
  change (frame (x,y) -> frame (z,w) -> transverse (x,y) (z,w) ->
    frame (arc 3 t x z,arc 3 t y w)).
  unfold frame,transverse. cbn [fst snd].
  intros [a [b [c [d e]]]] [f [g [i [j k]]]] [r [s [u v]]].
  rewrite (arc_dot _ _ _ x z x z r), (arc_dot _ _ _ y w y w v),
    (arc_dot _ _ _ x z y w s),circle,c,d,e by (first [lra|rewrite dot_comm; lra]).
  unfold arc. rewrite <- !dot_one_r,!dot_add_l,!dot_scale_l,!dot_one_r. repeat split; nra.
Qed.

Lemma arc_distance p q t u : frame p -> frame q -> transverse p q ->
  dist2 4 (arc 4 t p q) (arc 4 u p q) <= 8 * (t-u)^2.
Proof.
  intros f g h. unfold dist2.
  rewrite (frame_norm _ (arc_frame _ _ t f g h)), (frame_norm _ (arc_frame _ _ u f g h)).
  assert (z : dot 4 p q = 0).
  { change (dot 3 (fst p) (fst q) + dot 3 (snd p) (snd q) = 0).
    destruct h as [a [_ [_ b]]]. lra. }
  rewrite (arc_dot _ _ _ p q p q z), (frame_norm p f)
    by (rewrite ?(dot_comm 4 q p), ?(frame_norm p f), ?(frame_norm q g); auto).
  replace (2 + 2 - 2 * ((cosine t * cosine u + sine t * sine u) * 2))
    with (8*(t-u)^2/((1+t*t)*(1+u*u))) by (unfold cosine,sine; field; nra).
  assert (d : 1 <= (1+t*t)*(1+u*u)) by nra.
  unfold Rdiv. apply Rmult_le_reg_r with (r := (1+t*t)*(1+u*u)); [lra|].
  rewrite Rmult_assoc, Rinv_l by lra.
  apply Rmult_le_compat_l; [apply Rmult_le_pos; [lra|apply pow2_ge_0]|exact d].
Qed.

Definition interval_open (P : R -> Prop) :=
  forall t, 0 <= t <= 1 -> P t ->
    exists r, 0 < r /\ forall u, 0 <= u <= 1 -> (t-u)^2 < r -> P u.

Lemma interval_connected P : interval_open P -> interval_open (fun t => ~P t) -> P 0 -> P 1.
Proof.
  intros o n p. set (E := fun x => 0 <= x <= 1 /\ P x).
  assert (z : E 0) by (split; [lra|assumption]).
  assert (b : bound E) by (exists 1; intros x [[_ e] _]; exact e).
  destruct (completeness E b (ex_intro _ 0 z)) as [s [up least]].
  assert (i : 0 <= s <= 1) by (split; [exact (up 0 z)|apply least; intros x [[_ e] _]; exact e]).
  assert (ps : P s).
  { apply NNPP. intro m. destruct (n s i m) as [r [hr a]].
    pose proof (sqrt_lt_R0 _ hr). pose proof (sqrt_sqrt _ (Rlt_le _ _ hr)).
    assert (l : s <= s - sqrt r / 2).
    { apply least. intros x e. specialize (up x e). destruct e as [ix px].
      destruct (Rle_dec x (s - sqrt r / 2)); [assumption|].
      exfalso. exact (a x ix ltac:(nra) px). }
    lra. }
  destruct (Req_dec s 1); [now subst|].
  destruct (o s i ps) as [r [hr a]].
  pose proof (sqrt_lt_R0 _ hr). pose proof (sqrt_sqrt _ (Rlt_le _ _ hr)).
  set (x := Rmin 1 (s + sqrt r / 2)).
  assert (ix : s < x /\ x <= 1 /\ x <= s + sqrt r / 2) by (unfold x,Rmin; destruct Rle_dec; lra).
  assert (ex : E x) by (split; [lra|apply a; [lra|nra]]).
  specialize (up x ex). lra.
Qed.

Definition relatively_open k (S U : cd k -> Prop) :=
  forall x, S x -> U x -> exists r, 0 < r /\
    forall y, S y -> dist2 k x y < r -> U y.

Definition connected k (S : cd k -> Prop) :=
  forall U, relatively_open k S U -> relatively_open k S (fun x => ~U x) ->
    forall x y, S x -> S y -> U x -> U y.

Lemma arc_open p q U : frame p -> frame q -> transverse p q ->
  relatively_open 4 frame U -> interval_open (fun t => U (arc 4 t p q)).
Proof.
  intros f g h o t _ e.
  destruct (o _ (arc_frame _ _ t f g h) e) as [r [pos b]].
  exists (r/8). split; [lra|]. intros u _ d. apply b.
  - now apply arc_frame.
  - pose proof (arc_distance p q t u f g h). lra.
Qed.

Lemma arc_transfer p q U : frame p -> frame q -> transverse p q ->
  relatively_open 4 frame U -> relatively_open 4 frame (fun x => ~U x) ->
  U p -> U q.
Proof.
  intros f g h o n u.
  assert (a : arc 4 0 p q = p).
  { unfold arc,cosine,sine. apply ext. intros i _. autorewrite with coord. field. }
  assert (b : arc 4 1 p q = q).
  { unfold arc,cosine,sine. apply ext. intros i _. autorewrite with coord. field. }
  rewrite <- b. apply (interval_connected _ (arc_open _ _ _ f g h o)
    (arc_open _ _ _ f g h n)). now rewrite a.
Qed.

Theorem frames_connected : connected 4 frame.
Proof.
  intros U o n p q f g u.
  destruct (common_frame p q) as [r [v [a b]]].
  apply (arc_transfer p r U f v a o n) in u.
  apply (arc_transfer r q U v g); [|exact o|exact n|exact u].
  unfold transverse in *. rewrite !(dot_comm 3 (fst r)), !(dot_comm 3 (snd r)). tauto.
Qed.

Definition sheet m (s : signs m) z := exists x, frame x /\ encode m s x = z.

Lemma pull_open m s U : relatively_open _ (sheet m s) U ->
    relatively_open 4 frame (fun x => U (encode m s x)).
Proof.
  intros o x f e. destruct (o _ (ex_intro _ x (conj f eq_refl)) e) as [r [p b]].
  exists (2*r). split; [lra|]. intros y g d. apply b; [exists y; auto|].
  unfold dist2 in *. rewrite !same_dot. lra.
Qed.

Theorem sheet_connected m s : connected _ (sheet m s).
Proof.
  intros U o n x y [p [f <-]] [q [g <-]].
  exact (frames_connected _ (pull_open _ _ _ o) (pull_open _ _ _ n) p q f g).
Qed.

Lemma sheet_label m s t x : frame x -> (sheet m s (encode m t x) <-> s = t).
Proof.
  intro f. split.
  - intros [y [g e]]. exact (proj1 (encode_injective _ _ _ _ _ g f e)).
  - intro e. subst. exists x. auto.
Qed.

Lemma sheet_clopen m s : locus_open m (sheet m s) /\
    locus_open m (fun z => ~ sheet m s z).
Proof.
  pose proof (proj1 (proj2 (proj2 (maximal_topology m)))) as o.
  rewrite !o. split; intros t x f h; exists 1; split; try lra;
    intros y g _; rewrite (sheet_label _ _ _ x f) in h;
    rewrite (sheet_label _ _ _ y g); assumption.
Qed.

Definition component m (P : cd (S (m+3)) -> Prop) :=
  (exists x, P x) /\ (forall x, P x -> locus m x) /\ connected _ P /\
  forall Q : cd (S (m+3)) -> Prop, (forall x, Q x -> locus m x) -> connected _ Q ->
    (forall x, P x -> Q x) -> forall x, Q x -> P x.

Lemma contained m (P : cd (S (m+3)) -> Prop) U : (forall x, P x -> locus m x) -> locus_open m U ->
  relatively_open _ P U.
Proof.
  intros i o x p u. destruct (o x (i x p) u) as [r [e b]].
  exists r. split; [exact e|]. intros y q. exact (b y (i y q)).
Qed.

Lemma frame_exists : exists x, frame x.
Proof. destruct (common_frame (zero 4) (zero 4)) as [x [e _]]. now exists x. Qed.

Theorem sheet_component m s : component m (sheet m s).
Proof.
  split.
  - destruct frame_exists as [x f]. exists (encode m s x), x. auto.
  - split.
    + intros x [p [f e]]. apply maximal_image. exists s,p. auto.
    + split; [apply sheet_connected|]. intros Q i c j x q.
      destruct frame_exists as [p f].
      assert (u : sheet m s (encode m s p)) by (exists p; auto).
      destruct (sheet_clopen m s) as [o n].
      exact (c _ (contained _ _ _ i o) (contained _ _ _ i n) _ x (j _ u) q u).
Qed.

Theorem maximal_components m :
    (forall P, component m P <-> exists! s, forall z, P z <-> sheet m s z) /\
    length (labels m) = (2^m)%nat /\ NoDup (labels m) /\ forall s, In s (labels m).
Proof.
  split; [|apply signs_count]. intro P. split.
  - intros [[x p] [i [c b]]]. pose proof (i x p) as l.
    apply maximal_image in l. destruct l as [s [u [f e]]].
    assert (a : sheet m s x) by (exists u;auto).
    destruct (sheet_clopen m s) as [o n].
    assert (j : forall y, P y -> sheet m s y).
    { intros y h. exact (c _ (contained _ _ _ i o) (contained _ _ _ i n) x y p h a). }
    destruct (sheet_component m s) as [_ [k [g _]]].
    exists s. split.
    + intro y. split; [apply j|exact (b _ k g j y)].
    + intros t z. apply (z x) in p. rewrite <- e in p.
      exact (eq_sym (proj1 (sheet_label m t s u f) p)).
  - intros [s [e _]]. destruct (sheet_component m s) as [[x a] [i [c b]]].
    split; [exists x; now apply e|]. split; [intros y h; apply i; now apply e|].
    split.
    + intros U o n y z p q. refine (c U _ _ y z (proj1 (e y) p) (proj1 (e z) q)).
      all: intros v h u; apply e in h;
        first [destruct (o v h u) as [r [a1 a2]]|destruct (n v h u) as [r [a1 a2]]];
        exists r; split; [assumption|]; intros w t; apply a2; now apply e.
    + intros Q k g j y q. apply e. apply (b Q k g); [|exact q].
      intros z t. apply j. now apply e.
Qed.
