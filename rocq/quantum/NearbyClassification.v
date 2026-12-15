(** Common-kernel classification and the topology of unit maximizers. *)
From Stdlib Require Import Reals List Lia Lra Classical.
Require Import CdTowerReal CdAnnihilatorSymmetryReal GramTurn NearbyFrames NearbyAxis
  NearbyRotation KernelTests FrameKernel KernelParity TowerNullity MaximalRank.
Open Scope R_scope.

Theorem level_five_nullity (w a b : cd 4) :
  w <> zero 4 -> mul 4 a w = zero 4 -> mul 4 b w = zero 4 ->
  (a,b) <> zero 5 ->
  ((b = rotate 3 a \/ b = scale 4 (-1) (rotate 3 a)) /\ nullity 5 (a,b) 16) \/
  (b <> rotate 3 a /\ b <> scale 4 (-1) (rotate 3 a) /\
    dot 4 a a = dot 4 b b /\ dot 4 a b = 0 /\ nullity 5 (a,b) 12) \/
  (~ (dot 4 a a = dot 4 b b /\ dot 4 a b = 0) /\ nullity 5 (a,b) 8).
Proof.
  intros hw ha hb ne.
  pose proof (kernel_swap _ _ _ ha) as u. pose proof (kernel_swap _ _ _ hb) as v.
  destruct (classic (b = rotate 3 a \/ b = scale 4 (-1) (rotate 3 a))) as [sign|ns].
  - left. split; [exact sign|].
    apply (proj2 (maximal_step 0 a b ne)).
    assert (na : a <> zero 4).
    { intro z. subst a. apply ne.
      assert (r : rotate 3 (zero 4) = zero 4).
      { change ((zero 3, scale 3 (-1) (zero 3)) = (zero 3,zero 3)). now rewrite scale_zero. }
      rewrite r, scale_zero in sign. destruct sign as [->| ->]; reflexivity. }
    exact (conj na (conj (sedenion_four a w na hw ha) sign)).
  - right. destruct (classic (dot 4 a a = dot 4 b b /\ dot 4 a b = 0)) as [[n g]|un].
    + left. assert (p : b <> rotate 3 a) by tauto.
      assert (q : b <> scale 4 (-1) (rotate 3 a)) by tauto.
      exact (conj p (conj q (conj n (conj g (balanced_twelve w a b hw u v ne n g p q))))).
    + right. exact (conj un (unbalanced_eight w a b hw u v ne un)).
Qed.

Definition locus m (x : cd (S (m+3))) :=
  dot (S (m+3)) x x = 1 /\ nullity (S (m+3)) x (top m).

Lemma rotate_scale k c x :
  rotate k (scale (S k) c x) = scale (S k) c (rotate k x).
Proof.
  destruct x as [p q]. cbn [rotate scale fst snd].
  apply (f_equal2 (@pair (cd k) (cd k))); cbn [fst snd]; vec.
Qed.

Lemma branch_halves k s x :
  snd (branch k s x) = rotate k (fst (branch k s x)) \/
  snd (branch k s x) = scale (S k) (-1) (rotate k (fst (branch k s x))).
Proof.
  unfold branch. cbn [fst snd]. rewrite rotate_scale.
  destruct s; [now left|right]. apply (ext (S k)). intros i _. autorewrite with coord. ring.
Qed.

Lemma branch_recover k (a b : cd (S k)) :
  b = rotate k a \/ b = scale (S k) (-1) (rotate k a) ->
  exists s, branch k s (scale (S k) (2*halfRoot) a) = (a,b).
Proof.
  assert (h : scale (S k) halfRoot (scale (S k) (2*halfRoot) a) = a).
  { apply ext. intros i _. autorewrite with coord.
    pose proof (Rmult_eq_compat_r (coord (S k) a i) _ _ halfRoot_sq). lra. }
  intros [->| ->].
  - exists true. unfold branch. rewrite h, <- rotate_scale,h. reflexivity.
  - exists false. unfold branch. rewrite h.
    apply (f_equal2 (@pair (cd (S k)) (cd (S k)))); [reflexivity|].
    rewrite rotate_scale. apply ext. intros i _. autorewrite with coord.
    pose proof (Rmult_eq_compat_r (coord (S k) (rotate k a) i) _ _ halfRoot_sq). lra.
Qed.

Lemma branch_locus m s x :
  locus (S m) (branch (m+3) s x) <-> locus m x.
Proof.
  assert (h : halfRoot <> 0) by (pose proof halfRoot_sq; nra).
  unfold locus. cbn [Nat.add]. rewrite branch_dot, Bool.eqb_reflx.
  set (k := (m+3)%nat) in *.
  destruct (classic (dot (S k) x x = 1)) as [n|n]; [|tauto].
  assert (ne : branch k s x <> zero (S (S k))).
  { intro e. pose proof (branch_dot k s s x x) as u.
    rewrite e, dot_zero_l, Bool.eqb_reflx,n in u. lra. }
  assert (f : scale (S k) halfRoot x <> zero (S k)).
  { intro e. apply h. apply (scale_zero_factor _ _ _ e).
    intro z. rewrite z,dot_zero_l in n. lra. }
  pose proof (branch_halves k s x) as sign.
  unfold branch in ne,sign |- *. cbn [fst snd] in sign.
  unfold k in *. rewrite (maximal_step m _ _ ne), (scale_nullity (S (m+3)) halfRoot x _ h). tauto.
Qed.

Theorem maximal_image m : forall x, image m x <-> locus m x.
Proof.
  induction m as [|m ih]; [exact frame_base|].
  intro z. split.
  - intros [[s t] [x [f <-]]]. apply branch_locus, ih.
    exists t,x. auto.
  - destruct z as [a b]. intro h.
    assert (ne : (a,b) <> zero (S (S (m+3)))).
    { intro e. destruct h as [n _]. cbn [Nat.add] in n.
      change (dot (S (S (m+3))) (a,b) (a,b) = 1) in n.
      rewrite e,dot_zero_l in n. lra. }
    destruct (proj1 (maximal_step m a b ne) (proj2 h)) as [_ [_ sign]].
    destruct (branch_recover _ a b sign) as [s e].
    assert (j : locus (S m) (branch (m+3) s (scale _ (2*halfRoot) a))).
    { exact (eq_ind _ (locus (S m)) h _ (eq_sym e)). }
    destruct (proj2 (ih _) (proj1 (branch_locus m s _) j)) as [t [x [f u]]].
    exists (s,t),x. split; [exact f|]. cbn [encode fst snd]. now rewrite u.
Qed.

Fixpoint labels m : list (signs m) :=
  match m as n return list (signs n) with
  | O => tt :: nil
  | S n => map (pair false) (labels n) ++ map (pair true) (labels n)
  end.

Lemma prefix_nodup m b (l : list (signs m)) :
  NoDup l -> NoDup (map (pair (b : bool)) l).
Proof.
  intro d. induction d as [|x l h _ ih]; cbn [map]; constructor; [|exact ih].
  intro i. apply in_map_iff in i. destruct i as [y [e f]]. injection e as ->. contradiction.
Qed.

Lemma signs_count m : length (labels m) = (2^m)%nat /\
  NoDup (labels m) /\ forall s, In s (labels m).
Proof.
  induction m as [|m [c [d p]]].
  - split; [reflexivity|]. split; [constructor; [auto|constructor]|].
    intros []. now left.
  - cbn [labels]. split.
    + rewrite length_app, !length_map,c. cbn [Nat.pow]. lia.
    + split.
      * apply NoDup_app. repeat split.
        -- now apply prefix_nodup.
        -- now apply prefix_nodup.
        -- intros z i j. apply in_map_iff in i,j.
           destruct i as [x [<- _]], j as [y [e _]]. discriminate.
      * intros [s t]. apply in_or_app. destruct s; [right|left]; now apply in_map.
Qed.

Definition locus_open m (U : cd (S (m+3)) -> Prop) :=
  forall z, locus m z -> U z ->
    exists r, 0 < r /\ forall w, locus m w -> dist2 (S (m+3)) z w < r -> U w.

(** The preimage criterion for a homeomorphism onto the maximal locus.
    Squared radii give the Euclidean subspace topology. *)
Theorem maximal_topology m :
  (forall z, locus m z <-> exists s x, frame x /\ encode m s x = z) /\
  (forall s t x y, frame x -> frame y -> encode m s x = encode m t y -> s = t /\ x = y) /\
  (forall U, locus_open m U <-> sheets_open m U) /\
  length (labels m) = (2^m)%nat /\ NoDup (labels m) /\ forall s, In s (labels m).
Proof.
  split; [intro z; symmetry; apply maximal_image|].
  split; [exact (encode_injective m)|].
  split; [|apply signs_count].
  intro U. rewrite <- frame_open_iff. unfold locus_open, image_open.
  split; intros h z p u.
  - destruct (h z (proj1 (maximal_image m z) p) u) as [r [e f]].
    exists r. split; [exact e|]. intros w q. apply f. now apply maximal_image.
  - destruct (h z (proj2 (maximal_image m z) p) u) as [r [e f]].
    exists r. split; [exact e|]. intros w q. apply f. now apply maximal_image.
Qed.
