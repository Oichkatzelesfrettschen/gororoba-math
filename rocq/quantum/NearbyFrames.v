(** The real inner product detects every sign in a normalized double.
    The frame consists of two unit vectors in the imaginary octonions. *)
From Stdlib Require Import Reals Lra.
Require Import CdTowerReal.
Open Scope R_scope.

Definition frame (x : cd 4) :=
  re 3 (fst x) = 0 /\ re 3 (snd x) = 0 /\
  dot 3 (fst x) (fst x) = 1 /\ dot 3 (snd x) (snd x) = 1 /\
  dot 3 (fst x) (snd x) = 0.

Definition rotate k (x : cd (S k)) : cd (S k) :=
  (snd x, scale k (-1) (fst x)).

Lemma rotate_dot k x y :
  dot (S k) (rotate k x) (rotate k y) = dot (S k) x y.
Proof.
  cbn [rotate dot fst snd]. rewrite dot_scale_l, dot_scale_r. ring.
Qed.

Definition halfRoot := sqrt 2 / 2.

Lemma halfRoot_sq : halfRoot * halfRoot = / 2.
Proof.
  unfold halfRoot. pose proof (sqrt_sqrt 2 ltac:(lra)). nra.
Qed.

Definition branch k (b : bool) (x : cd (S k)) : cd (S (S k)) :=
  (scale _ halfRoot x, scale _ (if b then halfRoot else -halfRoot) (rotate k x)).

Lemma branch_dot k b c x y :
  dot (S (S k)) (branch k b x) (branch k c y) =
  if Bool.eqb b c then dot (S k) x y else 0.
Proof.
  change (dot (S k) (scale _ halfRoot x) (scale _ halfRoot y) +
    dot (S k) (scale _ (if b then halfRoot else -halfRoot) (rotate k x))
      (scale _ (if c then halfRoot else -halfRoot) (rotate k y)) = if Bool.eqb b c then dot (S k) x y else 0).
  rewrite !dot_scale_l, !dot_scale_r, rotate_dot.
  pose proof (Rmult_eq_compat_r (dot (S k) x y) _ _ halfRoot_sq).
  destruct b,c; cbn [Bool.eqb]; lra.
Qed.

Fixpoint signs (m : nat) : Type :=
  match m with O => unit | S n => (bool * signs n)%type end.

Lemma signs_eq m (s t : signs m) : {s = t} + {s <> t}.
Proof.
  induction m as [|n ih].
  - destruct s,t. now left.
  - destruct s as [a s], t as [b t].
    destruct (Bool.bool_dec a b), (ih s t); subst; [now left|..]; right; congruence.
Qed.

Fixpoint encode (m : nat) : signs m -> cd 4 -> cd (S (m+3)) :=
  match m as n return signs n -> cd 4 -> cd (S (n+3)) with
  | O => fun _ x => scale 4 halfRoot x
  | S n => fun s x => branch (n+3)%nat (fst s) (encode n (snd s) x)
  end.

Lemma same_dot m (s : signs m) x y :
  dot (S (m+3)) (encode m s x) (encode m s y) = dot 4 x y / 2.
Proof.
  induction m as [|n ih].
  - change (dot 4 (scale 4 halfRoot x) (scale 4 halfRoot y) = dot 4 x y / 2).
    rewrite dot_scale_l, dot_scale_r, <- Rmult_assoc, halfRoot_sq. lra.
  - cbn [Nat.add encode]. rewrite branch_dot, Bool.eqb_reflx. apply ih.
Qed.

Lemma distinct_dot m (s t : signs m) x y :
  s <> t -> dot (S (m+3)) (encode m s x) (encode m t y) = 0.
Proof.
  induction m as [|n ih].
  - destruct s,t. contradiction.
  - destruct s as [b s], t as [c t]. cbn [Nat.add encode fst snd].
    rewrite branch_dot. destruct b,c; cbn [Bool.eqb]; intros h; try reflexivity;
      apply ih; intro e; apply h; now subst.
Qed.

Definition dist2 k (x y : cd k) :=
  dot k x x + dot k y y - 2 * dot k x y.

Lemma dist2_zero k x y : dist2 k x y = 0 -> x = y.
Proof.
  unfold dist2. intro h.
  assert (e : add k x (scale k (-1) y) = zero k).
  { apply dot_self_zero. rewrite !dot_add_l, !dot_add_r, !dot_scale_l, !dot_scale_r,
      (dot_comm k y x). lra. }
  apply ext. intros i _. apply (f_equal (fun z => coord k z i)) in e.
  cbn beta in e. autorewrite with coord in e. lra.
Qed.

Lemma frame_norm x : frame x -> dot 4 x x = 2.
Proof.
  intros [_ [_ [a [b _]]]].
  change (dot 3 (fst x) (fst x) + dot 3 (snd x) (snd x) = 2). lra.
Qed.

Theorem frame_unit m s x : frame x ->
  dot (S (m+3)) (encode m s x) (encode m s x) = 1.
Proof. intro h. rewrite same_dot, (frame_norm x h). lra. Qed.

Theorem frame_distance m (s t : signs m) x y : frame x -> frame y ->
  (s = t /\ dist2 (S (m+3)) (encode m s x) (encode m t y) = dist2 4 x y / 2) \/
  (s <> t /\ dist2 (S (m+3)) (encode m s x) (encode m t y) = 2).
Proof.
  intros hx hy. destruct (signs_eq m s t) as [e|e].
  - subst. left. split; [reflexivity|]. unfold dist2. rewrite !same_dot. lra.
  - right. split; [assumption|]. unfold dist2.
    rewrite (frame_unit m s x hx), (frame_unit m t y hy), (distinct_dot m s t x y e). ring.
Qed.

Theorem encode_injective m s t x y : frame x -> frame y ->
  encode m s x = encode m t y -> s = t /\ x = y.
Proof.
  intros hx hy e.
  assert (h : dist2 (S (m+3)) (encode m s x) (encode m t y) = 0).
  { rewrite e. unfold dist2. ring. }
  destruct (frame_distance m s t x y hx hy) as [[a b]|[a b]]; [|lra].
  split; [exact a|]. apply dist2_zero. lra.
Qed.

(** Relative Euclidean openness uses positive squared radii. The discrete
    factor lets each frame neighborhood keep its own sign sequence. *)
Definition image m z :=
  exists s x, frame x /\ encode m s x = z.

Definition image_open m (U : cd (S (m+3)) -> Prop) :=
  forall z, image m z -> U z ->
    exists r, 0 < r /\ forall w, image m w -> dist2 (S (m+3)) z w < r -> U w.

Definition sheets_open m (U : cd (S (m+3)) -> Prop) :=
  forall s x, frame x -> U (encode m s x) ->
    exists r, 0 < r /\ forall y, frame y -> dist2 4 x y < r -> U (encode m s y).

Theorem frame_open_iff m U : image_open m U <-> sheets_open m U.
Proof.
  split.
  - intros h s x hx u.
    destruct (h _ (ex_intro _ s (ex_intro _ x (conj hx eq_refl))) u) as [r [hr a]].
    exists (2*r). split; [lra|]. intros y hy d.
    apply a; [exists s,y; auto|].
    unfold dist2 in *. rewrite !same_dot. lra.
  - intros h z [s [x [hx <-]]] u.
    destruct (h s x hx u) as [r [hr a]].
    exists (Rmin 2 (r/2)). split; [apply Rmin_pos; lra|].
    intros w [t [y [hy <-]]] d.
    pose proof (Rmin_l 2 (r/2)). pose proof (Rmin_r 2 (r/2)).
    destruct (frame_distance m s t x y hx hy) as [[e b]|[e b]]; [|lra].
    subst t. apply a; [assumption|lra].
Qed.
