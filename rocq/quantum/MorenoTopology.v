(** Normalized zero products and the pointwise topology on octonion automorphisms. *)
From Stdlib Require Import Reals Lra Lia Classical List.
Require Import CdTowerReal CdAnnihilatorSymmetryReal GramTurn KernelTests
  NearbyFrames NearbyAxis FrameKernel.
Open Scope R_scope.
Local Notation "'N' x" := (dot 3 x x) (at level 10).
Local Notation "a ** b" := (mul 3 a b) (at level 40, left associativity).
Local Notation "a '@' b" := (dot 3 a b) (at level 41).
Local Notation "a +: b" := (add 3 a b) (at level 50, left associativity).
Local Notation "'bar' a" := (conjugate 3 a) (at level 10).

Lemma test_dot x y : (forall z, x @ z = y @ z) -> x = y.
Proof.
  intro h. apply dist2_zero. unfold dist2. rewrite (h x),(h y),(dot_comm 3 y x). specialize (h y). lra.
Qed.

Lemma exchange u v x : u @ v = 0 ->
  (x ** u) ** bar v = scale 3 (-1) ((x ** v) ** bar u).
Proof.
  intro h. apply test_dot. intro z.
  rewrite dot_scale_l, !adjoint_r, !conj_conj.
  pose proof (oct_cross x v u z). rewrite h, !adjoint_r in H. lra.
Qed.

Lemma reverse_normal u c : re 3 c = 0 -> c @ u = 0 -> c ** u = bar u ** c.
Proof.
  intros r d. assert (p : re 3 (c ** u) = 0).
  { rewrite <- dot_one_r, adjoint_l, mul_one_r, (imaginary_conj _ _ r),
      dot_scale_r, dot_comm,d. ring. }
  pose proof (imaginary_conj _ _ p) as e.
  rewrite conj_mul, (imaginary_conj _ _ r), mul_scale_r in e.
  apply (f_equal (scale 3 (-1))) in e.
  replace (scale 3 (-1) (scale 3 (-1) (bar u ** c))) with (bar u ** c) in e by vec.
  rewrite e. vec.
Qed.

Record representation k (F : cd k -> cd 3) : Prop := {
  rep_plus : forall x y, F (add k x y) = F x +: F y;
  rep_times : forall x y, F (mul k x y) = F x ** F y;
  rep_scalar : forall r x, F (scale k r x) = scale 3 r (F x);
  rep_unit : F (one k) = one 3;
  rep_isometry : forall x y, F x @ F y = dot k x y
}.

Definition lift k (F : cd k -> cd 3) c (x : cd (S k)) :=
  F (fst x) +: F (snd x) ** c.

Section Doubling.
Variable k : nat.
Variable F : cd k -> cd 3.
Variable c : cd 3.
Hypothesis rep : representation k F.
Hypothesis fresh : forall x, c @ F x = 0.
Hypothesis norm : N c = 1.

Lemma preserves_bar x : bar (F x) = F (conjugate k x).
Proof.
  destruct rep as [p t s u i].
  rewrite !conj_split, p,!s,u, <- !dot_one_r, <- u,i. reflexivity.
Qed.

Lemma pure_new : re 3 c = 0.
Proof. rewrite <- dot_one_r, <- (rep_unit _ _ rep). apply fresh. Qed.

Lemma cross_zero x y : F x ** c @ F y = 0.
Proof.
  rewrite adjoint_l,preserves_bar, <- (rep_times _ _ rep). apply fresh.
Qed.

Lemma right_mixed x y : F x ** c ** F y = F (mul k x (conjugate k y)) ** c.
Proof.
  rewrite (rep_times _ _ rep), <- preserves_bar.
  pose proof (exchange c (bar (F y)) (F x)) as e.
  rewrite conj_conj, (imaginary_conj _ _ pure_new), mul_scale_r in e.
  rewrite e; [vec|rewrite preserves_bar; apply fresh].
Qed.

Lemma left_mixed x y : F x ** (F y ** c) = F (mul k y x) ** c.
Proof.
  assert (p : re 3 (F y ** c) = 0).
  { rewrite <- dot_one_r, <- (rep_unit _ _ rep). apply cross_zero. }
  pose proof (reverse_normal (F (conjugate k x)) _ p (cross_zero y _)) as e.
  rewrite preserves_bar,conj_conj,right_mixed,conj_conj in e. symmetry. exact e.
Qed.

Lemma high_product x y :
  F x ** c ** (F y ** c) = scale 3 (-1) (F (mul k (conjugate k y) x)).
Proof.
  assert (p : re 3 (F x ** c) = 0).
  { rewrite <- dot_one_r, <- (rep_unit _ _ rep). apply cross_zero. }
  assert (e : F x ** c ** c = scale 3 (-1) (F x)).
  { apply test_dot. intro z.
    rewrite (adjoint_r _ (F x ** c)), (imaginary_conj _ _ pure_new), mul_scale_r,
      dot_scale_r, dot_scale_l,oct_right,norm. ring. }
  apply test_dot. intro z.
  rewrite (rep_times _ _ rep), <- preserves_bar, dot_scale_l,adjoint_l,
    (imaginary_conj _ _ p),mul_scale_l,dot_scale_r, (adjoint_l 3 (bar (F y))),conj_conj.
  pose proof (oct_cross (F x ** c) c z (F y)) as t.
  rewrite cross_zero,e,dot_scale_l in t. rewrite (dot_comm _ (F y ** c)). lra.
Qed.

Lemma rep_zero : F (zero k) = zero 3.
Proof.
  apply dot_self_zero. rewrite (rep_isometry _ _ rep),dot_zero_l. reflexivity.
Qed.

Theorem double_rep : representation (S k) (lift k F c).
Proof.
  pose proof (rep_plus _ _ rep) as p. pose proof (rep_times _ _ rep) as t.
  pose proof (rep_scalar _ _ rep) as s. pose proof (rep_isometry _ _ rep) as i.
  constructor.
  - intros [x y] [z w].
    change (lift k F c (add k x z, add k y w) = lift k F c (x,y) +: lift k F c (z,w)).
    unfold lift. cbn [fst snd]. rewrite !p,mul_add_l. vec.
  - intros [x y] [z w].
    change (lift k F c (add k (mul k x z) (scale k (-1) (mul k (conjugate k w) y)),
      add k (mul k w x) (mul k y (conjugate k z))) = lift k F c (x,y) ** lift k F c (z,w)).
    unfold lift. cbn [fst snd].
    rewrite !p,s,mul_add_l, mul_add_l, !mul_add_r, high_product, left_mixed, right_mixed.
    rewrite !t. vec.
  - intros r [x y].
    change (lift k F c (scale k r x,scale k r y) = scale 3 r (lift k F c (x,y))).
    unfold lift. cbn [fst snd]. rewrite !s,mul_scale_l. vec.
  - change (F (one k) +: F (zero k) ** c = one 3). rewrite (rep_unit _ _ rep),rep_zero,mul_zero_l. vec.
  - intros [x y] [z w].
    change (lift k F c (x,y) @ lift k F c (z,w) = dot k x z + dot k y w).
    unfold lift. cbn [fst snd].
    rewrite dot_add_l,!dot_add_r,(dot_comm _ (F x) (F w ** c)),!cross_zero,
      oct_right,norm,!i. ring.
Qed.
End Doubling.

Definition base (r : cd 0) := scale 3 r (one 3).
Definition first a := lift 0 base a.
Definition plane a b := lift 1 (first a) b.
Definition triple a b d := lift 2 (plane a b) d.

Lemma base_rep : representation 0 base.
Proof.
  constructor.
  - intros x y. change (scale 3 (x+y) (one 3) = base x +: base y). unfold base. vec.
  - intros x y. change (scale 3 (x*y) (one 3) = scale 3 x (one 3) ** scale 3 y (one 3)).
    rewrite mul_scale_l,mul_scale_r,mul_one_l. vec.
  - intros r x. change (scale 3 (r*x) (one 3) = scale 3 r (scale 3 x (one 3))). vec.
  - change (scale 3 1 (one 3) = one 3). vec.
  - intros x y. unfold base. rewrite dot_scale_l,dot_scale_r,dot_one_r,re_one. change (x*(y*1)=x*y). ring.
Qed.

Lemma plane_rep a b : frame (a,b) -> representation 2 (plane a b).
Proof.
  intros [p [q [u [v h]]]]. cbn [fst snd] in *.
  apply double_rep; [apply double_rep| |exact v].
  - exact base_rep.
  - intro x. unfold base. rewrite dot_scale_r,dot_one_r,p. ring.
  - exact u.
  - intros [x y]. unfold first,lift,base. cbn [fst snd].
    rewrite mul_scale_l,mul_one_l,dot_add_r,!dot_scale_r,dot_one_r,q,dot_comm,h. ring.
Qed.

Lemma triple_rep a b d : frame (a,b) -> normal a b d -> N d = 1 ->
    representation 3 (triple a b d).
Proof.
  intros f [[[[ _ o] u] v] w] n.
  apply double_rep; [now apply plane_rep| |assumption].
  intros [[x y] [z t]]. unfold plane,first,lift,base. cbn [fst snd].
  rewrite !mul_add_l,!mul_scale_l,!mul_one_l,!dot_add_r,!dot_scale_r,o,u,v,w. ring.
Qed.

Definition pairs (p : cd 5) :=
  N (fst (fst p)) = 1 /\ N (snd (fst p)) = 1 /\ N (fst (snd p)) = 1 /\
  N (snd (snd p)) = 1 /\ mul 4 (fst p) (snd p) = zero 4.

Lemma pure_product j b : re 3 j = 0 -> j ** b @ b = 0.
Proof.
  intro p. pose proof (oct_right b j (one 3)) as e. rewrite mul_one_l,dot_one_r,p in e. lra.
Qed.

Lemma pairs_iff a b x d : pairs ((a,b),(x,d)) <->
  frame (a,b) /\ normal a b d /\ N d = 1 /\ x = a ** b ** d.
Proof.
  unfold pairs. cbn [fst snd]. split.
  - intros [na [nb [nx [nd z]]]].
    assert (ne : (x,d) <> zero 4).
    { intro e. apply (f_equal fst) in e. change (x = zero 3) in e. rewrite e,dot_zero_l in nx. lra. }
    pose proof (kernel_swap _ _ _ z) as t.
    destruct (kernel_halves _ _ ne t) as [p q].
    assert (h : a @ b = 0).
    { pose proof (kernel_graph _ _ _ ne t) as e. rewrite e.
      apply pure_product. unfold direction. rewrite re_scale, comm_pure. ring. }
    assert (f : frame (a,b)) by (unfold frame; cbn [fst snd]; auto).
    apply (frame_kernel _ _ _ _ f) in z. tauto.
  - intros [f [n [nd e]]]. pose proof f as [_ [_ [na [nb _]]]].
    cbn [fst snd] in na,nb. subst x. rewrite !oct_norm,na,nb,nd.
    repeat split; try ring. apply (frame_kernel _ _ _ _ f). auto.
Qed.

(** A linear functional on the finite pair tower has a dot representative. *)
Lemma represent k : forall f : cd k -> R,
  (forall x y, f (add k x y) = f x + f y) ->
  (forall r x, f (scale k r x) = r * f x) ->
  exists z, forall x, dot k x z = f x.
Proof.
  induction k as [|k ih]; intros f a s.
  - exists (f 1). intro x. specialize (s x 1). change (f (x*1) = x * f 1) in s.
    rewrite Rmult_1_r in s. symmetry. exact s.
  - assert (e : add k (zero k) (zero k) = zero k) by vec.
    destruct (ih (fun x => f (x,zero k))) as [u p].
    + intros x y. rewrite <- a. cbn [add fst snd]. now rewrite e.
    + intros r x. rewrite <- s. cbn [scale fst snd]. now rewrite scale_zero.
    + destruct (ih (fun x => f (zero k,x))) as [v q].
      * intros x y. rewrite <- a. cbn [add fst snd]. now rewrite e.
      * intros r x. rewrite <- s. cbn [scale fst snd]. now rewrite scale_zero.
      * exists (u,v). intros [x y]. cbn [dot fst snd]. rewrite p,q,<- a.
        cbn [add fst snd]. f_equal. f_equal; vec.
Qed.

Definition automorphism (F : cd 3 -> cd 3) :=
  (forall x y, F (x +: y) = F x +: F y) /\
  (forall r x, F (scale 3 r x) = scale 3 r (F x)) /\
  F (one 3) = one 3 /\ (forall x y, F (x ** y) = F x ** F y) /\
  (forall x y, F x = F y -> x = y) /\ (forall y, exists x, F x = y).

Lemma onto F : representation 3 F -> forall y, exists x, F x = y.
Proof.
  intros h y. destruct (represent 3 (fun x => F x @ y)) as [u e].
  - intros x z. rewrite (rep_plus _ _ h),dot_add_l. reflexivity.
  - intros r x. rewrite (rep_scalar _ _ h),dot_scale_l. reflexivity.
  - exists u. set (t := y +: scale 3 (-1) (F u)).
    assert (o : forall x, F x @ t = 0).
    { intro x. unfold t. rewrite dot_add_r,dot_scale_r,(rep_isometry _ _ h),e. ring. }
    destruct (classic (t = zero 3)) as [z|nz].
    + apply test_dot. intro x. apply (f_equal (fun v => dot 3 v x)) in z.
      cbn beta in z. unfold t in z. rewrite dot_add_l,dot_scale_l,dot_zero_l in z. lra.
    + exfalso. assert (l : linear 3 (fun _ => True)) by (unfold linear;auto).
      destruct (rank_cut 3 _ 7 t t l (full_rank 3) I (Rgt_not_eq _ _ (dot_self_pos _ _ nz)))
        as [[ts [det len]] _].
      assert (b : (8 <= length ts)%nat).
      { apply (orth_lower 3 _ (fun i => F (axis 3 i)) 8 (linear_cut _ _ t l)).
        - intros. split; [trivial|apply o].
        - intros. rewrite (rep_isometry _ _ h). now apply axis_dot.
        - exact det. }
      lia.
Qed.

Lemma rep_auto F : representation 3 F -> automorphism F.
Proof.
  intro h. refine (conj (rep_plus _ _ h) (conj (rep_scalar _ _ h)
    (conj (rep_unit _ _ h) (conj (rep_times _ _ h) (conj _ (onto _ h)))))).
  intros x y e. apply test_dot. intro z.
  rewrite <- (rep_isometry _ _ h x z), <- (rep_isometry _ _ h y z),e. reflexivity.
Qed.

Lemma auto_rep F : automorphism F -> representation 3 F.
Proof.
  intros [a [s [o [m [j _]]]]].
  assert (n : forall x, N (F x) = N x).
  { intro x.
    assert (r : re 3 (F x) = re 3 x).
    { destruct (Req_dec (re 3 (F x)) (re 3 x)); [assumption|].
      pose proof (norm_mul_r 3 x) as e. apply (f_equal F) in e.
      rewrite m,conj_split,a,!s,o,mul_add_r,mul_scale_r,mul_scale_r,mul_one_r in e.
      pose proof (norm_mul_r 3 (F x)) as d.
      rewrite conj_split,mul_add_r,!mul_scale_r,mul_one_r in d.
      set (r := (N (F x) - N x) / (2 * (re 3 (F x) - re 3 x))).
      assert (eq : F x = scale 3 r (one 3)).
      { apply test_dot. intro z. apply (f_equal (fun v => dot 3 v z)) in d,e.
        cbn beta in d,e. rewrite dot_add_l,!dot_scale_l in d,e. rewrite dot_scale_l.
        unfold r. apply Rmult_eq_reg_r with (r := 2*(re 3 (F x)-re 3 x)); [|lra].
        replace ((N (F x) - N x) / (2 * (re 3 (F x) - re 3 x)) * (one 3 @ z) * (2*(re 3 (F x)-re 3 x)))
          with ((N (F x) - N x) * (one 3 @ z)) by (field; lra). lra. }
      rewrite <- o, <- s in eq. apply j in eq. rewrite eq. rewrite s,o,!re_scale. reflexivity. }
    pose proof (f_equal F (norm_mul_r 3 x)) as e.
    rewrite m,conj_split,a,!s,o,<- r,<- conj_split,norm_mul_r in e.
    apply (f_equal (re 3)) in e. rewrite !re_scale,re_one in e. lra. }
  constructor; try assumption.
  intros x y. pose proof (n (x +: y)) as t.
  rewrite a,!dot_add_l,!dot_add_r,(dot_comm _ y x),(dot_comm _ (F y) (F x)),!n in t. lra.
Qed.

Definition A : cd 3 := (((0,1),(0,0)),zero 2).
Definition B : cd 3 := (((0,0),(1,0)),zero 2).
Definition D : cd 3 := (zero 2,one 2).

Definition evaluate (F : cd 3 -> cd 3) : cd 5 :=
  ((F A, F B),(F (A ** B ** D),F D)).
Definition extend (p : cd 5) := triple (fst (fst p)) (snd (fst p)) (snd (snd p)).

Lemma standard : frame (A,B) /\ normal A B D /\ N D = 1.
Proof.
  unfold frame,normal,A,B,D. cbn [dot re mul conjugate scale add fst snd one zero].
  repeat split; ring.
Qed.

Lemma evaluation_pairs F : automorphism F -> pairs (evaluate F).
Proof.
  intro f. pose proof (auto_rep _ f) as h. destruct h as [p t s u i].
  unfold evaluate. apply pairs_iff. rewrite !t. unfold frame, normal. cbn [fst snd].
  rewrite <- !dot_one_r,<- u,!i,!dot_one_r.
  pose proof standard as e. unfold frame,normal in e. cbn [fst snd] in e.
  rewrite dot_one_r in e. rewrite <- (t A B),i. intuition.
Qed.

Lemma extend_auto p : pairs p -> automorphism (extend p).
Proof.
  destruct p as [[a b][x d]]. intro h. apply pairs_iff in h.
  destruct h as [f [n [r _]]]. apply rep_auto. exact (triple_rep _ _ _ f n r).
Qed.

Lemma recover p : pairs p -> evaluate (extend p) = p.
Proof.
  destruct p as [[a b][x d]]. intro h. apply pairs_iff in h.
  destruct h as [f [n [r ->]]]. unfold evaluate.
  unfold extend. cbn [fst snd]. rewrite !(rep_times _ _ (triple_rep a b d f n r)).
  assert (i : triple a b d A = a /\ triple a b d B = b /\ triple a b d D = d).
  { unfold triple,plane,first,lift,base,A,B,D.
    cbn [fst snd zero one].
    repeat split; rewrite !mul_add_l, !mul_scale_l, !mul_one_l; vec. }
  destruct i as [i [j k]]. rewrite i,j,k. reflexivity.
Qed.

Lemma canonical x : triple A B D x = x.
Proof.
  destruct x as [[[a b][c d]][[e f][g h]]].
  unfold triple,plane,first,lift,base,A,B,D.
  cbn [fst snd zero one scale conjugate add mul].
  repeat apply (f_equal2 (@pair _ _)); ring.
Qed.

Lemma recover_auto F : automorphism F -> forall x, extend (evaluate F) x = F x.
Proof.
  intros [p [s [u [m _]]]] x.
  pose proof (f_equal F (canonical x)) as e. rewrite <- e.
  unfold extend,evaluate,triple,plane,first,lift,base.
  cbn [fst snd]. now rewrite !p,!m,!p,!m,!p,!m,!s,u.
Qed.

Definition delta k x y := add k x (scale k (-1) y).
Lemma distance_sq k x y : dist2 k x y = dot k (delta k x y) (delta k x y).
Proof.
  unfold dist2,delta. rewrite !dot_add_l,!dot_add_r,!dot_scale_l,!dot_scale_r,
    (dot_comm k y x). ring.
Qed.

Lemma dist_pos k x y : 0 <= dist2 k x y.
Proof. rewrite distance_sq. apply dot_self_nonneg. Qed.

Lemma sum_estimate u v : N (u +: v) <= 2*N u + 2*N v.
Proof.
  pose proof (dist_pos 3 u v). unfold dist2 in H.
  rewrite !dot_add_l,!dot_add_r,(dot_comm 3 v u). lra.
Qed.

Lemma sum_distance x y u v :
  dist2 3 (x +: y) (u +: v) <= 2*dist2 3 x u + 2*dist2 3 y v.
Proof.
  rewrite !distance_sq.
  replace (delta 3 (x +: y) (u +: v)) with (delta 3 x u +: delta 3 y v)
    by (unfold delta;vec). apply sum_estimate.
Qed.

Lemma product_distance x y u v : N v = 1 ->
  dist2 3 (x ** y) (u ** v) <= 2 * N x * dist2 3 y v + 2 * dist2 3 x u.
Proof.
  intro h. rewrite !distance_sq.
  replace (delta 3 (x ** y) (u ** v)) with (x ** delta 3 y v +: delta 3 x u ** v)
    by (unfold delta; rewrite mul_add_r,mul_add_l,mul_scale_r,mul_scale_l;vec).
  eapply Rle_trans; [apply sum_estimate|]. rewrite !oct_norm,h. lra.
Qed.

Definition stable (f : cd 5 -> cd 3) :=
  forall p, pairs p -> forall r, 0 < r -> exists t, 0 < t /\
    forall q, pairs q -> dist2 5 p q < t -> dist2 3 (f p) (f q) < r.

Lemma stable_sum f g : stable f -> stable g -> stable (fun p => f p +: g p).
Proof.
  intros a b p h r e.
  destruct (a _ h (r/4) ltac:(lra)) as [s [i u]].
  destruct (b _ h (r/4) ltac:(lra)) as [t [j v]].
  exists (Rmin s t). unfold Rmin. destruct Rle_dec; split; try lra;
    intros q k d; specialize (u q k ltac:(lra)); specialize (v q k ltac:(lra));
    pose proof (sum_distance (f p) (g p) (f q) (g q)); lra.
Qed.

Lemma stable_mul f g : stable f -> stable g -> (forall p, pairs p -> N (g p) = 1) ->
    stable (fun p => f p ** g p).
Proof.
  intros a b n p h r e. pose proof (dot_self_nonneg 3 (f p)).
  destruct (a _ h (r/4) ltac:(lra)) as [s [i u]].
  destruct (b _ h (r/(4*(1+N (f p)))) ltac:(apply Rdiv_lt_0_compat;lra)) as [t [j v]].
  exists (Rmin s t). split; [unfold Rmin; destruct Rle_dec; lra|].
  intros q k d. specialize (u q k (Rlt_le_trans _ _ _ d (Rmin_l _ _))).
  specialize (v q k (Rlt_le_trans _ _ _ d (Rmin_r _ _))).
  apply Rmult_lt_compat_r with (r := 4*(1+N (f p))) in v; [|lra].
  unfold Rdiv in v. rewrite (Rmult_assoc r),Rinv_l in v by lra.
  pose proof (product_distance (f p) (g p) (f q) (g q) (n q k)).
  pose proof (dist_pos 3 (g p) (g q)). lra.
Qed.

Lemma distance_four a b c d x y z w :
  dist2 5 ((a,b),(c,d)) ((x,y),(z,w)) =
  dist2 3 a x + dist2 3 b y + dist2 3 c z + dist2 3 d w.
Proof.
  unfold dist2.
  change ((N a+N b+(N c+N d))+(N x+N y+(N z+N w))-
    2*(a@x + b@y + (c@z + d@w)) = N a+N x-2*(a@x)+(N b+N y-2*(b@y))+
    (N c+N z-2*(c@z))+(N d+N w-2*(d@w))). ring.
Qed.


Lemma evaluation_stable x : stable (fun p => extend p x).
Proof.
  assert (a : stable (fun p => fst (fst p)) /\ stable (fun p => snd (fst p)) /\
    stable (fun p => snd (snd p))).
  { repeat split; intros [[i j][k l]] _ r h; exists r; split; [exact h| |
      exact h| |exact h| ]; intros [[w t][y z]] _ d; rewrite distance_four in d;
      cbn [fst snd]; pose proof (dist_pos 3 i w); pose proof (dist_pos 3 j t);
      pose proof (dist_pos 3 k y); pose proof (dist_pos 3 l z); lra. }
  destruct a as [i [j k]].
  assert (constant : forall z, stable (fun _ => z)).
  { intros z p _ r h. exists r. split; [exact h|]. intros. unfold dist2. lra. }
  unfold extend,triple,plane,first,lift.
  repeat first [apply stable_sum | apply stable_mul | exact i | exact j | exact k |
    apply constant | intros p h; unfold pairs in h; tauto].
Qed.

Definition pairs_open (U : cd 5 -> Prop) :=
  forall p, pairs p -> U p -> exists r, 0 < r /\
    forall q, pairs q -> dist2 5 p q < r -> U q.

(** A basic pointwise neighborhood tests a finite list with a common squared radius. *)
Definition point_open (V : (cd 3 -> cd 3) -> Prop) :=
  forall F, automorphism F -> V F -> exists l : list (cd 3), exists r, 0 < r /\
    forall G, automorphism G -> (forall x, In x l -> dist2 3 (F x) (G x) < r) -> V G.

Lemma extend_cont V : point_open V -> pairs_open (fun p => V (extend p)).
Proof.
  intros o p h e. destruct (o _ (extend_auto p h) e) as [l [r [i b]]].
  assert (d : exists t, 0 < t /\ forall q, pairs q -> dist2 5 p q < t ->
      forall x, In x l -> dist2 3 (extend p x) (extend q x) < r).
  { clear b. induction l as [|x l [t [j g]]].
    - exists 1. split; [lra|]. intros q _ _ y u. inversion u.
    - destruct (evaluation_stable x p h r i) as [u [k f]].
      exists (Rmin u t). split; [unfold Rmin; destruct Rle_dec; lra|].
      intros q v s y [<-|m].
      + exact (f q v (Rlt_le_trans _ _ _ s (Rmin_l _ _))).
      + exact (g q v (Rlt_le_trans _ _ _ s (Rmin_r _ _)) y m). }
  destruct d as [t [j g]]. exists t. split; [exact j|].
  intros q v s. exact (b _ (extend_auto q v) (g q v s)).
Qed.

Lemma evaluate_cont U : pairs_open U -> point_open (fun F => U (evaluate F)).
Proof.
  intros o F a e. destruct (o _ (evaluation_pairs F a) e) as [r [i b]].
  exists (A::B::(A ** B ** D)::D::nil), (r/4). split; [lra|]. intros G g t.
  apply b; [now apply evaluation_pairs|]. unfold evaluate. rewrite distance_four.
  pose proof (t A ltac:(now left)). pose proof (t B ltac:(right;now left)).
  pose proof (t (A ** B ** D) ltac:(right;right;now left)).
  pose proof (t D ltac:(right;right;right;now left)). lra.
Qed.

Theorem moreno_homeomorphism :
  (forall p, pairs p -> automorphism (extend p) /\ evaluate (extend p) = p) /\
  (forall F, automorphism F -> pairs (evaluate F) /\ forall x, extend (evaluate F) x = F x) /\
  (forall V, point_open V -> pairs_open (fun p => V (extend p))) /\
  (forall U, pairs_open U -> point_open (fun F => U (evaluate F))).
Proof.
  split; [intros p h; exact (conj (extend_auto p h) (recover p h))|].
  split; [intros F h; exact (conj (evaluation_pairs F h) (recover_auto F h))|].
  exact (conj extend_cont evaluate_cont).
Qed.

(** Unit sedenion factors force squared norm one half in all four entries. *)
Lemma norm_entries (p q : cd 4) : dot 4 p p = 1 -> dot 4 q q = 1 ->
  mul 4 p q = zero 4 ->
  dot 3 (fst p) (fst p) = /2 /\ dot 3 (snd p) (snd p) = /2.
Proof.
  intros u v z. assert (n : q <> zero 4) by (intro e; rewrite e,dot_zero_l in v; lra).
  destruct (unit_kernel_frame _ _ u n z) as [s [[a b] [f <-]]].
  destruct f as [_ [_ [a1 [b1 _]]]]. cbn [fst snd] in a1,b1.
  change (dot 3 (scale 3 halfRoot a) (scale 3 halfRoot a) = /2 /\
    dot 3 (scale 3 halfRoot b) (scale 3 halfRoot b) = /2).
  rewrite !dot_scale_l,!dot_scale_r,a1,b1. pose proof halfRoot_sq. lra.
Qed.
Lemma unit_entries (p q : cd 4) : dot 4 p p = 1 -> dot 4 q q = 1 -> mul 4 p q = zero 4 ->
  dot 3 (fst p) (fst p) = /2 /\ dot 3 (snd p) (snd p) = /2 /\
  dot 3 (fst q) (fst q) = /2 /\ dot 3 (snd q) (snd q) = /2.
Proof.
  intros u v z. pose proof (norm_entries p q u v z).
  pose proof (norm_entries q p v u (kernel_swap _ _ _ z)). tauto.
Qed.
