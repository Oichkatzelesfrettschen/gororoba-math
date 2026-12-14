(** A frame produces a nonzero sedenion annihilator. *)
From Stdlib Require Import Reals Lra Lia Classical List.
Require Import KernelTests CdTowerReal CdAnnihilatorSymmetryReal GramTurn NearbyFrames NearbyRotation NearbyAxis.
Import ListNotations.
Open Scope R_scope.

Local Notation "'N' x" := (dot 3 x x) (at level 10).
Local Notation "a ** b" := (mul 3 a b) (at level 40, left associativity).
Local Notation "a '@' b" := (dot 3 a b) (at level 41).

Lemma oct_right a b c : (b ** a) @ (c ** a) = N a * (b @ c).
Proof.
  pose proof (oct_norm (add 3 b c) a) as e.
  rewrite mul_add_l, !dot_add_l, !dot_add_r, (dot_comm _ c b),
    (dot_comm _ (c ** a) (b ** a)), !oct_norm in e. lra.
Qed.

Lemma oct_sum a b x y :
  N (a ** x) = N y -> N (y ** b) = N y ->
  a @ y = 0 -> (a ** b) @ (y ** x) = N y ->
  add 3 (a ** x) (y ** b) = zero 3.
Proof.
  intros u v w t. apply dot_self_zero.
  rewrite !dot_add_l, !dot_add_r, (dot_comm 3 (y ** b) (a ** x)), u,v.
  pose proof (oct_cross a b x y) as h. rewrite w in h. lra.
Qed.

Lemma frame_solution (a b y : cd 3) :
  frame (a,b) -> re 3 y = 0 -> a @ y = 0 -> b @ y = 0 -> (a ** b) @ y = 0 ->
  mul 4 (a,b) ((a ** b) ** y,y) = zero 4.
Proof.
  intros [ha [hb [na [nb ab]]]] hy ay by' dy.
  cbn [fst snd] in ha,hb,na,nb,ab.
  set (d := a ** b) in *.
  set (x := d ** y).
  assert (nd : N d = 1) by (unfold d; rewrite oct_norm,na,nb; ring).
  assert (nx : N x = N y) by (unfold x; rewrite oct_norm,nd; ring).
  assert (hd : re 3 d = 0).
  { unfold d. rewrite <- dot_one_r, adjoint_r, mul_one_l, (imaginary_conj _ _ hb),
      dot_scale_r, ab. ring. }
  assert (hx : re 3 x = 0).
  { unfold x. rewrite <- dot_one_r, adjoint_r, mul_one_l, (imaginary_conj _ _ hy),
      dot_scale_r, dy. ring. }
  assert (t : d @ (y ** x) = N y).
  { rewrite dot_comm, adjoint_l, (imaginary_conj _ _ hy), mul_scale_l,
      (anti 3 d y hd hy (eq_trans (dot_comm _ y d) dy)), !dot_scale_r.
    change (-1 * (-1 * (x @ x)) = N y). rewrite nx. ring. }
  assert (j : add 3 (a ** x) (y ** b) = zero 3).
  { apply oct_sum; try assumption; rewrite oct_norm; rewrite ?nx, ?na, ?nb; ring. }
  assert (k : add 3 (b ** x) (y ** scale 3 (-1) a) = zero 3).
  { apply oct_sum; [rewrite oct_norm,nx,nb; ring| |assumption|].
    - rewrite oct_norm, dot_scale_l, dot_scale_r, na. ring.
    - rewrite mul_scale_r, (anti 3 a b ha hb (eq_trans (dot_comm _ b a) ab)),
        !dot_scale_l. fold d. rewrite t. ring. }
  change ((add 3 (a ** x) (scale 3 (-1) (conjugate 3 y ** b)),
    add 3 (y ** a) (b ** conjugate 3 x)) = (zero 3,zero 3)).
  rewrite (imaginary_conj _ _ hx), (imaginary_conj _ _ hy), mul_scale_l, mul_scale_r.
  rewrite mul_scale_r in k.
  apply (f_equal2 (@pair (cd 3) (cd 3))); apply ext; intros i _;
    apply (f_equal (fun z => coord 3 z i)) in j,k;
    cbn beta in j,k; autorewrite with coord in j,k |- *; lra.
Qed.

Definition normal (a b y : cd 3) :=
  (((True /\ y @ one 3 = 0) /\ y @ a = 0) /\ y @ b = 0) /\ y @ (a ** b) = 0.

Lemma normal_rank a b : frame (a,b) -> rank_exact 3 (normal a b) 4.
Proof.
  intros [ha [hb [na [nb ab]]]]. cbn [fst snd] in ha,hb,na,nb,ab.
  unfold normal.
  assert (full : linear 3 (fun _ => True)) by (unfold linear; auto).
  eapply rank_cut with (u := a ** b).
  - repeat apply linear_cut. exact full.
  - eapply rank_cut with (u := b).
    + repeat apply linear_cut. exact full.
    + eapply rank_cut with (u := a).
      * now apply linear_cut.
      * eapply rank_cut with (u := one 3); [exact full|exact (full_rank 3)|exact I|].
        rewrite dot_one_r, re_one. lra.
      * split; [exact I|now rewrite dot_one_r].
      * lra.
    + repeat split; [now rewrite dot_one_r|now rewrite dot_comm].
    + lra.
  - repeat split.
    + rewrite adjoint_r, mul_one_l, (imaginary_conj _ _ hb), dot_scale_r,ab. ring.
    + rewrite <- (mul_one_r 3 a) at 2. rewrite oct_inner, dot_one_r,hb. ring.
    + rewrite <- (mul_one_l 3 b) at 2. rewrite oct_right, dot_one_r,ha. ring.
  - rewrite oct_norm,na,nb. lra.
Qed.

Lemma normal_solution a b y : frame (a,b) -> normal a b y ->
  mul 4 (a,b) ((a ** b) ** y,y) = zero 4.
Proof.
  intros f [[[[_ h] i] j] k]. apply frame_solution; [exact f|now rewrite <- dot_one_r|..];
    now rewrite dot_comm.
Qed.

Theorem image_zero_divisor u : image 0 u ->
  dot 4 u u = 1 /\ exists v, v <> zero 4 /\ mul 4 u v = zero 4.
Proof.
  intros [s [[a b] [f <-]]]. split; [exact (frame_unit 0 s _ f)|].
  assert (h : exists y, normal a b y /\ y <> zero 3).
  { apply NNPP. intro e.
    assert (d : detects 3 (normal a b) []).
    { intros y p _. apply NNPP. intro ne. apply e. now exists y. }
    pose proof (proj2 (normal_rank a b f) [] d). cbn [length] in *. lia. }
  destruct h as [y [p ne]]. exists ((a ** b) ** y,y).
  split; [intro e; apply ne; exact (f_equal snd e)|].
  change (mul 4 (scale 4 halfRoot (a,b)) ((a ** b) ** y,y) = zero 4).
  rewrite mul_scale_l. apply eq_trans with (scale 4 halfRoot (zero 4));
    [apply f_equal; exact (normal_solution a b y f p)|apply scale_zero].
Qed.

Lemma frame_graph (a b x y : cd 3) : frame (a,b) -> mul 4 (a,b) (x,y) = zero 4 ->
  x = (a ** b) ** y.
Proof.
  intros f h. pose proof (frame_norm (a,b) f) as n.
  assert (ne : (a,b) <> zero 4) by (intro e; apply (f_equal (fun z => dot 4 z z)) in e; cbn beta in e; rewrite dot_zero_l in e; lra).
  rewrite (kernel_graph _ x y ne h).
  destruct f as [ha [hb [_ [_ ab]]]]. cbn [fst snd] in ha,hb,ab.
  assert (d : direction (a,b) = a ** b).
  { unfold direction. rewrite n. cbn [fst snd]. unfold comm.
    rewrite (anti 3 a b ha hb (eq_trans (dot_comm _ b a) ab)).
    apply ext. intros i _. autorewrite with coord. lra. }
  now rewrite d.
Qed.

Lemma frame_orth (a b x y : cd 3) : frame (a,b) -> mul 4 (a,b) (x,y) = zero 4 ->
  a @ y = 0.
Proof.
  intros f h. pose proof (frame_norm (a,b) f) as n.
  assert (ne : (a,b) <> zero 4) by (intro e; apply (f_equal (fun z => dot 4 z z)) in e; cbn beta in e; rewrite dot_zero_l in e; lra).
  destruct (kernel_pure 3 a b x y ne h) as [hx hy].
  pose proof (frame_graph a b x y f h) as graph.
  destruct f as [ha [hb [na [nb ab]]]]. cbn [fst snd] in ha,hb,na,nb,ab.
  assert (dy : (a ** b) @ (y ** x) = N x).
  { rewrite dot_comm, adjoint_l, (imaginary_conj _ _ hy), mul_scale_l.
    assert (p : re 3 (a ** b) = 0).
    { rewrite <- dot_one_r, adjoint_r, mul_one_l, (imaginary_conj _ _ hb),
        dot_scale_r, ab. ring. }
    assert (o : y @ (a ** b) = 0).
    { rewrite graph, <- dot_one_r, adjoint_l, (imaginary_conj _ _ p),
        mul_one_r, dot_scale_r in hx. lra. }
    rewrite (anti _ _ _ p hy o), !dot_scale_r, <- graph. ring. }
  change ((add 3 (a ** x) (scale 3 (-1) (conjugate 3 y ** b)),
    add 3 (y ** a) (b ** conjugate 3 x)) = (zero 3, zero 3)) in h.
  rewrite (imaginary_conj _ _ hy), (imaginary_conj _ _ hx), mul_scale_l, mul_scale_r in h.
  pose proof (f_equal fst h) as u. pose proof (f_equal snd h) as v. cbn [fst snd] in u,v.
  apply (f_equal (dot 3 (a ** x))) in u. cbn beta in u.
  rewrite dot_add_r, !dot_scale_r, dot_zero_r, oct_norm in u.
  apply (f_equal (re 3)) in v. cbn beta in v.
  rewrite re_add, re_scale, re_zero, <- !dot_one_r, !adjoint_l,
    !mul_one_r, (imaginary_conj _ _ hy), (imaginary_conj _ _ hb), !dot_scale_r in v.
  pose proof (oct_cross a b x y). assert (x @ b = a @ y) by lra. nra.
Qed.

Theorem frame_kernel (a b x y : cd 3) : frame (a,b) ->
  (mul 4 (a,b) (x,y) = zero 4 <-> normal a b y /\ x = (a ** b) ** y).
Proof.
  intro f. split; [intro h|intros [p ->]; exact (normal_solution a b y f p)].
  pose proof (frame_graph a b x y f h) as graph. split; [|exact graph].
  pose proof (frame_norm (a,b) f) as n.
  assert (ne : (a,b) <> zero 4) by (intro e; apply (f_equal (fun z => dot 4 z z)) in e; cbn beta in e; rewrite dot_zero_l in e; lra).
  destruct (kernel_pure 3 a b x y ne h) as [hx hy].
  pose proof (frame_orth a b x y f h) as ay.
  destruct f as [ha [hb [na [nb ab]]]]. cbn [fst snd] in ha,hb,na,nb,ab.
  destruct (classic ((x,y) = zero 4)) as [e|nz].
  { pose proof (f_equal snd e) as z. change (y = zero 3) in z. subst y.
    unfold normal. repeat split; apply dot_zero_l. }
  pose proof (kernel_swap _ _ _ (kernel_rotate 3 x y a b hx hy
    nz (kernel_swap _ _ _ h))) as j.
  unfold normal. repeat split.
  - now rewrite dot_one_r.
  - now rewrite dot_comm.
  - rewrite dot_comm. apply (frame_orth b (scale 3 (-1) a) x y); [|exact j].
    unfold frame. cbn [fst snd]. rewrite re_scale, !dot_scale_l, !dot_scale_r, (dot_comm _ b a).
    repeat split; lra.
  - rewrite graph, <- dot_one_r, adjoint_r, mul_one_l, (imaginary_conj _ _ hy),
      dot_scale_r in hx. rewrite dot_comm. lra.
Qed.

Definition nullity k (a : cd k) n := rank_exact k (fun x => mul k a x = zero k) n.

Lemma frame_four (a b : cd 3) : frame (a,b) -> nullity 4 (a,b) 4.
Proof.
  intro f. destruct (normal_rank a b f) as [[ts [d len]] lower]. split.
  - exists (map (fun t => (zero 3,t)) ts). split; [|now rewrite length_map].
    intros [x y] h e. destruct (proj1 (frame_kernel a b x y f) h) as [p g].
    assert (z : y = zero 3).
    { apply d; [exact p|]. intros t i.
      pose proof (e (zero 3,t) (in_map (fun t => (zero 3,t)) _ _ i)) as j.
      change (x @ zero 3 + y @ t = 0) in j. rewrite dot_zero_r in j. lra. }
    rewrite g,z,mul_zero_r. reflexivity.
  - intros l e.
    set (pull := fun t : cd 4 => add 3 (conjugate 3 (a ** b) ** fst t) (snd t)).
    rewrite <- (length_map pull l). apply lower. intros y p tests.
    pose proof (e ((a ** b) ** y,y) (normal_solution a b y f p)) as h.
    assert (u : forall t, In t l -> dot 4 ((a ** b) ** y,y) t = 0).
    { intros [r s] i. pose proof (tests _ (in_map pull _ _ i)) as j.
      unfold pull in j. cbn [fst snd] in j. rewrite dot_add_r in j.
      change (((a ** b) ** y) @ r + y @ s = 0). rewrite adjoint_l. exact j. }
    exact (f_equal snd (h u)).
Qed.

Lemma scale_kernel k c (a x : cd k) : c <> 0 ->
  (mul k (scale k c a) x = zero k <-> mul k a x = zero k).
Proof.
  intro ne. rewrite mul_scale_l. split.
  - intro h. apply NNPP. intro nz. exact (ne (scale_zero_factor _ _ _ h nz)).
  - intro h. rewrite h. apply scale_zero.
Qed.

Lemma scale_nullity k c (a : cd k) n : c <> 0 ->
  (nullity k (scale k c a) n <-> nullity k a n).
Proof.
  intro ne. assert (e : forall ts, separates k (scale k c a) ts <-> separates k a ts).
  { intro ts. unfold separates. split; intros h x hx;
      apply h; apply (scale_kernel k c a x ne); exact hx. }
  unfold nullity,rank_exact. change
    (((exists ts, separates k (scale k c a) ts /\ length ts = n) /\
      forall ts, separates k (scale k c a) ts -> (n <= length ts)%nat) <->
     ((exists ts, separates k a ts /\ length ts = n) /\
      forall ts, separates k a ts -> (n <= length ts)%nat)).
  split; intros [[ts [d j]] h]; split; try (exists ts; split; [apply e; exact d|exact j]);
    intros l s; apply h; apply e; exact s.
Qed.

Theorem frame_base u :
  image 0 u <-> dot 4 u u = 1 /\ nullity 4 u 4.
Proof.
  split.
  - intros [s [[a b] [f <-]]]. split; [exact (frame_unit 0 s _ f)|].
    apply (proj2 (scale_nullity 4 halfRoot (a,b) 4 ltac:(pose proof halfRoot_sq; nra))).
    now apply frame_four.
  - intros [n [_ d]].
    assert (h : exists v, v <> zero 4 /\ mul 4 u v = zero 4).
    { apply NNPP. intro e.
      assert (j : separates 4 u []).
      { intros v p _. apply NNPP. intro ne. apply e. now exists v. }
      pose proof (d [] j). cbn [length] in *. lia. }
    destruct h as [v [ne j]]. exact (unit_kernel_frame u v n ne j).
Qed.

Theorem sedenion_four u v : u <> zero 4 -> v <> zero 4 ->
  mul 4 u v = zero 4 -> nullity 4 u 4.
Proof.
  intros nu nv h. pose proof (dot_self_pos _ _ nu) as p.
  set (r := sqrt (dot 4 u u)).
  assert (sq : r * r = dot 4 u u) by (apply sqrt_sqrt; lra).
  assert (ne : / r <> 0) by (apply Rinv_neq_0_compat; nra).
  apply (proj1 (scale_nullity 4 _ u 4 ne)).
  assert (unit : dot 4 (scale 4 (/r) u) (scale 4 (/r) u) = 1).
  { rewrite dot_scale_l, dot_scale_r, <- sq. field. nra. }
  exact (proj2 (proj1 (frame_base _) (unit_kernel_frame _ v unit nv
    (proj2 (scale_kernel 4 _ _ _ ne) h)))).
Qed.

Theorem unbalanced_ten (w a b : cd 4) :
  w <> zero 4 -> mul 4 w a = zero 4 -> mul 4 w b = zero 4 ->
  (a,b) <> zero 5 -> ~ (dot 4 a a = dot 4 b b /\ dot 4 a b = 0) ->
  exists tests, separates 5 (a,b) tests /\ length tests = 10%nat.
Proof.
  intros hw ha hb ne un.
  assert (nz : forall e, e = 1 \/ e = -1 -> shifted a b e <> zero 4).
  { intros e sign h. pose proof (rotate_sum 3 a b e h) as f.
    pose proof (rotate_dot 3 a a) as d. rewrite f,dot_scale_l,dot_scale_r in d.
    assert (g : dot 4 a (rotate 3 a) = 0).
    { destruct a as [x y]. change (x @ y + y @ scale 3 (-1) x = 0).
      rewrite dot_scale_r, dot_comm. ring. }
    rewrite f,dot_scale_r in g. apply un. destruct sign as [->| ->]; split; lra. }
  assert (four : forall e, e = 1 \/ e = -1 -> nullity 4 (shifted a b e) 4).
  { intros e j. apply (sedenion_four _ w (nz e j) hw), kernel_swap.
    unfold shifted. rewrite mul_add_r, ha, mul_scale_r, (kernel_rotated _ _ hw hb). vec. }
  destruct (four 1 (or_introl eq_refl)) as [[l [hl le]] _].
  destruct (four (-1) (or_intror eq_refl)) as [[r [hr re']] _].
  destruct (kernel_halves _ _ hw ha) as [hp hq].
  destruct (kernel_halves _ _ hw hb) as [hs ht].
  destruct a as [p q], b as [s t].
  assert (turn_eq : forall e, shifted (p,q) (s,t) e = turn 3 e p q s t).
  { intro e. unfold shifted, turn, rotate.
    change ((add 3 p (scale 3 e t),add 3 q (scale 3 e (scale 3 (-1) s))) =
      (add 3 p (scale 3 e t),add 3 q (scale 3 (-e) s))).
    apply (f_equal2 (@pair (cd 3) (cd 3))); vec. }
  rewrite turn_eq in hl,hr.
  destruct (unbalanced_tests 3 p q s t l r hp hq hs ht un ne hl hr) as [ts [d c]].
  exists ts. split; [exact d|lia].
Qed.

Definition graph_pull (t : cd 5) : cd 5 :=
  (add 4 (fst t) (scale 4 (-1) (rotate 3 (snd t))), add 4 (fst t) (rotate 3 (snd t))).

Lemma graph_dot (x y : cd 4) (t : cd 5) :
  dot 5 (kernel_map x y) t = dot 5 (x,y) (graph_pull t).
Proof.
  assert (j : forall u v, dot 4 (rotate 3 u) v = - dot 4 u (rotate 3 v)).
  { intros [p q] [r s].
    change (q @ r + scale 3 (-1) p @ s = - (p @ s + q @ scale 3 (-1) r)).
    rewrite dot_scale_l, dot_scale_r. ring. }
  destruct t as [u v]. unfold kernel_map,graph_pull. rewrite dot_add_l.
  change (dot 4 x u + dot 4 (scale 4 1 (rotate 3 x)) v +
    (dot 4 y u + dot 4 (scale 4 (-1) (rotate 3 y)) v) =
    dot 4 x (add 4 u (scale 4 (-1) (rotate 3 v))) + dot 4 y (add 4 u (rotate 3 v))).
  rewrite !dot_add_r, !dot_scale_l, dot_scale_r, !j. ring.
Qed.

Lemma kernel_linear k (a : cd k) : linear k (fun x => mul k a x = zero k).
Proof.
  intros x y c u v. rewrite mul_add_r, mul_scale_r,u,v. vec.
Qed.

Lemma graph_lower (w a b : cd 4) :
  w <> zero 4 -> mul 4 w a = zero 4 -> mul 4 w b = zero 4 ->
  shifted a b (-1) <> zero 4 -> shifted a b 1 <> zero 4 ->
  forall ts : list (cd 5),
  (forall x y, mul 4 (shifted a b (-1)) x = zero 4 ->
    mul 4 (shifted a b 1) y = zero 4 ->
    (forall t, In t ts -> dot 5 (kernel_map x y) t = 0) -> kernel_map x y = zero 5) ->
  (8 <= length ts)%nat.
Proof.
  intros hw ha hb n m ts h.
  assert (j : forall e, shifted a b e <> zero 4 -> nullity 4 (shifted a b e) 4).
  { intros e ne. apply (sedenion_four _ w ne hw), kernel_swap.
    unfold shifted. rewrite mul_add_r, ha, mul_scale_r, (kernel_rotated _ _ hw hb). vec. }
  rewrite <- (length_map graph_pull ts).
  apply (sum_lower 4 _ _ 4 4 (kernel_linear 4 _) (kernel_linear 4 _)
    (mul_zero_r _ _) (mul_zero_r _ _) (j _ n) (j _ m)).
  intros [x y] [hx hy] d.
  assert (z : kernel_map x y = zero 5).
  { apply h; [exact hx|exact hy|]. intros t i. rewrite graph_dot.
    apply d. now apply in_map. }
  destruct (kernel_map_zero _ _ z) as [-> ->]. reflexivity.
Qed.

Theorem nonsigned_lower (w a b : cd 4) :
  w <> zero 4 -> mul 4 w a = zero 4 -> mul 4 w b = zero 4 ->
  shifted a b (-1) <> zero 4 -> shifted a b 1 <> zero 4 ->
  forall ts, separates 5 (a,b) ts -> (8 <= length ts)%nat.
Proof.
  intros hw ha hb n m ts d.
  apply (graph_lower w a b hw ha hb n m). intros x y hx hy.
  apply d. exact (graph_inside w a b x y hw ha hb n m hx hy).
Qed.

Theorem balanced_lower (w a b : cd 4) :
  w <> zero 4 -> mul 4 w a = zero 4 -> mul 4 w b = zero 4 ->
  (a,b) <> zero 5 -> dot 4 a a = dot 4 b b -> dot 4 a b = 0 ->
  b <> rotate 3 a -> b <> scale 4 (-1) (rotate 3 a) ->
  forall ts, separates 5 (a,b) ts -> (8 < length ts)%nat.
Proof.
  intros hw ha hb ne n g plus minus ts d.
  destruct (balanced_outside w a b hw ha hb ne n g plus minus) as [x [y [h [hx [nx _]]]]].
  assert (p : dot 5 (x,y) (x,zero 4) <> 0).
  { change (dot 4 x x + dot 4 y (zero 4) <> 0).
    rewrite dot_zero_r. pose proof (dot_self_pos 4 x nx). lra. }
  destruct (remove_test 5 _ ts (x,zero 4) (x,y) (kernel_linear 5 (a,b)) d h p) as [r [det len]].
  assert (m : shifted a b (-1) <> zero 4).
  { intro e. apply minus. rewrite (rotate_sum 3 a b (-1) e). vec. }
  assert (j : shifted a b 1 <> zero 4).
  { intro e. apply plus. rewrite (rotate_sum 3 a b 1 e). vec. }
  assert (k : forall e, mul 4 w (shifted a b e) = zero 4).
  { intro e. unfold shifted. rewrite mul_add_r, ha, mul_scale_r, (kernel_rotated _ _ hw hb). vec. }
  assert (lo : (8 <= length r)%nat).
  { apply (graph_lower w a b hw ha hb m j).
    intros u v hu hv. apply det. split; [exact (graph_inside w a b u v hw ha hb m j hu hv)|].
    change (dot 4 (add 4 u v) x + dot 4 (snd (kernel_map u v)) (zero 4) = 0).
    rewrite dot_zero_r, dot_comm, dot_add_r,
      (chain_orthogonal w _ x u hw m (k _) hx hu),
      (chain_orthogonal w _ x v hw j (k _) hx hv). ring. }
  lia.
Qed.
