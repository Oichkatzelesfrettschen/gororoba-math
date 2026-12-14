(** Zero products reverse a normalized commutator in the octonions. *)
From Stdlib Require Import Reals Lra Classical.
Require Import CdTowerReal CdAnnihilatorSymmetryReal NearbyFrames NearbyRotation.
Open Scope R_scope.

Local Notation "'N' x" := (dot 3 x x) (at level 10).
Local Notation "a ** b" := (mul 3 a b) (at level 40, left associativity).
Local Notation "a '@' b" := (dot 3 a b) (at level 41).

Lemma oct_norm (x y : cd 3) : N (x ** y) = N x * N y.
Proof.
  destruct x as [[[a b] [c d]] [[e f] [g h]]],
    y as [[[i j] [k l]] [[m n] [o p]]].
  cbn [dot mul conjugate scale add fst snd]. ring.
Qed.

Lemma oct_inner a b c : (a ** b) @ (a ** c) = N a * (b @ c).
Proof.
  pose proof (oct_norm a (add 3 b c)) as e.
  rewrite mul_add_r, !dot_add_l, !dot_add_r, (dot_comm _ c b),
    (dot_comm _ (a ** c) (a ** b)), !oct_norm in e. lra.
Qed.

Lemma oct_cross a b x y :
  (a ** x) @ (y ** b) + (a ** b) @ (y ** x) = 2 * (a @ y) * (x @ b).
Proof.
  pose proof (oct_inner (add 3 a y) x b) as e.
  rewrite !mul_add_l, !dot_add_l, !dot_add_r, (dot_comm _ y a),
    (dot_comm _ (y ** x) (a ** b)), !oct_inner in e. lra.
Qed.

Definition comm (a b : cd 3) := add 3 (a ** b) (scale 3 (-1) (b ** a)).

Lemma comm_pure a b : re 3 (comm a b) = 0.
Proof. unfold comm. rewrite re_add, re_scale, re_commutator. ring. Qed.

Lemma comm_bound a b : N (comm a b) <= (N a + N b)^2.
Proof.
  pose proof (dot_self_nonneg 3 (add 3 (a ** b) (b ** a))) as e.
  unfold comm. rewrite !dot_add_l, !dot_add_r, ?dot_scale_l, ?dot_scale_r,
    !oct_norm in e |- *.
  rewrite !dot_scale_l, !dot_scale_r, (oct_norm b a). rewrite (oct_norm b a) in e.
  pose proof (Rle_0_sqr (N a - N b)). unfold Rsqr in *. lra.
Qed.

(** Polarizing the octonion norm gives the defect (twice a square)
    after the two halves of the zero product identify the mixed dots. *)
Lemma first_cut (a b x y : cd 3) :
  re 3 a = 0 -> re 3 b = 0 -> re 3 x = 0 -> re 3 y = 0 ->
  mul 4 (a,b) (x,y) = zero 4 ->
  N a * N x <= (a ** b) @ (y ** x).
Proof.
  intros ha hb hx hy h.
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

Lemma cross_bound (a b x y : cd 3) :
  (a,b) <> zero 4 -> (x,y) <> zero 4 ->
  mul 4 (a,b) (x,y) = zero 4 ->
  N a * (N x + N y) <= - ((a ** b) @ (comm x y)).
Proof.
  intros na nx h.
  destruct (kernel_pure 3 a b x y na h) as [hx hy].
  destruct (kernel_pure 3 x y a b nx (kernel_swap _ _ _ h)) as [ha hb].
  pose proof (first_cut a b x y ha hb hx hy h).
  pose proof (kernel_rotate 3 a b x y ha hb na h) as j.
  assert (hz : re 3 (scale 3 (-1) x) = 0) by (rewrite re_scale,hx; ring).
  pose proof (first_cut a b y _ ha hb hy hz j) as e.
  rewrite mul_scale_l, dot_scale_r in e.
  unfold comm. rewrite dot_add_r, dot_scale_r. lra.
Qed.

Lemma comm_cut (a b x y : cd 3) :
  (a,b) <> zero 4 -> (x,y) <> zero 4 ->
  mul 4 (a,b) (x,y) = zero 4 ->
  (N a + N b) * (N x + N y) <= - (comm a b @ comm x y).
Proof.
  intros na nx h.
  pose proof (cross_bound a b x y na nx h).
  destruct (kernel_pure 3 a b x y na h) as [hx hy].
  pose proof (kernel_rotate 3 x y a b hx hy nx (kernel_swap _ _ _ h)) as j.
  assert (nb : (b,scale 3 (-1) a) <> zero 4).
  { pose proof (dot_self_pos 4 (a,b) na) as d.
    change (0 < N a + N b) in d.
    intro e. pose proof (f_equal (fun z => dot 4 z z) e) as t. cbn beta in t.
    rewrite dot_zero_l in t. change (N b + N (scale 3 (-1) a) = 0) in t.
    rewrite dot_scale_l, dot_scale_r in t. lra. }
  pose proof (cross_bound b _ x y nb nx (kernel_swap _ _ _ j)) as e.
  rewrite mul_scale_r, dot_scale_l in e.
  unfold comm at 1. rewrite dot_add_l, dot_scale_l. lra.
Qed.

Definition direction (u : cd 4) :=
  scale 3 (/ dot 4 u u) (comm (fst u) (snd u)).

Lemma direction_bound u : u <> zero 4 -> N (direction u) <= 1.
Proof.
  intros h. pose proof (dot_self_pos _ _ h) as pos.
  unfold direction. rewrite dot_scale_l, dot_scale_r.
  apply (Rmult_le_reg_l ((dot 4 u u)^2)); [nra|].
  rewrite <- !Rmult_assoc.
  replace ((dot 4 u u)^2 * / dot 4 u u * / dot 4 u u) with 1 by (field; lra).
  rewrite Rmult_1_l, Rmult_1_r. exact (comm_bound (fst u) (snd u)).
Qed.

(** The scalar product reaches its lower bound. Both norms saturate
    the commutator bound, and the two directions sum to zero. *)
Lemma direction_flip u v : u <> zero 4 -> v <> zero 4 ->
  mul 4 u v = zero 4 ->
  N (direction u) = 1 /\ direction v = scale 3 (-1) (direction u).
Proof.
  intros hu hv h.
  assert (e : direction u @ direction v <= -1).
  { pose proof (dot_self_pos _ _ hu) as pu. pose proof (dot_self_pos _ _ hv) as pv.
    unfold direction. rewrite dot_scale_l, dot_scale_r.
    apply (Rmult_le_reg_l (dot 4 u u * dot 4 v v)); [nra|].
    rewrite <- !Rmult_assoc.
    replace (dot 4 u u * dot 4 v v * / dot 4 u u * / dot 4 v v) with 1 by (field; lra).
    destruct u as [a b], v as [x y].
    change (1 * (comm a b @ comm x y) <= (N a + N b) * (N x + N y) * -1).
    pose proof (comm_cut a b x y hu hv h). lra. }
  pose proof (direction_bound u hu). pose proof (direction_bound v hv).
  pose proof (dot_self_nonneg 3 (add 3 (direction u) (direction v))) as d.
  rewrite !dot_add_l, !dot_add_r, (dot_comm _ (direction v) (direction u)) in d.
  split; [lra|].
  assert (z : add 3 (direction u) (direction v) = zero 3).
  { apply dot_self_zero. rewrite !dot_add_l, !dot_add_r, (dot_comm _ (direction v) (direction u)). lra. }
  apply ext. intros i _. apply (f_equal (fun t => coord 3 t i)) in z.
  cbn beta in z. autorewrite with coord in z |- *. lra.
Qed.

Lemma direction_graph (a b : cd 3) :
  re 3 a = 0 -> re 3 b = 0 -> (a,b) <> zero 4 ->
  N (direction (a,b)) = 1 ->
  a = scale 3 (-1) (direction (a,b) ** b).
Proof.
  intros ha hb ne unit.
  set (d := direction (a,b)) in *.
  assert (pure : re 3 d = 0).
  { unfold d, direction. rewrite re_scale, comm_pure. ring. }
  assert (h : comm a b @ d = N a + N b).
  { assert (e : comm a b = scale 3 (dot 4 (a,b) (a,b)) d).
    { unfold d, direction. cbn [fst snd].
      pose proof (dot_self_pos 4 (a,b) ne).
      apply ext. intros i _. autorewrite with coord. field. lra. }
    rewrite e, dot_scale_l, unit, Rmult_1_r. reflexivity. }
  unfold comm in h. rewrite dot_add_l, dot_scale_l in h.
  pose proof (f_equal (fun z => dot 3 z d) (symmetric_pure 3 a b ha hb)) as e.
  cbn beta in e. rewrite dot_add_l, dot_scale_l, (dot_comm 3 (one 3)), dot_one_r, pure in e.
  assert (z : add 3 a (d ** b) = zero 3).
  { apply dot_self_zero. rewrite !dot_add_l, !dot_add_r, oct_norm, unit,
      (dot_comm _ a (d ** b)), adjoint_r, (imaginary_conj _ _ hb), mul_scale_r,
      dot_scale_r, (dot_comm _ d (a ** b)). lra. }
  apply ext. intros i _. apply (f_equal (fun t => coord 3 t i)) in z.
  cbn beta in z. autorewrite with coord in z |- *. lra.
Qed.

Lemma kernel_graph (u : cd 4) (a b : cd 3) :
  u <> zero 4 -> mul 4 u (a,b) = zero 4 -> a = direction u ** b.
Proof.
  intros hu h. destruct (classic ((a,b) = zero 4)) as [e|ne].
  - pose proof (f_equal fst e) as f. pose proof (f_equal snd e) as g.
    change (a = zero 3) in f. change (b = zero 3) in g. rewrite f,g,mul_zero_r. reflexivity.
  - assert (p : re 3 a = 0 /\ re 3 b = 0).
    { destruct u as [r s]. exact (kernel_pure 3 r s a b hu h). }
    destruct p as [ha hb].
    destruct (direction_flip u (a,b) hu ne h) as [unit flip].
    assert (e : N (direction (a,b)) = 1).
    { rewrite flip, dot_scale_l, dot_scale_r, unit. ring. }
    rewrite (direction_graph a b ha hb ne e), flip, mul_scale_l. vec.
Qed.

Theorem chain_orthogonal (u v x y : cd 4) : u <> zero 4 -> v <> zero 4 ->
  mul 4 u v = zero 4 -> mul 4 u x = zero 4 -> mul 4 v y = zero 4 ->
  dot 4 x y = 0.
Proof.
  intros hu hv h. destruct x as [a b], y as [c d]. intros hx hy.
  destruct (direction_flip u v hu hv h) as [unit flip].
  change (a @ c + b @ d = 0).
  rewrite (kernel_graph u a b hu hx), (kernel_graph v c d hv hy), flip,
    mul_scale_l, dot_scale_r, oct_inner, unit. ring.
Qed.

Lemma kernel_halves (w a : cd 4) :
  w <> zero 4 -> mul 4 w a = zero 4 -> re 3 (fst a) = 0 /\ re 3 (snd a) = 0.
Proof.
  destruct w as [p q], a as [r s]. apply (kernel_pure 3 p q r s).
Qed.

Lemma kernel_rotated (w a : cd 4) :
  w <> zero 4 -> mul 4 w a = zero 4 -> mul 4 w (rotate 3 a) = zero 4.
Proof.
  intros hw h. destruct (classic (a = zero 4)) as [e|ne].
  - rewrite e. assert (z : rotate 3 (zero 4) = zero 4).
    { change ((zero 3, scale 3 (-1) (zero 3)) = (zero 3,zero 3)). now rewrite scale_zero. }
    rewrite z. apply mul_zero_r.
  - destruct (kernel_halves a w ne (kernel_swap _ _ _ h)) as [ha hb].
    destruct w as [p q], a as [r s]. exact (kernel_rotate 3 p q r s ha hb hw h).
Qed.

Lemma rotate_sum k (a b : cd (S k)) e :
  add (S k) a (scale (S k) e (rotate k b)) = zero (S k) ->
  rotate k a = scale (S k) e b.
Proof.
  destruct a as [a1 a2], b as [b1 b2]. intro h.
  cbn [rotate add scale fst snd zero] in h |- *.
  pose proof (f_equal fst h) as u. pose proof (f_equal snd h) as v.
  cbn [fst snd] in u,v.
  apply (f_equal2 (@pair (cd k) (cd k))); apply ext; intros i _;
    apply (f_equal (fun z => coord k z i)) in u,v;
    cbn beta in u,v; autorewrite with coord in u,v |- *; cbn [fst snd]; lra.
Qed.

Definition shifted (a b : cd 4) e := add 4 a (scale 4 e (rotate 3 b)).

Theorem balanced_outside (w a b : cd 4) :
  w <> zero 4 -> mul 4 w a = zero 4 -> mul 4 w b = zero 4 ->
  (a,b) <> zero 5 -> dot 4 a a = dot 4 b b -> dot 4 a b = 0 ->
  b <> rotate 3 a -> b <> scale 4 (-1) (rotate 3 a) ->
  exists x y, mul 5 (a,b) (x,y) = zero 5 /\ mul 4 w x = zero 4 /\ x <> zero 4 /\
    forall u v, mul 4 (shifted a b (-1)) u = zero 4 ->
      mul 4 (shifted a b 1) v = zero 4 -> x <> add 4 u v.
Proof.
  intros hw ha hb ne n g hp hm.
  destruct (kernel_halves _ _ hw ha) as [p q].
  destruct (kernel_halves _ _ hw hb) as [r s].
  destruct (balanced_witness 3 a b p q r s n g ne hp hm) as [c [y [nx h]]].
  set (x := add 4 (rotate 3 a) (scale 4 c b)) in *.
  exists x,y. split; [exact h|].
  assert (hx : mul 4 w x = zero 4).
  { unfold x. rewrite mul_add_r, (kernel_rotated _ _ hw ha), mul_scale_r, hb. vec. }
  split; [exact hx|]. split; [exact nx|].
  assert (k : forall e, mul 4 w (shifted a b e) = zero 4).
  { intro e. unfold shifted. rewrite mul_add_r, ha, mul_scale_r, (kernel_rotated _ _ hw hb). vec. }
  assert (l : shifted a b (-1) <> zero 4).
  { intro e. apply hm. rewrite (rotate_sum 3 a b (-1) e). vec. }
  assert (j : shifted a b 1 <> zero 4).
  { intro e. apply hp. rewrite (rotate_sum 3 a b 1 e). vec. }
  intros u v hu hv e. apply nx, dot_self_zero.
  pose proof (chain_orthogonal _ _ _ _ hw l (k _) hx hu) as f.
  pose proof (chain_orthogonal _ _ _ _ hw j (k _) hx hv) as t.
  rewrite e at 2. rewrite dot_add_r, f,t. ring.
Qed.

Lemma graph_product k (p q r s u v : cd k) e :
  e = 1 \/ e = -1 ->
  re k p = 0 -> re k q = 0 -> re k r = 0 -> re k s = 0 ->
  re k u = 0 -> re k v = 0 ->
  dot (S k) (p,q) (u,v) = 0 -> dot (S k) (rotate k (p,q)) (u,v) = 0 ->
  dot (S k) (r,s) (u,v) = 0 -> dot (S k) (rotate k (r,s)) (u,v) = 0 ->
  mul (S k) (add (S k) (p,q) (scale (S k) e (rotate k (r,s)))) (u,v) = zero (S k) ->
  mul (S (S k)) ((p,q),(r,s)) ((u,v),scale (S k) (-e) (rotate k (u,v))) = zero (S (S k)).
Proof.
  intros he hp hq hr hs hu hv aa bb a b h.
  cbn [rotate dot fst snd] in a,b. rewrite dot_scale_l in b.
  cbn [rotate dot fst snd] in aa,bb. rewrite dot_scale_l in bb.
  pose proof (symmetric_pure k p u hp hu) as ff.
  pose proof (symmetric_pure k p v hp hv) as gg.
  pose proof (symmetric_pure k q u hq hu) as ii.
  pose proof (symmetric_pure k q v hq hv) as jj.
  assert (mm : dot k q v = - dot k p u) by lra.
  assert (nn : dot k q u = dot k p v) by lra.
  rewrite mm in jj. rewrite nn in ii.
  pose proof (symmetric_pure k r u hr hu) as f.
  pose proof (symmetric_pure k r v hr hv) as g.
  pose proof (symmetric_pure k s u hs hu) as i.
  pose proof (symmetric_pure k s v hs hv) as j.
  assert (m : dot k s v = - dot k r u) by lra.
  assert (n : dot k s u = dot k r v) by lra.
  rewrite m in j. rewrite n in i.
  cbn [rotate mul conjugate scale add fst snd zero] in h |- *.
  injection h as c d.
  revert c d.
  repeat first [rewrite conj_scale | rewrite mul_add_l | rewrite mul_add_r |
    rewrite mul_scale_l | rewrite mul_scale_r | rewrite imaginary_conj by assumption].
  intros c d.
  apply (f_equal2 (@pair (cd (S k)) (cd (S k))));
    apply (f_equal2 (@pair (cd k) (cd k))); apply ext; intros l _;
    apply (f_equal (fun x => coord k x l)) in c,d,f,g,i,j,ff,gg,ii,jj;
    cbn beta in c,d,f,g,i,j,ff,gg,ii,jj; autorewrite with coord in c,d,f,g,i,j,ff,gg,ii,jj |- *;
    destruct he as [he|he]; subst e; lra.
Qed.

Lemma graph_half (w a b x : cd 4) e :
  w <> zero 4 -> mul 4 w a = zero 4 -> mul 4 w b = zero 4 ->
  e = 1 \/ e = -1 -> shifted a b e <> zero 4 -> mul 4 (shifted a b e) x = zero 4 ->
  mul 5 (a,b) (x, scale 4 (-e) (rotate 3 x)) = zero 5.
Proof.
  intros hw ha hb he ne hx.
  assert (k : mul 4 w (shifted a b e) = zero 4).
  { unfold shifted. rewrite mul_add_r, ha, mul_scale_r, (kernel_rotated _ _ hw hb). vec. }
  destruct (kernel_halves _ _ hw ha) as [hp hq].
  destruct (kernel_halves _ _ hw hb) as [hr hs].
  destruct (kernel_halves _ _ ne hx) as [hu hv].
  assert (orth : forall t, mul 4 w t = zero 4 -> dot 4 t x = 0).
  { intros t h. exact (chain_orthogonal _ _ _ _ hw ne k h hx). }
  pose proof (orth _ ha) as h1. pose proof (orth _ (kernel_rotated _ _ hw ha)) as h2.
  pose proof (orth _ hb) as h3. pose proof (orth _ (kernel_rotated _ _ hw hb)) as h4.
  destruct a as [p q], b as [r s], x as [u v].
  exact (graph_product 3 p q r s u v e he hp hq hr hs hu hv h1 h2 h3 h4 hx).
Qed.

(** The opposite graphs combine as (x+y,J(x-y)). *)
Definition kernel_map (x y : cd 4) :=
  add 5 (x, scale 4 1 (rotate 3 x)) (y, scale 4 (-1) (rotate 3 y)).

Theorem graph_inside (w a b x y : cd 4) :
  w <> zero 4 -> mul 4 w a = zero 4 -> mul 4 w b = zero 4 ->
  shifted a b (-1) <> zero 4 -> shifted a b 1 <> zero 4 ->
  mul 4 (shifted a b (-1)) x = zero 4 -> mul 4 (shifted a b 1) y = zero 4 ->
  mul 5 (a,b) (kernel_map x y) = zero 5.
Proof.
  intros hw ha hb hm hp hx hy.
  unfold kernel_map. rewrite mul_add_r. apply eq_trans with (add 5 (zero 5) (zero 5)); [apply f_equal2|vec].
  - pose proof (graph_half w a b x (-1) hw ha hb (or_intror eq_refl) hm hx) as e.
    replace (- -1) with 1 in e by ring. exact e.
  - exact (graph_half w a b y 1 hw ha hb (or_introl eq_refl) hp hy).
Qed.

Lemma graph_zero k (x y : cd (S k)) :
  add (S (S k)) (x, scale (S k) 1 (rotate k x))
    (y, scale (S k) (-1) (rotate k y)) = zero (S (S k)) ->
  x = zero (S k) /\ y = zero (S k).
Proof.
  destruct x as [p q], y as [r s].
  cbn [add scale rotate zero fst snd]. intro h. injection h as a b c d.
  split; apply (f_equal2 (@pair (cd k) (cd k))); apply ext; intros l _;
    apply (f_equal (fun t => coord k t l)) in a,b,c,d;
    cbn beta in a,b,c,d; autorewrite with coord in a,b,c,d |- *; lra.
Qed.

Theorem kernel_map_zero x y : kernel_map x y = zero 5 -> x = zero 4 /\ y = zero 4.
Proof. exact (graph_zero 3 x y). Qed.

Theorem unit_kernel_frame (u v : cd 4) :
  dot 4 u u = 1 -> v <> zero 4 -> mul 4 u v = zero 4 -> image 0 u.
Proof.
  intros unit nv h.
  assert (nu : u <> zero 4) by (intro e; rewrite e, dot_zero_l in unit; lra).
  pose proof (kernel_swap _ _ _ h) as t.
  destruct (kernel_halves _ _ nv t) as [ha hb].
  destruct (direction_flip v u nv nu t) as [norm _].
  assert (pure : re 3 (direction v) = 0).
  { unfold direction. rewrite re_scale, comm_pure. ring. }
  destruct u as [a b].
  pose proof (kernel_graph v a b nv t) as graph.
  assert (eq : N a = N b) by (rewrite graph, oct_norm, norm; ring).
  assert (orth : a @ b = 0).
  { rewrite graph. pose proof (adjoint_l 3 (direction v) b b) as e.
    rewrite (imaginary_conj _ _ pure), mul_scale_l, dot_scale_r, (dot_comm 3 b (direction v ** b)) in e. lra. }
  change (N a + N b = 1) in unit.
  change (re 3 a = 0) in ha. change (re 3 b = 0) in hb.
  exists tt, (scale 4 (2*halfRoot) (a,b)). split.
  - change (frame (scale 3 (2*halfRoot) a, scale 3 (2*halfRoot) b)).
    unfold frame. cbn [fst snd].
    rewrite !re_scale, ha, hb, !dot_scale_l, !dot_scale_r, orth.
    pose proof (Rmult_eq_compat_r (N a) _ _ halfRoot_sq).
    pose proof (Rmult_eq_compat_r (N b) _ _ halfRoot_sq). repeat split; lra.
  - change (scale 4 halfRoot (scale 4 (2*halfRoot) (a,b)) = (a,b)).
    apply ext. intros i _. autorewrite with coord.
    pose proof (Rmult_eq_compat_r (coord 4 (a,b) i) _ _ halfRoot_sq). lra.
Qed.
