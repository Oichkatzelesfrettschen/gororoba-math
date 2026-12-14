(** The two imaginary coefficients of a simultaneous rotation detect
    imbalance. The scalar coefficient measures the signed displacement. *)
From Stdlib Require Import Reals Lra List.
Import ListNotations.
Require Import CdTowerReal CdAnnihilatorSymmetryReal NearbyFrames GramTurn.
Open Scope R_scope.

Lemma square_pure k x : re k x = 0 ->
  mul k x x = scale k (- dot k x x) (one k).
Proof.
  intro h. pose proof (norm_mul_r k x) as e.
  rewrite (imaginary_conj k x h), mul_scale_r in e.
  apply ext. intros i _. apply (f_equal (fun z => coord k z i)) in e.
  cbn beta in e. autorewrite with coord in e |- *. lra.
Qed.

Lemma symmetric_pure k x y : re k x = 0 -> re k y = 0 ->
  add k (mul k x y) (mul k y x) = scale k (-2 * dot k x y) (one k).
Proof.
  intros hx hy.
  assert (h : re k (add k x y) = 0).
  { rewrite <- dot_one_r, dot_add_l, !dot_one_r, hx, hy. ring. }
  pose proof (square_pure k _ h) as e.
  rewrite mul_add_l, !mul_add_r, (square_pure k x hx), (square_pure k y hy),
    dot_add_l, !dot_add_r, (dot_comm k y x) in e.
  apply ext. intros i _. apply (f_equal (fun z => coord k z i)) in e.
  cbn beta in e. autorewrite with coord in e |- *. lra.
Qed.

Local Lemma pair_same k (a b c d : cd k) :
  a = c -> b = d -> (a,b) = (c,d).
Proof. now intros -> ->. Qed.

Theorem turn_product k (p q r s : cd k) :
  re k p = 0 -> re k q = 0 -> re k r = 0 -> re k s = 0 ->
  mul (S (S k)) ((p,q),(r,s)) (rotate k (p,q),rotate k (r,s)) =
    ((zero k, scale k (dot k p p + dot k q q - (dot k r r + dot k s s)) (one k)),
     (scale k (2 * (dot k q r - dot k p s)) (one k),
      scale k (-2 * (dot k p r + dot k q s)) (one k))).
Proof.
  intros hp hq hr hs.
  cbn [rotate mul conjugate scale add fst snd].
  repeat first [rewrite conj_scale | rewrite mul_scale_l | rewrite mul_scale_r |
    rewrite imaginary_conj by assumption | rewrite square_pure by assumption].
  pose proof (symmetric_pure k p s hp hs) as a.
  pose proof (symmetric_pure k q r hq hr) as b.
  pose proof (symmetric_pure k p r hp hr) as c.
  pose proof (symmetric_pure k q s hq hs) as d.
  apply (pair_same (S k)); apply (pair_same k); apply ext; intros i _;
    apply (f_equal (fun z => coord k z i)) in a,b,c,d;
    cbn beta in a,b,c,d; autorewrite with coord in a,b,c,d |- *; lra.
Qed.

Lemma kernel_pure k (a b x y : cd k) :
  (a,b) <> zero (S k) -> mul (S k) (a,b) (x,y) = zero (S k) ->
  re k x = 0 /\ re k y = 0.
Proof.
  intros ne h.
  pose proof (annihilator_orthogonal k _ _ ne h) as [u v].
  rewrite dot_one_r in u. rewrite dot_i_unit in v. exact (conj u v).
Qed.

Lemma kernel_rotate k (a b x y : cd k) :
  re k a = 0 -> re k b = 0 ->
  (a,b) <> zero (S k) -> mul (S k) (a,b) (x,y) = zero (S k) ->
  mul (S k) (a,b) (rotate k (x,y)) = zero (S k).
Proof.
  intros ha hb ne h. destruct (kernel_pure k a b x y ne h) as [hx hy].
  pose proof (kernel_swap _ _ _ h) as e.
  cbn [rotate mul zero fst snd] in e |- *.
  injection e as u v.
  rewrite (imaginary_conj k b hb), mul_scale_l in u.
  rewrite (imaginary_conj k a ha), mul_scale_r in v.
  apply (f_equal (conjugate k)) in v.
  rewrite conj_add, conj_scale, !conj_mul, (imaginary_conj k x hx), (imaginary_conj k b hb),
    (imaginary_conj k a ha), (imaginary_conj k y hy), !mul_scale_l, !mul_scale_r, conj_zero in v.
  rewrite conj_scale, (imaginary_conj k x hx), (imaginary_conj k y hy),
    !mul_scale_l, mul_scale_r.
  apply (pair_same k); apply ext; intros i _;
    apply (f_equal (fun z => coord k z i)) in u,v;
    cbn beta in u,v; autorewrite with coord in u,v |- *; lra.
Qed.

Lemma rotation_cut k (p q r s : cd k) (x y : cd (S k)) :
  re k p = 0 -> re k q = 0 -> re k r = 0 -> re k s = 0 ->
  ((p,q),(r,s)) <> zero (S (S k)) ->
  mul (S (S k)) ((p,q),(r,s)) (x,y) = zero (S (S k)) ->
  (dot (S k) (p,q) (p,q) - dot (S k) (r,s) (r,s)) * re k (snd x) +
    (-2 * dot (S k) (p,q) (r,s)) * re k (snd y) = 0.
Proof.
  intros hp hq hr hs ne h.
  destruct (kernel_pure (S k) (p,q) (r,s) x y ne h) as [hx hy].
  pose proof (adjoint_l (S (S k)) ((p,q),(r,s)) (rotate k (p,q),rotate k (r,s)) (x,y)) as e.
  rewrite (conj_left_zero _ _ _ h), dot_zero_r, (turn_product k p q r s hp hq hr hs) in e.
  destruct x as [u v], y as [w z].
  cbn [dot fst snd re] in e,hy |- *.
  rewrite dot_zero_l, !dot_scale_l, !(dot_comm k (one k)), !dot_one_r, hy in e. lra.
Qed.

Lemma two_cuts (a b x y : R) :
  a * x + b * y = 0 -> a * y + b * (-1 * x) = 0 ->
  ~ (a = 0 /\ b = 0) -> x = 0 /\ y = 0.
Proof.
  intros h j ne.
  assert (d : a*a + b*b <> 0) by (intro e; apply ne; split; nra).
  split; apply (Rmult_eq_reg_l (a*a+b*b)); try exact d.
  - pose proof (Rmult_eq_compat_l a _ _ h). pose proof (Rmult_eq_compat_l b _ _ j). lra.
  - pose proof (Rmult_eq_compat_l b _ _ h). pose proof (Rmult_eq_compat_l a _ _ j). lra.
Qed.

Theorem unbalanced_cuts k (p q r s : cd k) (x y : cd (S k)) :
  re k p = 0 -> re k q = 0 -> re k r = 0 -> re k s = 0 ->
  ~ (dot (S k) (p,q) (p,q) = dot (S k) (r,s) (r,s) /\ dot (S k) (p,q) (r,s) = 0) ->
  ((p,q),(r,s)) <> zero (S (S k)) ->
  mul (S (S k)) ((p,q),(r,s)) (x,y) = zero (S (S k)) ->
  re k (snd x) = 0 /\ re k (snd y) = 0.
Proof.
  intros hp hq hr hs ne nz h.
  pose proof (kernel_rotate (S k) (p,q) (r,s) x y hp hr nz h) as j.
  pose proof (rotation_cut k p q r s y (scale (S k) (-1) x) hp hq hr hs nz j) as e.
  cbn [scale snd] in e.
  rewrite <- (dot_one_r k (scale k _ _)), dot_scale_l, dot_one_r in e.
  eapply two_cuts; [exact (rotation_cut k p q r s x y hp hq hr hs nz h)|exact e|].
  intros [a b]. apply ne. split; lra.
Qed.

Lemma split_two k (p q r s u v w z : cd k) e :
  e = 1 \/ e = -1 ->
  re k p = 0 -> re k q = 0 -> re k r = 0 -> re k s = 0 ->
  ~ (dot (S k) (p,q) (p,q) = dot (S k) (r,s) (r,s) /\ dot (S k) (p,q) (r,s) = 0) ->
  ((p,q),(r,s)) <> zero (S (S k)) ->
  mul (S (S k)) ((p,q),(r,s)) ((u,v),(w,z)) = zero (S (S k)) ->
  dot k z p = dot k w q -> dot k z r = dot k w s ->
  mul (S k) (turn k e p q r s) (turn k e u v w z) = zero (S k).
Proof.
  intros he hp hq hr hs ne nz h h1 h2.
  destruct (unbalanced_cuts k p q r s (u,v) (w,z) hp hq hr hs ne nz h) as [hv hz].
  destruct (kernel_pure (S k) (p,q) (r,s) (u,v) (w,z) nz h) as [hu hw].
  cbn [snd fst re] in hu,hv,hw,hz.
  pose proof (symmetric_pure k z p hz hp) as f.
  pose proof (symmetric_pure k w q hw hq) as g.
  pose proof (symmetric_pure k z r hz hr) as i.
  pose proof (symmetric_pure k w s hw hs) as j.
  rewrite h1 in f. rewrite h2 in i.
  cbn [turn mul conjugate scale add fst snd zero] in h |- *.
  injection h as a b c d.
  revert a b c d.
  repeat first [rewrite conj_add | rewrite conj_scale |
    rewrite mul_add_l | rewrite mul_add_r | rewrite mul_scale_l | rewrite mul_scale_r |
    rewrite imaginary_conj by assumption].
  intros a b c d.
  apply (pair_same k); apply ext; intros l _;
    apply (f_equal (fun x => coord k x l)) in a,b,c,d,f,g,i,j;
    cbn beta in a,b,c,d,f,g,i,j; autorewrite with coord in a,b,c,d,f,g,i,j |- *;
    destruct he as [he|he]; subst e; lra.
Qed.

Definition difference_test k (p q : cd k) : cd (S (S k)) :=
  (zero (S k), (scale k (-1) q,p)).

Lemma difference_eq k (p q u v w z : cd k) :
  dot (S (S k)) ((u,v),(w,z)) (difference_test k p q) = 0 ->
  dot k z p = dot k w q.
Proof.
  cbn [difference_test dot zero fst snd].
  rewrite !dot_zero_r, dot_scale_r. lra.
Qed.

Theorem unbalanced_tests k (p q r s : cd k) l h :
  re k p = 0 -> re k q = 0 -> re k r = 0 -> re k s = 0 ->
  ~ (dot (S k) (p,q) (p,q) = dot (S k) (r,s) (r,s) /\ dot (S k) (p,q) (r,s) = 0) ->
  ((p,q),(r,s)) <> zero (S (S k)) ->
  separates (S k) (turn k 1 p q r s) l ->
  separates (S k) (turn k (-1) p q r s) h ->
  exists tests, separates (S (S k)) ((p,q),(r,s)) tests /\
    length tests = (2 + length l + length h)%nat.
Proof.
  intros hp hq hr hs ne nz hl hh.
  exists (difference_test k p q :: difference_test k r s ::
    map (pull k 1) l ++ map (pull k (-1)) h).
  split; [|cbn [length]; rewrite length_app, !length_map; reflexivity].
  intros [[u v] [w z]] hx ht.
  assert (both : forall e, e = 1 \/ e = -1 ->
      mul (S k) (turn k e p q r s) (turn k e u v w z) = zero (S k)).
  { intros e he. apply (split_two k p q r s u v w z e he hp hq hr hs ne nz hx);
      apply (difference_eq k _ _ u v w z); apply ht; cbn [In]; auto. }
  apply turn_injective.
  - apply hl; [apply both; now left|].
    intros t hi. rewrite <- pull_dot. apply ht. right. right.
    apply in_or_app. left. now apply in_map.
  - apply hh; [apply both; now right|].
    intros t hi. rewrite <- pull_dot. apply ht. right. right.
    apply in_or_app. right. now apply in_map.
Qed.

Lemma outer_product k (a b : cd k) : re k a = 0 -> re k b = 0 ->
  mul (S k) (a,b) (rotate k (a,b)) =
    (zero k, scale k (dot k a a + dot k b b) (one k)).
Proof.
  intros ha hb. cbn [rotate mul fst snd].
  rewrite conj_scale, (imaginary_conj k a ha), (imaginary_conj k b hb),
    !mul_scale_l, mul_scale_r, (square_pure k a ha), (square_pure k b hb).
  apply (pair_same k); vec.
Qed.

Lemma balanced_product k (p q r s : cd k) :
  re k p = 0 -> re k q = 0 -> re k r = 0 -> re k s = 0 ->
  dot (S k) (p,q) (p,q) = dot (S k) (r,s) (r,s) ->
  dot (S k) (p,q) (r,s) = 0 ->
  mul (S (S k)) ((p,q),(r,s)) (rotate k (p,q),rotate k (r,s)) =
    (zero (S k), scale (S k) (2 * dot (S k) (rotate k (p,q)) (r,s)) (one (S k))).
Proof.
  intros hp hq hr hs h g. rewrite (turn_product k p q r s hp hq hr hs).
  cbn [dot rotate fst snd] in h,g |- *. rewrite dot_scale_l, h, g.
  cbn [scale zero one fst snd]. apply (pair_same (S k)); apply (pair_same k); vec.
Qed.

(** Project the simultaneous rotation off the outer rotation.
    The first half detects strictness when the two signs are excluded. *)
Theorem balanced_witness k (a b : cd (S k)) :
  re k (fst a) = 0 -> re k (snd a) = 0 -> re k (fst b) = 0 -> re k (snd b) = 0 ->
  dot (S k) a a = dot (S k) b b -> dot (S k) a b = 0 ->
  (a,b) <> zero (S (S k)) ->
  b <> rotate k a -> b <> scale (S k) (-1) (rotate k a) ->
  exists c y, add (S k) (rotate k a) (scale (S k) c b) <> zero (S k) /\
    mul (S (S k)) (a,b) (add (S k) (rotate k a) (scale (S k) c b),y) = zero (S (S k)).
Proof.
  intros hp hq hr hs h g ne plus minus.
  assert (bn : b <> zero (S k)).
  { intro e. subst b. rewrite dot_zero_l in h. apply ne.
    rewrite (dot_self_zero _ _ h). reflexivity. }
  pose proof (dot_self_pos _ _ bn) as pos.
  set (c := - dot (S k) (rotate k a) b / dot (S k) b b).
  exists c, (add (S k) (rotate k b) (scale (S k) c (scale (S k) (-1) a))).
  split.
  - intro z.
    assert (e : rotate k a = scale (S k) (-c) b).
    { apply ext. intros i _. apply (f_equal (fun t => coord (S k) t i)) in z.
      cbn beta in z. autorewrite with coord in z |- *. lra. }
    pose proof (rotate_dot k a a) as d. rewrite e, dot_scale_l, dot_scale_r, h in d.
    assert (j : (c-1)*(c+1) = 0).
    { apply (Rmult_eq_reg_l (dot (S k) b b)); lra. }
    destruct (Rmult_integral _ _ j) as [j'|j'].
    + apply minus. rewrite e. replace c with 1 by lra. vec.
    + apply plus. rewrite e. replace c with (-1) by lra. vec.
  - change (mul (S (S k)) (a,b) (add (S (S k)) (rotate k a,rotate k b)
      (scale (S (S k)) c (rotate (S k) (a,b)))) = zero (S (S k))).
    rewrite mul_add_r, mul_scale_r, (outer_product (S k) a b hp hr).
    assert (j : 2 * dot (S k) (rotate k a) b + c * (dot (S k) a a + dot (S k) b b) = 0).
    { rewrite h. unfold c. field. lra. }
    assert (bp : mul (S (S k)) (a,b) (rotate k a,rotate k b) =
      (zero (S k), scale (S k) (2 * dot (S k) (rotate k a) b) (one (S k)))).
    { destruct a as [p q], b as [r s]. exact (balanced_product k p q r s hp hq hr hs h g). }
    rewrite bp.
    change ((add (S k) (zero (S k)) (scale (S k) c (zero (S k))),
      add (S k) (scale (S k) (2 * dot (S k) (rotate k a) b) (one (S k)))
        (scale (S k) c (scale (S k) (dot (S k) a a + dot (S k) b b)
          (one (S k))))) = zero (S (S k))).
    apply (pair_same (S k)); [vec|].
    apply ext. intros i _. autorewrite with coord.
    pose proof (Rmult_eq_compat_r (coord (S k) (one (S k)) i) _ _ j). lra.
Qed.
