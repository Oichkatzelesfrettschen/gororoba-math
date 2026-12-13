(** The diagonal restrictions of the real tower Gram form. *)
From Stdlib Require Import Reals Lra.
Require Import CdTowerDomain.

Module DiagonalRestriction.
Import RTower.
Open Scope R_scope.

Definition form k (a x y : cd k) := dot k (mul k a x) (mul k a y).

Lemma star_pair k a x y :
  dot k (mul k (conjugate k x) a) (mul k (conjugate k y) a) = form k a x y.
Proof.
  unfold form.
  rewrite <- (conj_conj k (mul k (conjugate k y) a)) at 1.
  rewrite <- dot_conj, !conj_mul, !conj_conj.
  rewrite !adjoint_l, conj_conj, conj_mul_left. reflexivity.
Qed.

Lemma norm_swap k x a : form k x a a = form k a x x.
Proof.
  rewrite <- (star_pair k a x x). unfold form.
  rewrite !adjoint_l, conj_conj, conj_mul_left. reflexivity.
Qed.

Lemma right_pair k a x y :
  dot k (mul k x a) (mul k y a) = form k a x y.
Proof.
  pose proof (norm_swap k (add k x y) a) as H.
  pose proof (norm_swap k x a) as X.
  pose proof (norm_swap k y a) as Y.
  unfold form in *.
  rewrite mul_add_l, mul_add_r, !dot_add_l, !dot_add_r in H.
  rewrite (dot_comm k (mul k y a) (mul k x a)),
    (dot_comm k (mul k a y) (mul k a x)) in H.
  unfold RDomain.add in H. lra.
Qed.

Lemma low k (a b x y : cd k) :
  form (S k) (a,b) (x,zero k) (y,zero k) = form k a x y + form k b x y.
Proof.
  unfold form at 1. cbn [mul dot fst snd].
  rewrite conj_zero, !mul_zero_l, scale_zero, !dot_add_l, !dot_add_r,
    !dot_zero_l, !dot_zero_r.
  fold (form k b (conjugate k x) (conjugate k y)).
  rewrite <- (right_pair k b (conjugate k x) (conjugate k y)), star_pair.
  unfold form, RDomain.add, RDomain.zero. unfold RDomain.t. ring.
Qed.

Lemma high k (a b x y : cd k) :
  form (S k) (a,b) (zero k,x) (zero k,y) = form k a x y + form k b x y.
Proof.
  unfold form at 1. cbn [mul dot fst snd].
  rewrite conj_zero, !mul_zero_r, !dot_add_l, !dot_add_r, !dot_zero_l, !dot_zero_r,
    dot_scale_l, dot_scale_r, star_pair, right_pair.
  unfold neg_one, RDomain.add, RDomain.zero, RDomain.mul, RDomain.opp, RDomain.one. unfold RDomain.t. ring.
Qed.

(** The octonion restriction is scalar in both slots. *)
Lemma octonion_form (a x y : cd 3) :
  form 3 a x y = dot 3 a a * dot 3 x y.
Proof.
  unfold form. cbn [dot mul conjugate add scale fst snd].
  unfold neg_one, RDomain.add, RDomain.mul, RDomain.opp, RDomain.one, RDomain.t.
  ring.
Qed.

Lemma split k (x y : cd k) :
  (x,y) = add (S k) (x, zero k) (zero k,y).
Proof.
  cbn [add fst snd]. f_equal; apply ext; intros i _;
    rewrite coord_add, coord_zero; ring.
Qed.

Lemma reflect k (x y : cd k) :
  (x,scale k (-1) y) =
    add (S k) (x,zero k) (scale (S k) (-1) (zero k,y)).
Proof. cbn [scale fst snd]. rewrite scale_zero. apply split. Qed.

(** Reflection of the second octonion takes a kernel vector to a
    solution of the eigenvalue-two equation in bilinear form. *)
Theorem reflected_kernel (a b x y u v : cd 3)
    (unit : dot 3 a a + dot 3 b b = 1)
    (ker : mul 4 (a,b) (x,y) = zero 4) :
    form 4 (a,b) (x,scale 3 (-1) y) (u,v) =
    2 * dot 4 (x,scale 3 (-1) y) (u,v).
Proof.
  rewrite (split 3 x y), mul_add_r in ker.
  pose proof (f_equal (fun z => dot 4 z (mul 4 (a,b) (u,zero 3))) ker) as L.
  pose proof (f_equal (fun z => dot 4 z (mul 4 (a,b) (zero 3,v))) ker) as H.
  cbv beta in L, H.
  rewrite dot_add_l, dot_zero_l in L, H.
  pose proof (low 3 a b x u) as A.
  pose proof (high 3 a b y v) as B.
  rewrite !octonion_form in A, B.
  unfold form in A, B.
  rewrite (reflect 3 x y) at 1. rewrite (split 3 u v) at 1.
  unfold form. rewrite mul_add_r, mul_scale_r, mul_add_r, !dot_add_l,
    !dot_add_r, !dot_scale_l.
  change (dot 4 (x,scale 3 (-1) y) (u,v)) with (dot 3 x u + dot 3 (scale 3 (-1) y) v).
  rewrite dot_scale_l.
  unfold RDomain.add, RDomain.zero, RDomain.mul, RDomain.t in *.
  nra.
Qed.
End DiagonalRestriction.
