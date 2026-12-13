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
End DiagonalRestriction.
