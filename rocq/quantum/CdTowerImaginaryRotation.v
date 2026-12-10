(** Left multiplication by the adjoined unit rotates a pair of imaginary
    elements. For k = 3, the two signs give the partners (v,-u) and (-v,u)
    of the sedenion (u,v) in the pathion equality families. These are the
    two coordinate forms in Biss, Dugger and Isaksen, Large Annihilators
    in Cayley-Dickson Algebras, Corollary 14.7 (journal p. 657). *)
From Stdlib Require Import Reals.
Require Import CdTowerDomain.
Module ImaginaryRotation.
Import RTower.
Local Open Scope R_scope.

Lemma negate_twice k (x : cd k) : scale k neg_one (scale k neg_one x) = x.
Proof.
  apply ext. intros i _. rewrite !coord_scale.
  match goal with |- ?a = ?b => change (@eq R a b) end.
  unfold neg_one, RDomain.opp, RDomain.mul, RDomain.one. ring.
Qed.

Theorem adjoined_unit_rotates k (u v : cd k) :
  re k u = 0 -> re k v = 0 ->
  mul (S k) (i_unit k) (u,v) = (v, scale k neg_one u).
Proof.
  intros Hu Hv. cbn [i_unit mul fst snd].
  rewrite !mul_zero_l, !mul_zero_r, !mul_one_l, !mul_one_r.
  rewrite !imaginary_conj by assumption. f_equal; apply ext; intros i _;
    autorewrite with domain_coord;
    match goal with |- ?a = ?b => change (@eq R a b) end;
    unfold neg_one, RDomain.add, RDomain.opp, RDomain.mul, RDomain.zero, RDomain.one;
    ring.
Qed.

Corollary opposite_partner k (u v : cd k) :
  re k u = 0 -> re k v = 0 ->
  scale (S k) neg_one (mul (S k) (i_unit k) (u,v)) = (scale k neg_one v, u).
Proof.
  intros Hu Hv. rewrite adjoined_unit_rotates by assumption.
  cbn [scale fst snd]. now rewrite negate_twice.
Qed.
End ImaginaryRotation.
