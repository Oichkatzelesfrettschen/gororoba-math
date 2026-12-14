(** Opposite rotations of a parent kernel vector in the real pair tower.
    The four orthogonality equations cancel the scalar error terms. *)
From Stdlib Require Import Reals Lia Lra.
Require Import CdTowerReal CdAnnihilatorSymmetryReal.
Open Scope R_scope.


Lemma anti k a b : re k a = 0 -> re k b = 0 -> dot k b a = 0 ->
    mul k b a = scale k (-1) (mul k a b).
Proof.
  intros ha hb h.
  assert (hp : re k (mul k a b) = 0).
  { rewrite <- dot_one_r, adjoint_l, mul_one_r, (imaginary_conj k a ha),
      dot_scale_r, h. ring. }
  pose proof (imaginary_conj k (mul k a b) hp) as e.
  rewrite conj_mul, (imaginary_conj k a ha), (imaginary_conj k b hb),
    mul_scale_l, mul_scale_r in e.
  rewrite <- e. vec.
Qed.

Definition turn k (e : R) (p q r s : cd k) : cd (S k) :=
  (add k p (scale k e s), add k q (scale k (-e) r)).

Theorem split k (p q r s u v w z : cd k) e :
    e = 1 \/ e = -1 ->
    re k p = 0 -> re k q = 0 -> re k r = 0 -> re k s = 0 ->
    re k u = 0 -> re k v = 0 -> re k w = 0 -> re k z = 0 ->
    dot k z p = 0 -> dot k w q = 0 -> dot k w s = 0 -> dot k z r = 0 ->
    mul (S (S k)) ((p,q),(r,s)) ((u,v),(w,z)) = zero (S (S k)) ->
    mul (S k) (turn k e p q r s) (turn k e u v w z) = zero (S k).
Proof.
  intros he hp hq hr hs hu hv hw hz hpz hqw hsw hrz h.
  cbn [turn mul conjugate scale add fst snd zero] in h |- *.
  injection h as a b c d.
  revert a b c d.
  repeat first [rewrite conj_add | rewrite conj_scale |
    rewrite mul_add_l | rewrite mul_add_r | rewrite mul_scale_l | rewrite mul_scale_r |
    rewrite imaginary_conj by assumption | rewrite (anti k p z hp hz hpz) |
    rewrite (anti k q w hq hw hqw) | rewrite (anti k s w hs hw hsw) |
    rewrite (anti k r z hr hz hrz)].
  intros a b c d.
  f_equal; apply ext; intros i _;
    apply (f_equal (fun x => coord k x i)) in a,b,c,d;
    cbn beta in a,b,c,d; autorewrite with coord in a,b,c,d |- *;
    destruct he as [he|he]; subst e; lra.
Qed.

(** A nonzero parent forces the first coordinates of both halves
    of its kernel vector to be pure. Only six scalar cuts remain. *)
Theorem six_cuts k (p q r s u v w z : cd k) :
    ((p,q),(r,s)) <> zero (S (S k)) ->
    re k p = 0 -> re k q = 0 -> re k r = 0 -> re k s = 0 ->
    mul (S (S k)) ((p,q),(r,s)) ((u,v),(w,z)) = zero (S (S k)) ->
    re k v = 0 -> re k z = 0 ->
    dot k z p = 0 -> dot k w q = 0 -> dot k w s = 0 -> dot k z r = 0 ->
    forall e, e = 1 \/ e = -1 ->
      mul (S k) (turn k e p q r s) (turn k e u v w z) = zero (S k).
Proof.
  intros ne hp hq hr hs h hv hz hpz hqw hsw hrz e he.
  destruct (annihilator_orthogonal (S k) _ _ ne h) as [hu hw].
  rewrite dot_one_r in hu. rewrite dot_i_unit in hw.
  exact (split k p q r s u v w z e he hp hq hr hs hu hv hw hz hpz hqw hsw hrz h).
Qed.

Theorem turn_injective k (u v w z : cd k) :
    turn k 1 u v w z = zero (S k) ->
    turn k (-1) u v w z = zero (S k) ->
    ((u,v),(w,z)) = zero (S (S k)).
Proof.
  unfold turn. cbn [zero]. intros a b. injection a as a c. injection b as b d.
  enough (u = zero k /\ v = zero k /\ w = zero k /\ z = zero k) as [-> [-> [-> ->]]] by reflexivity.
  repeat split; apply ext; intros i _;
    apply (f_equal (fun x => coord k x i)) in a,b,c,d;
    cbn beta in a,b,c,d; autorewrite with coord in a,b,c,d |- *; lra.
Qed.

Theorem rank_gap (n d parent left right : nat) :
    (parent + 16 + 4*n = 2*d)%nat ->
    (left + 12 + 4*n <= d)%nat ->
    (right + 12 + 4*n <= d)%nat ->
    (left + right + 6 < parent)%nat.
Proof. lia. Qed.
