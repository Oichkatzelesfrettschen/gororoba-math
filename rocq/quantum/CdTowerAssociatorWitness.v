(** A common witness for the middle and last associator slots.
    associates k x y z tests the triple (x,z,y). The equalities below
    detect opposite signs in the basis table. Interpreting them as
    unequal products requires that the two signs remain distinct. *)

From Stdlib Require Import PeanoNat Bool Lia Btauto.
Require Import CdTowerRing CdTowerBasisBridge CdTowerTwoTermRecursion CdTowerAssociatorSpace.
Import TowerSign TwoTermRecursion AssociatorSign.

Module AssociatorWitness.

Definition both k a b c :=
  associates k a b c = false /\ associates k a c b = false.

Section Plane.
Variables k a b : nat.
Hypothesis Ha : a < 2 ^ k.
Hypothesis Hb : b < 2 ^ k.
Hypothesis A : a <> 0.
Hypothesis B : b <> 0.
Hypothesis N : a <> b.

(** Reduce the doubled signs to the two lower axes and their XOR. *)
Local Ltac expand_sign :=
  pose proof (pow2_pos k) as Hz;
  pose proof (CdTowerBasisSign.lxor_lt k a b Ha Hb) as Hab;
  unfold both, associates;
  rewrite !lxor_cons by assumption;
  rewrite ?Nat.lxor_0_r, ?Nat.lxor_0_l, ?Nat.lxor_nilpotent, ?(Nat.lxor_comm b a);
  rewrite !neg_sign_cons by assumption;
  rewrite ?neg_sign_zero_l, ?neg_sign_zero_r;
  unfold tr;
  rewrite ?Nat.eqb_refl, ?(proj2 (Nat.eqb_neq _ _) A), ?(proj2 (Nat.eqb_neq _ _) B),
    ?(proj2 (Nat.eqb_neq _ _) N), ?(Nat.eqb_sym b a), ?(proj2 (Nat.eqb_neq _ _) N),
    ?(lxor_eqb_move a b 0), ?Nat.lxor_0_l, ?(proj2 (Nat.eqb_neq _ _) N).

Lemma top I J : both (S k) (cons k I a) (cons k J b) (cons k true 0).
Proof.
  expand_sign. destruct I, J, (neg_sign k a b); split; reflexivity.
Qed.
Lemma first J : both (S k) (cons k true 0) (cons k J a) (cons k false b).
Proof.
  expand_sign. destruct J, (neg_sign k a b), (neg_sign k b a); split; reflexivity.
Qed.

Lemma second I : both (S k) (cons k I a) (cons k true 0) (cons k false b).
Proof.
  expand_sign. destruct I, (neg_sign k a b), (neg_sign k b a); split; reflexivity.
Qed.

Lemma equal_low I : both (S k) (cons k I a) (cons k (negb I) a) (cons k false b).
Proof.
  expand_sign. rewrite neg_sign_self, neg_sign_xor_right by assumption.
  assert (H0 : Nat.lxor a b <> 0).
  { intro E. apply N. replace a with (Nat.lxor (Nat.lxor a b) b) by xbits.
    rewrite E, Nat.lxor_0_l. reflexivity. }
  assert (H1 : a <> Nat.lxor a b).
  { intro E. apply B. replace b with (Nat.lxor a (Nat.lxor a b)) by xbits.
    rewrite <- E, Nat.lxor_nilpotent. reflexivity. }
  rewrite (neg_sign_swap k a (Nat.lxor a b)), (neg_sign_swap k a b), neg_sign_xor_right
    by assumption.
  rewrite (Nat.eqb_sym (Nat.lxor a b) a), (proj2 (Nat.eqb_neq _ _) H1),
    (proj2 (Nat.eqb_neq _ _) A).
  destruct I, (neg_sign k a b); split; reflexivity.
Qed.
End Plane.

Lemma other k (hk : 2 <= k) a :
  exists b, b < 2 ^ k /\ b <> 0 /\ a <> b.
Proof.
  assert (H : 2 ^ 2 <= 2 ^ k) by (apply Nat.pow_le_mono_r; lia).
  change (4 <= 2 ^ k) in H.
  destruct (Nat.eq_dec a 1); [exists 2 | exists 1]; lia.
Qed.

Lemma parts k x (Hx : x < 2 ^ (S k)) :
  exists i a, a < 2 ^ k /\ x = cons k i a.
Proof.
  destruct (cons_view k x Hx) as [H E]. eexists. eexists. split; [exact H | exact E].
Qed.

Theorem common_witness k (hk : 3 <= k) x y
    (Hx : x < 2 ^ k) (Hy : y < 2 ^ k) (X : x <> 0) (Y : y <> 0) (N : x <> y) :
  exists z, z < 2 ^ k /\ both k x y z.
Proof.
  destruct k as [|k]; [lia |].
  destruct (parts k x Hx) as [I [a [Ha ->]]].
  destruct (parts k y Hy) as [J [b [Hb ->]]].
  destruct (Nat.eq_dec a 0) as [-> | A].
  - destruct I; [|contradiction].
    assert (B : b <> 0) by (intros ->; destruct J; contradiction).
    destruct (other k (ltac:(lia)) b) as [c [Hc [C D]]].
    exists (cons k false c). split; [apply cons_lt; assumption | apply first; assumption].
  - destruct (Nat.eq_dec b 0) as [-> | B].
    + destruct J; [|contradiction].
      destruct (other k (ltac:(lia)) a) as [c [Hc [C D]]].
      exists (cons k false c). split; [apply cons_lt; assumption | apply second; assumption].
    + destruct (Nat.eq_dec a b) as [<- | D].
      * assert (E : J = negb I) by (destruct I, J; try reflexivity; contradiction).
        rewrite E. destruct (other k (ltac:(lia)) a) as [c [Hc [C D]]].
        exists (cons k false c). split; [apply cons_lt; assumption | apply equal_low; assumption].
      * exists (cons k true 0). split; [apply cons_lt, pow2_pos | apply top; assumption].
Qed.

Theorem quaternion_boundary x y z :
  x < 4 -> y < 4 -> z < 4 -> associates 2 x y z = true.
Proof.
  intros Hx Hy Hz.
  destruct x as [|[|[|[|x]]]]; [ | | | | lia ];
    destruct y as [|[|[|[|y]]]]; try lia;
    destruct z as [|[|[|[|z]]]]; try reflexivity; lia.
Qed.

Module Products (D : CommutativeRing).
Module A := AssociatorSpaceBridge D.
Import A A.NB.MB.BB.B A.NB.MB.BB.B.T.

Definition fails k x y z :=
  mul k (mul k (basis k x) (basis k y)) (basis k z) <>
    mul k (basis k x) (mul k (basis k y) (basis k z)).

Lemma sign_failure (H : D.one <> D.opp D.one) k x y z
    (Hx : x < 2 ^ k) (Hy : y < 2 ^ k) (Hz : z < 2 ^ k)
    (E : associates k x z y = false) : fails k x y z.
Proof.
  intro P.
  pose proof (f_equal (fun v => coord k v (Nat.lxor (Nat.lxor x y) z)) P) as C.
  cbv beta in C.
  rewrite coord_assoc_left, coord_assoc_right, coord_basis, Nat.eqb_refl in C by assumption.
  unfold associates in E. unfold sg in C.
  destruct (xorb (neg_sign k x y) (neg_sign k (Nat.lxor x y) z)),
    (xorb (neg_sign k y z) (neg_sign k x (Nat.lxor y z))); cbn in E; congruence.
Qed.

Theorem common_failure (H : D.one <> D.opp D.one) k (hk : 3 <= k) x y
    (Hx : x < 2 ^ k) (Hy : y < 2 ^ k) (X : x <> 0) (Y : y <> 0) (N : x <> y) :
  exists z, z < 2 ^ k /\ fails k x z y /\ fails k x y z.
Proof.
  destruct (common_witness k hk x y Hx Hy X Y N) as [z [Hz [P Q]]].
  exists z. split; [exact Hz |]. split; apply sign_failure; assumption.
Qed.

End Products.
End AssociatorWitness.
