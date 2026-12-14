(** Real specialization of odd_shift_zero and even_shift_injective in
    lean/GororobaMath/CayleyDickson/DerivationRestriction.lean.
    The lower level k starts at three. The leading bit of the shift
    selects cross_zero (true) or same_half_zero (false). The coefficients
    are the entries of F, with the equations supplied by leibniz_iff.
    Bounded naturals represent unsigned BitVec values. The low restriction
    in same_half_zero concerns the selected shift only.

    Pairing two rows eliminates the off-axis terms by the middle-slot
    sign failure. At zero lower shift, regrouping the XOR of three
    independent indices gives twice a difference, then three times the
    common value. A shift preserving halves uses the last-slot failure
    to eliminate its one possible upper coefficient. *)

From Stdlib Require Import List Reals Lra Lia PeanoNat Bool Btauto ZArith.
Require Import CdTowerDomain CdTowerBasisBridge CdTowerTwoTermRecursion
  CdTowerAssociatorSpace CdTowerShiftEquation CdTowerAssociatorWitness.
Import TowerSign TwoTermRecursion AssociatorSign AssociatorWitness.

Module CrossRows.
Module Sh := ShiftEquation RDomain.
Import Sh Sh.A Sh.A.NB.MB.BB Sh.A.NB.MB.BB.B Sh.A.NB.MB.BB.B.T.

Lemma regular : Sh.A.NB.two_regular.
Proof.
  intros a b. unfold two, RDomain.mul, RDomain.add, RDomain.one. lra.
Qed.

Lemma flip k i j (Hi : i < 2 ^ k) (Hj : j < 2 ^ k) (J : j <> 0) :
  neg_sign k (Nat.lxor i j) j = negb (neg_sign k i j).
Proof.
  pose proof (CdTowerBasisSign.sigma_right_involution k i j Hi Hj J) as E.
  destruct (sign_cases k i j) as [[P Q]|[P Q]],
    (sign_cases k (Nat.lxor i j) j) as [[U V]|[U V]];
    rewrite Q, V in E; rewrite U, P; try reflexivity; discriminate.
Qed.

Definition s k i j : R := if neg_sign k i j then (-1)%R else 1%R.

Lemma outside k (hk : 3 <= k) i j :
  exists x, x < 2 ^ k /\ x <> 0 /\ x <> i /\ x <> j /\ x <> Nat.lxor i j.
Proof.
  assert (H : 2 ^ 3 <= 2 ^ k) by (apply Nat.pow_le_mono_r; lia).
  change (8 <= 2 ^ k) in H.
  set (bad := 0 :: i :: j :: Nat.lxor i j :: nil).
  assert (pick : forall l, incl l bad \/ exists x, In x l /\ ~ In x bad).
  { induction l as [|x l [L | [y [Y N]]]].
    - left. intros v V. contradiction.
    - destruct (in_dec Nat.eq_dec x bad) as [X | X].
      + left. intros v [<- | V]; [exact X | exact (L _ V)].
      + right. exists x. split; [left; reflexivity | exact X].
    - right. exists y. split; [right; exact Y | exact N]. }
  destruct (pick (seq 0 (2 ^ k))) as [U | [x [V W]]].
  - pose proof (NoDup_incl_length (seq_NoDup _ _) U) as V.
    rewrite length_seq in V. unfold bad in V. cbn [length] in V. lia.
  - apply in_seq in V. unfold bad in W. cbn in W.
    exists x. split; [lia | intuition congruence].
Qed.

Section Rows.
Variables k p : nat.
Hypotheses (hk : 3 <= k) (Hp : p < 2 ^ k).
Variable F : cd (S k) -> cd (S k).
Let P := cons k true p.
Let d := entry (S k) F P.
Hypothesis Eq : forall q i j, q < 2 ^ (S k) -> i < 2 ^ (S k) -> j < 2 ^ (S k) ->
  equation (S k) F q i j.

Lemma row_low i j (Hi : i < 2 ^ k) (Hj : j < 2 ^ k) (J : j <> 0) :
  (s k i j * d (Nat.lxor i j) =
   - s k (Nat.lxor i p) j * d i + s k (Nat.lxor j p) i * d j)%R.
Proof.
  pose proof (Eq P _ _ (cons_lt k true p Hp) (cons_lt k false i Hi) (cons_lt k false j Hj)) as M.
  unfold equation, ring_sign, P in M.
  rewrite !lxor_cons in M by assumption.
  rewrite !neg_sign_cons in M by (try apply CdTowerBasisSign.lxor_lt; assumption).
  cbn [andb xorb] in M. rewrite !Bool.xorb_false_r in M.
  rewrite <- (neg_sign_swap_xor k i (Nat.lxor j p)) in M
    by (try apply CdTowerBasisSign.lxor_lt; assumption).
  rewrite (proj2 (Nat.eqb_neq _ _) J) in M.
  unfold s, d, P, sg, neg_one, RDomain.mul, RDomain.add, RDomain.one, RDomain.opp in *.
  destruct (neg_sign k i j), (neg_sign k (Nat.lxor i p) j), (neg_sign k (Nat.lxor j p) i);
    cbn [cons xorb negb] in M |- *; lra.
Qed.

Lemma off_axis (Hp0 : p <> 0) j (Hj : j < 2 ^ k) (J : j <> 0) (D : j <> p) :
  d j = 0%R.
Proof.
  pose proof (CdTowerBasisSign.lxor_lt k j p Hj Hp) as Hjp.
  assert (A : Nat.lxor j p <> 0).
  { intro e. apply D. replace j with (Nat.lxor (Nat.lxor j p) p) by xbits.
    now rewrite e, Nat.lxor_0_l. }
  assert (B : Nat.lxor j p <> j).
  { intro e. apply Hp0. replace p with (Nat.lxor j (Nat.lxor j p)) by xbits.
    now rewrite e, Nat.lxor_nilpotent. }
  destruct (common_witness k hk _ _ Hjp Hj A J B) as [i [Hi [Q _]]].
  pose proof (CdTowerBasisSign.lxor_lt k i j Hi Hj) as Hij.
  pose proof (CdTowerBasisSign.lxor_lt k i p Hi Hp) as Hip.
  pose proof (row_low i j Hi Hj J) as M.
  pose proof (row_low _ j Hij Hj J) as N.
  unfold associates in Q. unfold s in M, N.
  replace (Nat.lxor (Nat.lxor j p) i) with (Nat.lxor (Nat.lxor i p) j) in Q by xbits.
  replace (Nat.lxor (Nat.lxor i j) p) with (Nat.lxor (Nat.lxor i p) j) in N by xbits.
  replace (Nat.lxor (Nat.lxor i j) j) with i in N by xbits.
  rewrite (flip _ _ _ Hip Hj J) in Q, N. rewrite (flip _ _ _ Hi Hj J) in N.
  destruct (neg_sign k i j), (neg_sign k (Nat.lxor i p) j),
    (neg_sign k (Nat.lxor j p) i), (neg_sign k (Nat.lxor j p) (Nat.lxor i j));
    cbn [negb xorb Bool.eqb] in *; try discriminate; lra.
Qed.
Lemma line (Z : p = 0) i j (Hi : i < 2 ^ k) (Hj : j < 2 ^ k)
    (I : i <> 0) (J : j <> 0) (N : i <> j) :
  d (Nat.lxor i j) = (- d i - d j)%R.
Proof.
  pose proof (row_low i j Hi Hj J) as M.
  unfold s in M. rewrite Z, !Nat.lxor_0_r, (neg_sign_swap k i j Hi Hj I J N) in M.
  destruct (neg_sign k i j); cbn [negb] in M; lra.
Qed.

Lemma xor_ne a b : a <> b -> Nat.lxor a b <> 0.
Proof.
  intros N H. apply N. replace a with (Nat.lxor (Nat.lxor a b) b) by xbits.
  now rewrite H, Nat.lxor_0_l.
Qed.

Lemma same (Z : p = 0) i j (Hi : i < 2 ^ k) (Hj : j < 2 ^ k)
    (I : i <> 0) (J : j <> 0) : d i = d j.
Proof.
  destruct (outside k hk i j) as [x [Hx [X [Xi [Xj Xij]]]]].
  pose proof (CdTowerBasisSign.lxor_lt k i x Hi Hx) as Hix.
  pose proof (CdTowerBasisSign.lxor_lt k x j Hx Hj) as Hxj.
  assert (L : Nat.lxor i x <> j).
  { intro e. apply Xij. rewrite <- e. xbits. }
  assert (R : i <> Nat.lxor x j).
  { intro e. apply Xij. rewrite e. xbits. }
  pose proof (line Z _ _ Hix Hj (xor_ne i x (not_eq_sym Xi)) J L) as U.
  pose proof (line Z _ _ Hi Hxj I (xor_ne x j Xj) R) as V.
  rewrite Nat.lxor_assoc, (line Z _ _ Hi Hx I X (not_eq_sym Xi)) in U.
  rewrite (line Z _ _ Hx Hj X J Xj) in V. lra.
Qed.

Lemma lower i (Hi : i < 2 ^ k) : d i = 0%R.
Proof.
  destruct (Nat.eq_dec i 0) as [->|I].
  - exact (unit_entry _ F Eq P (cons_lt k true p Hp)).
  - destruct (outside k hk i i) as [j [Hj [J [Ji _]]]].
    pose proof (CdTowerBasisSign.lxor_lt k i j Hi Hj) as Hij.
    pose proof (xor_ne i j (not_eq_sym Ji)) as N.
    destruct (Nat.eq_dec p 0) as [Z|Z].
    + pose proof (same Z i j Hi Hj I J) as U.
      pose proof (same Z _ _ Hi Hij I N) as V.
      rewrite (line Z i j Hi Hj I J (not_eq_sym Ji)) in V. lra.
    + destruct (Nat.eq_dec i p) as [T|T]; [|exact (off_axis Z i Hi I T)].
      assert (Q : Nat.lxor i j <> p).
      { rewrite <- T. intro e. apply J. replace j with (Nat.lxor i (Nat.lxor i j)) by xbits.
        now rewrite e, Nat.lxor_nilpotent. }
      pose proof (row_low i j Hi Hj J) as M.
      rewrite (off_axis Z _ Hij N Q), (off_axis Z _ Hj J) in M by congruence.
      unfold s in M. destruct (neg_sign k i j), (neg_sign k (Nat.lxor i p) j),
        (neg_sign k (Nat.lxor j p) i); lra.
Qed.
Theorem cross_zero x (Hx : x < 2 ^ (S k)) : d x = 0%R.
Proof.
  destruct (parts k x Hx) as [[|] [i [Hi ->]]]; [|apply lower; exact Hi].
  pose proof (CdTowerBasisSign.lxor_lt k i p Hi Hp) as Hip.
  pose proof (cons_lt k true p Hp) as HP.
  pose proof (scalar_entry _ F Eq regular P HP) as Z.
  pose proof (propagate _ F Eq P _ P HP (cons_lt k false _ Hip) HP (lower _ Hip) Z) as T.
  unfold P in T. rewrite lxor_cons in T by assumption.
  replace (Nat.lxor (Nat.lxor i p) p) with i in T by xbits. exact T.
Qed.

End Rows.
Section SameHalf.
Variables k p : nat.
Hypotheses (hk : 3 <= k) (Hp : p < 2 ^ k).
Variable F : cd (S k) -> cd (S k).
Let d := entry (S k) F (cons k false p).
Hypothesis Eq : forall q i j, q < 2 ^ (S k) ->
  i < 2 ^ (S k) -> j < 2 ^ (S k) ->
  equation (S k) F q i j.
Hypothesis low : forall i, i < 2 ^ k -> d i = 0%R.

Lemma mixed i j (Hi : i < 2 ^ k) (Hj : j < 2 ^ k) :
  (s k j i * d (cons k true (Nat.lxor j i)) =
    s k (Nat.lxor j p) i * d (cons k true j))%R.
Proof.
  pose proof (Eq _ _ _ (cons_lt k false _ Hp) (cons_lt k false _ Hi) (cons_lt k true _ Hj)) as M.
  unfold equation, ring_sign in M.
  rewrite !lxor_cons in M by assumption.
  rewrite !neg_sign_cons in M by (try apply CdTowerBasisSign.lxor_lt; assumption).
  cbn [andb xorb] in M. rewrite !Bool.xorb_false_r in M.
  rewrite <- (neg_sign_swap_xor k i j), <- (neg_sign_swap_xor k i (Nat.lxor j p))
    in M by (try apply CdTowerBasisSign.lxor_lt; assumption).
  pose proof (low i Hi) as L. change (d (cons k false i) = 0%R) in L. unfold d in L.
  rewrite L, (Nat.lxor_comm i j) in M.
  unfold s, d, sg, neg_one, RDomain.mul, RDomain.add, RDomain.one, RDomain.opp in *.
  destruct (neg_sign k j i), (neg_sign k (Nat.lxor j p) i),
    (xorb (neg_sign k (Nat.lxor i p) j) (tr (Nat.lxor i p) j));
    cbn [cons xorb negb] in M |- *; lra.
Qed.

Lemma top_value i (Hi : i < 2 ^ k) :
  d (cons k true i) = (s k p i * d (cons k true 0))%R.
Proof.
  pose proof (mixed i 0 Hi (pow2_pos k)) as M.
  rewrite !Nat.lxor_0_l in M. unfold s in M. rewrite neg_sign_zero_l in M.
  cbn [negb] in M. now rewrite Rmult_1_l in M.
Qed.

Theorem same_half_zero x (Hx : x < 2 ^ (S k)) : d x = 0%R.
Proof.
  destruct (Nat.eq_dec p 0) as [Z|Z].
  - unfold d. rewrite Z. exact (diagonal_entry _ F Eq regular x Hx).
  - destruct (outside k hk p p) as [j [Hj [J [N _]]]].
    destruct (common_witness k hk _ _ Hp Hj Z J (not_eq_sym N)) as [i [Hi [_ Q]]].
    pose proof (mixed i j Hi Hj) as M.
    rewrite (top_value _ (CdTowerBasisSign.lxor_lt k j i Hj Hi)), (top_value j Hj) in M.
    rewrite (Nat.lxor_comm j p) in M.
    unfold s in M. unfold associates in Q.
    assert (T : d (cons k true 0) = 0%R).
    { destruct (neg_sign k p j), (neg_sign k (Nat.lxor p j) i),
        (neg_sign k j i), (neg_sign k p (Nat.lxor j i));
        cbn [negb xorb Bool.eqb] in *; try discriminate; lra. }
    destruct (parts k x Hx) as [[|] [a [Ha ->]]]; [|apply low; exact Ha].
    rewrite top_value, T, Rmult_0_r by assumption. reflexivity.
Qed.

End SameHalf.
End CrossRows.
