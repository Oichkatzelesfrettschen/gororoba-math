(** The Leibniz equations separate by XOR shift over any commutative
    coefficient ring. At output (i XOR j) XOR p the two products
    read only the entries at i XOR p and j XOR p. The converse takes
    p = (i XOR j) XOR w for each output w and extends by bilinearity. *)

From Stdlib Require Import PeanoNat Ring.
Require Import CdTowerRing CdTowerBasisBridge CdTowerAssociatorSpace.
Require CdTowerBasisSign.

Module ShiftEquation (D : CommutativeRing).
Module A := AssociatorSpaceBridge D.
Import A A.NB.MB A.NB.MB.BB A.NB.MB.BB.B A.NB.MB.BB.B.T TowerSign.

Section Shift.
Variable k : nat.
Variable F : cd k -> cd k.

Definition entry (p i : nat) := coord k (F (basis k i)) (Nat.lxor i p).

Definition equation (p i j : nat) :=
  D.mul (ring_sign k i j) (entry p (Nat.lxor i j)) =
  D.add (sg (neg_sign k (Nat.lxor i p) j) (entry p i))
        (sg (neg_sign k i (Nat.lxor j p)) (entry p j)).

Lemma at_shift (L : linear k F) p i j
    (Hp : p < 2 ^ k) (Hi : i < 2 ^ k) (Hj : j < 2 ^ k) :
  let w := Nat.lxor (Nat.lxor i j) p in
  coord k (F (mul k (basis k i) (basis k j))) w =
  coord k (add k (mul k (F (basis k i)) (basis k j))
    (mul k (basis k i) (F (basis k j)))) w <-> equation p i j.
Proof.
  intro w.
  assert (Hw : w < 2 ^ k) by
    (unfold w; apply CdTowerBasisSign.lxor_lt; [apply CdTowerBasisSign.lxor_lt |]; assumption).
  rewrite basis_mul_ring_sign, (proj2 L), coord_scale, coord_add, repr_mul_e, repr_e_mul
    by assumption.
  replace (Nat.lxor w j) with (Nat.lxor i p) by (unfold w; xbits).
  replace (Nat.lxor i w) with (Nat.lxor j p) by (unfold w; xbits).
  reflexivity.
Qed.

Theorem leibniz_iff (L : linear k F) :
  (forall x y, F (mul k x y) = add k (mul k (F x) y) (mul k x (F y))) <->
  (forall p i j, p < 2 ^ k -> i < 2 ^ k -> j < 2 ^ k -> equation p i j).
Proof.
  split.
  - intros H p i j Hp Hi Hj. apply (proj1 (at_shift L p i j Hp Hi Hj)).
    now rewrite H.
  - intro H. apply derivation_by_basis; [exact L |].
    intros i j Hi Hj. apply ext. intros w Hw.
    set (p := Nat.lxor (Nat.lxor i j) w).
    assert (Hp : p < 2 ^ k) by
      (unfold p; apply CdTowerBasisSign.lxor_lt; [apply CdTowerBasisSign.lxor_lt |]; assumption).
    replace w with (Nat.lxor (Nat.lxor i j) p) by (unfold p; xbits).
    exact (proj2 (at_shift L p i j Hp Hi Hj) (H p i j Hp Hi Hj)).
Qed.

Lemma zero_right i : neg_sign k i 0 = false.
Proof.
  destruct (sign_cases k i 0) as [[_ H] | [H _]]; [|exact H].
  rewrite CdTowerBasisSign.sigma_zero_r in H. discriminate.
Qed.

Section Consequences.
Hypothesis E : forall p i j, p < 2 ^ k -> i < 2 ^ k -> j < 2 ^ k -> equation p i j.

Lemma unit_entry p (Hp : p < 2 ^ k) : entry p 0 = D.zero.
Proof.
  assert (Hz : 0 < 2 ^ k) by (apply Nat.neq_0_lt_0, Nat.pow_nonzero; discriminate).
  pose proof (E p 0 0 Hp Hz Hz) as H.
  unfold equation, ring_sign, sg in H.
  rewrite !Nat.lxor_0_l, !neg_sign_zero_l, zero_right in H.
  transitivity (D.add (D.mul D.one (entry p 0)) (D.opp (entry p 0))).
  - rewrite H. ring.
  - ring.
Qed.

Lemma propagate p i j (Hp : p < 2 ^ k) (Hi : i < 2 ^ k) (Hj : j < 2 ^ k)
    (Xi : entry p i = D.zero) (Xj : entry p j = D.zero) :
  entry p (Nat.lxor i j) = D.zero.
Proof.
  pose proof (E p i j Hp Hi Hj) as H.
  unfold equation in H. rewrite Xi, Xj in H.
  transitivity (D.mul (ring_sign k i j) (D.mul (ring_sign k i j) (entry p (Nat.lxor i j)))).
  - unfold ring_sign, neg_one. destruct (neg_sign k i j); ring.
  - rewrite H. unfold sg. destruct (neg_sign k (Nat.lxor i p) j),
      (neg_sign k i (Nat.lxor j p)); ring.
Qed.

Hypothesis H2 : A.NB.two_regular.

Lemma scalar_entry p (Hp : p < 2 ^ k) : entry p p = D.zero.
Proof.
  pose proof (E p p p Hp Hp Hp) as H.
  unfold equation, sg in H.
  rewrite Nat.lxor_nilpotent, unit_entry, neg_sign_zero_l, zero_right in H by assumption.
  apply H2. unfold two.
  transitivity (D.add (entry p p) (entry p p)); [ring | rewrite <- H; ring].
Qed.

Lemma diagonal_entry i (Hi : i < 2 ^ k) : entry 0 i = D.zero.
Proof.
  assert (Hz : 0 < 2 ^ k) by (apply Nat.neq_0_lt_0, Nat.pow_nonzero; discriminate).
  pose proof (E 0 i i Hz Hi Hi) as H.
  unfold equation, sg in H. rewrite Nat.lxor_nilpotent, unit_entry, Nat.lxor_0_r in H by assumption.
  apply H2. unfold two. destruct (neg_sign k i i).
  - transitivity (D.opp (D.add (D.opp (entry 0 i)) (D.opp (entry 0 i))));
      [ring | rewrite <- H; ring].
  - transitivity (D.add (entry 0 i) (entry 0 i)); [ring | rewrite <- H; ring].
Qed.

End Consequences.

End Shift.

Section Assembly.
Variable k : nat.
Variable d : nat -> nat -> D.t.

Definition row w x :=
  dsum (2 ^ k) (fun i => D.mul (d (Nat.lxor i w) i) (coord k x i)).

Definition assemble (x : cd k) :=
  tsum k (2 ^ k) (fun w => scale k (row w x) (basis k w)).

Lemma read_row x w (Hw : w < 2 ^ k) : coord k (assemble x) w = row w x.
Proof. apply coord_combination. exact Hw. Qed.

Lemma assemble_linear : linear k assemble.
Proof.
  split; intros; apply ext; intros w Hw.
  - rewrite coord_add, !read_row by assumption. unfold row.
    generalize (2 ^ k). intro n. induction n as [|n IH]; cbn [dsum]; [ring |].
    rewrite IH, coord_add. ring.
  - rewrite coord_scale, !read_row by assumption. unfold row.
    generalize (2 ^ k). intro n. induction n as [|n IH]; cbn [dsum]; [ring |].
    rewrite IH, coord_scale. ring.
Qed.

Lemma read_basis i w (Hi : i < 2 ^ k) (Hw : w < 2 ^ k) :
  coord k (assemble (basis k i)) w = d (Nat.lxor i w) i.
Proof.
  rewrite read_row by assumption. unfold row.
  rewrite (dsum_ext _ _ (fun j => D.mul (d (Nat.lxor j w) j)
    (if Nat.eqb j i then D.one else D.zero))).
  - rewrite dsum_delta, (proj2 (Nat.ltb_lt _ _) Hi). reflexivity.
  - intros j Hj. rewrite coord_basis, Nat.eqb_sym by assumption. reflexivity.
Qed.

Theorem entry_assemble p i (Hp : p < 2 ^ k) (Hi : i < 2 ^ k) :
  entry k assemble p i = d p i.
Proof.
  unfold entry. rewrite read_basis by (try apply CdTowerBasisSign.lxor_lt; assumption).
  replace (Nat.lxor i (Nat.lxor i p)) with p by xbits. reflexivity.
Qed.

Theorem assemble_leibniz_iff :
  (forall x y, assemble (mul k x y) =
    add k (mul k (assemble x) y) (mul k x (assemble y))) <->
  (forall p i j, p < 2 ^ k -> i < 2 ^ k -> j < 2 ^ k ->
    D.mul (ring_sign k i j) (d p (Nat.lxor i j)) =
    D.add (sg (neg_sign k (Nat.lxor i p) j) (d p i))
          (sg (neg_sign k i (Nat.lxor j p)) (d p j))).
Proof.
  rewrite (leibniz_iff k assemble assemble_linear).
  split; intros H p i j Hp Hi Hj; specialize (H p i j Hp Hi Hj).
  - unfold equation in H. rewrite !entry_assemble in H
      by (try apply CdTowerBasisSign.lxor_lt; assumption). exact H.
  - unfold equation. rewrite !entry_assemble
      by (try apply CdTowerBasisSign.lxor_lt; assumption). exact H.
Qed.

End Assembly.

Theorem assemble_entry k F (L : linear k F) x : assemble k (entry k F) x = F x.
Proof.
  apply linear_ext; [apply assemble_linear | exact L |].
  intros i Hi. apply ext. intros w Hw. rewrite read_basis by assumption.
  unfold entry. replace (Nat.lxor i (Nat.lxor i w)) with w by xbits. reflexivity.
Qed.

End ShiftEquation.
