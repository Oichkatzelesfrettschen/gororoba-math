(** The high bits extend two distinct nonzero low labels. Each new
    pair contributes half the weight of the label, input and output
    bits to the exponent of -1. *)
From Stdlib Require Import ZArith Lia List.
Require Import CdTowerBasisSign.
Import ListNotations.
Open Scope nat_scope.

Module HighBits.
Definition addBit (n i : nat) (b : bool) := if b then i + 2^n else i.
Definition regular n i j :=
  0 < i /\ i < 2^n /\ 0 < j /\ j < 2^n /\ i <> j.

Lemma extend n i j a b : regular n i j ->
  regular (S n) (addBit n i a) (addBit n j b).
Proof. unfold regular, addBit. destruct a, b; simpl; lia. Qed.

Lemma phase n i j a b : regular n i j ->
  sigma (S n) (addBit n i a) (addBit n j b) =
    ((if orb a b then -1 else 1) * sigma n i j)%Z.
Proof.
  unfold regular. intros (hi & hi' & hj & hj' & h).
  pose proof (sigma_anticommute n j i hj' hi' ltac:(lia) ltac:(lia) ltac:(lia)) as e.
  rewrite sigma_unfold. unfold addBit, unit_conj.
  destruct a,b; rewrite ?(proj2 (Nat.ltb_lt _ _) hi'), ?(proj2 (Nat.ltb_lt _ _) hj'),
    ?(proj2 (Nat.ltb_ge (i+2^n) (2^n)) ltac:(lia)),
    ?(proj2 (Nat.ltb_ge (j+2^n) (2^n)) ltac:(lia)),
    ?Nat.add_sub, ?(proj2 (Nat.eqb_neq j 0) ltac:(lia)); cbn [orb]; ring_simplify; lia.
Qed.

Definition bit (a : bool) := if a then 1 else 0.
Lemma half_weight a b :
  2 * bit (orb a b) = bit a + bit b + bit (xorb a b).
Proof. destruct a,b; reflexivity. Qed.

Fixpoint lift (n i : nat) (p : bool * bool -> bool) (l : list (bool*bool)) :=
  match l with
  | [] => i
  | ab::r => lift (S n) (addBit n i (p ab)) p r
  end.

Fixpoint weight (p : bool * bool -> bool) (l : list (bool*bool)) :=
  match l with
  | [] => 0
  | ab::r => bit (p ab) + weight p r
  end.

Definition flips := weight (fun ab => orb (fst ab) (snd ab)).

Theorem phase_weight l :
  2 * flips l = weight fst l + weight snd l +
    weight (fun ab => xorb (fst ab) (snd ab)) l.
Proof.
  unfold flips. induction l as [|[a b] r ih]; [reflexivity|].
  cbn [weight fst snd]. pose proof (half_weight a b). lia.
Qed.

Theorem generic_sign l n i j : regular n i j ->
  sigma (length l + n) (lift n i fst l) (lift n j snd l) =
    ((-1)^Z.of_nat (flips l) * sigma n i j)%Z.
Proof.
  revert n i j. induction l as [|[a b] r ih]; intros n i j h.
  - change (sigma n i j = 1 * sigma n i j)%Z. ring.
  - cbn [length lift fst snd]. replace (S (length r) + n) with (length r + S n) by lia.
    rewrite ih by (apply extend; assumption).
    rewrite phase by assumption.
    unfold flips. cbn [weight fst snd]. rewrite Nat2Z.inj_add, Z.pow_add_r by lia.
    destruct a,b; cbn [orb bit Z.of_nat]; rewrite ?Z.pow_0_r, ?Z.pow_1_r; ring.
Qed.
End HighBits.
