(** The total of the aligned-pair count over the ordered pairs of
    indices: the Rocq bridge of the headline theorems
    Tower.alignedPairTotal_succ_add and Tower.alignedPairTotal_succ of the
    Lean module lean/GororobaMath/CayleyDickson/AlignedPairTotal.lean.

    Convention: the one of CdTowerTwoTermRecursion.v. An index of level k
    is a nat below 2^k, the value of Lean's bit vector p : BitVec k, and
    TwoTermRecursion.aligned_pair_count k i j is Lean's
    Tower.alignedPairCount k i j. aligned_pair_total k sums the count over
    every ordered pair of indices below 2^k, the form of Lean's
    Tower.alignedPairTotal_eq_sum; Lean defines the total over the ordered
    pairs of nonzero distinct indices, and the two agree because the count
    is 0 at a pair with a zero index or equal indices
    (Tower.alignedPairCount_eq_zero_of_not_mem;
    AlignedPairSpectrum.aligned_pair_count_zero_left and _zero_right and
    TwoTermRecursion.aligned_pair_count_self here). Nat subtraction
    truncates in both provers.

    The module AlignedPairTotal restates, with h = 2^k and
    T = aligned_pair_total:

    - aligned_pair_total_succ_add is Tower.alignedPairTotal_succ_add:
      T (k + 1) + 8 (h - 1)(h - 2) = 2 h (h - 1)(h - 2).
    - aligned_pair_total_succ is Tower.alignedPairTotal_succ:
      T (k + 1) = 2 (h - 1)(h - 2)(h - 4).

    The proof follows the Lean module. nsum_pow_succ splits each index of
    level k + 1 into its top bit and its low part. Two indices in the same
    half give twice the low count (aligned_pair_count_succ_of_msb_eq), so
    the two same-half blocks give 4 T k. Two indices in different halves
    give, at each pair a, b of low parts,
    N (k + 1) + 2 N k a b + 4 [a, b nonzero distinct] = h [a, b nonzero
    distinct] (aligned_pair_count_succ_add, aligned_pair_count_succ_eq_zero
    and the zero counts at a degenerate pair), and the nonzero distinct
    pairs below h number (h - 1)(h - 2) (card_nonzero_distinct), so the two
    mixed blocks give 2 (h - 4)(h - 1)(h - 2) - 4 T k when h >= 4.

    The Rocq statements differ from the Lean ones in representation alone:
    an index of level k is a nat below 2^k, where Lean takes a BitVec k, and the total
    sums over every ordered pair of indices, where Lean sums over the
    Finset of nonzero distinct pairs; ci/compare_aligned_pair_forms.sh
    evaluates both totals at the levels 0 to 6 and rejects a total over the
    pairs i < j alone.
    defect_numerator states the identity 4 T (k + 1) =
    (d - 2)(d - 4)(d - 8) with d = 2^(k + 1), the numerator of the mean
    squared alternativity defect (d - 2)(d - 4)(d - 8) / (d^2 (d + 2)) of
    Tower.integral_sphere_alternativityDefect in the Lean module
    lean/GororobaMath/CayleyDickson/DefectSphereAverage.lean, whose
    Isserlis-pairing form rocq/quantum/CdTowerGramWick.v states. aligned_pair_total_values checks
    the closed form at the levels 4, 5 and 6 against 336, 5040 and 52080,
    the values of Tower.alignedPairTotal_four, _five and _six. *)

From Stdlib Require Import Bool Lia PeanoNat.
Require Import CdTowerTwoTermRecursion CdTowerAlignedPairSpectrum.

Module AlignedPairTotal.
Import TwoTermRecursion.

(** Tower.alignedPairTotal through Tower.alignedPairTotal_eq_sum. *)
Definition aligned_pair_total (k : nat) : nat :=
  nsum (Nat.pow 2 k) (fun i => nsum (Nat.pow 2 k) (fun j => aligned_pair_count k i j)).

(** The indicator of a pair of nonzero distinct indices. *)
Definition nondegenerate (a b : nat) : nat := ind (tr a b).

Lemma nsum_scale c n g : nsum n (fun m => c * g m) = c * nsum n g.
Proof. induction n as [|m IH]; cbn [nsum]; [lia | rewrite IH; lia]. Qed.

(** Every index below h other than 0 and a, for a nonzero index a. *)
Lemma row_nonzero_distinct h a : (0 < a)%nat -> (a < h)%nat ->
  (nsum h (fun b => nondegenerate a b) + 2 = h)%nat.
Proof.
  intros Ha Hah.
  assert (E : forall b, (b < h)%nat ->
    (1 = ind (Nat.eqb b 0) + ind (Nat.eqb b a) + nondegenerate a b)%nat).
  { intros b _. unfold nondegenerate, tr.
    destruct (Nat.eqb_spec a 0) as [Ea | _]; [lia |].
    destruct (Nat.eqb_spec b 0) as [-> | Hb0].
    - destruct (Nat.eqb_spec 0 a); [lia | reflexivity].
    - destruct (Nat.eqb_spec b a) as [-> | Hba].
      + rewrite Nat.eqb_refl. reflexivity.
      + destruct (Nat.eqb_spec a b); [lia | reflexivity]. }
  assert (Hs : nsum h (fun _ => 1%nat) =
    (nsum h (fun b => ind (Nat.eqb b 0)) + nsum h (fun b => ind (Nat.eqb b a)) +
      nsum h (fun b => nondegenerate a b))%nat).
  { rewrite <- !nsum_add. apply nsum_ext. intros b Hb. cbv beta. apply E. exact Hb. }
  rewrite nsum_const_one, (nsum_delta h 0), (nsum_delta h a) in Hs by lia. lia.
Qed.

(** The ordered pairs of nonzero distinct indices below h number
    (h - 1)(h - 2): Tower.card_nonzeroDistinctPairs. *)
Lemma card_nonzero_distinct h : (1 <= h)%nat ->
  nsum h (fun a => nsum h (fun b => nondegenerate a b)) = ((h - 1) * (h - 2))%nat.
Proof.
  intro Hh. destruct h as [|h]; [lia |].
  replace (S h) with (1 + h)%nat by lia. rewrite nsum_shift. cbn [nsum].
  rewrite (nsum_zero (1 + h) (fun b => nondegenerate 0 b)) by (intros; reflexivity).
  rewrite (nsum_ext h _ (fun _ => (1 + h - 2)%nat)).
  - replace (nsum h (fun _ => (1 + h - 2)%nat)) with ((1 + h - 2) * nsum h (fun _ => 1%nat))%nat
      by (rewrite <- nsum_scale; apply nsum_ext; intros; lia).
    rewrite nsum_const_one. replace (1 + h - 1)%nat with h by lia. lia.
  - intros a Ha. pose proof (row_nonzero_distinct (1 + h) (1 + a) ltac:(lia) ltac:(lia)). lia.
Qed.

(** The count vanishes at a degenerate pair: the contrapositive of
    AlignedPairSpectrum.aligned_pair_count_low_ne. *)
Lemma count_degenerate k a b : (a < Nat.pow 2 k)%nat -> (b < Nat.pow 2 k)%nat ->
  nondegenerate a b = O -> aligned_pair_count k a b = O.
Proof.
  intros Ha Hb Nd. destruct (Nat.eq_dec (aligned_pair_count k a b) O) as [E | E]; [exact E | exfalso].
  destruct (AlignedPairSpectrum.aligned_pair_count_low_ne k a b Ha Hb E) as [A [B C]].
  unfold nondegenerate, tr in Nd.
  destruct (Nat.eqb_spec a 0), (Nat.eqb_spec b 0), (Nat.eqb_spec a b); cbn in Nd; first [discriminate | tauto].
Qed.

(** Two indices in the same half: Tower.sum_cons_same. *)
Lemma sum_cons_same k I :
  nsum (Nat.pow 2 k) (fun a => nsum (Nat.pow 2 k) (fun b =>
    aligned_pair_count (S k) (cons k I a) (cons k I b))) = (2 * aligned_pair_total k)%nat.
Proof.
  unfold aligned_pair_total. rewrite <- nsum_scale. apply nsum_ext. intros a Ha.
  rewrite <- nsum_scale. apply nsum_ext. intros b Hb.
  rewrite aligned_pair_count_succ_of_msb_eq by (try apply cons_lt; try assumption; rewrite !cons_top by assumption; reflexivity).
  rewrite !cons_mod by assumption. reflexivity.
Qed.

(** The pointwise identity that sum_cons_mixed_add sums: for the indices
    cons k I a and cons k J b of level k + 1 in different halves,
    N (k + 1) + 2 N k a b + 4 [a, b nonzero distinct] =
    2^k [a, b nonzero distinct]. *)
Lemma pair_cons_mixed_add k I J a b : I <> J -> (a < Nat.pow 2 k)%nat -> (b < Nat.pow 2 k)%nat ->
  (aligned_pair_count (S k) (cons k I a) (cons k J b) + 2 * aligned_pair_count k a b + 4 * nondegenerate a b)%nat =
    (Nat.pow 2 k * nondegenerate a b)%nat.
Proof.
  intros HIJ Ha Hb.
  assert (Hm : Nat.leb (Nat.pow 2 k) (cons k I a) <> Nat.leb (Nat.pow 2 k) (cons k J b))
    by (rewrite !cons_top by assumption; exact HIJ).
  destruct (nondegenerate a b) eqn:Nd.
  - rewrite (count_degenerate k a b Ha Hb Nd).
    rewrite (aligned_pair_count_succ_eq_zero k) by (try apply cons_lt; try assumption;
      rewrite !cons_mod by assumption; unfold nondegenerate, tr in Nd;
      destruct (Nat.eqb_spec a 0), (Nat.eqb_spec b 0), (Nat.eqb_spec a b); cbn in Nd; first [tauto | discriminate]).
    lia.
  - assert (Hn : a <> O /\ b <> O /\ a <> b /\ n = O).
    { unfold nondegenerate, tr in Nd.
      destruct (Nat.eqb_spec a 0), (Nat.eqb_spec b 0), (Nat.eqb_spec a b); cbn in Nd; try discriminate.
      injection Nd as <-. tauto. }
    destruct Hn as [Ha0 [Hb0 [Hab ->]]].
    pose proof (aligned_pair_count_succ_add k (cons k I a) (cons k J b) (cons_lt k I a Ha) (cons_lt k J b Hb) Hm) as Hs.
    rewrite !cons_mod in Hs by assumption. specialize (Hs Ha0 Hb0 Hab). lia.
Qed.

Lemma sum_cons_mixed_add k I J : I <> J ->
  (nsum (Nat.pow 2 k) (fun a => nsum (Nat.pow 2 k) (fun b =>
      aligned_pair_count (S k) (cons k I a) (cons k J b))) +
    2 * aligned_pair_total k + 4 * ((Nat.pow 2 k - 1) * (Nat.pow 2 k - 2)))%nat =
  (Nat.pow 2 k * ((Nat.pow 2 k - 1) * (Nat.pow 2 k - 2)))%nat.
Proof.
  intro HIJ. pose proof (pow2_pos k) as Hh.
  rewrite <- (card_nonzero_distinct (Nat.pow 2 k)) by lia. unfold aligned_pair_total.
  rewrite <- !nsum_scale, <- !nsum_add. apply nsum_ext. intros a Ha.
  rewrite <- !nsum_scale, <- !nsum_add. apply nsum_ext. intros b Hb.
  apply pair_cons_mixed_add; assumption.
Qed.

(** Tower.alignedPairTotal_succ_add. *)
Theorem aligned_pair_total_succ_add k :
  (aligned_pair_total (S k) + 8 * ((Nat.pow 2 k - 1) * (Nat.pow 2 k - 2)))%nat =
    (2 * Nat.pow 2 k * ((Nat.pow 2 k - 1) * (Nat.pow 2 k - 2)))%nat.
Proof.
  pose proof (sum_cons_same k false) as S0. pose proof (sum_cons_same k true) as S1.
  pose proof (sum_cons_mixed_add k false true ltac:(discriminate)) as M0.
  pose proof (sum_cons_mixed_add k true false ltac:(discriminate)) as M1.
  unfold aligned_pair_total at 1. rewrite nsum_pow_succ.
  rewrite (nsum_ext _ (fun y => nsum (Nat.pow 2 (S k)) (fun j => aligned_pair_count (S k) (cons k false y) j))
    (fun a => nsum (Nat.pow 2 k) (fun b => aligned_pair_count (S k) (cons k false a) (cons k false b)) +
      nsum (Nat.pow 2 k) (fun b => aligned_pair_count (S k) (cons k false a) (cons k true b)))%nat)
    by (intros; apply nsum_pow_succ).
  rewrite (nsum_ext _ (fun y => nsum (Nat.pow 2 (S k)) (fun j => aligned_pair_count (S k) (cons k true y) j))
    (fun a => nsum (Nat.pow 2 k) (fun b => aligned_pair_count (S k) (cons k true a) (cons k false b)) +
      nsum (Nat.pow 2 k) (fun b => aligned_pair_count (S k) (cons k true a) (cons k true b)))%nat)
    by (intros; apply nsum_pow_succ).
  rewrite !nsum_add.
  revert S0 S1 M0 M1.
  generalize (aligned_pair_total k) ((Nat.pow 2 k - 1) * (Nat.pow 2 k - 2))%nat.
  intros T D S0 S1 M0 M1. nia.
Qed.

(** Tower.alignedPairTotal_succ. *)
Theorem aligned_pair_total_succ k :
  aligned_pair_total (S k) = (2 * (Nat.pow 2 k - 1) * (Nat.pow 2 k - 2) * (Nat.pow 2 k - 4))%nat.
Proof.
  pose proof (aligned_pair_total_succ_add k) as H.
  destruct (Nat.le_gt_cases 4 (Nat.pow 2 k)) as [H4 | H4].
  - revert H. generalize (aligned_pair_total (S k)). intros T H.
    assert (Ex : exists t, Nat.pow 2 k = (4 + t)%nat) by (exists (Nat.pow 2 k - 4)%nat; lia).
    destruct Ex as [t Et]. rewrite Et in H |- *.
    replace (4 + t - 4)%nat with t by lia.
    replace (2 * (4 + t - 1) * (4 + t - 2) * t)%nat with (2 * ((4 + t - 1) * (4 + t - 2)) * t)%nat by lia.
    revert H. generalize ((4 + t - 1) * (4 + t - 2))%nat. intros D H.
    nia.
  - destruct k as [|[|k]].
    + vm_compute. reflexivity.
    + vm_compute. reflexivity.
    + exfalso. cbn [Nat.pow] in H4. pose proof (pow2_pos k). lia.
Qed.

(** The numerator of the mean squared alternativity defect:
    4 T (k + 1) = (d - 2)(d - 4)(d - 8) with d = 2^(k + 1). *)
Theorem defect_numerator k :
  (4 * aligned_pair_total (S k))%nat =
    ((Nat.pow 2 (S k) - 2) * (Nat.pow 2 (S k) - 4) * (Nat.pow 2 (S k) - 8))%nat.
Proof.
  rewrite aligned_pair_total_succ, pow2_succ. generalize (Nat.pow 2 k). intro h.
  destruct (Nat.le_gt_cases 4 h) as [H4 | H4].
  - assert (Ex : exists t, h = (4 + t)%nat) by (exists (h - 4)%nat; lia).
    destruct Ex as [t ->].
    replace (4 + t + (4 + t) - 2)%nat with (2 * (4 + t - 1))%nat by lia.
    replace (4 + t + (4 + t) - 4)%nat with (2 * (4 + t - 2))%nat by lia.
    replace (4 + t + (4 + t) - 8)%nat with (2 * (4 + t - 4))%nat by lia.
    lia.
  - destruct h as [|[|[|[|h]]]]; cbn; lia.
Qed.

End AlignedPairTotal.

(** The totals that Tower.alignedPairTotal_four, _five and _six state,
    336, 5040 = 2 * 15 * 14 * 12 and 52080 = 2 * 31 * 30 * 28; the larger two
    are written as products, since a nat literal above 5000 is a warning. *)
Example aligned_pair_total_values :
  AlignedPairTotal.aligned_pair_total 4 = 336%nat /\
  AlignedPairTotal.aligned_pair_total 5 = (2 * 15 * 14 * 12)%nat /\
  AlignedPairTotal.aligned_pair_total 6 = (2 * 31 * 30 * 28)%nat.
Proof.
  rewrite !AlignedPairTotal.aligned_pair_total_succ. repeat split.
Qed.
