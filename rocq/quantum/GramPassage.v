(** Truncation of moments of finite nonnegative spectra.
    Only the bounded test limits and the two trace limits enter. *)
From Stdlib Require Import Reals Lra Lia.
Open Scope R_scope.

Module TracePassage.

Definition cap (r x : R) := Rmin x r.

Lemma loss r x : 0 < r -> 0 <= x ->
  x - x*x/r <= cap r x <= x.
Proof.
  intros hr hx. unfold cap, Rmin.
  assert (h : x*x/r*r = x*x) by (field; lra).
  destruct Rle_dec; split; try lra.
  - apply (Rmult_le_reg_r r); nra.
  - apply (Rmult_le_reg_r r); nra.
Qed.

Fixpoint total (f : nat -> R) (n : nat) :=
  match n with O => 0 | S i => total f i + f i end.

Theorem finite_loss (x : nat -> R) (k n : nat) r :
  0 < r -> (forall i, (i < n)%nat -> 0 <= x i) ->
  total (fun i => x i ^ k) n - total (fun i => x i ^ (k+k)) n / r <=
  total (fun i => cap r (x i ^ k)) n <= total (fun i => x i ^ k) n.
Proof.
  intros hr. induction n as [|n ih]; intro hx.
  - cbn [total]. unfold Rdiv. lra.
  - specialize (ih (fun i hi => hx i (ltac:(lia)))).
    pose proof (loss r (x n ^ k) hr (pow_le _ _ (hx n (Nat.lt_succ_diag_r _)))).
    cbn [total]. rewrite pow_add. unfold Rdiv in *. lra.
Qed.

Lemma constant_limit a : Un_cv (fun _ => a) a.
Proof.
  intros eps he. exists O. intros n _. unfold Rdist.
  rewrite Rminus_diag, Rabs_R0. exact he.
Qed.

(** A and B denote normalized trace powers of orders k and 2k.
    C j is the corresponding bounded test at threshold 2^j. *)
Theorem passage (A B : nat -> R) (C : nat -> nat -> R) (L : nat -> R) a b :
  Un_cv A a -> Un_cv B b -> (forall j, Un_cv (C j) (L j)) ->
  (forall j n, A n - B n * (1/2)^j <= C j n <= A n) ->
  Un_cv L a.
Proof.
  intros ha hb hc hs.
  assert (bounds : forall j, a - b * (1/2)^j <= L j <= a).
  { intro j. split.
    - eapply Rle_cv_lim; [exact (fun n => proj1 (hs j n))| |apply hc].
      apply CV_minus; [exact ha|]. apply CV_mult; [exact hb|apply constant_limit].
    - eapply Rle_cv_lim; [exact (fun n => proj2 (hs j n))|apply hc|exact ha]. }
  intros eps he.
  destruct (pow_lt_1_zero (1/2) ltac:(rewrite Rabs_pos_eq; lra)
    (eps / (Rabs b + 1)) ltac:(apply Rdiv_lt_0_compat; [exact he|pose proof (Rabs_pos b); lra]))
    as [N hn].
  exists N. intros j hj. specialize (hn j hj). specialize (bounds j).
  pose proof (Rabs_pos b). pose proof (Rle_abs b).
  rewrite Rabs_pos_eq in hn by (apply pow_le; lra).
  apply Rmult_lt_compat_r with (r := Rabs b + 1) in hn; [|lra].
  replace (eps / (Rabs b + 1) * (Rabs b + 1)) with eps in hn by (field; lra).
  pose proof (pow_le (1/2) j ltac:(lra)).
  unfold Rdist. apply Rabs_def1; nra.
Qed.

Definition above x := if Rlt_dec 4 x then 1 else 0.

Lemma majorant x : 4624 * above x <=
    9*x^6 - 54*x^5 + 111*x^4 - 90*x^3 + 25*x^2.
Proof.
  replace (9*x^6 - 54*x^5 + 111*x^4 - 90*x^3 + 25*x^2)
    with ((3*x^3 - 9*x^2 + 5*x)^2) by ring.
  unfold above. destruct Rlt_dec as [h|h]; [|pose proof (pow2_ge_0 (3*x^3 - 9*x^2 + 5*x)); lra].
  assert (hp : 0 <= (x-4)*(3*x^2 + 3*x + 17)) by (apply Rmult_le_pos; nra).
  assert (hq : 68 <= 3*x^3 - 9*x^2 + 5*x) by lra.
  apply Rle_trans with (r2 := 68^2); [lra|apply pow_incr; lra].
Qed.

Definition power (x : nat -> R) n k := total (fun i => x i ^ k) n.

Theorem finite_upper (x : nat -> R) n :
  4624 * total (fun i => above (x i)) n <=
  9*power x n 6 - 54*power x n 5 + 111*power x n 4 - 90*power x n 3 + 25*power x n 2.
Proof.
  unfold power. induction n; cbn [total]; [lra|].
  pose proof (majorant (x n)). lra.
Qed.

Lemma sixth_cut :
  9*(63332348/413385) - 54*(87970/1953) + 111*(2216/155) - 90*5 + 25*2
  < 4624*(2886/100000).
Proof. lra. Qed.

(** A row of length d n has the same normalizing mass in each test. *)
Section Rows.
Variables (x : nat -> nat -> R) (d : nat -> nat).
Hypothesis size : forall n, 0 < INR (d n).

Definition mean k n := power (x n) (d n) k / INR (d n).
Definition clipped k j n :=
  total (fun i => cap (2^j) (x n i ^ k)) (d n) / INR (d n).

Theorem row_passage k a b L :
  (forall n i, (i < d n)%nat -> 0 <= x n i) ->
  Un_cv (mean k) a -> Un_cv (mean (k+k)%nat) b ->
  (forall j, Un_cv (clipped k j) (L j)) -> Un_cv L a.
Proof.
  intros hx ha hb hc. eapply passage; [exact ha|exact hb|exact hc|].
  intros j n. unfold mean, clipped, power.
  pose proof (finite_loss (x n) k (d n) (2^j) (pow_lt 2 j ltac:(lra)) (hx n)) as h.
  assert (recip : (1/2)^j = / (2^j)).
  { clear h. induction j; cbn [pow].
    - rewrite Rinv_1. reflexivity.
    - rewrite IHj, Rinv_mult. unfold Rdiv. ring. }
  rewrite recip. specialize (size n).
  destruct h as [h1 h2].
  assert (hr : 0 <= / INR (d n)) by (left; now apply Rinv_0_lt_compat).
  apply Rmult_le_compat_r with (r := / INR (d n)) in h1, h2; try assumption.
  unfold Rdiv in *. split; nra.
Qed.

Theorem row_upper n :
  4624 * (total (fun i => above (x n i)) (d n) / INR (d n)) <=
  9*mean 6%nat n - 54*mean 5%nat n + 111*mean 4%nat n -
  90*mean 3%nat n + 25*mean 2%nat n.
Proof.
  unfold mean, Rdiv.
  pose proof (Rmult_le_compat_r _ _ _ (Rlt_le _ _ (Rinv_0_lt_compat _ (size n)))
    (finite_upper (x n) (d n))).
  nra.
Qed.

End Rows.
End TracePassage.
