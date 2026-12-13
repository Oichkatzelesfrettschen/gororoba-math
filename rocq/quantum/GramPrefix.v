(** Ordered spectra with one entry per quartet, extended by zeros.
    Level n corresponds to dimension 8 * 2^n. The base case, ordering,
    nonnegativity, compulsory one, trace and compression are inputs. *)
From Stdlib Require Import Reals Lra Lia Arith.Compare_dec.
Open Scope R_scope.

Module OrderedGram.
Fixpoint prefix (x : nat -> R) (k : nat) : R :=
  match k with O => 0 | S j => prefix x j + x j end.

Definition target (n i : nat) : R :=
  if Nat.ltb i n then 2 ^ (n-i)
  else if Nat.leb i (S n) then 1 else 0.

Lemma shift n i : target (S n) (S i) = target n i.
Proof. reflexivity. Qed.

Lemma first n : target (S n) O = 2 ^ S n.
Proof. unfold target. rewrite Nat.sub_0_r. reflexivity. Qed.

Lemma tail_sum x k :
  prefix x (S k) = x O + prefix (fun i => x (S i)) k.
Proof. induction k; cbn [prefix] in *; lra. Qed.

Lemma mass n : prefix (target n) n = 2 * 2 ^ n - 2.
Proof.
  induction n.
  - simpl. lra.
  - rewrite tail_sum, first.
    change (2 ^ S n + prefix (target n) n = 2 * 2 ^ S n - 2).
    rewrite IHn. simpl. ring.
Qed.

Lemma one n : target n n = 1.
Proof.
  unfold target. rewrite Nat.ltb_irrefl.
  rewrite (proj2 (Nat.leb_le _ _) (Nat.le_succ_diag_r n)). reflexivity.
Qed.

Lemma full n k : (S (S n) <= k)%nat -> prefix (target n) k = 2 * 2 ^ n.
Proof.
  intros hk. induction hk.
  - cbn [prefix]. rewrite mass, one.
    assert (h : target n (S n) = 1).
    { unfold target. rewrite Nat.leb_refl, (proj2 (Nat.ltb_ge _ _) (Nat.le_succ_diag_r n)).
      reflexivity. }
    rewrite h. ring.
  - cbn [prefix]. rewrite IHhk. unfold target.
    rewrite (proj2 (Nat.ltb_ge m n) ltac:(lia)), (proj2 (Nat.leb_gt m (S n)) ltac:(lia)). ring.
Qed.

Lemma twice n k : (k <= S n)%nat ->
  prefix (target (S n)) k = 2 * prefix (target n) k.
Proof.
  induction k; intros hk; cbn [prefix]; [ring|].
  rewrite IHk by lia.
  assert (h : target (S n) k = 2 * target n k).
  { unfold target. rewrite (proj2 (Nat.ltb_lt _ _) hk).
    destruct (Nat.ltb k n) eqn:e.
    - apply Nat.ltb_lt in e. replace (S n - k)%nat with (S (n-k)) by lia. reflexivity.
    - apply Nat.ltb_ge in e. replace (S n-k)%nat with 1%nat by lia.
      rewrite (proj2 (Nat.leb_le k (S n)) ltac:(lia)). simpl. ring. }
  rewrite h. ring.
Qed.

(** A compulsory one is either outside the prefix or at least as
    large as its last entry. *)
Lemma last_one x n (desc : forall i j, (i <= j)%nat -> x j <= x i)
    (pos : forall i, 0 <= x i) (fixed : exists i, x i = 1)
    (trace : forall k, prefix x k <= 2 * 2 ^ n)
    (prior : prefix x n <= prefix (target n) n) :
    prefix x (S n) <= prefix (target n) (S n).
Proof.
  destruct fixed as [i hi]. rewrite mass in prior. cbn [prefix]. rewrite mass, one.
  destruct (le_lt_dec i n) as [h|h].
  - specialize (desc i n h). lra.
  - specialize (trace (S i)). cbn [prefix] in trace.
    assert (hm : prefix x (S n) <= prefix x i).
    { clear trace hi. induction h; [lra|]. cbn [prefix] in *. specialize (pos m). lra. }
    cbn [prefix] in hm. lra.
Qed.

Theorem majorization (X : nat -> (nat -> R) -> Prop)
    (base : forall x, X O x -> forall k, prefix x k <= prefix (target O) k)
    (desc : forall n x, X n x -> forall i j, (i <= j)%nat -> x j <= x i)
    (pos : forall n x, X n x -> forall i, 0 <= x i)
    (fixed : forall n x, X n x -> exists i, x i = 1)
    (trace : forall n x, X n x -> forall k, prefix x k <= 2 * 2 ^ n)
    (compression : forall n k b, (k <= S n)%nat ->
       (forall x, X n x -> prefix x k <= b) ->
       forall y, X (S n) y -> prefix y k <= 2*b) :
    forall n x, X n x -> forall k, prefix x k <= prefix (target n) k.
Proof.
  induction n; [exact base|]. intros x hx k.
  assert (early : forall j, (j <= S n)%nat -> prefix x j <= prefix (target (S n)) j).
  { intros j hj. rewrite twice by exact hj. apply (compression n); auto. }
  destruct (le_lt_dec k (S n)); [apply early; auto|].
  destruct (Nat.eq_dec k (S (S n))).
  - subst k. apply last_one; eauto.
  - rewrite full by lia. eauto.
Qed.

Definition squares (x : nat -> R) i := (x i)^2.

Lemma gap_pos a b : a <= b -> 0 <= b-a.
Proof. lra. Qed.

Lemma deficit x b (desc : forall i, x (S i) <= x i)
    (major : forall k, prefix x k <= prefix b k) k :
    prefix (squares x) k + prefix (squares (fun i => b i - x i)) k +
    2 * x k * (prefix b k - prefix x k) <= prefix (squares b) k.
Proof.
  induction k; cbn [prefix]; [lra|].
  pose proof (Rmult_le_pos _ _ (gap_pos _ _ (desc k))
    (gap_pos _ _ (major (S k)))) as h.
  cbn [prefix] in h. unfold squares in *. nra.
Qed.

Lemma square_mass n k (hk : (S (S n) <= k)%nat) :
    12 * (4 * prefix (squares (target n)) k) = (8 * 2 ^ n)^2 + 32.
Proof.
  revert k hk. induction n; intros k hk.
  - induction hk.
    + cbn [prefix]. change (12 * (4 * (0 + 1^2 + 1^2)) = (8 * 2 ^ 0)^2 + 32). simpl. ring.
    + cbn [prefix]. assert (hz : squares (target 0) m = 0).
      { unfold squares, target. rewrite (proj2 (Nat.leb_gt m 1) ltac:(lia)). simpl. ring. }
      rewrite hz. lra.
  - destruct k; [lia|]. rewrite tail_sum. unfold squares. rewrite first.
    specialize (IHn k ltac:(lia)). change (12 * (4 * ((2 ^ S n)^2 + prefix (squares (target n)) k)) = (8 * 2 ^ S n)^2 + 32).
    simpl. nra.
Qed.

Theorem sharp x n k (hk : (S (S n) <= k)%nat)
    (desc : forall i, x (S i) <= x i) (pos : forall i, 0 <= x i)
    (major : forall j, prefix x j <= prefix (target n) j) :
    12 * (4 * prefix (squares x) k) <= (8 * 2 ^ n)^2 + 32 /\
    (12 * (4 * prefix (squares x) k) = (8 * 2 ^ n)^2 + 32 <->
      forall i, (i < k)%nat -> x i = target n i).
Proof.
  rewrite <- (square_mass n k hk).
  pose proof (deficit x (target n) desc major k).
  pose proof (Rmult_le_pos _ _ (pos k) (gap_pos _ _ (major k))).
  assert (gap : forall j, 0 <= prefix (squares (fun i => target n i - x i)) j).
  { intro j. induction j; cbn [prefix]; [lra|]. apply Rplus_le_le_0_compat; auto.
    unfold squares. apply pow2_ge_0. }
  pose proof (gap k). split; [lra|]. split.
  - intro eq. assert (hz : prefix (squares (fun i => target n i - x i)) k = 0) by lra.
    clear - hz gap. induction k; intros i hi; [lia|].
    cbn [prefix] in hz. specialize (gap k) as hg. unfold squares in *.
    pose proof (pow2_ge_0 (target n k - x k)).
    destruct (Nat.eq_dec i k); [subst; nra|]. apply IHk; [lra|lia].
  - intro he. clear - he. induction k; [reflexivity|].
    cbn [prefix]. unfold squares in *. rewrite (he k ltac:(lia)).
    specialize (IHk (fun i hi => he i ltac:(lia))). lra.
Qed.

Lemma doubling (d : R) : ((2*d)^2+32)/12 = 4*((d^2+32)/12)-8.
Proof. field. Qed.

(** The kernel intersection estimate loses one dimension. Divisibility
    by four recovers the exact child nullity for a nonzero half. *)
Lemma child_nullity (d k c p : nat) :
  Nat.divide 4 d -> Nat.divide 4 c -> (0 < d)%nat ->
  (p + 4*k = 2*d)%nat -> (p <= d-1+c)%nat ->
  (c + 4*k <= d+4)%nat -> (c + 4*k = d+4)%nat.
Proof. intros [u hu] [v hv]. lia. Qed.

(** The parent saturates the leading prefixes. Compression forces each
    half with positive weight to saturate through its first one.
    The rank and trace hypotheses then determine the last one. *)
Theorem descend n (x y : nat -> R) (w : R)
    (hw : 0 < w <= 1)
    (hx : forall k, prefix x k <= prefix (target n) k)
    (hy : forall k, prefix y k <= prefix (target n) k)
    (compress : forall k, (k <= S n)%nat ->
      prefix (target (S n)) k <= 2*(w*prefix x k + (1-w)*prefix y k))
    (mass_x : prefix x (S (S n)) = 2 * 2 ^ n)
    (rank_x : forall i, (S (S n) <= i)%nat -> x i = 0) :
    forall i, x i = target n i.
Proof.
  assert (eq : forall k, prefix x k = prefix (target n) k).
  { intro k. destruct (le_lt_dec k (S n)) as [h|h].
    - specialize (compress k h). rewrite twice in compress by assumption.
      pose proof (Rmult_le_compat_l (1-w) _ _ ltac:(lra) (hy k)).
      specialize (hx k). destruct (Req_dec (prefix x k) (prefix (target n) k)).
      + assumption.
      + assert (0 < w*(prefix (target n) k - prefix x k)).
        { apply Rmult_lt_0_compat; lra. }
        nra.
    - rewrite full by lia.
      change (S (S n) <= k)%nat in h.
      induction h as [|j hj ih]; [exact mass_x|].
      cbn [prefix]. rewrite ih, rank_x by assumption. ring. }
  intro i. pose proof (eq (S i)) as h. cbn [prefix] in h. rewrite (eq i) in h. lra.
Qed.

End OrderedGram.
