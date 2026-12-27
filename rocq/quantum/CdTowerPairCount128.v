(** The two-term operands e_i + e_j and e_i - e_j with a nonzero left
    multiplication kernel at levels 4 to 7: 6,942 of the 7,875 index pairs of the
    128-dimensional algebra, and 42 of 91, 294 of 435 and 1,518 of 1,891
    at dimensions 16, 32 and 64.

    Convention: the one of CdTowerTwoTermNullity.v. index_pairs k lists
    the pairs 0 < i < j < 2^k in which neither index is 2^(k - 1), the
    unit that the last doubling adjoins (In_index_pairs). singular_pairs k
    is the sublist on which TwoTermRecursion.aligned_pair_count, the size
    of a kernel basis (kernel_rank, kernel_rank_sub), is positive.
    positive_count_eq_singular_bit decides that positivity at every level
    by a recursion on the top index bit, which pair_counts evaluates.

    The functor PairZeroDivisors reads the counts in the tower over any
    commutative ring in which 2 is a non-zero-divisor and 1 differs from
    0; the conjugation of level 0, the ring itself, is the identity:

    - positive_count_iff_kernel: for i <> j below 2^k, the count is
      positive exactly when left multiplication by the operand has a
      nonzero kernel vector, for e_i + e_j and for e_i - e_j, so a zero
      count leaves no nonzero kernel vector.
    - zero_count_trivial_kernel: a zero count makes every kernel vector
      of the operand zero.
    - kernel_scale: a kernel vector of an operand stays one for every
      scalar multiple of the operand, so for its negative and, in a ring
      that holds one, for its multiple by the inverse of a square root of 2;
      scaled_operand_nonzero keeps an invertible multiple nonzero.
    - singular_pairs_spec: at every level, the pairs of index_pairs k with
      a nonzero kernel are those of singular_pairs k.

    integer_signed_zero_divisors counts the signed elements
    +-e_i +-e_j over the integers: 31,500 distinct elements at level 7, of
    which 27,768 are those over singular_pairs 7, and
    integer_signed_kernel ties each to the pair it comes from.

    Zero divisor means here a nonzero a with a y = 0 for a nonzero y.
    The counts cover the levels 4 to 7 alone; the statements that
    quantify over k hold at every level. *)

From Stdlib Require Import Bool Ring Lia PeanoNat NArith ZArith List.
Require Import CdTowerRing CdTowerRingBaseChange CdTowerTwoTermRecursion CdTowerTwoTermNullity.
Require Import CdTowerAlignedPairSpectrum CdTowerAlignedPairClosedForm.
Import ListNotations.

Definition admissible (k : nat) (p : nat * nat) : bool :=
  Nat.ltb 0 (fst p) && Nat.ltb (fst p) (snd p) &&
  negb (Nat.eqb (fst p) (Nat.pow 2 (k - 1))) && negb (Nat.eqb (snd p) (Nat.pow 2 (k - 1))).

Definition index_pairs (k : nat) : list (nat * nat) :=
  filter (admissible k) (list_prod (seq 0 (Nat.pow 2 k)) (seq 0 (Nat.pow 2 k))).

Definition positive_count (k : nat) (p : nat * nat) : bool :=
  Nat.ltb 0 (TwoTermRecursion.aligned_pair_count k (fst p) (snd p)).

Definition singular_pairs (k : nat) : list (nat * nat) := filter (positive_count k) (index_pairs k).

Lemma In_index_pairs k i j : In (i, j) (index_pairs k) <->
  (0 < i)%nat /\ (i < j)%nat /\ (j < Nat.pow 2 k)%nat /\
  i <> Nat.pow 2 (k - 1) /\ j <> Nat.pow 2 (k - 1).
Proof.
  unfold index_pairs, admissible. rewrite filter_In, in_prod_iff, !in_seq. cbn [fst snd].
  rewrite !andb_true_iff, !negb_true_iff, !Nat.ltb_lt, !Nat.eqb_neq. lia.
Qed.

(** Positivity of the count by the top index bit. Indices in the same half
    keep the answer of their low parts; indices in different halves have a
    positive count exactly when the low parts are nonzero and distinct,
    since the count of the low parts is at most 2^(m - 1) - 4. *)
Fixpoint singular_bit (k i j : nat) : bool :=
  match k with
  | O => false
  | S m =>
      if Nat.leb 3 m then
        let h := Nat.pow 2 m in
        let a := Nat.modulo i h in
        let b := Nat.modulo j h in
        if Bool.eqb (Nat.leb h i) (Nat.leb h j) then singular_bit m a b
        else negb (Nat.eqb a 0) && negb (Nat.eqb b 0) && negb (Nat.eqb a b)
      else false
  end.

Theorem positive_count_eq_singular_bit k : forall i j, (i < Nat.pow 2 k)%nat -> (j < Nat.pow 2 k)%nat ->
  Nat.ltb 0 (TwoTermRecursion.aligned_pair_count k i j) = singular_bit k i j.
Proof.
  induction k as [| m IH]; intros i j Hi Hj.
  - cbn in Hi, Hj. replace i with O by lia. replace j with O by lia. reflexivity.
  - cbn [singular_bit]. destruct (Nat.leb_spec 3 m) as [Hm | Hm].
    2: { rewrite AlignedPairClosedForm.aligned_pair_count_eq_zero_of_le_three by (assumption || lia). reflexivity. }
    assert (Ha : (i mod Nat.pow 2 m < Nat.pow 2 m)%nat) by (apply Nat.mod_upper_bound, Nat.pow_nonzero; lia).
    assert (Hb : (j mod Nat.pow 2 m < Nat.pow 2 m)%nat) by (apply Nat.mod_upper_bound, Nat.pow_nonzero; lia).
    destruct (Bool.eqb_spec (Nat.leb (Nat.pow 2 m) i) (Nat.leb (Nat.pow 2 m) j)) as [Same | Mixed].
    + rewrite TwoTermRecursion.aligned_pair_count_succ_of_msb_eq by assumption.
      rewrite <- IH by assumption.
      destruct (TwoTermRecursion.aligned_pair_count m (i mod Nat.pow 2 m) (j mod Nat.pow 2 m)); reflexivity.
    + destruct (Nat.eqb_spec (i mod Nat.pow 2 m) 0) as [Za | Za].
      { rewrite TwoTermRecursion.aligned_pair_count_succ_eq_zero by auto. reflexivity. }
      destruct (Nat.eqb_spec (j mod Nat.pow 2 m) 0) as [Zb | Zb].
      { rewrite TwoTermRecursion.aligned_pair_count_succ_eq_zero by auto. reflexivity. }
      destruct (Nat.eqb_spec (i mod Nat.pow 2 m) (j mod Nat.pow 2 m)) as [Eab | Nab].
      { rewrite TwoTermRecursion.aligned_pair_count_succ_eq_zero by auto. reflexivity. }
      cbn [negb andb]. apply Nat.ltb_lt.
      pose proof (TwoTermRecursion.aligned_pair_count_succ_add m i j Hi Hj Mixed Za Zb Nab) as R.
      pose proof (AlignedPairSpectrum.aligned_pair_count_add_four_le_of_three_le m
        (i mod Nat.pow 2 m) (j mod Nat.pow 2 m) Hm Ha Hb) as B.
      assert (P : Nat.pow 2 m = (2 * Nat.pow 2 (m - 1))%nat) by (apply AlignedPairSpectrum.pow2_pred; lia).
      revert R B P.
      generalize (TwoTermRecursion.aligned_pair_count (S m) i j)
        (TwoTermRecursion.aligned_pair_count m (i mod Nat.pow 2 m) (j mod Nat.pow 2 m)).
      intros top low R B P. lia.
Qed.

Lemma singular_pairs_bit k :
  singular_pairs k = filter (fun p => singular_bit k (fst p) (snd p)) (index_pairs k).
Proof.
  apply filter_ext_in. intros [i j] H. apply In_index_pairs in H. destruct H as [_ [Hij [Hj _]]].
  apply positive_count_eq_singular_bit; cbn [fst snd]; lia.
Qed.

(** The numbers of index pairs and of those with a positive count. *)
Theorem pair_counts :
  map (fun k => (N.of_nat (length (index_pairs k)), N.of_nat (length (singular_pairs k)))) [4; 5; 6; 7]%nat =
  [(91, 42); (435, 294); (1891, 1518); (7875, 6942)]%N.
Proof. cbn [map]. rewrite !singular_pairs_bit. vm_compute. reflexivity. Qed.

Module PairZeroDivisors (D : CommutativeRing).
Module NB := TwoTermNullityBridge D.
Import NB NB.MB NB.MB.BB NB.MB.BB.B NB.MB.BB.B.T.
Add Ring pair_count_ring : D.ring_th.

(** Left multiplication by a sends a nonzero vector to zero. *)
Definition has_kernel (k : nat) (a : cd k) : Prop := exists y, y <> zero k /\ mul k a y = zero k.

(** A zero count leaves no representative, so every kernel vector is the
    empty combination. *)
Theorem zero_count_trivial_kernel (H2 : two_regular) neg k i j :
  (i < Nat.pow 2 k)%nat -> (j < Nat.pow 2 k)%nat -> i <> j ->
  TwoTermRecursion.aligned_pair_count k i j = O ->
  forall y, mul k (operand neg k i j) y = zero k -> y = zero k.
Proof.
  intros Hi Hj Hij N0 y Hm.
  destruct (signed_kernel_basis H2 neg k i j Hi Hj (fun _ => Hij)) as [_ [_ [Span _]]].
  rewrite <- (rep_length k i j Hi Hj) in N0. rewrite (Span y Hm). unfold signed_combination.
  rewrite (tsum_ext k _ _ (fun _ => zero k)); [apply tsum_zero |].
  intros x Hx. destruct (is_rep k i j x) eqn:R; [| reflexivity].
  assert (F : In x (filter (is_rep k i j) (seq 0 (Nat.pow 2 k))))
    by (apply filter_In; split; [apply in_seq; lia | exact R]).
  apply length_zero_iff_nil in N0. rewrite N0 in F. destruct F.
Qed.

(** e_i + e_j (neg = false) or e_i - e_j (neg = true). *)
Theorem positive_count_iff_kernel (H2 : two_regular) (H1 : D.one <> D.zero) neg k i j :
  (i < Nat.pow 2 k)%nat -> (j < Nat.pow 2 k)%nat -> i <> j ->
  ((0 < TwoTermRecursion.aligned_pair_count k i j)%nat <-> has_kernel k (operand neg k i j)).
Proof.
  intros Hi Hj Hij.
  destruct (signed_kernel_basis H2 neg k i j Hi Hj (fun _ => Hij)) as [_ [Ker [Span [Co _]]]].
  rewrite <- (rep_length k i j Hi Hj). split.
  - intro Hpos. destruct (filter (is_rep k i j) (seq 0 (Nat.pow 2 k))) as [| x l] eqn:E; [cbn in Hpos; lia |].
    assert (Hx : In x (filter (is_rep k i j) (seq 0 (Nat.pow 2 k)))) by (rewrite E; left; reflexivity).
    apply filter_In in Hx. destruct Hx as [Hx R]. apply in_seq in Hx.
    exists (signed_combination neg k i j (fun _ => D.one)). split; [| apply Ker].
    intro Z. apply H1. rewrite <- (Co (fun _ => D.one) x ltac:(lia) R), Z. apply coord_zero.
  - intros [y [Hy Hm]]. rewrite (rep_length k i j Hi Hj).
    destruct (TwoTermRecursion.aligned_pair_count k i j) eqn:N0; [| lia].
    exfalso. apply Hy. exact (zero_count_trivial_kernel H2 neg k i j Hi Hj Hij N0 y Hm).
Qed.

Lemma coord_operand neg k i j w :
  (i < Nat.pow 2 k)%nat -> (j < Nat.pow 2 k)%nat -> (w < Nat.pow 2 k)%nat ->
  coord k (operand neg k i j) w =
  D.add (if Nat.eqb i w then D.one else D.zero)
    (D.mul (if neg then neg_one else D.one) (if Nat.eqb j w then D.one else D.zero)).
Proof.
  intros Hi Hj Hw. unfold operand, neg_one.
  destruct neg; rewrite coord_add, ?coord_scale, !coord_basis by assumption; ring.
Qed.

Lemma operand_nonzero (H1 : D.one <> D.zero) neg k i j :
  (i < Nat.pow 2 k)%nat -> (j < Nat.pow 2 k)%nat -> i <> j -> operand neg k i j <> zero k.
Proof.
  intros Hi Hj Hij Z. apply H1.
  pose proof (coord_operand neg k i j i Hi Hj Hi) as C. rewrite Z, coord_zero in C.
  rewrite Nat.eqb_refl, (proj2 (Nat.eqb_neq j i) (not_eq_sym Hij)) in C.
  rewrite C. ring.
Qed.

Lemma kernel_scale k s (a y : cd k) : mul k a y = zero k -> mul k (scale k s a) y = zero k.
Proof. intro H. rewrite mul_scale_l, H. apply scale_zero. Qed.

(** A multiple of the operand by an invertible scalar is nonzero, so with
    kernel_scale it stays a zero divisor. *)
Lemma scaled_operand_nonzero (H1 : D.one <> D.zero) neg k i j s t : D.mul s t = D.one ->
  (i < Nat.pow 2 k)%nat -> (j < Nat.pow 2 k)%nat -> i <> j -> scale k s (operand neg k i j) <> zero k.
Proof.
  intros U Hi Hj Hij Z. apply H1.
  assert (C : coord k (scale k s (operand neg k i j)) i = s).
  { rewrite coord_scale, coord_operand by assumption.
    rewrite Nat.eqb_refl, (proj2 (Nat.eqb_neq j i) (not_eq_sym Hij)). ring. }
  rewrite Z, coord_zero in C. rewrite <- U, <- C. ring.
Qed.

Theorem singular_pairs_spec (H2 : two_regular) (H1 : D.one <> D.zero) neg k p :
  In p (index_pairs k) ->
  (In p (singular_pairs k) <-> has_kernel k (operand neg k (fst p) (snd p))).
Proof.
  intro Hp. destruct p as [i j]. cbn [fst snd].
  destruct (proj1 (In_index_pairs k i j) Hp) as [_ [Hij [Hj _]]].
  assert (Hi : (i < Nat.pow 2 k)%nat) by lia. assert (Ne : i <> j) by lia.
  pose proof (positive_count_iff_kernel H2 H1 neg k i j Hi Hj Ne) as E.
  split.
  - intro S. apply (proj1 E). apply filter_In in S. apply Nat.ltb_lt. exact (proj2 S).
  - intro K. apply filter_In. split; [exact Hp |]. apply Nat.ltb_lt. exact (proj2 E K).
Qed.

End PairZeroDivisors.

Module IntegerPairZeroDivisors := PairZeroDivisors IntegerRing.

Lemma integer_one_neq_zero : IntegerRing.one <> IntegerRing.zero.
Proof. cbv. discriminate. Qed.

(** A signed two-term element: the sign of the whole, whether the two
    terms have opposite signs, and the index pair. *)
Definition signed_index : Type := (bool * bool * (nat * nat))%type.

Definition signed_indices (pairs : list (nat * nat)) : list signed_index :=
  list_prod (list_prod [false; true] [false; true]) pairs.

Definition signed_element (k : nat) (t : signed_index) :=
  let '(s, neg, (i, j)) := t in
  IntegerPairZeroDivisors.NB.MB.BB.B.T.scale k (if s then (-1)%Z else 1%Z)
    (IntegerPairZeroDivisors.NB.operand neg k i j).

Lemma coord_signed_element k s neg i j w :
  (i < Nat.pow 2 k)%nat -> (j < Nat.pow 2 k)%nat -> (w < Nat.pow 2 k)%nat ->
  IntegerPairZeroDivisors.NB.MB.BB.B.T.coord k (signed_element k (s, neg, (i, j))) w =
  ((if s then -1 else 1) * ((if Nat.eqb i w then 1 else 0) +
    (if neg then -1 else 1) * (if Nat.eqb j w then 1 else 0)))%Z.
Proof.
  intros Hi Hj Hw. unfold signed_element.
  rewrite IntegerPairZeroDivisors.NB.MB.BB.B.T.coord_scale,
    IntegerPairZeroDivisors.coord_operand by assumption.
  destruct neg; reflexivity.
Qed.

(** Distinct signed indices give distinct elements. *)
Lemma signed_element_inj k t u :
  In t (signed_indices (index_pairs k)) -> In u (signed_indices (index_pairs k)) ->
  signed_element k t = signed_element k u -> t = u.
Proof.
  destruct t as [[s neg] [i j]], u as [[s' neg'] [i' j']]. unfold signed_indices, signed_index.
  intros P Q E. apply in_prod_iff in P. apply in_prod_iff in Q. destruct P as [_ P], Q as [_ Q].
  apply In_index_pairs in P. apply In_index_pairs in Q.
  destruct P as [_ [Hij [Hj _]]]. destruct Q as [_ [Hij' [Hj' _]]].
  assert (C : forall w, (w < Nat.pow 2 k)%nat ->
    ((if s then -1 else 1) * ((if Nat.eqb i w then 1 else 0) +
      (if neg then -1 else 1) * (if Nat.eqb j w then 1 else 0)) =
     (if s' then -1 else 1) * ((if Nat.eqb i' w then 1 else 0) +
      (if neg' then -1 else 1) * (if Nat.eqb j' w then 1 else 0)))%Z).
  { intros w Hw. rewrite <- !(coord_signed_element k) by (assumption || lia). rewrite E. reflexivity. }
  pose proof (C i ltac:(lia)) as Ci. pose proof (C j Hj) as Cj.
  pose proof (C i' ltac:(lia)) as Ci'. pose proof (C j' Hj') as Cj'.
  assert (i = i' /\ j = j') as [<- <-].
  { destruct (Nat.eqb_spec i i'), (Nat.eqb_spec j j'); [auto | exfalso ..];
      repeat match goal with
      | H : context [Nat.eqb ?a ?b] |- _ => destruct (Nat.eqb_spec a b); try lia
      end; destruct s, s', neg, neg'; lia. }
  assert (F : Nat.eqb j i = false) by (apply Nat.eqb_neq; lia).
  assert (G : Nat.eqb i j = false) by (apply Nat.eqb_neq; lia).
  rewrite !Nat.eqb_refl, F in Ci. rewrite !Nat.eqb_refl, G in Cj.
  destruct s, s', neg, neg'; try reflexivity; exfalso; lia.
Qed.

Lemma NoDup_pairs {A B : Type} (l : list A) (l' : list B) :
  NoDup l -> NoDup l' -> NoDup (list_prod l l').
Proof.
  intros H H'. induction H as [| a l Ha Hl IH]; cbn [list_prod]; [constructor |].
  apply NoDup_app; [| exact IH |].
  - apply NoDup_map_NoDup_ForallPairs; [| exact H']. intros x y _ _ E. injection E. auto.
  - intros p M N. apply in_map_iff in M. destruct M as [y [<- _]].
    apply in_prod_iff in N. exact (Ha (proj1 N)).
Qed.

(** The signed indices list each tuple once, so the lengths below count
    distinct elements. *)
Lemma NoDup_signed_indices k :
  NoDup (signed_indices (index_pairs k)) /\ NoDup (signed_indices (singular_pairs k)).
Proof.
  assert (P : NoDup (index_pairs k)) by (apply NoDup_filter, NoDup_pairs; apply seq_NoDup).
  assert (B : NoDup [false; true]) by (repeat constructor; cbn; intuition discriminate).
  split; (apply NoDup_pairs; [apply NoDup_pairs; exact B |]); [exact P | apply NoDup_filter, P].
Qed.

(** A signed element over an index pair is nonzero, and left
    multiplication by it has a nonzero kernel vector exactly when the pair
    is singular. *)
Theorem integer_signed_kernel k t : In t (signed_indices (index_pairs k)) ->
  signed_element k t <> IntegerPairZeroDivisors.NB.MB.BB.B.T.zero k /\
  (In (snd t) (singular_pairs k) <-> IntegerPairZeroDivisors.has_kernel k (signed_element k t)).
Proof.
  destruct t as [[s neg] [i j]]. unfold signed_indices, signed_index. cbn [snd].
  intro M. apply in_prod_iff in M. destruct M as [_ P]. pose proof (proj1 (In_index_pairs k i j) P) as [_ [Hij [Hj _]]].
  split.
  - intro Z. pose proof (coord_signed_element k s neg i j i ltac:(lia) Hj ltac:(lia)) as C.
    rewrite Z, IntegerPairZeroDivisors.NB.MB.BB.B.T.coord_zero, Nat.eqb_refl, (proj2 (Nat.eqb_neq j i)) in C by lia.
    destruct s, neg; discriminate C.
  - pose proof (IntegerPairZeroDivisors.singular_pairs_spec integer_two_regular integer_one_neq_zero
      neg k (i, j) P) as E.
    cbn [fst snd] in E. unfold IntegerPairZeroDivisors.has_kernel, signed_element. split.
    + intro S. destruct (proj1 E S) as [y [Hy Hm]]. exists y. split; [exact Hy |].
      apply IntegerPairZeroDivisors.kernel_scale, Hm.
    + intros [y [Hy Hm]]. apply (proj2 E). exists y. split; [exact Hy |].
      apply (IntegerPairZeroDivisors.kernel_scale k (if s then (-1)%Z else 1%Z)) in Hm.
      assert (U : forall a, IntegerPairZeroDivisors.NB.MB.BB.B.T.scale k (if s then (-1)%Z else 1%Z)
        (IntegerPairZeroDivisors.NB.MB.BB.B.T.scale k (if s then (-1)%Z else 1%Z) a) = a).
      { intro a. apply IntegerPairZeroDivisors.NB.MB.BB.B.T.ext. intros w _.
        rewrite !IntegerPairZeroDivisors.NB.MB.BB.B.T.coord_scale. cbv [IntegerRing.mul]. destruct s; lia. }
      rewrite U in Hm. exact Hm.
Qed.

Lemma length_signed_indices pairs :
  N.of_nat (length (signed_indices pairs)) = (4 * N.of_nat (length pairs))%N.
Proof. unfold signed_indices, signed_index. rewrite length_prod, Nat2N.inj_mul. reflexivity. Qed.

(** The signed elements of level 7: 31,500 index tuples, 27,768 of them
    over a singular pair; NoDup_signed_indices and
    signed_element_inj make the elements distinct, and integer_signed_kernel decides each kernel. *)
Theorem integer_signed_zero_divisors :
  N.of_nat (length (signed_indices (index_pairs 7))) = 31500%N /\
  N.of_nat (length (signed_indices (singular_pairs 7))) = 27768%N.
Proof.
  assert (A : N.of_nat (length (index_pairs 7)) = 7875%N) by (vm_compute; reflexivity).
  assert (B : N.of_nat (length (singular_pairs 7)) = 6942%N)
    by (rewrite singular_pairs_bit; vm_compute; reflexivity).
  split; rewrite length_signed_indices, ?A, ?B; reflexivity.
Qed.
