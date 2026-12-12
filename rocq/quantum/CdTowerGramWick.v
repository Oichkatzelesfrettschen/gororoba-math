(** * The Isserlis pairing of the trace of the square of the Gram matrix

    Convention: an index of level k is a nat below d = 2^k, sign k i p is the
    sign of e_i e_p (TowerSign.neg_sign k i p), and left multiplication by
    a = sum_i a_i e_i sends e_p to sum_i a_i sign k i p e_(i XOR p).

    The Gram matrix M_a = (L_a)^T L_a has the entries
    G p q = sum_i a_i a_(i XOR c) sign k i p sign k (i XOR c) q with c = p XOR q,
    so tr (M_a^2) = sum_(p, q) (G p q)^2 is a quartic form in the
    coordinates of a. The Isserlis pairing W sends a_w a_x a_y a_z to
    [w = x][y = z] + [w = y][x = z] + [w = z][x = y], which is d (d + 2)
    times the mean of that monomial over the uniform unit sphere of R^d.
    wick_gram k is W (tr (M_a^2)) written out over p, q and the two
    coordinate indices i and j of the square, and wick_norm_four k is
    W (|a|^4).

    wick_gram_eq states W (tr (M_a^2)) = d^3 + 2 d^2 + 4 T, where T is
    AlignedPairTotal.aligned_pair_total k: the first pairing contributes
    d^3 (p = q), the second d^3 (i = j), and the third, at fixed p and q,
    the sum over every i of the product of the four signs of the index
    pair {i, i XOR c}, which is d at p = q and 4 N p q - d otherwise
    (N = aligned_pair_count). wick_defect_succ states
    W (tr (M_a^2)) - d W (|a|^4) = (d - 2)(d - 4)(d - 8) at d = 2^(k + 1),
    and wick_defect_zero the value 0 at level zero.

    These are the Rocq partners of Tower.integral_sphere_trace_gram_mul_gram,
    Tower.integral_sphere_alternativityDefect and
    Tower.integral_sphere_alternativityDefect_zero of
    lean/GororobaMath/CayleyDickson/DefectSphereAverage.lean, with nat indices
    below 2^k in place of BitVec k at level k. Rocq applies W where Lean
    integrates over the sphere. Lean also takes the average over b,
    E_b |(|a|^2 - M_a) b|^2 =
    (tr (M_a^2) - d |a|^4) / d. With those two steps the
    mean squared alternativity defect is
    (W (tr (M_a^2)) - d W (|a|^4)) / (d^2 (d + 2)).

    gram_sign_rows identifies the four signs with coefficients of the
    integer tower product. Swapping the operands in that product changes
    individual signs. The transposition corrections cancel on the three
    pairings, so wick_gram_right_eq gives the same sum at every level.
    Dropping the third pairing gives 2 d^3 by term_a and term_b. *)

From Stdlib Require Import Bool ZArith Lia PeanoNat.
Require CdTowerBasisSign.
Require Import CdTowerBasisBridge CdTowerTwoTermBridge CdTowerTwoTermRecursion CdTowerAlignedPairTotal.

Module GramWick.
Import TowerSign IntegerTwoTermBridge TwoTermRecursion AlignedPairTotal.

(** Integer sums over the indices below n. *)
Fixpoint zsum (n : nat) (g : nat -> Z) : Z :=
  match n with O => 0%Z | S m => (zsum m g + g m)%Z end.

Definition sgn (b : bool) : Z := if b then (-1)%Z else 1%Z.

Definition delta (a b : nat) : Z := if Nat.eqb a b then 1%Z else 0%Z.

(** The product of the four signs of the term a_i a_(i XOR c) a_j a_(j XOR c)
    of (G p q)^2; sign k i p is the sign of e_i e_p. *)
Definition gram_sign (k p q i j : nat) : Z :=
  let c := Nat.lxor p q in
  (sign k i p * sign k (Nat.lxor i c) q * sign k j p * sign k (Nat.lxor j c) q)%Z.

(** The three pairings of the indices i, i XOR c, j, j XOR c. *)
Definition pair_a (p q i j : nat) : Z :=
  let c := Nat.lxor p q in (delta i (Nat.lxor i c) * delta j (Nat.lxor j c))%Z.
Definition pair_b (p q i j : nat) : Z :=
  let c := Nat.lxor p q in (delta i j * delta (Nat.lxor i c) (Nat.lxor j c))%Z.
Definition pair_c (p q i j : nat) : Z :=
  let c := Nat.lxor p q in (delta i (Nat.lxor j c) * delta (Nat.lxor i c) j)%Z.

Definition wick_sum (weight : nat -> nat -> nat -> nat -> nat -> Z) (k : nat) : Z :=
  zsum (Nat.pow 2 k) (fun p => zsum (Nat.pow 2 k) (fun q =>
    zsum (Nat.pow 2 k) (fun i => zsum (Nat.pow 2 k) (fun j =>
      (weight k p q i j * (pair_a p q i j + pair_b p q i j + pair_c p q i j))%Z)))).

(** W (tr (M_a^2)). *)
Definition wick_gram := wick_sum gram_sign.

(** W (|a|^4), |a|^4 = sum_(i, j) a_i a_i a_j a_j. *)
Definition wick_norm_four (k : nat) : Z :=
  zsum (Nat.pow 2 k) (fun i => zsum (Nat.pow 2 k) (fun j =>
    (delta i i * delta j j + delta i j * delta i j + delta i j * delta i j)%Z)).

Lemma zsum_ext n g h : (forall m, (m < n)%nat -> g m = h m) -> zsum n g = zsum n h.
Proof.
  induction n as [|n IH]; intros E; cbn [zsum]; [reflexivity |].
  rewrite IH by (intros; apply E; lia). rewrite E by lia. reflexivity.
Qed.

Lemma zsum_add n g h : zsum n (fun m => g m + h m)%Z = (zsum n g + zsum n h)%Z.
Proof. induction n as [|n IH]; cbn [zsum]; [reflexivity | rewrite IH; ring]. Qed.

Lemma zsum_const n c : zsum n (fun _ => c) = (Z.of_nat n * c)%Z.
Proof. induction n as [|n IH]; cbn [zsum]; [reflexivity | rewrite IH; lia]. Qed.

Lemma zsum_scale n c g : zsum n (fun m => c * g m)%Z = (c * zsum n g)%Z.
Proof. induction n as [|n IH]; cbn [zsum]; [ring | rewrite IH; ring]. Qed.

Lemma zsum_of_nat n g : zsum n (fun m => Z.of_nat (g m)) = Z.of_nat (nsum n g).
Proof. induction n as [|n IH]; cbn [zsum nsum]; [reflexivity | rewrite IH; lia]. Qed.

(** A sum whose terms vanish off one index c below n. *)
Lemma zsum_pick n c f : (c < n)%nat -> zsum n (fun j => if Nat.eqb j c then f j else 0%Z) = f c.
Proof.
  induction n as [|n IH]; intros Hc; [lia |]. cbn [zsum].
  destruct (Nat.eq_dec c n) as [-> | Hne].
  - rewrite Nat.eqb_refl, (zsum_ext n _ (fun _ => 0%Z)).
    + rewrite zsum_const. lia.
    + intros m Hm. destruct (Nat.eqb_spec m n); [lia | reflexivity].
  - rewrite IH by lia. destruct (Nat.eqb_spec n c); [lia | ring].
Qed.

(** The first pairing: i = i XOR c holds exactly when p = q, and then the
    four signs are two squares. *)
Lemma term_a k p q i j : (gram_sign k p q i j * pair_a p q i j)%Z = delta p q.
Proof.
  unfold gram_sign, pair_a, delta. rewrite !CdTowerBasisSign.lxor_eqb_self, CdTowerBasisSign.lxor_eqb_0.
  destruct (Nat.eqb_spec p q) as [<- | _]; [| ring].
  rewrite Nat.lxor_nilpotent, !Nat.lxor_0_r. unfold sign.
  destruct (neg_sign k i p), (neg_sign k j p); reflexivity.
Qed.

(** The second pairing: j = i, where the four signs are two squares. *)
Lemma term_b k p q i j : (gram_sign k p q i j * pair_b p q i j)%Z = if Nat.eqb j i then 1%Z else 0%Z.
Proof.
  unfold gram_sign, pair_b, delta. rewrite (Nat.eqb_sym i j).
  destruct (Nat.eqb_spec j i) as [-> | _]; [| ring].
  rewrite !Nat.eqb_refl. unfold sign.
  destruct (neg_sign k i p), (neg_sign k (Nat.lxor i (Nat.lxor p q)) q); reflexivity.
Qed.

(** The four signs of the index pair {i, partner p q i}, read with the
    coordinate index on the left, multiply to the sign of misaligned,
    which reads them with p and q on the left: the transposition
    corrections cancel by transpose_cancel. *)
Lemma sign_four k p q i : (p < Nat.pow 2 k)%nat -> (q < Nat.pow 2 k)%nat -> (i < Nat.pow 2 k)%nat ->
  (sign k i p * sign k (Nat.lxor i (Nat.lxor p q)) q * sign k (Nat.lxor i (Nat.lxor p q)) p * sign k i q)%Z =
  sgn (misaligned k p q i).
Proof.
  intros Hp Hq Hi. rewrite <- partner_xor.
  pose proof (partner_lt k p q i Hp Hq Hi) as Hy. pose proof (transpose_cancel p q i) as T.
  unfold sign, misaligned.
  rewrite (neg_sign_swap_xor k p i Hp Hi), (neg_sign_swap_xor k q (partner p q i) Hq Hy),
    (neg_sign_swap_xor k p (partner p q i) Hp Hy), (neg_sign_swap_xor k q i Hq Hi).
  destruct (neg_sign k p i), (neg_sign k q (partner p q i)), (neg_sign k p (partner p q i)),
    (neg_sign k q i), (tr p i), (tr q (partner p q i)), (tr p (partner p q i)), (tr q i);
    cbn in T |- *; try discriminate; reflexivity.
Qed.

(** The third pairing: j = i XOR c, with the sign of misaligned. *)
Lemma term_c k p q i j : (p < Nat.pow 2 k)%nat -> (q < Nat.pow 2 k)%nat -> (i < Nat.pow 2 k)%nat ->
  (gram_sign k p q i j * pair_c p q i j)%Z =
  if Nat.eqb j (Nat.lxor i (Nat.lxor p q)) then sgn (misaligned k p q i) else 0%Z.
Proof.
  intros Hp Hq Hi. unfold gram_sign, pair_c, delta.
  rewrite (Nat.eqb_sym i (Nat.lxor j _)), lxor_eqb_move, (Nat.eqb_sym (Nat.lxor i _) j).
  destruct (Nat.eqb_spec j (Nat.lxor i (Nat.lxor p q))) as [-> | _]; [| ring].
  replace (Nat.lxor (Nat.lxor i (Nat.lxor p q)) (Nat.lxor p q)) with i by bits.
  rewrite <- (sign_four k p q i Hp Hq Hi). ring.
Qed.

(** The sum of the misalignment signs over every index: d at p = q, and
    2 (2 N p q) - d otherwise. *)
Lemma sum_misaligned k p q : (p < Nat.pow 2 k)%nat -> (q < Nat.pow 2 k)%nat ->
  zsum (Nat.pow 2 k) (fun i => sgn (misaligned k p q i)) =
  (4 * Z.of_nat (aligned_pair_count k p q) - Z.of_nat (Nat.pow 2 k) +
   2 * Z.of_nat (Nat.pow 2 k) * delta p q)%Z.
Proof.
  intros Hp Hq.
  rewrite (zsum_ext _ _ (fun i => 2 * Z.of_nat (ind (negb (misaligned k p q i))) + (-1))%Z)
    by (intros i _; destruct (misaligned k p q i); reflexivity).
  rewrite zsum_add, zsum_scale, zsum_of_nat, zsum_const. fold (aligned_count k p q).
  unfold delta. destruct (Nat.eqb_spec p q) as [<- | Hpq].
  - rewrite aligned_pair_count_self.
    assert (aligned_count k p p = Nat.pow 2 k) as ->; [| lia].
    unfold aligned_count. rewrite <- (nsum_const_one (Nat.pow 2 k)) at 2. apply nsum_ext. intros i _.
    unfold misaligned. replace (partner p p i) with i by (unfold partner; bits).
    destruct (neg_sign k p i); reflexivity.
  - rewrite (aligned_count_two_mul k p q Hp Hq Hpq). lia.
Qed.

(** Tower.integral_sphere_trace_gram_mul_gram under the pairing rule:
    W (tr (M_a^2)) = d^3 + 2 d^2 + 4 T. *)
Theorem wick_gram_eq k :
  wick_gram k = (Z.of_nat (Nat.pow 2 k) ^ 3 + 2 * Z.of_nat (Nat.pow 2 k) ^ 2 +
    4 * Z.of_nat (aligned_pair_total k))%Z.
Proof.
  set (d := Nat.pow 2 k).
  unfold wick_gram, wick_sum. fold d.
  rewrite (zsum_ext _ _ (fun p => zsum d (fun q =>
    (Z.of_nat d * Z.of_nat d + 2 * Z.of_nat d) * delta p q + 4 * Z.of_nat (aligned_pair_count k p q)))%Z).
  - rewrite (zsum_ext _ _ (fun p => (Z.of_nat d * Z.of_nat d + 2 * Z.of_nat d) +
      4 * Z.of_nat (nsum d (fun q => aligned_pair_count k p q)))%Z).
    + rewrite zsum_add, zsum_const, zsum_scale, zsum_of_nat. unfold aligned_pair_total. fold d. ring.
    + intros p Hp. rewrite zsum_add, zsum_scale, zsum_scale, zsum_of_nat.
      rewrite (zsum_ext _ (fun q => delta p q) (fun q => if Nat.eqb q p then 1%Z else 0%Z))
        by (intros q _; unfold delta; rewrite Nat.eqb_sym; reflexivity).
      rewrite (zsum_pick d p (fun _ => 1%Z) Hp).
      change (nsum d (aligned_pair_count k p)) with (nsum d (fun q => aligned_pair_count k p q)). ring.
  - intros p Hp. apply zsum_ext. intros q Hq.
    rewrite (zsum_ext _ _ (fun i => delta p q * Z.of_nat d + 1 + sgn (misaligned k p q i))%Z).
    + pose proof (sum_misaligned k p q Hp Hq) as SM. fold d in SM.
      rewrite !zsum_add, zsum_const, zsum_const, SM. ring.
    + intros i Hi.
      assert (Hc : (Nat.lxor i (Nat.lxor p q) < d)%nat)
        by (apply CdTowerBasisSign.lxor_lt; [assumption | apply CdTowerBasisSign.lxor_lt; assumption]).
      rewrite (zsum_ext _ _ (fun j => delta p q + (if Nat.eqb j i then 1 else 0) +
        (if Nat.eqb j (Nat.lxor i (Nat.lxor p q)) then sgn (misaligned k p q i) else 0))%Z).
      * rewrite !zsum_add, zsum_const, (zsum_pick d i (fun _ => 1%Z) Hi),
          (zsum_pick d _ (fun _ => sgn (misaligned k p q i)) Hc). ring.
      * intros j Hj. rewrite !Z.mul_add_distr_l, term_a, term_b, (term_c k p q i j Hp Hq Hi). reflexivity.
Qed.

Lemma wick_norm_four_eq k : wick_norm_four k = (Z.of_nat (Nat.pow 2 k) ^ 2 + 2 * Z.of_nat (Nat.pow 2 k))%Z.
Proof.
  unfold wick_norm_four.
  rewrite (zsum_ext _ _ (fun i => Z.of_nat (Nat.pow 2 k) + 2)%Z).
  - rewrite zsum_const. ring.
  - intros i Hi. rewrite (zsum_ext _ _ (fun j => 1 + 2 * (if Nat.eqb j i then 1 else 0))%Z).
    + rewrite zsum_add, zsum_const, zsum_scale, (zsum_pick _ i (fun _ => 1%Z) Hi). ring.
    + intros j _. unfold delta. rewrite !Nat.eqb_refl, (Nat.eqb_sym i j). destruct (Nat.eqb j i); ring.
Qed.

(** W (tr (M_a^2)) - d W (|a|^4) = 4 T at every level. *)
Theorem wick_defect k :
  (wick_gram k - Z.of_nat (Nat.pow 2 k) * wick_norm_four k = 4 * Z.of_nat (aligned_pair_total k))%Z.
Proof. rewrite wick_gram_eq, wick_norm_four_eq. ring. Qed.

(** Tower.integral_sphere_alternativityDefect under the pairing rule, with
    d = 2^(k + 1): (d - 2)(d - 4)(d - 8), the numerator of
    (d - 2)(d - 4)(d - 8) / (d^2 (d + 2)). *)
Theorem wick_defect_succ k :
  (wick_gram (S k) - Z.of_nat (Nat.pow 2 (S k)) * wick_norm_four (S k) =
   (Z.of_nat (Nat.pow 2 (S k)) - 2) * (Z.of_nat (Nat.pow 2 (S k)) - 4) * (Z.of_nat (Nat.pow 2 (S k)) - 8))%Z.
Proof.
  rewrite wick_defect, aligned_pair_total_succ, Nat.pow_succ_r'.
  destruct k as [|[|k]].
  - reflexivity.
  - reflexivity.
  - assert (H4 : (4 <= Nat.pow 2 (S (S k)))%nat)
      by (rewrite !Nat.pow_succ_r'; pose proof (pow2_pos k); lia).
    rewrite !Nat2Z.inj_mul, !Nat2Z.inj_sub by lia. cbn [Z.of_nat Pos.of_succ_nat]. lia.
Qed.

(** Tower.integral_sphere_alternativityDefect_zero under the pairing rule. *)
Theorem wick_defect_zero : (wick_gram 0 - Z.of_nat (Nat.pow 2 0) * wick_norm_four 0 = 0)%Z.
Proof. vm_compute. reflexivity. Qed.

(** In row r of column p, the coordinate of a that contributes to a e_p
    has index r XOR p. Read its coefficient from the integer tower product. *)
Definition column_coeff (k r p : nat) : Z :=
  BB.B.T.coord k (BB.B.T.mul k (BB.B.basis k (Nat.lxor r p)) (BB.B.basis k p)) r.

Lemma column_coeff_sign k r p : (r < Nat.pow 2 k)%nat -> (p < Nat.pow 2 k)%nat ->
  column_coeff k r p = sign k (Nat.lxor r p) p.
Proof.
  intros Hr Hp. unfold column_coeff.
  rewrite BB.e_mul_e by (try apply CdTowerBasisSign.lxor_lt; assumption).
  replace (Nat.lxor (Nat.lxor r p) p) with r by bits.
  unfold sign. destruct (neg_sign k (Nat.lxor r p) p).
  - rewrite BB.B.T.coord_scale, BB.B.coord_basis, Nat.eqb_refl by assumption. reflexivity.
  - rewrite BB.B.coord_basis, Nat.eqb_refl by assumption. reflexivity.
Qed.

(** Rows r and s of the two column products in
    Tower.trace_gram_mul_gram_eq_sum of
    lean/GororobaMath/CayleyDickson/GramQuarticCoordinates.lean. *)
Theorem gram_sign_rows k r s p q :
  (r < Nat.pow 2 k)%nat -> (s < Nat.pow 2 k)%nat ->
  (p < Nat.pow 2 k)%nat -> (q < Nat.pow 2 k)%nat ->
  gram_sign k p q (Nat.lxor r p) (Nat.lxor s p) =
  (column_coeff k r p * column_coeff k r q * column_coeff k s p * column_coeff k s q)%Z.
Proof.
  intros Hr Hs Hp Hq. rewrite !column_coeff_sign by assumption. unfold gram_sign.
  replace (Nat.lxor (Nat.lxor r p) (Nat.lxor p q)) with (Nat.lxor r q) by bits.
  replace (Nat.lxor (Nat.lxor s p) (Nat.lxor p q)) with (Nat.lxor s q) by bits.
  reflexivity.
Qed.

Definition gram_sign_right (k p q i j : nat) : Z :=
  let c := Nat.lxor p q in
  (sign k p i * sign k q (Nat.lxor i c) * sign k p j * sign k q (Nat.lxor j c))%Z.

(** On the first two pairings both products are squares. On the third,
    sign_four identifies the left product with the right one. *)
Lemma paired_sign_right k p q i j :
  (p < Nat.pow 2 k)%nat -> (q < Nat.pow 2 k)%nat -> (i < Nat.pow 2 k)%nat ->
  (gram_sign_right k p q i j * (pair_a p q i j + pair_b p q i j + pair_c p q i j) =
   gram_sign k p q i j * (pair_a p q i j + pair_b p q i j + pair_c p q i j))%Z.
Proof.
  intros Hp Hq Hi. rewrite !Z.mul_add_distr_l, term_a, term_b, (term_c k p q i j Hp Hq Hi).
  unfold gram_sign_right. f_equal; [f_equal |].
  - unfold pair_a, delta. rewrite !CdTowerBasisSign.lxor_eqb_self, CdTowerBasisSign.lxor_eqb_0.
    destruct (Nat.eqb_spec p q) as [<- | _]; [| ring].
    rewrite Nat.lxor_nilpotent, !Nat.lxor_0_r. unfold sign.
    destruct (neg_sign k p i), (neg_sign k p j); reflexivity.
  - unfold pair_b, delta. rewrite (Nat.eqb_sym i j).
    destruct (Nat.eqb_spec j i) as [-> | _]; [| ring].
    rewrite !Nat.eqb_refl. unfold sign.
    destruct (neg_sign k p i), (neg_sign k q (Nat.lxor i (Nat.lxor p q))); reflexivity.
  - unfold pair_c, delta.
    rewrite (Nat.eqb_sym i (Nat.lxor j _)), lxor_eqb_move, (Nat.eqb_sym (Nat.lxor i _) j).
    destruct (Nat.eqb_spec j (Nat.lxor i (Nat.lxor p q))) as [-> | _]; [| ring].
    replace (Nat.lxor (Nat.lxor i (Nat.lxor p q)) (Nat.lxor p q)) with i by bits.
    rewrite <- partner_xor. unfold misaligned, sign.
    destruct (neg_sign k p i), (neg_sign k q (partner p q i)),
      (neg_sign k p (partner p q i)), (neg_sign k q i); reflexivity.
Qed.

Definition wick_gram_right := wick_sum gram_sign_right.

Theorem wick_gram_right_eq k : wick_gram_right k = wick_gram k.
Proof.
  unfold wick_gram_right, wick_gram, wick_sum.
  apply zsum_ext. intros p Hp. apply zsum_ext. intros q Hq.
  apply zsum_ext. intros i Hi. apply zsum_ext. intros j _.
  apply paired_sign_right; assumption.
Qed.

End GramWick.
