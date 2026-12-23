(** The kernel of left multiplication by a pair of pure elements as two kernels
    of half the size, at every level, over a commutative ring that holds i with
    i i = -1 and the inverse of 2.

    Convention: the tower of CdTowerRing.v, with the product
    (p, q)(c, d) = (p c - conj(d) q, d p + q conj(c)), and pure k a means
    conj(a) = -a. For s in the ring, block k s p q x = p x + s (x q).

    For pure p and q and y = conj(d) the equation (p, q)(c, d) = 0 reads
    p c - y q = 0 and p y + c q = 0. In the coordinates u = c + i y and
    v = c - i y the sum and the difference of the first equation and i times the
    second separate:

        block i p q u = 0    and    block (- i) p q v = 0.

    The map (c, d) -> (u, v) is additive, commutes with scalars and has the
    inverse join, so ker L_(p, q) is carried onto the product of the kernels of
    the two blocks (kernel_blocks, kernel_join). Over a field its dimension is
    the sum of the two dimensions. With z = p + i q and z' = p - i q the first
    block sends 1 to z (block_one) and the pure x to z' x plus a multiple of 1,
    so for the 32-dimensional algebra the nullity of (p, q) is a sum over the
    complexified 16-dimensional coordinates z and z' of CdTwistedProduct.v, whose
    W8_ideal_exchange gives the corresponding identity of ideals.

    The nullity of (p, q) differs in general from the sum of the nullities of z
    and z': each block borders the pure block of one of the two by the other.
    Rows A5-225 and A5-227 of docs/evidence/a5-exceptional-fibers/ledger.tsv of
    gororoba-quantum read both numbers on samples. The Lean statement over a
    field, with the dimensions, is Tower.finrank_ker_mulLeft_mk_eq_add of
    lean/GororobaMath/CayleyDickson/SplitKernelBlocks.lean. *)

From Stdlib Require Import Ring ZArith Zmod.
Require CdTwistedProduct.
Require Import CdTowerRing.

Module SplitKernelBlocks (D : CdTwistedProduct.TwistedRing).
Module T := RingTower D.
Add Ring split_kernel_ring : D.ring_th.

Definition minus_i : D.t := D.opp D.i.

Lemma minus_i_squared : D.mul minus_i minus_i = D.opp D.one.
Proof. unfold minus_i. ring [D.i_squared]. Qed.

(** The coordinates decide each vector identity; i i = -1 enters as a ring
    equation. *)
Ltac coordinates := repeat rewrite ?T.coord_add, ?T.coord_scale, ?T.coord_zero.
Ltac split_vec :=
  apply T.ext; intros ? _; coordinates;
  unfold minus_i, T.neg_one; ring [D.i_squared].

Definition block k (s : D.t) (p q x : T.cd k) : T.cd k :=
  T.add k (T.mul k p x) (T.scale k s (T.mul k x q)).

(** The split coordinate c + s conj(d) of the pair (c, d). *)
Definition split k (s : D.t) (x : T.cd (S k)) : T.cd k :=
  T.add k (fst x) (T.scale k s (T.conjugate k (snd x))).

(** The pair with split coordinates u at i and v at -i. *)
Definition join k (u v : T.cd k) : T.cd (S k) :=
  (T.scale k D.inv2 (T.add k u v),
   T.scale k (D.mul D.inv2 minus_i) (T.conjugate k (T.add k u (T.scale k T.neg_one v)))).

Lemma split_add k s x y : split k s (T.add (S k) x y) = T.add k (split k s x) (split k s y).
Proof. unfold split. simpl. rewrite T.conj_add. split_vec. Qed.

Lemma split_scale k s r x : split k s (T.scale (S k) r x) = T.scale k r (split k s x).
Proof. unfold split. simpl. rewrite T.conj_scale. split_vec. Qed.

(** Twice a ring element times 1/2. *)
Lemma half_double (a : D.t) : D.mul D.inv2 (D.add a a) = a.
Proof.
  transitivity (D.mul (D.mul (D.add D.one D.one) D.inv2) a); [ring |].
  rewrite D.two_inverse. ring.
Qed.

Lemma split_join_i k u v : split k D.i (join k u v) = u.
Proof.
  unfold split, join. simpl. rewrite T.conj_scale, T.conj_conj.
  apply T.ext; intros n _; coordinates. unfold minus_i, T.neg_one.
  transitivity (D.mul D.inv2 (D.add (T.coord k u n) (T.coord k u n))); [ring [D.i_squared] |].
  apply half_double.
Qed.

Lemma split_join_minus_i k u v : split k minus_i (join k u v) = v.
Proof.
  unfold split, join. simpl. rewrite T.conj_scale, T.conj_conj.
  apply T.ext; intros n _; coordinates. unfold minus_i, T.neg_one.
  transitivity (D.mul D.inv2 (D.add (T.coord k v n) (T.coord k v n))); [ring [D.i_squared] |].
  apply half_double.
Qed.

Lemma join_split k x : join k (split k D.i x) (split k minus_i x) = x.
Proof.
  destruct x as [c d]. unfold join, split. simpl. f_equal.
  - apply T.ext; intros n _; coordinates. unfold minus_i.
    transitivity (D.mul D.inv2 (D.add (T.coord k c n) (T.coord k c n))); [ring |].
    apply half_double.
  - rewrite !T.conj_add, !T.conj_scale, !T.conj_add, !T.conj_scale, !T.conj_conj.
    apply T.ext; intros n _; coordinates. unfold minus_i, T.neg_one.
    transitivity (D.mul D.inv2 (D.add (T.coord k d n) (T.coord k d n))); [ring [D.i_squared] |].
    apply half_double.
Qed.

(** The two equations of the kernel, the second conjugated. *)
Definition first_equation k (p q : T.cd k) (x : T.cd (S k)) : T.cd k :=
  T.add k (T.mul k p (fst x)) (T.scale k T.neg_one (T.mul k (T.conjugate k (snd x)) q)).
Definition second_equation k (p q : T.cd k) (x : T.cd (S k)) : T.cd k :=
  T.add k (T.mul k p (T.conjugate k (snd x))) (T.mul k (fst x) q).

Lemma mul_pair_zero k (p q : T.cd k) x :
  T.pure k p -> T.pure k q ->
  (T.mul (S k) (p, q) x = T.zero (S k) <->
   first_equation k p q x = T.zero k /\ second_equation k p q x = T.zero k).
Proof.
  intros hp hq. destruct x as [c d]. unfold first_equation, second_equation. simpl.
  assert (hsnd : T.conjugate k (T.add k (T.mul k d p) (T.mul k q (T.conjugate k c))) =
    T.scale k T.neg_one (T.add k (T.mul k p (T.conjugate k d)) (T.mul k c q))).
  { rewrite T.conj_add, !T.conj_mul, T.conj_conj, hp, hq, T.mul_scale_l, T.mul_scale_r. split_vec. }
  split.
  - intro h. injection h as h1 h2. split; [exact h1 |].
    apply T.scale_neg_one_zero. rewrite <- hsnd, h2. apply T.conj_zero.
  - intros [h1 h2]. f_equal; [exact h1 |].
    rewrite <- (T.conj_conj k (T.add k (T.mul k d p) (T.mul k q (T.conjugate k c)))), hsnd, h2.
    rewrite T.scale_zero. apply T.conj_zero.
Qed.

(** The block at a split coordinate is the first equation plus s times the second,
    for each square root s of -1. *)
Lemma block_split k s p q x : D.mul s s = D.opp D.one ->
  block k s p q (split k s x) =
  T.add k (first_equation k p q x) (T.scale k s (second_equation k p q x)).
Proof.
  intro hs. unfold block, split, first_equation, second_equation.
  rewrite T.mul_add_r, T.mul_add_l, T.mul_scale_r, T.mul_scale_l.
  apply T.ext; intros ? _; coordinates. unfold T.neg_one. ring [hs].
Qed.

(** **The kernel in split coordinates.** *)
Theorem kernel_blocks k p q x :
  T.pure k p -> T.pure k q ->
  (T.mul (S k) (p, q) x = T.zero (S k) <->
   block k D.i p q (split k D.i x) = T.zero k /\
   block k minus_i p q (split k minus_i x) = T.zero k).
Proof.
  intros hp hq. rewrite (mul_pair_zero k p q x hp hq).
  rewrite (block_split k D.i p q x D.i_squared), (block_split k minus_i p q x minus_i_squared).
  set (a := first_equation k p q x). set (b := second_equation k p q x). split.
  - intros [ha hb]. rewrite ha, hb. split; split_vec.
  - intros [h1 h2].
    assert (ha : a = T.scale k D.inv2
        (T.add k (T.add k a (T.scale k D.i b)) (T.add k a (T.scale k minus_i b)))).
    { apply T.ext; intros n _; coordinates. unfold minus_i.
      transitivity (D.mul D.inv2 (D.add (T.coord k a n) (T.coord k a n)));
        [symmetry; apply half_double | ring]. }
    assert (hb : b = T.scale k (D.mul D.inv2 minus_i)
        (T.add k (T.add k a (T.scale k D.i b))
          (T.scale k T.neg_one (T.add k a (T.scale k minus_i b))))).
    { apply T.ext; intros n _; coordinates. unfold minus_i, T.neg_one.
      transitivity (D.mul D.inv2 (D.add (T.coord k b n) (T.coord k b n)));
        [symmetry; apply half_double | ring [D.i_squared]]. }
    split; [rewrite ha | rewrite hb]; rewrite h1, h2; split_vec.
Qed.

(** Every pair of block kernel vectors comes from one kernel vector of (p, q). *)
Theorem kernel_join k p q u v :
  T.pure k p -> T.pure k q ->
  (T.mul (S k) (p, q) (join k u v) = T.zero (S k) <->
   block k D.i p q u = T.zero k /\ block k minus_i p q v = T.zero k).
Proof.
  intros hp hq. rewrite (kernel_blocks k p q (join k u v) hp hq).
  rewrite split_join_i, split_join_minus_i. reflexivity.
Qed.

Lemma block_one k s p q : block k s p q (T.one k) = T.add k p (T.scale k s q).
Proof. unfold block. rewrite T.mul_one_r, T.mul_one_l. reflexivity. Qed.

End SplitKernelBlocks.

(** The signature is satisfiable: Zmod 5 with i = 2 and 1/2 = 3. *)
Module Mod5SplitKernelBlocks := SplitKernelBlocks CdTwistedProduct.Zmod5.
