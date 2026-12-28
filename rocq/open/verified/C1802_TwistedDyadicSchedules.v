(** * C-1802, C-1803: the twisted-dyadic Cayley-Dickson schedules.

    Convention: a vector is a function from coordinate indices to scalars,
    read below 2^n.  [cd_mul n] is the doubling
    (a,b)(c,d) = (ac - conj(d)b, da + b conj(c)), the low index half first;
    [sed_mul] and [pathion_mul] agree with it at n = 4 and 5.  Bit i of a
    mask set means the sign -1 at index i.  The twist has the sign
    eps_k delta_p eta_(k xor p) at (k, p), and [corrections n tw] lists the
    (k, p, t) at which the Cayley-Dickson sign of e_p e_(k xor p) differs
    from the twist sign t ([true] is -1).

    [fwht], [corrections], [products] and [recombine] mirror [fwht],
    [TwistedDyadicSchedule::from_masks] and [mul_into] of gororoba-open
    crates/cd_kernel/src/cayley_dickson/twisted_dyadic.rs, and
    ci/compare_twisted_dyadic.sh runs both on the same inputs.  [products]
    lists every product of two quantities that depend on the operands:
    2^n products of the two Walsh-Hadamard transforms and one product
    a_p b_(k xor p) per correction.  [recombine] receives that list and
    neither operand, and forms no product of two of its entries: it adds,
    changes signs and doubles.  [schedule] divides its result by 2^n.

    The module proves, at the masks of that file:
    - [sedenion_schedule_eq], [pathion_schedule_eq]: the schedules equal
      [sed_mul] and [pathion_mul] for all real operands;
    - [sedenion_multiplications], [pathion_multiplications]: the product
      lists hold 108 and 404 entries, from 92 and 372 corrections with
      distinct (k, p);
    - known-bad controls: a changed mask bit changes the correction count,
      and a changed mask with the stored correction list, or a list short
      of one entry, differs from the product on a basis pair.

    Scope.  The counts are general multiplications; sign changes, doublings
    and the division by 2^n are excluded.  They bound these schedules from
    above and claim no minimality.  The equalities are over the reals.
    Cost.  The basis checks evaluate 256 and 1024 basis pairs by
    [vm_compute].  Rocq 9.3.0 on one host compiles the module in about 65 s
    and [rocq check] takes about 290 s. *)

From Stdlib Require Import List Bool Arith PeanoNat NArith ZArith Reals Lia Lra.
From OpenGororoba Require Import Prelude CayleyDicksonAlgebra Sedenion
  OctonionNorm Pathion.
Import ListNotations.

Local Open Scope nat_scope.

Record twist := mkTwist { tw_eps : N; tw_delta : N; tw_eta : N }.

Definition bit (mask : N) (i : nat) : bool := N.testbit mask (N.of_nat i).

Definition correction : Type := (nat * nat * bool)%type.

Inductive mult_spec := Diag (i : nat) | Corr (c : correction).

Section Schedule.
  Variable T : Type.
  Variables (zero : T) (add sub mul : T -> T -> T) (opp : T -> T).

  Definition sgn (negative : bool) (v : T) : T := if negative then opp v else v.

  Fixpoint cd_conj (n : nat) (x : nat -> T) : nat -> T :=
    match n with
    | O => x
    | S m => fun k => if k <? 2 ^ m then cd_conj m x k else opp (x k)
    end.

  Fixpoint cd_mul (n : nat) (x y : nat -> T) : nat -> T :=
    match n with
    | O => fun _ => mul (x 0) (y 0)
    | S m =>
        let h := 2 ^ m in
        let b := fun i => x (i + h) in
        let d := fun i => y (i + h) in
        fun k =>
          if k <? h
          then sub (cd_mul m x y k) (cd_mul m (cd_conj m d) b k)
          else add (cd_mul m d x (k - h)) (cd_mul m b (cd_conj m y) (k - h))
    end.

  Fixpoint fwht (n : nat) (v : nat -> T) : nat -> T :=
    match n with
    | O => v
    | S m =>
        let h := 2 ^ m in
        fun k =>
          if k <? h
          then fwht m (fun i => add (v i) (v (i + h))) k
          else fwht m (fun i => sub (v i) (v (i + h))) (k - h)
    end.

  Definition eval_mult (n : nat) (tw : twist) (a b : nat -> T)
    (s : mult_spec) : T :=
    match s with
    | Diag i =>
        mul (fwht n (fun p => sgn (bit (tw_delta tw) p) (a p)) i)
            (fwht n (fun q => sgn (bit (tw_eta tw) q) (b q)) i)
    | Corr (k, p, _) => mul (a p) (b (Nat.lxor k p))
    end.

  Definition specs (n : nat) (cs : list correction) : list mult_spec :=
    map Diag (seq 0 (2 ^ n)) ++ map Corr cs.

  Definition products (n : nat) (tw : twist) (cs : list correction)
    (a b : nat -> T) : list T :=
    map (eval_mult n tw a b) (specs n cs).

  Fixpoint corr_sum (k : nat) (cs : list correction) (m : list T) : T :=
    match cs, m with
    | (k', _, t) :: cs', v :: m' =>
        if k' =? k then add (sgn t v) (corr_sum k cs' m')
        else corr_sum k cs' m'
    | _, _ => zero
    end.

  Definition double (v : T) : T := add v v.

  (** Coordinate k of 2^n times the product, from the product list alone. *)
  Definition recombine (n : nat) (tw : twist) (cs : list correction)
    (m : list T) (k : nat) : T :=
    sub (sgn (bit (tw_eps tw) k) (fwht n (fun i => nth i m zero) k))
        (Nat.iter (S n) double (corr_sum k cs (skipn (2 ^ n) m))).
End Schedule.

(** ** The integer instance: sign table, correction list and basis check. *)

Definition cdZ := cd_mul Z Z.add Z.sub Z.mul Z.opp.
Definition productsZ := products Z Z.add Z.sub Z.mul Z.opp.
Definition recombineZ := recombine Z 0%Z Z.add Z.sub Z.opp.

Definition basisZ (p i : nat) : Z := if i =? p then 1%Z else 0%Z.

Definition sign_negative (n p q : nat) : bool :=
  (cdZ n (basisZ p) (basisZ q) (Nat.lxor p q) <? 0)%Z.

Definition twist_negative (tw : twist) (k p : nat) : bool :=
  xorb (xorb (bit (tw_eps tw) k) (bit (tw_delta tw) p))
       (bit (tw_eta tw) (Nat.lxor k p)).

Definition corrections (n : nat) (tw : twist) : list correction :=
  filter
    (fun c => let '(k, p, t) := c in
              negb (Bool.eqb (sign_negative n p (Nat.lxor k p)) t))
    (flat_map
       (fun k => map (fun p => (k, p, twist_negative tw k p)) (seq 0 (2 ^ n)))
       (seq 0 (2 ^ n))).

Definition agrees_at (n : nat) (tw : twist) (cs : list correction)
  (p q k : nat) (m : list Z) : bool :=
  (recombineZ n tw cs m k
   =? Z.of_nat (2 ^ n) * cdZ n (basisZ p) (basisZ q) k)%Z.

Definition in_range (n : nat) (c : correction) : bool :=
  let '(k, p, _) := c in (p <? 2 ^ n) && (Nat.lxor k p <? 2 ^ n).

(** The scaled schedule on every basis pair, and every correction reading
    coordinates below 2^n. *)
Definition basis_check (n : nat) (tw : twist) (cs : list correction) : bool :=
  forallb (in_range n) cs &&
  forallb (fun p =>
    forallb (fun q =>
      let m := productsZ n tw cs (basisZ p) (basisZ q) in
      forallb (fun k => agrees_at n tw cs p q k m) (seq 0 (2 ^ n)))
      (seq 0 (2 ^ n)))
    (seq 0 (2 ^ n)).

(** ** The real instance. *)

Definition cdR := cd_mul R Rplus Rminus Rmult Ropp.
Definition conjR := cd_conj R Ropp.
Definition fwhtR := fwht R Rplus Rminus.
Definition productsR := products R Rplus Rminus Rmult Ropp.
Definition recombineR := recombine R 0%R Rplus Rminus Ropp.

Definition schedule (n : nat) (tw : twist) (cs : list correction)
  (a b : nat -> R) (k : nat) : R :=
  (recombineR n tw cs (productsR n tw cs a b) k / 2 ^ n)%R.

Local Ltac bounds :=
  cbn [Nat.pow] in *; lia.

(** *** Operands that agree give equal values. *)

Lemma conj_pt n : forall x x' k,
  (forall i, x i = x' i) -> conjR n x k = conjR n x' k.
Proof.
  induction n as [|n IH]; intros x x' k H; unfold conjR in *; cbn [cd_conj].
  - apply H.
  - destruct (k <? 2 ^ n); [apply IH; exact H | rewrite H; reflexivity].
Qed.

Lemma cd_pt n : forall x x' y y' k,
  (forall i, x i = x' i) -> (forall i, y i = y' i) ->
  cdR n x y k = cdR n x' y' k.
Proof.
  induction n as [|n IH]; intros x x' y y' k Hx Hy; unfold cdR in *;
    cbn [cd_mul].
  - rewrite Hx, Hy. reflexivity.
  - destruct (k <? 2 ^ n); apply f_equal2; apply IH; intros;
      try apply Hx; try apply Hy;
      apply conj_pt; intros; (apply Hx || apply Hy).
Qed.

(** *** Coordinates at and above 2^n are not read. *)

Lemma conj_ext n : forall x x' k,
  (forall i, i < 2 ^ n -> x i = x' i) -> k < 2 ^ n ->
  conjR n x k = conjR n x' k.
Proof.
  induction n as [|n IH]; intros x x' k H Hk; unfold conjR in *; cbn [cd_conj].
  - apply H. exact Hk.
  - destruct (Nat.ltb_spec k (2 ^ n)).
    + apply IH; [intros; apply H; bounds | assumption].
    + rewrite H by exact Hk. reflexivity.
Qed.

Lemma cd_ext n : forall x x' y y' k,
  (forall i, i < 2 ^ n -> x i = x' i) ->
  (forall i, i < 2 ^ n -> y i = y' i) ->
  k < 2 ^ n -> cdR n x y k = cdR n x' y' k.
Proof.
  induction n as [|n IH]; intros x x' y y' k Hx Hy Hk; unfold cdR in *;
    cbn [cd_mul].
  - rewrite Hx, Hy by bounds. reflexivity.
  - destruct (Nat.ltb_spec k (2 ^ n)); apply f_equal2; apply IH; intros;
      try (apply Hx; bounds); try (apply Hy; bounds);
      try (apply conj_ext; [intros | assumption];
           (apply Hx || apply Hy); bounds);
      bounds.
Qed.

Lemma fwht_ext n : forall v v' k,
  (forall i, i < 2 ^ n -> v i = v' i) -> k < 2 ^ n ->
  fwhtR n v k = fwhtR n v' k.
Proof.
  induction n as [|n IH]; intros v v' k H Hk; unfold fwhtR in *; cbn [fwht].
  - apply H. exact Hk.
  - destruct (Nat.ltb_spec k (2 ^ n)); apply IH; try bounds;
      intros i Hi; rewrite (H i), (H (i + 2 ^ n)) by bounds; reflexivity.
Qed.

(** *** Linearity. *)

Definition lc (c : R) (x x' : nat -> R) : nat -> R :=
  fun i => (x i + c * x' i)%R.

Lemma conj_lin n : forall c x x' k,
  conjR n (lc c x x') k = (conjR n x k + c * conjR n x' k)%R.
Proof.
  induction n as [|n IH]; intros c x x' k; unfold conjR in *; cbn [cd_conj].
  - reflexivity.
  - destruct (k <? 2 ^ n); [apply IH | unfold lc; ring].
Qed.

Lemma cd_bilinear n :
  (forall c x x' y k,
     cdR n (lc c x x') y k = (cdR n x y k + c * cdR n x' y k)%R) /\
  (forall c x y y' k,
     cdR n x (lc c y y') k = (cdR n x y k + c * cdR n x y' k)%R).
Proof.
  induction n as [|n [IHl IHr]]; split.
  - intros. unfold cdR, lc. cbn [cd_mul]. ring.
  - intros. unfold cdR, lc. cbn [cd_mul]. ring.
  - intros c x x' y k. unfold cdR, conjR in *. cbn [cd_mul].
    change (fun i => lc c x x' (i + 2 ^ n))
      with (lc c (fun i => x (i + 2 ^ n)) (fun i => x' (i + 2 ^ n))).
    destruct (k <? 2 ^ n); rewrite ?IHl, ?IHr; ring.
  - intros c x y y' k. unfold cdR, conjR in *. cbn [cd_mul].
    change (fun i => lc c y y' (i + 2 ^ n))
      with (lc c (fun i => y (i + 2 ^ n)) (fun i => y' (i + 2 ^ n))).
    assert (J : forall v v' i,
      cd_conj R Ropp n (lc c v v') i
      = lc c (cd_conj R Ropp n v) (cd_conj R Ropp n v') i)
      by (intros; apply (conj_lin n)).
    assert (P : forall u v v' j,
      cd_mul R Rplus Rminus Rmult Ropp n (cd_conj R Ropp n (lc c v v')) u j
      = (cd_mul R Rplus Rminus Rmult Ropp n (cd_conj R Ropp n v) u j
         + c * cd_mul R Rplus Rminus Rmult Ropp n (cd_conj R Ropp n v') u j)%R).
    { intros. rewrite <- IHl. apply (cd_pt n); [apply J | reflexivity]. }
    assert (Q : forall u v v' j,
      cd_mul R Rplus Rminus Rmult Ropp n u (cd_conj R Ropp n (lc c v v')) j
      = (cd_mul R Rplus Rminus Rmult Ropp n u (cd_conj R Ropp n v) j
         + c * cd_mul R Rplus Rminus Rmult Ropp n u (cd_conj R Ropp n v') j)%R).
    { intros. rewrite <- IHr. apply (cd_pt n); [reflexivity | apply J]. }
    destruct (k <? 2 ^ n); rewrite ?P, ?Q, ?IHl, ?IHr; ring.
Qed.

Lemma fwht_lin n : forall c v v' k,
  fwhtR n (lc c v v') k = (fwhtR n v k + c * fwhtR n v' k)%R.
Proof.
  induction n as [|n IH]; intros c v v' k; unfold fwhtR in *; cbn [fwht].
  - reflexivity.
  - assert (E : forall m w w' j, (forall i, w i = w' i) ->
      fwht R Rplus Rminus m w j = fwht R Rplus Rminus m w' j).
    { clear. induction m as [|m IHm]; intros w w' j H; cbn [fwht];
        [apply H|].
      destruct (j <? 2 ^ m); apply IHm; intros; rewrite !H; reflexivity. }
    destruct (k <? 2 ^ n); rewrite <- IH; apply E; intros; unfold lc; ring.
Qed.

Lemma sgn_fwht_lin n neg c (v v' : nat -> R) i :
  fwhtR n (fun p => sgn R Ropp (neg p) (lc c v v' p)) i
  = (fwhtR n (fun p => sgn R Ropp (neg p) (v p)) i
     + c * fwhtR n (fun p => sgn R Ropp (neg p) (v' p)) i)%R.
Proof.
  rewrite <- fwht_lin. unfold fwhtR.
  assert (E : forall m w w' j, (forall i0, w i0 = w' i0) ->
    fwht R Rplus Rminus m w j = fwht R Rplus Rminus m w' j).
  { clear. induction m as [|m IHm]; intros w w' j H; cbn [fwht]; [apply H|].
    destruct (j <? 2 ^ m); apply IHm; intros; rewrite !H; reflexivity. }
  apply E. intros p. unfold sgn, lc. destruct (neg p); ring.
Qed.

Lemma nth_map_lin {A : Type} (c : R) (g g1 g2 : A -> R) :
  (forall s, g s = (g1 s + c * g2 s)%R) ->
  forall l i,
    nth i (map g l) 0%R
    = (nth i (map g1 l) 0 + c * nth i (map g2 l) 0)%R.
Proof.
  intros H. induction l as [|s l IH]; intros [|i]; cbn [map nth];
    try ring; auto.
Qed.

Lemma corr_sum_lin {A : Type} (c : R) (g g1 g2 : A -> R) :
  (forall s, g s = (g1 s + c * g2 s)%R) ->
  forall k cs l,
    corr_sum R 0%R Rplus Ropp k cs (map g l)
    = (corr_sum R 0%R Rplus Ropp k cs (map g1 l)
       + c * corr_sum R 0%R Rplus Ropp k cs (map g2 l))%R.
Proof.
  intros H k. induction cs as [|[[k' p] t] cs IH]; intros [|s l];
    cbn [map corr_sum]; try ring.
  destruct (k' =? k); rewrite IH; [| ring].
  unfold sgn. rewrite H. destruct t; ring.
Qed.

Lemma iter_double n v : Nat.iter n (double R Rplus) v = (2 ^ n * v)%R.
Proof.
  induction n as [|n IH]; cbn [Nat.iter nat_rect pow]; [ring|].
  unfold Nat.iter in IH. rewrite IH. unfold double. ring.
Qed.

Lemma recombine_lin {A : Type} n tw cs (c : R) (g g1 g2 : A -> R) l k :
  (forall s, g s = (g1 s + c * g2 s)%R) ->
  recombineR n tw cs (map g l) k
  = (recombineR n tw cs (map g1 l) k
     + c * recombineR n tw cs (map g2 l) k)%R.
Proof.
  intros H. unfold recombineR, recombine.
  rewrite !iter_double, !skipn_map, (corr_sum_lin c g g1 g2 H).
  assert (F : fwhtR n (fun i => nth i (map g l) 0%R) k
    = (fwhtR n (fun i => nth i (map g1 l) 0%R) k
       + c * fwhtR n (fun i => nth i (map g2 l) 0%R) k)%R).
  { rewrite <- fwht_lin. unfold fwhtR.
    assert (E : forall m w w' j, (forall i0, w i0 = w' i0) ->
      fwht R Rplus Rminus m w j = fwht R Rplus Rminus m w' j).
    { clear. induction m as [|m IHm]; intros w w' j Hw; cbn [fwht];
        [apply Hw|].
      destruct (j <? 2 ^ m); apply IHm; intros; rewrite !Hw; reflexivity. }
    apply E. intros i. apply (nth_map_lin c g g1 g2 H). }
  unfold fwhtR in F. rewrite F. unfold sgn.
  destruct (bit (tw_eps tw) k); ring.
Qed.

(** The defect of the scaled schedule, linear in each operand. *)
Definition defect (n : nat) (tw : twist) (cs : list correction) (k : nat)
  (a b : nat -> R) : R :=
  (recombineR n tw cs (productsR n tw cs a b) k - 2 ^ n * cdR n a b k)%R.

Lemma defect_lin_l n tw cs k c a a' b :
  defect n tw cs k (lc c a a') b
  = (defect n tw cs k a b + c * defect n tw cs k a' b)%R.
Proof.
  unfold defect, productsR, products.
  rewrite (recombine_lin n tw cs c _
    (eval_mult R Rplus Rminus Rmult Ropp n tw a b)
    (eval_mult R Rplus Rminus Rmult Ropp n tw a' b)).
  - rewrite (proj1 (cd_bilinear n)). ring.
  - intros [i|[[j p] t]]; cbn [eval_mult].
    + pose proof (sgn_fwht_lin n (bit (tw_delta tw)) c a a' i) as E.
      unfold fwhtR in E. rewrite E. ring.
    + unfold lc. ring.
Qed.

Lemma defect_lin_r n tw cs k c a b b' :
  defect n tw cs k a (lc c b b')
  = (defect n tw cs k a b + c * defect n tw cs k a b')%R.
Proof.
  unfold defect, productsR, products.
  rewrite (recombine_lin n tw cs c _
    (eval_mult R Rplus Rminus Rmult Ropp n tw a b)
    (eval_mult R Rplus Rminus Rmult Ropp n tw a b')).
  - rewrite (proj2 (cd_bilinear n)). ring.
  - intros [i|[[j p] t]]; cbn [eval_mult].
    + pose proof (sgn_fwht_lin n (bit (tw_eta tw)) c b b' i) as E.
      unfold fwhtR in E. rewrite E. ring.
    + unfold lc. ring.
Qed.

(** *** A linear form that vanishes on the basis vanishes. *)

Definition basisR (p i : nat) : R := IZR (basisZ p i).

Lemma linear_vanishes (N : nat) (F : (nat -> R) -> R) :
  (forall c x x', F (lc c x x') = (F x + c * F x')%R) ->
  (forall x x', (forall i, i < N -> x i = x' i) -> F x = F x') ->
  (forall p, p < N -> F (basisR p) = 0%R) ->
  forall x, F x = 0%R.
Proof.
  intros Lin Ext Basis x.
  set (trunc := fun m i => if i <? m then x i else 0%R).
  assert (Z0 : F (fun _ => 0%R) = 0%R).
  { pose proof (Lin (-1)%R (fun _ => 0%R) (fun _ => 0%R)) as E.
    rewrite (Ext (lc (-1) (fun _ => 0%R) (fun _ => 0%R)) (fun _ => 0%R)) in E
      by (intros; unfold lc; ring).
    lra. }
  assert (T : forall m, m <= N -> F (trunc m) = 0%R).
  { induction m as [|m IH]; intros Hm.
    - rewrite <- Z0. apply Ext. intros. reflexivity.
    - rewrite (Ext (trunc (S m)) (lc (x m) (trunc m) (basisR m))).
      + rewrite Lin, IH, Basis by lia. ring.
      + intros i _. unfold lc, trunc, basisR, basisZ.
        destruct (Nat.eqb_spec i m) as [->|Ne].
        * rewrite (proj2 (Nat.ltb_lt m (S m))), Nat.ltb_irrefl by lia. ring.
        * destruct (Nat.ltb_spec i m).
          -- rewrite (proj2 (Nat.ltb_lt i (S m))) by lia. ring.
          -- rewrite (proj2 (Nat.ltb_ge i (S m))) by lia. ring. }
  rewrite (Ext x (trunc N)); [apply T; lia|].
  intros i Hi. unfold trunc. rewrite (proj2 (Nat.ltb_lt i N) Hi). reflexivity.
Qed.

(** *** The integer computation read over the reals. *)

Lemma conj_IZR n : forall x k,
  conjR n (fun i => IZR (x i)) k = IZR (cd_conj Z Z.opp n x k).
Proof.
  induction n as [|n IH]; intros x k; unfold conjR in *; cbn [cd_conj];
    [reflexivity|].
  destruct (k <? 2 ^ n); [apply IH | rewrite opp_IZR; reflexivity].
Qed.

Lemma cd_IZR n : forall x y k,
  cdR n (fun i => IZR (x i)) (fun i => IZR (y i)) k = IZR (cdZ n x y k).
Proof.
  induction n as [|n IH]; intros x y k; unfold cdR, cdZ in *; cbn [cd_mul].
  - rewrite mult_IZR. reflexivity.
  - assert (J : forall v i,
      cd_conj R Ropp n (fun i0 => IZR (v i0)) i = IZR (cd_conj Z Z.opp n v i))
      by (intros; apply conj_IZR).
    assert (P : forall u v j,
      cd_mul R Rplus Rminus Rmult Ropp n
        (cd_conj R Ropp n (fun i => IZR (v i))) (fun i => IZR (u i)) j
      = IZR (cd_mul Z Z.add Z.sub Z.mul Z.opp n (cd_conj Z Z.opp n v) u j)).
    { intros. rewrite <- IH. apply (cd_pt n); [apply J | reflexivity]. }
    assert (Q : forall u v j,
      cd_mul R Rplus Rminus Rmult Ropp n
        (fun i => IZR (u i)) (cd_conj R Ropp n (fun i => IZR (v i))) j
      = IZR (cd_mul Z Z.add Z.sub Z.mul Z.opp n u (cd_conj Z Z.opp n v) j)).
    { intros. rewrite <- IH. apply (cd_pt n); [reflexivity | apply J]. }
    destruct (k <? 2 ^ n).
    + rewrite minus_IZR, <- IH, <- P. reflexivity.
    + rewrite plus_IZR, <- IH, <- Q. reflexivity.
Qed.

Lemma fwht_IZR n : forall v k,
  fwhtR n (fun i => IZR (v i)) k = IZR (fwht Z Z.add Z.sub n v k).
Proof.
  induction n as [|n IH]; intros v k; unfold fwhtR in *; cbn [fwht];
    [reflexivity|].
  assert (E : forall m w w' j, (forall i, w i = w' i) ->
    fwht R Rplus Rminus m w j = fwht R Rplus Rminus m w' j).
  { clear. induction m as [|m IHm]; intros w w' j H; cbn [fwht]; [apply H|].
    destruct (j <? 2 ^ m); apply IHm; intros; rewrite !H; reflexivity. }
  destruct (k <? 2 ^ n); rewrite <- IH; apply E; intros;
    [rewrite plus_IZR | rewrite minus_IZR]; reflexivity.
Qed.

Lemma products_IZR n tw cs a b :
  productsR n tw cs (fun i => IZR (a i)) (fun i => IZR (b i))
  = map IZR (productsZ n tw cs a b).
Proof.
  unfold productsR, productsZ, products. rewrite map_map.
  apply map_ext. intros [i|[[k p] t]]; cbn [eval_mult].
  - rewrite mult_IZR, <- !fwht_IZR. unfold fwhtR.
    assert (E : forall m w w' j, (forall i0, w i0 = w' i0) ->
      fwht R Rplus Rminus m w j = fwht R Rplus Rminus m w' j).
    { clear. induction m as [|m IHm]; intros w w' j H; cbn [fwht]; [apply H|].
      destruct (j <? 2 ^ m); apply IHm; intros; rewrite !H; reflexivity. }
    apply f_equal2; apply E; intros q; unfold sgn;
      [destruct (bit (tw_delta tw) q) | destruct (bit (tw_eta tw) q)];
      rewrite ?opp_IZR; reflexivity.
  - rewrite mult_IZR. reflexivity.
Qed.

Lemma corr_sum_IZR k cs : forall m,
  corr_sum R 0%R Rplus Ropp k cs (map IZR m)
  = IZR (corr_sum Z 0%Z Z.add Z.opp k cs m).
Proof.
  induction cs as [|[[k' p] t] cs IH]; intros [|v m]; cbn [map corr_sum];
    try reflexivity.
  destruct (k' =? k); rewrite IH; [|reflexivity].
  rewrite plus_IZR. unfold sgn. destruct t; rewrite ?opp_IZR; reflexivity.
Qed.

Lemma iter_double_IZR n v :
  Nat.iter n (double R Rplus) (IZR v) = IZR (Nat.iter n (double Z Z.add) v).
Proof.
  induction n as [|n IH]; cbn [Nat.iter nat_rect]; [reflexivity|].
  unfold Nat.iter in IH. rewrite IH. unfold double. rewrite plus_IZR.
  reflexivity.
Qed.

Lemma recombine_IZR n tw cs m k :
  recombineR n tw cs (map IZR m) k = IZR (recombineZ n tw cs m k).
Proof.
  unfold recombineR, recombineZ, recombine.
  rewrite minus_IZR, skipn_map, corr_sum_IZR, iter_double_IZR.
  apply f_equal2; [|reflexivity].
  assert (F : fwhtR n (fun i => nth i (map IZR m) 0%R) k
    = IZR (fwht Z Z.add Z.sub n (fun i => nth i m 0%Z) k)).
  { rewrite <- fwht_IZR. unfold fwhtR.
    assert (E : forall d w w' j, (forall i0, w i0 = w' i0) ->
      fwht R Rplus Rminus d w j = fwht R Rplus Rminus d w' j).
    { clear. induction d as [|d IHd]; intros w w' j H; cbn [fwht]; [apply H|].
      destruct (j <? 2 ^ d); apply IHd; intros; rewrite !H; reflexivity. }
    apply E. intros i. apply (map_nth IZR). }
  unfold fwhtR in F. rewrite F. unfold sgn.
  destruct (bit (tw_eps tw) k); rewrite ?opp_IZR; reflexivity.
Qed.

(** ** The basis check gives the product for all real operands. *)

Lemma pow2_IZR n : IZR (Z.of_nat (2 ^ n)) = (2 ^ n)%R.
Proof. rewrite <- INR_IZR_INZ, pow_INR. reflexivity. Qed.

Theorem schedule_correct n tw cs :
  basis_check n tw cs = true ->
  forall a b k, k < 2 ^ n -> schedule n tw cs a b k = cdR n a b k.
Proof.
  intros Check a b k Hk.
  assert (Basis : forall p q, p < 2 ^ n -> q < 2 ^ n ->
    defect n tw cs k (basisR p) (basisR q) = 0%R).
  { intros p q Hp Hq. unfold defect, basisR.
    rewrite products_IZR, recombine_IZR, cd_IZR, <- pow2_IZR, <- mult_IZR.
    unfold basis_check in Check. apply andb_true_iff in Check as [_ Check].
    assert (In_seq : forall j, j < 2 ^ n -> In j (seq 0 (2 ^ n)))
      by (intros; apply in_seq; lia).
    pose proof (proj1 (forallb_forall _ _) Check p (In_seq p Hp)) as Cp.
    pose proof (proj1 (forallb_forall _ _) Cp q (In_seq q Hq)) as Cq.
    cbv beta zeta in Cq.
    pose proof (proj1 (forallb_forall _ _) Cq k (In_seq k Hk)) as Ck.
    clear Check Cp Cq. rename Ck into Check.
    unfold agrees_at in Check. apply Z.eqb_eq in Check.
    rewrite Check. ring. }
  assert (Ext : forall x x' y y',
    (forall i, i < 2 ^ n -> x i = x' i) ->
    (forall i, i < 2 ^ n -> y i = y' i) ->
    defect n tw cs k x y = defect n tw cs k x' y').
  { intros x x' y y' Hx Hy. unfold defect. apply f_equal2.
    - apply (f_equal (fun m => recombineR n tw cs m k)).
      unfold productsR, products. apply map_ext_in.
      intros s Hs. unfold specs in Hs. apply in_app_or in Hs.
      assert (E : forall m w w' j,
        (forall i, i < 2 ^ m -> w i = w' i) -> j < 2 ^ m ->
        fwht R Rplus Rminus m w j = fwht R Rplus Rminus m w' j)
        by (intros; apply (fwht_ext m); assumption).
      destruct Hs as [Hs|Hs]; apply in_map_iff in Hs.
      + destruct Hs as (i & <- & Hi). apply in_seq in Hi. cbn [eval_mult].
        apply f_equal2; apply E; try lia; intros q Hq;
          [rewrite Hx by exact Hq | rewrite Hy by exact Hq]; reflexivity.
      + destruct Hs as ([[j p] t] & <- & Hin). cbn [eval_mult].
        unfold basis_check in Check. apply andb_true_iff in Check as [R _].
        apply (proj1 (forallb_forall _ _)) with (x := (j, p, t)) in R;
          [|exact Hin].
        cbn [in_range] in R.
        apply andb_true_iff in R as [R1 R2].
        apply Nat.ltb_lt in R1, R2.
        rewrite Hx by exact R1. rewrite Hy by exact R2. reflexivity.
    - apply f_equal. apply (cd_ext n); assumption. }
  unfold schedule.
  assert (D : defect n tw cs k a b = 0%R).
  { apply (linear_vanishes (2 ^ n) (fun x => defect n tw cs k x b)).
    - intros. apply defect_lin_l.
    - intros. apply Ext; [assumption | reflexivity].
    - intros p Hp.
      apply (linear_vanishes (2 ^ n) (fun y => defect n tw cs k (basisR p) y)).
      + intros. apply defect_lin_r.
      + intros. apply Ext; [reflexivity | assumption].
      + intros q Hq. apply Basis; assumption. }
  unfold defect in D.
  apply Rminus_diag_uniq in D. rewrite D. unfold Rdiv.
  rewrite Rmult_comm, <- Rmult_assoc, Rinv_l, Rmult_1_l
    by (apply pow_nonzero; lra).
  reflexivity.
Qed.

(** ** The stored twists. *)

Definition sedenion_twist : twist :=
  mkTwist 0xf297 0x11c9 0x55a1.
Definition pathion_twist : twist :=
  mkTwist 0x6529d764 0xa2847ba3 0x4b36c843.

Definition sedenion_corrections : list correction :=
  Eval vm_compute in corrections 4 sedenion_twist.
Definition pathion_corrections : list correction :=
  Eval vm_compute in corrections 5 pathion_twist.

Theorem sedenion_corrections_of_masks :
  corrections 4 sedenion_twist = sedenion_corrections.
Proof. vm_compute. reflexivity. Qed.

Theorem pathion_corrections_of_masks :
  corrections 5 pathion_twist = pathion_corrections.
Proof. vm_compute. reflexivity. Qed.

Theorem sedenion_basis_check :
  basis_check 4 sedenion_twist sedenion_corrections = true.
Proof. vm_compute. reflexivity. Qed.

Theorem pathion_basis_check :
  basis_check 5 pathion_twist pathion_corrections = true.
Proof. vm_compute. reflexivity. Qed.

(** ** Multiplication counts. *)

Lemma products_length n tw cs a b :
  length (productsR n tw cs a b) = 2 ^ n + length cs.
Proof.
  unfold productsR, products, specs.
  rewrite length_map, length_app, !length_map, length_seq. reflexivity.
Qed.

Definition correction_pair (c : correction) : nat * nat :=
  let '(k, p, _) := c in (k, p).

Definition pair_dec : forall x y : nat * nat, {x = y} + {x <> y}.
Proof. decide equality; apply Nat.eq_dec. Defined.

Lemma distinct_by_nodup (l : list (nat * nat)) :
  nodup pair_dec l = l -> NoDup l.
Proof. intros H. rewrite <- H. apply NoDup_nodup. Qed.

Theorem sedenion_multiplications :
  (forall a b,
     length (productsR 4 sedenion_twist sedenion_corrections a b) = 108) /\
  length sedenion_corrections = 92 /\
  NoDup (map correction_pair sedenion_corrections).
Proof.
  split; [intros; rewrite products_length; vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|].
  apply distinct_by_nodup. vm_compute. reflexivity.
Qed.

Theorem pathion_multiplications :
  (forall a b,
     length (productsR 5 pathion_twist pathion_corrections a b) = 404) /\
  length pathion_corrections = 372 /\
  NoDup (map correction_pair pathion_corrections).
Proof.
  split; [intros; rewrite products_length; vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|].
  apply distinct_by_nodup. vm_compute. reflexivity.
Qed.

(** ** The schedules equal [sed_mul] and [pathion_mul]. *)

Definition sed_list (x : CDSed) : list R :=
  let q v := [qa v; qb v; qc v; qd v] in
  let o v := q (oct_lo v) ++ q (oct_hi v) in
  o (sed_lo x) ++ o (sed_hi x).

Definition sed_fun (x : CDSed) (i : nat) : R := nth i (sed_list x) 0%R.

Definition pathion_fun (x : CDPathion) (i : nat) : R :=
  nth i (sed_list (pathion_lo x) ++ sed_list (pathion_hi x)) 0%R.

Definition sed_of (f : nat -> R) : CDSed :=
  let q j := mkQuat (f j) (f (j + 1)) (f (j + 2)) (f (j + 3)) in
  mkSed (mkOct (q 0) (q 4)) (mkOct (q 8) (q 12)).

Definition pathion_of (f : nat -> R) : CDPathion :=
  mkPathion (sed_of f) (sed_of (fun i => f (i + 16))).

Lemma sed_of_ext f g :
  (forall i, i < 16 -> f i = g i) -> sed_of f = sed_of g.
Proof.
  intros H. unfold sed_of. cbn [Nat.add]. rewrite !H by lia. reflexivity.
Qed.

Lemma pathion_of_ext f g :
  (forall i, i < 32 -> f i = g i) -> pathion_of f = pathion_of g.
Proof.
  intros H. unfold pathion_of. apply f_equal2; apply sed_of_ext;
    intros; apply H; lia.
Qed.

Lemma cd_sed_mul x y :
  sed_of (cdR 4 (sed_fun x) (sed_fun y)) = sed_mul x y.
Proof.
  destruct x as [[[x0 x1 x2 x3] [x4 x5 x6 x7]]
                 [[x8 x9 x10 x11] [x12 x13 x14 x15]]].
  destruct y as [[[y0 y1 y2 y3] [y4 y5 y6 y7]]
                 [[y8 y9 y10 y11] [y12 y13 y14 y15]]].
  cbv -[Rplus Rminus Rmult Ropp].
  apply (f_equal2 mkSed); apply (f_equal2 mkOct); apply (f_equal4 mkQuat); ring.
Qed.

Lemma cd_pathion_mul x y :
  pathion_of (cdR 5 (pathion_fun x) (pathion_fun y)) = pathion_mul x y.
Proof.
  destruct x as [[[[x0 x1 x2 x3] [x4 x5 x6 x7]]
                  [[x8 x9 x10 x11] [x12 x13 x14 x15]]]
                 [[[x16 x17 x18 x19] [x20 x21 x22 x23]]
                  [[x24 x25 x26 x27] [x28 x29 x30 x31]]]].
  destruct y as [[[[y0 y1 y2 y3] [y4 y5 y6 y7]]
                  [[y8 y9 y10 y11] [y12 y13 y14 y15]]]
                 [[[y16 y17 y18 y19] [y20 y21 y22 y23]]
                  [[y24 y25 y26 y27] [y28 y29 y30 y31]]]].
  cbv -[Rplus Rminus Rmult Ropp].
  apply (f_equal2 mkPathion); apply (f_equal2 mkSed); apply (f_equal2 mkOct);
    apply (f_equal4 mkQuat); ring.
Qed.

Theorem sedenion_schedule_eq : forall x y : CDSed,
  sed_of (schedule 4 sedenion_twist sedenion_corrections
            (sed_fun x) (sed_fun y)) = sed_mul x y.
Proof.
  intros x y. rewrite <- cd_sed_mul. apply sed_of_ext.
  intros k Hk. apply schedule_correct; [exact sedenion_basis_check | exact Hk].
Qed.

Theorem pathion_schedule_eq : forall x y : CDPathion,
  pathion_of (schedule 5 pathion_twist pathion_corrections
                (pathion_fun x) (pathion_fun y)) = pathion_mul x y.
Proof.
  intros x y. rewrite <- cd_pathion_mul. apply pathion_of_ext.
  intros k Hk. apply schedule_correct; [exact pathion_basis_check | exact Hk].
Qed.

(** ** Known-bad controls.

    Bit 0 of an eps mask flipped. *)

Definition sedenion_mutated : twist :=
  mkTwist 0xf296 0x11c9 0x55a1.
Definition pathion_mutated : twist :=
  mkTwist 0x6529d765 0xa2847ba3 0x4b36c843.

(** The correction counts move from 92 to 96 and from 372 to 376. *)
Example control_mutated_counts :
  length (corrections 4 sedenion_mutated) = 96 /\
  length (corrections 5 pathion_mutated) = 376.
Proof. vm_compute. split; reflexivity. Qed.

(** The row twist alone leaves the 106 corrections of the Cariow 2013
    schedule. *)
Example control_row_twist_count :
  length (corrections 4 (mkTwist 0x1 0 0)) = 106.
Proof. vm_compute. reflexivity. Qed.

(** A mutated twist with the stored list differs from the product at
    e_0 e_0, coordinate 0. *)
Example control_sedenion_stale_list :
  agrees_at 4 sedenion_mutated sedenion_corrections 0 0 0
    (productsZ 4 sedenion_mutated sedenion_corrections
       (basisZ 0) (basisZ 0)) = false /\
  basis_check 4 sedenion_mutated sedenion_corrections = false.
Proof. vm_compute. split; reflexivity. Qed.

Example control_pathion_stale_list :
  agrees_at 5 pathion_mutated pathion_corrections 0 0 0
    (productsZ 5 pathion_mutated pathion_corrections
       (basisZ 0) (basisZ 0)) = false /\
  basis_check 5 pathion_mutated pathion_corrections = false.
Proof. vm_compute. split; reflexivity. Qed.

(** The stored twist with its first correction removed. *)
Example control_sedenion_short_list :
  agrees_at 4 sedenion_twist (tl sedenion_corrections) 0 0 0
    (productsZ 4 sedenion_twist (tl sedenion_corrections)
       (basisZ 0) (basisZ 0)) = false.
Proof. vm_compute. reflexivity. Qed.

Example control_pathion_short_list :
  agrees_at 5 pathion_twist (tl pathion_corrections) 1 1 0
    (productsZ 5 pathion_twist (tl pathion_corrections)
       (basisZ 1) (basisZ 1)) = false.
Proof. vm_compute. reflexivity. Qed.
