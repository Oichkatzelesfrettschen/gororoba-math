(** For the real 32-dimensional Cayley-Dickson left matrix, the homogeneous
    fourth-degree bound is tr((L^T L)^2) <= 88 |x|^4. The sign at row r,
    column j is the tower's [sigma] on (r XOR j,j). Polynomial normalization
    identifies the deficit with a sum of squares and products of nonnegative
    factors, whose evaluation is nonnegative for every real input. *)

From Stdlib Require Import Reals Qreals ZArith QArith List Lra.
From Stdlib.micromega Require Import RMicromega RingMicromega EnvRing.
Require Import CdTowerBasisSign.
Import ListNotations.

Module PathionGram.

Local Open Scope R_scope.
Local Abbreviation expr := (PExpr Q).
Definition ec (z : Z) : expr := PEc (inject_Z z).
Definition coord (i : nat) : expr := PEX (Pos.of_succ_nat i).
Definition square (p : expr) := PEmul p p.
Definition esum (l : list expr) := fold_right PEadd (ec 0) l.
Definition tab (n : nat) (f : nat -> expr) := esum (map f (seq 0 n)).
Definition entry (r j : nat) : expr :=
  let i := Nat.lxor r j in PEmul (ec (sigma 5 i j)) (coord i).
Definition gram (i j : nat) : expr := tab 32 (fun r => PEmul (entry r i) (entry r j)).
Definition gram_quartic : expr := tab 32 (fun i => tab 32 (fun j => square (gram i j))).
Definition squared_length : expr := tab 32 (fun i => square (coord i)).
Definition deficit := PEsub (PEmul (ec 88) (square squared_length)) gram_quartic.

Inductive nonnegative :=
| constant (n : nat)
| squared (p : expr)
| plus (x y : nonnegative)
| times (x y : nonnegative).

Fixpoint to_expr (x : nonnegative) : expr :=
  match x with
  | constant n => ec (Z.of_nat n)
  | squared p => square p
  | plus a b => PEadd (to_expr a) (to_expr b)
  | times a b => PEmul (to_expr a) (to_expr b)
  end.

Definition ns (l : list nonnegative) := fold_right plus (constant 0) l.
Definition scale (n : nat) (x : nonnegative) := times (constant n) x.
Definition vec := nat -> expr.
Definition imag (offset : nat) : vec := fun i => coord (offset + S i)%nat.
Definition vplus (a b : vec) : vec := fun i => PEadd (a i) (b i).
Definition vminus (a b : vec) : vec := fun i => PEsub (a i) (b i).
Definition vscale (p : expr) (a : vec) : vec := fun i => PEmul p (a i).
Definition n2 (a : vec) := ns (map (fun i => squared (a i)) (seq 0 7)).
Definition dot (a b : vec) := tab 7 (fun i => PEmul (a i) (b i)).
Definition wedge (a b : vec) (i j : nat) := PEsub (PEmul (a i) (b j)) (PEmul (a j) (b i)).

(** Each signed exterior minor has six ordered splittings into two increasing
    pairs. The signs in this expansion alternate with the permutation. *)
Definition minor_edges (a b c d : vec) (i j k l : nat) (neg : bool) : nonnegative :=
  let term p q r s flip :=
    let u := wedge a b p q in let v := wedge c d r s in
    squared (if xorb neg flip then PEadd u v else PEsub u v) in
  ns [term i j k l false; term i k j l true; term i l j k false;
      term k l i j false; term j l i k true; term j k i l false].

Definition exterior (a b c d : vec) (neg : bool) := ns
  [minor_edges a b c d 0 1 3 6 neg; minor_edges a b c d 0 1 4 5 (negb neg);
   minor_edges a b c d 0 2 3 5 (negb neg); minor_edges a b c d 0 2 4 6 (negb neg);
   minor_edges a b c d 1 2 3 4 neg; minor_edges a b c d 1 2 5 6 (negb neg);
   minor_edges a b c d 3 4 5 6 (negb neg)].

Definition certificate : nonnegative :=
  let u := imag 0 in let v := imag 8 in let w := imag 16 in let y := imag 24 in
  let a := vplus u y in let b := vminus v w in let c := vminus u y in let d := vplus v w in
  let p := plus (n2 a) (n2 b) in let q := plus (n2 c) (n2 d) in
  let x := ns [n2 u; n2 v; n2 w; n2 y] in
  let s := plus (squared (coord 8)) (squared (coord 24)) in
  let r := plus (squared (coord 0)) (squared (coord 16)) in
  ns [squared (PEsub (to_expr (n2 a)) (to_expr (n2 b))); scale 4 (squared (dot a b));
      squared (PEsub (to_expr (n2 c)) (to_expr (n2 d))); scale 4 (squared (dot c d));
      squared (PEadd (dot a c) (dot b d)); squared (PEsub (dot a d) (dot b c));
      scale 2 (times p q); exterior a c b d true; exterior a d b c false;
      scale 2 (ns [squared (dot a c); squared (dot a d); squared (dot b c); squared (dot b d)]);
      scale 2 (times s x); scale 7 (times s s); scale 7 (times r (plus (scale 2 (plus x s)) r));
      scale 12 (plus (n2 (vplus (vscale (coord 8) u) (vscale (coord 24) w)))
                     (n2 (vplus (vscale (coord 24) y) (vscale (coord 8) v))))].

Definition normal := norm 0%Q 1%Q Qplus Qmult Qminus Qopp Qeq_bool.

Lemma coefficients_agree : normal deficit = normal (to_expr (scale 8 certificate)).
Proof. vm_compute. reflexivity. Qed.

Lemma eval_ec (env : PolEnv R) z : QReval_expr env (ec z) = IZR z.
Proof. change (IZR z * / 1 = IZR z). apply RMicromega.Rinv_1. Qed.

Lemma eval_nonnegative (env : PolEnv R) t : 0 <= QReval_expr env (to_expr t).
Proof.
  induction t as [n|p|a Ha b Hb|a Ha b Hb].
  - change (0 <= QReval_expr env (ec (Z.of_nat n))). rewrite eval_ec, <- INR_IZR_INZ. apply pos_INR.
  - change (0 <= QReval_expr env p * QReval_expr env p). apply Rle_0_sqr.
  - change (0 <= QReval_expr env (to_expr a) + QReval_expr env (to_expr b)). lra.
  - change (0 <= QReval_expr env (to_expr a) * QReval_expr env (to_expr b)). apply Rmult_le_pos; assumption.
Qed.

Lemma eval_normal_forms (env : PolEnv R) a b : normal a = normal b ->
  QReval_expr env a = QReval_expr env b.
Proof.
  intro H. unfold QReval_expr.
  rewrite (eval_pol_norm Rsor QSORaddon env a), (eval_pol_norm Rsor QSORaddon env b).
  unfold normal in H. now rewrite H.
Qed.

Lemma bound_of_certificate (env : PolEnv R) f n t :
  normal (PEsub (PEmul (ec 88) (square n)) f) = normal (to_expr t) ->
  QReval_expr env f <= 88 * (QReval_expr env n * QReval_expr env n).
Proof.
  intro H. apply (eval_normal_forms env) in H.
  pose proof (eval_nonnegative env t) as Hpos. rewrite <- H in Hpos.
  change (0 <= QReval_expr env (ec 88) * (QReval_expr env n * QReval_expr env n) - QReval_expr env f) in Hpos.
  rewrite eval_ec in Hpos. lra.
Qed.

Theorem gram_quartic_bound (env : PolEnv R) :
  QReval_expr env gram_quartic <= 88 * (QReval_expr env squared_length * QReval_expr env squared_length).
Proof. exact (bound_of_certificate env _ _ _ coefficients_agree). Qed.

Definition rsum (n : nat) (f : nat -> R) := fold_right Rplus 0 (map f (seq 0 n)).
Definition left_entry (x : nat -> R) (r j : nat) :=
  IZR (sigma 5 (Nat.lxor r j) j) * x (Nat.lxor r j).
Definition gram_trace_square (x : nat -> R) :=
  rsum 32 (fun i => rsum 32 (fun j =>
    let g := rsum 32 (fun r => left_entry x r i * left_entry x r j) in g * g)).
Definition length_square (x : nat -> R) := rsum 32 (fun i => x i * x i).
Definition environment (x : nat -> R) : PolEnv R := fun p => x (Nat.pred (Pos.to_nat p)).

Lemma rsum_ext n f g : (forall i, f i = g i) -> rsum n f = rsum n g.
Proof. intro H. unfold rsum. f_equal. now apply map_ext. Qed.

Lemma eval_esum env l : QReval_expr env (esum l) = fold_right Rplus 0 (map (QReval_expr env) l).
Proof.
  induction l as [|e l IH]; [apply eval_ec|].
  change (QReval_expr env e + QReval_expr env (esum l) = QReval_expr env e + fold_right Rplus 0 (map (QReval_expr env) l)).
  now rewrite IH.
Qed.

Lemma eval_tab env n f : QReval_expr env (tab n f) = rsum n (fun i => QReval_expr env (f i)).
Proof. unfold tab, rsum. rewrite eval_esum, map_map. reflexivity. Qed.

Lemma eval_coord x i : QReval_expr (environment x) (coord i) = x i.
Proof. change (x (Nat.pred (Pos.to_nat (Pos.of_succ_nat i))) = x i). now rewrite SuccNat2Pos.id_succ. Qed.

Lemma eval_entry x r j : QReval_expr (environment x) (entry r j) = left_entry x r j.
Proof.
  unfold entry, left_entry. change
    (QReval_expr (environment x) (ec (sigma 5 (Nat.lxor r j) j)) *
     QReval_expr (environment x) (coord (Nat.lxor r j)) =
     IZR (sigma 5 (Nat.lxor r j) j) * x (Nat.lxor r j)).
  now rewrite eval_ec, eval_coord.
Qed.

Lemma eval_gram x i j : QReval_expr (environment x) (gram i j) =
  rsum 32 (fun r => left_entry x r i * left_entry x r j).
Proof.
  unfold gram. rewrite eval_tab. apply rsum_ext. intro r.
  change (QReval_expr (environment x) (entry r i) * QReval_expr (environment x) (entry r j) = left_entry x r i * left_entry x r j).
  now rewrite !eval_entry.
Qed.

Lemma eval_gram_quartic x : QReval_expr (environment x) gram_quartic = gram_trace_square x.
Proof.
  unfold gram_quartic, gram_trace_square. rewrite eval_tab. apply rsum_ext. intro i.
  rewrite eval_tab. apply rsum_ext. intro j.
  change (QReval_expr (environment x) (gram i j) * QReval_expr (environment x) (gram i j) =
    rsum 32 (fun r => left_entry x r i * left_entry x r j) * rsum 32 (fun r => left_entry x r i * left_entry x r j)).
  now rewrite eval_gram.
Qed.

Lemma eval_length x : QReval_expr (environment x) squared_length = length_square x.
Proof.
  unfold squared_length, length_square. rewrite eval_tab. apply rsum_ext. intro i.
  change (QReval_expr (environment x) (coord i) * QReval_expr (environment x) (coord i) = x i * x i).
  now rewrite eval_coord.
Qed.

Theorem trace_square_le (x : nat -> R) :
  gram_trace_square x <= 88 * (length_square x * length_square x).
Proof. rewrite <- eval_gram_quartic, <- eval_length. apply gram_quartic_bound. Qed.

Fixpoint qpow (q : Q) (n : nat) : Q :=
  match n with O => 1%Q | S k => (q * qpow q k)%Q end.
Definition qeval (env : PolEnv Q) := eval_pexpr Qplus Qmult Qminus Qopp (fun q => q) N.to_nat qpow env.

Lemma qpow_real q n : Q2R (qpow q n) = (Q2R q)^n.
Proof. induction n as [|k IH]; cbn [qpow pow]; [apply Q2R_1|]. now rewrite Q2R_mult, IH. Qed.

Lemma qeval_real qenv t : Q2R (qeval qenv t) = QReval_expr (fun p => Q2R (qenv p)) t.
Proof.
  induction t; cbn [qeval QReval_expr eval_pexpr PEeval];
    rewrite ?Q2R_plus, ?Q2R_minus, ?Q2R_mult, ?Q2R_opp, ?qpow_real; first [reflexivity | congruence].
Qed.

Definition witness (i : nat) : Q :=
  match i with 1%nat | 18%nat | 25%nat => (1#2)%Q | 10%nat => (-1#2)%Q | _ => 0%Q end.
Definition witness_env (p : positive) := witness (Nat.pred (Pos.to_nat p)).

Lemma witness_values :
  Qeq_bool (qeval witness_env squared_length) 1%Q &&
  Qeq_bool (qeval witness_env gram_quartic) (inject_Z 88) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem unit_witness_attains :
  exists x : nat -> R, length_square x = 1 /\ gram_trace_square x = 88.
Proof.
  exists (fun i => Q2R (witness i)).
  pose proof witness_values as H. apply Bool.andb_true_iff in H as [Hn Hf].
  apply Qeq_bool_iff in Hn. apply Qeq_bool_iff in Hf.
  apply Qeq_eqR in Hn. apply Qeq_eqR in Hf.
  rewrite qeval_real, Q2R_1 in Hn. rewrite qeval_real in Hf.
  rewrite <- eval_length, <- eval_gram_quartic.
  split; [exact Hn|].
  change (QReval_expr (fun p => Q2R (witness_env p)) gram_quartic = IZR 88).
  rewrite Hf. apply RMicromega.Rinv_1.
Qed.

Theorem unit_alternativity_maximum :
  (forall x : nat -> R, length_square x = 1 -> gram_trace_square x / 32 - 1 <= 7 / 4) /\
  (exists x : nat -> R, length_square x = 1 /\ gram_trace_square x / 32 - 1 = 7 / 4).
Proof.
  split.
  - intros x H. pose proof (trace_square_le x) as bound. rewrite H in bound. lra.
  - destruct unit_witness_attains as [x [Hn Hf]]. exists x. split; [exact Hn|]. rewrite Hf. lra.
Qed.

End PathionGram.
