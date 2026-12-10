(** The two E8-bar Rees matrices of gororoba-quantum's
    e8-pfaffian-schur-identity/pfaffian-schur-{nm,np}-qi.sing.
    Rows, frame columns and slice coordinates use the scripts' one-based
    indices. Column pairing is transpose-bilinear over a ring with i² = -1.
    Specializing the ring to Q(i)[s1,...,s9] and the coordinates to its
    indeterminates gives the two polynomial Pfaffians. *)

From Stdlib Require Import List Ring ZArith PeanoNat.
Require Import CdTowerRing CdTowerBasisSign Pfaffian.
Import ListNotations.

Inductive rees_cell := Nminus | Nplus.

Module E8Rees (D : CommutativeRingWithI).
Module P := PfaffianTheory D.
Import P.

Declare Scope rees_scope.
Local Infix "+" := D.add : rees_scope.
Local Infix "-" := D.sub : rees_scope.
Local Infix "*" := D.mul : rees_scope.
Local Notation "- x" := (D.opp x) : rees_scope.
Local Open Scope nat_scope.
Local Open Scope rees_scope.
Local Abbreviation i := D.i.
Local Abbreviation one := D.one.

(** The fifteen affine coordinates of the reduced sedenion cross-product
    matrix. Each upper entry of C is the coordinate on its XOR diagonal
    multiplied by minus the corresponding Cayley-Dickson basis sign. *)
Definition slice (cell : rees_cell) (s : nat -> D.t) (k : nat) : D.t :=
  match k with
  | 1 => (match cell with Nminus => i - s 2 | Nplus => i + s 2 end) - s 7 + s 8
  | 2 => match cell with Nminus => - (i * s 5) | Nplus => i * s 4 end
  | 3 => - one + (match cell with Nminus => - (i * s 2) | Nplus => i * s 2 end)
           + i * s 7 - i * s 8
  | 4 => match cell with Nminus => s 9 - s 1 | Nplus => s 1 - s 9 end
  | 5 => match cell with Nminus => s 3 - s 6 | Nplus => s 6 - s 3 end
  | 6 => match cell with Nminus => - (i * (s 1 + s 9)) | Nplus => i * (s 1 + s 9) end
  | 7 => match cell with Nminus => - (i * (s 3 + s 6)) | Nplus => i * (s 3 + s 6) end
  | 8 => match cell with Nminus => s 4 | Nplus => s 5 end
  | 9 => (match cell with Nminus => one | Nplus => - one end) - i * s 2 + i * (s 7 + s 8)
  | 10 => match cell with Nminus => s 5 | Nplus => s 4 end
  | 11 => (match cell with Nminus => i | Nplus => - i end) + s 2 + s 7 + s 8
  | 12 => i * (s 9 - s 1)
  | 13 => i * (s 3 - s 6)
  | 14 => s 1 + s 9
  | 15 => s 3 + s 6
  | _ => D.zero
  end.

Definition upper cell s a b :=
  let z := slice cell s (Nat.lxor a b) in
  if Z.ltb (sigma 4 a b) 0 then z else - z.

Definition C cell s a b :=
  match Nat.compare a b with
  | Eq => D.zero
  | Lt => upper cell s a b
  | Gt => - upper cell s b a
  end.

Definition column := list (nat * D.t).
Definition frame (cell : rees_cell) (k : nat) : column :=
  let e := match cell with Nminus => one | Nplus => - one end in
  match k with
  | 1 => [(5, i); (7, one)]
  | 2 => [(2, one)]
  | 3 => [(8, one)]
  | 4 => [(1, i); (3, one)]
  | 5 => [(9, i); (11, one)]
  | 6 => [(4, i); (6, one)]
  | 7 => [(4, - i); (6, one)]
  | 8 => [(12, - i); (14, one)]
  | 9 => [(1, - i); (3, one)]
  | 10 => [(9, - i); (11, one)]
  | 11 => [(5, e); (7, - (e * i)); (13, i); (15, one)]
  | 12 => [(2, - (e * i)); (10, one)]
  | 13 => [(5, - i); (7, one)]
  | 14 => [(13, - i); (15, one)]
  | 15 => [(4, e); (6, - (e * i)); (12, i); (14, one)]
  | _ => []
  end.

Section Congruence.
Variables (cell : rees_cell) (s : nat -> D.t).

Fixpoint row_value (a : nat) (y : column) : D.t :=
  match y with
  | [] => D.zero
  | (b, v) :: r => C cell s a b * v + row_value a r
  end.

Fixpoint pairing (x y : column) : D.t :=
  match x with
  | [] => D.zero
  | (a, u) :: r => u * row_value a y + pairing r y
  end.

Definition T (a b : nat) := pairing (frame cell a) (frame cell b).

Lemma C_diagonal a : C cell s a a = D.zero.
Proof. unfold C. rewrite Nat.compare_refl. reflexivity. Qed.

Lemma C_skew a b : C cell s a b = - C cell s b a.
Proof. unfold C. rewrite (Nat.compare_antisym b a). destruct (Nat.compare b a); cbn; ring. Qed.

Lemma pairing_nil x : pairing x [] = D.zero.
Proof. induction x as [|[a u] x IH]; cbn; [reflexivity|rewrite IH; ring]. Qed.

Lemma pairing_cons x b v y :
  pairing x ((b, v) :: y) = - (v * row_value b x) + pairing x y.
Proof.
  induction x as [|[a u] x IH]; cbn [pairing row_value]; [ring|].
  rewrite IH, (C_skew a b). ring.
Qed.

Lemma pairing_skew x y : pairing x y = - pairing y x.
Proof.
  induction x as [|[a u] x IH]; cbn [pairing]; [rewrite pairing_nil; ring|].
  rewrite pairing_cons, IH. ring.
Qed.

Lemma pairing_diagonal x : pairing x x = D.zero.
Proof.
  induction x as [|[a u] x IH]; cbn [pairing row_value]; [reflexivity|].
  rewrite pairing_cons, C_diagonal, IH. ring.
Qed.

Theorem rees_alternating :
  (forall a, T a a = D.zero) /\ (forall a b, T a b = - T b a).
Proof. split; intros; [apply pairing_diagonal | apply pairing_skew]. Qed.

End Congruence.

Definition two := one + one.
Definition four := two * two.
Definition thirty_two := four * four * two.

(** The six-index Pfaffian uses PfaffianTheory.pf's first-row expansion. *)
Definition leading_pfaffian cell s := P.pf (T cell s) [1; 2; 3; 4; 5; 6].

Ltac compute_leading :=
  vm_compute; ring [D.i_squared].

Theorem minus_leading_pfaffian s :
  leading_pfaffian Nminus s = - thirty_two * i * (s 2 - one) * (s 2 + one) * (s 2 - i).
Proof. compute_leading. Qed.

Theorem plus_leading_pfaffian s :
  leading_pfaffian Nplus s = thirty_two * i * (s 2 - one) * (s 2 + one) * (s 2 + i).
Proof. compute_leading. Qed.

End E8Rees.

Module GaussianRees := E8Rees GaussianIntegers.
Print Assumptions GaussianRees.rees_alternating.
Print Assumptions GaussianRees.minus_leading_pfaffian.
Print Assumptions GaussianRees.plus_leading_pfaffian.
