(** Determinant and adjugate of a matrix over a commutative ring.

    Convention: a function M : nat -> nat -> R is read as a matrix, and two
    lists of indices name the rows and the columns kept. det M rows cols is the
    Laplace expansion along the first row, so det M (seq 0 n) (seq 0 n) is the
    determinant of the leading n x n block. adj n M i j is (-1)^(i+j) times
    the determinant with row j and column i removed, the transpose of the
    cofactor matrix.

    These mirror Matrix.det and Matrix.adjugate of Mathlib at A = the leading
    n x n block of M. ci/compare_determinant.sh evaluates both sides on the
    same integer matrices. *)

From Stdlib Require Import List Ring.
Require Import CdTowerRing Pfaffian.
Import ListNotations.

Module DeterminantTheory (D : CommutativeRing).

Module P := PfaffianTheory D.

Fixpoint det (M : nat -> nat -> D.t) (rows cols : list nat) : D.t :=
  match rows with
  | [] => D.one
  | r :: rs =>
      P.sumk (length cols) (fun k =>
        D.mul (D.mul (P.sgn k) (M r (nth k cols O))) (det M rs (P.rem_at k cols)))
  end.

Definition adj (n : nat) (M : nat -> nat -> D.t) (i j : nat) : D.t :=
  D.mul (P.sgn (i + j)) (det M (P.rem_at j (seq 0 n)) (P.rem_at i (seq 0 n))).

End DeterminantTheory.
