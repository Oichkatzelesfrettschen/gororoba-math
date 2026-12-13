(** The column p of left multiplication has entry sign(i,p) x_i
    at row i XOR p, in the convention of CdTowerGramWick.
    Only indices 0 through 15 enter the real quadratic forms. *)
From Stdlib Require Import Reals Psatz.
Require Import CdTowerBasisBridge.
Open Scope R_scope.

Module SedenionGram.
Definition vector := nat -> R.

Fixpoint total (n : nat) (f : vector) : R :=
  match n with O => 0 | S m => total m f + f m end.

Definition column (x : vector) (p r : nat) :=
  let i := Nat.lxor r p in
  if TowerSign.neg_sign 4 i p then - x i else x i.

Definition gram (x : vector) (p q : nat) :=
  total 16 (fun r => column x p r * column x q r).

Definition traceSquare (x : vector) :=
  total 16 (fun p => total 16 (fun q => gram x p q ^ 2)).

Definition dot (a b : vector) := total 7 (fun i => a i * b i).
Definition leftIm (x : vector) : vector := fun i => x (S i).
Definition rightIm (x : vector) : vector := fun i => x (9 + i)%nat.
Definition inner (x y : vector) :=
  x O * y O + x 8%nat * y 8%nat +
  dot (leftIm x) (leftIm y) + dot (rightIm x) (rightIm y).
Definition area (x : vector) :=
  let a := leftIm x in let b := rightIm x in
  dot a a * dot b b - dot a b ^ 2.

Theorem trace_identity x :
  traceSquare x = 16 * inner x x ^ 2 + 32 * area x.
Proof.
  unfold traceSquare, gram, column, inner, area, dot, leftIm, rightIm.
  cbv [total Nat.lxor Nat.max Nat.bitwise Nat.div2 Nat.odd Nat.even Nat.add Nat.mul
       Nat.pow Nat.ltb Nat.leb Nat.sub Nat.eqb TowerSign.neg_sign xorb negb].
  ring.
Qed.
End SedenionGram.
