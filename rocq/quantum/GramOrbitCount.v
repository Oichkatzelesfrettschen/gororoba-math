(** A reduced chord word records each forward partner distance in cyclic
    order. Count distinct rotations of the word and its reflection. The
    multiplicity formula below is checked against the exhaustive bijection
    counts through order seven. Its general combinatorial proof is open. *)

From Stdlib Require Import Lists.List Arith.PeanoNat Arith.Factorial ZArith.BinIntDef Bool.Bool.
Local Open Scope nat_scope.
Import ListNotations.

Fixpoint turns (fuel : nat) (xs : list nat) : list (list nat) :=
  match fuel, xs with
  | S n, x :: rest => xs :: turns n (rest ++ [x])
  | _, _ => []
  end.

Definition orbit_size (xs : list nat) : nat :=
  let n := length xs in
  let mirror := map (fun i => n - i) (rev xs) in
  length (nodup (list_eq_dec Nat.eq_dec) (turns n xs ++ turns n mirror)).

Fixpoint binom (n k : nat) : nat :=
  match n, k with
  | _, O => 1
  | O, S _ => 0
  | S m, S j => binom m j + binom m (S j)
  end.

Definition multiplicity (k : nat) (xs : list nat) : nat :=
  match xs with
  | [] => Nat.div (binom (2*k) k) (S k)
  | _ => orbit_size xs * binom (2*k) (k - Nat.div2 (length xs))
  end.

Fixpoint lex_le (xs ys : list nat) : bool :=
  match xs, ys with
  | [], _ => true
  | _, [] => false
  | x :: a, y :: b => Nat.ltb x y || (Nat.eqb x y && lex_le a b)
  end.

Definition canonical (xs : list nat) : bool :=
  let n := length xs in
  let mirror := map (fun i => n - i) (rev xs) in
  forallb (lex_le xs) (turns n xs ++ turns n mirror).

Record Orbit := row { distances : list nat; copies : nat; num : Z; den : Z; value : Z }.

Definition partner (xs : list nat) (i : nat) : nat :=
  Nat.modulo (i + nth i xs 0) (length xs).

Definition valid (scale : Z) (k : nat) (o : Orbit) : bool :=
  let xs := distances o in
  let n := length xs in
  canonical xs && Z.ltb 0%Z (den o) &&
  Z.eqb (Z.mul (num o) scale) (Z.mul (den o) (value o)) &&
  Nat.leb n (2*k) && Nat.even n &&
  forallb (fun i =>
    let x := nth i xs 0 in
    Nat.odd x && Nat.ltb 1 x && Nat.ltb (S x) n &&
    Nat.eqb (partner xs (partner xs i)) i) (seq 0 n) &&
  Nat.eqb (copies o) (multiplicity k xs).

Fixpoint count_words (os : list Orbit) : nat :=
  match os with
  | [] => 0
  | o :: rest => copies o + count_words rest
  end.

Fixpoint weighted (os : list Orbit) : Z :=
  match os with
  | [] => 0%Z
  | o :: rest => Z.add (Z.mul (Z.of_nat (copies o)) (value o)) (weighted rest)
  end.

Definition accepted (scale : Z) (k : nat) (os : list Orbit) : bool :=
  Nat.eqb (length (nodup (list_eq_dec Nat.eq_dec) (map distances os))) (length os) &&
  Z.ltb 0%Z scale && forallb (valid scale k) os && Nat.eqb (count_words os) (fact k).
