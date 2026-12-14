(** The table stores D + D f(s) below bit 36. The checker adds the
    population above bit 43. Even 256 terms of size 2D leave the two
    fields disjoint. The population sum is at most 256 times 21.
    A missing child fails the scan before the sign contributes. *)

From Stdlib Require Import Lists.List NArith.BinNatDef ZArith.BinIntDef Bool.Bool.
From Corelib Require Import PrimInt63 PrimArray.
Require Import GramRows GramOrbitCount.
Import ListNotations.
Local Open Scope uint63_scope.

Module Raw.

Definition scale := 19923090075.
Definition twice := mul 2 scale.
Definition missing := lsl 1 61.
Definition low := sub (lsl 1 44) 1.
Definition size := lsl 1 21.

Fixpoint positiveInt (p : positive) : int :=
  match p with
  | xH => 1
  | xO q => lsl (positiveInt q) 1
  | xI q => add (lsl (positiveInt q) 1) 1
  end.

Definition number (x : N) :=
  match x with N0 => 0 | Npos p => positiveInt p end.

Definition parity8 (x : int) :=
  let y := lxor x (lsr x 4) in
  let z := lxor y (lsr y 2) in
  eqb (land (lxor z (lsr z 1)) 1) 1.

Fixpoint mask (f : N -> bool) (xs : list N) : int :=
  match xs with
  | [] => 0
  | a :: tail => add (if f a then 1 else 0) (lsl (mask f tail) 1)
  end.

(** After removing the empty-state sign, each edge contributes a
    linear form. The terminal test below checks that sign for every row. *)
Lemma correction_bit (p q right other : bool) :
  xorb (if right then p && q else if other then p && negb q else p || q) (p || q) =
  if right then xorb p q else if other then q else false.
Proof. destruct p,q,right,other; reflexivity. Qed.

Definition correction (xs : list N) (ab : N * N) :=
  let '(a,b) := ab in
  let c := N.lxor a b in
  let right := mask (N.eqb b) xs in
  let other := mask (fun x => N.eqb x a || N.eqb x c) xs in
  let bc := number c in let bb := number b in
  fun s => if eqb (land s right) 0 then
             if eqb (land s other) 0 then 0 else bb
           else bc.

Fixpoint weight (n : nat) (s : int) : int :=
  match n with
  | O => 0
  | S k => if eqb s 0 then 0 else add 1 (weight k (land s (sub s 1)))
  end.

Definition state (x : int) := lsr x 36.
Definition entry (x : int) := land x (sub (lsl 1 36) 1).

Fixpoint load (n : nat) (idx : int) (data t : array int) : array int :=
  match n with
  | O => t
  | S k =>
    let x := data.[sub idx 1] in
    let s := state x in
    let v := add (entry x) (lsl (weight 21 s) 44) in
    load k (sub idx 1) data t.[s <- v]
  end.

Fixpoint scan (rs : list (int * int)) (t : array int) (s c z : int) : int :=
  match rs with
  | [] => z
  | (r,m) :: tail =>
    let v := t.[land s m] in
    if eqb v missing then missing else
    let u := if parity8 (land c r) then add (sub v (land v low)) (sub twice (land v low))
             else v in
    scan tail t s c (add z u)
  end.

Definition check (rs : list (int * int)) (fs : list (int -> int))
    (t : array int) (limit x : int) : bool :=
  let s := state x in let v := entry x in
  let c := fold_left (fun z f => lxor z (f s)) fs 0 in
  leb s limit && leb v twice && eqb (land t.[s] low) v &&
  (negb (eqb s 0) || eqb v twice) &&
  eqb (scan rs t s c 0) (add (mul 256 v) (lsl (weight 21 s) 51)).

Fixpoint every (n : nat) (idx : int) (data : array int) (f : int -> bool) (last : int) : bool :=
  match n with
  | O => true
  | S k =>
    let x := data.[sub idx 1] in
    ltb (state x) last && f x && every k (sub idx 1) data f (state x)
  end.

Fixpoint asZ (fuel : nat) (x : int) : Z :=
  match fuel with
  | O => 0%Z
  | S k => if eqb x 0 then 0%Z else
    Z.add (if eqb (land x 1) 1 then 1%Z else 0%Z) (Z.mul 2%Z (asZ k (lsr x 1)))
  end.
Definition toZ := asZ 63.

Definition accepts (o : Orbit) (w : list N) (data : array int) (count : N) :=
  let n := N.to_nat count in let idx := number count in
  let ds := distances o in
  let es := edges false 1 w in
  let xs := filter (present (forms es)) (indices 256) in
  let limit := mask (fun _ => true) xs in
  let rs := map (fun r => (number r, mask (fun a => negb (dot a r)) xs)) (indices 256) in
  let fs := map (correction xs) es in
  let t := load n idx data (make size missing) in
  let root := t.[limit] in
  Nat.eqb (List.length ds) 14 && shape 256 w && Nat.eqb (List.length w) 14 &&
  forallb (fun i => negb (Nat.eqb i (partner ds i)) &&
    N.eqb (nth i w 0%N) (nth (partner ds i) w 0%N)) (seq 0 14) &&
  Nat.leb (List.length xs) 21 && negb (existsb (N.eqb 0) xs) &&
  forallb (fun r => negb (flip es 0%N r)) (indices 256) &&
  N.leb count 2097152%N && eqb (PrimArray.length data) idx &&
  negb (eqb root missing) &&
  Z.eqb (Z.mul (Z.sub (toZ (land root low)) 19923090075%Z) (den o))
    (Z.mul (num o) 19923090075%Z) &&
  Z.ltb 0%Z (den o) &&
  every n idx data (check rs fs t limit) size.

End Raw.

(** The two rows have opposite signs at the same child. *)
Example absent_after_cancellation :
  let rs := [(0,0); (1,0)] in
  Raw.scan rs (make 1 Raw.missing) 1 1 0 = Raw.missing /\
  Raw.scan rs (make 1 Raw.twice) 1 1 0 = Raw.twice.
Proof. vm_compute. split; reflexivity. Qed.

Example raw_controls :
  let rs := [(0,0); (1,0)] in
  let t := make 1 Raw.twice in
  Raw.check (repeat (0,0) 256) [] t 0 Raw.twice = true /\
  Raw.check (repeat (0,0) 256) [] t 0 (sub Raw.twice 1) = false /\
  Raw.every 2 2 (make 2 Raw.twice) (fun _ => true) Raw.size = false /\
  Raw.scan rs t 1 0 0 = mul 2 Raw.twice.
Proof. vm_compute. repeat split. Qed.
