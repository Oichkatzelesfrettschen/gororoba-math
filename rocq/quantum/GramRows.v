(** Integer instance of Projection.accepts in
    lean/GororobaMath/CayleyDickson/GramCertificate.lean.
    A low form a occupies bit a. Rows and forms fit in eight bits.
    Masks use binary naturals. The equations use exact integers. *)

From Stdlib Require Import Lists.List NArith.BinNatDef Bool.Bool ZArith.BinIntDef.
Import ListNotations.
Local Open Scope N_scope.

Inductive Tree := empty | branch (left : Tree) (key : N) (value : Z) (right : Tree).

Fixpoint lookup (t : Tree) (s : N) : option Z :=
  match t with
  | empty => None
  | branch l k v r =>
    if N.eqb s k then Some v else lookup (if N.ltb s k then l else r) s
  end.

Definition present (s a : N) := negb (N.eqb (N.land s (N.shiftl 1 a)) 0).

Definition dot (a r : N) :=
  let x := N.land a r in
  let y := N.lxor x (N.shiftr x 4) in
  let z := N.lxor y (N.shiftr y 2) in
  N.eqb (N.land (N.lxor z (N.shiftr z 1)) 1) 1.

Fixpoint edges (tr : bool) (j : N) (w : list N) : list (N * N) :=
  match w with
  | [] => []
  | a :: tail =>
    let k := N.lxor a j in
    (a, if tr then k else j) :: edges (negb tr) k tail
  end.

Fixpoint forms (es : list (N * N)) : N :=
  match es with
  | [] => 0
  | (a,b) :: tail => N.lor (N.shiftl 1 a) (N.lor (N.shiftl 1 b) (N.lor (N.shiftl 1 (N.lxor a b)) (forms tail)))
  end.

Fixpoint flip (es : list (N * N)) (s r : N) : bool :=
  match es with
  | [] => false
  | (a,b) :: tail =>
    let p := dot a r in
    let q := dot b r in
    let f := if present s b then p && q
             else if present s a || present s (N.lxor a b) then p && negb q
             else p || q in
    xorb f (flip tail s r)
  end.

Fixpoint indices (n : nat) : list N :=
  match n with
  | O => []
  | S k => 0 :: map (N.add 1) (indices k)
  end.

Definition keep (rs : list N) (r : N) :=
  fold_right (fun a m => if dot a r then m else N.lor (N.shiftl 1 a) m) 0 rs.

Fixpoint population (fuel : nat) (s : N) : nat :=
  match fuel with
  | O => O
  | S k => if N.eqb s 0 then O else S (population k (N.land s (N.sub s 1)))
  end.

Fixpoint scan (t : Tree) (es : list (N * N)) (s : N)
    (rs : list (N * N)) : option (Z * nat) :=
  match rs with
  | [] => Some (0%Z, O)
  | (r,m) :: tail =>
    let u := N.land s m in
    match lookup t u, scan t es s tail with
    | Some v, Some (z,p) =>
      Some (Z.add (if flip es s r then Z.opp v else v) z, Nat.add (population 256 u) p)
    | _, _ => None
    end
  end.

Fixpoint rows (t : Tree) (es : list (N * N)) (rs : list (N * N))
    (d : Z) (part : Tree) : bool :=
  match part with
  | empty => true
  | branch l s v r =>
    match lookup t s, scan t es s rs with
    | Some x, Some (z,p) =>
      Z.eqb x v && Z.leb (Z.abs v) d && (negb (N.eqb s 0) || Z.eqb v d) &&
      Nat.leb (2*p) (length rs * population 256 s) &&
      Z.eqb z (Z.mul v (Z.of_nat (length rs))) &&
      rows t es rs d l && rows t es rs d r
    | _, _ => false
    end
  end.

(** Each of the k label bits occurs twice. These 2k occurrences exhaust
    the word and force the XOR walk to close. Bit zero names the start. *)
Fixpoint paired (w : list N) (a : N) (k : nat) : bool :=
  match k with
  | O => true
  | S j => Nat.eqb (length (filter (N.eqb a) w)) 2 && paired w (N.mul 2 a) j
  end.

Definition shape (n : nat) (w : list N) : bool :=
  let k := Nat.div (length w) 2 in
  Nat.eqb (length w) (2*k) && Nat.eqb n (Nat.pow 2 (S k)) && paired w 2 k.

Definition accepts (n : nat) (w : list N) (t : Tree) (d num den : Z) : bool :=
  let es := edges false 1 w in
  let rs := indices n in
  match lookup t (forms es) with
  | None => false
  | Some v =>
    Nat.leb n 256 && shape n w && forallb (fun ab => N.ltb (fst ab) (N.of_nat n) &&
      N.ltb (snd ab) (N.of_nat n) && N.ltb (N.lxor (fst ab) (snd ab)) (N.of_nat n)) es &&
    Z.ltb 0 d && Z.ltb 0 den && Z.eqb (Z.mul v den) (Z.mul num d) &&
    rows t es (map (fun r => (r,keep rs r)) rs) d t
  end.

Example malformed_words :
  shape 15 [2;4;8;2;4;8] = false /\
  shape 16 [2;4;8;2;4;4] = false /\
  accepts 16 [2;4;8;2;4;8] empty 1 0 1 = false.
Proof. repeat split. Qed.

(** State 256 contains only form 8. The rows that reach zero have
    opposite signs in equal numbers. Dropping zero still fails the scan. *)
Example cancelled_successor :
  let es := edges false 1 [2;4;8;2;4;8] in
  let rs := map (fun r => (r, keep (indices 16) r)) (indices 16) in
  scan (branch (branch empty 0 1 empty) 256 0 empty) es 256 rs = Some (0%Z, 8%nat) /\
  scan (branch empty 256 0 empty) es 256 rs = None.
Proof. vm_compute. split; reflexivity. Qed.
