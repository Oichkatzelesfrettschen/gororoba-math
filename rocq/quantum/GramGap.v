(** The coordinates of a doubled block are two copies and a center.
    The first half-sum channel switches sign on crossing copies for
    low labels. The second channel uses second minus first. *)
From Stdlib Require Import Reals Psatz List ZArith Bool.
Local Open Scope R_scope.

Definition op (I : Type) := (I -> R) -> I -> R.
Definition next (I : Type) := option (bool * I).
Definition safe {I} (m : R) (F : op I) :=
  forall (v : I -> R) (l : R), (exists i, v i <> 0) ->
    (forall i, F v i = l * v i) ->
    (l <= 0 \/ 1 <= l) /\ -(m-1) <= l <= m-1.
Definition mass {I} (m : R) (s : (I -> R) -> R) :=
  forall v c, (forall i, v i = c) -> s v = m*c.
Definition total {I} (s : (I -> R) -> R) (v : next I -> R) :=
  s (fun i => v (Some (false,i))) + s (fun i => v (Some (true,i))) + v None.

Lemma mass_step {I m} {s : (I -> R) -> R} (H : mass m s) :
  mass (2*m+1) (total s).
Proof.
  intros v c h. unfold total. rewrite (H (fun i => v (Some (false,i))) c (fun i => h _)), (H (fun i => v (Some (true,i))) c (fun i => h _)), (h None). ring.
Qed.

Definition copy_block {I} (F : op I) (e : R) (v : next I -> R) (p : next I) :=
  match p with
  | None => 0
  | Some (b,i) => (if b then e else 1) *
      F (fun j => v (Some (false,j)) + e*v (Some (true,j))) i
  end.

Definition border {I} (F : op I) (s : (I -> R) -> R)
    (v : next I -> R) (p : next I) :=
  match p with
  | None => s (fun i => v (Some (false,i)) + v (Some (true,i)))
  | Some (b,i) => (if b then -1 else 1) *
      F (fun j => v (Some (false,j)) - v (Some (true,j))) i +
      v (Some (negb b,i)) + v None
  end.

Lemma copy_safe {I m e} {F : op I} (hm : 1 <= m) (he : e=1 \/ e= -1)
    (hf : safe m F) : safe (2*m+1) (copy_block F e).
Proof.
  intros v l [p hp] eq.
  set (w := fun i => v (Some (false,i)) + e*v (Some (true,i))).
  assert (eig : forall i, F w i = l/2*w i).
  { intro i. pose proof (eq (Some (false,i))) as a.
    pose proof (eq (Some (true,i))) as b.
    cbn [copy_block] in a,b. fold w in a,b.
    destruct he as [he|he]; subst e; unfold w in *; nra. }
  destruct (Req_dec l 0) as [->|hl]; [intuition lra|].
  assert (nz : exists i, w i <> 0).
  { destruct p as [[b i]|]; [|specialize (eq None); cbn [copy_block] in eq; nra].
    exists i. intro h.
    pose proof (eq (Some (false,i))) as a.
    pose proof (eq (Some (true,i))) as c.
    cbn [copy_block] in a,c. fold w in a,c.
    specialize (eig i). rewrite h in eig. destruct b; nra. }
  specialize (hf _ _ nz eig). intuition lra.
Qed.

Lemma border_safe {I m} {F : op I} {s : (I -> R) -> R}
    (hm : 1 <= m) (hs : mass m s) (hf : safe m F) :
    safe (2*m+1) (border F s).
Proof.
  intros v l [p hp] eq.
  set (w := fun i => v (Some (false,i)) - v (Some (true,i))).
  set (u := fun i => v (Some (false,i)) + v (Some (true,i))).
  assert (laws : forall i, F w i = (l+1)/2*w i /\ (l-1)*u i = 2*v None).
  { intro i. pose proof (eq (Some (false,i))) as a.
    pose proof (eq (Some (true,i))) as b.
    cbn [border negb] in a,b. unfold w,u. split; nra. }
  destruct (Req_dec l 1) as [->|hl]; [intuition lra|].
  destruct (Req_dec (v None) 0) as [hz|hz].
  - assert (nz : exists i, w i <> 0).
    { destruct p as [[b i]|]; [|contradiction].
      exists i. intro h. pose proof (proj2 (laws i)) as ht.
      rewrite hz, Rmult_0_r in ht. apply Rmult_integral in ht. destruct ht as [ht|ht]; [lra|].
      unfold u in ht. unfold w in h. destruct b; lra. }
    specialize (hf w ((l+1)/2) nz (fun i => proj1 (laws i))). intuition lra.
  - pose proof (eq None) as h. change (s u = l*v None) in h.
    rewrite (hs u (2*v None/(l-1))) in h.
    + assert (poly : l*l-l = 2*m).
      { field_simplify in h; [|lra].
        pose proof (f_equal (fun r => r*(l-1)) h) as he. cbn in he. replace (2*m*v None/(l-1)*(l-1)) with (2*m*v None) in he by (field; lra).
        apply Rmult_eq_reg_r with (r:=v None); [nra|exact hz]. }
      split; [destruct (Rle_dec l 0); [left|right]; nra|split; nra].
    + intro i. apply Rmult_eq_reg_r with (r:=l-1); [|lra].
      replace (2*v None/(l-1)*(l-1)) with (2*v None) by (field; lra). pose proof (proj2 (laws i)); nra.
Qed.

Definition complete_block {I} (s : (I -> R) -> R) : op I :=
  fun v i => s v - v i.

Lemma complete_spectrum {I m} {s : (I -> R) -> R} (hs : mass m s)
    v l (nz : exists i, v i <> 0)
    (eq : forall i, complete_block s v i = l*v i) : l = -1 \/ l = m-1.
Proof.
  unfold complete_block in eq.
  destruct (Req_dec l (-1)) as [h|h]; [now left|right].
  assert (constant : forall i, v i = s v/(l+1)).
  { intro i. apply Rmult_eq_reg_r with (r:=l+1); [|lra].
    replace (s v/(l+1)*(l+1)) with (s v) by (field; lra).
    specialize (eq i). nra. }
  destruct nz as [i hi].
  assert (e : s v = m*v i).
  { rewrite (hs v _ constant) at 1. rewrite (constant i). reflexivity. }
  specialize (eq i). apply Rmult_eq_reg_r with (r:=v i); [nra|exact hi].
Qed.

Theorem coupled {I m} {s : (I -> R) -> R} {a b : op I}
    (hm : 1 <= m) (hs : mass m s) (ha : safe m a) (hb : safe m b) (z : bool) :
  safe (2*m+1) (copy_block (if z then b else a) (if z then 1 else -1)) /\
  safe (2*m+1) (border (if z then a else b) s).
Proof.
  destruct z; split; [apply copy_safe|apply border_safe|apply copy_safe|apply border_safe]; auto.
Qed.

Inductive blocks : forall I : Type, R -> ((I -> R) -> R) -> op I -> op I -> Prop :=
| singleton : blocks unit 1 (fun v => v tt) (fun _ _ => 0) (fun _ _ => 0)
| central : forall I m s, 2 <= m -> @mass I m s ->
    blocks I m s (fun _ _ => 0) (complete_block s)
| step : forall I m s a b (z : bool), blocks I m s a b ->
    blocks (next I) (2*m+1) (total s)
      (copy_block (if z then b else a) (if z then 1 else -1))
      (border (if z then a else b) s).

Lemma zero_safe I m (h : 1 <= m) : @safe I m (fun _ _ => 0).
Proof.
  intros v l [i hi] eq. specialize (eq i).
  symmetry in eq. apply Rmult_integral in eq. intuition lra.
Qed.

Theorem all_levels I m s a b (h : blocks I m s a b) :
  1 <= m /\ mass m s /\ safe m a /\ safe m b.
Proof.
  induction h as [|I m s hm hs|I m s a b z _ [hm [hs [ha hb]]]].
  - split; [lra|]. split; [intros v c eq; rewrite (eq tt); ring|].
    split; apply zero_safe; lra.
  - split; [lra|]. split; [exact hs|]. split; [apply zero_safe; lra|].
    intros v l nz eq. pose proof (complete_spectrum hs v l nz eq). intuition lra.
  - split; [lra|]. split; [now apply mass_step|now apply coupled].
Qed.

Theorem universal I m s a b (h : blocks I m s a b)
    (v : I -> R) (nz : exists i, v i <> 0) l
    (eq : forall i, 2*a v i - v i = l*v i) :
  (l <= -1 \/ 1 <= l) /\ -(2*m-1) <= l <= 2*m-1.
Proof.
  destruct (all_levels _ _ _ _ _ h) as [_ [_ [ha _]]].
  assert (eig : forall i, a v i = ((l+1)/2)*v i) by (intro i; specialize (eq i); nra).
  specialize (ha _ _ nz eig). intuition lra.
Qed.

Module Orientation.
Import ListNotations.
Local Open Scope nat_scope.

(** Increasing triples are 123,145,167,246,257,347,356.
    A mask chooses their orientations independently. *)
Definition orient (mask a b : nat) : Z :=
  let d := match a,b with
    | 1,2 => 0 | 1,4 => 1 | 1,6 => 2 | 2,4 => 3 | 2,5 => 4
    | 3,4 => 5 | _,_ => 6 end in
  if Nat.testbit mask d then (-1)%Z else 1%Z.

Definition old (o a b : nat) : Z :=
  if (a =? 0) || (b =? 0) then 1%Z else
  if a =? b then (-1)%Z else
  let c := Nat.lxor a b in
  if (a <? b) && (a <? c) then
    if b <? c then orient o a b else Z.opp (orient o a c)
  else if b <? c then
    if c <? a then orient o b c else Z.opp (orient o b a)
  else if a <? b then orient o c a else Z.opp (orient o c b).

Definition dbl (o a b : nat) : Z :=
  let i := a mod 8 in let j := b mod 8 in
  if a <? 8 then if b <? 8 then old o i j else old o j i
  else if b <? 8 then if j =? 0 then old o i j else Z.opp (old o i j)
  else if j =? 0 then (-1)%Z else old o j i.

(** Twice the two entries, in sum then difference order. *)
Definition pair (s : nat -> nat -> Z) (t i j : nat) : Z * Z :=
  if i =? j then (0%Z,0%Z) else
  let p := fun w => (s i t * s j t * s i w * s (Nat.lxor i t) w)%Z in
  let x := p (Nat.lxor i j) in let y := p (Nat.lxor (Nat.lxor i j) t) in
  ((x+y)%Z,(y-x)%Z).

Definition same (p q : Z*Z) := Z.eqb (fst p) (fst q) && Z.eqb (snd p) (snd q).
Definition idx (z r : bool) i := if r then if z then Nat.lxor i 1 else i+8 else i.

Definition row (o : nat) (z r : bool) :=
  let t := if z then 9 else 1 in let c := if z then 1 else 8 in
  let a := idx z r 2 in let f := pair (dbl o) t in
  same (f a c) (0%Z,2%Z) && same (f c a) (0%Z,2%Z) &&
  forallb (fun j => forallb (fun side =>
    let '(u,v) := pair (old o) 1 2 j in
    let x := if z then v else u in let y := if z then u else v in
    let delta := if j =? 2 then 2%Z else 0%Z in
    let expected := if Bool.eqb r side then (x,y)
      else ((if z then x else Z.opp x),Z.sub delta y) in
    same (f a (idx z side j)) expected) [true;false]) [2;4].

Definition local_check o :=
  same (pair (dbl o) 8 1 2) (0%Z,2%Z) &&
  forallb (fun z => forallb (row o z) [true;false]) [true;false].

(** No checked entry reads the sign of line 167, so masks that differ in
    bit 2 agree and the 128 masks give 64 distinct tables. *)
Theorem orientation_cases : forall o, o < 128 -> local_check o = true.
Proof.
  assert (all : forallb local_check (seq 0 128) = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in all. intros o ho. apply all. apply in_seq. lia.
Qed.
(** Mask 68 reverses lines 167 and 356. Each channel is doubled.
    Mask 64, which reverses line 356 alone, gives the same values, while masks
    0 and 4 give zero_sum 1 = false and trace_cube 1 = 144, so line 356
    carries the collision. *)
Definition reps t := filter (fun i => i <? Nat.lxor i t) (seq 1 15).

Definition zero_sum t :=
  forallb (fun i => forallb (fun j => Z.eqb (fst (pair (dbl 68) t i j)) 0)
    (reps t)) (reps t).

Definition trace_cube t :=
  let b := fun i j => snd (pair (dbl 68) t i j) in
  let sum := fun f => fold_right Z.add 0%Z (map f (reps t)) in
  sum (fun i => sum (fun j => sum (fun k => (b i j * b j k * b k i)%Z))).

Theorem collision :
  zero_sum 1 = true /\ zero_sum 8 = true /\
  trace_cube 1 = (-48)%Z /\ trace_cube 8 = 1680%Z.
Proof. vm_compute. repeat split. Qed.
End Orientation.

(** A spectral mode uses an actual nonzero eigenvector of a diagonal
    or shifted mixed block. The energy theorem is in eigen-coordinates. *)
Inductive mode (d l : R) : Prop :=
| diagonal_mode : forall I (s : (I -> R) -> R), mass (d-1) s ->
    forall v, (exists i, v i <> 0) ->
    (forall i, complete_block s v i = l*v i) -> mode d l
| mixed_mode : forall I m s a b, d = 2*m+2 -> blocks I m s a b ->
    forall v, (exists i, v i <> 0) ->
    (forall i, 2*a v i - v i = l*v i) -> mode d l.

Theorem spectral_bounds d l (hd : 4 <= d) (h : mode d l) :
  (l <= -1 \/ 1 <= l) /\ -(d-2) <= l <= d-2.
Proof.
  destruct h as [I s hs v hn eq|I m s a b hd' hb v hn eq].
  - pose proof (complete_spectrum hs v l hn eq). intuition lra.
  - pose proof (universal _ _ _ _ _ hb v hn l eq). intuition lra.
Qed.

Inductive energy (d : R) : R -> R -> Prop :=
| empty_energy : energy d 0 0
| add_mode : forall l x y a, mode d l -> energy d x y ->
    energy d (a*a+x) ((l*a)*(l*a)+y).

Theorem energy_bounds d x y (hd : 4 <= d) (h : energy d x y) :
  x <= y /\ y <= (d-2)*(d-2)*x.
Proof.
  induction h as [|l x y a hm _ ih]; [split; nra|].
  destruct (spectral_bounds d l hd hm) as [hs [hl hu]].
  assert (lo : 0 <= l*l-1) by (destruct hs; nra).
  assert (hi : 0 <= (d-2)*(d-2)-l*l) by nra.
  pose proof (Rmult_le_pos _ _ lo (Rle_0_sqr a)).
  pose proof (Rmult_le_pos _ _ hi (Rle_0_sqr a)).
  unfold Rsqr in *. split; nra.
Qed.
