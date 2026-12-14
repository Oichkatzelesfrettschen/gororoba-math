(** Compute multiplicities independently of the binomial orbit formula.
    Place each label once in each parity class, cancel neighbors and
    then remove equal endpoints across the trace cut. *)

From Stdlib Require Import Lists.List Sorting.Permutation Arith.PeanoNat Arith.Factorial Bool.Bool.
Require Import GramOrbitCount GramOrbitSums.
Import ListNotations.

Module SeventhCount.

Fixpoint insertions (a : nat) (xs : list nat) : list (list nat) :=
  match xs with
  | [] => [[a]]
  | x :: tail => (a :: xs) :: map (cons x) (insertions a tail)
  end.

Fixpoint orders (xs : list nat) : list (list nat) :=
  match xs with
  | [] => [[]]
  | x :: tail => flat_map (insertions x) (orders tail)
  end.

Lemma insertion_spec (a : nat) (xs ys : list nat) :
  In ys (insertions a xs) <-> exists u v, xs = u ++ v /\ ys = u ++ a :: v.
Proof.
  induction xs as [|x xs IH] in ys |- *.
  - split.
    + intros [<-|[]]. exists [],[]. auto.
    + intros [[|b u] [v [H ->]]]; simpl in H; try discriminate.
      subst v. left. reflexivity.
  - simpl. split.
    + intros [<-|H].
      * exists [],(x :: xs). auto.
      * apply in_map_iff in H as [zs [<- H]]. apply IH in H as [u [v [-> ->]]]. exists (x :: u),v. auto.
    + intros [[|b u] [v [H ->]]]; simpl in H.
      * subst v. left. reflexivity.
      * injection H as Eq E. right. apply in_map_iff. exists (u ++ a :: v). subst. split; [reflexivity|].
        apply IH. exists u,v. auto.
Qed.

Theorem orders_spec (xs ys : list nat) :
  In ys (orders xs) <-> Permutation xs ys.
Proof.
  induction xs as [|x xs IH] in ys |- *.
  - simpl. split.
    + intros [<-|[]]. constructor.
    + intro H. apply Permutation_nil in H. auto.
  - simpl. rewrite in_flat_map. split.
    + intros [zs [Hz H]]. apply insertion_spec in H as [u [v [-> ->]]].
      eapply Permutation_trans; [apply perm_skip; apply IH; exact Hz|].
      apply Permutation_middle.
    + intro H.
      assert (Hin : In x ys) by (eapply Permutation_in; [exact H|left; reflexivity]).
      apply in_split in Hin as [u [v ->]]. exists (u ++ v). split.
      * apply IH. apply Permutation_cons_inv with (a := x).
        eapply Permutation_trans; [exact H|apply Permutation_sym; apply Permutation_middle].
      * apply insertion_spec. exists u,v. auto.
Qed.

Fixpoint weave (xs ys : list nat) : list nat :=
  match xs,ys with
  | x :: u,y :: v => x :: y :: weave u v
  | _,_ => []
  end.

Definition push (stack : list nat) (a : nat) :=
  match stack with
  | [] => [a]
  | b :: tail => if Nat.eqb a b then tail else a :: stack
  end.

Fixpoint close (fuel : nat) (w : list nat) :=
  match fuel,w with
  | S k,a :: rest =>
    match rev rest with
    | b :: tail => if Nat.eqb a b then close k (rev tail) else w
    | [] => w
    end
  | _,_ => w
  end.

Fixpoint distance (a : nat) (xs : list nat) : nat :=
  match xs with
  | [] => 0
  | b :: tail => if Nat.eqb a b then 1 else S (distance a tail)
  end.

Definition offsets (w : list nat) :=
  map (fun v => distance (hd 0 v) (tl v)) (turns (length w) w).

Definition key (w : list nat) :=
  let ds := offsets w in
  let n := length ds in
  let mirror := map (fun i => n - i) (rev ds) in
  fold_left (fun a b => if lex_le a b then a else b)
    (turns n ds ++ turns n mirror) ds.

Definition labels := seq 1 7.
Definition reduce (p : list nat) :=
  close 7 (rev (fold_left push (weave labels p) [])).

Definition agrees (keys : list (list nat)) (o : Orbit) :=
  Nat.eqb (count_occ (list_eq_dec Nat.eq_dec) keys (distances o)) (copies o).

Example endpoints : close 1 [1;2;3;1] = [2;3] /\
  reduce labels = [] /\ key [1;2;3;1;2;3] = [3;3;3;3;3;3].
Proof. repeat split. Qed.

Theorem seventh_counts :
  let ps := orders labels in
  let keys := map (fun p => key (reduce p)) ps in
  length ps = fact 7 /\ count_words orbits7 = length ps /\
  forallb (agrees keys) orbits7 = true.
Proof. vm_compute. repeat split. Qed.

End SeventhCount.
