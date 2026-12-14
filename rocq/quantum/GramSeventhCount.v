(** Compute multiplicities independently of the binomial orbit formula.
    Place each label once in each parity class, cancel neighbors and
    then remove equal endpoints across the trace cut. *)

From Stdlib Require Import Lists.List Sorting.Permutation Arith.PeanoNat Arith.Factorial Bool.Bool.
Require Import GramOrbitCount GramOrbitSums GramRaw GramSeventhRows.
From Stdlib Require Import ZArith.BinIntDef NArith.BinNatDef.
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

Lemma unique_insertions a xs :
  ~ In a xs -> NoDup (insertions a xs).
Proof.
  induction xs as [|x xs IH]; intro H.
  - constructor; [intro h; inversion h|constructor].
  - simpl. constructor.
    + intro h. apply in_map_iff in h as [u [E _]].
      injection E as E _. apply H. left. exact E.
    + assert (D : NoDup (insertions a xs)) by (apply IH; intro h; apply H; right; exact h).
      clear IH. induction D as [|u us fresh _ I]; simpl; constructor.
      * intro h. apply in_map_iff in h as [v [E h]]. injection E as E. subst. contradiction.
      * exact I.
Qed.

Lemma strip a xs ys :
  ~ In a xs -> In ys (insertions a xs) -> remove Nat.eq_dec a ys = xs.
Proof.
  intros H h. apply insertion_spec in h as [u [v [E ->]]].
  rewrite remove_app. simpl. destruct (Nat.eq_dec a a) as [_|bad]; [|contradiction].
  rewrite <- remove_app, <- E. apply notin_remove. exact H.
Qed.

Theorem orders_unique xs : NoDup xs -> NoDup (orders xs).
Proof.
  intro H. induction H as [|a xs fresh _ IH].
  - simpl. constructor; [intro h; inversion h|constructor].
  - simpl.
    assert (absent : forall w, In w (orders xs) -> ~ In a w).
    { intros w hw ha. apply fresh. apply orders_spec in hw.
      eapply Permutation_in; [apply Permutation_sym; exact hw|exact ha]. }
    clear fresh. induction IH as [|w ws hw _ I].
    + constructor.
    + simpl. apply NoDup_app.
      * apply unique_insertions. apply absent. left. reflexivity.
      * apply I. intros y hy. apply absent. right. exact hy.
      * intros y hy hz. apply in_flat_map in hz as [v [hv hz]].
        pose proof (strip a w y (absent w (or_introl eq_refl)) hy) as E.
        pose proof (strip a v y (absent v (or_intror hv)) hz) as F.
        rewrite E in F. subst. contradiction.
Qed.

Theorem seventh_unique : NoDup (orders labels) /\ NoDup (map distances orbits7).
Proof.
  split.
  - apply orders_unique. apply seq_NoDup.
  - assert (E : nodup (list_eq_dec Nat.eq_dec) (map distances orbits7) = map distances orbits7)
      by (vm_compute; reflexivity).
    rewrite <- E. apply NoDup_nodup.
Qed.
Theorem seventh_counts :
  let ps := orders labels in
  let keys := map (fun p => key (reduce p)) ps in
  length ps = fact 7 /\ count_words orbits7 = length ps /\
  forallb (agrees keys) orbits7 = true.
Proof. vm_compute. repeat split. Qed.

End SeventhCount.

(** The accepted orbit list checks distinct keys and the length bound.
    The coverage and row theorems use precisely that list. *)
Theorem seventh_instance :
  accepted 63247905%Z 7 orbits7 = true /\
  length orbits7 = 59 /\
  forallb reused shorter = true /\
  N.mul 256 (fold_right N.add 0%N (map count full_orbits)) = 71120896%N /\
  forallb full_test full_orbits = true /\
  Z.mul (weighted orbits7) 9035415%Z = Z.mul 63247905%Z 5019681961%Z.
Proof.
  destruct orbit_sum_7 as [ok total].
  destruct seventh_coverage as [_ [_ [reuse rows]]].
  exact (conj ok (conj eq_refl (conj reuse (conj rows (conj seventh_rows total))))).
Qed.

From Corelib Require Import PrimInt63 PrimArray.
Local Open Scope uint63_scope.

Example packing_controls :
  let bad := sub Raw.twice 1 in
  let t := (make 2 Raw.missing).[0 <- Raw.twice] in
  let rs := repeat (0,0) 256 in
  Raw.toZ Raw.scale = 19923090075%Z /\
  Raw.scan [(0,0); (1,1)] t 1 0 0 = Raw.missing /\
  Raw.check rs [] (make 1 bad) 0 bad = false /\
  Raw.check rs [] (make 1 Raw.twice) 0 Raw.twice = true.
Proof. vm_compute. repeat split. Qed.

Example range_controls :
  let rs := repeat (0,0) 128 ++ repeat (1,1) 128 in
  let cell := fun v => add (lsl 1 36) v in
  let table := fun v => (make 2 v).[1 <- add (lsl 1 44) v] in
  Raw.check rs [] (table Raw.twice) 1 (cell Raw.twice) = true /\
  Raw.check rs [] (table Raw.twice) 0 (cell Raw.twice) = false /\
  Raw.check rs [] (table (add Raw.twice 1)) 1 (cell (add Raw.twice 1)) = false.
Proof. vm_compute. repeat split. Qed.

Example negative_contribution :
  Raw.scan [(1,0)] (make 1 (add Raw.scale 1)) 0 1 0 = sub Raw.scale 1.
Proof. vm_compute. reflexivity. Qed.
