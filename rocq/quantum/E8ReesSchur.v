(** Instance bridges from the Lean determinant and Schur identities to the two
    E8-bar Rees matrices.

    Ring: a commutative ring D with a square root of -1, and a point
    xv : nat -> D.t whose index 1 is that root and whose indices 2 .. 10 are
    s1 .. s9, the convention of E8ConjugationMap.v. The ring R = Q(i)[s1, ..., s9]
    of the claim is one such D. The determinant and Schur statements hold at every
    xv; the statements that name the value of Pf B take xv 1 * xv 1 = -1 as a
    hypothesis.

    Matrices: T = F^t C F is E.M.TD Cm Fm xv for N- and E.M.TD Cp Fp xv for N+.
    B is T on the rows and columns 0 .. 5, X j l = T j (6 + l) with j < 6 and
    l < 9, and Dm k l = T (6 + k) (6 + l) with k, l < 9. blocks B X Dm is the
    matrix [[B, X], [-X^t, Dm]], an index below 6 standing for Sum.inl and
    6 + k for Sum.inr k. det and adj are those of Determinant.v. *)

From Stdlib Require Import List Ring Lia PeanoNat BinIntDef.
Require Import CdTowerRing Pfaffian Determinant E8ConjugationMap E8ReesPfaffian.
Import ListNotations.

(** The two identities for an alternating 6 x 6 block over any commutative
    ring, each a polynomial identity in the entries. The general statements are
    proved in Lean; these serve the substitutions below. *)
Module SchurSix (D : CommutativeRing).

Module Dt := DeterminantTheory D.
Module P := Dt.P.

Add Ring schur_ring : D.ring_th.

Declare Scope schur_scope.
Local Infix "+" := D.add : schur_scope.
Local Infix "-" := D.sub : schur_scope.
Local Infix "*" := D.mul : schur_scope.
Local Notation "- x" := (D.opp x) : schur_scope.
Local Open Scope schur_scope.

Definition blocks (B X Dm : nat -> nat -> D.t) (i j : nat) : D.t :=
  if Nat.ltb i 6
  then if Nat.ltb j 6 then B i j else X i (j - 6)%nat
  else if Nat.ltb j 6 then - X j (i - 6)%nat else Dm (i - 6)%nat (j - 6)%nat.

(** The alternating matrix with the entries of B above the diagonal. *)
Definition upper (B : nat -> nat -> D.t) (i j : nat) : D.t :=
  if Nat.ltb i j then B i j else if Nat.ltb j i then - B j i else D.zero.

(** (-1)^(i+j) times the Pfaffian of B without the indices i and j, negated
    below the diagonal: adj B = Pf B * cofactor B. *)
Definition cofactor (B : nat -> nat -> D.t) (i j : nat) : D.t :=
  if Nat.ltb i j then P.sgn (i + j) * P.pf B (P.rem_at i (P.rem_at j (seq 0 6)))
  else if Nat.ltb j i then - (P.sgn (i + j) * P.pf B (P.rem_at j (P.rem_at i (seq 0 6))))
  else D.zero.

Lemma det_ext M N rows cols :
  (forall a b, In a rows -> In b cols -> M a b = N a b) ->
  Dt.det M rows cols = Dt.det N rows cols.
Proof.
  revert cols. induction rows as [|r rs IH]; intros cols H; cbn [Dt.det]; [reflexivity|].
  apply P.sumk_ext. intros k Hk.
  rewrite (H r (nth k cols O)) by (try (left; reflexivity); apply nth_In; exact Hk).
  rewrite (IH (P.rem_at k cols)); [reflexivity|].
  intros a b Ha Hb. apply H; [right; exact Ha|]. exact (P.In_rem_at _ _ _ Hb).
Qed.

Lemma upper_eq B :
  (forall i j, (i < 6)%nat -> (j < 6)%nat -> B i j = - B j i) ->
  (forall i, (i < 6)%nat -> B i i = D.zero) ->
  forall i j, (i < 6)%nat -> (j < 6)%nat -> upper B i j = B i j.
Proof.
  intros Hs Hd i j Hi Hj. unfold upper.
  destruct (Nat.ltb_spec i j) as [|Hij]; [reflexivity|].
  destruct (Nat.ltb_spec j i) as [|Hji]; [symmetry; apply Hs; assumption|].
  replace j with i by lia. symmetry. apply Hd, Hi.
Qed.

(** The expansions reduce to the entries of B, which stay opaque. *)
Local Ltac expand :=
  cbv [Dt.det Dt.adj cofactor upper P.pf P.pfn P.sumk P.sgn P.rem_at
       length seq nth Nat.even Nat.add Nat.ltb Nat.leb].

Lemma det_upper B :
  Dt.det (upper B) (seq 0 6) (seq 0 6) =
  P.pf (upper B) (seq 0 6) * P.pf (upper B) (seq 0 6).
Proof. expand. ring. Qed.

Lemma adj_upper B i j : (i < 6)%nat -> (j < 6)%nat ->
  Dt.adj 6 (upper B) i j = P.pf (upper B) (seq 0 6) * cofactor (upper B) i j.
Proof.
  intros Hi Hj.
  do 6 (destruct i as [|i]; [do 6 (destruct j as [|j]; [expand; ring|]); lia|]).
  lia.
Qed.

(** Pf (p Dm + X^t Q X) = p * Pf T on four complement indices. *)
Lemma schur_cofactor B X Dm a b c d :
  let p := P.pf (upper B) (seq 0 6) in
  let W := fun k l => p * Dm k l +
    P.sumk 6 (fun i => P.sumk 6 (fun j => X i k * cofactor (upper B) i j * X j l)) in
  W a b * W c d - W a c * W b d + W a d * W b c =
  p * P.pf (blocks (upper B) X Dm)
         (seq 0 6 ++ [6 + a; 6 + b; 6 + c; 6 + d]%nat).
Proof.
  cbv zeta.
  cbv [blocks cofactor upper P.pf P.pfn P.sumk P.sgn P.rem_at
       length seq app nth Nat.even Nat.add Nat.ltb Nat.leb].
  assert (H : forall n, (S (S (S (S (S (S n))))) - 6)%nat = n) by (intros; lia).
  rewrite !H.
  ring.
Qed.

Lemma pf_four (M : nat -> nat -> D.t) a b c d :
  P.pf M [a; b; c; d] = M a b * M c d - M a c * M b d + M a d * M b c.
Proof. cbv [P.pf P.pfn P.sumk P.sgn P.rem_at length nth Nat.even]. ring. Qed.

Lemma sumk_mul_right n f c : P.sumk n f * c = P.sumk n (fun k => f k * c).
Proof. induction n as [|n IH]; cbn [P.sumk]; [ring|]. rewrite <- IH. ring. Qed.

(** det B = (Pf B)^2 for an alternating 6 x 6 matrix. *)
Theorem det_alternating_six B :
  (forall i j, (i < 6)%nat -> (j < 6)%nat -> B i j = - B j i) ->
  (forall i, (i < 6)%nat -> B i i = D.zero) ->
  Dt.det B (seq 0 6) (seq 0 6) = P.pf B (seq 0 6) * P.pf B (seq 0 6).
Proof.
  intros Hs Hd.
  assert (E : forall i j, In i (seq 0 6) -> In j (seq 0 6) -> upper B i j = B i j).
  { intros i j Hi Hj. apply in_seq in Hi, Hj. apply upper_eq; try assumption; lia. }
  rewrite <- (det_ext _ _ _ _ E), <- (P.pf_ext _ _ _ E). apply det_upper.
Qed.

(** Pf4 (det B Dm + X^t adj B X) = (Pf B)^3 Pf T on four complement indices
    read in any order, with no condition on Dm. *)
Theorem schur_six B X Dm a b c d :
  (forall i j, (i < 6)%nat -> (j < 6)%nat -> B i j = - B j i) ->
  (forall i, (i < 6)%nat -> B i i = D.zero) ->
  let p := P.pf B (seq 0 6) in
  P.pf (fun k l => Dt.det B (seq 0 6) (seq 0 6) * Dm k l +
          P.sumk 6 (fun j => P.sumk 6 (fun i => X i k * Dt.adj 6 B i j) * X j l))
       [a; b; c; d] =
  p * p * p * P.pf (blocks B X Dm) (seq 0 6 ++ [6 + a; 6 + b; 6 + c; 6 + d]%nat).
Proof.
  intros Hs Hd p.
  assert (E : forall i j, In i (seq 0 6) -> In j (seq 0 6) -> upper B i j = B i j).
  { intros i j Hi Hj. apply in_seq in Hi, Hj. apply upper_eq; try assumption; lia. }
  assert (Hp : P.pf (upper B) (seq 0 6) = p) by exact (P.pf_ext _ _ _ E).
  assert (Hdet : Dt.det B (seq 0 6) (seq 0 6) = p * p).
  { unfold p. apply det_alternating_six; assumption. }
  assert (Hadj : forall i j, (i < 6)%nat -> (j < 6)%nat ->
            Dt.adj 6 B i j = p * cofactor (upper B) i j).
  { intros i j Hi Hj. rewrite <- Hp, <- adj_upper by assumption.
    unfold Dt.adj. f_equal. apply det_ext. intros r s Hr Hc.
    symmetry. apply E; eapply P.In_rem_at; eassumption. }
  set (W := fun k l => p * Dm k l +
    P.sumk 6 (fun i => P.sumk 6 (fun j => X i k * cofactor (upper B) i j * X j l))).
  assert (HW : forall k l, Dt.det B (seq 0 6) (seq 0 6) * Dm k l +
      P.sumk 6 (fun j => P.sumk 6 (fun i => X i k * Dt.adj 6 B i j) * X j l) = p * W k l).
  { intros k l.
    assert (HS : P.sumk 6 (fun j => P.sumk 6 (fun i => X i k * Dt.adj 6 B i j) * X j l) =
                p * P.sumk 6 (fun i => P.sumk 6 (fun j =>
                      X i k * cofactor (upper B) i j * X j l))).
    { rewrite (P.sumk_swap 6 6 (fun i j => X i k * cofactor (upper B) i j * X j l)).
      rewrite <- P.sumk_scale. apply P.sumk_ext. intros j Hj. cbv beta.
      rewrite <- P.sumk_scale.
      transitivity (P.sumk 6 (fun i => X i k * Dt.adj 6 B i j * X j l)).
      - apply sumk_mul_right.
      - apply P.sumk_ext. intros i Hi. rewrite (Hadj i j Hi Hj). ring. }
    rewrite HS, Hdet. unfold W. ring. }
  rewrite pf_four, !HW.
  assert (K : W a b * W c d - W a c * W b d + W a d * W b c =
              p * P.pf (blocks (upper B) X Dm) (seq 0 6 ++ [6 + a; 6 + b; 6 + c; 6 + d]%nat)).
  { unfold W. rewrite <- Hp. exact (schur_cofactor B X Dm a b c d). }
  assert (HT : P.pf (blocks (upper B) X Dm) (seq 0 6 ++ [6 + a; 6 + b; 6 + c; 6 + d]%nat) =
               P.pf (blocks B X Dm) (seq 0 6 ++ [6 + a; 6 + b; 6 + c; 6 + d]%nat)).
  { cbv [blocks upper P.pf P.pfn P.sumk P.sgn P.rem_at
         length seq app nth Nat.even Nat.add Nat.ltb Nat.leb].
    reflexivity. }
  rewrite HT in K.
  transitivity (p * p * (W a b * W c d - W a c * W b d + W a d * W b c)); [ring|].
  rewrite K. ring.
Qed.

End SchurSix.

Module E8Schur (D : CommutativeRingWithI).
Module E := E8Rees D.
Module S := SchurSix D.

Definition blockB (T : nat -> nat -> D.t) : nat -> nat -> D.t := T.
Definition blockX (T : nat -> nat -> D.t) (j l : nat) : D.t := T j (6 + l)%nat.
Definition blockD (T : nat -> nat -> D.t) (k l : nat) : D.t := T (6 + k)%nat (6 + l)%nat.

(** Instance of Matrix.det_eq_pfaffian_sq_fin_six in
    lean/GororobaMath/LinearAlgebra/PfaffianBlock.lean at R = Q(i)[s1, ..., s9]
    and A = B, the rows and columns 0 .. 5 of T = E.M.TD Cm Fm xv. *)
Theorem minus_det_eq_pfaffian_sq xv :
  let B := blockB (E.M.TD Cm Fm xv) in
  S.Dt.det B (seq 0 6) (seq 0 6) = D.mul (S.P.pf B (seq 0 6)) (S.P.pf B (seq 0 6)).
Proof.
  intros B. destruct (E.minus_alternating xv) as [Hd Hs].
  apply S.det_alternating_six; intros; [apply Hs|apply Hd].
Qed.

(** Instance of Matrix.det_eq_pfaffian_sq_fin_six in
    lean/GororobaMath/LinearAlgebra/PfaffianBlock.lean at R = Q(i)[s1, ..., s9]
    and A = B, the rows and columns 0 .. 5 of T = E.M.TD Cp Fp xv. *)
Theorem plus_det_eq_pfaffian_sq xv :
  let B := blockB (E.M.TD Cp Fp xv) in
  S.Dt.det B (seq 0 6) (seq 0 6) = D.mul (S.P.pf B (seq 0 6)) (S.P.pf B (seq 0 6)).
Proof.
  intros B. destruct (E.plus_alternating xv) as [Hd Hs].
  apply S.det_alternating_six; intros; [apply Hs|apply Hd].
Qed.

(** Instance of Matrix.schur_pfaffian_six_universal in
    lean/GororobaMath/LinearAlgebra/PfaffianBlockSpecialization.lean at
    R = Q(i)[s1, ..., s9], kappa = the complement indices 0 .. 8, B, X and Dm
    the blocks of T = E.M.TD Cm Fm xv, and every a, b, c, d of kappa; the 126
    quadruples a < b < c < d of the run are among them. *)
Theorem minus_schur_pfaffian xv a b c d :
  (a < 9)%nat -> (b < 9)%nat -> (c < 9)%nat -> (d < 9)%nat ->
  let T := E.M.TD Cm Fm xv in
  let B := blockB T in let X := blockX T in let Dm := blockD T in
  let p := S.P.pf B (seq 0 6) in
  S.P.pf (fun k l => D.add (D.mul (S.Dt.det B (seq 0 6) (seq 0 6)) (Dm k l))
            (S.P.sumk 6 (fun j =>
               D.mul (S.P.sumk 6 (fun i => D.mul (X i k) (S.Dt.adj 6 B i j))) (X j l))))
         [a; b; c; d] =
  D.mul (D.mul (D.mul p p) p)
    (S.P.pf (S.blocks B X Dm) (seq 0 6 ++ [6 + a; 6 + b; 6 + c; 6 + d]%nat)).
Proof.
  intros _ _ _ _ T B X Dm. destruct (E.minus_alternating xv) as [Hd Hs].
  apply S.schur_six; intros; [apply Hs|apply Hd].
Qed.

(** Instance of Matrix.schur_pfaffian_six_universal in
    lean/GororobaMath/LinearAlgebra/PfaffianBlockSpecialization.lean at
    R = Q(i)[s1, ..., s9], kappa = the complement indices 0 .. 8, B, X and Dm
    the blocks of T = E.M.TD Cp Fp xv, and every a, b, c, d of kappa; the 126
    quadruples a < b < c < d of the run are among them. *)
Theorem plus_schur_pfaffian xv a b c d :
  (a < 9)%nat -> (b < 9)%nat -> (c < 9)%nat -> (d < 9)%nat ->
  let T := E.M.TD Cp Fp xv in
  let B := blockB T in let X := blockX T in let Dm := blockD T in
  let p := S.P.pf B (seq 0 6) in
  S.P.pf (fun k l => D.add (D.mul (S.Dt.det B (seq 0 6) (seq 0 6)) (Dm k l))
            (S.P.sumk 6 (fun j =>
               D.mul (S.P.sumk 6 (fun i => D.mul (X i k) (S.Dt.adj 6 B i j))) (X j l))))
         [a; b; c; d] =
  D.mul (D.mul (D.mul p p) p)
    (S.P.pf (S.blocks B X Dm) (seq 0 6 ++ [6 + a; 6 + b; 6 + c; 6 + d]%nat)).
Proof.
  intros _ _ _ _ T B X Dm. destruct (E.plus_alternating xv) as [Hd Hs].
  apply S.schur_six; intros; [apply Hs|apply Hd].
Qed.

(** Each principal 4-Pfaffian of det B Dm + X^t adj B X carries the cube of the
    signed Pfaffian of B, for N-. *)
Theorem minus_schur_factor xv a b c d :
  D.mul (xv 1%nat) (xv 1%nat) = D.opp D.one ->
  (a < 9)%nat -> (b < 9)%nat -> (c < 9)%nat -> (d < 9)%nat ->
  let T := E.M.TD Cm Fm xv in
  let B := blockB T in let X := blockX T in let Dm := blockD T in
  let p := E.signed_factor xv (-32)%Z (D.sub (xv 3%nat) (xv 1%nat)) in
  S.P.pf (fun k l => D.add (D.mul (S.Dt.det B (seq 0 6) (seq 0 6)) (Dm k l))
            (S.P.sumk 6 (fun j =>
               D.mul (S.P.sumk 6 (fun i => D.mul (X i k) (S.Dt.adj 6 B i j))) (X j l))))
         [a; b; c; d] =
  D.mul (D.mul (D.mul p p) p)
    (S.P.pf (S.blocks B X Dm) (seq 0 6 ++ [6 + a; 6 + b; 6 + c; 6 + d]%nat)).
Proof.
  intros Hi Ha Hb Hc Hd T B X Dm p. unfold p.
  assert (H : S.P.pf B (seq 0 6) = E.signed_factor xv (-32)%Z (D.sub (xv 3%nat) (xv 1%nat)))
    by exact (E.minus_leading_pfaffian xv Hi).
  rewrite <- H. exact (minus_schur_pfaffian xv a b c d Ha Hb Hc Hd).
Qed.

(** The same for N+. *)
Theorem plus_schur_factor xv a b c d :
  D.mul (xv 1%nat) (xv 1%nat) = D.opp D.one ->
  (a < 9)%nat -> (b < 9)%nat -> (c < 9)%nat -> (d < 9)%nat ->
  let T := E.M.TD Cp Fp xv in
  let B := blockB T in let X := blockX T in let Dm := blockD T in
  let p := E.signed_factor xv 32%Z (D.add (xv 3%nat) (xv 1%nat)) in
  S.P.pf (fun k l => D.add (D.mul (S.Dt.det B (seq 0 6) (seq 0 6)) (Dm k l))
            (S.P.sumk 6 (fun j =>
               D.mul (S.P.sumk 6 (fun i => D.mul (X i k) (S.Dt.adj 6 B i j))) (X j l))))
         [a; b; c; d] =
  D.mul (D.mul (D.mul p p) p)
    (S.P.pf (S.blocks B X Dm) (seq 0 6 ++ [6 + a; 6 + b; 6 + c; 6 + d]%nat)).
Proof.
  intros Hi Ha Hb Hc Hd T B X Dm p. unfold p.
  assert (H : S.P.pf B (seq 0 6) = E.signed_factor xv 32%Z (D.add (xv 3%nat) (xv 1%nat)))
    by exact (E.plus_leading_pfaffian xv Hi).
  rewrite <- H. exact (plus_schur_pfaffian xv a b c d Ha Hb Hc Hd).
Qed.

(** An alternating T is the block matrix of its own blocks. *)
Lemma blocks_of_alternating T :
  (forall i j, T i j = D.opp (T j i)) ->
  forall i j, S.blocks (blockB T) (blockX T) (blockD T) i j = T i j.
Proof.
  intros Hs i j. unfold S.blocks, blockB, blockX, blockD.
  destruct (Nat.ltb_spec i 6) as [Hi|Hi]; destruct (Nat.ltb_spec j 6) as [Hj|Hj].
  - reflexivity.
  - replace (6 + (j - 6))%nat with j by lia. reflexivity.
  - replace (6 + (i - 6))%nat with i by lia. symmetry. apply Hs.
  - replace (6 + (i - 6))%nat with i by lia.
    replace (6 + (j - 6))%nat with j by lia. reflexivity.
Qed.

(** The same with the principal 10-Pfaffian of T itself, on the indices 0 .. 5 and
    the four shifted complement indices, for N-. *)
Theorem minus_principal_pfaffian_factor xv a b c d :
  D.mul (xv 1%nat) (xv 1%nat) = D.opp D.one ->
  (a < 9)%nat -> (b < 9)%nat -> (c < 9)%nat -> (d < 9)%nat ->
  let T := E.M.TD Cm Fm xv in
  let B := blockB T in let X := blockX T in let Dm := blockD T in
  let p := E.signed_factor xv (-32)%Z (D.sub (xv 3%nat) (xv 1%nat)) in
  S.P.pf (fun k l => D.add (D.mul (S.Dt.det B (seq 0 6) (seq 0 6)) (Dm k l))
            (S.P.sumk 6 (fun j =>
               D.mul (S.P.sumk 6 (fun i => D.mul (X i k) (S.Dt.adj 6 B i j))) (X j l))))
         [a; b; c; d] =
  D.mul (D.mul (D.mul p p) p) (S.P.pf T (seq 0 6 ++ [6 + a; 6 + b; 6 + c; 6 + d]%nat)).
Proof.
  intros Hi Ha Hb Hc Hd T B X Dm p. destruct (E.minus_alternating xv) as [_ Hs].
  rewrite <- (S.P.pf_ext (S.blocks B X Dm) T _
                (fun i j _ _ => blocks_of_alternating T Hs i j)).
  exact (minus_schur_factor xv a b c d Hi Ha Hb Hc Hd).
Qed.

(** The same for N+. *)
Theorem plus_principal_pfaffian_factor xv a b c d :
  D.mul (xv 1%nat) (xv 1%nat) = D.opp D.one ->
  (a < 9)%nat -> (b < 9)%nat -> (c < 9)%nat -> (d < 9)%nat ->
  let T := E.M.TD Cp Fp xv in
  let B := blockB T in let X := blockX T in let Dm := blockD T in
  let p := E.signed_factor xv 32%Z (D.add (xv 3%nat) (xv 1%nat)) in
  S.P.pf (fun k l => D.add (D.mul (S.Dt.det B (seq 0 6) (seq 0 6)) (Dm k l))
            (S.P.sumk 6 (fun j =>
               D.mul (S.P.sumk 6 (fun i => D.mul (X i k) (S.Dt.adj 6 B i j))) (X j l))))
         [a; b; c; d] =
  D.mul (D.mul (D.mul p p) p) (S.P.pf T (seq 0 6 ++ [6 + a; 6 + b; 6 + c; 6 + d]%nat)).
Proof.
  intros Hi Ha Hb Hc Hd T B X Dm p. destruct (E.plus_alternating xv) as [_ Hs].
  rewrite <- (S.P.pf_ext (S.blocks B X Dm) T _
                (fun i j _ _ => blocks_of_alternating T Hs i j)).
  exact (plus_schur_factor xv a b c d Hi Ha Hb Hc Hd).
Qed.

End E8Schur.

Module GaussianSchur := E8Schur GaussianIntegers.
Print Assumptions GaussianSchur.minus_det_eq_pfaffian_sq.
Print Assumptions GaussianSchur.plus_det_eq_pfaffian_sq.
Print Assumptions GaussianSchur.minus_schur_pfaffian.
Print Assumptions GaussianSchur.plus_schur_pfaffian.
Print Assumptions GaussianSchur.minus_schur_factor.
Print Assumptions GaussianSchur.plus_schur_factor.
Print Assumptions GaussianSchur.minus_principal_pfaffian_factor.
Print Assumptions GaussianSchur.plus_principal_pfaffian_factor.
