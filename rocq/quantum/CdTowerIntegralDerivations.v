(** An integral basis for derivations at level four.

    The Gaussian tables have a single phase per column. Summing the two
    coordinates strips i from an imaginary column. Subtracting the
    imaginary coordinate strips -i from its dual row. Neither operation
    is a ring homomorphism. The integer identities below check the
    transformed data afresh before transport by IntegerHom. *)

From Stdlib Require Import Ring Lia PeanoNat BinInt List Bool Reals Lra.
Require CdTowerDomain.
Require Import CdTowerRing CdTowerRingBasis CdTowerRingBaseChange.
Require Import MatrixLeftInverseCertificate MatrixSplittingCertificate CdTowerLeibnizSystem.
Require Import CdTowerG2Derivations CdTowerG2DerivationSpan.
Import ListNotations.

Module IntegralDerivations (D : CommutativeRing).
Module H := IntegerHom D.
Module LS := LeibnizSystem IntegerRing D H.
Module SC := SplittingCertificate IntegerRing D H.
Module LC := SC.LC.
Import LS LS.BC.

Fixpoint strip (k : nat) : GaussianG2.BC.TA.cd k -> TA.cd k :=
  match k as j return GaussianG2.BC.TA.cd j -> TA.cd j with
  | O => fun z => Z.add (fst z) (snd z)
  | S j => fun x => (strip j (fst x), strip j (snd x))
  end.

Definition rows := Eval vm_compute in
  map (fun t => map (fun m => strip 4 (GaussianG2.images t m)) (seq 0 16)) (seq 0 14).

Definition table : nat -> nat -> TA.cd 4 :=
  fun t m => nth m (nth t rows []) (TA.zero 4).

Definition dual := Eval vm_compute in
  map (map (fun entry => (fst entry, Z.sub (fst (snd entry)) (snd (snd entry)))))
    G2DerivationTables.independence_left.
Definition inverseRows := Eval vm_compute in
  map (map (fun entry => (fst entry, fst (snd entry)))) G2SpanTables.back.
Definition scalar := fst G2SpanTables.scalar.

Fixpoint equal (k : nat) : TA.cd k -> TA.cd k -> bool :=
  match k as j return TA.cd j -> TA.cd j -> bool with
  | O => Z.eqb
  | S j => fun x y => equal j (fst x) (fst y) && equal j (snd x) (snd y)
  end.

Lemma equal_sound k : forall x y, equal k x y = true -> x = y.
Proof.
  induction k as [|k IH].
  - intros x y E. apply Z.eqb_eq. exact E.
  - intros [a b] [c d] E. apply andb_true_iff in E as [A B].
    exact (f_equal2 pair (IH a c A) (IH b d B)).
Qed.

Theorem derivation t : (t < 14)%nat -> forall x y,
  target_map 4 (table t) (TB.mul 4 x y) =
  TB.add 4 (TB.mul 4 (target_map 4 (table t) x) y) (TB.mul 4 x (target_map 4 (table t) y)).
Proof.
  intro Ht. apply derivation_transport. intros i j Hi Hj. apply equal_sound.
  assert (E : forall_below 14 (fun n => forall_below 16 (fun a => forall_below 16 (fun b =>
    let f := source_map 4 (table n) in
    let u := SA.basis 4 a in let v := SA.basis 4 b in
    equal 4 (f (TA.mul 4 u v)) (TA.add 4 (TA.mul 4 (f u) v) (TA.mul 4 u (f v)))))) = true)
    by (vm_compute; reflexivity).
  exact (forall_below_spec _ _ (forall_below_spec _ _ (forall_below_spec _ _ E t Ht) i Hi) j Hj).
Qed.
Definition structure_table : list (list (list Z)) :=
  Eval vm_compute in
    map (fun a => map (fun b => map (fun m =>
      TA.coord 4 (TA.mul 4 (SA.basis 4 a) (SA.basis 4 b)) m)
      (seq 0 16)) (seq 0 16)) (seq 0 16).

Definition structure (a b m : nat) : IntegerRing.t :=
  nth m (nth b (nth a structure_table []) []) IntegerRing.zero.


Lemma structure_source : forall a b m,
  (a < Nat.pow 2 4)%nat -> (b < Nat.pow 2 4)%nat -> (m < Nat.pow 2 4)%nat ->
  TA.coord 4 (TA.mul 4 (SA.basis 4 a) (SA.basis 4 b)) m = structure a b m.
Proof.
  intros a b m Ha Hb Hm. apply Z.eqb_eq.
  assert (E : forall_below 16 (fun a => forall_below 16 (fun b => forall_below 16 (fun m =>
                Z.eqb (TA.coord 4 (TA.mul 4 (SA.basis 4 a) (SA.basis 4 b)) m) (structure a b m)))) =
              true) by (vm_compute; reflexivity).
  exact (forall_below_spec _ _ (forall_below_spec _ _ (forall_below_spec _ _ E a Ha) b Hb) m Hm).
Qed.

Lemma equations_in_range : forallb (LS.in_range 4) G2SpanTables.equations = true.
Proof. vm_compute. reflexivity. Qed.

Lemma tables_well_formed :
  Nat.eqb (length G2SpanTables.equations) 242 = true /\
  SC.LC.sparse_shape inverseRows 256 242 = true.
Proof. split; vm_compute; reflexivity. Qed.

Definition matrix : nat -> nat -> IntegerRing.t := LS.matrix 4 structure G2SpanTables.equations.

Definition back (i r : nat) : IntegerRing.t := SC.LC.sparse_entry inverseRows i r.


Definition vectors (i t : nat) : IntegerRing.t := TA.coord 4 (table t (i / 16)) (i mod 16).

Definition functionals (t j : nat) : IntegerRing.t :=
  IntegerRing.mul scalar (SC.LC.sparse_entry dual t j).

(** [matrix_table] holds each row of the matrix by its nonzero entries (column, value), and
    [functional_columns] each column of d C by its nonzero entries (row, value); both are computed here from
    [matrix] and [functionals], and the two source lemmas bind every entry of the tables to them. *)
Definition matrix_table : list (list (nat * Z)) :=
  Eval vm_compute in
    map (fun r => filter (fun item => negb (Z.eqb (snd item) IntegerRing.zero))
                         (map (fun j => (j, matrix r j)) (seq 0 256))) (seq 0 242).

Definition functional_columns : list (list (nat * Z)) :=
  Eval vm_compute in
    map (fun j => filter (fun item => negb (Z.eqb (snd item) IntegerRing.zero))
                         (map (fun t => (t, functionals t j)) (seq 0 14))) (seq 0 256).

Lemma matrix_table_source : forall r j, (r < 242)%nat -> (j < 256)%nat ->
  SC.line_entry (nth r matrix_table []) j = matrix r j.
Proof.
  intros r j Hr Hj. apply Z.eqb_eq.
  assert (E : forall_below 242 (fun r => forall_below 256 (fun j =>
                Z.eqb (SC.line_entry (nth r matrix_table []) j) (matrix r j))) = true)
    by (vm_compute; reflexivity).
  exact (forall_below_spec _ _ (forall_below_spec _ _ E r Hr) j Hj).
Qed.

Lemma functional_columns_source : forall t j, (t < 14)%nat -> (j < 256)%nat ->
  SC.line_entry (nth j functional_columns []) t = functionals t j.
Proof.
  intros t j Ht Hj. apply Z.eqb_eq.
  assert (E : forall_below 14 (fun t => forall_below 256 (fun j =>
                Z.eqb (SC.line_entry (nth j functional_columns []) t) (functionals t j))) = true)
    by (vm_compute; reflexivity).
  exact (forall_below_spec _ _ (forall_below_spec _ _ E t Ht) j Hj).
Qed.

Lemma functional_columns_well_formed : SC.LC.sparse_shape functional_columns 256 14 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma splitting : forall i j, (i < 256)%nat -> (j < 256)%nat ->
  IntegerRing.add
    (SC.SA.dsum 242 (fun r => IntegerRing.mul (back i r) (matrix r j)))
    (SC.SA.dsum 14 (fun t => IntegerRing.mul (vectors i t) (functionals t j))) =
  if Nat.eqb j i then scalar else IntegerRing.zero.
Proof.
  intros i j Hi Hj.
  rewrite (SC.SA.dsum_ext 242 _
             (fun r => IntegerRing.mul (SC.LC.sparse_entry inverseRows i r)
                                            (SC.line_entry (nth r matrix_table []) j))).
  2: { intros r Hr. unfold back. rewrite (matrix_table_source r j Hr Hj). reflexivity. }
  rewrite (SC.SA.dsum_ext 14 _
             (fun t => IntegerRing.mul (SC.LC.sparse_entry functional_columns j t) (vectors i t))).
  2: { intros t Ht. change (SC.LC.sparse_entry functional_columns j t)
         with (SC.line_entry (nth j functional_columns []) t).
       rewrite (functional_columns_source t j Ht Hj). apply (Rmul_comm IntegerRing.ring_th). }
  pose proof (SC.dsum_sparse_table inverseRows 256 242 i
                (fun r => SC.line_entry (nth r matrix_table []) j) (proj2 tables_well_formed)) as S1.
  pose proof (SC.dsum_sparse_table functional_columns 256 14 j (fun t => vectors i t)
                functional_columns_well_formed) as S2.
  cbn beta in S1, S2. rewrite S1, S2. clear S1 S2. apply Z.eqb_eq.
  assert (E : forall_below 256 (fun i => forall_below 256 (fun j =>
                Z.eqb
                  (IntegerRing.add
                     (SC.sparse_sum (nth i inverseRows [])
                        (fun r => SC.line_entry (nth r matrix_table []) j))
                     (SC.sparse_sum (nth j functional_columns []) (fun t => vectors i t)))
                  (if Nat.eqb j i then scalar else IntegerRing.zero))) = true)
    by (vm_compute; reflexivity).
  exact (forall_below_spec _ _ (forall_below_spec _ _ E i Hi) j Hj).
Qed.

Lemma dsum_agree n (g : nat -> D.t) : SB.dsum n g = SC.SB.dsum n g.
Proof. induction n as [|m IH]; cbn [SB.dsum SC.SB.dsum]; [reflexivity | rewrite IH; reflexivity]. Qed.

Lemma flat_div m q : (q < 16)%nat -> ((16 * m + q) / 16 = m)%nat.
Proof. intro Hq. rewrite Nat.mul_comm, Nat.add_comm, Nat.div_add, Nat.div_small by lia. reflexivity. Qed.

Lemma flat_mod m q : (q < 16)%nat -> ((16 * m + q) mod 16 = q)%nat.
Proof. intro Hq. rewrite Nat.mul_comm, Nat.add_comm, Nat.Div0.mod_add. apply Nat.mod_small. exact Hq. Qed.

(** Coordinate c of the image of the basis unit e_m under the map with prescribed images. *)
Lemma target_map_basis_coord k (images : nat -> TA.cd k) m c : (m < Nat.pow 2 k)%nat ->
  TB.coord k (target_map k images (SB.basis k m)) c = H.h (TA.coord k (images m) c).
Proof.
  intro Hm. unfold target_map. rewrite SB.coord_tsum.
  rewrite (SB.dsum_ext _ _
             (fun i => D.mul (TB.coord k (tmap k (images i)) c) (if Nat.eqb i m then D.one else D.zero))).
  - rewrite SB.dsum_delta, (proj2 (Nat.ltb_lt _ _) Hm), <- tmap_coord. reflexivity.
  - intros i Hi. rewrite TB.coord_scale, SB.coord_basis by assumption.
    rewrite (Nat.eqb_sym m i). ring.
Qed.

Lemma combination_linear n (c : nat -> D.t) :
  SB.linear 4 (fun x => SB.tsum 4 n (fun t => TB.scale 4 (c t) (target_map 4 (table t) x))).
Proof.
  split; intros; apply TB.ext; intros i _; rewrite ?TB.coord_add, ?TB.coord_scale, !SB.coord_tsum.
  - induction n as [|m IH]; cbn [SB.dsum]; [ring |].
    rewrite IH, !TB.coord_scale, (proj1 (target_map_linear 4 (table m))), TB.coord_add. ring.
  - induction n as [|m IH]; cbn [SB.dsum]; [ring |].
    rewrite IH, !TB.coord_scale, (proj2 (target_map_linear 4 (table m))), TB.coord_scale. ring.
Qed.

Section Derivation.

Variable F : TB.cd 4 -> TB.cd 4.

Hypothesis F_linear : SB.linear 4 F.

Hypothesis F_leibniz : forall a b, (a < Nat.pow 2 4)%nat -> (b < Nat.pow 2 4)%nat ->
  F (TB.mul 4 (SB.basis 4 a) (SB.basis 4 b)) =
  TB.add 4 (TB.mul 4 (F (SB.basis 4 a)) (SB.basis 4 b)) (TB.mul 4 (SB.basis 4 a) (F (SB.basis 4 b))).

Definition unknown : nat -> D.t := LS.unknown 4 F.

(** The coefficient of D_(t+1) in h(d) F. *)
Definition span_coefficient (t : nat) : D.t := SC.coefficient 256 functionals unknown t.

Lemma solved : SC.solution 242 256 matrix unknown.
Proof.
  unfold SC.solution. intros r Hr. rewrite <- dsum_agree.
  exact (LS.system_solved 4 structure structure_source F F_linear F_leibniz G2SpanTables.equations
           equations_in_range r Hr).
Qed.

Theorem entries_spanned : forall m q, (m < 16)%nat -> (q < 16)%nat ->
  D.mul (H.h scalar) (TB.coord 4 (F (SB.basis 4 m)) q) =
  SB.dsum 14 (fun t => D.mul (H.h (TA.coord 4 (table t m) q)) (span_coefficient t)).
Proof.
  intros m q Hm Hq.
  assert (Hj : (16 * m + q < 256)%nat) by lia.
  pose proof (SC.solutions_spanned 242 256 14 scalar matrix back vectors functionals
                splitting unknown solved (16 * m + q)%nat Hj) as E.
  unfold unknown at 1, LS.unknown, LS.entry, vectors in E.
  change (Nat.pow 2 4) with 16%nat in E.
  rewrite !(flat_div m q Hq), !(flat_mod m q Hq) in E.
  rewrite dsum_agree. exact E.
Qed.

Theorem derivations_spanned : forall x,
  TB.scale 4 (H.h scalar) (F x) =
  SB.tsum 4 14 (fun t => TB.scale 4 (span_coefficient t) (target_map 4 (table t) x)).
Proof.
  apply (SB.linear_ext 4 (fun x => TB.scale 4 (H.h scalar) (F x))
           (fun x => SB.tsum 4 14 (fun t => TB.scale 4 (span_coefficient t) (target_map 4 (table t) x)))).
  - split; intros; [rewrite (proj1 F_linear) | rewrite (proj2 F_linear)]; apply TB.ext; intros i _;
      repeat (rewrite TB.coord_add || rewrite TB.coord_scale); ring.
  - apply combination_linear.
  - intros m Hm. apply TB.ext. intros q Hq.
    rewrite TB.coord_scale, SB.coord_tsum, (entries_spanned m q Hm Hq). apply SB.dsum_ext. intros t _.
    rewrite TB.coord_scale, target_map_basis_coord by exact Hm. ring.
Qed.

(** With an inverse of h(d), F is the combination of the 14 derivations with coefficients u c_t. *)
Theorem derivations_spanned_invertible (u : D.t) : D.mul u (H.h scalar) = D.one ->
  forall x, F x = SB.tsum 4 14 (fun t => TB.scale 4 (D.mul u (span_coefficient t)) (target_map 4 (table t) x)).
Proof.
  intros U x. apply TB.ext. intros i _.
  pose proof (f_equal (fun w => TB.coord 4 w i) (derivations_spanned x)) as E. cbn beta in E.
  rewrite TB.coord_scale, SB.coord_tsum in E. rewrite SB.coord_tsum.
  transitivity (D.mul u (D.mul (H.h scalar) (TB.coord 4 (F x) i))).
  - transitivity (D.mul (D.mul u (H.h scalar)) (TB.coord 4 (F x) i)); [rewrite U; ring | ring].
  - rewrite E. clear E. generalize 14%nat. intro n.
    induction n as [|p IH]; cbn [SB.dsum]; [ring |]. rewrite <- IH, !TB.coord_scale. ring.
Qed.

(** [reduced_coefficient t] is row t of the left inverse C applied to the coordinates of F, and
    [span_coefficient t] is h(d) times it. *)
Definition reduced_coefficient (t : nat) : D.t :=
  SC.SB.dsum 256
    (fun j => D.mul (H.h (SC.LC.sparse_entry dual t j)) (unknown j)).

Lemma span_coefficient_scalar t :
  span_coefficient t = D.mul (H.h scalar) (reduced_coefficient t).
Proof.
  unfold span_coefficient, SC.coefficient, reduced_coefficient, functionals.
  rewrite <- SC.LC.dsum_scale_left. apply SC.SB.dsum_ext. intros j _. cbn beta. rewrite H.h_mul. ring.
Qed.

(** Where h(d) is a nonzero divisor, F is the combination of the 14 derivations with the coefficients
    [reduced_coefficient]. *)
Theorem derivations_spanned_regular :
  (forall y, D.mul (H.h scalar) y = D.zero -> y = D.zero) ->
  forall x, F x = SB.tsum 4 14 (fun t => TB.scale 4 (reduced_coefficient t) (target_map 4 (table t) x)).
Proof.
  intros Reg x. apply TB.ext. intros i _. rewrite SB.coord_tsum.
  pose proof (f_equal (fun w => TB.coord 4 w i) (derivations_spanned x)) as E. cbn beta in E.
  rewrite TB.coord_scale, SB.coord_tsum in E.
  assert (S : forall n,
             SB.dsum n (fun t => TB.coord 4 (TB.scale 4 (span_coefficient t) (target_map 4 (table t) x)) i) =
             D.mul (H.h scalar)
               (SB.dsum n (fun t => TB.coord 4 (TB.scale 4 (reduced_coefficient t) (target_map 4 (table t) x)) i))).
  { intro n. induction n as [|p IH]; cbn [SB.dsum]; [ring |].
    rewrite IH, !TB.coord_scale, span_coefficient_scalar. ring. }
  rewrite (S 14%nat) in E. clear S.
  set (a := TB.coord 4 (F x) i) in *.
  set (b := SB.dsum 14 (fun t => TB.coord 4 (TB.scale 4 (reduced_coefficient t) (target_map 4 (table t) x)) i))
    in *.
  assert (Z : D.mul (H.h scalar) (D.sub a b) = D.zero).
  { transitivity (D.sub (D.mul (H.h scalar) a) (D.mul (H.h scalar) b)); [ring |].
    rewrite E. ring. }
  apply Reg in Z. transitivity (D.add (D.sub a b) b); [ring | rewrite Z; ring].
Qed.

End Derivation.

Lemma independence_left_well_formed :
  LC.sparse_shape dual 14 256 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma independence_left_inverse : forall l j, (l < 14)%nat -> (j < 14)%nat ->
  LC.SA.dsum 256
    (fun r => IntegerRing.mul (LC.sparse_entry dual l r)
                (vectors r j)) =
  if Nat.eqb j l then IntegerRing.one else IntegerRing.zero.
Proof.
  intros l j Hl Hj;
  do 14 (destruct l as [|l];
    [ do 14 (destruct j as [|j]; [vm_compute; reflexivity |]); exfalso; lia |]);
  exfalso; lia.
Qed.
Theorem derivations_relation_coefficients (a : nat -> D.t) :
  (forall m, (m < 16)%nat -> SB.tsum 4 14 (fun n => TB.scale 4 (a n) (target_map 4 (table n) (SB.basis 4 m))) =
     TB.zero 4) ->
  forall n, (n < 14)%nat -> D.mul (H.h IntegerRing.one) (a n) = D.zero.
Proof.
  intro R.
  apply (LC.relation_coefficients 256 14 IntegerRing.one vectors
           (LC.sparse_entry dual) independence_left_inverse a).
  unfold LC.relation. intros r Hr.
  assert (Hm : (r / 16 < 16)%nat) by (apply Nat.Div0.div_lt_upper_bound; lia).
  pose proof (f_equal (fun w => TB.coord 4 w (r mod 16)) (R (r / 16) Hm)) as E.
  cbn beta in E. rewrite SB.coord_tsum, TB.coord_zero in E.
  rewrite <- dsum_agree, <- E. apply SB.dsum_ext. intros n _.
  rewrite TB.coord_scale, (target_map_basis_coord 4) by exact Hm. unfold vectors. ring.
Qed.

(** The scalar is 1, so the 14 derivations are linearly independent over the target ring. *)
Theorem derivations_independent_on_basis_units (a : nat -> D.t) :
  (forall m, (m < 16)%nat -> SB.tsum 4 14 (fun n => TB.scale 4 (a n) (target_map 4 (table n) (SB.basis 4 m))) =
     TB.zero 4) ->
  forall n, (n < 14)%nat -> a n = D.zero.
Proof.
  intros R n Hn. pose proof (derivations_relation_coefficients a R n Hn) as E.
  rewrite H.h_one in E. rewrite <- E. ring.
Qed.

Theorem derivations_independent (a : nat -> D.t) :
  (forall x, SB.tsum 4 14 (fun n => TB.scale 4 (a n) (target_map 4 (table n) x)) = TB.zero 4) ->
  forall n, (n < 14)%nat -> a n = D.zero.
Proof. intro R. apply derivations_independent_on_basis_units. intros m _. apply R. Qed.

(** A basis certificate over any commutative ring where six acts injectively. *)
Definition basis_certificate : Prop :=
  (forall t, (t < 14)%nat ->
    SB.linear 4 (target_map 4 (table t)) /\
    forall x y, target_map 4 (table t) (TB.mul 4 x y) =
      TB.add 4 (TB.mul 4 (target_map 4 (table t) x) y) (TB.mul 4 x (target_map 4 (table t) y))) /\
  (forall a : nat -> D.t,
     (forall x, SB.tsum 4 14 (fun t => TB.scale 4 (a t) (target_map 4 (table t) x)) = TB.zero 4) ->
     forall t, (t < 14)%nat -> a t = D.zero) /\
  (forall F : TB.cd 4 -> TB.cd 4, SB.linear 4 F ->
     (forall x y, F (TB.mul 4 x y) = TB.add 4 (TB.mul 4 (F x) y) (TB.mul 4 x (F y))) ->
     exists c : nat -> D.t, forall x,
       F x = SB.tsum 4 14 (fun t => TB.scale 4 (c t) (target_map 4 (table t) x))).

Theorem basis_of_regular :
  (forall y, D.mul (H.h 6%Z) y = D.zero -> y = D.zero) -> basis_certificate.
Proof.
  intro Reg. split.
  - intros t Ht. split; [apply target_map_linear | exact (derivation t Ht)].
  - split; [exact derivations_independent |].
    intros F Lin Leib. exists (reduced_coefficient F).
    apply derivations_spanned_regular; [exact Lin | intros; apply Leib | exact Reg].
Qed.

End IntegralDerivations.

Module RealDerivations := IntegralDerivations CdTowerDomain.RDomain.

Theorem real_sedenion_derivation_basis : RealDerivations.basis_certificate.
Proof.
  apply RealDerivations.basis_of_regular. intros y Hy.
  change (Rmult (RealDerivations.H.h 6%Z) y = 0)%R in Hy.
  change (y = 0)%R.
  assert (E : RealDerivations.H.h 6%Z = 6%R).
  { change (RealDerivations.H.h (IntegerRing.add 1%Z (IntegerRing.add 1%Z (IntegerRing.add 1%Z (IntegerRing.add 1%Z (IntegerRing.add 1%Z 1%Z))))) = 6%R).
    rewrite !RealDerivations.H.h_add. change (1 + (1 + (1 + (1 + (1 + 1)))) = 6)%R. ring. }
  rewrite E in Hy. lra.
Qed.

(** Componentwise extension of the integral derivation family. *)
Module DerivationLifts (D : CommutativeRing).
Module I := IntegralDerivations D.
Import I I.LS I.LS.BC.

Definition preserves_star k (f : TB.cd k -> TB.cd k) :=
  forall x, f (TB.conjugate k x) = TB.conjugate k (f x).

Lemma table_star t (Ht : t < 14) : preserves_star 4 (target_map 4 (table t)).
Proof.
  pose proof (target_map_linear 4 (table t)) as [A S].
  unfold preserves_star.
  apply (SB.linear_ext 4
    (fun x => target_map 4 (table t) (TB.conjugate 4 x))
    (fun x => TB.conjugate 4 (target_map 4 (table t) x))).
  - split; intros; [rewrite TB.conj_add, A | rewrite TB.conj_scale, S]; reflexivity.
  - split; intros; [rewrite A, TB.conj_add | rewrite S, TB.conj_scale]; reflexivity.
  - intros i Hi. rewrite <- tmap_basis, <- tmap_conj, !target_map_tmap, <- tmap_conj.
    f_equal. apply equal_sound.
    assert (E : forall_below 14 (fun n => forall_below 16 (fun j =>
      let f := source_map 4 (table n) in let u := SA.basis 4 j in
      equal 4 (f (TA.conjugate 4 u)) (TA.conjugate 4 (f u)))) = true)
      by (vm_compute; reflexivity).
    exact (forall_below_spec _ _ (forall_below_spec _ _ E t Ht) i Hi).
Qed.

Definition leibniz k (f : TB.cd k -> TB.cd k) :=
  forall x y, f (TB.mul k x y) = TB.add k (TB.mul k (f x) y) (TB.mul k x (f y)).

Lemma step k f : SB.linear k f -> preserves_star k f -> leibniz k f ->
  SB.linear (S k) (TB.diag k f) /\ preserves_star (S k) (TB.diag k f) /\
  leibniz (S k) (TB.diag k f).
Proof.
  intros [A M] C P. unfold preserves_star in C. unfold leibniz in P.
  split.
  - split; intros; unfold TB.diag; cbn [TB.add TB.scale fst snd];
      [rewrite !A | rewrite !M]; reflexivity.
  - split.
    + intro x. unfold TB.diag. cbn [TB.conjugate fst snd]. now rewrite C, M.
    + intros x y. unfold TB.diag. cbn [TB.mul TB.add fst snd].
      rewrite !A, !M, !P, !C.
      f_equal; apply TB.ext; intros i _; rewrite !TB.coord_add;
        try rewrite !TB.coord_scale, !TB.coord_add; TB.dring.
Qed.

Fixpoint extend k (f : TB.cd 4 -> TB.cd 4) : TB.cd (k + 4) -> TB.cd (k + 4) :=
  match k as n return TB.cd (n + 4) -> TB.cd (n + 4) with
  | O => f
  | S n => TB.diag (n + 4) (extend n f)
  end.

Definition column k t := extend k (target_map 4 (table t)).

(** CayleyDickson.Tower.liftEnd_laws in
    lean/GororobaMath/CayleyDickson/DerivationLifts.lean at level four,
    R = D with identity star, F = target_map 4 (table t), n = k,
    hs = table_star t Ht and hp = derivation t Ht. *)
Theorem column_laws k t (Ht : t < 14) :
  SB.linear (k + 4) (column k t) /\ preserves_star (k + 4) (column k t) /\
  leibniz (k + 4) (column k t).
Proof.
  induction k as [|k [L [C P]]].
  - split; [apply target_map_linear | exact (conj (table_star t Ht) (derivation t Ht))].
  - exact (step _ _ L C P).
Qed.

(** Independent counterpart of CayleyDickson.Tower.liftFunction_commutator
    in lean/GororobaMath/CayleyDickson/DerivationLifts.lean with base
    level four, R = D with identity star, n = k and arbitrary f, g, x.
    Addition of the reverse composite scaled by -1 implements subtraction. *)
Theorem extend_commutator k f g x :
  extend k (fun z => TB.add 4 (f (g z)) (TB.scale 4 TB.neg_one (g (f z)))) x =
  TB.add (k + 4) (extend k f (extend k g x))
    (TB.scale (k + 4) TB.neg_one (extend k g (extend k f x))).
Proof.
  induction k as [|k IH]; [reflexivity |].
  destruct x as [x y]. exact (f_equal2 pair (IH x) (IH y)).
Qed.

(** CayleyDickson.Tower.liftEnd_lift in
    lean/GororobaMath/CayleyDickson/DerivationLifts.lean at level four,
    R = D with identity star, F = target_map 4 (table t), n = k. *)
Lemma column_lift k t (Ht : t < 14) x :
  column k t (TB.lift 4 k x) = TB.lift 4 k (column 0 t x).
Proof.
  induction k as [|k IH]; [reflexivity |].
  change ((column k t (TB.lift 4 k x), column k t (TB.zero (k + 4))) =
    (TB.lift 4 k (column 0 t x), TB.zero (k + 4))).
  now rewrite IH, (SB.linear_zero _ _ (proj1 (column_laws k t Ht))).
Qed.

(** CayleyDickson.Tower.lift_finset_sum in
    lean/GororobaMath/CayleyDickson/DerivationLifts.lean at level four,
    R = D with identity star, k doublings, s = Finset.range n and f = g. *)
Lemma lift_sum k n g :
  SB.tsum (k + 4) n (fun i => TB.lift 4 k (g i)) = TB.lift 4 k (SB.tsum 4 n g).
Proof.
  induction n as [|n IH]; cbn [SB.tsum].
  - symmetry. apply TB.lift_zero.
  - now rewrite IH, TB.lift_add.
Qed.

(** Independent Rocq counterpart of
    CayleyDickson.Tower.independent_sedenion_columns in
    lean/GororobaMath/CayleyDickson/DerivationLifts.lean with R = D (identity star),
    F t = target_map 4 (table t), h = derivations_independent, n = k,
    and the same coefficient function a.
    Bounded indices t < 14 encode Fin 14. The pair recursion writes
    k + 4 for the level that Lean writes 4 + k. *)
Theorem independent k (a : nat -> D.t) :
  (forall x, SB.tsum (k + 4) 14 (fun t => TB.scale (k + 4) (a t) (column k t x)) =
    TB.zero (k + 4)) -> forall t, t < 14 -> a t = D.zero.
Proof.
  intro Hrel. apply derivations_independent. intro x.
  apply (TB.lift_zero_inv 4 k). rewrite <- lift_sum, <- (Hrel (TB.lift 4 k x)).
  apply SB.tsum_ext. intros t Ht. rewrite column_lift by exact Ht.
  symmetry. apply TB.lift_scale.
Qed.

End DerivationLifts.

Module RealLifts := DerivationLifts CdTowerDomain.RDomain.
