(** Arithmetic of signed XOR products. All matrices use symmetric entries.
    Include the scalar in the sum by extending the input by zero there.
    Subtracting the w = 0 term restores the pure Gram map. *)

From Stdlib Require Import FinFun List Permutation ZArith QArith Lia Btauto.
Require Import CdTowerBasisSign.
Local Open Scope Z_scope.

Theorem primitive_residues l r (L : l = 1 \/ l = -1) (R : r = 1 \/ r = -1) :
  let a := l - r in
  a mod 2 = 0 /\ (a / 2) mod 2 = (1 - l*r) / 2 /\
  (a mod 4 = 0 <-> a = 0) /\ a mod 4 = (-a) mod 4 /\
  (a mod 8 = (-a) mod 8 <-> a = 0).
Proof. destruct L as [->| ->], R as [->| ->]; cbv; intuition discriminate. Qed.

(** With the left involution and anticommutation, the two association
    signs are a*d and b*c, where a,b and c,d are the two Gram terms' signs. *)
Theorem gram_phase a b c d (A : a*a = 1) (B : b*b = 1) :
  a*b + c*d = a*b*(1 + (a*d)*(b*c)).
Proof. replace (a*b*(1 + (a*d)*(b*c))) with (a*b + (a*a)*(b*b)*c*d) by ring.
  rewrite A, B. ring. Qed.

Fixpoint total (s : list nat) (f : nat -> Z) : Z :=
  match s with nil => 0 | x :: xs => f x + total xs f end.

Lemma total_eq s f g : (forall x, In x s -> f x = g x) -> total s f = total s g.
Proof.
  induction s as [|a s IH]; simpl; intros H; [reflexivity|].
  rewrite (H a), IH; auto.
Qed.

Lemma total_perm s t f : Permutation s t -> total s f = total t f.
Proof. induction 1; simpl; lia. Qed.

Lemma total_linear s f g k :
  total s (fun x => k * f x + g x) = k * total s f + total s g.
Proof. induction s; simpl; [ring|]. rewrite IHs. ring. Qed.

Lemma total_scale s f k : total s (fun x => k * f x) = k * total s f.
Proof. induction s; simpl; [ring|]. rewrite IHs. ring. Qed.

Lemma total_const s k : total s (fun _ => k) = Z.of_nat (length s) * k.
Proof. induction s; [simpl; ring|]. cbn [total length]. rewrite IHs, Nat2Z.inj_succ. ring. Qed.

Section Labels.
Variable n : nat.
Local Abbreviation D := (Nat.pow 2 n).
Local Abbreviation labels := (seq 0 D).
Local Infix "^^" := Nat.lxor (at level 40).
Local Ltac xor_eq := apply Nat.bits_inj; intro bit; rewrite !Nat.lxor_spec; btauto.


Lemma translate a f (A : (a < D)%nat) :
  total labels (fun x => f (a ^^ x)) = total labels f.
Proof.
  transitivity (total (map (Nat.lxor a) labels) f).
  - generalize labels. intro s. induction s; simpl; congruence.
  - apply total_perm, NoDup_Permutation.
    + apply Finite.Injective_map_NoDup; [|apply seq_NoDup].
      intros x y E. replace x with (a ^^ (a ^^ x)) by xor_eq.
      rewrite E. xor_eq.
    + apply seq_NoDup.
    + intro x. rewrite in_map_iff, in_seq. split.
      * intros [y [<- Y]]. apply in_seq in Y. pose proof (lxor_lt n a y A ltac:(lia)). lia.
      * intro X. exists (a ^^ x). split; [xor_eq|].
        apply in_seq. pose proof (lxor_lt n a x A ltac:(lia)). lia.
Qed.

(** The lower endpoint of each two-cycle supplies half of the unsigned sum. *)
Lemma paired a f (A : (a < D)%nat) (N : a <> O)
    (S : forall x, f (a ^^ x) = f x) :
  exists z, total labels f = 2*z.
Proof.
  set (g := fun x => if Nat.ltb x (a ^^ x) then f x else 0).
  exists (total labels g).
  pose proof (total_linear labels g (fun x => g (a ^^ x)) 1) as E.
  rewrite (translate a g A) in E.
  assert (T : total labels f = total labels (fun x => 1*g x + g (a ^^ x))).
  { apply total_eq. intros x _. unfold g. rewrite S.
    replace (a ^^ (a ^^ x)) with x by xor_eq.
    assert (a ^^ x <> x).
    { intro H. apply N. replace a with ((a ^^ x) ^^ x) by xor_eq.
      rewrite H, Nat.lxor_nilpotent. reflexivity. }
    destruct (Nat.ltb_spec x (a ^^ x)), (Nat.ltb_spec (a ^^ x) x); lia. }
  lia.
Qed.

Definition trace (h : nat -> nat -> Z) := total labels (fun x => h x x).
Definition pure (x : nat) := (0 < x < D)%nat.

(** Equivalent to the pure sum of scripts/a5_twist_moments.py phi_row
    on symmetric matrices extended by zero on the scalar row and column. *)
Definition gram (h : nat -> nat -> Z) (c d : nat) :=
  total labels (fun w => sigma n c w * sigma n d w * h (d ^^ w) (c ^^ w)) - h c d.

Lemma unit_sign k i j : sigma k i j = 1 \/ sigma k i j = -1.
Proof.
  revert i j. induction k as [|k IH]; intros i j; [left; reflexivity|].
  cbn [sigma]. destruct (Nat.ltb i (2^k)), (Nat.ltb j (2^k)); try apply IH.
  - destruct (Nat.eqb j 0); destruct (IH (i - 2^k)%nat j) as [E|E]; rewrite E; auto.
  - destruct (Nat.eqb (j - 2^k) 0); [right; reflexivity|apply IH].
Qed.

Theorem diagonal h c (C : (c < D)%nat) : gram h c c = trace h - h c c.
Proof.
  unfold gram, trace. f_equal. rewrite <- (translate c (fun x => h x x) C).
  apply total_eq. intros x _. destruct (unit_sign n c x) as [->| ->]; ring.
Qed.

Theorem off_diagonal h c d (C : (c < D)%nat) (B : (d < D)%nat) (N : c <> d)
    (S : forall i j, h i j = h j i) :
  exists z, gram h c d = 2*z - h c d.
Proof.
  set (f := fun x => h (d ^^ x) (c ^^ x)).
  assert (P : forall x, f ((c ^^ d) ^^ x) = f x).
  { intro x. unfold f.
    replace (d ^^ (c ^^ d ^^ x)) with (c ^^ x) by xor_eq.
    replace (c ^^ (c ^^ d ^^ x)) with (d ^^ x) by xor_eq. apply S. }
  assert (T : c ^^ d <> O).
  { intro E. apply N. replace c with ((c ^^ d) ^^ d) by xor_eq.
    rewrite E, Nat.lxor_0_l. reflexivity. }
  destruct (paired _ f (lxor_lt n _ _ C B) T P) as [z Z0].
  set (g := fun x => if Z.eqb (sigma n c x) (sigma n d x) then 0 else - f x).
  exists (total labels g + z). unfold gram.
  assert (E : total labels (fun w => sigma n c w * sigma n d w * h (d ^^ w) (c ^^ w))
            = total labels (fun w => 2*g w + f w)).
  { apply total_eq. intros w _. unfold g, f.
    destruct (unit_sign n c w) as [->| ->], (unit_sign n d w) as [->| ->];
      cbn [Z.eqb Pos.eqb]; ring. }
  rewrite E, total_linear. lia.
Qed.

Definition kernel (h : nat -> nat -> Z) :=
  (forall i j, h i j = h j i) /\ (forall x, h O x = 0) /\
  forall c d, pure c -> pure d -> gram h c d = 0.

Hypothesis size : (4 <= D)%nat.

Lemma trace_pure h (H : h O O = 0) :
  trace h = total (seq 1 (D-1)) (fun x => h x x).
Proof.
  unfold trace. pose proof size as B. generalize D B. intros m E.
  destruct m; [lia|]. cbn [seq total]. replace (S m - 1)%nat with m by lia. rewrite H. lia.
Qed.

Theorem trace_law h (H : h O O = 0) :
  total (seq 1 (D-1)) (fun x => gram h x x) = (Z.of_nat D - 2)*trace h.
Proof.
  transitivity (total (seq 1 (D-1)) (fun x => -1 * h x x + trace h)).
  - apply total_eq. intros x X. apply in_seq in X.
    rewrite diagonal by lia. ring.
  - rewrite (total_linear _ (fun x => h x x) (fun _ => trace h) (-1)),
      total_const, length_seq, <- (trace_pure h H).
    pose proof size. rewrite Nat2Z.inj_sub by lia. change (Z.of_nat 1) with 1. ring.
Qed.

Lemma kernel_even h (K : kernel h) c d (C : pure c) (B : pure d) :
  h c d = 2 * (h c d / 2).
Proof.
  destruct K as [S [H E]]. pose proof (E c d C B) as G.
  unfold pure in *. destruct (Nat.eq_dec c d) as [<-|N].
  - pose proof (trace_law h (H O)) as T.
    assert (V : total (seq 1 (D-1)) (fun x => gram h x x) = total (seq 1 (D-1)) (fun _ => 0)).
    { apply total_eq. intros x X. apply in_seq in X. apply E; lia. }
    rewrite V, total_const in T. rewrite diagonal in G by lia.
    pose proof size. assert (trace h = 0) by nia. assert (h c c = 0) as U by lia. rewrite U. reflexivity.
  - destruct (off_diagonal h c d ltac:(lia) ltac:(lia) N S) as [z Z0]. assert (h c d = z * 2) as U by lia. rewrite U, Z.div_mul by lia. ring.
Qed.

Lemma halve h (K : kernel h) : kernel (fun i j => h i j / 2).
Proof.
  pose proof (kernel_even h K) as E. destruct K as [S [H G]].
  split; [intros i j; rewrite S; reflexivity|]. split.
  - intro x. rewrite H. reflexivity.
  - intros c d C B. specialize (G c d C B). unfold gram in *.
    set (f := fun w => sigma n c w * sigma n d w * (h (d ^^ w) (c ^^ w) / 2)).
    assert (T : total labels (fun w => sigma n c w * sigma n d w * h (d ^^ w) (c ^^ w))
              = total labels (fun w => 2*f w)).
    { apply total_eq. intros w W. apply in_seq in W. unfold f.
      destruct (Nat.eq_dec (d ^^ w) O) as [->|D0]; [rewrite H; change (0 / 2) with 0; ring|].
      destruct (Nat.eq_dec (c ^^ w) O) as [->|C0]; [rewrite S, H; change (0 / 2) with 0; ring|].
      unfold pure in *.
      pose proof (lxor_lt n d w ltac:(lia) ltac:(lia)).
      pose proof (lxor_lt n c w ltac:(lia) ltac:(lia)).
      rewrite (E (d ^^ w) (c ^^ w) ltac:(lia) ltac:(lia)) at 1. ring. }
    rewrite T, total_scale in G. specialize (E c d C B).
    change (total labels f - h c d / 2 = 0). lia.
Qed.

(** A rational symmetric matrix with a common positive denominator has
    the same zero equations on its integer numerator. Descent bounds one
    entry at a time and needs no choice of a primitive representative. *)
Theorem kernel_zero h (K : kernel h) c d (C : pure c) (B : pure d) : h c d = 0.
Proof.
  assert (bound : Z.abs (h c d) <= Z.of_nat (Z.to_nat (Z.abs (h c d)))) by lia.
  generalize dependent (Z.to_nat (Z.abs (h c d))). intros m. revert h K.
  induction m as [|m IH]; intros h K bound; [lia|].
  pose proof (kernel_even h K c d C B) as E.
  destruct (Z.eq_dec (h c d) 0); [assumption|].
  assert (V : h c d / 2 = 0).
  { apply (IH _ (halve h K)). rewrite Nat2Z.inj_succ in bound. lia. }
  lia.
Qed.
End Labels.

(** Common-denominator coordinates for both the rational input and output. *)
Theorem rational_kernel n (size : (4 <= 2^n)%nat) h (den : positive)
    (S : forall i j, h i j = h j i) (H : forall j, h O j = 0)
    (G : forall c d, pure n c -> pure n d -> (gram n h c d # den == 0)%Q)
    c d (C : pure n c) (B : pure n d) : (h c d # den == 0)%Q.
Proof.
  assert (K : kernel n h).
  { split; [exact S|]. split; [exact H|]. intros i j I J.
    specialize (G i j I J). unfold Qeq in G. cbn in G. lia. }
  rewrite (kernel_zero n size h K c d C B). reflexivity.
Qed.

Theorem association_signs n i j k :
  let s := sigma n in
  let l := s i j * s (Nat.lxor i j) k in
  let r := s j k * s i (Nat.lxor j k) in
  (l = 1 \/ l = -1) /\ (r = 1 \/ r = -1).
Proof.
  cbv zeta. destruct (unit_sign n i j) as [->| ->],
    (unit_sign n (Nat.lxor i j) k) as [->| ->], (unit_sign n j k) as [->| ->],
    (unit_sign n i (Nat.lxor j k)) as [->| ->]; split; auto.
Qed.

(** The associator of (c,w,d) controls the coefficient at the unordered
    pair {d xor w,c xor w}. The singleton w = c xor d lies outside this law. *)
Local Infix "^^" := Nat.lxor (at level 40).
Theorem paired_phase n c d w
    (C : pure n c) (B : pure n d) (W : pure n w)
    (U : w <> c) (V : w <> d) (T : w <> c ^^ d) :
  let s := sigma n in
  let v := c ^^ d ^^ w in
  let l := s c w * s (c ^^ w) d in
  let r := s w d * s c (w ^^ d) in
  s c w * s d w + s c v * s d v = s c w * s d w * (1 + l*r).
Proof.
  cbv zeta. unfold pure in *.
  assert (X : (c ^^ w < 2^n)%nat) by (apply lxor_lt; lia).
  assert (Y : (w ^^ d < 2^n)%nat) by (apply lxor_lt; lia).
  assert (Z0 : c ^^ w <> O).
  { intro E. apply U. replace w with (c ^^ (c ^^ w)) by
      (apply Nat.bits_inj; intro p; rewrite !Nat.lxor_spec; btauto).
    rewrite E, Nat.lxor_0_r. reflexivity. }
  assert (D0 : c ^^ w <> d).
  { intro E. apply T. rewrite <- E.
    apply Nat.bits_inj; intro p; rewrite !Nat.lxor_spec; btauto. }
  rewrite (sigma_anticommute n (c ^^ w) d) by lia.
  rewrite (sigma_anticommute n w d) by lia.
  pose proof (sigma_left_involution n d (c ^^ w) ltac:(lia) X ltac:(lia)) as A.
  pose proof (sigma_left_involution n c (w ^^ d) ltac:(lia) Y ltac:(lia)) as F.
  replace (d ^^ (c ^^ w)) with (c ^^ d ^^ w) in A by
    (apply Nat.bits_inj; intro p; rewrite !Nat.lxor_spec; btauto).
  replace (c ^^ (w ^^ d)) with (c ^^ d ^^ w) in F by
    (apply Nat.bits_inj; intro p; rewrite !Nat.lxor_spec; btauto).
  assert (P : - sigma n d (c ^^ w) = sigma n d (c ^^ d ^^ w)) by (destruct (unit_sign n d (c ^^ w)) as [E|E]; rewrite E in A; lia).
  assert (Q : - sigma n d w * sigma n c (w ^^ d) = sigma n d w * sigma n c (c ^^ d ^^ w)).
  { assert (- sigma n c (w ^^ d) = sigma n c (c ^^ d ^^ w)) by (destruct (unit_sign n c (w ^^ d)) as [E|E]; rewrite E in F; lia). rewrite <- H. ring. }
  rewrite P, Q. apply gram_phase; destruct (unit_sign n c w), (unit_sign n d w); nia.
Qed.

(** Instance of CayleyDickson.Tower.rational_kernel in
    lean/GororobaMath/CayleyDickson/SignedXorGram.lean with k = 5.
    Natural indices below 32 represent the five-bit labels. The matrix
    extends by zero at the scalar and den is its common denominator. *)
Theorem pathion_gram_kernel h (den : positive)
    (S : forall i j, h i j = h j i) (H : forall j, h O j = 0)
    (G : forall c d, pure 5 c -> pure 5 d -> (gram 5 h c d # den == 0)%Q)
    c d (C : pure 5 c) (B : pure 5 d) : (h c d # den == 0)%Q.
Proof. apply (rational_kernel 5 ltac:(change (4 <= 32)%nat; lia) h den S H G c d C B). Qed.
