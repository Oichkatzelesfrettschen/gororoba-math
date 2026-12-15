(** Projection onto the imaginary second half costs one fewer test
    than the ambient dimension. Divisibility removes the remaining slack. *)
From Stdlib Require Import Reals Lra Lia List Classical Arith.
Require Import CdTowerReal CdAnnihilatorSymmetryReal GramTurn NearbyFrames NearbyAxis
  NearbyRotation KernelTests FrameKernel KernelParity.
Open Scope R_scope.

Lemma four_bound x : x <> zero 4 ->
  exists l, separates 4 x l /\ (length l <= 4)%nat.
Proof.
  intro ne. destruct (classic (exists y, y <> zero 4 /\ mul 4 x y = zero 4))
    as [[y [ny h]]|e].
  - destruct (sedenion_four x y ne ny h) as [[l [d f]] _].
    exists l. split; [exact d|lia].
  - exists nil. split; [|cbn; lia]. intros y p _. apply NNPP.
    intro ny. apply e. now exists y.
Qed.

Lemma large_signed k (a b : cd (S k)) (parent child : nat) :
  (a,b) <> zero (S (S k)) ->
  (forall l, separates (S (S k)) (a,b) l -> (parent <= length l)%nat) ->
  (forall x, x <> zero (S k) ->
    exists l, separates (S k) x l /\ (length l <= child)%nat) ->
  (2^(S k) <= parent)%nat -> (child + child + 6 < parent)%nat ->
  b = rotate k a \/ b = scale (S k) (-1) (rotate k a).
Proof.
  destruct a as [p q], b as [r s]. intros ne l u h g.
  destruct (large_turn k p q r s parent child ne l u h g) as [e [[->| ->] f]];
    rewrite f; [left|right]; cbn [rotate fst snd scale];
    apply (f_equal2 (@pair (cd k) (cd k))); cbn [fst snd]; vec.
Qed.

Theorem balanced_twelve (w a b : cd 4) :
  w <> zero 4 -> mul 4 w a = zero 4 -> mul 4 w b = zero 4 ->
  (a,b) <> zero 5 -> dot 4 a a = dot 4 b b -> dot 4 a b = 0 ->
  b <> rotate 3 a -> b <> scale 4 (-1) (rotate 3 a) ->
  nullity 5 (a,b) 12.
Proof.
  intros hw ha hb ne n g plus minus.
  pose proof (proj1 (kernel_halves _ _ hw ha)) as pa.
  pose proof (proj1 (kernel_halves _ _ hw hb)) as pb.
  destruct (kernel_codimension 4 a b pa pb) as [m [r [d e]]].
  destruct d as [[ts [h j]] lower].
  pose proof (balanced_lower w a b hw ha hb ne n g plus minus ts h) as lo.
  assert (hi : (m < 16)%nat).
  { destruct (le_lt_dec 16 m) as [ge|lt]; [|exact lt].
    destruct (large_signed 3 a b m 4 ne lower four_bound ge ltac:(lia)); contradiction. }
  change (32 = m + 4*r)%nat in e.
  assert (m = 12%nat) by lia. rewrite H in lower,j. split; [now exists ts|exact lower].
Qed.
