(** Removing a nondegenerate alternating plane preserves the radical.
    The complex structure pairs such planes and forces codimension
    divisible by four. *)
From Stdlib Require Import Reals Lra Lia List Classical Arith.
Require Import GramTurn NearbyFrames NearbyRotation NearbyAxis
  CdTowerReal CdAnnihilatorSymmetryReal KernelTests FrameKernel.
Open Scope R_scope.

Section Plane.
Variable k : nat.
Variable a : cd k.
Hypothesis pure : re k a = 0.
Local Abbreviation B x y := (dot k x (mul k a y)).
Local Abbreviation L := (mul k a).

Lemma skew x y : B x y = - B y x.
Proof.
  rewrite dot_comm, adjoint_l, (imaginary_conj k a pure), mul_scale_l, dot_scale_r. ring.
Qed.

Lemma alternating x : B x x = 0.
Proof. pose proof (skew x x). lra. Qed.

Definition covers (P : cd k -> Prop) :=
  (forall x, L x = zero k -> P x) /\
  (forall x, P x -> (forall y, P y -> B x y = 0) -> L x = zero k).

Definition cut (P : cd k -> Prop) u v x := (P x /\ B x u = 0) /\ B x v = 0.

Lemma plane_linear P u v : linear k P -> linear k (cut P u v).
Proof. intro h. apply linear_cut, linear_cut, h. Qed.

Lemma plane_covers P u v : linear k P -> covers P -> P u -> P v ->
  B u v <> 0 -> covers (cut P u v).
Proof.
  intros l [lo hi] pu pv ne. split.
  - intros x h. unfold cut. rewrite (skew x u), (skew x v), h, !dot_zero_r.
    repeat split; [now apply lo|lra|lra].
  - intros x [[p h] g] d. apply hi; [exact p|]. intros y py.
    set (r := - B y u / B v u). set (s := - B y v / B u v).
    set (z := add k (add k y (scale k r v)) (scale k s u)).
    assert (nz : B v u <> 0) by (rewrite skew; lra).
    assert (e : cut P u v z).
    { unfold cut,z. repeat split.
      - apply l; [now apply l|exact pu].
      - rewrite !dot_add_l, !dot_scale_l, alternating. unfold r. field. exact nz.
      - rewrite !dot_add_l, !dot_scale_l, alternating. unfold s. field. exact ne. }
    specialize (d z e). unfold z in d.
    rewrite !mul_add_r, !mul_scale_r, !dot_add_r, !dot_scale_r,h,g in d. lra.
Qed.

Lemma plane_rank P n u v : linear k P -> rank_exact k P n -> P u -> P v ->
  B u v <> 0 -> exists m, n = S (S m) /\ rank_exact k (cut P u v) m.
Proof.
  intros l h pu pv ne.
  assert (nz : B v u <> 0) by (rewrite skew; lra).
  destruct n as [|n].
  { destruct h as [[[|t ts] [d e]] _]; [|discriminate].
    pose proof (d u pu ltac:(intros t i; contradiction)) as z.
    rewrite z, dot_zero_l in ne. contradiction. }
  pose proof (rank_cut k P n (L u) v l h pv nz) as f.
  destruct n as [|n].
  { destruct f as [[[|t ts] [d e]] _]; [|discriminate].
    pose proof (d u (conj pu (alternating u)) ltac:(intros t i; contradiction)) as z.
    rewrite z, dot_zero_l in ne. contradiction. }
  exists n. split; [reflexivity|].
  exact (rank_cut k _ n (L v) u (linear_cut k P _ l) f (conj pu (alternating u)) ne).
Qed.
Variable J : cd k -> cd k.
Hypothesis jj : forall u, J (J u) = scale k (-1) u.
Hypothesis adj : forall u v, B (J u) v = B u (J v).

Lemma self_j x : B x (J x) = 0.
Proof. pose proof (adj x x). rewrite skew in H. lra. Qed.

Lemma double_j x y : B (J x) (J y) = - B x y.
Proof. rewrite adj, jj, mul_scale_r, dot_scale_r. ring. Qed.

Lemma pairs n : forall P, linear k P -> covers P -> (forall x, P x -> P (J x)) ->
    rank_exact k P n -> exists m r, nullity k a m /\ n = (m + 4*r)%nat.
Proof.
  induction n as [n ih] using lt_wf_ind. intros P l h stable d.
  destruct (classic (exists u v, P u /\ P v /\ B u v <> 0)) as [[u [v [pu [pv ne]]]]|zeroB].
  2: { assert (all : forall x, P x -> L x = zero k).
       { intros x p. apply (proj2 h x p). intros y q. apply NNPP.
         intro e. apply zeroB. exists x,y. auto. }
       exists n,0%nat. split; [|lia].
       destruct d as [[ts [det j]] lower]. split.
       - exists ts. split; [|exact j]. intros x e. apply det. now apply (proj1 h).
       - intros us e. apply lower. intros x p. apply e. now apply all. }
  set (c := B (J u) v / B u v).
  set (t := add k v (scale k c (J v))).
  assert (pt : P t) by (apply l; [exact pv|now apply stable]).
  assert (perp : B (J u) t = 0).
  { unfold t. rewrite mul_add_r, mul_scale_r, dot_add_r, dot_scale_r, double_j.
    unfold c. field. assumption. }
  assert (nt : B u t <> 0).
  { unfold t. rewrite mul_add_r, mul_scale_r, dot_add_r, dot_scale_r, <- adj.
    intro e. apply (Rmult_eq_compat_l (B u v)) in e. unfold c in e.
    field_simplify in e; nra. }
  destruct (plane_rank P n u t l d pu pt nt) as [b [eb db]].
  pose proof (plane_covers P u t l h pu pt nt) as hb.
  pose proof (plane_linear P u t l) as lb.
  assert (p : cut P u t (J u)).
  { unfold cut. rewrite adj, self_j. auto. }
  assert (q : cut P u t (J t)).
  { unfold cut. rewrite (skew (J t) u), <- (adj u t), (adj t t), self_j, perp.
    repeat split; [now apply stable|lra]. }
  assert (nz : B (J u) (J t) <> 0) by (rewrite double_j; lra).
  destruct (plane_rank _ b _ _ lb db p q nz) as [z [ez dz]].
  pose proof (plane_covers _ _ _ lb hb p q nz) as hz.
  pose proof (plane_linear _ (J u) (J t) lb) as lz.
  assert (sj : forall x, cut (cut P u t) (J u) (J t) x ->
      cut (cut P u t) (J u) (J t) (J x)).
  { intros x [[[[px f] g] i] j]. unfold cut.
    rewrite !double_j, !adj, f,g,i,j. repeat split; [now apply stable|lra|lra]. }
  destruct (ih z ltac:(lia) _ lz hz sj dz) as [m [r [dm er]]].
  exists m, (S r). split; [exact dm|lia].
Qed.
End Plane.

Definition turn_i k x := mul (S k) (i_unit k) x.

Lemma turn_pair k (x y : cd k) :
  turn_i k (x,y) = (scale k (-1) (conjugate k y),conjugate k x).
Proof.
  cbn [turn_i i_unit mul fst snd]. rewrite mul_zero_l, !mul_one_r, mul_zero_r, mul_one_l.
  apply (f_equal2 (@pair (cd k) (cd k))); vec.
Qed.

Lemma turn_twice k x : turn_i k (turn_i k x) = scale (S k) (-1) x.
Proof.
  destruct x as [u v]. rewrite !turn_pair, conj_scale, !conj_conj. reflexivity.
Qed.

Lemma anticommute k (a b : cd k) : re k a = 0 -> re k b = 0 ->
  forall x, mul (S k) (a,b) (turn_i k x) =
    scale (S k) (-1) (turn_i k (mul (S k) (a,b) x)).
Proof.
  intros ha hb [u v]. rewrite turn_pair. cbn [mul fst snd]. rewrite turn_pair.
  cbn [scale fst snd]. repeat first [rewrite conj_add | rewrite conj_scale |
    rewrite conj_mul | rewrite conj_conj | rewrite (imaginary_conj k a ha) |
    rewrite (imaginary_conj k b hb) | rewrite mul_scale_l | rewrite mul_scale_r].
  apply (f_equal2 (@pair (cd k) (cd k))); vec.
Qed.

Theorem kernel_codimension k (a b : cd k) : re k a = 0 -> re k b = 0 ->
  exists m r, nullity (S k) (a,b) m /\ (2^(S k) = m + 4*r)%nat.
Proof.
  intros ha hb.
  assert (j : forall x y, dot (S k) (turn_i k x) (mul (S k) (a,b) y) =
      dot (S k) x (mul (S k) (a,b) (turn_i k y))).
  { intros x y. rewrite (anticommute k a b ha hb).
    assert (p : re (S k) (i_unit k) = 0) by (apply re_zero).
    unfold turn_i. rewrite adjoint_l, (imaginary_conj _ _ p), mul_scale_l. reflexivity. }
  apply (pairs (S k) (a,b) ha (turn_i k) (turn_twice k) j _ (fun _ => True)).
  - unfold linear. auto.
  - split; [auto|]. intros x _ h. apply dot_self_zero.
    specialize (h (mul (S k) (a,b) x) I).
    rewrite (skew (S k) (a,b) ha) in h. lra.
  - auto.
  - apply full_rank.
Qed.

Theorem unbalanced_eight (w a b : cd 4) :
  w <> zero 4 -> mul 4 w a = zero 4 -> mul 4 w b = zero 4 ->
  (a,b) <> zero 5 -> ~ (dot 4 a a = dot 4 b b /\ dot 4 a b = 0) ->
  nullity 5 (a,b) 8.
Proof.
  intros hw ha hb ne un.
  assert (nz : forall e, e = 1 \/ e = -1 -> shifted a b e <> zero 4).
  { intros e sign h. pose proof (rotate_sum 3 a b e h) as f.
    pose proof (rotate_dot 3 a a) as d. rewrite f,dot_scale_l,dot_scale_r in d.
    assert (g : dot 4 a (rotate 3 a) = 0).
    { destruct a as [x y]. change (dot 3 x y + dot 3 y (scale 3 (-1) x) = 0).
      rewrite dot_scale_r, dot_comm. ring. }
    rewrite f,dot_scale_r in g. apply un. destruct sign as [->| ->]; split; lra. }
  pose proof (proj1 (kernel_halves _ _ hw ha)) as pa.
  pose proof (proj1 (kernel_halves _ _ hw hb)) as pb.
  destruct (kernel_codimension 4 a b pa pb) as [m [r [d e]]].
  destruct d as [[ts [h n]] lower].
  pose proof (nonsigned_lower w a b hw ha hb (nz _ (or_intror eq_refl))
    (nz _ (or_introl eq_refl)) ts h) as lo.
  destruct (unbalanced_ten w a b hw ha hb ne un) as [us [g j]].
  pose proof (lower us g) as hi.
  change (32 = m + 4*r)%nat in e.
  assert (m = 8%nat) by lia. rewrite H in lower,n. split; [now exists ts|exact lower].
Qed.
