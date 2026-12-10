(** Equality in the real pathion quartic bound. Two nonnegative polynomial
    remainders trap the Gram deficit between forms with the same zero set. *)
From Stdlib Require Import Reals ZArith QArith List Lia Lra.
From Stdlib.micromega Require Import RMicromega RingMicromega EnvRing.
Require Import A5QuarticMaximum.
Import PathionGram ListNotations.
Module PathionFrames.
Local Open Scope R_scope.

Definition u := imag 0. Definition v := imag 8.
Definition w := imag 16. Definition y := imag 24.
Definition a := vplus u y. Definition b := vminus v w.
Definition c := vminus u y. Definition d := vplus v w.
Definition p := plus (n2 a) (n2 b). Definition q := plus (n2 c) (n2 d).
Definition xnorm := ns [n2 u; n2 v; n2 w; n2 y].
Definition s := plus (squared (coord 8)) (squared (coord 24)).
Definition r := plus (squared (coord 0)) (squared (coord 16)).
Definition pair_cost (g h : vec) := plus
  (squared (PEsub (to_expr (n2 g)) (to_expr (n2 h)))) (scale 4 (squared (dot g h))).
Definition core := plus (pair_cost a b) (pair_cost c d).
(** The lower form keeps the two orthogonal-pair costs, the product P Q
    and the two fourth powers of the scalar lengths. All vanish at equality. *)
Definition lower := ns [core; scale 2 (times p q); scale 7 (times s s); scale 7 (times r r)].
Definition upper := ns [core; scale 10 (times p q); scale 14 (times s xnorm);
  scale 7 (times s s); scale 7 (times r (plus (scale 2 (plus xnorm s)) r))].

Definition cross_cost := plus (squared (PEadd (dot a c) (dot b d)))
                              (squared (PEsub (dot a d) (dot b c))).
Definition four_dots := scale 2 (ns [squared (dot a c); squared (dot a d);
                                     squared (dot b c); squared (dot b d)]).
Definition lower_remainder := ns [cross_cost; exterior a c b d true; exterior a d b c false;
  four_dots; scale 2 (times s xnorm); scale 14 (times r (plus xnorm s));
  scale 12 (plus (n2 (vplus (vscale (coord 8) u) (vscale (coord 24) w)))
                 (n2 (vplus (vscale (coord 24) y) (vscale (coord 8) v))))].

(** The upper bound drops the subtracted scalar squares and bounds both
    mixed dot squares by twice the product P Q. Lagrange's identity supplies
    the exterior coordinates of each of the four pairings. Reversing both
    exterior signs gives the complementary four-form bound. *)
Definition wedge_norm (g h : vec) :=
  ns (map (fun i => ns (map (fun j => squared (wedge g h i j))
                              (seq (S i) (6 - i)))) (seq 0 7)).
Definition upper_remainder := ns
  [squared (PEsub (dot a c) (dot b d)); squared (PEadd (dot a d) (dot b c));
   scale 2 (ns [wedge_norm a c; wedge_norm a d; wedge_norm b c; wedge_norm b d]);
   scale 2 (times p q); exterior a c b d false; exterior a d b c true; four_dots;
   scale 12 (plus (n2 (vminus (vscale (coord 24) u) (vscale (coord 8) w)))
                  (n2 (vminus (vscale (coord 8) y) (vscale (coord 24) v))))].

Lemma lower_identity : normal (PEsub (to_expr certificate) (to_expr lower)) = normal (to_expr lower_remainder).
Proof. vm_compute. reflexivity. Qed.
Lemma upper_identity : normal (PEsub (to_expr upper) (to_expr certificate)) = normal (to_expr upper_remainder).
Proof. vm_compute. reflexivity. Qed.

Definition value env t := QReval_expr env (to_expr t).
Lemma remainder_bound env l h k :
  normal (PEsub (to_expr h) (to_expr l)) = normal (to_expr k) -> value env l <= value env h.
Proof.
  intro H. apply (eval_normal_forms env) in H.
  change (value env h - value env l = value env k) in H.
  pose proof (eval_nonnegative env k). fold (value env k) in H0. lra.
Qed.

Lemma bounds env : value env lower <= value env certificate <= value env upper.
Proof. split; eapply remainder_bound; [exact lower_identity|exact upper_identity]. Qed.

Lemma value_scale env n x : value env (scale n x) = INR n * value env x.
Proof. change (QReval_expr env (ec (Z.of_nat n)) * value env x = INR n * value env x).
  now rewrite eval_ec, INR_IZR_INZ. Qed.
Lemma value_plus env l h : value env (plus l h) = value env l + value env h.
Proof. reflexivity. Qed.
Lemma value_times env l h : value env (times l h) = value env l * value env h.
Proof. reflexivity. Qed.
Lemma value_squared env f : value env (squared f) = QReval_expr env f * QReval_expr env f.
Proof. reflexivity. Qed.
Lemma value_ns_nil env : value env (ns []) = 0.
Proof. apply eval_ec. Qed.
Lemma value_ns_cons env h t : value env (ns (h::t)) = value env h + value env (ns t).
Proof. reflexivity. Qed.

Lemma lower_value env : value env lower =
  value env core + 2 * (value env p * value env q) + 7 * (value env s * value env s)
  + 7 * (value env r * value env r).
Proof.
  unfold lower. rewrite !value_ns_cons, value_ns_nil, !value_scale, !value_times. cbn [INR]. ring.
Qed.
Lemma upper_value env : value env upper =
  value env core + 10 * (value env p * value env q) + 14 * (value env s * value env xnorm)
  + 7 * (value env s * value env s) + 7 * (value env r * (2 * (value env xnorm + value env s) + value env r)).
Proof.
  unfold upper. rewrite !value_ns_cons, value_ns_nil, !value_scale, !value_times.
  rewrite (value_plus env (scale 2 (plus xnorm s)) r), value_scale, (value_plus env xnorm s).
  cbn [INR]. ring.
Qed.

Lemma certificate_zero env : value env certificate = 0 <->
  value env core = 0 /\ value env p * value env q = 0 /\ value env s = 0 /\ value env r = 0.
Proof.
  pose proof (bounds env) as [Hl Hh]. rewrite lower_value in Hl. rewrite upper_value in Hh.
  pose proof (eval_nonnegative env core) as Hc. pose proof (eval_nonnegative env p) as Hp.
  pose proof (eval_nonnegative env q) as Hq. pose proof (eval_nonnegative env certificate) as Hcert.
  fold (value env core) in Hc. fold (value env p) in Hp. fold (value env q) in Hq.
  fold (value env certificate) in Hcert. pose proof (Rmult_le_pos _ _ Hp Hq) as Hpq.
  split.
  - intro H. repeat split; nra.
  - intros [H1 [H2 [H3 H4]]]. rewrite H1,H2,H3,H4 in Hh. lra.
Qed.

Lemma value_plus_zero env l h : value env (plus l h) = 0 <-> value env l = 0 /\ value env h = 0.
Proof. rewrite value_plus. pose proof (eval_nonnegative env l). pose proof (eval_nonnegative env h).
  fold (value env l) in H. fold (value env h) in H0. split; intro; intuition lra. Qed.

Lemma value_ns_zero env l : value env (ns l) = 0 <-> forall t, In t l -> value env t = 0.
Proof.
  induction l as [|h t IH].
  - rewrite value_ns_nil; simpl; tauto.
  - change (value env (plus h (ns t)) = 0 <-> forall z, h = z \/ In z t -> value env z = 0).
    rewrite value_plus_zero, IH. split.
    + intros [Hh Ht] z [<-|Hin]; [exact Hh|now apply Ht].
    + intro H. split; [apply H; now left|]. intros z Hz. apply H; now right.
Qed.

Definition rv env (g : vec) i := QReval_expr env (g i).
Definition quiet env g := forall i, (i < 7)%nat -> rv env g i = 0.
Definition balanced env g h :=
  value env (n2 g) = value env (n2 h) /\ QReval_expr env (dot g h) = 0.

Lemma n2_zero env g : value env (n2 g) = 0 <-> quiet env g.
Proof.
  unfold n2, quiet, rv. rewrite value_ns_zero. split.
  - intros H i Hi. assert (Hin : In (squared (g i)) (map (fun j => squared (g j)) (seq 0 7))).
    { apply in_map_iff. exists i. split; [reflexivity|]. apply in_seq. lia. }
    specialize (H _ Hin). rewrite value_squared in H. nra.
  - intros H t Hin. apply in_map_iff in Hin as [i [<- Hi]]. apply in_seq in Hi.
    rewrite value_squared, H by lia. ring.
Qed.

Lemma pair_cost_zero env g h : value env (pair_cost g h) = 0 <-> balanced env g h.
Proof.
  unfold pair_cost, balanced. rewrite value_plus_zero, value_scale, !value_squared.
  change (((value env (n2 g) - value env (n2 h)) * (value env (n2 g) - value env (n2 h)) = 0 /\
           INR 4 * (QReval_expr env (dot g h) * QReval_expr env (dot g h)) = 0) <->
           value env (n2 g) = value env (n2 h) /\ QReval_expr env (dot g h) = 0).
  cbn [INR]. split; intros [H K]; split; nra.
Qed.

Lemma scalar_zero env i j : value env (plus (squared (coord i)) (squared (coord j))) = 0 <->
  QReval_expr env (coord i) = 0 /\ QReval_expr env (coord j) = 0.
Proof. rewrite value_plus_zero, !value_squared. split; intros [H K]; split; nra. Qed.

Lemma tight_iff env :
  QReval_expr env gram_quartic = 88 * (QReval_expr env squared_length * QReval_expr env squared_length) <->
  value env certificate = 0.
Proof.
  pose proof (eval_normal_forms env _ _ coefficients_agree) as H.
  change (QReval_expr env (ec 88) * (QReval_expr env squared_length * QReval_expr env squared_length) -
          QReval_expr env gram_quartic = value env (scale 8 certificate)) in H.
  rewrite eval_ec, value_scale in H. cbn [INR] in H.
  revert H. generalize (QReval_expr env gram_quartic), (QReval_expr env squared_length), (value env certificate).
  intros f n t H. split; intro; lra.
Qed.

Definition pure (x : nat -> R) := x O = 0 /\ x 8%nat = 0 /\ x 16%nat = 0 /\ x 24%nat = 0.

Lemma block_equations x :
  gram_trace_square x = 88 * (length_square x * length_square x) <->
  let e := environment x in
  pure x /\ balanced e a b /\ balanced e c d /\
    ((quiet e a /\ quiet e b) \/ (quiet e c /\ quiet e d)).
Proof.
  cbv beta iota zeta. rewrite <-eval_gram_quartic, <-eval_length, tight_iff, certificate_zero.
  unfold core. rewrite value_plus_zero, !pair_cost_zero.
  assert (zero_product : forall l h : R, l * h = 0 <-> l = 0 \/ h = 0).
  { intros l h. split; [apply Rmult_integral|]. intros [E|E]; rewrite E; ring. }
  rewrite zero_product. unfold p, q, s, r.
  rewrite !value_plus_zero, !n2_zero, !value_squared, !eval_coord. unfold pure.
  split.
  - intros [[Hab Hcd] [Hpq [[H8 H24] [H0 H16]]]].
    split; [repeat split; nra|]. tauto.
  - intros [[H0 [H8 [H16 H24]]] [Hab [Hcd Hpq]]].
    split; [tauto|]. split; [exact Hpq|]. repeat split; nra.
Qed.

Definition dot7 (f g : nat -> R) := rsum 7 (fun i => f i * g i).
Definition ortho_equal (f g : nat -> R) := dot7 f f = dot7 g g /\ dot7 f g = 0.

Lemma eval_ns env l : value env (ns l) = fold_right Rplus 0 (map (value env) l).
Proof. induction l as [|h l IH]; [apply value_ns_nil|]. now rewrite value_ns_cons, IH. Qed.

Lemma eval_n2 env g : value env (n2 g) = dot7 (rv env g) (rv env g).
Proof.
  unfold n2, dot7, rsum. rewrite eval_ns, map_map. reflexivity.
Qed.

Lemma eval_dot7 env g h : QReval_expr env (dot g h) = dot7 (rv env g) (rv env h).
Proof. apply eval_tab. Qed.

Lemma balanced_real env g h : balanced env g h <-> ortho_equal (rv env g) (rv env h).
Proof. unfold balanced, ortho_equal. now rewrite !eval_n2, eval_dot7. Qed.

Lemma rsum_on n f g : (forall i, (i < n)%nat -> f i = g i) -> rsum n f = rsum n g.
Proof. intro H. unfold rsum. f_equal. apply map_ext_in. intros i Hi. apply in_seq in Hi. apply H. lia. Qed.
Lemma rsum_scale n c0 f : rsum n (fun i => c0 * f i) = c0 * rsum n f.
Proof.
  unfold rsum. generalize (seq 0 n). intro l. induction l as [|i l IH]; simpl; [ring|].
  rewrite IH; ring.
Qed.
Lemma dot7_scale f g h k z :
  (forall i, (i < 7)%nat -> f i = z * h i) -> (forall i, (i < 7)%nat -> g i = z * k i) ->
  dot7 f g = z * z * dot7 h k.
Proof.
  intros H1 H2. unfold dot7. rewrite <- rsum_scale. apply rsum_on. intros i Hi.
  rewrite H1, H2 by assumption. ring.
Qed.
Lemma ortho_double f g h k :
  (forall i, (i < 7)%nat -> f i = 2 * h i) -> (forall i, (i < 7)%nat -> g i = 2 * k i) ->
  (ortho_equal f g <-> ortho_equal h k).
Proof.
  intros Hf Hg. unfold ortho_equal.
  rewrite (dot7_scale _ _ _ _ _ Hf Hf), (dot7_scale _ _ _ _ _ Hg Hg), (dot7_scale _ _ _ _ _ Hf Hg).
  split; intros [H K]; split; lra.
Qed.
Lemma quiet_balanced env g h : quiet env g -> quiet env h -> balanced env g h.
Proof.
  intros Hg Hh. apply balanced_real. unfold ortho_equal.
  assert (Zg : forall i, (i < 7)%nat -> rv env g i = 0 * rv env g i).
  { intros i Hi; rewrite Hg by assumption; ring. }
  assert (Zh : forall i, (i < 7)%nat -> rv env h i = 0 * rv env h i).
  { intros i Hi; rewrite Hh by assumption; ring. }
  pose proof (dot7_scale _ _ _ _ _ Zg Zg).
  pose proof (dot7_scale _ _ _ _ _ Zh Zh).
  pose proof (dot7_scale _ _ _ _ _ Zg Zh). split; lra.
Qed.

Lemma active_ab env : quiet env c -> quiet env d ->
  (balanced env a b <-> ortho_equal (rv env u) (rv env v)).
Proof.
  intros Hc Hd. rewrite balanced_real. apply ortho_double.
  - intros i Hi. specialize (Hc i Hi).
    change (rv env u i - rv env y i = 0) in Hc.
    change (rv env u i + rv env y i = 2 * rv env u i); lra.
  - intros i Hi. specialize (Hd i Hi).
    change (rv env v i + rv env w i = 0) in Hd.
    change (rv env v i - rv env w i = 2 * rv env v i); lra.
Qed.
Lemma active_cd env : quiet env a -> quiet env b ->
  (balanced env c d <-> ortho_equal (rv env u) (rv env v)).
Proof.
  intros Ha Hb. rewrite balanced_real. apply ortho_double.
  - intros i Hi. specialize (Ha i Hi).
    change (rv env u i + rv env y i = 0) in Ha.
    change (rv env u i - rv env y i = 2 * rv env u i); lra.
  - intros i Hi. specialize (Hb i Hi).
    change (rv env v i - rv env w i = 0) in Hb.
    change (rv env v i + rv env w i = 2 * rv env v i); lra.
Qed.

Definition block (x : nat -> R) (offset i : nat) := x (offset + S i)%nat.
Lemma block_eval x j i : rv (environment x) (imag j) i = block x j i.
Proof. exact (eval_coord x (j + S i)%nat). Qed.

(** One branch has (w,y)=(-v,u), and the other has (w,y)=(v,-u). Each
    sign holds throughout its two vector equations. *)
Definition frame_branches (x : nat -> R) :=
  (forall i, (i < 7)%nat -> block x 24 i = block x 0 i /\ block x 16 i = -block x 8 i) \/
  (forall i, (i < 7)%nat -> block x 24 i = -block x 0 i /\ block x 16 i = block x 8 i).

Lemma quiet_branches x :
  let env := environment x in
  ((quiet env a /\ quiet env b) \/ (quiet env c /\ quiet env d)) <-> frame_branches x.
Proof.
  cbv zeta. unfold frame_branches, quiet.
  change (((forall i, (i<7)%nat -> rv (environment x) (imag 0) i + rv (environment x) (imag 24) i = 0) /\
           (forall i, (i<7)%nat -> rv (environment x) (imag 8) i - rv (environment x) (imag 16) i = 0)) \/
          ((forall i, (i<7)%nat -> rv (environment x) (imag 0) i - rv (environment x) (imag 24) i = 0) /\
           (forall i, (i<7)%nat -> rv (environment x) (imag 8) i + rv (environment x) (imag 16) i = 0)) <->
          frame_branches x).
  unfold frame_branches. split.
  - intros [[H K]|[H K]]; [right|left]; intros i Hi; specialize (H i Hi); specialize (K i Hi);
      rewrite !block_eval in H,K; split; lra.
  - intros [H|H]; [right|left]; split; intros i Hi; specialize (H i Hi);
      rewrite !block_eval; destruct H; lra.
Qed.

(** The homogeneous equality cases have zero scalar parts, equal lengths
    and perpendicular first two imaginary parts, and a single sign for both
    remaining blocks. At x=0 both sign choices hold. *)
Theorem trace_square_equality_iff x :
  gram_trace_square x = 88 * (length_square x * length_square x) <->
  pure x /\ ortho_equal (block x 0) (block x 8) /\ frame_branches x.
Proof.
  rewrite block_equations. cbv zeta. rewrite <- quiet_branches.
  assert (Hu : ortho_equal (rv (environment x) u) (rv (environment x) v) <->
               ortho_equal (block x 0) (block x 8)).
  { assert (dots : forall j k,
        dot7 (rv (environment x) (imag j)) (rv (environment x) (imag k)) =
        dot7 (block x j) (block x k)).
    { intros j k. apply rsum_on. intros i _. now rewrite !block_eval. }
    unfold u, v, ortho_equal. now rewrite !dots. }
  rewrite <- Hu. split.
  - intros [H [Hab [Hcd Hq]]]. split; [exact H|]. split; [|exact Hq].
    destruct Hq as [[Ha Hb]|[Hc Hd]].
    + apply (active_cd _ Ha Hb), Hcd.
    + apply (active_ab _ Hc Hd), Hab.
  - intros [H [Huv Hq]]. split; [exact H|]. destruct Hq as [[Ha Hb]|[Hc Hd]].
    + split; [now apply quiet_balanced|]. split; [now apply (active_cd _ Ha Hb)|tauto].
    + split; [now apply (active_ab _ Hc Hd)|]. split; [now apply quiet_balanced|tauto].
Qed.

Lemma length_blocks x : length_square x =
  x O * x O + x 8%nat * x 8%nat + x 16%nat * x 16%nat + x 24%nat * x 24%nat +
  dot7 (block x 0) (block x 0) + dot7 (block x 8) (block x 8) +
  dot7 (block x 16) (block x 16) + dot7 (block x 24) (block x 24).
Proof. unfold length_square, block, dot7, rsum. cbn [seq map fold_right Nat.add]. ring. Qed.

Lemma partner_norms x : frame_branches x ->
  dot7 (block x 16) (block x 16) = dot7 (block x 8) (block x 8) /\
  dot7 (block x 24) (block x 24) = dot7 (block x 0) (block x 0).
Proof.
  intros [H|H]; split; unfold dot7; apply rsum_on; intros i Hi;
    destruct (H i Hi) as [Hy Hw]; rewrite ?Hy, ?Hw; ring.
Qed.

(** On the unit sphere, (2u,2v) is an ordered orthonormal pair in either
    branch. The block offsets are 0, 8, 16 and 24 in the 32-coordinate basis. *)
Theorem unit_maximizers x (unit : length_square x = 1) :
  gram_trace_square x / 32 - 1 = 7 / 4 <->
  pure x /\ dot7 (block x 0) (block x 0) = 1 / 4 /\ dot7 (block x 8) (block x 8) = 1 / 4 /\
    dot7 (block x 0) (block x 8) = 0 /\ frame_branches x.
Proof.
  assert (Hs : gram_trace_square x / 32 - 1 = 7 / 4 <->
               gram_trace_square x = 88 * (length_square x * length_square x)).
  { rewrite unit. split; intro; lra. }
  rewrite Hs, trace_square_equality_iff. unfold ortho_equal. split.
  - intros [Hpure [[Heq Hortho] Hbranch]].
    pose proof (partner_norms _ Hbranch) as [Hw Hy].
    pose proof (length_blocks x) as Hlen. rewrite unit,Hw,Hy in Hlen.
    destruct Hpure as [H0 [H8 [H16 H24]]]. rewrite H0,H8,H16,H24 in Hlen.
    split; [unfold pure; tauto|]. split; [lra|]. split; [lra|tauto].
  - intros [Hpure [Hu [Hv [Hdot Hb]]]]. split; [exact Hpure|].
    split; [split; [lra|exact Hdot]|exact Hb].
Qed.

End PathionFrames.
