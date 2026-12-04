(** * Evaluation of Gaussian polynomials in a commutative ring, and the localization of an ideal membership.

    [in_ideal_qi gens f] of QiCofactorCertificate.v is a statement about coefficients in Z[i][x0, .., x(n-1)].
    This module evaluates such a polynomial in an arbitrary commutative ring R with a chosen square root of -1
    and a chosen value for each variable, and proves that the evaluation carries an ideal membership to a
    linear combination in R ([in_ideal_qi_eval]). [localize] then removes a generator of the form x_k u - 1
    whenever the value of x_k times the value of u is 1.

    Scope. The statements quantify over every commutative ring. A local ring such as Q(i)[s]_(s) is one
    instance, with x_k = 1 / u when u is a unit there; this module constructs no such ring. *)

From Stdlib Require Import ZArith List Lia Ring Ring_theory InitialRing.
Require Import HilbertCellCertificate K2CofactorCertificate QiCofactorCertificate.
Import ListNotations.

Section Evaluation.

Variable R : Type.
Variables (rO rI : R) (radd rmul rsub : R -> R -> R) (ropp : R -> R).
Hypothesis Rth : ring_theory rO rI radd rmul rsub ropp (@eq R).
Add Ring Rring : Rth.

Notation "0" := rO.
Notation "1" := rI.
Infix "+" := radd.
Infix "*" := rmul.
Infix "-" := rsub.
Notation "- x" := (ropp x).

Definition zr : Z -> R := gen_phiZ rO rI radd rmul ropp.

Let zm := gen_phiZ_morph (@Eqsth R) (Eq_ext radd rmul ropp) Rth.

Lemma zr_add a b : zr (a + b) = zr a + zr b.
Proof. exact (morph_add zm a b). Qed.

Lemma zr_mul a b : zr (a * b) = zr a * zr b.
Proof. exact (morph_mul zm a b). Qed.

Lemma zr_opp a : zr (- a) = - zr a.
Proof. exact (morph_opp zm a). Qed.

Lemma zr_0 : zr 0%Z = 0.
Proof. exact (morph0 zm). Qed.

Lemma zr_1 : zr 1%Z = 1.
Proof. exact (morph1 zm). Qed.

Variable iR : R.
Hypothesis iR_square : iR * iR = ropp rI.
Variable rho : nat -> R.

Fixpoint rpow (x : R) (e : nat) : R :=
  match e with
  | O => 1
  | S e' => x * rpow x e'
  end.

Lemma rpow_add x a b : rpow x (a + b) = rpow x a * rpow x b.
Proof. induction a as [|a IH]; cbn [rpow Nat.add]; [ring | rewrite IH; ring]. Qed.

(** The value of the monomial [m] whose first exponent belongs to the variable [k]. *)
Fixpoint mev (k : nat) (m : mono) : R :=
  match m with
  | [] => 1
  | e :: m' => rpow (rho k) e * mev (S k) m'
  end.

Lemma mev_madd : forall a b k, mev k (madd a b) = mev k a * mev k b.
Proof.
  induction a as [|x a IH]; intros b k.
  - cbn [madd mev]. ring.
  - destruct b as [|y b]; cbn [madd mev]; [ring|].
    rewrite rpow_add, IH. ring.
Qed.

Fixpoint peval (f : poly) : R :=
  match f with
  | [] => 0
  | t :: f' => zr (snd t) * mev 0 (fst t) + peval f'
  end.

Lemma peval_app f g : peval (f ++ g) = peval f + peval g.
Proof. induction f as [|t f IH]; cbn [app peval]; [ring | rewrite IH; ring]. Qed.

Lemma peval_pneg f : peval (pneg f) = - peval f.
Proof.
  induction f as [|t f IH]; cbn [pneg map peval fst snd]; [ring|].
  change (map (fun t0 : mono * Z => (fst t0, (- snd t0)%Z)) f) with (pneg f).
  rewrite IH, zr_opp. ring.
Qed.

Lemma peval_pscale a f : peval (pscale a f) = zr a * peval f.
Proof.
  induction f as [|t f IH]; cbn [pscale map peval fst snd]; [ring|].
  change (map (fun t0 : mono * Z => (fst t0, (a * snd t0)%Z)) f) with (pscale a f).
  rewrite IH, zr_mul. ring.
Qed.

Lemma peval_term_mul s g :
  peval (map (fun t : mono * Z => (madd (fst s) (fst t), (snd s * snd t)%Z)) g) =
  zr (snd s) * mev 0 (fst s) * peval g.
Proof.
  induction g as [|t g IH]; cbn [map peval fst snd]; [ring|].
  rewrite IH, zr_mul, mev_madd. ring.
Qed.

Lemma peval_pmul f g : peval (pmul f g) = peval f * peval g.
Proof.
  unfold pmul. induction f as [|s f IH]; cbn [flat_map peval]; [ring|].
  rewrite peval_app, IH, peval_term_mul. ring.
Qed.

(** A polynomial whose coefficients all vanish evaluates to 0. The proof removes the monomial of the first
    term from the list; what remains is shorter and still has vanishing coefficients. *)
Definition drop (m : mono) (f : poly) : poly :=
  filter (fun t => if mono_eq_dec (fst t) m then false else true) f.

Lemma drop_length m f : (length (drop m f) <= length f)%nat.
Proof. apply filter_length_le. Qed.

Lemma peval_drop m f : peval f = zr (pcoef f m) * mev 0 m + peval (drop m f).
Proof.
  induction f as [|t f IH].
  - rewrite pcoef_nil, zr_0. cbn [drop filter peval]. ring.
  - rewrite pcoef_cons. cbn [drop filter peval]. fold (drop m f).
    destruct (mono_eq_dec (fst t) m) as [E|E].
    + rewrite zr_add, IH, E. ring.
    + cbn [peval]. rewrite IH, Z.add_0_l. ring.
Qed.

Lemma pcoef_drop_same m f : pcoef (drop m f) m = 0%Z.
Proof.
  induction f as [|t f IH]; [apply pcoef_nil|].
  cbn [drop filter]. fold (drop m f).
  destruct (mono_eq_dec (fst t) m) as [E|E]; [exact IH|].
  rewrite pcoef_cons, IH.
  destruct (mono_eq_dec (fst t) m) as [E'|_]; [contradiction | reflexivity].
Qed.

Lemma pcoef_drop_other m f m' : m' <> m -> pcoef (drop m f) m' = pcoef f m'.
Proof.
  intros N. induction f as [|t f IH]; [reflexivity|].
  cbn [drop filter]. fold (drop m f). rewrite (pcoef_cons t f).
  destruct (mono_eq_dec (fst t) m) as [E|E].
  - rewrite IH. destruct (mono_eq_dec (fst t) m') as [E'|_]; [congruence | symmetry; apply Z.add_0_l].
  - rewrite pcoef_cons, IH. reflexivity.
Qed.

Lemma peval_zero_length : forall n f, (length f <= n)%nat -> (forall m, pcoef f m = 0%Z) -> peval f = 0.
Proof.
  induction n as [|n IH]; intros f L H.
  - destruct f; [reflexivity | inversion L].
  - destruct f as [|t f]; [reflexivity|].
    rewrite (peval_drop (fst t)), H, zr_0.
    rewrite (IH (drop (fst t) (t :: f))).
    + ring.
    + cbn [drop filter]. destruct (mono_eq_dec (fst t) (fst t)) as [_|N]; [|contradiction].
      fold (drop (fst t) f). pose proof (drop_length (fst t) f) as D. cbn [length] in L.
      apply le_S_n in L. exact (Nat.le_trans _ _ _ D L).
    + intros m. destruct (mono_eq_dec m (fst t)) as [E|N].
      * rewrite E. apply pcoef_drop_same.
      * rewrite pcoef_drop_other by exact N. apply H.
Qed.

Lemma peval_zero f : (forall m, pcoef f m = 0%Z) -> peval f = 0.
Proof. exact (peval_zero_length (length f) f (le_n _)). Qed.

(** * Gaussian polynomials *)

Definition geval (f : gpoly) : R := peval (fst f) + iR * peval (snd f).

Lemma geval_gnil : geval gnil = 0.
Proof. unfold geval, gnil. cbn [fst snd peval]. ring. Qed.

Lemma geval_gadd f g : geval (gadd f g) = geval f + geval g.
Proof. unfold geval, gadd, padd. cbn [fst snd]. rewrite !peval_app. ring. Qed.

Lemma geval_gneg f : geval (gneg f) = - geval f.
Proof. unfold geval, gneg. cbn [fst snd]. rewrite !peval_pneg. ring. Qed.

Lemma geval_gsub f g : geval (gsub f g) = geval f - geval g.
Proof. unfold gsub. rewrite geval_gadd, geval_gneg. ring. Qed.

Lemma geval_gmul f g : geval (gmul f g) = geval f * geval g.
Proof.
  unfold geval, gmul, padd. cbn [fst snd].
  rewrite !peval_app, !peval_pneg, !peval_pmul.
  transitivity (peval (fst f) * peval (fst g) + (iR * iR) * (peval (snd f) * peval (snd g)) +
                iR * (peval (fst f) * peval (snd g) + peval (snd f) * peval (fst g))).
  - rewrite iR_square. ring.
  - ring.
Qed.

Lemma geval_gscale_z a f : geval (gscale_z a f) = zr a * geval f.
Proof. unfold geval, gscale_z. cbn [fst snd]. rewrite !peval_pscale. ring. Qed.

Lemma geval_gscale c f : geval (gscale c f) = (zr (fst c) + iR * zr (snd c)) * geval f.
Proof.
  unfold geval, gscale, padd. cbn [fst snd].
  rewrite !peval_app, !peval_pneg, !peval_pscale.
  transitivity (zr (fst c) * peval (fst f) + (iR * iR) * (zr (snd c) * peval (snd f)) +
                iR * (zr (fst c) * peval (snd f) + zr (snd c) * peval (fst f))).
  - rewrite iR_square. ring.
  - ring.
Qed.

Lemma geval_gzero f : gzero f -> geval f = 0.
Proof.
  intros H. unfold geval.
  rewrite (peval_zero (fst f)) by (intros m; exact (proj1 (H m))).
  rewrite (peval_zero (snd f)) by (intros m; exact (proj2 (H m))).
  ring.
Qed.

Lemma mev_zeros : forall n k, mev k (repeat 0%nat n) = 1.
Proof. induction n as [|n IH]; intros k; cbn [repeat mev rpow]; [reflexivity | rewrite IH; ring]. Qed.

Lemma mev_unit : forall n k j, (k < n)%nat -> mev j (unit_mono n k) = rho (j + k).
Proof.
  induction n as [|n IH]; intros k j H; [inversion H|].
  destruct k as [|k]; cbn [unit_mono mev rpow].
  - rewrite mev_zeros, Nat.add_0_r. ring.
  - rewrite (IH k (S j)) by (apply PeanoNat.lt_S_n; exact H).
    replace (S j + k)%nat with (j + S k)%nat by (rewrite Nat.add_succ_r; reflexivity). ring.
Qed.

Lemma geval_gone n : geval (gone n) = 1.
Proof. unfold geval, gone, one_poly. cbn [fst snd peval]. rewrite mev_zeros, zr_1. ring. Qed.

Lemma geval_gvar n k : (k < n)%nat -> geval (gvar n k) = rho k.
Proof.
  intros H. unfold geval, gvar, var. cbn [fst snd peval].
  rewrite (mev_unit n k 0 H), zr_1. cbn [Nat.add]. ring.
Qed.

(** * Ideal membership *)

Fixpoint dot (cs gs : list R) : R :=
  match cs, gs with
  | c :: cs', g :: gs' => c * g + dot cs' gs'
  | _, _ => 0
  end.

Lemma geval_gcombo : forall cs gs, geval (gcombo cs gs) = dot (map geval cs) (map geval gs).
Proof.
  induction cs as [|c cs IH]; intros [|g gs]; cbn [gcombo map dot]; try apply geval_gnil.
  rewrite geval_gadd, geval_gmul, IH. reflexivity.
Qed.

(** The evaluation of a member of the ideal is a linear combination of the evaluated generators. *)
Theorem in_ideal_qi_eval gens f :
  in_ideal_qi gens f ->
  exists cs : list R, length cs = length gens /\ geval f = dot cs (map geval gens).
Proof.
  intros [cofs [L Z]]. exists (map geval cofs). split; [rewrite length_map; exact L|].
  apply geval_gzero in Z. rewrite geval_gsub, geval_gcombo in Z.
  transitivity (geval f - dot (map geval cofs) (map geval gens) + dot (map geval cofs) (map geval gens));
    [ring | rewrite Z; ring].
Qed.

Lemma dot_app : forall cs1 cs2 gs1 gs2, length cs1 = length gs1 ->
  dot (cs1 ++ cs2) (gs1 ++ gs2) = dot cs1 gs1 + dot cs2 gs2.
Proof.
  induction cs1 as [|c cs1 IH]; intros cs2 [|g gs1] gs2 L; cbn [length] in L; try discriminate.
  - cbn [app dot]. ring.
  - cbn [app dot]. rewrite IH by (injection L; trivial). ring.
Qed.

(** A generator of value 0 drops out of the combination. *)
Lemma dot_remove cs gs1 g gs2 : length cs = length (gs1 ++ g :: gs2) -> g = 0 ->
  exists cs', length cs' = length (gs1 ++ gs2) /\ dot cs (gs1 ++ g :: gs2) = dot cs' (gs1 ++ gs2).
Proof.
  intros L G. subst g.
  exists (firstn (length gs1) cs ++ skipn (S (length gs1)) cs).
  rewrite length_app in L. cbn [length] in L.
  assert (L1 : length (firstn (length gs1) cs) = length gs1) by (rewrite length_firstn; lia).
  split.
  - rewrite !length_app, L1, length_skipn, L. lia.
  - transitivity (dot (firstn (length gs1) cs ++ skipn (length gs1) cs) (gs1 ++ 0 :: gs2));
      [rewrite firstn_skipn; reflexivity|].
    rewrite !dot_app by exact L1. f_equal.
    destruct (skipn (length gs1) cs) as [|c rest] eqn:E.
    + exfalso. pose proof (length_skipn (length gs1) cs) as LS. rewrite E in LS. cbn [length] in LS. lia.
    + assert (S1 : skipn (S (length gs1)) cs = rest).
      { replace (S (length gs1)) with (1 + length gs1)%nat by reflexivity.
        rewrite <- skipn_skipn, E. reflexivity. }
      rewrite S1. cbn [dot]. ring.
Qed.

(** The localization step: a generator x_k u - 1 drops out where rho k * u = 1.

    Instance bridge. The general statement is the Lean theorem
    [Ideal.map_mem_span_image_of_mem_span_insert] of
    lean/GororobaMath/RingTheory/UnitSpecialization.lean: for a homomorphism phi : A -> S of commutative
    rings with phi x * phi u = 1, f in span (insert (x * u - 1) G) gives phi f in span (phi '' G). Here A is
    Z[i][x0, .., x(n-1)] in the list representation of QiCofactorCertificate.v, S is R, phi is [geval],
    x is [gvar n k], G is the set of entries of gens1 ++ gens2, the hypothesis is the membership
    [in_ideal_qi] with its explicit cofactor list, and the conclusion names the coefficients of the
    combination, one for each generator. *)
Theorem localize n k u gens1 gens2 f : (k < n)%nat -> rho k * geval u = 1 ->
  in_ideal_qi (gens1 ++ [gsub (gmul (gvar n k) u) (gone n)] ++ gens2) f ->
  exists cs : list R, length cs = length (gens1 ++ gens2) /\ geval f = dot cs (map geval (gens1 ++ gens2)).
Proof.
  intros K U H. apply in_ideal_qi_eval in H as [cs [L E]].
  rewrite map_app in E. cbn [app map] in E.
  destruct (dot_remove cs (map geval gens1) (geval (gsub (gmul (gvar n k) u) (gone n))) (map geval gens2))
    as [cs' [L' E']].
  - rewrite L, !length_app. cbn [length]. rewrite !length_map. lia.
  - rewrite geval_gsub, geval_gmul, (geval_gvar n k K), geval_gone, U. ring.
  - exists cs'. split.
    + rewrite L', !length_app, !length_map. reflexivity.
    + rewrite map_app, E. exact E'.
Qed.

End Evaluation.

Print Assumptions localize.
