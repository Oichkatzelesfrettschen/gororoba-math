(** Exact cofactor certificates over the Gaussian integers: membership of a polynomial in an ideal of Z[i][x].

    Convention: a Gaussian polynomial [gpoly] is a pair (re, im) of polynomials of HilbertCellCertificate.v, read
    as re + i im, so a term list may repeat a monomial and [pcoef] sums its coefficients. [gadd], [gneg], [gsub],
    [gscale] (a Gaussian integer times a polynomial), [gscale_z] (an integer times a polynomial) and [gmul] are the operations of Z[i][x] in this encoding:
    the real part of [gmul f g] is f_r g_r - f_i g_i and its imaginary part is f_r g_i + f_i g_r. [gcombo cs gs]
    is sum_j cs_j gs_j, [gzero f] says that every coefficient of both parts is 0, and [in_ideal_qi gens f] says
    that some cofactor list, one entry per generator, gives f = sum_j cofs_j gens_j exactly. That is membership of
    f in the ideal that gens generates in Z[i][x], and so in Q(i)[x]. No modulus and no local unit enter: the
    statement is global and in characteristic zero. A certificate that clears denominators states the integer it
    multiplies by in its target, and a reading in a local ring (a generator v u0 - 1 with u0(0) <> 0, which
    inverts u0) is argued where the instance is stated.

    Mechanism: [qcheck f cofs gens] adds the terms of f and every product of a cofactor term with a generator term
    into two monomial tries of K2CofactorCertificate.v, one per part, with the signs of the Gaussian product
    (real part f_r - sum (c_r g_r - c_i g_i), imaginary part f_i - sum (c_r g_i + c_i g_r)), and accepts when the
    lengths agree and every entry of both tries is 0 ([tall 0], since a mod 0 = a in Z). [tinsp] of
    K2CofactorFactored.v inserts f. [qpoly] reads a polynomial from packed terms (w, a, b), the exponent of
    variable k in bits 8 k to 8 k + 7 of w and the coefficient a + b i; [qdense] spreads a sparse cofactor list
    over the generator indices. The reader is plumbing: [qcheck_in_ideal] holds for every cofactor list.

    Main results: [qcheck_sound] (an accepted certificate gives the length equation and the exact identity);
    [qcheck_in_ideal] (it proves [in_ideal_qi gens f]); [toy_accepted] and [toy_in_ideal] (i x^2 + x lies in the
    ideal of x, with cofactor 1 + i x) and [toy_rejected] (the conjugate target - i x^2 + x with the same cofactor
    is refused). *)

From Stdlib Require Import ZArith Lia List Bool PeanoNat NArith.
Require Import HilbertCellCertificate K2CofactorCertificate K2CofactorFactored.
Import ListNotations.
Open Scope Z_scope.

(** * Gaussian polynomials *)

Definition gpoly : Type := (poly * poly)%type.

Definition gnil : gpoly := ([], []).

Definition gadd (f g : gpoly) : gpoly := (padd (fst f) (fst g), padd (snd f) (snd g)).

Definition gneg (f : gpoly) : gpoly := (pneg (fst f), pneg (snd f)).

Definition gsub (f g : gpoly) : gpoly := gadd f (gneg g).

Definition gmul (f g : gpoly) : gpoly :=
  (padd (pmul (fst f) (fst g)) (pneg (pmul (snd f) (snd g))),
   padd (pmul (fst f) (snd g)) (pmul (snd f) (fst g))).

Definition pscale (a : Z) (f : poly) : poly := map (fun t => (fst t, a * snd t)) f.

Definition gscale (c : Z * Z) (f : gpoly) : gpoly :=
  (padd (pscale (fst c) (fst f)) (pneg (pscale (snd c) (snd f))),
   padd (pscale (fst c) (snd f)) (pscale (snd c) (fst f))).

Definition gscale_z (a : Z) (f : gpoly) : gpoly := (pscale a (fst f), pscale a (snd f)).

Definition gvar (n k : nat) : gpoly := (var n k, []).

Definition gone (n : nat) : gpoly := (one_poly n, []).

Fixpoint gcombo (cs gs : list gpoly) : gpoly :=
  match cs, gs with
  | c :: cs', g :: gs' => gadd (gmul c g) (gcombo cs' gs')
  | _, _ => gnil
  end.

Definition gzero (f : gpoly) : Prop := forall m, pcoef (fst f) m = 0 /\ pcoef (snd f) m = 0.

Definition in_ideal_qi (gens : list gpoly) (f : gpoly) : Prop :=
  exists cofs, length cofs = length gens /\ gzero (gsub f (gcombo cofs gens)).

(** The 4-Pfaffian of the entries e a b with a < b of a skew matrix, on the rows and columns a < b < c < d. *)
Definition gpf4 (e : nat -> nat -> gpoly) (q : nat * nat * nat * nat) : gpoly :=
  let '(a, b, c, d) := q in
  gadd (gsub (gmul (e a b) (e c d)) (gmul (e a c) (e b d))) (gmul (e a d) (e b c)).

Lemma gcombo_re cs : forall gs m,
  pcoef (fst (gcombo cs gs)) m =
  pcoef (combo (map fst cs) (map fst gs)) m - pcoef (combo (map snd cs) (map snd gs)) m.
Proof.
  induction cs as [|c cs IH]; intros [|g gs] m; cbn [gcombo combo map fst snd gnil gadd gmul];
    rewrite ?pcoef_nil; try reflexivity.
  unfold padd. rewrite !pcoef_app, pcoef_pneg, IH. ring.
Qed.

Lemma gcombo_im cs : forall gs m,
  pcoef (snd (gcombo cs gs)) m =
  pcoef (combo (map fst cs) (map snd gs)) m + pcoef (combo (map snd cs) (map fst gs)) m.
Proof.
  induction cs as [|c cs IH]; intros [|g gs] m; cbn [gcombo combo map fst snd gnil gadd gmul];
    rewrite ?pcoef_nil; try reflexivity.
  unfold padd. rewrite !pcoef_app, IH. ring.
Qed.

(** * The checker and its soundness *)

Definition qtrie_re (f : gpoly) (cofs gens : list gpoly) : tr :=
  tcombo 1 (tcombo (-1) (tinsp TL (fst f)) (map fst cofs) (map fst gens)) (map snd cofs) (map snd gens).

Definition qtrie_im (f : gpoly) (cofs gens : list gpoly) : tr :=
  tcombo (-1) (tcombo (-1) (tinsp TL (snd f)) (map fst cofs) (map snd gens)) (map snd cofs) (map fst gens).

Definition qcheck (f : gpoly) (cofs gens : list gpoly) : bool :=
  Nat.eqb (length cofs) (length gens) && tall 0 (qtrie_re f cofs gens) && tall 0 (qtrie_im f cofs gens).

Lemma tall0_get t : tall 0 t = true -> forall k, tget t k = 0.
Proof. intros H k. pose proof (tall_sound 0 t H k) as E. rewrite Z.mod_0_r in E. exact E. Qed.

Theorem qcheck_sound f cofs gens :
  qcheck f cofs gens = true -> length cofs = length gens /\ gzero (gsub f (gcombo cofs gens)).
Proof.
  unfold qcheck. intros H. apply andb_true_iff in H as [H Him]. apply andb_true_iff in H as [Hl Hre].
  split; [apply Nat.eqb_eq; exact Hl|].
  intros m. unfold gsub, gadd, gneg. cbn [fst snd]. unfold padd.
  rewrite !pcoef_app, !pcoef_pneg, gcombo_re, gcombo_im.
  pose proof (tall0_get _ Hre (enc m)) as Er. pose proof (tall0_get _ Him (enc m)) as Ei.
  unfold qtrie_re, qtrie_im in Er, Ei. rewrite !tcombo_get, tinsp_get in Er, Ei.
  change (tget TL (enc m)) with 0 in Er. change (tget TL (enc m)) with 0 in Ei.
  split; lia.
Qed.

Theorem qcheck_in_ideal f cofs gens : qcheck f cofs gens = true -> in_ideal_qi gens f.
Proof. intros H. exists cofs. exact (qcheck_sound _ _ _ H). Qed.

(** * The certificate data reader *)

Fixpoint qmono (n : nat) (w : N) : mono :=
  match n with
  | O => []
  | S n' => N.to_nat (N.land w 255) :: qmono n' (N.shiftr w 8)
  end.

Definition qpart_re (n : nat) (t : N * Z * Z) : poly :=
  let '(w, a, _) := t in if Z.eqb a 0 then [] else [(qmono n w, a)].

Definition qpart_im (n : nat) (t : N * Z * Z) : poly :=
  let '(w, _, b) := t in if Z.eqb b 0 then [] else [(qmono n w, b)].

Definition qpoly (n : nat) (ts : list (N * Z * Z)) : gpoly :=
  (flat_map (qpart_re n) ts, flat_map (qpart_im n) ts).

Definition qdense (n ng : nat) (sp : list (nat * list (N * Z * Z))) : list gpoly :=
  map (fun j => qpoly n (flat_map (fun e => if Nat.eqb (fst e) j then snd e else []) sp)) (seq 0 ng).

(** * A one-variable example *)

Definition toy_gens : list gpoly := [gvar 1 0].
Definition toy_f : gpoly := qpoly 1 [(1%N, 1, 0); (2%N, 0, 1)].
Definition toy_cofs : list gpoly := qdense 1 1 [(0%nat, [(0%N, 1, 0); (1%N, 0, 1)])].

Lemma toy_accepted : qcheck toy_f toy_cofs toy_gens = true.
Proof. vm_compute. reflexivity. Qed.

Theorem toy_in_ideal : in_ideal_qi toy_gens toy_f.
Proof. exact (qcheck_in_ideal _ _ _ toy_accepted). Qed.

Lemma toy_rejected : qcheck (qpoly 1 [(1%N, 1, 0); (2%N, 0, -1)]) toy_cofs toy_gens = false.
Proof. vm_compute. reflexivity. Qed.

Print Assumptions qcheck_in_ideal.
Print Assumptions toy_in_ideal.
