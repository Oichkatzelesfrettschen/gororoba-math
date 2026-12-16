(** The Radon-Hurwitz number in every positive dimension.
    The binary expansion supplies the odd part. The existing power-of-two
    theorem then handles every period, including dimension one. *)
From Stdlib Require Import Arith Lia.
From Stdlib Require BinPos BinNat Pnat Nnat.
Import BinNums.
From OpenGororoba Require Import BaezNormedDivAlgebra.

Fixpoint trailing (p : positive) : nat :=
  match p with
  | xO q => S (trailing q)
  | _ => 0
  end.

Definition twos (n : nat) : nat :=
  match BinNat.N.of_nat n with
  | N0 => 0
  | Npos p => trailing p
  end.

Definition radon (n : nat) := rho_pow2 (twos n).

Lemma binary_part p :
  exists a, BinPos.Pos.to_nat p = 2 ^ trailing p * (2*a+1).
Proof.
  induction p as [p _|p [a ha]|].
  - exists (BinPos.Pos.to_nat p). rewrite Pnat.Pos2Nat.inj_xI. cbn [trailing Nat.pow]. lia.
  - exists a. rewrite Pnat.Pos2Nat.inj_xO, ha. cbn [trailing].
    rewrite Nat.pow_succ_r by lia. ring.
  - exists 0. reflexivity.
Qed.

Theorem odd_part n : 0 < n -> exists a, n = 2 ^ twos n * (2*a+1).
Proof.
  intro hn. unfold twos. pose proof (Nnat.Nat2N.id n) as e.
  destruct (BinNat.N.of_nat n) as [|p].
  - change (0 = n) in e. lia.
  - rewrite <- e. exact (binary_part p).
Qed.

Lemma unique_part b c a d :
  2^b * (2*a+1) = 2^c * (2*d+1) -> b = c.
Proof.
  revert c. induction b as [|b ih]; intros [|c] e; cbn [Nat.pow] in e; try lia.
  f_equal. apply ih. lia.
Qed.

Theorem twos_of_part n b a : n = 2^b * (2*a+1) -> twos n = b.
Proof.
  intro h. assert (p : 2^b <> 0) by (apply Nat.pow_nonzero; lia).
  destruct (odd_part n ltac:(nia)) as [d e].
  apply (unique_part _ _ d a). now rewrite <- e.
Qed.

Theorem radon_odd_multiple n a : 0 < n -> radon ((2*a+1)*n) = radon n.
Proof.
  intro hn. destruct (odd_part n hn) as [d e].
  unfold radon. rewrite (twos_of_part ((2*a+1)*n) (twos n) (2*a*d+a+d)).
  - reflexivity.
  - rewrite e at 1. ring.
Qed.

Theorem radon_period n : 0 < n -> radon (16*n) = radon n + 8.
Proof.
  intro hn. destruct (odd_part n hn) as [d e].
  unfold radon. rewrite (twos_of_part (16*n) (twos n+4) d).
  - apply bott_periodicity_rho.
  - rewrite Nat.pow_add_r. rewrite e at 1. replace (2^4) with 16 by reflexivity. ring.
Qed.

Theorem radon_dimensions n : 0 < n ->
  (n <= radon n <-> is_nda_dim n).
Proof.
  intro hn. split.
  - destruct (odd_part n hn) as [a e]. unfold radon. intro h.
    assert (p : 2^twos n <> 0) by (apply Nat.pow_nonzero; lia).
    assert (s : twos n <= 3).
    { destruct (Nat.lt_ge_cases (twos n) 4) as [l|g]; [lia|].
      pose proof (rho_strictly_below_exp_ge4 _ g). nia. }
    pose proof (proj2 (composition_iff_le3 _) s) as eq.
    unfold is_composition_exp in eq. exists (twos n). split; [exact s|nia].
  - intros [k [s e]]. unfold radon.
    rewrite (twos_of_part n k 0) by lia.
    pose proof (proj2 (composition_iff_le3 _) s) as eq.
    unfold is_composition_exp in eq. lia.
Qed.

Lemma index_factor n p q r : 0 < n -> Nat.Odd p ->
  Nat.divide (2*n) (q*r) -> p*n < q*r ->
  exists k, q*r-p*n = (2*k+1)*n.
Proof.
  intros hn [a ha] [s hs] h.
  assert (e : q*r = (2*s)*n) by (rewrite hs; ring).
  assert (l : p < 2*s) by nia.
  rewrite e, <- Nat.mul_sub_distr_r.
  replace (2*s-p) with (2*(s-a-1)+1) by lia.
  exists (s-a-1). reflexivity.
Qed.

Theorem adams_index n p q r : 0 < n -> Nat.Odd p ->
  Nat.divide (2*n) (q*r) -> p*n < q*r ->
  radon (q*r-p*n) = radon n.
Proof.
  intros hn o d l. destruct (index_factor n p q r hn o d l) as [k e].
  rewrite e. now apply radon_odd_multiple.
Qed.

Example radon_controls :
  radon 0 = 1 /\ radon 1 = 1 /\ radon 48 = 9 /\ radon 256 = 17.
Proof. repeat split. Qed.

(** For every positive period, explicit choices meet the size,
    parity and divisibility conditions of Adams (1962), section 9. *)
Theorem adams_indices n r : 0 < n -> 0 < r ->
  exists p q, Nat.Odd p /\ 2*(radon n+1) <= p*n /\
    Nat.divide (2*n) (q*r) /\ p*n+radon n+3 <= q*r /\
    radon (q*r-p*n) = radon n /\
    exists a, q*r-p*n = 2^twos n * (2*a+1).
Proof.
  intros hn hr. set (p := 2*(radon n+1)+1).
  set (b := p*n+radon n+3). set (q := 2*n*b).
  assert (o : Nat.Odd p) by (exists (radon n+1); reflexivity).
  assert (d : Nat.divide (2*n) (q*r)) by (exists (b*r); unfold q; ring).
  assert (l : b <= q*r).
  { unfold q. assert (b <= 2*n*b) by nia. nia. }
  exists p, q. split; [exact o|]. split; [unfold p; nia|].
  split; [exact d|]. split; [exact l|].
  assert (lt : p*n < q*r) by (unfold b in l; lia).
  split; [exact (adams_index n p q r hn o d lt)|].
  destruct (index_factor n p q r hn o d lt) as [k eq].
  destruct (odd_part n hn) as [a ha].
  exists (2*k*a+k+a). rewrite eq. rewrite ha at 1. ring.
Qed.


(** Adams (1962), Lemma 8.1. At the first even exponent the residue
    is 9 modulo 16. Each further squaring adds exactly one factor of two. *)
From Stdlib Require BinInt ZArithRing.
Import ZArithRing.
Module Adams.
Module Z := BinInt.Z.
Local Number Notation Z Z.of_num_int Z.to_num_int : Z_scope.
Local Infix "+" := Z.add : Z_scope.
Local Infix "*" := Z.mul : Z_scope.
Local Infix "^" := Z.pow : Z_scope.
Local Infix "<=" := Z.le : Z_scope.
Local Infix "-" := Z.sub : Z_scope.
Local Open Scope Z_scope.

Theorem adams_factor (a f : nat) :
  exists z : Z, 3 ^ ((2*Z.of_nat a+1)*2^(Z.of_nat f+1)) =
    1 + 2^(Z.of_nat f+3)*(2*z+1).
Proof.
  induction f as [|f [z hz]].
  - induction a as [|a [z hz]].
    + exists 0. reflexivity.
    + exists (81*z+45).
      replace ((2*Z.of_nat (S a)+1)*2^(Z.of_nat 0+1))
        with ((2*Z.of_nat a+1)*2^(Z.of_nat 0+1)+4) by
          (change ((2*Z.of_nat a+1)*2+4 = (2*Z.of_nat (S a)+1)*2); lia).
      rewrite Z.pow_add_r by (try change (0 <= (2*Z.of_nat a+1)*2); lia). rewrite hz.
      replace (3^4) with 81 by reflexivity.
      replace (2^(Z.of_nat 0+3)) with 8 by reflexivity. ring.
  - exists (z + 2^(Z.of_nat f+1)*(2*z+1)^2).
    replace (Z.of_nat (S f)+1) with (Z.succ (Z.of_nat f+1)) by lia.
    rewrite Z.pow_succ_r by lia.
    replace ((2*Z.of_nat a+1)*(2*2^(Z.of_nat f+1)))
      with ((2*Z.of_nat a+1)*2^(Z.of_nat f+1)+(2*Z.of_nat a+1)*2^(Z.of_nat f+1)) by ring.
    assert (p : 0 <= (2*Z.of_nat a+1)*2^(Z.of_nat f+1))
      by (apply Z.mul_nonneg_nonneg; [lia|apply Z.pow_nonneg; lia]).
    rewrite Z.pow_add_r by exact p.
    rewrite hz.
    replace (Z.of_nat (S f)+3) with ((Z.of_nat f+1)+3) by lia.
    replace (Z.of_nat f+3) with ((Z.of_nat f+1)+2) by lia.
    rewrite (Z.pow_add_r 2 _ 2), (Z.pow_add_r 2 _ 3) by lia. ring.
Qed.

(** The odd multiplier includes negative choices of the lift coefficient.
    The topological operation must still supply the divisibility. *)
Theorem obstruction (a f : nat) (k : Z) :
  ~ Z.divide (2^(Z.of_nat f+4))
      ((2*k-1)*(3^((2*Z.of_nat a+1)*2^(Z.of_nat f+1))-1)).
Proof.
  destruct (adams_factor a f) as [z hz].
  intros [t ht]. rewrite hz in ht.
  replace (Z.of_nat f+4) with (Z.succ (Z.of_nat f+3)) in ht by lia.
  rewrite Z.pow_succ_r in ht by lia.
  assert (e : (2*k-1)*(2*z+1) = 2*t).
  { apply (Z.mul_reg_l _ _ (2^(Z.of_nat f+3))).
    - apply Z.pow_nonzero; lia.
    - transitivity ((2*k-1)*(1+2^(Z.of_nat f+3)*(2*z+1)-1)).
      + ring.
      + rewrite ht. ring. }
  lia.
Qed.

(** If 2*h = c-1, then the coefficient remaining after cancellation
    in the operation identity is c*k-h-k. *)
Theorem coefficient (a f : nat) (k h : Z) :
  let c := 3^((2*Z.of_nat a+1)*2^(Z.of_nat f+1)) in
  2*h = c-1 -> ~ Z.divide (2^(Z.of_nat f+3)) (c*k-h-k).
Proof.
  intros c he [t ht]. apply (obstruction a f k).
  exists t. fold c.
  replace (Z.of_nat f+4) with (Z.succ (Z.of_nat f+3)) by lia.
  rewrite Z.pow_succ_r by lia.
  replace ((2*k-1)*(c-1)) with (2*(c*k-h-k)) by
    (replace (2*(c*k-h-k)) with (2*k*(c-1)-2*h) by ring; rewrite he; ring).
  rewrite ht. ring.
Qed.

Example divisor_boundary : Z.divide 8 ((2*0-1)*(3^((2*0+1)*2^(0+1))-1)).
Proof. exists (0-1). reflexivity. Qed.
Example coefficient_boundary :
  Z.divide 4 (0-4) /\ ~ Z.divide 8 (0-4).
Proof.
  split.
  - exists (0-1). reflexivity.
  - exact (coefficient 0 0 0 4 eq_refl).
Qed.

(** For dimensions divisible by four, feed the actual half-index into
    the obstruction. The paper uses the positive parameter f+1. *)
Theorem at_index (n r f : nat) (hn : (0 < n)%nat) (hr : (0 < r)%nat)
    (hf : twos n = (f+2)%nat) :
  exists p q : nat, Nat.Odd p /\ (2*(radon n+1) <= p*n)%nat /\
    Nat.divide (2*n) (q*r) /\ (p*n+radon n+3 <= q*r)%nat /\
    radon (q*r-p*n) = radon n /\
    forall k h : Z, let c := 3^Z.of_nat ((q*r-p*n)/2) in
      2*h = c-1 -> ~ Z.divide (2^(Z.of_nat f+3)) (c*k-h-k).
Proof.
  destruct (adams_indices n r hn hr) as [p [q [o [l [d [u [e [a ha]]]]]]]].
  exists p,q. split; [exact o|]. split; [exact l|]. split; [exact d|].
  split; [exact u|]. split; [exact e|].
  assert (half : ((q*r-p*n)/2 = (2*a+1)*2^(f+1))%nat).
  { rewrite ha, hf. replace (f+2)%nat with (S (f+1)) by lia.
    rewrite Nat.pow_succ_r by lia.
    replace (2*2^(f+1)*(2*a+1))%nat with ((2*a+1)*2^(f+1)*2)%nat by ring.
    apply Nat.div_mul. lia. }
  intros k h. rewrite half.
  rewrite !Znat.Nat2Z.inj_mul, Znat.Nat2Z.inj_pow, !Znat.Nat2Z.inj_add,
    Znat.Nat2Z.inj_mul.
  exact (coefficient a f k h).
Qed.
End Adams.
