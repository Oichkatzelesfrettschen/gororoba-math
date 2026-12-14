(** The real derivation basis from level four onward. In
    lean/GororobaMath/CayleyDickson/RealDerivationSpan.lean,
    basis_fourteen and spanning_from_four transport a basis along
    extendFromFour. Here the integral table supplies the base family.
    Read k + 4 as 4 + k and bounded indices as Fin 14.

    Project the first component of F(x,0). This projection already
    satisfies Leibniz because both discarded cross products contain
    zero. A derivation in its kernel vanishes by the two shift laws.
    Thus agreement after projection suffices to lift an expansion. *)

From Stdlib Require Import Reals Lra Lia PeanoNat Ring Btauto.
Require Import CdTowerIntegralDerivations CdTowerDomain CdTowerCrossRows CdTowerAssociatorWitness CdTowerTwoTermRecursion CdTowerAssociatorSpace.
Import CrossRows Sh Sh.A.NB.MB.BB TwoTermRecursion.
Import RealLifts.I.LS.BC.SB RealLifts.I.LS.BC.TB.

Module RealSpan.

Definition law k (F : cd k -> cd k) :=
  linear k F /\ forall x y, F (mul k x y) = add k (mul k (F x) y) (mul k x (F y)).

Definition read k (F : cd (S k) -> cd (S k)) (x : cd k) := fst (F (x, zero k)).

Ltac coordinates :=
  apply ext; intros w Hw; repeat first [rewrite coord_add | rewrite coord_scale | rewrite coord_zero];
  unfold RDomain.t, RDomain.add, RDomain.mul, RDomain.zero, RDomain.opp, RDomain.one; ring.

Lemma read_law k F : law (S k) F -> law k (read k F).
Proof.
  intros [[A M] P]. unfold read. split.
  - split.
    + intros x y.
      assert (H : add k (zero k) (zero k) = zero k) by coordinates.
      pose proof (A (x,zero k) (y,zero k)) as E. cbn [add fst snd] in E.
      now rewrite H in E; rewrite E.
    + intros r x. pose proof (M r (x,zero k)) as E. cbn [scale fst snd] in E.
      now rewrite scale_zero in E; rewrite E.
  - intros x y. pose proof (P (x,zero k) (y,zero k)) as E.
    rewrite embed_mul in E. rewrite E. cbn [add mul fst snd].
    rewrite conj_zero, !mul_zero_l, !mul_zero_r, !scale_zero.
    coordinates.
Qed.

Lemma combine k F G r : law k F -> law k G ->
  law k (fun x => add k (F x) (scale k r (G x))).
Proof.
  intros [[A B] C] [[U V] W]. split.
  - split; intros; [rewrite A, U | rewrite B, V]; coordinates.
  - intros x y. rewrite C, W, mul_add_l, mul_add_r, mul_scale_l, mul_scale_r. coordinates.
Qed.

Lemma vanishes k (hk : 3 <= k) F (L : law (S k) F)
    (H : forall x, read k F x = zero k) : forall x, F x = zero (S k).
Proof.
  destruct L as [A P]. pose proof (proj1 (leibniz_iff (S k) F A) P) as E.
  assert (Z : forall q i, q < 2 ^ (S k) -> i < 2 ^ (S k) -> entry (S k) F q i = 0%R).
  { intros q i Hq Hi. destruct (AssociatorWitness.parts k q Hq) as [[|] [p [Hp ->]]].
    - exact (cross_zero k p hk Hp F E i Hi).
    - apply (same_half_zero k p hk Hp F E); [|exact Hi].
      intros j Hj. unfold entry. rewrite basis_low by assumption.
      change (coord (S k) (F (basis k j,zero k)) (Nat.lxor j p) = 0%R).
      cbn [coord]. rewrite (proj2 (Nat.ltb_lt _ _) (CdTowerBasisSign.lxor_lt k j p Hj Hp)).
      unfold read in H. rewrite H, coord_zero. reflexivity. }
  apply (linear_ext (S k) F (fun _ => zero (S k)) A).
  - split; intros; coordinates.
  - intros i Hi. apply ext. intros w Hw. rewrite coord_zero.
    specialize (Z _ i (CdTowerBasisSign.lxor_lt _ _ _ Hi Hw) Hi).
    unfold entry in Z. replace (Nat.lxor i (Nat.lxor i w)) with w in Z by xbits. exact Z.
Qed.

Theorem read_injective k (hk : 3 <= k) F G (LF : law (S k) F) (LG : law (S k) G)
    (H : forall x, read k F x = read k G x) : forall x, F x = G x.
Proof.
  pose proof (combine _ F G (-1)%R LF LG) as L.
  assert (Z : forall x, read k (fun t => add (S k) (F t) (scale (S k) (-1)%R (G t))) x = zero k).
  { intro x. unfold read in *. cbn [add scale fst snd]. rewrite H. coordinates. }
  intro x. pose proof (vanishes k hk _ L Z x) as E.
  apply ext. intros i Hi.
  pose proof (f_equal (fun t => coord (S k) t i) E) as T.
  cbv beta in T. rewrite coord_add, coord_scale, coord_zero in T.
  unfold RDomain.add, RDomain.mul, RDomain.zero in T. lra.
Qed.

Lemma sum_law k n (a : nat -> R) (f : nat -> cd k -> cd k)
    (L : forall i, i < n -> law k (f i)) :
  law k (fun x => tsum k n (fun i => scale k (a i) (f i x))).
Proof.
  induction n as [|n IH].
  - cbn [tsum]. split.
    + split; intros; coordinates.
    + intros. rewrite mul_zero_l, mul_zero_r. coordinates.
  - exact (combine _ _ _ (a n) (IH (fun i Hi => L i (ltac:(lia)))) (L n (ltac:(lia)))).
Qed.

Lemma read_sum k n (a : nat -> R) (f : nat -> cd (S k) -> cd (S k)) x :
  read k (fun t => tsum (S k) n (fun i => scale (S k) (a i) (f i t))) x =
  tsum k n (fun i => scale k (a i) (read k (f i) x)).
Proof.
  unfold read. induction n as [|n IH]; [reflexivity |].
  cbn [tsum]. apply (f_equal2 (add k)); [exact IH | reflexivity].
Qed.

Definition expansion k (a : nat -> R) (x : cd (k+4)) :=
  tsum (k+4) 14 (fun i => scale (k+4) (a i) (RealLifts.column k i x)).

Lemma expansion_law k a : law (k+4) (expansion k a).
Proof.
  unfold expansion. apply (sum_law _ _ a (RealLifts.column k)).
  intros i Hi. destruct (RealLifts.column_laws k i Hi) as [A [_ B]].
  exact (conj A B).
Qed.

Lemma expansion_read k a x :
  read (k+4) (expansion (S k) a) x = expansion k a x.
Proof.
  unfold expansion. rewrite (read_sum _ 14 a (RealLifts.column (S k))). reflexivity.
Qed.

(** Apply the integral splitting certificate inside the very same
    functor instance as the lifted columns. Only the scalar six
    needs conversion to a real number. *)
Lemma certified : RealLifts.I.basis_certificate.
Proof.
  apply RealLifts.I.basis_of_regular. intros y H.
  change ((RealLifts.I.H.h 6%Z * y)%R = 0%R) in H.
  change (y = 0%R).
  assert (E : RealLifts.I.H.h 6%Z = 6%R) by (vm_compute; ring).
  rewrite E in H. lra.
Qed.

Theorem spanning k : forall F, law (k+4) F -> exists a, forall x, F x = expansion k a x.
Proof.
  induction k as [|k IH]; intros F L.
  - destruct ((proj2 (proj2 certified)) F (proj1 L) (proj2 L)) as [c H].
    exists c. intro x. unfold expansion. exact (H x).
  - destruct (IH _ (read_law (k+4) F L)) as [a H].
    exists a. apply (read_injective (k+4) (ltac:(lia)) _ _ L (expansion_law (S k) a)).
    intro x. rewrite expansion_read. apply H.
Qed.

Theorem basis_fourteen k :
  (forall t, t < 14 -> law (k+4) (RealLifts.column k t)) /\
  (forall a, (forall x, expansion k a x = zero (k+4)) -> forall t, t < 14 -> a t = 0%R) /\
  (forall F, law (k+4) F -> exists a, forall x, F x = expansion k a x).
Proof.
  split.
  - intros t Ht. destruct (RealLifts.column_laws k t Ht) as [A [_ B]]. exact (conj A B).
  - exact (conj (RealLifts.independent k) (spanning k)).
Qed.

End RealSpan.
