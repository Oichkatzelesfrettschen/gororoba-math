(** A minimum separating family and a finite orthogonal basis give
    the same dimension. Each pivot splits off one perpendicular line. *)
From Stdlib Require Import Reals Lra Lia List.
Require Import CdTowerReal CdAnnihilatorSymmetryReal KernelTests FrameKernel.
Import ListNotations.
Open Scope R_scope.

Section Basis.
Variable k : nat.

Fixpoint expansion (l : list (cd k)) (x : cd k) : cd k :=
  match l with
  | [] => zero k
  | u :: r => add k (expansion r x) (scale k (dot k x u / dot k u u) u)
  end.

Definition orthogonal_basis (P : cd k -> Prop) (l : list (cd k)) :=
  linear k P /\ P (zero k) /\
  Forall (fun u => P u /\ u <> zero k) l /\
  ForallOrdPairs (fun u v => dot k u v = 0) l /\
  forall x, P x -> expansion l x = x.

Lemma unchanged l x y :
  (forall t, In t l -> dot k x t = dot k y t) -> expansion l x = expansion l y.
Proof.
  induction l as [|u l ih]; intro h; [reflexivity|].
  cbn [expansion]. rewrite ih, h; [reflexivity|now left|].
  intros t i. apply h. now right.
Qed.

Theorem separating_basis n : forall P : cd k -> Prop, P (zero k) -> linear k P -> rank_exact k P n ->
  exists l, orthogonal_basis P l /\ length l = n.
Proof.
  induction n as [|n ih]; intros P pz lin d.
  - destruct d as [[[|t ts] [h e]] _]; [|discriminate].
    exists nil. split; [|reflexivity]. split; [exact lin|]. split; [exact pz|]. split; [constructor|]. split; [constructor|].
    intros x p. symmetry. apply h; [assumption|intros t i; contradiction].
  - destruct (rank_positive k P n d) as [u [p ne]].
    pose proof (dot_self_pos _ _ ne) as pos.
    destruct (ih _ (conj pz (dot_zero_l k u)) (linear_cut k P u lin) (rank_cut k P n u u lin d p ltac:(lra)))
      as [l [[_ [_ [f [g h]]]] len]].
    exists (u::l). split; [|cbn [length]; now rewrite len].
    split; [exact lin|]. split; [exact pz|]. rewrite Forall_forall in f. split.
    + constructor; [auto|]. apply Forall_forall. intros t i. specialize (f t i). tauto.
    + split.
      * constructor; [|exact g]. apply Forall_forall. intros t i.
        rewrite dot_comm. exact (proj2 (proj1 (f t i))).
      * intros x px. set (c := dot k x u / dot k u u).
        set (y := add k x (scale k (-c) u)).
        assert (q : P y /\ dot k y u = 0).
        { split; [now apply lin|]. unfold y,c. rewrite dot_add_l,dot_scale_l. field. lra. }
        assert (e : expansion l x = expansion l y).
        { apply unchanged. intros t i. unfold y. rewrite dot_add_l,dot_scale_l,
            (dot_comm k u t), (proj2 (proj1 (f t i))). ring. }
        cbn [expansion]. rewrite e, (h _ q). unfold y,c. vec.
Qed.

Theorem basis_separating l : forall P, orthogonal_basis P l ->
    rank_exact k P (length l).
Proof.
  induction l as [|u l ih]; intros P [lin [pz [f [g h]]]].
  - split; [|intros; cbn; lia]. exists nil. split; [|reflexivity].
    intros x p _. symmetry. exact (h x p).
  - inversion f as [|? ? [pu ne] rest]; subst.
    inversion g as [|? ? ortho tail]; subst.
    pose proof (dot_self_pos _ _ ne) as pos.
    assert (d : rank_exact k (fun x => P x /\ dot k x u = 0) (length l)).
    { apply ih. split; [now apply linear_cut|]. split; [exact (conj pz (dot_zero_l k u))|]. split.
      - rewrite Forall_forall in rest,ortho |- *. intros t i.
        destruct (rest t i) as [p q]. split; [|assumption]. split; [assumption|].
        rewrite dot_comm. apply ortho. assumption.
      - split; [exact tail|]. intros x [p e].
        specialize (h x p). cbn [expansion] in h. rewrite e in h.
        replace (0 / dot k u u) with 0 in h by (field; lra).
        apply eq_trans with (add k (expansion l x) (scale k 0 u)); [vec|exact h]. }
    split.
    + destruct d as [[ts [j len]] _]. exists (u::ts).
      split; [|cbn [length]; now rewrite len].
      intros x p test. apply j; [split; [exact p|apply test; now left]|].
      intros t i. apply test. now right.
    + intros ts e. destruct (remove_test k P ts u u lin e pu ltac:(lra)) as [r [a b]].
      pose proof (proj2 d r a). cbn [length]. lia.
Qed.

End Basis.

Theorem nullity_basis k (a : cd k) n : nullity k a n <->
  exists l, orthogonal_basis k (fun x => mul k a x = zero k) l /\ length l = n.
Proof.
  split; [exact (separating_basis k n _ (mul_zero_r k a) (kernel_linear k a))|].
  intros [l [b <-]]. exact (basis_separating k l _ b).
Qed.
