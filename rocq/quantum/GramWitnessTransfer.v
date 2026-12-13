(** Exact integer transfer for a recursive quartic witness.
    State 16*p+s stores label parities p and the nonzero vertex mask s.
    The intended Gram expansion uses n+1 steps at dimension 8*2^n.
    The identification with the Gram expansion remains separate. *)
From Stdlib Require Import ZArith List Lia Ring.
Import ListNotations.
Open Scope Z_scope.

Definition bit (n i : Z) := Z.testbit n i.
Definition pack (a b c d : bool) :=
  Z.b2z a + 2*Z.b2z b + 4*Z.b2z c + 8*Z.b2z d.
Definition flip (s : Z) (p q : bool) (i j : Z) :=
  if bit s i then if bit s j then orb p q else andb p (negb q)
  else andb p q.
Definition edge (s r : Z) :=
  let a := bit r 0 in let b := bit r 1 in
  let c := bit r 2 in let u := bit r 3 in
  let d := xorb a (xorb b c) in let v := xorb u (xorb a b) in
  let labels := pack a b c d in
  let vertices := pack u v (xorb u a) (xorb u d) in
  let f := xorb (xorb (flip s a u 0 2) (flip s b v 1 2))
                (xorb (flip s c v 1 3) (flip s d u 0 3)) in
  let t := Z.land (s / 16) labels in
  let g := xorb (xorb (bit t 0) (bit t 1)) (xorb (bit t 2) (bit t 3)) in
  (Z.lor (Z.lxor s (16*labels)) vertices, if xorb f g then -1 else 1).
Definition vec := list (Z * Z).
Definition start : vec := [(12,1);(3,1);(15,2)].
Definition rows := map Z.of_nat (seq 0 16).
Definition advance (w : vec) : vec :=
  flat_map (fun sw => map (fun r =>
    let e := edge (fst sw) r in (fst e, snd sw * snd e)) rows) w.
Fixpoint eval (w : vec) (f : Z -> Z) :=
  match w with [] => 0 | (s,a)::l => a*f s + eval l f end.
Definition pull (f : Z -> Z) s := eval (advance [(s,1)]) f.
Lemma append_eval v w f : eval (v++w) f = eval v f + eval w f.
Proof. induction v as [|[s a] v ih]; simpl; [reflexivity|rewrite ih;ring]. Qed.
Lemma advance_eval w f : eval (advance w) f = eval w (pull f).
Proof.
  assert (scale : forall s a l,
    eval (map (fun r => (fst (edge s r), a * snd (edge s r))) l) f =
    a * eval (map (fun r => (fst (edge s r), 1 * snd (edge s r))) l) f).
  { intros s a l; induction l; cbn [map eval]; [ring|rewrite IHl;ring]. }
  induction w as [|[s a] w ih]; [reflexivity|].
  change (eval (map (fun r => (fst (edge s r), a * snd (edge s r))) rows ++ advance w) f = a * pull f s + eval w (pull f)).
  rewrite append_eval, ih. f_equal. exact (scale s a rows).
Qed.
Fixpoint insert (s a : Z) (w : vec) : vec :=
  match w with
  | [] => [(s,a)]
  | (t,b)::l => if s =? t then (s,a+b)::l else (t,b)::insert s a l
  end.
Lemma insert_eval s a w f : eval (insert s a w) f = a*f s + eval w f.
Proof.
  induction w as [|[t b] w ih]; [reflexivity|].
  cbn [insert]. destruct (s =? t) eqn:h; cbn [eval].
  - apply Z.eqb_eq in h; subst;ring.
  - rewrite ih;ring.
Qed.
Definition collect (w : vec) := fold_right (fun p => insert (fst p) (snd p)) [] w.
Lemma collect_eval w f : eval (collect w) f = eval w f.
Proof.
  induction w as [|[t b] w ih]; [reflexivity|].
  change (eval (insert t b (collect w)) f = b*f t + eval w f).
  rewrite insert_eval, ih;reflexivity.
Qed.
Definition mul (a:Z) (w:vec) := map (fun p => (fst p,a*snd p)) w.
Lemma mul_eval a w f : eval (mul a w) f = a*eval w f.
Proof. induction w as [|[s b] l ih]; unfold mul in *; cbn [map fst snd eval]; [ring|rewrite ih;ring]. Qed.
Definition X := collect (advance start).
Definition Y := collect (advance X).
Definition residual := collect (advance Y ++ mul (-20) Y ++ mul 64 X).
Lemma cancel : forallb (fun p => snd p =? 0) residual = true.
Proof. vm_compute. reflexivity. Qed.
Lemma zero_eval w f : forallb (fun p => snd p =? 0) w = true -> eval w f = 0.
Proof.
  induction w as [|[s a] w ih]; [reflexivity|].
  cbn [forallb snd]. destruct (a =? 0) eqn:ha; [|discriminate].
  apply Z.eqb_eq in ha. subst a. exact ih.
Qed.
Local Opaque X Y.
Lemma relation f : eval Y (pull f) = 20*eval Y f - 64*eval X f.
Proof.
  pose proof (zero_eval _ f cancel) as h.
  unfold residual in h.
  rewrite collect_eval, !append_eval, advance_eval, !mul_eval in h. lia.
Qed.
Local Transparent X Y.
Fixpoint test n : Z -> Z :=
  match n with O => fun s => if s <? 16 then 1 else 0
             | S k => pull (test k) end.
Definition raw n := eval X (test n).
Lemma recurrence n : raw (S (S n)) = 20*raw (S n)-64*raw n.
Proof.
  assert (step : forall k, raw (S k) = eval Y (test k)).
  { intro k. unfold raw, Y. rewrite collect_eval, advance_eval;reflexivity. }
  rewrite step, step. exact (relation (test n)).
Qed.
Theorem transfer_formula n :
  12 * raw n = 4 ^ (Z.of_nat n) * ((8 * 2 ^ (Z.of_nat n))^2 + 32).
Proof.
  assert (base : raw O = 8 /\ raw (S O) = 96) by (vm_compute;auto).
  enough (h : forall k, 12 * raw k = 64 * 16 ^ (Z.of_nat k) + 32 * 4 ^ (Z.of_nat k) /\
    12 * raw (S k) = 64 * 16 ^ (Z.of_nat (S k)) + 32 * 4 ^ (Z.of_nat (S k))).
  { rewrite (proj1 (h n)).
    replace (16 ^ Z.of_nat n) with (4 ^ Z.of_nat n * (2 ^ Z.of_nat n)^2).
    - ring.
    - rewrite <- Z.pow_mul_r by lia. rewrite (Z.mul_comm (Z.of_nat n) 2), Z.pow_mul_r by lia.
      rewrite <- Z.pow_mul_l. reflexivity. }
  intro k; induction k as [|k [h0 h1]].
  - rewrite (proj1 base), (proj2 base). split;reflexivity.
  - split; [exact h1|]. rewrite recurrence.
    rewrite Nat2Z.inj_succ, !Z.pow_succ_r by lia.
    rewrite Nat2Z.inj_succ, !Z.pow_succ_r in h1 |- * by lia. lia.
Qed.

Fixpoint run (n : nat) (w : vec) :=
  match n with O => w | S k => run k (advance w) end.

Lemma dual n w : eval (run n w) (test O) = eval w (test n).
Proof.
  induction n as [|n ih] in w |- *; [reflexivity|].
  cbn [run]. rewrite ih, advance_eval. reflexivity.
Qed.

Theorem run_formula n :
  12 * eval (run (S n) start) (test O) =
  4 ^ (Z.of_nat n) * ((8 * 2 ^ (Z.of_nat n))^2 + 32).
Proof.
  cbn [run]. rewrite dual. pose proof (transfer_formula n) as h.
  unfold raw, X in h. rewrite collect_eval in h. exact h.
Qed.
