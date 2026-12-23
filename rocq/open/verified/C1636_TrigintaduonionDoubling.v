(** * C-1636: the 32D Cayley-Dickson product through four Cariow sedenion schedules.

    Convention: the product of dimension 32 is [pathion_mul] of Pathion,
    (a,b)(c,d) = (ac - conj(d)*b, da + b*conj(c)) on pairs of sedenions,
    with coordinates 0 to 15 in the first half and 16 to 31 in the second.
    [R16], [r16_to_sed] and [r16_cariow2013_sedenion_mul] are those of
    C1636_Cariow2013SedenionSchedule; [instr], [program], [exec] and
    [cariow_program] (122 [IMul] instructions) are those of
    C1636_ScheduleProgramCount.

    [r32_cariow_mul] evaluates the four sedenion products ac, conj(d)*b,
    da and b*conj(c) by the Cariow schedule, in the operand order of
    [Trigintaduonion::mul_optimized] of gororoba-open
    (cd_kernel, cayley_dickson/trigintaduonion.rs).  [trig_program] is one
    straight-line program for that schedule.  Its registers 0 to 63 hold
    the two inputs before the first instruction; it conjugates d and c,
    holds four copies of [cariow_program] with their operands relocated to
    those registers, and subtracts and adds the four results.

    The module proves:
    - [r32_cariow_mul_eq]: [r32_cariow_mul] equals [pathion_mul];
    - [trig_program_correct]: the program returns the 32 coordinates of
      [r32_cariow_mul];
    - [trig_program_mul_count]: [mul_count trig_program = 488], read from
      the program text;
    - [C1636_trigintaduonion_cariow_product]: the program computes the
      32D Cayley-Dickson product with 488 multiplications of two variable
      quantities, against 32 * 32 = 1024 for the coordinate expansion;
    - [control_extra_multiply_count_32]: one appended [IMul] reports 489;
    - [control_swapped_operands_differ]: the schedule with conj(d)*b
      replaced by b*conj(d) differs from [pathion_mul].

    Scope.  The count is that of this program.  It is an upper bound for
    the 32D product and claims no minimality.  Scaling by a constant,
    addition and subtraction are not counted.  The module runs no Rust
    code; ci/compare_trigintaduonion_cariow.sh compares [r32_cariow_mul] and
    the count with the Rust function on the same operands. *)

From Stdlib Require Import List Reals Lia Lra Arith Bool.
From OpenGororoba Require Import Prelude CayleyDicksonAlgebra Sedenion
  OctonionNorm Pathion.
From OpenGororobaVerified Require Import C1636_Cariow2013SedenionSchedule
  C1636_ScheduleProductCount C1636_ScheduleProgramCount.
Import ListNotations.

Local Open Scope nat_scope.

(** ** The schedule. *)

(** Sedenion conjugation on coordinates: coordinate 0 stays. *)
Definition r16_conj (x : R16) : R16 :=
  r16_of_list
    (r16_0 x :: map (fun i => (- r16_nth x i)%R) (seq 1 15)).

Definition r16_add (x y : R16) : R16 :=
  r16_of_list (map (fun i => (r16_nth x i + r16_nth y i)%R) (seq 0 16)).

Definition r16_sub (x y : R16) : R16 :=
  r16_of_list (map (fun i => (r16_nth x i - r16_nth y i)%R) (seq 0 16)).

Record R32 := mkR32 { r32_lo : R16; r32_hi : R16 }.

Definition r32_to_pathion (x : R32) : CDPathion :=
  mkPathion (r16_to_sed (r32_lo x)) (r16_to_sed (r32_hi x)).

Definition r32_cariow_mul (x y : R32) : R32 :=
  let a := r32_lo x in
  let b := r32_hi x in
  let c := r32_lo y in
  let d := r32_hi y in
  mkR32
    (r16_sub (r16_cariow2013_sedenion_mul a c)
             (r16_cariow2013_sedenion_mul (r16_conj d) b))
    (r16_add (r16_cariow2013_sedenion_mul d a)
             (r16_cariow2013_sedenion_mul b (r16_conj c))).

Lemma r16_to_sed_conj :
  forall x, r16_to_sed (r16_conj x) = sed_conj (r16_to_sed x).
Proof. intros [x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15]. reflexivity. Qed.

Lemma r16_to_sed_add :
  forall x y, r16_to_sed (r16_add x y) = sed_add (r16_to_sed x) (r16_to_sed y).
Proof.
  intros [x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15]
         [y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15].
  reflexivity.
Qed.

Lemma r16_to_sed_sub :
  forall x y, r16_to_sed (r16_sub x y) = sed_sub (r16_to_sed x) (r16_to_sed y).
Proof.
  intros [x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15]
         [y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15].
  reflexivity.
Qed.

Theorem r32_cariow_mul_eq :
  forall x y : R32,
    r32_to_pathion (r32_cariow_mul x y) =
    pathion_mul (r32_to_pathion x) (r32_to_pathion y).
Proof.
  intros [a b] [c d].
  unfold r32_to_pathion, r32_cariow_mul, pathion_mul.
  cbn [r32_lo r32_hi pathion_lo pathion_hi].
  rewrite r16_to_sed_sub, r16_to_sed_add,
    !C1636_cariow2013_sedenion_mul_eq, !r16_to_sed_conj.
  reflexivity.
Qed.

(** ** Relocation of a sedenion program onto registers of a longer one. *)

(** The sixteen values that the registers xs hold. *)
Definition view (env : list R) (xs : list nat) : R16 :=
  r16_of_list (map (reg env) xs).

(** An [ILoadA] or [ILoadB] becomes the scaling by 1 of the register that
    holds the coordinate; every other operand moves up by off. *)
Definition reloc (off : nat) (xs ys : list nat) (i : instr) : instr :=
  match i with
  | ILoadA k => IScale 1%R (nth k xs 0)
  | ILoadB k => IScale 1%R (nth k ys 0)
  | IAdd r s => IAdd (off + r) (off + s)
  | ISub r s => ISub (off + r) (off + s)
  | IScale k r => IScale k (off + r)
  | IMul r s => IMul (off + r) (off + s)
  end.

Definition loads_in_range (i : instr) : bool :=
  match i with
  | ILoadA k | ILoadB k => Nat.ltb k 16
  | _ => true
  end.

Lemma r16_nth_of_list :
  forall l k, k < 16 -> r16_nth (r16_of_list l) k = nth k l 0%R.
Proof.
  intros l k Hk.
  do 16 (destruct k as [|k]; [reflexivity |]).
  lia.
Qed.

Lemma reg_view :
  forall env sub xs k,
    length xs = 16 -> Forall (fun r => r < length env) xs -> k < 16 ->
    reg (env ++ sub) (nth k xs 0) = r16_nth (view env xs) k.
Proof.
  intros env sub xs k Hlen Hall Hk.
  assert (Hr : nth k xs 0 < length env).
  { rewrite Forall_forall in Hall. apply Hall, nth_In. lia. }
  unfold view. rewrite r16_nth_of_list by exact Hk.
  rewrite (nth_indep (map (reg env) xs) 0%R (reg env 0))
    by (rewrite length_map; lia).
  rewrite map_nth. unfold reg. apply app_nth1. exact Hr.
Qed.

Lemma reg_shift :
  forall env sub r, reg (env ++ sub) (length env + r) = reg sub r.
Proof. intros. unfold reg. apply app_nth2_plus. Qed.

Lemma exec_reloc :
  forall (A B : R16) env xs ys,
    length xs = 16 -> length ys = 16 ->
    Forall (fun r => r < length env) xs ->
    Forall (fun r => r < length env) ys ->
    forall code sub,
      forallb loads_in_range code = true ->
      exec A B (map (reloc (length env) xs ys) code) (env ++ sub) =
      env ++ exec (view env xs) (view env ys) code sub.
Proof.
  intros A B env xs ys Hx Hy Ax Ay code.
  induction code as [|i code IH]; intros sub Hcode; [reflexivity |].
  cbn [forallb] in Hcode. apply andb_prop in Hcode as [Hi Hcode].
  cbn [map exec].
  assert (Hstep : step A B (env ++ sub) (reloc (length env) xs ys i) =
                  step (view env xs) (view env ys) sub i).
  { destruct i; cbn [reloc step]; rewrite ?reg_shift; try reflexivity;
      cbn [loads_in_range] in Hi; apply Nat.ltb_lt in Hi;
      rewrite reg_view by assumption;
      apply Rmult_1_l. }
  rewrite Hstep, <- app_assoc. apply IH. exact Hcode.
Qed.

Lemma exec_app :
  forall (A B : R16) l m env,
    exec A B (l ++ m) env = exec A B m (exec A B l env).
Proof.
  intros A B l. induction l as [|i l IH]; intros m env; [reflexivity |].
  cbn [app exec]. apply IH.
Qed.

Lemma exec_length :
  forall (A B : R16) code env,
    length (exec A B code env) = length env + length code.
Proof.
  intros A B code. induction code as [|i code IH]; intros env; cbn [exec length].
  - lia.
  - rewrite IH, length_app. cbn [length]. lia.
Qed.

Definition call (xs ys : list nat) (off : nat) : list instr :=
  map (reloc off xs ys) (prog_instrs cariow_program).

Definition call_outs (off : nat) : list nat :=
  map (Nat.add off) (prog_outs cariow_program).

Lemma cariow_program_loads :
  forallb loads_in_range (prog_instrs cariow_program) = true.
Proof. vm_compute. reflexivity. Qed.

(** The proofs below read [cariow_program] through its theorems; unfolding
    it at symbolic offsets does not terminate in practice. *)
Local Opaque cariow_program.

Lemma cariow_outs_in_range :
  forallb (fun r => Nat.ltb r (length (prog_instrs cariow_program)))
    (prog_outs cariow_program) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma call_outs_below :
  forall off,
    Forall (fun r => r < off + length (prog_instrs cariow_program))
      (call_outs off).
Proof.
  intros off. unfold call_outs. apply Forall_map, Forall_forall.
  intros k Hk. apply Nat.add_lt_mono_l, Nat.ltb_lt.
  exact (proj1 (forallb_forall _ _) cariow_outs_in_range k Hk).
Qed.

Lemma call_spec :
  forall (A B : R16) env xs ys off,
    length env = off ->
    length xs = 16 -> length ys = 16 ->
    Forall (fun r => r < off) xs -> Forall (fun r => r < off) ys ->
    exists sub,
      exec A B (call xs ys off) env = env ++ sub /\
      length sub = length (prog_instrs cariow_program) /\
      map (reg (env ++ sub)) (call_outs off) =
      r16_to_list (r16_cariow2013_sedenion_mul (view env xs) (view env ys)).
Proof.
  intros A B env xs ys off Hoff Hx Hy Ax Ay. subst off.
  exists (exec (view env xs) (view env ys) (prog_instrs cariow_program) []).
  split; [| split].
  - pose proof (exec_reloc A B env xs ys Hx Hy Ax Ay
      (prog_instrs cariow_program) [] cariow_program_loads) as H.
    rewrite app_nil_r in H. exact H.
  - apply exec_length.
  - rewrite <- cariow_program_correct. unfold call_outs, run.
    rewrite map_map. apply map_ext. intros r. apply reg_shift.
Qed.

(** ** Instructions that read earlier registers only. *)

Definition reads_below (n : nat) (i : instr) : bool :=
  match i with
  | ILoadA _ | ILoadB _ => true
  | IAdd r s | ISub r s | IMul r s => Nat.ltb r n && Nat.ltb s n
  | IScale _ r => Nat.ltb r n
  end.

Lemma step_below :
  forall (A B : R16) env sub i,
    reads_below (length env) i = true ->
    step A B (env ++ sub) i = step A B env i.
Proof.
  intros A B env sub i H.
  destruct i; cbn [reads_below step] in *; unfold reg;
    try (apply andb_prop in H as [H1 H2]; apply Nat.ltb_lt in H1, H2;
         rewrite !app_nth1 by assumption; reflexivity);
    try reflexivity.
  apply Nat.ltb_lt in H. rewrite app_nth1 by exact H. reflexivity.
Qed.

Lemma exec_flat :
  forall (A B : R16) env code sub,
    forallb (reads_below (length env)) code = true ->
    exec A B code (env ++ sub) = env ++ sub ++ map (step A B env) code.
Proof.
  intros A B env code.
  induction code as [|i code IH]; intros sub H.
  - cbn [exec map]. rewrite app_nil_r. reflexivity.
  - cbn [forallb] in H. apply andb_prop in H as [Hi H].
    cbn [exec map]. rewrite step_below by exact Hi.
    rewrite <- app_assoc, IH by exact H.
    rewrite <- app_assoc. reflexivity.
Qed.

Corollary exec_flat_closed :
  forall (A B : R16) env code,
    forallb (reads_below (length env)) code = true ->
    exec A B code env = env ++ map (step A B env) code.
Proof.
  intros A B env code H.
  transitivity (exec A B code (env ++ [])).
  - f_equal. symmetry. apply app_nil_r.
  - exact (exec_flat A B env code [] H).
Qed.

(** ** The 32D program. *)

(** Registers 0 to 15 hold a, 16 to 31 b, 32 to 47 c and 48 to 63 d. *)
Definition regs_a : list nat := seq 0 16.
Definition regs_b : list nat := seq 16 16.
Definition regs_c : list nat := seq 32 16.
Definition regs_d : list nat := seq 48 16.

Definition conj_instrs (xs : list nat) : list instr :=
  map (fun i => IScale (if Nat.eqb i 0 then 1 else -1)%R (nth i xs 0))
      (seq 0 16).

Definition call_length : nat := length (prog_instrs cariow_program).

(** Offsets of the four calls and of the final combination. *)
Definition off1 : nat := 96.
Definition off2 : nat := off1 + call_length.
Definition off3 : nat := off2 + call_length.
Definition off4 : nat := off3 + call_length.
Definition off5 : nat := off4 + call_length.

Definition combine_instrs : list instr :=
  map (fun i => ISub (nth i (call_outs off1) 0) (nth i (call_outs off2) 0))
      (seq 0 16) ++
  map (fun i => IAdd (nth i (call_outs off3) 0) (nth i (call_outs off4) 0))
      (seq 0 16).

Definition trig_program : program :=
  mkProgram
    (conj_instrs regs_d ++ conj_instrs regs_c ++
     call regs_a regs_c off1 ++
     call (seq 64 16) regs_b off2 ++
     call regs_d regs_a off3 ++
     call regs_b (seq 80 16) off4 ++
     combine_instrs)
    (seq off5 32).

Definition r32_to_list (x : R32) : list R :=
  r16_to_list (r32_lo x) ++ r16_to_list (r32_hi x).

Definition r32_of_list (l : list R) : R32 :=
  mkR32 (r16_of_list (firstn 16 l)) (r16_of_list (skipn 16 l)).

Lemma r32_of_list_to_list : forall x, r32_of_list (r32_to_list x) = x.
Proof.
  intros [[a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15]
          [b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15]].
  reflexivity.
Qed.

(** The inputs are the initial registers; the program holds no load, so the
    two sedenion arguments of [exec] are never read. *)
Definition run32 (p : program) (x y : R32) : list R :=
  map (reg (exec (r32_lo x) (r32_hi x) (prog_instrs p)
                 (r32_to_list x ++ r32_to_list y)))
      (prog_outs p).

Theorem trig_program_mul_count : mul_count trig_program = 488.
Proof. vm_compute. reflexivity. Qed.

Theorem trig_program_correct :
  forall x y : R32,
    run32 trig_program x y = r32_to_list (r32_cariow_mul x y).
Proof.
  intros [a b] [c d].
  unfold run32, trig_program. cbn [prog_instrs prog_outs r32_lo r32_hi].
  set (e0 := r32_to_list (mkR32 a b) ++ r32_to_list (mkR32 c d)).
  assert (L0 : length e0 = 64) by reflexivity.
  rewrite !exec_app.
  (* conj(d) in registers 64 to 79, conj(c) in 80 to 95 *)
  assert (Ed : exec a b (conj_instrs regs_d) e0 =
               e0 ++ map (step a b e0) (conj_instrs regs_d)).
  { apply exec_flat_closed. reflexivity. }
  rewrite Ed. set (e1 := e0 ++ map (step a b e0) (conj_instrs regs_d)).
  assert (Ec : exec a b (conj_instrs regs_c) e1 =
               e1 ++ map (step a b e1) (conj_instrs regs_c)).
  { apply exec_flat_closed. reflexivity. }
  rewrite Ec. set (e2 := e1 ++ map (step a b e1) (conj_instrs regs_c)).
  assert (L2 : length e2 = off1) by reflexivity.
  (* the operands that the four calls read *)
  assert (Va : view e2 regs_a = a) by (destruct a; reflexivity).
  assert (Vb : view e2 regs_b = b) by (destruct b; reflexivity).
  assert (Vc : view e2 regs_c = c) by (destruct c; reflexivity).
  assert (Vd : view e2 regs_d = d) by (destruct d; reflexivity).
  assert (Vcd : view e2 (seq 64 16) = r16_conj d).
  { destruct d as [d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15].
    cbv -[Rmult Ropp IZR]. repeat match goal with
      | |- context [(-1 * ?t)%R] => replace (-1 * t)%R with (- t)%R by ring
      end.
    rewrite !Rmult_1_l. reflexivity. }
  assert (Vcc : view e2 (seq 80 16) = r16_conj c).
  { destruct c as [c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15].
    cbv -[Rmult Ropp IZR]. repeat match goal with
      | |- context [(-1 * ?t)%R] => replace (-1 * t)%R with (- t)%R by ring
      end.
    rewrite !Rmult_1_l. reflexivity. }
  (* a later state agrees with e2 on the registers below off1 *)
  assert (Vext : forall sub xs, forallb (fun r => Nat.ltb r off1) xs = true ->
                   view (e2 ++ sub) xs = view e2 xs).
  { intros sub xs H. unfold view. f_equal. apply map_ext_in. intros r Hr.
    unfold reg. apply app_nth1. rewrite L2.
    apply Nat.ltb_lt. exact (proj1 (forallb_forall _ _) H r Hr). }
  assert (Below : forall off xs, off1 <= off ->
                    forallb (fun r => Nat.ltb r off1) xs = true ->
                    Forall (fun r => r < off) xs).
  { intros off xs Hoff H. apply Forall_forall. intros r Hr.
    pose proof (proj1 (forallb_forall _ _) H r Hr) as Hlt.
    apply Nat.ltb_lt in Hlt. lia. }
  destruct (call_spec a b e2 regs_a regs_c off1)
    as (s1 & E1 & N1 & O1);
    [exact L2 | reflexivity | reflexivity
    | apply Below; [lia | reflexivity] | apply Below; [lia | reflexivity] |].
  rewrite E1.
  assert (L3 : length (e2 ++ s1) = off2).
  { rewrite length_app, L2, N1. reflexivity. }
  destruct (call_spec a b (e2 ++ s1) (seq 64 16) regs_b off2)
    as (s2 & E2 & N2 & O2);
    [exact L3 | reflexivity | reflexivity
    | apply Below; [unfold off2; lia | reflexivity]
    | apply Below; [unfold off2; lia | reflexivity] |].
  rewrite E2.
  assert (L4 : length ((e2 ++ s1) ++ s2) = off3).
  { rewrite length_app, L3, N2. reflexivity. }
  destruct (call_spec a b ((e2 ++ s1) ++ s2) regs_d regs_a off3)
    as (s3 & E3 & N3 & O3);
    [exact L4 | reflexivity | reflexivity
    | apply Below; [unfold off3, off2; lia | reflexivity]
    | apply Below; [unfold off3, off2; lia | reflexivity] |].
  rewrite E3.
  assert (L5 : length (((e2 ++ s1) ++ s2) ++ s3) = off4).
  { rewrite length_app, L4, N3. reflexivity. }
  destruct (call_spec a b (((e2 ++ s1) ++ s2) ++ s3) regs_b (seq 80 16) off4)
    as (s4 & E4 & N4 & O4);
    [exact L5 | reflexivity | reflexivity
    | apply Below; [unfold off4, off3, off2; lia | reflexivity]
    | apply Below; [unfold off4, off3, off2; lia | reflexivity] |].
  rewrite E4.
  set (e6 := (((e2 ++ s1) ++ s2) ++ s3) ++ s4).
  assert (L6 : length e6 = off5).
  { unfold e6. rewrite length_app, L5, N4. reflexivity. }
  (* the values of the four calls *)
  assert (Vext2 : forall t u xs,
             forallb (fun r => Nat.ltb r off1) xs = true ->
             view ((e2 ++ t) ++ u) xs = view e2 xs).
  { intros t u xs H. rewrite <- app_assoc. apply Vext. exact H. }
  assert (Vext3 : forall t u v xs,
             forallb (fun r => Nat.ltb r off1) xs = true ->
             view (((e2 ++ t) ++ u) ++ v) xs = view e2 xs).
  { intros t u v xs H. rewrite <- !app_assoc. apply Vext. exact H. }
  rewrite Va, Vc in O1.
  rewrite !Vext in O2 by reflexivity. rewrite Vcd, Vb in O2.
  rewrite !Vext2 in O3 by reflexivity. rewrite Vd, Va in O3.
  rewrite !Vext3 in O4 by reflexivity. rewrite Vb, Vcc in O4.
  (* they keep their values in the final state *)
  assert (Keep : forall env sub off,
             off + call_length <= length env ->
             map (reg (env ++ sub)) (call_outs off) =
             map (reg env) (call_outs off)).
  { intros env sub off H. apply map_ext_in. intros r Hr.
    unfold reg. apply app_nth1.
    pose proof (proj1 (Forall_forall _ _) (call_outs_below off) r Hr) as Hlt.
    cbv beta in Hlt. unfold call_length in H. lia. }
  assert (P1 : map (reg e6) (call_outs off1) =
               r16_to_list (r16_cariow2013_sedenion_mul a c)).
  { unfold e6.
    repeat rewrite Keep by
      (rewrite ?length_app, ?L2, ?N1, ?N2, ?N3, ?N4;
       unfold off4, off3, off2, off1, call_length; lia).
    exact O1. }
  assert (P2 : map (reg e6) (call_outs off2) =
               r16_to_list (r16_cariow2013_sedenion_mul (r16_conj d) b)).
  { unfold e6.
    repeat rewrite Keep by
      (rewrite ?length_app, ?L2, ?N1, ?N2, ?N3, ?N4;
       unfold off4, off3, off2, off1, call_length; lia).
    exact O2. }
  assert (P3 : map (reg e6) (call_outs off3) =
               r16_to_list (r16_cariow2013_sedenion_mul d a)).
  { unfold e6.
    repeat rewrite Keep by
      (rewrite ?length_app, ?L2, ?N1, ?N2, ?N3, ?N4;
       unfold off4, off3, off2, off1, call_length; lia).
    exact O3. }
  assert (P4 : map (reg e6) (call_outs off4) =
               r16_to_list (r16_cariow2013_sedenion_mul b (r16_conj c))).
  { unfold e6. exact O4. }
  (* the final combination *)
  assert (Hbelow : forallb (reads_below (length e6)) combine_instrs = true).
  { rewrite L6. vm_compute. reflexivity. }
  rewrite (exec_flat_closed a b e6 combine_instrs Hbelow).
  assert (Houts : forall tail, length tail = 32 ->
             map (reg (e6 ++ tail)) (seq off5 32) = tail).
  { intros tail Ht. rewrite <- L6.
    apply nth_ext with (d := 0%R) (d' := 0%R).
    - rewrite length_map, length_seq. lia.
    - intros n Hn. rewrite length_map, length_seq in Hn.
      rewrite (nth_indep _ 0%R (reg (e6 ++ tail) 0))
        by (rewrite length_map, length_seq; exact Hn).
      rewrite map_nth, seq_nth by exact Hn. apply reg_shift. }
  rewrite Houts by reflexivity.
  unfold combine_instrs. rewrite map_app, !map_map.
  cbn [step].
  unfold r32_cariow_mul, r32_to_list. cbn [r32_lo r32_hi].
  assert (Pick : forall off v,
             map (reg e6) (call_outs off) = r16_to_list v ->
             forall i, i < 16 ->
               reg e6 (nth i (call_outs off) 0) = r16_nth v i).
  { intros off v H i Hi.
    assert (Hl : length (call_outs off) = 16).
    { unfold call_outs. rewrite length_map. exact cariow_program_outputs. }
    rewrite <- (map_nth (reg e6)).
    rewrite (nth_indep _ (reg e6 0) 0%R) by (rewrite length_map; lia).
    rewrite H. unfold r16_to_list.
    rewrite (nth_indep _ 0%R (r16_nth v 0))
      by (rewrite length_map, length_seq; exact Hi).
    rewrite map_nth, seq_nth by exact Hi. reflexivity. }
  f_equal; unfold r16_sub, r16_add, r16_to_list at 1;
    (etransitivity;
     [ apply map_ext_in; intros i Hi; apply in_seq in Hi;
       repeat (erewrite Pick; [| eassumption | lia]); reflexivity
     | reflexivity ]).
Qed.

Theorem C1636_trigintaduonion_cariow_product :
  (forall x y : R32,
     r32_to_pathion (r32_of_list (run32 trig_program x y)) =
     pathion_mul (r32_to_pathion x) (r32_to_pathion y)) /\
  mul_count trig_program = 488 /\
  488 < 32 * 32.
Proof.
  split; [| split; [exact trig_program_mul_count | lia]].
  intros x y.
  rewrite trig_program_correct, r32_of_list_to_list.
  apply r32_cariow_mul_eq.
Qed.

(** ** Known-bad controls. *)

(** The program with one extra multiply reports 489. *)
Example control_extra_multiply_count_32 :
  mul_count (add_multiply trig_program) = 489.
Proof. rewrite add_multiply_count, trig_program_mul_count. reflexivity. Qed.

(** The schedule with the second sub-product in the other order. *)
Definition r32_swapped_mul (x y : R32) : R32 :=
  mkR32
    (r16_sub (r16_cariow2013_sedenion_mul (r32_lo x) (r32_lo y))
             (r16_cariow2013_sedenion_mul (r32_hi x) (r16_conj (r32_hi y))))
    (r32_hi (r32_cariow_mul x y)).

Definition r16_basis (k : nat) : R16 :=
  r16_of_list (map (fun i => if Nat.eqb i k then 1%R else 0%R) (seq 0 16)).

Example control_swapped_operands_differ :
  exists x y : R32,
    r32_to_pathion (r32_swapped_mul x y) <>
    pathion_mul (r32_to_pathion x) (r32_to_pathion y).
Proof.
  exists (mkR32 (r16_basis 16) (r16_basis 1)),
         (mkR32 (r16_basis 16) (r16_basis 2)).
  intros H.
  apply (f_equal (fun p => qd (oct_lo (sed_lo (pathion_lo p))))) in H.
  unfold r32_to_pathion, r32_swapped_mul, pathion_mul in H.
  cbn [r32_lo r32_hi pathion_lo pathion_hi] in H.
  rewrite r16_to_sed_sub, !C1636_cariow2013_sedenion_mul_eq,
    !r16_to_sed_conj in H.
  cbv -[Rplus Rmult Ropp Rminus IZR] in H.
  lra.
Qed.
