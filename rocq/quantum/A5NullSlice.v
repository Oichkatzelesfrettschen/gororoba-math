(** On the seven-dimensional slice of the integer pair tower, the Gram
    operator is a scalar plus a linear combination of six signed shifts.
    Their row supports make the cubic, polarized Lie bracket and four
    conjugate-map identities finite polynomial identities. The spatial
    directions are 1, 3, 4, 5, 6 and 7, and the time direction is 26.
    ci/compare_null_slice.py compares all seven basis matrices and all
    six defects with scripts/a5_null_slice_boost_algebra.py of
    gororoba-quantum. *)

From Stdlib Require Import ZArith Lia List.
Require Import CdImaginarySumConference CdTowerBasisSign.
Import ListNotations.
Open Scope Z_scope.

Definition coordinates := nat -> Z.

Definition leftUnit (a : nat) (v : coordinates) (j : nat) : Z :=
  sigma 5 a (Nat.lxor a j) * v (Nat.lxor a j).

Definition transposeUnit (a : nat) (v : coordinates) (j : nat) : Z :=
  sigma 5 a j * v (Nat.lxor a j).

Theorem leftUnit_coord a y j : (a < 32)%nat -> (j < 32)%nat ->
  coord 5 (mul 5 (basis 5 a) y) j = leftUnit a (coord 5 y) j.
Proof. apply (proj1 (basis_mul_coord 5)). Qed.

Definition spatial (x : coordinates) (f : nat -> Z) : Z :=
  x 1%nat * f 1%nat + x 3%nat * f 3%nat + x 4%nat * f 4%nat +
  x 5%nat * f 5%nat + x 6%nat * f 6%nat + x 7%nat * f 7%nat.

Definition radiusSq (x : coordinates) := spatial x x.

Definition slice (op : nat -> coordinates -> coordinates)
    (x : coordinates) (t : Z) (v : coordinates) (j : nat) : Z :=
  spatial x (fun a => op a v j) + t * op 26%nat v j.

Definition deltaAt (m j : nat) : Z := if Nat.eqb j m then 1 else 0.

Lemma transpose_entry a i j :
  transposeUnit a (deltaAt i) j = leftUnit a (deltaAt j) i.
Proof.
  unfold transposeUnit, leftUnit, deltaAt.
  destruct (Nat.eqb_spec (Nat.lxor a j) i) as [<-|H].
  - rewrite <- Nat.lxor_assoc, Nat.lxor_nilpotent, Nat.lxor_0_l, Nat.eqb_refl. reflexivity.
  - destruct (Nat.eqb_spec (Nat.lxor a i) j) as [<-|H']; [|ring].
    rewrite <- Nat.lxor_assoc, Nat.lxor_nilpotent, Nat.lxor_0_l in H. contradiction.
Qed.

Definition weightedBasis (r : Z) (a : nat) := scale 5 r (basis 5 a).

Definition sliceElement (x : coordinates) (t : Z) : cd 5 :=
  add 5 (add 5 (add 5 (add 5 (add 5 (add 5
    (weightedBasis (x 1%nat) 1) (weightedBasis (x 3%nat) 3))
    (weightedBasis (x 4%nat) 4)) (weightedBasis (x 5%nat) 5))
    (weightedBasis (x 6%nat) 6)) (weightedBasis (x 7%nat) 7))
    (weightedBasis t 26).

Theorem slice_left_coord x t y j : (j < 32)%nat ->
  coord 5 (mul 5 (sliceElement x t) y) j = slice leftUnit x t (coord 5 y) j.
Proof.
  intro Hj. unfold sliceElement, weightedBasis, slice, spatial.
  rewrite !mul_add_l, !mul_scale_l, !coord_add, !coord_scale.
  repeat rewrite leftUnit_coord by lia. reflexivity.
Qed.

(** Both ordered products of the two left shifts have the same XOR
    displacement. Their signed coefficients add to -2, 0, or 2. *)
Definition productSign (a b j : nat) : Z :=
  let k := Nat.lxor a j in sigma 5 a k * sigma 5 b (Nat.lxor b k).

Definition defectWeight (a j : nat) : Z :=
  - ((productSign a 26 j + productSign 26 a j) / 2).

Definition defectUnit (a : nat) (v : coordinates) (j : nat) : Z :=
  defectWeight a j * v (Nat.lxor a (Nat.lxor 26 j)).

Definition defect (x v : coordinates) (j : nat) : Z :=
  spatial x (fun a => defectUnit a v j).

Local Ltac table_values :=
  repeat match goal with
  | |- context [defectWeight ?a ?j] =>
      let z := eval vm_compute in (defectWeight a j) in change (defectWeight a j) with z
  | |- context [sigma 5 ?a ?j] =>
      let z := eval vm_compute in (sigma 5 a j) in change (sigma 5 a j) with z
  | |- context [deltaAt ?a ?j] =>
      is_ground a; is_ground j;
      let z := eval vm_compute in (deltaAt a j) in change (deltaAt a j) with z
  | |- context [Nat.lxor ?a ?j] =>
      let k := eval vm_compute in (Nat.lxor a j) in change (Nat.lxor a j) with k
  end.

Local Ltac check_rows j check :=
  do 32 (destruct j as [|j]; [check |]); lia.

Theorem slice_gram x t v j : (j < 32)%nat ->
  slice transposeUnit x t (slice leftUnit x t v) j =
  (radiusSq x + t * t) * v j + 2 * t * defect x v j.
Proof.
  intro Hj. check_rows j ltac:(
    cbv beta iota zeta delta [slice defect spatial radiusSq leftUnit transposeUnit defectUnit];
    table_values; ring).
Qed.

(** Each nonzero defect entry carries one coordinate across an XOR
    displacement. Removing zero entries before composition keeps the
    symbolic products confined to the occupied edges of each row. *)
Definition axes : list nat := [1; 3; 4; 5; 6; 7]%nat.
Definition edges (j : nat) :=
  let edge a := (a, Nat.lxor a (Nat.lxor 26 j), defectWeight a j) in
  filter (fun e => negb (Z.eqb (snd e) 0)) (map edge axes).

Fixpoint applyEdges (l : list (nat * nat * Z)) (x v : coordinates) : Z :=
  match l with
  | [] => 0
  | (a,k,s) :: rest => x a * (s * v k) + applyEdges rest x v
  end.

Lemma sparse_row x v j : (j < 32)%nat -> defect x v j = applyEdges (edges j) x v.
Proof.
  intro Hj. check_rows j ltac:(
    match goal with |- _ = applyEdges (edges ?k) _ _ =>
      let e := eval vm_compute in (edges k) in change (edges k) with e end;
    cbv beta iota zeta delta [defect spatial defectUnit applyEdges]; table_values; ring).
Qed.

Local Ltac sparse_rows :=
  repeat match goal with
  | |- context [defect ?x ?v ?j] =>
      is_ground j;
      let e := eval vm_compute in (edges j) in
      rewrite (sparse_row x v j ltac:(lia));
      change (edges j) with e;
      cbn [applyEdges]
  end.

Theorem twice_defect x v j : (j < 32)%nat ->
  2 * defect x v j =
  - (slice leftUnit x 0 (leftUnit 26 v) j + leftUnit 26 (slice leftUnit x 0 v) j).
Proof.
  intro Hj. check_rows j ltac:(sparse_rows;
    cbv beta iota zeta delta [slice spatial leftUnit]; table_values; ring).
Qed.

Theorem defect_cubic x v j : (j < 32)%nat ->
  defect x (defect x (defect x v)) j = radiusSq x * defect x v j.
Proof.
  intro Hj. check_rows j ltac:(sparse_rows; unfold radiusSq, spatial; ring).
Qed.

Definition bracket (A B : coordinates -> coordinates) (v : coordinates) (j : nat) :=
  A (B v) j - B (A v) j.

Theorem defect_triple_bracket x y z v j : (j < 32)%nat ->
  bracket (bracket (defect x) (defect y)) (defect z) v j =
  spatial y z * defect x v j - spatial x z * defect y v j.
Proof.
  intro Hj. unfold bracket.
  check_rows j ltac:(sparse_rows; unfold spatial; ring).
Qed.

Definition centers (m : nat) : Prop := (m = 2 \/ m = 8 \/ m = 18 \/ m = 24)%nat.

Definition frame (x : coordinates) (t : Z) (m j : nat) : Z :=
  t * deltaAt m j - defect x (deltaAt m) j.

Theorem frame_product x t m j :
  centers m -> (j < 32)%nat ->
  slice leftUnit x t (frame x t m) j =
    - sigma 5 26 m * (radiusSq x - t * t) * deltaAt (Nat.lxor 26 m) j.
Proof.
  intros [-> | [-> | [-> | ->]]] Hj.
  all: check_rows j ltac:(
    cbv beta iota zeta delta [slice spatial leftUnit frame];
    table_values; sparse_rows; unfold radiusSq, spatial; table_values; ring).
Qed.

Definition frameSum x t (c : coordinates) j :=
  c 2%nat * frame x t 2 j + c 8%nat * frame x t 8 j +
  c 18%nat * frame x t 18 j + c 24%nat * frame x t 24 j.

Lemma frame_center x t c m : centers m -> frameSum x t c m = t * c m.
Proof.
  intros [-> | [-> | [-> | ->]]]; unfold frameSum, frame; sparse_rows;
  cbv [deltaAt Nat.eqb]; ring.
Qed.

Theorem frame_independent x t c : t <> 0 ->
  (forall j, (j < 32)%nat -> frameSum x t c j = 0) ->
  forall m, centers m -> c m = 0.
Proof.
  intros Ht H m Hm. assert (Hm32 : (m < 32)%nat) by (destruct Hm as [-> | [-> | [-> | ->]]]; lia).
  specialize (H m Hm32). rewrite frame_center in H by exact Hm.
  apply Z.eq_mul_0 in H. tauto.
Qed.

Lemma frame_outside x t c j : (j < 32)%nat -> ~ centers j ->
  frameSum x t c j = -defect x c j.
Proof.
  intros Hj Houtside. do 32 (destruct j as [|j]; [first
    [exfalso; apply Houtside; unfold centers; tauto |
     unfold frameSum, frame; sparse_rows; cbv [deltaAt Nat.eqb]; ring] |]); lia.
Qed.

Lemma slice_transpose_zero x t v j : (j < 32)%nat ->
  (forall k, (k < 32)%nat -> v k = 0) -> slice transposeUnit x t v j = 0.
Proof.
  intros Hj H. unfold slice, spatial, transposeUnit.
  repeat match goal with |- context [v (Nat.lxor ?a j)] =>
    rewrite (H (Nat.lxor a j) ltac:(apply (lxor_lt 5); change (a < 32)%nat || change (j < 32)%nat; lia))
  end. ring.
Qed.

Theorem kernel_frame_multiple x t v : t <> 0 -> radiusSq x = t * t ->
  (forall j, (j < 32)%nat -> slice leftUnit x t v j = 0) ->
  forall j, (j < 32)%nat -> t * v j = frameSum x t v j.
Proof.
  intros Ht Hcone Hkernel j Hj.
  destruct (Nat.eq_dec j 2), (Nat.eq_dec j 8), (Nat.eq_dec j 18), (Nat.eq_dec j 24);
    try (symmetry; apply frame_center; unfold centers; tauto).
  rewrite frame_outside by (unfold centers; tauto).
  pose proof (slice_gram x t v j Hj) as G.
  rewrite slice_transpose_zero in G by assumption. rewrite Hcone in G.
  assert (H : t * (t * v j + defect x v j) = 0) by nia.
  apply Z.eq_mul_0 in H. lia.
Qed.

Example gram_cross_term_orientation :
  slice transposeUnit (deltaAt 1) 1 (slice leftUnit (deltaAt 1) 1 (deltaAt 2)) 25 <>
  (radiusSq (deltaAt 1) + 1) * deltaAt 2 25 - 2 * defect (deltaAt 1) (deltaAt 2) 25.
Proof. vm_compute. discriminate. Qed.

Print Assumptions slice_left_coord.
Print Assumptions slice_gram.
Print Assumptions twice_defect.
Print Assumptions defect_cubic.
Print Assumptions defect_triple_bracket.
Print Assumptions frame_product.
Print Assumptions frame_independent.
Print Assumptions kernel_frame_multiple.
