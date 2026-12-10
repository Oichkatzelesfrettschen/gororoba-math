(** The four frame columns on the doubled first axis miss a primitive integral kernel vector. *)

From Stdlib Require Import ZArith Lia.
Require Import A5NullSlice.
Open Scope Z_scope.
Definition doubled_axis (j : nat) := 2 * deltaAt 1 j.
Definition primitive_kernel (j : nat) := deltaAt 2 j + deltaAt 25 j.
Theorem integer_columns_do_not_span :
  radiusSq doubled_axis = 2*2 /\
  (forall j, (j < 32)%nat -> slice leftUnit doubled_axis 2 primitive_kernel j = 0) /\
  ~ (exists c : coordinates, forall j, (j < 32)%nat ->
      frameSum doubled_axis 2 c j = primitive_kernel j).
Proof.
  split; [reflexivity|]. split.
  - intros j Hj. do 32 (destruct j as [|j]; [vm_compute; reflexivity|]); lia.
  - intros [c H]. specialize (H 2%nat ltac:(lia)).
    rewrite frame_center in H by (unfold centers; tauto).
    change (2 * c 2%nat = 1) in H. lia.
Qed.
