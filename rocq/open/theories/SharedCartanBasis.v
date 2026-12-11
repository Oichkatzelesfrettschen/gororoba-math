(** gororoba-open crates/gororoba_algebra/src/e8_basis.rs defines
    SIMPLE_ROOTS and CARTAN. ci/compare_shared_cartan.sh checks both.
    The shared frame uses eight negative halves. The retained
    derivations use the reflection in the last coordinate. Its sign
    changes parity but leaves every inner product unchanged. *)
From Stdlib Require Import List QArith.
From OpenGororoba Require E8CartanDerivation E6CartanDerivation.
Import ListNotations.
Local Open Scope Q_scope.

Definition shared_e8 : list (list Q) :=
  firstn 7 E8CartanDerivation.simple_roots ++ [repeat (- (1#2)) 8].
Definition shared_e6 := skipn 2 shared_e8.

Definition gram_matches (roots : list (list Q)) (table : nat -> nat -> Q)
    (ij : nat * nat) :=
  let '(i,j) := ij in
  Qeq_bool (E8CartanDerivation.dot (nth i roots []) (nth j roots [])) (table i j).

Theorem shared_e8_cartan :
  forallb (gram_matches shared_e8 E8CartanDerivation.stated) E8CartanDerivation.pairs = true.
Proof. vm_compute. reflexivity. Qed.

Theorem shared_e6_cartan :
  forallb (gram_matches shared_e6 E6CartanDerivation.stated) E6CartanDerivation.pairs = true.
Proof. vm_compute. reflexivity. Qed.
