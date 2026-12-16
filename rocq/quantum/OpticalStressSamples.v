(* SPDX-License-Identifier: Apache-2.0 *)
From Stdlib Require Import Lists.List NArith.BinNatDef Bool.Bool.
Import ListNotations.
Local Open Scope bool_scope.
Local Open Scope N_scope.

(* Bounds for recorded billionths at a single heat time. Each upper
   endpoint includes one unit for truncation. The matrix evaluation
   and the limit across heat times remain separate claims. *)
Definition enclosed (lo hi : N) (xs : list N) : bool :=
  Nat.eqb (length xs) 12 && (N.ltb (N.mul 100 (N.sub hi lo)) lo) &&
  forallb (fun x => N.leb lo x && N.ltb x hi) xs.

(* Lower heat time 1/25. *)
Lemma sample25 : enclosed 980325427 981500597
    [980325427; 980325427; 980325427; 980325427; 980325427; 980325427;
     981500596; 981500596; 981500596; 981500596; 981500596; 981500596] = true.
Proof. vm_compute. reflexivity. Qed.

(* Lower heat time 1/50. *)
Lemma sample50 : enclosed 1007764375 1008939544
    [1007764375; 1007764375; 1007764375; 1007764375; 1007764375; 1007764375;
     1008939543; 1008939543; 1008939543; 1008939543; 1008939543; 1008939543] = true.
Proof. vm_compute. reflexivity. Qed.

(* Lower heat time 1/100. *)
Lemma sample100 : enclosed 1022833881 1024009059
    [1022833881; 1022833890; 1022833890; 1022833881; 1022833890; 1022833890;
     1024009049; 1024009058; 1024009058; 1024009049; 1024009058; 1024009058] = true.
Proof. vm_compute. reflexivity. Qed.

(* Lower heat time 1/200. *)
Lemma sample200 : enclosed 1030613174 1032103887
    [1030613174; 1030920189; 1030928717; 1030613174; 1030920189; 1030928717;
     1031788342; 1032095357; 1032103886; 1031788342; 1032095357; 1032103886] = true.
Proof. vm_compute. reflexivity. Qed.
