(** Generate with ci/gram_transfer.py --emit-fifth-rows.
    Sufficient integer checks for Projection.accepts and the initial membership
    premise of Projection.certificate_limit in
    lean/GororobaMath/CayleyDickson/GramCertificate.lean.
    For the four new cores substitute A = BitVec 6, R = Fin 64, row = Fifth.dot,
    w = Fifth.walk applied to word0 through word3 and the displayed mask trees and scales.
    The initial state contains all edge forms. Each paired label
    has the partner specified by the cyclic distances of its orbit.
    The root fraction comes from GramOrbitSums.orbits5. *)

From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool NArith.BinNatDef ZArith.BinIntDef.
Require Import GramRows GramRowTables GramOrbitCount GramOrbitSums.
Import ListNotations.

Fixpoint fits (n : nat) (t : Tree) : bool :=
  match t with
  | empty => true
  | branch l s _ r =>
    N.eqb (N.shiftr s (N.of_nat n)) 0%N && fits n l && fits n r
  end.

Definition bound5 (o : Orbit) (n : nat) (w : list N) (t : Tree) (d : Z) : bool :=
  let xs := distances o in
  Nat.eqb (length xs) (length w) && fits n t &&
  forallb (fun i => negb (Nat.eqb i (partner xs i)) &&
    N.eqb (nth i w 0%N) (nth (partner xs i) w 0%N)) (seq 0 (length xs)) &&
  accepts n w t d (num o) (den o).

Local Open Scope N_scope.

(** Chord key 0x3357733577. *)
Definition states5_0 : Tree :=
  (branch
    (branch
      (branch
        (branch
          (branch
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      0 (9765)%Z
                      empty)
                    2 (0)%Z
                    empty)
                  4 (0)%Z
                  (branch
                    empty
                    8 (0)%Z
                    empty))
                14 (0)%Z
                (branch
                  (branch
                    empty
                    16 (0)%Z
                    empty)
                  18 (0)%Z
                  (branch
                    empty
                    20 (3255)%Z
                    empty)))
              128 (0)%Z
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      130 (0)%Z
                      empty)
                    132 (3255)%Z
                    empty)
                  152 (0)%Z
                  (branch
                    empty
                    158 (0)%Z
                    empty))
                256 (0)%Z
                (branch
                  (branch
                    empty
                    260 (0)%Z
                    empty)
                  264 (0)%Z
                  (branch
                    empty
                    272 (0)%Z
                    empty))))
            276 (0)%Z
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      512 (0)%Z
                      empty)
                    516 (0)%Z
                    empty)
                  520 (0)%Z
                  (branch
                    empty
                    640 (0)%Z
                    empty))
                644 (0)%Z
                (branch
                  (branch
                    empty
                    770 (0)%Z
                    empty)
                  782 (0)%Z
                  (branch
                    empty
                    8192 (0)%Z
                    empty)))
              8194 (0)%Z
              (branch
                (branch
                  (branch
                    empty
                    8200 (3255)%Z
                    empty)
                  8320 (3255)%Z
                  (branch
                    empty
                    8322 (0)%Z
                    empty))
                8448 (0)%Z
                (branch
                  (branch
                    empty
                    8456 (0)%Z
                    empty)
                  8720 (0)%Z
                  (branch
                    empty
                    8856 (0)%Z
                    empty)))))
          8978 (0)%Z
          (branch
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      32768 (0)%Z
                      empty)
                    32770 (0)%Z
                    empty)
                  32776 (3255)%Z
                  (branch
                    empty
                    32784 (3255)%Z
                    empty))
                32786 (0)%Z
                (branch
                  (branch
                    empty
                    33152 (0)%Z
                    empty)
                  33176 (0)%Z
                  (branch
                    empty
                    33280 (0)%Z
                    empty)))
              33288 (0)%Z
              (branch
                (branch
                  (branch
                    empty
                    33666 (0)%Z
                    empty)
                  40964 (0)%Z
                  (branch
                    empty
                    40974 (0)%Z
                    empty))
                41348 (0)%Z
                (branch
                  (branch
                    empty
                    41492 (0)%Z
                    empty)
                  41886 (0)%Z
                  (branch
                    empty
                    65536 (0)%Z
                    empty))))
            65538 (0)%Z
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      65540 (0)%Z
                      empty)
                    65544 (0)%Z
                    empty)
                  65550 (0)%Z
                  (branch
                    empty
                    65552 (0)%Z
                    empty))
                65554 (1395)%Z
                (branch
                  (branch
                    empty
                    65556 (0)%Z
                    empty)
                  65664 (0)%Z
                  (branch
                    empty
                    65666 (1395)%Z
                    empty)))
              65668 (0)%Z
              (branch
                (branch
                  (branch
                    empty
                    65688 (0)%Z
                    empty)
                  65694 (0)%Z
                  (branch
                    empty
                    65792 (0)%Z
                    empty))
                65796 (1395)%Z
                (branch
                  (branch
                    empty
                    65800 (1395)%Z
                    empty)
                  65808 (1395)%Z
                  (branch
                    empty
                    65812 (1054)%Z
                    empty))))))
        73728 (0)%Z
        (branch
          (branch
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      73730 (1395)%Z
                      empty)
                    73736 (0)%Z
                    empty)
                  73856 (0)%Z
                  (branch
                    empty
                    73858 (1054)%Z
                    empty))
                73984 (1395)%Z
                (branch
                  (branch
                    empty
                    73992 (-1054)%Z
                    empty)
                  98304 (0)%Z
                  (branch
                    empty
                    98306 (1395)%Z
                    empty)))
              98312 (0)%Z
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      98320 (0)%Z
                      empty)
                    98322 (-1054)%Z
                    empty)
                  98688 (0)%Z
                  (branch
                    empty
                    98712 (0)%Z
                    empty))
                106500 (0)%Z
                (branch
                  (branch
                    empty
                    106510 (0)%Z
                    empty)
                  106884 (0)%Z
                  (branch
                    empty
                    33554432 (0)%Z
                    empty))))
            33554434 (0)%Z
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      33554436 (0)%Z
                      empty)
                    33554440 (0)%Z
                    empty)
                  33554446 (0)%Z
                  (branch
                    empty
                    33554448 (0)%Z
                    empty))
                33554450 (1395)%Z
                (branch
                  (branch
                    empty
                    33554452 (0)%Z
                    empty)
                  33554560 (0)%Z
                  (branch
                    empty
                    33554562 (1395)%Z
                    empty)))
              33554564 (0)%Z
              (branch
                (branch
                  (branch
                    empty
                    33554584 (0)%Z
                    empty)
                  33554590 (0)%Z
                  (branch
                    empty
                    33554688 (0)%Z
                    empty))
                33554692 (1395)%Z
                (branch
                  (branch
                    empty
                    33554696 (1395)%Z
                    empty)
                  33554704 (1395)%Z
                  (branch
                    empty
                    33554708 (1054)%Z
                    empty)))))
          33562624 (0)%Z
          (branch
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      33562626 (1395)%Z
                      empty)
                    33562632 (0)%Z
                    empty)
                  33562752 (0)%Z
                  (branch
                    empty
                    33562754 (1054)%Z
                    empty))
                33562880 (1395)%Z
                (branch
                  (branch
                    empty
                    33562888 (-1054)%Z
                    empty)
                  33587200 (0)%Z
                  (branch
                    empty
                    33587202 (1395)%Z
                    empty)))
              33587208 (0)%Z
              (branch
                (branch
                  (branch
                    empty
                    33587216 (0)%Z
                    empty)
                  33587218 (-1054)%Z
                  (branch
                    empty
                    33587584 (0)%Z
                    empty))
                33587608 (0)%Z
                (branch
                  (branch
                    empty
                    33595396 (0)%Z
                    empty)
                  33595406 (0)%Z
                  (branch
                    empty
                    33595780 (0)%Z
                    empty))))
            33620480 (0)%Z
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      33620484 (0)%Z
                      empty)
                    33620488 (0)%Z
                    empty)
                  33620608 (0)%Z
                  (branch
                    empty
                    33620612 (0)%Z
                    empty))
                33620738 (0)%Z
                (branch
                  (branch
                    empty
                    33620750 (0)%Z
                    empty)
                  33628688 (0)%Z
                  (branch
                    empty
                    33628824 (0)%Z
                    empty)))
              33628946 (0)%Z
              (branch
                (branch
                  (branch
                    empty
                    33653248 (0)%Z
                    empty)
                  33653256 (0)%Z
                  (branch
                    empty
                    33653634 (0)%Z
                    empty))
                33661460 (0)%Z
                (branch
                  (branch
                    empty
                    33661854 (0)%Z
                    empty)
                  4294967296 (0)%Z
                  (branch
                    empty
                    4294967300 (0)%Z
                    empty)))))))
      4294967304 (0)%Z
      (branch
        (branch
          (branch
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      4294967312 (0)%Z
                      empty)
                    4294967316 (0)%Z
                    empty)
                  4294967424 (0)%Z
                  (branch
                    empty
                    4294967428 (0)%Z
                    empty))
                4294967448 (0)%Z
                (branch
                  (branch
                    empty
                    4294967552 (0)%Z
                    empty)
                  4294967556 (1395)%Z
                  (branch
                    empty
                    4294967560 (1395)%Z
                    empty)))
              4294967568 (1395)%Z
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      4294967572 (1054)%Z
                      empty)
                    4294967808 (0)%Z
                    empty)
                  4294967812 (1395)%Z
                  (branch
                    empty
                    4294967816 (1395)%Z
                    empty))
                4294967936 (1395)%Z
                (branch
                  (branch
                    empty
                    4294967940 (-1054)%Z
                    empty)
                  4294975488 (0)%Z
                  (branch
                    empty
                    4294975496 (0)%Z
                    empty))))
            4294975616 (0)%Z
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      4294975744 (1395)%Z
                      empty)
                    4294975752 (-1054)%Z
                    empty)
                  4294976016 (0)%Z
                  (branch
                    empty
                    4294976152 (0)%Z
                    empty))
                4295000064 (0)%Z
                (branch
                  (branch
                    empty
                    4295000072 (0)%Z
                    empty)
                  4295000080 (0)%Z
                  (branch
                    empty
                    4295000448 (0)%Z
                    empty)))
              4295000472 (0)%Z
              (branch
                (branch
                  (branch
                    empty
                    4295000576 (1395)%Z
                    empty)
                  4295000584 (1054)%Z
                  (branch
                    empty
                    4295008260 (0)%Z
                    empty))
                4295008644 (0)%Z
                (branch
                  (branch
                    empty
                    4295008788 (0)%Z
                    empty)
                  4295032832 (3255)%Z
                  (branch
                    empty
                    4295032836 (0)%Z
                    empty)))))
          4295032840 (0)%Z
          (branch
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      4295032848 (0)%Z
                      empty)
                    4295032852 (1085)%Z
                    empty)
                  4295032960 (0)%Z
                  (branch
                    empty
                    4295032964 (1085)%Z
                    empty))
                4295032984 (0)%Z
                (branch
                  (branch
                    empty
                    4295033088 (0)%Z
                    empty)
                  4295033092 (1054)%Z
                  (branch
                    empty
                    4295033096 (1054)%Z
                    empty)))
              4295033104 (1054)%Z
              (branch
                (branch
                  (branch
                    empty
                    4295033108 (876)%Z
                    empty)
                  4295041024 (0)%Z
                  (branch
                    empty
                    4295041032 (1085)%Z
                    empty))
                4295041152 (1085)%Z
                (branch
                  (branch
                    empty
                    4295041280 (1054)%Z
                    empty)
                  4295041288 (-876)%Z
                  (branch
                    empty
                    4295065600 (0)%Z
                    empty))))
            4295065608 (1085)%Z
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      4295065616 (1085)%Z
                      empty)
                    4295065984 (0)%Z
                    empty)
                  4295066008 (0)%Z
                  (branch
                    empty
                    4295073796 (0)%Z
                    empty))
                4295074180 (0)%Z
                (branch
                  (branch
                    empty
                    8589934592 (0)%Z
                    empty)
                  8589934596 (0)%Z
                  (branch
                    empty
                    8589934600 (0)%Z
                    empty)))
              8589934608 (0)%Z
              (branch
                (branch
                  (branch
                    empty
                    8589934612 (0)%Z
                    empty)
                  8589934720 (0)%Z
                  (branch
                    empty
                    8589934724 (0)%Z
                    empty))
                8589934744 (0)%Z
                (branch
                  (branch
                    empty
                    8589934848 (0)%Z
                    empty)
                  8589934852 (1395)%Z
                  (branch
                    empty
                    8589934856 (1395)%Z
                    empty))))))
        8589934864 (1395)%Z
        (branch
          (branch
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      8589934868 (1054)%Z
                      empty)
                    8589935104 (0)%Z
                    empty)
                  8589935108 (1395)%Z
                  (branch
                    empty
                    8589935112 (1395)%Z
                    empty))
                8589935232 (1395)%Z
                (branch
                  (branch
                    empty
                    8589935236 (-1054)%Z
                    empty)
                  8589942784 (0)%Z
                  (branch
                    empty
                    8589942792 (0)%Z
                    empty)))
              8589942912 (0)%Z
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      8589943040 (1395)%Z
                      empty)
                    8589943048 (-1054)%Z
                    empty)
                  8589943312 (0)%Z
                  (branch
                    empty
                    8589943448 (0)%Z
                    empty))
                8589967360 (0)%Z
                (branch
                  (branch
                    empty
                    8589967368 (0)%Z
                    empty)
                  8589967376 (0)%Z
                  (branch
                    empty
                    8589967744 (0)%Z
                    empty))))
            8589967768 (0)%Z
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      8589967872 (1395)%Z
                      empty)
                    8589967880 (1054)%Z
                    empty)
                  8589975556 (0)%Z
                  (branch
                    empty
                    8589975940 (0)%Z
                    empty))
                8589976084 (0)%Z
                (branch
                  (branch
                    empty
                    8623489024 (3255)%Z
                    empty)
                  8623489028 (0)%Z
                  (branch
                    empty
                    8623489032 (0)%Z
                    empty)))
              8623489040 (0)%Z
              (branch
                (branch
                  (branch
                    empty
                    8623489044 (1085)%Z
                    empty)
                  8623489152 (0)%Z
                  (branch
                    empty
                    8623489156 (1085)%Z
                    empty))
                8623489176 (0)%Z
                (branch
                  (branch
                    empty
                    8623489280 (0)%Z
                    empty)
                  8623489284 (-1054)%Z
                  (branch
                    empty
                    8623489288 (-1054)%Z
                    empty)))))
          8623489296 (-1054)%Z
          (branch
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      8623489300 (-876)%Z
                      empty)
                    8623497216 (0)%Z
                    empty)
                  8623497224 (1085)%Z
                  (branch
                    empty
                    8623497344 (1085)%Z
                    empty))
                8623497472 (-1054)%Z
                (branch
                  (branch
                    empty
                    8623497480 (876)%Z
                    empty)
                  8623521792 (0)%Z
                  (branch
                    empty
                    8623521800 (1085)%Z
                    empty)))
              8623521808 (1085)%Z
              (branch
                (branch
                  (branch
                    empty
                    8623522176 (0)%Z
                    empty)
                  8623522200 (0)%Z
                  (branch
                    empty
                    8623529988 (0)%Z
                    empty))
                8623530372 (0)%Z
                (branch
                  (branch
                    empty
                    12884901890 (0)%Z
                    empty)
                  12884901902 (0)%Z
                  (branch
                    empty
                    12884901906 (0)%Z
                    empty))))
            12884902018 (0)%Z
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      12884902046 (0)%Z
                      empty)
                    12884902658 (0)%Z
                    empty)
                  12884902670 (0)%Z
                  (branch
                    empty
                    12884910082 (0)%Z
                    empty))
                12884910210 (0)%Z
                (branch
                  (branch
                    empty
                    12884910866 (0)%Z
                    empty)
                  12884934658 (0)%Z
                  (branch
                    empty
                    12884934674 (0)%Z
                    empty)))
              12884935554 (0)%Z
              (branch
                (branch
                  (branch
                    empty
                    12884942862 (0)%Z
                    empty)
                  12884943774 (0)%Z
                  (branch
                    empty
                    562949953421312 (0)%Z
                    empty))
                562949953421314 (0)%Z
                (branch
                  (branch
                    empty
                    562949953421316 (0)%Z
                    empty)
                  562949953421320 (0)%Z
                  (branch
                    empty
                    562949953421326 (0)%Z
                    empty))))))))
    562949953421328 (0)%Z
    (branch
      (branch
        (branch
          (branch
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      562949953421330 (1395)%Z
                      empty)
                    562949953421332 (0)%Z
                    empty)
                  562949953421440 (0)%Z
                  (branch
                    empty
                    562949953421442 (1395)%Z
                    empty))
                562949953421444 (0)%Z
                (branch
                  (branch
                    empty
                    562949953421464 (0)%Z
                    empty)
                  562949953421470 (0)%Z
                  (branch
                    empty
                    562949953421824 (0)%Z
                    empty)))
              562949953421828 (1395)%Z
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      562949953421832 (1395)%Z
                      empty)
                    562949953421952 (1395)%Z
                    empty)
                  562949953421956 (-1054)%Z
                  (branch
                    empty
                    562949953429504 (0)%Z
                    empty))
                562949953429506 (1395)%Z
                (branch
                  (branch
                    empty
                    562949953429512 (0)%Z
                    empty)
                  562949953429632 (0)%Z
                  (branch
                    empty
                    562949953429634 (1054)%Z
                    empty))))
            562949953430032 (0)%Z
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      562949953430168 (0)%Z
                      empty)
                    562949953454080 (0)%Z
                    empty)
                  562949953454082 (1395)%Z
                  (branch
                    empty
                    562949953454088 (0)%Z
                    empty))
                562949953454096 (0)%Z
                (branch
                  (branch
                    empty
                    562949953454098 (-1054)%Z
                    empty)
                  562949953454592 (1395)%Z
                  (branch
                    empty
                    562949953454600 (1054)%Z
                    empty)))
              562949953462276 (0)%Z
              (branch
                (branch
                  (branch
                    empty
                    562949953462286 (0)%Z
                    empty)
                  562949953462804 (0)%Z
                  (branch
                    empty
                    562949986975744 (3255)%Z
                    empty))
                562949986975746 (0)%Z
                (branch
                  (branch
                    empty
                    562949986975748 (0)%Z
                    empty)
                  562949986975752 (0)%Z
                  (branch
                    empty
                    562949986975758 (0)%Z
                    empty)))))
          562949986975760 (0)%Z
          (branch
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      562949986975762 (1054)%Z
                      empty)
                    562949986975764 (1085)%Z
                    empty)
                  562949986975872 (0)%Z
                  (branch
                    empty
                    562949986975874 (1054)%Z
                    empty))
                562949986975876 (1085)%Z
                (branch
                  (branch
                    empty
                    562949986975896 (0)%Z
                    empty)
                  562949986975902 (0)%Z
                  (branch
                    empty
                    562949986983936 (0)%Z
                    empty)))
              562949986983938 (1054)%Z
              (branch
                (branch
                  (branch
                    empty
                    562949986983944 (1085)%Z
                    empty)
                  562949986984064 (1085)%Z
                  (branch
                    empty
                    562949986984066 (876)%Z
                    empty))
                562949987008512 (0)%Z
                (branch
                  (branch
                    empty
                    562949987008514 (1054)%Z
                    empty)
                  562949987008520 (1085)%Z
                  (branch
                    empty
                    562949987008528 (1085)%Z
                    empty))))
            562949987008530 (-876)%Z
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      562949987016708 (0)%Z
                      empty)
                    562949987016718 (0)%Z
                    empty)
                  562954248388608 (3255)%Z
                  (branch
                    empty
                    562954248388612 (0)%Z
                    empty))
                562954248388616 (0)%Z
                (branch
                  (branch
                    empty
                    562954248388624 (0)%Z
                    empty)
                  562954248388628 (1085)%Z
                  (branch
                    empty
                    562954248388736 (0)%Z
                    empty)))
              562954248388740 (1085)%Z
              (branch
                (branch
                  (branch
                    empty
                    562954248388760 (0)%Z
                    empty)
                  562954248389120 (0)%Z
                  (branch
                    empty
                    562954248389124 (-1054)%Z
                    empty))
                562954248389128 (-1054)%Z
                (branch
                  (branch
                    empty
                    562954248389248 (-1054)%Z
                    empty)
                  562954248389252 (876)%Z
                  (branch
                    empty
                    562954248396800 (0)%Z
                    empty))))))
        562954248396808 (1085)%Z
        (branch
          (branch
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      562954248396928 (1085)%Z
                      empty)
                    562954248397328 (0)%Z
                    empty)
                  562954248397464 (0)%Z
                  (branch
                    empty
                    562954248421376 (0)%Z
                    empty))
                562954248421384 (1085)%Z
                (branch
                  (branch
                    empty
                    562954248421392 (1085)%Z
                    empty)
                  562954248421888 (-1054)%Z
                  (branch
                    empty
                    562954248421896 (-876)%Z
                    empty)))
              562954248429572 (0)%Z
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      562954248430100 (0)%Z
                      empty)
                    562958543421440 (0)%Z
                    empty)
                  562958543421444 (0)%Z
                  (branch
                    empty
                    562958543421448 (0)%Z
                    empty))
                562958543421456 (0)%Z
                (branch
                  (branch
                    empty
                    562958543421460 (0)%Z
                    empty)
                  562958543421568 (0)%Z
                  (branch
                    empty
                    562958543421572 (0)%Z
                    empty))))
            562958543421592 (0)%Z
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      562958543429632 (0)%Z
                      empty)
                    562958543429640 (0)%Z
                    empty)
                  562958543429760 (0)%Z
                  (branch
                    empty
                    562958543454208 (0)%Z
                    empty))
                562958543454216 (0)%Z
                (branch
                  (branch
                    empty
                    562958543454224 (0)%Z
                    empty)
                  562958543462404 (0)%Z
                  (branch
                    empty
                    562958576976384 (0)%Z
                    empty)))
              562958576976388 (0)%Z
              (branch
                (branch
                  (branch
                    empty
                    562958576976392 (0)%Z
                    empty)
                  562958576976512 (0)%Z
                  (branch
                    empty
                    562958576976516 (0)%Z
                    empty))
                562958576984592 (0)%Z
                (branch
                  (branch
                    empty
                    562958576984728 (0)%Z
                    empty)
                  562958577009152 (0)%Z
                  (branch
                    empty
                    562958577009160 (0)%Z
                    empty)))))
          562958577017364 (0)%Z
          (branch
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      562962838388738 (0)%Z
                      empty)
                    562962838388750 (0)%Z
                    empty)
                  562962838388754 (0)%Z
                  (branch
                    empty
                    562962838388866 (0)%Z
                    empty))
                562962838388894 (0)%Z
                (branch
                  (branch
                    empty
                    562962838396930 (0)%Z
                    empty)
                  562962838397058 (0)%Z
                  (branch
                    empty
                    562962838421506 (0)%Z
                    empty)))
              562962838421522 (0)%Z
              (branch
                (branch
                  (branch
                    empty
                    562962838429710 (0)%Z
                    empty)
                  144115188075855872 (0)%Z
                  (branch
                    empty
                    144115188075855874 (0)%Z
                    empty))
                144115188075855876 (0)%Z
                (branch
                  (branch
                    empty
                    144115188075855880 (0)%Z
                    empty)
                  144115188075855886 (0)%Z
                  (branch
                    empty
                    144115188075855888 (0)%Z
                    empty))))
            144115188075855890 (1395)%Z
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      144115188075855892 (0)%Z
                      empty)
                    144115188075856000 (0)%Z
                    empty)
                  144115188075856002 (1395)%Z
                  (branch
                    empty
                    144115188075856004 (0)%Z
                    empty))
                144115188075856024 (0)%Z
                (branch
                  (branch
                    empty
                    144115188075856030 (0)%Z
                    empty)
                  144115188075856384 (0)%Z
                  (branch
                    empty
                    144115188075856388 (1395)%Z
                    empty)))
              144115188075856392 (1395)%Z
              (branch
                (branch
                  (branch
                    empty
                    144115188075856512 (1395)%Z
                    empty)
                  144115188075856516 (-1054)%Z
                  (branch
                    empty
                    144115188075864064 (0)%Z
                    empty))
                144115188075864066 (1395)%Z
                (branch
                  (branch
                    empty
                    144115188075864072 (0)%Z
                    empty)
                  144115188075864192 (0)%Z
                  (branch
                    empty
                    144115188075864194 (1054)%Z
                    empty)))))))
      144115188075864592 (0)%Z
      (branch
        (branch
          (branch
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      144115188075864728 (0)%Z
                      empty)
                    144115188075888640 (0)%Z
                    empty)
                  144115188075888642 (1395)%Z
                  (branch
                    empty
                    144115188075888648 (0)%Z
                    empty))
                144115188075888656 (0)%Z
                (branch
                  (branch
                    empty
                    144115188075888658 (-1054)%Z
                    empty)
                  144115188075889152 (1395)%Z
                  (branch
                    empty
                    144115188075889160 (1054)%Z
                    empty)))
              144115188075896836 (0)%Z
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      144115188075896846 (0)%Z
                      empty)
                    144115188075897364 (0)%Z
                    empty)
                  144115188075921408 (3255)%Z
                  (branch
                    empty
                    144115188075921410 (0)%Z
                    empty))
                144115188075921412 (0)%Z
                (branch
                  (branch
                    empty
                    144115188075921416 (0)%Z
                    empty)
                  144115188075921422 (0)%Z
                  (branch
                    empty
                    144115188075921424 (0)%Z
                    empty))))
            144115188075921426 (-1054)%Z
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      144115188075921428 (1085)%Z
                      empty)
                    144115188075921536 (0)%Z
                    empty)
                  144115188075921538 (-1054)%Z
                  (branch
                    empty
                    144115188075921540 (1085)%Z
                    empty))
                144115188075921560 (0)%Z
                (branch
                  (branch
                    empty
                    144115188075921566 (0)%Z
                    empty)
                  144115188075929600 (0)%Z
                  (branch
                    empty
                    144115188075929602 (-1054)%Z
                    empty)))
              144115188075929608 (1085)%Z
              (branch
                (branch
                  (branch
                    empty
                    144115188075929728 (1085)%Z
                    empty)
                  144115188075929730 (-876)%Z
                  (branch
                    empty
                    144115188075954176 (0)%Z
                    empty))
                144115188075954178 (-1054)%Z
                (branch
                  (branch
                    empty
                    144115188075954184 (1085)%Z
                    empty)
                  144115188075954192 (1085)%Z
                  (branch
                    empty
                    144115188075954194 (876)%Z
                    empty)))))
          144115188075962372 (0)%Z
          (branch
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      144115188075962382 (0)%Z
                      empty)
                    144115192404377600 (0)%Z
                    empty)
                  144115192404377604 (0)%Z
                  (branch
                    empty
                    144115192404377608 (0)%Z
                    empty))
                144115192404377616 (0)%Z
                (branch
                  (branch
                    empty
                    144115192404377620 (0)%Z
                    empty)
                  144115192404377728 (0)%Z
                  (branch
                    empty
                    144115192404377732 (0)%Z
                    empty)))
              144115192404377752 (0)%Z
              (branch
                (branch
                  (branch
                    empty
                    144115192404385792 (0)%Z
                    empty)
                  144115192404385800 (0)%Z
                  (branch
                    empty
                    144115192404385920 (0)%Z
                    empty))
                144115192404410368 (0)%Z
                (branch
                  (branch
                    empty
                    144115192404410376 (0)%Z
                    empty)
                  144115192404410384 (0)%Z
                  (branch
                    empty
                    144115192404418564 (0)%Z
                    empty))))
            144115192404443648 (0)%Z
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      144115192404443652 (0)%Z
                      empty)
                    144115192404443656 (0)%Z
                    empty)
                  144115192404443776 (0)%Z
                  (branch
                    empty
                    144115192404443780 (0)%Z
                    empty))
                144115192404451856 (0)%Z
                (branch
                  (branch
                    empty
                    144115192404451992 (0)%Z
                    empty)
                  144115192404476416 (0)%Z
                  (branch
                    empty
                    144115192404476424 (0)%Z
                    empty)))
              144115192404484628 (0)%Z
              (branch
                (branch
                  (branch
                    empty
                    144115196665790464 (3255)%Z
                    empty)
                  144115196665790468 (0)%Z
                  (branch
                    empty
                    144115196665790472 (0)%Z
                    empty))
                144115196665790480 (0)%Z
                (branch
                  (branch
                    empty
                    144115196665790484 (1085)%Z
                    empty)
                  144115196665790592 (0)%Z
                  (branch
                    empty
                    144115196665790596 (1085)%Z
                    empty))))))
        144115196665790616 (0)%Z
        (branch
          (branch
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      144115196665790976 (0)%Z
                      empty)
                    144115196665790980 (1054)%Z
                    empty)
                  144115196665790984 (1054)%Z
                  (branch
                    empty
                    144115196665791104 (1054)%Z
                    empty))
                144115196665791108 (-876)%Z
                (branch
                  (branch
                    empty
                    144115196665798656 (0)%Z
                    empty)
                  144115196665798664 (1085)%Z
                  (branch
                    empty
                    144115196665798784 (1085)%Z
                    empty)))
              144115196665799184 (0)%Z
              (branch
                (branch
                  (branch
                    empty
                    144115196665799320 (0)%Z
                    empty)
                  144115196665823232 (0)%Z
                  (branch
                    empty
                    144115196665823240 (1085)%Z
                    empty))
                144115196665823248 (1085)%Z
                (branch
                  (branch
                    empty
                    144115196665823744 (1054)%Z
                    empty)
                  144115196665823752 (876)%Z
                  (branch
                    empty
                    144115196665831428 (0)%Z
                    empty))))
            144115196665831956 (0)%Z
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      144115200994312194 (0)%Z
                      empty)
                    144115200994312206 (0)%Z
                    empty)
                  144115200994312210 (0)%Z
                  (branch
                    empty
                    144115200994312322 (0)%Z
                    empty))
                144115200994312350 (0)%Z
                (branch
                  (branch
                    empty
                    144115200994320386 (0)%Z
                    empty)
                  144115200994320514 (0)%Z
                  (branch
                    empty
                    144115200994344962 (0)%Z
                    empty)))
              144115200994344978 (0)%Z
              (branch
                (branch
                  (branch
                    empty
                    144115200994353166 (0)%Z
                    empty)
                  144678138029277440 (0)%Z
                  (branch
                    empty
                    144678138029277444 (0)%Z
                    empty))
                144678138029277448 (0)%Z
                (branch
                  (branch
                    empty
                    144678138029277456 (0)%Z
                    empty)
                  144678138029277460 (0)%Z
                  (branch
                    empty
                    144678138029277954 (0)%Z
                    empty)))))
          144678138029277966 (0)%Z
          (branch
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      144678138029285632 (0)%Z
                      empty)
                    144678138029285640 (0)%Z
                    empty)
                  144678138029286162 (0)%Z
                  (branch
                    empty
                    144678138029310336 (0)%Z
                    empty))
                144678138029310360 (0)%Z
                (branch
                  (branch
                    empty
                    144678138029310850 (0)%Z
                    empty)
                  144678138029318532 (0)%Z
                  (branch
                    empty
                    144678138029319070 (0)%Z
                    empty)))
              144678142357799168 (0)%Z
              (branch
                (branch
                  (branch
                    empty
                    144678142357799172 (0)%Z
                    empty)
                  144678142357799176 (0)%Z
                  (branch
                    empty
                    144678142357799184 (0)%Z
                    empty))
                144678142357799188 (0)%Z
                (branch
                  (branch
                    empty
                    144678142357807360 (0)%Z
                    empty)
                  144678142357807368 (0)%Z
                  (branch
                    empty
                    144678142357832064 (0)%Z
                    empty))))
            144678142357832088 (0)%Z
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      144678142357840260 (0)%Z
                      empty)
                    144678146619277568 (0)%Z
                    empty)
                  144678146619277572 (0)%Z
                  (branch
                    empty
                    144678146619277576 (0)%Z
                    empty))
                144678146619277584 (0)%Z
                (branch
                  (branch
                    empty
                    144678146619277588 (0)%Z
                    empty)
                  144678146619285760 (0)%Z
                  (branch
                    empty
                    144678146619285768 (0)%Z
                    empty)))
              144678146619310464 (0)%Z
              (branch
                (branch
                  (branch
                    empty
                    144678146619310488 (0)%Z
                    empty)
                  144678146619318660 (0)%Z
                  (branch
                    empty
                    144678150947799810 (0)%Z
                    empty))
                144678150947799822 (0)%Z
                (branch
                  (branch
                    empty
                    144678150947808018 (0)%Z
                    empty)
                  144678150947832706 (0)%Z
                  (branch
                    empty
                    144678150947840926 (0)%Z
                    empty))))))))).

(** Chord key 0x3557535575. *)
Definition states5_1 : Tree :=
  (branch
    (branch
      (branch
        (branch
          (branch
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      0 (9765)%Z
                      empty)
                    2 (0)%Z
                    empty)
                  4 (0)%Z
                  (branch
                    empty
                    8 (0)%Z
                    empty))
                14 (0)%Z
                (branch
                  (branch
                    empty
                    16 (0)%Z
                    empty)
                  18 (0)%Z
                  (branch
                    empty
                    20 (0)%Z
                    empty)))
              128 (0)%Z
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      130 (0)%Z
                      empty)
                    132 (3255)%Z
                    empty)
                  152 (0)%Z
                  (branch
                    empty
                    158 (0)%Z
                    empty))
                256 (0)%Z
                (branch
                  (branch
                    empty
                    258 (0)%Z
                    empty)
                  260 (0)%Z
                  (branch
                    empty
                    264 (0)%Z
                    empty))))
            270 (0)%Z
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      272 (3255)%Z
                      empty)
                    276 (1860)%Z
                    empty)
                  8192 (0)%Z
                  (branch
                    empty
                    8194 (3255)%Z
                    empty))
                8200 (0)%Z
                (branch
                  (branch
                    empty
                    8208 (0)%Z
                    empty)
                  8320 (0)%Z
                  (branch
                    empty
                    8322 (1860)%Z
                    empty)))
              8344 (0)%Z
              (branch
                (branch
                  (branch
                    empty
                    8448 (0)%Z
                    empty)
                  8456 (0)%Z
                  (branch
                    empty
                    8466 (2325)%Z
                    empty))
                32768 (0)%Z
                (branch
                  (branch
                    empty
                    32770 (0)%Z
                    empty)
                  32776 (3255)%Z
                  (branch
                    empty
                    32784 (0)%Z
                    empty)))))
          32786 (0)%Z
          (branch
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      33152 (0)%Z
                      empty)
                    33154 (0)%Z
                    empty)
                  33176 (930)%Z
                  (branch
                    empty
                    40964 (0)%Z
                    empty))
                40974 (930)%Z
                (branch
                  (branch
                    empty
                    40980 (0)%Z
                    empty)
                  41348 (0)%Z
                  (branch
                    empty
                    41374 (961)%Z
                    empty)))
              65536 (0)%Z
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      65540 (3255)%Z
                      empty)
                    65544 (0)%Z
                    empty)
                  65552 (0)%Z
                  (branch
                    empty
                    65556 (0)%Z
                    empty))
                65664 (3255)%Z
                (branch
                  (branch
                    empty
                    65668 (0)%Z
                    empty)
                  65688 (0)%Z
                  (branch
                    empty
                    65792 (0)%Z
                    empty))))
            65796 (0)%Z
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      65800 (0)%Z
                      empty)
                    65808 (1860)%Z
                    empty)
                  65812 (1333)%Z
                  (branch
                    empty
                    98304 (0)%Z
                    empty))
                98312 (1860)%Z
                (branch
                  (branch
                    empty
                    98320 (0)%Z
                    empty)
                  98688 (0)%Z
                  (branch
                    empty
                    98712 (961)%Z
                    empty)))
              131072 (0)%Z
              (branch
                (branch
                  (branch
                    empty
                    131076 (0)%Z
                    empty)
                  131080 (0)%Z
                  (branch
                    empty
                    131088 (0)%Z
                    empty))
                131092 (1395)%Z
                (branch
                  (branch
                    empty
                    131200 (0)%Z
                    empty)
                  131204 (0)%Z
                  (branch
                    empty
                    131224 (0)%Z
                    empty))))))
        131328 (0)%Z
        (branch
          (branch
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      131332 (1395)%Z
                      empty)
                    131336 (1395)%Z
                    empty)
                  139264 (0)%Z
                  (branch
                    empty
                    139272 (0)%Z
                    empty))
                139280 (-1395)%Z
                (branch
                  (branch
                    empty
                    139392 (0)%Z
                    empty)
                  139416 (93)%Z
                  (branch
                    empty
                    139520 (-1395)%Z
                    empty)))
              139528 (837)%Z
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      163840 (0)%Z
                      empty)
                    163856 (1395)%Z
                    empty)
                  164224 (0)%Z
                  (branch
                    empty
                    172036 (0)%Z
                    empty))
                172052 (93)%Z
                (branch
                  (branch
                    empty
                    172420 (217)%Z
                    empty)
                  196610 (0)%Z
                  (branch
                    empty
                    196622 (0)%Z
                    empty))))
            196626 (0)%Z
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      196738 (0)%Z
                      empty)
                    196766 (-93)%Z
                    empty)
                  196866 (0)%Z
                  (branch
                    empty
                    196878 (217)%Z
                    empty))
                229378 (0)%Z
                (branch
                  (branch
                    empty
                    229394 (93)%Z
                    empty)
                  229762 (217)%Z
                  (branch
                    empty
                    536870912 (0)%Z
                    empty)))
              536870914 (0)%Z
              (branch
                (branch
                  (branch
                    empty
                    536870916 (0)%Z
                    empty)
                  536870920 (0)%Z
                  (branch
                    empty
                    536870926 (0)%Z
                    empty))
                536870928 (0)%Z
                (branch
                  (branch
                    empty
                    536870930 (-1395)%Z
                    empty)
                  536870932 (1395)%Z
                  (branch
                    empty
                    536871040 (0)%Z
                    empty)))))
          536871042 (0)%Z
          (branch
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      536871044 (0)%Z
                      empty)
                    536871064 (0)%Z
                    empty)
                  536871070 (217)%Z
                  (branch
                    empty
                    536871168 (0)%Z
                    empty))
                536871170 (-1395)%Z
                (branch
                  (branch
                    empty
                    536871172 (1395)%Z
                    empty)
                  536871176 (1395)%Z
                  (branch
                    empty
                    536871182 (93)%Z
                    empty)))
              536903680 (0)%Z
              (branch
                (branch
                  (branch
                    empty
                    536903682 (0)%Z
                    empty)
                  536903696 (1395)%Z
                  (branch
                    empty
                    536903698 (837)%Z
                    empty))
                536904064 (0)%Z
                (branch
                  (branch
                    empty
                    536904066 (93)%Z
                    empty)
                  536944640 (0)%Z
                  (branch
                    empty
                    536944648 (0)%Z
                    empty))))
            536944656 (0)%Z
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      536944768 (0)%Z
                      empty)
                    536944792 (217)%Z
                    empty)
                  536944896 (0)%Z
                  (branch
                    empty
                    536944904 (93)%Z
                    empty))
                536977412 (0)%Z
                (branch
                  (branch
                    empty
                    536977428 (217)%Z
                    empty)
                  536977796 (-93)%Z
                  (branch
                    empty
                    537001984 (3255)%Z
                    empty)))
              537001988 (1860)%Z
              (branch
                (branch
                  (branch
                    empty
                    537002112 (1860)%Z
                    empty)
                  537002116 (1333)%Z
                  (branch
                    empty
                    537002256 (2325)%Z
                    empty))
                537002260 (1860)%Z
                (branch
                  (branch
                    empty
                    537034760 (2325)%Z
                    empty)
                  537035160 (558)%Z
                  (branch
                    empty
                    537075714 (930)%Z
                    empty)))))))
      537075842 (961)%Z
      (branch
        (branch
          (branch
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      537075986 (558)%Z
                      empty)
                    537108494 (961)%Z
                    empty)
                  537108894 (498)%Z
                  (branch
                    empty
                    4294967296 (0)%Z
                    empty))
                4294967298 (0)%Z
                (branch
                  (branch
                    empty
                    4294967300 (3255)%Z
                    empty)
                  4294967304 (0)%Z
                  (branch
                    empty
                    4294967310 (0)%Z
                    empty)))
              4294967312 (0)%Z
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      4294967314 (1395)%Z
                      empty)
                    4294967316 (0)%Z
                    empty)
                  4294967424 (3255)%Z
                  (branch
                    empty
                    4294967426 (0)%Z
                    empty))
                4294967428 (0)%Z
                (branch
                  (branch
                    empty
                    4294967448 (0)%Z
                    empty)
                  4294967454 (-310)%Z
                  (branch
                    empty
                    4294967552 (0)%Z
                    empty))))
            4294967554 (1395)%Z
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      4294967556 (0)%Z
                      empty)
                    4294967560 (0)%Z
                    empty)
                  4294967566 (124)%Z
                  (branch
                    empty
                    4294967568 (1860)%Z
                    empty))
                4294967572 (1333)%Z
                (branch
                  (branch
                    empty
                    4294975488 (0)%Z
                    empty)
                  4294975490 (1860)%Z
                  (branch
                    empty
                    4294975496 (0)%Z
                    empty)))
              4294975504 (1395)%Z
              (branch
                (branch
                  (branch
                    empty
                    4294975616 (0)%Z
                    empty)
                  4294975618 (1333)%Z
                  (branch
                    empty
                    4294975640 (124)%Z
                    empty))
                4294975744 (1395)%Z
                (branch
                  (branch
                    empty
                    4294975752 (-744)%Z
                    empty)
                  4294975762 (1860)%Z
                  (branch
                    empty
                    4295000064 (0)%Z
                    empty)))))
          4295000066 (0)%Z
          (branch
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      4295000072 (1860)%Z
                      empty)
                    4295000080 (0)%Z
                    empty)
                  4295000082 (-744)%Z
                  (branch
                    empty
                    4295000448 (0)%Z
                    empty))
                4295000450 (124)%Z
                (branch
                  (branch
                    empty
                    4295000472 (961)%Z
                    empty)
                  4295008260 (0)%Z
                  (branch
                    empty
                    4295008270 (961)%Z
                    empty)))
              4295008276 (124)%Z
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      4295008644 (-310)%Z
                      empty)
                    4295008670 (816)%Z
                    empty)
                  4295032832 (3255)%Z
                  (branch
                    empty
                    4295032836 (0)%Z
                    empty))
                4295032840 (0)%Z
                (branch
                  (branch
                    empty
                    4295032848 (0)%Z
                    empty)
                  4295032852 (1302)%Z
                  (branch
                    empty
                    4295032960 (0)%Z
                    empty))))
            4295032964 (1953)%Z
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      4295032984 (-434)%Z
                      empty)
                    4295033088 (0)%Z
                    empty)
                  4295033092 (1302)%Z
                  (branch
                    empty
                    4295033096 (868)%Z
                    empty))
                4295033104 (1333)%Z
                (branch
                  (branch
                    empty
                    4295033108 (1128)%Z
                    empty)
                  4295065600 (0)%Z
                  (branch
                    empty
                    4295065608 (1333)%Z
                    empty)))
              4295065616 (868)%Z
              (branch
                (branch
                  (branch
                    empty
                    4295065984 (-434)%Z
                    empty)
                  4295066008 (810)%Z
                  (branch
                    empty
                    562949953421312 (0)%Z
                    empty))
                562949953421314 (0)%Z
                (branch
                  (branch
                    empty
                    562949953421316 (0)%Z
                    empty)
                  562949953421320 (0)%Z
                  (branch
                    empty
                    562949953421326 (0)%Z
                    empty))))))
        562949953421328 (0)%Z
        (branch
          (branch
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      562949953421330 (1395)%Z
                      empty)
                    562949953421332 (0)%Z
                    empty)
                  562949953421440 (0)%Z
                  (branch
                    empty
                    562949953421442 (1395)%Z
                    empty))
                562949953421444 (0)%Z
                (branch
                  (branch
                    empty
                    562949953421464 (0)%Z
                    empty)
                  562949953421470 (-217)%Z
                  (branch
                    empty
                    562949953429504 (0)%Z
                    empty)))
              562949953429512 (1395)%Z
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      562949953429520 (1395)%Z
                      empty)
                    562949953429632 (1395)%Z
                    empty)
                  562949953429656 (-93)%Z
                  (branch
                    empty
                    562949953454080 (0)%Z
                    empty))
                562949953454082 (1395)%Z
                (branch
                  (branch
                    empty
                    562949953454096 (0)%Z
                    empty)
                  562949953454098 (-837)%Z
                  (branch
                    empty
                    562949953462276 (0)%Z
                    empty))))
            562949953462292 (-93)%Z
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      562949953486848 (0)%Z
                      empty)
                    562949953486852 (0)%Z
                    empty)
                  562949953486856 (-1395)%Z
                  (branch
                    empty
                    562949953486864 (0)%Z
                    empty))
                562949953486868 (868)%Z
                (branch
                  (branch
                    empty
                    562949953486976 (0)%Z
                    empty)
                  562949953486980 (1302)%Z
                  (branch
                    empty
                    562949953487000 (-124)%Z
                    empty)))
              562949953519616 (-1395)%Z
              (branch
                (branch
                  (branch
                    empty
                    562949953519632 (744)%Z
                    empty)
                  562950490292224 (0)%Z
                  (branch
                    empty
                    562950490292226 (0)%Z
                    empty))
                562950490292228 (0)%Z
                (branch
                  (branch
                    empty
                    562950490292232 (1395)%Z
                    empty)
                  562950490292238 (93)%Z
                  (branch
                    empty
                    562950490292240 (0)%Z
                    empty)))))
          562950490292242 (837)%Z
          (branch
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      562950490292244 (-744)%Z
                      empty)
                    562950490292352 (0)%Z
                    empty)
                  562950490292354 (744)%Z
                  (branch
                    empty
                    562950490292356 (-868)%Z
                    empty))
                562950490292376 (-93)%Z
                (branch
                  (branch
                    empty
                    562950490292382 (-177)%Z
                    empty)
                  562950490324992 (1395)%Z
                  (branch
                    empty
                    562950490324994 (837)%Z
                    empty)))
              562950490325008 (-837)%Z
              (branch
                (branch
                  (branch
                    empty
                    562950490325010 (-675)%Z
                    empty)
                  562950490365952 (0)%Z
                  (branch
                    empty
                    562950490365960 (93)%Z
                    empty))
                562950490365968 (93)%Z
                (branch
                  (branch
                    empty
                    562950490366080 (-124)%Z
                    empty)
                  562950490366104 (-177)%Z
                  (branch
                    empty
                    562950490398724 (217)%Z
                    empty))))
            562950490398740 (-177)%Z
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      562954248519680 (0)%Z
                      empty)
                    562954248519684 (0)%Z
                    empty)
                  562954248519688 (0)%Z
                  (branch
                    empty
                    562954248519696 (0)%Z
                    empty))
                562954248519700 (124)%Z
                (branch
                  (branch
                    empty
                    562954248519808 (0)%Z
                    empty)
                  562954248519812 (434)%Z
                  (branch
                    empty
                    562954248519832 (-217)%Z
                    empty)))
              562954248527872 (0)%Z
              (branch
                (branch
                  (branch
                    empty
                    562954248527880 (93)%Z
                    empty)
                  562954248527888 (93)%Z
                  (branch
                    empty
                    562954248528000 (-124)%Z
                    empty))
                562954248528024 (-177)%Z
                (branch
                  (branch
                    empty
                    562954248552448 (0)%Z
                    empty)
                  562954248552464 (-93)%Z
                  (branch
                    empty
                    562954248560644 (217)%Z
                    empty))))))))
    562954248560660 (-177)%Z
    (branch
      (branch
        (branch
          (branch
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      562954248585218 (0)%Z
                      empty)
                    562954248585230 (-93)%Z
                    empty)
                  562954248585234 (217)%Z
                  (branch
                    empty
                    562954248585346 (310)%Z
                    empty))
                562954248585374 (153)%Z
                (branch
                  (branch
                    empty
                    562954248617986 (217)%Z
                    empty)
                  562954248618002 (-177)%Z
                  (branch
                    empty
                    144115188075855872 (0)%Z
                    empty)))
              144115188075855874 (0)%Z
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      144115188075855876 (3255)%Z
                      empty)
                    144115188075855880 (0)%Z
                    empty)
                  144115188075855886 (0)%Z
                  (branch
                    empty
                    144115188075856000 (3255)%Z
                    empty))
                144115188075856002 (0)%Z
                (branch
                  (branch
                    empty
                    144115188075856004 (0)%Z
                    empty)
                  144115188075864064 (0)%Z
                  (branch
                    empty
                    144115188075864066 (1860)%Z
                    empty))))
            144115188075864072 (0)%Z
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      144115188075864192 (0)%Z
                      empty)
                    144115188075864194 (1333)%Z
                    empty)
                  144115188075888640 (0)%Z
                  (branch
                    empty
                    144115188075888642 (0)%Z
                    empty))
                144115188075888648 (1860)%Z
                (branch
                  (branch
                    empty
                    144115188075896836 (0)%Z
                    empty)
                  144115188075896846 (961)%Z
                  (branch
                    empty
                    144115188075921408 (3255)%Z
                    empty)))
              144115188075921412 (0)%Z
              (branch
                (branch
                  (branch
                    empty
                    144115188075921416 (0)%Z
                    empty)
                  144115188075921536 (0)%Z
                  (branch
                    empty
                    144115188075921540 (1953)%Z
                    empty))
                144115188075954176 (0)%Z
                (branch
                  (branch
                    empty
                    144115188075954184 (1333)%Z
                    empty)
                  144115188075986944 (0)%Z
                  (branch
                    empty
                    144115188075986948 (0)%Z
                    empty)))))
          144115188075986952 (1395)%Z
          (branch
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      144115188075987072 (0)%Z
                      empty)
                    144115188075987076 (-1302)%Z
                    empty)
                  144115188075995136 (0)%Z
                  (branch
                    empty
                    144115188075995144 (744)%Z
                    empty))
                144115188075995264 (868)%Z
                (branch
                  (branch
                    empty
                    144115188076019712 (1395)%Z
                    empty)
                  144115188076027908 (-124)%Z
                  (branch
                    empty
                    144115188076052482 (0)%Z
                    empty)))
              144115188076052494 (310)%Z
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      144115188076052610 (-434)%Z
                      empty)
                    144115188076085250 (-124)%Z
                    empty)
                  144115188612726784 (0)%Z
                  (branch
                    empty
                    144115188612726786 (0)%Z
                    empty))
                144115188612726788 (0)%Z
                (branch
                  (branch
                    empty
                    144115188612726792 (1395)%Z
                    empty)
                  144115188612726798 (-124)%Z
                  (branch
                    empty
                    144115188612726912 (0)%Z
                    empty))))
            144115188612726914 (868)%Z
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      144115188612726916 (-1302)%Z
                      empty)
                    144115188612759552 (1395)%Z
                    empty)
                  144115188612759554 (744)%Z
                  (branch
                    empty
                    144115188612800512 (0)%Z
                    empty))
                144115188612800520 (-124)%Z
                (branch
                  (branch
                    empty
                    144115188612800640 (-434)%Z
                    empty)
                  144115188612833284 (310)%Z
                  (branch
                    empty
                    144115188612857856 (1860)%Z
                    empty)))
              144115188612857860 (1333)%Z
              (branch
                (branch
                  (branch
                    empty
                    144115188612857984 (1333)%Z
                    empty)
                  144115188612857988 (1128)%Z
                  (branch
                    empty
                    144115188612890632 (1860)%Z
                    empty))
                144115188612931586 (961)%Z
                (branch
                  (branch
                    empty
                    144115188612931714 (810)%Z
                    empty)
                  144115188612964366 (816)%Z
                  (branch
                    empty
                    144115192370823168 (3255)%Z
                    empty))))))
        144115192370823170 (0)%Z
        (branch
          (branch
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      144115192370823172 (0)%Z
                      empty)
                    144115192370823176 (0)%Z
                    empty)
                  144115192370823182 (434)%Z
                  (branch
                    empty
                    144115192370823296 (0)%Z
                    empty))
                144115192370823298 (-1302)%Z
                (branch
                  (branch
                    empty
                    144115192370823300 (1953)%Z
                    empty)
                  144115192370831360 (0)%Z
                  (branch
                    empty
                    144115192370831362 (1333)%Z
                    empty)))
              144115192370831368 (-868)%Z
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      144115192370831488 (-1302)%Z
                      empty)
                    144115192370831490 (1128)%Z
                    empty)
                  144115192370855936 (0)%Z
                  (branch
                    empty
                    144115192370855938 (-868)%Z
                    empty))
                144115192370855944 (1333)%Z
                (branch
                  (branch
                    empty
                    144115192370864132 (434)%Z
                    empty)
                  144115192370864142 (810)%Z
                  (branch
                    empty
                    144115192370888704 (0)%Z
                    empty))))
            144115192370888708 (1953)%Z
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      144115192370888712 (1302)%Z
                      empty)
                    144115192370888832 (1953)%Z
                    empty)
                  144115192370888836 (-1680)%Z
                  (branch
                    empty
                    144115192370921472 (1302)%Z
                    empty))
                144115192370921480 (1128)%Z
                (branch
                  (branch
                    empty
                    144678138029277440 (0)%Z
                    empty)
                  144678138029277442 (0)%Z
                  (branch
                    empty
                    144678138029277444 (0)%Z
                    empty)))
              144678138029277448 (0)%Z
              (branch
                (branch
                  (branch
                    empty
                    144678138029277454 (-217)%Z
                    empty)
                  144678138029285632 (0)%Z
                  (branch
                    empty
                    144678138029285640 (-93)%Z
                    empty))
                144678138029310336 (0)%Z
                (branch
                  (branch
                    empty
                    144678138029310338 (-217)%Z
                    empty)
                  144678138029318532 (93)%Z
                  (branch
                    empty
                    144678138029342976 (0)%Z
                    empty)))))
          144678138029342980 (-434)%Z
          (branch
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      144678138029342984 (-124)%Z
                      empty)
                    144678138029375872 (310)%Z
                    empty)
                  144678138566148352 (0)%Z
                  (branch
                    empty
                    144678138566148354 (93)%Z
                    empty))
                144678138566148356 (124)%Z
                (branch
                  (branch
                    empty
                    144678138566148360 (-93)%Z
                    empty)
                  144678138566148366 (-177)%Z
                  (branch
                    empty
                    144678138566181248 (-217)%Z
                    empty)))
              144678138566181250 (-177)%Z
              (branch
                (branch
                  (branch
                    empty
                    144678138566222080 (217)%Z
                    empty)
                  144678138566222088 (-177)%Z
                  (branch
                    empty
                    144678138566254980 (153)%Z
                    empty))
                144678142324375808 (0)%Z
                (branch
                  (branch
                    empty
                    144678142324375812 (-310)%Z
                    empty)
                  144678142324375816 (-217)%Z
                  (branch
                    empty
                    144678142324384000 (217)%Z
                    empty))))
            144678142324384008 (-177)%Z
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      144678142324408704 (93)%Z
                      empty)
                    144678142324416900 (153)%Z
                    empty)
                  144678142324441346 (-93)%Z
                  (branch
                    empty
                    144678142324441358 (153)%Z
                    empty))
                144678142324474242 (153)%Z
                (branch
                  (branch
                    empty
                    2305843009213693952 (0)%Z
                    empty)
                  2305843009213693954 (0)%Z
                  (branch
                    empty
                    2305843009213693956 (0)%Z
                    empty)))
              2305843009213693960 (0)%Z
              (branch
                (branch
                  (branch
                    empty
                    2305843009213693966 (0)%Z
                    empty)
                  2305843009213694080 (0)%Z
                  (branch
                    empty
                    2305843009213694082 (1395)%Z
                    empty))
                2305843009213694084 (0)%Z
                (branch
                  (branch
                    empty
                    2305843009213694208 (0)%Z
                    empty)
                  2305843009213694210 (1395)%Z
                  (branch
                    empty
                    2305843009213694212 (0)%Z
                    empty)))))))
      2305843009213694216 (0)%Z
      (branch
        (branch
          (branch
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      2305843009213694222 (-93)%Z
                      empty)
                    2305843009213702144 (0)%Z
                    empty)
                  2305843009213702152 (1395)%Z
                  (branch
                    empty
                    2305843009213702272 (1395)%Z
                    empty))
                2305843009213702400 (1395)%Z
                (branch
                  (branch
                    empty
                    2305843009213702408 (-837)%Z
                    empty)
                  2305843009213726720 (0)%Z
                  (branch
                    empty
                    2305843009213726722 (1395)%Z
                    empty)))
              2305843009213727104 (0)%Z
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      2305843009213727106 (-93)%Z
                      empty)
                    2305843009213734916 (0)%Z
                    empty)
                  2305843009213735300 (-217)%Z
                  (branch
                    empty
                    2305843009213759488 (0)%Z
                    empty))
                2305843009213759492 (0)%Z
                (branch
                  (branch
                    empty
                    2305843009213759496 (-1395)%Z
                    empty)
                  2305843009213759616 (0)%Z
                  (branch
                    empty
                    2305843009213759620 (1302)%Z
                    empty))))
            2305843009213759744 (0)%Z
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      2305843009213759748 (868)%Z
                      empty)
                    2305843009213759752 (744)%Z
                    empty)
                  2305843009213792256 (-1395)%Z
                  (branch
                    empty
                    2305843009213792640 (-124)%Z
                    empty))
                2305843009213825024 (0)%Z
                (branch
                  (branch
                    empty
                    2305843009213825028 (0)%Z
                    empty)
                  2305843009213825032 (1395)%Z
                  (branch
                    empty
                    2305843009213825152 (0)%Z
                    empty)))
              2305843009213825156 (-868)%Z
              (branch
                (branch
                  (branch
                    empty
                    2305843009213825280 (0)%Z
                    empty)
                  2305843009213825284 (-744)%Z
                  (branch
                    empty
                    2305843009213825288 (-837)%Z
                    empty))
                2305843009213833216 (0)%Z
                (branch
                  (branch
                    empty
                    2305843009213833224 (837)%Z
                    empty)
                  2305843009213833344 (744)%Z
                  (branch
                    empty
                    2305843009213833472 (837)%Z
                    empty)))))
          2305843009213833480 (-675)%Z
          (branch
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      2305843009213857792 (1395)%Z
                      empty)
                    2305843009213858176 (-93)%Z
                    empty)
                  2305843009213865988 (93)%Z
                  (branch
                    empty
                    2305843009213866372 (-177)%Z
                    empty))
                2305843009213890562 (0)%Z
                (branch
                  (branch
                    empty
                    2305843009213890574 (217)%Z
                    empty)
                  2305843009213890690 (-124)%Z
                  (branch
                    empty
                    2305843009213890818 (93)%Z
                    empty)))
              2305843009213890830 (-177)%Z
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      2305843009213923330 (93)%Z
                      empty)
                    2305843009213923714 (-177)%Z
                    empty)
                  2305843014045532160 (0)%Z
                  (branch
                    empty
                    2305843014045532162 (0)%Z
                    empty))
                2305843014045532164 (0)%Z
                (branch
                  (branch
                    empty
                    2305843014045532168 (0)%Z
                    empty)
                  2305843014045532174 (217)%Z
                  (branch
                    empty
                    2305843014045532288 (0)%Z
                    empty))))
            2305843014045532290 (-124)%Z
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      2305843014045532292 (434)%Z
                      empty)
                    2305843014045532416 (0)%Z
                    empty)
                  2305843014045532418 (93)%Z
                  (branch
                    empty
                    2305843014045532420 (124)%Z
                    empty))
                2305843014045532424 (-93)%Z
                (branch
                  (branch
                    empty
                    2305843014045532430 (-177)%Z
                    empty)
                  2305843014045564928 (0)%Z
                  (branch
                    empty
                    2305843014045564930 (93)%Z
                    empty)))
              2305843014045565312 (-217)%Z
              (branch
                (branch
                  (branch
                    empty
                    2305843014045565314 (-177)%Z
                    empty)
                  2305843014045605888 (0)%Z
                  (branch
                    empty
                    2305843014045605896 (217)%Z
                    empty))
                2305843014045606016 (310)%Z
                (branch
                  (branch
                    empty
                    2305843014045606144 (217)%Z
                    empty)
                  2305843014045606152 (-177)%Z
                  (branch
                    empty
                    2305843014045638660 (-93)%Z
                    empty))))))
        2305843014045639044 (153)%Z
        (branch
          (branch
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      2306405959167115264 (3255)%Z
                      empty)
                    2306405959167115268 (1860)%Z
                    empty)
                  2306405959167115392 (1860)%Z
                  (branch
                    empty
                    2306405959167115396 (1333)%Z
                    empty))
                2306405959167123458 (2325)%Z
                (branch
                  (branch
                    empty
                    2306405959167123586 (1860)%Z
                    empty)
                  2306405959167148040 (2325)%Z
                  (branch
                    empty
                    2306405959167156238 (558)%Z
                    empty)))
              2306405959167180800 (1860)%Z
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      2306405959167180804 (1333)%Z
                      empty)
                    2306405959167180928 (1333)%Z
                    empty)
                  2306405959167180932 (1128)%Z
                  (branch
                    empty
                    2306405959167213576 (1860)%Z
                    empty))
                2306405963999084544 (930)%Z
                (branch
                  (branch
                    empty
                    2306405963999084548 (961)%Z
                    empty)
                  2306405963999084672 (961)%Z
                  (branch
                    empty
                    2306405963999084676 (810)%Z
                    empty))))
            2306405963999117320 (558)%Z
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      2306405963999158274 (961)%Z
                      empty)
                    2306405963999158402 (816)%Z
                    empty)
                  2306405963999191054 (498)%Z
                  (branch
                    empty
                    2449958197289549840 (0)%Z
                    empty))
                2449958197289549842 (0)%Z
                (branch
                  (branch
                    empty
                    2449958197289549844 (0)%Z
                    empty)
                  2449958197289549976 (0)%Z
                  (branch
                    empty
                    2449958197289549982 (93)%Z
                    empty)))
              2449958197289558032 (0)%Z
              (branch
                (branch
                  (branch
                    empty
                    2449958197289558168 (-217)%Z
                    empty)
                  2449958197289582608 (0)%Z
                  (branch
                    empty
                    2449958197289582610 (-93)%Z
                    empty))
                2449958197289590804 (-217)%Z
                (branch
                  (branch
                    empty
                    2449958197289615376 (0)%Z
                    empty)
                  2449958197289615380 (-434)%Z
                  (branch
                    empty
                    2449958197289615512 (310)%Z
                    empty)))))
          2449958197289648144 (-124)%Z
          (branch
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      2449958197289680912 (0)%Z
                      empty)
                    2449958197289680916 (124)%Z
                    empty)
                  2449958197289681048 (-217)%Z
                  (branch
                    empty
                    2449958197289689104 (93)%Z
                    empty))
                2449958197289689240 (-177)%Z
                (branch
                  (branch
                    empty
                    2449958197289713680 (-93)%Z
                    empty)
                  2449958197289721876 (-177)%Z
                  (branch
                    empty
                    2449958197289746450 (217)%Z
                    empty)))
              2449958197289746590 (153)%Z
              (branch
                (branch
                  (branch
                    empty
                    2449958197289779218 (-177)%Z
                    empty)
                  2449958202121388048 (0)%Z
                  (branch
                    empty
                    2449958202121388050 (217)%Z
                    empty))
                2449958202121388052 (-310)%Z
                (branch
                  (branch
                    empty
                    2449958202121388184 (93)%Z
                    empty)
                  2449958202121388190 (153)%Z
                  (branch
                    empty
                    2449958202121420816 (-217)%Z
                    empty))))
            2449958202121420818 (-177)%Z
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      2449958202121461776 (-93)%Z
                      empty)
                    2449958202121461912 (153)%Z
                    empty)
                  2449958202121494548 (153)%Z
                  (branch
                    empty
                    2450521147242971408 (930)%Z
                    empty))
                2450521147242971412 (961)%Z
                (branch
                  (branch
                    empty
                    2450521147242979602 (558)%Z
                    empty)
                  2450521147243004312 (961)%Z
                  (branch
                    empty
                    2450521147243012510 (498)%Z
                    empty)))
              2450521147243036944 (961)%Z
              (branch
                (branch
                  (branch
                    empty
                    2450521147243036948 (810)%Z
                    empty)
                  2450521147243069848 (816)%Z
                  (branch
                    empty
                    2450521152074940688 (961)%Z
                    empty))
                2450521152074940692 (816)%Z
                (branch
                  (branch
                    empty
                    2450521152074973592 (498)%Z
                    empty)
                  2450521152075014418 (498)%Z
                  (branch
                    empty
                    2450521152075047326 (370)%Z
                    empty))))))))).

(** Chord key 0x3737373737. *)
Definition states5_2 : Tree :=
  (branch
    (branch
      (branch
        (branch
          (branch
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      0 (9765)%Z
                      empty)
                    2 (0)%Z
                    empty)
                  4 (0)%Z
                  (branch
                    empty
                    8 (0)%Z
                    empty))
                14 (0)%Z
                (branch
                  (branch
                    empty
                    16 (0)%Z
                    empty)
                  18 (3255)%Z
                  (branch
                    empty
                    20 (0)%Z
                    empty)))
              128 (0)%Z
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      130 (0)%Z
                      empty)
                    132 (3255)%Z
                    empty)
                  152 (0)%Z
                  (branch
                    empty
                    158 (-930)%Z
                    empty))
                256 (0)%Z
                (branch
                  (branch
                    empty
                    258 (0)%Z
                    empty)
                  260 (0)%Z
                  (branch
                    empty
                    264 (0)%Z
                    empty))))
            270 (0)%Z
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      272 (0)%Z
                      empty)
                    276 (0)%Z
                    empty)
                  8192 (0)%Z
                  (branch
                    empty
                    8194 (0)%Z
                    empty))
                8200 (0)%Z
                (branch
                  (branch
                    empty
                    8208 (0)%Z
                    empty)
                  8320 (0)%Z
                  (branch
                    empty
                    8322 (0)%Z
                    empty)))
              8344 (0)%Z
              (branch
                (branch
                  (branch
                    empty
                    8448 (3255)%Z
                    empty)
                  8456 (-1860)%Z
                  (branch
                    empty
                    8466 (2325)%Z
                    empty))
                32768 (0)%Z
                (branch
                  (branch
                    empty
                    32770 (0)%Z
                    empty)
                  32776 (3255)%Z
                  (branch
                    empty
                    32784 (0)%Z
                    empty)))))
          32786 (-1860)%Z
          (branch
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      33152 (0)%Z
                      empty)
                    33154 (0)%Z
                    empty)
                  33176 (0)%Z
                  (branch
                    empty
                    40964 (0)%Z
                    empty))
                40974 (0)%Z
                (branch
                  (branch
                    empty
                    40980 (0)%Z
                    empty)
                  41348 (-930)%Z
                  (branch
                    empty
                    41374 (961)%Z
                    empty)))
              65536 (0)%Z
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      65538 (0)%Z
                      empty)
                    65540 (0)%Z
                    empty)
                  65544 (0)%Z
                  (branch
                    empty
                    65550 (0)%Z
                    empty))
                65552 (0)%Z
                (branch
                  (branch
                    empty
                    65556 (1395)%Z
                    empty)
                  65664 (0)%Z
                  (branch
                    empty
                    65666 (1395)%Z
                    empty))))
            65688 (0)%Z
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      65792 (0)%Z
                      empty)
                    65794 (1395)%Z
                    empty)
                  65796 (0)%Z
                  (branch
                    empty
                    65800 (0)%Z
                    empty))
                65806 (-93)%Z
                (branch
                  (branch
                    empty
                    65808 (1395)%Z
                    empty)
                  65812 (837)%Z
                  (branch
                    empty
                    98304 (0)%Z
                    empty)))
              98306 (1395)%Z
              (branch
                (branch
                  (branch
                    empty
                    98312 (0)%Z
                    empty)
                  98320 (1395)%Z
                  (branch
                    empty
                    98688 (0)%Z
                    empty))
                98690 (-93)%Z
                (branch
                  (branch
                    empty
                    98712 (217)%Z
                    empty)
                  2097152 (0)%Z
                  (branch
                    empty
                    2097154 (0)%Z
                    empty))))))
        2097156 (0)%Z
        (branch
          (branch
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      2097160 (0)%Z
                      empty)
                    2097166 (0)%Z
                    empty)
                  2097168 (0)%Z
                  (branch
                    empty
                    2097172 (1395)%Z
                    empty))
                2097280 (0)%Z
                (branch
                  (branch
                    empty
                    2097282 (1395)%Z
                    empty)
                  2097304 (0)%Z
                  (branch
                    empty
                    2105344 (0)%Z
                    empty)))
              2105346 (1395)%Z
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      2105352 (0)%Z
                      empty)
                    2105360 (1395)%Z
                    empty)
                  2105472 (0)%Z
                  (branch
                    empty
                    2105474 (837)%Z
                    empty))
                2105496 (-93)%Z
                (branch
                  (branch
                    empty
                    2129920 (0)%Z
                    empty)
                  2129922 (1395)%Z
                  (branch
                    empty
                    2129928 (0)%Z
                    empty))))
            2129936 (1395)%Z
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      2138116 (0)%Z
                      empty)
                    2138126 (217)%Z
                    empty)
                  2138132 (-93)%Z
                  (branch
                    empty
                    2162688 (3255)%Z
                    empty))
                2162696 (-1860)%Z
                (branch
                  (branch
                    empty
                    2162706 (2325)%Z
                    empty)
                  2162820 (2325)%Z
                  (branch
                    empty
                    2162846 (-558)%Z
                    empty)))
              2195456 (-1860)%Z
              (branch
                (branch
                  (branch
                    empty
                    2195464 (1333)%Z
                    empty)
                  2195474 (-1860)%Z
                  (branch
                    empty
                    536870912 (0)%Z
                    empty))
                536870914 (0)%Z
                (branch
                  (branch
                    empty
                    536870916 (0)%Z
                    empty)
                  536870920 (3255)%Z
                  (branch
                    empty
                    536870926 (0)%Z
                    empty)))))
          536870928 (0)%Z
          (branch
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      536870930 (-1860)%Z
                      empty)
                    536870932 (0)%Z
                    empty)
                  536871040 (0)%Z
                  (branch
                    empty
                    536871042 (0)%Z
                    empty))
                536871044 (-1860)%Z
                (branch
                  (branch
                    empty
                    536871064 (0)%Z
                    empty)
                  536871070 (961)%Z
                  (branch
                    empty
                    536903680 (3255)%Z
                    empty)))
              536903682 (0)%Z
              (branch
                (branch
                  (branch
                    empty
                    536903688 (0)%Z
                    empty)
                  536903696 (0)%Z
                  (branch
                    empty
                    536903698 (1333)%Z
                    empty))
                536944640 (0)%Z
                (branch
                  (branch
                    empty
                    536944642 (0)%Z
                    empty)
                  536944648 (0)%Z
                  (branch
                    empty
                    536944656 (0)%Z
                    empty))))
            536944768 (0)%Z
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      536944770 (-93)%Z
                      empty)
                    536944792 (217)%Z
                    empty)
                  536977412 (0)%Z
                  (branch
                    empty
                    536977422 (93)%Z
                    empty))
                536977428 (217)%Z
                (branch
                  (branch
                    empty
                    538968320 (0)%Z
                    empty)
                  538968322 (0)%Z
                  (branch
                    empty
                    538968324 (0)%Z
                    empty)))
              538968328 (0)%Z
              (branch
                (branch
                  (branch
                    empty
                    538968334 (217)%Z
                    empty)
                  538968336 (0)%Z
                  (branch
                    empty
                    538968340 (-93)%Z
                    empty))
                539001216 (0)%Z
                (branch
                  (branch
                    empty
                    539001218 (217)%Z
                    empty)
                  539001240 (93)%Z
                  (branch
                    empty
                    539042048 (-930)%Z
                    empty)))))))
      539042056 (961)%Z
      (branch
        (branch
          (branch
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      539042066 (-558)%Z
                      empty)
                    539074948 (961)%Z
                    empty)
                  539074974 (-498)%Z
                  (branch
                    empty
                    4294967296 (0)%Z
                    empty))
                4294967300 (0)%Z
                (branch
                  (branch
                    empty
                    4294967304 (0)%Z
                    empty)
                  4294967312 (0)%Z
                  (branch
                    empty
                    4294967316 (0)%Z
                    empty)))
              4294967424 (0)%Z
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      4294967448 (0)%Z
                      empty)
                    4294967552 (0)%Z
                    empty)
                  4294967556 (1395)%Z
                  (branch
                    empty
                    4294967560 (1395)%Z
                    empty))
                4294967568 (1395)%Z
                (branch
                  (branch
                    empty
                    4294967572 (837)%Z
                    empty)
                  4294975488 (0)%Z
                  (branch
                    empty
                    4294975496 (1395)%Z
                    empty))))
            4294975504 (1395)%Z
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      4294975616 (1395)%Z
                      empty)
                    4294975640 (-93)%Z
                    empty)
                  4295000064 (0)%Z
                  (branch
                    empty
                    4295000072 (0)%Z
                    empty))
                4295000080 (0)%Z
                (branch
                  (branch
                    empty
                    4295000448 (0)%Z
                    empty)
                  4295000472 (217)%Z
                  (branch
                    empty
                    4295008260 (0)%Z
                    empty)))
              4295008276 (-93)%Z
              (branch
                (branch
                  (branch
                    empty
                    4295032832 (0)%Z
                    empty)
                  4295032836 (1395)%Z
                  (branch
                    empty
                    4295032840 (0)%Z
                    empty))
                4295032848 (0)%Z
                (branch
                  (branch
                    empty
                    4295032852 (837)%Z
                    empty)
                  4295032960 (1395)%Z
                  (branch
                    empty
                    4295032984 (-93)%Z
                    empty)))))
          4295033088 (0)%Z
          (branch
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      4295033092 (837)%Z
                      empty)
                    4295033096 (744)%Z
                    empty)
                  4295033104 (837)%Z
                  (branch
                    empty
                    4295033108 (675)%Z
                    empty))
                4295065600 (0)%Z
                (branch
                  (branch
                    empty
                    4295065608 (868)%Z
                    empty)
                  4295065616 (744)%Z
                  (branch
                    empty
                    4295065984 (-93)%Z
                    empty)))
              4295066008 (177)%Z
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      4831838208 (0)%Z
                      empty)
                    4831838212 (1395)%Z
                    empty)
                  4831838216 (0)%Z
                  (branch
                    empty
                    4831838224 (0)%Z
                    empty))
                4831838228 (744)%Z
                (branch
                  (branch
                    empty
                    4831838336 (1395)%Z
                    empty)
                  4831838360 (124)%Z
                  (branch
                    empty
                    4831870976 (0)%Z
                    empty))))
            4831870984 (1302)%Z
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      4831870992 (868)%Z
                      empty)
                    4831911936 (0)%Z
                    empty)
                  4831911944 (124)%Z
                  (branch
                    empty
                    4831911952 (-93)%Z
                    empty))
                4831912064 (-93)%Z
                (branch
                  (branch
                    empty
                    4831912088 (177)%Z
                    empty)
                  4831944708 (217)%Z
                  (branch
                    empty
                    4831944724 (177)%Z
                    empty)))
              8589934592 (0)%Z
              (branch
                (branch
                  (branch
                    empty
                    8589934596 (0)%Z
                    empty)
                  8589934600 (3255)%Z
                  (branch
                    empty
                    8589934720 (0)%Z
                    empty))
                8589934724 (-1860)%Z
                (branch
                  (branch
                    empty
                    8589934848 (0)%Z
                    empty)
                  8589934852 (0)%Z
                  (branch
                    empty
                    8589934856 (0)%Z
                    empty))))))
        8589942784 (0)%Z
        (branch
          (branch
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      8589942792 (0)%Z
                      empty)
                    8589942912 (0)%Z
                    empty)
                  8589943040 (-1860)%Z
                  (branch
                    empty
                    8589943048 (1333)%Z
                    empty))
                8589967360 (3255)%Z
                (branch
                  (branch
                    empty
                    8589967368 (0)%Z
                    empty)
                  8589967744 (0)%Z
                  (branch
                    empty
                    8589975556 (0)%Z
                    empty)))
              8589975940 (961)%Z
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      8590000128 (0)%Z
                      empty)
                    8590000132 (1395)%Z
                    empty)
                  8590000136 (0)%Z
                  (branch
                    empty
                    8590000256 (1395)%Z
                    empty))
                8590000384 (0)%Z
                (branch
                  (branch
                    empty
                    8590000388 (744)%Z
                    empty)
                  8590000392 (868)%Z
                  (branch
                    empty
                    8590032896 (0)%Z
                    empty))))
            8590032904 (1302)%Z
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      8590033280 (124)%Z
                      empty)
                    8592031744 (0)%Z
                    empty)
                  8592031748 (1395)%Z
                  (branch
                    empty
                    8592031752 (0)%Z
                    empty))
                8592031872 (1395)%Z
                (branch
                  (branch
                    empty
                    8592039936 (0)%Z
                    empty)
                  8592039944 (868)%Z
                  (branch
                    empty
                    8592040064 (744)%Z
                    empty)))
              8592064512 (0)%Z
              (branch
                (branch
                  (branch
                    empty
                    8592064520 (1302)%Z
                    empty)
                  8592072708 (124)%Z
                  (branch
                    empty
                    8592097280 (-1860)%Z
                    empty))
                8592097288 (1333)%Z
                (branch
                  (branch
                    empty
                    8592097412 (-1860)%Z
                    empty)
                  8592130048 (1333)%Z
                  (branch
                    empty
                    8592130056 (-1128)%Z
                    empty)))))
          9126805504 (3255)%Z
          (branch
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      9126805508 (0)%Z
                      empty)
                    9126805512 (0)%Z
                    empty)
                  9126805632 (0)%Z
                  (branch
                    empty
                    9126805636 (1333)%Z
                    empty))
                9126838272 (0)%Z
                (branch
                  (branch
                    empty
                    9126838280 (1953)%Z
                    empty)
                  9126879232 (0)%Z
                  (branch
                    empty
                    9126879240 (434)%Z
                    empty)))
              9126879360 (124)%Z
              (branch
                (branch
                  (branch
                    empty
                    9126912004 (310)%Z
                    empty)
                  9128902912 (0)%Z
                  (branch
                    empty
                    9128902916 (124)%Z
                    empty))
                9128902920 (434)%Z
                (branch
                  (branch
                    empty
                    9128935808 (310)%Z
                    empty)
                  9128976640 (961)%Z
                  (branch
                    empty
                    9128976648 (-810)%Z
                    empty))))
            9129009540 (-816)%Z
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      12884901890 (0)%Z
                      empty)
                    12884901902 (0)%Z
                    empty)
                  12884902018 (0)%Z
                  (branch
                    empty
                    12884902146 (0)%Z
                    empty))
                12884902158 (217)%Z
                (branch
                  (branch
                    empty
                    12884910082 (0)%Z
                    empty)
                  12884910210 (-93)%Z
                  (branch
                    empty
                    12884934658 (0)%Z
                    empty)))
              12884935042 (217)%Z
              (branch
                (branch
                  (branch
                    empty
                    12884942862 (93)%Z
                    empty)
                  12884967426 (0)%Z
                  (branch
                    empty
                    12884967438 (217)%Z
                    empty))
                12884967554 (-93)%Z
                (branch
                  (branch
                    empty
                    12884967682 (-93)%Z
                    empty)
                  12884967694 (177)%Z
                  (branch
                    empty
                    12885000194 (124)%Z
                    empty))))))))
    12885000578 (177)%Z
    (branch
      (branch
        (branch
          (branch
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      13421772802 (0)%Z
                      empty)
                    13421772814 (310)%Z
                    empty)
                  13421772930 (124)%Z
                  (branch
                    empty
                    13421805570 (434)%Z
                    empty))
                13421846530 (217)%Z
                (branch
                  (branch
                    empty
                    13421846658 (177)%Z
                    empty)
                  13421879310 (-153)%Z
                  (branch
                    empty
                    137438953472 (0)%Z
                    empty)))
              137438953474 (0)%Z
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      137438953476 (0)%Z
                      empty)
                    137438953480 (0)%Z
                    empty)
                  137438953486 (0)%Z
                  (branch
                    empty
                    137438953600 (0)%Z
                    empty))
                137438953602 (0)%Z
                (branch
                  (branch
                    empty
                    137438953728 (0)%Z
                    empty)
                  137438953730 (1395)%Z
                  (branch
                    empty
                    137438953732 (1395)%Z
                    empty))))
            137438953736 (1395)%Z
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      137438953742 (-93)%Z
                      empty)
                    137438961664 (0)%Z
                    empty)
                  137438961666 (1395)%Z
                  (branch
                    empty
                    137438961672 (1395)%Z
                    empty))
                137438961792 (1395)%Z
                (branch
                  (branch
                    empty
                    137438961794 (837)%Z
                    empty)
                  137438986240 (0)%Z
                  (branch
                    empty
                    137438986242 (0)%Z
                    empty)))
              137438986248 (0)%Z
              (branch
                (branch
                  (branch
                    empty
                    137438986624 (0)%Z
                    empty)
                  137438986626 (-93)%Z
                  (branch
                    empty
                    137438994436 (0)%Z
                    empty))
                137438994446 (217)%Z
                (branch
                  (branch
                    empty
                    137441050624 (0)%Z
                    empty)
                  137441050626 (0)%Z
                  (branch
                    empty
                    137441050628 (1395)%Z
                    empty)))))
          137441050632 (0)%Z
          (branch
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      137441050638 (-93)%Z
                      empty)
                    137441050752 (1395)%Z
                    empty)
                  137441050754 (837)%Z
                  (branch
                    empty
                    137441058816 (0)%Z
                    empty))
                137441058818 (837)%Z
                (branch
                  (branch
                    empty
                    137441058824 (744)%Z
                    empty)
                  137441058944 (837)%Z
                  (branch
                    empty
                    137441058946 (675)%Z
                    empty)))
              137441083392 (0)%Z
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      137441083394 (744)%Z
                      empty)
                    137441083400 (868)%Z
                    empty)
                  137441091588 (-93)%Z
                  (branch
                    empty
                    137441091598 (177)%Z
                    empty))
                137975824384 (0)%Z
                (branch
                  (branch
                    empty
                    137975824386 (0)%Z
                    empty)
                  137975824388 (1395)%Z
                  (branch
                    empty
                    137975824392 (0)%Z
                    empty))))
            137975824398 (124)%Z
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      137975824512 (1395)%Z
                      empty)
                    137975824514 (744)%Z
                    empty)
                  137975857152 (0)%Z
                  (branch
                    empty
                    137975857154 (868)%Z
                    empty))
                137975857160 (1302)%Z
                (branch
                  (branch
                    empty
                    137977921792 (0)%Z
                    empty)
                  137977921794 (-93)%Z
                  (branch
                    empty
                    137977921796 (-93)%Z
                    empty)))
              137977921800 (124)%Z
              (branch
                (branch
                  (branch
                    empty
                    137977921806 (177)%Z
                    empty)
                  137977954688 (217)%Z
                  (branch
                    empty
                    137977954690 (177)%Z
                    empty))
                141733920768 (3255)%Z
                (branch
                  (branch
                    empty
                    141733920776 (-1860)%Z
                    empty)
                  141733920900 (2325)%Z
                  (branch
                    empty
                    141733929216 (2325)%Z
                    empty))))))
        141733929224 (-1860)%Z
        (branch
          (branch
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      141733953536 (-1860)%Z
                      empty)
                    141733953544 (1333)%Z
                    empty)
                  141733962116 (-558)%Z
                  (branch
                    empty
                    142270791680 (-1860)%Z
                    empty))
                142270791688 (1333)%Z
                (branch
                  (branch
                    empty
                    142270791812 (-1860)%Z
                    empty)
                  142270824448 (1333)%Z
                  (branch
                    empty
                    142270824456 (-1128)%Z
                    empty)))
              146028888080 (0)%Z
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      146028888084 (0)%Z
                      empty)
                    146028888216 (0)%Z
                    empty)
                  146028888336 (0)%Z
                  (branch
                    empty
                    146028888340 (-93)%Z
                    empty))
                146028896272 (0)%Z
                (branch
                  (branch
                    empty
                    146028896408 (217)%Z
                    empty)
                  146028920848 (0)%Z
                  (branch
                    empty
                    146028921240 (93)%Z
                    empty))))
            146028929044 (217)%Z
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      146030985232 (0)%Z
                      empty)
                    146030985236 (-93)%Z
                    empty)
                  146030985368 (217)%Z
                  (branch
                    empty
                    146030993424 (-93)%Z
                    empty))
                146030993560 (177)%Z
                (branch
                  (branch
                    empty
                    146031018000 (124)%Z
                    empty)
                  146031026196 (177)%Z
                  (branch
                    empty
                    146565758992 (0)%Z
                    empty)))
              146565758996 (124)%Z
              (branch
                (branch
                  (branch
                    empty
                    146565759128 (310)%Z
                    empty)
                  146565791760 (434)%Z
                  (branch
                    empty
                    146567856400 (217)%Z
                    empty))
                146567856404 (177)%Z
                (branch
                  (branch
                    empty
                    146567889304 (-153)%Z
                    empty)
                  150323855378 (-930)%Z
                  (branch
                    empty
                    150323855518 (961)%Z
                    empty)))))
          150323863826 (-558)%Z
          (branch
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      150323888146 (961)%Z
                      empty)
                    150323896734 (-498)%Z
                    empty)
                  150860726290 (961)%Z
                  (branch
                    empty
                    150860726430 (-816)%Z
                    empty))
                150860759058 (-810)%Z
                (branch
                  (branch
                    empty
                    9007199254740992 (0)%Z
                    empty)
                  9007199254740994 (0)%Z
                  (branch
                    empty
                    9007199254740996 (0)%Z
                    empty)))
              9007199254741000 (3255)%Z
              (branch
                (branch
                  (branch
                    empty
                    9007199254741006 (0)%Z
                    empty)
                  9007199254741008 (0)%Z
                  (branch
                    empty
                    9007199254741010 (-1860)%Z
                    empty))
                9007199254741012 (0)%Z
                (branch
                  (branch
                    empty
                    9007199254741120 (0)%Z
                    empty)
                  9007199254741122 (0)%Z
                  (branch
                    empty
                    9007199254741124 (-1860)%Z
                    empty))))
            9007199254741144 (0)%Z
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      9007199254741150 (961)%Z
                      empty)
                    9007199254741248 (0)%Z
                    empty)
                  9007199254741250 (1395)%Z
                  (branch
                    empty
                    9007199254741252 (0)%Z
                    empty))
                9007199254741256 (0)%Z
                (branch
                  (branch
                    empty
                    9007199254741262 (124)%Z
                    empty)
                  9007199254741264 (1395)%Z
                  (branch
                    empty
                    9007199254741268 (744)%Z
                    empty)))
              9007199254749184 (0)%Z
              (branch
                (branch
                  (branch
                    empty
                    9007199254749186 (1395)%Z
                    empty)
                  9007199254749192 (0)%Z
                  (branch
                    empty
                    9007199254749200 (1395)%Z
                    empty))
                9007199254749312 (0)%Z
                (branch
                  (branch
                    empty
                    9007199254749314 (744)%Z
                    empty)
                  9007199254749336 (124)%Z
                  (branch
                    empty
                    9007199254749440 (-1860)%Z
                    empty)))))))
      9007199254749448 (1333)%Z
      (branch
        (branch
          (branch
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      9007199254749458 (-1860)%Z
                      empty)
                    9007199254773760 (3255)%Z
                    empty)
                  9007199254773762 (0)%Z
                  (branch
                    empty
                    9007199254773768 (0)%Z
                    empty))
                9007199254773776 (0)%Z
                (branch
                  (branch
                    empty
                    9007199254773778 (1333)%Z
                    empty)
                  9007199254774144 (0)%Z
                  (branch
                    empty
                    9007199254774146 (124)%Z
                    empty)))
              9007199254774168 (310)%Z
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      9007199254781956 (0)%Z
                      empty)
                    9007199254781966 (310)%Z
                    empty)
                  9007199254781972 (124)%Z
                  (branch
                    empty
                    9007199254782340 (961)%Z
                    empty))
                9007199254782366 (-816)%Z
                (branch
                  (branch
                    empty
                    9007199791611904 (3255)%Z
                    empty)
                  9007199791611906 (0)%Z
                  (branch
                    empty
                    9007199791611908 (0)%Z
                    empty))))
            9007199791611912 (0)%Z
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      9007199791611918 (434)%Z
                      empty)
                    9007199791611920 (0)%Z
                    empty)
                  9007199791611922 (1333)%Z
                  (branch
                    empty
                    9007199791611924 (868)%Z
                    empty))
                9007199791612032 (0)%Z
                (branch
                  (branch
                    empty
                    9007199791612034 (868)%Z
                    empty)
                  9007199791612036 (1333)%Z
                  (branch
                    empty
                    9007199791612056 (434)%Z
                    empty)))
              9007199791612062 (-810)%Z
              (branch
                (branch
                  (branch
                    empty
                    9007199791644672 (0)%Z
                    empty)
                  9007199791644674 (1302)%Z
                  (branch
                    empty
                    9007199791644680 (1953)%Z
                    empty))
                9007199791644688 (1302)%Z
                (branch
                  (branch
                    empty
                    9007199791644690 (-1128)%Z
                    empty)
                  9007203551805440 (0)%Z
                  (branch
                    empty
                    9007203551805444 (0)%Z
                    empty)))))
          9007203551805448 (0)%Z
          (branch
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      9007203551805456 (0)%Z
                      empty)
                    9007203551805460 (-93)%Z
                    empty)
                  9007203551805568 (0)%Z
                  (branch
                    empty
                    9007203551805592 (217)%Z
                    empty))
                9007203551813632 (0)%Z
                (branch
                  (branch
                    empty
                    9007203551813640 (124)%Z
                    empty)
                  9007203551813648 (-93)%Z
                  (branch
                    empty
                    9007203551813760 (-93)%Z
                    empty)))
              9007203551813784 (177)%Z
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      9007203551838208 (0)%Z
                      empty)
                    9007203551838216 (434)%Z
                    empty)
                  9007203551838224 (124)%Z
                  (branch
                    empty
                    9007203551846404 (217)%Z
                    empty))
                9007203551846420 (177)%Z
                (branch
                  (branch
                    empty
                    9007204088676608 (0)%Z
                    empty)
                  9007204088676612 (217)%Z
                  (branch
                    empty
                    9007204088676616 (310)%Z
                    empty))))
            9007204088676624 (217)%Z
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      9007204088676628 (177)%Z
                      empty)
                    9007204088709504 (93)%Z
                    empty)
                  9007204088709528 (-153)%Z
                  (branch
                    empty
                    9007207844675584 (3255)%Z
                    empty))
                9007207844675588 (0)%Z
                (branch
                  (branch
                    empty
                    9007207844675592 (0)%Z
                    empty)
                  9007207844675712 (0)%Z
                  (branch
                    empty
                    9007207844675716 (1333)%Z
                    empty)))
              9007207844675840 (0)%Z
              (branch
                (branch
                  (branch
                    empty
                    9007207844675844 (868)%Z
                    empty)
                  9007207844675848 (1302)%Z
                  (branch
                    empty
                    9007207844683776 (0)%Z
                    empty))
                9007207844683784 (1302)%Z
                (branch
                  (branch
                    empty
                    9007207844683904 (868)%Z
                    empty)
                  9007207844684032 (1333)%Z
                  (branch
                    empty
                    9007207844684040 (-1128)%Z
                    empty))))))
        9007207844708352 (0)%Z
        (branch
          (branch
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      9007207844708360 (1953)%Z
                      empty)
                    9007207844708736 (434)%Z
                    empty)
                  9007207844716548 (434)%Z
                  (branch
                    empty
                    9007207844716932 (-810)%Z
                    empty))
                9007208381546496 (0)%Z
                (branch
                  (branch
                    empty
                    9007208381546500 (1302)%Z
                    empty)
                  9007208381546504 (1953)%Z
                  (branch
                    empty
                    9007208381546624 (1302)%Z
                    empty)))
              9007208381546628 (-1128)%Z
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      9007208381579264 (1953)%Z
                      empty)
                    9007208381579272 (1680)%Z
                    empty)
                  9007212141740034 (0)%Z
                  (branch
                    empty
                    9007212141740046 (93)%Z
                    empty))
                9007212141740162 (217)%Z
                (branch
                  (branch
                    empty
                    9007212141748226 (217)%Z
                    empty)
                  9007212141748354 (177)%Z
                  (branch
                    empty
                    9007212141772802 (310)%Z
                    empty))))
            9007212141781006 (-153)%Z
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      9007212678611202 (93)%Z
                      empty)
                    9007212678611214 (-153)%Z
                    empty)
                  9007212678644098 (-153)%Z
                  (branch
                    empty
                    9007336693760000 (0)%Z
                    empty))
                9007336693760002 (0)%Z
                (branch
                  (branch
                    empty
                    9007336693760004 (0)%Z
                    empty)
                  9007336693760008 (0)%Z
                  (branch
                    empty
                    9007336693760014 (217)%Z
                    empty)))
              9007336693760128 (0)%Z
              (branch
                (branch
                  (branch
                    empty
                    9007336693760130 (-93)%Z
                    empty)
                  9007336693760256 (0)%Z
                  (branch
                    empty
                    9007336693760258 (-93)%Z
                    empty))
                9007336693760260 (-93)%Z
                (branch
                  (branch
                    empty
                    9007336693760264 (124)%Z
                    empty)
                  9007336693760270 (177)%Z
                  (branch
                    empty
                    9007336693792768 (0)%Z
                    empty)))))
          9007336693792770 (124)%Z
          (branch
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      9007336693792776 (434)%Z
                      empty)
                    9007336693793152 (217)%Z
                    empty)
                  9007336693793154 (177)%Z
                  (branch
                    empty
                    9007337230639104 (0)%Z
                    empty))
                9007337230639106 (217)%Z
                (branch
                  (branch
                    empty
                    9007337230639112 (310)%Z
                    empty)
                  9007337230639232 (217)%Z
                  (branch
                    empty
                    9007337230639234 (177)%Z
                    empty)))
              9007337230671876 (93)%Z
              (branch
                (branch
                  (branch
                    empty
                    9007337230671886 (-153)%Z
                    empty)
                  9007340990824448 (-930)%Z
                  (branch
                    empty
                    9007340990824456 (961)%Z
                    empty))
                9007340990824580 (-558)%Z
                (branch
                  (branch
                    empty
                    9007340990857216 (961)%Z
                    empty)
                  9007340990857224 (-810)%Z
                  (branch
                    empty
                    9007341527703808 (961)%Z
                    empty))))
            9007341527703816 (-816)%Z
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      9007341527736708 (-498)%Z
                      empty)
                    9007345283694608 (0)%Z
                    empty)
                  9007345283694612 (217)%Z
                  (branch
                    empty
                    9007345283694744 (93)%Z
                    empty))
                9007345283694864 (217)%Z
                (branch
                  (branch
                    empty
                    9007345283694868 (177)%Z
                    empty)
                  9007345283727376 (310)%Z
                  (branch
                    empty
                    9007345283727768 (-153)%Z
                    empty)))
              9007345820573712 (93)%Z
              (branch
                (branch
                  (branch
                    empty
                    9007345820573848 (-153)%Z
                    empty)
                  9007345820606484 (-153)%Z
                  (branch
                    empty
                    9007349580759058 (961)%Z
                    empty))
                9007349580759198 (-498)%Z
                (branch
                  (branch
                    empty
                    9007349580791826 (-816)%Z
                    empty)
                  9007350117638418 (-498)%Z
                  (branch
                    empty
                    9007350117671326 (-370)%Z
                    empty))))))))).

(** Chord key 0x5555555555. *)
Definition states5_3 : Tree :=
  (branch
    (branch
      (branch
        (branch
          (branch
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      0 (9765)%Z
                      empty)
                    2 (0)%Z
                    empty)
                  4 (0)%Z
                  (branch
                    empty
                    8 (0)%Z
                    empty))
                14 (0)%Z
                (branch
                  (branch
                    empty
                    16 (0)%Z
                    empty)
                  18 (0)%Z
                  (branch
                    empty
                    20 (3255)%Z
                    empty)))
              128 (0)%Z
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      130 (0)%Z
                      empty)
                    132 (0)%Z
                    empty)
                  152 (0)%Z
                  (branch
                    empty
                    158 (0)%Z
                    empty))
                256 (0)%Z
                (branch
                  (branch
                    empty
                    258 (0)%Z
                    empty)
                  260 (3255)%Z
                  (branch
                    empty
                    264 (0)%Z
                    empty))))
            270 (0)%Z
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      272 (3255)%Z
                      empty)
                    274 (0)%Z
                    empty)
                  276 (0)%Z
                  (branch
                    empty
                    32768 (0)%Z
                    empty))
                32770 (0)%Z
                (branch
                  (branch
                    empty
                    32772 (0)%Z
                    empty)
                  32776 (0)%Z
                  (branch
                    empty
                    32782 (0)%Z
                    empty)))
              32784 (0)%Z
              (branch
                (branch
                  (branch
                    empty
                    32786 (1395)%Z
                    empty)
                  32788 (0)%Z
                  (branch
                    empty
                    33152 (0)%Z
                    empty))
                33154 (0)%Z
                (branch
                  (branch
                    empty
                    33156 (0)%Z
                    empty)
                  33176 (0)%Z
                  (branch
                    empty
                    33182 (93)%Z
                    empty)))))
          65536 (0)%Z
          (branch
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      65538 (0)%Z
                      empty)
                    65540 (3255)%Z
                    empty)
                  65544 (0)%Z
                  (branch
                    empty
                    65550 (0)%Z
                    empty))
                65552 (3255)%Z
                (branch
                  (branch
                    empty
                    65554 (0)%Z
                    empty)
                  65556 (0)%Z
                  (branch
                    empty
                    65664 (0)%Z
                    empty)))
              65666 (1395)%Z
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      65668 (0)%Z
                      empty)
                    65688 (0)%Z
                    empty)
                  65694 (310)%Z
                  (branch
                    empty
                    65792 (3255)%Z
                    empty))
                65794 (0)%Z
                (branch
                  (branch
                    empty
                    65796 (0)%Z
                    empty)
                  65800 (0)%Z
                  (branch
                    empty
                    65806 (434)%Z
                    empty))))
            65808 (0)%Z
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      65810 (1302)%Z
                      empty)
                    65812 (1953)%Z
                    empty)
                  2147483648 (0)%Z
                  (branch
                    empty
                    2147483650 (0)%Z
                    empty))
                2147483652 (0)%Z
                (branch
                  (branch
                    empty
                    2147483656 (0)%Z
                    empty)
                  2147483662 (0)%Z
                  (branch
                    empty
                    2147483664 (0)%Z
                    empty)))
              2147483666 (0)%Z
              (branch
                (branch
                  (branch
                    empty
                    2147483668 (0)%Z
                    empty)
                  2147483776 (0)%Z
                  (branch
                    empty
                    2147483778 (1395)%Z
                    empty))
                2147483780 (1395)%Z
                (branch
                  (branch
                    empty
                    2147483800 (0)%Z
                    empty)
                  2147483806 (217)%Z
                  (branch
                    empty
                    2147483904 (0)%Z
                    empty))))))
        2147483906 (0)%Z
        (branch
          (branch
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      2147483908 (0)%Z
                      empty)
                    2147483912 (1395)%Z
                    empty)
                  2147483918 (124)%Z
                  (branch
                    empty
                    2147483920 (0)%Z
                    empty))
                2147483922 (868)%Z
                (branch
                  (branch
                    empty
                    2147483924 (1302)%Z
                    empty)
                  2147581952 (0)%Z
                  (branch
                    empty
                    2147581954 (0)%Z
                    empty)))
              2147581956 (0)%Z
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      2147581960 (0)%Z
                      empty)
                    2147581966 (217)%Z
                    empty)
                  2147581968 (0)%Z
                  (branch
                    empty
                    2147581970 (124)%Z
                    empty))
                2147581972 (434)%Z
                (branch
                  (branch
                    empty
                    2147582336 (0)%Z
                    empty)
                  2147582338 (217)%Z
                  (branch
                    empty
                    2147582340 (310)%Z
                    empty))))
            2147582360 (93)%Z
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      2147582366 (-153)%Z
                      empty)
                    4294967296 (0)%Z
                    empty)
                  4294967300 (3255)%Z
                  (branch
                    empty
                    4294967304 (0)%Z
                    empty))
                4294967312 (3255)%Z
                (branch
                  (branch
                    empty
                    4294967316 (0)%Z
                    empty)
                  4294967424 (0)%Z
                  (branch
                    empty
                    4294967428 (0)%Z
                    empty)))
              4294967448 (0)%Z
              (branch
                (branch
                  (branch
                    empty
                    4294967552 (3255)%Z
                    empty)
                  4294967556 (0)%Z
                  (branch
                    empty
                    4294967560 (0)%Z
                    empty))
                4294967568 (0)%Z
                (branch
                  (branch
                    empty
                    4294967572 (1953)%Z
                    empty)
                  4295000064 (0)%Z
                  (branch
                    empty
                    4295000068 (0)%Z
                    empty)))))
          4295000072 (1395)%Z
          (branch
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      4295000080 (0)%Z
                      empty)
                    4295000084 (1302)%Z
                    empty)
                  4295000448 (0)%Z
                  (branch
                    empty
                    4295000452 (434)%Z
                    empty))
                4295000472 (310)%Z
                (branch
                  (branch
                    empty
                    4295032832 (3255)%Z
                    empty)
                  4295032836 (0)%Z
                  (branch
                    empty
                    4295032840 (0)%Z
                    empty)))
              4295032848 (0)%Z
              (branch
                (branch
                  (branch
                    empty
                    4295032852 (1953)%Z
                    empty)
                  4295032960 (0)%Z
                  (branch
                    empty
                    4295032964 (1302)%Z
                    empty))
                4295032984 (434)%Z
                (branch
                  (branch
                    empty
                    4295033088 (0)%Z
                    empty)
                  4295033092 (1953)%Z
                  (branch
                    empty
                    4295033096 (1302)%Z
                    empty))))
            4295033104 (1953)%Z
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      4295033108 (1680)%Z
                      empty)
                    8589934592 (0)%Z
                    empty)
                  8589934596 (0)%Z
                  (branch
                    empty
                    8589934600 (0)%Z
                    empty))
                8589934608 (0)%Z
                (branch
                  (branch
                    empty
                    8589934612 (0)%Z
                    empty)
                  8589934720 (0)%Z
                  (branch
                    empty
                    8589934724 (1395)%Z
                    empty)))
              8589934744 (0)%Z
              (branch
                (branch
                  (branch
                    empty
                    8589934848 (0)%Z
                    empty)
                  8589934852 (0)%Z
                  (branch
                    empty
                    8589934856 (1395)%Z
                    empty))
                8589934864 (0)%Z
                (branch
                  (branch
                    empty
                    8589934868 (1302)%Z
                    empty)
                  8589967360 (0)%Z
                  (branch
                    empty
                    8589967364 (0)%Z
                    empty)))))))
      8589967368 (1395)%Z
      (branch
        (branch
          (branch
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      8589967376 (0)%Z
                      empty)
                    8589967380 (868)%Z
                    empty)
                  8589967744 (0)%Z
                  (branch
                    empty
                    8589967748 (124)%Z
                    empty))
                8589967768 (217)%Z
                (branch
                  (branch
                    empty
                    10737418240 (3255)%Z
                    empty)
                  10737418244 (-1860)%Z
                  (branch
                    empty
                    10737418256 (-1860)%Z
                    empty)))
              10737418260 (1333)%Z
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      10737418496 (-1860)%Z
                      empty)
                    10737418500 (1333)%Z
                    empty)
                  10737418512 (1333)%Z
                  (branch
                    empty
                    10737418516 (-1128)%Z
                    empty))
                12884901890 (0)%Z
                (branch
                  (branch
                    empty
                    12884901902 (0)%Z
                    empty)
                  12884901906 (0)%Z
                  (branch
                    empty
                    12884902018 (0)%Z
                    empty))))
            12884902046 (93)%Z
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      12884902146 (0)%Z
                      empty)
                    12884902158 (310)%Z
                    empty)
                  12884902162 (434)%Z
                  (branch
                    empty
                    12884934658 (0)%Z
                    empty))
                12884934670 (217)%Z
                (branch
                  (branch
                    empty
                    12884934674 (124)%Z
                    empty)
                  12884935042 (217)%Z
                  (branch
                    empty
                    12884935070 (-153)%Z
                    empty)))
              562949953421312 (0)%Z
              (branch
                (branch
                  (branch
                    empty
                    562949953421314 (0)%Z
                    empty)
                  562949953421316 (0)%Z
                  (branch
                    empty
                    562949953421320 (0)%Z
                    empty))
                562949953421326 (0)%Z
                (branch
                  (branch
                    empty
                    562949953421328 (0)%Z
                    empty)
                  562949953421330 (1395)%Z
                  (branch
                    empty
                    562949953421332 (0)%Z
                    empty)))))
          562949953421440 (0)%Z
          (branch
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      562949953421442 (1395)%Z
                      empty)
                    562949953421444 (0)%Z
                    empty)
                  562949953421464 (0)%Z
                  (branch
                    empty
                    562949953421470 (217)%Z
                    empty))
                562949953454080 (3255)%Z
                (branch
                  (branch
                    empty
                    562949953454084 (-1860)%Z
                    empty)
                  562949953454096 (-1860)%Z
                  (branch
                    empty
                    562949953454100 (1333)%Z
                    empty)))
              562952100904960 (0)%Z
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      562952100904962 (0)%Z
                      empty)
                    562952100904964 (0)%Z
                    empty)
                  562952100904968 (1395)%Z
                  (branch
                    empty
                    562952100904974 (-93)%Z
                    empty))
                562952100904976 (0)%Z
                (branch
                  (branch
                    empty
                    562952100904978 (744)%Z
                    empty)
                  562952100904980 (868)%Z
                  (branch
                    empty
                    562952100905088 (0)%Z
                    empty))))
            562952100905090 (837)%Z
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      562952100905092 (744)%Z
                      empty)
                    562952100905112 (-93)%Z
                    empty)
                  562952100905118 (177)%Z
                  (branch
                    empty
                    562954248388608 (0)%Z
                    empty))
                562954248388612 (0)%Z
                (branch
                  (branch
                    empty
                    562954248388616 (1395)%Z
                    empty)
                  562954248388624 (0)%Z
                  (branch
                    empty
                    562954248388628 (1302)%Z
                    empty)))
              562954248388736 (0)%Z
              (branch
                (branch
                  (branch
                    empty
                    562954248388740 (868)%Z
                    empty)
                  562954248388760 (124)%Z
                  (branch
                    empty
                    562954248421376 (-1860)%Z
                    empty))
                562954248421380 (1333)%Z
                (branch
                  (branch
                    empty
                    562954248421392 (1333)%Z
                    empty)
                  562954248421396 (-1128)%Z
                  (branch
                    empty
                    562958543421440 (0)%Z
                    empty))))))
        562958543421444 (0)%Z
        (branch
          (branch
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      562958543421448 (0)%Z
                      empty)
                    562958543421456 (0)%Z
                    empty)
                  562958543421460 (434)%Z
                  (branch
                    empty
                    562958543421568 (0)%Z
                    empty))
                562958543421572 (124)%Z
                (branch
                  (branch
                    empty
                    562958543421592 (217)%Z
                    empty)
                  562960690937856 (-930)%Z
                  (branch
                    empty
                    562960690937860 (961)%Z
                    empty)))
              562960690937872 (961)%Z
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      562960690937876 (-810)%Z
                      empty)
                    562962838388738 (0)%Z
                    empty)
                  562962838388750 (93)%Z
                  (branch
                    empty
                    562962838388754 (310)%Z
                    empty))
                562962838388866 (217)%Z
                (branch
                  (branch
                    empty
                    562962838388894 (-153)%Z
                    empty)
                  144115188075855872 (0)%Z
                  (branch
                    empty
                    144115188075855874 (0)%Z
                    empty))))
            144115188075855876 (0)%Z
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      144115188075855880 (0)%Z
                      empty)
                    144115188075855886 (0)%Z
                    empty)
                  144115188075856000 (3255)%Z
                  (branch
                    empty
                    144115188075856004 (-1860)%Z
                    empty))
                144115188075888640 (0)%Z
                (branch
                  (branch
                    empty
                    144115188075888642 (1395)%Z
                    empty)
                  144115188075888644 (0)%Z
                  (branch
                    empty
                    144115188075888648 (0)%Z
                    empty)))
              144115188075888654 (-93)%Z
              (branch
                (branch
                  (branch
                    empty
                    144115188075921408 (0)%Z
                    empty)
                  144115188075921410 (1395)%Z
                  (branch
                    empty
                    144115188075921412 (0)%Z
                    empty))
                144115188075921416 (0)%Z
                (branch
                  (branch
                    empty
                    144115188075921422 (124)%Z
                    empty)
                  144115188075921536 (-1860)%Z
                  (branch
                    empty
                    144115188075921540 (1333)%Z
                    empty)))))
          144115190223339520 (0)%Z
          (branch
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      144115190223339522 (1395)%Z
                      empty)
                    144115190223339524 (1395)%Z
                    empty)
                  144115190223339528 (1395)%Z
                  (branch
                    empty
                    144115190223339534 (-93)%Z
                    empty))
                144115190223437824 (0)%Z
                (branch
                  (branch
                    empty
                    144115190223437826 (-93)%Z
                    empty)
                  144115190223437828 (124)%Z
                  (branch
                    empty
                    144115190223437832 (-93)%Z
                    empty)))
              144115190223437838 (177)%Z
              (branch
                (branch
                  (branch
                    empty
                    144115192370823168 (0)%Z
                    empty)
                  144115192370823172 (0)%Z
                  (branch
                    empty
                    144115192370823176 (0)%Z
                    empty))
                144115192370823296 (-1860)%Z
                (branch
                  (branch
                    empty
                    144115192370823300 (1333)%Z
                    empty)
                  144115192370855936 (0)%Z
                  (branch
                    empty
                    144115192370855940 (868)%Z
                    empty))))
            144115192370855944 (744)%Z
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      144115192370888704 (0)%Z
                      empty)
                    144115192370888708 (1302)%Z
                    empty)
                  144115192370888712 (868)%Z
                  (branch
                    empty
                    144115192370888832 (1333)%Z
                    empty))
                144115192370888836 (-1128)%Z
                (branch
                  (branch
                    empty
                    144115196665790464 (0)%Z
                    empty)
                  144115196665790468 (1395)%Z
                  (branch
                    empty
                    144115196665790472 (1395)%Z
                    empty)))
              144115196665823232 (0)%Z
              (branch
                (branch
                  (branch
                    empty
                    144115196665823236 (744)%Z
                    empty)
                  144115196665823240 (837)%Z
                  (branch
                    empty
                    144115198813274240 (2325)%Z
                    empty))
                144115198813274244 (-1860)%Z
                (branch
                  (branch
                    empty
                    144115200960757762 (0)%Z
                    empty)
                  144115200960757774 (217)%Z
                  (branch
                    empty
                    144115200960790530 (-93)%Z
                    empty))))))))
    144115200960790542 (177)%Z
    (branch
      (branch
        (branch
          (branch
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      144678138029277440 (0)%Z
                      empty)
                    144678138029277442 (0)%Z
                    empty)
                  144678138029277444 (0)%Z
                  (branch
                    empty
                    144678138029277448 (0)%Z
                    empty))
                144678138029277454 (217)%Z
                (branch
                  (branch
                    empty
                    144678138029310336 (-930)%Z
                    empty)
                  144678138029310340 (961)%Z
                  (branch
                    empty
                    144678140176761088 (0)%Z
                    empty)))
              144678140176761090 (-93)%Z
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      144678140176761092 (124)%Z
                      empty)
                    144678140176761096 (-93)%Z
                    empty)
                  144678140176761102 (177)%Z
                  (branch
                    empty
                    144678142324244736 (0)%Z
                    empty))
                144678142324244740 (434)%Z
                (branch
                  (branch
                    empty
                    144678142324244744 (124)%Z
                    empty)
                  144678142324277632 (961)%Z
                  (branch
                    empty
                    144678142324277636 (-810)%Z
                    empty))))
            144678146619277568 (0)%Z
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      144678146619277572 (310)%Z
                      empty)
                    144678146619277576 (217)%Z
                    empty)
                  144678148766794112 (961)%Z
                  (branch
                    empty
                    144678148766794116 (-816)%Z
                    empty))
                144678150914244866 (93)%Z
                (branch
                  (branch
                    empty
                    144678150914244878 (-153)%Z
                    empty)
                  2305843009213693952 (0)%Z
                  (branch
                    empty
                    2305843009213693954 (0)%Z
                    empty)))
              2305843009213693960 (3255)%Z
              (branch
                (branch
                  (branch
                    empty
                    2305843009213694080 (0)%Z
                    empty)
                  2305843009213694082 (0)%Z
                  (branch
                    empty
                    2305843009213694208 (0)%Z
                    empty))
                2305843009213694210 (0)%Z
                (branch
                  (branch
                    empty
                    2305843009213694216 (-1860)%Z
                    empty)
                  2305843009213726720 (0)%Z
                  (branch
                    empty
                    2305843009213726722 (1395)%Z
                    empty)))))
          2305843009213727104 (0)%Z
          (branch
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      2305843009213727106 (-93)%Z
                      empty)
                    2305843009213759488 (0)%Z
                    empty)
                  2305843009213759490 (0)%Z
                  (branch
                    empty
                    2305843009213759496 (-1860)%Z
                    empty))
                2305843009213759616 (0)%Z
                (branch
                  (branch
                    empty
                    2305843009213759618 (744)%Z
                    empty)
                  2305843009213759744 (0)%Z
                  (branch
                    empty
                    2305843009213759746 (868)%Z
                    empty)))
              2305843009213759752 (1333)%Z
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      2305843011361177600 (0)%Z
                      empty)
                    2305843011361177602 (0)%Z
                    empty)
                  2305843011361177728 (1395)%Z
                  (branch
                    empty
                    2305843011361177730 (837)%Z
                    empty))
                2305843011361177856 (1395)%Z
                (branch
                  (branch
                    empty
                    2305843011361177858 (744)%Z
                    empty)
                  2305843011361275904 (0)%Z
                  (branch
                    empty
                    2305843011361275906 (-93)%Z
                    empty))))
            2305843011361276288 (217)%Z
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      2305843011361276290 (177)%Z
                      empty)
                    2305843013508661248 (0)%Z
                    empty)
                  2305843013508661256 (-1860)%Z
                  (branch
                    empty
                    2305843013508661376 (0)%Z
                    empty))
                2305843013508661504 (0)%Z
                (branch
                  (branch
                    empty
                    2305843013508661512 (1333)%Z
                    empty)
                  2305843013508694016 (1395)%Z
                  (branch
                    empty
                    2305843013508694400 (124)%Z
                    empty)))
              2305843013508726784 (0)%Z
              (branch
                (branch
                  (branch
                    empty
                    2305843013508726792 (1333)%Z
                    empty)
                  2305843013508726912 (868)%Z
                  (branch
                    empty
                    2305843013508727040 (1302)%Z
                    empty))
                2305843013508727048 (-1128)%Z
                (branch
                  (branch
                    empty
                    2305843017803628544 (0)%Z
                    empty)
                  2305843017803628672 (1395)%Z
                  (branch
                    empty
                    2305843017803628800 (1395)%Z
                    empty))))))
        2305843017803661312 (1395)%Z
        (branch
          (branch
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      2305843017803661696 (-93)%Z
                      empty)
                    2305843019951112200 (2325)%Z
                    empty)
                  2305843019951112456 (-1860)%Z
                  (branch
                    empty
                    2305843022098595842 (0)%Z
                    empty))
                2305843022098595970 (-93)%Z
                (branch
                  (branch
                    empty
                    2305843022098596098 (124)%Z
                    empty)
                  2305843022098628610 (-93)%Z
                  (branch
                    empty
                    2305843022098628994 (177)%Z
                    empty)))
              2306405959167115264 (0)%Z
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      2306405959167115266 (1395)%Z
                      empty)
                    2306405959167115392 (0)%Z
                    empty)
                  2306405959167115394 (837)%Z
                  (branch
                    empty
                    2306405959167148040 (2325)%Z
                    empty))
                2306405961314598912 (1395)%Z
                (branch
                  (branch
                    empty
                    2306405961314598914 (837)%Z
                    empty)
                  2306405961314599040 (837)%Z
                  (branch
                    empty
                    2306405961314599042 (675)%Z
                    empty))))
            2306405963462082560 (1395)%Z
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      2306405963462082688 (744)%Z
                      empty)
                    2306405963462115336 (-1860)%Z
                    empty)
                  2306405967757115392 (0)%Z
                  (branch
                    empty
                    2306405967757115520 (-93)%Z
                    empty))
                2306405969904631816 (-558)%Z
                (branch
                  (branch
                    empty
                    2306405972052082690 (217)%Z
                    empty)
                  2306405972052082818 (177)%Z
                  (branch
                    empty
                    2449958197289549840 (0)%Z
                    empty)))
              2449958197289549842 (0)%Z
              (branch
                (branch
                  (branch
                    empty
                    2449958197289549976 (-930)%Z
                    empty)
                  2449958197289582608 (0)%Z
                  (branch
                    empty
                    2449958197289582610 (-93)%Z
                    empty))
                2449958197289615376 (0)%Z
                (branch
                  (branch
                    empty
                    2449958197289615378 (124)%Z
                    empty)
                  2449958197289615512 (961)%Z
                  (branch
                    empty
                    2449958199437033488 (0)%Z
                    empty)))))
          2449958199437033490 (-93)%Z
          (branch
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      2449958199437131792 (217)%Z
                      empty)
                    2449958199437131794 (177)%Z
                    empty)
                  2449958201584517136 (0)%Z
                  (branch
                    empty
                    2449958201584517272 (961)%Z
                    empty))
                2449958201584549904 (124)%Z
                (branch
                  (branch
                    empty
                    2449958201584582672 (434)%Z
                    empty)
                  2449958201584582808 (-810)%Z
                  (branch
                    empty
                    2449958205879484432 (0)%Z
                    empty)))
              2449958205879517200 (-93)%Z
              (branch
                (branch
                  (branch
                    empty
                    2449958208026968216 (-558)%Z
                    empty)
                  2449958210174451730 (217)%Z
                  (branch
                    empty
                    2449958210174484498 (177)%Z
                    empty))
                2450521147242971408 (0)%Z
                (branch
                  (branch
                    empty
                    2450521147242971410 (217)%Z
                    empty)
                  2450521147243004312 (961)%Z
                  (branch
                    empty
                    2450521149390455056 (217)%Z
                    empty))))
            2450521149390455058 (177)%Z
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      2450521151537938704 (310)%Z
                      empty)
                    2450521151537971608 (-816)%Z
                    empty)
                  2450521155832971536 (93)%Z
                  (branch
                    empty
                    2450521157980488088 (-498)%Z
                    empty))
                2450521160127938834 (-153)%Z
                (branch
                  (branch
                    empty
                    9223372036854775808 (0)%Z
                    empty)
                  9223372036854775810 (3255)%Z
                  (branch
                    empty
                    9223372036854775816 (0)%Z
                    empty)))
              9223372036854775824 (0)%Z
              (branch
                (branch
                  (branch
                    empty
                    9223372036854775826 (-1860)%Z
                    empty)
                  9223372036854775936 (0)%Z
                  (branch
                    empty
                    9223372036854775960 (0)%Z
                    empty))
                9223372036854776064 (0)%Z
                (branch
                  (branch
                    empty
                    9223372036854776066 (-1860)%Z
                    empty)
                  9223372036854776072 (0)%Z
                  (branch
                    empty
                    9223372036854776080 (0)%Z
                    empty)))))))
      9223372036854776082 (1333)%Z
      (branch
        (branch
          (branch
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      9223372036854808576 (0)%Z
                      empty)
                    9223372036854808584 (1395)%Z
                    empty)
                  9223372036854808592 (1395)%Z
                  (branch
                    empty
                    9223372036854808960 (0)%Z
                    empty))
                9223372036854808984 (217)%Z
                (branch
                  (branch
                    empty
                    9223372036854841344 (0)%Z
                    empty)
                  9223372036854841346 (-1860)%Z
                  (branch
                    empty
                    9223372036854841352 (0)%Z
                    empty)))
              9223372036854841360 (0)%Z
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      9223372036854841362 (1333)%Z
                      empty)
                    9223372036854841472 (1395)%Z
                    empty)
                  9223372036854841496 (124)%Z
                  (branch
                    empty
                    9223372036854841600 (0)%Z
                    empty))
                9223372036854841602 (1333)%Z
                (branch
                  (branch
                    empty
                    9223372036854841608 (868)%Z
                    empty)
                  9223372036854841616 (1302)%Z
                  (branch
                    empty
                    9223372036854841618 (-1128)%Z
                    empty))))
            9223372043297226752 (0)%Z
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      9223372043297226760 (0)%Z
                      empty)
                    9223372043297226768 (0)%Z
                    empty)
                  9223372043297226880 (0)%Z
                  (branch
                    empty
                    9223372043297226904 (217)%Z
                    empty))
                9223372043297227008 (0)%Z
                (branch
                  (branch
                    empty
                    9223372043297227016 (124)%Z
                    empty)
                  9223372043297227024 (434)%Z
                  (branch
                    empty
                    9223372043297325056 (0)%Z
                    empty)))
              9223372043297325064 (217)%Z
              (branch
                (branch
                  (branch
                    empty
                    9223372043297325072 (310)%Z
                    empty)
                  9223372043297325440 (93)%Z
                  (branch
                    empty
                    9223372043297325464 (-153)%Z
                    empty))
                9223372045444710400 (0)%Z
                (branch
                  (branch
                    empty
                    9223372045444710408 (0)%Z
                    empty)
                  9223372045444710416 (0)%Z
                  (branch
                    empty
                    9223372045444710528 (1395)%Z
                    empty)))))
          9223372045444710552 (-93)%Z
          (branch
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      9223372045444710656 (0)%Z
                      empty)
                    9223372045444710664 (744)%Z
                    empty)
                  9223372045444710672 (868)%Z
                  (branch
                    empty
                    9223372045444743168 (0)%Z
                    empty))
                9223372045444743176 (837)%Z
                (branch
                  (branch
                    empty
                    9223372045444743184 (744)%Z
                    empty)
                  9223372045444743552 (-93)%Z
                  (branch
                    empty
                    9223372045444743576 (177)%Z
                    empty)))
              9223372051887161346 (-930)%Z
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      9223372051887161362 (961)%Z
                      empty)
                    9223372051887161602 (961)%Z
                    empty)
                  9223372051887161618 (-810)%Z
                  (branch
                    empty
                    9223934986808197120 (0)%Z
                    empty))
                9223934986808197128 (1395)%Z
                (branch
                  (branch
                    empty
                    9223934986808197136 (1395)%Z
                    empty)
                  9223934986808197248 (1395)%Z
                  (branch
                    empty
                    9223934986808197272 (-93)%Z
                    empty))))
            9223934986808229890 (2325)%Z
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      9223934986808229906 (-1860)%Z
                      empty)
                    9223934993250648064 (0)%Z
                    empty)
                  9223934993250648072 (-93)%Z
                  (branch
                    empty
                    9223934993250648080 (124)%Z
                    empty))
                9223934993250648192 (-93)%Z
                (branch
                  (branch
                    empty
                    9223934993250648216 (177)%Z
                    empty)
                  9223934995398197248 (0)%Z
                  (branch
                    empty
                    9223934995398197256 (-93)%Z
                    empty)))
              9223934995398197264 (124)%Z
              (branch
                (branch
                  (branch
                    empty
                    9223934995398197376 (-93)%Z
                    empty)
                  9223934995398197400 (177)%Z
                  (branch
                    empty
                    9223935001840680962 (961)%Z
                    empty))
                9223935001840680978 (-816)%Z
                (branch
                  (branch
                    empty
                    9367487224930631680 (0)%Z
                    empty)
                  9367487224930631688 (0)%Z
                  (branch
                    empty
                    9367487224930631810 (2325)%Z
                    empty))))))
        9367487224930664448 (1395)%Z
        (branch
          (branch
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      9367487224930664456 (837)%Z
                      empty)
                    9367487224930697216 (1395)%Z
                    empty)
                  9367487224930697224 (744)%Z
                  (branch
                    empty
                    9367487224930697346 (-1860)%Z
                    empty))
                9367487231373082624 (0)%Z
                (branch
                  (branch
                    empty
                    9367487231373082632 (-93)%Z
                    empty)
                  9367487231373180928 (217)%Z
                  (branch
                    empty
                    9367487231373180936 (177)%Z
                    empty)))
              9367487233520566272 (1395)%Z
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      9367487233520566280 (837)%Z
                      empty)
                    9367487233520599040 (837)%Z
                    empty)
                  9367487233520599048 (675)%Z
                  (branch
                    empty
                    9367487239963017346 (-558)%Z
                    empty))
                9368050174884053248 (0)%Z
                (branch
                  (branch
                    empty
                    9368050174884053256 (-93)%Z
                    empty)
                  9368050174884086146 (-558)%Z
                  (branch
                    empty
                    9368050181326504192 (217)%Z
                    empty))))
            9368050181326504200 (177)%Z
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      9368050183474053376 (217)%Z
                      empty)
                    9368050183474053384 (177)%Z
                    empty)
                  9368050189916537218 (-498)%Z
                  (branch
                    empty
                    11529215046068469764 (0)%Z
                    empty))
                11529215046068469774 (-930)%Z
                (branch
                  (branch
                    empty
                    11529215046068469892 (0)%Z
                    empty)
                  11529215046068470020 (0)%Z
                  (branch
                    empty
                    11529215046068470030 (961)%Z
                    empty)))
              11529215046068502532 (0)%Z
              (branch
                (branch
                  (branch
                    empty
                    11529215046068502916 (217)%Z
                    empty)
                  11529215046068535300 (0)%Z
                  (branch
                    empty
                    11529215046068535310 (961)%Z
                    empty))
                11529215046068535428 (124)%Z
                (branch
                  (branch
                    empty
                    11529215046068535556 (434)%Z
                    empty)
                  11529215046068535566 (-810)%Z
                  (branch
                    empty
                    11529215052510920708 (0)%Z
                    empty)))))
          11529215052510920836 (217)%Z
          (branch
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      11529215052510920964 (310)%Z
                      empty)
                    11529215052511019012 (93)%Z
                    empty)
                  11529215052511019396 (-153)%Z
                  (branch
                    empty
                    11529215054658404356 (0)%Z
                    empty))
                11529215054658404484 (-93)%Z
                (branch
                  (branch
                    empty
                    11529215054658404612 (124)%Z
                    empty)
                  11529215054658437124 (-93)%Z
                  (branch
                    empty
                    11529215054658437508 (177)%Z
                    empty)))
              11529215061100855310 (961)%Z
              (branch
                (branch
                  (branch
                    empty
                    11529215061100855566 (-816)%Z
                    empty)
                  11529777996021891076 (0)%Z
                  (branch
                    empty
                    11529777996021891204 (-93)%Z
                    empty))
                11529777996021923854 (-558)%Z
                (branch
                  (branch
                    empty
                    11529778002464342020 (217)%Z
                    empty)
                  11529778002464342148 (177)%Z
                  (branch
                    empty
                    11529778004611891204 (217)%Z
                    empty))))
            11529778004611891332 (177)%Z
            (branch
              (branch
                (branch
                  (branch
                    (branch
                      empty
                      11529778011054374926 (-498)%Z
                      empty)
                    11673330234144325652 (0)%Z
                    empty)
                  11673330234144325790 (961)%Z
                  (branch
                    empty
                    11673330234144358420 (217)%Z
                    empty))
                11673330234144391188 (310)%Z
                (branch
                  (branch
                    empty
                    11673330234144391326 (-816)%Z
                    empty)
                  11673330240586776596 (93)%Z
                  (branch
                    empty
                    11673330240586874900 (-153)%Z
                    empty)))
              11673330242734260244 (217)%Z
              (branch
                (branch
                  (branch
                    empty
                    11673330242734293012 (177)%Z
                    empty)
                  11673330249176711326 (-498)%Z
                  (branch
                    empty
                    11673893184097747220 (93)%Z
                    empty))
                11673893184097780126 (-498)%Z
                (branch
                  (branch
                    empty
                    11673893190540198164 (-153)%Z
                    empty)
                  11673893192687747348 (-153)%Z
                  (branch
                    empty
                    11673893199130231198 (-370)%Z
                    empty))))))))).

Definition check5 (o : Orbit) : bool :=
  let xs := distances o in
  if list_eq_dec Nat.eq_dec xs [] then
    Z.eqb (num o) (den o) && Z.ltb 0%Z (den o) else
  if list_eq_dec Nat.eq_dec xs [3%nat;3%nat;3%nat;3%nat;3%nat;3%nat] then
    bound5 o 16 [2;4;8;2;4;8] states3 21%Z else
  if list_eq_dec Nat.eq_dec xs [3%nat;5%nat;3%nat;5%nat;3%nat;5%nat;3%nat;5%nat] then
    bound5 o 32 [2;4;8;2;16;8;4;16] states4 3255%Z else
  if list_eq_dec Nat.eq_dec xs [3%nat;3%nat;5%nat;7%nat;7%nat;3%nat;3%nat;5%nat;7%nat;7%nat] then
    bound5 o 64 [2; 4; 8; 2; 4; 16; 32; 8; 16; 32] states5_0 9765%Z else
  if list_eq_dec Nat.eq_dec xs [3%nat;5%nat;5%nat;7%nat;5%nat;3%nat;5%nat;5%nat;7%nat;5%nat] then
    bound5 o 64 [2; 4; 8; 2; 16; 32; 4; 8; 32; 16] states5_1 9765%Z else
  if list_eq_dec Nat.eq_dec xs [3%nat;7%nat;3%nat;7%nat;3%nat;7%nat;3%nat;7%nat;3%nat;7%nat] then
    bound5 o 64 [2; 4; 8; 2; 16; 8; 32; 16; 4; 32] states5_2 9765%Z else
  if list_eq_dec Nat.eq_dec xs [5%nat;5%nat;5%nat;5%nat;5%nat;5%nat;5%nat;5%nat;5%nat;5%nat] then
    bound5 o 64 [2; 4; 8; 16; 32; 2; 4; 8; 16; 32] states5_3 9765%Z else
  false.

Example bad_fifth_inputs :
  fits 64 (branch empty (N.shiftl 1 64) 0%Z empty) = false /\
  check5 (row [] 42 650%Z 651%Z 9750%Z) = false.
Proof. split; reflexivity. Qed.

Theorem fifth_rows : forallb check5 orbits5 = true.
Proof. vm_compute. reflexivity. Qed.

Theorem fifth_instance : forallb check5 orbits5 = true /\
  accepted 9765%Z 5 orbits5 = true /\
  Z.mul (weighted orbits5) 1953%Z = Z.mul 9765%Z 87970%Z.
Proof. split. exact fifth_rows. exact orbit_sum_5. Qed.
