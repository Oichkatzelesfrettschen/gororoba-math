(** Generate with ci/gram_transfer.py --emit-rows or --emit-core KEY.
    Keys give cyclic partner distances in GramOrbits.lean.
    Each word initializes the row check of Projection.accepts in
    lean/GororobaMath/CayleyDickson/GramCertificate.lean. *)

From Stdlib Require Import Lists.List NArith.BinNatDef ZArith.BinIntDef.
Require Import GramRows.
Import ListNotations.
Local Open Scope N_scope.

(** Chord key 0x333333. *)
Definition states3 : Tree :=
  (branch
    (branch
      (branch
        (branch
          (branch
            (branch
              empty
              0 (21)%Z
              empty)
            2 (0)%Z
            (branch
              empty
              4 (0)%Z
              empty))
          8 (0)%Z
          (branch
            (branch
              empty
              14 (0)%Z
              empty)
            16 (0)%Z
            empty))
        18 (7)%Z
        (branch
          (branch
            (branch
              empty
              20 (7)%Z
              empty)
            128 (0)%Z
            empty)
          130 (7)%Z
          (branch
            (branch
              empty
              132 (7)%Z
              empty)
            152 (0)%Z
            empty)))
      158 (0)%Z
      (branch
        (branch
          (branch
            (branch
              empty
              256 (0)%Z
              empty)
            260 (7)%Z
            (branch
              empty
              264 (7)%Z
              empty))
          272 (7)%Z
          (branch
            (branch
              empty
              276 (6)%Z
              empty)
            512 (0)%Z
            empty))
        516 (7)%Z
        (branch
          (branch
            (branch
              empty
              520 (7)%Z
              empty)
            640 (7)%Z
            empty)
          644 (-6)%Z
          (branch
            (branch
              empty
              770 (0)%Z
              empty)
            782 (0)%Z
            empty))))
    8192 (0)%Z
    (branch
      (branch
        (branch
          (branch
            (branch
              empty
              8194 (7)%Z
              empty)
            8200 (7)%Z
            (branch
              empty
              8320 (7)%Z
              empty))
          8322 (6)%Z
          (branch
            (branch
              empty
              8448 (7)%Z
              empty)
            8456 (-6)%Z
            empty))
        8720 (0)%Z
        (branch
          (branch
            (branch
              empty
              8856 (0)%Z
              empty)
            8978 (0)%Z
            empty)
          32768 (0)%Z
          (branch
            (branch
              empty
              32770 (7)%Z
              empty)
            32776 (7)%Z
            empty)))
      32784 (7)%Z
      (branch
        (branch
          (branch
            (branch
              empty
              32786 (-6)%Z
              empty)
            33152 (0)%Z
            empty)
          33176 (0)%Z
          (branch
            (branch
              empty
              33280 (7)%Z
              empty)
            33288 (6)%Z
            empty))
        33666 (0)%Z
        (branch
          (branch
            (branch
              empty
              40964 (0)%Z
              empty)
            40974 (0)%Z
            empty)
          41348 (0)%Z
          (branch
            (branch
              empty
              41492 (0)%Z
              empty)
            41886 (0)%Z
            empty))))).

Theorem rows3 : accepts 16 [2; 4; 8; 2; 4; 8] states3
    21%Z 0%Z 1%Z = true.
Proof. vm_compute. reflexivity. Qed.

(** Chord key 0x35353535. *)
Definition states4 : Tree :=
  (branch
    (branch
      (branch
        (branch
          (branch
            (branch
              (branch
                (branch
                  empty
                  0 (3255)%Z
                  empty)
                2 (0)%Z
                empty)
              4 (0)%Z
              (branch
                (branch
                  empty
                  8 (0)%Z
                  empty)
                14 (0)%Z
                empty))
            16 (0)%Z
            (branch
              (branch
                (branch
                  empty
                  18 (1085)%Z
                  empty)
                20 (0)%Z
                empty)
              128 (0)%Z
              (branch
                empty
                130 (0)%Z
                empty)))
          132 (1085)%Z
          (branch
            (branch
              (branch
                (branch
                  empty
                  152 (0)%Z
                  empty)
                158 (-310)%Z
                empty)
              256 (0)%Z
              (branch
                empty
                258 (1085)%Z
                empty))
            260 (0)%Z
            (branch
              (branch
                (branch
                  empty
                  264 (0)%Z
                  empty)
                270 (-155)%Z
                empty)
              272 (1085)%Z
              (branch
                empty
                276 (620)%Z
                empty))))
        8192 (0)%Z
        (branch
          (branch
            (branch
              (branch
                (branch
                  empty
                  8194 (1085)%Z
                  empty)
                8200 (0)%Z
                empty)
              8208 (1085)%Z
              (branch
                empty
                8320 (0)%Z
                empty))
            8322 (620)%Z
            (branch
              (branch
                (branch
                  empty
                  8344 (-155)%Z
                  empty)
                8448 (1085)%Z
                empty)
              8456 (-620)%Z
              (branch
                empty
                8466 (1395)%Z
                empty)))
          32768 (0)%Z
          (branch
            (branch
              (branch
                (branch
                  empty
                  32770 (0)%Z
                  empty)
                32776 (1085)%Z
                empty)
              32784 (0)%Z
              (branch
                empty
                32786 (-620)%Z
                empty))
            33152 (0)%Z
            (branch
              (branch
                (branch
                  empty
                  33154 (-155)%Z
                  empty)
                33176 (310)%Z
                empty)
              40964 (0)%Z
              (branch
                empty
                40974 (310)%Z
                empty)))))
      40980 (-155)%Z
      (branch
        (branch
          (branch
            (branch
              (branch
                (branch
                  empty
                  41348 (-310)%Z
                  empty)
                41374 (527)%Z
                empty)
              65536 (0)%Z
              (branch
                (branch
                  empty
                  65540 (1085)%Z
                  empty)
                65544 (0)%Z
                empty))
            65552 (0)%Z
            (branch
              (branch
                (branch
                  empty
                  65556 (620)%Z
                  empty)
                65664 (1085)%Z
                empty)
              65688 (-155)%Z
              (branch
                empty
                65792 (0)%Z
                empty)))
          65796 (620)%Z
          (branch
            (branch
              (branch
                (branch
                  empty
                  65800 (465)%Z
                  empty)
                65808 (620)%Z
                empty)
              65812 (527)%Z
              (branch
                empty
                98304 (0)%Z
                empty))
            98312 (620)%Z
            (branch
              (branch
                (branch
                  empty
                  98320 (465)%Z
                  empty)
                98688 (-155)%Z
                empty)
              98712 (279)%Z
              (branch
                empty
                131072 (0)%Z
                empty))))
        131076 (0)%Z
        (branch
          (branch
            (branch
              (branch
                (branch
                  empty
                  131080 (1085)%Z
                  empty)
                131200 (0)%Z
                empty)
              131204 (-620)%Z
              (branch
                empty
                131328 (0)%Z
                empty))
            131332 (465)%Z
            (branch
              (branch
                (branch
                  empty
                  131336 (620)%Z
                  empty)
                139264 (0)%Z
                empty)
              139272 (620)%Z
              (branch
                empty
                139392 (465)%Z
                empty)))
          139520 (-620)%Z
          (branch
            (branch
              (branch
                (branch
                  empty
                  139528 (527)%Z
                  empty)
                163840 (1085)%Z
                empty)
              164224 (155)%Z
              (branch
                empty
                172036 (155)%Z
                empty))
            172420 (279)%Z
            (branch
              (branch
                (branch
                  empty
                  196610 (0)%Z
                  empty)
                196622 (310)%Z
                empty)
              196738 (-155)%Z
              (branch
                empty
                196866 (-155)%Z
                empty))))))
    196878 (279)%Z
    (branch
      (branch
        (branch
          (branch
            (branch
              (branch
                (branch
                  empty
                  229378 (155)%Z
                  empty)
                229762 (279)%Z
                empty)
              2097152 (0)%Z
              (branch
                (branch
                  empty
                  2097154 (0)%Z
                  empty)
                2097156 (1085)%Z
                empty))
            2097160 (0)%Z
            (branch
              (branch
                (branch
                  empty
                  2097166 (-155)%Z
                  empty)
                2097280 (1085)%Z
                empty)
              2097282 (620)%Z
              (branch
                empty
                2105344 (0)%Z
                empty)))
          2105346 (620)%Z
          (branch
            (branch
              (branch
                (branch
                  empty
                  2105352 (465)%Z
                  empty)
                2105472 (620)%Z
                empty)
              2105474 (527)%Z
              (branch
                empty
                2129920 (0)%Z
                empty))
            2129922 (465)%Z
            (branch
              (branch
                (branch
                  empty
                  2129928 (620)%Z
                  empty)
                2138116 (-155)%Z
                empty)
              2138126 (279)%Z
              (branch
                empty
                2162688 (1085)%Z
                empty))))
        2162696 (-620)%Z
        (branch
          (branch
            (branch
              (branch
                (branch
                  empty
                  2162820 (1395)%Z
                  empty)
                2195456 (-620)%Z
                empty)
              2195464 (527)%Z
              (branch
                empty
                2228240 (0)%Z
                empty))
            2228244 (-155)%Z
            (branch
              (branch
                (branch
                  empty
                  2228376 (310)%Z
                  empty)
                2236432 (-155)%Z
                empty)
              2236568 (279)%Z
              (branch
                empty
                2261008 (155)%Z
                empty)))
          2269204 (279)%Z
          (branch
            (branch
              (branch
                (branch
                  empty
                  2293778 (-310)%Z
                  empty)
                2293918 (527)%Z
                empty)
              2326546 (279)%Z
              (branch
                empty
                536870912 (0)%Z
                empty))
            536870914 (0)%Z
            (branch
              (branch
                (branch
                  empty
                  536870916 (0)%Z
                  empty)
                536870920 (1085)%Z
                empty)
              536870926 (155)%Z
              (branch
                empty
                536870928 (0)%Z
                empty)))))
      536870930 (-620)%Z
      (branch
        (branch
          (branch
            (branch
              (branch
                (branch
                  empty
                  536870932 (465)%Z
                  empty)
                536871040 (0)%Z
                empty)
              536871042 (465)%Z
              (branch
                (branch
                  empty
                  536871044 (-620)%Z
                  empty)
                536871064 (155)%Z
                empty))
            536871070 (279)%Z
            (branch
              (branch
                (branch
                  empty
                  536903680 (1085)%Z
                  empty)
                536903682 (620)%Z
                empty)
              536903696 (620)%Z
              (branch
                empty
                536903698 (527)%Z
                empty)))
          536944640 (0)%Z
          (branch
            (branch
              (branch
                (branch
                  empty
                  536944648 (155)%Z
                  empty)
                536944656 (-155)%Z
                empty)
              536944768 (-155)%Z
              (branch
                empty
                536944792 (279)%Z
                empty))
            536977412 (310)%Z
            (branch
              (branch
                (branch
                  empty
                  536977428 (279)%Z
                  empty)
                537001984 (1085)%Z
                empty)
              537001988 (620)%Z
              (branch
                empty
                537002112 (620)%Z
                empty))))
        537002116 (527)%Z
        (branch
          (branch
            (branch
              (branch
                (branch
                  empty
                  537034760 (1395)%Z
                  empty)
                537075714 (310)%Z
                empty)
              537075842 (279)%Z
              (branch
                empty
                537108494 (527)%Z
                empty))
            538968320 (0)%Z
            (branch
              (branch
                (branch
                  empty
                  538968322 (-155)%Z
                  empty)
                538968324 (-155)%Z
                empty)
              538968328 (155)%Z
              (branch
                empty
                538968334 (279)%Z
                empty)))
          539001216 (310)%Z
          (branch
            (branch
              (branch
                (branch
                  empty
                  539001218 (279)%Z
                  empty)
                539042048 (-310)%Z
                empty)
              539042056 (279)%Z
              (branch
                empty
                539074948 (527)%Z
                empty))
            539099408 (310)%Z
            (branch
              (branch
                (branch
                  empty
                  539099412 (279)%Z
                  empty)
                539132312 (527)%Z
                empty)
              539173138 (527)%Z
              (branch
                empty
                539206046 (483)%Z
                empty))))))).

Theorem rows4 : accepts 32 [2; 4; 8; 2; 16; 8; 4; 16] states4
    3255%Z 23%Z 155%Z = true.
Proof. vm_compute. reflexivity. Qed.
