/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GramMask

/-!
# Fourth-order transfer data for chord distances 35353535

Generate with ci/gram_transfer.py --emit-fourth. Bit zero selects the starting vertex.
-/

@[expose] public section

namespace CayleyDickson.Tower.Projection.Fourth

def word : List (BitVec 5) := [2, 4, 8, 2, 16, 8, 4, 16]
def root : ℕ := 539206046
def scale : ℤ := 3255
def numerator : ℤ := 483

def keep (r : Fin 32) : ℕ :=
  [
    4294967295, 1431655765, 858993459, 2576980377,
    252645135, 2779096485, 3284386755, 1768515945,
    16711935, 2857740885, 3425946675, 1721329305,
    4027576335, 1520786085, 1019428035, 2523502185,
    65535, 2863289685, 3435934515, 1718000025,
    4042264335, 1515890085, 1010615235, 2526439785,
    4278190335, 1437248085, 869059635, 2573624985,
    267448335, 2774162085, 3275504835, 1771476585
  ][r.val]!

/-- 163 reachable states. -/
def table : Mask.Tree :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node
              (.node
                (.node
                  .empty
                  0 (3255) 0
                  .empty)
                2 (0) 1
                .empty)
              4 (0) 1
              (.node
                (.node
                  .empty
                  8 (0) 1
                  .empty)
                14 (0) 3
                .empty))
            16 (0) 1
            (.node
              (.node
                (.node
                  .empty
                  18 (1085) 2
                  .empty)
                20 (0) 2
                .empty)
              128 (0) 1
              (.node
                .empty
                130 (0) 2
                .empty)))
          132 (1085) 2
          (.node
            (.node
              (.node
                (.node
                  .empty
                  152 (0) 3
                  .empty)
                158 (-310) 5
                .empty)
              256 (0) 1
              (.node
                .empty
                258 (1085) 2
                .empty))
            260 (0) 2
            (.node
              (.node
                (.node
                  .empty
                  264 (0) 2
                  .empty)
                270 (-155) 4
                .empty)
              272 (1085) 2
              (.node
                .empty
                276 (620) 3
                .empty))))
        8192 (0) 1
        (.node
          (.node
            (.node
              (.node
                (.node
                  .empty
                  8194 (1085) 2
                  .empty)
                8200 (0) 2
                .empty)
              8208 (1085) 2
              (.node
                .empty
                8320 (0) 2
                .empty))
            8322 (620) 3
            (.node
              (.node
                (.node
                  .empty
                  8344 (-155) 4
                  .empty)
                8448 (1085) 2
                .empty)
              8456 (-620) 3
              (.node
                .empty
                8466 (1395) 4
                .empty)))
          32768 (0) 1
          (.node
            (.node
              (.node
                (.node
                  .empty
                  32770 (0) 2
                  .empty)
                32776 (1085) 2
                .empty)
              32784 (0) 2
              (.node
                .empty
                32786 (-620) 3
                .empty))
            33152 (0) 3
            (.node
              (.node
                (.node
                  .empty
                  33154 (-155) 4
                  .empty)
                33176 (310) 5
                .empty)
              40964 (0) 3
              (.node
                .empty
                40974 (310) 5
                .empty)))))
      40980 (-155) 4
      (.node
        (.node
          (.node
            (.node
              (.node
                (.node
                  .empty
                  41348 (-310) 5
                  .empty)
                41374 (527) 8
                .empty)
              65536 (0) 1
              (.node
                (.node
                  .empty
                  65540 (1085) 2
                  .empty)
                65544 (0) 2
                .empty))
            65552 (0) 2
            (.node
              (.node
                (.node
                  .empty
                  65556 (620) 3
                  .empty)
                65664 (1085) 2
                .empty)
              65688 (-155) 4
              (.node
                .empty
                65792 (0) 2
                .empty)))
          65796 (620) 3
          (.node
            (.node
              (.node
                (.node
                  .empty
                  65800 (465) 3
                  .empty)
                65808 (620) 3
                .empty)
              65812 (527) 4
              (.node
                .empty
                98304 (0) 2
                .empty))
            98312 (620) 3
            (.node
              (.node
                (.node
                  .empty
                  98320 (465) 3
                  .empty)
                98688 (-155) 4
                .empty)
              98712 (279) 6
              (.node
                .empty
                131072 (0) 1
                .empty))))
        131076 (0) 2
        (.node
          (.node
            (.node
              (.node
                (.node
                  .empty
                  131080 (1085) 2
                  .empty)
                131200 (0) 2
                .empty)
              131204 (-620) 3
              (.node
                .empty
                131328 (0) 2
                .empty))
            131332 (465) 3
            (.node
              (.node
                (.node
                  .empty
                  131336 (620) 3
                  .empty)
                139264 (0) 2
                .empty)
              139272 (620) 3
              (.node
                .empty
                139392 (465) 3
                .empty)))
          139520 (-620) 3
          (.node
            (.node
              (.node
                (.node
                  .empty
                  139528 (527) 4
                  .empty)
                163840 (1085) 2
                .empty)
              164224 (155) 4
              (.node
                .empty
                172036 (155) 4
                .empty))
            172420 (279) 6
            (.node
              (.node
                (.node
                  .empty
                  196610 (0) 3
                  .empty)
                196622 (310) 5
                .empty)
              196738 (-155) 4
              (.node
                .empty
                196866 (-155) 4
                .empty))))))
    196878 (279) 6
    (.node
      (.node
        (.node
          (.node
            (.node
              (.node
                (.node
                  .empty
                  229378 (155) 4
                  .empty)
                229762 (279) 6
                .empty)
              2097152 (0) 1
              (.node
                (.node
                  .empty
                  2097154 (0) 2
                  .empty)
                2097156 (1085) 2
                .empty))
            2097160 (0) 2
            (.node
              (.node
                (.node
                  .empty
                  2097166 (-155) 4
                  .empty)
                2097280 (1085) 2
                .empty)
              2097282 (620) 3
              (.node
                .empty
                2105344 (0) 2
                .empty)))
          2105346 (620) 3
          (.node
            (.node
              (.node
                (.node
                  .empty
                  2105352 (465) 3
                  .empty)
                2105472 (620) 3
                .empty)
              2105474 (527) 4
              (.node
                .empty
                2129920 (0) 2
                .empty))
            2129922 (465) 3
            (.node
              (.node
                (.node
                  .empty
                  2129928 (620) 3
                  .empty)
                2138116 (-155) 4
                .empty)
              2138126 (279) 6
              (.node
                .empty
                2162688 (1085) 2
                .empty))))
        2162696 (-620) 3
        (.node
          (.node
            (.node
              (.node
                (.node
                  .empty
                  2162820 (1395) 4
                  .empty)
                2195456 (-620) 3
                .empty)
              2195464 (527) 4
              (.node
                .empty
                2228240 (0) 3
                .empty))
            2228244 (-155) 4
            (.node
              (.node
                (.node
                  .empty
                  2228376 (310) 5
                  .empty)
                2236432 (-155) 4
                .empty)
              2236568 (279) 6
              (.node
                .empty
                2261008 (155) 4
                .empty)))
          2269204 (279) 6
          (.node
            (.node
              (.node
                (.node
                  .empty
                  2293778 (-310) 5
                  .empty)
                2293918 (527) 8
                .empty)
              2326546 (279) 6
              (.node
                .empty
                536870912 (0) 1
                .empty))
            536870914 (0) 2
            (.node
              (.node
                (.node
                  .empty
                  536870916 (0) 2
                  .empty)
                536870920 (1085) 2
                .empty)
              536870926 (155) 4
              (.node
                .empty
                536870928 (0) 2
                .empty)))))
      536870930 (-620) 3
      (.node
        (.node
          (.node
            (.node
              (.node
                (.node
                  .empty
                  536870932 (465) 3
                  .empty)
                536871040 (0) 2
                .empty)
              536871042 (465) 3
              (.node
                (.node
                  .empty
                  536871044 (-620) 3
                  .empty)
                536871064 (155) 4
                .empty))
            536871070 (279) 6
            (.node
              (.node
                (.node
                  .empty
                  536903680 (1085) 2
                  .empty)
                536903682 (620) 3
                .empty)
              536903696 (620) 3
              (.node
                .empty
                536903698 (527) 4
                .empty)))
          536944640 (0) 3
          (.node
            (.node
              (.node
                (.node
                  .empty
                  536944648 (155) 4
                  .empty)
                536944656 (-155) 4
                .empty)
              536944768 (-155) 4
              (.node
                .empty
                536944792 (279) 6
                .empty))
            536977412 (310) 5
            (.node
              (.node
                (.node
                  .empty
                  536977428 (279) 6
                  .empty)
                537001984 (1085) 2
                .empty)
              537001988 (620) 3
              (.node
                .empty
                537002112 (620) 3
                .empty))))
        537002116 (527) 4
        (.node
          (.node
            (.node
              (.node
                (.node
                  .empty
                  537034760 (1395) 4
                  .empty)
                537075714 (310) 5
                .empty)
              537075842 (279) 6
              (.node
                .empty
                537108494 (527) 8
                .empty))
            538968320 (0) 3
            (.node
              (.node
                (.node
                  .empty
                  538968322 (-155) 4
                  .empty)
                538968324 (-155) 4
                .empty)
              538968328 (155) 4
              (.node
                .empty
                538968334 (279) 6
                .empty)))
          539001216 (310) 5
          (.node
            (.node
              (.node
                (.node
                  .empty
                  539001218 (279) 6
                  .empty)
                539042048 (-310) 5
                .empty)
              539042056 (279) 6
              (.node
                .empty
                539074948 (527) 8
                .empty))
            539099408 (310) 5
            (.node
              (.node
                (.node
                  .empty
                  539099412 (279) 6
                  .empty)
                539132312 (527) 8
                .empty)
              539173138 (527) 8
              (.node
                .empty
                539206046 (483) 12
                .empty)))))))

end CayleyDickson.Tower.Projection.Fourth
