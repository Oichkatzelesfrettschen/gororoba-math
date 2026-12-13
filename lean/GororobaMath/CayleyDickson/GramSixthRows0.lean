/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GororobaMath.CayleyDickson.GramSixthData

/-! Generate with ci/gram_sixth.py --write. -/

@[expose] public section
namespace CayleyDickson.Tower.Projection.Sixth

namespace Core0

def part0 : Mask.Tree :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node
              .empty
              0 (26043255) 0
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
              18 (0) 2
              .empty)
            20 (8681085) 2
            .empty)
          128 (0) 1
          (.node
            (.node
              .empty
              130 (0) 2
              .empty)
            132 (8681085) 2
            .empty)))
      152 (0) 3
      (.node
        (.node
          (.node
            (.node
              .empty
              158 (0) 5
              .empty)
            256 (0) 1
            .empty)
          260 (8681085) 2
          (.node
            (.node
              .empty
              264 (8681085) 2
              .empty)
            272 (8681085) 2
            .empty))
        276 (7440930) 3
        (.node
          (.node
            (.node
              .empty
              512 (0) 1
              .empty)
            516 (8681085) 2
            .empty)
          520 (8681085) 2
          (.node
            .empty
            640 (8681085) 2
            .empty))))
    644 (-7440930) 3
    (.node
      (.node
        (.node
          (.node
            (.node
              .empty
              770 (0) 3
              .empty)
            782 (0) 5
            .empty)
          8192 (0) 1
          (.node
            (.node
              .empty
              8194 (0) 2
              .empty)
            8200 (8681085) 2
            .empty))
        8320 (8681085) 2
        (.node
          (.node
            (.node
              .empty
              8322 (0) 3
              .empty)
            8448 (8681085) 2
            .empty)
          8456 (-7440930) 3
          (.node
            (.node
              .empty
              8720 (0) 3
              .empty)
            8856 (0) 5
            .empty)))
      8978 (0) 5
      (.node
        (.node
          (.node
            (.node
              .empty
              32768 (0) 1
              .empty)
            32770 (0) 2
            .empty)
          32776 (8681085) 2
          (.node
            (.node
              .empty
              32784 (8681085) 2
              .empty)
            32786 (0) 3
            .empty))
        33152 (0) 3
        (.node
          (.node
            (.node
              .empty
              33176 (0) 5
              .empty)
            33280 (8681085) 2
            .empty)
          33288 (7440930) 3
          (.node
            .empty
            33666 (0) 5
            .empty)))))

def part1 : Mask.Tree :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node
              .empty
              40974 (0) 5
              .empty)
            41348 (0) 5
            .empty)
          41492 (0) 5
          (.node
            (.node
              .empty
              41886 (0) 9
              .empty)
            65536 (0) 1
            .empty))
        65540 (0) 2
        (.node
          (.node
            (.node
              .empty
              65544 (0) 2
              .empty)
            65552 (0) 2
            .empty)
          65556 (0) 3
          (.node
            (.node
              .empty
              65664 (0) 2
              .empty)
            65668 (0) 3
            .empty)))
      65688 (0) 4
      (.node
        (.node
          (.node
            (.node
              .empty
              65792 (0) 2
              .empty)
            65796 (0) 3
            .empty)
          65800 (0) 3
          (.node
            (.node
              .empty
              65808 (0) 3
              .empty)
            65812 (0) 4
            .empty))
        66048 (0) 2
        (.node
          (.node
            (.node
              .empty
              66052 (0) 3
              .empty)
            66056 (0) 3
            .empty)
          66176 (0) 3
          (.node
            .empty
            66180 (0) 4
            .empty))))
    73728 (0) 2
    (.node
      (.node
        (.node
          (.node
            (.node
              .empty
              73736 (0) 3
              .empty)
            73856 (0) 3
            .empty)
          73984 (0) 3
          (.node
            (.node
              .empty
              73992 (0) 4
              .empty)
            74256 (0) 4
            .empty))
        74392 (0) 6
        (.node
          (.node
            (.node
              .empty
              98304 (0) 2
              .empty)
            98312 (0) 3
            .empty)
          98320 (0) 3
          (.node
            .empty
            98688 (0) 4
            .empty)))
      98712 (0) 6
      (.node
        (.node
          (.node
            (.node
              .empty
              98816 (0) 3
              .empty)
            98824 (0) 4
            .empty)
          106500 (0) 4
          (.node
            (.node
              .empty
              106884 (0) 6
              .empty)
            107028 (0) 6
            .empty))
        131072 (0) 1
        (.node
          (.node
            (.node
              .empty
              131076 (0) 2
              .empty)
            131080 (0) 2
            .empty)
          131088 (0) 2
          (.node
            .empty
            131092 (0) 3
            .empty)))))

def part2 : Mask.Tree :=
  .node part0 40964 (0) 3 part1

def part3 : Mask.Tree :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node
              .empty
              131204 (0) 3
              .empty)
            131224 (0) 4
            .empty)
          131328 (0) 2
          (.node
            (.node
              .empty
              131332 (0) 3
              .empty)
            131336 (0) 3
            .empty))
        131344 (0) 3
        (.node
          (.node
            (.node
              .empty
              131348 (0) 4
              .empty)
            131584 (0) 2
            .empty)
          131588 (0) 3
          (.node
            (.node
              .empty
              131592 (0) 3
              .empty)
            131712 (0) 3
            .empty)))
      131716 (0) 4
      (.node
        (.node
          (.node
            (.node
              .empty
              139264 (0) 2
              .empty)
            139272 (0) 3
            .empty)
          139392 (0) 3
          (.node
            (.node
              .empty
              139520 (0) 3
              .empty)
            139528 (0) 4
            .empty))
        139792 (0) 4
        (.node
          (.node
            (.node
              .empty
              139928 (0) 6
              .empty)
            163840 (0) 2
            .empty)
          163848 (0) 3
          (.node
            .empty
            163856 (0) 3
            .empty))))
    164224 (0) 4
    (.node
      (.node
        (.node
          (.node
            (.node
              .empty
              164248 (0) 6
              .empty)
            164352 (0) 3
            .empty)
          164360 (0) 4
          (.node
            (.node
              .empty
              172036 (0) 4
              .empty)
            172420 (0) 6
            .empty))
        172564 (0) 6
        (.node
          (.node
            (.node
              .empty
              196610 (0) 3
              .empty)
            196622 (0) 5
            .empty)
          196626 (0) 4
          (.node
            (.node
              .empty
              196738 (0) 4
              .empty)
            196766 (0) 7
            .empty)))
      197378 (0) 5
      (.node
        (.node
          (.node
            (.node
              .empty
              197390 (0) 7
              .empty)
            204802 (0) 4
            .empty)
          204930 (0) 5
          (.node
            (.node
              .empty
              205586 (0) 7
              .empty)
            229378 (0) 4
            .empty))
        229394 (0) 5
        (.node
          (.node
            (.node
              .empty
              230274 (0) 7
              .empty)
            237582 (0) 7
            .empty)
          238494 (0) 11
          (.node
            .empty
            4294967296 (0) 1
            .empty)))))

def part4 : Mask.Tree :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node
              .empty
              4294967300 (0) 2
              .empty)
            4294967304 (0) 2
            .empty)
          4294967310 (0) 4
          (.node
            (.node
              .empty
              4294967312 (0) 2
              .empty)
            4294967314 (3720465) 3
            .empty))
        4294967316 (0) 3
        (.node
          (.node
            (.node
              .empty
              4294967424 (0) 2
              .empty)
            4294967426 (3720465) 3
            .empty)
          4294967428 (0) 3
          (.node
            (.node
              .empty
              4294967448 (0) 4
              .empty)
            4294967454 (0) 6
            .empty)))
      4294967552 (0) 2
      (.node
        (.node
          (.node
            (.node
              .empty
              4294967556 (0) 3
              .empty)
            4294967560 (0) 3
            .empty)
          4294967568 (0) 3
          (.node
            (.node
              .empty
              4294967572 (0) 4
              .empty)
            4294967808 (0) 2
            .empty))
        4294967812 (0) 3
        (.node
          (.node
            (.node
              .empty
              4294967816 (0) 3
              .empty)
            4294967936 (0) 3
            .empty)
          4294967940 (0) 4
          (.node
            .empty
            4294968066 (0) 4
            .empty))))
    4294968078 (0) 6
    (.node
      (.node
        (.node
          (.node
            (.node
              .empty
              4294975488 (0) 2
              .empty)
            4294975490 (3720465) 3
            .empty)
          4294975496 (0) 3
          (.node
            (.node
              .empty
              4294975616 (0) 3
              .empty)
            4294975618 (2811018) 4
            .empty))
        4294975744 (0) 3
        (.node
          (.node
            (.node
              .empty
              4294975752 (0) 4
              .empty)
            4294976016 (0) 4
            .empty)
          4294976152 (0) 6
          (.node
            .empty
            4294976274 (0) 6
            .empty)))
      4295000064 (0) 2
      (.node
        (.node
          (.node
            (.node
              .empty
              4295000066 (3720465) 3
              .empty)
            4295000072 (0) 3
            .empty)
          4295000080 (0) 3
          (.node
            (.node
              .empty
              4295000082 (-2811018) 4
              .empty)
            4295000448 (0) 4
            .empty))
        4295000472 (0) 6
        (.node
          (.node
            (.node
              .empty
              4295000576 (0) 3
              .empty)
            4295000584 (0) 4
            .empty)
          4295000962 (0) 6
          (.node
            .empty
            4295008260 (0) 4
            .empty)))))

def part5 : Mask.Tree :=
  .node part3 4294967298 (0) 2 part4

def part6 : Mask.Tree :=
  .node part2 131200 (0) 2 part5

def part7 : Mask.Tree :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node
              .empty
              4295008644 (0) 6
              .empty)
            4295008788 (0) 6
            .empty)
          4295009182 (0) 10
          (.node
            (.node
              .empty
              4295032832 (8681085) 2
              .empty)
            4295032836 (0) 3
            .empty))
        4295032840 (0) 3
        (.node
          (.node
            (.node
              .empty
              4295032848 (0) 3
              .empty)
            4295032852 (2893695) 4
            .empty)
          4295032960 (0) 3
          (.node
            (.node
              .empty
              4295032964 (2893695) 4
              .empty)
            4295032984 (0) 5
            .empty)))
      4295033088 (0) 3
      (.node
        (.node
          (.node
            (.node
              .empty
              4295033092 (2893695) 4
              .empty)
            4295033096 (2893695) 4
            .empty)
          4295033104 (2893695) 4
          (.node
            (.node
              .empty
              4295033108 (2480310) 5
              .empty)
            4295033344 (0) 3
            .empty))
        4295033348 (2893695) 4
        (.node
          (.node
            (.node
              .empty
              4295033352 (2893695) 4
              .empty)
            4295033472 (2893695) 4
            .empty)
          4295033476 (-2480310) 5
          (.node
            .empty
            4295041024 (0) 3
            .empty))))
    4295041032 (2893695) 4
    (.node
      (.node
        (.node
          (.node
            (.node
              .empty
              4295041152 (2893695) 4
              .empty)
            4295041280 (2893695) 4
            .empty)
          4295041288 (-2480310) 5
          (.node
            (.node
              .empty
              4295041552 (0) 5
              .empty)
            4295041688 (0) 7
            .empty))
        4295065600 (0) 3
        (.node
          (.node
            (.node
              .empty
              4295065608 (2893695) 4
              .empty)
            4295065616 (2893695) 4
            .empty)
          4295065984 (0) 5
          (.node
            (.node
              .empty
              4295066008 (0) 7
              .empty)
            4295066112 (2893695) 4
            .empty)))
      4295066120 (2480310) 5
      (.node
        (.node
          (.node
            (.node
              .empty
              4295073796 (0) 5
              .empty)
            4295074180 (0) 7
            .empty)
          4295074324 (0) 7
          (.node
            (.node
              .empty
              562949953421312 (0) 1
              .empty)
            562949953421314 (0) 2
            .empty))
        562949953421316 (0) 2
        (.node
          (.node
            (.node
              .empty
              562949953421320 (0) 2
              .empty)
            562949953421326 (0) 4
            .empty)
          562949953421328 (0) 2
          (.node
            .empty
            562949953421330 (3720465) 3
            .empty)))))

def part8 : Mask.Tree :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node
              .empty
              562949953421440 (0) 2
              .empty)
            562949953421442 (3720465) 3
            .empty)
          562949953421444 (0) 3
          (.node
            (.node
              .empty
              562949953421464 (0) 4
              .empty)
            562949953421470 (0) 6
            .empty))
        562949953421568 (0) 2
        (.node
          (.node
            (.node
              .empty
              562949953421572 (0) 3
              .empty)
            562949953421576 (0) 3
            .empty)
          562949953421584 (0) 3
          (.node
            (.node
              .empty
              562949953421588 (0) 4
              .empty)
            562949953421824 (0) 2
            .empty)))
      562949953421828 (0) 3
      (.node
        (.node
          (.node
            (.node
              .empty
              562949953421832 (0) 3
              .empty)
            562949953421952 (0) 3
            .empty)
          562949953421956 (0) 4
          (.node
            (.node
              .empty
              562949953422082 (0) 4
              .empty)
            562949953422094 (0) 6
            .empty))
        562949953429504 (0) 2
        (.node
          (.node
            (.node
              .empty
              562949953429506 (3720465) 3
              .empty)
            562949953429512 (0) 3
            .empty)
          562949953429632 (0) 3
          (.node
            .empty
            562949953429634 (2811018) 4
            .empty))))
    562949953429760 (0) 3
    (.node
      (.node
        (.node
          (.node
            (.node
              .empty
              562949953429768 (0) 4
              .empty)
            562949953430032 (0) 4
            .empty)
          562949953430168 (0) 6
          (.node
            (.node
              .empty
              562949953430290 (0) 6
              .empty)
            562949953454080 (0) 2
            .empty))
        562949953454082 (3720465) 3
        (.node
          (.node
            (.node
              .empty
              562949953454088 (0) 3
              .empty)
            562949953454096 (0) 3
            .empty)
          562949953454098 (-2811018) 4
          (.node
            .empty
            562949953454464 (0) 4
            .empty)))
      562949953454488 (0) 6
      (.node
        (.node
          (.node
            (.node
              .empty
              562949953454592 (0) 3
              .empty)
            562949953454600 (0) 4
            .empty)
          562949953454978 (0) 6
          (.node
            (.node
              .empty
              562949953462276 (0) 4
              .empty)
            562949953462286 (0) 6
            .empty))
        562949953462660 (0) 6
        (.node
          (.node
            (.node
              .empty
              562949953462804 (0) 6
              .empty)
            562949953463198 (0) 10
            .empty)
          562949953486848 (8681085) 2
          (.node
            .empty
            562949953486852 (0) 3
            .empty)))))

def part9 : Mask.Tree :=
  .node part7 562949953421332 (0) 3 part8

def part10 : Mask.Tree :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node
              .empty
              562949953486864 (0) 3
              .empty)
            562949953486868 (2893695) 4
            .empty)
          562949953486976 (0) 3
          (.node
            (.node
              .empty
              562949953486980 (2893695) 4
              .empty)
            562949953487000 (0) 5
            .empty))
        562949953487104 (0) 3
        (.node
          (.node
            (.node
              .empty
              562949953487108 (2893695) 4
              .empty)
            562949953487112 (2893695) 4
            .empty)
          562949953487120 (2893695) 4
          (.node
            (.node
              .empty
              562949953487124 (2480310) 5
              .empty)
            562949953487360 (0) 3
            .empty)))
      562949953487364 (2893695) 4
      (.node
        (.node
          (.node
            (.node
              .empty
              562949953487368 (2893695) 4
              .empty)
            562949953487488 (2893695) 4
            .empty)
          562949953487492 (-2480310) 5
          (.node
            (.node
              .empty
              562949953495040 (0) 3
              .empty)
            562949953495048 (2893695) 4
            .empty))
        562949953495168 (2893695) 4
        (.node
          (.node
            (.node
              .empty
              562949953495296 (2893695) 4
              .empty)
            562949953495304 (-2480310) 5
            .empty)
          562949953495568 (0) 5
          (.node
            .empty
            562949953495704 (0) 7
            .empty))))
    562949953519616 (0) 3
    (.node
      (.node
        (.node
          (.node
            (.node
              .empty
              562949953519624 (2893695) 4
              .empty)
            562949953519632 (2893695) 4
            .empty)
          562949953520000 (0) 5
          (.node
            (.node
              .empty
              562949953520024 (0) 7
              .empty)
            562949953520128 (2893695) 4
            .empty))
        562949953520136 (2480310) 5
        (.node
          (.node
            (.node
              .empty
              562949953527812 (0) 5
              .empty)
            562949953528196 (0) 7
            .empty)
          562949953528340 (0) 7
          (.node
            .empty
            562954248519680 (0) 3
            .empty)))
      562954248519684 (0) 4
      (.node
        (.node
          (.node
            (.node
              .empty
              562954248519688 (0) 4
              .empty)
            562954248519696 (0) 4
            .empty)
          562954248519700 (0) 5
          (.node
            (.node
              .empty
              562954248519808 (0) 4
              .empty)
            562954248519812 (0) 5
            .empty))
        562954248519832 (0) 6
        (.node
          (.node
            (.node
              .empty
              562954248519936 (0) 4
              .empty)
            562954248519940 (0) 5
            .empty)
          562954248519944 (0) 5
          (.node
            .empty
            562954248519952 (0) 5
            .empty)))))

def part11 : Mask.Tree :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node
              .empty
              562954248520192 (0) 4
              .empty)
            562954248520196 (0) 5
            .empty)
          562954248520200 (0) 5
          (.node
            (.node
              .empty
              562954248520320 (0) 5
              .empty)
            562954248520324 (0) 6
            .empty))
        562954248527872 (0) 4
        (.node
          (.node
            (.node
              .empty
              562954248527880 (0) 5
              .empty)
            562954248528000 (0) 5
            .empty)
          562954248528128 (0) 5
          (.node
            (.node
              .empty
              562954248528136 (0) 6
              .empty)
            562954248528400 (0) 6
            .empty)))
      562954248528536 (0) 8
      (.node
        (.node
          (.node
            (.node
              .empty
              562954248552448 (0) 4
              .empty)
            562954248552456 (0) 5
            .empty)
          562954248552464 (0) 5
          (.node
            (.node
              .empty
              562954248552832 (0) 6
              .empty)
            562954248552856 (0) 8
            .empty))
        562954248552960 (0) 5
        (.node
          (.node
            (.node
              .empty
              562954248552968 (0) 6
              .empty)
            562954248560644 (0) 6
            .empty)
          562954248561028 (0) 8
          (.node
            .empty
            562954248561172 (0) 8
            .empty))))
    562954248585218 (0) 5
    (.node
      (.node
        (.node
          (.node
            (.node
              .empty
              562954248585230 (0) 7
              .empty)
            562954248585234 (0) 6
            .empty)
          562954248585346 (0) 6
          (.node
            (.node
              .empty
              562954248585374 (0) 9
              .empty)
            562954248585986 (0) 7
            .empty))
        562954248585998 (0) 9
        (.node
          (.node
            (.node
              .empty
              562954248593410 (0) 6
              .empty)
            562954248593538 (0) 7
            .empty)
          562954248594194 (0) 9
          (.node
            .empty
            562954248617986 (0) 6
            .empty)))
      562954248618002 (0) 7
      (.node
        (.node
          (.node
            (.node
              .empty
              562954248618882 (0) 9
              .empty)
            562954248626190 (0) 9
            .empty)
          562954248627102 (0) 13
          (.node
            (.node
              .empty
              18446744073709551616 (0) 1
              .empty)
            18446744073709551620 (0) 2
            .empty))
        18446744073709551624 (0) 2
        (.node
          (.node
            (.node
              .empty
              18446744073709551632 (0) 2
              .empty)
            18446744073709551636 (0) 3
            .empty)
          18446744073709551744 (0) 2
          (.node
            .empty
            18446744073709551748 (0) 3
            .empty)))))

def part12 : Mask.Tree :=
  .node part10 562954248519956 (0) 6 part11

def part13 : Mask.Tree :=
  .node part9 562949953486856 (0) 3 part12

def part14 : Mask.Tree :=
  .node part6 4295008270 (0) 6 part13

def part15 : Mask.Tree :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node
              .empty
              18446744073709551872 (0) 2
              .empty)
            18446744073709551876 (0) 3
            .empty)
          18446744073709551880 (0) 3
          (.node
            (.node
              .empty
              18446744073709551888 (0) 3
              .empty)
            18446744073709551892 (0) 4
            .empty))
        18446744073709552128 (0) 2
        (.node
          (.node
            (.node
              .empty
              18446744073709552132 (0) 3
              .empty)
            18446744073709552136 (0) 3
            .empty)
          18446744073709552256 (0) 3
          (.node
            (.node
              .empty
              18446744073709552260 (0) 4
              .empty)
            18446744073709559808 (0) 2
            .empty)))
      18446744073709559816 (0) 3
      (.node
        (.node
          (.node
            (.node
              .empty
              18446744073709559936 (0) 3
              .empty)
            18446744073709560064 (0) 3
            .empty)
          18446744073709560072 (0) 4
          (.node
            (.node
              .empty
              18446744073709560336 (0) 4
              .empty)
            18446744073709560472 (0) 6
            .empty))
        18446744073709584384 (0) 2
        (.node
          (.node
            (.node
              .empty
              18446744073709584392 (0) 3
              .empty)
            18446744073709584400 (0) 3
            .empty)
          18446744073709584768 (0) 4
          (.node
            .empty
            18446744073709584792 (0) 6
            .empty))))
    18446744073709584896 (0) 3
    (.node
      (.node
        (.node
          (.node
            (.node
              .empty
              18446744073709584904 (0) 4
              .empty)
            18446744073709592580 (0) 4
            .empty)
          18446744073709592964 (0) 6
          (.node
            (.node
              .empty
              18446744073709593108 (0) 6
              .empty)
            18446744073709617152 (8681085) 2
            .empty))
        18446744073709617156 (0) 3
        (.node
          (.node
            (.node
              .empty
              18446744073709617160 (0) 3
              .empty)
            18446744073709617168 (0) 3
            .empty)
          18446744073709617172 (2893695) 4
          (.node
            (.node
              .empty
              18446744073709617280 (0) 3
              .empty)
            18446744073709617284 (2893695) 4
            .empty)))
      18446744073709617304 (0) 5
      (.node
        (.node
          (.node
            (.node
              .empty
              18446744073709617408 (0) 3
              .empty)
            18446744073709617412 (2893695) 4
            .empty)
          18446744073709617416 (2893695) 4
          (.node
            (.node
              .empty
              18446744073709617424 (2893695) 4
              .empty)
            18446744073709617428 (2480310) 5
            .empty))
        18446744073709617664 (0) 3
        (.node
          (.node
            (.node
              .empty
              18446744073709617668 (2893695) 4
              .empty)
            18446744073709617672 (2893695) 4
            .empty)
          18446744073709617792 (2893695) 4
          (.node
            .empty
            18446744073709617796 (-2480310) 5
            .empty)))))

def part16 : Mask.Tree :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node
              .empty
              18446744073709625352 (2893695) 4
              .empty)
            18446744073709625472 (2893695) 4
            .empty)
          18446744073709625600 (2893695) 4
          (.node
            (.node
              .empty
              18446744073709625608 (-2480310) 5
              .empty)
            18446744073709625872 (0) 5
            .empty))
        18446744073709626008 (0) 7
        (.node
          (.node
            (.node
              .empty
              18446744073709649920 (0) 3
              .empty)
            18446744073709649928 (2893695) 4
            .empty)
          18446744073709649936 (2893695) 4
          (.node
            (.node
              .empty
              18446744073709650304 (0) 5
              .empty)
            18446744073709650328 (0) 7
            .empty)))
      18446744073709650432 (2893695) 4
      (.node
        (.node
          (.node
            (.node
              .empty
              18446744073709650440 (2480310) 5
              .empty)
            18446744073709658116 (0) 5
            .empty)
          18446744073709658500 (0) 7
          (.node
            (.node
              .empty
              18446744073709658644 (0) 7
              .empty)
            18446744073709682688 (8681085) 2
            .empty))
        18446744073709682692 (0) 3
        (.node
          (.node
            (.node
              .empty
              18446744073709682696 (0) 3
              .empty)
            18446744073709682704 (0) 3
            .empty)
          18446744073709682708 (2893695) 4
          (.node
            .empty
            18446744073709682816 (0) 3
            .empty))))
    18446744073709682820 (2893695) 4
    (.node
      (.node
        (.node
          (.node
            (.node
              .empty
              18446744073709682840 (0) 5
              .empty)
            18446744073709682944 (0) 3
            .empty)
          18446744073709682948 (2893695) 4
          (.node
            (.node
              .empty
              18446744073709682952 (2893695) 4
              .empty)
            18446744073709682960 (2893695) 4
            .empty))
        18446744073709682964 (2480310) 5
        (.node
          (.node
            (.node
              .empty
              18446744073709683200 (0) 3
              .empty)
            18446744073709683204 (2893695) 4
            .empty)
          18446744073709683208 (2893695) 4
          (.node
            .empty
            18446744073709683328 (2893695) 4
            .empty)))
      18446744073709683332 (-2480310) 5
      (.node
        (.node
          (.node
            (.node
              .empty
              18446744073709690880 (0) 3
              .empty)
            18446744073709690888 (2893695) 4
            .empty)
          18446744073709691008 (2893695) 4
          (.node
            (.node
              .empty
              18446744073709691136 (2893695) 4
              .empty)
            18446744073709691144 (-2480310) 5
            .empty))
        18446744073709691408 (0) 5
        (.node
          (.node
            (.node
              .empty
              18446744073709691544 (0) 7
              .empty)
            18446744073709715456 (0) 3
            .empty)
          18446744073709715464 (2893695) 4
          (.node
            .empty
            18446744073709715472 (2893695) 4
            .empty)))))

def part17 : Mask.Tree :=
  .node part15 18446744073709625344 (0) 3 part16

def part18 : Mask.Tree :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node
              .empty
              18446744073709715864 (0) 7
              .empty)
            18446744073709715968 (2893695) 4
            .empty)
          18446744073709715976 (2480310) 5
          (.node
            (.node
              .empty
              18446744073709723652 (0) 5
              .empty)
            18446744073709724036 (0) 7
            .empty))
        18446744073709724180 (0) 7
        (.node
          (.node
            (.node
              .empty
              18446744078004518912 (8681085) 2
              .empty)
            18446744078004518916 (0) 3
            .empty)
          18446744078004518920 (0) 3
          (.node
            (.node
              .empty
              18446744078004518928 (0) 3
              .empty)
            18446744078004518932 (2893695) 4
            .empty)))
      18446744078004519040 (0) 3
      (.node
        (.node
          (.node
            (.node
              .empty
              18446744078004519044 (2893695) 4
              .empty)
            18446744078004519064 (0) 5
            .empty)
          18446744078004519168 (0) 3
          (.node
            (.node
              .empty
              18446744078004519172 (2893695) 4
              .empty)
            18446744078004519176 (2893695) 4
            .empty))
        18446744078004519184 (2893695) 4
        (.node
          (.node
            (.node
              .empty
              18446744078004519188 (2480310) 5
              .empty)
            18446744078004519424 (0) 3
            .empty)
          18446744078004519428 (2893695) 4
          (.node
            .empty
            18446744078004519432 (2893695) 4
            .empty))))
    18446744078004519552 (2893695) 4
    (.node
      (.node
        (.node
          (.node
            (.node
              .empty
              18446744078004519556 (-2480310) 5
              .empty)
            18446744078004527104 (0) 3
            .empty)
          18446744078004527112 (2893695) 4
          (.node
            (.node
              .empty
              18446744078004527232 (2893695) 4
              .empty)
            18446744078004527360 (2893695) 4
            .empty))
        18446744078004527368 (-2480310) 5
        (.node
          (.node
            (.node
              .empty
              18446744078004527632 (0) 5
              .empty)
            18446744078004527768 (0) 7
            .empty)
          18446744078004551680 (0) 3
          (.node
            (.node
              .empty
              18446744078004551688 (2893695) 4
              .empty)
            18446744078004551696 (2893695) 4
            .empty)))
      18446744078004552064 (0) 5
      (.node
        (.node
          (.node
            (.node
              .empty
              18446744078004552088 (0) 7
              .empty)
            18446744078004552192 (2893695) 4
            .empty)
          18446744078004552200 (2480310) 5
          (.node
            (.node
              .empty
              18446744078004559876 (0) 5
              .empty)
            18446744078004560260 (0) 7
            .empty))
        18446744078004560404 (0) 7
        (.node
          (.node
            (.node
              .empty
              18446744078004584448 (7440930) 3
              .empty)
            18446744078004584452 (0) 4
            .empty)
          18446744078004584456 (0) 4
          (.node
            .empty
            18446744078004584464 (0) 4
            .empty)))))

def part19 : Mask.Tree :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node
              .empty
              18446744078004584576 (0) 4
              .empty)
            18446744078004584580 (2480310) 5
            .empty)
          18446744078004584600 (0) 6
          (.node
            (.node
              .empty
              18446744078004584704 (0) 4
              .empty)
            18446744078004584708 (2480310) 5
            .empty))
        18446744078004584712 (2480310) 5
        (.node
          (.node
            (.node
              .empty
              18446744078004584720 (2480310) 5
              .empty)
            18446744078004584724 (2125980) 6
            .empty)
          18446744078004584960 (0) 4
          (.node
            (.node
              .empty
              18446744078004584964 (2480310) 5
              .empty)
            18446744078004584968 (2480310) 5
            .empty)))
      18446744078004585088 (2480310) 5
      (.node
        (.node
          (.node
            (.node
              .empty
              18446744078004585092 (-2125980) 6
              .empty)
            18446744078004592640 (0) 4
            .empty)
          18446744078004592648 (2480310) 5
          (.node
            (.node
              .empty
              18446744078004592768 (2480310) 5
              .empty)
            18446744078004592896 (2480310) 5
            .empty))
        18446744078004592904 (-2125980) 6
        (.node
          (.node
            (.node
              .empty
              18446744078004593168 (0) 6
              .empty)
            18446744078004593304 (0) 8
            .empty)
          18446744078004617216 (0) 4
          (.node
            .empty
            18446744078004617224 (2480310) 5
            .empty))))
    18446744078004617232 (2480310) 5
    (.node
      (.node
        (.node
          (.node
            (.node
              .empty
              18446744078004617600 (0) 6
              .empty)
            18446744078004617624 (0) 8
            .empty)
          18446744078004617728 (2480310) 5
          (.node
            (.node
              .empty
              18446744078004617736 (2125980) 6
              .empty)
            18446744078004625412 (0) 6
            .empty))
        18446744078004625796 (0) 8
        (.node
          (.node
            (.node
              .empty
              18446744078004625940 (0) 8
              .empty)
            36893488147419103232 (0) 1
            .empty)
          36893488147419103236 (0) 2
          (.node
            .empty
            36893488147419103240 (0) 2
            .empty)))
      36893488147419103248 (0) 2
      (.node
        (.node
          (.node
            (.node
              .empty
              36893488147419103252 (0) 3
              .empty)
            36893488147419103360 (0) 2
            .empty)
          36893488147419103364 (0) 3
          (.node
            (.node
              .empty
              36893488147419103384 (0) 4
              .empty)
            36893488147419103488 (0) 2
            .empty))
        36893488147419103492 (0) 3
        (.node
          (.node
            (.node
              .empty
              36893488147419103496 (0) 3
              .empty)
            36893488147419103504 (0) 3
            .empty)
          36893488147419103508 (0) 4
          (.node
            .empty
            36893488147419103744 (0) 2
            .empty)))))

def part20 : Mask.Tree :=
  .node part18 18446744078004584468 (2480310) 5 part19

def part21 : Mask.Tree :=
  .node part17 18446744073709715840 (0) 5 part20

def part22 : Mask.Tree :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node
              .empty
              36893488147419103752 (0) 3
              .empty)
            36893488147419103872 (0) 3
            .empty)
          36893488147419103876 (0) 4
          (.node
            (.node
              .empty
              36893488147419111424 (0) 2
              .empty)
            36893488147419111432 (0) 3
            .empty))
        36893488147419111552 (0) 3
        (.node
          (.node
            (.node
              .empty
              36893488147419111680 (0) 3
              .empty)
            36893488147419111688 (0) 4
            .empty)
          36893488147419111952 (0) 4
          (.node
            (.node
              .empty
              36893488147419112088 (0) 6
              .empty)
            36893488147419136000 (0) 2
            .empty)))
      36893488147419136008 (0) 3
      (.node
        (.node
          (.node
            (.node
              .empty
              36893488147419136016 (0) 3
              .empty)
            36893488147419136384 (0) 4
            .empty)
          36893488147419136408 (0) 6
          (.node
            (.node
              .empty
              36893488147419136512 (0) 3
              .empty)
            36893488147419136520 (0) 4
            .empty))
        36893488147419144196 (0) 4
        (.node
          (.node
            (.node
              .empty
              36893488147419144580 (0) 6
              .empty)
            36893488147419144724 (0) 6
            .empty)
          36893488147419168768 (8681085) 2
          (.node
            .empty
            36893488147419168772 (0) 3
            .empty))))
    36893488147419168776 (0) 3
    (.node
      (.node
        (.node
          (.node
            (.node
              .empty
              36893488147419168784 (0) 3
              .empty)
            36893488147419168788 (2893695) 4
            .empty)
          36893488147419168896 (0) 3
          (.node
            (.node
              .empty
              36893488147419168900 (2893695) 4
              .empty)
            36893488147419168920 (0) 5
            .empty))
        36893488147419169024 (0) 3
        (.node
          (.node
            (.node
              .empty
              36893488147419169028 (2893695) 4
              .empty)
            36893488147419169032 (2893695) 4
            .empty)
          36893488147419169040 (2893695) 4
          (.node
            (.node
              .empty
              36893488147419169044 (2480310) 5
              .empty)
            36893488147419169280 (0) 3
            .empty)))
      36893488147419169284 (2893695) 4
      (.node
        (.node
          (.node
            (.node
              .empty
              36893488147419169288 (2893695) 4
              .empty)
            36893488147419169408 (2893695) 4
            .empty)
          36893488147419169412 (-2480310) 5
          (.node
            (.node
              .empty
              36893488147419176960 (0) 3
              .empty)
            36893488147419176968 (2893695) 4
            .empty))
        36893488147419177088 (2893695) 4
        (.node
          (.node
            (.node
              .empty
              36893488147419177216 (2893695) 4
              .empty)
            36893488147419177224 (-2480310) 5
            .empty)
          36893488147419177488 (0) 5
          (.node
            .empty
            36893488147419177624 (0) 7
            .empty)))))

def part23 : Mask.Tree :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node
              .empty
              36893488147419201544 (2893695) 4
              .empty)
            36893488147419201552 (2893695) 4
            .empty)
          36893488147419201920 (0) 5
          (.node
            (.node
              .empty
              36893488147419201944 (0) 7
              .empty)
            36893488147419202048 (2893695) 4
            .empty))
        36893488147419202056 (2480310) 5
        (.node
          (.node
            (.node
              .empty
              36893488147419209732 (0) 5
              .empty)
            36893488147419210116 (0) 7
            .empty)
          36893488147419210260 (0) 7
          (.node
            (.node
              .empty
              36893488147419234304 (8681085) 2
              .empty)
            36893488147419234308 (0) 3
            .empty)))
      36893488147419234312 (0) 3
      (.node
        (.node
          (.node
            (.node
              .empty
              36893488147419234320 (0) 3
              .empty)
            36893488147419234324 (2893695) 4
            .empty)
          36893488147419234432 (0) 3
          (.node
            (.node
              .empty
              36893488147419234436 (2893695) 4
              .empty)
            36893488147419234456 (0) 5
            .empty))
        36893488147419234560 (0) 3
        (.node
          (.node
            (.node
              .empty
              36893488147419234564 (2893695) 4
              .empty)
            36893488147419234568 (2893695) 4
            .empty)
          36893488147419234576 (2893695) 4
          (.node
            .empty
            36893488147419234580 (2480310) 5
            .empty))))
    36893488147419234816 (0) 3
    (.node
      (.node
        (.node
          (.node
            (.node
              .empty
              36893488147419234820 (2893695) 4
              .empty)
            36893488147419234824 (2893695) 4
            .empty)
          36893488147419234944 (2893695) 4
          (.node
            (.node
              .empty
              36893488147419234948 (-2480310) 5
              .empty)
            36893488147419242496 (0) 3
            .empty))
        36893488147419242504 (2893695) 4
        (.node
          (.node
            (.node
              .empty
              36893488147419242624 (2893695) 4
              .empty)
            36893488147419242752 (2893695) 4
            .empty)
          36893488147419242760 (-2480310) 5
          (.node
            .empty
            36893488147419243024 (0) 5
            .empty)))
      36893488147419243160 (0) 7
      (.node
        (.node
          (.node
            (.node
              .empty
              36893488147419267072 (0) 3
              .empty)
            36893488147419267080 (2893695) 4
            .empty)
          36893488147419267088 (2893695) 4
          (.node
            (.node
              .empty
              36893488147419267456 (0) 5
              .empty)
            36893488147419267480 (0) 7
            .empty))
        36893488147419267584 (2893695) 4
        (.node
          (.node
            (.node
              .empty
              36893488147419267592 (2480310) 5
              .empty)
            36893488147419275268 (0) 5
            .empty)
          36893488147419275652 (0) 7
          (.node
            .empty
            36893488147419275796 (0) 7
            .empty)))))

def part24 : Mask.Tree :=
  .node part22 36893488147419201536 (0) 3 part23

def part25 : Mask.Tree :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node
              .empty
              36894051097372524548 (0) 3
              .empty)
            36894051097372524552 (0) 3
            .empty)
          36894051097372524560 (0) 3
          (.node
            (.node
              .empty
              36894051097372524564 (2893695) 4
              .empty)
            36894051097372524672 (0) 3
            .empty))
        36894051097372524676 (2893695) 4
        (.node
          (.node
            (.node
              .empty
              36894051097372524696 (0) 5
              .empty)
            36894051097372524800 (0) 3
            .empty)
          36894051097372524804 (2893695) 4
          (.node
            (.node
              .empty
              36894051097372524808 (2893695) 4
              .empty)
            36894051097372524816 (2893695) 4
            .empty)))
      36894051097372524820 (2480310) 5
      (.node
        (.node
          (.node
            (.node
              .empty
              36894051097372525056 (0) 3
              .empty)
            36894051097372525060 (2893695) 4
            .empty)
          36894051097372525064 (2893695) 4
          (.node
            (.node
              .empty
              36894051097372525184 (2893695) 4
              .empty)
            36894051097372525188 (-2480310) 5
            .empty))
        36894051097372532736 (0) 3
        (.node
          (.node
            (.node
              .empty
              36894051097372532744 (2893695) 4
              .empty)
            36894051097372532864 (2893695) 4
            .empty)
          36894051097372532992 (2893695) 4
          (.node
            .empty
            36894051097372533000 (-2480310) 5
            .empty))))
    36894051097372533264 (0) 5
    (.node
      (.node
        (.node
          (.node
            (.node
              .empty
              36894051097372533400 (0) 7
              .empty)
            36894051097372557312 (0) 3
            .empty)
          36894051097372557320 (2893695) 4
          (.node
            (.node
              .empty
              36894051097372557328 (2893695) 4
              .empty)
            36894051097372557696 (0) 5
            .empty))
        36894051097372557720 (0) 7
        (.node
          (.node
            (.node
              .empty
              36894051097372557824 (2893695) 4
              .empty)
            36894051097372557832 (2480310) 5
            .empty)
          36894051097372565508 (0) 5
          (.node
            .empty
            36894051097372565892 (0) 7
            .empty)))
      36894051097372566036 (0) 7
      (.node
        (.node
          (.node
            (.node
              .empty
              36894051097372590080 (-7440930) 3
              .empty)
            36894051097372590084 (0) 4
            .empty)
          36894051097372590088 (0) 4
          (.node
            (.node
              .empty
              36894051097372590096 (0) 4
              .empty)
            36894051097372590100 (-2480310) 5
            .empty))
        36894051097372590208 (0) 4
        (.node
          (.node
            (.node
              .empty
              36894051097372590212 (-2480310) 5
              .empty)
            36894051097372590232 (0) 6
            .empty)
          36894051097372590336 (0) 4
          (.node
            .empty
            36894051097372590340 (-2480310) 5
            .empty)))))

def part26 : Mask.Tree :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node
              .empty
              36894051097372590352 (-2480310) 5
              .empty)
            36894051097372590356 (-2125980) 6
            .empty)
          36894051097372590592 (0) 4
          (.node
            (.node
              .empty
              36894051097372590596 (-2480310) 5
              .empty)
            36894051097372590600 (-2480310) 5
            .empty))
        36894051097372590720 (-2480310) 5
        (.node
          (.node
            (.node
              .empty
              36894051097372590724 (2125980) 6
              .empty)
            36894051097372598272 (0) 4
            .empty)
          36894051097372598280 (-2480310) 5
          (.node
            (.node
              .empty
              36894051097372598400 (-2480310) 5
              .empty)
            36894051097372598528 (-2480310) 5
            .empty)))
      36894051097372598536 (2125980) 6
      (.node
        (.node
          (.node
            (.node
              .empty
              36894051097372598800 (0) 6
              .empty)
            36894051097372598936 (0) 8
            .empty)
          36894051097372622848 (0) 4
          (.node
            (.node
              .empty
              36894051097372622856 (-2480310) 5
              .empty)
            36894051097372622864 (-2480310) 5
            .empty))
        36894051097372623232 (0) 6
        (.node
          (.node
            (.node
              .empty
              36894051097372623256 (0) 8
              .empty)
            36894051097372623360 (-2480310) 5
            .empty)
          36894051097372623368 (-2125980) 6
          (.node
            .empty
            36894051097372631044 (0) 6
            .empty))))
    36894051097372631428 (0) 8
    (.node
      (.node
        (.node
          (.node
            (.node
              .empty
              36894051097372631572 (0) 8
              .empty)
            55340232221128654850 (0) 3
            .empty)
          55340232221128654862 (0) 5
          (.node
            (.node
              .empty
              55340232221128654866 (0) 4
              .empty)
            55340232221128654978 (0) 4
            .empty))
        55340232221128655006 (0) 7
        (.node
          (.node
            (.node
              .empty
              55340232221128655618 (0) 5
              .empty)
            55340232221128655630 (0) 7
            .empty)
          55340232221128663042 (0) 4
          (.node
            .empty
            55340232221128663170 (0) 5
            .empty)))
      55340232221128663826 (0) 7
      (.node
        (.node
          (.node
            (.node
              .empty
              55340232221128687618 (0) 4
              .empty)
            55340232221128687634 (0) 5
            .empty)
          55340232221128688514 (0) 7
          (.node
            (.node
              .empty
              55340232221128695822 (0) 7
              .empty)
            55340232221128696734 (0) 11
            .empty))
        55340232221128851458 (0) 5
        (.node
          (.node
            (.node
              .empty
              55340232221128851470 (0) 7
              .empty)
            55340232221128851474 (0) 6
            .empty)
          55340232221128851586 (0) 6
          (.node
            .empty
            55340232221128851614 (0) 9
            .empty)))))

def part27 : Mask.Tree :=
  .node part25 36894051097372590344 (-2480310) 5 part26

def part28 : Mask.Tree :=
  .node part24 36894051097372524544 (8681085) 2 part27

def part29 : Mask.Tree :=
  .node part21 36893488147419103748 (0) 3 part28

def part30 : Mask.Tree :=
  .node part14 18446744073709551768 (0) 4 part29

def part31 : Mask.Tree :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node
              .empty
              55340232221128852238 (0) 9
              .empty)
            55340232221128859650 (0) 6
            .empty)
          55340232221128859778 (0) 7
          (.node
            (.node
              .empty
              55340232221128860434 (0) 9
              .empty)
            55340232221128884226 (0) 6
            .empty))
        55340232221128884242 (0) 7
        (.node
          (.node
            (.node
              .empty
              55340232221128885122 (0) 9
              .empty)
            55340232221128892430 (0) 9
            .empty)
          55340232221128893342 (0) 13
          (.node
            (.node
              .empty
              158456325028528675187087900672 (0) 1
              .empty)
            158456325028528675187087900674 (0) 2
            .empty)))
      158456325028528675187087900676 (0) 2
      (.node
        (.node
          (.node
            (.node
              .empty
              158456325028528675187087900680 (0) 2
              .empty)
            158456325028528675187087900686 (0) 4
            .empty)
          158456325028528675187087900688 (0) 2
          (.node
            (.node
              .empty
              158456325028528675187087900690 (3720465) 3
              .empty)
            158456325028528675187087900692 (0) 3
            .empty))
        158456325028528675187087900800 (0) 2
        (.node
          (.node
            (.node
              .empty
              158456325028528675187087900802 (3720465) 3
              .empty)
            158456325028528675187087900804 (0) 3
            .empty)
          158456325028528675187087900824 (0) 4
          (.node
            .empty
            158456325028528675187087900830 (0) 6
            .empty))))
    158456325028528675187087900928 (0) 2
    (.node
      (.node
        (.node
          (.node
            (.node
              .empty
              158456325028528675187087900932 (0) 3
              .empty)
            158456325028528675187087900936 (0) 3
            .empty)
          158456325028528675187087900944 (0) 3
          (.node
            (.node
              .empty
              158456325028528675187087900948 (0) 4
              .empty)
            158456325028528675187087901184 (0) 2
            .empty))
        158456325028528675187087901188 (0) 3
        (.node
          (.node
            (.node
              .empty
              158456325028528675187087901192 (0) 3
              .empty)
            158456325028528675187087901312 (0) 3
            .empty)
          158456325028528675187087901316 (0) 4
          (.node
            (.node
              .empty
              158456325028528675187087901442 (0) 4
              .empty)
            158456325028528675187087901454 (0) 6
            .empty)))
      158456325028528675187087908864 (0) 2
      (.node
        (.node
          (.node
            (.node
              .empty
              158456325028528675187087908866 (3720465) 3
              .empty)
            158456325028528675187087908872 (0) 3
            .empty)
          158456325028528675187087908992 (0) 3
          (.node
            (.node
              .empty
              158456325028528675187087908994 (2811018) 4
              .empty)
            158456325028528675187087909120 (0) 3
            .empty))
        158456325028528675187087909128 (0) 4
        (.node
          (.node
            (.node
              .empty
              158456325028528675187087909392 (0) 4
              .empty)
            158456325028528675187087909528 (0) 6
            .empty)
          158456325028528675187087909650 (0) 6
          (.node
            .empty
            158456325028528675187087933440 (0) 2
            .empty)))))

def part32 : Mask.Tree :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node
              .empty
              158456325028528675187087933448 (0) 3
              .empty)
            158456325028528675187087933456 (0) 3
            .empty)
          158456325028528675187087933458 (-2811018) 4
          (.node
            (.node
              .empty
              158456325028528675187087933824 (0) 4
              .empty)
            158456325028528675187087933848 (0) 6
            .empty))
        158456325028528675187087933952 (0) 3
        (.node
          (.node
            (.node
              .empty
              158456325028528675187087933960 (0) 4
              .empty)
            158456325028528675187087934338 (0) 6
            .empty)
          158456325028528675187087941636 (0) 4
          (.node
            (.node
              .empty
              158456325028528675187087941646 (0) 6
              .empty)
            158456325028528675187087942020 (0) 6
            .empty)))
      158456325028528675187087942164 (0) 6
      (.node
        (.node
          (.node
            (.node
              .empty
              158456325028528675187087942558 (0) 10
              .empty)
            158456325028528675187088031744 (8681085) 2
            .empty)
          158456325028528675187088031748 (0) 3
          (.node
            (.node
              .empty
              158456325028528675187088031752 (0) 3
              .empty)
            158456325028528675187088031760 (0) 3
            .empty))
        158456325028528675187088031764 (2893695) 4
        (.node
          (.node
            (.node
              .empty
              158456325028528675187088031872 (0) 3
              .empty)
            158456325028528675187088031876 (2893695) 4
            .empty)
          158456325028528675187088031896 (0) 5
          (.node
            .empty
            158456325028528675187088032000 (0) 3
            .empty))))
    158456325028528675187088032004 (2893695) 4
    (.node
      (.node
        (.node
          (.node
            (.node
              .empty
              158456325028528675187088032008 (2893695) 4
              .empty)
            158456325028528675187088032016 (2893695) 4
            .empty)
          158456325028528675187088032020 (2480310) 5
          (.node
            (.node
              .empty
              158456325028528675187088032256 (0) 3
              .empty)
            158456325028528675187088032260 (2893695) 4
            .empty))
        158456325028528675187088032264 (2893695) 4
        (.node
          (.node
            (.node
              .empty
              158456325028528675187088032384 (2893695) 4
              .empty)
            158456325028528675187088032388 (-2480310) 5
            .empty)
          158456325028528675187088039936 (0) 3
          (.node
            .empty
            158456325028528675187088039944 (2893695) 4
            .empty)))
      158456325028528675187088040064 (2893695) 4
      (.node
        (.node
          (.node
            (.node
              .empty
              158456325028528675187088040192 (2893695) 4
              .empty)
            158456325028528675187088040200 (-2480310) 5
            .empty)
          158456325028528675187088040464 (0) 5
          (.node
            (.node
              .empty
              158456325028528675187088040600 (0) 7
              .empty)
            158456325028528675187088064512 (0) 3
            .empty))
        158456325028528675187088064520 (2893695) 4
        (.node
          (.node
            (.node
              .empty
              158456325028528675187088064528 (2893695) 4
              .empty)
            158456325028528675187088064896 (0) 5
            .empty)
          158456325028528675187088064920 (0) 7
          (.node
            .empty
            158456325028528675187088065024 (2893695) 4
            .empty)))))

def part33 : Mask.Tree :=
  .node part31 158456325028528675187087933442 (3720465) 3 part32

def part34 : Mask.Tree :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node
              .empty
              158456325028528675187088072708 (0) 5
              .empty)
            158456325028528675187088073092 (0) 7
            .empty)
          158456325028528675187088073236 (0) 7
          (.node
            (.node
              .empty
              158456325028529238137041321984 (8681085) 2
              .empty)
            158456325028529238137041321986 (0) 3
            .empty))
        158456325028529238137041321988 (0) 3
        (.node
          (.node
            (.node
              .empty
              158456325028529238137041321992 (0) 3
              .empty)
            158456325028529238137041321998 (0) 5
            .empty)
          158456325028529238137041322000 (0) 3
          (.node
            (.node
              .empty
              158456325028529238137041322002 (2811018) 4
              .empty)
            158456325028529238137041322004 (2893695) 4
            .empty)))
      158456325028529238137041322112 (0) 3
      (.node
        (.node
          (.node
            (.node
              .empty
              158456325028529238137041322114 (2811018) 4
              .empty)
            158456325028529238137041322116 (2893695) 4
            .empty)
          158456325028529238137041322136 (0) 5
          (.node
            (.node
              .empty
              158456325028529238137041322142 (0) 7
              .empty)
            158456325028529238137041322240 (0) 3
            .empty))
        158456325028529238137041322244 (2893695) 4
        (.node
          (.node
            (.node
              .empty
              158456325028529238137041322248 (2893695) 4
              .empty)
            158456325028529238137041322256 (2893695) 4
            .empty)
          158456325028529238137041322260 (2480310) 5
          (.node
            .empty
            158456325028529238137041322496 (0) 3
            .empty))))
    158456325028529238137041322500 (2893695) 4
    (.node
      (.node
        (.node
          (.node
            (.node
              .empty
              158456325028529238137041322504 (2893695) 4
              .empty)
            158456325028529238137041322624 (2893695) 4
            .empty)
          158456325028529238137041322628 (-2480310) 5
          (.node
            (.node
              .empty
              158456325028529238137041322754 (0) 5
              .empty)
            158456325028529238137041322766 (0) 7
            .empty))
        158456325028529238137041330176 (0) 3
        (.node
          (.node
            (.node
              .empty
              158456325028529238137041330178 (2811018) 4
              .empty)
            158456325028529238137041330184 (2893695) 4
            .empty)
          158456325028529238137041330304 (2893695) 4
          (.node
            (.node
              .empty
              158456325028529238137041330306 (2336292) 5
              .empty)
            158456325028529238137041330432 (2893695) 4
            .empty)))
      158456325028529238137041330440 (-2480310) 5
      (.node
        (.node
          (.node
            (.node
              .empty
              158456325028529238137041330704 (0) 5
              .empty)
            158456325028529238137041330840 (0) 7
            .empty)
          158456325028529238137041330962 (0) 7
          (.node
            (.node
              .empty
              158456325028529238137041354752 (0) 3
              .empty)
            158456325028529238137041354754 (2811018) 4
            .empty))
        158456325028529238137041354760 (2893695) 4
        (.node
          (.node
            (.node
              .empty
              158456325028529238137041354768 (2893695) 4
              .empty)
            158456325028529238137041354770 (-2336292) 5
            .empty)
          158456325028529238137041355136 (0) 5
          (.node
            .empty
            158456325028529238137041355160 (0) 7
            .empty)))))

def part35 : Mask.Tree :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node
              .empty
              158456325028529238137041355272 (2480310) 5
              .empty)
            158456325028529238137041355650 (0) 7
            .empty)
          158456325028529238137041362948 (0) 5
          (.node
            (.node
              .empty
              158456325028529238137041362958 (0) 7
              .empty)
            158456325028529238137041363332 (0) 7
            .empty))
        158456325028529238137041363476 (0) 7
        (.node
          (.node
            (.node
              .empty
              158456325028529238137041363870 (0) 11
              .empty)
            158456325046975419260797452288 (8681085) 2
            .empty)
          158456325046975419260797452292 (0) 3
          (.node
            (.node
              .empty
              158456325046975419260797452296 (0) 3
              .empty)
            158456325046975419260797452304 (0) 3
            .empty)))
      158456325046975419260797452308 (2893695) 4
      (.node
        (.node
          (.node
            (.node
              .empty
              158456325046975419260797452416 (0) 3
              .empty)
            158456325046975419260797452420 (2893695) 4
            .empty)
          158456325046975419260797452440 (0) 5
          (.node
            (.node
              .empty
              158456325046975419260797452544 (0) 3
              .empty)
            158456325046975419260797452548 (2893695) 4
            .empty))
        158456325046975419260797452552 (2893695) 4
        (.node
          (.node
            (.node
              .empty
              158456325046975419260797452560 (2893695) 4
              .empty)
            158456325046975419260797452564 (2480310) 5
            .empty)
          158456325046975419260797452800 (0) 3
          (.node
            .empty
            158456325046975419260797452804 (2893695) 4
            .empty))))
    158456325046975419260797452808 (2893695) 4
    (.node
      (.node
        (.node
          (.node
            (.node
              .empty
              158456325046975419260797452928 (2893695) 4
              .empty)
            158456325046975419260797452932 (-2480310) 5
            .empty)
          158456325046975419260797460480 (0) 3
          (.node
            (.node
              .empty
              158456325046975419260797460488 (2893695) 4
              .empty)
            158456325046975419260797460608 (2893695) 4
            .empty))
        158456325046975419260797460736 (2893695) 4
        (.node
          (.node
            (.node
              .empty
              158456325046975419260797460744 (-2480310) 5
              .empty)
            158456325046975419260797461008 (0) 5
            .empty)
          158456325046975419260797461144 (0) 7
          (.node
            .empty
            158456325046975419260797485056 (0) 3
            .empty)))
      158456325046975419260797485064 (2893695) 4
      (.node
        (.node
          (.node
            (.node
              .empty
              158456325046975419260797485072 (2893695) 4
              .empty)
            158456325046975419260797485440 (0) 5
            .empty)
          158456325046975419260797485464 (0) 7
          (.node
            (.node
              .empty
              158456325046975419260797485568 (2893695) 4
              .empty)
            158456325046975419260797485576 (2480310) 5
            .empty))
        158456325046975419260797493252 (0) 5
        (.node
          (.node
            (.node
              .empty
              158456325046975419260797493636 (0) 7
              .empty)
            158456325046975419260797493780 (0) 7
            .empty)
          158456325046975419260797583360 (-7440930) 3
          (.node
            .empty
            158456325046975419260797583364 (0) 4
            .empty)))))

def part36 : Mask.Tree :=
  .node part34 158456325028529238137041355264 (2893695) 4 part35

def part37 : Mask.Tree :=
  .node part33 158456325028528675187088065032 (2480310) 5 part36

def part38 : Mask.Tree :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node
              .empty
              158456325046975419260797583376 (0) 4
              .empty)
            158456325046975419260797583380 (-2480310) 5
            .empty)
          158456325046975419260797583488 (0) 4
          (.node
            (.node
              .empty
              158456325046975419260797583492 (-2480310) 5
              .empty)
            158456325046975419260797583512 (0) 6
            .empty))
        158456325046975419260797583616 (0) 4
        (.node
          (.node
            (.node
              .empty
              158456325046975419260797583620 (-2480310) 5
              .empty)
            158456325046975419260797583624 (-2480310) 5
            .empty)
          158456325046975419260797583632 (-2480310) 5
          (.node
            (.node
              .empty
              158456325046975419260797583636 (-2125980) 6
              .empty)
            158456325046975419260797583872 (0) 4
            .empty)))
      158456325046975419260797583876 (-2480310) 5
      (.node
        (.node
          (.node
            (.node
              .empty
              158456325046975419260797583880 (-2480310) 5
              .empty)
            158456325046975419260797584000 (-2480310) 5
            .empty)
          158456325046975419260797584004 (2125980) 6
          (.node
            (.node
              .empty
              158456325046975419260797591552 (0) 4
              .empty)
            158456325046975419260797591560 (-2480310) 5
            .empty))
        158456325046975419260797591680 (-2480310) 5
        (.node
          (.node
            (.node
              .empty
              158456325046975419260797591808 (-2480310) 5
              .empty)
            158456325046975419260797591816 (2125980) 6
            .empty)
          158456325046975419260797592080 (0) 6
          (.node
            .empty
            158456325046975419260797592216 (0) 8
            .empty))))
    158456325046975419260797616128 (0) 4
    (.node
      (.node
        (.node
          (.node
            (.node
              .empty
              158456325046975419260797616136 (-2480310) 5
              .empty)
            158456325046975419260797616144 (-2480310) 5
            .empty)
          158456325046975419260797616512 (0) 6
          (.node
            (.node
              .empty
              158456325046975419260797616536 (0) 8
              .empty)
            158456325046975419260797616640 (-2480310) 5
            .empty))
        158456325046975419260797616648 (-2125980) 6
        (.node
          (.node
            (.node
              .empty
              158456325046975419260797624324 (0) 6
              .empty)
            158456325046975419260797624708 (0) 8
            .empty)
          158456325046975419260797624852 (0) 8
          (.node
            (.node
              .empty
              158456325065422163338801971200 (0) 3
              .empty)
            158456325065422163338801971204 (0) 4
            .empty)))
      158456325065422163338801971208 (0) 4
      (.node
        (.node
          (.node
            (.node
              .empty
              158456325065422163338801971216 (0) 4
              .empty)
            158456325065422163338801971220 (0) 5
            .empty)
          158456325065422163338801971328 (0) 4
          (.node
            (.node
              .empty
              158456325065422163338801971332 (0) 5
              .empty)
            158456325065422163338801971352 (0) 6
            .empty))
        158456325065422163338801971456 (0) 4
        (.node
          (.node
            (.node
              .empty
              158456325065422163338801971460 (0) 5
              .empty)
            158456325065422163338801971464 (0) 5
            .empty)
          158456325065422163338801971472 (0) 5
          (.node
            .empty
            158456325065422163338801971476 (0) 6
            .empty)))))

def part39 : Mask.Tree :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node
              .empty
              158456325065422163338801971716 (0) 5
              .empty)
            158456325065422163338801971720 (0) 5
            .empty)
          158456325065422163338801971840 (0) 5
          (.node
            (.node
              .empty
              158456325065422163338801971844 (0) 6
              .empty)
            158456325065422163338801979392 (0) 4
            .empty))
        158456325065422163338801979400 (0) 5
        (.node
          (.node
            (.node
              .empty
              158456325065422163338801979520 (0) 5
              .empty)
            158456325065422163338801979648 (0) 5
            .empty)
          158456325065422163338801979656 (0) 6
          (.node
            (.node
              .empty
              158456325065422163338801979920 (0) 6
              .empty)
            158456325065422163338801980056 (0) 8
            .empty)))
      158456325065422163338802003968 (0) 4
      (.node
        (.node
          (.node
            (.node
              .empty
              158456325065422163338802003976 (0) 5
              .empty)
            158456325065422163338802003984 (0) 5
            .empty)
          158456325065422163338802004352 (0) 6
          (.node
            (.node
              .empty
              158456325065422163338802004376 (0) 8
              .empty)
            158456325065422163338802004480 (0) 5
            .empty))
        158456325065422163338802004488 (0) 6
        (.node
          (.node
            (.node
              .empty
              158456325065422163338802012164 (0) 6
              .empty)
            158456325065422163338802012548 (0) 8
            .empty)
          158456325065422163338802012692 (0) 8
          (.node
            .empty
            158456325065422726288755523584 (0) 5
            .empty))))
    158456325065422726288755523588 (0) 6
    (.node
      (.node
        (.node
          (.node
            (.node
              .empty
              158456325065422726288755523592 (0) 6
              .empty)
            158456325065422726288755523600 (0) 6
            .empty)
          158456325065422726288755523604 (0) 7
          (.node
            (.node
              .empty
              158456325065422726288755523712 (0) 6
              .empty)
            158456325065422726288755523716 (0) 7
            .empty))
        158456325065422726288755523736 (0) 8
        (.node
          (.node
            (.node
              .empty
              158456325065422726288755523840 (0) 6
              .empty)
            158456325065422726288755523844 (0) 7
            .empty)
          158456325065422726288755523848 (0) 7
          (.node
            .empty
            158456325065422726288755523856 (0) 7
            .empty)))
      158456325065422726288755523860 (0) 8
      (.node
        (.node
          (.node
            (.node
              .empty
              158456325065422726288755524096 (0) 6
              .empty)
            158456325065422726288755524100 (0) 7
            .empty)
          158456325065422726288755524104 (0) 7
          (.node
            (.node
              .empty
              158456325065422726288755524224 (0) 7
              .empty)
            158456325065422726288755524228 (0) 8
            .empty))
        158456325065422726288755531776 (0) 6
        (.node
          (.node
            (.node
              .empty
              158456325065422726288755531784 (0) 7
              .empty)
            158456325065422726288755531904 (0) 7
            .empty)
          158456325065422726288755532032 (0) 7
          (.node
            .empty
            158456325065422726288755532040 (0) 8
            .empty)))))

def part40 : Mask.Tree :=
  .node part38 158456325065422163338801971712 (0) 4 part39

def part41 : Mask.Tree :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node
              .empty
              158456325065422726288755532440 (0) 10
              .empty)
            158456325065422726288755556352 (0) 6
            .empty)
          158456325065422726288755556360 (0) 7
          (.node
            (.node
              .empty
              158456325065422726288755556368 (0) 7
              .empty)
            158456325065422726288755556736 (0) 8
            .empty))
        158456325065422726288755556760 (0) 10
        (.node
          (.node
            (.node
              .empty
              158456325065422726288755556864 (0) 7
              .empty)
            158456325065422726288755556872 (0) 8
            .empty)
          158456325065422726288755564548 (0) 8
          (.node
            (.node
              .empty
              158456325065422726288755564932 (0) 10
              .empty)
            158456325065422726288755565076 (0) 10
            .empty)))
      158456325083868907412511522818 (0) 5
      (.node
        (.node
          (.node
            (.node
              .empty
              158456325083868907412511522830 (0) 7
              .empty)
            158456325083868907412511522834 (0) 6
            .empty)
          158456325083868907412511522946 (0) 6
          (.node
            (.node
              .empty
              158456325083868907412511522974 (0) 9
              .empty)
            158456325083868907412511523586 (0) 7
            .empty))
        158456325083868907412511523598 (0) 9
        (.node
          (.node
            (.node
              .empty
              158456325083868907412511531010 (0) 6
              .empty)
            158456325083868907412511531138 (0) 7
            .empty)
          158456325083868907412511531794 (0) 9
          (.node
            .empty
            158456325083868907412511555586 (0) 6
            .empty))))
    158456325083868907412511555602 (0) 7
    (.node
      (.node
        (.node
          (.node
            (.node
              .empty
              158456325083868907412511556482 (0) 9
              .empty)
            158456325083868907412511563790 (0) 9
            .empty)
          158456325083868907412511564702 (0) 13
          (.node
            (.node
              .empty
              10384593717069655257060992658440192 (0) 1
              .empty)
            10384593717069655257060992658440194 (0) 2
            .empty))
        10384593717069655257060992658440196 (0) 2
        (.node
          (.node
            (.node
              .empty
              10384593717069655257060992658440200 (0) 2
              .empty)
            10384593717069655257060992658440206 (0) 4
            .empty)
          10384593717069655257060992658440208 (0) 2
          (.node
            .empty
            10384593717069655257060992658440210 (3720465) 3
            .empty)))
      10384593717069655257060992658440212 (0) 3
      (.node
        (.node
          (.node
            (.node
              .empty
              10384593717069655257060992658440320 (0) 2
              .empty)
            10384593717069655257060992658440322 (3720465) 3
            .empty)
          10384593717069655257060992658440324 (0) 3
          (.node
            (.node
              .empty
              10384593717069655257060992658440344 (0) 4
              .empty)
            10384593717069655257060992658440350 (0) 6
            .empty))
        10384593717069655257060992658440448 (0) 2
        (.node
          (.node
            (.node
              .empty
              10384593717069655257060992658440452 (0) 3
              .empty)
            10384593717069655257060992658440456 (0) 3
            .empty)
          10384593717069655257060992658440464 (0) 3
          (.node
            .empty
            10384593717069655257060992658440468 (0) 4
            .empty)))))

def part42 : Mask.Tree :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node
              .empty
              10384593717069655257060992658440708 (0) 3
              .empty)
            10384593717069655257060992658440712 (0) 3
            .empty)
          10384593717069655257060992658440832 (0) 3
          (.node
            (.node
              .empty
              10384593717069655257060992658440836 (0) 4
              .empty)
            10384593717069655257060992658440962 (0) 4
            .empty))
        10384593717069655257060992658440974 (0) 6
        (.node
          (.node
            (.node
              .empty
              10384593717069655257060992658448384 (0) 2
              .empty)
            10384593717069655257060992658448386 (3720465) 3
            .empty)
          10384593717069655257060992658448392 (0) 3
          (.node
            (.node
              .empty
              10384593717069655257060992658448512 (0) 3
              .empty)
            10384593717069655257060992658448514 (2811018) 4
            .empty)))
      10384593717069655257060992658448640 (0) 3
      (.node
        (.node
          (.node
            (.node
              .empty
              10384593717069655257060992658448648 (0) 4
              .empty)
            10384593717069655257060992658448912 (0) 4
            .empty)
          10384593717069655257060992658449048 (0) 6
          (.node
            (.node
              .empty
              10384593717069655257060992658449170 (0) 6
              .empty)
            10384593717069655257060992658472960 (0) 2
            .empty))
        10384593717069655257060992658472962 (3720465) 3
        (.node
          (.node
            (.node
              .empty
              10384593717069655257060992658472968 (0) 3
              .empty)
            10384593717069655257060992658472976 (0) 3
            .empty)
          10384593717069655257060992658472978 (-2811018) 4
          (.node
            .empty
            10384593717069655257060992658473344 (0) 4
            .empty))))
    10384593717069655257060992658473368 (0) 6
    (.node
      (.node
        (.node
          (.node
            (.node
              .empty
              10384593717069655257060992658473472 (0) 3
              .empty)
            10384593717069655257060992658473480 (0) 4
            .empty)
          10384593717069655257060992658473858 (0) 6
          (.node
            (.node
              .empty
              10384593717069655257060992658481156 (0) 4
              .empty)
            10384593717069655257060992658481166 (0) 6
            .empty))
        10384593717069655257060992658481540 (0) 6
        (.node
          (.node
            (.node
              .empty
              10384593717069655257060992658481684 (0) 6
              .empty)
            10384593717069655257060992658482078 (0) 10
            .empty)
          10384593717069655257060992658571264 (8681085) 2
          (.node
            .empty
            10384593717069655257060992658571268 (0) 3
            .empty)))
      10384593717069655257060992658571272 (0) 3
      (.node
        (.node
          (.node
            (.node
              .empty
              10384593717069655257060992658571280 (0) 3
              .empty)
            10384593717069655257060992658571284 (2893695) 4
            .empty)
          10384593717069655257060992658571392 (0) 3
          (.node
            (.node
              .empty
              10384593717069655257060992658571396 (2893695) 4
              .empty)
            10384593717069655257060992658571416 (0) 5
            .empty))
        10384593717069655257060992658571520 (0) 3
        (.node
          (.node
            (.node
              .empty
              10384593717069655257060992658571524 (2893695) 4
              .empty)
            10384593717069655257060992658571528 (2893695) 4
            .empty)
          10384593717069655257060992658571536 (2893695) 4
          (.node
            .empty
            10384593717069655257060992658571540 (2480310) 5
            .empty)))))

def part43 : Mask.Tree :=
  .node part41 10384593717069655257060992658440704 (0) 2 part42

def part44 : Mask.Tree :=
  .node part40 158456325065422726288755532304 (0) 8 part43

def part45 : Mask.Tree :=
  .node part37 158456325046975419260797583368 (0) 4 part44

def part46 : Mask.Tree :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node
              .empty
              10384593717069655257060992658571780 (2893695) 4
              .empty)
            10384593717069655257060992658571784 (2893695) 4
            .empty)
          10384593717069655257060992658571904 (2893695) 4
          (.node
            (.node
              .empty
              10384593717069655257060992658571908 (-2480310) 5
              .empty)
            10384593717069655257060992658579456 (0) 3
            .empty))
        10384593717069655257060992658579464 (2893695) 4
        (.node
          (.node
            (.node
              .empty
              10384593717069655257060992658579584 (2893695) 4
              .empty)
            10384593717069655257060992658579712 (2893695) 4
            .empty)
          10384593717069655257060992658579720 (-2480310) 5
          (.node
            (.node
              .empty
              10384593717069655257060992658579984 (0) 5
              .empty)
            10384593717069655257060992658580120 (0) 7
            .empty)))
      10384593717069655257060992658604032 (0) 3
      (.node
        (.node
          (.node
            (.node
              .empty
              10384593717069655257060992658604040 (2893695) 4
              .empty)
            10384593717069655257060992658604048 (2893695) 4
            .empty)
          10384593717069655257060992658604416 (0) 5
          (.node
            (.node
              .empty
              10384593717069655257060992658604440 (0) 7
              .empty)
            10384593717069655257060992658604544 (2893695) 4
            .empty))
        10384593717069655257060992658604552 (2480310) 5
        (.node
          (.node
            (.node
              .empty
              10384593717069655257060992658612228 (0) 5
              .empty)
            10384593717069655257060992658612612 (0) 7
            .empty)
          10384593717069655257060992658612756 (0) 7
          (.node
            .empty
            10384593717069655257060996953407488 (8681085) 2
            .empty))))
    10384593717069655257060996953407490 (0) 3
    (.node
      (.node
        (.node
          (.node
            (.node
              .empty
              10384593717069655257060996953407492 (0) 3
              .empty)
            10384593717069655257060996953407496 (0) 3
            .empty)
          10384593717069655257060996953407502 (0) 5
          (.node
            (.node
              .empty
              10384593717069655257060996953407504 (0) 3
              .empty)
            10384593717069655257060996953407506 (-2811018) 4
            .empty))
        10384593717069655257060996953407508 (2893695) 4
        (.node
          (.node
            (.node
              .empty
              10384593717069655257060996953407616 (0) 3
              .empty)
            10384593717069655257060996953407618 (-2811018) 4
            .empty)
          10384593717069655257060996953407620 (2893695) 4
          (.node
            (.node
              .empty
              10384593717069655257060996953407640 (0) 5
              .empty)
            10384593717069655257060996953407646 (0) 7
            .empty)))
      10384593717069655257060996953407744 (0) 3
      (.node
        (.node
          (.node
            (.node
              .empty
              10384593717069655257060996953407748 (2893695) 4
              .empty)
            10384593717069655257060996953407752 (2893695) 4
            .empty)
          10384593717069655257060996953407760 (2893695) 4
          (.node
            (.node
              .empty
              10384593717069655257060996953407764 (2480310) 5
              .empty)
            10384593717069655257060996953408000 (0) 3
            .empty))
        10384593717069655257060996953408004 (2893695) 4
        (.node
          (.node
            (.node
              .empty
              10384593717069655257060996953408008 (2893695) 4
              .empty)
            10384593717069655257060996953408128 (2893695) 4
            .empty)
          10384593717069655257060996953408132 (-2480310) 5
          (.node
            .empty
            10384593717069655257060996953408258 (0) 5
            .empty)))))

def part47 : Mask.Tree :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node
              .empty
              10384593717069655257060996953415680 (0) 3
              .empty)
            10384593717069655257060996953415682 (-2811018) 4
            .empty)
          10384593717069655257060996953415688 (2893695) 4
          (.node
            (.node
              .empty
              10384593717069655257060996953415808 (2893695) 4
              .empty)
            10384593717069655257060996953415810 (-2336292) 5
            .empty))
        10384593717069655257060996953415936 (2893695) 4
        (.node
          (.node
            (.node
              .empty
              10384593717069655257060996953415944 (-2480310) 5
              .empty)
            10384593717069655257060996953416208 (0) 5
            .empty)
          10384593717069655257060996953416344 (0) 7
          (.node
            (.node
              .empty
              10384593717069655257060996953416466 (0) 7
              .empty)
            10384593717069655257060996953440256 (0) 3
            .empty)))
      10384593717069655257060996953440258 (-2811018) 4
      (.node
        (.node
          (.node
            (.node
              .empty
              10384593717069655257060996953440264 (2893695) 4
              .empty)
            10384593717069655257060996953440272 (2893695) 4
            .empty)
          10384593717069655257060996953440274 (2336292) 5
          (.node
            (.node
              .empty
              10384593717069655257060996953440640 (0) 5
              .empty)
            10384593717069655257060996953440664 (0) 7
            .empty))
        10384593717069655257060996953440768 (2893695) 4
        (.node
          (.node
            (.node
              .empty
              10384593717069655257060996953440776 (2480310) 5
              .empty)
            10384593717069655257060996953441154 (0) 7
            .empty)
          10384593717069655257060996953448452 (0) 5
          (.node
            .empty
            10384593717069655257060996953448462 (0) 7
            .empty))))
    10384593717069655257060996953448836 (0) 7
    (.node
      (.node
        (.node
          (.node
            (.node
              .empty
              10384593717069655257060996953448980 (0) 7
              .empty)
            10384593717069655257060996953449374 (0) 11
            .empty)
          10384593717069673704368016321413120 (0) 3
          (.node
            (.node
              .empty
              10384593717069673704368016321413124 (0) 4
              .empty)
            10384593717069673704368016321413128 (0) 4
            .empty))
        10384593717069673704368016321413136 (0) 4
        (.node
          (.node
            (.node
              .empty
              10384593717069673704368016321413140 (0) 5
              .empty)
            10384593717069673704368016321413248 (0) 4
            .empty)
          10384593717069673704368016321413252 (0) 5
          (.node
            .empty
            10384593717069673704368016321413272 (0) 6
            .empty)))
      10384593717069673704368016321413376 (0) 4
      (.node
        (.node
          (.node
            (.node
              .empty
              10384593717069673704368016321413380 (0) 5
              .empty)
            10384593717069673704368016321413384 (0) 5
            .empty)
          10384593717069673704368016321413392 (0) 5
          (.node
            (.node
              .empty
              10384593717069673704368016321413396 (0) 6
              .empty)
            10384593717069673704368016321413632 (0) 4
            .empty))
        10384593717069673704368016321413636 (0) 5
        (.node
          (.node
            (.node
              .empty
              10384593717069673704368016321413640 (0) 5
              .empty)
            10384593717069673704368016321413760 (0) 5
            .empty)
          10384593717069673704368016321413764 (0) 6
          (.node
            .empty
            10384593717069673704368016321421312 (0) 4
            .empty)))))

def part48 : Mask.Tree :=
  .node part46 10384593717069655257060996953408270 (0) 7 part47

def part49 : Mask.Tree :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node
              .empty
              10384593717069673704368016321421440 (0) 5
              .empty)
            10384593717069673704368016321421568 (0) 5
            .empty)
          10384593717069673704368016321421576 (0) 6
          (.node
            (.node
              .empty
              10384593717069673704368016321421840 (0) 6
              .empty)
            10384593717069673704368016321421976 (0) 8
            .empty))
        10384593717069673704368016321445888 (0) 4
        (.node
          (.node
            (.node
              .empty
              10384593717069673704368016321445896 (0) 5
              .empty)
            10384593717069673704368016321445904 (0) 5
            .empty)
          10384593717069673704368016321446272 (0) 6
          (.node
            (.node
              .empty
              10384593717069673704368016321446296 (0) 8
              .empty)
            10384593717069673704368016321446400 (0) 5
            .empty)))
      10384593717069673704368016321446408 (0) 6
      (.node
        (.node
          (.node
            (.node
              .empty
              10384593717069673704368016321454084 (0) 6
              .empty)
            10384593717069673704368016321454468 (0) 8
            .empty)
          10384593717069673704368016321454612 (0) 8
          (.node
            (.node
              .empty
              10384593717069673704368020616511488 (0) 5
              .empty)
            10384593717069673704368020616511492 (0) 6
            .empty))
        10384593717069673704368020616511496 (0) 6
        (.node
          (.node
            (.node
              .empty
              10384593717069673704368020616511504 (0) 6
              .empty)
            10384593717069673704368020616511508 (0) 7
            .empty)
          10384593717069673704368020616511616 (0) 6
          (.node
            .empty
            10384593717069673704368020616511620 (0) 7
            .empty))))
    10384593717069673704368020616511640 (0) 8
    (.node
      (.node
        (.node
          (.node
            (.node
              .empty
              10384593717069673704368020616511744 (0) 6
              .empty)
            10384593717069673704368020616511748 (0) 7
            .empty)
          10384593717069673704368020616511752 (0) 7
          (.node
            (.node
              .empty
              10384593717069673704368020616511760 (0) 7
              .empty)
            10384593717069673704368020616511764 (0) 8
            .empty))
        10384593717069673704368020616512000 (0) 6
        (.node
          (.node
            (.node
              .empty
              10384593717069673704368020616512004 (0) 7
              .empty)
            10384593717069673704368020616512008 (0) 7
            .empty)
          10384593717069673704368020616512128 (0) 7
          (.node
            .empty
            10384593717069673704368020616512132 (0) 8
            .empty)))
      10384593717069673704368020616519680 (0) 6
      (.node
        (.node
          (.node
            (.node
              .empty
              10384593717069673704368020616519688 (0) 7
              .empty)
            10384593717069673704368020616519808 (0) 7
            .empty)
          10384593717069673704368020616519936 (0) 7
          (.node
            (.node
              .empty
              10384593717069673704368020616519944 (0) 8
              .empty)
            10384593717069673704368020616520208 (0) 8
            .empty))
        10384593717069673704368020616520344 (0) 10
        (.node
          (.node
            (.node
              .empty
              10384593717069673704368020616544256 (0) 6
              .empty)
            10384593717069673704368020616544264 (0) 7
            .empty)
          10384593717069673704368020616544272 (0) 7
          (.node
            .empty
            10384593717069673704368020616544640 (0) 8
            .empty)))))

def part50 : Mask.Tree :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node
              .empty
              10384593717069673704368020616544768 (0) 7
              .empty)
            10384593717069673704368020616544776 (0) 8
            .empty)
          10384593717069673704368020616552452 (0) 8
          (.node
            (.node
              .empty
              10384593717069673704368020616552836 (0) 10
              .empty)
            10384593717069673704368020616552980 (0) 10
            .empty))
        10384593717069692150549140077543424 (8681085) 2
        (.node
          (.node
            (.node
              .empty
              10384593717069692150549140077543428 (0) 3
              .empty)
            10384593717069692150549140077543432 (0) 3
            .empty)
          10384593717069692150549140077543440 (0) 3
          (.node
            (.node
              .empty
              10384593717069692150549140077543444 (2893695) 4
              .empty)
            10384593717069692150549140077543552 (0) 3
            .empty)))
      10384593717069692150549140077543556 (2893695) 4
      (.node
        (.node
          (.node
            (.node
              .empty
              10384593717069692150549140077543576 (0) 5
              .empty)
            10384593717069692150549140077543680 (0) 3
            .empty)
          10384593717069692150549140077543684 (2893695) 4
          (.node
            (.node
              .empty
              10384593717069692150549140077543688 (2893695) 4
              .empty)
            10384593717069692150549140077543696 (2893695) 4
            .empty))
        10384593717069692150549140077543700 (2480310) 5
        (.node
          (.node
            (.node
              .empty
              10384593717069692150549140077543936 (0) 3
              .empty)
            10384593717069692150549140077543940 (2893695) 4
            .empty)
          10384593717069692150549140077543944 (2893695) 4
          (.node
            .empty
            10384593717069692150549140077544064 (2893695) 4
            .empty))))
    10384593717069692150549140077544068 (-2480310) 5
    (.node
      (.node
        (.node
          (.node
            (.node
              .empty
              10384593717069692150549140077551616 (0) 3
              .empty)
            10384593717069692150549140077551624 (2893695) 4
            .empty)
          10384593717069692150549140077551744 (2893695) 4
          (.node
            (.node
              .empty
              10384593717069692150549140077551872 (2893695) 4
              .empty)
            10384593717069692150549140077551880 (-2480310) 5
            .empty))
        10384593717069692150549140077552144 (0) 5
        (.node
          (.node
            (.node
              .empty
              10384593717069692150549140077552280 (0) 7
              .empty)
            10384593717069692150549140077576192 (0) 3
            .empty)
          10384593717069692150549140077576200 (2893695) 4
          (.node
            .empty
            10384593717069692150549140077576208 (2893695) 4
            .empty)))
      10384593717069692150549140077576576 (0) 5
      (.node
        (.node
          (.node
            (.node
              .empty
              10384593717069692150549140077576600 (0) 7
              .empty)
            10384593717069692150549140077576704 (2893695) 4
            .empty)
          10384593717069692150549140077576712 (2480310) 5
          (.node
            (.node
              .empty
              10384593717069692150549140077584388 (0) 5
              .empty)
            10384593717069692150549140077584772 (0) 7
            .empty))
        10384593717069692150549140077584916 (0) 7
        (.node
          (.node
            (.node
              .empty
              10384593717069692150549140077674496 (7440930) 3
              .empty)
            10384593717069692150549140077674500 (0) 4
            .empty)
          10384593717069692150549140077674504 (0) 4
          (.node
            .empty
            10384593717069692150549140077674512 (0) 4
            .empty)))))

def part51 : Mask.Tree :=
  .node part49 10384593717069673704368020616544664 (0) 10 part50

def part52 : Mask.Tree :=
  .node part48 10384593717069673704368016321421320 (0) 5 part51

def part53 : Mask.Tree :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node
              .empty
              10384593717069692150549140077674624 (0) 4
              .empty)
            10384593717069692150549140077674628 (2480310) 5
            .empty)
          10384593717069692150549140077674648 (0) 6
          (.node
            (.node
              .empty
              10384593717069692150549140077674752 (0) 4
              .empty)
            10384593717069692150549140077674756 (2480310) 5
            .empty))
        10384593717069692150549140077674760 (2480310) 5
        (.node
          (.node
            (.node
              .empty
              10384593717069692150549140077674768 (2480310) 5
              .empty)
            10384593717069692150549140077674772 (2125980) 6
            .empty)
          10384593717069692150549140077675008 (0) 4
          (.node
            (.node
              .empty
              10384593717069692150549140077675012 (2480310) 5
              .empty)
            10384593717069692150549140077675016 (2480310) 5
            .empty)))
      10384593717069692150549140077675136 (2480310) 5
      (.node
        (.node
          (.node
            (.node
              .empty
              10384593717069692150549140077675140 (-2125980) 6
              .empty)
            10384593717069692150549140077682688 (0) 4
            .empty)
          10384593717069692150549140077682696 (2480310) 5
          (.node
            (.node
              .empty
              10384593717069692150549140077682816 (2480310) 5
              .empty)
            10384593717069692150549140077682944 (2480310) 5
            .empty))
        10384593717069692150549140077682952 (-2125980) 6
        (.node
          (.node
            (.node
              .empty
              10384593717069692150549140077683216 (0) 6
              .empty)
            10384593717069692150549140077683352 (0) 8
            .empty)
          10384593717069692150549140077707264 (0) 4
          (.node
            .empty
            10384593717069692150549140077707272 (2480310) 5
            .empty))))
    10384593717069692150549140077707280 (2480310) 5
    (.node
      (.node
        (.node
          (.node
            (.node
              .empty
              10384593717069692150549140077707648 (0) 6
              .empty)
            10384593717069692150549140077707672 (0) 8
            .empty)
          10384593717069692150549140077707776 (2480310) 5
          (.node
            (.node
              .empty
              10384593717069692150549140077707784 (2125980) 6
              .empty)
            10384593717069692150549140077715460 (0) 6
            .empty))
        10384593717069692150549140077715844 (0) 8
        (.node
          (.node
            (.node
              .empty
              10384593717069692150549140077715988 (0) 8
              .empty)
            10384593717069710597856163740516354 (0) 5
            .empty)
          10384593717069710597856163740516366 (0) 7
          (.node
            (.node
              .empty
              10384593717069710597856163740516370 (0) 6
              .empty)
            10384593717069710597856163740516482 (0) 6
            .empty)))
      10384593717069710597856163740516510 (0) 9
      (.node
        (.node
          (.node
            (.node
              .empty
              10384593717069710597856163740517122 (0) 7
              .empty)
            10384593717069710597856163740517134 (0) 9
            .empty)
          10384593717069710597856163740524546 (0) 6
          (.node
            (.node
              .empty
              10384593717069710597856163740524674 (0) 7
              .empty)
            10384593717069710597856163740525330 (0) 9
            .empty))
        10384593717069710597856163740549122 (0) 6
        (.node
          (.node
            (.node
              .empty
              10384593717069710597856163740549138 (0) 7
              .empty)
            10384593717069710597856163740550018 (0) 9
            .empty)
          10384593717069710597856163740557326 (0) 9
          (.node
            .empty
            10384593717069710597856163740558238 (0) 13
            .empty)))))

def part54 : Mask.Tree :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node
              .empty
              10384752173394683785736179746406404 (0) 4
              .empty)
            10384752173394683785736179746406408 (0) 4
            .empty)
          10384752173394683785736179746406416 (0) 4
          (.node
            (.node
              .empty
              10384752173394683785736179746406420 (0) 5
              .empty)
            10384752173394683785736179746406528 (0) 4
            .empty))
        10384752173394683785736179746406532 (0) 5
        (.node
          (.node
            (.node
              .empty
              10384752173394683785736179746406552 (0) 6
              .empty)
            10384752173394683785736179746406656 (0) 4
            .empty)
          10384752173394683785736179746406660 (0) 5
          (.node
            (.node
              .empty
              10384752173394683785736179746406664 (0) 5
              .empty)
            10384752173394683785736179746406672 (0) 5
            .empty)))
      10384752173394683785736179746406676 (0) 6
      (.node
        (.node
          (.node
            (.node
              .empty
              10384752173394683785736179746406912 (0) 4
              .empty)
            10384752173394683785736179746406916 (0) 5
            .empty)
          10384752173394683785736179746406920 (0) 5
          (.node
            (.node
              .empty
              10384752173394683785736179746407040 (0) 5
              .empty)
            10384752173394683785736179746407044 (0) 6
            .empty))
        10384752173394683785736179746414592 (0) 4
        (.node
          (.node
            (.node
              .empty
              10384752173394683785736179746414600 (0) 5
              .empty)
            10384752173394683785736179746414720 (0) 5
            .empty)
          10384752173394683785736179746414848 (0) 5
          (.node
            .empty
            10384752173394683785736179746414856 (0) 6
            .empty))))
    10384752173394683785736179746415120 (0) 6
    (.node
      (.node
        (.node
          (.node
            (.node
              .empty
              10384752173394683785736179746415256 (0) 8
              .empty)
            10384752173394683785736179746439168 (0) 4
            .empty)
          10384752173394683785736179746439176 (0) 5
          (.node
            (.node
              .empty
              10384752173394683785736179746439184 (0) 5
              .empty)
            10384752173394683785736179746439552 (0) 6
            .empty))
        10384752173394683785736179746439576 (0) 8
        (.node
          (.node
            (.node
              .empty
              10384752173394683785736179746439680 (0) 5
              .empty)
            10384752173394683785736179746439688 (0) 6
            .empty)
          10384752173394683785736179746447364 (0) 6
          (.node
            .empty
            10384752173394683785736179746447748 (0) 8
            .empty)))
      10384752173394683785736179746447892 (0) 8
      (.node
        (.node
          (.node
            (.node
              .empty
              10384752173394683785736179746537474 (0) 5
              .empty)
            10384752173394683785736179746537486 (0) 7
            .empty)
          10384752173394683785736179746537490 (0) 6
          (.node
            (.node
              .empty
              10384752173394683785736179746537602 (0) 6
              .empty)
            10384752173394683785736179746537630 (0) 9
            .empty))
        10384752173394683785736179746538242 (0) 7
        (.node
          (.node
            (.node
              .empty
              10384752173394683785736179746538254 (0) 9
              .empty)
            10384752173394683785736179746545666 (0) 6
            .empty)
          10384752173394683785736179746545794 (0) 7
          (.node
            .empty
            10384752173394683785736179746546450 (0) 9
            .empty)))))

def part55 : Mask.Tree :=
  .node part53 10384752173394683785736179746406400 (0) 3 part54

def part56 : Mask.Tree :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node
              .empty
              10384752173394683785736179746570258 (0) 7
              .empty)
            10384752173394683785736179746571138 (0) 9
            .empty)
          10384752173394683785736179746578446 (0) 9
          (.node
            (.node
              .empty
              10384752173394683785736179746579358 (0) 13
              .empty)
            10384752173394702233043203409379328 (0) 5
            .empty))
        10384752173394702233043203409379332 (0) 6
        (.node
          (.node
            (.node
              .empty
              10384752173394702233043203409379336 (0) 6
              .empty)
            10384752173394702233043203409379344 (0) 6
            .empty)
          10384752173394702233043203409379348 (0) 7
          (.node
            (.node
              .empty
              10384752173394702233043203409379456 (0) 6
              .empty)
            10384752173394702233043203409379460 (0) 7
            .empty)))
      10384752173394702233043203409379480 (0) 8
      (.node
        (.node
          (.node
            (.node
              .empty
              10384752173394702233043203409379584 (0) 6
              .empty)
            10384752173394702233043203409379588 (0) 7
            .empty)
          10384752173394702233043203409379592 (0) 7
          (.node
            (.node
              .empty
              10384752173394702233043203409379600 (0) 7
              .empty)
            10384752173394702233043203409379604 (0) 8
            .empty))
        10384752173394702233043203409379840 (0) 6
        (.node
          (.node
            (.node
              .empty
              10384752173394702233043203409379844 (0) 7
              .empty)
            10384752173394702233043203409379848 (0) 7
            .empty)
          10384752173394702233043203409379968 (0) 7
          (.node
            .empty
            10384752173394702233043203409379972 (0) 8
            .empty))))
    10384752173394702233043203409387520 (0) 6
    (.node
      (.node
        (.node
          (.node
            (.node
              .empty
              10384752173394702233043203409387528 (0) 7
              .empty)
            10384752173394702233043203409387648 (0) 7
            .empty)
          10384752173394702233043203409387776 (0) 7
          (.node
            (.node
              .empty
              10384752173394702233043203409387784 (0) 8
              .empty)
            10384752173394702233043203409388048 (0) 8
            .empty))
        10384752173394702233043203409388184 (0) 10
        (.node
          (.node
            (.node
              .empty
              10384752173394702233043203409412096 (0) 6
              .empty)
            10384752173394702233043203409412104 (0) 7
            .empty)
          10384752173394702233043203409412112 (0) 7
          (.node
            .empty
            10384752173394702233043203409412480 (0) 8
            .empty)))
      10384752173394702233043203409412504 (0) 10
      (.node
        (.node
          (.node
            (.node
              .empty
              10384752173394702233043203409412608 (0) 7
              .empty)
            10384752173394702233043203409412616 (0) 8
            .empty)
          10384752173394702233043203409420292 (0) 8
          (.node
            (.node
              .empty
              10384752173394702233043203409420676 (0) 10
              .empty)
            10384752173394702233043203409420820 (0) 10
            .empty))
        10384752173394720679224331460476928 (0) 5
        (.node
          (.node
            (.node
              .empty
              10384752173394720679224331460476932 (0) 6
              .empty)
            10384752173394720679224331460476936 (0) 6
            .empty)
          10384752173394720679224331460476944 (0) 6
          (.node
            .empty
            10384752173394720679224331460476948 (0) 7
            .empty)))))

def part57 : Mask.Tree :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node
              .empty
              10384752173394720679224331460477060 (0) 7
              .empty)
            10384752173394720679224331460477080 (0) 8
            .empty)
          10384752173394720679224331460477184 (0) 6
          (.node
            (.node
              .empty
              10384752173394720679224331460477188 (0) 7
              .empty)
            10384752173394720679224331460477192 (0) 7
            .empty))
        10384752173394720679224331460477200 (0) 7
        (.node
          (.node
            (.node
              .empty
              10384752173394720679224331460477204 (0) 8
              .empty)
            10384752173394720679224331460477440 (0) 6
            .empty)
          10384752173394720679224331460477444 (0) 7
          (.node
            (.node
              .empty
              10384752173394720679224331460477448 (0) 7
              .empty)
            10384752173394720679224331460477568 (0) 7
            .empty)))
      10384752173394720679224331460477572 (0) 8
      (.node
        (.node
          (.node
            (.node
              .empty
              10384752173394720679224331460485120 (0) 6
              .empty)
            10384752173394720679224331460485128 (0) 7
            .empty)
          10384752173394720679224331460485248 (0) 7
          (.node
            (.node
              .empty
              10384752173394720679224331460485376 (0) 7
              .empty)
            10384752173394720679224331460485384 (0) 8
            .empty))
        10384752173394720679224331460485648 (0) 8
        (.node
          (.node
            (.node
              .empty
              10384752173394720679224331460485784 (0) 10
              .empty)
            10384752173394720679224331460509696 (0) 6
            .empty)
          10384752173394720679224331460509704 (0) 7
          (.node
            .empty
            10384752173394720679224331460509712 (0) 7
            .empty))))
    10384752173394720679224331460510080 (0) 8
    (.node
      (.node
        (.node
          (.node
            (.node
              .empty
              10384752173394720679224331460510104 (0) 10
              .empty)
            10384752173394720679224331460510208 (0) 7
            .empty)
          10384752173394720679224331460510216 (0) 8
          (.node
            (.node
              .empty
              10384752173394720679224331460517892 (0) 8
              .empty)
            10384752173394720679224331460518276 (0) 10
            .empty))
        10384752173394720679224331460518420 (0) 10
        (.node
          (.node
            (.node
              .empty
              10384752173394739126531355123580930 (0) 9
              .empty)
            10384752173394739126531355123580942 (0) 11
            .empty)
          10384752173394739126531355123580946 (0) 10
          (.node
            .empty
            10384752173394739126531355123581058 (0) 10
            .empty)))
      10384752173394739126531355123581086 (0) 13
      (.node
        (.node
          (.node
            (.node
              .empty
              10384752173394739126531355123581698 (0) 11
              .empty)
            10384752173394739126531355123581710 (0) 13
            .empty)
          10384752173394739126531355123589122 (0) 10
          (.node
            (.node
              .empty
              10384752173394739126531355123589250 (0) 11
              .empty)
            10384752173394739126531355123589906 (0) 13
            .empty))
        10384752173394739126531355123613698 (0) 10
        (.node
          (.node
            (.node
              .empty
              10384752173394739126531355123613714 (0) 11
              .empty)
            10384752173394739126531355123614594 (0) 13
            .empty)
          10384752173394739126531355123621902 (0) 13
          (.node
            .empty
            10384752173394739126531355123622814 (0) 17
            .empty)))))

def part58 : Mask.Tree :=
  .node part56 10384752173394720679224331460477056 (0) 6 part57

def part59 : Mask.Tree :=
  .node part55 10384752173394683785736179746570242 (0) 6 part58

def part60 : Mask.Tree :=
  .node part52 10384593717069692150549140077674516 (2480310) 5 part59

def part61 : Mask.Tree :=
  .node part45 10384593717069655257060992658571776 (0) 3 part60

def part62 : Mask.Tree :=
  .node part30 55340232221128852226 (0) 7 part61

def table := part62

def check := Packed.test (walk word0) keep column table 26043255

/-- At most 63 states of 128 rows. The 1450-state pilot takes 328 s. -/
theorem okpart0 : part0.all check = true := by
  decide +kernel

/-- At most 63 states of 128 rows. The 1450-state pilot takes 328 s. -/
theorem okpart1 : part1.all check = true := by
  decide +kernel

/-- At most 63 states of 128 rows. The 1450-state pilot takes 328 s. -/
theorem okpart2 : part2.all check = true := by
  exact fork (by decide +kernel) okpart0 okpart1

/-- At most 63 states of 128 rows. The 1450-state pilot takes 328 s. -/
theorem okpart3 : part3.all check = true := by
  decide +kernel

/-- At most 63 states of 128 rows. The 1450-state pilot takes 328 s. -/
theorem okpart4 : part4.all check = true := by
  decide +kernel

/-- At most 63 states of 128 rows. The 1450-state pilot takes 328 s. -/
theorem okpart5 : part5.all check = true := by
  exact fork (by decide +kernel) okpart3 okpart4

/-- At most 63 states of 128 rows. The 1450-state pilot takes 328 s. -/
theorem okpart6 : part6.all check = true := by
  exact fork (by decide +kernel) okpart2 okpart5

/-- At most 63 states of 128 rows. The 1450-state pilot takes 328 s. -/
theorem okpart7 : part7.all check = true := by
  decide +kernel

/-- At most 63 states of 128 rows. The 1450-state pilot takes 328 s. -/
theorem okpart8 : part8.all check = true := by
  decide +kernel

/-- At most 63 states of 128 rows. The 1450-state pilot takes 328 s. -/
theorem okpart9 : part9.all check = true := by
  exact fork (by decide +kernel) okpart7 okpart8

/-- At most 63 states of 128 rows. The 1450-state pilot takes 328 s. -/
theorem okpart10 : part10.all check = true := by
  decide +kernel

/-- At most 63 states of 128 rows. The 1450-state pilot takes 328 s. -/
theorem okpart11 : part11.all check = true := by
  decide +kernel

/-- At most 63 states of 128 rows. The 1450-state pilot takes 328 s. -/
theorem okpart12 : part12.all check = true := by
  exact fork (by decide +kernel) okpart10 okpart11

/-- At most 63 states of 128 rows. The 1450-state pilot takes 328 s. -/
theorem okpart13 : part13.all check = true := by
  exact fork (by decide +kernel) okpart9 okpart12

/-- At most 63 states of 128 rows. The 1450-state pilot takes 328 s. -/
theorem okpart14 : part14.all check = true := by
  exact fork (by decide +kernel) okpart6 okpart13

/-- At most 63 states of 128 rows. The 1450-state pilot takes 328 s. -/
theorem okpart15 : part15.all check = true := by
  decide +kernel

/-- At most 63 states of 128 rows. The 1450-state pilot takes 328 s. -/
theorem okpart16 : part16.all check = true := by
  decide +kernel

/-- At most 63 states of 128 rows. The 1450-state pilot takes 328 s. -/
theorem okpart17 : part17.all check = true := by
  exact fork (by decide +kernel) okpart15 okpart16

/-- At most 63 states of 128 rows. The 1450-state pilot takes 328 s. -/
theorem okpart18 : part18.all check = true := by
  decide +kernel

/-- At most 63 states of 128 rows. The 1450-state pilot takes 328 s. -/
theorem okpart19 : part19.all check = true := by
  decide +kernel

/-- At most 63 states of 128 rows. The 1450-state pilot takes 328 s. -/
theorem okpart20 : part20.all check = true := by
  exact fork (by decide +kernel) okpart18 okpart19

/-- At most 63 states of 128 rows. The 1450-state pilot takes 328 s. -/
theorem okpart21 : part21.all check = true := by
  exact fork (by decide +kernel) okpart17 okpart20

/-- At most 63 states of 128 rows. The 1450-state pilot takes 328 s. -/
theorem okpart22 : part22.all check = true := by
  decide +kernel

/-- At most 63 states of 128 rows. The 1450-state pilot takes 328 s. -/
theorem okpart23 : part23.all check = true := by
  decide +kernel

/-- At most 63 states of 128 rows. The 1450-state pilot takes 328 s. -/
theorem okpart24 : part24.all check = true := by
  exact fork (by decide +kernel) okpart22 okpart23

/-- At most 63 states of 128 rows. The 1450-state pilot takes 328 s. -/
theorem okpart25 : part25.all check = true := by
  decide +kernel

/-- At most 63 states of 128 rows. The 1450-state pilot takes 328 s. -/
theorem okpart26 : part26.all check = true := by
  decide +kernel

/-- At most 63 states of 128 rows. The 1450-state pilot takes 328 s. -/
theorem okpart27 : part27.all check = true := by
  exact fork (by decide +kernel) okpart25 okpart26

/-- At most 63 states of 128 rows. The 1450-state pilot takes 328 s. -/
theorem okpart28 : part28.all check = true := by
  exact fork (by decide +kernel) okpart24 okpart27

/-- At most 63 states of 128 rows. The 1450-state pilot takes 328 s. -/
theorem okpart29 : part29.all check = true := by
  exact fork (by decide +kernel) okpart21 okpart28

/-- At most 63 states of 128 rows. The 1450-state pilot takes 328 s. -/
theorem okpart30 : part30.all check = true := by
  exact fork (by decide +kernel) okpart14 okpart29

/-- At most 63 states of 128 rows. The 1450-state pilot takes 328 s. -/
theorem okpart31 : part31.all check = true := by
  decide +kernel

/-- At most 63 states of 128 rows. The 1450-state pilot takes 328 s. -/
theorem okpart32 : part32.all check = true := by
  decide +kernel

/-- At most 63 states of 128 rows. The 1450-state pilot takes 328 s. -/
theorem okpart33 : part33.all check = true := by
  exact fork (by decide +kernel) okpart31 okpart32

/-- At most 63 states of 128 rows. The 1450-state pilot takes 328 s. -/
theorem okpart34 : part34.all check = true := by
  decide +kernel

/-- At most 63 states of 128 rows. The 1450-state pilot takes 328 s. -/
theorem okpart35 : part35.all check = true := by
  decide +kernel

/-- At most 63 states of 128 rows. The 1450-state pilot takes 328 s. -/
theorem okpart36 : part36.all check = true := by
  exact fork (by decide +kernel) okpart34 okpart35

/-- At most 63 states of 128 rows. The 1450-state pilot takes 328 s. -/
theorem okpart37 : part37.all check = true := by
  exact fork (by decide +kernel) okpart33 okpart36

/-- At most 63 states of 128 rows. The 1450-state pilot takes 328 s. -/
theorem okpart38 : part38.all check = true := by
  decide +kernel

/-- At most 63 states of 128 rows. The 1450-state pilot takes 328 s. -/
theorem okpart39 : part39.all check = true := by
  decide +kernel

/-- At most 63 states of 128 rows. The 1450-state pilot takes 328 s. -/
theorem okpart40 : part40.all check = true := by
  exact fork (by decide +kernel) okpart38 okpart39

/-- At most 63 states of 128 rows. The 1450-state pilot takes 328 s. -/
theorem okpart41 : part41.all check = true := by
  decide +kernel

/-- At most 63 states of 128 rows. The 1450-state pilot takes 328 s. -/
theorem okpart42 : part42.all check = true := by
  decide +kernel

/-- At most 63 states of 128 rows. The 1450-state pilot takes 328 s. -/
theorem okpart43 : part43.all check = true := by
  exact fork (by decide +kernel) okpart41 okpart42

/-- At most 63 states of 128 rows. The 1450-state pilot takes 328 s. -/
theorem okpart44 : part44.all check = true := by
  exact fork (by decide +kernel) okpart40 okpart43

/-- At most 63 states of 128 rows. The 1450-state pilot takes 328 s. -/
theorem okpart45 : part45.all check = true := by
  exact fork (by decide +kernel) okpart37 okpart44

/-- At most 63 states of 128 rows. The 1450-state pilot takes 328 s. -/
theorem okpart46 : part46.all check = true := by
  decide +kernel

/-- At most 63 states of 128 rows. The 1450-state pilot takes 328 s. -/
theorem okpart47 : part47.all check = true := by
  decide +kernel

/-- At most 63 states of 128 rows. The 1450-state pilot takes 328 s. -/
theorem okpart48 : part48.all check = true := by
  exact fork (by decide +kernel) okpart46 okpart47

/-- At most 63 states of 128 rows. The 1450-state pilot takes 328 s. -/
theorem okpart49 : part49.all check = true := by
  decide +kernel

/-- At most 63 states of 128 rows. The 1450-state pilot takes 328 s. -/
theorem okpart50 : part50.all check = true := by
  decide +kernel

/-- At most 63 states of 128 rows. The 1450-state pilot takes 328 s. -/
theorem okpart51 : part51.all check = true := by
  exact fork (by decide +kernel) okpart49 okpart50

/-- At most 63 states of 128 rows. The 1450-state pilot takes 328 s. -/
theorem okpart52 : part52.all check = true := by
  exact fork (by decide +kernel) okpart48 okpart51

/-- At most 63 states of 128 rows. The 1450-state pilot takes 328 s. -/
theorem okpart53 : part53.all check = true := by
  decide +kernel

/-- At most 63 states of 128 rows. The 1450-state pilot takes 328 s. -/
theorem okpart54 : part54.all check = true := by
  decide +kernel

/-- At most 63 states of 128 rows. The 1450-state pilot takes 328 s. -/
theorem okpart55 : part55.all check = true := by
  exact fork (by decide +kernel) okpart53 okpart54

/-- At most 63 states of 128 rows. The 1450-state pilot takes 328 s. -/
theorem okpart56 : part56.all check = true := by
  decide +kernel

/-- At most 63 states of 128 rows. The 1450-state pilot takes 328 s. -/
theorem okpart57 : part57.all check = true := by
  decide +kernel

/-- At most 63 states of 128 rows. The 1450-state pilot takes 328 s. -/
theorem okpart58 : part58.all check = true := by
  exact fork (by decide +kernel) okpart56 okpart57

/-- At most 63 states of 128 rows. The 1450-state pilot takes 328 s. -/
theorem okpart59 : part59.all check = true := by
  exact fork (by decide +kernel) okpart55 okpart58

/-- At most 63 states of 128 rows. The 1450-state pilot takes 328 s. -/
theorem okpart60 : part60.all check = true := by
  exact fork (by decide +kernel) okpart52 okpart59

/-- At most 63 states of 128 rows. The 1450-state pilot takes 328 s. -/
theorem okpart61 : part61.all check = true := by
  exact fork (by decide +kernel) okpart45 okpart60

/-- At most 63 states of 128 rows. The 1450-state pilot takes 328 s. -/
theorem okpart62 : part62.all check = true := by
  exact fork (by decide +kernel) okpart30 okpart61

theorem checked : table.all check = true := okpart62

end Core0
end CayleyDickson.Tower.Projection.Sixth
