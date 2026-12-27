import ProximityPrize.SubmissionLower.TwiceQuartzCuts3
set_option linter.all false
set_option Elab.async false
namespace Twice
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71.Pressure.Deck.Adjust.Round
theorem cover_cubic {v : Profile} (hc : v.Condition) (hs : v.cubic) : Covered v false := by
  by_contra h
  have b := base v hc
  have t := cubic_row v hs
  rcases miss32 hc h with h32 | h32 | h32 | h32
  · rcases miss3028 hc h with h3028 | h3028 | h3028 | h3028
    · rcases miss6036 hc h with h6036 | h6036 | h6036 | h6036
      · exact pay5 hc b.h0 1165831129572 b.h9 96823491216 t 97810799960 h3028 1616687 h6036 971211
      · rcases miss6002 hc h with h6002 | h6002 | h6002 | h6002
        · exact pay5 hc b.h0 1158366256944 b.h9 90827643526 t 107936277183 h3028 1545579 h6002 955468
        · exact pay6 hc b.h0 1107227806966 b.h9 77085902674 t 122635146393 h3028 2038105 h6036 687575596 h6002 2774231997
        · rcases miss6025 hc h with h6025 | h6025 | h6025 | h6025
          · exact pay6 hc b.h0 1166174051036 b.h9 98034763958 t 95473984844 h3028 1589356 h6002 66570016 h6025 962351
          · exact pay6 hc b.h0 1087748447711 b.h9 66382892748 t 139171326432 h3028 2026087 h6002 17643872 h6025 3381854739
          · rcases miss3006 hc h with h3006 | h3006 | h3006 | h3006
            · exact pay6 hc b.h0 1158767668669 b.h9 98144799974 t 93402317220 h3028 1705973 h6025 24041795 h3006 848602
            · exact pay6 hc b.h0 1082571394656 b.h9 64573092731 t 141496663202 h3028 2027091 h6025 25514459 h3006 3289601963
            · exact pay6 hc b.h0 1097245697760 b.h9 69535082068 t 135241260303 h3028 2041720 h6036 3609279071 h3006 54590501
            · exact pay2 hc h6036 299 h3006 299
          · exact pay2 hc h6036 286 h6025 322
        · exact pay2 hc h6036 225 h6002 405
      · rcases miss46 hc h with h46 | h46 | h46 | h46
        · rcases miss132 hc h with h132 | h132 | h132 | h132
          · exact pay6 hc b.h0 1155863276160 b.h9 96002642854 t 96960533333 h3028 1722344 h6036 19537976 h132 850791
          · exact pay6 hc b.h0 1080612037601 b.h9 69245901820 t 131661205760 h3028 2022650 h6036 32806636 h132 3732907624
          · exact pay6 hc b.h0 1155770895212 b.h9 95999615227 t 96943493348 h3028 1722957 h46 855249 h132 17428849
          · exact pay1 hc h132 302
        · exact pay6 hc b.h0 1080612037601 b.h9 69245901820 t 131661205760 h3028 2022650 h6036 32806636 h46 3732907624
        · rcases miss45 hc h with h45 | h45 | h45 | h45
          · exact pay6 hc b.h0 115560318 b.h9 9599091 t 9691898 h3028 172 h46 957 h45 86
          · exact pay6 hc b.h0 108054672 b.h9 6923223 t 13167222 h3028 202 h46 1178 h45 373459
          · rcases miss13 hc h with h13 | h13 | h13 | h13
            · rcases miss4 hc h with h4 | h4 | h4 | h4
              · exact pay6 hc b.h0 1109885846002 b.h9 92978940931 t 91513579639 h3028 2021218 h45 26054782 h4 799711
              · exact pay6 hc b.h0 109310989 b.h9 7347890 t 12631967 h3028 207 h45 4166 h4 446244
              · exact pay4 hc b.h5 79519915 b.h7 48558547 h13 526 h4 34490
              · exact pay1 hc h4 870
            · exact pay6 hc b.h0 111511913 b.h9 8405679 t 11066621 h3028 209 h45 4446 h13 565136
            · exact pay6 hc b.h0 156596024 b.h5 20343353 b.h7 39708720 b.h8 6244977 h3028 152 h13 16437
            · exact pay1 hc h13 1333
          · exact pay1 hc h45 559
        · exact pay1 hc h46 562
      · exact pay1 hc h6036 690
    · rcases miss3061 hc h with h3061 | h3061 | h3061 | h3061
      · exact slab32 hc hs h h3028 h3061
      · exact slab39 hc hs h h32 h3061
      · exact slab44 hc hs h h32 h3028 h3061
      · exact pay1 hc h3061 763
    · rcases miss7 hc h with h7 | h7 | h7 | h7
      · exact slab45 hc hs h h3028 h7
      · exact pay6 hc b.h0 92972074 b.h9 3427046 t 16388927 h32 187 h3028 11646 h7 911574
      · exact pay4 hc b.h5 53136472 b.h7 72435826 h32 198 h7 58189
      · exact pay1 hc h7 562
    · exact pay1 hc h3028 741
  · rcases miss5 hc h with h5 | h5 | h5 | h5
    · rcases miss54 hc h with h54 | h54 | h54 | h54
      · exact pay5 hc b.h0 113329166 b.h9 3066576 t 22199139 h32 943008 h54 186
      · rcases miss4000 hc h with h4000 | h4000 | h4000 | h4000
        · exact pay5 hc b.h0 108419229 b.h9 8706599 t 9691610 h54 1783741 h4000 166
        · exact pay5 hc b.h0 100157487 b.h9 1531773 t 21975825 h5 232 h4000 832786
        · exact pay6 hc b.h0 108734393 b.h9 5598484 t 15986630 h5 242 h54 1737855 h4000 11102
        · exact pay3 hc h32 209 h54 298 h4000 419
      · exact pay4 hc b.h5 7833 b.h6 165 h32 495 h54 8
      · exact pay1 hc h54 2083
    · exact pay5 hc b.h0 126981837 b.h9 14568039 b.h12 40584 t 2609381 h5 2609381
    · exact pay4 hc b.h5 6452 b.h6 154 h32 461 h5 10
    · exact pay1 hc h5 1852
  · rcases miss15 hc h with h15 | h15 | h15 | h15
    · rcases miss2 hc h with h2 | h2 | h2 | h2
      · exact pay6 hc b.h0 141330479 b.h7 12714772 b.h8 10225356 t 10458506 h32 19492 h2 311
      · exact pay7 hc b.h0 104253598 b.h5 5480690 b.h9 3864734 t 18333932 h32 58245 h15 219 h2 1270867
      · exact pay1 hc h2 52
      · exact pay1 hc h2 990
    · exact pay4 hc b.h5 111931471 b.h12 2881 h32 381962 h15 5912037
    · rcases miss7 hc h with h7 | h7 | h7 | h7
      · rcases miss2 hc h with h2 | h2 | h2 | h2
        · exact pay6 hc b.h0 140788947 b.h7 11875171 b.h8 10538743 t 10482744 h15 8084 h2 312
        · exact pay4 hc b.h5 81621111 h15 156921 h7 21 h2 5129568
        · exact pay1 hc h2 52
        · exact pay1 hc h2 990
      · exact pay4 hc b.h5 5896 b.h6 245 h15 11 h7 367
      · exact pay4 hc b.h5 3683 b.h6 3683 b.h7 11050 h7 4
      · exact pay1 hc h7 562
    · exact pay1 hc h15 1538
  · exact pay1 hc h32 885
theorem cover_second {v : Profile} (hc : v.Condition) (hs : v.second) : Covered v false := by
  by_contra h
  have b := base v hc
  have t := second_row v hs
  rcases miss29 hc h with h29 | h29 | h29 | h29
  · exact pay6 hc b.h0 135876843 b.h5 11861906 b.h7 23296065 b.h9 3886088 t 8724986 h29 222
  · rcases miss68 hc h with h68 | h68 | h68 | h68
    · exact pay7 hc b.h0 1199600521577 b.h5 105108465400 b.h7 209304399300 b.h8 21950617361 b.h9 11621457482 t 86752989915 h68 1707581
    · rcases miss4000 hc h with h4000 | h4000 | h4000 | h4000
      · exact pay7 hc b.h0 113138241 b.h5 10700348 b.h7 19968207 b.h9 2147030 t 9014345 h68 101903 h4000 169
      · rcases miss54 hc h with h54 | h54 | h54 | h54
        · rcases miss201 hc h with h201 | h201 | h201 | h201
          · exact pay7 hc b.h0 128630907 b.h5 10191168 b.h7 23374456 b.h9 1942650 t 10741585 h4000 94564 h201 194
          · exact pay6 hc b.h0 109663883 b.h5 8874287 b.h9 11581561 t 4252849 h54 184 h201 2570711
          · rcases miss4006 hc h with h4006 | h4006 | h4006 | h4006
            · exact pay8 hc b.h0 1103916212441 b.h5 99238090059 b.h7 195640290195 b.h9 19151715017 t 90945405429 h4000 1383223754 h201 968613023 h4006 1645988
            · exact pay7 hc b.h0 794495819821 b.h5 204868705234 b.h9 83016763112 t 32590428732 h54 1352016 h201 1867137879 h4006 23264888936
            · exact pay7 hc b.h0 77258439 b.h5 22257851 b.h9 8123815 t 3066980 h4000 1995827 h54 130 h4006 41343
            · exact pay1 hc h4006 826
          · exact pay1 hc h201 2083
        · exact pay5 hc b.h0 112987165 b.h9 11061095 b.h12 43229 t 6124600 h54 2777824
        · exact pay4 hc b.h5 6302 b.h6 170 h68 510 h54 10
        · exact pay1 hc h54 2083
      · rcases miss54 hc h with h54 | h54 | h54 | h54
        · exact pay8 hc b.h0 125048513 b.h5 10744585 b.h7 22854125 b.h9 1800719 t 10520097 h68 194301 h4000 34519 h54 190
        · exact pay5 hc b.h0 112987165 b.h9 11061095 b.h12 43229 t 6124600 h54 2777824
        · exact pay4 hc b.h5 6302 b.h6 170 h68 510 h54 10
        · exact pay1 hc h54 2083
      · exact pay2 hc h68 369 h4000 387
    · rcases miss54 hc h with h54 | h54 | h54 | h54
      · exact pay8 hc b.h0 1310405742307 b.h5 102773923053 b.h7 233282882239 b.h8 33027518105 t 103097996740 h29 885960156 h68 212448976 h54 1908382
      · exact pay5 hc b.h0 112987165 b.h9 11061095 b.h12 43229 t 6124600 h54 2777824
      · exact pay4 hc b.h5 11551 b.h6 243 h29 730 h54 12
      · exact pay1 hc h54 2083
    · exact pay1 hc h68 862
  · rcases miss54 hc h with h54 | h54 | h54 | h54
    · exact pay8 hc b.h0 140553455 b.h5 8176557 b.h6 3332414 b.h7 26463101 b.h8 3912269 t 9422635 h29 16128 h54 169
    · exact pay5 hc b.h5 80656159 b.h12 14358 t 4238550 h29 149363 h54 8270341
    · exact pay5 hc b.h5 2237 b.h6 4079 b.h7 9934 t 461 h54 2
    · exact pay1 hc h54 2083
  · exact pay1 hc h29 2083
theorem cover_thirdBound {v : Profile} (hc : v.Condition) (hs : v.thirdBound) : Covered v true := by
  by_contra h
  have b := base v hc
  have t := thirdBound_row v hs
  rcases miss52 hc h with h52 | h52 | h52 | h52
  · rcases miss5010 hc h with h5010 | h5010 | h5010 | h5010
    · rcases miss95 hc h with h95 | h95 | h95 | h95
      · exact pay6 hc b.h0 112703166 b.h5 6256926 b.h9 11825364 t 9050126 h5010 158 h95 114
      · exact pay6 hc b.h0 100987799 b.h5 8743696 b.h9 10413749 t 8838905 h5010 238 h95 349453
      · exact pay7 hc b.h0 122015902 b.h5 566 b.h7 5766979 b.h9 9346624 t 14970987 h52 340 h95 12
      · exact pay1 hc h95 2381
    · rcases miss94 hc h with h94 | h94 | h94 | h94
      · exact pay6 hc b.h0 1000885070831 b.h5 27281535818 b.h9 101383668924 t 94907859719 h5010 4546922636 h94 2352938
      · exact pay5 hc b.h0 91343601 b.h9 7966012 b.h12 44256 t 13807754 h94 2389804
      · exact pay4 hc b.h5 33980604 h52 79 h5010 5663434 h94 43
      · exact pay1 hc h94 1205
    · rcases miss5000 hc h with h5000 | h5000 | h5000 | h5000
      · exact pay7 hc b.h0 121148597 b.h5 2277138 b.h9 12601730 t 10167378 h52 235 h5010 13566 h5000 59
      · exact pay4 hc b.h5 3073 b.h6 162 h5010 37 h5000 570
      · rcases miss5004 hc h with h5004 | h5004 | h5004 | h5004
        · exact pay8 hc b.h0 116265146 b.h5 6157936 b.h7 10252585 b.h9 7592996 t 12381713 h52 115 h5000 10619 h5004 113
        · exact pay4 hc b.h5 57867779 h52 15 h5000 126439 h5004 4413212
        · exact pay6 hc b.h0 101001752 b.h5 35319733 b.h7 20247572 t 20129518 h52 281 h5004 38225
        · exact pay1 hc h5004 685
      · exact pay1 hc h5000 781
    · exact pay1 hc h5010 813
  · exact pay5 hc b.h0 108518024 b.h9 9692924 b.h12 51179 t 15487316 h52 1682243
  · exact pay1 hc h52 500
  · exact pay1 hc h52 2632
end Quartz71.Pressure.Deck.Adjust.Round
end

end Twice
