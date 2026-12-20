import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

private theorem stats0 : triStatsFast 247 80 80 38 = (348816, 49819757, 18054426) := by decide +kernel
private theorem rank0_0 : triRankChunk 182 80 80 38 70 178 0 = 714576 := by decide +kernel
private theorem rank0_1 : triRankChunk 182 80 80 38 70 108 714576 = 5826167 := by decide +kernel
private theorem rank0_2 : triRankChunk 182 80 80 38 70 38 5826167 = 16910461 := by decide +kernel
private theorem rank0_3 : triRankChunk 182 80 80 38 38 0 16910461 = 18434451 := by decide +kernel
private theorem rank0 : triRankFastB 182 247 80 80 38 = 18434451 := by
  apply triRankFastB_of_chunk
  rw [show 247 + 1 = 70 + 178 by decide, triRankChunk_add, Nat.zero_add, rank0_0]
  rw [show 178 = 70 + 108 by decide, triRankChunk_add, Nat.zero_add, rank0_1]
  rw [show 108 = 70 + 38 by decide, triRankChunk_add, Nat.zero_add, rank0_2]
  exact rank0_3
private def cML_ug0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 819, 858, 897, 936, 974, 1011, 1047, 1082, 1116, 1149, 1181, 1212, 1242, 1271, 1299, 1326, 1352, 1377, 1401, 1424, 1446, 1467, 1487, 1506, 1524, 1541, 1557, 1572, 1586, 1599, 1611, 1622, 1632, 1641, 1649, 1656, 1662, 1667, 1671, 1674, 1676]
private def rIL_ug0 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138, 1172, 1207, 1242, 1278, 1314, 1351, 1388, 1426, 1464, 1503, 1542, 1582, 1622, 1663]
private theorem cMF_ug0 : cFastB 80 80 38 327 80 80 = 1677 := by decide +kernel
private theorem root_ug0 : Nat.sqrt 1677 = 40 := by decide +kernel
private theorem cm_ug0 : buildCMid 80 80 38 327 (nmin (247 + 1) 80) 0 = cML_ug0 := by decide +kernel
private theorem rl_ug0 : buildRInf 3 1677 200 1 = rIL_ug0 := by decide +kernel
private theorem ug0_0 : pluckerChunk 247 80 80 38 327 3 40 cML_ug0 rIL_ug0 1677 26 381 0 0 = (402633, 2345664) := by decide +kernel
private theorem ug0_1 : pluckerChunk 247 80 80 38 327 3 40 cML_ug0 rIL_ug0 1677 26 355 402633 2345664 = (2817981, 22599852) := by decide +kernel
private theorem ug0_2 : pluckerChunk 247 80 80 38 327 3 40 cML_ug0 rIL_ug0 1677 26 329 2817981 22599852 = (8750989, 89704532) := by decide +kernel
private theorem ug0_3 : pluckerChunk 247 80 80 38 327 3 40 cML_ug0 rIL_ug0 1677 26 303 8750989 89704532 = (17019285, 239592969) := by decide +kernel
private theorem ug0_4 : pluckerChunk 247 80 80 38 327 3 40 cML_ug0 rIL_ug0 1677 26 277 17019285 239592969 = (24555629, 502894505) := by decide +kernel
private theorem ug0_5 : pluckerChunk 247 80 80 38 327 3 40 cML_ug0 rIL_ug0 1677 26 251 24555629 502894505 = (31064642, 881257489) := by decide +kernel
private theorem ug0_6 : pluckerChunk 247 80 80 38 327 3 40 cML_ug0 rIL_ug0 1677 26 225 31064642 881257489 = (36446317, 1332336910) := by decide +kernel
private theorem ug0_7 : pluckerChunk 247 80 80 38 327 3 40 cML_ug0 rIL_ug0 1677 26 199 36446317 1332336910 = (40694340, 1797988863) := by decide +kernel
private theorem ug0_8 : pluckerChunk 247 80 80 38 327 3 40 cML_ug0 rIL_ug0 1677 26 173 40694340 1797988863 = (43808711, 2219263444) := by decide +kernel
private theorem ug0_9 : pluckerChunk 247 80 80 38 327 3 40 cML_ug0 rIL_ug0 1677 26 147 43808711 2219263444 = (45792525, 2537753339) := by decide +kernel
private theorem ug0_10 : pluckerChunk 247 80 80 38 327 3 40 cML_ug0 rIL_ug0 1677 26 121 45792525 2537753339 = (46739588, 2713221498) := by decide +kernel
private theorem ug0_11 : pluckerChunk 247 80 80 38 327 3 40 cML_ug0 rIL_ug0 1677 26 95 46739588 2713221498 = (46965528, 2760628711) := by decide +kernel
private theorem ug0_12 : pluckerChunk 247 80 80 38 327 3 40 cML_ug0 rIL_ug0 1677 26 69 46965528 2760628711 = (46968170, 2761251411) := by decide +kernel
private theorem ug0_13 : pluckerChunk 247 80 80 38 327 3 40 cML_ug0 rIL_ug0 1677 26 43 46968170 2761251411 = (46968170, 2761251411) := by decide +kernel
private theorem ug0_14 : pluckerChunk 247 80 80 38 327 3 40 cML_ug0 rIL_ug0 1677 26 17 46968170 2761251411 = (46968170, 2761251411) := by decide +kernel
private theorem ug0_15 : pluckerChunk 247 80 80 38 327 3 40 cML_ug0 rIL_ug0 1677 17 0 46968170 2761251411 = (46968170, 2761251411) := by decide +kernel
private theorem ug0 : pluckerUGFast 247 80 80 38 327 3 = (46968170, 2761251411) := by
  apply pluckerUGFast_of_chunk cMF_ug0 root_ug0 cm_ug0 rl_ug0
  rw [show 80 + 327 = 26 + 381 by decide, pluckerChunk_add, Nat.zero_add, ug0_0]
  rw [show 381 = 26 + 355 by decide, pluckerChunk_add, Nat.zero_add, ug0_1]
  rw [show 355 = 26 + 329 by decide, pluckerChunk_add, Nat.zero_add, ug0_2]
  rw [show 329 = 26 + 303 by decide, pluckerChunk_add, Nat.zero_add, ug0_3]
  rw [show 303 = 26 + 277 by decide, pluckerChunk_add, Nat.zero_add, ug0_4]
  rw [show 277 = 26 + 251 by decide, pluckerChunk_add, Nat.zero_add, ug0_5]
  rw [show 251 = 26 + 225 by decide, pluckerChunk_add, Nat.zero_add, ug0_6]
  rw [show 225 = 26 + 199 by decide, pluckerChunk_add, Nat.zero_add, ug0_7]
  rw [show 199 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, ug0_8]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, ug0_9]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, ug0_10]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, ug0_11]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, ug0_12]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, ug0_13]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, ug0_14]
  exact ug0_15
private theorem row0 : rowCheck 3696 3710 1 ⟨182,247,80,80,38,3,110814⟩ = true :=
  rowCheck_of_vals stats0 rank0 ug0 (by decide +kernel)

private theorem stats6 : triStatsFast 341 111 111 55 = (914508, 180452272, 65823296) := by decide +kernel
private theorem rank6_0 : triRankChunk 251 111 111 55 70 272 0 = 989219 := by decide +kernel
private theorem rank6_1 : triRankChunk 251 111 111 55 70 202 989219 = 7925558 := by decide +kernel
private theorem rank6_2 : triRankChunk 251 111 111 55 70 132 7925558 = 27031662 := by decide +kernel
private theorem rank6_3 : triRankChunk 251 111 111 55 70 62 27031662 = 57867117 := by decide +kernel
private theorem rank6_4 : triRankChunk 251 111 111 55 62 0 57867117 = 66401258 := by decide +kernel
private theorem rank6 : triRankFastB 251 341 111 111 55 = 66401258 := by
  apply triRankFastB_of_chunk
  rw [show 341 + 1 = 70 + 272 by decide, triRankChunk_add, Nat.zero_add, rank6_0]
  rw [show 272 = 70 + 202 by decide, triRankChunk_add, Nat.zero_add, rank6_1]
  rw [show 202 = 70 + 132 by decide, triRankChunk_add, Nat.zero_add, rank6_2]
  rw [show 132 = 70 + 62 by decide, triRankChunk_add, Nat.zero_add, rank6_3]
  exact rank6_4
private def cML_ug6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1652, 1707, 1761, 1814, 1866, 1917, 1967, 2016, 2064, 2111, 2157, 2202, 2246, 2289, 2331, 2372, 2412, 2451, 2489, 2526, 2562, 2597, 2631, 2664, 2696, 2727, 2757, 2786, 2814, 2841, 2867, 2892, 2916, 2939, 2961, 2982, 3002, 3021, 3039, 3056, 3072, 3087, 3101, 3114, 3126, 3137, 3147, 3156, 3164, 3171, 3177, 3182, 3186, 3189, 3191]
private def rIL_ug6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852, 1896, 1941, 1986, 2032, 2078, 2125, 2172, 2220, 2268, 2317, 2366, 2416, 2466, 2517, 2568, 2620, 2672, 2725, 2778, 2832, 2886, 2941, 2996, 3052, 3108, 3165]
private theorem cMF_ug6 : cFastB 111 111 55 452 111 111 = 3192 := by decide +kernel
private theorem root_ug6 : Nat.sqrt 3192 = 56 := by decide +kernel
private theorem cm_ug6 : buildCMid 111 111 55 452 (nmin (341 + 1) 111) 0 = cML_ug6 := by decide +kernel
private theorem rl_ug6 : buildRInf 7 3192 200 1 = rIL_ug6 := by decide +kernel
private theorem ug6_0 : pluckerChunk 341 111 111 55 452 7 56 cML_ug6 rIL_ug6 3192 26 537 0 0 = (558243, 5483316) := by decide +kernel
private theorem ug6_1 : pluckerChunk 341 111 111 55 452 7 56 cML_ug6 rIL_ug6 3192 26 511 558243 5483316 = (3965751, 47610186) := by decide +kernel
private theorem ug6_2 : pluckerChunk 341 111 111 55 452 7 56 cML_ug6 rIL_ug6 3192 26 485 3965751 47610186 = (12518389, 177951678) := by decide +kernel
private theorem ug6_3 : pluckerChunk 341 111 111 55 452 7 56 cML_ug6 rIL_ug6 3192 26 459 12518389 177951678 = (28093127, 462113996) := by decide +kernel
private theorem ug6_4 : pluckerChunk 341 111 111 55 452 7 56 cML_ug6 rIL_ug6 3192 26 433 28093127 462113996 = (49564480, 972770569) := by decide +kernel
private theorem ug6_5 : pluckerChunk 341 111 111 55 452 7 56 cML_ug6 rIL_ug6 3192 26 407 49564480 972770569 = (70124384, 1771619896) := by decide +kernel
private theorem ug6_6 : pluckerChunk 341 111 111 55 452 7 56 cML_ug6 rIL_ug6 3192 26 381 70124384 1771619896 = (88929820, 2892828649) := by decide +kernel
private theorem ug6_7 : pluckerChunk 341 111 111 55 452 7 56 cML_ug6 rIL_ug6 3192 26 355 88929820 2892828649 = (105687458, 4301521608) := by decide +kernel
private theorem ug6_8 : pluckerChunk 341 111 111 55 452 7 56 cML_ug6 rIL_ug6 3192 26 329 105687458 4301521608 = (120294024, 5906541466) := by decide +kernel
private theorem ug6_9 : pluckerChunk 341 111 111 55 452 7 56 cML_ug6 rIL_ug6 3192 26 303 120294024 5906541466 = (132742798, 7596792756) := by decide +kernel
private theorem ug6_10 : pluckerChunk 341 111 111 55 452 7 56 cML_ug6 rIL_ug6 3192 26 277 132742798 7596792756 = (143033780, 9260070294) := by decide +kernel
private theorem ug6_11 : pluckerChunk 341 111 111 55 452 7 56 cML_ug6 rIL_ug6 3192 26 251 143033780 9260070294 = (151166970, 10784168896) := by decide +kernel
private theorem ug6_12 : pluckerChunk 341 111 111 55 452 7 56 cML_ug6 rIL_ug6 3192 26 225 151166970 10784168896 = (157142384, 12056887013) := by decide +kernel
private theorem ug6_13 : pluckerChunk 341 111 111 55 452 7 56 cML_ug6 rIL_ug6 3192 26 199 157142384 12056887013 = (160999973, 12976075202) := by decide +kernel
private theorem ug6_14 : pluckerChunk 341 111 111 55 452 7 56 cML_ug6 rIL_ug6 3192 26 173 160999973 12976075202 = (163004144, 13504180929) := by decide +kernel
private theorem ug6_15 : pluckerChunk 341 111 111 55 452 7 56 cML_ug6 rIL_ug6 3192 26 147 163004144 13504180929 = (163664596, 13695410046) := by decide +kernel
private theorem ug6_16 : pluckerChunk 341 111 111 55 452 7 56 cML_ug6 rIL_ug6 3192 26 121 163664596 13695410046 = (163713523, 13710869237) := by decide +kernel
private theorem ug6_17 : pluckerChunk 341 111 111 55 452 7 56 cML_ug6 rIL_ug6 3192 26 95 163713523 13710869237 = (163713523, 13710869237) := by decide +kernel
private theorem ug6_18 : pluckerChunk 341 111 111 55 452 7 56 cML_ug6 rIL_ug6 3192 26 69 163713523 13710869237 = (163713523, 13710869237) := by decide +kernel
private theorem ug6_19 : pluckerChunk 341 111 111 55 452 7 56 cML_ug6 rIL_ug6 3192 26 43 163713523 13710869237 = (163713523, 13710869237) := by decide +kernel
private theorem ug6_20 : pluckerChunk 341 111 111 55 452 7 56 cML_ug6 rIL_ug6 3192 26 17 163713523 13710869237 = (163713523, 13710869237) := by decide +kernel
private theorem ug6_21 : pluckerChunk 341 111 111 55 452 7 56 cML_ug6 rIL_ug6 3192 17 0 163713523 13710869237 = (163713523, 13710869237) := by decide +kernel
private theorem ug6 : pluckerUGFast 341 111 111 55 452 7 = (163713523, 13710869237) := by
  apply pluckerUGFast_of_chunk cMF_ug6 root_ug6 cm_ug6 rl_ug6
  rw [show 111 + 452 = 26 + 537 by decide, pluckerChunk_add, Nat.zero_add, ug6_0]
  rw [show 537 = 26 + 511 by decide, pluckerChunk_add, Nat.zero_add, ug6_1]
  rw [show 511 = 26 + 485 by decide, pluckerChunk_add, Nat.zero_add, ug6_2]
  rw [show 485 = 26 + 459 by decide, pluckerChunk_add, Nat.zero_add, ug6_3]
  rw [show 459 = 26 + 433 by decide, pluckerChunk_add, Nat.zero_add, ug6_4]
  rw [show 433 = 26 + 407 by decide, pluckerChunk_add, Nat.zero_add, ug6_5]
  rw [show 407 = 26 + 381 by decide, pluckerChunk_add, Nat.zero_add, ug6_6]
  rw [show 381 = 26 + 355 by decide, pluckerChunk_add, Nat.zero_add, ug6_7]
  rw [show 355 = 26 + 329 by decide, pluckerChunk_add, Nat.zero_add, ug6_8]
  rw [show 329 = 26 + 303 by decide, pluckerChunk_add, Nat.zero_add, ug6_9]
  rw [show 303 = 26 + 277 by decide, pluckerChunk_add, Nat.zero_add, ug6_10]
  rw [show 277 = 26 + 251 by decide, pluckerChunk_add, Nat.zero_add, ug6_11]
  rw [show 251 = 26 + 225 by decide, pluckerChunk_add, Nat.zero_add, ug6_12]
  rw [show 225 = 26 + 199 by decide, pluckerChunk_add, Nat.zero_add, ug6_13]
  rw [show 199 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, ug6_14]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, ug6_15]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, ug6_16]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, ug6_17]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, ug6_18]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, ug6_19]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, ug6_20]
  exact ug6_21
private theorem row6 : rowCheck 3696 3710 1 ⟨251,341,111,111,55,7,57381⟩ = true :=
  rowCheck_of_vals stats6 rank6 ug6 (by decide +kernel)

private theorem stats7 : triStatsFast 431 141 141 68 = (1845819, 460661618, 168744583) := by decide +kernel
private theorem rank7_0 : triRankChunk 317 141 141 68 70 362 0 = 1289117 := by decide +kernel
private theorem rank7_1 : triRankChunk 317 141 141 68 70 292 1289117 = 9941506 := by decide +kernel
private theorem rank7_2 : triRankChunk 317 141 141 68 70 222 9941506 = 34075985 := by decide +kernel
private theorem rank7_3 : triRankChunk 317 141 141 68 70 152 34075985 = 80789795 := by decide +kernel
private theorem rank7_4 : triRankChunk 317 141 141 68 70 82 80789795 = 144516710 := by decide +kernel
private theorem rank7_5 : triRankChunk 317 141 141 68 70 12 144516710 = 168683575 := by decide +kernel
private theorem rank7_6 : triRankChunk 317 141 141 68 12 0 168683575 = 168795960 := by decide +kernel
private theorem rank7 : triRankFastB 317 431 141 141 68 = 168795960 := by
  apply triRankFastB_of_chunk
  rw [show 431 + 1 = 70 + 362 by decide, triRankChunk_add, Nat.zero_add, rank7_0]
  rw [show 362 = 70 + 292 by decide, triRankChunk_add, Nat.zero_add, rank7_1]
  rw [show 292 = 70 + 222 by decide, triRankChunk_add, Nat.zero_add, rank7_2]
  rw [show 222 = 70 + 152 by decide, triRankChunk_add, Nat.zero_add, rank7_3]
  rw [show 152 = 70 + 82 by decide, triRankChunk_add, Nat.zero_add, rank7_4]
  rw [show 82 = 70 + 12 by decide, triRankChunk_add, Nat.zero_add, rank7_5]
  exact rank7_6
private def cML_ug7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2080, 2145, 2211, 2278, 2346, 2415, 2484, 2553, 2622, 2691, 2760, 2828, 2895, 2961, 3026, 3090, 3153, 3215, 3276, 3336, 3395, 3453, 3510, 3566, 3621, 3675, 3728, 3780, 3831, 3881, 3930, 3978, 4025, 4071, 4116, 4160, 4203, 4245, 4286, 4326, 4365, 4403, 4440, 4476, 4511, 4545, 4578, 4610, 4641, 4671, 4700, 4728, 4755, 4781, 4806, 4830, 4853, 4875, 4896, 4916, 4935, 4953, 4970, 4986, 5001, 5015, 5028, 5040, 5051, 5061, 5070, 5078, 5085, 5091, 5096, 5100, 5103, 5105]
private def rIL_ug7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308, 331, 354, 378, 402, 427, 452, 478, 504, 531, 558, 586, 614, 643, 672, 702, 732, 763, 794, 826, 858, 891, 924, 958, 992, 1027, 1062, 1098, 1134, 1171, 1208, 1246, 1284, 1323, 1362, 1402, 1442, 1483, 1524, 1566, 1608, 1651, 1694, 1738, 1782, 1827, 1872, 1918, 1964, 2011, 2058, 2106, 2154, 2203, 2252, 2302, 2352, 2403, 2454, 2506, 2558, 2611, 2664, 2718, 2772, 2827, 2882, 2938, 2994, 3051, 3108, 3166, 3224, 3283, 3342, 3402, 3462, 3523, 3584, 3646, 3708, 3771, 3834, 3898, 3962, 4027, 4092, 4158, 4224, 4291, 4358, 4426, 4494, 4563, 4632, 4702, 4772, 4843, 4914, 4986, 5058]
private theorem cMF_ug7 : cFastB 141 141 68 572 141 141 = 5106 := by decide +kernel
private theorem root_ug7 : Nat.sqrt 5106 = 71 := by decide +kernel
private theorem cm_ug7 : buildCMid 141 141 68 572 (nmin (431 + 1) 141) 0 = cML_ug7 := by decide +kernel
private theorem rl_ug7 : buildRInf 11 5106 200 1 = rIL_ug7 := by decide +kernel
private theorem ug7_0 : pluckerChunk 431 141 141 68 572 11 71 cML_ug7 rIL_ug7 5106 26 687 0 0 = (706937, 9770312) := by decide +kernel
private theorem ug7_1 : pluckerChunk 431 141 141 68 572 11 71 cML_ug7 rIL_ug7 5106 26 661 706937 9770312 = (5062509, 80988036) := by decide +kernel
private theorem ug7_2 : pluckerChunk 431 141 141 68 572 11 71 cML_ug7 rIL_ug7 5106 26 635 5062509 80988036 = (16118349, 293301900) := by decide +kernel
private theorem ug7_3 : pluckerChunk 431 141 141 68 572 11 71 cML_ug7 rIL_ug7 5106 26 609 16118349 293301900 = (36507195, 745270206) := by decide +kernel
private theorem ug7_4 : pluckerChunk 431 141 141 68 572 11 71 cML_ug7 rIL_ug7 5106 26 583 36507195 745270206 = (68442891, 1550289938) := by decide +kernel
private theorem ug7_5 : pluckerChunk 431 141 141 68 572 11 71 cML_ug7 rIL_ug7 5106 26 557 68442891 1550289938 = (111185041, 2828887316) := by decide +kernel
private theorem ug7_6 : pluckerChunk 431 141 141 68 572 11 71 cML_ug7 rIL_ug7 5106 26 531 111185041 2828887316 = (153398418, 4680020882) := by decide +kernel
private theorem ug7_7 : pluckerChunk 431 141 141 68 572 11 71 cML_ug7 rIL_ug7 5106 26 505 153398418 4680020882 = (193018857, 7177461852) := by decide +kernel
private theorem ug7_8 : pluckerChunk 431 141 141 68 572 11 71 cML_ug7 rIL_ug7 5106 26 479 193018857 7177461852 = (229570560, 10315873647) := by decide +kernel
private theorem ug7_9 : pluckerChunk 431 141 141 68 572 11 71 cML_ug7 rIL_ug7 5106 26 453 229570560 10315873647 = (262772625, 13999142489) := by decide +kernel
private theorem ug7_10 : pluckerChunk 431 141 141 68 572 11 71 cML_ug7 rIL_ug7 5106 26 427 262772625 13999142489 = (292527363, 18070766968) := by decide +kernel
private theorem ug7_11 : pluckerChunk 431 141 141 68 572 11 71 cML_ug7 rIL_ug7 5106 26 401 292527363 18070766968 = (318830445, 22352121123) := by decide +kernel
private theorem ug7_12 : pluckerChunk 431 141 141 68 572 11 71 cML_ug7 rIL_ug7 5106 26 375 318830445 22352121123 = (341681871, 26663718842) := by decide +kernel
private theorem ug7_13 : pluckerChunk 431 141 141 68 572 11 71 cML_ug7 rIL_ug7 5106 26 349 341681871 26663718842 = (361081641, 30826074013) := by decide +kernel
private theorem ug7_14 : pluckerChunk 431 141 141 68 572 11 71 cML_ug7 rIL_ug7 5106 26 323 361081641 30826074013 = (377029755, 34659700524) := by decide +kernel
private theorem ug7_15 : pluckerChunk 431 141 141 68 572 11 71 cML_ug7 rIL_ug7 5106 26 297 377029755 34659700524 = (389526213, 37985112263) := by decide +kernel
private theorem ug7_16 : pluckerChunk 431 141 141 68 572 11 71 cML_ug7 rIL_ug7 5106 26 271 389526213 37985112263 = (398585161, 40627143226) := by decide +kernel
private theorem ug7_17 : pluckerChunk 431 141 141 68 572 11 71 cML_ug7 rIL_ug7 5106 26 245 398585161 40627143226 = (404422122, 42477880732) := by decide +kernel
private theorem ug7_18 : pluckerChunk 431 141 141 68 572 11 71 cML_ug7 rIL_ug7 5106 26 219 404422122 42477880732 = (407544436, 43548399467) := by decide +kernel
private theorem ug7_19 : pluckerChunk 431 141 141 68 572 11 71 cML_ug7 rIL_ug7 5106 26 193 407544436 43548399467 = (408690295, 43972428991) := by decide +kernel
private theorem ug7_20 : pluckerChunk 431 141 141 68 572 11 71 cML_ug7 rIL_ug7 5106 26 167 408690295 43972428991 = (408825936, 44026433849) := by decide +kernel
private theorem ug7_21 : pluckerChunk 431 141 141 68 572 11 71 cML_ug7 rIL_ug7 5106 26 141 408825936 44026433849 = (408825936, 44026433849) := by decide +kernel
private theorem ug7_22 : pluckerChunk 431 141 141 68 572 11 71 cML_ug7 rIL_ug7 5106 26 115 408825936 44026433849 = (408825936, 44026433849) := by decide +kernel
private theorem ug7_23 : pluckerChunk 431 141 141 68 572 11 71 cML_ug7 rIL_ug7 5106 26 89 408825936 44026433849 = (408825936, 44026433849) := by decide +kernel
private theorem ug7_24 : pluckerChunk 431 141 141 68 572 11 71 cML_ug7 rIL_ug7 5106 26 63 408825936 44026433849 = (408825936, 44026433849) := by decide +kernel
private theorem ug7_25 : pluckerChunk 431 141 141 68 572 11 71 cML_ug7 rIL_ug7 5106 26 37 408825936 44026433849 = (408825936, 44026433849) := by decide +kernel
private theorem ug7_26 : pluckerChunk 431 141 141 68 572 11 71 cML_ug7 rIL_ug7 5106 26 11 408825936 44026433849 = (408825936, 44026433849) := by decide +kernel
private theorem ug7_27 : pluckerChunk 431 141 141 68 572 11 71 cML_ug7 rIL_ug7 5106 11 0 408825936 44026433849 = (408825936, 44026433849) := by decide +kernel
private theorem ug7 : pluckerUGFast 431 141 141 68 572 11 = (408825936, 44026433849) := by
  apply pluckerUGFast_of_chunk cMF_ug7 root_ug7 cm_ug7 rl_ug7
  rw [show 141 + 572 = 26 + 687 by decide, pluckerChunk_add, Nat.zero_add, ug7_0]
  rw [show 687 = 26 + 661 by decide, pluckerChunk_add, Nat.zero_add, ug7_1]
  rw [show 661 = 26 + 635 by decide, pluckerChunk_add, Nat.zero_add, ug7_2]
  rw [show 635 = 26 + 609 by decide, pluckerChunk_add, Nat.zero_add, ug7_3]
  rw [show 609 = 26 + 583 by decide, pluckerChunk_add, Nat.zero_add, ug7_4]
  rw [show 583 = 26 + 557 by decide, pluckerChunk_add, Nat.zero_add, ug7_5]
  rw [show 557 = 26 + 531 by decide, pluckerChunk_add, Nat.zero_add, ug7_6]
  rw [show 531 = 26 + 505 by decide, pluckerChunk_add, Nat.zero_add, ug7_7]
  rw [show 505 = 26 + 479 by decide, pluckerChunk_add, Nat.zero_add, ug7_8]
  rw [show 479 = 26 + 453 by decide, pluckerChunk_add, Nat.zero_add, ug7_9]
  rw [show 453 = 26 + 427 by decide, pluckerChunk_add, Nat.zero_add, ug7_10]
  rw [show 427 = 26 + 401 by decide, pluckerChunk_add, Nat.zero_add, ug7_11]
  rw [show 401 = 26 + 375 by decide, pluckerChunk_add, Nat.zero_add, ug7_12]
  rw [show 375 = 26 + 349 by decide, pluckerChunk_add, Nat.zero_add, ug7_13]
  rw [show 349 = 26 + 323 by decide, pluckerChunk_add, Nat.zero_add, ug7_14]
  rw [show 323 = 26 + 297 by decide, pluckerChunk_add, Nat.zero_add, ug7_15]
  rw [show 297 = 26 + 271 by decide, pluckerChunk_add, Nat.zero_add, ug7_16]
  rw [show 271 = 26 + 245 by decide, pluckerChunk_add, Nat.zero_add, ug7_17]
  rw [show 245 = 26 + 219 by decide, pluckerChunk_add, Nat.zero_add, ug7_18]
  rw [show 219 = 26 + 193 by decide, pluckerChunk_add, Nat.zero_add, ug7_19]
  rw [show 193 = 26 + 167 by decide, pluckerChunk_add, Nat.zero_add, ug7_20]
  rw [show 167 = 26 + 141 by decide, pluckerChunk_add, Nat.zero_add, ug7_21]
  rw [show 141 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, ug7_22]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, ug7_23]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, ug7_24]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, ug7_25]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, ug7_26]
  exact ug7_27
private theorem row7 : rowCheck 3696 3710 1 ⟨317,431,141,141,68,11,55328⟩ = true :=
  rowCheck_of_vals stats7 rank7 ug7 (by decide +kernel)

private theorem stats8 : triStatsFast 500 161 161 74 = (2775300, 801854900, 289184750) := by decide +kernel
private theorem rank8_0 : triRankChunk 367 161 161 74 70 431 0 = 1346267 := by decide +kernel
private theorem rank8_1 : triRankChunk 367 161 161 74 70 361 1346267 = 10544730 := by decide +kernel
private theorem rank8_2 : triRankChunk 367 161 161 74 70 291 10544730 = 36778304 := by decide +kernel
private theorem rank8_3 : triRankChunk 367 161 161 74 70 221 36778304 = 89067005 := by decide +kernel
private theorem rank8_4 : triRankChunk 367 161 161 74 70 151 89067005 = 172873985 := by decide +kernel
private theorem rank8_5 : triRankChunk 367 161 161 74 70 81 172873985 = 265544885 := by decide +kernel
private theorem rank8_6 : triRankChunk 367 161 161 74 70 11 265544885 = 293633393 := by decide +kernel
private theorem rank8_7 : triRankChunk 367 161 161 74 11 0 293633393 = 293736210 := by decide +kernel
private theorem rank8 : triRankFastB 367 500 161 161 74 = 293736210 := by
  apply triRankFastB_of_chunk
  rw [show 500 + 1 = 70 + 431 by decide, triRankChunk_add, Nat.zero_add, rank8_0]
  rw [show 431 = 70 + 361 by decide, triRankChunk_add, Nat.zero_add, rank8_1]
  rw [show 361 = 70 + 291 by decide, triRankChunk_add, Nat.zero_add, rank8_2]
  rw [show 291 = 70 + 221 by decide, triRankChunk_add, Nat.zero_add, rank8_3]
  rw [show 221 = 70 + 151 by decide, triRankChunk_add, Nat.zero_add, rank8_4]
  rw [show 151 = 70 + 81 by decide, triRankChunk_add, Nat.zero_add, rank8_5]
  rw [show 81 = 70 + 11 by decide, triRankChunk_add, Nat.zero_add, rank8_6]
  exact rank8_7
private def cML_ug8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2080, 2145, 2211, 2278, 2346, 2415, 2485, 2556, 2628, 2701, 2775, 2850, 2925, 3000, 3075, 3150, 3225, 3300, 3375, 3450, 3525, 3600, 3675, 3750, 3825, 3899, 3972, 4044, 4115, 4185, 4254, 4322, 4389, 4455, 4520, 4584, 4647, 4709, 4770, 4830, 4889, 4947, 5004, 5060, 5115, 5169, 5222, 5274, 5325, 5375, 5424, 5472, 5519, 5565, 5610, 5654, 5697, 5739, 5780, 5820, 5859, 5897, 5934, 5970, 6005, 6039, 6072, 6104, 6135, 6165, 6194, 6222, 6249, 6275, 6300, 6324, 6347, 6369, 6390, 6410, 6429, 6447, 6464, 6480, 6495, 6509, 6522, 6534, 6545, 6555, 6564, 6572, 6579, 6585, 6590, 6594, 6597, 6599]
private def rIL_ug8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526, 555, 585, 615, 646, 677, 709, 741, 774, 807, 841, 875, 910, 945, 981, 1017, 1054, 1091, 1129, 1167, 1206, 1245, 1285, 1325, 1366, 1407, 1449, 1491, 1534, 1577, 1621, 1665, 1710, 1755, 1801, 1847, 1894, 1941, 1989, 2037, 2086, 2135, 2185, 2235, 2286, 2337, 2389, 2441, 2494, 2547, 2601, 2655, 2710, 2765, 2821, 2877, 2934, 2991, 3049, 3107, 3166, 3225, 3285, 3345, 3406, 3467, 3529, 3591, 3654, 3717, 3781, 3845, 3910, 3975, 4041, 4107, 4174, 4241, 4309, 4377, 4446, 4515, 4585, 4655, 4726, 4797, 4869, 4941, 5014, 5087, 5161, 5235, 5310, 5385, 5461, 5537, 5614, 5691, 5769, 5847, 5926, 6005, 6085, 6165, 6246, 6327, 6409, 6491, 6574]
private theorem cMF_ug8 : cFastB 161 161 74 661 161 161 = 6600 := by decide +kernel
private theorem root_ug8 : Nat.sqrt 6600 = 81 := by decide +kernel
private theorem cm_ug8 : buildCMid 161 161 74 661 (nmin (500 + 1) 161) 0 = cML_ug8 := by decide +kernel
private theorem rl_ug8 : buildRInf 14 6600 200 1 = rIL_ug8 := by decide +kernel
private theorem ug8_0 : pluckerChunk 500 161 161 74 661 14 81 cML_ug8 rIL_ug8 6600 26 796 0 0 = (821051, 13809809) := by decide +kernel
private theorem ug8_1 : pluckerChunk 500 161 161 74 661 14 81 cML_ug8 rIL_ug8 6600 26 770 821051 13809809 = (5904207, 112142283) := by decide +kernel
private theorem ug8_2 : pluckerChunk 500 161 161 74 661 14 81 cML_ug8 rIL_ug8 6600 26 744 5904207 112142283 = (18881109, 400041273) := by decide +kernel
private theorem ug8_3 : pluckerChunk 500 161 161 74 661 14 81 cML_ug8 rIL_ug8 6600 26 718 18881109 400041273 = (42964503, 1005230277) := by decide +kernel
private theorem ug8_4 : pluckerChunk 500 161 161 74 661 14 81 cML_ug8 rIL_ug8 6600 26 692 42964503 1005230277 = (80948241, 2074041485) := by decide +kernel
private theorem ug8_5 : pluckerChunk 500 161 161 74 661 14 81 cML_ug8 rIL_ug8 6600 26 666 80948241 2074041485 = (135192858, 3767328794) := by decide +kernel
private theorem ug8_6 : pluckerChunk 500 161 161 74 661 14 81 cML_ug8 rIL_ug8 6600 26 640 135192858 3767328794 = (200579080, 6243500038) := by decide +kernel
private theorem ug8_7 : pluckerChunk 500 161 161 74 661 14 81 cML_ug8 rIL_ug8 6600 26 614 200579080 6243500038 = (263591736, 9625310022) := by decide +kernel
private theorem ug8_8 : pluckerChunk 500 161 161 74 661 14 81 cML_ug8 rIL_ug8 6600 26 588 263591736 9625310022 = (323159167, 13999121087) := by decide +kernel
private theorem ug8_9 : pluckerChunk 500 161 161 74 661 14 81 cML_ug8 rIL_ug8 6600 26 562 323159167 13999121087 = (378760341, 19351943884) := by decide +kernel
private theorem ug8_10 : pluckerChunk 500 161 161 74 661 14 81 cML_ug8 rIL_ug8 6600 26 536 378760341 19351943884 = (430059377, 25568710456) := by decide +kernel
private theorem ug8_11 : pluckerChunk 500 161 161 74 661 14 81 cML_ug8 rIL_ug8 6600 26 510 430059377 25568710456 = (476909115, 32458624396) := by decide +kernel
private theorem ug8_12 : pluckerChunk 500 161 161 74 661 14 81 cML_ug8 rIL_ug8 6600 26 484 476909115 32458624396 = (519297253, 39792620312) := by decide +kernel
private theorem ug8_13 : pluckerChunk 500 161 161 74 661 14 81 cML_ug8 rIL_ug8 6600 26 458 519297253 39792620312 = (557223791, 47338695004) := by decide +kernel
private theorem ug8_14 : pluckerChunk 500 161 161 74 661 14 81 cML_ug8 rIL_ug8 6600 26 432 557223791 47338695004 = (590688729, 54864845272) := by decide +kernel
private theorem ug8_15 : pluckerChunk 500 161 161 74 661 14 81 cML_ug8 rIL_ug8 6600 26 406 590688729 54864845272 = (619692067, 62139067916) := by decide +kernel
private theorem ug8_16 : pluckerChunk 500 161 161 74 661 14 81 cML_ug8 rIL_ug8 6600 26 380 619692067 62139067916 = (644233805, 68929359736) := by decide +kernel
private theorem ug8_17 : pluckerChunk 500 161 161 74 661 14 81 cML_ug8 rIL_ug8 6600 26 354 644233805 68929359736 = (664313943, 75003717532) := by decide +kernel
private theorem ug8_18 : pluckerChunk 500 161 161 74 661 14 81 cML_ug8 rIL_ug8 6600 26 328 664313943 75003717532 = (679932737, 80130225655) := by decide +kernel
private theorem ug8_19 : pluckerChunk 500 161 161 74 661 14 81 cML_ug8 rIL_ug8 6600 26 302 679932737 80130225655 = (691166955, 84104981589) := by decide +kernel
private theorem ug8_20 : pluckerChunk 500 161 161 74 661 14 81 cML_ug8 rIL_ug8 6600 26 276 691166955 84104981589 = (698416392, 86855780800) := by decide +kernel
private theorem ug8_21 : pluckerChunk 500 161 161 74 661 14 81 cML_ug8 rIL_ug8 6600 26 250 698416392 86855780800 = (702348866, 88451230581) := by decide +kernel
private theorem ug8_22 : pluckerChunk 500 161 161 74 661 14 81 cML_ug8 rIL_ug8 6600 26 224 702348866 88451230581 = (703860753, 89106837592) := by decide +kernel
private theorem ug8_23 : pluckerChunk 500 161 161 74 661 14 81 cML_ug8 rIL_ug8 6600 26 198 703860753 89106837592 = (704076917, 89206881733) := by decide +kernel
private theorem ug8_24 : pluckerChunk 500 161 161 74 661 14 81 cML_ug8 rIL_ug8 6600 26 172 704076917 89206881733 = (704076917, 89206881733) := by decide +kernel
private theorem ug8_25 : pluckerChunk 500 161 161 74 661 14 81 cML_ug8 rIL_ug8 6600 26 146 704076917 89206881733 = (704076917, 89206881733) := by decide +kernel
private theorem ug8_26 : pluckerChunk 500 161 161 74 661 14 81 cML_ug8 rIL_ug8 6600 26 120 704076917 89206881733 = (704076917, 89206881733) := by decide +kernel
private theorem ug8_27 : pluckerChunk 500 161 161 74 661 14 81 cML_ug8 rIL_ug8 6600 26 94 704076917 89206881733 = (704076917, 89206881733) := by decide +kernel
private theorem ug8_28 : pluckerChunk 500 161 161 74 661 14 81 cML_ug8 rIL_ug8 6600 26 68 704076917 89206881733 = (704076917, 89206881733) := by decide +kernel
private theorem ug8_29 : pluckerChunk 500 161 161 74 661 14 81 cML_ug8 rIL_ug8 6600 26 42 704076917 89206881733 = (704076917, 89206881733) := by decide +kernel
private theorem ug8_30 : pluckerChunk 500 161 161 74 661 14 81 cML_ug8 rIL_ug8 6600 26 16 704076917 89206881733 = (704076917, 89206881733) := by decide +kernel
private theorem ug8_31 : pluckerChunk 500 161 161 74 661 14 81 cML_ug8 rIL_ug8 6600 16 0 704076917 89206881733 = (704076917, 89206881733) := by decide +kernel
private theorem ug8 : pluckerUGFast 500 161 161 74 661 14 = (704076917, 89206881733) := by
  apply pluckerUGFast_of_chunk cMF_ug8 root_ug8 cm_ug8 rl_ug8
  rw [show 161 + 661 = 26 + 796 by decide, pluckerChunk_add, Nat.zero_add, ug8_0]
  rw [show 796 = 26 + 770 by decide, pluckerChunk_add, Nat.zero_add, ug8_1]
  rw [show 770 = 26 + 744 by decide, pluckerChunk_add, Nat.zero_add, ug8_2]
  rw [show 744 = 26 + 718 by decide, pluckerChunk_add, Nat.zero_add, ug8_3]
  rw [show 718 = 26 + 692 by decide, pluckerChunk_add, Nat.zero_add, ug8_4]
  rw [show 692 = 26 + 666 by decide, pluckerChunk_add, Nat.zero_add, ug8_5]
  rw [show 666 = 26 + 640 by decide, pluckerChunk_add, Nat.zero_add, ug8_6]
  rw [show 640 = 26 + 614 by decide, pluckerChunk_add, Nat.zero_add, ug8_7]
  rw [show 614 = 26 + 588 by decide, pluckerChunk_add, Nat.zero_add, ug8_8]
  rw [show 588 = 26 + 562 by decide, pluckerChunk_add, Nat.zero_add, ug8_9]
  rw [show 562 = 26 + 536 by decide, pluckerChunk_add, Nat.zero_add, ug8_10]
  rw [show 536 = 26 + 510 by decide, pluckerChunk_add, Nat.zero_add, ug8_11]
  rw [show 510 = 26 + 484 by decide, pluckerChunk_add, Nat.zero_add, ug8_12]
  rw [show 484 = 26 + 458 by decide, pluckerChunk_add, Nat.zero_add, ug8_13]
  rw [show 458 = 26 + 432 by decide, pluckerChunk_add, Nat.zero_add, ug8_14]
  rw [show 432 = 26 + 406 by decide, pluckerChunk_add, Nat.zero_add, ug8_15]
  rw [show 406 = 26 + 380 by decide, pluckerChunk_add, Nat.zero_add, ug8_16]
  rw [show 380 = 26 + 354 by decide, pluckerChunk_add, Nat.zero_add, ug8_17]
  rw [show 354 = 26 + 328 by decide, pluckerChunk_add, Nat.zero_add, ug8_18]
  rw [show 328 = 26 + 302 by decide, pluckerChunk_add, Nat.zero_add, ug8_19]
  rw [show 302 = 26 + 276 by decide, pluckerChunk_add, Nat.zero_add, ug8_20]
  rw [show 276 = 26 + 250 by decide, pluckerChunk_add, Nat.zero_add, ug8_21]
  rw [show 250 = 26 + 224 by decide, pluckerChunk_add, Nat.zero_add, ug8_22]
  rw [show 224 = 26 + 198 by decide, pluckerChunk_add, Nat.zero_add, ug8_23]
  rw [show 198 = 26 + 172 by decide, pluckerChunk_add, Nat.zero_add, ug8_24]
  rw [show 172 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, ug8_25]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, ug8_26]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, ug8_27]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, ug8_28]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, ug8_29]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, ug8_30]
  exact ug8_31
private theorem row8 : rowCheck 3696 3710 1 ⟨367,500,161,161,74,14,84174⟩ = true :=
  rowCheck_of_vals stats8 rank8 ug8 (by decide +kernel)

private theorem stats9 : triStatsFast 346 113 113 53 = (956907, 191666880, 69980706) := by decide +kernel
private theorem rank9_0 : triRankChunk 254 113 113 53 70 277 0 = 988479 := by decide +kernel
private theorem rank9_1 : triRankChunk 254 113 113 53 70 207 988479 = 7959145 := by decide +kernel
private theorem rank9_2 : triRankChunk 254 113 113 53 70 137 7959145 = 27269573 := by decide +kernel
private theorem rank9_3 : triRankChunk 254 113 113 53 70 67 27269573 = 59393251 := by decide +kernel
private theorem rank9_4 : triRankChunk 254 113 113 53 67 0 59393251 = 70010321 := by decide +kernel
private theorem rank9 : triRankFastB 254 346 113 113 53 = 70010321 := by
  apply triRankFastB_of_chunk
  rw [show 346 + 1 = 70 + 277 by decide, triRankChunk_add, Nat.zero_add, rank9_0]
  rw [show 277 = 70 + 207 by decide, triRankChunk_add, Nat.zero_add, rank9_1]
  rw [show 207 = 70 + 137 by decide, triRankChunk_add, Nat.zero_add, rank9_2]
  rw [show 137 = 70 + 67 by decide, triRankChunk_add, Nat.zero_add, rank9_3]
  exact rank9_4
private def cML_ug9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1539, 1593, 1647, 1701, 1755, 1809, 1863, 1916, 1968, 2019, 2069, 2118, 2166, 2213, 2259, 2304, 2348, 2391, 2433, 2474, 2514, 2553, 2591, 2628, 2664, 2699, 2733, 2766, 2798, 2829, 2859, 2888, 2916, 2943, 2969, 2994, 3018, 3041, 3063, 3084, 3104, 3123, 3141, 3158, 3174, 3189, 3203, 3216, 3228, 3239, 3249, 3258, 3266, 3273, 3279, 3284, 3288, 3291, 3293]
private def rIL_ug9 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266, 1302, 1339, 1376, 1414, 1452, 1491, 1530, 1570, 1610, 1651, 1692, 1734, 1776, 1819, 1862, 1906, 1950, 1995, 2040, 2086, 2132, 2179, 2226, 2274, 2322, 2371, 2420, 2470, 2520, 2571, 2622, 2674, 2726, 2779, 2832, 2886, 2940, 2995, 3050, 3106, 3162, 3219, 3276]
private theorem cMF_ug9 : cFastB 113 113 53 459 113 113 = 3294 := by decide +kernel
private theorem root_ug9 : Nat.sqrt 3294 = 57 := by decide +kernel
private theorem cm_ug9 : buildCMid 113 113 53 459 (nmin (346 + 1) 113) 0 = cML_ug9 := by decide +kernel
private theorem rl_ug9 : buildRInf 4 3294 200 1 = rIL_ug9 := by decide +kernel
private theorem ug9_0 : pluckerChunk 346 113 113 53 459 4 57 cML_ug9 rIL_ug9 3294 26 546 0 0 = (572075, 3902835) := by decide +kernel
private theorem ug9_1 : pluckerChunk 346 113 113 53 459 4 57 cML_ug9 rIL_ug9 3294 26 520 572075 3902835 = (4067775, 36628053) := by decide +kernel
private theorem ug9_2 : pluckerChunk 346 113 113 53 459 4 57 cML_ug9 rIL_ug9 3294 26 494 4067775 36628053 = (12853269, 144124599) := by decide +kernel
private theorem ug9_3 : pluckerChunk 346 113 113 53 459 4 57 cML_ug9 rIL_ug9 3294 26 468 12853269 144124599 = (28875831, 388242543) := by decide +kernel
private theorem ug9_4 : pluckerChunk 346 113 113 53 459 4 57 cML_ug9 rIL_ug9 3294 26 442 28875831 388242543 = (51487365, 840919960) := by decide +kernel
private theorem ug9_5 : pluckerChunk 346 113 113 53 459 4 57 cML_ug9 rIL_ug9 3294 26 416 51487365 840919960 = (73557593, 1569094503) := by decide +kernel
private theorem ug9_6 : pluckerChunk 346 113 113 53 459 4 57 cML_ug9 rIL_ug9 3294 26 390 73557593 1569094503 = (93998264, 2623984536) := by decide +kernel
private theorem ug9_7 : pluckerChunk 346 113 113 53 459 4 57 cML_ug9 rIL_ug9 3294 26 364 93998264 2623984536 = (112425162, 4002378209) := by decide +kernel
private theorem ug9_8 : pluckerChunk 346 113 113 53 459 4 57 cML_ug9 rIL_ug9 3294 26 338 112425162 4002378209 = (128655332, 5630341782) := by decide +kernel
private theorem ug9_9 : pluckerChunk 346 113 113 53 459 4 57 cML_ug9 rIL_ug9 3294 26 312 128655332 5630341782 = (142658880, 7397498017) := by decide +kernel
private theorem ug9_10 : pluckerChunk 346 113 113 53 459 4 57 cML_ug9 rIL_ug9 3294 26 286 142658880 7397498017 = (154435684, 9188074272) := by decide +kernel
private theorem ug9_11 : pluckerChunk 346 113 113 53 459 4 57 cML_ug9 rIL_ug9 3294 26 260 154435684 9188074272 = (163985744, 10886279859) := by decide +kernel
private theorem ug9_12 : pluckerChunk 346 113 113 53 459 4 57 cML_ug9 rIL_ug9 3294 26 234 163985744 10886279859 = (171309060, 12376324090) := by decide +kernel
private theorem ug9_13 : pluckerChunk 346 113 113 53 459 4 57 cML_ug9 rIL_ug9 3294 26 208 171309060 12376324090 = (176416397, 13545041650) := by decide +kernel
private theorem ug9_14 : pluckerChunk 346 113 113 53 459 4 57 cML_ug9 rIL_ug9 3294 26 182 176416397 13545041650 = (179458241, 14317476899) := by decide +kernel
private theorem ug9_15 : pluckerChunk 346 113 113 53 459 4 57 cML_ug9 rIL_ug9 3294 26 156 179458241 14317476899 = (180821070, 14698216168) := by decide +kernel
private theorem ug9_16 : pluckerChunk 346 113 113 53 459 4 57 cML_ug9 rIL_ug9 3294 26 130 180821070 14698216168 = (181120044, 14789662664) := by decide +kernel
private theorem ug9_17 : pluckerChunk 346 113 113 53 459 4 57 cML_ug9 rIL_ug9 3294 26 104 181120044 14789662664 = (181122406, 14790453452) := by decide +kernel
private theorem ug9_18 : pluckerChunk 346 113 113 53 459 4 57 cML_ug9 rIL_ug9 3294 26 78 181122406 14790453452 = (181122406, 14790453452) := by decide +kernel
private theorem ug9_19 : pluckerChunk 346 113 113 53 459 4 57 cML_ug9 rIL_ug9 3294 26 52 181122406 14790453452 = (181122406, 14790453452) := by decide +kernel
private theorem ug9_20 : pluckerChunk 346 113 113 53 459 4 57 cML_ug9 rIL_ug9 3294 26 26 181122406 14790453452 = (181122406, 14790453452) := by decide +kernel
private theorem ug9_21 : pluckerChunk 346 113 113 53 459 4 57 cML_ug9 rIL_ug9 3294 26 0 181122406 14790453452 = (181122406, 14790453452) := by decide +kernel
private theorem ug9 : pluckerUGFast 346 113 113 53 459 4 = (181122406, 14790453452) := by
  apply pluckerUGFast_of_chunk cMF_ug9 root_ug9 cm_ug9 rl_ug9
  rw [show 113 + 459 = 26 + 546 by decide, pluckerChunk_add, Nat.zero_add, ug9_0]
  rw [show 546 = 26 + 520 by decide, pluckerChunk_add, Nat.zero_add, ug9_1]
  rw [show 520 = 26 + 494 by decide, pluckerChunk_add, Nat.zero_add, ug9_2]
  rw [show 494 = 26 + 468 by decide, pluckerChunk_add, Nat.zero_add, ug9_3]
  rw [show 468 = 26 + 442 by decide, pluckerChunk_add, Nat.zero_add, ug9_4]
  rw [show 442 = 26 + 416 by decide, pluckerChunk_add, Nat.zero_add, ug9_5]
  rw [show 416 = 26 + 390 by decide, pluckerChunk_add, Nat.zero_add, ug9_6]
  rw [show 390 = 26 + 364 by decide, pluckerChunk_add, Nat.zero_add, ug9_7]
  rw [show 364 = 26 + 338 by decide, pluckerChunk_add, Nat.zero_add, ug9_8]
  rw [show 338 = 26 + 312 by decide, pluckerChunk_add, Nat.zero_add, ug9_9]
  rw [show 312 = 26 + 286 by decide, pluckerChunk_add, Nat.zero_add, ug9_10]
  rw [show 286 = 26 + 260 by decide, pluckerChunk_add, Nat.zero_add, ug9_11]
  rw [show 260 = 26 + 234 by decide, pluckerChunk_add, Nat.zero_add, ug9_12]
  rw [show 234 = 26 + 208 by decide, pluckerChunk_add, Nat.zero_add, ug9_13]
  rw [show 208 = 26 + 182 by decide, pluckerChunk_add, Nat.zero_add, ug9_14]
  rw [show 182 = 26 + 156 by decide, pluckerChunk_add, Nat.zero_add, ug9_15]
  rw [show 156 = 26 + 130 by decide, pluckerChunk_add, Nat.zero_add, ug9_16]
  rw [show 130 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, ug9_17]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, ug9_18]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, ug9_19]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, ug9_20]
  exact ug9_21
private theorem row9 : rowCheck 3696 3710 1 ⟨254,346,113,113,53,4,1914⟩ = true :=
  rowCheck_of_vals stats9 rank9 ug9 (by decide +kernel)

private theorem stats10 : triStatsFast 61 19 19 9 = (5775, 202565, 70180) := by decide +kernel
private theorem rank10_0 : triRankChunk 45 19 19 9 62 0 0 = 77271 := by decide +kernel
private theorem rank10 : triRankFastB 45 61 19 19 9 = 77271 := by
  apply triRankFastB_of_chunk
  exact rank10_0
private def cML_ug10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 74, 82, 89, 95, 100, 104, 107, 109]
private def rIL_ug10 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101]
private theorem cMF_ug10 : cFastB 19 19 9 80 19 19 = 110 := by decide +kernel
private theorem root_ug10 : Nat.sqrt 110 = 10 := by decide +kernel
private theorem cm_ug10 : buildCMid 19 19 9 80 (nmin (61 + 1) 19) 0 = cML_ug10 := by decide +kernel
private theorem rl_ug10 : buildRInf 2 110 200 1 = rIL_ug10 := by decide +kernel
private theorem ug10_0 : pluckerChunk 61 19 19 9 80 2 10 cML_ug10 rIL_ug10 110 26 73 0 0 = (71651, 397991) := by decide +kernel
private theorem ug10_1 : pluckerChunk 61 19 19 9 80 2 10 cML_ug10 rIL_ug10 110 26 47 71651 397991 = (158548, 2160607) := by decide +kernel
private theorem ug10_2 : pluckerChunk 61 19 19 9 80 2 10 cML_ug10 rIL_ug10 110 26 21 158548 2160607 = (176252, 2895707) := by decide +kernel
private theorem ug10_3 : pluckerChunk 61 19 19 9 80 2 10 cML_ug10 rIL_ug10 110 21 0 176252 2895707 = (176252, 2895707) := by decide +kernel
private theorem ug10 : pluckerUGFast 61 19 19 9 80 2 = (176252, 2895707) := by
  apply pluckerUGFast_of_chunk cMF_ug10 root_ug10 cm_ug10 rl_ug10
  rw [show 19 + 80 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, ug10_0]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, ug10_1]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, ug10_2]
  exact ug10_3
private theorem row10 : rowCheck 3696 3710 2 ⟨45,61,19,19,9,2,70⟩ = true :=
  rowCheck_of_vals stats10 rank10 ug10 (by decide +kernel)

private theorem stats11 : triStatsFast 64 20 20 9 = (6600, 242990, 84205) := by decide +kernel
private theorem rank11_0 : triRankChunk 47 20 20 9 65 0 0 = 91561 := by decide +kernel
private theorem rank11 : triRankFastB 47 64 20 20 9 = 91561 := by
  apply triRankFastB_of_chunk
  exact rank11_0
private def cML_ug11 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 84, 92, 99, 105, 110, 114, 117, 119]
private def rIL_ug11 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118]
private theorem cMF_ug11 : cFastB 20 20 9 84 20 20 = 120 := by decide +kernel
private theorem root_ug11 : Nat.sqrt 120 = 10 := by decide +kernel
private theorem cm_ug11 : buildCMid 20 20 9 84 (nmin (64 + 1) 20) 0 = cML_ug11 := by decide +kernel
private theorem rl_ug11 : buildRInf 1 120 200 1 = rIL_ug11 := by decide +kernel
private theorem ug11_0 : pluckerChunk 64 20 20 9 84 1 10 cML_ug11 rIL_ug11 120 26 78 0 0 = (80801, 344484) := by decide +kernel
private theorem ug11_1 : pluckerChunk 64 20 20 9 84 1 10 cML_ug11 rIL_ug11 120 26 52 80801 344484 = (192983, 2311210) := by decide +kernel
private theorem ug11_2 : pluckerChunk 64 20 20 9 84 1 10 cML_ug11 rIL_ug11 120 26 26 192983 2311210 = (226346, 3645995) := by decide +kernel
private theorem ug11_3 : pluckerChunk 64 20 20 9 84 1 10 cML_ug11 rIL_ug11 120 26 0 226346 3645995 = (226472, 3653534) := by decide +kernel
private theorem ug11 : pluckerUGFast 64 20 20 9 84 1 = (226472, 3653534) := by
  apply pluckerUGFast_of_chunk cMF_ug11 root_ug11 cm_ug11 rl_ug11
  rw [show 20 + 84 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, ug11_0]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, ug11_1]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, ug11_2]
  exact ug11_3
private theorem row11 : rowCheck 3696 3710 2 ⟨47,64,20,20,9,1,54⟩ = true :=
  rowCheck_of_vals stats11 rank11 ug11 (by decide +kernel)

private theorem stats12 : triStatsFast 203 63 63 25 = (174915, 20416045, 7006220) := by decide +kernel
private theorem rank12_0 : triRankChunk 149 63 63 25 70 134 0 = 488508 := by decide +kernel
private theorem rank12_1 : triRankChunk 149 63 63 25 70 64 488508 = 4153016 := by decide +kernel
private theorem rank12_2 : triRankChunk 149 63 63 25 64 0 4153016 = 7598926 := by decide +kernel
private theorem rank12 : triRankFastB 149 203 63 63 25 = 7598926 := by
  apply triRankFastB_of_chunk
  rw [show 203 + 1 = 70 + 134 by decide, triRankChunk_add, Nat.zero_add, rank12_0]
  rw [show 134 = 70 + 64 by decide, triRankChunk_add, Nat.zero_add, rank12_1]
  exact rank12_2
private def cML_ug12 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 533, 559, 585, 611, 637, 663, 689, 714, 738, 761, 783, 804, 824, 843, 861, 878, 894, 909, 923, 936, 948, 959, 969, 978, 986, 993, 999, 1004, 1008, 1011, 1013]
private def rIL_ug12 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972]
private theorem cMF_ug12 : cFastB 63 63 25 266 63 63 = 1014 := by decide +kernel
private theorem root_ug12 : Nat.sqrt 1014 = 31 := by decide +kernel
private theorem cm_ug12 : buildCMid 63 63 25 266 (nmin (203 + 1) 63) 0 = cML_ug12 := by decide +kernel
private theorem rl_ug12 : buildRInf 53 1014 200 1 = rIL_ug12 := by decide +kernel
private theorem ug12_0 : pluckerChunk 203 63 63 25 266 53 31 cML_ug12 rIL_ug12 1014 26 303 0 0 = (240107, 13406126) := by decide +kernel
private theorem ug12_1 : pluckerChunk 203 63 63 25 266 53 31 cML_ug12 rIL_ug12 1014 26 277 240107 13406126 = (1619199, 94005924) := by decide +kernel
private theorem ug12_2 : pluckerChunk 203 63 63 25 266 53 31 cML_ug12 rIL_ug12 1014 26 251 1619199 94005924 = (4286836, 268745156) := by decide +kernel
private theorem ug12_3 : pluckerChunk 203 63 63 25 266 53 31 cML_ug12 rIL_ug12 1014 26 225 4286836 268745156 = (6488464, 464603403) := by decide +kernel
private theorem ug12_4 : pluckerChunk 203 63 63 25 266 53 31 cML_ug12 rIL_ug12 1014 26 199 6488464 464603403 = (8004628, 638881702) := by decide +kernel
private theorem ug12_5 : pluckerChunk 203 63 63 25 266 53 31 cML_ug12 rIL_ug12 1014 26 173 8004628 638881702 = (8835409, 755944031) := by decide +kernel
private theorem ug12_6 : pluckerChunk 203 63 63 25 266 53 31 cML_ug12 rIL_ug12 1014 26 147 8835409 755944031 = (9046100, 791000842) := by decide +kernel
private theorem ug12_7 : pluckerChunk 203 63 63 25 266 53 31 cML_ug12 rIL_ug12 1014 26 121 9046100 791000842 = (9047044, 791184326) := by decide +kernel
private theorem ug12_8 : pluckerChunk 203 63 63 25 266 53 31 cML_ug12 rIL_ug12 1014 26 95 9047044 791184326 = (9047044, 791184326) := by decide +kernel
private theorem ug12_9 : pluckerChunk 203 63 63 25 266 53 31 cML_ug12 rIL_ug12 1014 26 69 9047044 791184326 = (9047044, 791184326) := by decide +kernel
private theorem ug12_10 : pluckerChunk 203 63 63 25 266 53 31 cML_ug12 rIL_ug12 1014 26 43 9047044 791184326 = (9047044, 791184326) := by decide +kernel
private theorem ug12_11 : pluckerChunk 203 63 63 25 266 53 31 cML_ug12 rIL_ug12 1014 26 17 9047044 791184326 = (9047044, 791184326) := by decide +kernel
private theorem ug12_12 : pluckerChunk 203 63 63 25 266 53 31 cML_ug12 rIL_ug12 1014 17 0 9047044 791184326 = (9047044, 791184326) := by decide +kernel
private theorem ug12 : pluckerUGFast 203 63 63 25 266 53 = (9047044, 791184326) := by
  apply pluckerUGFast_of_chunk cMF_ug12 root_ug12 cm_ug12 rl_ug12
  rw [show 63 + 266 = 26 + 303 by decide, pluckerChunk_add, Nat.zero_add, ug12_0]
  rw [show 303 = 26 + 277 by decide, pluckerChunk_add, Nat.zero_add, ug12_1]
  rw [show 277 = 26 + 251 by decide, pluckerChunk_add, Nat.zero_add, ug12_2]
  rw [show 251 = 26 + 225 by decide, pluckerChunk_add, Nat.zero_add, ug12_3]
  rw [show 225 = 26 + 199 by decide, pluckerChunk_add, Nat.zero_add, ug12_4]
  rw [show 199 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, ug12_5]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, ug12_6]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, ug12_7]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, ug12_8]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, ug12_9]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, ug12_10]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, ug12_11]
  exact ug12_12
private def cML_skew12 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 533, 559, 585, 611, 637, 663, 689, 714, 738, 761, 783, 804, 824, 843, 861, 878, 894, 909, 923, 936, 948, 959, 969, 978, 986, 993, 999, 1004, 1008, 1011, 1013]
private def rIL_skew12 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442, 468, 495, 522, 550, 578, 607, 636, 666, 696, 727, 758, 790, 822, 855, 888, 922, 956, 991]
private theorem cMF_skew12 : cFastB 63 63 25 266 63 63 = 1014 := by decide +kernel
private theorem root_skew12 : Nat.sqrt 1014 = 31 := by decide +kernel
private theorem cm_skew12 : buildCMid 63 63 25 266 (nmin (203 + 1) 63) 0 = cML_skew12 := by decide +kernel
private theorem rl_skew12 : buildRInf 12 1014 200 1 = rIL_skew12 := by decide +kernel
private theorem skew12_0 : pluckerChunk 203 63 63 25 266 12 31 cML_skew12 rIL_skew12 1014 26 303 0 0 = (310996, 4611872) := by decide +kernel
private theorem skew12_1 : pluckerChunk 203 63 63 25 266 12 31 cML_skew12 rIL_skew12 1014 26 277 310996 4611872 = (2142072, 36491739) := by decide +kernel
private theorem skew12_2 : pluckerChunk 203 63 63 25 266 12 31 cML_skew12 rIL_skew12 1014 26 251 2142072 36491739 = (5845443, 123430237) := by decide +kernel
private theorem skew12_3 : pluckerChunk 203 63 63 25 266 12 31 cML_skew12 rIL_skew12 1014 26 225 5845443 123430237 = (9220801, 272851758) := by decide +kernel
private theorem skew12_4 : pluckerChunk 203 63 63 25 266 12 31 cML_skew12 rIL_skew12 1014 26 199 9220801 272851758 = (11914531, 461486581) := by decide +kernel
private theorem skew12_5 : pluckerChunk 203 63 63 25 266 12 31 cML_skew12 rIL_skew12 1014 26 173 11914531 461486581 = (13922797, 654130760) := by decide +kernel
private theorem skew12_6 : pluckerChunk 203 63 63 25 266 12 31 cML_skew12 rIL_skew12 1014 26 147 13922797 654130760 = (15245599, 815140167) := by decide +kernel
private theorem skew12_7 : pluckerChunk 203 63 63 25 266 12 31 cML_skew12 rIL_skew12 1014 26 121 15245599 815140167 = (15888142, 909673715) := by decide +kernel
private theorem skew12_8 : pluckerChunk 203 63 63 25 266 12 31 cML_skew12 rIL_skew12 1014 26 95 15888142 909673715 = (16012526, 931004266) := by decide +kernel
private theorem skew12_9 : pluckerChunk 203 63 63 25 266 12 31 cML_skew12 rIL_skew12 1014 26 69 16012526 931004266 = (16012630, 931024938) := by decide +kernel
private theorem skew12_10 : pluckerChunk 203 63 63 25 266 12 31 cML_skew12 rIL_skew12 1014 26 43 16012630 931024938 = (16012630, 931024938) := by decide +kernel
private theorem skew12_11 : pluckerChunk 203 63 63 25 266 12 31 cML_skew12 rIL_skew12 1014 26 17 16012630 931024938 = (16012630, 931024938) := by decide +kernel
private theorem skew12_12 : pluckerChunk 203 63 63 25 266 12 31 cML_skew12 rIL_skew12 1014 17 0 16012630 931024938 = (16012630, 931024938) := by decide +kernel
private theorem skew12 : pluckerUGFast 203 63 63 25 266 12 = (16012630, 931024938) := by
  apply pluckerUGFast_of_chunk cMF_skew12 root_skew12 cm_skew12 rl_skew12
  rw [show 63 + 266 = 26 + 303 by decide, pluckerChunk_add, Nat.zero_add, skew12_0]
  rw [show 303 = 26 + 277 by decide, pluckerChunk_add, Nat.zero_add, skew12_1]
  rw [show 277 = 26 + 251 by decide, pluckerChunk_add, Nat.zero_add, skew12_2]
  rw [show 251 = 26 + 225 by decide, pluckerChunk_add, Nat.zero_add, skew12_3]
  rw [show 225 = 26 + 199 by decide, pluckerChunk_add, Nat.zero_add, skew12_4]
  rw [show 199 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, skew12_5]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, skew12_6]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, skew12_7]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, skew12_8]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, skew12_9]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, skew12_10]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, skew12_11]
  exact skew12_12
private theorem row12 : skewCheck 3696 3710 25000 12 ⟨149,203,63,63,25,53,161⟩ = true :=
  skewCheck_of_vals stats12 rank12 skew12 ug12 (by decide +kernel)

private theorem stats13 : triStatsFast 133 38 38 14 = (43125, 3264250, 1030350) := by decide +kernel
private theorem rank13_0 : triRankChunk 97 38 38 14 70 64 0 = 273153 := by decide +kernel
private theorem rank13_1 : triRankChunk 97 38 38 14 64 0 273153 = 1231424 := by decide +kernel
private theorem rank13 : triRankFastB 97 133 38 38 14 = 1231424 := by
  apply triRankFastB_of_chunk
  rw [show 133 + 1 = 70 + 64 by decide, triRankChunk_add, Nat.zero_add, rank13_0]
  exact rank13_1
private def cML_ug13 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 240, 255, 270, 284, 297, 309, 320, 330, 339, 347, 354, 360, 365, 369, 372, 374]
private def rIL_ug13 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360]
private theorem cMF_ug13 : cFastB 38 38 14 171 38 38 = 375 := by decide +kernel
private theorem root_ug13 : Nat.sqrt 375 = 19 := by decide +kernel
private theorem cm_ug13 : buildCMid 38 38 14 171 (nmin (133 + 1) 38) 0 = cML_ug13 := by decide +kernel
private theorem rl_ug13 : buildRInf 19 375 200 1 = rIL_ug13 := by decide +kernel
private theorem ug13_0 : pluckerChunk 133 38 38 14 171 19 19 cML_ug13 rIL_ug13 375 26 183 0 0 = (177863, 3884712) := by decide +kernel
private theorem ug13_1 : pluckerChunk 133 38 38 14 171 19 19 cML_ug13 rIL_ug13 375 26 157 177863 3884712 = (933015, 25034065) := by decide +kernel
private theorem ug13_2 : pluckerChunk 133 38 38 14 171 19 19 cML_ug13 rIL_ug13 375 26 131 933015 25034065 = (1556170, 56526825) := by decide +kernel
private theorem ug13_3 : pluckerChunk 133 38 38 14 171 19 19 cML_ug13 rIL_ug13 375 26 105 1556170 56526825 = (1925825, 84680145) := by decide +kernel
private theorem ug13_4 : pluckerChunk 133 38 38 14 171 19 19 cML_ug13 rIL_ug13 375 26 79 1925825 84680145 = (2046076, 96750096) := by decide +kernel
private theorem ug13_5 : pluckerChunk 133 38 38 14 171 19 19 cML_ug13 rIL_ug13 375 26 53 2046076 96750096 = (2047425, 96917111) := by decide +kernel
private theorem ug13_6 : pluckerChunk 133 38 38 14 171 19 19 cML_ug13 rIL_ug13 375 26 27 2047425 96917111 = (2047425, 96917111) := by decide +kernel
private theorem ug13_7 : pluckerChunk 133 38 38 14 171 19 19 cML_ug13 rIL_ug13 375 26 1 2047425 96917111 = (2047425, 96917111) := by decide +kernel
private theorem ug13_8 : pluckerChunk 133 38 38 14 171 19 19 cML_ug13 rIL_ug13 375 1 0 2047425 96917111 = (2047425, 96917111) := by decide +kernel
private theorem ug13 : pluckerUGFast 133 38 38 14 171 19 = (2047425, 96917111) := by
  apply pluckerUGFast_of_chunk cMF_ug13 root_ug13 cm_ug13 rl_ug13
  rw [show 38 + 171 = 26 + 183 by decide, pluckerChunk_add, Nat.zero_add, ug13_0]
  rw [show 183 = 26 + 157 by decide, pluckerChunk_add, Nat.zero_add, ug13_1]
  rw [show 157 = 26 + 131 by decide, pluckerChunk_add, Nat.zero_add, ug13_2]
  rw [show 131 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, ug13_3]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, ug13_4]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, ug13_5]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, ug13_6]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, ug13_7]
  exact ug13_8
private def cML_skew13 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 240, 255, 270, 284, 297, 309, 320, 330, 339, 347, 354, 360, 365, 369, 372, 374]
private def rIL_skew13 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361]
private theorem cMF_skew13 : cFastB 38 38 14 171 38 38 = 375 := by decide +kernel
private theorem root_skew13 : Nat.sqrt 375 = 19 := by decide +kernel
private theorem cm_skew13 : buildCMid 38 38 14 171 (nmin (133 + 1) 38) 0 = cML_skew13 := by decide +kernel
private theorem rl_skew13 : buildRInf 14 375 200 1 = rIL_skew13 := by decide +kernel
private theorem skew13_0 : pluckerChunk 133 38 38 14 171 14 19 cML_skew13 rIL_skew13 375 26 183 0 0 = (186508, 3140752) := by decide +kernel
private theorem skew13_1 : pluckerChunk 133 38 38 14 171 14 19 cML_skew13 rIL_skew13 375 26 157 186508 3140752 = (985620, 21437057) := by decide +kernel
private theorem skew13_2 : pluckerChunk 133 38 38 14 171 14 19 cML_skew13 rIL_skew13 375 26 131 985620 21437057 = (1659969, 51990333) := by decide +kernel
private theorem skew13_3 : pluckerChunk 133 38 38 14 171 14 19 cML_skew13 rIL_skew13 375 26 105 1659969 51990333 = (2080818, 81866257) := by decide +kernel
private theorem skew13_4 : pluckerChunk 133 38 38 14 171 14 19 cML_skew13 rIL_skew13 375 26 79 2080818 81866257 = (2249082, 97975528) := by decide +kernel
private theorem skew13_5 : pluckerChunk 133 38 38 14 171 14 19 cML_skew13 rIL_skew13 375 26 53 2249082 97975528 = (2257185, 98931045) := by decide +kernel
private theorem skew13_6 : pluckerChunk 133 38 38 14 171 14 19 cML_skew13 rIL_skew13 375 26 27 2257185 98931045 = (2257185, 98931045) := by decide +kernel
private theorem skew13_7 : pluckerChunk 133 38 38 14 171 14 19 cML_skew13 rIL_skew13 375 26 1 2257185 98931045 = (2257185, 98931045) := by decide +kernel
private theorem skew13_8 : pluckerChunk 133 38 38 14 171 14 19 cML_skew13 rIL_skew13 375 1 0 2257185 98931045 = (2257185, 98931045) := by decide +kernel
private theorem skew13 : pluckerUGFast 133 38 38 14 171 14 = (2257185, 98931045) := by
  apply pluckerUGFast_of_chunk cMF_skew13 root_skew13 cm_skew13 rl_skew13
  rw [show 38 + 171 = 26 + 183 by decide, pluckerChunk_add, Nat.zero_add, skew13_0]
  rw [show 183 = 26 + 157 by decide, pluckerChunk_add, Nat.zero_add, skew13_1]
  rw [show 157 = 26 + 131 by decide, pluckerChunk_add, Nat.zero_add, skew13_2]
  rw [show 131 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, skew13_3]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, skew13_4]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, skew13_5]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, skew13_6]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, skew13_7]
  exact skew13_8
private theorem row13 : skewCheck 3696 3710 25000 14 ⟨97,133,38,38,14,19,139⟩ = true :=
  skewCheck_of_vals stats13 rank13 skew13 ug13 (by decide +kernel)

private theorem stats14 : triStatsFast 205 61 61 23 = (164268, 19260852, 6332196) := by decide +kernel
private theorem rank14_0 : triRankChunk 150 61 61 23 70 136 0 = 414243 := by decide +kernel
private theorem rank14_1 : triRankChunk 150 61 61 23 70 66 414243 = 3730401 := by decide +kernel
private theorem rank14_2 : triRankChunk 150 61 61 23 66 0 3730401 = 7209669 := by decide +kernel
private theorem rank14 : triRankFastB 150 205 61 61 23 = 7209669 := by
  apply triRankFastB_of_chunk
  rw [show 205 + 1 = 70 + 136 by decide, triRankChunk_add, Nat.zero_add, rank14_0]
  rw [show 136 = 70 + 66 by decide, triRankChunk_add, Nat.zero_add, rank14_1]
  exact rank14_2
private def cML_ug14 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 468, 492, 516, 540, 564, 588, 612, 636, 660, 683, 705, 726, 746, 765, 783, 800, 816, 831, 845, 858, 870, 881, 891, 900, 908, 915, 921, 926, 930, 933, 935]
private def rIL_ug14 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919]
private theorem cMF_ug14 : cFastB 61 61 23 266 61 61 = 936 := by decide +kernel
private theorem root_ug14 : Nat.sqrt 936 = 30 := by decide +kernel
private theorem cm_ug14 : buildCMid 61 61 23 266 (nmin (205 + 1) 61) 0 = cML_ug14 := by decide +kernel
private theorem rl_ug14 : buildRInf 37 936 200 1 = rIL_ug14 := by decide +kernel
private theorem ug14_0 : pluckerChunk 205 61 61 23 266 37 30 cML_ug14 rIL_ug14 936 26 301 0 0 = (271229, 10803498) := by decide +kernel
private theorem ug14_1 : pluckerChunk 205 61 61 23 266 37 30 cML_ug14 rIL_ug14 936 26 275 271229 10803498 = (1846788, 77673319) := by decide +kernel
private theorem ug14_2 : pluckerChunk 205 61 61 23 266 37 30 cML_ug14 rIL_ug14 936 26 249 1846788 77673319 = (4769255, 225755375) := by decide +kernel
private theorem ug14_3 : pluckerChunk 205 61 61 23 266 37 30 cML_ug14 rIL_ug14 936 26 223 4769255 225755375 = (7216193, 409064735) := by decide +kernel
private theorem ug14_4 : pluckerChunk 205 61 61 23 266 37 30 cML_ug14 rIL_ug14 936 26 197 7216193 409064735 = (9030395, 592118567) := by decide +kernel
private theorem ug14_5 : pluckerChunk 205 61 61 23 266 37 30 cML_ug14 rIL_ug14 936 26 171 9030395 592118567 = (10211861, 742014599) := by decide +kernel
private theorem ug14_6 : pluckerChunk 205 61 61 23 266 37 30 cML_ug14 rIL_ug14 936 26 145 10211861 742014599 = (10762992, 826204217) := by decide +kernel
private theorem ug14_7 : pluckerChunk 205 61 61 23 266 37 30 cML_ug14 rIL_ug14 936 26 119 10762992 826204217 = (10835669, 839100478) := by decide +kernel
private theorem ug14_8 : pluckerChunk 205 61 61 23 266 37 30 cML_ug14 rIL_ug14 936 26 93 10835669 839100478 = (10835669, 839100478) := by decide +kernel
private theorem ug14_9 : pluckerChunk 205 61 61 23 266 37 30 cML_ug14 rIL_ug14 936 26 67 10835669 839100478 = (10835669, 839100478) := by decide +kernel
private theorem ug14_10 : pluckerChunk 205 61 61 23 266 37 30 cML_ug14 rIL_ug14 936 26 41 10835669 839100478 = (10835669, 839100478) := by decide +kernel
private theorem ug14_11 : pluckerChunk 205 61 61 23 266 37 30 cML_ug14 rIL_ug14 936 26 15 10835669 839100478 = (10835669, 839100478) := by decide +kernel
private theorem ug14_12 : pluckerChunk 205 61 61 23 266 37 30 cML_ug14 rIL_ug14 936 15 0 10835669 839100478 = (10835669, 839100478) := by decide +kernel
private theorem ug14 : pluckerUGFast 205 61 61 23 266 37 = (10835669, 839100478) := by
  apply pluckerUGFast_of_chunk cMF_ug14 root_ug14 cm_ug14 rl_ug14
  rw [show 61 + 266 = 26 + 301 by decide, pluckerChunk_add, Nat.zero_add, ug14_0]
  rw [show 301 = 26 + 275 by decide, pluckerChunk_add, Nat.zero_add, ug14_1]
  rw [show 275 = 26 + 249 by decide, pluckerChunk_add, Nat.zero_add, ug14_2]
  rw [show 249 = 26 + 223 by decide, pluckerChunk_add, Nat.zero_add, ug14_3]
  rw [show 223 = 26 + 197 by decide, pluckerChunk_add, Nat.zero_add, ug14_4]
  rw [show 197 = 26 + 171 by decide, pluckerChunk_add, Nat.zero_add, ug14_5]
  rw [show 171 = 26 + 145 by decide, pluckerChunk_add, Nat.zero_add, ug14_6]
  rw [show 145 = 26 + 119 by decide, pluckerChunk_add, Nat.zero_add, ug14_7]
  rw [show 119 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, ug14_8]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, ug14_9]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, ug14_10]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, ug14_11]
  exact ug14_12
private def cML_skew14 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 468, 492, 516, 540, 564, 588, 612, 636, 660, 683, 705, 726, 746, 765, 783, 800, 816, 831, 845, 858, 870, 881, 891, 900, 908, 915, 921, 926, 930, 933, 935]
private def rIL_skew14 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 468, 504, 541, 578, 616, 654, 693, 732, 772, 812, 853, 894]
private theorem cMF_skew14 : cFastB 61 61 23 266 61 61 = 936 := by decide +kernel
private theorem root_skew14 : Nat.sqrt 936 = 30 := by decide +kernel
private theorem cm_skew14 : buildCMid 61 61 23 266 (nmin (205 + 1) 61) 0 = cML_skew14 := by decide +kernel
private theorem rl_skew14 : buildRInf 23 936 200 1 = rIL_skew14 := by decide +kernel
private theorem skew14_0 : pluckerChunk 205 61 61 23 266 23 30 cML_skew14 rIL_skew14 936 26 301 0 0 = (295435, 7631140) := by decide +kernel
private theorem skew14_1 : pluckerChunk 205 61 61 23 266 23 30 cML_skew14 rIL_skew14 936 26 275 295435 7631140 = (2025148, 56809175) := by decide +kernel
private theorem skew14_2 : pluckerChunk 205 61 61 23 266 23 30 cML_skew14 rIL_skew14 936 26 249 2025148 56809175 = (5277587, 175440447) := by decide +kernel
private theorem skew14_3 : pluckerChunk 205 61 61 23 266 23 30 cML_skew14 rIL_skew14 936 26 223 5277587 175440447 = (8073757, 344722417) := by decide +kernel
private theorem skew14_4 : pluckerChunk 205 61 61 23 266 23 30 cML_skew14 rIL_skew14 936 26 197 8073757 344722417 = (10237191, 531908923) := by decide +kernel
private theorem skew14_5 : pluckerChunk 205 61 61 23 266 23 30 cML_skew14 rIL_skew14 936 26 171 10237191 531908923 = (11767889, 704097693) := by decide +kernel
private theorem skew14_6 : pluckerChunk 205 61 61 23 266 23 30 cML_skew14 rIL_skew14 936 26 145 11767889 704097693 = (12665851, 828386203) := by decide +kernel
private theorem skew14_7 : pluckerChunk 205 61 61 23 266 23 30 cML_skew14 rIL_skew14 936 26 119 12665851 828386203 = (12959637, 876560152) := by decide +kernel
private theorem skew14_8 : pluckerChunk 205 61 61 23 266 23 30 cML_skew14 rIL_skew14 936 26 93 12959637 876560152 = (12968582, 878252557) := by decide +kernel
private theorem skew14_9 : pluckerChunk 205 61 61 23 266 23 30 cML_skew14 rIL_skew14 936 26 67 12968582 878252557 = (12968582, 878252557) := by decide +kernel
private theorem skew14_10 : pluckerChunk 205 61 61 23 266 23 30 cML_skew14 rIL_skew14 936 26 41 12968582 878252557 = (12968582, 878252557) := by decide +kernel
private theorem skew14_11 : pluckerChunk 205 61 61 23 266 23 30 cML_skew14 rIL_skew14 936 26 15 12968582 878252557 = (12968582, 878252557) := by decide +kernel
private theorem skew14_12 : pluckerChunk 205 61 61 23 266 23 30 cML_skew14 rIL_skew14 936 15 0 12968582 878252557 = (12968582, 878252557) := by decide +kernel
private theorem skew14 : pluckerUGFast 205 61 61 23 266 23 = (12968582, 878252557) := by
  apply pluckerUGFast_of_chunk cMF_skew14 root_skew14 cm_skew14 rl_skew14
  rw [show 61 + 266 = 26 + 301 by decide, pluckerChunk_add, Nat.zero_add, skew14_0]
  rw [show 301 = 26 + 275 by decide, pluckerChunk_add, Nat.zero_add, skew14_1]
  rw [show 275 = 26 + 249 by decide, pluckerChunk_add, Nat.zero_add, skew14_2]
  rw [show 249 = 26 + 223 by decide, pluckerChunk_add, Nat.zero_add, skew14_3]
  rw [show 223 = 26 + 197 by decide, pluckerChunk_add, Nat.zero_add, skew14_4]
  rw [show 197 = 26 + 171 by decide, pluckerChunk_add, Nat.zero_add, skew14_5]
  rw [show 171 = 26 + 145 by decide, pluckerChunk_add, Nat.zero_add, skew14_6]
  rw [show 145 = 26 + 119 by decide, pluckerChunk_add, Nat.zero_add, skew14_7]
  rw [show 119 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, skew14_8]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, skew14_9]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, skew14_10]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, skew14_11]
  exact skew14_12
private theorem row14 : skewCheck 3696 3710 25000 23 ⟨150,205,61,61,23,37,189⟩ = true :=
  skewCheck_of_vals stats14 rank14 skew14 ug14 (by decide +kernel)

theorem win25_skewI : skewCheck win25.lo win25.hi 25000 win25.mI win25.skI = true := row12
theorem win25_skewT : skewCheck win25.lo win25.hi 25000 win25.mT win25.skT = true := row13
theorem win25_skewU : skewCheck win25.lo win25.hi 25000 win25.mU win25.skU = true := row14
theorem win25_ok : windowCheck win25 = true :=
  windowCheck_of_rows (W := win25) (by decide) (by decide) (by decide) row0 row0 row0 row0 row0 row0 row6 row7 row8 row9 row10 row11
end Koala7000.MiddleBanks
