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
private theorem row0 : rowCheck 3656 3675 1 ⟨182,247,80,80,38,3,52783⟩ = true :=
  rowCheck_of_vals stats0 rank0 ug0 (by decide +kernel)

private theorem stats6 : triStatsFast 319 99 99 49 = (689775, 126549275, 44326650) := by decide +kernel
private theorem rank6_0 : triRankChunk 235 99 99 49 70 250 0 = 752584 := by decide +kernel
private theorem rank6_1 : triRankChunk 235 99 99 49 70 180 752584 = 6575180 := by decide +kernel
private theorem rank6_2 : triRankChunk 235 99 99 49 70 110 6575180 = 22788770 := by decide +kernel
private theorem rank6_3 : triRankChunk 235 99 99 49 70 40 22788770 = 44996860 := by decide +kernel
private theorem rank6_4 : triRankChunk 235 99 99 49 40 0 44996860 = 47358870 := by decide +kernel
private theorem rank6 : triRankFastB 235 319 99 99 49 = 47358870 := by
  apply triRankFastB_of_chunk
  rw [show 319 + 1 = 70 + 250 by decide, triRankChunk_add, Nat.zero_add, rank6_0]
  rw [show 250 = 70 + 180 by decide, triRankChunk_add, Nat.zero_add, rank6_1]
  rw [show 180 = 70 + 110 by decide, triRankChunk_add, Nat.zero_add, rank6_2]
  rw [show 110 = 70 + 40 by decide, triRankChunk_add, Nat.zero_add, rank6_3]
  exact rank6_4
private def cML_ug6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1325, 1374, 1422, 1469, 1515, 1560, 1604, 1647, 1689, 1730, 1770, 1809, 1847, 1884, 1920, 1955, 1989, 2022, 2054, 2085, 2115, 2144, 2172, 2199, 2225, 2250, 2274, 2297, 2319, 2340, 2360, 2379, 2397, 2414, 2430, 2445, 2459, 2472, 2484, 2495, 2505, 2514, 2522, 2529, 2535, 2540, 2544, 2547, 2549]
private def rIL_ug6 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437, 1476, 1515, 1555, 1595, 1636, 1677, 1719, 1761, 1804, 1847, 1891, 1935, 1980, 2025, 2071, 2117, 2164, 2211, 2259, 2307, 2356, 2405, 2455, 2505]
private theorem cMF_ug6 : cFastB 99 99 49 418 99 99 = 2550 := by decide +kernel
private theorem root_ug6 : Nat.sqrt 2550 = 50 := by decide +kernel
private theorem cm_ug6 : buildCMid 99 99 49 418 (nmin (319 + 1) 99) 0 = cML_ug6 := by decide +kernel
private theorem rl_ug6 : buildRInf 5 2550 200 1 = rIL_ug6 := by decide +kernel
private theorem ug6_0 : pluckerChunk 319 99 99 49 418 5 50 cML_ug6 rIL_ug6 2550 26 491 0 0 = (523663, 4096630) := by decide +kernel
private theorem ug6_1 : pluckerChunk 319 99 99 49 418 5 50 cML_ug6 rIL_ug6 2550 26 465 523663 4096630 = (3710691, 37135824) := by decide +kernel
private theorem ug6_2 : pluckerChunk 319 99 99 49 418 5 50 cML_ug6 rIL_ug6 2550 26 439 3710691 37135824 = (11681189, 142757480) := by decide +kernel
private theorem ug6_3 : pluckerChunk 319 99 99 49 418 5 50 cML_ug6 rIL_ug6 2550 26 413 11681189 142757480 = (26011121, 377871584) := by decide +kernel
private theorem ug6_4 : pluckerChunk 319 99 99 49 418 5 50 cML_ug6 rIL_ug6 2550 26 387 26011121 377871584 = (42224786, 802121430) := by decide +kernel
private theorem ug6_5 : pluckerChunk 319 99 99 49 418 5 50 cML_ug6 rIL_ug6 2550 26 361 42224786 802121430 = (57220576, 1464175918) := by decide +kernel
private theorem ug6_6 : pluckerChunk 319 99 99 49 418 5 50 cML_ug6 rIL_ug6 2550 26 335 57220576 1464175918 = (70658861, 2369107239) := by decide +kernel
private theorem ug6_7 : pluckerChunk 319 99 99 49 418 5 50 cML_ug6 rIL_ug6 2550 26 309 70658861 2369107239 = (82391490, 3459513384) := by decide +kernel
private theorem ug6_8 : pluckerChunk 319 99 99 49 418 5 50 cML_ug6 rIL_ug6 2550 26 283 82391490 3459513384 = (92400320, 4648909449) := by decide +kernel
private theorem ug6_9 : pluckerChunk 319 99 99 49 418 5 50 cML_ug6 rIL_ug6 2550 26 257 92400320 4648909449 = (100685350, 5847657974) := by decide +kernel
private theorem ug6_10 : pluckerChunk 319 99 99 49 418 5 50 cML_ug6 rIL_ug6 2550 26 231 100685350 5847657974 = (107246580, 6966121359) := by decide +kernel
private theorem ug6_11 : pluckerChunk 319 99 99 49 418 5 50 cML_ug6 rIL_ug6 2550 26 205 107246580 6966121359 = (112084010, 7914662004) := by decide +kernel
private theorem ug6_12 : pluckerChunk 319 99 99 49 418 5 50 cML_ug6 rIL_ug6 2550 26 179 112084010 7914662004 = (115213531, 8607385782) := by decide +kernel
private theorem ug6_13 : pluckerChunk 319 99 99 49 418 5 50 cML_ug6 rIL_ug6 2550 26 153 115213531 8607385782 = (116814910, 9001907237) := by decide +kernel
private theorem ug6_14 : pluckerChunk 319 99 99 49 418 5 50 cML_ug6 rIL_ug6 2550 26 127 116814910 9001907237 = (117309846, 9136470736) := by decide +kernel
private theorem ug6_15 : pluckerChunk 319 99 99 49 418 5 50 cML_ug6 rIL_ug6 2550 26 101 117309846 9136470736 = (117336740, 9144476460) := by decide +kernel
private theorem ug6_16 : pluckerChunk 319 99 99 49 418 5 50 cML_ug6 rIL_ug6 2550 26 75 117336740 9144476460 = (117336740, 9144476460) := by decide +kernel
private theorem ug6_17 : pluckerChunk 319 99 99 49 418 5 50 cML_ug6 rIL_ug6 2550 26 49 117336740 9144476460 = (117336740, 9144476460) := by decide +kernel
private theorem ug6_18 : pluckerChunk 319 99 99 49 418 5 50 cML_ug6 rIL_ug6 2550 26 23 117336740 9144476460 = (117336740, 9144476460) := by decide +kernel
private theorem ug6_19 : pluckerChunk 319 99 99 49 418 5 50 cML_ug6 rIL_ug6 2550 23 0 117336740 9144476460 = (117336740, 9144476460) := by decide +kernel
private theorem ug6 : pluckerUGFast 319 99 99 49 418 5 = (117336740, 9144476460) := by
  apply pluckerUGFast_of_chunk cMF_ug6 root_ug6 cm_ug6 rl_ug6
  rw [show 99 + 418 = 26 + 491 by decide, pluckerChunk_add, Nat.zero_add, ug6_0]
  rw [show 491 = 26 + 465 by decide, pluckerChunk_add, Nat.zero_add, ug6_1]
  rw [show 465 = 26 + 439 by decide, pluckerChunk_add, Nat.zero_add, ug6_2]
  rw [show 439 = 26 + 413 by decide, pluckerChunk_add, Nat.zero_add, ug6_3]
  rw [show 413 = 26 + 387 by decide, pluckerChunk_add, Nat.zero_add, ug6_4]
  rw [show 387 = 26 + 361 by decide, pluckerChunk_add, Nat.zero_add, ug6_5]
  rw [show 361 = 26 + 335 by decide, pluckerChunk_add, Nat.zero_add, ug6_6]
  rw [show 335 = 26 + 309 by decide, pluckerChunk_add, Nat.zero_add, ug6_7]
  rw [show 309 = 26 + 283 by decide, pluckerChunk_add, Nat.zero_add, ug6_8]
  rw [show 283 = 26 + 257 by decide, pluckerChunk_add, Nat.zero_add, ug6_9]
  rw [show 257 = 26 + 231 by decide, pluckerChunk_add, Nat.zero_add, ug6_10]
  rw [show 231 = 26 + 205 by decide, pluckerChunk_add, Nat.zero_add, ug6_11]
  rw [show 205 = 26 + 179 by decide, pluckerChunk_add, Nat.zero_add, ug6_12]
  rw [show 179 = 26 + 153 by decide, pluckerChunk_add, Nat.zero_add, ug6_13]
  rw [show 153 = 26 + 127 by decide, pluckerChunk_add, Nat.zero_add, ug6_14]
  rw [show 127 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, ug6_15]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, ug6_16]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, ug6_17]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, ug6_18]
  exact ug6_19
private theorem row6 : rowCheck 3656 3675 1 ⟨235,319,99,99,49,5,9287⟩ = true :=
  rowCheck_of_vals stats6 rank6 ug6 (by decide +kernel)

private theorem stats7 : triStatsFast 386 124 124 60 = (1288625, 287339585, 103637170) := by decide +kernel
private theorem rank7_0 : triRankChunk 285 124 124 60 70 317 0 = 1087372 := by decide +kernel
private theorem rank7_1 : triRankChunk 285 124 124 60 70 247 1087372 = 8679607 := by decide +kernel
private theorem rank7_2 : triRankChunk 285 124 124 60 70 177 8679607 = 29886215 := by decide +kernel
private theorem rank7_3 : triRankChunk 285 124 124 60 70 107 29886215 = 69547309 := by decide +kernel
private theorem rank7_4 : triRankChunk 285 124 124 60 70 37 69547309 = 104533893 := by decide +kernel
private theorem rank7_5 : triRankChunk 285 124 124 60 37 0 104533893 = 106891755 := by decide +kernel
private theorem rank7 : triRankFastB 285 386 124 124 60 = 106891755 := by
  apply triRankFastB_of_chunk
  rw [show 386 + 1 = 70 + 317 by decide, triRankChunk_add, Nat.zero_add, rank7_0]
  rw [show 317 = 70 + 247 by decide, triRankChunk_add, Nat.zero_add, rank7_1]
  rw [show 247 = 70 + 177 by decide, triRankChunk_add, Nat.zero_add, rank7_2]
  rw [show 177 = 70 + 107 by decide, triRankChunk_add, Nat.zero_add, rank7_3]
  rw [show 107 = 70 + 37 by decide, triRankChunk_add, Nat.zero_add, rank7_4]
  exact rank7_5
private def cML_ug7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1952, 2013, 2074, 2135, 2195, 2254, 2312, 2369, 2425, 2480, 2534, 2587, 2639, 2690, 2740, 2789, 2837, 2884, 2930, 2975, 3019, 3062, 3104, 3145, 3185, 3224, 3262, 3299, 3335, 3370, 3404, 3437, 3469, 3500, 3530, 3559, 3587, 3614, 3640, 3665, 3689, 3712, 3734, 3755, 3775, 3794, 3812, 3829, 3845, 3860, 3874, 3887, 3899, 3910, 3920, 3929, 3937, 3944, 3950, 3955, 3959, 3962, 3964]
private def rIL_ug7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306, 327, 349, 371, 394, 417, 441, 465, 490, 515, 541, 567, 594, 621, 649, 677, 706, 735, 765, 795, 826, 857, 889, 921, 954, 987, 1021, 1055, 1090, 1125, 1161, 1197, 1234, 1271, 1309, 1347, 1386, 1425, 1465, 1505, 1546, 1587, 1629, 1671, 1714, 1757, 1801, 1845, 1890, 1935, 1981, 2027, 2074, 2121, 2169, 2217, 2266, 2315, 2365, 2415, 2466, 2517, 2569, 2621, 2674, 2727, 2781, 2835, 2890, 2945, 3001, 3057, 3114, 3171, 3229, 3287, 3346, 3405, 3465, 3525, 3586, 3647, 3709, 3771, 3834, 3897, 3961]
private theorem cMF_ug7 : cFastB 124 124 60 510 124 124 = 3965 := by decide +kernel
private theorem root_ug7 : Nat.sqrt 3965 = 62 := by decide +kernel
private theorem cm_ug7 : buildCMid 124 124 60 510 (nmin (386 + 1) 124) 0 = cML_ug7 := by decide +kernel
private theorem rl_ug7 : buildRInf 9 3965 200 1 = rIL_ug7 := by decide +kernel
private theorem ug7_0 : pluckerChunk 386 124 124 60 510 9 62 cML_ug7 rIL_ug7 3965 26 608 0 0 = (632590, 7478120) := by decide +kernel
private theorem ug7_1 : pluckerChunk 386 124 124 60 510 9 62 cML_ug7 rIL_ug7 3965 26 582 632590 7478120 = (4514130, 63202353) := by decide +kernel
private theorem ug7_2 : pluckerChunk 386 124 124 60 510 9 62 cML_ug7 rIL_ug7 3965 26 556 4514130 63202353 = (14318369, 232026829) := by decide +kernel
private theorem ug7_3 : pluckerChunk 386 124 124 60 510 9 62 cML_ug7 rIL_ug7 3965 26 530 14318369 232026829 = (32300161, 595278033) := by decide +kernel
private theorem ug7_4 : pluckerChunk 386 124 124 60 510 9 62 cML_ug7 rIL_ug7 3965 26 504 32300161 595278033 = (60006866, 1246385908) := by decide +kernel
private theorem ug7_5 : pluckerChunk 386 124 124 60 510 9 62 cML_ug7 rIL_ug7 3965 26 478 60006866 1246385908 = (90021308, 2272644133) := by decide +kernel
private theorem ug7_6 : pluckerChunk 386 124 124 60 510 9 62 cML_ug7 rIL_ug7 3965 26 452 90021308 2272644133 = (118135013, 3742283700) := by decide +kernel
private theorem ug7_7 : pluckerChunk 386 124 124 60 510 9 62 cML_ug7 rIL_ug7 3965 26 426 118135013 3742283700 = (143902931, 5667744636) := by decide +kernel
private theorem ug7_8 : pluckerChunk 386 124 124 60 510 9 62 cML_ug7 rIL_ug7 3965 26 400 143902931 5667744636 = (167069660, 7979556667) := by decide +kernel
private theorem ug7_9 : pluckerChunk 386 124 124 60 510 9 62 cML_ug7 rIL_ug7 3965 26 374 167069660 7979556667 = (187558375, 10554939607) := by decide +kernel
private theorem ug7_10 : pluckerChunk 386 124 124 60 510 9 62 cML_ug7 rIL_ug7 3965 26 348 187558375 10554939607 = (205366750, 13254936387) := by decide +kernel
private theorem ug7_11 : pluckerChunk 386 124 124 60 510 9 62 cML_ug7 rIL_ug7 3965 26 322 205366750 13254936387 = (220494785, 15940169327) := by decide +kernel
private theorem ug7_12 : pluckerChunk 386 124 124 60 510 9 62 cML_ug7 rIL_ug7 3965 26 296 220494785 15940169327 = (232942480, 18471260747) := by decide +kernel
private theorem ug7_13 : pluckerChunk 386 124 124 60 510 9 62 cML_ug7 rIL_ug7 3965 26 270 232942480 18471260747 = (242709835, 20708832967) := by decide +kernel
private theorem ug7_14 : pluckerChunk 386 124 124 60 510 9 62 cML_ug7 rIL_ug7 3965 26 244 242709835 20708832967 = (249798630, 22513987001) := by decide +kernel
private theorem ug7_15 : pluckerChunk 386 124 124 60 510 9 62 cML_ug7 rIL_ug7 3965 26 218 249798630 22513987001 = (254316650, 23778947075) := by decide +kernel
private theorem ug7_16 : pluckerChunk 386 124 124 60 510 9 62 cML_ug7 rIL_ug7 3965 26 192 254316650 23778947075 = (256650514, 24491921750) := by decide +kernel
private theorem ug7_17 : pluckerChunk 386 124 124 60 510 9 62 cML_ug7 rIL_ug7 3965 26 166 256650514 24491921750 = (257424170, 24748911997) := by decide +kernel
private theorem ug7_18 : pluckerChunk 386 124 124 60 510 9 62 cML_ug7 rIL_ug7 3965 26 140 257424170 24748911997 = (257484710, 24770670824) := by decide +kernel
private theorem ug7_19 : pluckerChunk 386 124 124 60 510 9 62 cML_ug7 rIL_ug7 3965 26 114 257484710 24770670824 = (257484710, 24770670824) := by decide +kernel
private theorem ug7_20 : pluckerChunk 386 124 124 60 510 9 62 cML_ug7 rIL_ug7 3965 26 88 257484710 24770670824 = (257484710, 24770670824) := by decide +kernel
private theorem ug7_21 : pluckerChunk 386 124 124 60 510 9 62 cML_ug7 rIL_ug7 3965 26 62 257484710 24770670824 = (257484710, 24770670824) := by decide +kernel
private theorem ug7_22 : pluckerChunk 386 124 124 60 510 9 62 cML_ug7 rIL_ug7 3965 26 36 257484710 24770670824 = (257484710, 24770670824) := by decide +kernel
private theorem ug7_23 : pluckerChunk 386 124 124 60 510 9 62 cML_ug7 rIL_ug7 3965 26 10 257484710 24770670824 = (257484710, 24770670824) := by decide +kernel
private theorem ug7_24 : pluckerChunk 386 124 124 60 510 9 62 cML_ug7 rIL_ug7 3965 10 0 257484710 24770670824 = (257484710, 24770670824) := by decide +kernel
private theorem ug7 : pluckerUGFast 386 124 124 60 510 9 = (257484710, 24770670824) := by
  apply pluckerUGFast_of_chunk cMF_ug7 root_ug7 cm_ug7 rl_ug7
  rw [show 124 + 510 = 26 + 608 by decide, pluckerChunk_add, Nat.zero_add, ug7_0]
  rw [show 608 = 26 + 582 by decide, pluckerChunk_add, Nat.zero_add, ug7_1]
  rw [show 582 = 26 + 556 by decide, pluckerChunk_add, Nat.zero_add, ug7_2]
  rw [show 556 = 26 + 530 by decide, pluckerChunk_add, Nat.zero_add, ug7_3]
  rw [show 530 = 26 + 504 by decide, pluckerChunk_add, Nat.zero_add, ug7_4]
  rw [show 504 = 26 + 478 by decide, pluckerChunk_add, Nat.zero_add, ug7_5]
  rw [show 478 = 26 + 452 by decide, pluckerChunk_add, Nat.zero_add, ug7_6]
  rw [show 452 = 26 + 426 by decide, pluckerChunk_add, Nat.zero_add, ug7_7]
  rw [show 426 = 26 + 400 by decide, pluckerChunk_add, Nat.zero_add, ug7_8]
  rw [show 400 = 26 + 374 by decide, pluckerChunk_add, Nat.zero_add, ug7_9]
  rw [show 374 = 26 + 348 by decide, pluckerChunk_add, Nat.zero_add, ug7_10]
  rw [show 348 = 26 + 322 by decide, pluckerChunk_add, Nat.zero_add, ug7_11]
  rw [show 322 = 26 + 296 by decide, pluckerChunk_add, Nat.zero_add, ug7_12]
  rw [show 296 = 26 + 270 by decide, pluckerChunk_add, Nat.zero_add, ug7_13]
  rw [show 270 = 26 + 244 by decide, pluckerChunk_add, Nat.zero_add, ug7_14]
  rw [show 244 = 26 + 218 by decide, pluckerChunk_add, Nat.zero_add, ug7_15]
  rw [show 218 = 26 + 192 by decide, pluckerChunk_add, Nat.zero_add, ug7_16]
  rw [show 192 = 26 + 166 by decide, pluckerChunk_add, Nat.zero_add, ug7_17]
  rw [show 166 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, ug7_18]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, ug7_19]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, ug7_20]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, ug7_21]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, ug7_22]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, ug7_23]
  exact ug7_24
private theorem row7 : rowCheck 3656 3675 1 ⟨285,386,124,124,60,9,138069⟩ = true :=
  rowCheck_of_vals stats7 rank7 ug7 (by decide +kernel)

private theorem stats8 : triStatsFast 492 159 158 73 = (2661779, 757091288, 273832845) := by decide +kernel
private theorem rank8_0 : triRankChunk 362 159 158 73 70 423 0 = 1397428 := by decide +kernel
private theorem rank8_1 : triRankChunk 362 159 158 73 70 353 1397428 = 10729622 := by decide +kernel
private theorem rank8_2 : triRankChunk 362 159 158 73 70 283 10729622 = 37081948 := by decide +kernel
private theorem rank8_3 : triRankChunk 362 159 158 73 70 213 37081948 = 89286401 := by decide +kernel
private theorem rank8_4 : triRankChunk 362 159 158 73 70 143 89286401 = 172248227 := by decide +kernel
private theorem rank8_5 : triRankChunk 362 159 158 73 70 73 172248227 = 257839222 := by decide +kernel
private theorem rank8_6 : triRankChunk 362 159 158 73 70 3 257839222 = 278633317 := by decide +kernel
private theorem rank8_7 : triRankChunk 362 159 158 73 3 0 278633317 = 278636922 := by decide +kernel
private theorem rank8 : triRankFastB 362 492 159 158 73 = 278636922 := by
  apply triRankFastB_of_chunk
  rw [show 492 + 1 = 70 + 423 by decide, triRankChunk_add, Nat.zero_add, rank8_0]
  rw [show 423 = 70 + 353 by decide, triRankChunk_add, Nat.zero_add, rank8_1]
  rw [show 353 = 70 + 283 by decide, triRankChunk_add, Nat.zero_add, rank8_2]
  rw [show 283 = 70 + 213 by decide, triRankChunk_add, Nat.zero_add, rank8_3]
  rw [show 213 = 70 + 143 by decide, triRankChunk_add, Nat.zero_add, rank8_4]
  rw [show 143 = 70 + 73 by decide, triRankChunk_add, Nat.zero_add, rank8_5]
  rw [show 73 = 70 + 3 by decide, triRankChunk_add, Nat.zero_add, rank8_6]
  exact rank8_7
private def cML_ug8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2080, 2145, 2211, 2278, 2346, 2415, 2485, 2556, 2628, 2701, 2775, 2849, 2923, 2997, 3071, 3145, 3219, 3293, 3367, 3441, 3515, 3589, 3663, 3737, 3810, 3882, 3953, 4023, 4092, 4160, 4227, 4293, 4358, 4422, 4485, 4547, 4608, 4668, 4727, 4785, 4842, 4898, 4953, 5007, 5060, 5112, 5163, 5213, 5262, 5310, 5357, 5403, 5448, 5492, 5535, 5577, 5618, 5658, 5697, 5735, 5772, 5808, 5843, 5877, 5910, 5942, 5973, 6003, 6032, 6060, 6087, 6113, 6138, 6162, 6185, 6207, 6228, 6248, 6267, 6285, 6302, 6318, 6333, 6347, 6360, 6372, 6383, 6393, 6402, 6410, 6417, 6423, 6428, 6432, 6435]
private def rIL_ug8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526, 555, 585, 615, 646, 677, 709, 741, 774, 807, 841, 875, 910, 945, 981, 1017, 1054, 1091, 1129, 1167, 1206, 1245, 1285, 1325, 1366, 1407, 1449, 1491, 1534, 1577, 1621, 1665, 1710, 1755, 1801, 1847, 1894, 1941, 1989, 2037, 2086, 2135, 2185, 2235, 2286, 2337, 2389, 2441, 2494, 2547, 2601, 2655, 2710, 2765, 2821, 2877, 2934, 2991, 3049, 3107, 3166, 3225, 3285, 3345, 3406, 3467, 3529, 3591, 3654, 3717, 3781, 3845, 3910, 3975, 4041, 4107, 4174, 4241, 4309, 4377, 4446, 4515, 4585, 4655, 4726, 4797, 4869, 4941, 5014, 5087, 5161, 5235, 5310, 5385, 5461, 5537, 5614, 5691, 5769, 5847, 5926, 6005, 6085, 6165, 6246, 6327, 6409]
private theorem cMF_ug8 : cFastB 159 158 73 651 158 159 = 6437 := by decide +kernel
private theorem root_ug8 : Nat.sqrt 6437 = 80 := by decide +kernel
private theorem cm_ug8 : buildCMid 159 158 73 651 (nmin (492 + 1) 158) 0 = cML_ug8 := by decide +kernel
private theorem rl_ug8 : buildRInf 14 6437 200 1 = rIL_ug8 := by decide +kernel
private theorem ug8_0 : pluckerChunk 492 159 158 73 651 14 80 cML_ug8 rIL_ug8 6437 26 784 0 0 = (807219, 13577241) := by decide +kernel
private theorem ug8_1 : pluckerChunk 492 159 158 73 651 14 80 cML_ug8 rIL_ug8 6437 26 758 807219 13577241 = (5802183, 110206923) := by decide +kernel
private theorem ug8_2 : pluckerChunk 492 159 158 73 651 14 80 cML_ug8 rIL_ug8 6437 26 732 5802183 110206923 = (18546229, 392964385) := by decide +kernel
private theorem ug8_3 : pluckerChunk 492 159 158 73 651 14 80 cML_ug8 rIL_ug8 6437 26 706 18546229 392964385 = (42181799, 986995309) := by decide +kernel
private theorem ug8_4 : pluckerChunk 492 159 158 73 651 14 80 cML_ug8 rIL_ug8 6437 26 680 42181799 986995309 = (79432441, 2035444773) := by decide +kernel
private theorem ug8_5 : pluckerChunk 492 159 158 73 651 14 80 cML_ug8 rIL_ug8 6437 26 654 79432441 2035444773 = (132573658, 3695352146) := by decide +kernel
private theorem ug8_6 : pluckerChunk 492 159 158 73 651 14 80 cML_ug8 rIL_ug8 6437 26 628 132573658 3695352146 = (195270166, 6118085128) := by decide +kernel
private theorem ug8_7 : pluckerChunk 492 159 158 73 651 14 80 cML_ug8 rIL_ug8 6437 26 602 195270166 6118085128 = (255333085, 9419869811) := by decide +kernel
private theorem ug8_8 : pluckerChunk 492 159 158 73 651 14 80 cML_ug8 rIL_ug8 6437 26 576 255333085 9419869811 = (311967347, 13675354554) := by decide +kernel
private theorem ug8_9 : pluckerChunk 492 159 158 73 651 14 80 cML_ug8 rIL_ug8 6437 26 550 311967347 13675354554 = (364681904, 18857278253) := by decide +kernel
private theorem ug8_10 : pluckerChunk 492 159 158 73 651 14 80 cML_ug8 rIL_ug8 6437 26 524 364681904 18857278253 = (413167833, 24841901075) := by decide +kernel
private theorem ug8_11 : pluckerChunk 492 159 158 73 651 14 80 cML_ug8 rIL_ug8 6437 26 498 413167833 24841901075 = (457308410, 31434216753) := by decide +kernel
private theorem ug8_12 : pluckerChunk 492 159 158 73 651 14 80 cML_ug8 rIL_ug8 6437 26 472 457308410 31434216753 = (497097575, 38409343119) := by decide +kernel
private theorem ug8_13 : pluckerChunk 492 159 158 73 651 14 80 cML_ug8 rIL_ug8 6437 26 446 497097575 38409343119 = (532535328, 45541006749) := by decide +kernel
private theorem ug8_14 : pluckerChunk 492 159 158 73 651 14 80 cML_ug8 rIL_ug8 6437 26 420 532535328 45541006749 = (563621669, 52602934219) := by decide +kernel
private theorem ug8_15 : pluckerChunk 492 159 158 73 651 14 80 cML_ug8 rIL_ug8 6437 26 394 563621669 52602934219 = (590356598, 59368852105) := by decide +kernel
private theorem ug8_16 : pluckerChunk 492 159 158 73 651 14 80 cML_ug8 rIL_ug8 6437 26 368 590356598 59368852105 = (612740115, 65612486983) := by decide +kernel
private theorem ug8_17 : pluckerChunk 492 159 158 73 651 14 80 cML_ug8 rIL_ug8 6437 26 342 612740115 65612486983 = (630772220, 71107565429) := by decide +kernel
private theorem ug8_18 : pluckerChunk 492 159 158 73 651 14 80 cML_ug8 rIL_ug8 6437 26 316 630772220 71107565429 = (644457009, 75629225357) := by decide +kernel
private theorem ug8_19 : pluckerChunk 492 159 158 73 651 14 80 cML_ug8 rIL_ug8 6437 26 290 644457009 75629225357 = (653952924, 79009606877) := by decide +kernel
private theorem ug8_20 : pluckerChunk 492 159 158 73 651 14 80 cML_ug8 rIL_ug8 6437 26 264 653952924 79009606877 = (659755344, 81224675242) := by decide +kernel
private theorem ug8_21 : pluckerChunk 492 159 158 73 651 14 80 cML_ug8 rIL_ug8 6437 26 238 659755344 81224675242 = (662602461, 82387572337) := by decide +kernel
private theorem ug8_22 : pluckerChunk 492 159 158 73 651 14 80 cML_ug8 rIL_ug8 6437 26 212 662602461 82387572337 = (663460955, 82762836653) := by decide +kernel
private theorem ug8_23 : pluckerChunk 492 159 158 73 651 14 80 cML_ug8 rIL_ug8 6437 26 186 663460955 82762836653 = (663509199, 82785347142) := by decide +kernel
private theorem ug8_24 : pluckerChunk 492 159 158 73 651 14 80 cML_ug8 rIL_ug8 6437 26 160 663509199 82785347142 = (663509199, 82785347142) := by decide +kernel
private theorem ug8_25 : pluckerChunk 492 159 158 73 651 14 80 cML_ug8 rIL_ug8 6437 26 134 663509199 82785347142 = (663509199, 82785347142) := by decide +kernel
private theorem ug8_26 : pluckerChunk 492 159 158 73 651 14 80 cML_ug8 rIL_ug8 6437 26 108 663509199 82785347142 = (663509199, 82785347142) := by decide +kernel
private theorem ug8_27 : pluckerChunk 492 159 158 73 651 14 80 cML_ug8 rIL_ug8 6437 26 82 663509199 82785347142 = (663509199, 82785347142) := by decide +kernel
private theorem ug8_28 : pluckerChunk 492 159 158 73 651 14 80 cML_ug8 rIL_ug8 6437 26 56 663509199 82785347142 = (663509199, 82785347142) := by decide +kernel
private theorem ug8_29 : pluckerChunk 492 159 158 73 651 14 80 cML_ug8 rIL_ug8 6437 26 30 663509199 82785347142 = (663509199, 82785347142) := by decide +kernel
private theorem ug8_30 : pluckerChunk 492 159 158 73 651 14 80 cML_ug8 rIL_ug8 6437 26 4 663509199 82785347142 = (663509199, 82785347142) := by decide +kernel
private theorem ug8_31 : pluckerChunk 492 159 158 73 651 14 80 cML_ug8 rIL_ug8 6437 4 0 663509199 82785347142 = (663509199, 82785347142) := by decide +kernel
private theorem ug8 : pluckerUGFast 492 159 158 73 651 14 = (663509199, 82785347142) := by
  apply pluckerUGFast_of_chunk cMF_ug8 root_ug8 cm_ug8 rl_ug8
  rw [show 159 + 651 = 26 + 784 by decide, pluckerChunk_add, Nat.zero_add, ug8_0]
  rw [show 784 = 26 + 758 by decide, pluckerChunk_add, Nat.zero_add, ug8_1]
  rw [show 758 = 26 + 732 by decide, pluckerChunk_add, Nat.zero_add, ug8_2]
  rw [show 732 = 26 + 706 by decide, pluckerChunk_add, Nat.zero_add, ug8_3]
  rw [show 706 = 26 + 680 by decide, pluckerChunk_add, Nat.zero_add, ug8_4]
  rw [show 680 = 26 + 654 by decide, pluckerChunk_add, Nat.zero_add, ug8_5]
  rw [show 654 = 26 + 628 by decide, pluckerChunk_add, Nat.zero_add, ug8_6]
  rw [show 628 = 26 + 602 by decide, pluckerChunk_add, Nat.zero_add, ug8_7]
  rw [show 602 = 26 + 576 by decide, pluckerChunk_add, Nat.zero_add, ug8_8]
  rw [show 576 = 26 + 550 by decide, pluckerChunk_add, Nat.zero_add, ug8_9]
  rw [show 550 = 26 + 524 by decide, pluckerChunk_add, Nat.zero_add, ug8_10]
  rw [show 524 = 26 + 498 by decide, pluckerChunk_add, Nat.zero_add, ug8_11]
  rw [show 498 = 26 + 472 by decide, pluckerChunk_add, Nat.zero_add, ug8_12]
  rw [show 472 = 26 + 446 by decide, pluckerChunk_add, Nat.zero_add, ug8_13]
  rw [show 446 = 26 + 420 by decide, pluckerChunk_add, Nat.zero_add, ug8_14]
  rw [show 420 = 26 + 394 by decide, pluckerChunk_add, Nat.zero_add, ug8_15]
  rw [show 394 = 26 + 368 by decide, pluckerChunk_add, Nat.zero_add, ug8_16]
  rw [show 368 = 26 + 342 by decide, pluckerChunk_add, Nat.zero_add, ug8_17]
  rw [show 342 = 26 + 316 by decide, pluckerChunk_add, Nat.zero_add, ug8_18]
  rw [show 316 = 26 + 290 by decide, pluckerChunk_add, Nat.zero_add, ug8_19]
  rw [show 290 = 26 + 264 by decide, pluckerChunk_add, Nat.zero_add, ug8_20]
  rw [show 264 = 26 + 238 by decide, pluckerChunk_add, Nat.zero_add, ug8_21]
  rw [show 238 = 26 + 212 by decide, pluckerChunk_add, Nat.zero_add, ug8_22]
  rw [show 212 = 26 + 186 by decide, pluckerChunk_add, Nat.zero_add, ug8_23]
  rw [show 186 = 26 + 160 by decide, pluckerChunk_add, Nat.zero_add, ug8_24]
  rw [show 160 = 26 + 134 by decide, pluckerChunk_add, Nat.zero_add, ug8_25]
  rw [show 134 = 26 + 108 by decide, pluckerChunk_add, Nat.zero_add, ug8_26]
  rw [show 108 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, ug8_27]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, ug8_28]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, ug8_29]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, ug8_30]
  exact ug8_31
private theorem row8 : rowCheck 3656 3675 1 ⟨362,492,159,158,73,14,1218332⟩ = true :=
  rowCheck_of_vals stats8 rank8 ug8 (by decide +kernel)

private theorem stats9 : triStatsFast 361 116 116 57 = (1057920, 220624750, 79608364) := by decide +kernel
private theorem rank9_0 : triRankChunk 265 116 116 57 70 292 0 = 954198 := by decide +kernel
private theorem rank9_1 : triRankChunk 265 116 116 57 70 222 954198 = 7908379 := by decide +kernel
private theorem rank9_2 : triRankChunk 265 116 116 57 70 152 7908379 = 27457489 := by decide +kernel
private theorem rank9_3 : triRankChunk 265 116 116 57 70 82 27457489 = 62384378 := by decide +kernel
private theorem rank9_4 : triRankChunk 265 116 116 57 70 12 62384378 = 80876286 := by decide +kernel
private theorem rank9_5 : triRankChunk 265 116 116 57 12 0 80876286 = 80969743 := by decide +kernel
private theorem rank9 : triRankFastB 265 361 116 116 57 = 80969743 := by
  apply triRankFastB_of_chunk
  rw [show 361 + 1 = 70 + 292 by decide, triRankChunk_add, Nat.zero_add, rank9_0]
  rw [show 292 = 70 + 222 by decide, triRankChunk_add, Nat.zero_add, rank9_1]
  rw [show 222 = 70 + 152 by decide, triRankChunk_add, Nat.zero_add, rank9_2]
  rw [show 152 = 70 + 82 by decide, triRankChunk_add, Nat.zero_add, rank9_3]
  rw [show 82 = 70 + 12 by decide, triRankChunk_add, Nat.zero_add, rank9_4]
  exact rank9_5
private def cML_ug9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1769, 1827, 1884, 1940, 1995, 2049, 2102, 2154, 2205, 2255, 2304, 2352, 2399, 2445, 2490, 2534, 2577, 2619, 2660, 2700, 2739, 2777, 2814, 2850, 2885, 2919, 2952, 2984, 3015, 3045, 3074, 3102, 3129, 3155, 3180, 3204, 3227, 3249, 3270, 3290, 3309, 3327, 3344, 3360, 3375, 3389, 3402, 3414, 3425, 3435, 3444, 3452, 3459, 3465, 3470, 3474, 3477, 3479]
private def rIL_ug9 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266, 1302, 1339, 1376, 1414, 1452, 1491, 1530, 1570, 1610, 1651, 1692, 1734, 1776, 1819, 1862, 1906, 1950, 1995, 2040, 2086, 2132, 2179, 2226, 2274, 2322, 2371, 2420, 2470, 2520, 2571, 2622, 2674, 2726, 2779, 2832, 2886, 2940, 2995, 3050, 3106, 3162, 3219, 3276, 3334, 3392, 3451]
private theorem cMF_ug9 : cFastB 116 116 57 477 116 116 = 3480 := by decide +kernel
private theorem root_ug9 : Nat.sqrt 3480 = 58 := by decide +kernel
private theorem cm_ug9 : buildCMid 116 116 57 477 (nmin (361 + 1) 116) 0 = cML_ug9 := by decide +kernel
private theorem rl_ug9 : buildRInf 4 3480 200 1 = rIL_ug9 := by decide +kernel
private theorem ug9_0 : pluckerChunk 361 116 116 57 477 4 58 cML_ug9 rIL_ug9 3480 26 567 0 0 = (598010, 4079550) := by decide +kernel
private theorem ug9_1 : pluckerChunk 361 116 116 57 477 4 58 cML_ug9 rIL_ug9 3480 26 541 598010 4079550 = (4259070, 38343903) := by decide +kernel
private theorem ug9_2 : pluckerChunk 361 116 116 57 477 4 58 cML_ug9 rIL_ug9 3480 26 515 4259070 38343903 = (13481169, 151114764) := by decide +kernel
private theorem ug9_3 : pluckerChunk 361 116 116 57 477 4 58 cML_ug9 rIL_ug9 3480 26 489 13481169 151114764 = (30343401, 407757408) := by decide +kernel
private theorem ug9_4 : pluckerChunk 361 116 116 57 477 4 58 cML_ug9 rIL_ug9 3480 26 463 30343401 407757408 = (54991397, 885484547) := by decide +kernel
private theorem ug9_5 : pluckerChunk 361 116 116 57 477 4 58 cML_ug9 rIL_ug9 3480 26 437 54991397 885484547 = (79687929, 1658321985) := by decide +kernel
private theorem ug9_6 : pluckerChunk 361 116 116 57 477 4 58 cML_ug9 rIL_ug9 3480 26 411 79687929 1658321985 = (102745685, 2788263984) := by decide +kernel
private theorem ug9_7 : pluckerChunk 361 116 116 57 477 4 58 cML_ug9 rIL_ug9 3480 26 385 102745685 2788263984 = (123737032, 4289320565) := by decide +kernel
private theorem ug9_8 : pluckerChunk 361 116 116 57 477 4 58 cML_ug9 rIL_ug9 3480 26 359 123737032 4289320565 = (142430438, 6097648463) := by decide +kernel
private theorem ug9_9 : pluckerChunk 361 116 116 57 477 4 58 cML_ug9 rIL_ug9 3480 26 333 142430438 6097648463 = (158772478, 8101588453) := by decide +kernel
private theorem ug9_10 : pluckerChunk 361 116 116 57 477 4 58 cML_ug9 rIL_ug9 3480 26 307 158772478 8101588453 = (172762038, 10178996123) := by decide +kernel
private theorem ug9_11 : pluckerChunk 361 116 116 57 477 4 58 cML_ug9 rIL_ug9 3480 26 281 172762038 10178996123 = (184399118, 12207542513) := by decide +kernel
private theorem ug9_12 : pluckerChunk 361 116 116 57 477 4 58 cML_ug9 rIL_ug9 3480 26 255 184399118 12207542513 = (193683718, 14064898663) := by decide +kernel
private theorem ug9_13 : pluckerChunk 361 116 116 57 477 4 58 cML_ug9 rIL_ug9 3480 26 229 193683718 14064898663 = (200615987, 15628771373) := by decide +kernel
private theorem ug9_14 : pluckerChunk 361 116 116 57 477 4 58 cML_ug9 rIL_ug9 3480 26 203 200615987 15628771373 = (205242193, 16789115983) := by decide +kernel
private theorem ug9_15 : pluckerChunk 361 116 116 57 477 4 58 cML_ug9 rIL_ug9 3480 26 177 205242193 16789115983 = (207812683, 17498428982) := by decide +kernel
private theorem ug9_16 : pluckerChunk 361 116 116 57 477 4 58 cML_ug9 rIL_ug9 3480 26 151 207812683 17498428982 = (208810797, 17799645361) := by decide +kernel
private theorem ug9_17 : pluckerChunk 361 116 116 57 477 4 58 cML_ug9 rIL_ug9 3480 26 125 208810797 17799645361 = (208948333, 17844799126) := by decide +kernel
private theorem ug9_18 : pluckerChunk 361 116 116 57 477 4 58 cML_ug9 rIL_ug9 3480 26 99 208948333 17844799126 = (208948333, 17844799126) := by decide +kernel
private theorem ug9_19 : pluckerChunk 361 116 116 57 477 4 58 cML_ug9 rIL_ug9 3480 26 73 208948333 17844799126 = (208948333, 17844799126) := by decide +kernel
private theorem ug9_20 : pluckerChunk 361 116 116 57 477 4 58 cML_ug9 rIL_ug9 3480 26 47 208948333 17844799126 = (208948333, 17844799126) := by decide +kernel
private theorem ug9_21 : pluckerChunk 361 116 116 57 477 4 58 cML_ug9 rIL_ug9 3480 26 21 208948333 17844799126 = (208948333, 17844799126) := by decide +kernel
private theorem ug9_22 : pluckerChunk 361 116 116 57 477 4 58 cML_ug9 rIL_ug9 3480 21 0 208948333 17844799126 = (208948333, 17844799126) := by decide +kernel
private theorem ug9 : pluckerUGFast 361 116 116 57 477 4 = (208948333, 17844799126) := by
  apply pluckerUGFast_of_chunk cMF_ug9 root_ug9 cm_ug9 rl_ug9
  rw [show 116 + 477 = 26 + 567 by decide, pluckerChunk_add, Nat.zero_add, ug9_0]
  rw [show 567 = 26 + 541 by decide, pluckerChunk_add, Nat.zero_add, ug9_1]
  rw [show 541 = 26 + 515 by decide, pluckerChunk_add, Nat.zero_add, ug9_2]
  rw [show 515 = 26 + 489 by decide, pluckerChunk_add, Nat.zero_add, ug9_3]
  rw [show 489 = 26 + 463 by decide, pluckerChunk_add, Nat.zero_add, ug9_4]
  rw [show 463 = 26 + 437 by decide, pluckerChunk_add, Nat.zero_add, ug9_5]
  rw [show 437 = 26 + 411 by decide, pluckerChunk_add, Nat.zero_add, ug9_6]
  rw [show 411 = 26 + 385 by decide, pluckerChunk_add, Nat.zero_add, ug9_7]
  rw [show 385 = 26 + 359 by decide, pluckerChunk_add, Nat.zero_add, ug9_8]
  rw [show 359 = 26 + 333 by decide, pluckerChunk_add, Nat.zero_add, ug9_9]
  rw [show 333 = 26 + 307 by decide, pluckerChunk_add, Nat.zero_add, ug9_10]
  rw [show 307 = 26 + 281 by decide, pluckerChunk_add, Nat.zero_add, ug9_11]
  rw [show 281 = 26 + 255 by decide, pluckerChunk_add, Nat.zero_add, ug9_12]
  rw [show 255 = 26 + 229 by decide, pluckerChunk_add, Nat.zero_add, ug9_13]
  rw [show 229 = 26 + 203 by decide, pluckerChunk_add, Nat.zero_add, ug9_14]
  rw [show 203 = 26 + 177 by decide, pluckerChunk_add, Nat.zero_add, ug9_15]
  rw [show 177 = 26 + 151 by decide, pluckerChunk_add, Nat.zero_add, ug9_16]
  rw [show 151 = 26 + 125 by decide, pluckerChunk_add, Nat.zero_add, ug9_17]
  rw [show 125 = 26 + 99 by decide, pluckerChunk_add, Nat.zero_add, ug9_18]
  rw [show 99 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, ug9_19]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, ug9_20]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, ug9_21]
  exact ug9_22
private theorem row9 : rowCheck 3656 3675 1 ⟨265,361,116,116,57,4,1745⟩ = true :=
  rowCheck_of_vals stats9 rank9 ug9 (by decide +kernel)

private theorem stats10 : triStatsFast 64 20 20 9 = (6600, 242990, 84205) := by decide +kernel
private theorem rank10_0 : triRankChunk 47 20 20 9 65 0 0 = 91561 := by decide +kernel
private theorem rank10 : triRankFastB 47 64 20 20 9 = 91561 := by
  apply triRankFastB_of_chunk
  exact rank10_0
private def cML_ug10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 84, 92, 99, 105, 110, 114, 117, 119]
private def rIL_ug10 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112]
private theorem cMF_ug10 : cFastB 20 20 9 84 20 20 = 120 := by decide +kernel
private theorem root_ug10 : Nat.sqrt 120 = 10 := by decide +kernel
private theorem cm_ug10 : buildCMid 20 20 9 84 (nmin (64 + 1) 20) 0 = cML_ug10 := by decide +kernel
private theorem rl_ug10 : buildRInf 2 120 200 1 = rIL_ug10 := by decide +kernel
private theorem ug10_0 : pluckerChunk 64 20 20 9 84 2 10 cML_ug10 rIL_ug10 120 26 78 0 0 = (79075, 424462) := by decide +kernel
private theorem ug10_1 : pluckerChunk 64 20 20 9 84 2 10 cML_ug10 rIL_ug10 120 26 52 79075 424462 = (184898, 2484569) := by decide +kernel
private theorem ug10_2 : pluckerChunk 64 20 20 9 84 2 10 cML_ug10 rIL_ug10 120 26 26 184898 2484569 = (212563, 3635117) := by decide +kernel
private theorem ug10_3 : pluckerChunk 64 20 20 9 84 2 10 cML_ug10 rIL_ug10 120 26 0 212563 3635117 = (212571, 3635618) := by decide +kernel
private theorem ug10 : pluckerUGFast 64 20 20 9 84 2 = (212571, 3635618) := by
  apply pluckerUGFast_of_chunk cMF_ug10 root_ug10 cm_ug10 rl_ug10
  rw [show 20 + 84 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, ug10_0]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, ug10_1]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, ug10_2]
  exact ug10_3
private theorem row10 : rowCheck 3656 3675 2 ⟨47,64,20,20,9,2,68⟩ = true :=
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
private theorem row11 : rowCheck 3656 3675 2 ⟨47,64,20,20,9,1,54⟩ = true :=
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
private theorem rl_ug12 : buildRInf 48 1014 200 1 = rIL_ug12 := by decide +kernel
private theorem ug12_0 : pluckerChunk 203 63 63 25 266 48 31 cML_ug12 rIL_ug12 1014 26 303 0 0 = (248752, 12644876) := by decide +kernel
private theorem ug12_1 : pluckerChunk 203 63 63 25 266 48 31 cML_ug12 rIL_ug12 1014 26 277 248752 12644876 = (1682964, 89287539) := by decide +kernel
private theorem ug12_2 : pluckerChunk 203 63 63 25 266 48 31 cML_ug12 rIL_ug12 1014 26 251 1682964 89287539 = (4473841, 258127521) := by decide +kernel
private theorem ug12_3 : pluckerChunk 203 63 63 25 266 48 31 cML_ug12 rIL_ug12 1014 26 225 4473841 258127521 = (6807289, 454049338) := by decide +kernel
private theorem ug12_4 : pluckerChunk 203 63 63 25 266 48 31 cML_ug12 rIL_ug12 1014 26 199 6807289 454049338 = (8455273, 635245847) := by decide +kernel
private theorem ug12_5 : pluckerChunk 203 63 63 25 266 48 31 cML_ug12 rIL_ug12 1014 26 173 8455273 635245847 = (9417793, 766072458) := by decide +kernel
private theorem ug12_6 : pluckerChunk 203 63 63 25 266 48 31 cML_ug12 rIL_ug12 1014 26 147 9417793 766072458 = (9728064, 816226834) := by decide +kernel
private theorem ug12_7 : pluckerChunk 203 63 63 25 266 48 31 cML_ug12 rIL_ug12 1014 26 121 9728064 816226834 = (9736024, 817719541) := by decide +kernel
private theorem ug12_8 : pluckerChunk 203 63 63 25 266 48 31 cML_ug12 rIL_ug12 1014 26 95 9736024 817719541 = (9736024, 817719541) := by decide +kernel
private theorem ug12_9 : pluckerChunk 203 63 63 25 266 48 31 cML_ug12 rIL_ug12 1014 26 69 9736024 817719541 = (9736024, 817719541) := by decide +kernel
private theorem ug12_10 : pluckerChunk 203 63 63 25 266 48 31 cML_ug12 rIL_ug12 1014 26 43 9736024 817719541 = (9736024, 817719541) := by decide +kernel
private theorem ug12_11 : pluckerChunk 203 63 63 25 266 48 31 cML_ug12 rIL_ug12 1014 26 17 9736024 817719541 = (9736024, 817719541) := by decide +kernel
private theorem ug12_12 : pluckerChunk 203 63 63 25 266 48 31 cML_ug12 rIL_ug12 1014 17 0 9736024 817719541 = (9736024, 817719541) := by decide +kernel
private theorem ug12 : pluckerUGFast 203 63 63 25 266 48 = (9736024, 817719541) := by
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
private theorem row12 : skewCheck 3656 3675 25000 12 ⟨149,203,63,63,25,48,146⟩ = true :=
  skewCheck_of_vals stats12 rank12 skew12 ug12 (by decide +kernel)

private theorem stats13 : triStatsFast 131 39 39 14 = (43875, 3286985, 1070470) := by decide +kernel
private theorem rank13_0 : triRankChunk 96 39 39 14 70 62 0 = 300814 := by decide +kernel
private theorem rank13_1 : triRankChunk 96 39 39 14 62 0 300814 = 1239500 := by decide +kernel
private theorem rank13 : triRankFastB 96 131 39 39 14 = 1239500 := by
  apply triRankFastB_of_chunk
  rw [show 131 + 1 = 70 + 62 by decide, triRankChunk_add, Nat.zero_add, rank13_0]
  exact rank13_1
private def cML_ug13 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 240, 255, 270, 285, 299, 312, 324, 335, 345, 354, 362, 369, 375, 380, 384, 387, 389]
private def rIL_ug13 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387]
private theorem cMF_ug13 : cFastB 39 39 14 170 39 39 = 390 := by decide +kernel
private theorem root_ug13 : Nat.sqrt 390 = 19 := by decide +kernel
private theorem cm_ug13 : buildCMid 39 39 14 170 (nmin (131 + 1) 39) 0 = cML_ug13 := by decide +kernel
private theorem rl_ug13 : buildRInf 18 390 200 1 = rIL_ug13 := by decide +kernel
private theorem ug13_0 : pluckerChunk 131 39 39 14 170 18 19 cML_ug13 rIL_ug13 390 26 183 0 0 = (176134, 3670862) := by decide +kernel
private theorem ug13_1 : pluckerChunk 131 39 39 14 170 18 19 cML_ug13 rIL_ug13 390 26 157 176134 3670862 = (940380, 24039139) := by decide +kernel
private theorem ug13_2 : pluckerChunk 131 39 39 14 170 18 19 cML_ug13 rIL_ug13 390 26 131 940380 24039139 = (1581514, 55288136) := by decide +kernel
private theorem ug13_3 : pluckerChunk 131 39 39 14 170 18 19 cML_ug13 rIL_ug13 390 26 105 1581514 55288136 = (1959008, 83361961) := by decide +kernel
private theorem ug13_4 : pluckerChunk 131 39 39 14 170 18 19 cML_ug13 rIL_ug13 390 26 79 1959008 83361961 = (2078082, 95098294) := by decide +kernel
private theorem ug13_5 : pluckerChunk 131 39 39 14 170 18 19 cML_ug13 rIL_ug13 390 26 53 2078082 95098294 = (2079171, 95231538) := by decide +kernel
private theorem ug13_6 : pluckerChunk 131 39 39 14 170 18 19 cML_ug13 rIL_ug13 390 26 27 2079171 95231538 = (2079171, 95231538) := by decide +kernel
private theorem ug13_7 : pluckerChunk 131 39 39 14 170 18 19 cML_ug13 rIL_ug13 390 26 1 2079171 95231538 = (2079171, 95231538) := by decide +kernel
private theorem ug13_8 : pluckerChunk 131 39 39 14 170 18 19 cML_ug13 rIL_ug13 390 1 0 2079171 95231538 = (2079171, 95231538) := by decide +kernel
private theorem ug13 : pluckerUGFast 131 39 39 14 170 18 = (2079171, 95231538) := by
  apply pluckerUGFast_of_chunk cMF_ug13 root_ug13 cm_ug13 rl_ug13
  rw [show 39 + 170 = 26 + 183 by decide, pluckerChunk_add, Nat.zero_add, ug13_0]
  rw [show 183 = 26 + 157 by decide, pluckerChunk_add, Nat.zero_add, ug13_1]
  rw [show 157 = 26 + 131 by decide, pluckerChunk_add, Nat.zero_add, ug13_2]
  rw [show 131 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, ug13_3]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, ug13_4]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, ug13_5]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, ug13_6]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, ug13_7]
  exact ug13_8
private def cML_skew13 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 240, 255, 270, 285, 299, 312, 324, 335, 345, 354, 362, 369, 375, 380, 384, 387, 389]
private def rIL_skew13 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387]
private theorem cMF_skew13 : cFastB 39 39 14 170 39 39 = 390 := by decide +kernel
private theorem root_skew13 : Nat.sqrt 390 = 19 := by decide +kernel
private theorem cm_skew13 : buildCMid 39 39 14 170 (nmin (131 + 1) 39) 0 = cML_skew13 := by decide +kernel
private theorem rl_skew13 : buildRInf 14 390 200 1 = rIL_skew13 := by decide +kernel
private theorem skew13_0 : pluckerChunk 131 39 39 14 170 14 19 cML_skew13 rIL_skew13 390 26 183 0 0 = (183050, 3082610) := by decide +kernel
private theorem skew13_1 : pluckerChunk 131 39 39 14 170 14 19 cML_skew13 rIL_skew13 390 26 157 183050 3082610 = (983419, 21126682) := by decide +kernel
private theorem skew13_2 : pluckerChunk 131 39 39 14 170 14 19 cML_skew13 rIL_skew13 390 26 131 983419 21126682 = (1667791, 51572019) := by decide +kernel
private theorem skew13_3 : pluckerChunk 131 39 39 14 170 14 19 cML_skew13 rIL_skew13 390 26 105 1667791 51572019 = (2088523, 81090560) := by decide +kernel
private theorem skew13_4 : pluckerChunk 131 39 39 14 170 14 19 cML_skew13 rIL_skew13 390 26 79 2088523 81090560 = (2247400, 96152734) := by decide +kernel
private theorem skew13_5 : pluckerChunk 131 39 39 14 170 14 19 cML_skew13 rIL_skew13 390 26 53 2247400 96152734 = (2253118, 96823426) := by decide +kernel
private theorem skew13_6 : pluckerChunk 131 39 39 14 170 14 19 cML_skew13 rIL_skew13 390 26 27 2253118 96823426 = (2253118, 96823426) := by decide +kernel
private theorem skew13_7 : pluckerChunk 131 39 39 14 170 14 19 cML_skew13 rIL_skew13 390 26 1 2253118 96823426 = (2253118, 96823426) := by decide +kernel
private theorem skew13_8 : pluckerChunk 131 39 39 14 170 14 19 cML_skew13 rIL_skew13 390 1 0 2253118 96823426 = (2253118, 96823426) := by decide +kernel
private theorem skew13 : pluckerUGFast 131 39 39 14 170 14 = (2253118, 96823426) := by
  apply pluckerUGFast_of_chunk cMF_skew13 root_skew13 cm_skew13 rl_skew13
  rw [show 39 + 170 = 26 + 183 by decide, pluckerChunk_add, Nat.zero_add, skew13_0]
  rw [show 183 = 26 + 157 by decide, pluckerChunk_add, Nat.zero_add, skew13_1]
  rw [show 157 = 26 + 131 by decide, pluckerChunk_add, Nat.zero_add, skew13_2]
  rw [show 131 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, skew13_3]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, skew13_4]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, skew13_5]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, skew13_6]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, skew13_7]
  exact skew13_8
private theorem row13 : skewCheck 3656 3675 25000 14 ⟨96,131,39,39,14,18,132⟩ = true :=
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
private theorem row14 : skewCheck 3656 3675 25000 23 ⟨150,205,61,61,23,37,189⟩ = true :=
  skewCheck_of_vals stats14 rank14 skew14 ug14 (by decide +kernel)

theorem win23_skewI : skewCheck win23.lo win23.hi 25000 win23.mI win23.skI = true := row12
theorem win23_skewT : skewCheck win23.lo win23.hi 25000 win23.mT win23.skT = true := row13
theorem win23_skewU : skewCheck win23.lo win23.hi 25000 win23.mU win23.skU = true := row14
theorem win23_ok : windowCheck win23 = true :=
  windowCheck_of_rows (W := win23) (by decide) (by decide) (by decide) row0 row0 row0 row0 row0 row0 row6 row7 row8 row9 row10 row11
end Koala7000.MiddleBanks
