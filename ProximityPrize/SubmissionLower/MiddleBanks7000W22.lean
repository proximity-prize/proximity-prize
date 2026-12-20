import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

private theorem stats0 : triStatsFast 247 79 79 39 = (341940, 48758840, 17503720) := by decide +kernel
private theorem rank0_0 : triRankChunk 182 79 79 39 70 178 0 = 683882 := by decide +kernel
private theorem rank0_1 : triRankChunk 182 79 79 39 70 108 683882 = 5670319 := by decide +kernel
private theorem rank0_2 : triRankChunk 182 79 79 39 70 38 5670319 = 16587390 := by decide +kernel
private theorem rank0_3 : triRankChunk 182 79 79 39 38 0 16587390 = 18111380 := by decide +kernel
private theorem rank0 : triRankFastB 182 247 79 79 39 = 18111380 := by
  apply triRankFastB_of_chunk
  rw [show 247 + 1 = 70 + 178 by decide, triRankChunk_add, Nat.zero_add, rank0_0]
  rw [show 178 = 70 + 108 by decide, triRankChunk_add, Nat.zero_add, rank0_1]
  rw [show 108 = 70 + 38 by decide, triRankChunk_add, Nat.zero_add, rank0_2]
  exact rank0_3
private def cML_ug0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 860, 899, 937, 974, 1010, 1045, 1079, 1112, 1144, 1175, 1205, 1234, 1262, 1289, 1315, 1340, 1364, 1387, 1409, 1430, 1450, 1469, 1487, 1504, 1520, 1535, 1549, 1562, 1574, 1585, 1595, 1604, 1612, 1619, 1625, 1630, 1634, 1637, 1639]
private def rIL_ug0 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138, 1172, 1207, 1242, 1278, 1314, 1351, 1388, 1426, 1464, 1503, 1542, 1582, 1622]
private theorem cMF_ug0 : cFastB 79 79 39 326 79 79 = 1640 := by decide +kernel
private theorem root_ug0 : Nat.sqrt 1640 = 40 := by decide +kernel
private theorem cm_ug0 : buildCMid 79 79 39 326 (nmin (247 + 1) 79) 0 = cML_ug0 := by decide +kernel
private theorem rl_ug0 : buildRInf 3 1640 200 1 = rIL_ug0 := by decide +kernel
private theorem ug0_0 : pluckerChunk 247 79 79 39 326 3 40 cML_ug0 rIL_ug0 1640 26 379 0 0 = (402633, 2345664) := by decide +kernel
private theorem ug0_1 : pluckerChunk 247 79 79 39 326 3 40 cML_ug0 rIL_ug0 1640 26 353 402633 2345664 = (2817981, 22599852) := by decide +kernel
private theorem ug0_2 : pluckerChunk 247 79 79 39 326 3 40 cML_ug0 rIL_ug0 1640 26 327 2817981 22599852 = (8750989, 89704532) := by decide +kernel
private theorem ug0_3 : pluckerChunk 247 79 79 39 326 3 40 cML_ug0 rIL_ug0 1640 26 301 8750989 89704532 = (16854887, 239433919) := by decide +kernel
private theorem ug0_4 : pluckerChunk 247 79 79 39 326 3 40 cML_ug0 rIL_ug0 1640 26 275 16854887 239433919 = (24213016, 502025701) := by decide +kernel
private theorem ug0_5 : pluckerChunk 247 79 79 39 326 3 40 cML_ug0 rIL_ug0 1640 26 249 24213016 502025701 = (30554629, 877310870) := by decide +kernel
private theorem ug0_6 : pluckerChunk 247 79 79 39 326 3 40 cML_ug0 rIL_ug0 1640 26 223 30554629 877310870 = (35792121, 1322044328) := by decide +kernel
private theorem ug0_7 : pluckerChunk 247 79 79 39 326 3 40 cML_ug0 rIL_ug0 1640 26 197 35792121 1322044328 = (39920973, 1779151290) := by decide +kernel
private theorem ug0_8 : pluckerChunk 247 79 79 39 326 3 40 cML_ug0 rIL_ug0 1640 26 171 39920973 1779151290 = (42941185, 2190982476) := by decide +kernel
private theorem ug0_9 : pluckerChunk 247 79 79 39 326 3 40 cML_ug0 rIL_ug0 1640 26 145 42941185 2190982476 = (44855852, 2500435248) := by decide +kernel
private theorem ug0_10 : pluckerChunk 247 79 79 39 326 3 40 cML_ug0 rIL_ug0 1640 26 119 44855852 2500435248 = (45758780, 2668670735) := by decide +kernel
private theorem ug0_11 : pluckerChunk 247 79 79 39 326 3 40 cML_ug0 rIL_ug0 1640 26 93 45758780 2668670735 = (45965597, 2712261962) := by decide +kernel
private theorem ug0_12 : pluckerChunk 247 79 79 39 326 3 40 cML_ug0 rIL_ug0 1640 26 67 45965597 2712261962 = (45967364, 2712680560) := by decide +kernel
private theorem ug0_13 : pluckerChunk 247 79 79 39 326 3 40 cML_ug0 rIL_ug0 1640 26 41 45967364 2712680560 = (45967364, 2712680560) := by decide +kernel
private theorem ug0_14 : pluckerChunk 247 79 79 39 326 3 40 cML_ug0 rIL_ug0 1640 26 15 45967364 2712680560 = (45967364, 2712680560) := by decide +kernel
private theorem ug0_15 : pluckerChunk 247 79 79 39 326 3 40 cML_ug0 rIL_ug0 1640 15 0 45967364 2712680560 = (45967364, 2712680560) := by decide +kernel
private theorem ug0 : pluckerUGFast 247 79 79 39 326 3 = (45967364, 2712680560) := by
  apply pluckerUGFast_of_chunk cMF_ug0 root_ug0 cm_ug0 rl_ug0
  rw [show 79 + 326 = 26 + 379 by decide, pluckerChunk_add, Nat.zero_add, ug0_0]
  rw [show 379 = 26 + 353 by decide, pluckerChunk_add, Nat.zero_add, ug0_1]
  rw [show 353 = 26 + 327 by decide, pluckerChunk_add, Nat.zero_add, ug0_2]
  rw [show 327 = 26 + 301 by decide, pluckerChunk_add, Nat.zero_add, ug0_3]
  rw [show 301 = 26 + 275 by decide, pluckerChunk_add, Nat.zero_add, ug0_4]
  rw [show 275 = 26 + 249 by decide, pluckerChunk_add, Nat.zero_add, ug0_5]
  rw [show 249 = 26 + 223 by decide, pluckerChunk_add, Nat.zero_add, ug0_6]
  rw [show 223 = 26 + 197 by decide, pluckerChunk_add, Nat.zero_add, ug0_7]
  rw [show 197 = 26 + 171 by decide, pluckerChunk_add, Nat.zero_add, ug0_8]
  rw [show 171 = 26 + 145 by decide, pluckerChunk_add, Nat.zero_add, ug0_9]
  rw [show 145 = 26 + 119 by decide, pluckerChunk_add, Nat.zero_add, ug0_10]
  rw [show 119 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, ug0_11]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, ug0_12]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, ug0_13]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, ug0_14]
  exact ug0_15
private theorem row0 : rowCheck 3639 3655 1 ⟨182,247,79,79,39,3,400999⟩ = true :=
  rowCheck_of_vals stats0 rank0 ug0 (by decide +kernel)

private theorem stats6 : triStatsFast 281 88 88 43 = (481712, 77936650, 27491816) := by decide +kernel
private theorem rank6_0 : triRankChunk 205 88 88 43 70 212 0 = 643354 := by decide +kernel
private theorem rank6_1 : triRankChunk 205 88 88 43 70 142 643354 = 5779913 := by decide +kernel
private theorem rank6_2 : triRankChunk 205 88 88 43 70 72 5779913 = 19636711 := by decide +kernel
private theorem rank6_3 : triRankChunk 205 88 88 43 70 2 19636711 = 28442032 := by decide +kernel
private theorem rank6_4 : triRankChunk 205 88 88 43 2 0 28442032 = 28442849 := by decide +kernel
private theorem rank6 : triRankFastB 205 281 88 88 43 = 28442849 := by
  apply triRankFastB_of_chunk
  rw [show 281 + 1 = 70 + 212 by decide, triRankChunk_add, Nat.zero_add, rank6_0]
  rw [show 212 = 70 + 142 by decide, triRankChunk_add, Nat.zero_add, rank6_1]
  rw [show 142 = 70 + 72 by decide, triRankChunk_add, Nat.zero_add, rank6_2]
  rw [show 72 = 70 + 2 by decide, triRankChunk_add, Nat.zero_add, rank6_3]
  exact rank6_4
private def cML_ug6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1034, 1078, 1121, 1163, 1204, 1244, 1283, 1321, 1358, 1394, 1429, 1463, 1496, 1528, 1559, 1589, 1618, 1646, 1673, 1699, 1724, 1748, 1771, 1793, 1814, 1834, 1853, 1871, 1888, 1904, 1919, 1933, 1946, 1958, 1969, 1979, 1988, 1996, 2003, 2009, 2014, 2018, 2021, 2023]
private def rIL_ug6 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266, 1302, 1339, 1376, 1414, 1452, 1491, 1530, 1570, 1610, 1651, 1692, 1734, 1776, 1819, 1862, 1906, 1950, 1995]
private theorem cMF_ug6 : cFastB 88 88 43 369 88 88 = 2024 := by decide +kernel
private theorem root_ug6 : Nat.sqrt 2024 = 44 := by decide +kernel
private theorem cm_ug6 : buildCMid 88 88 43 369 (nmin (281 + 1) 88) 0 = cML_ug6 := by decide +kernel
private theorem rl_ug6 : buildRInf 4 2024 200 1 = rIL_ug6 := by decide +kernel
private theorem ug6_0 : pluckerChunk 281 88 88 43 369 4 44 cML_ug6 rIL_ug6 2024 26 431 0 0 = (459690, 3137070) := by decide +kernel
private theorem ug6_1 : pluckerChunk 281 88 88 43 369 4 44 cML_ug6 rIL_ug6 2024 26 405 459690 3137070 = (3238830, 29192703) := by decide +kernel
private theorem ug6_2 : pluckerChunk 281 88 88 43 369 4 44 cML_ug6 rIL_ug6 2024 26 379 3238830 29192703 = (10132369, 113833884) := by decide +kernel
private theorem ug6_3 : pluckerChunk 281 88 88 43 369 4 44 cML_ug6 rIL_ug6 2024 26 353 10132369 113833884 = (21305241, 302799849) := by decide +kernel
private theorem ug6_4 : pluckerChunk 281 88 88 43 369 4 44 cML_ug6 rIL_ug6 2024 26 327 21305241 302799849 = (32201224, 639833963) := by decide +kernel
private theorem ug6_5 : pluckerChunk 281 88 88 43 369 4 44 cML_ug6 rIL_ug6 2024 26 301 32201224 639833963 = (41963167, 1148293590) := by decide +kernel
private theorem ug6_6 : pluckerChunk 281 88 88 43 369 4 44 cML_ug6 rIL_ug6 2024 26 275 41963167 1148293590 = (50394222, 1798974038) := by decide +kernel
private theorem ug6_7 : pluckerChunk 281 88 88 43 369 4 44 cML_ug6 rIL_ug6 2024 26 249 50394222 1798974038 = (57457356, 2526834106) := by decide +kernel
private theorem ug6_8 : pluckerChunk 281 88 88 43 369 4 44 cML_ug6 rIL_ug6 2024 26 223 57457356 2526834106 = (63152266, 3260766006) := by decide +kernel
private theorem ug6_9 : pluckerChunk 281 88 88 43 369 4 44 cML_ug6 rIL_ug6 2024 26 197 63152266 3260766006 = (67478952, 3929622090) := by decide +kernel
private theorem ug6_10 : pluckerChunk 281 88 88 43 369 4 44 cML_ug6 rIL_ug6 2024 26 171 67478952 3929622090 = (70437809, 4462331735) := by decide +kernel
private theorem ug6_11 : pluckerChunk 281 88 88 43 369 4 44 cML_ug6 rIL_ug6 2024 26 145 70437809 4462331735 = (72085481, 4800133326) := by decide +kernel
private theorem ug6_12 : pluckerChunk 281 88 88 43 369 4 44 cML_ug6 rIL_ug6 2024 26 119 72085481 4800133326 = (72690761, 4939298088) := by decide +kernel
private theorem ug6_13 : pluckerChunk 281 88 88 43 369 4 44 cML_ug6 rIL_ug6 2024 26 93 72690761 4939298088 = (72753401, 4955243763) := by decide +kernel
private theorem ug6_14 : pluckerChunk 281 88 88 43 369 4 44 cML_ug6 rIL_ug6 2024 26 67 72753401 4955243763 = (72753401, 4955243763) := by decide +kernel
private theorem ug6_15 : pluckerChunk 281 88 88 43 369 4 44 cML_ug6 rIL_ug6 2024 26 41 72753401 4955243763 = (72753401, 4955243763) := by decide +kernel
private theorem ug6_16 : pluckerChunk 281 88 88 43 369 4 44 cML_ug6 rIL_ug6 2024 26 15 72753401 4955243763 = (72753401, 4955243763) := by decide +kernel
private theorem ug6_17 : pluckerChunk 281 88 88 43 369 4 44 cML_ug6 rIL_ug6 2024 15 0 72753401 4955243763 = (72753401, 4955243763) := by decide +kernel
private theorem ug6 : pluckerUGFast 281 88 88 43 369 4 = (72753401, 4955243763) := by
  apply pluckerUGFast_of_chunk cMF_ug6 root_ug6 cm_ug6 rl_ug6
  rw [show 88 + 369 = 26 + 431 by decide, pluckerChunk_add, Nat.zero_add, ug6_0]
  rw [show 431 = 26 + 405 by decide, pluckerChunk_add, Nat.zero_add, ug6_1]
  rw [show 405 = 26 + 379 by decide, pluckerChunk_add, Nat.zero_add, ug6_2]
  rw [show 379 = 26 + 353 by decide, pluckerChunk_add, Nat.zero_add, ug6_3]
  rw [show 353 = 26 + 327 by decide, pluckerChunk_add, Nat.zero_add, ug6_4]
  rw [show 327 = 26 + 301 by decide, pluckerChunk_add, Nat.zero_add, ug6_5]
  rw [show 301 = 26 + 275 by decide, pluckerChunk_add, Nat.zero_add, ug6_6]
  rw [show 275 = 26 + 249 by decide, pluckerChunk_add, Nat.zero_add, ug6_7]
  rw [show 249 = 26 + 223 by decide, pluckerChunk_add, Nat.zero_add, ug6_8]
  rw [show 223 = 26 + 197 by decide, pluckerChunk_add, Nat.zero_add, ug6_9]
  rw [show 197 = 26 + 171 by decide, pluckerChunk_add, Nat.zero_add, ug6_10]
  rw [show 171 = 26 + 145 by decide, pluckerChunk_add, Nat.zero_add, ug6_11]
  rw [show 145 = 26 + 119 by decide, pluckerChunk_add, Nat.zero_add, ug6_12]
  rw [show 119 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, ug6_13]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, ug6_14]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, ug6_15]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, ug6_16]
  exact ug6_17
private theorem row6 : rowCheck 3639 3655 1 ⟨205,281,88,88,43,4,27272⟩ = true :=
  rowCheck_of_vals stats6 rank6 ug6 (by decide +kernel)

private theorem stats7 : triStatsFast 337 109 109 52 = (871479, 169801612, 61541321) := by decide +kernel
private theorem rank7_0 : triRankChunk 248 109 109 52 70 268 0 = 944789 := by decide +kernel
private theorem rank7_1 : triRankChunk 248 109 109 52 70 198 944789 = 7673644 := by decide +kernel
private theorem rank7_2 : triRankChunk 248 109 109 52 70 128 7673644 = 26257249 := by decide +kernel
private theorem rank7_3 : triRankChunk 248 109 109 52 70 58 26257249 = 55559624 := by decide +kernel
private theorem rank7_4 : triRankChunk 248 109 109 52 58 0 55559624 = 62576559 := by decide +kernel
private theorem rank7 : triRankFastB 248 337 109 109 52 = 62576559 := by
  apply triRankFastB_of_chunk
  rw [show 337 + 1 = 70 + 268 by decide, triRankChunk_add, Nat.zero_add, rank7_0]
  rw [show 268 = 70 + 198 by decide, triRankChunk_add, Nat.zero_add, rank7_1]
  rw [show 198 = 70 + 128 by decide, triRankChunk_add, Nat.zero_add, rank7_2]
  rw [show 128 = 70 + 58 by decide, triRankChunk_add, Nat.zero_add, rank7_3]
  exact rank7_4
private def cML_ug7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1484, 1537, 1590, 1643, 1696, 1748, 1799, 1849, 1898, 1946, 1993, 2039, 2084, 2128, 2171, 2213, 2254, 2294, 2333, 2371, 2408, 2444, 2479, 2513, 2546, 2578, 2609, 2639, 2668, 2696, 2723, 2749, 2774, 2798, 2821, 2843, 2864, 2884, 2903, 2921, 2938, 2954, 2969, 2983, 2996, 3008, 3019, 3029, 3038, 3046, 3053, 3059, 3064, 3068, 3071, 3073]
private def rIL_ug7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852, 1896, 1941, 1986, 2032, 2078, 2125, 2172, 2220, 2268, 2317, 2366, 2416, 2466, 2517, 2568, 2620, 2672, 2725, 2778, 2832, 2886, 2941, 2996, 3052]
private theorem cMF_ug7 : cFastB 109 109 52 446 109 109 = 3074 := by decide +kernel
private theorem root_ug7 : Nat.sqrt 3074 = 55 := by decide +kernel
private theorem cm_ug7 : buildCMid 109 109 52 446 (nmin (337 + 1) 109) 0 = cML_ug7 := by decide +kernel
private theorem rl_ug7 : buildRInf 7 3074 200 1 = rIL_ug7 := by decide +kernel
private theorem ug7_0 : pluckerChunk 337 109 109 52 446 7 55 cML_ug7 rIL_ug7 3074 26 529 0 0 = (551327, 5415444) := by decide +kernel
private theorem ug7_1 : pluckerChunk 337 109 109 52 446 7 55 cML_ug7 rIL_ug7 3074 26 503 551327 5415444 = (3914739, 46999590) := by decide +kernel
private theorem ug7_2 : pluckerChunk 337 109 109 52 446 7 55 cML_ug7 rIL_ug7 3074 26 477 3914739 46999590 = (12350949, 175585314) := by decide +kernel
private theorem ug7_3 : pluckerChunk 337 109 109 52 446 7 55 cML_ug7 rIL_ug7 3074 26 451 12350949 175585314 = (27701775, 455735976) := by decide +kernel
private theorem ug7_4 : pluckerChunk 337 109 109 52 446 7 55 cML_ug7 rIL_ug7 3074 26 425 27701775 455735976 = (48252685, 958043986) := by decide +kernel
private theorem ug7_5 : pluckerChunk 337 109 109 52 446 7 55 cML_ug7 rIL_ug7 3074 26 399 48252685 958043986 = (67695035, 1741307714) := by decide +kernel
private theorem ug7_6 : pluckerChunk 337 109 109 52 446 7 55 cML_ug7 rIL_ug7 3074 26 373 67695035 1741307714 = (85403634, 2832476930) := by decide +kernel
private theorem ug7_7 : pluckerChunk 337 109 109 52 446 7 55 cML_ug7 rIL_ug7 3074 26 347 85403634 2832476930 = (101116742, 4189724016) := by decide +kernel
private theorem ug7_8 : pluckerChunk 337 109 109 52 446 7 55 cML_ug7 rIL_ug7 3074 26 321 101116742 4189724016 = (114754912, 5720571061) := by decide +kernel
private theorem ug7_9 : pluckerChunk 337 109 109 52 446 7 55 cML_ug7 rIL_ug7 3074 26 295 114754912 5720571061 = (126315058, 7317454518) := by decide +kernel
private theorem ug7_10 : pluckerChunk 337 109 109 52 446 7 55 cML_ug7 rIL_ug7 3074 26 269 126315058 7317454518 = (135797180, 8872317139) := by decide +kernel
private theorem ug7_11 : pluckerChunk 337 109 109 52 446 7 55 cML_ug7 rIL_ug7 3074 26 243 135797180 8872317139 = (143201278, 10277101676) := by decide +kernel
private theorem ug7_12 : pluckerChunk 337 109 109 52 446 7 55 cML_ug7 rIL_ug7 3074 26 217 143201278 10277101676 = (148527608, 11423809761) := by decide +kernel
private theorem ug7_13 : pluckerChunk 337 109 109 52 446 7 55 cML_ug7 rIL_ug7 3074 26 191 148527608 11423809761 = (151838448, 12220188545) := by decide +kernel
private theorem ug7_14 : pluckerChunk 337 109 109 52 446 7 55 cML_ug7 rIL_ug7 3074 26 165 151838448 12220188545 = (153439177, 12645703825) := by decide +kernel
private theorem ug7_15 : pluckerChunk 337 109 109 52 446 7 55 cML_ug7 rIL_ug7 3074 26 139 153439177 12645703825 = (153874651, 12772879277) := by decide +kernel
private theorem ug7_16 : pluckerChunk 337 109 109 52 446 7 55 cML_ug7 rIL_ug7 3074 26 113 153874651 12772879277 = (153888128, 12777180155) := by decide +kernel
private theorem ug7_17 : pluckerChunk 337 109 109 52 446 7 55 cML_ug7 rIL_ug7 3074 26 87 153888128 12777180155 = (153888128, 12777180155) := by decide +kernel
private theorem ug7_18 : pluckerChunk 337 109 109 52 446 7 55 cML_ug7 rIL_ug7 3074 26 61 153888128 12777180155 = (153888128, 12777180155) := by decide +kernel
private theorem ug7_19 : pluckerChunk 337 109 109 52 446 7 55 cML_ug7 rIL_ug7 3074 26 35 153888128 12777180155 = (153888128, 12777180155) := by decide +kernel
private theorem ug7_20 : pluckerChunk 337 109 109 52 446 7 55 cML_ug7 rIL_ug7 3074 26 9 153888128 12777180155 = (153888128, 12777180155) := by decide +kernel
private theorem ug7_21 : pluckerChunk 337 109 109 52 446 7 55 cML_ug7 rIL_ug7 3074 9 0 153888128 12777180155 = (153888128, 12777180155) := by decide +kernel
private theorem ug7 : pluckerUGFast 337 109 109 52 446 7 = (153888128, 12777180155) := by
  apply pluckerUGFast_of_chunk cMF_ug7 root_ug7 cm_ug7 rl_ug7
  rw [show 109 + 446 = 26 + 529 by decide, pluckerChunk_add, Nat.zero_add, ug7_0]
  rw [show 529 = 26 + 503 by decide, pluckerChunk_add, Nat.zero_add, ug7_1]
  rw [show 503 = 26 + 477 by decide, pluckerChunk_add, Nat.zero_add, ug7_2]
  rw [show 477 = 26 + 451 by decide, pluckerChunk_add, Nat.zero_add, ug7_3]
  rw [show 451 = 26 + 425 by decide, pluckerChunk_add, Nat.zero_add, ug7_4]
  rw [show 425 = 26 + 399 by decide, pluckerChunk_add, Nat.zero_add, ug7_5]
  rw [show 399 = 26 + 373 by decide, pluckerChunk_add, Nat.zero_add, ug7_6]
  rw [show 373 = 26 + 347 by decide, pluckerChunk_add, Nat.zero_add, ug7_7]
  rw [show 347 = 26 + 321 by decide, pluckerChunk_add, Nat.zero_add, ug7_8]
  rw [show 321 = 26 + 295 by decide, pluckerChunk_add, Nat.zero_add, ug7_9]
  rw [show 295 = 26 + 269 by decide, pluckerChunk_add, Nat.zero_add, ug7_10]
  rw [show 269 = 26 + 243 by decide, pluckerChunk_add, Nat.zero_add, ug7_11]
  rw [show 243 = 26 + 217 by decide, pluckerChunk_add, Nat.zero_add, ug7_12]
  rw [show 217 = 26 + 191 by decide, pluckerChunk_add, Nat.zero_add, ug7_13]
  rw [show 191 = 26 + 165 by decide, pluckerChunk_add, Nat.zero_add, ug7_14]
  rw [show 165 = 26 + 139 by decide, pluckerChunk_add, Nat.zero_add, ug7_15]
  rw [show 139 = 26 + 113 by decide, pluckerChunk_add, Nat.zero_add, ug7_16]
  rw [show 113 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, ug7_17]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, ug7_18]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, ug7_19]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, ug7_20]
  exact ug7_21
private theorem row7 : rowCheck 3639 3655 1 ⟨248,337,109,109,52,7,205191⟩ = true :=
  rowCheck_of_vals stats7 rank7 ug7 (by decide +kernel)

private theorem stats8 : triStatsFast 491 158 157 73 = (2627998, 745553542, 268806359) := by decide +kernel
private theorem rank8_0 : triRankChunk 361 158 157 73 70 422 0 = 1344135 := by decide +kernel
private theorem rank8_1 : triRankChunk 361 158 157 73 70 352 1344135 = 10490133 := by decide +kernel
private theorem rank8_2 : triRankChunk 361 158 157 73 70 282 10490133 = 36467289 := by decide +kernel
private theorem rank8_3 : triRankChunk 361 158 157 73 70 212 36467289 = 88049210 := by decide +kernel
private theorem rank8_4 : triRankChunk 361 158 157 73 70 142 88049210 = 170055254 := by decide +kernel
private theorem rank8_5 : triRankChunk 361 158 157 73 70 72 170055254 = 254327939 := by decide +kernel
private theorem rank8_6 : triRankChunk 361 158 157 73 70 2 254327939 = 274276084 := by decide +kernel
private theorem rank8_7 : triRankChunk 361 158 157 73 2 0 274276084 = 274277525 := by decide +kernel
private theorem rank8 : triRankFastB 361 491 158 157 73 = 274277525 := by
  apply triRankFastB_of_chunk
  rw [show 491 + 1 = 70 + 422 by decide, triRankChunk_add, Nat.zero_add, rank8_0]
  rw [show 422 = 70 + 352 by decide, triRankChunk_add, Nat.zero_add, rank8_1]
  rw [show 352 = 70 + 282 by decide, triRankChunk_add, Nat.zero_add, rank8_2]
  rw [show 282 = 70 + 212 by decide, triRankChunk_add, Nat.zero_add, rank8_3]
  rw [show 212 = 70 + 142 by decide, triRankChunk_add, Nat.zero_add, rank8_4]
  rw [show 142 = 70 + 72 by decide, triRankChunk_add, Nat.zero_add, rank8_5]
  rw [show 72 = 70 + 2 by decide, triRankChunk_add, Nat.zero_add, rank8_6]
  exact rank8_7
private def cML_ug8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2080, 2145, 2211, 2278, 2346, 2415, 2485, 2556, 2628, 2701, 2775, 2849, 2923, 2997, 3071, 3145, 3219, 3293, 3367, 3441, 3515, 3589, 3663, 3736, 3808, 3879, 3949, 4018, 4086, 4153, 4219, 4284, 4348, 4411, 4473, 4534, 4594, 4653, 4711, 4768, 4824, 4879, 4933, 4986, 5038, 5089, 5139, 5188, 5236, 5283, 5329, 5374, 5418, 5461, 5503, 5544, 5584, 5623, 5661, 5698, 5734, 5769, 5803, 5836, 5868, 5899, 5929, 5958, 5986, 6013, 6039, 6064, 6088, 6111, 6133, 6154, 6174, 6193, 6211, 6228, 6244, 6259, 6273, 6286, 6298, 6309, 6319, 6328, 6336, 6343, 6349, 6354, 6358, 6361]
private def rIL_ug8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526, 555, 585, 615, 646, 677, 709, 741, 774, 807, 841, 875, 910, 945, 981, 1017, 1054, 1091, 1129, 1167, 1206, 1245, 1285, 1325, 1366, 1407, 1449, 1491, 1534, 1577, 1621, 1665, 1710, 1755, 1801, 1847, 1894, 1941, 1989, 2037, 2086, 2135, 2185, 2235, 2286, 2337, 2389, 2441, 2494, 2547, 2601, 2655, 2710, 2765, 2821, 2877, 2934, 2991, 3049, 3107, 3166, 3225, 3285, 3345, 3406, 3467, 3529, 3591, 3654, 3717, 3781, 3845, 3910, 3975, 4041, 4107, 4174, 4241, 4309, 4377, 4446, 4515, 4585, 4655, 4726, 4797, 4869, 4941, 5014, 5087, 5161, 5235, 5310, 5385, 5461, 5537, 5614, 5691, 5769, 5847, 5926, 6005, 6085, 6165, 6246, 6327]
private theorem cMF_ug8 : cFastB 158 157 73 649 157 158 = 6363 := by decide +kernel
private theorem root_ug8 : Nat.sqrt 6363 = 79 := by decide +kernel
private theorem cm_ug8 : buildCMid 158 157 73 649 (nmin (491 + 1) 157) 0 = cML_ug8 := by decide +kernel
private theorem rl_ug8 : buildRInf 14 6363 200 1 = rIL_ug8 := by decide +kernel
private theorem ug8_0 : pluckerChunk 491 158 157 73 649 14 79 cML_ug8 rIL_ug8 6363 26 781 0 0 = (805490, 13548170) := by decide +kernel
private theorem ug8_1 : pluckerChunk 491 158 157 73 649 14 79 cML_ug8 rIL_ug8 6363 26 755 805490 13548170 = (5789430, 109965003) := by decide +kernel
private theorem ug8_2 : pluckerChunk 491 158 157 73 649 14 79 cML_ug8 rIL_ug8 6363 26 729 5789430 109965003 = (18504369, 392079774) := by decide +kernel
private theorem ug8_3 : pluckerChunk 491 158 157 73 649 14 79 cML_ug8 rIL_ug8 6363 26 703 18504369 392079774 = (42083961, 984715938) := by decide +kernel
private theorem ug8_4 : pluckerChunk 491 158 157 73 649 14 79 cML_ug8 rIL_ug8 6363 26 677 42083961 984715938 = (79242966, 2030620184) := by decide +kernel
private theorem ug8_5 : pluckerChunk 491 158 157 73 649 14 79 cML_ug8 rIL_ug8 6363 26 651 79242966 2030620184 = (132248169, 3686357329) := by decide +kernel
private theorem ug8_6 : pluckerChunk 491 158 157 73 649 14 79 cML_ug8 rIL_ug8 6363 26 625 132248169 3686357329 = (194148510, 6101439913) := by decide +kernel
private theorem ug8_7 : pluckerChunk 491 158 157 73 649 14 79 cML_ug8 rIL_ug8 6363 26 599 194148510 6101439913 = (253333250, 9391104622) := by decide +kernel
private theorem ug8_8 : pluckerChunk 491 158 157 73 649 14 79 cML_ug8 rIL_ug8 6363 26 573 253333250 9391104622 = (309095322, 13626591298) := by decide +kernel
private theorem ug8_9 : pluckerChunk 491 158 157 73 649 14 79 cML_ug8 rIL_ug8 6363 26 547 309095322 13626591298 = (360958190, 18775241289) := by decide +kernel
private theorem ug8_10 : pluckerChunk 491 158 157 73 649 14 79 cML_ug8 rIL_ug8 6363 26 521 360958190 18775241289 = (408626672, 24709955641) := by decide +kernel
private theorem ug8_11 : pluckerChunk 491 158 157 73 649 14 79 cML_ug8 rIL_ug8 6363 26 495 408626672 24709955641 = (451997909, 31234339208) := by decide +kernel
private theorem ug8_12 : pluckerChunk 491 158 157 73 649 14 79 cML_ug8 rIL_ug8 6363 26 469 451997909 31234339208 = (491067758, 38125664363) := by decide +kernel
private theorem ug8_13 : pluckerChunk 491 158 157 73 649 14 79 cML_ug8 rIL_ug8 6363 26 443 491067758 38125664363 = (525836219, 45160258930) := by decide +kernel
private theorem ug8_14 : pluckerChunk 491 158 157 73 649 14 79 cML_ug8 rIL_ug8 6363 26 417 525836219 45160258930 = (556303292, 52114450733) := by decide +kernel
private theorem ug8_15 : pluckerChunk 491 158 157 73 649 14 79 cML_ug8 rIL_ug8 6363 26 391 556303292 52114450733 = (582468977, 58764567596) := by decide +kernel
private theorem ug8_16 : pluckerChunk 491 158 157 73 649 14 79 cML_ug8 rIL_ug8 6363 26 365 582468977 58764567596 = (604333274, 64886937343) := by decide +kernel
private theorem ug8_17 : pluckerChunk 491 158 157 73 649 14 79 cML_ug8 rIL_ug8 6363 26 339 604333274 64886937343 = (621896183, 70257887798) := by decide +kernel
private theorem ug8_18 : pluckerChunk 491 158 157 73 649 14 79 cML_ug8 rIL_ug8 6363 26 313 621896183 70257887798 = (635162923, 74655549842) := by decide +kernel
private theorem ug8_19 : pluckerChunk 491 158 157 73 649 14 79 cML_ug8 rIL_ug8 6363 26 287 635162923 74655549842 = (644304107, 77919355876) := by decide +kernel
private theorem ug8_20 : pluckerChunk 491 158 157 73 649 14 79 cML_ug8 rIL_ug8 6363 26 261 644304107 77919355876 = (649825987, 80033286527) := by decide +kernel
private theorem ug8_21 : pluckerChunk 491 158 157 73 649 14 79 cML_ug8 rIL_ug8 6363 26 235 649825987 80033286527 = (652475543, 81118547023) := by decide +kernel
private theorem ug8_22 : pluckerChunk 491 158 157 73 649 14 79 cML_ug8 rIL_ug8 6363 26 209 652475543 81118547023 = (653228243, 81448507925) := by decide +kernel
private theorem ug8_23 : pluckerChunk 491 158 157 73 649 14 79 cML_ug8 rIL_ug8 6363 26 183 653228243 81448507925 = (653260583, 81463645611) := by decide +kernel
private theorem ug8_24 : pluckerChunk 491 158 157 73 649 14 79 cML_ug8 rIL_ug8 6363 26 157 653260583 81463645611 = (653260583, 81463645611) := by decide +kernel
private theorem ug8_25 : pluckerChunk 491 158 157 73 649 14 79 cML_ug8 rIL_ug8 6363 26 131 653260583 81463645611 = (653260583, 81463645611) := by decide +kernel
private theorem ug8_26 : pluckerChunk 491 158 157 73 649 14 79 cML_ug8 rIL_ug8 6363 26 105 653260583 81463645611 = (653260583, 81463645611) := by decide +kernel
private theorem ug8_27 : pluckerChunk 491 158 157 73 649 14 79 cML_ug8 rIL_ug8 6363 26 79 653260583 81463645611 = (653260583, 81463645611) := by decide +kernel
private theorem ug8_28 : pluckerChunk 491 158 157 73 649 14 79 cML_ug8 rIL_ug8 6363 26 53 653260583 81463645611 = (653260583, 81463645611) := by decide +kernel
private theorem ug8_29 : pluckerChunk 491 158 157 73 649 14 79 cML_ug8 rIL_ug8 6363 26 27 653260583 81463645611 = (653260583, 81463645611) := by decide +kernel
private theorem ug8_30 : pluckerChunk 491 158 157 73 649 14 79 cML_ug8 rIL_ug8 6363 26 1 653260583 81463645611 = (653260583, 81463645611) := by decide +kernel
private theorem ug8_31 : pluckerChunk 491 158 157 73 649 14 79 cML_ug8 rIL_ug8 6363 1 0 653260583 81463645611 = (653260583, 81463645611) := by decide +kernel
private theorem ug8 : pluckerUGFast 491 158 157 73 649 14 = (653260583, 81463645611) := by
  apply pluckerUGFast_of_chunk cMF_ug8 root_ug8 cm_ug8 rl_ug8
  rw [show 158 + 649 = 26 + 781 by decide, pluckerChunk_add, Nat.zero_add, ug8_0]
  rw [show 781 = 26 + 755 by decide, pluckerChunk_add, Nat.zero_add, ug8_1]
  rw [show 755 = 26 + 729 by decide, pluckerChunk_add, Nat.zero_add, ug8_2]
  rw [show 729 = 26 + 703 by decide, pluckerChunk_add, Nat.zero_add, ug8_3]
  rw [show 703 = 26 + 677 by decide, pluckerChunk_add, Nat.zero_add, ug8_4]
  rw [show 677 = 26 + 651 by decide, pluckerChunk_add, Nat.zero_add, ug8_5]
  rw [show 651 = 26 + 625 by decide, pluckerChunk_add, Nat.zero_add, ug8_6]
  rw [show 625 = 26 + 599 by decide, pluckerChunk_add, Nat.zero_add, ug8_7]
  rw [show 599 = 26 + 573 by decide, pluckerChunk_add, Nat.zero_add, ug8_8]
  rw [show 573 = 26 + 547 by decide, pluckerChunk_add, Nat.zero_add, ug8_9]
  rw [show 547 = 26 + 521 by decide, pluckerChunk_add, Nat.zero_add, ug8_10]
  rw [show 521 = 26 + 495 by decide, pluckerChunk_add, Nat.zero_add, ug8_11]
  rw [show 495 = 26 + 469 by decide, pluckerChunk_add, Nat.zero_add, ug8_12]
  rw [show 469 = 26 + 443 by decide, pluckerChunk_add, Nat.zero_add, ug8_13]
  rw [show 443 = 26 + 417 by decide, pluckerChunk_add, Nat.zero_add, ug8_14]
  rw [show 417 = 26 + 391 by decide, pluckerChunk_add, Nat.zero_add, ug8_15]
  rw [show 391 = 26 + 365 by decide, pluckerChunk_add, Nat.zero_add, ug8_16]
  rw [show 365 = 26 + 339 by decide, pluckerChunk_add, Nat.zero_add, ug8_17]
  rw [show 339 = 26 + 313 by decide, pluckerChunk_add, Nat.zero_add, ug8_18]
  rw [show 313 = 26 + 287 by decide, pluckerChunk_add, Nat.zero_add, ug8_19]
  rw [show 287 = 26 + 261 by decide, pluckerChunk_add, Nat.zero_add, ug8_20]
  rw [show 261 = 26 + 235 by decide, pluckerChunk_add, Nat.zero_add, ug8_21]
  rw [show 235 = 26 + 209 by decide, pluckerChunk_add, Nat.zero_add, ug8_22]
  rw [show 209 = 26 + 183 by decide, pluckerChunk_add, Nat.zero_add, ug8_23]
  rw [show 183 = 26 + 157 by decide, pluckerChunk_add, Nat.zero_add, ug8_24]
  rw [show 157 = 26 + 131 by decide, pluckerChunk_add, Nat.zero_add, ug8_25]
  rw [show 131 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, ug8_26]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, ug8_27]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, ug8_28]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, ug8_29]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, ug8_30]
  exact ug8_31
private theorem row8 : rowCheck 3639 3655 1 ⟨361,491,158,157,73,14,863152⟩ = true :=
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
private theorem row9 : rowCheck 3639 3655 1 ⟨265,361,116,116,57,4,1725⟩ = true :=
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
private theorem row10 : rowCheck 3639 3655 2 ⟨47,64,20,20,9,2,69⟩ = true :=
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
private theorem row11 : rowCheck 3639 3655 2 ⟨47,64,20,20,9,1,54⟩ = true :=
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
private theorem row12 : skewCheck 3639 3655 25000 12 ⟨149,203,63,63,25,48,146⟩ = true :=
  skewCheck_of_vals stats12 rank12 skew12 ug12 (by decide +kernel)

private theorem stats13 : triStatsFast 133 40 40 15 = (47424, 3611816, 1194400) := by decide +kernel
private theorem rank13_0 : triRankChunk 97 40 40 15 70 64 0 = 310020 := by decide +kernel
private theorem rank13_1 : triRankChunk 97 40 40 15 64 0 310020 = 1342078 := by decide +kernel
private theorem rank13 : triRankFastB 97 133 40 40 15 = 1342078 := by
  apply triRankFastB_of_chunk
  rw [show 133 + 1 = 70 + 64 by decide, triRankChunk_add, Nat.zero_add, rank13_0]
  exact rank13_1
private def cML_ug13 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 280, 296, 311, 325, 338, 350, 361, 371, 380, 388, 395, 401, 406, 410, 413, 415]
private def rIL_ug13 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391]
private theorem cMF_ug13 : cFastB 40 40 15 173 40 40 = 416 := by decide +kernel
private theorem root_ug13 : Nat.sqrt 416 = 20 := by decide +kernel
private theorem cm_ug13 : buildCMid 40 40 15 173 (nmin (133 + 1) 40) 0 = cML_ug13 := by decide +kernel
private theorem rl_ug13 : buildRInf 19 416 200 1 = rIL_ug13 := by decide +kernel
private theorem ug13_0 : pluckerChunk 133 40 40 15 173 19 20 cML_ug13 rIL_ug13 416 26 187 0 0 = (177863, 3884712) := by decide +kernel
private theorem ug13_1 : pluckerChunk 133 40 40 15 173 19 20 cML_ug13 rIL_ug13 416 26 161 177863 3884712 = (984860, 25826206) := by decide +kernel
private theorem ug13_2 : pluckerChunk 133 40 40 15 173 19 20 cML_ug13 rIL_ug13 416 26 135 984860 25826206 = (1684884, 59962932) := by decide +kernel
private theorem ug13_3 : pluckerChunk 133 40 40 15 173 19 20 cML_ug13 rIL_ug13 416 26 109 1684884 59962932 = (2103692, 91130666) := by decide +kernel
private theorem ug13_4 : pluckerChunk 133 40 40 15 173 19 20 cML_ug13 rIL_ug13 416 26 83 2103692 91130666 = (2245380, 105135031) := by decide +kernel
private theorem ug13_5 : pluckerChunk 133 40 40 15 173 19 20 cML_ug13 rIL_ug13 416 26 57 2245380 105135031 = (2247765, 105426414) := by decide +kernel
private theorem ug13_6 : pluckerChunk 133 40 40 15 173 19 20 cML_ug13 rIL_ug13 416 26 31 2247765 105426414 = (2247765, 105426414) := by decide +kernel
private theorem ug13_7 : pluckerChunk 133 40 40 15 173 19 20 cML_ug13 rIL_ug13 416 26 5 2247765 105426414 = (2247765, 105426414) := by decide +kernel
private theorem ug13_8 : pluckerChunk 133 40 40 15 173 19 20 cML_ug13 rIL_ug13 416 5 0 2247765 105426414 = (2247765, 105426414) := by decide +kernel
private theorem ug13 : pluckerUGFast 133 40 40 15 173 19 = (2247765, 105426414) := by
  apply pluckerUGFast_of_chunk cMF_ug13 root_ug13 cm_ug13 rl_ug13
  rw [show 40 + 173 = 26 + 187 by decide, pluckerChunk_add, Nat.zero_add, ug13_0]
  rw [show 187 = 26 + 161 by decide, pluckerChunk_add, Nat.zero_add, ug13_1]
  rw [show 161 = 26 + 135 by decide, pluckerChunk_add, Nat.zero_add, ug13_2]
  rw [show 135 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, ug13_3]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, ug13_4]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, ug13_5]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, ug13_6]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, ug13_7]
  exact ug13_8
private def cML_skew13 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 280, 296, 311, 325, 338, 350, 361, 371, 380, 388, 395, 401, 406, 410, 413, 415]
private def rIL_skew13 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396]
private theorem cMF_skew13 : cFastB 40 40 15 173 40 40 = 416 := by decide +kernel
private theorem root_skew13 : Nat.sqrt 416 = 20 := by decide +kernel
private theorem cm_skew13 : buildCMid 40 40 15 173 (nmin (133 + 1) 40) 0 = cML_skew13 := by decide +kernel
private theorem rl_skew13 : buildRInf 15 416 200 1 = rIL_skew13 := by decide +kernel
private theorem skew13_0 : pluckerChunk 133 40 40 15 173 15 20 cML_skew13 rIL_skew13 416 26 187 0 0 = (184779, 3296460) := by decide +kernel
private theorem skew13_1 : pluckerChunk 133 40 40 15 173 15 20 cML_skew13 rIL_skew13 416 26 161 184779 3296460 = (1029209, 22803756) := by decide +kernel
private theorem skew13_2 : pluckerChunk 133 40 40 15 173 15 20 cML_skew13 rIL_skew13 416 26 135 1029209 22803756 = (1774941, 56026192) := by decide +kernel
private theorem skew13_3 : pluckerChunk 133 40 40 15 173 15 20 cML_skew13 rIL_skew13 416 26 109 1774941 56026192 = (2239457, 88656452) := by decide +kernel
private theorem skew13_4 : pluckerChunk 133 40 40 15 173 15 20 cML_skew13 rIL_skew13 416 26 83 2239457 88656452 = (2424053, 106201406) := by decide +kernel
private theorem skew13_5 : pluckerChunk 133 40 40 15 173 15 20 cML_skew13 rIL_skew13 416 26 57 2424053 106201406 = (2433035, 107256455) := by decide +kernel
private theorem skew13_6 : pluckerChunk 133 40 40 15 173 15 20 cML_skew13 rIL_skew13 416 26 31 2433035 107256455 = (2433035, 107256455) := by decide +kernel
private theorem skew13_7 : pluckerChunk 133 40 40 15 173 15 20 cML_skew13 rIL_skew13 416 26 5 2433035 107256455 = (2433035, 107256455) := by decide +kernel
private theorem skew13_8 : pluckerChunk 133 40 40 15 173 15 20 cML_skew13 rIL_skew13 416 5 0 2433035 107256455 = (2433035, 107256455) := by decide +kernel
private theorem skew13 : pluckerUGFast 133 40 40 15 173 15 = (2433035, 107256455) := by
  apply pluckerUGFast_of_chunk cMF_skew13 root_skew13 cm_skew13 rl_skew13
  rw [show 40 + 173 = 26 + 187 by decide, pluckerChunk_add, Nat.zero_add, skew13_0]
  rw [show 187 = 26 + 161 by decide, pluckerChunk_add, Nat.zero_add, skew13_1]
  rw [show 161 = 26 + 135 by decide, pluckerChunk_add, Nat.zero_add, skew13_2]
  rw [show 135 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, skew13_3]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, skew13_4]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, skew13_5]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, skew13_6]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, skew13_7]
  exact skew13_8
private theorem row13 : skewCheck 3639 3655 25000 15 ⟨97,133,40,40,15,19,139⟩ = true :=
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
private theorem row14 : skewCheck 3639 3655 25000 23 ⟨150,205,61,61,23,37,189⟩ = true :=
  skewCheck_of_vals stats14 rank14 skew14 ug14 (by decide +kernel)

theorem win22_skewI : skewCheck win22.lo win22.hi 25000 win22.mI win22.skI = true := row12
theorem win22_skewT : skewCheck win22.lo win22.hi 25000 win22.mT win22.skT = true := row13
theorem win22_skewU : skewCheck win22.lo win22.hi 25000 win22.mU win22.skU = true := row14
theorem win22_ok : windowCheck win22 = true :=
  windowCheck_of_rows (W := win22) (by decide) (by decide) (by decide) row0 row0 row0 row0 row0 row0 row6 row7 row8 row9 row10 row11
end Koala7000.MiddleBanks
