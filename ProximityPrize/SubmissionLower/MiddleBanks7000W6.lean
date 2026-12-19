import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 738, 774, 810, 846, 881, 915, 948, 980, 1011, 1041, 1070, 1098, 1125, 1151, 1176, 1200, 1223, 1245, 1266, 1286, 1305, 1323, 1340, 1356, 1371, 1385, 1398, 1410, 1421, 1431, 1440, 1448, 1455, 1461, 1466, 1470, 1473, 1475]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138, 1172, 1207, 1242, 1278, 1314, 1351, 1388, 1426, 1464]
private theorem hMF_o4 : cFastB 75 75 35 312 75 75 = 1476 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1476 = 38 := by decide +kernel
private theorem hML_o4 : buildCMid 75 75 35 312 (nmin (237 + 1) 75) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 3 1476 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 237 75 75 35 = (295938, 40434528, 14352780) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 174 75 75 35 80 158 0 = 928971 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 174 75 75 35 80 78 928971 = 7782371 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 174 75 75 35 78 0 7782371 = 14944415 := by decide +kernel
private theorem hTR_o4 : triRankFastB 174 237 75 75 35 = 14944415 := by
  apply triRankFastB_of_chunk
  rw [show 237 + 1 = 80 + 158 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 158 = 80 + 78 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 237 75 75 35 312 3 38 cML_o4 rIL_o4 1476 40 347 0 0 = (1287951, 9020163) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 237 75 75 35 312 3 38 cML_o4 rIL_o4 1476 40 307 1287951 9020163 = (8857771, 93168415) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 237 75 75 35 312 3 38 cML_o4 rIL_o4 1476 40 267 8857771 93168415 = (19125730, 363443254) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 237 75 75 35 312 3 38 cML_o4 rIL_o4 1476 40 227 19125730 363443254 = (27331968, 858775077) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 237 75 75 35 312 3 38 cML_o4 rIL_o4 1476 40 187 27331968 858775077 = (33182888, 1442345877) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 237 75 75 35 312 3 38 cML_o4 rIL_o4 1476 40 147 33182888 1442345877 = (36672288, 1926038357) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 237 75 75 35 312 3 38 cML_o4 rIL_o4 1476 40 107 36672288 1926038357 = (37944018, 2149085419) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 237 75 75 35 312 3 38 cML_o4 rIL_o4 1476 40 67 37944018 2149085419 = (38029232, 2166852435) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 237 75 75 35 312 3 38 cML_o4 rIL_o4 1476 40 27 38029232 2166852435 = (38029232, 2166852435) := by decide +kernel
private theorem hPK_o4_9 : pluckerChunk 237 75 75 35 312 3 38 cML_o4 rIL_o4 1476 27 0 38029232 2166852435 = (38029232, 2166852435) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 237 75 75 35 312 3 = (38029232, 2166852435) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 75 + 312 = 40 + 347 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 347 = 40 + 307 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 307 = 40 + 267 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 267 = 40 + 227 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 227 = 40 + 187 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 187 = 40 + 147 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 147 = 40 + 107 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 107 = 40 + 67 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  rw [show 67 = 40 + 27 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_8]
  exact hPK_o4_9
private theorem row_o4_ok : rowCheck win6.lo win6.hi 1 (win6.ones 4) = true := by
  change rowCheck 3051 3300 1 ⟨174, 237, 75, 75, 35, 3, 112585⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 945, 987, 1029, 1071, 1113, 1155, 1196, 1236, 1275, 1313, 1350, 1386, 1421, 1455, 1488, 1520, 1551, 1581, 1610, 1638, 1665, 1691, 1716, 1740, 1763, 1785, 1806, 1826, 1845, 1863, 1880, 1896, 1911, 1925, 1938, 1950, 1961, 1971, 1980, 1988, 1995, 2001, 2006, 2010, 2013, 2015]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266, 1302, 1339, 1376, 1414, 1452, 1491, 1530, 1570, 1610, 1651, 1692, 1734, 1776, 1819, 1862, 1906, 1950, 1995]
private theorem hMF_o6 : cFastB 88 88 41 366 88 88 = 2016 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 2016 = 44 := by decide +kernel
private theorem hML_o6 : buildCMid 88 88 41 366 (nmin (278 + 1) 88) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 4 2016 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 278 88 88 41 = (473760, 75933816, 26974297) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 204 88 88 41 80 199 0 = 1058243 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 204 88 88 41 80 119 1058243 = 9067079 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 204 88 88 41 80 39 9067079 = 26135397 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 204 88 88 41 39 0 26135397 = 28006227 := by decide +kernel
private theorem hTR_o6 : triRankFastB 204 278 88 88 41 = 28006227 := by
  apply triRankFastB_of_chunk
  rw [show 278 + 1 = 80 + 199 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 199 = 80 + 119 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 119 = 80 + 39 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  exact hTR_o6_3
private theorem hPK_o6_0 : pluckerChunk 278 88 88 41 366 4 44 cML_o6 rIL_o6 2016 40 414 0 0 = (1525951, 12205674) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 278 88 88 41 366 4 44 cML_o6 rIL_o6 2016 40 374 1525951 12205674 = (10739991, 122523384) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 278 88 88 41 366 4 44 cML_o6 rIL_o6 2016 40 334 10739991 122523384 = (27690487, 483646865) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 278 88 88 41 366 4 44 cML_o6 rIL_o6 2016 40 294 27690487 483646865 = (42600879, 1220268050) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 278 88 88 41 366 4 44 cML_o6 rIL_o6 2016 40 254 42600879 1220268050 = (54382564, 2253642082) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 278 88 88 41 366 4 44 cML_o6 rIL_o6 2016 40 214 54382564 2253642082 = (62938684, 3342509402) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 278 88 88 41 366 4 44 cML_o6 rIL_o6 2016 40 174 62938684 3342509402 = (68269285, 4228841631) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 278 88 88 41 366 4 44 cML_o6 rIL_o6 2016 40 134 68269285 4228841631 = (70530555, 4689574350) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 278 88 88 41 366 4 44 cML_o6 rIL_o6 2016 40 94 70530555 4689574350 = (70833924, 4761852836) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 278 88 88 41 366 4 44 cML_o6 rIL_o6 2016 40 54 70833924 4761852836 = (70833924, 4761852836) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 278 88 88 41 366 4 44 cML_o6 rIL_o6 2016 40 14 70833924 4761852836 = (70833924, 4761852836) := by decide +kernel
private theorem hPK_o6_11 : pluckerChunk 278 88 88 41 366 4 44 cML_o6 rIL_o6 2016 14 0 70833924 4761852836 = (70833924, 4761852836) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 278 88 88 41 366 4 = (70833924, 4761852836) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 88 + 366 = 40 + 414 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 414 = 40 + 374 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 374 = 40 + 334 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 334 = 40 + 294 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 294 = 40 + 254 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 254 = 40 + 214 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 214 = 40 + 174 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 174 = 40 + 134 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 134 = 40 + 94 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 94 = 40 + 54 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  rw [show 54 = 40 + 14 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_10]
  exact hPK_o6_11
private theorem row_o6_ok : rowCheck win6.lo win6.hi 1 (win6.ones 6) = true := by
  change rowCheck 3051 3300 1 ⟨204, 278, 88, 88, 41, 4, 4129⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1274, 1323, 1372, 1421, 1470, 1518, 1565, 1611, 1656, 1700, 1743, 1785, 1826, 1866, 1905, 1943, 1980, 2016, 2051, 2085, 2118, 2150, 2181, 2211, 2240, 2268, 2295, 2321, 2346, 2370, 2393, 2415, 2436, 2456, 2475, 2493, 2510, 2526, 2541, 2555, 2568, 2580, 2591, 2601, 2610, 2618, 2625, 2631, 2636, 2640, 2643]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852, 1896, 1941, 1986, 2032, 2078, 2125, 2172, 2220, 2268, 2317, 2366, 2416, 2466, 2517, 2568, 2620]
private theorem hMF_o7 : cFastB 101 100 48 418 100 101 = 2645 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 2645 = 51 := by decide +kernel
private theorem hML_o7 : buildCMid 101 100 48 418 (nmin (317 + 1) 100) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 2645 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 317 101 100 48 = (707588, 129427837, 46294598) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 233 101 100 48 50 268 0 = 301557 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 233 101 100 48 50 218 301557 = 2447404 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 233 101 100 48 50 168 2447404 = 8564149 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 233 101 100 48 50 118 8564149 = 20560113 := by decide +kernel
private theorem hTR_o7_4 : triRankChunk 233 101 100 48 50 68 20560113 = 38118590 := by decide +kernel
private theorem hTR_o7_5 : triRankChunk 233 101 100 48 50 18 38118590 = 47549695 := by decide +kernel
private theorem hTR_o7_6 : triRankChunk 233 101 100 48 18 0 47549695 = 47800780 := by decide +kernel
private theorem hTR_o7 : triRankFastB 233 317 101 100 48 = 47800780 := by
  apply triRankFastB_of_chunk
  rw [show 317 + 1 = 50 + 268 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 268 = 50 + 218 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 218 = 50 + 168 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  rw [show 168 = 50 + 118 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_3]
  rw [show 118 = 50 + 68 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_4]
  rw [show 68 = 50 + 18 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_5]
  exact hTR_o7_6
private theorem hPK_o7_0 : pluckerChunk 317 101 100 48 418 7 51 cML_o7 rIL_o7 2645 28 491 0 0 = (636135, 6354881) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 317 101 100 48 418 7 51 cML_o7 rIL_o7 2645 28 463 636135 6354881 = (4514807, 55745365) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 317 101 100 48 418 7 51 cML_o7 rIL_o7 2645 28 435 4514807 55745365 = (14179704, 208967761) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 317 101 100 48 418 7 51 cML_o7 rIL_o7 2645 28 407 14179704 208967761 = (30888609, 541724643) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 317 101 100 48 418 7 51 cML_o7 rIL_o7 2645 28 379 30888609 541724643 = (48212986, 1125461824) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 317 101 100 48 418 7 51 cML_o7 rIL_o7 2645 28 351 48212986 1125461824 = (63862741, 2000166532) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 317 101 100 48 418 7 51 cML_o7 rIL_o7 2645 28 323 63862741 2000166532 = (77522996, 3127379697) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 317 101 100 48 418 7 51 cML_o7 rIL_o7 2645 28 295 77522996 3127379697 = (89111454, 4406573123) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 317 101 100 48 418 7 51 cML_o7 rIL_o7 2645 28 267 89111454 4406573123 = (98626232, 5721908165) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 317 101 100 48 418 7 51 cML_o7 rIL_o7 2645 28 239 98626232 5721908165 = (106067330, 6957258743) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 317 101 100 48 418 7 51 cML_o7 rIL_o7 2645 28 211 106067330 6957258743 = (111434748, 7996498777) := by decide +kernel
private theorem hPK_o7_11 : pluckerChunk 317 101 100 48 418 7 51 cML_o7 rIL_o7 2645 28 183 111434748 7996498777 = (114752202, 8729089618) := by decide +kernel
private theorem hPK_o7_12 : pluckerChunk 317 101 100 48 418 7 51 cML_o7 rIL_o7 2645 28 155 114752202 8729089618 = (116285405, 9109021702) := by decide +kernel
private theorem hPK_o7_13 : pluckerChunk 317 101 100 48 418 7 51 cML_o7 rIL_o7 2645 28 127 116285405 9109021702 = (116637708, 9205966434) := by decide +kernel
private theorem hPK_o7_14 : pluckerChunk 317 101 100 48 418 7 51 cML_o7 rIL_o7 2645 28 99 116637708 9205966434 = (116641274, 9207052386) := by decide +kernel
private theorem hPK_o7_15 : pluckerChunk 317 101 100 48 418 7 51 cML_o7 rIL_o7 2645 28 71 116641274 9207052386 = (116641274, 9207052386) := by decide +kernel
private theorem hPK_o7_16 : pluckerChunk 317 101 100 48 418 7 51 cML_o7 rIL_o7 2645 28 43 116641274 9207052386 = (116641274, 9207052386) := by decide +kernel
private theorem hPK_o7_17 : pluckerChunk 317 101 100 48 418 7 51 cML_o7 rIL_o7 2645 28 15 116641274 9207052386 = (116641274, 9207052386) := by decide +kernel
private theorem hPK_o7_18 : pluckerChunk 317 101 100 48 418 7 51 cML_o7 rIL_o7 2645 15 0 116641274 9207052386 = (116641274, 9207052386) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 317 101 100 48 418 7 = (116641274, 9207052386) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 101 + 418 = 28 + 491 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 491 = 28 + 463 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 463 = 28 + 435 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 435 = 28 + 407 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 407 = 28 + 379 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 379 = 28 + 351 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 351 = 28 + 323 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 323 = 28 + 295 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 295 = 28 + 267 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 267 = 28 + 239 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  rw [show 239 = 28 + 211 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_10]
  rw [show 211 = 28 + 183 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_11]
  rw [show 183 = 28 + 155 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_12]
  rw [show 155 = 28 + 127 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_13]
  rw [show 127 = 28 + 99 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_14]
  rw [show 99 = 28 + 71 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_15]
  rw [show 71 = 28 + 43 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_16]
  rw [show 43 = 28 + 15 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_17]
  exact hPK_o7_18
private theorem row_o7_ok : rowCheck win6.lo win6.hi 1 (win6.ones 7) = true := by
  change rowCheck 3051 3300 1 ⟨233, 317, 101, 100, 48, 7, 165186⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1890, 1950, 2010, 2070, 2130, 2190, 2250, 2310, 2369, 2427, 2484, 2540, 2595, 2649, 2702, 2754, 2805, 2855, 2904, 2952, 2999, 3045, 3090, 3134, 3177, 3219, 3260, 3300, 3339, 3377, 3414, 3450, 3485, 3519, 3552, 3584, 3615, 3645, 3674, 3702, 3729, 3755, 3780, 3804, 3827, 3849, 3870, 3890, 3909, 3927, 3944, 3960, 3975, 3989, 4002, 4014, 4025, 4035, 4044, 4052, 4059, 4065, 4070, 4074, 4077, 4079]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308, 331, 354, 378, 402, 427, 452, 478, 504, 531, 558, 586, 614, 643, 672, 702, 732, 763, 794, 826, 858, 891, 924, 958, 992, 1027, 1062, 1098, 1134, 1171, 1208, 1246, 1284, 1323, 1362, 1402, 1442, 1483, 1524, 1566, 1608, 1651, 1694, 1738, 1782, 1827, 1872, 1918, 1964, 2011, 2058, 2106, 2154, 2203, 2252, 2302, 2352, 2403, 2454, 2506, 2558, 2611, 2664, 2718, 2772, 2827, 2882, 2938, 2994, 3051, 3108, 3166, 3224, 3283, 3342, 3402, 3462, 3523, 3584, 3646, 3708, 3771, 3834, 3898, 3962, 4027]
private theorem hMF_o8 : cFastB 126 126 59 516 126 126 = 4080 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 4080 = 63 := by decide +kernel
private theorem hML_o8 : buildCMid 126 126 59 516 (nmin (390 + 1) 126) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 11 4080 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 390 126 126 59 = (1338240, 301713620, 109187000) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 287 126 126 59 50 341 0 = 421952 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 287 126 126 59 50 291 421952 = 3131380 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 287 126 126 59 50 241 3131380 = 10754141 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 287 126 126 59 50 191 10754141 = 25936525 := by decide +kernel
private theorem hTR_o8_4 : triRankChunk 287 126 126 59 50 141 25936525 = 50736110 := by decide +kernel
private theorem hTR_o8_5 : triRankChunk 287 126 126 59 50 91 50736110 = 84265235 := by decide +kernel
private theorem hTR_o8_6 : triRankChunk 287 126 126 59 50 41 84265235 = 107995733 := by decide +kernel
private theorem hTR_o8_7 : triRankChunk 287 126 126 59 41 0 107995733 = 111167370 := by decide +kernel
private theorem hTR_o8 : triRankFastB 287 390 126 126 59 = 111167370 := by
  apply triRankFastB_of_chunk
  rw [show 390 + 1 = 50 + 341 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 341 = 50 + 291 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 291 = 50 + 241 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  rw [show 241 = 50 + 191 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_3]
  rw [show 191 = 50 + 141 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_4]
  rw [show 141 = 50 + 91 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_5]
  rw [show 91 = 50 + 41 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_6]
  exact hTR_o8_7
private theorem hPK_o8_0 : pluckerChunk 390 126 126 59 516 11 63 cML_o8 rIL_o8 4080 28 614 0 0 = (783450, 10958726) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 390 126 126 59 516 11 63 cML_o8 rIL_o8 4080 28 586 783450 10958726 = (5607353, 91615494) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 390 126 126 59 516 11 63 cML_o8 rIL_o8 4080 28 558 5607353 91615494 = (17772741, 332632309) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 390 126 126 59 516 11 63 cML_o8 rIL_o8 4080 28 530 17772741 332632309 = (40017211, 845063016) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 390 126 126 59 516 11 63 cML_o8 rIL_o8 4080 28 502 40017211 845063016 = (72667011, 1751876490) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 390 126 126 59 516 11 63 cML_o8 rIL_o8 4080 28 474 72667011 1751876490 = (105239554, 3155637856) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 390 126 126 59 516 11 63 cML_o8 rIL_o8 4080 28 446 105239554 3155637856 = (135242347, 5112460180) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 390 126 126 59 516 11 63 cML_o8 rIL_o8 4080 28 418 135242347 5112460180 = (162245136, 7575939726) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 390 126 126 59 516 11 63 cML_o8 rIL_o8 4080 28 390 162245136 7575939726 = (186065828, 10410517878) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 390 126 126 59 516 11 63 cML_o8 rIL_o8 4080 28 362 186065828 10410517878 = (206687800, 13440310462) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 390 126 126 59 516 11 63 cML_o8 rIL_o8 4080 28 334 206687800 13440310462 = (224111052, 16486189158) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 390 126 126 59 516 11 63 cML_o8 rIL_o8 4080 28 306 224111052 16486189158 = (238335584, 19369025646) := by decide +kernel
private theorem hPK_o8_12 : pluckerChunk 390 126 126 59 516 11 63 cML_o8 rIL_o8 4080 28 278 238335584 19369025646 = (249361396, 21909691606) := by decide +kernel
private theorem hPK_o8_13 : pluckerChunk 390 126 126 59 516 11 63 cML_o8 rIL_o8 4080 28 250 249361396 21909691606 = (257190273, 23929545561) := by decide +kernel
private theorem hPK_o8_14 : pluckerChunk 390 126 126 59 516 11 63 cML_o8 rIL_o8 4080 28 222 257190273 23929545561 = (261962005, 25291109431) := by decide +kernel
private theorem hPK_o8_15 : pluckerChunk 390 126 126 59 516 11 63 cML_o8 rIL_o8 4080 28 194 261962005 25291109431 = (264208081, 25994022627) := by decide +kernel
private theorem hPK_o8_16 : pluckerChunk 390 126 126 59 516 11 63 cML_o8 rIL_o8 4080 28 166 264208081 25994022627 = (264784629, 26191087967) := by decide +kernel
private theorem hPK_o8_17 : pluckerChunk 390 126 126 59 516 11 63 cML_o8 rIL_o8 4080 28 138 264784629 26191087967 = (264798069, 26196087322) := by decide +kernel
private theorem hPK_o8_18 : pluckerChunk 390 126 126 59 516 11 63 cML_o8 rIL_o8 4080 28 110 264798069 26196087322 = (264798069, 26196087322) := by decide +kernel
private theorem hPK_o8_19 : pluckerChunk 390 126 126 59 516 11 63 cML_o8 rIL_o8 4080 28 82 264798069 26196087322 = (264798069, 26196087322) := by decide +kernel
private theorem hPK_o8_20 : pluckerChunk 390 126 126 59 516 11 63 cML_o8 rIL_o8 4080 28 54 264798069 26196087322 = (264798069, 26196087322) := by decide +kernel
private theorem hPK_o8_21 : pluckerChunk 390 126 126 59 516 11 63 cML_o8 rIL_o8 4080 28 26 264798069 26196087322 = (264798069, 26196087322) := by decide +kernel
private theorem hPK_o8_22 : pluckerChunk 390 126 126 59 516 11 63 cML_o8 rIL_o8 4080 26 0 264798069 26196087322 = (264798069, 26196087322) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 390 126 126 59 516 11 = (264798069, 26196087322) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 126 + 516 = 28 + 614 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 614 = 28 + 586 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 586 = 28 + 558 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 558 = 28 + 530 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 530 = 28 + 502 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 502 = 28 + 474 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 474 = 28 + 446 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 446 = 28 + 418 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 418 = 28 + 390 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 390 = 28 + 362 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 362 = 28 + 334 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  rw [show 334 = 28 + 306 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_11]
  rw [show 306 = 28 + 278 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_12]
  rw [show 278 = 28 + 250 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_13]
  rw [show 250 = 28 + 222 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_14]
  rw [show 222 = 28 + 194 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_15]
  rw [show 194 = 28 + 166 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_16]
  rw [show 166 = 28 + 138 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_17]
  rw [show 138 = 28 + 110 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_18]
  rw [show 110 = 28 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_19]
  rw [show 82 = 28 + 54 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_20]
  rw [show 54 = 28 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_21]
  exact hPK_o8_22
private theorem row_o8_ok : rowCheck win6.lo win6.hi 1 (win6.ones 8) = true := by
  change rowCheck 3051 3300 1 ⟨287, 390, 126, 126, 59, 11, 382143⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1430, 1482, 1534, 1586, 1638, 1690, 1742, 1793, 1843, 1892, 1940, 1987, 2033, 2078, 2122, 2165, 2207, 2248, 2288, 2327, 2365, 2402, 2438, 2473, 2507, 2540, 2572, 2603, 2633, 2662, 2690, 2717, 2743, 2768, 2792, 2815, 2837, 2858, 2878, 2897, 2915, 2932, 2948, 2963, 2977, 2990, 3002, 3013, 3023, 3032, 3040, 3047, 3053, 3058, 3062, 3065, 3067]
private def rIL_o9 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266, 1302, 1339, 1376, 1414, 1452, 1491, 1530, 1570, 1610, 1651, 1692, 1734, 1776, 1819, 1862, 1906, 1950, 1995, 2040, 2086, 2132, 2179, 2226, 2274, 2322, 2371, 2420, 2470, 2520, 2571, 2622, 2674, 2726, 2779, 2832, 2886, 2940, 2995, 3050]
private theorem hMF_o9 : cFastB 109 109 51 445 109 109 = 3068 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 3068 = 55 := by decide +kernel
private theorem hML_o9 : buildCMid 109 109 51 445 (nmin (336 + 1) 109) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 4 3068 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 336 109 109 51 = (866710, 168434734, 61138168) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 247 109 109 51 50 287 0 = 358113 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 247 109 109 51 50 237 358113 = 2746863 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 247 109 109 51 50 187 2746863 = 9456046 := by decide +kernel
private theorem hTR_o9_3 : triRankChunk 247 109 109 51 50 137 9456046 = 22661846 := by decide +kernel
private theorem hTR_o9_4 : triRankChunk 247 109 109 51 50 87 22661846 = 43134332 := by decide +kernel
private theorem hTR_o9_5 : triRankChunk 247 109 109 51 50 37 43134332 = 59851102 := by decide +kernel
private theorem hTR_o9_6 : triRankChunk 247 109 109 51 37 0 59851102 = 61861682 := by decide +kernel
private theorem hTR_o9 : triRankFastB 247 336 109 109 51 = 61861682 := by
  apply triRankFastB_of_chunk
  rw [show 336 + 1 = 50 + 287 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 287 = 50 + 237 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  rw [show 237 = 50 + 187 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_2]
  rw [show 187 = 50 + 137 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_3]
  rw [show 137 = 50 + 87 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_4]
  rw [show 87 = 50 + 37 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_5]
  exact hTR_o9_6
private theorem hPK_o9_0 : pluckerChunk 336 109 109 51 445 4 55 cML_o9 rIL_o9 3068 28 526 0 0 = (683105, 4774276) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 336 109 109 51 445 4 55 cML_o9 rIL_o9 3068 28 498 683105 4774276 = (4863155, 45441346) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 336 109 109 51 445 4 55 cML_o9 rIL_o9 3068 28 470 4863155 45441346 = (15325310, 179754423) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 336 109 109 51 445 4 55 cML_o9 rIL_o9 3068 28 442 15325310 179754423 = (34232187, 484953949) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 336 109 109 51 445 4 55 cML_o9 rIL_o9 3068 28 414 34232187 484953949 = (56354168, 1044597295) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 336 109 109 51 445 4 55 cML_o9 rIL_o9 3068 28 386 56354168 1044597295 = (76913751, 1930003248) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 336 109 109 51 445 4 55 cML_o9 rIL_o9 3068 28 358 76913751 1930003248 = (95402031, 3164520698) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 336 109 109 51 445 4 55 cML_o9 rIL_o9 3068 28 330 95402031 3164520698 = (111540247, 4680375250) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 336 109 109 51 445 4 55 cML_o9 rIL_o9 3068 28 302 111540247 4680375250 = (125273743, 6353064898) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 336 109 109 51 445 4 55 cML_o9 rIL_o9 3068 28 274 125273743 6353064898 = (136601927, 8047980946) := by decide +kernel
private theorem hPK_o9_10 : pluckerChunk 336 109 109 51 445 4 55 cML_o9 rIL_o9 3068 28 246 136601927 8047980946 = (145524799, 9630425922) := by decide +kernel
private theorem hPK_o9_11 : pluckerChunk 336 109 109 51 445 4 55 cML_o9 rIL_o9 3068 28 218 145524799 9630425922 = (152042375, 10965705890) := by decide +kernel
private theorem hPK_o9_12 : pluckerChunk 336 109 109 51 445 4 55 cML_o9 rIL_o9 3068 28 190 152042375 10965705890 = (156196392, 11929450931) := by decide +kernel
private theorem hPK_o9_13 : pluckerChunk 336 109 109 51 445 4 55 cML_o9 rIL_o9 3068 28 162 156196392 11929450931 = (158276533, 12468106934) := by decide +kernel
private theorem hPK_o9_14 : pluckerChunk 336 109 109 51 445 4 55 cML_o9 rIL_o9 3068 28 134 158276533 12468106934 = (158886478, 12642907415) := by decide +kernel
private theorem hPK_o9_15 : pluckerChunk 336 109 109 51 445 4 55 cML_o9 rIL_o9 3068 28 106 158886478 12642907415 = (158912812, 12651194909) := by decide +kernel
private theorem hPK_o9_16 : pluckerChunk 336 109 109 51 445 4 55 cML_o9 rIL_o9 3068 28 78 158912812 12651194909 = (158912812, 12651194909) := by decide +kernel
private theorem hPK_o9_17 : pluckerChunk 336 109 109 51 445 4 55 cML_o9 rIL_o9 3068 28 50 158912812 12651194909 = (158912812, 12651194909) := by decide +kernel
private theorem hPK_o9_18 : pluckerChunk 336 109 109 51 445 4 55 cML_o9 rIL_o9 3068 28 22 158912812 12651194909 = (158912812, 12651194909) := by decide +kernel
private theorem hPK_o9_19 : pluckerChunk 336 109 109 51 445 4 55 cML_o9 rIL_o9 3068 22 0 158912812 12651194909 = (158912812, 12651194909) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 336 109 109 51 445 4 = (158912812, 12651194909) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 109 + 445 = 28 + 526 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 526 = 28 + 498 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 498 = 28 + 470 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 470 = 28 + 442 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 442 = 28 + 414 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 414 = 28 + 386 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 386 = 28 + 358 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 358 = 28 + 330 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  rw [show 330 = 28 + 302 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_8]
  rw [show 302 = 28 + 274 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_9]
  rw [show 274 = 28 + 246 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_10]
  rw [show 246 = 28 + 218 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_11]
  rw [show 218 = 28 + 190 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_12]
  rw [show 190 = 28 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_13]
  rw [show 162 = 28 + 134 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_14]
  rw [show 134 = 28 + 106 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_15]
  rw [show 106 = 28 + 78 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_16]
  rw [show 78 = 28 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_17]
  rw [show 50 = 28 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_18]
  exact hPK_o9_19
private theorem row_o9_ok : rowCheck win6.lo win6.hi 1 (win6.ones 9) = true := by
  change rowCheck 3051 3300 1 ⟨247, 336, 109, 109, 51, 4, 1463⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 71, 78, 84, 89, 93, 96, 98]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97]
private theorem hMF_h0 : cFastB 18 18 8 76 18 18 = 99 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 99 = 9 := by decide +kernel
private theorem hML_h0 : buildCMid 18 18 8 76 (nmin (58 + 1) 18) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 99 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 58 18 18 8 = (4950, 165000, 56700) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 43 18 18 8 59 0 0 = 63806 := by decide +kernel
private theorem hTR_h0 : triRankFastB 43 58 18 18 8 = 63806 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 58 18 18 8 76 1 9 cML_h0 rIL_h0 99 40 54 0 0 = (113562, 1014164) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 58 18 18 8 76 1 9 cML_h0 rIL_h0 99 40 14 113562 1014164 = (152833, 2262950) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 58 18 18 8 76 1 9 cML_h0 rIL_h0 99 14 0 152833 2262950 = (152833, 2262950) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 58 18 18 8 76 1 = (152833, 2262950) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 18 + 76 = 40 + 54 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 54 = 40 + 14 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  exact hPK_h0_2
private theorem row_h0_ok : rowCheck win6.lo win6.hi 2 (win6.h0) = true := by
  change rowCheck 3051 3300 2 ⟨43, 58, 18, 18, 8, 1, 65⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

private def cML_zI : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 602, 630, 658, 685, 711, 736, 760, 783, 805, 826, 846, 865, 883, 900, 916, 931, 945, 958, 970, 981, 991, 1000, 1008, 1015, 1021, 1026, 1030, 1033, 1035]
private def rIL_zI : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352, 377, 403, 429, 456, 483, 511, 539, 568, 597, 627, 657, 688, 719, 751, 783, 816, 849, 883, 917, 952, 987, 1023]
private theorem hMF_zI : cFastB 63 63 27 264 63 63 = 1036 := by decide +kernel
private theorem hsB_zI : Nat.sqrt 1036 = 32 := by decide +kernel
private theorem hML_zI : buildCMid 63 63 27 264 (nmin (201 + 1) 63) 0 = cML_zI := by decide +kernel
private theorem hRL_zI : buildRInf 13 1036 200 1 = rIL_zI := by decide +kernel
private theorem hPK_zI_0 : pluckerChunk 201 63 63 27 264 13 32 cML_zI rIL_zI 1036 40 287 0 0 = (1014251, 17254179) := by decide +kernel
private theorem hPK_zI_1 : pluckerChunk 201 63 63 27 264 13 32 cML_zI rIL_zI 1036 40 247 1014251 17254179 = (6084509, 137523954) := by decide +kernel
private theorem hPK_zI_2 : pluckerChunk 201 63 63 27 264 13 32 cML_zI rIL_zI 1036 40 207 6084509 137523954 = (10891065, 395160505) := by decide +kernel
private theorem hPK_zI_3 : pluckerChunk 201 63 63 27 264 13 32 cML_zI rIL_zI 1036 40 167 10891065 395160505 = (14041865, 688344265) := by decide +kernel
private theorem hPK_zI_4 : pluckerChunk 201 63 63 27 264 13 32 cML_zI rIL_zI 1036 40 127 14041865 688344265 = (15536361, 884856886) := by decide +kernel
private theorem hPK_zI_5 : pluckerChunk 201 63 63 27 264 13 32 cML_zI rIL_zI 1036 40 87 15536361 884856886 = (15734462, 917625145) := by decide +kernel
private theorem hPK_zI_6 : pluckerChunk 201 63 63 27 264 13 32 cML_zI rIL_zI 1036 40 47 15734462 917625145 = (15734462, 917625145) := by decide +kernel
private theorem hPK_zI_7 : pluckerChunk 201 63 63 27 264 13 32 cML_zI rIL_zI 1036 40 7 15734462 917625145 = (15734462, 917625145) := by decide +kernel
private theorem hPK_zI_8 : pluckerChunk 201 63 63 27 264 13 32 cML_zI rIL_zI 1036 7 0 15734462 917625145 = (15734462, 917625145) := by decide +kernel
private theorem hPK_zI : pluckerUGFast 201 63 63 27 264 13 = (15734462, 917625145) := by
  apply pluckerUGFast_of_chunk hMF_zI hsB_zI hML_zI hRL_zI
  rw [show 63 + 264 = 40 + 287 by decide, pluckerChunk_add, Nat.zero_add, hPK_zI_0]
  rw [show 287 = 40 + 247 by decide, pluckerChunk_add, Nat.zero_add, hPK_zI_1]
  rw [show 247 = 40 + 207 by decide, pluckerChunk_add, Nat.zero_add, hPK_zI_2]
  rw [show 207 = 40 + 167 by decide, pluckerChunk_add, Nat.zero_add, hPK_zI_3]
  rw [show 167 = 40 + 127 by decide, pluckerChunk_add, Nat.zero_add, hPK_zI_4]
  rw [show 127 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_zI_5]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_zI_6]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_zI_7]
  exact hPK_zI_8
private def cML_vI : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 602, 630, 658, 685, 711, 736, 760, 783, 805, 826, 846, 865, 883, 900, 916, 931, 945, 958, 970, 981, 991, 1000, 1008, 1015, 1021, 1026, 1030, 1033, 1035]
private def rIL_vI : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027]
private theorem hMF_vI : cFastB 63 63 27 264 63 63 = 1036 := by decide +kernel
private theorem hsB_vI : Nat.sqrt 1036 = 32 := by decide +kernel
private theorem hML_vI : buildCMid 63 63 27 264 (nmin (201 + 1) 63) 0 = cML_vI := by decide +kernel
private theorem hRL_vI : buildRInf 49 1036 200 1 = rIL_vI := by decide +kernel
private theorem hTS_vI : triStatsFast 201 63 63 27 = (176638, 20441316, 7140000) := by decide +kernel
private theorem hTR_vI_0 : triRankChunk 148 63 63 27 80 122 0 = 788592 := by decide +kernel
private theorem hTR_vI_1 : triRankChunk 148 63 63 27 80 42 788592 = 6151502 := by decide +kernel
private theorem hTR_vI_2 : triRankChunk 148 63 63 27 42 0 6151502 = 7638841 := by decide +kernel
private theorem hTR_vI : triRankFastB 148 201 63 63 27 = 7638841 := by
  apply triRankFastB_of_chunk
  rw [show 201 + 1 = 80 + 122 by decide, triRankChunk_add, Nat.zero_add, hTR_vI_0]
  rw [show 122 = 80 + 42 by decide, triRankChunk_add, Nat.zero_add, hTR_vI_1]
  exact hTR_vI_2
private theorem hPK_vI_0 : pluckerChunk 201 63 63 27 264 49 32 cML_vI rIL_vI 1036 40 287 0 0 = (800051, 42420411) := by decide +kernel
private theorem hPK_vI_1 : pluckerChunk 201 63 63 27 264 49 32 cML_vI rIL_vI 1036 40 247 800051 42420411 = (4617991, 273501128) := by decide +kernel
private theorem hPK_vI_2 : pluckerChunk 201 63 63 27 264 49 32 cML_vI rIL_vI 1036 40 207 4617991 273501128 = (7799431, 568286488) := by decide +kernel
private theorem hPK_vI_3 : pluckerChunk 201 63 63 27 264 49 32 cML_vI rIL_vI 1036 40 167 7799431 568286488 = (9323527, 768693104) := by decide +kernel
private theorem hPK_vI_4 : pluckerChunk 201 63 63 27 264 49 32 cML_vI rIL_vI 1036 40 127 9323527 768693104 = (9508672, 799400611) := by decide +kernel
private theorem hPK_vI_5 : pluckerChunk 201 63 63 27 264 49 32 cML_vI rIL_vI 1036 40 87 9508672 799400611 = (9508672, 799400611) := by decide +kernel
private theorem hPK_vI_6 : pluckerChunk 201 63 63 27 264 49 32 cML_vI rIL_vI 1036 40 47 9508672 799400611 = (9508672, 799400611) := by decide +kernel
private theorem hPK_vI_7 : pluckerChunk 201 63 63 27 264 49 32 cML_vI rIL_vI 1036 40 7 9508672 799400611 = (9508672, 799400611) := by decide +kernel
private theorem hPK_vI_8 : pluckerChunk 201 63 63 27 264 49 32 cML_vI rIL_vI 1036 7 0 9508672 799400611 = (9508672, 799400611) := by decide +kernel
private theorem hPK_vI : pluckerUGFast 201 63 63 27 264 49 = (9508672, 799400611) := by
  apply pluckerUGFast_of_chunk hMF_vI hsB_vI hML_vI hRL_vI
  rw [show 63 + 264 = 40 + 287 by decide, pluckerChunk_add, Nat.zero_add, hPK_vI_0]
  rw [show 287 = 40 + 247 by decide, pluckerChunk_add, Nat.zero_add, hPK_vI_1]
  rw [show 247 = 40 + 207 by decide, pluckerChunk_add, Nat.zero_add, hPK_vI_2]
  rw [show 207 = 40 + 167 by decide, pluckerChunk_add, Nat.zero_add, hPK_vI_3]
  rw [show 167 = 40 + 127 by decide, pluckerChunk_add, Nat.zero_add, hPK_vI_4]
  rw [show 127 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_vI_5]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_vI_6]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_vI_7]
  exact hPK_vI_8

theorem win6_skewI :
    skewCheck win6.lo win6.hi 25000 win6.mI win6.skI = true := by
  change skewCheck 3051 3300 25000 13 ⟨148, 201, 63, 63, 27, 49, 149⟩ = true
  exact skewCheck_of_vals hTS_vI hTR_vI hPK_zI hPK_vI (by decide +kernel)

private def cML_zT : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 217, 230, 242, 253, 263, 272, 280, 287, 293, 298, 302, 305, 307]
private def rIL_zT : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303]
private theorem hMF_zT : cFastB 34 34 13 149 34 34 = 308 := by decide +kernel
private theorem hsB_zT : Nat.sqrt 308 = 17 := by decide +kernel
private theorem hML_zT : buildCMid 34 34 13 149 (nmin (115 + 1) 34) 0 = cML_zT := by decide +kernel
private theorem hRL_zT : buildRInf 13 308 200 1 = rIL_zT := by decide +kernel
private theorem hPK_zT_0 : pluckerChunk 115 34 34 13 149 13 17 cML_zT rIL_zT 308 40 143 0 0 = (466913, 8320845) := by decide +kernel
private theorem hPK_zT_1 : pluckerChunk 115 34 34 13 149 13 17 cML_zT rIL_zT 308 40 103 466913 8320845 = (1153152, 36585064) := by decide +kernel
private theorem hPK_zT_2 : pluckerChunk 115 34 34 13 149 13 17 cML_zT rIL_zT 308 40 63 1153152 36585064 = (1353138, 51876888) := by decide +kernel
private theorem hPK_zT_3 : pluckerChunk 115 34 34 13 149 13 17 cML_zT rIL_zT 308 40 23 1353138 51876888 = (1353263, 51890721) := by decide +kernel
private theorem hPK_zT_4 : pluckerChunk 115 34 34 13 149 13 17 cML_zT rIL_zT 308 23 0 1353263 51890721 = (1353263, 51890721) := by decide +kernel
private theorem hPK_zT : pluckerUGFast 115 34 34 13 149 13 = (1353263, 51890721) := by
  apply pluckerUGFast_of_chunk hMF_zT hsB_zT hML_zT hRL_zT
  rw [show 34 + 149 = 40 + 143 by decide, pluckerChunk_add, Nat.zero_add, hPK_zT_0]
  rw [show 143 = 40 + 103 by decide, pluckerChunk_add, Nat.zero_add, hPK_zT_1]
  rw [show 103 = 40 + 63 by decide, pluckerChunk_add, Nat.zero_add, hPK_zT_2]
  rw [show 63 = 40 + 23 by decide, pluckerChunk_add, Nat.zero_add, hPK_zT_3]
  exact hPK_zT_4
private def cML_vT : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 217, 230, 242, 253, 263, 272, 280, 287, 293, 298, 302, 305, 307]
private def rIL_vT : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295]
private theorem hMF_vT : cFastB 34 34 13 149 34 34 = 308 := by decide +kernel
private theorem hsB_vT : Nat.sqrt 308 = 17 := by decide +kernel
private theorem hML_vT : buildCMid 34 34 13 149 (nmin (115 + 1) 34) 0 = cML_vT := by decide +kernel
private theorem hRL_vT : buildRInf 12 308 200 1 = rIL_vT := by decide +kernel
private theorem hTS_vT : triStatsFast 115 34 34 13 = (30492, 2003771, 654115) := by decide +kernel
private theorem hTR_vT_0 : triRankChunk 84 34 34 13 80 36 0 = 403833 := by decide +kernel
private theorem hTR_vT_1 : triRankChunk 84 34 34 13 36 0 403833 = 751950 := by decide +kernel
private theorem hTR_vT : triRankFastB 84 115 34 34 13 = 751950 := by
  apply triRankFastB_of_chunk
  rw [show 115 + 1 = 80 + 36 by decide, triRankChunk_add, Nat.zero_add, hTR_vT_0]
  exact hTR_vT_1
private theorem hPK_vT_0 : pluckerChunk 115 34 34 13 149 12 17 cML_vT rIL_vT 308 40 143 0 0 = (472550, 7940752) := by decide +kernel
private theorem hPK_vT_1 : pluckerChunk 115 34 34 13 149 12 17 cML_vT rIL_vT 308 40 103 472550 7940752 = (1172545, 36011774) := by decide +kernel
private theorem hPK_vT_2 : pluckerChunk 115 34 34 13 149 12 17 cML_vT rIL_vT 308 40 63 1172545 36011774 = (1384950, 52077864) := by decide +kernel
private theorem hPK_vT_3 : pluckerChunk 115 34 34 13 149 12 17 cML_vT rIL_vT 308 40 23 1384950 52077864 = (1385306, 52116634) := by decide +kernel
private theorem hPK_vT_4 : pluckerChunk 115 34 34 13 149 12 17 cML_vT rIL_vT 308 23 0 1385306 52116634 = (1385306, 52116634) := by decide +kernel
private theorem hPK_vT : pluckerUGFast 115 34 34 13 149 12 = (1385306, 52116634) := by
  apply pluckerUGFast_of_chunk hMF_vT hsB_vT hML_vT hRL_vT
  rw [show 34 + 149 = 40 + 143 by decide, pluckerChunk_add, Nat.zero_add, hPK_vT_0]
  rw [show 143 = 40 + 103 by decide, pluckerChunk_add, Nat.zero_add, hPK_vT_1]
  rw [show 103 = 40 + 63 by decide, pluckerChunk_add, Nat.zero_add, hPK_vT_2]
  rw [show 63 = 40 + 23 by decide, pluckerChunk_add, Nat.zero_add, hPK_vT_3]
  exact hPK_vT_4

theorem win6_skewT :
    skewCheck win6.lo win6.hi 25000 win6.mT win6.skT = true := by
  change skewCheck 3051 3300 25000 13 ⟨84, 115, 34, 34, 13, 12, 116⟩ = true
  exact skewCheck_of_vals hTS_vT hTR_vT hPK_zT hPK_vT (by decide +kernel)

private def cML_zU : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 437, 460, 483, 506, 529, 552, 575, 598, 621, 644, 666, 687, 707, 726, 744, 761, 777, 792, 806, 819, 831, 842, 852, 861, 869, 876, 882, 887, 891, 894, 896]
private def rIL_zU : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 431, 466, 501, 537, 573, 610, 647, 685, 723, 762, 801, 841, 881]
private theorem hMF_zU : cFastB 60 60 22 259 60 60 = 897 := by decide +kernel
private theorem hsB_zU : Nat.sqrt 897 = 29 := by decide +kernel
private theorem hML_zU : buildCMid 60 60 22 259 (nmin (199 + 1) 60) 0 = cML_zU := by decide +kernel
private theorem hRL_zU : buildRInf 22 897 200 1 = rIL_zU := by decide +kernel
private theorem hPK_zU_0 : pluckerChunk 199 60 60 22 259 22 29 cML_zU rIL_zU 897 40 279 0 0 = (948801, 24682509) := by decide +kernel
private theorem hPK_zU_1 : pluckerChunk 199 60 60 22 259 22 29 cML_zU rIL_zU 897 40 239 948801 24682509 = (5202861, 172953846) := by decide +kernel
private theorem hPK_zU_2 : pluckerChunk 199 60 60 22 259 22 29 cML_zU rIL_zU 897 40 199 5202861 172953846 = (8807081, 420575586) := by decide +kernel
private theorem hPK_zU_3 : pluckerChunk 199 60 60 22 259 22 29 cML_zU rIL_zU 897 40 159 8807081 420575586 = (10976101, 655142926) := by decide +kernel
private theorem hPK_zU_4 : pluckerChunk 199 60 60 22 259 22 29 cML_zU rIL_zU 897 40 119 10976101 655142926 = (11727411, 764564737) := by decide +kernel
private theorem hPK_zU_5 : pluckerChunk 199 60 60 22 259 22 29 cML_zU rIL_zU 897 40 79 11727411 764564737 = (11743007, 767383232) := by decide +kernel
private theorem hPK_zU_6 : pluckerChunk 199 60 60 22 259 22 29 cML_zU rIL_zU 897 40 39 11743007 767383232 = (11743007, 767383232) := by decide +kernel
private theorem hPK_zU_7 : pluckerChunk 199 60 60 22 259 22 29 cML_zU rIL_zU 897 39 0 11743007 767383232 = (11743007, 767383232) := by decide +kernel
private theorem hPK_zU : pluckerUGFast 199 60 60 22 259 22 = (11743007, 767383232) := by
  apply pluckerUGFast_of_chunk hMF_zU hsB_zU hML_zU hRL_zU
  rw [show 60 + 259 = 40 + 279 by decide, pluckerChunk_add, Nat.zero_add, hPK_zU_0]
  rw [show 279 = 40 + 239 by decide, pluckerChunk_add, Nat.zero_add, hPK_zU_1]
  rw [show 239 = 40 + 199 by decide, pluckerChunk_add, Nat.zero_add, hPK_zU_2]
  rw [show 199 = 40 + 159 by decide, pluckerChunk_add, Nat.zero_add, hPK_zU_3]
  rw [show 159 = 40 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_zU_4]
  rw [show 119 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_zU_5]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_zU_6]
  exact hPK_zU_7
private def cML_vU : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 437, 460, 483, 506, 529, 552, 575, 598, 621, 644, 666, 687, 707, 726, 744, 761, 777, 792, 806, 819, 831, 842, 852, 861, 869, 876, 882, 887, 891, 894, 896]
private def rIL_vU : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867]
private theorem hMF_vU : cFastB 60 60 22 259 60 60 = 897 := by decide +kernel
private theorem hsB_vU : Nat.sqrt 897 = 29 := by decide +kernel
private theorem hML_vU : buildCMid 60 60 22 259 (nmin (199 + 1) 60) 0 = cML_vU := by decide +kernel
private theorem hRL_vU : buildRInf 34 897 200 1 = rIL_vU := by decide +kernel
private theorem hTS_vU : triStatsFast 199 60 60 22 = (152490, 17383561, 5754922) := by decide +kernel
private theorem hTR_vU_0 : triRankChunk 146 60 60 22 80 120 0 = 654917 := by decide +kernel
private theorem hTR_vU_1 : triRankChunk 146 60 60 22 80 40 654917 = 5292732 := by decide +kernel
private theorem hTR_vU_2 : triRankChunk 146 60 60 22 40 0 5292732 = 6525356 := by decide +kernel
private theorem hTR_vU : triRankFastB 146 199 60 60 22 = 6525356 := by
  apply triRankFastB_of_chunk
  rw [show 199 + 1 = 80 + 120 by decide, triRankChunk_add, Nat.zero_add, hTR_vU_0]
  rw [show 120 = 80 + 40 by decide, triRankChunk_add, Nat.zero_add, hTR_vU_1]
  exact hTR_vU_2
private theorem hPK_vU_0 : pluckerChunk 199 60 60 22 259 34 29 cML_vU rIL_vU 897 40 279 0 0 = (877401, 33356853) := by decide +kernel
private theorem hPK_vU_1 : pluckerChunk 199 60 60 22 259 34 29 cML_vU rIL_vU 897 40 239 877401 33356853 = (4753031, 215573610) := by decide +kernel
private theorem hPK_vU_2 : pluckerChunk 199 60 60 22 259 34 29 cML_vU rIL_vU 897 40 199 4753031 215573610 = (7912371, 471553070) := by decide +kernel
private theorem hPK_vU_3 : pluckerChunk 199 60 60 22 259 34 29 cML_vU rIL_vU 897 40 159 7912371 471553070 = (9636511, 678887729) := by decide +kernel
private theorem hPK_vU_4 : pluckerChunk 199 60 60 22 259 34 29 cML_vU rIL_vU 897 40 119 9636511 678887729 = (10019240, 738541496) := by decide +kernel
private theorem hPK_vU_5 : pluckerChunk 199 60 60 22 259 34 29 cML_vU rIL_vU 897 40 79 10019240 738541496 = (10019240, 738541496) := by decide +kernel
private theorem hPK_vU_6 : pluckerChunk 199 60 60 22 259 34 29 cML_vU rIL_vU 897 40 39 10019240 738541496 = (10019240, 738541496) := by decide +kernel
private theorem hPK_vU_7 : pluckerChunk 199 60 60 22 259 34 29 cML_vU rIL_vU 897 39 0 10019240 738541496 = (10019240, 738541496) := by decide +kernel
private theorem hPK_vU : pluckerUGFast 199 60 60 22 259 34 = (10019240, 738541496) := by
  apply pluckerUGFast_of_chunk hMF_vU hsB_vU hML_vU hRL_vU
  rw [show 60 + 259 = 40 + 279 by decide, pluckerChunk_add, Nat.zero_add, hPK_vU_0]
  rw [show 279 = 40 + 239 by decide, pluckerChunk_add, Nat.zero_add, hPK_vU_1]
  rw [show 239 = 40 + 199 by decide, pluckerChunk_add, Nat.zero_add, hPK_vU_2]
  rw [show 199 = 40 + 159 by decide, pluckerChunk_add, Nat.zero_add, hPK_vU_3]
  rw [show 159 = 40 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_vU_4]
  rw [show 119 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_vU_5]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_vU_6]
  exact hPK_vU_7

theorem win6_skewU :
    skewCheck win6.lo win6.hi 25000 win6.mU win6.skU = true := by
  change skewCheck 3051 3300 25000 22 ⟨146, 199, 60, 60, 22, 34, 174⟩ = true
  exact skewCheck_of_vals hTS_vU hTR_vU hPK_zU hPK_vU (by decide +kernel)

theorem win6_ok : windowCheck win6 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h0_ok

end Koala7000.MiddleBanks
