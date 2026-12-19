import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 735, 770, 805, 840, 874, 907, 939, 970, 1000, 1029, 1057, 1084, 1110, 1135, 1159, 1182, 1204, 1225, 1245, 1264, 1282, 1299, 1315, 1330, 1344, 1357, 1369, 1380, 1390, 1399, 1407, 1414, 1420, 1425, 1429, 1432, 1434]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138, 1172, 1207, 1242, 1278, 1314, 1351, 1388, 1426]
private theorem hMF_o4 : cFastB 74 74 34 304 74 74 = 1435 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1435 = 37 := by decide +kernel
private theorem hML_o4 : buildCMid 74 74 34 304 (nmin (230 + 1) 74) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 3 1435 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 230 74 74 34 = (278390, 36991430, 13300630) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 169 74 74 34 80 151 0 = 958274 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 169 74 74 34 80 71 958274 = 7821945 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 169 74 74 34 71 0 7821945 = 13631800 := by decide +kernel
private theorem hTR_o4 : triRankFastB 169 230 74 74 34 = 13631800 := by
  apply triRankFastB_of_chunk
  rw [show 230 + 1 = 80 + 151 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 151 = 80 + 71 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 230 74 74 34 304 3 37 cML_o4 rIL_o4 1435 40 338 0 0 = (1246301, 8729740) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 230 74 74 34 304 3 37 cML_o4 rIL_o4 1435 40 298 1246301 8729740 = (8506081, 89897986) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 230 74 74 34 304 3 37 cML_o4 rIL_o4 1435 40 258 8506081 89897986 = (18073646, 348308005) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 230 74 74 34 304 3 37 cML_o4 rIL_o4 1435 40 218 18073646 348308005 = (25611349, 811654292) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 230 74 74 34 304 3 37 cML_o4 rIL_o4 1435 40 178 25611349 811654292 = (30857449, 1340580792) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 230 74 74 34 304 3 37 cML_o4 rIL_o4 1435 40 138 30857449 1340580792 = (33809004, 1752167920) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 230 74 74 34 304 3 37 cML_o4 rIL_o4 1435 40 98 33809004 1752167920 = (34704904, 1909449645) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 230 74 74 34 304 3 37 cML_o4 rIL_o4 1435 40 58 34704904 1909449645 = (34730624, 1914829881) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 230 74 74 34 304 3 37 cML_o4 rIL_o4 1435 40 18 34730624 1914829881 = (34730624, 1914829881) := by decide +kernel
private theorem hPK_o4_9 : pluckerChunk 230 74 74 34 304 3 37 cML_o4 rIL_o4 1435 18 0 34730624 1914829881 = (34730624, 1914829881) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 230 74 74 34 304 3 = (34730624, 1914829881) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 74 + 304 = 40 + 338 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 338 = 40 + 298 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 298 = 40 + 258 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 258 = 40 + 218 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 218 = 40 + 178 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 178 = 40 + 138 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 138 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_8]
  exact hPK_o4_9
private theorem row_o4_ok : rowCheck win5.lo win5.hi 1 (win5.ones 4) = true := by
  change rowCheck 2801 3050 1 ⟨169, 230, 74, 74, 34, 3, 71262⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 901, 940, 978, 1015, 1051, 1086, 1120, 1153, 1185, 1216, 1246, 1275, 1303, 1330, 1356, 1381, 1405, 1428, 1450, 1471, 1491, 1510, 1528, 1545, 1561, 1576, 1590, 1603, 1615, 1626, 1636, 1645, 1653, 1660, 1666, 1671, 1675, 1678, 1680]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266, 1302, 1339, 1376, 1414, 1452, 1491, 1530, 1570, 1610, 1651]
private theorem hMF_o6 : cFastB 80 80 40 332 80 80 = 1681 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1681 = 41 := by decide +kernel
private theorem hML_o6 : buildCMid 80 80 40 332 (nmin (252 + 1) 80) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 4 1681 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 252 80 80 40 = (358053, 52040398, 18567260) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 185 80 80 40 80 173 0 = 992703 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 185 80 80 40 80 93 992703 = 8367423 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 185 80 80 40 80 13 8367423 = 19124750 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 185 80 80 40 13 0 19124750 = 19204830 := by decide +kernel
private theorem hTR_o6 : triRankFastB 185 252 80 80 40 = 19204830 := by
  apply triRankFastB_of_chunk
  rw [show 252 + 1 = 80 + 173 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 173 = 80 + 93 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 93 = 80 + 13 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  exact hTR_o6_3
private theorem hPK_o6_0 : pluckerChunk 252 80 80 40 332 4 41 cML_o6 rIL_o6 1681 40 372 0 0 = (1371251, 10972260) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 252 80 80 40 332 4 41 cML_o6 rIL_o6 1681 40 332 1371251 10972260 = (9567391, 109274070) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 252 80 80 40 332 4 41 cML_o6 rIL_o6 1681 40 292 9567391 109274070 = (22213206, 423049206) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 252 80 80 40 332 4 41 cML_o6 rIL_o6 1681 40 252 22213206 423049206 = (32616987, 1019016868) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 252 80 80 40 332 4 41 cML_o6 rIL_o6 1681 40 212 32616987 1019016868 = (40350207, 1765629388) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 252 80 80 40 332 4 41 cML_o6 rIL_o6 1681 40 172 40350207 1765629388 = (45393827, 2450430708) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 252 80 80 40 332 4 41 cML_o6 rIL_o6 1681 40 132 45393827 2450430708 = (47789632, 2866419774) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 252 80 80 40 332 4 41 cML_o6 rIL_o6 1681 40 92 47789632 2866419774 = (48227382, 2957609857) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 252 80 80 40 332 4 41 cML_o6 rIL_o6 1681 40 52 48227382 2957609857 = (48227412, 2957617332) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 252 80 80 40 332 4 41 cML_o6 rIL_o6 1681 40 12 48227412 2957617332 = (48227412, 2957617332) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 252 80 80 40 332 4 41 cML_o6 rIL_o6 1681 12 0 48227412 2957617332 = (48227412, 2957617332) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 252 80 80 40 332 4 = (48227412, 2957617332) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 80 + 332 = 40 + 372 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 372 = 40 + 332 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 332 = 40 + 292 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 292 = 40 + 252 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 252 = 40 + 212 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 212 = 40 + 172 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 172 = 40 + 132 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 132 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  exact hPK_o6_10
private theorem row_o6_ok : rowCheck win5.lo win5.hi 1 (win5.ones 6) = true := by
  change rowCheck 2801 3050 1 ⟨185, 252, 80, 80, 40, 4, 30501⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1175, 1222, 1269, 1316, 1363, 1410, 1457, 1504, 1551, 1598, 1644, 1689, 1733, 1776, 1818, 1859, 1899, 1938, 1976, 2013, 2049, 2084, 2118, 2151, 2183, 2214, 2244, 2273, 2301, 2328, 2354, 2379, 2403, 2426, 2448, 2469, 2489, 2508, 2526, 2543, 2559, 2574, 2588, 2601, 2613, 2624, 2634, 2643, 2651, 2658, 2664, 2669]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852, 1896, 1941, 1986, 2032, 2078, 2125, 2172, 2220, 2268, 2317, 2366, 2416, 2466, 2517, 2568, 2620, 2672]
private theorem hMF_o7 : cFastB 102 99 46 408 99 102 = 2673 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 2673 = 51 := by decide +kernel
private theorem hML_o7 : buildCMid 102 99 46 408 (nmin (306 + 1) 99) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 2673 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 306 102 99 46 = (684586, 121558833, 44979699) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 226 102 99 46 50 257 0 = 390947 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 226 102 99 46 50 207 390947 = 2819491 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 226 102 99 46 50 157 2819491 = 9431847 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 226 102 99 46 50 107 9431847 = 22081341 := by decide +kernel
private theorem hTR_o7_4 : triRankChunk 226 102 99 46 50 57 22081341 = 38870483 := by decide +kernel
private theorem hTR_o7_5 : triRankChunk 226 102 99 46 50 7 38870483 = 44795638 := by decide +kernel
private theorem hTR_o7_6 : triRankChunk 226 102 99 46 7 0 44795638 = 44814244 := by decide +kernel
private theorem hTR_o7 : triRankFastB 226 306 102 99 46 = 44814244 := by
  apply triRankFastB_of_chunk
  rw [show 306 + 1 = 50 + 257 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 257 = 50 + 207 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 207 = 50 + 157 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  rw [show 157 = 50 + 107 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_3]
  rw [show 107 = 50 + 57 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_4]
  rw [show 57 = 50 + 7 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_5]
  exact hTR_o7_6
private theorem hPK_o7_0 : pluckerChunk 306 102 99 46 408 7 51 cML_o7 rIL_o7 2673 28 482 0 0 = (612650, 6120526) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 306 102 99 46 408 7 51 cML_o7 rIL_o7 2673 28 454 612650 6120526 = (4340633, 53602642) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 306 102 99 46 408 7 51 cML_o7 rIL_o7 2673 28 426 4340633 53602642 = (13606901, 200586465) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 306 102 99 46 408 7 51 cML_o7 rIL_o7 2673 28 398 13606901 200586465 = (29627284, 519046784) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 306 102 99 46 408 7 51 cML_o7 rIL_o7 2673 28 370 29627284 519046784 = (46308616, 1075648069) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 306 102 99 46 408 7 51 cML_o7 rIL_o7 2673 28 342 46308616 1075648069 = (61317872, 1905086812) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 306 102 99 46 408 7 51 cML_o7 rIL_o7 2673 28 314 61317872 1905086812 = (74325081, 2968312741) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 306 102 99 46 408 7 51 cML_o7 rIL_o7 2673 28 286 74325081 2968312741 = (85238851, 4164358207) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 306 102 99 46 408 7 51 cML_o7 rIL_o7 2673 28 258 85238851 4164358207 = (94056989, 5376181673) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 306 102 99 46 408 7 51 cML_o7 rIL_o7 2673 28 230 94056989 5376181673 = (100779495, 6486427747) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 306 102 99 46 408 7 51 cML_o7 rIL_o7 2673 28 202 100779495 6486427747 = (105406779, 7377826317) := by decide +kernel
private theorem hPK_o7_11 : pluckerChunk 306 102 99 46 408 7 51 cML_o7 rIL_o7 2673 28 174 105406779 7377826317 = (108023281, 7952725470) := by decide +kernel
private theorem hPK_o7_12 : pluckerChunk 306 102 99 46 408 7 51 cML_o7 rIL_o7 2673 28 146 108023281 7952725470 = (109033759, 8202201620) := by decide +kernel
private theorem hPK_o7_13 : pluckerChunk 306 102 99 46 408 7 51 cML_o7 rIL_o7 2673 28 118 109033759 8202201620 = (109162420, 8237454113) := by decide +kernel
private theorem hPK_o7_14 : pluckerChunk 306 102 99 46 408 7 51 cML_o7 rIL_o7 2673 28 90 109162420 8237454113 = (109162420, 8237454113) := by decide +kernel
private theorem hPK_o7_15 : pluckerChunk 306 102 99 46 408 7 51 cML_o7 rIL_o7 2673 28 62 109162420 8237454113 = (109162420, 8237454113) := by decide +kernel
private theorem hPK_o7_16 : pluckerChunk 306 102 99 46 408 7 51 cML_o7 rIL_o7 2673 28 34 109162420 8237454113 = (109162420, 8237454113) := by decide +kernel
private theorem hPK_o7_17 : pluckerChunk 306 102 99 46 408 7 51 cML_o7 rIL_o7 2673 28 6 109162420 8237454113 = (109162420, 8237454113) := by decide +kernel
private theorem hPK_o7_18 : pluckerChunk 306 102 99 46 408 7 51 cML_o7 rIL_o7 2673 6 0 109162420 8237454113 = (109162420, 8237454113) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 306 102 99 46 408 7 = (109162420, 8237454113) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 102 + 408 = 28 + 482 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 482 = 28 + 454 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 454 = 28 + 426 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 426 = 28 + 398 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 398 = 28 + 370 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 370 = 28 + 342 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 342 = 28 + 314 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 314 = 28 + 286 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 286 = 28 + 258 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 258 = 28 + 230 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  rw [show 230 = 28 + 202 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_10]
  rw [show 202 = 28 + 174 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_11]
  rw [show 174 = 28 + 146 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_12]
  rw [show 146 = 28 + 118 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_13]
  rw [show 118 = 28 + 90 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_14]
  rw [show 90 = 28 + 62 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_15]
  rw [show 62 = 28 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_16]
  rw [show 34 = 28 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_17]
  exact hPK_o7_18
private theorem row_o7_ok : rowCheck win5.lo win5.hi 1 (win5.ones 7) = true := by
  change rowCheck 2801 3050 1 ⟨226, 306, 102, 99, 46, 7, 172716⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1595, 1650, 1705, 1760, 1815, 1870, 1925, 1979, 2032, 2084, 2135, 2185, 2234, 2282, 2329, 2375, 2420, 2464, 2507, 2549, 2590, 2630, 2669, 2707, 2744, 2780, 2815, 2849, 2882, 2914, 2945, 2975, 3004, 3032, 3059, 3085, 3110, 3134, 3157, 3179, 3200, 3220, 3239, 3257, 3274, 3290, 3305, 3319, 3332, 3344, 3355, 3365, 3374, 3382, 3389, 3395, 3400, 3404, 3407, 3409]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276, 297, 319, 341, 364, 387, 411, 435, 460, 485, 511, 537, 564, 591, 619, 647, 676, 705, 735, 765, 796, 827, 859, 891, 924, 957, 991, 1025, 1060, 1095, 1131, 1167, 1204, 1241, 1279, 1317, 1356, 1395, 1435, 1475, 1516, 1557, 1599, 1641, 1684, 1727, 1771, 1815, 1860, 1905, 1951, 1997, 2044, 2091, 2139, 2187, 2236, 2285, 2335, 2385, 2436, 2487, 2539, 2591, 2644, 2697, 2751, 2805, 2860, 2915, 2971, 3027, 3084, 3141, 3199, 3257, 3316, 3375]
private theorem hMF_o8 : cFastB 115 115 54 470 115 115 = 3410 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 3410 = 58 := by decide +kernel
private theorem hML_o8 : buildCMid 115 115 54 470 (nmin (355 + 1) 115) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 10 3410 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 355 115 115 54 = (1017885, 208963095, 75785490) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 261 115 115 54 50 306 0 = 378776 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 261 115 115 54 50 256 378776 = 2878401 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 261 115 115 54 50 206 2878401 = 9908642 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 261 115 115 54 50 156 9908642 = 23831990 := by decide +kernel
private theorem hTR_o8_4 : triRankChunk 261 115 115 54 50 106 23831990 = 46057226 := by decide +kernel
private theorem hTR_o8_5 : triRankChunk 261 115 115 54 50 56 46057226 = 70005711 := by decide +kernel
private theorem hTR_o8_6 : triRankChunk 261 115 115 54 50 6 70005711 = 76771705 := by decide +kernel
private theorem hTR_o8_7 : triRankChunk 261 115 115 54 6 0 76771705 = 76786111 := by decide +kernel
private theorem hTR_o8 : triRankFastB 261 355 115 115 54 = 76786111 := by
  apply triRankFastB_of_chunk
  rw [show 355 + 1 = 50 + 306 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 306 = 50 + 256 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 256 = 50 + 206 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  rw [show 206 = 50 + 156 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_3]
  rw [show 156 = 50 + 106 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_4]
  rw [show 106 = 50 + 56 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_5]
  rw [show 56 = 50 + 6 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_6]
  exact hTR_o8_7
private theorem hPK_o8_0 : pluckerChunk 355 115 115 54 470 10 58 cML_o8 rIL_o8 3410 28 557 0 0 = (710860, 9233136) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 355 115 115 54 470 10 58 cML_o8 rIL_o8 3410 28 529 710860 9233136 = (5068997, 77770111) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 355 115 115 54 470 10 58 cML_o8 rIL_o8 3410 28 501 5068997 77770111 = (16002259, 283642298) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 355 115 115 54 470 10 58 cML_o8 rIL_o8 3410 28 473 16002259 283642298 = (35874157, 722352478) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 355 115 115 54 470 10 58 cML_o8 rIL_o8 3410 28 445 35874157 722352478 = (61454917, 1492936667) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 355 115 115 54 470 10 58 cML_o8 rIL_o8 3410 28 417 61454917 1492936667 = (85241092, 2667220122) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 355 115 115 54 470 10 58 cML_o8 rIL_o8 3410 28 389 85241092 2667220122 = (106653044, 4249598812) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 355 115 115 54 470 10 58 cML_o8 rIL_o8 3410 28 361 106653044 4249598812 = (125437418, 6151970892) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 355 115 115 54 470 10 58 cML_o8 rIL_o8 3410 28 333 125437418 6151970892 = (141548478, 8233377282) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 355 115 115 54 470 10 58 cML_o8 rIL_o8 3410 28 305 141548478 8233377282 = (154986098, 10344124872) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 355 115 115 54 470 10 58 cML_o8 rIL_o8 3410 28 277 154986098 10344124872 = (165750278, 12334501022) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 355 115 115 54 470 10 58 cML_o8 rIL_o8 3410 28 249 165750278 12334501022 = (173841018, 14054793092) := by decide +kernel
private theorem hPK_o8_12 : pluckerChunk 355 115 115 54 470 10 58 cML_o8 rIL_o8 3410 28 221 173841018 14054793092 = (179266253, 15357311189) := by decide +kernel
private theorem hPK_o8_13 : pluckerChunk 355 115 115 54 470 10 58 cML_o8 rIL_o8 3410 28 193 179266253 15357311189 = (182233343, 16150500149) := by decide +kernel
private theorem hPK_o8_14 : pluckerChunk 355 115 115 54 470 10 58 cML_o8 rIL_o8 3410 28 165 182233343 16150500149 = (183329417, 16473932070) := by decide +kernel
private theorem hPK_o8_15 : pluckerChunk 355 115 115 54 470 10 58 cML_o8 rIL_o8 3410 28 137 183329417 16473932070 = (183453653, 16514076838) := by decide +kernel
private theorem hPK_o8_16 : pluckerChunk 355 115 115 54 470 10 58 cML_o8 rIL_o8 3410 28 109 183453653 16514076838 = (183453653, 16514076838) := by decide +kernel
private theorem hPK_o8_17 : pluckerChunk 355 115 115 54 470 10 58 cML_o8 rIL_o8 3410 28 81 183453653 16514076838 = (183453653, 16514076838) := by decide +kernel
private theorem hPK_o8_18 : pluckerChunk 355 115 115 54 470 10 58 cML_o8 rIL_o8 3410 28 53 183453653 16514076838 = (183453653, 16514076838) := by decide +kernel
private theorem hPK_o8_19 : pluckerChunk 355 115 115 54 470 10 58 cML_o8 rIL_o8 3410 28 25 183453653 16514076838 = (183453653, 16514076838) := by decide +kernel
private theorem hPK_o8_20 : pluckerChunk 355 115 115 54 470 10 58 cML_o8 rIL_o8 3410 25 0 183453653 16514076838 = (183453653, 16514076838) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 355 115 115 54 470 10 = (183453653, 16514076838) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 115 + 470 = 28 + 557 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 557 = 28 + 529 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 529 = 28 + 501 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 501 = 28 + 473 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 473 = 28 + 445 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 445 = 28 + 417 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 417 = 28 + 389 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 389 = 28 + 361 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 361 = 28 + 333 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 333 = 28 + 305 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 305 = 28 + 277 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  rw [show 277 = 28 + 249 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_11]
  rw [show 249 = 28 + 221 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_12]
  rw [show 221 = 28 + 193 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_13]
  rw [show 193 = 28 + 165 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_14]
  rw [show 165 = 28 + 137 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_15]
  rw [show 137 = 28 + 109 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_16]
  rw [show 109 = 28 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_17]
  rw [show 81 = 28 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_18]
  rw [show 53 = 28 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_19]
  exact hPK_o8_20
private theorem row_o8_ok : rowCheck win5.lo win5.hi 1 (win5.ones 8) = true := by
  change rowCheck 2801 3050 1 ⟨261, 355, 115, 115, 54, 10, 94842⟩ = true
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
private theorem row_o9_ok : rowCheck win5.lo win5.hi 1 (win5.ones 9) = true := by
  change rowCheck 2801 3050 1 ⟨247, 336, 109, 109, 51, 4, 1248⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 84, 92, 99, 105, 110, 114, 117, 119]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118]
private theorem hMF_h0 : cFastB 20 20 9 84 20 20 = 120 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 120 = 10 := by decide +kernel
private theorem hML_h0 : buildCMid 20 20 9 84 (nmin (64 + 1) 20) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 120 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 64 20 20 9 = (6600, 242990, 84205) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 47 20 20 9 65 0 0 = 91561 := by decide +kernel
private theorem hTR_h0 : triRankFastB 47 64 20 20 9 = 91561 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 64 20 20 9 84 1 10 cML_h0 rIL_h0 120 40 64 0 0 = (151055, 1246078) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 64 20 20 9 84 1 10 cML_h0 rIL_h0 120 40 24 151055 1246078 = (226455, 3652479) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 64 20 20 9 84 1 10 cML_h0 rIL_h0 120 24 0 226455 3652479 = (226472, 3653534) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 64 20 20 9 84 1 = (226472, 3653534) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 20 + 84 = 40 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 64 = 40 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  exact hPK_h0_2
private theorem row_h0_ok : rowCheck win5.lo win5.hi 2 (win5.h0) = true := by
  change rowCheck 2801 3050 2 ⟨47, 64, 20, 20, 9, 1, 65⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

private def cML_zI : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 602, 630, 658, 685, 711, 736, 760, 783, 805, 826, 846, 865, 883, 900, 916, 931, 945, 958, 970, 981, 991, 1000, 1008, 1015, 1021, 1026, 1030, 1033, 1035]
private def rIL_zI : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352, 377, 403, 429, 456, 483, 511, 539, 568, 597, 627, 657, 688, 719, 751, 783, 816, 849, 883, 917, 952, 987, 1023]
private theorem hMF_zI : cFastB 63 63 27 262 63 63 = 1036 := by decide +kernel
private theorem hsB_zI : Nat.sqrt 1036 = 32 := by decide +kernel
private theorem hML_zI : buildCMid 63 63 27 262 (nmin (199 + 1) 63) 0 = cML_zI := by decide +kernel
private theorem hRL_zI : buildRInf 13 1036 200 1 = rIL_zI := by decide +kernel
private theorem hPK_zI_0 : pluckerChunk 199 63 63 27 262 13 32 cML_zI rIL_zI 1036 40 285 0 0 = (1002351, 17052201) := by decide +kernel
private theorem hPK_zI_1 : pluckerChunk 199 63 63 27 262 13 32 cML_zI rIL_zI 1036 40 245 1002351 17052201 = (6004681, 135710892) := by decide +kernel
private theorem hPK_zI_2 : pluckerChunk 199 63 63 27 262 13 32 cML_zI rIL_zI 1036 40 205 6004681 135710892 = (10728357, 388829515) := by decide +kernel
private theorem hPK_zI_3 : pluckerChunk 199 63 63 27 262 13 32 cML_zI rIL_zI 1036 40 165 10728357 388829515 = (13796277, 674183835) := by decide +kernel
private theorem hPK_zI_4 : pluckerChunk 199 63 63 27 262 13 32 cML_zI rIL_zI 1036 40 125 13796277 674183835 = (15208998, 859714438) := by decide +kernel
private theorem hPK_zI_5 : pluckerChunk 199 63 63 27 262 13 32 cML_zI rIL_zI 1036 40 85 15208998 859714438 = (15374846, 887088681) := by decide +kernel
private theorem hPK_zI_6 : pluckerChunk 199 63 63 27 262 13 32 cML_zI rIL_zI 1036 40 45 15374846 887088681 = (15374846, 887088681) := by decide +kernel
private theorem hPK_zI_7 : pluckerChunk 199 63 63 27 262 13 32 cML_zI rIL_zI 1036 40 5 15374846 887088681 = (15374846, 887088681) := by decide +kernel
private theorem hPK_zI_8 : pluckerChunk 199 63 63 27 262 13 32 cML_zI rIL_zI 1036 5 0 15374846 887088681 = (15374846, 887088681) := by decide +kernel
private theorem hPK_zI : pluckerUGFast 199 63 63 27 262 13 = (15374846, 887088681) := by
  apply pluckerUGFast_of_chunk hMF_zI hsB_zI hML_zI hRL_zI
  rw [show 63 + 262 = 40 + 285 by decide, pluckerChunk_add, Nat.zero_add, hPK_zI_0]
  rw [show 285 = 40 + 245 by decide, pluckerChunk_add, Nat.zero_add, hPK_zI_1]
  rw [show 245 = 40 + 205 by decide, pluckerChunk_add, Nat.zero_add, hPK_zI_2]
  rw [show 205 = 40 + 165 by decide, pluckerChunk_add, Nat.zero_add, hPK_zI_3]
  rw [show 165 = 40 + 125 by decide, pluckerChunk_add, Nat.zero_add, hPK_zI_4]
  rw [show 125 = 40 + 85 by decide, pluckerChunk_add, Nat.zero_add, hPK_zI_5]
  rw [show 85 = 40 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_zI_6]
  rw [show 45 = 40 + 5 by decide, pluckerChunk_add, Nat.zero_add, hPK_zI_7]
  exact hPK_zI_8
private def cML_vI : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 602, 630, 658, 685, 711, 736, 760, 783, 805, 826, 846, 865, 883, 900, 916, 931, 945, 958, 970, 981, 991, 1000, 1008, 1015, 1021, 1026, 1030, 1033, 1035]
private def rIL_vI : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027]
private theorem hMF_vI : cFastB 63 63 27 262 63 63 = 1036 := by decide +kernel
private theorem hsB_vI : Nat.sqrt 1036 = 32 := by decide +kernel
private theorem hML_vI : buildCMid 63 63 27 262 (nmin (199 + 1) 63) 0 = cML_vI := by decide +kernel
private theorem hRL_vI : buildRInf 47 1036 200 1 = rIL_vI := by decide +kernel
private theorem hTS_vI : triStatsFast 199 63 63 27 = (174566, 20025880, 7054068) := by decide +kernel
private theorem hTR_vI_0 : triRankChunk 146 63 63 27 80 120 0 = 788592 := by decide +kernel
private theorem hTR_vI_1 : triRankChunk 146 63 63 27 80 40 788592 = 6099223 := by decide +kernel
private theorem hTR_vI_2 : triRankChunk 146 63 63 27 40 0 6099223 = 7398489 := by decide +kernel
private theorem hTR_vI : triRankFastB 146 199 63 63 27 = 7398489 := by
  apply triRankFastB_of_chunk
  rw [show 199 + 1 = 80 + 120 by decide, triRankChunk_add, Nat.zero_add, hTR_vI_0]
  rw [show 120 = 80 + 40 by decide, triRankChunk_add, Nat.zero_add, hTR_vI_1]
  exact hTR_vI_2
private theorem hPK_vI_0 : pluckerChunk 199 63 63 27 262 47 32 cML_vI rIL_vI 1036 40 285 0 0 = (800051, 40820309) := by decide +kernel
private theorem hPK_vI_1 : pluckerChunk 199 63 63 27 262 47 32 cML_vI rIL_vI 1036 40 245 800051 40820309 = (4617991, 264265146) := by decide +kernel
private theorem hPK_vI_2 : pluckerChunk 199 63 63 27 262 47 32 cML_vI rIL_vI 1036 40 205 4617991 264265146 = (7799431, 552687626) := by decide +kernel
private theorem hPK_vI_3 : pluckerChunk 199 63 63 27 262 47 32 cML_vI rIL_vI 1036 40 165 7799431 552687626 = (9323527, 750046050) := by decide +kernel
private theorem hPK_vI_4 : pluckerChunk 199 63 63 27 262 47 32 cML_vI rIL_vI 1036 40 125 9323527 750046050 = (9508672, 780383267) := by decide +kernel
private theorem hPK_vI_5 : pluckerChunk 199 63 63 27 262 47 32 cML_vI rIL_vI 1036 40 85 9508672 780383267 = (9508672, 780383267) := by decide +kernel
private theorem hPK_vI_6 : pluckerChunk 199 63 63 27 262 47 32 cML_vI rIL_vI 1036 40 45 9508672 780383267 = (9508672, 780383267) := by decide +kernel
private theorem hPK_vI_7 : pluckerChunk 199 63 63 27 262 47 32 cML_vI rIL_vI 1036 40 5 9508672 780383267 = (9508672, 780383267) := by decide +kernel
private theorem hPK_vI_8 : pluckerChunk 199 63 63 27 262 47 32 cML_vI rIL_vI 1036 5 0 9508672 780383267 = (9508672, 780383267) := by decide +kernel
private theorem hPK_vI : pluckerUGFast 199 63 63 27 262 47 = (9508672, 780383267) := by
  apply pluckerUGFast_of_chunk hMF_vI hsB_vI hML_vI hRL_vI
  rw [show 63 + 262 = 40 + 285 by decide, pluckerChunk_add, Nat.zero_add, hPK_vI_0]
  rw [show 285 = 40 + 245 by decide, pluckerChunk_add, Nat.zero_add, hPK_vI_1]
  rw [show 245 = 40 + 205 by decide, pluckerChunk_add, Nat.zero_add, hPK_vI_2]
  rw [show 205 = 40 + 165 by decide, pluckerChunk_add, Nat.zero_add, hPK_vI_3]
  rw [show 165 = 40 + 125 by decide, pluckerChunk_add, Nat.zero_add, hPK_vI_4]
  rw [show 125 = 40 + 85 by decide, pluckerChunk_add, Nat.zero_add, hPK_vI_5]
  rw [show 85 = 40 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_vI_6]
  rw [show 45 = 40 + 5 by decide, pluckerChunk_add, Nat.zero_add, hPK_vI_7]
  exact hPK_vI_8

theorem win5_skewI :
    skewCheck win5.lo win5.hi 25000 win5.mI win5.skI = true := by
  change skewCheck 2801 3050 25000 13 ⟨146, 199, 63, 63, 27, 47, 143⟩ = true
  exact skewCheck_of_vals hTS_vI hTR_vI hPK_zI hPK_vI (by decide +kernel)

private def cML_zT : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 240, 254, 267, 279, 290, 300, 309, 317, 324, 330, 335, 339, 342, 344]
private def rIL_zT : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335]
private theorem hMF_zT : cFastB 36 36 14 155 36 36 = 345 := by decide +kernel
private theorem hsB_zT : Nat.sqrt 345 = 18 := by decide +kernel
private theorem hML_zT : buildCMid 36 36 14 155 (nmin (119 + 1) 36) 0 = cML_zT := by decide +kernel
private theorem hRL_zT : buildRInf 14 345 200 1 = rIL_zT := by decide +kernel
private theorem hPK_zT_0 : pluckerChunk 119 36 36 14 155 14 18 cML_zT rIL_zT 345 40 151 0 0 = (501084, 9240799) := by decide +kernel
private theorem hPK_zT_1 : pluckerChunk 119 36 36 14 155 14 18 cML_zT rIL_zT 345 40 111 501084 9240799 = (1321973, 42542376) := by decide +kernel
private theorem hPK_zT_2 : pluckerChunk 119 36 36 14 155 14 18 cML_zT rIL_zT 345 40 71 1321973 42542376 = (1594037, 63430123) := by decide +kernel
private theorem hPK_zT_3 : pluckerChunk 119 36 36 14 155 14 18 cML_zT rIL_zT 345 40 31 1594037 63430123 = (1595693, 63611187) := by decide +kernel
private theorem hPK_zT_4 : pluckerChunk 119 36 36 14 155 14 18 cML_zT rIL_zT 345 31 0 1595693 63611187 = (1595693, 63611187) := by decide +kernel
private theorem hPK_zT : pluckerUGFast 119 36 36 14 155 14 = (1595693, 63611187) := by
  apply pluckerUGFast_of_chunk hMF_zT hsB_zT hML_zT hRL_zT
  rw [show 36 + 155 = 40 + 151 by decide, pluckerChunk_add, Nat.zero_add, hPK_zT_0]
  rw [show 151 = 40 + 111 by decide, pluckerChunk_add, Nat.zero_add, hPK_zT_1]
  rw [show 111 = 40 + 71 by decide, pluckerChunk_add, Nat.zero_add, hPK_zT_2]
  rw [show 71 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_zT_3]
  exact hPK_zT_4
private def cML_vT : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 240, 254, 267, 279, 290, 300, 309, 317, 324, 330, 335, 339, 342, 344]
private def rIL_vT : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327]
private theorem hMF_vT : cFastB 36 36 14 155 36 36 = 345 := by decide +kernel
private theorem hsB_vT : Nat.sqrt 345 = 18 := by decide +kernel
private theorem hML_vT : buildCMid 36 36 14 155 (nmin (119 + 1) 36) 0 = cML_vT := by decide +kernel
private theorem hRL_vT : buildRInf 13 345 200 1 = rIL_vT := by decide +kernel
private theorem hTS_vT : triStatsFast 119 36 36 14 = (35190, 2399705, 801010) := by decide +kernel
private theorem hTR_vT_0 : triRankChunk 87 36 36 14 80 40 0 = 441070 := by decide +kernel
private theorem hTR_vT_1 : triRankChunk 87 36 36 14 40 0 441070 = 895895 := by decide +kernel
private theorem hTR_vT : triRankFastB 87 119 36 36 14 = 895895 := by
  apply triRankFastB_of_chunk
  rw [show 119 + 1 = 80 + 40 by decide, triRankChunk_add, Nat.zero_add, hTR_vT_0]
  exact hTR_vT_1
private theorem hPK_vT_0 : pluckerChunk 119 36 36 14 155 13 18 cML_vT rIL_vT 345 40 151 0 0 = (506863, 8836613) := by decide +kernel
private theorem hPK_vT_1 : pluckerChunk 119 36 36 14 155 13 18 cML_vT rIL_vT 345 40 111 506863 8836613 = (1342972, 41856178) := by decide +kernel
private theorem hPK_vT_2 : pluckerChunk 119 36 36 14 155 13 18 cML_vT rIL_vT 345 40 71 1342972 41856178 = (1629513, 63605645) := by decide +kernel
private theorem hPK_vT_3 : pluckerChunk 119 36 36 14 155 13 18 cML_vT rIL_vT 345 40 31 1629513 63605645 = (1632131, 63888423) := by decide +kernel
private theorem hPK_vT_4 : pluckerChunk 119 36 36 14 155 13 18 cML_vT rIL_vT 345 31 0 1632131 63888423 = (1632131, 63888423) := by decide +kernel
private theorem hPK_vT : pluckerUGFast 119 36 36 14 155 13 = (1632131, 63888423) := by
  apply pluckerUGFast_of_chunk hMF_vT hsB_vT hML_vT hRL_vT
  rw [show 36 + 155 = 40 + 151 by decide, pluckerChunk_add, Nat.zero_add, hPK_vT_0]
  rw [show 151 = 40 + 111 by decide, pluckerChunk_add, Nat.zero_add, hPK_vT_1]
  rw [show 111 = 40 + 71 by decide, pluckerChunk_add, Nat.zero_add, hPK_vT_2]
  rw [show 71 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_vT_3]
  exact hPK_vT_4

theorem win5_skewT :
    skewCheck win5.lo win5.hi 25000 win5.mT win5.skT = true := by
  change skewCheck 2801 3050 25000 14 ⟨87, 119, 36, 36, 14, 13, 125⟩ = true
  exact skewCheck_of_vals hTS_vT hTR_vT hPK_zT hPK_vT (by decide +kernel)

private def cML_zU : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 437, 460, 483, 506, 529, 552, 575, 598, 621, 644, 666, 687, 707, 726, 744, 761, 777, 792, 806, 819, 831, 842, 852, 861, 869, 876, 882, 887, 891, 894, 896]
private def rIL_zU : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 431, 466, 501, 537, 573, 610, 647, 685, 723, 762, 801, 841, 881]
private theorem hMF_zU : cFastB 60 60 22 261 60 60 = 897 := by decide +kernel
private theorem hsB_zU : Nat.sqrt 897 = 29 := by decide +kernel
private theorem hML_zU : buildCMid 60 60 22 261 (nmin (201 + 1) 60) 0 = cML_zU := by decide +kernel
private theorem hRL_zU : buildRInf 22 897 200 1 = rIL_zU := by decide +kernel
private theorem hPK_zU_0 : pluckerChunk 201 60 60 22 261 22 29 cML_zU rIL_zU 897 40 281 0 0 = (960701, 24991587) := by decide +kernel
private theorem hPK_zU_1 : pluckerChunk 201 60 60 22 261 22 29 cML_zU rIL_zU 897 40 241 960701 24991587 = (5276875, 175436680) := by decide +kernel
private theorem hPK_zU_2 : pluckerChunk 201 60 60 22 261 22 29 cML_zU rIL_zU 897 40 201 5276875 175436680 = (8952855, 428049180) := by decide +kernel
private theorem hPK_zU_3 : pluckerChunk 201 60 60 22 261 22 29 cML_zU rIL_zU 897 40 161 8952855 428049180 = (11193635, 670477680) := by decide +kernel
private theorem hPK_zU_4 : pluckerChunk 201 60 60 22 261 22 29 cML_zU rIL_zU 897 40 121 11193635 670477680 = (12011370, 789795501) := by decide +kernel
private theorem hPK_zU_5 : pluckerChunk 201 60 60 22 261 22 29 cML_zU rIL_zU 897 40 81 12011370 789795501 = (12034906, 794046381) := by decide +kernel
private theorem hPK_zU_6 : pluckerChunk 201 60 60 22 261 22 29 cML_zU rIL_zU 897 40 41 12034906 794046381 = (12034906, 794046381) := by decide +kernel
private theorem hPK_zU_7 : pluckerChunk 201 60 60 22 261 22 29 cML_zU rIL_zU 897 40 1 12034906 794046381 = (12034906, 794046381) := by decide +kernel
private theorem hPK_zU_8 : pluckerChunk 201 60 60 22 261 22 29 cML_zU rIL_zU 897 1 0 12034906 794046381 = (12034906, 794046381) := by decide +kernel
private theorem hPK_zU : pluckerUGFast 201 60 60 22 261 22 = (12034906, 794046381) := by
  apply pluckerUGFast_of_chunk hMF_zU hsB_zU hML_zU hRL_zU
  rw [show 60 + 261 = 40 + 281 by decide, pluckerChunk_add, Nat.zero_add, hPK_zU_0]
  rw [show 281 = 40 + 241 by decide, pluckerChunk_add, Nat.zero_add, hPK_zU_1]
  rw [show 241 = 40 + 201 by decide, pluckerChunk_add, Nat.zero_add, hPK_zU_2]
  rw [show 201 = 40 + 161 by decide, pluckerChunk_add, Nat.zero_add, hPK_zU_3]
  rw [show 161 = 40 + 121 by decide, pluckerChunk_add, Nat.zero_add, hPK_zU_4]
  rw [show 121 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_zU_5]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_zU_6]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_zU_7]
  exact hPK_zU_8
private def cML_vU : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 437, 460, 483, 506, 529, 552, 575, 598, 621, 644, 666, 687, 707, 726, 744, 761, 777, 792, 806, 819, 831, 842, 852, 861, 869, 876, 882, 887, 891, 894, 896]
private def rIL_vU : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867]
private theorem hMF_vU : cFastB 60 60 22 261 60 60 = 897 := by decide +kernel
private theorem hsB_vU : Nat.sqrt 897 = 29 := by decide +kernel
private theorem hML_vU : buildCMid 60 60 22 261 (nmin (201 + 1) 60) 0 = cML_vU := by decide +kernel
private theorem hRL_vU : buildRInf 34 897 200 1 = rIL_vU := by decide +kernel
private theorem hTS_vU : triStatsFast 201 60 60 22 = (154284, 17743258, 5824428) := by decide +kernel
private theorem hTR_vU_0 : triRankChunk 147 60 60 22 80 122 0 = 629127 := by decide +kernel
private theorem hTR_vU_1 : triRankChunk 147 60 60 22 80 42 629127 = 5238747 := by decide +kernel
private theorem hTR_vU_2 : triRankChunk 147 60 60 22 42 0 5238747 = 6630332 := by decide +kernel
private theorem hTR_vU : triRankFastB 147 201 60 60 22 = 6630332 := by
  apply triRankFastB_of_chunk
  rw [show 201 + 1 = 80 + 122 by decide, triRankChunk_add, Nat.zero_add, hTR_vU_0]
  rw [show 122 = 80 + 42 by decide, triRankChunk_add, Nat.zero_add, hTR_vU_1]
  exact hTR_vU_2
private theorem hPK_vU_0 : pluckerChunk 201 60 60 22 261 34 29 cML_vU rIL_vU 897 40 281 0 0 = (889301, 33808731) := by decide +kernel
private theorem hPK_vU_1 : pluckerChunk 201 60 60 22 261 34 29 cML_vU rIL_vU 897 40 241 889301 33808731 = (4827045, 218956104) := by decide +kernel
private theorem hPK_vU_2 : pluckerChunk 201 60 60 22 261 34 29 cML_vU rIL_vU 897 40 201 4827045 218956104 = (8058145, 480816084) := by decide +kernel
private theorem hPK_vU_3 : pluckerChunk 201 60 60 22 261 34 29 cML_vU rIL_vU 897 40 161 8058145 480816084 = (9854045, 696901664) := by decide +kernel
private theorem hPK_vU_4 : pluckerChunk 201 60 60 22 261 34 29 cML_vU rIL_vU 897 40 121 9854045 696901664 = (10288865, 764858132) := by decide +kernel
private theorem hPK_vU_5 : pluckerChunk 201 60 60 22 261 34 29 cML_vU rIL_vU 897 40 81 10288865 764858132 = (10288895, 764864077) := by decide +kernel
private theorem hPK_vU_6 : pluckerChunk 201 60 60 22 261 34 29 cML_vU rIL_vU 897 40 41 10288895 764864077 = (10288895, 764864077) := by decide +kernel
private theorem hPK_vU_7 : pluckerChunk 201 60 60 22 261 34 29 cML_vU rIL_vU 897 40 1 10288895 764864077 = (10288895, 764864077) := by decide +kernel
private theorem hPK_vU_8 : pluckerChunk 201 60 60 22 261 34 29 cML_vU rIL_vU 897 1 0 10288895 764864077 = (10288895, 764864077) := by decide +kernel
private theorem hPK_vU : pluckerUGFast 201 60 60 22 261 34 = (10288895, 764864077) := by
  apply pluckerUGFast_of_chunk hMF_vU hsB_vU hML_vU hRL_vU
  rw [show 60 + 261 = 40 + 281 by decide, pluckerChunk_add, Nat.zero_add, hPK_vU_0]
  rw [show 281 = 40 + 241 by decide, pluckerChunk_add, Nat.zero_add, hPK_vU_1]
  rw [show 241 = 40 + 201 by decide, pluckerChunk_add, Nat.zero_add, hPK_vU_2]
  rw [show 201 = 40 + 161 by decide, pluckerChunk_add, Nat.zero_add, hPK_vU_3]
  rw [show 161 = 40 + 121 by decide, pluckerChunk_add, Nat.zero_add, hPK_vU_4]
  rw [show 121 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_vU_5]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_vU_6]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_vU_7]
  exact hPK_vU_8

theorem win5_skewU :
    skewCheck win5.lo win5.hi 25000 win5.mU win5.skU = true := by
  change skewCheck 2801 3050 25000 22 ⟨147, 201, 60, 60, 22, 34, 174⟩ = true
  exact skewCheck_of_vals hTS_vU hTR_vU hPK_zU hPK_vU (by decide +kernel)

theorem win5_ok : windowCheck win5 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h0_ok

end Koala7000.MiddleBanks
