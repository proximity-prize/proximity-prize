import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 726, 759, 791, 822, 852, 881, 909, 936, 962, 987, 1011, 1034, 1056, 1077, 1097, 1116, 1134, 1151, 1167, 1182, 1196, 1209, 1221, 1232, 1242, 1251, 1259, 1266, 1272, 1277, 1281, 1284, 1286]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266]
private theorem hMF_o4 : cFastB 70 70 32 287 70 70 = 1287 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1287 = 35 := by decide +kernel
private theorem hML_o4 : buildCMid 70 70 32 287 (nmin (217 + 1) 70) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1287 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 217 70 70 32 = (235521, 29535792, 10636791) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 160 70 70 32 80 138 0 = 936665 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 160 70 70 32 80 58 936665 = 7417945 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 160 70 70 32 58 0 7417945 = 10968440 := by decide +kernel
private theorem hTR_o4 : triRankFastB 160 217 70 70 32 = 10968440 := by
  apply triRankFastB_of_chunk
  rw [show 217 + 1 = 80 + 138 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 138 = 80 + 58 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 217 70 70 32 287 4 35 cML_o4 rIL_o4 1287 40 317 0 0 = (1163001, 9311895) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 217 70 70 32 287 4 35 cML_o4 rIL_o4 1287 40 277 1163001 9311895 = (7695300, 91252489) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 217 70 70 32 287 4 35 cML_o4 rIL_o4 1287 40 237 7695300 91252489 = (15457400, 337151110) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 217 70 70 32 287 4 35 cML_o4 rIL_o4 1287 40 197 15457400 337151110 = (21292280, 735665062) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 217 70 70 32 287 4 35 cML_o4 rIL_o4 1287 40 157 21292280 735665062 = (25068260, 1141761662) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 217 70 70 32 287 4 35 cML_o4 rIL_o4 1287 40 117 25068260 1141761662 = (26807629, 1394513969) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 217 70 70 32 287 4 35 cML_o4 rIL_o4 1287 40 77 26807629 1394513969 = (27066451, 1440822991) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 217 70 70 32 287 4 35 cML_o4 rIL_o4 1287 40 37 27066451 1440822991 = (27066451, 1440822991) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 217 70 70 32 287 4 35 cML_o4 rIL_o4 1287 37 0 27066451 1440822991 = (27066451, 1440822991) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 217 70 70 32 287 4 = (27066451, 1440822991) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 70 + 287 = 40 + 317 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 317 = 40 + 277 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 277 = 40 + 237 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 237 = 40 + 197 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 197 = 40 + 157 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 157 = 40 + 117 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 117 = 40 + 77 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 77 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  exact hPK_o4_8
private theorem row_o4_ok : rowCheck win4.lo win4.hi 1 (win4.ones 4) = true := by
  change rowCheck 2221 2600 1 ⟨160, 217, 70, 70, 32, 4, 92840⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 740, 777, 814, 851, 887, 922, 956, 989, 1021, 1052, 1082, 1111, 1139, 1166, 1192, 1217, 1241, 1264, 1286, 1307, 1327, 1346, 1364, 1381, 1397, 1412, 1426, 1439, 1451, 1462, 1472, 1481, 1489, 1496, 1502, 1507, 1511, 1514, 1516]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437, 1476, 1515]
private theorem hMF_o5 : cFastB 76 76 36 314 76 76 = 1517 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1517 = 38 := by decide +kernel
private theorem hML_o5 : buildCMid 76 76 36 314 (nmin (238 + 1) 76) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1517 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 238 76 76 36 = (304917, 41885887, 14994398) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 175 76 76 36 80 159 0 = 971785 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 175 76 76 36 80 79 971785 = 8023003 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 175 76 76 36 79 0 8023003 = 15492711 := by decide +kernel
private theorem hTR_o5 : triRankFastB 175 238 76 76 36 = 15492711 := by
  apply triRankFastB_of_chunk
  rw [show 238 + 1 = 80 + 159 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 159 = 80 + 79 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 238 76 76 36 314 5 38 cML_o5 rIL_o5 1517 40 350 0 0 = (1282001, 11542676) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 238 76 76 36 314 5 38 cML_o5 rIL_o5 1517 40 310 1282001 11542676 = (8844273, 110492952) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 238 76 76 36 314 5 38 cML_o5 rIL_o5 1517 40 270 8844273 110492952 = (19266016, 412188122) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 238 76 76 36 314 5 38 cML_o5 rIL_o5 1517 40 230 19266016 412188122 = (27514202, 939645388) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 238 76 76 36 314 5 38 cML_o5 rIL_o5 1517 40 190 27514202 939645388 = (33339022, 1541836828) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 238 76 76 36 314 5 38 cML_o5 rIL_o5 1517 40 150 33339022 1541836828 = (36736792, 2025083417) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 238 76 76 36 314 5 38 cML_o5 rIL_o5 1517 40 110 36736792 2025083417 = (37888632, 2231115536) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 238 76 76 36 314 5 38 cML_o5 rIL_o5 1517 40 70 37888632 2231115536 = (37945854, 2243263241) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 238 76 76 36 314 5 38 cML_o5 rIL_o5 1517 40 30 37945854 2243263241 = (37945854, 2243263241) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 238 76 76 36 314 5 38 cML_o5 rIL_o5 1517 30 0 37945854 2243263241 = (37945854, 2243263241) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 238 76 76 36 314 5 = (37945854, 2243263241) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 76 + 314 = 40 + 350 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 350 = 40 + 310 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 310 = 40 + 270 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 270 = 40 + 230 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 230 = 40 + 190 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 190 = 40 + 150 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 150 = 40 + 110 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 110 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  exact hPK_o5_9
private theorem row_o5_ok : rowCheck win4.lo win4.hi 1 (win4.ones 5) = true := by
  change rowCheck 2221 2600 1 ⟨175, 238, 76, 76, 36, 5, 18568⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 779, 817, 855, 893, 931, 969, 1007, 1044, 1080, 1115, 1149, 1182, 1214, 1245, 1275, 1304, 1332, 1359, 1385, 1410, 1434, 1457, 1479, 1500, 1520, 1539, 1557, 1574, 1590, 1605, 1619, 1632, 1644, 1655, 1665, 1674, 1682, 1689, 1695, 1700, 1704, 1707, 1709]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659, 1701]
private theorem hMF_o6 : cFastB 81 81 37 333 81 81 = 1710 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1710 = 41 := by decide +kernel
private theorem hML_o6 : buildCMid 81 81 37 333 (nmin (252 + 1) 81) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1710 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 252 81 81 37 = (363375, 52896570, 19003040) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 185 81 81 37 80 173 0 = 1027611 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 185 81 81 37 80 93 1027611 = 8540309 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 185 81 81 37 80 13 8540309 = 19368034 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 185 81 81 37 13 0 19368034 = 19448114 := by decide +kernel
private theorem hTR_o6 : triRankFastB 185 252 81 81 37 = 19448114 := by
  apply triRankFastB_of_chunk
  rw [show 252 + 1 = 80 + 173 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 173 = 80 + 93 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 93 = 80 + 13 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  exact hTR_o6_3
private theorem hPK_o6_0 : pluckerChunk 252 81 81 37 333 6 41 cML_o6 rIL_o6 1710 40 374 0 0 = (1359351, 13596084) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 252 81 81 37 333 6 41 cML_o6 rIL_o6 1710 40 334 1359351 13596084 = (9474410, 127207714) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 252 81 81 37 333 6 41 cML_o6 rIL_o6 1710 40 294 9474410 127207714 = (22120535, 473590033) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 252 81 81 37 333 6 41 cML_o6 rIL_o6 1710 40 254 22120535 473590033 = (32423343, 1101197703) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 252 81 81 37 333 6 41 cML_o6 rIL_o6 1710 40 214 32423343 1101197703 = (40003303, 1861438603) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 252 81 81 37 333 6 41 cML_o6 rIL_o6 1710 40 174 40003303 1861438603 = (44847263, 2537236303) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 252 81 81 37 333 6 41 cML_o6 rIL_o6 1710 40 134 44847263 2537236303 = (47014993, 2921531046) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 252 81 81 37 333 6 41 cML_o6 rIL_o6 1710 40 94 47014993 2921531046 = (47336701, 2989628613) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 252 81 81 37 333 6 41 cML_o6 rIL_o6 1710 40 54 47336701 2989628613 = (47336701, 2989628613) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 252 81 81 37 333 6 41 cML_o6 rIL_o6 1710 40 14 47336701 2989628613 = (47336701, 2989628613) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 252 81 81 37 333 6 41 cML_o6 rIL_o6 1710 14 0 47336701 2989628613 = (47336701, 2989628613) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 252 81 81 37 333 6 = (47336701, 2989628613) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 81 + 333 = 40 + 374 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 374 = 40 + 334 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 334 = 40 + 294 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 294 = 40 + 254 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 254 = 40 + 214 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 214 = 40 + 174 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 174 = 40 + 134 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 134 = 40 + 94 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 94 = 40 + 54 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 54 = 40 + 14 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  exact hPK_o6_10
private theorem row_o6_ok : rowCheck win4.lo win4.hi 1 (win4.ones 6) = true := by
  change rowCheck 2221 2600 1 ⟨185, 252, 81, 81, 37, 6, 7100⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 860, 900, 940, 980, 1020, 1059, 1097, 1134, 1170, 1205, 1239, 1272, 1304, 1335, 1365, 1394, 1422, 1449, 1475, 1500, 1524, 1547, 1569, 1590, 1610, 1629, 1647, 1664, 1680, 1695, 1709, 1722, 1734, 1745, 1755, 1764, 1772, 1779, 1785, 1790, 1794, 1797, 1799]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765]
private theorem hMF_o7 : cFastB 83 83 39 346 83 83 = 1800 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1800 = 42 := by decide +kernel
private theorem hML_o7 : buildCMid 83 83 39 346 (nmin (263 + 1) 83) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1800 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 263 83 83 39 = (400500, 60704400, 21515200) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 193 83 83 39 80 184 0 = 1000949 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 193 83 83 39 80 104 1000949 = 8561805 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 193 83 83 39 80 24 8561805 = 21960955 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 193 83 83 39 24 0 21960955 = 22417905 := by decide +kernel
private theorem hTR_o7 : triRankFastB 193 263 83 83 39 = 22417905 := by
  apply triRankFastB_of_chunk
  rw [show 263 + 1 = 80 + 184 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 184 = 80 + 104 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 104 = 80 + 24 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 263 83 83 39 346 7 42 cML_o7 rIL_o7 1800 40 389 0 0 = (1418851, 15608325) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 263 83 83 39 346 7 42 cML_o7 rIL_o7 1800 40 349 1418851 15608325 = (9928191, 143135355) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 263 83 83 39 346 7 42 cML_o7 rIL_o7 1800 40 309 9928191 143135355 = (23912950, 529070843) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 263 83 83 39 346 7 42 cML_o7 rIL_o7 1800 40 269 23912950 529070843 = (35488027, 1233610324) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 263 83 83 39 346 7 42 cML_o7 rIL_o7 1800 40 229 35488027 1233610324 = (44199787, 2107043524) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 263 83 83 39 346 7 42 cML_o7 rIL_o7 1800 40 189 44199787 2107043524 = (50031547, 2921417524) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 263 83 83 39 346 7 42 cML_o7 rIL_o7 1800 40 149 50031547 2921417524 = (53000983, 3449851682) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 263 83 83 39 346 7 42 cML_o7 rIL_o7 1800 40 109 53000983 3449851682 = (53679373, 3594847694) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 263 83 83 39 346 7 42 cML_o7 rIL_o7 1800 40 69 53679373 3594847694 = (53682715, 3595686149) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 263 83 83 39 346 7 42 cML_o7 rIL_o7 1800 40 29 53682715 3595686149 = (53682715, 3595686149) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 263 83 83 39 346 7 42 cML_o7 rIL_o7 1800 29 0 53682715 3595686149 = (53682715, 3595686149) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 263 83 83 39 346 7 = (53682715, 3595686149) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 83 + 346 = 40 + 389 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 389 = 40 + 349 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 349 = 40 + 309 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 309 = 40 + 269 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 269 = 40 + 229 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 229 = 40 + 189 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 189 = 40 + 149 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 149 = 40 + 109 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 109 = 40 + 69 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 69 = 40 + 29 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  exact hPK_o7_10
private theorem row_o7_ok : rowCheck win4.lo win4.hi 1 (win4.ones 7) = true := by
  change rowCheck 2221 2600 1 ⟨193, 263, 83, 83, 39, 7, 24685⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1034, 1078, 1122, 1166, 1210, 1254, 1298, 1342, 1386, 1430, 1473, 1515, 1556, 1596, 1635, 1673, 1710, 1746, 1781, 1815, 1848, 1880, 1911, 1941, 1970, 1998, 2025, 2051, 2076, 2100, 2123, 2145, 2166, 2186, 2205, 2223, 2240, 2256, 2271, 2285, 2298, 2310, 2321, 2331, 2340, 2348, 2355, 2361, 2366, 2370, 2373]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276, 297, 319, 341, 364, 387, 411, 435, 460, 485, 511, 537, 564, 591, 619, 647, 676, 705, 735, 765, 796, 827, 859, 891, 924, 957, 991, 1025, 1060, 1095, 1131, 1167, 1204, 1241, 1279, 1317, 1356, 1395, 1435, 1475, 1516, 1557, 1599, 1641, 1684, 1727, 1771, 1815, 1860, 1905, 1951, 1997, 2044, 2091, 2139, 2187, 2236, 2285, 2335]
private theorem hMF_o8 : cFastB 96 95 43 395 95 96 = 2375 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 2375 = 48 := by decide +kernel
private theorem hML_o8 : buildCMid 96 95 43 395 (nmin (299 + 1) 95) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 10 2375 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 299 96 95 43 = (598548, 103363032, 37057500) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 220 96 95 43 50 250 0 = 299348 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 220 96 95 43 50 200 299348 = 2382459 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 220 96 95 43 50 150 2382459 = 8264758 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 220 96 95 43 50 100 8264758 = 19613258 := by decide +kernel
private theorem hTR_o8_4 : triRankChunk 220 96 95 43 50 50 19613258 = 34153107 := by decide +kernel
private theorem hTR_o8_5 : triRankChunk 220 96 95 43 50 0 34153107 = 38193286 := by decide +kernel
private theorem hTR_o8 : triRankFastB 220 299 96 95 43 = 38193286 := by
  apply triRankFastB_of_chunk
  rw [show 299 + 1 = 50 + 250 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 250 = 50 + 200 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 200 = 50 + 150 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  rw [show 150 = 50 + 100 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_3]
  rw [show 100 = 50 + 50 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_4]
  exact hTR_o8_5
private theorem hPK_o8_0 : pluckerChunk 299 96 95 43 395 10 48 cML_o8 rIL_o8 2375 28 463 0 0 = (591300, 7681376) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 299 96 95 43 395 10 48 cML_o8 rIL_o8 2375 28 435 591300 7681376 = (4182293, 64201591) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 299 96 95 43 395 10 48 cML_o8 rIL_o8 2375 28 407 4182293 64201591 = (13086171, 232225618) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 299 96 95 43 395 10 48 cML_o8 rIL_o8 2375 28 379 13086171 232225618 = (27547897, 584030233) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 299 96 95 43 395 10 48 cML_o8 rIL_o8 2375 28 351 27547897 584030233 = (41497671, 1173163012) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 299 96 95 43 395 10 48 cML_o8 rIL_o8 2375 28 323 41497671 1173163012 = (53763852, 1997697000) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 299 96 95 43 395 10 48 cML_o8 rIL_o8 2375 28 295 53763852 1997697000 = (64181462, 2986368362) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 299 96 95 43 395 10 48 cML_o8 rIL_o8 2375 28 267 64181462 2986368362 = (72737072, 4037028252) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 299 96 95 43 395 10 48 cML_o8 rIL_o8 2375 28 239 72737072 4037028252 = (79430682, 5045404670) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 299 96 95 43 395 10 48 cML_o8 rIL_o8 2375 28 211 79430682 5045404670 = (84262292, 5907225616) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 299 96 95 43 395 10 48 cML_o8 rIL_o8 2375 28 183 84262292 5907225616 = (87239837, 6519958037) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 299 96 95 43 395 10 48 cML_o8 rIL_o8 2375 28 155 87239837 6519958037 = (88570677, 6829973906) := by decide +kernel
private theorem hPK_o8_12 : pluckerChunk 299 96 95 43 395 10 48 cML_o8 rIL_o8 2375 28 127 88570677 6829973906 = (88841941, 6900546027) := by decide +kernel
private theorem hPK_o8_13 : pluckerChunk 299 96 95 43 395 10 48 cML_o8 rIL_o8 2375 28 99 88841941 6900546027 = (88842837, 6900806346) := by decide +kernel
private theorem hPK_o8_14 : pluckerChunk 299 96 95 43 395 10 48 cML_o8 rIL_o8 2375 28 71 88842837 6900806346 = (88842837, 6900806346) := by decide +kernel
private theorem hPK_o8_15 : pluckerChunk 299 96 95 43 395 10 48 cML_o8 rIL_o8 2375 28 43 88842837 6900806346 = (88842837, 6900806346) := by decide +kernel
private theorem hPK_o8_16 : pluckerChunk 299 96 95 43 395 10 48 cML_o8 rIL_o8 2375 28 15 88842837 6900806346 = (88842837, 6900806346) := by decide +kernel
private theorem hPK_o8_17 : pluckerChunk 299 96 95 43 395 10 48 cML_o8 rIL_o8 2375 15 0 88842837 6900806346 = (88842837, 6900806346) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 299 96 95 43 395 10 = (88842837, 6900806346) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 96 + 395 = 28 + 463 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 463 = 28 + 435 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 435 = 28 + 407 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 407 = 28 + 379 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 379 = 28 + 351 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 351 = 28 + 323 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 323 = 28 + 295 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 295 = 28 + 267 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 267 = 28 + 239 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 239 = 28 + 211 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 211 = 28 + 183 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  rw [show 183 = 28 + 155 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_11]
  rw [show 155 = 28 + 127 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_12]
  rw [show 127 = 28 + 99 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_13]
  rw [show 99 = 28 + 71 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_14]
  rw [show 71 = 28 + 43 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_15]
  rw [show 43 = 28 + 15 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_16]
  exact hPK_o8_17
private theorem row_o8_ok : rowCheck win4.lo win4.hi 1 (win4.ones 8) = true := by
  change rowCheck 2221 2600 1 ⟨220, 299, 96, 95, 43, 10, 286739⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 663, 697, 731, 765, 798, 830, 861, 891, 920, 948, 975, 1001, 1026, 1050, 1073, 1095, 1116, 1136, 1155, 1173, 1190, 1206, 1221, 1235, 1248, 1260, 1271, 1281, 1290, 1298, 1305, 1311, 1316, 1320, 1323, 1325]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222, 1257, 1293]
private theorem hMF_o9 : cFastB 71 71 33 290 71 71 = 1326 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1326 = 36 := by decide +kernel
private theorem hML_o9 : buildCMid 71 71 33 290 (nmin (219 + 1) 71) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1326 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 219 71 71 33 = (244647, 30983537, 11218504) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 161 71 71 33 80 140 0 = 944384 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 161 71 71 33 80 60 944384 = 7536625 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 161 71 71 33 60 0 7536625 = 11407986 := by decide +kernel
private theorem hTR_o9 : triRankFastB 161 219 71 71 33 = 11407986 := by
  apply triRankFastB_of_chunk
  rw [show 219 + 1 = 80 + 140 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 140 = 80 + 60 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 219 71 71 33 290 1 36 cML_o9 rIL_o9 1326 40 321 0 0 = (1192751, 5970837) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 219 71 71 33 290 1 36 cML_o9 rIL_o9 1326 40 281 1192751 5970837 = (7978967, 69256031) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 219 71 71 33 290 1 36 cML_o9 rIL_o9 1326 40 241 7978967 69256031 = (16403986, 282537271) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 219 71 71 33 290 1 36 cML_o9 rIL_o9 1326 40 201 16403986 282537271 = (22962429, 672909509) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 219 71 71 33 290 1 36 cML_o9 rIL_o9 1326 40 161 22962429 672909509 = (27402789, 1111542049) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 219 71 71 33 290 1 36 cML_o9 rIL_o9 1326 40 121 27402789 1111542049 = (29728875, 1430278732) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 219 71 71 33 290 1 36 cML_o9 rIL_o9 1326 40 81 29728875 1430278732 = (30284385, 1525869212) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 219 71 71 33 290 1 36 cML_o9 rIL_o9 1326 40 41 30284385 1525869212 = (30287279, 1526469623) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 219 71 71 33 290 1 36 cML_o9 rIL_o9 1326 40 1 30287279 1526469623 = (30287279, 1526469623) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 219 71 71 33 290 1 36 cML_o9 rIL_o9 1326 1 0 30287279 1526469623 = (30287279, 1526469623) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 219 71 71 33 290 1 = (30287279, 1526469623) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 71 + 290 = 40 + 321 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 321 = 40 + 281 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 281 = 40 + 241 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 241 = 40 + 201 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 201 = 40 + 161 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 161 = 40 + 121 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 121 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_8]
  exact hPK_o9_9
private theorem row_o9_ok : rowCheck win4.lo win4.hi 1 (win4.ones 9) = true := by
  change rowCheck 2221 2600 1 ⟨161, 219, 71, 71, 33, 1, 766⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 71, 78, 84, 89, 93, 96, 98]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97]
private theorem hMF_h0 : cFastB 18 18 8 78 18 18 = 99 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 99 = 9 := by decide +kernel
private theorem hML_h0 : buildCMid 18 18 8 78 (nmin (60 + 1) 18) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 99 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 60 18 18 8 = (5148, 176781, 59034) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 44 18 18 8 61 0 0 = 67274 := by decide +kernel
private theorem hTR_h0 : triRankFastB 44 60 18 18 8 = 67274 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 60 18 18 8 78 1 9 cML_h0 rIL_h0 99 40 56 0 0 = (119148, 1069640) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 60 18 18 8 78 1 9 cML_h0 rIL_h0 99 40 16 119148 1069640 = (164126, 2528889) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 60 18 18 8 78 1 9 cML_h0 rIL_h0 99 16 0 164126 2528889 = (164126, 2528889) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 60 18 18 8 78 1 = (164126, 2528889) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 18 + 78 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  exact hPK_h0_2
private theorem row_h0_ok : rowCheck win4.lo win4.hi 2 (win4.h0) = true := by
  change rowCheck 2221 2600 2 ⟨44, 60, 18, 18, 8, 1, 91⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 566, 591, 615, 638, 660, 681, 701, 720, 738, 755, 771, 786, 800, 813, 825, 836, 846, 855, 863, 870, 876, 881, 885, 888, 890]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553, 584, 616, 648, 681, 714, 748, 782, 817, 852, 888]
private theorem hMF_h1 : cFastB 58 58 26 236 58 58 = 891 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 891 = 29 := by decide +kernel
private theorem hML_h1 : buildCMid 58 58 26 236 (nmin (178 + 1) 58) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 16 891 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 178 58 58 26 = (133650, 13765356, 4987062) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 131 58 58 26 80 99 0 = 795806 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 131 58 58 26 80 19 795806 = 4924800 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 131 58 58 26 19 0 4924800 = 5081075 := by decide +kernel
private theorem hTR_h1 : triRankFastB 131 178 58 58 26 = 5081075 := by
  apply triRankFastB_of_chunk
  rw [show 178 + 1 = 80 + 99 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  rw [show 99 = 80 + 19 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_1]
  exact hTR_h1_2
private theorem hPK_h1_0 : pluckerChunk 178 58 58 26 236 16 29 cML_h1 rIL_h1 891 40 254 0 0 = (859551, 17207118) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 178 58 58 26 236 16 29 cML_h1 rIL_h1 891 40 214 859551 17207118 = (4683113, 127052810) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 178 58 58 26 236 16 29 cML_h1 rIL_h1 891 40 174 4683113 127052810 = (7765133, 319176870) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 178 58 58 26 236 16 29 cML_h1 rIL_h1 891 40 134 7765133 319176870 = (9421553, 486998524) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 178 58 58 26 236 16 29 cML_h1 rIL_h1 891 40 94 9421553 486998524 = (9773839, 535007169) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 178 58 58 26 236 16 29 cML_h1 rIL_h1 891 40 54 9773839 535007169 = (9773842, 535007701) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 178 58 58 26 236 16 29 cML_h1 rIL_h1 891 40 14 9773842 535007701 = (9773842, 535007701) := by decide +kernel
private theorem hPK_h1_7 : pluckerChunk 178 58 58 26 236 16 29 cML_h1 rIL_h1 891 14 0 9773842 535007701 = (9773842, 535007701) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 178 58 58 26 236 16 = (9773842, 535007701) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 58 + 236 = 40 + 254 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 254 = 40 + 214 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 214 = 40 + 174 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 174 = 40 + 134 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 134 = 40 + 94 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 94 = 40 + 54 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  rw [show 54 = 40 + 14 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_6]
  exact hPK_h1_7
private theorem row_h1_ok : rowCheck win4.lo win4.hi 2 (win4.h1) = true := by
  change rowCheck 2221 2600 2 ⟨131, 178, 58, 58, 26, 16, 169⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win4_ok : windowCheck win4 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
