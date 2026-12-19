import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 735, 770, 805, 839, 872, 904, 935, 965, 994, 1022, 1049, 1075, 1100, 1124, 1147, 1169, 1190, 1210, 1229, 1247, 1264, 1280, 1295, 1309, 1322, 1334, 1345, 1355, 1364, 1372, 1379, 1385, 1390, 1394, 1397, 1399]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266, 1302, 1339, 1376]
private theorem hMF_o4 : cFastB 73 73 34 300 73 73 = 1400 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1400 = 37 := by decide +kernel
private theorem hML_o4 : buildCMid 73 73 34 300 (nmin (227 + 1) 73) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1400 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 227 73 73 34 = (268100, 35157500, 12646690) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 167 73 73 34 80 148 0 = 955110 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 167 73 73 34 80 68 955110 = 7745325 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 167 73 73 34 68 0 7745325 = 12995955 := by decide +kernel
private theorem hTR_o4 : triRankFastB 167 227 73 73 34 = 12995955 := by
  apply triRankFastB_of_chunk
  rw [show 227 + 1 = 80 + 148 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 148 = 80 + 68 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 227 73 73 34 300 4 37 cML_o4 rIL_o4 1400 40 333 0 0 = (1222501, 9786285) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 227 73 73 34 300 4 37 cML_o4 rIL_o4 1400 40 293 1222501 9786285 = (8291721, 96448817) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 227 73 73 34 300 4 37 cML_o4 rIL_o4 1400 40 253 8291721 96448817 = (17347587, 362599349) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 227 73 73 34 300 4 37 cML_o4 rIL_o4 1400 40 213 17347587 362599349 = (24365256, 818323100) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 227 73 73 34 300 4 37 cML_o4 rIL_o4 1400 40 173 24365256 818323100 = (29144736, 1316840420) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 227 73 73 34 300 4 37 cML_o4 rIL_o4 1400 40 133 29144736 1316840420 = (31688435, 1679854492) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 227 73 73 34 300 4 37 cML_o4 rIL_o4 1400 40 93 31688435 1679854492 = (32327195, 1793665627) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 227 73 73 34 300 4 37 cML_o4 rIL_o4 1400 40 53 32327195 1793665627 = (32332635, 1794825818) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 227 73 73 34 300 4 37 cML_o4 rIL_o4 1400 40 13 32332635 1794825818 = (32332635, 1794825818) := by decide +kernel
private theorem hPK_o4_9 : pluckerChunk 227 73 73 34 300 4 37 cML_o4 rIL_o4 1400 13 0 32332635 1794825818 = (32332635, 1794825818) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 227 73 73 34 300 4 = (32332635, 1794825818) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 73 + 300 = 40 + 333 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 333 = 40 + 293 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 293 = 40 + 253 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 253 = 40 + 213 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 213 = 40 + 173 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 173 = 40 + 133 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 133 = 40 + 93 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 93 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_8]
  exact hPK_o4_9
private theorem row_o4_ok : rowCheck win5.lo win5.hi 1 (win5.ones 4) = true := by
  change rowCheck 2601 3010 1 ⟨167, 227, 73, 73, 34, 4, 88279⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 738, 774, 810, 846, 882, 918, 954, 989, 1023, 1056, 1088, 1119, 1149, 1178, 1206, 1233, 1259, 1284, 1308, 1331, 1353, 1374, 1394, 1413, 1431, 1448, 1464, 1479, 1493, 1506, 1518, 1529, 1539, 1548, 1556, 1563, 1569, 1574, 1578, 1581, 1583]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437, 1476, 1515, 1555]
private theorem hMF_o5 : cFastB 78 78 35 327 78 78 = 1584 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1584 = 39 := by decide +kernel
private theorem hML_o5 : buildCMid 78 78 35 327 (nmin (249 + 1) 78) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1584 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 249 78 78 35 = (334224, 47915076, 16817826) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 183 78 78 35 80 170 0 = 936330 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 183 78 78 35 80 90 936330 = 7977959 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 183 78 78 35 80 10 7977959 = 17765660 := by decide +kernel
private theorem hTR_o5_3 : triRankChunk 183 78 78 35 10 0 17765660 = 17804435 := by decide +kernel
private theorem hTR_o5 : triRankFastB 183 249 78 78 35 = 17804435 := by
  apply triRankFastB_of_chunk
  rw [show 249 + 1 = 80 + 170 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 170 = 80 + 90 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  rw [show 90 = 80 + 10 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_2]
  exact hTR_o5_3
private theorem hPK_o5_0 : pluckerChunk 249 78 78 35 327 5 39 cML_o5 rIL_o5 1584 40 365 0 0 = (1347451, 12129955) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 249 78 78 35 327 5 39 cML_o5 rIL_o5 1584 40 325 1347451 12129955 = (9365405, 116611644) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 249 78 78 35 327 5 39 cML_o5 rIL_o5 1584 40 285 9365405 116611644 = (20959010, 439080572) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 249 78 78 35 327 5 39 cML_o5 rIL_o5 1584 40 245 20959010 439080572 = (30334418, 1020527315) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 249 78 78 35 327 5 39 cML_o5 rIL_o5 1584 40 205 30334418 1020527315 = (37182978, 1715455995) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 249 78 78 35 327 5 39 cML_o5 rIL_o5 1584 40 165 37182978 1715455995 = (41497138, 2322135075) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 249 78 78 35 327 5 39 cML_o5 rIL_o5 1584 40 125 41497138 2322135075 = (43345914, 2651532305) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 249 78 78 35 327 5 39 cML_o5 rIL_o5 1584 40 85 43345914 2651532305 = (43576927, 2700511938) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 249 78 78 35 327 5 39 cML_o5 rIL_o5 1584 40 45 43576927 2700511938 = (43576927, 2700511938) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 249 78 78 35 327 5 39 cML_o5 rIL_o5 1584 40 5 43576927 2700511938 = (43576927, 2700511938) := by decide +kernel
private theorem hPK_o5_10 : pluckerChunk 249 78 78 35 327 5 39 cML_o5 rIL_o5 1584 5 0 43576927 2700511938 = (43576927, 2700511938) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 249 78 78 35 327 5 = (43576927, 2700511938) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 78 + 327 = 40 + 365 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 365 = 40 + 325 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 325 = 40 + 285 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 285 = 40 + 245 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 245 = 40 + 205 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 205 = 40 + 165 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 165 = 40 + 125 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 125 = 40 + 85 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 85 = 40 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  rw [show 45 = 40 + 5 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_9]
  exact hPK_o5_10
private theorem row_o5_ok : rowCheck win5.lo win5.hi 1 (win5.ones 5) = true := by
  change rowCheck 2601 3010 1 ⟨183, 249, 78, 78, 35, 5, 115732⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1034, 1078, 1122, 1166, 1210, 1254, 1297, 1339, 1380, 1420, 1459, 1497, 1534, 1570, 1605, 1639, 1672, 1704, 1735, 1765, 1794, 1822, 1849, 1875, 1900, 1924, 1947, 1969, 1990, 2010, 2029, 2047, 2064, 2080, 2095, 2109, 2122, 2134, 2145, 2155, 2164, 2172, 2179, 2185, 2190, 2194, 2197, 2199]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659, 1701, 1743, 1786, 1829, 1873, 1917, 1962, 2007, 2053, 2099, 2146, 2193]
private theorem hMF_o6 : cFastB 92 92 43 373 92 92 = 2200 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 2200 = 46 := by decide +kernel
private theorem hML_o6 : buildCMid 92 92 43 373 (nmin (281 + 1) 92) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 2200 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 281 92 92 43 = (519200, 84482750, 30884260) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 207 92 92 43 50 232 0 = 317159 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 207 92 92 43 50 182 317159 = 2434573 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 207 92 92 43 50 132 2434573 = 8289550 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 207 92 92 43 50 82 8289550 = 19319141 := by decide +kernel
private theorem hTR_o6_4 : triRankChunk 207 92 92 43 50 32 19319141 = 30018236 := by decide +kernel
private theorem hTR_o6_5 : triRankChunk 207 92 92 43 32 0 30018236 = 31117796 := by decide +kernel
private theorem hTR_o6 : triRankFastB 207 281 92 92 43 = 31117796 := by
  apply triRankFastB_of_chunk
  rw [show 281 + 1 = 50 + 232 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 232 = 50 + 182 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 182 = 50 + 132 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  rw [show 132 = 50 + 82 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_3]
  rw [show 82 = 50 + 32 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_4]
  exact hTR_o6_5
private theorem hPK_o6_0 : pluckerChunk 281 92 92 43 373 6 46 cML_o6 rIL_o6 2200 40 425 0 0 = (1531901, 15316915) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 281 92 92 43 373 6 46 cML_o6 rIL_o6 2200 40 385 1531901 15316915 = (10785091, 144603155) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 281 92 92 43 373 6 46 cML_o6 rIL_o6 2200 40 345 10785091 144603155 = (28934424, 552240870) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 281 92 92 43 373 6 46 cML_o6 rIL_o6 2200 40 305 28934424 552240870 = (45259135, 1366457118) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 281 92 92 43 373 6 46 cML_o6 rIL_o6 2200 40 265 45259135 1366457118 = (58189611, 2503463508) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 281 92 92 43 373 6 46 cML_o6 rIL_o6 2200 40 225 58189611 2503463508 = (67600251, 3703380948) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 281 92 92 43 373 6 46 cML_o6 rIL_o6 2200 40 185 67600251 3703380948 = (73490930, 4684636959) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 281 92 92 43 373 6 46 cML_o6 rIL_o6 2200 40 145 73490930 4684636959 = (76026430, 5202493506) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 281 92 92 43 373 6 46 cML_o6 rIL_o6 2200 40 105 76026430 5202493506 = (76392959, 5290178442) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 281 92 92 43 373 6 46 cML_o6 rIL_o6 2200 40 65 76392959 5290178442 = (76392959, 5290178442) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 281 92 92 43 373 6 46 cML_o6 rIL_o6 2200 40 25 76392959 5290178442 = (76392959, 5290178442) := by decide +kernel
private theorem hPK_o6_11 : pluckerChunk 281 92 92 43 373 6 46 cML_o6 rIL_o6 2200 25 0 76392959 5290178442 = (76392959, 5290178442) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 281 92 92 43 373 6 = (76392959, 5290178442) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 92 + 373 = 40 + 425 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 425 = 40 + 385 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 385 = 40 + 345 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 345 = 40 + 305 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 305 = 40 + 265 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 265 = 40 + 225 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 225 = 40 + 185 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 185 = 40 + 145 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 145 = 40 + 105 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 105 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_10]
  exact hPK_o6_11
private theorem row_o6_ok : rowCheck win5.lo win5.hi 1 (win5.ones 6) = true := by
  change rowCheck 2601 3010 1 ⟨207, 281, 92, 92, 43, 6, 3154⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1034, 1078, 1122, 1166, 1209, 1251, 1292, 1332, 1371, 1409, 1446, 1482, 1517, 1551, 1584, 1616, 1647, 1677, 1706, 1734, 1761, 1787, 1812, 1836, 1859, 1881, 1902, 1922, 1941, 1959, 1976, 1992, 2007, 2021, 2034, 2046, 2057, 2067, 2076, 2084, 2091, 2097, 2102, 2106, 2109, 2111]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852, 1896, 1941, 1986, 2032, 2078]
private theorem hMF_o7 : cFastB 90 90 43 369 90 90 = 2112 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 2112 = 45 := by decide +kernel
private theorem hML_o7 : buildCMid 90 90 43 369 (nmin (279 + 1) 90) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 2112 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 279 90 90 43 = (496320, 80030896, 28924742) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 205 90 90 43 80 200 0 = 1153001 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 205 90 90 43 80 120 1153001 = 9578780 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 205 90 90 43 80 40 9578780 = 27417335 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 205 90 90 43 40 0 27417335 = 29434945 := by decide +kernel
private theorem hTR_o7 : triRankFastB 205 279 90 90 43 = 29434945 := by
  apply triRankFastB_of_chunk
  rw [show 279 + 1 = 80 + 200 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 200 = 80 + 120 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 120 = 80 + 40 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 279 90 90 43 369 7 45 cML_o7 rIL_o7 2112 40 419 0 0 = (1514051, 16652949) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 279 90 90 43 369 7 45 cML_o7 rIL_o7 2112 40 379 1514051 16652949 = (10649791, 153453579) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 279 90 90 43 369 7 45 cML_o7 rIL_o7 2112 40 339 10649791 153453579 = (27998982, 575862339) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 279 90 90 43 369 7 45 cML_o7 rIL_o7 2112 40 299 27998982 575862339 = (43255113, 1395579258) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 279 90 90 43 369 7 45 cML_o7 rIL_o7 2112 40 259 43255113 1395579258 = (55206993, 2499999458) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 279 90 90 43 369 7 45 cML_o7 rIL_o7 2112 40 219 55206993 2499999458 = (63779673, 3631290058) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 279 90 90 43 369 7 45 cML_o7 rIL_o7 2112 40 179 63779673 3631290058 = (68973409, 4519164642) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 279 90 90 43 369 7 45 cML_o7 rIL_o7 2112 40 139 68973409 4519164642 = (71007279, 4942984559) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 279 90 90 43 369 7 45 cML_o7 rIL_o7 2112 40 99 71007279 4942984559 = (71215194, 4993490161) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 279 90 90 43 369 7 45 cML_o7 rIL_o7 2112 40 59 71215194 4993490161 = (71215194, 4993490161) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 279 90 90 43 369 7 45 cML_o7 rIL_o7 2112 40 19 71215194 4993490161 = (71215194, 4993490161) := by decide +kernel
private theorem hPK_o7_11 : pluckerChunk 279 90 90 43 369 7 45 cML_o7 rIL_o7 2112 19 0 71215194 4993490161 = (71215194, 4993490161) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 279 90 90 43 369 7 = (71215194, 4993490161) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 90 + 369 = 40 + 419 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 419 = 40 + 379 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 379 = 40 + 339 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 339 = 40 + 299 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 299 = 40 + 259 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 259 = 40 + 219 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 219 = 40 + 179 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 179 = 40 + 139 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 139 = 40 + 99 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 99 = 40 + 59 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  rw [show 59 = 40 + 19 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_10]
  exact hPK_o7_11
private theorem row_o7_ok : rowCheck win5.lo win5.hi 1 (win5.ones 7) = true := by
  change rowCheck 2601 3010 1 ⟨205, 279, 90, 90, 43, 7, 16885⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1274, 1323, 1372, 1421, 1470, 1519, 1568, 1617, 1665, 1712, 1758, 1803, 1847, 1890, 1932, 1973, 2013, 2052, 2090, 2127, 2163, 2198, 2232, 2265, 2297, 2328, 2358, 2387, 2415, 2442, 2468, 2493, 2517, 2540, 2562, 2583, 2603, 2622, 2640, 2657, 2673, 2688, 2702, 2715, 2727, 2738, 2748, 2757, 2765, 2772, 2778, 2783, 2787, 2790]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276, 297, 319, 341, 364, 387, 411, 435, 460, 485, 511, 537, 564, 591, 619, 647, 676, 705, 735, 765, 796, 827, 859, 891, 924, 957, 991, 1025, 1060, 1095, 1131, 1167, 1204, 1241, 1279, 1317, 1356, 1395, 1435, 1475, 1516, 1557, 1599, 1641, 1684, 1727, 1771, 1815, 1860, 1905, 1951, 1997, 2044, 2091, 2139, 2187, 2236, 2285, 2335, 2385, 2436, 2487, 2539, 2591, 2644, 2697, 2751]
private theorem hMF_o8 : cFastB 104 103 48 426 103 104 = 2792 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 2792 = 52 := by decide +kernel
private theorem hML_o8 : buildCMid 104 103 48 426 (nmin (322 + 1) 103) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 10 2792 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 322 104 103 48 = (756684, 140836928, 50875680) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 237 104 103 48 50 273 0 = 337295 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 237 104 103 48 50 223 337295 = 2617467 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 237 104 103 48 50 173 2617467 = 9027339 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 237 104 103 48 50 123 9027339 = 21562580 := by decide +kernel
private theorem hTR_o8_4 : triRankChunk 237 104 103 48 50 73 21562580 = 40187535 := by decide +kernel
private theorem hTR_o8_5 : triRankChunk 237 104 103 48 50 23 40187535 = 51455810 := by decide +kernel
private theorem hTR_o8_6 : triRankChunk 237 104 103 48 23 0 51455810 = 51962960 := by decide +kernel
private theorem hTR_o8 : triRankFastB 237 322 104 103 48 = 51962960 := by
  apply triRankFastB_of_chunk
  rw [show 322 + 1 = 50 + 273 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 273 = 50 + 223 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 223 = 50 + 173 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  rw [show 173 = 50 + 123 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_3]
  rw [show 123 = 50 + 73 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_4]
  rw [show 73 = 50 + 23 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_5]
  exact hTR_o8_6
private theorem hPK_o8_0 : pluckerChunk 322 104 103 48 426 10 52 cML_o8 rIL_o8 2792 28 502 0 0 = (640405, 8318706) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 322 104 103 48 426 10 52 cML_o8 rIL_o8 2792 28 474 640405 8318706 = (4546475, 69774376) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 322 104 103 48 426 10 52 cML_o8 rIL_o8 2792 28 446 4546475 69774376 = (14283850, 253343183) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 322 104 103 48 426 10 52 cML_o8 rIL_o8 2792 28 418 14283850 253343183 = (31440795, 641609863) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 322 104 103 48 426 10 52 cML_o8 rIL_o8 2792 28 390 31440795 641609863 = (49799535, 1308653832) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 322 104 103 48 426 10 52 cML_o8 rIL_o8 2792 28 362 49799535 1308653832 = (66352422, 2286100377) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 322 104 103 48 426 10 52 cML_o8 rIL_o8 2792 28 334 66352422 2286100377 = (80795015, 3525744692) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 322 104 103 48 426 10 52 cML_o8 rIL_o8 2792 28 306 80795015 3525744692 = (93049887, 4919528888) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 322 104 103 48 426 10 52 cML_o8 rIL_o8 2792 28 278 93049887 4919528888 = (103115831, 6345055676) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 322 104 103 48 426 10 52 cML_o8 rIL_o8 2792 28 250 103115831 6345055676 = (110992847, 7679745088) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 322 104 103 48 426 10 52 cML_o8 rIL_o8 2792 28 222 110992847 7679745088 = (116680935, 8801017156) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 322 104 103 48 426 10 52 cML_o8 rIL_o8 2792 28 194 116680935 8801017156 = (120199466, 9590899988) := by decide +kernel
private theorem hPK_o8_12 : pluckerChunk 322 104 103 48 426 10 52 cML_o8 rIL_o8 2792 28 166 120199466 9590899988 = (121823893, 9999788710) := by decide +kernel
private theorem hPK_o8_13 : pluckerChunk 322 104 103 48 426 10 52 cML_o8 rIL_o8 2792 28 138 121823893 9999788710 = (122199996, 10104870645) := by decide +kernel
private theorem hPK_o8_14 : pluckerChunk 322 104 103 48 426 10 52 cML_o8 rIL_o8 2792 28 110 122199996 10104870645 = (122204122, 10106145516) := by decide +kernel
private theorem hPK_o8_15 : pluckerChunk 322 104 103 48 426 10 52 cML_o8 rIL_o8 2792 28 82 122204122 10106145516 = (122204122, 10106145516) := by decide +kernel
private theorem hPK_o8_16 : pluckerChunk 322 104 103 48 426 10 52 cML_o8 rIL_o8 2792 28 54 122204122 10106145516 = (122204122, 10106145516) := by decide +kernel
private theorem hPK_o8_17 : pluckerChunk 322 104 103 48 426 10 52 cML_o8 rIL_o8 2792 28 26 122204122 10106145516 = (122204122, 10106145516) := by decide +kernel
private theorem hPK_o8_18 : pluckerChunk 322 104 103 48 426 10 52 cML_o8 rIL_o8 2792 26 0 122204122 10106145516 = (122204122, 10106145516) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 322 104 103 48 426 10 = (122204122, 10106145516) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 104 + 426 = 28 + 502 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 502 = 28 + 474 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 474 = 28 + 446 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 446 = 28 + 418 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 418 = 28 + 390 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 390 = 28 + 362 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 362 = 28 + 334 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 334 = 28 + 306 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 306 = 28 + 278 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 278 = 28 + 250 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 250 = 28 + 222 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  rw [show 222 = 28 + 194 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_11]
  rw [show 194 = 28 + 166 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_12]
  rw [show 166 = 28 + 138 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_13]
  rw [show 138 = 28 + 110 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_14]
  rw [show 110 = 28 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_15]
  rw [show 82 = 28 + 54 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_16]
  rw [show 54 = 28 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_17]
  exact hPK_o8_18
private theorem row_o8_ok : rowCheck win5.lo win5.hi 1 (win5.ones 8) = true := by
  change rowCheck 2601 3010 1 ⟨237, 322, 104, 103, 48, 10, 253966⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 740, 777, 814, 851, 888, 924, 959, 993, 1026, 1058, 1089, 1119, 1148, 1176, 1203, 1229, 1254, 1278, 1301, 1323, 1344, 1364, 1383, 1401, 1418, 1434, 1449, 1463, 1476, 1488, 1499, 1509, 1518, 1526, 1533, 1539, 1544, 1548, 1551, 1553]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222, 1257, 1293, 1329, 1366, 1403, 1441, 1479, 1518]
private theorem hMF_o9 : cFastB 77 77 36 315 77 77 = 1554 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1554 = 39 := by decide +kernel
private theorem hML_o9 : buildCMid 77 77 36 315 (nmin (238 + 1) 77) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1554 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 238 77 77 36 = (311577, 42872788, 15507218) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 175 77 77 36 80 159 0 = 1012724 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 175 77 77 36 80 79 1012724 = 8243819 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 175 77 77 36 79 0 8243819 = 15794446 := by decide +kernel
private theorem hTR_o9 : triRankFastB 175 238 77 77 36 = 15794446 := by
  apply triRankFastB_of_chunk
  rw [show 238 + 1 = 80 + 159 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 159 = 80 + 79 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 238 77 77 36 315 1 39 cML_o9 rIL_o9 1554 40 352 0 0 = (1305801, 6533028) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 238 77 77 36 315 1 39 cML_o9 rIL_o9 1554 40 312 1305801 6533028 = (9044653, 76446618) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 238 77 77 36 315 1 39 cML_o9 rIL_o9 1554 40 272 9044653 76446618 = (20144229, 318837556) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 238 77 77 36 315 1 39 cML_o9 rIL_o9 1554 40 232 20144229 318837556 = (29241558, 801606389) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 238 77 77 36 315 1 39 cML_o9 rIL_o9 1554 40 192 29241558 801606389 = (35874878, 1412922649) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 238 77 77 36 315 1 39 cML_o9 rIL_o9 1554 40 152 35874878 1412922649 = (40021803, 1956926079) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 238 77 77 36 315 1 39 cML_o9 rIL_o9 1554 40 112 40021803 1956926079 = (41772583, 2251854407) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 238 77 77 36 315 1 39 cML_o9 rIL_o9 1554 40 72 41772583 2251854407 = (41982615, 2294268732) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 238 77 77 36 315 1 39 cML_o9 rIL_o9 1554 40 32 41982615 2294268732 = (41982615, 2294268732) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 238 77 77 36 315 1 39 cML_o9 rIL_o9 1554 32 0 41982615 2294268732 = (41982615, 2294268732) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 238 77 77 36 315 1 = (41982615, 2294268732) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 77 + 315 = 40 + 352 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 352 = 40 + 312 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 312 = 40 + 272 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 272 = 40 + 232 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 232 = 40 + 192 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 192 = 40 + 152 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 152 = 40 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 112 = 40 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  rw [show 72 = 40 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_8]
  exact hPK_o9_9
private theorem row_o9_ok : rowCheck win5.lo win5.hi 1 (win5.ones 9) = true := by
  change rowCheck 2601 3010 1 ⟨175, 238, 77, 77, 36, 1, 778⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 59, 65, 70, 74, 77, 79]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78]
private theorem hMF_h0 : cFastB 16 16 7 69 16 16 = 80 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 80 = 8 := by decide +kernel
private theorem hML_h0 : buildCMid 16 16 7 69 (nmin (53 + 1) 16) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 80 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 53 16 16 7 = (3680, 111700, 37376) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 39 16 16 7 54 0 0 = 42883 := by decide +kernel
private theorem hTR_h0 : triRankFastB 39 53 16 16 7 = 42883 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 53 16 16 7 69 1 8 cML_h0 rIL_h0 80 40 45 0 0 = (83691, 804213) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 53 16 16 7 69 1 8 cML_h0 rIL_h0 80 40 5 83691 804213 = (102851, 1417587) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 53 16 16 7 69 1 8 cML_h0 rIL_h0 80 5 0 102851 1417587 = (102851, 1417587) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 53 16 16 7 69 1 = (102851, 1417587) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 16 + 69 = 40 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 45 = 40 + 5 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  exact hPK_h0_2
private theorem row_h0_ok : rowCheck win5.lo win5.hi 2 (win5.h0) = true := by
  change rowCheck 2601 3010 2 ⟨39, 53, 16, 16, 7, 1, 90⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 545, 571, 596, 620, 643, 665, 686, 706, 725, 743, 760, 776, 791, 805, 818, 830, 841, 851, 860, 868, 875, 881, 886, 890, 893, 895]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441, 471, 502, 533, 565, 597, 630, 663, 697, 731, 766, 801, 837, 873]
private theorem hMF_h1 : cFastB 58 58 27 239 58 58 = 896 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 896 = 29 := by decide +kernel
private theorem hML_h1 : buildCMid 58 58 27 239 (nmin (181 + 1) 58) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 17 896 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 181 58 58 27 = (137088, 14326816, 5132330) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 133 58 58 27 80 102 0 = 770563 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 133 58 58 27 80 22 770563 = 5057507 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 133 58 58 27 22 0 5057507 = 5294821 := by decide +kernel
private theorem hTR_h1 : triRankFastB 133 181 58 58 27 = 5294821 := by
  apply triRankFastB_of_chunk
  rw [show 181 + 1 = 80 + 102 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  rw [show 102 = 80 + 22 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_1]
  exact hTR_h1_2
private theorem hPK_h1_0 : pluckerChunk 181 58 58 27 239 17 29 cML_h1 rIL_h1 896 40 257 0 0 = (871451, 18316247) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 181 58 58 27 239 17 29 cML_h1 rIL_h1 896 40 217 871451 18316247 = (4770215, 134444084) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 181 58 58 27 239 17 29 cML_h1 rIL_h1 896 40 177 4770215 134444084 = (7934655, 335564044) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 181 58 58 27 239 17 29 cML_h1 rIL_h1 896 40 137 7934655 335564044 = (9665495, 513154404) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 181 58 58 27 239 17 29 cML_h1 rIL_h1 896 40 97 9665495 513154404 = (10062866, 567941812) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 181 58 58 27 239 17 29 cML_h1 rIL_h1 896 40 57 10062866 567941812 = (10062971, 567960371) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 181 58 58 27 239 17 29 cML_h1 rIL_h1 896 40 17 10062971 567960371 = (10062971, 567960371) := by decide +kernel
private theorem hPK_h1_7 : pluckerChunk 181 58 58 27 239 17 29 cML_h1 rIL_h1 896 17 0 10062971 567960371 = (10062971, 567960371) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 181 58 58 27 239 17 = (10062971, 567960371) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 58 + 239 = 40 + 257 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 257 = 40 + 217 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 217 = 40 + 177 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 177 = 40 + 137 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 137 = 40 + 97 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 97 = 40 + 57 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  rw [show 57 = 40 + 17 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_6]
  exact hPK_h1_7
private theorem row_h1_ok : rowCheck win5.lo win5.hi 2 (win5.h1) = true := by
  change rowCheck 2601 3010 2 ⟨133, 181, 58, 58, 27, 17, 179⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win5_ok : windowCheck win5 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
