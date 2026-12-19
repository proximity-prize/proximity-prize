import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 738, 774, 810, 846, 881, 915, 948, 980, 1011, 1041, 1070, 1098, 1125, 1151, 1176, 1200, 1223, 1245, 1266, 1286, 1305, 1323, 1340, 1356, 1371, 1385, 1398, 1410, 1421, 1431, 1440, 1448, 1455, 1461, 1466, 1470, 1473, 1475]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266, 1302, 1339, 1376, 1414, 1452]
private theorem hMF_o4 : cFastB 75 75 35 312 75 75 = 1476 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1476 = 38 := by decide +kernel
private theorem hML_o4 : buildCMid 75 75 35 312 (nmin (237 + 1) 75) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1476 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 237 75 75 35 = (295938, 40434528, 14352780) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 174 75 75 35 80 158 0 = 928971 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 174 75 75 35 80 78 928971 = 7782371 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 174 75 75 35 78 0 7782371 = 14944415 := by decide +kernel
private theorem hTR_o4 : triRankFastB 174 237 75 75 35 = 14944415 := by
  apply triRankFastB_of_chunk
  rw [show 237 + 1 = 80 + 158 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 158 = 80 + 78 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 237 75 75 35 312 4 38 cML_o4 rIL_o4 1476 40 347 0 0 = (1282001, 10260675) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 237 75 75 35 312 4 38 cML_o4 rIL_o4 1476 40 307 1282001 10260675 = (8812671, 101588879) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 237 75 75 35 312 4 38 cML_o4 rIL_o4 1476 40 267 8812671 101588879 = (18978569, 386342239) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 237 75 75 35 312 4 38 cML_o4 rIL_o4 1476 40 227 18978569 386342239 = (27042213, 892558261) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 237 75 75 35 312 4 38 cML_o4 rIL_o4 1476 40 187 27042213 892558261 = (32748413, 1475717621) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 237 75 75 35 312 4 38 cML_o4 rIL_o4 1476 40 147 32748413 1475717621 = (36093162, 1947432617) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 237 75 75 35 312 4 38 cML_o4 rIL_o4 1476 40 107 36093162 1947432617 = (37245242, 2152108550) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 237 75 75 35 312 4 38 cML_o4 rIL_o4 1476 40 67 37245242 2152108550 = (37306006, 2164923876) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 237 75 75 35 312 4 38 cML_o4 rIL_o4 1476 40 27 37306006 2164923876 = (37306006, 2164923876) := by decide +kernel
private theorem hPK_o4_9 : pluckerChunk 237 75 75 35 312 4 38 cML_o4 rIL_o4 1476 27 0 37306006 2164923876 = (37306006, 2164923876) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 237 75 75 35 312 4 = (37306006, 2164923876) := by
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
  change rowCheck 3011 3340 1 ⟨174, 237, 75, 75, 35, 4, 309003⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 902, 943, 984, 1025, 1065, 1104, 1142, 1179, 1215, 1250, 1284, 1317, 1349, 1380, 1410, 1439, 1467, 1494, 1520, 1545, 1569, 1592, 1614, 1635, 1655, 1674, 1692, 1709, 1725, 1740, 1754, 1767, 1779, 1790, 1800, 1809, 1817, 1824, 1830, 1835, 1839, 1842, 1844]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437, 1476, 1515, 1555, 1595, 1636, 1677, 1719, 1761, 1804]
private theorem hMF_o5 : cFastB 84 84 40 346 84 84 = 1845 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1845 = 42 := by decide +kernel
private theorem hML_o5 : buildCMid 84 84 40 346 (nmin (262 + 1) 84) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1845 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 262 84 84 40 = (407745, 61692495, 22173620) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 193 84 84 40 80 183 0 = 1086313 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 193 84 84 40 80 103 1086313 = 8974510 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 193 84 84 40 80 23 8974510 = 22471250 := by decide +kernel
private theorem hTR_o5_3 : triRankChunk 193 84 84 40 23 0 22471250 = 22877200 := by decide +kernel
private theorem hTR_o5 : triRankFastB 193 262 84 84 40 = 22877200 := by
  apply triRankFastB_of_chunk
  rw [show 262 + 1 = 80 + 183 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 183 = 80 + 103 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  rw [show 103 = 80 + 23 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_2]
  exact hTR_o5_3
private theorem hPK_o5_0 : pluckerChunk 262 84 84 40 346 5 42 cML_o5 rIL_o5 1845 40 390 0 0 = (1424801, 12824012) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 262 84 84 40 346 5 42 cML_o5 rIL_o5 1845 40 350 1424801 12824012 = (9973291, 123833662) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 262 84 84 40 346 5 42 cML_o5 rIL_o5 1845 40 310 9973291 123833662 = (24420240, 474171819) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 262 84 84 40 346 5 42 cML_o5 rIL_o5 1845 40 270 24420240 474171819 = (36572661, 1148207345) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 262 84 84 40 346 5 42 cML_o5 rIL_o5 1845 40 230 36572661 1148207345 = (45809481, 2021346865) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 262 84 84 40 346 5 42 cML_o5 rIL_o5 1845 40 190 45809481 2021346865 = (52094301, 2862959985) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 262 84 84 40 346 5 42 cML_o5 rIL_o5 1845 40 150 52094301 2862959985 = (55440735, 3439537302) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 262 84 84 40 346 5 42 cML_o5 rIL_o5 1845 40 110 55440735 3439537302 = (56337375, 3626412579) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 262 84 84 40 346 5 42 cML_o5 rIL_o5 1845 40 70 56337375 3626412579 = (56352451, 3630088393) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 262 84 84 40 346 5 42 cML_o5 rIL_o5 1845 40 30 56352451 3630088393 = (56352451, 3630088393) := by decide +kernel
private theorem hPK_o5_10 : pluckerChunk 262 84 84 40 346 5 42 cML_o5 rIL_o5 1845 30 0 56352451 3630088393 = (56352451, 3630088393) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 262 84 84 40 346 5 = (56352451, 3630088393) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 84 + 346 = 40 + 390 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 390 = 40 + 350 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 350 = 40 + 310 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 310 = 40 + 270 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 270 = 40 + 230 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 230 = 40 + 190 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 190 = 40 + 150 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 150 = 40 + 110 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 110 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_9]
  exact hPK_o5_10
private theorem row_o5_ok : rowCheck win6.lo win6.hi 1 (win6.ones 5) = true := by
  change rowCheck 3011 3340 1 ⟨193, 262, 84, 84, 40, 5, 61800⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 945, 987, 1029, 1071, 1113, 1155, 1196, 1236, 1275, 1313, 1350, 1386, 1421, 1455, 1488, 1520, 1551, 1581, 1610, 1638, 1665, 1691, 1716, 1740, 1763, 1785, 1806, 1826, 1845, 1863, 1880, 1896, 1911, 1925, 1938, 1950, 1961, 1971, 1980, 1988, 1995, 2001, 2006, 2010, 2013, 2015]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659, 1701, 1743, 1786, 1829, 1873, 1917, 1962, 2007]
private theorem hMF_o6 : cFastB 88 88 41 360 88 88 = 2016 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 2016 = 44 := by decide +kernel
private theorem hML_o6 : buildCMid 88 88 41 360 (nmin (272 + 1) 88) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 2016 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 272 88 88 41 = (461664, 72601368, 26268151) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 200 88 88 41 80 193 0 = 1141962 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 200 88 88 41 80 113 1141962 = 9415356 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 200 88 88 41 80 33 9415356 = 25575668 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 200 88 88 41 33 0 25575668 = 26727588 := by decide +kernel
private theorem hTR_o6 : triRankFastB 200 272 88 88 41 = 26727588 := by
  apply triRankFastB_of_chunk
  rw [show 272 + 1 = 80 + 193 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 193 = 80 + 113 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 113 = 80 + 33 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  exact hTR_o6_3
private theorem hPK_o6_0 : pluckerChunk 272 88 88 41 360 6 44 cML_o6 rIL_o6 2016 40 408 0 0 = (1478351, 14782864) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 272 88 88 41 360 6 44 cML_o6 rIL_o6 2016 40 368 1478351 14782864 = (10379191, 139205054) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 272 88 88 41 360 6 44 cML_o6 rIL_o6 2016 40 328 10379191 139205054 = (26646464, 528020516) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 272 88 88 41 360 6 44 cML_o6 rIL_o6 2016 40 288 26646464 528020516 = (40723722, 1283809791) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 272 88 88 41 360 6 44 cML_o6 rIL_o6 2016 40 248 40723722 1283809791 = (51639282, 2292895191) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 272 88 88 41 360 6 44 cML_o6 rIL_o6 2016 40 208 51639282 2292895191 = (59329242, 3307538991) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 272 88 88 41 360 6 44 cML_o6 rIL_o6 2016 40 168 59329242 3307538991 = (63795877, 4070133471) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 272 88 88 41 360 6 44 cML_o6 rIL_o6 2016 40 128 63795877 4070133471 = (65351927, 4393420995) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 272 88 88 41 360 6 44 cML_o6 rIL_o6 2016 40 88 65351927 4393420995 = (65452341, 4417732819) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 272 88 88 41 360 6 44 cML_o6 rIL_o6 2016 40 48 65452341 4417732819 = (65452341, 4417732819) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 272 88 88 41 360 6 44 cML_o6 rIL_o6 2016 40 8 65452341 4417732819 = (65452341, 4417732819) := by decide +kernel
private theorem hPK_o6_11 : pluckerChunk 272 88 88 41 360 6 44 cML_o6 rIL_o6 2016 8 0 65452341 4417732819 = (65452341, 4417732819) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 272 88 88 41 360 6 = (65452341, 4417732819) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 88 + 360 = 40 + 408 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 408 = 40 + 368 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 368 = 40 + 328 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 328 = 40 + 288 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 288 = 40 + 248 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 248 = 40 + 208 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 208 = 40 + 168 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 168 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_10]
  exact hPK_o6_11
private theorem row_o6_ok : rowCheck win6.lo win6.hi 1 (win6.ones 6) = true := by
  change rowCheck 3011 3340 1 ⟨200, 272, 88, 88, 41, 6, 62203⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1034, 1078, 1122, 1166, 1210, 1254, 1298, 1341, 1383, 1424, 1464, 1503, 1541, 1578, 1614, 1649, 1683, 1716, 1748, 1779, 1809, 1838, 1866, 1893, 1919, 1944, 1968, 1991, 2013, 2034, 2054, 2073, 2091, 2108, 2124, 2139, 2153, 2166, 2178, 2189, 2199, 2208, 2216, 2223, 2229, 2234, 2238, 2241, 2243]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852, 1896, 1941, 1986, 2032, 2078, 2125, 2172, 2220]
private theorem hMF_o7 : cFastB 93 93 43 386 93 93 = 2244 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 2244 = 47 := by decide +kernel
private theorem hML_o7 : buildCMid 93 93 43 386 (nmin (293 + 1) 93) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 2244 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 293 93 93 43 = (555390, 93853430, 33406450) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 215 93 93 43 50 244 0 = 267555 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 215 93 93 43 50 194 267555 = 2228141 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 215 93 93 43 50 144 2228141 = 7838073 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 215 93 93 43 50 94 7838073 = 18669559 := by decide +kernel
private theorem hTR_o7_4 : triRankChunk 215 93 93 43 50 44 18669559 = 31801634 := by decide +kernel
private theorem hTR_o7_5 : triRankChunk 215 93 93 43 44 0 31801634 = 34575779 := by decide +kernel
private theorem hTR_o7 : triRankFastB 215 293 93 93 43 = 34575779 := by
  apply triRankFastB_of_chunk
  rw [show 293 + 1 = 50 + 244 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 244 = 50 + 194 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 194 = 50 + 144 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  rw [show 144 = 50 + 94 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_3]
  rw [show 94 = 50 + 44 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_4]
  exact hTR_o7_5
private theorem hPK_o7_0 : pluckerChunk 293 93 93 43 386 7 47 cML_o7 rIL_o7 2244 40 439 0 0 = (1597351, 17566995) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 293 93 93 43 386 7 47 cML_o7 rIL_o7 2244 40 399 1597351 17566995 = (11281191, 162482025) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 293 93 93 43 386 7 47 cML_o7 rIL_o7 2244 40 359 11281191 162482025 = (30605661, 614060261) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 293 93 93 43 386 7 47 cML_o7 rIL_o7 2244 40 319 30605661 614060261 = (48190620, 1511404045) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 293 93 93 43 386 7 47 cML_o7 rIL_o7 2244 40 279 48190620 1511404045 = (62307854, 2770729243) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 293 93 93 43 386 7 47 cML_o7 rIL_o7 2244 40 239 62307854 2770729243 = (72834814, 4127186483) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 293 93 93 43 386 7 47 cML_o7 rIL_o7 2244 40 199 72834814 4127186483 = (79771374, 5293560523) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 293 93 93 43 386 7 47 cML_o7 rIL_o7 2244 40 159 79771374 5293560523 = (83180580, 5996914771) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 293 93 93 43 386 7 47 cML_o7 rIL_o7 2244 40 119 83180580 5996914771 = (83933070, 6179357023) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 293 93 93 43 386 7 47 cML_o7 rIL_o7 2244 40 79 83933070 6179357023 = (83936384, 6180287742) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 293 93 93 43 386 7 47 cML_o7 rIL_o7 2244 40 39 83936384 6180287742 = (83936384, 6180287742) := by decide +kernel
private theorem hPK_o7_11 : pluckerChunk 293 93 93 43 386 7 47 cML_o7 rIL_o7 2244 39 0 83936384 6180287742 = (83936384, 6180287742) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 293 93 93 43 386 7 = (83936384, 6180287742) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 93 + 386 = 40 + 439 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 439 = 40 + 399 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 399 = 40 + 359 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 359 = 40 + 319 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 319 = 40 + 279 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 279 = 40 + 239 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 239 = 40 + 199 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 199 = 40 + 159 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 159 = 40 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 119 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_10]
  exact hPK_o7_11
private theorem row_o7_ok : rowCheck win6.lo win6.hi 1 (win6.ones 7) = true := by
  change rowCheck 3011 3340 1 ⟨215, 293, 93, 93, 43, 7, 74385⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1430, 1482, 1534, 1586, 1638, 1690, 1742, 1794, 1845, 1895, 1944, 1992, 2039, 2085, 2130, 2174, 2217, 2259, 2300, 2340, 2379, 2417, 2454, 2490, 2525, 2559, 2592, 2624, 2655, 2685, 2714, 2742, 2769, 2795, 2820, 2844, 2867, 2889, 2910, 2930, 2949, 2967, 2984, 3000, 3015, 3029, 3042, 3054, 3065, 3075, 3084, 3092, 3099, 3105, 3110, 3114, 3117]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276, 297, 319, 341, 364, 387, 411, 435, 460, 485, 511, 537, 564, 591, 619, 647, 676, 705, 735, 765, 796, 827, 859, 891, 924, 957, 991, 1025, 1060, 1095, 1131, 1167, 1204, 1241, 1279, 1317, 1356, 1395, 1435, 1475, 1516, 1557, 1599, 1641, 1684, 1727, 1771, 1815, 1860, 1905, 1951, 1997, 2044, 2091, 2139, 2187, 2236, 2285, 2335, 2385, 2436, 2487, 2539, 2591, 2644, 2697, 2751, 2805, 2860, 2915, 2971, 3027, 3084]
private theorem hMF_o8 : cFastB 110 109 51 454 109 110 = 3119 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 3119 = 55 := by decide +kernel
private theorem hML_o8 : buildCMid 110 109 51 454 (nmin (344 + 1) 109) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 10 3119 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 344 110 109 51 = (904565, 179634995, 64378490) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 253 110 109 51 50 295 0 = 338297 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 253 110 109 51 50 245 338297 = 2666894 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 253 110 109 51 50 195 2666894 = 9291159 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 253 110 109 51 50 145 9291159 = 22426509 := by decide +kernel
private theorem hTR_o8_4 : triRankChunk 253 110 109 51 50 95 22426509 = 43143040 := by decide +kernel
private theorem hTR_o8_5 : triRankChunk 253 110 109 51 50 45 43143040 = 62776860 := by decide +kernel
private theorem hTR_o8_6 : triRankChunk 253 110 109 51 45 0 62776860 = 66344160 := by decide +kernel
private theorem hTR_o8 : triRankFastB 253 344 110 109 51 = 66344160 := by
  apply triRankFastB_of_chunk
  rw [show 344 + 1 = 50 + 295 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 295 = 50 + 245 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 245 = 50 + 195 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  rw [show 195 = 50 + 145 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_3]
  rw [show 145 = 50 + 95 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_4]
  rw [show 95 = 50 + 45 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_5]
  exact hTR_o8_6
private theorem hPK_o8_0 : pluckerChunk 344 110 109 51 454 10 55 cML_o8 rIL_o8 3119 28 536 0 0 = (687375, 8928326) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 344 110 109 51 454 10 55 cML_o8 rIL_o8 3119 28 508 687375 8928326 = (4894823, 75104866) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 344 110 109 51 454 10 55 cML_o8 rIL_o8 3119 28 480 4894823 75104866 = (15429456, 273542593) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 344 110 109 51 454 10 55 cML_o8 rIL_o8 3119 28 452 15429456 273542593 = (34500657, 695566543) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 344 110 109 51 454 10 55 cML_o8 rIL_o8 3119 28 424 34500657 695566543 = (56997554, 1430964323) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 344 110 109 51 454 10 55 cML_o8 rIL_o8 3119 28 396 56997554 1430964323 = (77636340, 2536813923) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 344 110 109 51 454 10 55 cML_o8 rIL_o8 3119 28 368 77636340 2536813923 = (96008958, 3992827870) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 344 110 109 51 454 10 55 cML_o8 rIL_o8 3119 28 340 96008958 3992827870 = (111949652, 5698445910) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 344 110 109 51 454 10 55 cML_o8 rIL_o8 3119 28 312 111949652 5698445910 = (125445050, 7519095566) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 344 110 109 51 454 10 55 cML_o8 rIL_o8 3119 28 284 125445050 7519095566 = (136495152, 9317840262) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 344 110 109 51 454 10 55 cML_o8 rIL_o8 3119 28 256 136495152 9317840262 = (145099958, 10957743422) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 344 110 109 51 454 10 55 cML_o8 rIL_o8 3119 28 228 145099958 10957743422 = (151259469, 12301868703) := by decide +kernel
private theorem hPK_o8_12 : pluckerChunk 344 110 109 51 454 10 55 cML_o8 rIL_o8 3119 28 200 151259469 12301868703 = (155018322, 13224814040) := by decide +kernel
private theorem hPK_o8_13 : pluckerChunk 344 110 109 51 454 10 55 cML_o8 rIL_o8 3119 28 172 155018322 13224814040 = (156738005, 13694028801) := by decide +kernel
private theorem hPK_o8_14 : pluckerChunk 344 110 109 51 454 10 55 cML_o8 rIL_o8 3119 28 144 156738005 13694028801 = (157131748, 13812489542) := by decide +kernel
private theorem hPK_o8_15 : pluckerChunk 344 110 109 51 454 10 55 cML_o8 rIL_o8 3119 28 116 157131748 13812489542 = (157135874, 13813855029) := by decide +kernel
private theorem hPK_o8_16 : pluckerChunk 344 110 109 51 454 10 55 cML_o8 rIL_o8 3119 28 88 157135874 13813855029 = (157135874, 13813855029) := by decide +kernel
private theorem hPK_o8_17 : pluckerChunk 344 110 109 51 454 10 55 cML_o8 rIL_o8 3119 28 60 157135874 13813855029 = (157135874, 13813855029) := by decide +kernel
private theorem hPK_o8_18 : pluckerChunk 344 110 109 51 454 10 55 cML_o8 rIL_o8 3119 28 32 157135874 13813855029 = (157135874, 13813855029) := by decide +kernel
private theorem hPK_o8_19 : pluckerChunk 344 110 109 51 454 10 55 cML_o8 rIL_o8 3119 28 4 157135874 13813855029 = (157135874, 13813855029) := by decide +kernel
private theorem hPK_o8_20 : pluckerChunk 344 110 109 51 454 10 55 cML_o8 rIL_o8 3119 4 0 157135874 13813855029 = (157135874, 13813855029) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 344 110 109 51 454 10 = (157135874, 13813855029) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 110 + 454 = 28 + 536 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 536 = 28 + 508 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 508 = 28 + 480 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 480 = 28 + 452 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 452 = 28 + 424 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 424 = 28 + 396 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 396 = 28 + 368 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 368 = 28 + 340 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 340 = 28 + 312 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 312 = 28 + 284 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 284 = 28 + 256 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  rw [show 256 = 28 + 228 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_11]
  rw [show 228 = 28 + 200 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_12]
  rw [show 200 = 28 + 172 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_13]
  rw [show 172 = 28 + 144 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_14]
  rw [show 144 = 28 + 116 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_15]
  rw [show 116 = 28 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_16]
  rw [show 88 = 28 + 60 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_17]
  rw [show 60 = 28 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_18]
  rw [show 32 = 28 + 4 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_19]
  exact hPK_o8_20
private theorem row_o8_ok : rowCheck win6.lo win6.hi 1 (win6.ones 8) = true := by
  change rowCheck 3011 3340 1 ⟨253, 344, 110, 109, 51, 10, 224163⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1080, 1125, 1170, 1215, 1260, 1304, 1347, 1389, 1430, 1470, 1509, 1547, 1584, 1620, 1655, 1689, 1722, 1754, 1785, 1815, 1844, 1872, 1899, 1925, 1950, 1974, 1997, 2019, 2040, 2060, 2079, 2097, 2114, 2130, 2145, 2159, 2172, 2184, 2195, 2205, 2214, 2222, 2229, 2235, 2240, 2244, 2247, 2249]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222, 1257, 1293, 1329, 1366, 1403, 1441, 1479, 1518, 1557, 1597, 1637, 1678, 1719, 1761, 1803, 1846, 1889, 1933, 1977, 2022, 2067, 2113, 2159, 2206]
private theorem hMF_o9 : cFastB 93 93 44 378 93 93 = 2250 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 2250 = 47 := by decide +kernel
private theorem hML_o9 : buildCMid 93 93 44 378 (nmin (285 + 1) 93) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 2250 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 285 93 93 44 = (538875, 88894500, 32429265) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 210 93 93 44 50 236 0 = 317771 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 210 93 93 44 50 186 317771 = 2448507 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 210 93 93 44 50 136 2448507 = 8352936 := by decide +kernel
private theorem hTR_o9_3 : triRankChunk 210 93 93 44 50 86 8352936 = 19538811 := by decide +kernel
private theorem hTR_o9_4 : triRankChunk 210 93 93 44 50 36 19538811 = 31243236 := by decide +kernel
private theorem hTR_o9_5 : triRankChunk 210 93 93 44 36 0 31243236 = 32793351 := by decide +kernel
private theorem hTR_o9 : triRankFastB 210 285 93 93 44 = 32793351 := by
  apply triRankFastB_of_chunk
  rw [show 285 + 1 = 50 + 236 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 236 = 50 + 186 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  rw [show 186 = 50 + 136 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_2]
  rw [show 136 = 50 + 86 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_3]
  rw [show 86 = 50 + 36 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_4]
  exact hTR_o9_5
private theorem hPK_o9_0 : pluckerChunk 285 93 93 44 378 1 47 cML_o9 rIL_o9 2250 40 431 0 0 = (1585451, 7923711) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 285 93 93 44 378 1 47 cML_o9 rIL_o9 2250 40 391 1585451 7923711 = (11190991, 94046301) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 285 93 93 44 378 1 47 cML_o9 rIL_o9 2250 40 351 11190991 94046301 = (30497635, 405482590) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 285 93 93 44 378 1 47 cML_o9 rIL_o9 2250 40 311 30497635 405482590 = (48549266, 1100581323) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 285 93 93 44 378 1 47 cML_o9 rIL_o9 2250 40 271 48549266 1100581323 = (63335631, 2195642768) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 285 93 93 44 378 1 47 cML_o9 rIL_o9 2250 40 231 63335631 2195642768 = (74529191, 3466952268) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 285 93 93 44 378 1 47 cML_o9 rIL_o9 2250 40 191 74529191 3466952268 = (82122751, 4627546568) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 285 93 93 44 378 1 47 cML_o9 rIL_o9 2250 40 151 82122751 4627546568 = (86162382, 5399268905) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 285 93 93 44 378 1 47 cML_o9 rIL_o9 2250 40 111 86162382 5399268905 = (87312032, 5660781718) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 285 93 93 44 378 1 47 cML_o9 rIL_o9 2250 40 71 87312032 5660781718 = (87342596, 5668820739) := by decide +kernel
private theorem hPK_o9_10 : pluckerChunk 285 93 93 44 378 1 47 cML_o9 rIL_o9 2250 40 31 87342596 5668820739 = (87342596, 5668820739) := by decide +kernel
private theorem hPK_o9_11 : pluckerChunk 285 93 93 44 378 1 47 cML_o9 rIL_o9 2250 31 0 87342596 5668820739 = (87342596, 5668820739) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 285 93 93 44 378 1 = (87342596, 5668820739) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 93 + 378 = 40 + 431 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 431 = 40 + 391 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 391 = 40 + 351 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 351 = 40 + 311 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 311 = 40 + 271 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 271 = 40 + 231 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 231 = 40 + 191 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 191 = 40 + 151 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  rw [show 151 = 40 + 111 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_8]
  rw [show 111 = 40 + 71 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_9]
  rw [show 71 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_10]
  exact hPK_o9_11
private theorem row_o9_ok : rowCheck win6.lo win6.hi 1 (win6.ones 9) = true := by
  change rowCheck 3011 3340 1 ⟨210, 285, 93, 93, 44, 1, 720⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 48, 53, 57, 60, 62]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61]
private theorem hMF_h0 : cFastB 14 14 6 63 14 14 = 63 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 63 = 7 := by decide +kernel
private theorem hML_h0 : buildCMid 14 14 6 63 (nmin (49 + 1) 14) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 63 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 49 14 14 6 = (2709, 75516, 24010) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 36 14 14 6 50 0 0 = 29393 := by decide +kernel
private theorem hTR_h0 : triRankFastB 36 49 14 14 6 = 29393 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 49 14 14 6 63 1 7 cML_h0 rIL_h0 63 40 37 0 0 = (60484, 620645) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 49 14 14 6 63 1 7 cML_h0 rIL_h0 63 37 0 60484 620645 = (69177, 903569) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 49 14 14 6 63 1 = (69177, 903569) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 14 + 63 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  exact hPK_h0_1
private theorem row_h0_ok : rowCheck win6.lo win6.hi 2 (win6.h0) = true := by
  change rowCheck 3011 3340 2 ⟨36, 49, 14, 14, 6, 1, 86⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 579, 606, 632, 657, 681, 704, 726, 747, 767, 786, 804, 821, 837, 852, 866, 879, 891, 902, 912, 921, 929, 936, 942, 947, 951, 954, 956]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441, 471, 502, 533, 565, 597, 630, 663, 697, 731, 766, 801, 837, 873, 910, 947]
private theorem hMF_h1 : cFastB 60 60 28 245 60 60 = 957 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 957 = 30 := by decide +kernel
private theorem hML_h1 : buildCMid 60 60 28 245 (nmin (185 + 1) 60) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 17 957 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 185 60 60 28 = (149292, 15972011, 5781730) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 136 60 60 28 80 106 0 = 813721 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 136 60 60 28 80 26 813721 = 5502216 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 136 60 60 28 26 0 5502216 = 5886327 := by decide +kernel
private theorem hTR_h1 : triRankFastB 136 185 60 60 28 = 5886327 := by
  apply triRankFastB_of_chunk
  rw [show 185 + 1 = 80 + 106 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  rw [show 106 = 80 + 26 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_1]
  exact hTR_h1_2
private theorem hPK_h1_0 : pluckerChunk 185 60 60 28 245 17 30 cML_h1 rIL_h1 957 40 265 0 0 = (895251, 18815403) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 185 60 60 28 245 17 30 cML_h1 rIL_h1 957 40 225 895251 18815403 = (5088529, 140342139) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 185 60 60 28 245 17 30 cML_h1 rIL_h1 957 40 185 5088529 140342139 = (8658464, 360475896) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 185 60 60 28 245 17 30 cML_h1 rIL_h1 957 40 145 8658464 360475896 = (10697204, 566089236) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 185 60 60 28 245 17 30 cML_h1 rIL_h1 957 40 105 10697204 566089236 = (11268460, 644400803) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 185 60 60 28 245 17 30 cML_h1 rIL_h1 957 40 65 11268460 644400803 = (11271882, 644992495) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 185 60 60 28 245 17 30 cML_h1 rIL_h1 957 40 25 11271882 644992495 = (11271882, 644992495) := by decide +kernel
private theorem hPK_h1_7 : pluckerChunk 185 60 60 28 245 17 30 cML_h1 rIL_h1 957 25 0 11271882 644992495 = (11271882, 644992495) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 185 60 60 28 245 17 = (11271882, 644992495) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 60 + 245 = 40 + 265 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 265 = 40 + 225 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 225 = 40 + 185 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 185 = 40 + 145 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 145 = 40 + 105 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 105 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_6]
  exact hPK_h1_7
private theorem row_h1_ok : rowCheck win6.lo win6.hi 2 (win6.h1) = true := by
  change rowCheck 3011 3340 2 ⟨136, 185, 60, 60, 28, 17, 179⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win6_ok : windowCheck win6 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
