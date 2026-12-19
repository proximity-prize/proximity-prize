import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 740, 777, 814, 851, 888, 925, 961, 996, 1030, 1063, 1095, 1126, 1156, 1185, 1213, 1240, 1266, 1291, 1315, 1338, 1360, 1381, 1401, 1420, 1438, 1455, 1471, 1486, 1500, 1513, 1525, 1536, 1546, 1555, 1563, 1570, 1576, 1581, 1585, 1588, 1590]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138, 1172, 1207, 1242, 1278, 1314, 1351, 1388, 1426, 1464, 1503, 1542, 1582]
private theorem hMF_o4 : cFastB 78 78 36 320 78 78 = 1591 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1591 = 39 := by decide +kernel
private theorem hML_o4 : buildCMid 78 78 36 320 (nmin (242 + 1) 78) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 3 1591 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 242 78 78 36 = (324564, 45388048, 16352816) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 178 78 78 36 80 163 0 = 1015696 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 178 78 78 36 80 83 1015696 = 8313638 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 178 78 78 36 80 3 8313638 = 16750537 := by decide +kernel
private theorem hTR_o4_3 : triRankChunk 178 78 78 36 3 0 16750537 = 16752302 := by decide +kernel
private theorem hTR_o4 : triRankFastB 178 242 78 78 36 = 16752302 := by
  apply triRankFastB_of_chunk
  rw [show 242 + 1 = 80 + 163 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 163 = 80 + 83 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  rw [show 83 = 80 + 3 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_2]
  exact hTR_o4_3
private theorem hPK_o4_0 : pluckerChunk 242 78 78 36 320 3 39 cML_o4 rIL_o4 1591 40 358 0 0 = (1317701, 9227608) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 242 78 78 36 320 3 39 cML_o4 rIL_o4 1591 40 318 1317701 9227608 = (9147815, 95520752) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 242 78 78 36 320 3 39 cML_o4 rIL_o4 1591 40 278 9147815 95520752 = (20559188, 375555405) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 242 78 78 36 320 3 39 cML_o4 rIL_o4 1591 40 238 20559188 375555405 = (29837219, 905705267) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 242 78 78 36 320 3 39 cML_o4 rIL_o4 1591 40 198 29837219 905705267 = (36584879, 1556147647) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 242 78 78 36 320 3 39 cML_o4 rIL_o4 1591 40 158 36584879 1556147647 = (40786939, 2125276427) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 242 78 78 36 320 3 39 cML_o4 rIL_o4 1591 40 118 40786939 2125276427 = (42537758, 2427727609) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 242 78 78 36 320 3 39 cML_o4 rIL_o4 1591 40 78 42537758 2427727609 = (42738990, 2469247754) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 242 78 78 36 320 3 39 cML_o4 rIL_o4 1591 40 38 42738990 2469247754 = (42738990, 2469247754) := by decide +kernel
private theorem hPK_o4_9 : pluckerChunk 242 78 78 36 320 3 39 cML_o4 rIL_o4 1591 38 0 42738990 2469247754 = (42738990, 2469247754) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 242 78 78 36 320 3 = (42738990, 2469247754) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 78 + 320 = 40 + 358 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 358 = 40 + 318 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 318 = 40 + 278 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 278 = 40 + 238 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 238 = 40 + 198 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 198 = 40 + 158 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 158 = 40 + 118 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 118 = 40 + 78 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  rw [show 78 = 40 + 38 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_8]
  exact hPK_o4_9
private theorem row_o4_ok : rowCheck win8.lo win8.hi 1 (win8.ones 4) = true := by
  change rowCheck 3511 3635 1 ⟨178, 242, 78, 78, 36, 3, 62694⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 945, 987, 1029, 1071, 1113, 1155, 1196, 1236, 1275, 1313, 1350, 1386, 1421, 1455, 1488, 1520, 1551, 1581, 1610, 1638, 1665, 1691, 1716, 1740, 1763, 1785, 1806, 1826, 1845, 1863, 1880, 1896, 1911, 1925, 1938, 1950, 1961, 1971, 1980, 1988, 1995, 2001, 2006, 2010, 2013, 2015]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266, 1302, 1339, 1376, 1414, 1452, 1491, 1530, 1570, 1610, 1651, 1692, 1734, 1776, 1819, 1862, 1906, 1950, 1995]
private theorem hMF_o6 : cFastB 88 88 41 364 88 88 = 2016 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 2016 = 44 := by decide +kernel
private theorem hML_o6 : buildCMid 88 88 41 364 (nmin (276 + 1) 88) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 4 2016 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 276 88 88 41 = (469728, 74814936, 26738915) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 203 88 88 41 80 197 0 = 1099573 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 203 88 88 41 80 117 1099573 = 9240233 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 203 88 88 41 80 37 9240233 = 26074978 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 203 88 88 41 37 0 26074978 = 27683442 := by decide +kernel
private theorem hTR_o6 : triRankFastB 203 276 88 88 41 = 27683442 := by
  apply triRankFastB_of_chunk
  rw [show 276 + 1 = 80 + 197 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 197 = 80 + 117 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 117 = 80 + 37 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  exact hTR_o6_3
private theorem hPK_o6_0 : pluckerChunk 276 88 88 41 364 4 44 cML_o6 rIL_o6 2016 40 412 0 0 = (1514051, 12110796) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 276 88 88 41 364 4 44 cML_o6 rIL_o6 2016 40 372 1514051 12110796 = (10649791, 121504206) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 276 88 88 41 364 4 44 cML_o6 rIL_o6 2016 40 332 10649791 121504206 = (27442029, 479274033) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 276 88 88 41 364 4 44 cML_o6 rIL_o6 2016 40 292 27442029 479274033 = (42191141, 1207815202) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 276 88 88 41 364 4 44 cML_o6 rIL_o6 2016 40 252 42191141 1207815202 = (53811546, 2226851804) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 276 88 88 41 364 4 44 cML_o6 rIL_o6 2016 40 212 53811546 2226851804 = (62206386, 3294930564) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 276 88 88 41 364 4 44 cML_o6 rIL_o6 2016 40 172 62206386 3294930564 = (67375877, 4154055163) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 276 88 88 41 364 4 44 cML_o6 rIL_o6 2016 40 132 67375877 4154055163 = (69502047, 4586879837) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 276 88 88 41 364 4 44 cML_o6 rIL_o6 2016 40 92 69502047 4586879837 = (69758492, 4647898344) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 276 88 88 41 364 4 44 cML_o6 rIL_o6 2016 40 52 69758492 4647898344 = (69758492, 4647898344) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 276 88 88 41 364 4 44 cML_o6 rIL_o6 2016 40 12 69758492 4647898344 = (69758492, 4647898344) := by decide +kernel
private theorem hPK_o6_11 : pluckerChunk 276 88 88 41 364 4 44 cML_o6 rIL_o6 2016 12 0 69758492 4647898344 = (69758492, 4647898344) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 276 88 88 41 364 4 = (69758492, 4647898344) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 88 + 364 = 40 + 412 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 412 = 40 + 372 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 372 = 40 + 332 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 332 = 40 + 292 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 292 = 40 + 252 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 252 = 40 + 212 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 212 = 40 + 172 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 172 = 40 + 132 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 132 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_10]
  exact hPK_o6_11
private theorem row_o6_ok : rowCheck win8.lo win8.hi 1 (win8.ones 6) = true := by
  change rowCheck 3511 3635 1 ⟨203, 276, 88, 88, 41, 4, 8418⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1224, 1272, 1320, 1368, 1416, 1464, 1512, 1559, 1605, 1650, 1694, 1737, 1779, 1820, 1860, 1899, 1937, 1974, 2010, 2045, 2079, 2112, 2144, 2175, 2205, 2234, 2262, 2289, 2315, 2340, 2364, 2387, 2409, 2430, 2450, 2469, 2487, 2504, 2520, 2535, 2549, 2562, 2574, 2585, 2595, 2604, 2612, 2619, 2625, 2630, 2634]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659, 1701, 1743, 1786, 1829, 1873, 1917, 1962, 2007, 2053, 2099, 2146, 2193, 2241, 2289, 2338, 2387, 2437, 2487, 2538, 2589]
private theorem hMF_o7 : cFastB 101 99 47 410 99 101 = 2637 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 2637 = 51 := by decide +kernel
private theorem hML_o7 : buildCMid 101 99 47 410 (nmin (309 + 1) 99) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 6 2637 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 309 101 99 47 = (684451, 122428425, 44679633) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 228 101 99 47 50 260 0 = 354187 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 228 101 99 47 50 210 354187 = 2668384 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 228 101 99 47 50 160 2668384 = 9071388 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 228 101 99 47 50 110 9071388 = 21418932 := by decide +kernel
private theorem hTR_o7_4 : triRankChunk 228 101 99 47 50 60 21418932 = 38407477 := by decide +kernel
private theorem hTR_o7_5 : triRankChunk 228 101 99 47 50 10 38407477 = 45239760 := by decide +kernel
private theorem hTR_o7_6 : triRankChunk 228 101 99 47 10 0 45239760 = 45288435 := by decide +kernel
private theorem hTR_o7 : triRankFastB 228 309 101 99 47 = 45288435 := by
  apply triRankFastB_of_chunk
  rw [show 309 + 1 = 50 + 260 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 260 = 50 + 210 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 210 = 50 + 160 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  rw [show 160 = 50 + 110 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_3]
  rw [show 110 = 50 + 60 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_4]
  rw [show 60 = 50 + 10 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_5]
  exact hTR_o7_6
private theorem hPK_o7_0 : pluckerChunk 309 101 99 47 410 6 51 cML_o7 rIL_o7 2637 28 483 0 0 = (621190, 5584556) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 309 101 99 47 410 6 51 cML_o7 rIL_o7 2637 28 455 621190 5584556 = (4403969, 49977845) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 309 101 99 47 410 6 51 cML_o7 rIL_o7 2637 28 427 4403969 49977845 = (13815193, 189819016) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 309 101 99 47 410 6 51 cML_o7 rIL_o7 2637 28 399 13815193 189819016 = (30034058, 496545242) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 309 101 99 47 410 6 51 cML_o7 rIL_o7 2637 28 371 30034058 496545242 = (46824762, 1038347965) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 309 101 99 47 410 6 51 cML_o7 rIL_o7 2637 28 343 46824762 1038347965 = (61984090, 1855683475) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 309 101 99 47 410 6 51 cML_o7 rIL_o7 2637 28 315 61984090 1855683475 = (75174351, 2915008741) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 309 101 99 47 410 6 51 cML_o7 rIL_o7 2637 28 287 75174351 2915008741 = (86300137, 4118222473) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 309 101 99 47 410 6 51 cML_o7 rIL_o7 2637 28 259 86300137 4118222473 = (95358515, 5349983213) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 309 101 99 47 410 6 51 cML_o7 rIL_o7 2637 28 231 95358515 5349983213 = (102349485, 6494516113) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 309 101 99 47 410 6 51 cML_o7 rIL_o7 2637 28 203 102349485 6494516113 = (107273086, 7436054398) := by decide +kernel
private theorem hPK_o7_11 : pluckerChunk 309 101 99 47 410 6 51 cML_o7 rIL_o7 2637 28 175 107273086 7436054398 = (110182846, 8071280932) := by decide +kernel
private theorem hPK_o7_12 : pluckerChunk 309 101 99 47 410 6 51 cML_o7 rIL_o7 2637 28 147 110182846 8071280932 = (111416022, 8373771257) := by decide +kernel
private theorem hPK_o7_13 : pluckerChunk 309 101 99 47 410 6 51 cML_o7 rIL_o7 2637 28 119 111416022 8373771257 = (111631174, 8432397065) := by decide +kernel
private theorem hPK_o7_14 : pluckerChunk 309 101 99 47 410 6 51 cML_o7 rIL_o7 2637 28 91 111631174 8432397065 = (111631222, 8432411727) := by decide +kernel
private theorem hPK_o7_15 : pluckerChunk 309 101 99 47 410 6 51 cML_o7 rIL_o7 2637 28 63 111631222 8432411727 = (111631222, 8432411727) := by decide +kernel
private theorem hPK_o7_16 : pluckerChunk 309 101 99 47 410 6 51 cML_o7 rIL_o7 2637 28 35 111631222 8432411727 = (111631222, 8432411727) := by decide +kernel
private theorem hPK_o7_17 : pluckerChunk 309 101 99 47 410 6 51 cML_o7 rIL_o7 2637 28 7 111631222 8432411727 = (111631222, 8432411727) := by decide +kernel
private theorem hPK_o7_18 : pluckerChunk 309 101 99 47 410 6 51 cML_o7 rIL_o7 2637 7 0 111631222 8432411727 = (111631222, 8432411727) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 309 101 99 47 410 6 = (111631222, 8432411727) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 101 + 410 = 28 + 483 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 483 = 28 + 455 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 455 = 28 + 427 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 427 = 28 + 399 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 399 = 28 + 371 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 371 = 28 + 343 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 343 = 28 + 315 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 315 = 28 + 287 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 287 = 28 + 259 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 259 = 28 + 231 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  rw [show 231 = 28 + 203 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_10]
  rw [show 203 = 28 + 175 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_11]
  rw [show 175 = 28 + 147 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_12]
  rw [show 147 = 28 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_13]
  rw [show 119 = 28 + 91 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_14]
  rw [show 91 = 28 + 63 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_15]
  rw [show 63 = 28 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_16]
  rw [show 35 = 28 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_17]
  exact hPK_o7_18
private theorem row_o7_ok : rowCheck win8.lo win8.hi 1 (win8.ones 7) = true := by
  change rowCheck 3511 3635 1 ⟨228, 309, 101, 99, 47, 6, 150203⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2080, 2145, 2211, 2278, 2346, 2415, 2485, 2555, 2625, 2695, 2765, 2835, 2905, 2975, 3045, 3115, 3184, 3252, 3319, 3385, 3450, 3514, 3577, 3639, 3700, 3760, 3819, 3877, 3934, 3990, 4045, 4099, 4152, 4204, 4255, 4305, 4354, 4402, 4449, 4495, 4540, 4584, 4627, 4669, 4710, 4750, 4789, 4827, 4864, 4900, 4935, 4969, 5002, 5034, 5065, 5095, 5124, 5152, 5179, 5205, 5230, 5254, 5277, 5299, 5320, 5340, 5359, 5377, 5394, 5410, 5425, 5439, 5452, 5464, 5475, 5485, 5494, 5502, 5509, 5515, 5520, 5524, 5527, 5529]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352, 377, 403, 429, 456, 483, 511, 539, 568, 597, 627, 657, 688, 719, 751, 783, 816, 849, 883, 917, 952, 987, 1023, 1059, 1096, 1133, 1171, 1209, 1248, 1287, 1327, 1367, 1408, 1449, 1491, 1533, 1576, 1619, 1663, 1707, 1752, 1797, 1843, 1889, 1936, 1983, 2031, 2079, 2128, 2177, 2227, 2277, 2328, 2379, 2431, 2483, 2536, 2589, 2643, 2697, 2752, 2807, 2863, 2919, 2976, 3033, 3091, 3149, 3208, 3267, 3327, 3387, 3448, 3509, 3571, 3633, 3696, 3759, 3823, 3887, 3952, 4017, 4083, 4149, 4216, 4283, 4351, 4419, 4488, 4557, 4627, 4697, 4768, 4839, 4911, 4983, 5056, 5129, 5203, 5277, 5352, 5427, 5503]
private theorem hMF_o8 : cFastB 147 147 69 607 147 147 = 5530 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 5530 = 74 := by decide +kernel
private theorem hML_o8 : buildCMid 147 147 69 607 (nmin (460 + 1) 147) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 13 5530 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 460 147 147 69 = (2142875, 569045295, 204149715) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 338 147 147 69 50 411 0 = 468348 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 338 147 147 69 50 361 468348 = 3434778 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 338 147 147 69 50 311 3434778 = 11916889 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 338 147 147 69 50 261 11916889 = 29018543 := by decide +kernel
private theorem hTR_o8_4 : triRankChunk 338 147 147 69 50 211 29018543 = 57719393 := by decide +kernel
private theorem hTR_o8_5 : triRankChunk 338 147 147 69 50 161 57719393 = 99888569 := by decide +kernel
private theorem hTR_o8_6 : triRankChunk 338 147 147 69 50 111 99888569 = 154038662 := by decide +kernel
private theorem hTR_o8_7 : triRankChunk 338 147 147 69 50 61 154038662 = 197877201 := by decide +kernel
private theorem hTR_o8_8 : triRankChunk 338 147 147 69 50 11 197877201 = 209418001 := by decide +kernel
private theorem hTR_o8_9 : triRankChunk 338 147 147 69 11 0 209418001 = 209512524 := by decide +kernel
private theorem hTR_o8 : triRankFastB 338 460 147 147 69 = 209512524 := by
  apply triRankFastB_of_chunk
  rw [show 460 + 1 = 50 + 411 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 411 = 50 + 361 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 361 = 50 + 311 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  rw [show 311 = 50 + 261 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_3]
  rw [show 261 = 50 + 211 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_4]
  rw [show 211 = 50 + 161 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_5]
  rw [show 161 = 50 + 111 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_6]
  rw [show 111 = 50 + 61 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_7]
  rw [show 61 = 50 + 11 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_8]
  exact hTR_o8_9
private theorem hPK_o8_0 : pluckerChunk 460 147 147 69 607 13 74 cML_o8 rIL_o8 5530 28 726 0 0 = (928630, 14845446) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 460 147 147 69 607 13 74 cML_o8 rIL_o8 5530 28 698 928630 14845446 = (6684065, 122536396) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 460 147 147 69 607 13 74 cML_o8 rIL_o8 5530 28 670 6684065 122536396 = (21313705, 441235223) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 460 147 147 69 607 13 74 cML_o8 rIL_o8 5530 28 642 21313705 441235223 = (48301515, 1115335394) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 460 147 147 69 607 13 74 cML_o8 rIL_o8 5530 28 614 48301515 1115335394 = (90568026, 2309564794) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 460 147 147 69 607 13 74 cML_o8 rIL_o8 5530 28 586 90568026 2309564794 = (144641889, 4193031143) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 460 147 147 69 607 13 74 cML_o8 rIL_o8 5530 28 558 144641889 4193031143 = (196623989, 6898133808) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 460 147 147 69 607 13 74 cML_o8 rIL_o8 5530 28 530 196623989 6898133808 = (245105569, 10500408808) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 460 147 147 69 607 13 74 cML_o8 rIL_o8 5530 28 502 245105569 10500408808 = (289569959, 14946639278) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 460 147 147 69 607 13 74 cML_o8 rIL_o8 5530 28 474 289569959 14946639278 = (329747285, 20072621272) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 460 147 147 69 607 13 74 cML_o8 rIL_o8 5530 28 446 329747285 20072621272 = (365589217, 25647106566) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 460 147 147 69 607 13 74 cML_o8 rIL_o8 5530 28 418 365589217 25647106566 = (397095629, 31427331492) := by decide +kernel
private theorem hPK_o8_12 : pluckerChunk 460 147 147 69 607 13 74 cML_o8 rIL_o8 5530 28 390 397095629 31427331492 = (424266521, 37170506930) := by decide +kernel
private theorem hPK_o8_13 : pluckerChunk 460 147 147 69 607 13 74 cML_o8 rIL_o8 5530 28 362 424266521 37170506930 = (447101893, 42633843760) := by decide +kernel
private theorem hPK_o8_14 : pluckerChunk 460 147 147 69 607 13 74 cML_o8 rIL_o8 5530 28 334 447101893 42633843760 = (465601745, 47574552862) := by decide +kernel
private theorem hPK_o8_15 : pluckerChunk 460 147 147 69 607 13 74 cML_o8 rIL_o8 5530 28 306 465601745 47574552862 = (479766077, 51749845116) := by decide +kernel
private theorem hPK_o8_16 : pluckerChunk 460 147 147 69 607 13 74 cML_o8 rIL_o8 5530 28 278 479766077 51749845116 = (489636714, 54930987484) := by decide +kernel
private theorem hPK_o8_17 : pluckerChunk 460 147 147 69 607 13 74 cML_o8 rIL_o8 5530 28 250 489636714 54930987484 = (495598936, 57016388092) := by decide +kernel
private theorem hPK_o8_18 : pluckerChunk 460 147 147 69 607 13 74 cML_o8 rIL_o8 5530 28 222 495598936 57016388092 = (498420062, 58082596277) := by decide +kernel
private theorem hPK_o8_19 : pluckerChunk 460 147 147 69 607 13 74 cML_o8 rIL_o8 5530 28 194 498420062 58082596277 = (499175740, 58390814972) := by decide +kernel
private theorem hPK_o8_20 : pluckerChunk 460 147 147 69 607 13 74 cML_o8 rIL_o8 5530 28 166 499175740 58390814972 = (499199162, 58401097163) := by decide +kernel
private theorem hPK_o8_21 : pluckerChunk 460 147 147 69 607 13 74 cML_o8 rIL_o8 5530 28 138 499199162 58401097163 = (499199162, 58401097163) := by decide +kernel
private theorem hPK_o8_22 : pluckerChunk 460 147 147 69 607 13 74 cML_o8 rIL_o8 5530 28 110 499199162 58401097163 = (499199162, 58401097163) := by decide +kernel
private theorem hPK_o8_23 : pluckerChunk 460 147 147 69 607 13 74 cML_o8 rIL_o8 5530 28 82 499199162 58401097163 = (499199162, 58401097163) := by decide +kernel
private theorem hPK_o8_24 : pluckerChunk 460 147 147 69 607 13 74 cML_o8 rIL_o8 5530 28 54 499199162 58401097163 = (499199162, 58401097163) := by decide +kernel
private theorem hPK_o8_25 : pluckerChunk 460 147 147 69 607 13 74 cML_o8 rIL_o8 5530 28 26 499199162 58401097163 = (499199162, 58401097163) := by decide +kernel
private theorem hPK_o8_26 : pluckerChunk 460 147 147 69 607 13 74 cML_o8 rIL_o8 5530 26 0 499199162 58401097163 = (499199162, 58401097163) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 460 147 147 69 607 13 = (499199162, 58401097163) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 147 + 607 = 28 + 726 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 726 = 28 + 698 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 698 = 28 + 670 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 670 = 28 + 642 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 642 = 28 + 614 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 614 = 28 + 586 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 586 = 28 + 558 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 558 = 28 + 530 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 530 = 28 + 502 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 502 = 28 + 474 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 474 = 28 + 446 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  rw [show 446 = 28 + 418 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_11]
  rw [show 418 = 28 + 390 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_12]
  rw [show 390 = 28 + 362 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_13]
  rw [show 362 = 28 + 334 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_14]
  rw [show 334 = 28 + 306 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_15]
  rw [show 306 = 28 + 278 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_16]
  rw [show 278 = 28 + 250 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_17]
  rw [show 250 = 28 + 222 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_18]
  rw [show 222 = 28 + 194 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_19]
  rw [show 194 = 28 + 166 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_20]
  rw [show 166 = 28 + 138 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_21]
  rw [show 138 = 28 + 110 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_22]
  rw [show 110 = 28 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_23]
  rw [show 82 = 28 + 54 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_24]
  rw [show 54 = 28 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_25]
  exact hPK_o8_26
private theorem row_o8_ok : rowCheck win8.lo win8.hi 1 (win8.ones 8) = true := by
  change rowCheck 3511 3635 1 ⟨338, 460, 147, 147, 69, 13, 457952⟩ = true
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
private theorem row_o9_ok : rowCheck win8.lo win8.hi 1 (win8.ones 9) = true := by
  change rowCheck 3511 3635 1 ⟨247, 336, 109, 109, 51, 4, 1815⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 51, 57, 62, 66, 69, 71]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69]
private theorem hMF_h0 : cFastB 15 15 7 65 15 15 = 72 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 72 = 8 := by decide +kernel
private theorem hML_h0 : buildCMid 15 15 7 65 (nmin (50 + 1) 15) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 72 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 50 15 15 7 = (3132, 89616, 29940) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 37 15 15 7 51 0 0 = 34955 := by decide +kernel
private theorem hTR_h0 : triRankFastB 37 50 15 15 7 = 34955 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 50 15 15 7 65 1 8 cML_h0 rIL_h0 72 40 40 0 0 = (70104, 691882) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 50 15 15 7 65 1 8 cML_h0 rIL_h0 72 40 0 70104 691882 = (82199, 1077897) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 50 15 15 7 65 1 = (82199, 1077897) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 15 + 65 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  exact hPK_h0_1
private theorem row_h0_ok : rowCheck win8.lo win8.hi 2 (win8.h0) = true := by
  change rowCheck 3511 3635 2 ⟨37, 50, 15, 15, 7, 1, 65⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

private def cML_zI : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 533, 559, 585, 611, 637, 663, 688, 712, 735, 757, 778, 798, 817, 835, 852, 868, 883, 897, 910, 922, 933, 943, 952, 960, 967, 973, 978, 982, 985, 987]
private def rIL_zI : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442, 468, 495, 522, 550, 578, 607, 636, 666, 696, 727, 758, 790, 822, 855, 888, 922, 956]
private theorem hMF_zI : cFastB 62 62 25 260 62 62 = 988 := by decide +kernel
private theorem hsB_zI : Nat.sqrt 988 = 31 := by decide +kernel
private theorem hML_zI : buildCMid 62 62 25 260 (nmin (198 + 1) 62) 0 = cML_zI := by decide +kernel
private theorem hRL_zI : buildRInf 12 988 200 1 = rIL_zI := by decide +kernel
private theorem hPK_zI_0 : pluckerChunk 198 62 62 25 260 12 31 cML_zI rIL_zI 988 40 282 0 0 = (1002351, 16049850) := by decide +kernel
private theorem hPK_zI_1 : pluckerChunk 198 62 62 25 260 12 31 cML_zI rIL_zI 988 40 242 1002351 16049850 = (5866009, 128322117) := by decide +kernel
private theorem hPK_zI_2 : pluckerChunk 198 62 62 25 260 12 31 cML_zI rIL_zI 988 40 202 5866009 128322117 = (10358675, 368152875) := by decide +kernel
private theorem hPK_zI_3 : pluckerChunk 198 62 62 25 260 12 31 cML_zI rIL_zI 988 40 162 10358675 368152875 = (13272155, 638546835) := by decide +kernel
private theorem hPK_zI_4 : pluckerChunk 198 62 62 25 260 12 31 cML_zI rIL_zI 988 40 122 13272155 638546835 = (14607236, 813566651) := by decide +kernel
private theorem hPK_zI_5 : pluckerChunk 198 62 62 25 260 12 31 cML_zI rIL_zI 988 40 82 14607236 813566651 = (14760281, 838778707) := by decide +kernel
private theorem hPK_zI_6 : pluckerChunk 198 62 62 25 260 12 31 cML_zI rIL_zI 988 40 42 14760281 838778707 = (14760281, 838778707) := by decide +kernel
private theorem hPK_zI_7 : pluckerChunk 198 62 62 25 260 12 31 cML_zI rIL_zI 988 40 2 14760281 838778707 = (14760281, 838778707) := by decide +kernel
private theorem hPK_zI_8 : pluckerChunk 198 62 62 25 260 12 31 cML_zI rIL_zI 988 2 0 14760281 838778707 = (14760281, 838778707) := by decide +kernel
private theorem hPK_zI : pluckerUGFast 198 62 62 25 260 12 = (14760281, 838778707) := by
  apply pluckerUGFast_of_chunk hMF_zI hsB_zI hML_zI hRL_zI
  rw [show 62 + 260 = 40 + 282 by decide, pluckerChunk_add, Nat.zero_add, hPK_zI_0]
  rw [show 282 = 40 + 242 by decide, pluckerChunk_add, Nat.zero_add, hPK_zI_1]
  rw [show 242 = 40 + 202 by decide, pluckerChunk_add, Nat.zero_add, hPK_zI_2]
  rw [show 202 = 40 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_zI_3]
  rw [show 162 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_zI_4]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_zI_5]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_zI_6]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_zI_7]
  exact hPK_zI_8
private def cML_vI : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 533, 559, 585, 611, 637, 663, 688, 712, 735, 757, 778, 798, 817, 835, 852, 868, 883, 897, 910, 922, 933, 943, 952, 960, 967, 973, 978, 982, 985, 987]
private def rIL_vI : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972]
private theorem hMF_vI : cFastB 62 62 25 260 62 62 = 988 := by decide +kernel
private theorem hsB_vI : Nat.sqrt 988 = 31 := by decide +kernel
private theorem hML_vI : buildCMid 62 62 25 260 (nmin (198 + 1) 62) 0 = cML_vI := by decide +kernel
private theorem hRL_vI : buildRInf 48 988 200 1 = rIL_vI := by decide +kernel
private theorem hTS_vI : triStatsFast 198 62 62 25 = (165984, 18917977, 6554522) := by decide +kernel
private theorem hTR_vI_0 : triRankChunk 145 62 62 25 80 119 0 = 741354 := by decide +kernel
private theorem hTR_vI_1 : triRankChunk 145 62 62 25 80 39 741354 = 5793528 := by decide +kernel
private theorem hTR_vI_2 : triRankChunk 145 62 62 25 39 0 5793528 = 6985261 := by decide +kernel
private theorem hTR_vI : triRankFastB 145 198 62 62 25 = 6985261 := by
  apply triRankFastB_of_chunk
  rw [show 198 + 1 = 80 + 119 by decide, triRankChunk_add, Nat.zero_add, hTR_vI_0]
  rw [show 119 = 80 + 39 by decide, triRankChunk_add, Nat.zero_add, hTR_vI_1]
  exact hTR_vI_2
private theorem hPK_vI_0 : pluckerChunk 198 62 62 25 260 48 31 cML_vI rIL_vI 988 40 282 0 0 = (788151, 41001882) := by decide +kernel
private theorem hPK_vI_1 : pluckerChunk 198 62 62 25 260 48 31 cML_vI rIL_vI 988 40 242 788151 41001882 = (4429574, 259449617) := by decide +kernel
private theorem hPK_vI_2 : pluckerChunk 198 62 62 25 260 48 31 cML_vI rIL_vI 988 40 202 4429574 259449617 = (7361694, 531269977) := by decide +kernel
private theorem hPK_vI_3 : pluckerChunk 198 62 62 25 260 48 31 cML_vI rIL_vI 988 40 162 7361694 531269977 = (8713639, 708934214) := by decide +kernel
private theorem hPK_vI_4 : pluckerChunk 198 62 62 25 260 48 31 cML_vI rIL_vI 988 40 122 8713639 708934214 = (8848644, 731293229) := by decide +kernel
private theorem hPK_vI_5 : pluckerChunk 198 62 62 25 260 48 31 cML_vI rIL_vI 988 40 82 8848644 731293229 = (8848644, 731293229) := by decide +kernel
private theorem hPK_vI_6 : pluckerChunk 198 62 62 25 260 48 31 cML_vI rIL_vI 988 40 42 8848644 731293229 = (8848644, 731293229) := by decide +kernel
private theorem hPK_vI_7 : pluckerChunk 198 62 62 25 260 48 31 cML_vI rIL_vI 988 40 2 8848644 731293229 = (8848644, 731293229) := by decide +kernel
private theorem hPK_vI_8 : pluckerChunk 198 62 62 25 260 48 31 cML_vI rIL_vI 988 2 0 8848644 731293229 = (8848644, 731293229) := by decide +kernel
private theorem hPK_vI : pluckerUGFast 198 62 62 25 260 48 = (8848644, 731293229) := by
  apply pluckerUGFast_of_chunk hMF_vI hsB_vI hML_vI hRL_vI
  rw [show 62 + 260 = 40 + 282 by decide, pluckerChunk_add, Nat.zero_add, hPK_vI_0]
  rw [show 282 = 40 + 242 by decide, pluckerChunk_add, Nat.zero_add, hPK_vI_1]
  rw [show 242 = 40 + 202 by decide, pluckerChunk_add, Nat.zero_add, hPK_vI_2]
  rw [show 202 = 40 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_vI_3]
  rw [show 162 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_vI_4]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_vI_5]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_vI_6]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_vI_7]
  exact hPK_vI_8

theorem win8_skewI :
    skewCheck win8.lo win8.hi 25000 win8.mI win8.skI = true := by
  change skewCheck 3511 3635 25000 12 ⟨145, 198, 62, 62, 25, 48, 146⟩ = true
  exact skewCheck_of_vals hTS_vI hTR_vI hPK_zI hPK_vI (by decide +kernel)

private def cML_zT : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 162, 174, 186, 197, 207, 216, 224, 231, 237, 242, 246, 249, 251]
private def rIL_zT : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243]
private theorem hMF_zT : cFastB 31 31 11 138 31 31 = 252 := by decide +kernel
private theorem hsB_zT : Nat.sqrt 252 = 15 := by decide +kernel
private theorem hML_zT : buildCMid 31 31 11 138 (nmin (107 + 1) 31) 0 = cML_zT := by decide +kernel
private theorem hRL_zT : buildRInf 11 252 200 1 = rIL_zT := by decide +kernel
private theorem hPK_zT_0 : pluckerChunk 107 31 31 11 138 11 15 cML_zT rIL_zT 252 40 129 0 0 = (396905, 6589099) := by decide +kernel
private theorem hPK_zT_1 : pluckerChunk 107 31 31 11 138 11 15 cML_zT rIL_zT 252 40 89 396905 6589099 = (885505, 26894259) := by decide +kernel
private theorem hPK_zT_2 : pluckerChunk 107 31 31 11 138 11 15 cML_zT rIL_zT 252 40 49 885505 26894259 = (990299, 34742495) := by decide +kernel
private theorem hPK_zT_3 : pluckerChunk 107 31 31 11 138 11 15 cML_zT rIL_zT 252 40 9 990299 34742495 = (990299, 34742495) := by decide +kernel
private theorem hPK_zT_4 : pluckerChunk 107 31 31 11 138 11 15 cML_zT rIL_zT 252 9 0 990299 34742495 = (990299, 34742495) := by decide +kernel
private theorem hPK_zT : pluckerUGFast 107 31 31 11 138 11 = (990299, 34742495) := by
  apply pluckerUGFast_of_chunk hMF_zT hsB_zT hML_zT hRL_zT
  rw [show 31 + 138 = 40 + 129 by decide, pluckerChunk_add, Nat.zero_add, hPK_zT_0]
  rw [show 129 = 40 + 89 by decide, pluckerChunk_add, Nat.zero_add, hPK_zT_1]
  rw [show 89 = 40 + 49 by decide, pluckerChunk_add, Nat.zero_add, hPK_zT_2]
  rw [show 49 = 40 + 9 by decide, pluckerChunk_add, Nat.zero_add, hPK_zT_3]
  exact hPK_zT_4
private def cML_vT : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 162, 174, 186, 197, 207, 216, 224, 231, 237, 242, 246, 249, 251]
private def rIL_vT : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250]
private theorem hMF_vT : cFastB 31 31 11 138 31 31 = 252 := by decide +kernel
private theorem hsB_vT : Nat.sqrt 252 = 15 := by decide +kernel
private theorem hML_vT : buildCMid 31 31 11 138 (nmin (107 + 1) 31) 0 = cML_vT := by decide +kernel
private theorem hRL_vT : buildRInf 12 252 200 1 = rIL_vT := by decide +kernel
private theorem hTS_vT : triStatsFast 107 31 31 11 = (23310, 1421616, 450812) := by decide +kernel
private theorem hTR_vT_0 : triRankChunk 78 31 31 11 80 28 0 = 349580 := by decide +kernel
private theorem hTR_vT_1 : triRankChunk 78 31 31 11 28 0 349580 = 534959 := by decide +kernel
private theorem hTR_vT : triRankFastB 78 107 31 31 11 = 534959 := by
  apply triRankFastB_of_chunk
  rw [show 107 + 1 = 80 + 28 by decide, triRankChunk_add, Nat.zero_add, hTR_vT_0]
  exact hTR_vT_1
private theorem hPK_vT_0 : pluckerChunk 107 31 31 11 138 12 15 cML_vT rIL_vT 252 40 129 0 0 = (391666, 6905007) := by decide +kernel
private theorem hPK_vT_1 : pluckerChunk 107 31 31 11 138 12 15 cML_vT rIL_vT 252 40 89 391666 6905007 = (869066, 27252727) := by decide +kernel
private theorem hPK_vT_2 : pluckerChunk 107 31 31 11 138 12 15 cML_vT rIL_vT 252 40 49 869066 27252727 = (965915, 34583690) := by decide +kernel
private theorem hPK_vT_3 : pluckerChunk 107 31 31 11 138 12 15 cML_vT rIL_vT 252 40 9 965915 34583690 = (965915, 34583690) := by decide +kernel
private theorem hPK_vT_4 : pluckerChunk 107 31 31 11 138 12 15 cML_vT rIL_vT 252 9 0 965915 34583690 = (965915, 34583690) := by decide +kernel
private theorem hPK_vT : pluckerUGFast 107 31 31 11 138 12 = (965915, 34583690) := by
  apply pluckerUGFast_of_chunk hMF_vT hsB_vT hML_vT hRL_vT
  rw [show 31 + 138 = 40 + 129 by decide, pluckerChunk_add, Nat.zero_add, hPK_vT_0]
  rw [show 129 = 40 + 89 by decide, pluckerChunk_add, Nat.zero_add, hPK_vT_1]
  rw [show 89 = 40 + 49 by decide, pluckerChunk_add, Nat.zero_add, hPK_vT_2]
  rw [show 49 = 40 + 9 by decide, pluckerChunk_add, Nat.zero_add, hPK_vT_3]
  exact hPK_vT_4

theorem win8_skewT :
    skewCheck win8.lo win8.hi 25000 win8.mT win8.skT = true := by
  change skewCheck 3511 3635 25000 11 ⟨78, 107, 31, 31, 11, 12, 116⟩ = true
  exact skewCheck_of_vals hTS_vT hTR_vT hPK_zT hPK_vT (by decide +kernel)

private def cML_zU : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 429, 451, 473, 495, 517, 539, 561, 583, 605, 627, 648, 668, 687, 705, 722, 738, 753, 767, 780, 792, 803, 813, 822, 830, 837, 843, 848, 852, 855, 857]
private def rIL_zU : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 396, 429, 463, 497, 532, 567, 603, 639, 676, 713, 751, 789, 828]
private theorem hMF_zU : cFastB 59 59 21 259 59 59 = 858 := by decide +kernel
private theorem hsB_zU : Nat.sqrt 858 = 29 := by decide +kernel
private theorem hML_zU : buildCMid 59 59 21 259 (nmin (200 + 1) 59) 0 = cML_zU := by decide +kernel
private theorem hRL_zU : buildRInf 21 858 200 1 = rIL_zU := by decide +kernel
private theorem hPK_zU_0 : pluckerChunk 200 59 59 21 259 21 29 cML_zU rIL_zU 858 40 278 0 0 = (960701, 24030886) := by decide +kernel
private theorem hPK_zU_1 : pluckerChunk 200 59 59 21 259 21 29 cML_zU rIL_zU 858 40 238 960701 24030886 = (5144311, 167653030) := by decide +kernel
private theorem hPK_zU_2 : pluckerChunk 200 59 59 21 259 21 29 cML_zU rIL_zU 858 40 198 5144311 167653030 = (8644671, 408020770) := by decide +kernel
private theorem hPK_zU_3 : pluckerChunk 200 59 59 21 259 21 29 cML_zU rIL_zU 858 40 158 8644671 408020770 = (10772231, 638070110) := by decide +kernel
private theorem hPK_zU_4 : pluckerChunk 200 59 59 21 259 21 29 cML_zU rIL_zU 858 40 118 10772231 638070110 = (11539146, 749866292) := by decide +kernel
private theorem hPK_zU_5 : pluckerChunk 200 59 59 21 259 21 29 cML_zU rIL_zU 858 40 78 11539146 749866292 = (11559257, 753495607) := by decide +kernel
private theorem hPK_zU_6 : pluckerChunk 200 59 59 21 259 21 29 cML_zU rIL_zU 858 40 38 11559257 753495607 = (11559257, 753495607) := by decide +kernel
private theorem hPK_zU_7 : pluckerChunk 200 59 59 21 259 21 29 cML_zU rIL_zU 858 38 0 11559257 753495607 = (11559257, 753495607) := by decide +kernel
private theorem hPK_zU : pluckerUGFast 200 59 59 21 259 21 = (11559257, 753495607) := by
  apply pluckerUGFast_of_chunk hMF_zU hsB_zU hML_zU hRL_zU
  rw [show 59 + 259 = 40 + 278 by decide, pluckerChunk_add, Nat.zero_add, hPK_zU_0]
  rw [show 278 = 40 + 238 by decide, pluckerChunk_add, Nat.zero_add, hPK_zU_1]
  rw [show 238 = 40 + 198 by decide, pluckerChunk_add, Nat.zero_add, hPK_zU_2]
  rw [show 198 = 40 + 158 by decide, pluckerChunk_add, Nat.zero_add, hPK_zU_3]
  rw [show 158 = 40 + 118 by decide, pluckerChunk_add, Nat.zero_add, hPK_zU_4]
  rw [show 118 = 40 + 78 by decide, pluckerChunk_add, Nat.zero_add, hPK_zU_5]
  rw [show 78 = 40 + 38 by decide, pluckerChunk_add, Nat.zero_add, hPK_zU_6]
  exact hPK_zU_7
private def cML_vU : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 429, 451, 473, 495, 517, 539, 561, 583, 605, 627, 648, 668, 687, 705, 722, 738, 753, 767, 780, 792, 803, 813, 822, 830, 837, 843, 848, 852, 855, 857]
private def rIL_vU : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817]
private theorem hMF_vU : cFastB 59 59 21 259 59 59 = 858 := by decide +kernel
private theorem hsB_vU : Nat.sqrt 858 = 29 := by decide +kernel
private theorem hML_vU : buildCMid 59 59 21 259 (nmin (200 + 1) 59) 0 = cML_vU := by decide +kernel
private theorem hRL_vU : buildRInf 34 858 200 1 = rIL_vU := by decide +kernel
private theorem hTS_vU : triStatsFast 200 59 59 21 = (147147, 16813511, 5438939) := by decide +kernel
private theorem hTR_vU_0 : triRankChunk 146 59 59 21 80 121 0 = 593237 := by decide +kernel
private theorem hTR_vU_1 : triRankChunk 146 59 59 21 80 41 593237 = 4995911 := by decide +kernel
private theorem hTR_vU_2 : triRankChunk 146 59 59 21 41 0 4995911 = 6280077 := by decide +kernel
private theorem hTR_vU : triRankFastB 146 200 59 59 21 = 6280077 := by
  apply triRankFastB_of_chunk
  rw [show 200 + 1 = 80 + 121 by decide, triRankChunk_add, Nat.zero_add, hTR_vU_0]
  rw [show 121 = 80 + 41 by decide, triRankChunk_add, Nat.zero_add, hTR_vU_1]
  exact hTR_vU_2
private theorem hPK_vU_0 : pluckerChunk 200 59 59 21 259 34 29 cML_vU rIL_vU 858 40 278 0 0 = (883351, 33582792) := by decide +kernel
private theorem hPK_vU_1 : pluckerChunk 200 59 59 21 259 34 29 cML_vU rIL_vU 858 40 238 883351 33582792 = (4668601, 213447092) := by decide +kernel
private theorem hPK_vU_2 : pluckerChunk 200 59 59 21 259 34 29 cML_vU rIL_vU 858 40 198 4668601 213447092 = (7707401, 462730632) := by decide +kernel
private theorem hPK_vU_3 : pluckerChunk 200 59 59 21 259 34 29 cML_vU rIL_vU 858 40 158 7707401 462730632 = (9373401, 664770972) := by decide +kernel
private theorem hPK_vU_4 : pluckerChunk 200 59 59 21 259 34 29 cML_vU rIL_vU 858 40 118 9373401 664770972 = (9750122, 723879991) := by decide +kernel
private theorem hPK_vU_5 : pluckerChunk 200 59 59 21 259 34 29 cML_vU rIL_vU 858 40 78 9750122 723879991 = (9750122, 723879991) := by decide +kernel
private theorem hPK_vU_6 : pluckerChunk 200 59 59 21 259 34 29 cML_vU rIL_vU 858 40 38 9750122 723879991 = (9750122, 723879991) := by decide +kernel
private theorem hPK_vU_7 : pluckerChunk 200 59 59 21 259 34 29 cML_vU rIL_vU 858 38 0 9750122 723879991 = (9750122, 723879991) := by decide +kernel
private theorem hPK_vU : pluckerUGFast 200 59 59 21 259 34 = (9750122, 723879991) := by
  apply pluckerUGFast_of_chunk hMF_vU hsB_vU hML_vU hRL_vU
  rw [show 59 + 259 = 40 + 278 by decide, pluckerChunk_add, Nat.zero_add, hPK_vU_0]
  rw [show 278 = 40 + 238 by decide, pluckerChunk_add, Nat.zero_add, hPK_vU_1]
  rw [show 238 = 40 + 198 by decide, pluckerChunk_add, Nat.zero_add, hPK_vU_2]
  rw [show 198 = 40 + 158 by decide, pluckerChunk_add, Nat.zero_add, hPK_vU_3]
  rw [show 158 = 40 + 118 by decide, pluckerChunk_add, Nat.zero_add, hPK_vU_4]
  rw [show 118 = 40 + 78 by decide, pluckerChunk_add, Nat.zero_add, hPK_vU_5]
  rw [show 78 = 40 + 38 by decide, pluckerChunk_add, Nat.zero_add, hPK_vU_6]
  exact hPK_vU_7

theorem win8_skewU :
    skewCheck win8.lo win8.hi 25000 win8.mU win8.skU = true := by
  change skewCheck 3511 3635 25000 21 ⟨146, 200, 59, 59, 21, 34, 174⟩ = true
  exact skewCheck_of_vals hTS_vU hTR_vU hPK_zU hPK_vU (by decide +kernel)

theorem win8_ok : windowCheck win8 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h0_ok

end Koala7000.MiddleBanks
