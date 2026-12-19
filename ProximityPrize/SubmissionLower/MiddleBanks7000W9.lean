import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 740, 777, 814, 851, 888, 925, 961, 996, 1030, 1063, 1095, 1126, 1156, 1185, 1213, 1240, 1266, 1291, 1315, 1338, 1360, 1381, 1401, 1420, 1438, 1455, 1471, 1486, 1500, 1513, 1525, 1536, 1546, 1555, 1563, 1570, 1576, 1581, 1585, 1588, 1590]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138, 1172, 1207, 1242, 1278, 1314, 1351, 1388, 1426, 1464, 1503, 1542, 1582]
private theorem hMF_o4 : cFastB 78 78 36 323 78 78 = 1591 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1591 = 39 := by decide +kernel
private theorem hML_o4 : buildCMid 78 78 36 323 (nmin (245 + 1) 78) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 3 1591 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 245 78 78 36 = (329337, 46552660, 16599569) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 180 78 78 36 80 166 0 = 977737 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 180 78 78 36 80 86 977737 = 8162678 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 180 78 78 36 80 6 8162678 = 17189688 := by decide +kernel
private theorem hTR_o4_3 : triRankChunk 180 78 78 36 6 0 17189688 = 17199558 := by decide +kernel
private theorem hTR_o4 : triRankFastB 180 245 78 78 36 = 17199558 := by
  apply triRankFastB_of_chunk
  rw [show 245 + 1 = 80 + 166 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 166 = 80 + 86 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  rw [show 86 = 80 + 6 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_2]
  exact hTR_o4_3
private theorem hPK_o4_0 : pluckerChunk 245 78 78 36 323 3 39 cML_o4 rIL_o4 1591 40 361 0 0 = (1335551, 9352075) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 245 78 78 36 323 3 39 cML_o4 rIL_o4 1591 40 321 1335551 9352075 = (9282902, 96914219) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 245 78 78 36 323 3 39 cML_o4 rIL_o4 1591 40 281 9282902 96914219 = (20885195, 381662433) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 245 78 78 36 323 3 39 cML_o4 rIL_o4 1591 40 241 20885195 381662433 = (30354146, 922925882) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 245 78 78 36 323 3 39 cML_o4 rIL_o4 1591 40 201 30354146 922925882 = (37292726, 1592072962) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 245 78 78 36 323 3 39 cML_o4 rIL_o4 1591 40 161 37292726 1592072962 = (41685706, 2187543242) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 245 78 78 36 323 3 39 cML_o4 rIL_o4 1591 40 121 41685706 2187543242 = (43604502, 2519574968) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 245 78 78 36 323 3 39 cML_o4 rIL_o4 1591 40 81 43604502 2519574968 = (43864611, 2573382618) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 245 78 78 36 323 3 39 cML_o4 rIL_o4 1591 40 41 43864611 2573382618 = (43864611, 2573382618) := by decide +kernel
private theorem hPK_o4_9 : pluckerChunk 245 78 78 36 323 3 39 cML_o4 rIL_o4 1591 40 1 43864611 2573382618 = (43864611, 2573382618) := by decide +kernel
private theorem hPK_o4_10 : pluckerChunk 245 78 78 36 323 3 39 cML_o4 rIL_o4 1591 1 0 43864611 2573382618 = (43864611, 2573382618) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 245 78 78 36 323 3 = (43864611, 2573382618) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 78 + 323 = 40 + 361 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 361 = 40 + 321 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 321 = 40 + 281 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 281 = 40 + 241 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 241 = 40 + 201 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 201 = 40 + 161 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 161 = 40 + 121 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 121 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_8]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_9]
  exact hPK_o4_10
private theorem row_o4_ok : rowCheck win9.lo win9.hi 1 (win9.ones 4) = true := by
  change rowCheck 3636 3726 1 ⟨180, 245, 78, 78, 36, 3, 117647⟩ = true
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
private theorem row_o6_ok : rowCheck win9.lo win9.hi 1 (win9.ones 6) = true := by
  change rowCheck 3636 3726 1 ⟨204, 278, 88, 88, 41, 4, 10865⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1224, 1272, 1320, 1368, 1416, 1464, 1512, 1559, 1605, 1650, 1694, 1737, 1779, 1820, 1860, 1899, 1937, 1974, 2010, 2045, 2079, 2112, 2144, 2175, 2205, 2234, 2262, 2289, 2315, 2340, 2364, 2387, 2409, 2430, 2450, 2469, 2487, 2504, 2520, 2535, 2549, 2562, 2574, 2585, 2595, 2604, 2612, 2619, 2625, 2630, 2634, 2637, 2639]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659, 1701, 1743, 1786, 1829, 1873, 1917, 1962, 2007, 2053, 2099, 2146, 2193, 2241, 2289, 2338, 2387, 2437, 2487, 2538, 2589]
private theorem hMF_o7 : cFastB 101 101 47 413 101 101 = 2640 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 2640 = 51 := by decide +kernel
private theorem hML_o7 : buildCMid 101 101 47 413 (nmin (312 + 1) 101) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 6 2640 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 312 101 101 47 = (693000, 125020280, 45273760) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 230 101 101 47 50 263 0 = 337583 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 230 101 101 47 50 213 337583 = 2596530 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 230 101 101 47 50 163 2596530 = 8904584 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 230 101 101 47 50 113 8904584 = 21136529 := by decide +kernel
private theorem hTR_o7_4 : triRankChunk 230 101 101 47 50 63 21136529 = 38387959 := by decide +kernel
private theorem hTR_o7_5 : triRankChunk 230 101 101 47 50 13 38387959 = 46165694 := by decide +kernel
private theorem hTR_o7_6 : triRankChunk 230 101 101 47 13 0 46165694 = 46266249 := by decide +kernel
private theorem hTR_o7 : triRankFastB 230 312 101 101 47 = 46266249 := by
  apply triRankFastB_of_chunk
  rw [show 312 + 1 = 50 + 263 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 263 = 50 + 213 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 213 = 50 + 163 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  rw [show 163 = 50 + 113 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_3]
  rw [show 113 = 50 + 63 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_4]
  rw [show 63 = 50 + 13 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_5]
  exact hTR_o7_6
private theorem hPK_o7_0 : pluckerChunk 312 101 101 47 413 6 51 cML_o7 rIL_o7 2640 28 486 0 0 = (627595, 5642066) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 312 101 101 47 413 6 51 cML_o7 rIL_o7 2640 28 458 627595 5642066 = (4451471, 50514722) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 312 101 101 47 413 6 51 cML_o7 rIL_o7 2640 28 430 4451471 50514722 = (13971412, 191948605) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 312 101 101 47 413 6 51 cML_o7 rIL_o7 2640 28 402 13971412 191948605 = (30397419, 502386775) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 312 101 101 47 413 6 51 cML_o7 rIL_o7 2640 28 374 30397419 502386775 = (47427495, 1051355781) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 312 101 101 47 413 6 51 cML_o7 rIL_o7 2640 28 346 47427495 1051355781 = (62826195, 1880832642) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 312 101 101 47 413 6 51 cML_o7 rIL_o7 2640 28 318 62826195 1880832642 = (76255606, 2958385431) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 312 101 101 47 413 6 51 cML_o7 rIL_o7 2640 28 290 76255606 2958385431 = (87618566, 4186408311) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 312 101 101 47 413 6 51 cML_o7 rIL_o7 2640 28 262 87618566 4186408311 = (96911766, 5449491671) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 312 101 101 47 413 6 51 cML_o7 rIL_o7 2640 28 234 96911766 5449491671 = (104135206, 6631728951) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 312 101 101 47 413 6 51 cML_o7 rIL_o7 2640 28 206 104135206 6631728951 = (109288887, 7617213798) := by decide +kernel
private theorem hPK_o7_11 : pluckerChunk 312 101 101 47 413 6 51 cML_o7 rIL_o7 2640 28 178 109288887 7617213798 = (112410781, 8298885847) := by decide +kernel
private theorem hPK_o7_12 : pluckerChunk 312 101 101 47 413 6 51 cML_o7 rIL_o7 2640 28 150 112410781 8298885847 = (113801422, 8640027656) := by decide +kernel
private theorem hPK_o7_13 : pluckerChunk 312 101 101 47 413 6 51 cML_o7 rIL_o7 2640 28 122 113801422 8640027656 = (114086427, 8717726571) := by decide +kernel
private theorem hPK_o7_14 : pluckerChunk 312 101 101 47 413 6 51 cML_o7 rIL_o7 2640 28 94 114086427 8717726571 = (114087446, 8718035493) := by decide +kernel
private theorem hPK_o7_15 : pluckerChunk 312 101 101 47 413 6 51 cML_o7 rIL_o7 2640 28 66 114087446 8718035493 = (114087446, 8718035493) := by decide +kernel
private theorem hPK_o7_16 : pluckerChunk 312 101 101 47 413 6 51 cML_o7 rIL_o7 2640 28 38 114087446 8718035493 = (114087446, 8718035493) := by decide +kernel
private theorem hPK_o7_17 : pluckerChunk 312 101 101 47 413 6 51 cML_o7 rIL_o7 2640 28 10 114087446 8718035493 = (114087446, 8718035493) := by decide +kernel
private theorem hPK_o7_18 : pluckerChunk 312 101 101 47 413 6 51 cML_o7 rIL_o7 2640 10 0 114087446 8718035493 = (114087446, 8718035493) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 312 101 101 47 413 6 = (114087446, 8718035493) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 101 + 413 = 28 + 486 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 486 = 28 + 458 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 458 = 28 + 430 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 430 = 28 + 402 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 402 = 28 + 374 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 374 = 28 + 346 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 346 = 28 + 318 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 318 = 28 + 290 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 290 = 28 + 262 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 262 = 28 + 234 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  rw [show 234 = 28 + 206 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_10]
  rw [show 206 = 28 + 178 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_11]
  rw [show 178 = 28 + 150 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_12]
  rw [show 150 = 28 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_13]
  rw [show 122 = 28 + 94 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_14]
  rw [show 94 = 28 + 66 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_15]
  rw [show 66 = 28 + 38 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_16]
  rw [show 38 = 28 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_17]
  exact hPK_o7_18
private theorem row_o7_ok : rowCheck win9.lo win9.hi 1 (win9.ones 7) = true := by
  change rowCheck 3636 3726 1 ⟨230, 312, 101, 101, 47, 6, 170010⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2080, 2145, 2211, 2278, 2346, 2415, 2485, 2556, 2628, 2701, 2775, 2850, 2925, 3000, 3075, 3150, 3225, 3300, 3375, 3450, 3525, 3599, 3672, 3744, 3815, 3885, 3954, 4022, 4089, 4155, 4220, 4284, 4347, 4409, 4470, 4530, 4589, 4647, 4704, 4760, 4815, 4869, 4922, 4974, 5025, 5075, 5124, 5172, 5219, 5265, 5310, 5354, 5397, 5439, 5480, 5520, 5559, 5597, 5634, 5670, 5705, 5739, 5772, 5804, 5835, 5865, 5894, 5922, 5949, 5975, 6000, 6024, 6047, 6069, 6090, 6110, 6129, 6147, 6164, 6180, 6195, 6209, 6222, 6234, 6245, 6255, 6264, 6272, 6279, 6285, 6290, 6294, 6297, 6299]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526, 555, 585, 615, 646, 677, 709, 741, 774, 807, 841, 875, 910, 945, 981, 1017, 1054, 1091, 1129, 1167, 1206, 1245, 1285, 1325, 1366, 1407, 1449, 1491, 1534, 1577, 1621, 1665, 1710, 1755, 1801, 1847, 1894, 1941, 1989, 2037, 2086, 2135, 2185, 2235, 2286, 2337, 2389, 2441, 2494, 2547, 2601, 2655, 2710, 2765, 2821, 2877, 2934, 2991, 3049, 3107, 3166, 3225, 3285, 3345, 3406, 3467, 3529, 3591, 3654, 3717, 3781, 3845, 3910, 3975, 4041, 4107, 4174, 4241, 4309, 4377, 4446, 4515, 4585, 4655, 4726, 4797, 4869, 4941, 5014, 5087, 5161, 5235, 5310, 5385, 5461, 5537, 5614, 5691, 5769, 5847, 5926, 6005, 6085, 6165, 6246]
private theorem hMF_o8 : cFastB 157 157 74 644 157 157 = 6300 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 6300 = 79 := by decide +kernel
private theorem hML_o8 : buildCMid 157 157 74 644 (nmin (487 + 1) 157) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 14 6300 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 487 157 157 74 = (2579850, 726124350, 262528350) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 358 157 157 74 50 438 0 = 543786 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 358 157 157 74 50 388 543786 = 3796327 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 358 157 157 74 50 338 3796327 = 12969602 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 358 157 157 74 50 288 12969602 = 31376001 := by decide +kernel
private theorem hTR_o8_4 : triRankChunk 358 157 157 74 50 238 31376001 = 62279079 := by decide +kernel
private theorem hTR_o8_5 : triRankChunk 358 157 157 74 50 188 62279079 = 108141960 := by decide +kernel
private theorem hTR_o8_6 : triRankChunk 358 157 157 74 50 138 108141960 = 169437845 := by decide +kernel
private theorem hTR_o8_7 : triRankChunk 358 157 157 74 50 88 169437845 = 232596745 := by decide +kernel
private theorem hTR_o8_8 : triRankChunk 358 157 157 74 50 38 232596745 = 263596040 := by decide +kernel
private theorem hTR_o8_9 : triRankChunk 358 157 157 74 38 0 263596040 = 266858910 := by decide +kernel
private theorem hTR_o8 : triRankFastB 358 487 157 157 74 = 266858910 := by
  apply triRankFastB_of_chunk
  rw [show 487 + 1 = 50 + 438 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 438 = 50 + 388 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 388 = 50 + 338 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  rw [show 338 = 50 + 288 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_3]
  rw [show 288 = 50 + 238 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_4]
  rw [show 238 = 50 + 188 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_5]
  rw [show 188 = 50 + 138 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_6]
  rw [show 138 = 50 + 88 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_7]
  rw [show 88 = 50 + 38 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_8]
  exact hTR_o8_9
private theorem hPK_o8_0 : pluckerChunk 487 157 157 74 644 14 79 cML_o8 rIL_o8 6300 28 773 0 0 = (984140, 16716576) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 487 157 157 74 644 14 79 cML_o8 rIL_o8 6300 28 745 984140 16716576 = (7095749, 137166867) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 487 157 157 74 644 14 79 cML_o8 rIL_o8 6300 28 717 7095749 137166867 = (22667603, 491836550) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 487 157 157 74 644 14 79 cML_o8 rIL_o8 6300 28 689 22667603 491836550 = (51469043, 1239542479) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 487 157 157 74 644 14 79 cML_o8 rIL_o8 6300 28 661 51469043 1239542479 = (96705976, 2561535984) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 487 157 157 74 644 14 79 cML_o8 rIL_o8 6300 28 633 96705976 2561535984 = (159269264, 4652800652) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 487 157 157 74 644 14 79 cML_o8 rIL_o8 6300 28 605 159269264 4652800652 = (223246970, 7675951509) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 487 157 157 74 644 14 79 cML_o8 rIL_o8 6300 28 577 223246970 7675951509 = (283578430, 11752727061) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 487 157 157 74 644 14 79 cML_o8 rIL_o8 6300 28 549 283578430 11752727061 = (339587598, 16892680201) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 487 157 157 74 644 14 79 cML_o8 rIL_o8 6300 28 521 339587598 16892680201 = (390847291, 22967660738) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 487 157 157 74 644 14 79 cML_o8 rIL_o8 6300 28 493 390847291 22967660738 = (437180683, 29749991258) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 487 157 157 74 644 14 79 cML_o8 rIL_o8 6300 28 465 437180683 29749991258 = (478574875, 36966091730) := by decide +kernel
private theorem hPK_o8_12 : pluckerChunk 487 157 157 74 644 14 79 cML_o8 rIL_o8 6300 28 437 478574875 36966091730 = (515029867, 44339366954) := by decide +kernel
private theorem hPK_o8_13 : pluckerChunk 487 157 157 74 644 14 79 cML_o8 rIL_o8 6300 28 409 515029867 44339366954 = (546545659, 51593221730) := by decide +kernel
private theorem hPK_o8_14 : pluckerChunk 487 157 157 74 644 14 79 cML_o8 rIL_o8 6300 28 381 546545659 51593221730 = (573122251, 58451060858) := by decide +kernel
private theorem hPK_o8_15 : pluckerChunk 487 157 157 74 644 14 79 cML_o8 rIL_o8 6300 28 353 573122251 58451060858 = (594759643, 64636289138) := by decide +kernel
private theorem hPK_o8_16 : pluckerChunk 487 157 157 74 644 14 79 cML_o8 rIL_o8 6300 28 325 594759643 64636289138 = (611457840, 69872313015) := by decide +kernel
private theorem hPK_o8_17 : pluckerChunk 487 157 157 74 644 14 79 cML_o8 rIL_o8 6300 28 297 611457840 69872313015 = (623271487, 73901922407) := by decide +kernel
private theorem hPK_o8_18 : pluckerChunk 487 157 157 74 644 14 79 cML_o8 rIL_o8 6300 28 269 623271487 73901922407 = (630630769, 76614763186) := by decide +kernel
private theorem hPK_o8_19 : pluckerChunk 487 157 157 74 644 14 79 cML_o8 rIL_o8 6300 28 241 630630769 76614763186 = (634347195, 78089497732) := by decide +kernel
private theorem hPK_o8_20 : pluckerChunk 487 157 157 74 644 14 79 cML_o8 rIL_o8 6300 28 213 634347195 78089497732 = (635540317, 78598762191) := by decide +kernel
private theorem hPK_o8_21 : pluckerChunk 487 157 157 74 644 14 79 cML_o8 rIL_o8 6300 28 185 635540317 78598762191 = (635625880, 78637917628) := by decide +kernel
private theorem hPK_o8_22 : pluckerChunk 487 157 157 74 644 14 79 cML_o8 rIL_o8 6300 28 157 635625880 78637917628 = (635625880, 78637917628) := by decide +kernel
private theorem hPK_o8_23 : pluckerChunk 487 157 157 74 644 14 79 cML_o8 rIL_o8 6300 28 129 635625880 78637917628 = (635625880, 78637917628) := by decide +kernel
private theorem hPK_o8_24 : pluckerChunk 487 157 157 74 644 14 79 cML_o8 rIL_o8 6300 28 101 635625880 78637917628 = (635625880, 78637917628) := by decide +kernel
private theorem hPK_o8_25 : pluckerChunk 487 157 157 74 644 14 79 cML_o8 rIL_o8 6300 28 73 635625880 78637917628 = (635625880, 78637917628) := by decide +kernel
private theorem hPK_o8_26 : pluckerChunk 487 157 157 74 644 14 79 cML_o8 rIL_o8 6300 28 45 635625880 78637917628 = (635625880, 78637917628) := by decide +kernel
private theorem hPK_o8_27 : pluckerChunk 487 157 157 74 644 14 79 cML_o8 rIL_o8 6300 28 17 635625880 78637917628 = (635625880, 78637917628) := by decide +kernel
private theorem hPK_o8_28 : pluckerChunk 487 157 157 74 644 14 79 cML_o8 rIL_o8 6300 17 0 635625880 78637917628 = (635625880, 78637917628) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 487 157 157 74 644 14 = (635625880, 78637917628) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 157 + 644 = 28 + 773 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 773 = 28 + 745 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 745 = 28 + 717 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 717 = 28 + 689 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 689 = 28 + 661 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 661 = 28 + 633 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 633 = 28 + 605 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 605 = 28 + 577 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 577 = 28 + 549 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 549 = 28 + 521 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 521 = 28 + 493 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  rw [show 493 = 28 + 465 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_11]
  rw [show 465 = 28 + 437 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_12]
  rw [show 437 = 28 + 409 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_13]
  rw [show 409 = 28 + 381 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_14]
  rw [show 381 = 28 + 353 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_15]
  rw [show 353 = 28 + 325 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_16]
  rw [show 325 = 28 + 297 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_17]
  rw [show 297 = 28 + 269 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_18]
  rw [show 269 = 28 + 241 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_19]
  rw [show 241 = 28 + 213 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_20]
  rw [show 213 = 28 + 185 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_21]
  rw [show 185 = 28 + 157 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_22]
  rw [show 157 = 28 + 129 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_23]
  rw [show 129 = 28 + 101 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_24]
  rw [show 101 = 28 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_25]
  rw [show 73 = 28 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_26]
  rw [show 45 = 28 + 17 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_27]
  exact hPK_o8_28
private theorem row_o8_ok : rowCheck win9.lo win9.hi 1 (win9.ones 8) = true := by
  change rowCheck 3636 3726 1 ⟨358, 487, 157, 157, 74, 14, 413150⟩ = true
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
private theorem row_o9_ok : rowCheck win9.lo win9.hi 1 (win9.ones 9) = true := by
  change rowCheck 3636 3726 1 ⟨247, 336, 109, 109, 51, 4, 1926⟩ = true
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
private theorem row_h0_ok : rowCheck win9.lo win9.hi 2 (win9.h0) = true := by
  change rowCheck 3636 3726 2 ⟨39, 53, 16, 16, 7, 1, 59⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

private def cML_zI : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 533, 559, 585, 611, 637, 663, 688, 712, 735, 757, 778, 798, 817, 835, 852, 868, 883, 897, 910, 922, 933, 943, 952, 960, 967, 973, 978, 982, 985, 987]
private def rIL_zI : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442, 468, 495, 522, 550, 578, 607, 636, 666, 696, 727, 758, 790, 822, 855, 888, 922, 956]
private theorem hMF_zI : cFastB 62 62 25 261 62 62 = 988 := by decide +kernel
private theorem hsB_zI : Nat.sqrt 988 = 31 := by decide +kernel
private theorem hML_zI : buildCMid 62 62 25 261 (nmin (199 + 1) 62) 0 = cML_zI := by decide +kernel
private theorem hRL_zI : buildRInf 12 988 200 1 = rIL_zI := by decide +kernel
private theorem hPK_zI_0 : pluckerChunk 199 62 62 25 261 12 31 cML_zI rIL_zI 988 40 283 0 0 = (1008301, 16144889) := by decide +kernel
private theorem hPK_zI_1 : pluckerChunk 199 62 62 25 261 12 31 cML_zI rIL_zI 988 40 243 1008301 16144889 = (5904996, 129180306) := by decide +kernel
private theorem hPK_zI_2 : pluckerChunk 199 62 62 25 261 12 31 cML_zI rIL_zI 988 40 203 5904996 129180306 = (10437182, 371157758) := by decide +kernel
private theorem hPK_zI_3 : pluckerChunk 199 62 62 25 261 12 31 cML_zI rIL_zI 988 40 163 10437182 371157758 = (13390182, 645277598) := by decide +kernel
private theorem hPK_zI_4 : pluckerChunk 199 62 62 25 261 12 31 cML_zI rIL_zI 988 40 123 13390182 645277598 = (14764167, 825513240) := by decide +kernel
private theorem hPK_zI_5 : pluckerChunk 199 62 62 25 261 12 31 cML_zI rIL_zI 988 40 83 14764167 825513240 = (14931879, 853170935) := by decide +kernel
private theorem hPK_zI_6 : pluckerChunk 199 62 62 25 261 12 31 cML_zI rIL_zI 988 40 43 14931879 853170935 = (14931879, 853170935) := by decide +kernel
private theorem hPK_zI_7 : pluckerChunk 199 62 62 25 261 12 31 cML_zI rIL_zI 988 40 3 14931879 853170935 = (14931879, 853170935) := by decide +kernel
private theorem hPK_zI_8 : pluckerChunk 199 62 62 25 261 12 31 cML_zI rIL_zI 988 3 0 14931879 853170935 = (14931879, 853170935) := by decide +kernel
private theorem hPK_zI : pluckerUGFast 199 62 62 25 261 12 = (14931879, 853170935) := by
  apply pluckerUGFast_of_chunk hMF_zI hsB_zI hML_zI hRL_zI
  rw [show 62 + 261 = 40 + 283 by decide, pluckerChunk_add, Nat.zero_add, hPK_zI_0]
  rw [show 283 = 40 + 243 by decide, pluckerChunk_add, Nat.zero_add, hPK_zI_1]
  rw [show 243 = 40 + 203 by decide, pluckerChunk_add, Nat.zero_add, hPK_zI_2]
  rw [show 203 = 40 + 163 by decide, pluckerChunk_add, Nat.zero_add, hPK_zI_3]
  rw [show 163 = 40 + 123 by decide, pluckerChunk_add, Nat.zero_add, hPK_zI_4]
  rw [show 123 = 40 + 83 by decide, pluckerChunk_add, Nat.zero_add, hPK_zI_5]
  rw [show 83 = 40 + 43 by decide, pluckerChunk_add, Nat.zero_add, hPK_zI_6]
  rw [show 43 = 40 + 3 by decide, pluckerChunk_add, Nat.zero_add, hPK_zI_7]
  exact hPK_zI_8
private def cML_vI : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 533, 559, 585, 611, 637, 663, 688, 712, 735, 757, 778, 798, 817, 835, 852, 868, 883, 897, 910, 922, 933, 943, 952, 960, 967, 973, 978, 982, 985, 987]
private def rIL_vI : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972]
private theorem hMF_vI : cFastB 62 62 25 261 62 62 = 988 := by decide +kernel
private theorem hsB_vI : Nat.sqrt 988 = 31 := by decide +kernel
private theorem hML_vI : buildCMid 62 62 25 261 (nmin (199 + 1) 62) 0 = cML_vI := by decide +kernel
private theorem hRL_vI : buildRInf 47 988 200 1 = rIL_vI := by decide +kernel
private theorem hTS_vI : triStatsFast 199 62 62 25 = (166972, 19114589, 6594575) := by decide +kernel
private theorem hTR_vI_0 : triRankChunk 146 62 62 25 80 120 0 = 741354 := by decide +kernel
private theorem hTR_vI_1 : triRankChunk 146 62 62 25 80 40 741354 = 5820760 := by decide +kernel
private theorem hTR_vI_2 : triRankChunk 146 62 62 25 40 0 5820760 = 7098881 := by decide +kernel
private theorem hTR_vI : triRankFastB 146 199 62 62 25 = 7098881 := by
  apply triRankFastB_of_chunk
  rw [show 199 + 1 = 80 + 120 by decide, triRankChunk_add, Nat.zero_add, hTR_vI_0]
  rw [show 120 = 80 + 40 by decide, triRankChunk_add, Nat.zero_add, hTR_vI_1]
  exact hTR_vI_2
private theorem hPK_vI_0 : pluckerChunk 199 62 62 25 261 47 31 cML_vI rIL_vI 988 40 283 0 0 = (800051, 40820309) := by decide +kernel
private theorem hPK_vI_1 : pluckerChunk 199 62 62 25 261 47 31 cML_vI rIL_vI 988 40 243 800051 40820309 = (4507548, 259531317) := by decide +kernel
private theorem hPK_vI_2 : pluckerChunk 199 62 62 25 261 47 31 cML_vI rIL_vI 988 40 203 4507548 259531317 = (7518708, 535754997) := by decide +kernel
private theorem hPK_vI_3 : pluckerChunk 199 62 62 25 261 47 31 cML_vI rIL_vI 988 40 163 7518708 535754997 = (8949324, 722514877) := by decide +kernel
private theorem hPK_vI_4 : pluckerChunk 199 62 62 25 261 47 31 cML_vI rIL_vI 988 40 123 8949324 722514877 = (9114720, 749778387) := by decide +kernel
private theorem hPK_vI_5 : pluckerChunk 199 62 62 25 261 47 31 cML_vI rIL_vI 988 40 83 9114720 749778387 = (9114720, 749778387) := by decide +kernel
private theorem hPK_vI_6 : pluckerChunk 199 62 62 25 261 47 31 cML_vI rIL_vI 988 40 43 9114720 749778387 = (9114720, 749778387) := by decide +kernel
private theorem hPK_vI_7 : pluckerChunk 199 62 62 25 261 47 31 cML_vI rIL_vI 988 40 3 9114720 749778387 = (9114720, 749778387) := by decide +kernel
private theorem hPK_vI_8 : pluckerChunk 199 62 62 25 261 47 31 cML_vI rIL_vI 988 3 0 9114720 749778387 = (9114720, 749778387) := by decide +kernel
private theorem hPK_vI : pluckerUGFast 199 62 62 25 261 47 = (9114720, 749778387) := by
  apply pluckerUGFast_of_chunk hMF_vI hsB_vI hML_vI hRL_vI
  rw [show 62 + 261 = 40 + 283 by decide, pluckerChunk_add, Nat.zero_add, hPK_vI_0]
  rw [show 283 = 40 + 243 by decide, pluckerChunk_add, Nat.zero_add, hPK_vI_1]
  rw [show 243 = 40 + 203 by decide, pluckerChunk_add, Nat.zero_add, hPK_vI_2]
  rw [show 203 = 40 + 163 by decide, pluckerChunk_add, Nat.zero_add, hPK_vI_3]
  rw [show 163 = 40 + 123 by decide, pluckerChunk_add, Nat.zero_add, hPK_vI_4]
  rw [show 123 = 40 + 83 by decide, pluckerChunk_add, Nat.zero_add, hPK_vI_5]
  rw [show 83 = 40 + 43 by decide, pluckerChunk_add, Nat.zero_add, hPK_vI_6]
  rw [show 43 = 40 + 3 by decide, pluckerChunk_add, Nat.zero_add, hPK_vI_7]
  exact hPK_vI_8

theorem win9_skewI :
    skewCheck win9.lo win9.hi 25000 win9.mI win9.skI = true := by
  change skewCheck 3636 3726 25000 12 ⟨146, 199, 62, 62, 25, 47, 143⟩ = true
  exact skewCheck_of_vals hTS_vI hTR_vI hPK_zI hPK_vI (by decide +kernel)

private def cML_zT : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 240, 255, 270, 284, 297, 309, 320, 330, 339, 347, 354, 360, 365, 369, 372, 374]
private def rIL_zT : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361]
private theorem hMF_zT : cFastB 38 38 14 168 38 38 = 375 := by decide +kernel
private theorem hsB_zT : Nat.sqrt 375 = 19 := by decide +kernel
private theorem hML_zT : buildCMid 38 38 14 168 (nmin (130 + 1) 38) 0 = cML_zT := by decide +kernel
private theorem hRL_zT : buildRInf 14 375 200 1 = rIL_zT := by decide +kernel
private theorem hPK_zT_0 : pluckerChunk 130 38 38 14 168 14 19 cML_zT rIL_zT 375 40 166 0 0 = (571551, 10430502) := by decide +kernel
private theorem hPK_zT_1 : pluckerChunk 130 38 38 14 168 14 19 cML_zT rIL_zT 375 40 126 571551 10430502 = (1638912, 52325605) := by decide +kernel
private theorem hPK_zT_2 : pluckerChunk 130 38 38 14 168 14 19 cML_zT rIL_zT 375 40 86 1638912 52325605 = (2106388, 88411379) := by decide +kernel
private theorem hPK_zT_3 : pluckerChunk 130 38 38 14 168 14 19 cML_zT rIL_zT 375 40 46 2106388 88411379 = (2135508, 91571679) := by decide +kernel
private theorem hPK_zT_4 : pluckerChunk 130 38 38 14 168 14 19 cML_zT rIL_zT 375 40 6 2135508 91571679 = (2135508, 91571679) := by decide +kernel
private theorem hPK_zT_5 : pluckerChunk 130 38 38 14 168 14 19 cML_zT rIL_zT 375 6 0 2135508 91571679 = (2135508, 91571679) := by decide +kernel
private theorem hPK_zT : pluckerUGFast 130 38 38 14 168 14 = (2135508, 91571679) := by
  apply pluckerUGFast_of_chunk hMF_zT hsB_zT hML_zT hRL_zT
  rw [show 38 + 168 = 40 + 166 by decide, pluckerChunk_add, Nat.zero_add, hPK_zT_0]
  rw [show 166 = 40 + 126 by decide, pluckerChunk_add, Nat.zero_add, hPK_zT_1]
  rw [show 126 = 40 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_zT_2]
  rw [show 86 = 40 + 46 by decide, pluckerChunk_add, Nat.zero_add, hPK_zT_3]
  rw [show 46 = 40 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_zT_4]
  exact hPK_zT_5
private def cML_vT : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 240, 255, 270, 284, 297, 309, 320, 330, 339, 347, 354, 360, 365, 369, 372, 374]
private def rIL_vT : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353]
private theorem hMF_vT : cFastB 38 38 14 168 38 38 = 375 := by decide +kernel
private theorem hsB_vT : Nat.sqrt 375 = 19 := by decide +kernel
private theorem hML_vT : buildCMid 38 38 14 168 (nmin (130 + 1) 38) 0 = cML_vT := by decide +kernel
private theorem hRL_vT : buildRInf 17 375 200 1 = rIL_vT := by decide +kernel
private theorem hTS_vT : triStatsFast 130 38 38 14 = (42000, 3115750, 1002780) := by decide +kernel
private theorem hTR_vT_0 : triRankChunk 95 38 38 14 80 51 0 = 434046 := by decide +kernel
private theorem hTR_vT_1 : triRankChunk 95 38 38 14 51 0 434046 = 1173296 := by decide +kernel
private theorem hTR_vT : triRankFastB 95 130 38 38 14 = 1173296 := by
  apply triRankFastB_of_chunk
  rw [show 130 + 1 = 80 + 51 by decide, triRankChunk_add, Nat.zero_add, hTR_vT_0]
  exact hTR_vT_1
private theorem hPK_vT_0 : pluckerChunk 130 38 38 14 168 17 19 cML_vT rIL_vT 375 40 166 0 0 = (554100, 11777327) := by decide +kernel
private theorem hPK_vT_1 : pluckerChunk 130 38 38 14 168 17 19 cML_vT rIL_vT 375 40 126 554100 11777327 = (1573439, 54987816) := by decide +kernel
private theorem hPK_vT_2 : pluckerChunk 130 38 38 14 168 17 19 cML_vT rIL_vT 375 40 86 1573439 54987816 = (1992929, 88558981) := by decide +kernel
private theorem hPK_vT_3 : pluckerChunk 130 38 38 14 168 17 19 cML_vT rIL_vT 375 40 46 1992929 88558981 = (2009970, 90458247) := by decide +kernel
private theorem hPK_vT_4 : pluckerChunk 130 38 38 14 168 17 19 cML_vT rIL_vT 375 40 6 2009970 90458247 = (2009970, 90458247) := by decide +kernel
private theorem hPK_vT_5 : pluckerChunk 130 38 38 14 168 17 19 cML_vT rIL_vT 375 6 0 2009970 90458247 = (2009970, 90458247) := by decide +kernel
private theorem hPK_vT : pluckerUGFast 130 38 38 14 168 17 = (2009970, 90458247) := by
  apply pluckerUGFast_of_chunk hMF_vT hsB_vT hML_vT hRL_vT
  rw [show 38 + 168 = 40 + 166 by decide, pluckerChunk_add, Nat.zero_add, hPK_vT_0]
  rw [show 166 = 40 + 126 by decide, pluckerChunk_add, Nat.zero_add, hPK_vT_1]
  rw [show 126 = 40 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_vT_2]
  rw [show 86 = 40 + 46 by decide, pluckerChunk_add, Nat.zero_add, hPK_vT_3]
  rw [show 46 = 40 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_vT_4]
  exact hPK_vT_5

theorem win9_skewT :
    skewCheck win9.lo win9.hi 25000 win9.mT win9.skT = true := by
  change skewCheck 3636 3726 25000 14 ⟨95, 130, 38, 38, 14, 17, 125⟩ = true
  exact skewCheck_of_vals hTS_vT hTR_vT hPK_zT hPK_vT (by decide +kernel)

private def cML_zU : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 429, 451, 473, 495, 517, 539, 561, 583, 605, 627, 648, 668, 687, 705, 722, 738, 753, 767, 780, 792, 803, 813, 822, 830, 837, 843, 848, 852, 855, 857]
private def rIL_zU : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 396, 429, 463, 497, 532, 567, 603, 639, 676, 713, 751, 789, 828]
private theorem hMF_zU : cFastB 59 59 21 257 59 59 = 858 := by decide +kernel
private theorem hsB_zU : Nat.sqrt 858 = 29 := by decide +kernel
private theorem hML_zU : buildCMid 59 59 21 257 (nmin (198 + 1) 59) 0 = cML_zU := by decide +kernel
private theorem hRL_zU : buildRInf 21 858 200 1 = rIL_zU := by decide +kernel
private theorem hPK_zU_0 : pluckerChunk 198 59 59 21 257 21 29 cML_zU rIL_zU 858 40 276 0 0 = (948801, 23733708) := by decide +kernel
private theorem hPK_zU_1 : pluckerChunk 198 59 59 21 257 21 29 cML_zU rIL_zU 858 40 236 948801 23733708 = (5072129, 165276010) := by decide +kernel
private theorem hPK_zU_2 : pluckerChunk 198 59 59 21 257 21 29 cML_zU rIL_zU 858 40 196 5072129 165276010 = (8503849, 400872710) := by decide +kernel
private theorem hPK_zU_3 : pluckerChunk 198 59 59 21 257 21 29 cML_zU rIL_zU 858 40 156 8503849 400872710 = (10562769, 623405410) := by decide +kernel
private theorem hPK_zU_4 : pluckerChunk 198 59 59 21 257 21 29 cML_zU rIL_zU 858 40 116 10562769 623405410 = (11266379, 725775035) := by decide +kernel
private theorem hPK_zU_5 : pluckerChunk 198 59 59 21 257 21 29 cML_zU rIL_zU 858 40 76 11266379 725775035 = (11279453, 728135898) := by decide +kernel
private theorem hPK_zU_6 : pluckerChunk 198 59 59 21 257 21 29 cML_zU rIL_zU 858 40 36 11279453 728135898 = (11279453, 728135898) := by decide +kernel
private theorem hPK_zU_7 : pluckerChunk 198 59 59 21 257 21 29 cML_zU rIL_zU 858 36 0 11279453 728135898 = (11279453, 728135898) := by decide +kernel
private theorem hPK_zU : pluckerUGFast 198 59 59 21 257 21 = (11279453, 728135898) := by
  apply pluckerUGFast_of_chunk hMF_zU hsB_zU hML_zU hRL_zU
  rw [show 59 + 257 = 40 + 276 by decide, pluckerChunk_add, Nat.zero_add, hPK_zU_0]
  rw [show 276 = 40 + 236 by decide, pluckerChunk_add, Nat.zero_add, hPK_zU_1]
  rw [show 236 = 40 + 196 by decide, pluckerChunk_add, Nat.zero_add, hPK_zU_2]
  rw [show 196 = 40 + 156 by decide, pluckerChunk_add, Nat.zero_add, hPK_zU_3]
  rw [show 156 = 40 + 116 by decide, pluckerChunk_add, Nat.zero_add, hPK_zU_4]
  rw [show 116 = 40 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_zU_5]
  rw [show 76 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_zU_6]
  exact hPK_zU_7
private def cML_vU : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 429, 451, 473, 495, 517, 539, 561, 583, 605, 627, 648, 668, 687, 705, 722, 738, 753, 767, 780, 792, 803, 813, 822, 830, 837, 843, 848, 852, 855, 857]
private def rIL_vU : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817]
private theorem hMF_vU : cFastB 59 59 21 257 59 59 = 858 := by decide +kernel
private theorem hsB_vU : Nat.sqrt 858 = 29 := by decide +kernel
private theorem hML_vU : buildCMid 59 59 21 257 (nmin (198 + 1) 59) 0 = cML_vU := by decide +kernel
private theorem hRL_vU : buildRInf 33 858 200 1 = rIL_vU := by decide +kernel
private theorem hTS_vU : triStatsFast 198 59 59 21 = (145431, 16471169, 5373841) := by decide +kernel
private theorem hTR_vU_0 : triRankChunk 145 59 59 21 80 119 0 = 617812 := by decide +kernel
private theorem hTR_vU_1 : triRankChunk 145 59 59 21 80 39 617812 = 5045771 := by decide +kernel
private theorem hTR_vU_2 : triRankChunk 145 59 59 21 39 0 5045771 = 6180102 := by decide +kernel
private theorem hTR_vU : triRankFastB 145 198 59 59 21 = 6180102 := by
  apply triRankFastB_of_chunk
  rw [show 198 + 1 = 80 + 119 by decide, triRankChunk_add, Nat.zero_add, hTR_vU_0]
  rw [show 119 = 80 + 39 by decide, triRankChunk_add, Nat.zero_add, hTR_vU_1]
  exact hTR_vU_2
private theorem hPK_vU_0 : pluckerChunk 198 59 59 21 257 33 29 cML_vU rIL_vU 858 40 276 0 0 = (877401, 32479452) := by decide +kernel
private theorem hPK_vU_1 : pluckerChunk 198 59 59 21 257 33 29 cML_vU rIL_vU 858 40 236 877401 32479452 = (4632510, 207150362) := by decide +kernel
private theorem hPK_vU_2 : pluckerChunk 198 59 59 21 257 33 29 cML_vU rIL_vU 858 40 196 4632510 207150362 = (7636990, 450582342) := by decide +kernel
private theorem hPK_vU_3 : pluckerChunk 198 59 59 21 257 33 29 cML_vU rIL_vU 858 40 156 7636990 450582342 = (9268670, 646771121) := by decide +kernel
private theorem hPK_vU_4 : pluckerChunk 198 59 59 21 257 33 29 cML_vU rIL_vU 858 40 116 9268670 646771121 = (9621330, 701678922) := by decide +kernel
private theorem hPK_vU_5 : pluckerChunk 198 59 59 21 257 33 29 cML_vU rIL_vU 858 40 76 9621330 701678922 = (9621330, 701678922) := by decide +kernel
private theorem hPK_vU_6 : pluckerChunk 198 59 59 21 257 33 29 cML_vU rIL_vU 858 40 36 9621330 701678922 = (9621330, 701678922) := by decide +kernel
private theorem hPK_vU_7 : pluckerChunk 198 59 59 21 257 33 29 cML_vU rIL_vU 858 36 0 9621330 701678922 = (9621330, 701678922) := by decide +kernel
private theorem hPK_vU : pluckerUGFast 198 59 59 21 257 33 = (9621330, 701678922) := by
  apply pluckerUGFast_of_chunk hMF_vU hsB_vU hML_vU hRL_vU
  rw [show 59 + 257 = 40 + 276 by decide, pluckerChunk_add, Nat.zero_add, hPK_vU_0]
  rw [show 276 = 40 + 236 by decide, pluckerChunk_add, Nat.zero_add, hPK_vU_1]
  rw [show 236 = 40 + 196 by decide, pluckerChunk_add, Nat.zero_add, hPK_vU_2]
  rw [show 196 = 40 + 156 by decide, pluckerChunk_add, Nat.zero_add, hPK_vU_3]
  rw [show 156 = 40 + 116 by decide, pluckerChunk_add, Nat.zero_add, hPK_vU_4]
  rw [show 116 = 40 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_vU_5]
  rw [show 76 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_vU_6]
  exact hPK_vU_7

theorem win9_skewU :
    skewCheck win9.lo win9.hi 25000 win9.mU win9.skU = true := by
  change skewCheck 3636 3726 25000 21 ⟨145, 198, 59, 59, 21, 33, 169⟩ = true
  exact skewCheck_of_vals hTS_vU hTR_vU hPK_zU hPK_vU (by decide +kernel)

theorem win9_ok : windowCheck win9 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h0_ok

end Koala7000.MiddleBanks
