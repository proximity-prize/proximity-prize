import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

private theorem stats0 : triStatsFast 245 78 78 36 = (329337, 46552660, 16599569) := by decide +kernel
private theorem rank0_0 : triRankChunk 180 78 78 36 70 176 0 = 648488 := by decide +kernel
private theorem rank0_1 : triRankChunk 180 78 78 36 70 106 648488 = 5473878 := by decide +kernel
private theorem rank0_2 : triRankChunk 180 78 78 36 70 36 5473878 = 15902523 := by decide +kernel
private theorem rank0_3 : triRankChunk 180 78 78 36 36 0 15902523 = 17199558 := by decide +kernel
private theorem rank0 : triRankFastB 180 245 78 78 36 = 17199558 := by
  apply triRankFastB_of_chunk
  rw [show 245 + 1 = 70 + 176 by decide, triRankChunk_add, Nat.zero_add, rank0_0]
  rw [show 176 = 70 + 106 by decide, triRankChunk_add, Nat.zero_add, rank0_1]
  rw [show 106 = 70 + 36 by decide, triRankChunk_add, Nat.zero_add, rank0_2]
  exact rank0_3
private def cML_ug0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 740, 777, 814, 851, 888, 925, 961, 996, 1030, 1063, 1095, 1126, 1156, 1185, 1213, 1240, 1266, 1291, 1315, 1338, 1360, 1381, 1401, 1420, 1438, 1455, 1471, 1486, 1500, 1513, 1525, 1536, 1546, 1555, 1563, 1570, 1576, 1581, 1585, 1588, 1590]
private def rIL_ug0 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138, 1172, 1207, 1242, 1278, 1314, 1351, 1388, 1426, 1464, 1503, 1542, 1582]
private theorem cMF_ug0 : cFastB 78 78 36 323 78 78 = 1591 := by decide +kernel
private theorem root_ug0 : Nat.sqrt 1591 = 39 := by decide +kernel
private theorem cm_ug0 : buildCMid 78 78 36 323 (nmin (245 + 1) 78) 0 = cML_ug0 := by decide +kernel
private theorem rl_ug0 : buildRInf 3 1591 200 1 = rIL_ug0 := by decide +kernel
private theorem ug0_0 : pluckerChunk 245 78 78 36 323 3 39 cML_ug0 rIL_ug0 1591 26 375 0 0 = (399175, 2325560) := by decide +kernel
private theorem ug0_1 : pluckerChunk 245 78 78 36 323 3 39 cML_ug0 rIL_ug0 1591 26 349 399175 2325560 = (2792475, 22396578) := by decide +kernel
private theorem ug0_2 : pluckerChunk 245 78 78 36 323 3 39 cML_ug0 rIL_ug0 1591 26 323 2792475 22396578 = (8664566, 88855228) := by decide +kernel
private theorem ug0_3 : pluckerChunk 245 78 78 36 323 3 39 cML_ug0 rIL_ug0 1591 26 297 8664566 88855228 = (16448329, 236799463) := by decide +kernel
private theorem ug0_4 : pluckerChunk 245 78 78 36 323 3 39 cML_ug0 rIL_ug0 1591 26 271 16448329 236799463 = (23482660, 494848543) := by decide +kernel
private theorem ug0_5 : pluckerChunk 245 78 78 36 323 3 39 cML_ug0 rIL_ug0 1591 26 245 23482660 494848543 = (29520280, 859799398) := by decide +kernel
private theorem ug0_6 : pluckerChunk 245 78 78 36 323 3 39 cML_ug0 rIL_ug0 1591 26 219 29520280 859799398 = (34485383, 1287893584) := by decide +kernel
private theorem ug0_7 : pluckerChunk 245 78 78 36 323 3 39 cML_ug0 rIL_ug0 1591 26 193 34485383 1287893584 = (38374970, 1723577898) := by decide +kernel
private theorem ug0_8 : pluckerChunk 245 78 78 36 323 3 39 cML_ug0 rIL_ug0 1591 26 167 38374970 1723577898 = (41189041, 2110925508) := by decide +kernel
private theorem ug0_9 : pluckerChunk 245 78 78 36 323 3 39 cML_ug0 rIL_ug0 1591 26 141 41189041 2110925508 = (42932337, 2394852193) := by decide +kernel
private theorem ug0_10 : pluckerChunk 245 78 78 36 323 3 39 cML_ug0 rIL_ug0 1591 26 115 42932337 2394852193 = (43712961, 2541254410) := by decide +kernel
private theorem ug0_11 : pluckerChunk 245 78 78 36 323 3 39 cML_ug0 rIL_ug0 1591 26 89 43712961 2541254410 = (43864398, 2573331582) := by decide +kernel
private theorem ug0_12 : pluckerChunk 245 78 78 36 323 3 39 cML_ug0 rIL_ug0 1591 26 63 43864398 2573331582 = (43864611, 2573382618) := by decide +kernel
private theorem ug0_13 : pluckerChunk 245 78 78 36 323 3 39 cML_ug0 rIL_ug0 1591 26 37 43864611 2573382618 = (43864611, 2573382618) := by decide +kernel
private theorem ug0_14 : pluckerChunk 245 78 78 36 323 3 39 cML_ug0 rIL_ug0 1591 26 11 43864611 2573382618 = (43864611, 2573382618) := by decide +kernel
private theorem ug0_15 : pluckerChunk 245 78 78 36 323 3 39 cML_ug0 rIL_ug0 1591 11 0 43864611 2573382618 = (43864611, 2573382618) := by decide +kernel
private theorem ug0 : pluckerUGFast 245 78 78 36 323 3 = (43864611, 2573382618) := by
  apply pluckerUGFast_of_chunk cMF_ug0 root_ug0 cm_ug0 rl_ug0
  rw [show 78 + 323 = 26 + 375 by decide, pluckerChunk_add, Nat.zero_add, ug0_0]
  rw [show 375 = 26 + 349 by decide, pluckerChunk_add, Nat.zero_add, ug0_1]
  rw [show 349 = 26 + 323 by decide, pluckerChunk_add, Nat.zero_add, ug0_2]
  rw [show 323 = 26 + 297 by decide, pluckerChunk_add, Nat.zero_add, ug0_3]
  rw [show 297 = 26 + 271 by decide, pluckerChunk_add, Nat.zero_add, ug0_4]
  rw [show 271 = 26 + 245 by decide, pluckerChunk_add, Nat.zero_add, ug0_5]
  rw [show 245 = 26 + 219 by decide, pluckerChunk_add, Nat.zero_add, ug0_6]
  rw [show 219 = 26 + 193 by decide, pluckerChunk_add, Nat.zero_add, ug0_7]
  rw [show 193 = 26 + 167 by decide, pluckerChunk_add, Nat.zero_add, ug0_8]
  rw [show 167 = 26 + 141 by decide, pluckerChunk_add, Nat.zero_add, ug0_9]
  rw [show 141 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, ug0_10]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, ug0_11]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, ug0_12]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, ug0_13]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, ug0_14]
  exact ug0_15
private theorem row0 : rowCheck 3406 3510 1 ⟨180,245,78,78,36,3,130314⟩ = true :=
  rowCheck_of_vals stats0 rank0 ug0 (by decide +kernel)

private theorem stats6 : triStatsFast 278 88 88 41 = (473760, 75933816, 26974297) := by decide +kernel
private theorem rank6_0 : triRankChunk 204 88 88 41 70 209 0 = 700203 := by decide +kernel
private theorem rank6_1 : triRankChunk 204 88 88 41 70 139 700203 = 6017973 := by decide +kernel
private theorem rank6_2 : triRankChunk 204 88 88 41 70 69 6017973 = 20031918 := by decide +kernel
private theorem rank6_3 : triRankChunk 204 88 88 41 69 0 20031918 = 28006227 := by decide +kernel
private theorem rank6 : triRankFastB 204 278 88 88 41 = 28006227 := by
  apply triRankFastB_of_chunk
  rw [show 278 + 1 = 70 + 209 by decide, triRankChunk_add, Nat.zero_add, rank6_0]
  rw [show 209 = 70 + 139 by decide, triRankChunk_add, Nat.zero_add, rank6_1]
  rw [show 139 = 70 + 69 by decide, triRankChunk_add, Nat.zero_add, rank6_2]
  exact rank6_3
private def cML_ug6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 945, 987, 1029, 1071, 1113, 1155, 1196, 1236, 1275, 1313, 1350, 1386, 1421, 1455, 1488, 1520, 1551, 1581, 1610, 1638, 1665, 1691, 1716, 1740, 1763, 1785, 1806, 1826, 1845, 1863, 1880, 1896, 1911, 1925, 1938, 1950, 1961, 1971, 1980, 1988, 1995, 2001, 2006, 2010, 2013, 2015]
private def rIL_ug6 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266, 1302, 1339, 1376, 1414, 1452, 1491, 1530, 1570, 1610, 1651, 1692, 1734, 1776, 1819, 1862, 1906, 1950, 1995]
private theorem cMF_ug6 : cFastB 88 88 41 366 88 88 = 2016 := by decide +kernel
private theorem root_ug6 : Nat.sqrt 2016 = 44 := by decide +kernel
private theorem cm_ug6 : buildCMid 88 88 41 366 (nmin (278 + 1) 88) 0 = cML_ug6 := by decide +kernel
private theorem rl_ug6 : buildRInf 4 2016 200 1 = rIL_ug6 := by decide +kernel
private theorem ug6_0 : pluckerChunk 278 88 88 41 366 4 44 cML_ug6 rIL_ug6 2016 26 428 0 0 = (454503, 3101727) := by decide +kernel
private theorem ug6_1 : pluckerChunk 278 88 88 41 366 4 44 cML_ug6 rIL_ug6 2016 26 402 454503 3101727 = (3200571, 28849533) := by decide +kernel
private theorem ug6_2 : pluckerChunk 278 88 88 41 366 4 44 cML_ug6 rIL_ug6 2016 26 376 3200571 28849533 = (10006789, 112435851) := by decide +kernel
private theorem ug6_3 : pluckerChunk 278 88 88 41 366 4 44 cML_ug6 rIL_ug6 2016 26 350 10006789 112435851 = (20995752, 298874264) := by decide +kernel
private theorem ug6_4 : pluckerChunk 278 88 88 41 366 4 44 cML_ug6 rIL_ug6 2016 26 324 20995752 298874264 = (31685489, 630821500) := by decide +kernel
private theorem ug6_5 : pluckerChunk 278 88 88 41 366 4 44 cML_ug6 rIL_ug6 2016 26 298 31685489 630821500 = (41245564, 1129884054) := by decide +kernel
private theorem ug6_6 : pluckerChunk 278 88 88 41 366 4 44 cML_ug6 rIL_ug6 2016 26 272 41245564 1129884054 = (49479958, 1766323384) := by decide +kernel
private theorem ug6_7 : pluckerChunk 278 88 88 41 366 4 44 cML_ug6 rIL_ug6 2016 26 246 49479958 1766323384 = (56351836, 2475233274) := by decide +kernel
private theorem ug6_8 : pluckerChunk 278 88 88 41 366 4 44 cML_ug6 rIL_ug6 2016 26 220 56351836 2475233274 = (61860898, 3185785844) := by decide +kernel
private theorem ug6_9 : pluckerChunk 278 88 88 41 366 4 44 cML_ug6 rIL_ug6 2016 26 194 61860898 3185785844 = (66007144, 3827114662) := by decide +kernel
private theorem ug6_10 : pluckerChunk 278 88 88 41 366 4 44 cML_ug6 rIL_ug6 2016 26 168 66007144 3827114662 = (68791744, 4328581425) := by decide +kernel
private theorem ug6_11 : pluckerChunk 278 88 88 41 366 4 44 cML_ug6 rIL_ug6 2016 26 142 68791744 4328581425 = (70289149, 4635605346) := by decide +kernel
private theorem ug6_12 : pluckerChunk 278 88 88 41 366 4 44 cML_ug6 rIL_ug6 2016 26 116 70289149 4635605346 = (70795707, 4752116901) := by decide +kernel
private theorem ug6_13 : pluckerChunk 278 88 88 41 366 4 44 cML_ug6 rIL_ug6 2016 26 90 70795707 4752116901 = (70833924, 4761852836) := by decide +kernel
private theorem ug6_14 : pluckerChunk 278 88 88 41 366 4 44 cML_ug6 rIL_ug6 2016 26 64 70833924 4761852836 = (70833924, 4761852836) := by decide +kernel
private theorem ug6_15 : pluckerChunk 278 88 88 41 366 4 44 cML_ug6 rIL_ug6 2016 26 38 70833924 4761852836 = (70833924, 4761852836) := by decide +kernel
private theorem ug6_16 : pluckerChunk 278 88 88 41 366 4 44 cML_ug6 rIL_ug6 2016 26 12 70833924 4761852836 = (70833924, 4761852836) := by decide +kernel
private theorem ug6_17 : pluckerChunk 278 88 88 41 366 4 44 cML_ug6 rIL_ug6 2016 12 0 70833924 4761852836 = (70833924, 4761852836) := by decide +kernel
private theorem ug6 : pluckerUGFast 278 88 88 41 366 4 = (70833924, 4761852836) := by
  apply pluckerUGFast_of_chunk cMF_ug6 root_ug6 cm_ug6 rl_ug6
  rw [show 88 + 366 = 26 + 428 by decide, pluckerChunk_add, Nat.zero_add, ug6_0]
  rw [show 428 = 26 + 402 by decide, pluckerChunk_add, Nat.zero_add, ug6_1]
  rw [show 402 = 26 + 376 by decide, pluckerChunk_add, Nat.zero_add, ug6_2]
  rw [show 376 = 26 + 350 by decide, pluckerChunk_add, Nat.zero_add, ug6_3]
  rw [show 350 = 26 + 324 by decide, pluckerChunk_add, Nat.zero_add, ug6_4]
  rw [show 324 = 26 + 298 by decide, pluckerChunk_add, Nat.zero_add, ug6_5]
  rw [show 298 = 26 + 272 by decide, pluckerChunk_add, Nat.zero_add, ug6_6]
  rw [show 272 = 26 + 246 by decide, pluckerChunk_add, Nat.zero_add, ug6_7]
  rw [show 246 = 26 + 220 by decide, pluckerChunk_add, Nat.zero_add, ug6_8]
  rw [show 220 = 26 + 194 by decide, pluckerChunk_add, Nat.zero_add, ug6_9]
  rw [show 194 = 26 + 168 by decide, pluckerChunk_add, Nat.zero_add, ug6_10]
  rw [show 168 = 26 + 142 by decide, pluckerChunk_add, Nat.zero_add, ug6_11]
  rw [show 142 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, ug6_12]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, ug6_13]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, ug6_14]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, ug6_15]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, ug6_16]
  exact ug6_17
private theorem row6 : rowCheck 3406 3510 1 ⟨204,278,88,88,41,4,9453⟩ = true :=
  rowCheck_of_vals stats6 rank6 ug6 (by decide +kernel)

private theorem stats7 : triStatsFast 314 103 101 49 = (723987, 131659565, 48252924) := by decide +kernel
private theorem rank7_0 : triRankChunk 231 103 101 49 70 245 0 = 931830 := by decide +kernel
private theorem rank7_1 : triRankChunk 231 103 101 49 70 175 931830 = 7452943 := by decide +kernel
private theorem rank7_2 : triRankChunk 231 103 101 49 70 105 7452943 = 25124114 := by decide +kernel
private theorem rank7_3 : triRankChunk 231 103 101 49 70 35 25124114 = 46706106 := by decide +kernel
private theorem rank7_4 : triRankChunk 231 103 101 49 35 0 46706106 = 48302841 := by decide +kernel
private theorem rank7 : triRankFastB 231 314 103 101 49 = 48302841 := by
  apply triRankFastB_of_chunk
  rw [show 314 + 1 = 70 + 245 by decide, triRankChunk_add, Nat.zero_add, rank7_0]
  rw [show 245 = 70 + 175 by decide, triRankChunk_add, Nat.zero_add, rank7_1]
  rw [show 175 = 70 + 105 by decide, triRankChunk_add, Nat.zero_add, rank7_2]
  rw [show 105 = 70 + 35 by decide, triRankChunk_add, Nat.zero_add, rank7_3]
  exact rank7_4
private def cML_ug7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1325, 1375, 1425, 1475, 1525, 1574, 1622, 1669, 1715, 1760, 1804, 1847, 1889, 1930, 1970, 2009, 2047, 2084, 2120, 2155, 2189, 2222, 2254, 2285, 2315, 2344, 2372, 2399, 2425, 2450, 2474, 2497, 2519, 2540, 2560, 2579, 2597, 2614, 2630, 2645, 2659, 2672, 2684, 2695, 2705, 2714, 2722, 2729, 2735, 2740, 2744]
private def rIL_ug7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659, 1701, 1743, 1786, 1829, 1873, 1917, 1962, 2007, 2053, 2099, 2146, 2193, 2241, 2289, 2338, 2387, 2437, 2487, 2538, 2589, 2641, 2693, 2746]
private theorem cMF_ug7 : cFastB 103 101 49 417 101 103 = 2747 := by decide +kernel
private theorem root_ug7 : Nat.sqrt 2747 = 52 := by decide +kernel
private theorem cm_ug7 : buildCMid 103 101 49 417 (nmin (314 + 1) 101) 0 = cML_ug7 := by decide +kernel
private theorem rl_ug7 : buildRInf 6 2747 200 1 = rIL_ug7 := by decide +kernel
private theorem ug7_0 : pluckerChunk 314 103 101 49 417 6 52 cML_ug7 rIL_ug7 2747 26 494 0 0 = (513289, 4528859) := by decide +kernel
private theorem ug7_1 : pluckerChunk 314 103 101 49 417 6 52 cML_ug7 rIL_ug7 2747 26 468 513289 4528859 = (3634173, 40007139) := by decide +kernel
private theorem ug7_2 : pluckerChunk 314 103 101 49 417 6 52 cML_ug7 rIL_ug7 2747 26 442 3634173 40007139 = (11430029, 151140283) := by decide +kernel
private theorem ug7_3 : pluckerChunk 314 103 101 49 417 6 52 cML_ug7 rIL_ug7 2747 26 416 11430029 151140283 = (25545057, 395104674) := by decide +kernel
private theorem ug7_4 : pluckerChunk 314 103 101 49 417 6 52 cML_ug7 rIL_ug7 2747 26 390 25545057 395104674 = (42556597, 831802119) := by decide +kernel
private theorem ug7_5 : pluckerChunk 314 103 101 49 417 6 52 cML_ug7 rIL_ug7 2747 26 364 42556597 831802119 = (58303942, 1508601638) := by decide +kernel
private theorem ug7_6 : pluckerChunk 314 103 101 49 417 6 52 cML_ug7 rIL_ug7 2747 26 338 58303942 1508601638 = (72416135, 2433301691) := by decide +kernel
private theorem ug7_7 : pluckerChunk 314 103 101 49 417 6 52 cML_ug7 rIL_ug7 2747 26 312 72416135 2433301691 = (84704578, 3550262293) := by decide +kernel
private theorem ug7_8 : pluckerChunk 314 103 101 49 417 6 52 cML_ug7 rIL_ug7 2747 26 286 84704578 3550262293 = (95136129, 4768518735) := by decide +kernel
private theorem ug7_9 : pluckerChunk 314 103 101 49 417 6 52 cML_ug7 rIL_ug7 2747 26 260 95136129 4768518735 = (103710708, 5991519345) := by decide +kernel
private theorem ug7_10 : pluckerChunk 314 103 101 49 417 6 52 cML_ug7 rIL_ug7 2747 26 234 103710708 5991519345 = (110428315, 7122701579) := by decide +kernel
private theorem ug7_11 : pluckerChunk 314 103 101 49 417 6 52 cML_ug7 rIL_ug7 2747 26 208 110428315 7122701579 = (115288966, 8065506224) := by decide +kernel
private theorem ug7_12 : pluckerChunk 314 103 101 49 417 6 52 cML_ug7 rIL_ug7 2747 26 182 115288966 8065506224 = (118330588, 8732198643) := by decide +kernel
private theorem ug7_13 : pluckerChunk 314 103 101 49 417 6 52 cML_ug7 rIL_ug7 2747 26 156 118330588 8732198643 = (119804060, 9092211977) := by decide +kernel
private theorem ug7_14 : pluckerChunk 314 103 101 49 417 6 52 cML_ug7 rIL_ug7 2747 26 130 119804060 9092211977 = (120201509, 9199604134) := by decide +kernel
private theorem ug7_15 : pluckerChunk 314 103 101 49 417 6 52 cML_ug7 rIL_ug7 2747 26 104 120201509 9199604134 = (120212940, 9202998326) := by decide +kernel
private theorem ug7_16 : pluckerChunk 314 103 101 49 417 6 52 cML_ug7 rIL_ug7 2747 26 78 120212940 9202998326 = (120212940, 9202998326) := by decide +kernel
private theorem ug7_17 : pluckerChunk 314 103 101 49 417 6 52 cML_ug7 rIL_ug7 2747 26 52 120212940 9202998326 = (120212940, 9202998326) := by decide +kernel
private theorem ug7_18 : pluckerChunk 314 103 101 49 417 6 52 cML_ug7 rIL_ug7 2747 26 26 120212940 9202998326 = (120212940, 9202998326) := by decide +kernel
private theorem ug7_19 : pluckerChunk 314 103 101 49 417 6 52 cML_ug7 rIL_ug7 2747 26 0 120212940 9202998326 = (120212940, 9202998326) := by decide +kernel
private theorem ug7 : pluckerUGFast 314 103 101 49 417 6 = (120212940, 9202998326) := by
  apply pluckerUGFast_of_chunk cMF_ug7 root_ug7 cm_ug7 rl_ug7
  rw [show 103 + 417 = 26 + 494 by decide, pluckerChunk_add, Nat.zero_add, ug7_0]
  rw [show 494 = 26 + 468 by decide, pluckerChunk_add, Nat.zero_add, ug7_1]
  rw [show 468 = 26 + 442 by decide, pluckerChunk_add, Nat.zero_add, ug7_2]
  rw [show 442 = 26 + 416 by decide, pluckerChunk_add, Nat.zero_add, ug7_3]
  rw [show 416 = 26 + 390 by decide, pluckerChunk_add, Nat.zero_add, ug7_4]
  rw [show 390 = 26 + 364 by decide, pluckerChunk_add, Nat.zero_add, ug7_5]
  rw [show 364 = 26 + 338 by decide, pluckerChunk_add, Nat.zero_add, ug7_6]
  rw [show 338 = 26 + 312 by decide, pluckerChunk_add, Nat.zero_add, ug7_7]
  rw [show 312 = 26 + 286 by decide, pluckerChunk_add, Nat.zero_add, ug7_8]
  rw [show 286 = 26 + 260 by decide, pluckerChunk_add, Nat.zero_add, ug7_9]
  rw [show 260 = 26 + 234 by decide, pluckerChunk_add, Nat.zero_add, ug7_10]
  rw [show 234 = 26 + 208 by decide, pluckerChunk_add, Nat.zero_add, ug7_11]
  rw [show 208 = 26 + 182 by decide, pluckerChunk_add, Nat.zero_add, ug7_12]
  rw [show 182 = 26 + 156 by decide, pluckerChunk_add, Nat.zero_add, ug7_13]
  rw [show 156 = 26 + 130 by decide, pluckerChunk_add, Nat.zero_add, ug7_14]
  rw [show 130 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, ug7_15]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, ug7_16]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, ug7_17]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, ug7_18]
  exact ug7_19
private theorem row7 : rowCheck 3406 3510 1 ⟨231,314,103,101,49,6,20939⟩ = true :=
  rowCheck_of_vals stats7 rank7 ug7 (by decide +kernel)

private theorem stats8 : triStatsFast 454 147 147 69 = (2109695, 553865445, 200909205) := by decide +kernel
private theorem rank8_0 : triRankChunk 334 147 147 69 70 385 0 = 1290582 := by decide +kernel
private theorem rank8_1 : triRankChunk 334 147 147 69 70 315 1290582 = 10058856 := by decide +kernel
private theorem rank8_2 : triRankChunk 334 147 147 69 70 245 10058856 = 34746070 := by decide +kernel
private theorem rank8_3 : triRankChunk 334 147 147 69 70 175 34746070 = 83113775 := by decide +kernel
private theorem rank8_4 : triRankChunk 334 147 147 69 70 105 83113775 = 155507600 := by decide +kernel
private theorem rank8_5 : triRankChunk 334 147 147 69 70 35 155507600 = 201295615 := by decide +kernel
private theorem rank8_6 : triRankChunk 334 147 147 69 35 0 201295615 = 203692660 := by decide +kernel
private theorem rank8 : triRankFastB 334 454 147 147 69 = 203692660 := by
  apply triRankFastB_of_chunk
  rw [show 454 + 1 = 70 + 385 by decide, triRankChunk_add, Nat.zero_add, rank8_0]
  rw [show 385 = 70 + 315 by decide, triRankChunk_add, Nat.zero_add, rank8_1]
  rw [show 315 = 70 + 245 by decide, triRankChunk_add, Nat.zero_add, rank8_2]
  rw [show 245 = 70 + 175 by decide, triRankChunk_add, Nat.zero_add, rank8_3]
  rw [show 175 = 70 + 105 by decide, triRankChunk_add, Nat.zero_add, rank8_4]
  rw [show 105 = 70 + 35 by decide, triRankChunk_add, Nat.zero_add, rank8_5]
  exact rank8_6
private def cML_ug8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2080, 2145, 2211, 2278, 2346, 2415, 2485, 2555, 2625, 2695, 2765, 2835, 2905, 2975, 3045, 3115, 3184, 3252, 3319, 3385, 3450, 3514, 3577, 3639, 3700, 3760, 3819, 3877, 3934, 3990, 4045, 4099, 4152, 4204, 4255, 4305, 4354, 4402, 4449, 4495, 4540, 4584, 4627, 4669, 4710, 4750, 4789, 4827, 4864, 4900, 4935, 4969, 5002, 5034, 5065, 5095, 5124, 5152, 5179, 5205, 5230, 5254, 5277, 5299, 5320, 5340, 5359, 5377, 5394, 5410, 5425, 5439, 5452, 5464, 5475, 5485, 5494, 5502, 5509, 5515, 5520, 5524, 5527, 5529]
private def rIL_ug8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352, 377, 403, 429, 456, 483, 511, 539, 568, 597, 627, 657, 688, 719, 751, 783, 816, 849, 883, 917, 952, 987, 1023, 1059, 1096, 1133, 1171, 1209, 1248, 1287, 1327, 1367, 1408, 1449, 1491, 1533, 1576, 1619, 1663, 1707, 1752, 1797, 1843, 1889, 1936, 1983, 2031, 2079, 2128, 2177, 2227, 2277, 2328, 2379, 2431, 2483, 2536, 2589, 2643, 2697, 2752, 2807, 2863, 2919, 2976, 3033, 3091, 3149, 3208, 3267, 3327, 3387, 3448, 3509, 3571, 3633, 3696, 3759, 3823, 3887, 3952, 4017, 4083, 4149, 4216, 4283, 4351, 4419, 4488, 4557, 4627, 4697, 4768, 4839, 4911, 4983, 5056, 5129, 5203, 5277, 5352, 5427, 5503]
private theorem cMF_ug8 : cFastB 147 147 69 601 147 147 = 5530 := by decide +kernel
private theorem root_ug8 : Nat.sqrt 5530 = 74 := by decide +kernel
private theorem cm_ug8 : buildCMid 147 147 69 601 (nmin (454 + 1) 147) 0 = cML_ug8 := by decide +kernel
private theorem rl_ug8 : buildRInf 13 5530 200 1 = rIL_ug8 := by decide +kernel
private theorem ug8_0 : pluckerChunk 454 147 147 69 601 13 74 cML_ug8 rIL_ug8 5530 26 722 0 0 = (743246, 11758368) := by decide +kernel
private theorem ug8_1 : pluckerChunk 454 147 147 69 601 13 74 cML_ug8 rIL_ug8 5530 26 696 743246 11758368 = (5330322, 95925561) := by decide +kernel
private theorem ug8_2 : pluckerChunk 454 147 147 69 601 13 74 cML_ug8 rIL_ug8 5530 26 670 5330322 95925561 = (16997409, 343236369) := by decide +kernel
private theorem ug8_3 : pluckerChunk 454 147 147 69 601 13 74 cML_ug8 rIL_ug8 5530 26 644 16997409 343236369 = (38561793, 864096789) := by decide +kernel
private theorem ug8_4 : pluckerChunk 454 147 147 69 601 13 74 cML_ug8 rIL_ug8 5530 26 618 38561793 864096789 = (72421866, 1784513114) := by decide +kernel
private theorem ug8_5 : pluckerChunk 454 147 147 69 601 13 74 cML_ug8 rIL_ug8 5530 26 592 72421866 1784513114 = (119533957, 3240517820) := by decide +kernel
private theorem ug8_6 : pluckerChunk 454 147 147 69 601 13 74 cML_ug8 rIL_ug8 5530 26 566 119533957 3240517820 = (168229600, 5346717220) := by decide +kernel
private theorem ug8_7 : pluckerChunk 454 147 147 69 601 13 74 cML_ug8 rIL_ug8 5530 26 540 168229600 5346717220 = (214205655, 8189909995) := by decide +kernel
private theorem ug8_8 : pluckerChunk 454 147 147 69 601 13 74 cML_ug8 rIL_ug8 5530 26 514 214205655 8189909995 = (256942569, 11783110428) := by decide +kernel
private theorem ug8_9 : pluckerChunk 454 147 147 69 601 13 74 cML_ug8 rIL_ug8 5530 26 488 256942569 11783110428 = (296105215, 16042261022) := by decide +kernel
private theorem ug8_10 : pluckerChunk 454 147 147 69 601 13 74 cML_ug8 rIL_ug8 5530 26 462 296105215 16042261022 = (331543709, 20812148781) := by decide +kernel
private theorem ug8_11 : pluckerChunk 454 147 147 69 601 13 74 cML_ug8 rIL_ug8 5530 26 436 331543709 20812148781 = (363243923, 25901489128) := by decide +kernel
private theorem ug8_12 : pluckerChunk 454 147 147 69 601 13 74 cML_ug8 rIL_ug8 5530 26 410 363243923 25901489128 = (391205857, 31115891503) := by decide +kernel
private theorem ug8_13 : pluckerChunk 454 147 147 69 601 13 74 cML_ug8 rIL_ug8 5530 26 384 391205857 31115891503 = (415429511, 36260965346) := by decide +kernel
private theorem ug8_14 : pluckerChunk 454 147 147 69 601 13 74 cML_ug8 rIL_ug8 5530 26 358 415429511 36260965346 = (435914885, 41142320097) := by decide +kernel
private theorem ug8_15 : pluckerChunk 454 147 147 69 601 13 74 cML_ug8 rIL_ug8 5530 26 332 435914885 41142320097 = (452661979, 45565565196) := by decide +kernel
private theorem ug8_16 : pluckerChunk 454 147 147 69 601 13 74 cML_ug8 rIL_ug8 5530 26 306 452661979 45565565196 = (465670793, 49336310083) := by decide +kernel
private theorem ug8_17 : pluckerChunk 454 147 147 69 601 13 74 cML_ug8 rIL_ug8 5530 26 280 465670793 49336310083 = (474973177, 52270621568) := by decide +kernel
private theorem ug8_18 : pluckerChunk 454 147 147 69 601 13 74 cML_ug8 rIL_ug8 5530 26 254 474973177 52270621568 = (480865466, 54279832496) := by decide +kernel
private theorem ug8_19 : pluckerChunk 454 147 147 69 601 13 74 cML_ug8 rIL_ug8 5530 26 228 480865466 54279832496 = (483935455, 55406749704) := by decide +kernel
private theorem ug8_20 : pluckerChunk 454 147 147 69 601 13 74 cML_ug8 rIL_ug8 5530 26 202 483935455 55406749704 = (485000428, 55827176520) := by decide +kernel
private theorem ug8_21 : pluckerChunk 454 147 147 69 601 13 74 cML_ug8 rIL_ug8 5530 26 176 485000428 55827176520 = (485103878, 55870963620) := by decide +kernel
private theorem ug8_22 : pluckerChunk 454 147 147 69 601 13 74 cML_ug8 rIL_ug8 5530 26 150 485103878 55870963620 = (485103878, 55870963620) := by decide +kernel
private theorem ug8_23 : pluckerChunk 454 147 147 69 601 13 74 cML_ug8 rIL_ug8 5530 26 124 485103878 55870963620 = (485103878, 55870963620) := by decide +kernel
private theorem ug8_24 : pluckerChunk 454 147 147 69 601 13 74 cML_ug8 rIL_ug8 5530 26 98 485103878 55870963620 = (485103878, 55870963620) := by decide +kernel
private theorem ug8_25 : pluckerChunk 454 147 147 69 601 13 74 cML_ug8 rIL_ug8 5530 26 72 485103878 55870963620 = (485103878, 55870963620) := by decide +kernel
private theorem ug8_26 : pluckerChunk 454 147 147 69 601 13 74 cML_ug8 rIL_ug8 5530 26 46 485103878 55870963620 = (485103878, 55870963620) := by decide +kernel
private theorem ug8_27 : pluckerChunk 454 147 147 69 601 13 74 cML_ug8 rIL_ug8 5530 26 20 485103878 55870963620 = (485103878, 55870963620) := by decide +kernel
private theorem ug8_28 : pluckerChunk 454 147 147 69 601 13 74 cML_ug8 rIL_ug8 5530 20 0 485103878 55870963620 = (485103878, 55870963620) := by decide +kernel
private theorem ug8 : pluckerUGFast 454 147 147 69 601 13 = (485103878, 55870963620) := by
  apply pluckerUGFast_of_chunk cMF_ug8 root_ug8 cm_ug8 rl_ug8
  rw [show 147 + 601 = 26 + 722 by decide, pluckerChunk_add, Nat.zero_add, ug8_0]
  rw [show 722 = 26 + 696 by decide, pluckerChunk_add, Nat.zero_add, ug8_1]
  rw [show 696 = 26 + 670 by decide, pluckerChunk_add, Nat.zero_add, ug8_2]
  rw [show 670 = 26 + 644 by decide, pluckerChunk_add, Nat.zero_add, ug8_3]
  rw [show 644 = 26 + 618 by decide, pluckerChunk_add, Nat.zero_add, ug8_4]
  rw [show 618 = 26 + 592 by decide, pluckerChunk_add, Nat.zero_add, ug8_5]
  rw [show 592 = 26 + 566 by decide, pluckerChunk_add, Nat.zero_add, ug8_6]
  rw [show 566 = 26 + 540 by decide, pluckerChunk_add, Nat.zero_add, ug8_7]
  rw [show 540 = 26 + 514 by decide, pluckerChunk_add, Nat.zero_add, ug8_8]
  rw [show 514 = 26 + 488 by decide, pluckerChunk_add, Nat.zero_add, ug8_9]
  rw [show 488 = 26 + 462 by decide, pluckerChunk_add, Nat.zero_add, ug8_10]
  rw [show 462 = 26 + 436 by decide, pluckerChunk_add, Nat.zero_add, ug8_11]
  rw [show 436 = 26 + 410 by decide, pluckerChunk_add, Nat.zero_add, ug8_12]
  rw [show 410 = 26 + 384 by decide, pluckerChunk_add, Nat.zero_add, ug8_13]
  rw [show 384 = 26 + 358 by decide, pluckerChunk_add, Nat.zero_add, ug8_14]
  rw [show 358 = 26 + 332 by decide, pluckerChunk_add, Nat.zero_add, ug8_15]
  rw [show 332 = 26 + 306 by decide, pluckerChunk_add, Nat.zero_add, ug8_16]
  rw [show 306 = 26 + 280 by decide, pluckerChunk_add, Nat.zero_add, ug8_17]
  rw [show 280 = 26 + 254 by decide, pluckerChunk_add, Nat.zero_add, ug8_18]
  rw [show 254 = 26 + 228 by decide, pluckerChunk_add, Nat.zero_add, ug8_19]
  rw [show 228 = 26 + 202 by decide, pluckerChunk_add, Nat.zero_add, ug8_20]
  rw [show 202 = 26 + 176 by decide, pluckerChunk_add, Nat.zero_add, ug8_21]
  rw [show 176 = 26 + 150 by decide, pluckerChunk_add, Nat.zero_add, ug8_22]
  rw [show 150 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, ug8_23]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, ug8_24]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, ug8_25]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, ug8_26]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, ug8_27]
  exact ug8_28
private theorem row8 : rowCheck 3406 3510 1 ⟨334,454,147,147,69,13,1320768⟩ = true :=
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
private theorem row9 : rowCheck 3406 3510 1 ⟨254,346,113,113,53,4,1687⟩ = true :=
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
private theorem row10 : rowCheck 3406 3510 2 ⟨47,64,20,20,9,2,72⟩ = true :=
  rowCheck_of_vals stats10 rank10 ug10 (by decide +kernel)

private theorem stats11 : triStatsFast 76 24 24 11 = (10920, 478114, 167778) := by decide +kernel
private theorem rank11_0 : triRankChunk 56 24 24 11 70 7 0 = 176102 := by decide +kernel
private theorem rank11_1 : triRankChunk 56 24 24 11 7 0 176102 = 180428 := by decide +kernel
private theorem rank11 : triRankFastB 56 76 24 24 11 = 180428 := by
  apply triRankFastB_of_chunk
  rw [show 76 + 1 = 70 + 7 by decide, triRankChunk_add, Nat.zero_add, rank11_0]
  exact rank11_1
private def cML_ug11 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 113, 123, 132, 140, 147, 153, 158, 162, 165, 167]
private def rIL_ug11 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166]
private theorem cMF_ug11 : cFastB 24 24 11 100 24 24 = 168 := by decide +kernel
private theorem root_ug11 : Nat.sqrt 168 = 12 := by decide +kernel
private theorem cm_ug11 : buildCMid 24 24 11 100 (nmin (76 + 1) 24) 0 = cML_ug11 := by decide +kernel
private theorem rl_ug11 : buildRInf 1 168 200 1 = rIL_ug11 := by decide +kernel
private theorem ug11_0 : pluckerChunk 76 24 24 11 100 1 12 cML_ug11 rIL_ug11 168 26 98 0 0 = (109548, 425862) := by decide +kernel
private theorem ug11_1 : pluckerChunk 76 24 24 11 100 1 12 cML_ug11 rIL_ug11 168 26 72 109548 425862 = (327621, 3521749) := by decide +kernel
private theorem ug11_2 : pluckerChunk 76 24 24 11 100 1 12 cML_ug11 rIL_ug11 168 26 46 327621 3521749 = (435604, 7611450) := by decide +kernel
private theorem ug11_3 : pluckerChunk 76 24 24 11 100 1 12 cML_ug11 rIL_ug11 168 26 20 435604 7611450 = (450014, 8451537) := by decide +kernel
private theorem ug11_4 : pluckerChunk 76 24 24 11 100 1 12 cML_ug11 rIL_ug11 168 20 0 450014 8451537 = (450014, 8451537) := by decide +kernel
private theorem ug11 : pluckerUGFast 76 24 24 11 100 1 = (450014, 8451537) := by
  apply pluckerUGFast_of_chunk cMF_ug11 root_ug11 cm_ug11 rl_ug11
  rw [show 24 + 100 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, ug11_0]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, ug11_1]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, ug11_2]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, ug11_3]
  exact ug11_4
private theorem row11 : rowCheck 3406 3510 2 ⟨56,76,24,24,11,1,56⟩ = true :=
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
private theorem rl_ug12 : buildRInf 47 1014 200 1 = rIL_ug12 := by decide +kernel
private theorem ug12_0 : pluckerChunk 203 63 63 25 266 47 31 cML_ug12 rIL_ug12 1014 26 303 0 0 = (250481, 12482252) := by decide +kernel
private theorem ug12_1 : pluckerChunk 203 63 63 25 266 47 31 cML_ug12 rIL_ug12 1014 26 277 250481 12482252 = (1695717, 88267344) := by decide +kernel
private theorem ug12_2 : pluckerChunk 203 63 63 25 266 47 31 cML_ug12 rIL_ug12 1014 26 251 1695717 88267344 = (4511242, 255779588) := by decide +kernel
private theorem ug12_3 : pluckerChunk 203 63 63 25 266 47 31 cML_ug12 rIL_ug12 1014 26 225 4511242 255779588 = (6871054, 451555935) := by decide +kernel
private theorem ug12_4 : pluckerChunk 203 63 63 25 266 47 31 cML_ug12 rIL_ug12 1014 26 199 6871054 451555935 = (8545402, 633977902) := by decide +kernel
private theorem ug12_5 : pluckerChunk 203 63 63 25 266 47 31 cML_ug12 rIL_ug12 1014 26 173 8545402 633977902 = (9534286, 767401109) := by decide +kernel
private theorem ug12_6 : pluckerChunk 203 63 63 25 266 47 31 cML_ug12 rIL_ug12 1014 26 147 9534286 767401109 = (9866267, 820743493) := by decide +kernel
private theorem ug12_7 : pluckerChunk 203 63 63 25 266 47 31 cML_ug12 rIL_ug12 1014 26 121 9866267 820743493 = (9876862, 822717455) := by decide +kernel
private theorem ug12_8 : pluckerChunk 203 63 63 25 266 47 31 cML_ug12 rIL_ug12 1014 26 95 9876862 822717455 = (9876862, 822717455) := by decide +kernel
private theorem ug12_9 : pluckerChunk 203 63 63 25 266 47 31 cML_ug12 rIL_ug12 1014 26 69 9876862 822717455 = (9876862, 822717455) := by decide +kernel
private theorem ug12_10 : pluckerChunk 203 63 63 25 266 47 31 cML_ug12 rIL_ug12 1014 26 43 9876862 822717455 = (9876862, 822717455) := by decide +kernel
private theorem ug12_11 : pluckerChunk 203 63 63 25 266 47 31 cML_ug12 rIL_ug12 1014 26 17 9876862 822717455 = (9876862, 822717455) := by decide +kernel
private theorem ug12_12 : pluckerChunk 203 63 63 25 266 47 31 cML_ug12 rIL_ug12 1014 17 0 9876862 822717455 = (9876862, 822717455) := by decide +kernel
private theorem ug12 : pluckerUGFast 203 63 63 25 266 47 = (9876862, 822717455) := by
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
private theorem row12 : skewCheck 3406 3510 25000 12 ⟨149,203,63,63,25,47,143⟩ = true :=
  skewCheck_of_vals stats12 rank12 skew12 ug12 (by decide +kernel)

private theorem stats13 : triStatsFast 115 34 34 13 = (30492, 2003771, 654115) := by decide +kernel
private theorem rank13_0 : triRankChunk 84 34 34 13 70 46 0 = 269853 := by decide +kernel
private theorem rank13_1 : triRankChunk 84 34 34 13 46 0 269853 = 751950 := by decide +kernel
private theorem rank13 : triRankFastB 84 115 34 34 13 = 751950 := by
  apply triRankFastB_of_chunk
  rw [show 115 + 1 = 70 + 46 by decide, triRankChunk_add, Nat.zero_add, rank13_0]
  exact rank13_1
private def cML_ug13 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 217, 230, 242, 253, 263, 272, 280, 287, 293, 298, 302, 305, 307]
private def rIL_ug13 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295]
private theorem cMF_ug13 : cFastB 34 34 13 149 34 34 = 308 := by decide +kernel
private theorem root_ug13 : Nat.sqrt 308 = 17 := by decide +kernel
private theorem cm_ug13 : buildCMid 34 34 13 149 (nmin (115 + 1) 34) 0 = cML_ug13 := by decide +kernel
private theorem rl_ug13 : buildRInf 12 308 200 1 = rIL_ug13 := by decide +kernel
private theorem ug13_0 : pluckerChunk 115 34 34 13 149 12 17 cML_ug13 rIL_ug13 308 26 157 0 0 = (158844, 2357928) := by decide +kernel
private theorem ug13_1 : pluckerChunk 115 34 34 13 149 12 17 cML_ug13 rIL_ug13 308 26 131 158844 2357928 = (734289, 15328958) := by decide +kernel
private theorem ug13_2 : pluckerChunk 115 34 34 13 149 12 17 cML_ug13 rIL_ug13 308 26 105 734289 15328958 = (1149249, 34577382) := by decide +kernel
private theorem ug13_3 : pluckerChunk 115 34 34 13 149 12 17 cML_ug13 rIL_ug13 308 26 79 1149249 34577382 = (1356001, 49377705) := by decide +kernel
private theorem ug13_4 : pluckerChunk 115 34 34 13 149 12 17 cML_ug13 rIL_ug13 308 26 53 1356001 49377705 = (1385306, 52116634) := by decide +kernel
private theorem ug13_5 : pluckerChunk 115 34 34 13 149 12 17 cML_ug13 rIL_ug13 308 26 27 1385306 52116634 = (1385306, 52116634) := by decide +kernel
private theorem ug13_6 : pluckerChunk 115 34 34 13 149 12 17 cML_ug13 rIL_ug13 308 26 1 1385306 52116634 = (1385306, 52116634) := by decide +kernel
private theorem ug13_7 : pluckerChunk 115 34 34 13 149 12 17 cML_ug13 rIL_ug13 308 1 0 1385306 52116634 = (1385306, 52116634) := by decide +kernel
private theorem ug13 : pluckerUGFast 115 34 34 13 149 12 = (1385306, 52116634) := by
  apply pluckerUGFast_of_chunk cMF_ug13 root_ug13 cm_ug13 rl_ug13
  rw [show 34 + 149 = 26 + 157 by decide, pluckerChunk_add, Nat.zero_add, ug13_0]
  rw [show 157 = 26 + 131 by decide, pluckerChunk_add, Nat.zero_add, ug13_1]
  rw [show 131 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, ug13_2]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, ug13_3]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, ug13_4]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, ug13_5]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, ug13_6]
  exact ug13_7
private def cML_skew13 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 217, 230, 242, 253, 263, 272, 280, 287, 293, 298, 302, 305, 307]
private def rIL_skew13 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303]
private theorem cMF_skew13 : cFastB 34 34 13 149 34 34 = 308 := by decide +kernel
private theorem root_skew13 : Nat.sqrt 308 = 17 := by decide +kernel
private theorem cm_skew13 : buildCMid 34 34 13 149 (nmin (115 + 1) 34) 0 = cML_skew13 := by decide +kernel
private theorem rl_skew13 : buildRInf 13 308 200 1 = rIL_skew13 := by decide +kernel
private theorem skew13_0 : pluckerChunk 115 34 34 13 149 13 17 cML_skew13 rIL_skew13 308 26 157 0 0 = (157115, 2489430) := by decide +kernel
private theorem skew13_1 : pluckerChunk 115 34 34 13 149 13 17 cML_skew13 rIL_skew13 308 26 131 157115 2489430 = (724528, 15882424) := by decide +kernel
private theorem skew13_2 : pluckerChunk 115 34 34 13 149 13 17 cML_skew13 rIL_skew13 308 26 105 724528 15882424 = (1130544, 35167144) := by decide +kernel
private theorem skew13_3 : pluckerChunk 115 34 34 13 149 13 17 cML_skew13 rIL_skew13 308 26 79 1130544 35167144 = (1328353, 49538727) := by decide +kernel
private theorem skew13_4 : pluckerChunk 115 34 34 13 149 13 17 cML_skew13 rIL_skew13 308 26 53 1328353 49538727 = (1353263, 51890721) := by decide +kernel
private theorem skew13_5 : pluckerChunk 115 34 34 13 149 13 17 cML_skew13 rIL_skew13 308 26 27 1353263 51890721 = (1353263, 51890721) := by decide +kernel
private theorem skew13_6 : pluckerChunk 115 34 34 13 149 13 17 cML_skew13 rIL_skew13 308 26 1 1353263 51890721 = (1353263, 51890721) := by decide +kernel
private theorem skew13_7 : pluckerChunk 115 34 34 13 149 13 17 cML_skew13 rIL_skew13 308 1 0 1353263 51890721 = (1353263, 51890721) := by decide +kernel
private theorem skew13 : pluckerUGFast 115 34 34 13 149 13 = (1353263, 51890721) := by
  apply pluckerUGFast_of_chunk cMF_skew13 root_skew13 cm_skew13 rl_skew13
  rw [show 34 + 149 = 26 + 157 by decide, pluckerChunk_add, Nat.zero_add, skew13_0]
  rw [show 157 = 26 + 131 by decide, pluckerChunk_add, Nat.zero_add, skew13_1]
  rw [show 131 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, skew13_2]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, skew13_3]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, skew13_4]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, skew13_5]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, skew13_6]
  exact skew13_7
private theorem row13 : skewCheck 3406 3510 25000 13 ⟨84,115,34,34,13,12,111⟩ = true :=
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
private theorem rl_ug14 : buildRInf 34 936 200 1 = rIL_ug14 := by decide +kernel
private theorem ug14_0 : pluckerChunk 205 61 61 23 266 34 30 cML_ug14 rIL_ug14 936 26 301 0 0 = (276416, 10180764) := by decide +kernel
private theorem ug14_1 : pluckerChunk 205 61 61 23 266 34 30 cML_ug14 rIL_ug14 936 26 275 276416 10180764 = (1885008, 73622851) := by decide +kernel
private theorem ug14_2 : pluckerChunk 205 61 61 23 266 34 30 cML_ug14 rIL_ug14 936 26 249 1885008 73622851 = (4877245, 216257805) := by decide +kernel
private theorem ug14_3 : pluckerChunk 205 61 61 23 266 34 30 cML_ug14 rIL_ug14 936 26 223 4877245 216257805 = (7397191, 397479417) := by decide +kernel
private theorem ug14_4 : pluckerChunk 205 61 61 23 266 34 30 cML_ug14 rIL_ug14 936 26 197 7397191 397479417 = (9284401, 582241917) := by decide +kernel
private theorem ug14_5 : pluckerChunk 205 61 61 23 266 34 30 cML_ug14 rIL_ug14 936 26 171 9284401 582241917 = (10538875, 737643033) := by decide +kernel
private theorem ug14_6 : pluckerChunk 205 61 61 23 266 34 30 cML_ug14 rIL_ug14 936 26 145 10538875 737643033 = (11161528, 830908501) := by decide +kernel
private theorem ug14_7 : pluckerChunk 205 61 61 23 266 34 30 cML_ug14 rIL_ug14 936 26 119 11161528 830908501 = (11266714, 849277511) := by decide +kernel
private theorem ug14_8 : pluckerChunk 205 61 61 23 266 34 30 cML_ug14 rIL_ug14 936 26 93 11266714 849277511 = (11266714, 849277511) := by decide +kernel
private theorem ug14_9 : pluckerChunk 205 61 61 23 266 34 30 cML_ug14 rIL_ug14 936 26 67 11266714 849277511 = (11266714, 849277511) := by decide +kernel
private theorem ug14_10 : pluckerChunk 205 61 61 23 266 34 30 cML_ug14 rIL_ug14 936 26 41 11266714 849277511 = (11266714, 849277511) := by decide +kernel
private theorem ug14_11 : pluckerChunk 205 61 61 23 266 34 30 cML_ug14 rIL_ug14 936 26 15 11266714 849277511 = (11266714, 849277511) := by decide +kernel
private theorem ug14_12 : pluckerChunk 205 61 61 23 266 34 30 cML_ug14 rIL_ug14 936 15 0 11266714 849277511 = (11266714, 849277511) := by decide +kernel
private theorem ug14 : pluckerUGFast 205 61 61 23 266 34 = (11266714, 849277511) := by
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
private theorem row14 : skewCheck 3406 3510 25000 23 ⟨150,205,61,61,23,34,174⟩ = true :=
  skewCheck_of_vals stats14 rank14 skew14 ug14 (by decide +kernel)

theorem win19_skewI : skewCheck win19.lo win19.hi 25000 win19.mI win19.skI = true := row12
theorem win19_skewT : skewCheck win19.lo win19.hi 25000 win19.mT win19.skT = true := row13
theorem win19_skewU : skewCheck win19.lo win19.hi 25000 win19.mU win19.skU = true := row14
theorem win19_ok : windowCheck win19 = true :=
  windowCheck_of_rows (W := win19) (by decide) (by decide) (by decide) row0 row0 row0 row0 row0 row0 row6 row7 row8 row9 row10 row11
end Koala7000.MiddleBanks
