import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

private theorem stats0 : triStatsFast 246 79 79 37 = (339055, 48176039, 17320723) := by decide +kernel
private theorem rank0_0 : triRankChunk 181 79 79 37 70 177 0 = 681060 := by decide +kernel
private theorem rank0_1 : triRankChunk 181 79 79 37 70 107 681060 = 5649134 := by decide +kernel
private theorem rank0_2 : triRankChunk 181 79 79 37 70 37 5649134 = 16405245 := by decide +kernel
private theorem rank0_3 : triRankChunk 181 79 79 37 37 0 16405245 = 17812651 := by decide +kernel
private theorem rank0 : triRankFastB 181 246 79 79 37 = 17812651 := by
  apply triRankFastB_of_chunk
  rw [show 246 + 1 = 70 + 177 by decide, triRankChunk_add, Nat.zero_add, rank0_0]
  rw [show 177 = 70 + 107 by decide, triRankChunk_add, Nat.zero_add, rank0_1]
  rw [show 107 = 70 + 37 by decide, triRankChunk_add, Nat.zero_add, rank0_2]
  exact rank0_3
private def cML_ug0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 779, 817, 855, 893, 931, 968, 1004, 1039, 1073, 1106, 1138, 1169, 1199, 1228, 1256, 1283, 1309, 1334, 1358, 1381, 1403, 1424, 1444, 1463, 1481, 1498, 1514, 1529, 1543, 1556, 1568, 1579, 1589, 1598, 1606, 1613, 1619, 1624, 1628, 1631, 1633]
private def rIL_ug0 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138, 1172, 1207, 1242, 1278, 1314, 1351, 1388, 1426, 1464, 1503, 1542, 1582, 1622]
private theorem cMF_ug0 : cFastB 79 79 37 325 79 79 = 1634 := by decide +kernel
private theorem root_ug0 : Nat.sqrt 1634 = 40 := by decide +kernel
private theorem cm_ug0 : buildCMid 79 79 37 325 (nmin (246 + 1) 79) 0 = cML_ug0 := by decide +kernel
private theorem rl_ug0 : buildRInf 3 1634 200 1 = rIL_ug0 := by decide +kernel
private theorem ug0_0 : pluckerChunk 246 79 79 37 325 3 40 cML_ug0 rIL_ug0 1634 26 378 0 0 = (400904, 2335612) := by decide +kernel
private theorem ug0_1 : pluckerChunk 246 79 79 37 325 3 40 cML_ug0 rIL_ug0 1634 26 352 400904 2335612 = (2805228, 22498215) := by decide +kernel
private theorem ug0_2 : pluckerChunk 246 79 79 37 325 3 40 cML_ug0 rIL_ug0 1634 26 326 2805228 22498215 = (8708503, 89280147) := by decide +kernel
private theorem ug0_3 : pluckerChunk 246 79 79 37 325 3 40 cML_ug0 rIL_ug0 1634 26 300 8708503 89280147 = (16737844, 238203418) := by decide +kernel
private theorem ug0_4 : pluckerChunk 246 79 79 37 325 3 40 cML_ug0 rIL_ug0 1634 26 274 16737844 238203418 = (24022314, 498942842) := by decide +kernel
private theorem ug0_5 : pluckerChunk 246 79 79 37 325 3 40 cML_ug0 rIL_ug0 1634 26 248 24022314 498942842 = (30294142, 870722934) := by decide +kernel
private theorem ug0_6 : pluckerChunk 246 79 79 37 325 3 40 cML_ug0 rIL_ug0 1634 26 222 30294142 870722934 = (35465828, 1310388511) := by decide +kernel
private theorem ug0_7 : pluckerChunk 246 79 79 37 325 3 40 cML_ug0 rIL_ug0 1634 26 196 35465828 1310388511 = (39532930, 1761061396) := by decide +kernel
private theorem ug0_8 : pluckerChunk 246 79 79 37 325 3 40 cML_ug0 rIL_ug0 1634 26 170 39532930 1761061396 = (42495448, 2165303221) := by decide +kernel
private theorem ug0_9 : pluckerChunk 246 79 79 37 325 3 40 cML_ug0 rIL_ug0 1634 26 144 42495448 2165303221 = (44357237, 2466356783) := by decide +kernel
private theorem ug0_10 : pluckerChunk 246 79 79 37 325 3 40 cML_ug0 rIL_ug0 1634 26 118 44357237 2466356783 = (45219137, 2627019336) := by decide +kernel
private theorem ug0_11 : pluckerChunk 246 79 79 37 325 3 40 cML_ug0 rIL_ug0 1634 26 92 45219137 2627019336 = (45405713, 2666355453) := by decide +kernel
private theorem ug0_12 : pluckerChunk 246 79 79 37 325 3 40 cML_ug0 rIL_ug0 1634 26 66 45405713 2666355453 = (45406689, 2666587236) := by decide +kernel
private theorem ug0_13 : pluckerChunk 246 79 79 37 325 3 40 cML_ug0 rIL_ug0 1634 26 40 45406689 2666587236 = (45406689, 2666587236) := by decide +kernel
private theorem ug0_14 : pluckerChunk 246 79 79 37 325 3 40 cML_ug0 rIL_ug0 1634 26 14 45406689 2666587236 = (45406689, 2666587236) := by decide +kernel
private theorem ug0_15 : pluckerChunk 246 79 79 37 325 3 40 cML_ug0 rIL_ug0 1634 14 0 45406689 2666587236 = (45406689, 2666587236) := by decide +kernel
private theorem ug0 : pluckerUGFast 246 79 79 37 325 3 = (45406689, 2666587236) := by
  apply pluckerUGFast_of_chunk cMF_ug0 root_ug0 cm_ug0 rl_ug0
  rw [show 79 + 325 = 26 + 378 by decide, pluckerChunk_add, Nat.zero_add, ug0_0]
  rw [show 378 = 26 + 352 by decide, pluckerChunk_add, Nat.zero_add, ug0_1]
  rw [show 352 = 26 + 326 by decide, pluckerChunk_add, Nat.zero_add, ug0_2]
  rw [show 326 = 26 + 300 by decide, pluckerChunk_add, Nat.zero_add, ug0_3]
  rw [show 300 = 26 + 274 by decide, pluckerChunk_add, Nat.zero_add, ug0_4]
  rw [show 274 = 26 + 248 by decide, pluckerChunk_add, Nat.zero_add, ug0_5]
  rw [show 248 = 26 + 222 by decide, pluckerChunk_add, Nat.zero_add, ug0_6]
  rw [show 222 = 26 + 196 by decide, pluckerChunk_add, Nat.zero_add, ug0_7]
  rw [show 196 = 26 + 170 by decide, pluckerChunk_add, Nat.zero_add, ug0_8]
  rw [show 170 = 26 + 144 by decide, pluckerChunk_add, Nat.zero_add, ug0_9]
  rw [show 144 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, ug0_10]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, ug0_11]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, ug0_12]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, ug0_13]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, ug0_14]
  exact ug0_15
private theorem row0 : rowCheck 3597 3638 1 ⟨181,246,79,79,37,3,213607⟩ = true :=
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
private theorem row6 : rowCheck 3597 3638 1 ⟨204,278,88,88,41,4,15533⟩ = true :=
  rowCheck_of_vals stats6 rank6 ug6 (by decide +kernel)

private theorem stats7 : triStatsFast 320 104 104 48 = (751317, 139087676, 50513120) := by decide +kernel
private theorem rank7_0 : triRankChunk 236 104 104 48 70 251 0 = 934284 := by decide +kernel
private theorem rank7_1 : triRankChunk 236 104 104 48 70 181 934284 = 7474338 := by decide +kernel
private theorem rank7_2 : triRankChunk 236 104 104 48 70 111 7474338 = 25258093 := by decide +kernel
private theorem rank7_3 : triRankChunk 236 104 104 48 70 41 25258093 = 48915118 := by decide +kernel
private theorem rank7_4 : triRankChunk 236 104 104 48 41 0 48915118 = 51457364 := by decide +kernel
private theorem rank7 : triRankFastB 236 320 104 104 48 = 51457364 := by
  apply triRankFastB_of_chunk
  rw [show 320 + 1 = 70 + 251 by decide, triRankChunk_add, Nat.zero_add, rank7_0]
  rw [show 251 = 70 + 181 by decide, triRankChunk_add, Nat.zero_add, rank7_1]
  rw [show 181 = 70 + 111 by decide, triRankChunk_add, Nat.zero_add, rank7_2]
  rw [show 111 = 70 + 41 by decide, triRankChunk_add, Nat.zero_add, rank7_3]
  exact rank7_4
private def cML_ug7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1274, 1323, 1372, 1421, 1470, 1519, 1568, 1617, 1665, 1712, 1758, 1803, 1847, 1890, 1932, 1973, 2013, 2052, 2090, 2127, 2163, 2198, 2232, 2265, 2297, 2328, 2358, 2387, 2415, 2442, 2468, 2493, 2517, 2540, 2562, 2583, 2603, 2622, 2640, 2657, 2673, 2688, 2702, 2715, 2727, 2738, 2748, 2757, 2765, 2772, 2778, 2783, 2787, 2790, 2792]
private def rIL_ug7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659, 1701, 1743, 1786, 1829, 1873, 1917, 1962, 2007, 2053, 2099, 2146, 2193, 2241, 2289, 2338, 2387, 2437, 2487, 2538, 2589, 2641, 2693, 2746]
private theorem cMF_ug7 : cFastB 104 104 48 424 104 104 = 2793 := by decide +kernel
private theorem root_ug7 : Nat.sqrt 2793 = 52 := by decide +kernel
private theorem cm_ug7 : buildCMid 104 104 48 424 (nmin (320 + 1) 104) 0 = cML_ug7 := by decide +kernel
private theorem rl_ug7 : buildRInf 6 2793 200 1 = rIL_ug7 := by decide +kernel
private theorem ug7_0 : pluckerChunk 320 104 104 48 424 6 52 cML_ug7 rIL_ug7 2793 26 502 0 0 = (523663, 4620293) := by decide +kernel
private theorem ug7_1 : pluckerChunk 320 104 104 48 424 6 52 cML_ug7 rIL_ug7 2793 26 476 523663 4620293 = (3710691, 40846515) := by decide +kernel
private theorem ug7_2 : pluckerChunk 320 104 104 48 424 6 52 cML_ug7 rIL_ug7 2793 26 450 3710691 40846515 = (11681189, 154438669) := by decide +kernel
private theorem ug7_3 : pluckerChunk 320 104 104 48 424 6 52 cML_ug7 rIL_ug7 2793 26 424 11681189 154438669 = (26127181, 404081949) := by decide +kernel
private theorem ug7_4 : pluckerChunk 320 104 104 48 424 6 52 cML_ug7 rIL_ug7 2793 26 398 26127181 404081949 = (43849302, 852040837) := by decide +kernel
private theorem ug7_5 : pluckerChunk 320 104 104 48 424 6 52 cML_ug7 rIL_ug7 2793 26 372 43849302 852040837 = (60307843, 1548271224) := by decide +kernel
private theorem ug7_6 : pluckerChunk 320 104 104 48 424 6 52 cML_ug7 rIL_ug7 2793 26 346 60307843 1548271224 = (75124600, 2504837654) := by decide +kernel
private theorem ug7_7 : pluckerChunk 320 104 104 48 424 6 52 cML_ug7 rIL_ug7 2793 26 320 75124600 2504837654 = (88095479, 3669702756) := by decide +kernel
private theorem ug7_8 : pluckerChunk 320 104 104 48 424 6 52 cML_ug7 rIL_ug7 2793 26 294 88095479 3669702756 = (99178616, 4952043920) := by decide +kernel
private theorem ug7_9 : pluckerChunk 320 104 104 48 424 6 52 cML_ug7 rIL_ug7 2793 26 268 99178616 4952043920 = (108373685, 6253728148) := by decide +kernel
private theorem ug7_10 : pluckerChunk 320 104 104 48 424 6 52 cML_ug7 rIL_ug7 2793 26 242 108373685 6253728148 = (115680686, 7476575904) := by decide +kernel
private theorem ug7_11 : pluckerChunk 320 104 104 48 424 6 52 cML_ug7 rIL_ug7 2793 26 216 115680686 7476575904 = (121099619, 8522407652) := by decide +kernel
private theorem ug7_12 : pluckerChunk 320 104 104 48 424 6 52 cML_ug7 rIL_ug7 2793 26 190 121099619 8522407652 = (124647344, 9296960608) := by decide +kernel
private theorem ug7_13 : pluckerChunk 320 104 104 48 424 6 52 cML_ug7 rIL_ug7 2793 26 164 124647344 9296960608 = (126514911, 9751634756) := by decide +kernel
private theorem ug7_14 : pluckerChunk 320 104 104 48 424 6 52 cML_ug7 rIL_ug7 2793 26 138 126514911 9751634756 = (127141511, 9920294918) := by decide +kernel
private theorem ug7_15 : pluckerChunk 320 104 104 48 424 6 52 cML_ug7 rIL_ug7 2793 26 112 127141511 9920294918 = (127190234, 9934671235) := by decide +kernel
private theorem ug7_16 : pluckerChunk 320 104 104 48 424 6 52 cML_ug7 rIL_ug7 2793 26 86 127190234 9934671235 = (127190234, 9934671235) := by decide +kernel
private theorem ug7_17 : pluckerChunk 320 104 104 48 424 6 52 cML_ug7 rIL_ug7 2793 26 60 127190234 9934671235 = (127190234, 9934671235) := by decide +kernel
private theorem ug7_18 : pluckerChunk 320 104 104 48 424 6 52 cML_ug7 rIL_ug7 2793 26 34 127190234 9934671235 = (127190234, 9934671235) := by decide +kernel
private theorem ug7_19 : pluckerChunk 320 104 104 48 424 6 52 cML_ug7 rIL_ug7 2793 26 8 127190234 9934671235 = (127190234, 9934671235) := by decide +kernel
private theorem ug7_20 : pluckerChunk 320 104 104 48 424 6 52 cML_ug7 rIL_ug7 2793 8 0 127190234 9934671235 = (127190234, 9934671235) := by decide +kernel
private theorem ug7 : pluckerUGFast 320 104 104 48 424 6 = (127190234, 9934671235) := by
  apply pluckerUGFast_of_chunk cMF_ug7 root_ug7 cm_ug7 rl_ug7
  rw [show 104 + 424 = 26 + 502 by decide, pluckerChunk_add, Nat.zero_add, ug7_0]
  rw [show 502 = 26 + 476 by decide, pluckerChunk_add, Nat.zero_add, ug7_1]
  rw [show 476 = 26 + 450 by decide, pluckerChunk_add, Nat.zero_add, ug7_2]
  rw [show 450 = 26 + 424 by decide, pluckerChunk_add, Nat.zero_add, ug7_3]
  rw [show 424 = 26 + 398 by decide, pluckerChunk_add, Nat.zero_add, ug7_4]
  rw [show 398 = 26 + 372 by decide, pluckerChunk_add, Nat.zero_add, ug7_5]
  rw [show 372 = 26 + 346 by decide, pluckerChunk_add, Nat.zero_add, ug7_6]
  rw [show 346 = 26 + 320 by decide, pluckerChunk_add, Nat.zero_add, ug7_7]
  rw [show 320 = 26 + 294 by decide, pluckerChunk_add, Nat.zero_add, ug7_8]
  rw [show 294 = 26 + 268 by decide, pluckerChunk_add, Nat.zero_add, ug7_9]
  rw [show 268 = 26 + 242 by decide, pluckerChunk_add, Nat.zero_add, ug7_10]
  rw [show 242 = 26 + 216 by decide, pluckerChunk_add, Nat.zero_add, ug7_11]
  rw [show 216 = 26 + 190 by decide, pluckerChunk_add, Nat.zero_add, ug7_12]
  rw [show 190 = 26 + 164 by decide, pluckerChunk_add, Nat.zero_add, ug7_13]
  rw [show 164 = 26 + 138 by decide, pluckerChunk_add, Nat.zero_add, ug7_14]
  rw [show 138 = 26 + 112 by decide, pluckerChunk_add, Nat.zero_add, ug7_15]
  rw [show 112 = 26 + 86 by decide, pluckerChunk_add, Nat.zero_add, ug7_16]
  rw [show 86 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, ug7_17]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, ug7_18]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, ug7_19]
  exact ug7_20
private theorem row7 : rowCheck 3597 3638 1 ⟨236,320,104,104,48,6,19351⟩ = true :=
  rowCheck_of_vals stats7 rank7 ug7 (by decide +kernel)

private theorem stats8 : triStatsFast 487 158 158 73 = (2602876, 733201213, 266189063) := by decide +kernel
private theorem rank8_0 : triRankChunk 358 158 158 73 70 418 0 = 1398933 := by decide +kernel
private theorem rank8_1 : triRankChunk 358 158 158 73 70 348 1398933 = 10724119 := by decide +kernel
private theorem rank8_2 : triRankChunk 358 158 158 73 70 278 10724119 = 37012709 := by decide +kernel
private theorem rank8_3 : triRankChunk 358 158 158 73 70 208 37012709 = 89019765 := by decide +kernel
private theorem rank8_4 : triRankChunk 358 158 158 73 70 138 89019765 = 171324925 := by decide +kernel
private theorem rank8_5 : triRankChunk 358 158 158 73 70 68 171324925 = 252091870 := by decide +kernel
private theorem rank8_6 : triRankChunk 358 158 158 73 68 0 252091870 = 268938105 := by decide +kernel
private theorem rank8 : triRankFastB 358 487 158 158 73 = 268938105 := by
  apply triRankFastB_of_chunk
  rw [show 487 + 1 = 70 + 418 by decide, triRankChunk_add, Nat.zero_add, rank8_0]
  rw [show 418 = 70 + 348 by decide, triRankChunk_add, Nat.zero_add, rank8_1]
  rw [show 348 = 70 + 278 by decide, triRankChunk_add, Nat.zero_add, rank8_2]
  rw [show 278 = 70 + 208 by decide, triRankChunk_add, Nat.zero_add, rank8_3]
  rw [show 208 = 70 + 138 by decide, triRankChunk_add, Nat.zero_add, rank8_4]
  rw [show 138 = 70 + 68 by decide, triRankChunk_add, Nat.zero_add, rank8_5]
  exact rank8_6
private def cML_ug8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2080, 2145, 2211, 2278, 2346, 2415, 2485, 2556, 2628, 2701, 2775, 2849, 2923, 2997, 3071, 3145, 3219, 3293, 3367, 3441, 3515, 3589, 3663, 3736, 3808, 3879, 3949, 4018, 4086, 4153, 4219, 4284, 4348, 4411, 4473, 4534, 4594, 4653, 4711, 4768, 4824, 4879, 4933, 4986, 5038, 5089, 5139, 5188, 5236, 5283, 5329, 5374, 5418, 5461, 5503, 5544, 5584, 5623, 5661, 5698, 5734, 5769, 5803, 5836, 5868, 5899, 5929, 5958, 5986, 6013, 6039, 6064, 6088, 6111, 6133, 6154, 6174, 6193, 6211, 6228, 6244, 6259, 6273, 6286, 6298, 6309, 6319, 6328, 6336, 6343, 6349, 6354, 6358, 6361, 6363]
private def rIL_ug8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526, 555, 585, 615, 646, 677, 709, 741, 774, 807, 841, 875, 910, 945, 981, 1017, 1054, 1091, 1129, 1167, 1206, 1245, 1285, 1325, 1366, 1407, 1449, 1491, 1534, 1577, 1621, 1665, 1710, 1755, 1801, 1847, 1894, 1941, 1989, 2037, 2086, 2135, 2185, 2235, 2286, 2337, 2389, 2441, 2494, 2547, 2601, 2655, 2710, 2765, 2821, 2877, 2934, 2991, 3049, 3107, 3166, 3225, 3285, 3345, 3406, 3467, 3529, 3591, 3654, 3717, 3781, 3845, 3910, 3975, 4041, 4107, 4174, 4241, 4309, 4377, 4446, 4515, 4585, 4655, 4726, 4797, 4869, 4941, 5014, 5087, 5161, 5235, 5310, 5385, 5461, 5537, 5614, 5691, 5769, 5847, 5926, 6005, 6085, 6165, 6246, 6327]
private theorem cMF_ug8 : cFastB 158 158 73 645 158 158 = 6364 := by decide +kernel
private theorem root_ug8 : Nat.sqrt 6364 = 79 := by decide +kernel
private theorem cm_ug8 : buildCMid 158 158 73 645 (nmin (487 + 1) 158) 0 = cML_ug8 := by decide +kernel
private theorem rl_ug8 : buildRInf 14 6364 200 1 = rIL_ug8 := by decide +kernel
private theorem ug8_0 : pluckerChunk 487 158 158 73 645 14 79 cML_ug8 rIL_ug8 6364 26 777 0 0 = (798574, 13431886) := by decide +kernel
private theorem ug8_1 : pluckerChunk 487 158 158 73 645 14 79 cML_ug8 rIL_ug8 6364 26 751 798574 13431886 = (5738418, 108997323) := by decide +kernel
private theorem ug8_2 : pluckerChunk 487 158 158 73 645 14 79 cML_ug8 rIL_ug8 6364 26 725 5738418 108997323 = (18336929, 388541330) := by decide +kernel
private theorem ug8_3 : pluckerChunk 487 158 158 73 645 14 79 cML_ug8 rIL_ug8 6364 26 699 18336929 388541330 = (41692609, 975598454) := by decide +kernel
private theorem ug8_4 : pluckerChunk 487 158 158 73 645 14 79 cML_ug8 rIL_ug8 6364 26 673 41692609 975598454 = (78485066, 2011321828) := by decide +kernel
private theorem ug8_5 : pluckerChunk 487 158 158 73 645 14 79 cML_ug8 rIL_ug8 6364 26 647 78485066 2011321828 = (130946213, 3650378061) := by decide +kernel
private theorem ug8_6 : pluckerChunk 487 158 158 73 645 14 79 cML_ug8 rIL_ug8 6364 26 621 130946213 3650378061 = (192193602, 6040095210) := by decide +kernel
private theorem ug8_7 : pluckerChunk 487 158 158 73 645 14 79 cML_ug8 rIL_ug8 6364 26 595 192193602 6040095210 = (250725170, 9293227178) := by decide +kernel
private theorem ug8_8 : pluckerChunk 487 158 158 73 645 14 79 cML_ug8 rIL_ug8 6364 26 569 250725170 9293227178 = (305834070, 13478525863) := by decide +kernel
private theorem ug8_9 : pluckerChunk 487 158 158 73 645 14 79 cML_ug8 rIL_ug8 6364 26 543 305834070 13478525863 = (357043766, 18561444785) := by decide +kernel
private theorem ug8_10 : pluckerChunk 487 158 158 73 645 14 79 cML_ug8 rIL_ug8 6364 26 517 357043766 18561444785 = (404059040, 24413732038) := by decide +kernel
private theorem ug8_11 : pluckerChunk 487 158 158 73 645 14 79 cML_ug8 rIL_ug8 6364 26 491 404059040 24413732038 = (446776546, 30838677760) := by decide +kernel
private theorem ug8_12 : pluckerChunk 487 158 158 73 645 14 79 cML_ug8 rIL_ug8 6364 26 465 446776546 30838677760 = (485191988, 37613535954) := by decide +kernel
private theorem ug8_13 : pluckerChunk 487 158 158 73 645 14 79 cML_ug8 rIL_ug8 6364 26 439 485191988 37613535954 = (519305366, 44514599292) := by decide +kernel
private theorem ug8_14 : pluckerChunk 487 158 158 73 645 14 79 cML_ug8 rIL_ug8 6364 26 413 519305366 44514599292 = (549116680, 51318160446) := by decide +kernel
private theorem ug8_15 : pluckerChunk 487 158 158 73 645 14 79 cML_ug8 rIL_ug8 6364 26 387 549116680 51318160446 = (574625930, 57800512088) := by decide +kernel
private theorem ug8_16 : pluckerChunk 487 158 158 73 645 14 79 cML_ug8 rIL_ug8 6364 26 361 574625930 57800512088 = (595833116, 63737946890) := by decide +kernel
private theorem ug8_17 : pluckerChunk 487 158 158 73 645 14 79 cML_ug8 rIL_ug8 6364 26 335 595833116 63737946890 = (612738238, 68906757524) := by decide +kernel
private theorem ug8_18 : pluckerChunk 487 158 158 73 645 14 79 cML_ug8 rIL_ug8 6364 26 309 612738238 68906757524 = (625353381, 73087406444) := by decide +kernel
private theorem ug8_19 : pluckerChunk 487 158 158 73 645 14 79 cML_ug8 rIL_ug8 6364 26 283 625353381 73087406444 = (633900894, 76138596072) := by decide +kernel
private theorem ug8_20 : pluckerChunk 487 158 158 73 645 14 79 cML_ug8 rIL_ug8 6364 26 257 633900894 76138596072 = (638928475, 78063359134) := by decide +kernel
private theorem ug8_21 : pluckerChunk 487 158 158 73 645 14 79 cML_ug8 rIL_ug8 6364 26 231 638928475 78063359134 = (641218256, 79001868348) := by decide +kernel
private theorem ug8_22 : pluckerChunk 487 158 158 73 645 14 79 cML_ug8 rIL_ug8 6364 26 205 641218256 79001868348 = (641780857, 79248784424) := by decide +kernel
private theorem ug8_23 : pluckerChunk 487 158 158 73 645 14 79 cML_ug8 rIL_ug8 6364 26 179 641780857 79248784424 = (641792162, 79254092644) := by decide +kernel
private theorem ug8_24 : pluckerChunk 487 158 158 73 645 14 79 cML_ug8 rIL_ug8 6364 26 153 641792162 79254092644 = (641792162, 79254092644) := by decide +kernel
private theorem ug8_25 : pluckerChunk 487 158 158 73 645 14 79 cML_ug8 rIL_ug8 6364 26 127 641792162 79254092644 = (641792162, 79254092644) := by decide +kernel
private theorem ug8_26 : pluckerChunk 487 158 158 73 645 14 79 cML_ug8 rIL_ug8 6364 26 101 641792162 79254092644 = (641792162, 79254092644) := by decide +kernel
private theorem ug8_27 : pluckerChunk 487 158 158 73 645 14 79 cML_ug8 rIL_ug8 6364 26 75 641792162 79254092644 = (641792162, 79254092644) := by decide +kernel
private theorem ug8_28 : pluckerChunk 487 158 158 73 645 14 79 cML_ug8 rIL_ug8 6364 26 49 641792162 79254092644 = (641792162, 79254092644) := by decide +kernel
private theorem ug8_29 : pluckerChunk 487 158 158 73 645 14 79 cML_ug8 rIL_ug8 6364 26 23 641792162 79254092644 = (641792162, 79254092644) := by decide +kernel
private theorem ug8_30 : pluckerChunk 487 158 158 73 645 14 79 cML_ug8 rIL_ug8 6364 23 0 641792162 79254092644 = (641792162, 79254092644) := by decide +kernel
private theorem ug8 : pluckerUGFast 487 158 158 73 645 14 = (641792162, 79254092644) := by
  apply pluckerUGFast_of_chunk cMF_ug8 root_ug8 cm_ug8 rl_ug8
  rw [show 158 + 645 = 26 + 777 by decide, pluckerChunk_add, Nat.zero_add, ug8_0]
  rw [show 777 = 26 + 751 by decide, pluckerChunk_add, Nat.zero_add, ug8_1]
  rw [show 751 = 26 + 725 by decide, pluckerChunk_add, Nat.zero_add, ug8_2]
  rw [show 725 = 26 + 699 by decide, pluckerChunk_add, Nat.zero_add, ug8_3]
  rw [show 699 = 26 + 673 by decide, pluckerChunk_add, Nat.zero_add, ug8_4]
  rw [show 673 = 26 + 647 by decide, pluckerChunk_add, Nat.zero_add, ug8_5]
  rw [show 647 = 26 + 621 by decide, pluckerChunk_add, Nat.zero_add, ug8_6]
  rw [show 621 = 26 + 595 by decide, pluckerChunk_add, Nat.zero_add, ug8_7]
  rw [show 595 = 26 + 569 by decide, pluckerChunk_add, Nat.zero_add, ug8_8]
  rw [show 569 = 26 + 543 by decide, pluckerChunk_add, Nat.zero_add, ug8_9]
  rw [show 543 = 26 + 517 by decide, pluckerChunk_add, Nat.zero_add, ug8_10]
  rw [show 517 = 26 + 491 by decide, pluckerChunk_add, Nat.zero_add, ug8_11]
  rw [show 491 = 26 + 465 by decide, pluckerChunk_add, Nat.zero_add, ug8_12]
  rw [show 465 = 26 + 439 by decide, pluckerChunk_add, Nat.zero_add, ug8_13]
  rw [show 439 = 26 + 413 by decide, pluckerChunk_add, Nat.zero_add, ug8_14]
  rw [show 413 = 26 + 387 by decide, pluckerChunk_add, Nat.zero_add, ug8_15]
  rw [show 387 = 26 + 361 by decide, pluckerChunk_add, Nat.zero_add, ug8_16]
  rw [show 361 = 26 + 335 by decide, pluckerChunk_add, Nat.zero_add, ug8_17]
  rw [show 335 = 26 + 309 by decide, pluckerChunk_add, Nat.zero_add, ug8_18]
  rw [show 309 = 26 + 283 by decide, pluckerChunk_add, Nat.zero_add, ug8_19]
  rw [show 283 = 26 + 257 by decide, pluckerChunk_add, Nat.zero_add, ug8_20]
  rw [show 257 = 26 + 231 by decide, pluckerChunk_add, Nat.zero_add, ug8_21]
  rw [show 231 = 26 + 205 by decide, pluckerChunk_add, Nat.zero_add, ug8_22]
  rw [show 205 = 26 + 179 by decide, pluckerChunk_add, Nat.zero_add, ug8_23]
  rw [show 179 = 26 + 153 by decide, pluckerChunk_add, Nat.zero_add, ug8_24]
  rw [show 153 = 26 + 127 by decide, pluckerChunk_add, Nat.zero_add, ug8_25]
  rw [show 127 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, ug8_26]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, ug8_27]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, ug8_28]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, ug8_29]
  exact ug8_30
private theorem row8 : rowCheck 3597 3638 1 ⟨358,487,158,158,73,14,1059791⟩ = true :=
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
private theorem row9 : rowCheck 3597 3638 1 ⟨254,346,113,113,53,4,1829⟩ = true :=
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
private theorem row10 : rowCheck 3597 3638 2 ⟨47,64,20,20,9,2,69⟩ = true :=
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
private theorem row11 : rowCheck 3597 3638 2 ⟨56,76,24,24,11,1,55⟩ = true :=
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
private theorem row12 : skewCheck 3597 3638 25000 12 ⟨149,203,63,63,25,47,143⟩ = true :=
  skewCheck_of_vals stats12 rank12 skew12 ug12 (by decide +kernel)

private theorem stats13 : triStatsFast 135 40 40 15 = (48256, 3723720, 1215920) := by decide +kernel
private theorem rank13_0 : triRankChunk 99 40 40 15 70 66 0 = 310020 := by decide +kernel
private theorem rank13_1 : triRankChunk 99 40 40 15 66 0 310020 = 1407390 := by decide +kernel
private theorem rank13 : triRankFastB 99 135 40 40 15 = 1407390 := by
  apply triRankFastB_of_chunk
  rw [show 135 + 1 = 70 + 66 by decide, triRankChunk_add, Nat.zero_add, rank13_0]
  exact rank13_1
private def cML_ug13 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 280, 296, 311, 325, 338, 350, 361, 371, 380, 388, 395, 401, 406, 410, 413, 415]
private def rIL_ug13 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391]
private theorem cMF_ug13 : cFastB 40 40 15 175 40 40 = 416 := by decide +kernel
private theorem root_ug13 : Nat.sqrt 416 = 20 := by decide +kernel
private theorem cm_ug13 : buildCMid 40 40 15 175 (nmin (135 + 1) 40) 0 = cML_ug13 := by decide +kernel
private theorem rl_ug13 : buildRInf 19 416 200 1 = rIL_ug13 := by decide +kernel
private theorem ug13_0 : pluckerChunk 135 40 40 15 175 19 20 cML_ug13 rIL_ug13 416 26 189 0 0 = (181321, 3960144) := by decide +kernel
private theorem ug13_1 : pluckerChunk 135 40 40 15 175 19 20 cML_ug13 rIL_ug13 416 26 163 181321 3960144 = (1006604, 26399782) := by decide +kernel
private theorem ug13_2 : pluckerChunk 135 40 40 15 175 19 20 cML_ug13 rIL_ug13 416 26 137 1006604 26399782 = (1728260, 61602508) := by decide +kernel
private theorem ug13_3 : pluckerChunk 135 40 40 15 175 19 20 cML_ug13 rIL_ug13 416 26 111 1728260 61602508 = (2168700, 94398674) := by decide +kernel
private theorem ug13_4 : pluckerChunk 135 40 40 15 175 19 20 cML_ug13 rIL_ug13 416 26 85 2168700 94398674 = (2330325, 110415620) := by decide +kernel
private theorem ug13_5 : pluckerChunk 135 40 40 15 175 19 20 cML_ug13 rIL_ug13 416 26 59 2330325 110415620 = (2335005, 110986342) := by decide +kernel
private theorem ug13_6 : pluckerChunk 135 40 40 15 175 19 20 cML_ug13 rIL_ug13 416 26 33 2335005 110986342 = (2335005, 110986342) := by decide +kernel
private theorem ug13_7 : pluckerChunk 135 40 40 15 175 19 20 cML_ug13 rIL_ug13 416 26 7 2335005 110986342 = (2335005, 110986342) := by decide +kernel
private theorem ug13_8 : pluckerChunk 135 40 40 15 175 19 20 cML_ug13 rIL_ug13 416 7 0 2335005 110986342 = (2335005, 110986342) := by decide +kernel
private theorem ug13 : pluckerUGFast 135 40 40 15 175 19 = (2335005, 110986342) := by
  apply pluckerUGFast_of_chunk cMF_ug13 root_ug13 cm_ug13 rl_ug13
  rw [show 40 + 175 = 26 + 189 by decide, pluckerChunk_add, Nat.zero_add, ug13_0]
  rw [show 189 = 26 + 163 by decide, pluckerChunk_add, Nat.zero_add, ug13_1]
  rw [show 163 = 26 + 137 by decide, pluckerChunk_add, Nat.zero_add, ug13_2]
  rw [show 137 = 26 + 111 by decide, pluckerChunk_add, Nat.zero_add, ug13_3]
  rw [show 111 = 26 + 85 by decide, pluckerChunk_add, Nat.zero_add, ug13_4]
  rw [show 85 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, ug13_5]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, ug13_6]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, ug13_7]
  exact ug13_8
private def cML_skew13 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 280, 296, 311, 325, 338, 350, 361, 371, 380, 388, 395, 401, 406, 410, 413, 415]
private def rIL_skew13 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396]
private theorem cMF_skew13 : cFastB 40 40 15 175 40 40 = 416 := by decide +kernel
private theorem root_skew13 : Nat.sqrt 416 = 20 := by decide +kernel
private theorem cm_skew13 : buildCMid 40 40 15 175 (nmin (135 + 1) 40) 0 = cML_skew13 := by decide +kernel
private theorem rl_skew13 : buildRInf 15 416 200 1 = rIL_skew13 := by decide +kernel
private theorem skew13_0 : pluckerChunk 135 40 40 15 175 15 20 cML_skew13 rIL_skew13 416 26 189 0 0 = (188237, 3358060) := by decide +kernel
private theorem skew13_1 : pluckerChunk 135 40 40 15 175 15 20 cML_skew13 rIL_skew13 416 26 163 188237 3358060 = (1050953, 23288634) := by decide +kernel
private theorem skew13_2 : pluckerChunk 135 40 40 15 175 15 20 cML_skew13 rIL_skew13 416 26 137 1050953 23288634 = (1818317, 57485654) := by decide +kernel
private theorem skew13_3 : pluckerChunk 135 40 40 15 175 15 20 cML_skew13 rIL_skew13 416 26 111 1818317 57485654 = (2304465, 91652930) := by decide +kernel
private theorem skew13_4 : pluckerChunk 135 40 40 15 175 15 20 cML_skew13 rIL_skew13 416 26 85 2304465 91652930 = (2510022, 111229415) := by decide +kernel
private theorem skew13_5 : pluckerChunk 135 40 40 15 175 15 20 cML_skew13 rIL_skew13 416 26 59 2510022 111229415 = (2523791, 112847781) := by decide +kernel
private theorem skew13_6 : pluckerChunk 135 40 40 15 175 15 20 cML_skew13 rIL_skew13 416 26 33 2523791 112847781 = (2523791, 112847781) := by decide +kernel
private theorem skew13_7 : pluckerChunk 135 40 40 15 175 15 20 cML_skew13 rIL_skew13 416 26 7 2523791 112847781 = (2523791, 112847781) := by decide +kernel
private theorem skew13_8 : pluckerChunk 135 40 40 15 175 15 20 cML_skew13 rIL_skew13 416 7 0 2523791 112847781 = (2523791, 112847781) := by decide +kernel
private theorem skew13 : pluckerUGFast 135 40 40 15 175 15 = (2523791, 112847781) := by
  apply pluckerUGFast_of_chunk cMF_skew13 root_skew13 cm_skew13 rl_skew13
  rw [show 40 + 175 = 26 + 189 by decide, pluckerChunk_add, Nat.zero_add, skew13_0]
  rw [show 189 = 26 + 163 by decide, pluckerChunk_add, Nat.zero_add, skew13_1]
  rw [show 163 = 26 + 137 by decide, pluckerChunk_add, Nat.zero_add, skew13_2]
  rw [show 137 = 26 + 111 by decide, pluckerChunk_add, Nat.zero_add, skew13_3]
  rw [show 111 = 26 + 85 by decide, pluckerChunk_add, Nat.zero_add, skew13_4]
  rw [show 85 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, skew13_5]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, skew13_6]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, skew13_7]
  exact skew13_8
private theorem row13 : skewCheck 3597 3638 25000 15 ⟨99,135,40,40,15,19,137⟩ = true :=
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
private theorem row14 : skewCheck 3597 3638 25000 23 ⟨150,205,61,61,23,34,174⟩ = true :=
  skewCheck_of_vals stats14 rank14 skew14 ug14 (by decide +kernel)

theorem win21_skewI : skewCheck win21.lo win21.hi 25000 win21.mI win21.skI = true := row12
theorem win21_skewT : skewCheck win21.lo win21.hi 25000 win21.mT win21.skT = true := row13
theorem win21_skewU : skewCheck win21.lo win21.hi 25000 win21.mU win21.skU = true := row14
theorem win21_ok : windowCheck win21 = true :=
  windowCheck_of_rows (W := win21) (by decide) (by decide) (by decide) row0 row0 row0 row0 row0 row0 row6 row7 row8 row9 row10 row11
end Koala7000.MiddleBanks
