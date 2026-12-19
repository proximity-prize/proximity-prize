import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 738, 774, 810, 846, 882, 918, 953, 987, 1020, 1052, 1083, 1113, 1142, 1170, 1197, 1223, 1248, 1272, 1295, 1317, 1338, 1358, 1377, 1395, 1412, 1428, 1443, 1457, 1470, 1482, 1493, 1503, 1512, 1520, 1527, 1533, 1538, 1542, 1545, 1547]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138, 1172, 1207, 1242, 1278, 1314, 1351, 1388, 1426, 1464, 1503, 1542]
private theorem hMF_o4 : cFastB 77 77 35 317 77 77 = 1548 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1548 = 39 := by decide +kernel
private theorem hML_o4 : buildCMid 77 77 35 317 (nmin (240 + 1) 77) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 3 1548 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 240 77 77 35 = (313470, 43447974, 15575448) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 177 77 77 35 80 161 0 = 1008493 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 177 77 77 35 80 81 1008493 = 8211852 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 177 77 77 35 80 1 8211852 = 16161171 := by decide +kernel
private theorem hTR_o4_3 : triRankChunk 177 77 77 35 1 0 16161171 = 16161348 := by decide +kernel
private theorem hTR_o4 : triRankFastB 177 240 77 77 35 = 16161348 := by
  apply triRankFastB_of_chunk
  rw [show 240 + 1 = 80 + 161 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 161 = 80 + 81 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  rw [show 81 = 80 + 1 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_2]
  exact hTR_o4_3
private theorem hPK_o4_0 : pluckerChunk 240 77 77 35 317 3 39 cML_o4 rIL_o4 1548 40 354 0 0 = (1305801, 9144630) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 240 77 77 35 317 3 39 cML_o4 rIL_o4 1548 40 314 1305801 9144630 = (9037663, 94583115) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 240 77 77 35 317 3 39 cML_o4 rIL_o4 1548 40 274 9037663 94583115 = (20006184, 370739651) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 240 77 77 35 317 3 39 cML_o4 rIL_o4 1548 40 234 20006184 370739651 = (28868779, 887218326) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 240 77 77 35 317 3 39 cML_o4 rIL_o4 1548 40 194 28868779 887218326 = (35266059, 1511490326) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 240 77 77 35 317 3 39 cML_o4 rIL_o4 1548 40 154 35266059 1511490326 = (39186544, 2046921521) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 240 77 77 35 317 3 39 cML_o4 rIL_o4 1548 40 114 39186544 2046921521 = (40742624, 2317215544) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 240 77 77 35 317 3 39 cML_o4 rIL_o4 1548 40 74 40742624 2317215544 = (40890834, 2347904620) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 240 77 77 35 317 3 39 cML_o4 rIL_o4 1548 40 34 40890834 2347904620 = (40890834, 2347904620) := by decide +kernel
private theorem hPK_o4_9 : pluckerChunk 240 77 77 35 317 3 39 cML_o4 rIL_o4 1548 34 0 40890834 2347904620 = (40890834, 2347904620) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 240 77 77 35 317 3 = (40890834, 2347904620) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 77 + 317 = 40 + 354 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 354 = 40 + 314 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 314 = 40 + 274 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 274 = 40 + 234 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 234 = 40 + 194 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 194 = 40 + 154 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 154 = 40 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 114 = 40 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  rw [show 74 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_8]
  exact hPK_o4_9
private theorem row_o4_ok : rowCheck win7.lo win7.hi 1 (win7.ones 4) = true := by
  change rowCheck 3301 3510 1 ⟨177, 240, 77, 77, 35, 3, 160860⟩ = true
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
private theorem row_o6_ok : rowCheck win7.lo win7.hi 1 (win7.ones 6) = true := by
  change rowCheck 3301 3510 1 ⟨203, 276, 88, 88, 41, 4, 6182⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1224, 1272, 1320, 1368, 1416, 1464, 1512, 1560, 1607, 1653, 1698, 1742, 1785, 1827, 1868, 1908, 1947, 1985, 2022, 2058, 2093, 2127, 2160, 2192, 2223, 2253, 2282, 2310, 2337, 2363, 2388, 2412, 2435, 2457, 2478, 2498, 2517, 2535, 2552, 2568, 2583, 2597, 2610, 2622, 2633, 2643, 2652, 2660, 2667, 2673, 2678]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659, 1701, 1743, 1786, 1829, 1873, 1917, 1962, 2007, 2053, 2099, 2146, 2193, 2241, 2289, 2338, 2387, 2437, 2487, 2538, 2589, 2641]
private theorem hMF_o7 : cFastB 102 99 47 408 99 102 = 2682 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 2682 = 51 := by decide +kernel
private theorem hML_o7 : buildCMid 102 99 47 408 (nmin (306 + 1) 99) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 6 2682 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 306 102 99 47 = (686890, 121970067, 45205431) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 226 102 99 47 50 257 0 = 391655 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 226 102 99 47 50 207 391655 = 2829649 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 226 102 99 47 50 157 2829649 = 9463908 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 226 102 99 47 50 107 9463908 = 22155927 := by decide +kernel
private theorem hTR_o7_4 : triRankChunk 226 102 99 47 50 57 22155927 = 39010094 := by decide +kernel
private theorem hTR_o7_5 : triRankChunk 226 102 99 47 50 7 39010094 = 44944594 := by decide +kernel
private theorem hTR_o7_6 : triRankChunk 226 102 99 47 7 0 44944594 = 44963200 := by decide +kernel
private theorem hTR_o7 : triRankFastB 226 306 102 99 47 = 44963200 := by
  apply triRankFastB_of_chunk
  rw [show 306 + 1 = 50 + 257 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 257 = 50 + 207 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 207 = 50 + 157 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  rw [show 157 = 50 + 107 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_3]
  rw [show 107 = 50 + 57 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_4]
  rw [show 57 = 50 + 7 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_5]
  exact hTR_o7_6
private theorem hPK_o7_0 : pluckerChunk 306 102 99 47 408 6 51 cML_o7 rIL_o7 2682 28 482 0 0 = (614785, 5527046) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 306 102 99 47 408 6 51 cML_o7 rIL_o7 2682 28 454 614785 5527046 = (4356467, 49440968) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 306 102 99 47 408 6 51 cML_o7 rIL_o7 2682 28 426 4356467 49440968 = (13658974, 187689427) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 306 102 99 47 408 6 51 cML_o7 rIL_o7 2682 28 398 13658974 187689427 = (29781428, 490805921) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 306 102 99 47 408 6 51 cML_o7 rIL_o7 2682 28 370 29781428 490805921 = (46640413, 1026147934) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 306 102 99 47 408 6 51 cML_o7 rIL_o7 2682 28 342 46640413 1026147934 = (61863239, 1834178299) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 306 102 99 47 408 6 51 cML_o7 rIL_o7 2682 28 314 61863239 1834178299 = (75094790, 2883445194) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 306 102 99 47 408 6 51 cML_o7 rIL_o7 2682 28 286 75094790 2883445194 = (86227646, 4075923922) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 306 102 99 47 408 6 51 cML_o7 rIL_o7 2682 28 258 86227646 4075923922 = (95257814, 5294445562) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 306 102 99 47 408 6 51 cML_o7 rIL_o7 2682 28 230 95257814 5294445562 = (102185294, 6421259586) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 306 102 99 47 408 6 51 cML_o7 rIL_o7 2682 28 202 102185294 6421259586 = (107010342, 7338668202) := by decide +kernel
private theorem hPK_o7_11 : pluckerChunk 306 102 99 47 408 6 51 cML_o7 rIL_o7 2682 28 174 107010342 7338668202 = (109805701, 7945762705) := by decide +kernel
private theorem hPK_o7_12 : pluckerChunk 306 102 99 47 408 6 51 cML_o7 rIL_o7 2682 28 146 109805701 7945762705 = (110945056, 8224021063) := by decide +kernel
private theorem hPK_o7_13 : pluckerChunk 306 102 99 47 408 6 51 cML_o7 rIL_o7 2682 28 118 110945056 8224021063 = (111119895, 8271468635) := by decide +kernel
private theorem hPK_o7_14 : pluckerChunk 306 102 99 47 408 6 51 cML_o7 rIL_o7 2682 28 90 111119895 8271468635 = (111119895, 8271468635) := by decide +kernel
private theorem hPK_o7_15 : pluckerChunk 306 102 99 47 408 6 51 cML_o7 rIL_o7 2682 28 62 111119895 8271468635 = (111119895, 8271468635) := by decide +kernel
private theorem hPK_o7_16 : pluckerChunk 306 102 99 47 408 6 51 cML_o7 rIL_o7 2682 28 34 111119895 8271468635 = (111119895, 8271468635) := by decide +kernel
private theorem hPK_o7_17 : pluckerChunk 306 102 99 47 408 6 51 cML_o7 rIL_o7 2682 28 6 111119895 8271468635 = (111119895, 8271468635) := by decide +kernel
private theorem hPK_o7_18 : pluckerChunk 306 102 99 47 408 6 51 cML_o7 rIL_o7 2682 6 0 111119895 8271468635 = (111119895, 8271468635) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 306 102 99 47 408 6 = (111119895, 8271468635) := by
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
private theorem row_o7_ok : rowCheck win7.lo win7.hi 1 (win7.ones 7) = true := by
  change rowCheck 3301 3510 1 ⟨226, 306, 102, 99, 47, 6, 138489⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2080, 2145, 2210, 2275, 2340, 2405, 2470, 2535, 2600, 2665, 2730, 2795, 2859, 2922, 2984, 3045, 3105, 3164, 3222, 3279, 3335, 3390, 3444, 3497, 3549, 3600, 3650, 3699, 3747, 3794, 3840, 3885, 3929, 3972, 4014, 4055, 4095, 4134, 4172, 4209, 4245, 4280, 4314, 4347, 4379, 4410, 4440, 4469, 4497, 4524, 4550, 4575, 4599, 4622, 4644, 4665, 4685, 4704, 4722, 4739, 4755, 4770, 4784, 4797, 4809, 4820, 4830, 4839, 4847, 4854, 4860, 4865, 4869, 4872, 4874]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442, 468, 495, 522, 550, 578, 607, 636, 666, 696, 727, 758, 790, 822, 855, 888, 922, 956, 991, 1026, 1062, 1098, 1135, 1172, 1210, 1248, 1287, 1326, 1366, 1406, 1447, 1488, 1530, 1572, 1615, 1658, 1702, 1746, 1791, 1836, 1882, 1928, 1975, 2022, 2070, 2118, 2167, 2216, 2266, 2316, 2367, 2418, 2470, 2522, 2575, 2628, 2682, 2736, 2791, 2846, 2902, 2958, 3015, 3072, 3130, 3188, 3247, 3306, 3366, 3426, 3487, 3548, 3610, 3672, 3735, 3798, 3862, 3926, 3991, 4056, 4122, 4188, 4255, 4322, 4390, 4458, 4527, 4596, 4666, 4736, 4807]
private theorem hMF_o8 : cFastB 138 138 64 564 138 138 = 4875 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 4875 = 69 := by decide +kernel
private theorem hML_o8 : buildCMid 138 138 64 564 (nmin (426 + 1) 138) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 12 4875 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 426 138 138 64 = (1745250, 429949000, 155887420) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 313 138 138 64 50 377 0 = 468189 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 313 138 138 64 50 327 468189 = 3389284 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 313 138 138 64 50 277 3389284 = 11616645 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 313 138 138 64 50 227 11616645 = 28063363 := by decide +kernel
private theorem hTR_o8_4 : triRankChunk 313 138 138 64 50 177 28063363 = 55355013 := by decide +kernel
private theorem hTR_o8_5 : triRankChunk 313 138 138 64 50 127 55355013 = 94668158 := by decide +kernel
private theorem hTR_o8_6 : triRankChunk 313 138 138 64 50 77 94668158 = 137497633 := by decide +kernel
private theorem hTR_o8_7 : triRankChunk 313 138 138 64 50 27 137497633 = 156581190 := by decide +kernel
private theorem hTR_o8_8 : triRankChunk 313 138 138 64 27 0 156581190 = 157653639 := by decide +kernel
private theorem hTR_o8 : triRankFastB 313 426 138 138 64 = 157653639 := by
  apply triRankFastB_of_chunk
  rw [show 426 + 1 = 50 + 377 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 377 = 50 + 327 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 327 = 50 + 277 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  rw [show 277 = 50 + 227 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_3]
  rw [show 227 = 50 + 177 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_4]
  rw [show 177 = 50 + 127 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_5]
  rw [show 127 = 50 + 77 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_6]
  rw [show 77 = 50 + 27 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_7]
  exact hTR_o8_8
private theorem hPK_o8_0 : pluckerChunk 426 138 138 64 564 12 69 cML_o8 rIL_o8 4875 28 674 0 0 = (858175, 12861476) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 426 138 138 64 564 12 69 cML_o8 rIL_o8 4875 28 646 858175 12861476 = (6161543, 106811552) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 426 138 138 64 564 12 69 cML_o8 rIL_o8 4875 28 618 6161543 106811552 = (19595296, 386185585) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 426 138 138 64 564 12 69 cML_o8 rIL_o8 4875 28 590 19595296 386185585 = (44281191, 978732842) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 426 138 138 64 564 12 69 cML_o8 rIL_o8 4875 28 562 44281191 978732842 = (82711916, 2029644369) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 426 138 138 64 564 12 69 cML_o8 rIL_o8 4875 28 534 82711916 2029644369 = (126509085, 3675889911) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 426 138 138 64 564 12 69 cML_o8 rIL_o8 4875 28 506 126509085 3675889911 = (167609414, 6018052431) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 426 138 138 64 564 12 69 cML_o8 rIL_o8 4875 28 478 167609414 6018052431 = (205399378, 9075601430) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 426 138 138 64 564 12 69 cML_o8 rIL_o8 4875 28 450 205399378 9075601430 = (239502530, 12749661830) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 426 138 138 64 564 12 69 cML_o8 rIL_o8 4875 28 422 239502530 12749661830 = (269789192, 16857406492) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 426 138 138 64 564 12 69 cML_o8 rIL_o8 4875 28 394 269789192 16857406492 = (296253854, 21185912226) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 426 138 138 64 564 12 69 cML_o8 rIL_o8 4875 28 366 296253854 21185912226 = (318896516, 25521147032) := by decide +kernel
private theorem hPK_o8_12 : pluckerChunk 426 138 138 64 564 12 69 cML_o8 rIL_o8 4875 28 338 318896516 25521147032 = (337717178, 29649078910) := by decide +kernel
private theorem hPK_o8_13 : pluckerChunk 426 138 138 64 564 12 69 cML_o8 rIL_o8 4875 28 310 337717178 29649078910 = (352715840, 33355675860) := by decide +kernel
private theorem hPK_o8_14 : pluckerChunk 426 138 138 64 564 12 69 cML_o8 rIL_o8 4875 28 282 352715840 33355675860 = (363892583, 36426929372) := by decide +kernel
private theorem hPK_o8_15 : pluckerChunk 426 138 138 64 564 12 69 cML_o8 rIL_o8 4875 28 254 363892583 36426929372 = (371321830, 38672277470) := by decide +kernel
private theorem hPK_o8_16 : pluckerChunk 426 138 138 64 564 12 69 cML_o8 rIL_o8 4875 28 226 371321830 38672277470 = (375453447, 40034646447) := by decide +kernel
private theorem hPK_o8_17 : pluckerChunk 426 138 138 64 564 12 69 cML_o8 rIL_o8 4875 28 198 375453447 40034646447 = (377088612, 40620430400) := by decide +kernel
private theorem hPK_o8_18 : pluckerChunk 426 138 138 64 564 12 69 cML_o8 rIL_o8 4875 28 170 377088612 40620430400 = (377335901, 40716321116) := by decide +kernel
private theorem hPK_o8_19 : pluckerChunk 426 138 138 64 564 12 69 cML_o8 rIL_o8 4875 28 142 377335901 40716321116 = (377335901, 40716321116) := by decide +kernel
private theorem hPK_o8_20 : pluckerChunk 426 138 138 64 564 12 69 cML_o8 rIL_o8 4875 28 114 377335901 40716321116 = (377335901, 40716321116) := by decide +kernel
private theorem hPK_o8_21 : pluckerChunk 426 138 138 64 564 12 69 cML_o8 rIL_o8 4875 28 86 377335901 40716321116 = (377335901, 40716321116) := by decide +kernel
private theorem hPK_o8_22 : pluckerChunk 426 138 138 64 564 12 69 cML_o8 rIL_o8 4875 28 58 377335901 40716321116 = (377335901, 40716321116) := by decide +kernel
private theorem hPK_o8_23 : pluckerChunk 426 138 138 64 564 12 69 cML_o8 rIL_o8 4875 28 30 377335901 40716321116 = (377335901, 40716321116) := by decide +kernel
private theorem hPK_o8_24 : pluckerChunk 426 138 138 64 564 12 69 cML_o8 rIL_o8 4875 28 2 377335901 40716321116 = (377335901, 40716321116) := by decide +kernel
private theorem hPK_o8_25 : pluckerChunk 426 138 138 64 564 12 69 cML_o8 rIL_o8 4875 2 0 377335901 40716321116 = (377335901, 40716321116) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 426 138 138 64 564 12 = (377335901, 40716321116) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 138 + 564 = 28 + 674 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 674 = 28 + 646 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 646 = 28 + 618 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 618 = 28 + 590 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 590 = 28 + 562 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 562 = 28 + 534 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 534 = 28 + 506 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 506 = 28 + 478 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 478 = 28 + 450 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 450 = 28 + 422 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 422 = 28 + 394 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  rw [show 394 = 28 + 366 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_11]
  rw [show 366 = 28 + 338 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_12]
  rw [show 338 = 28 + 310 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_13]
  rw [show 310 = 28 + 282 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_14]
  rw [show 282 = 28 + 254 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_15]
  rw [show 254 = 28 + 226 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_16]
  rw [show 226 = 28 + 198 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_17]
  rw [show 198 = 28 + 170 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_18]
  rw [show 170 = 28 + 142 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_19]
  rw [show 142 = 28 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_20]
  rw [show 114 = 28 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_21]
  rw [show 86 = 28 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_22]
  rw [show 58 = 28 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_23]
  rw [show 30 = 28 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_24]
  exact hPK_o8_25
private theorem row_o8_ok : rowCheck win7.lo win7.hi 1 (win7.ones 8) = true := by
  change rowCheck 3301 3510 1 ⟨313, 426, 138, 138, 64, 12, 251579⟩ = true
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
private theorem row_o9_ok : rowCheck win7.lo win7.hi 1 (win7.ones 9) = true := by
  change rowCheck 3301 3510 1 ⟨247, 336, 109, 109, 51, 4, 1674⟩ = true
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
private theorem row_h0_ok : rowCheck win7.lo win7.hi 2 (win7.h0) = true := by
  change rowCheck 3301 3510 2 ⟨39, 53, 16, 16, 7, 1, 66⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

private def cML_zI : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 533, 559, 585, 611, 637, 662, 686, 709, 731, 752, 772, 791, 809, 826, 842, 857, 871, 884, 896, 907, 917, 926, 934, 941, 947, 952, 956, 959, 961]
private def rIL_zI : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442, 468, 495, 522, 550, 578, 607, 636, 666, 696, 727, 758, 790, 822, 855, 888, 922, 956]
private theorem hMF_zI : cFastB 61 61 25 260 61 61 = 962 := by decide +kernel
private theorem hsB_zI : Nat.sqrt 962 = 31 := by decide +kernel
private theorem hML_zI : buildCMid 61 61 25 260 (nmin (199 + 1) 61) 0 = cML_zI := by decide +kernel
private theorem hRL_zI : buildRInf 12 962 200 1 = rIL_zI := by decide +kernel
private theorem hPK_zI_0 : pluckerChunk 199 61 61 25 260 12 31 cML_zI rIL_zI 962 40 281 0 0 = (1008301, 16144889) := by decide +kernel
private theorem hPK_zI_1 : pluckerChunk 199 61 61 25 260 12 31 cML_zI rIL_zI 962 40 241 1008301 16144889 = (5835106, 128933535) := by decide +kernel
private theorem hPK_zI_2 : pluckerChunk 199 61 61 25 260 12 31 cML_zI rIL_zI 962 40 201 5835106 128933535 = (10231132, 367691524) := by decide +kernel
private theorem hPK_zI_3 : pluckerChunk 199 61 61 25 260 12 31 cML_zI rIL_zI 962 40 161 10231132 367691524 = (13088972, 635641224) := by decide +kernel
private theorem hPK_zI_4 : pluckerChunk 199 61 61 25 260 12 31 cML_zI rIL_zI 962 40 121 13088972 635641224 = (14409397, 810020649) := by decide +kernel
private theorem hPK_zI_5 : pluckerChunk 199 61 61 25 260 12 31 cML_zI rIL_zI 962 40 81 14409397 810020649 = (14564213, 835664457) := by decide +kernel
private theorem hPK_zI_6 : pluckerChunk 199 61 61 25 260 12 31 cML_zI rIL_zI 962 40 41 14564213 835664457 = (14564213, 835664457) := by decide +kernel
private theorem hPK_zI_7 : pluckerChunk 199 61 61 25 260 12 31 cML_zI rIL_zI 962 40 1 14564213 835664457 = (14564213, 835664457) := by decide +kernel
private theorem hPK_zI_8 : pluckerChunk 199 61 61 25 260 12 31 cML_zI rIL_zI 962 1 0 14564213 835664457 = (14564213, 835664457) := by decide +kernel
private theorem hPK_zI : pluckerUGFast 199 61 61 25 260 12 = (14564213, 835664457) := by
  apply pluckerUGFast_of_chunk hMF_zI hsB_zI hML_zI hRL_zI
  rw [show 61 + 260 = 40 + 281 by decide, pluckerChunk_add, Nat.zero_add, hPK_zI_0]
  rw [show 281 = 40 + 241 by decide, pluckerChunk_add, Nat.zero_add, hPK_zI_1]
  rw [show 241 = 40 + 201 by decide, pluckerChunk_add, Nat.zero_add, hPK_zI_2]
  rw [show 201 = 40 + 161 by decide, pluckerChunk_add, Nat.zero_add, hPK_zI_3]
  rw [show 161 = 40 + 121 by decide, pluckerChunk_add, Nat.zero_add, hPK_zI_4]
  rw [show 121 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_zI_5]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_zI_6]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_zI_7]
  exact hPK_zI_8
private def cML_vI : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 533, 559, 585, 611, 637, 662, 686, 709, 731, 752, 772, 791, 809, 826, 842, 857, 871, 884, 896, 907, 917, 926, 934, 941, 947, 952, 956, 959, 961]
private def rIL_vI : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919]
private theorem hMF_vI : cFastB 61 61 25 260 61 61 = 962 := by decide +kernel
private theorem hsB_vI : Nat.sqrt 962 = 31 := by decide +kernel
private theorem hML_vI : buildCMid 61 61 25 260 (nmin (199 + 1) 61) 0 = cML_vI := by decide +kernel
private theorem hRL_vI : buildRInf 47 962 200 1 = rIL_vI := by decide +kernel
private theorem hTS_vI : triStatsFast 199 61 61 25 = (163059, 18629130, 6351969) := by decide +kernel
private theorem hTR_vI_0 : triRankChunk 146 61 61 25 80 120 0 = 710907 := by decide +kernel
private theorem hTR_vI_1 : triRankChunk 146 61 61 25 80 40 710907 = 5674287 := by decide +kernel
private theorem hTR_vI_2 : triRankChunk 146 61 61 25 40 0 5674287 = 6951762 := by decide +kernel
private theorem hTR_vI : triRankFastB 146 199 61 61 25 = 6951762 := by
  apply triRankFastB_of_chunk
  rw [show 199 + 1 = 80 + 120 by decide, triRankChunk_add, Nat.zero_add, hTR_vI_0]
  rw [show 120 = 80 + 40 by decide, triRankChunk_add, Nat.zero_add, hTR_vI_1]
  exact hTR_vI_2
private theorem hPK_vI_0 : pluckerChunk 199 61 61 25 260 47 31 cML_vI rIL_vI 962 40 281 0 0 = (800051, 40820309) := by decide +kernel
private theorem hPK_vI_1 : pluckerChunk 199 61 61 25 260 47 31 cML_vI rIL_vI 962 40 241 800051 40820309 = (4452607, 257488546) := by decide +kernel
private theorem hPK_vI_2 : pluckerChunk 199 61 61 25 260 47 31 cML_vI rIL_vI 962 40 201 4452607 257488546 = (7372127, 527612526) := by decide +kernel
private theorem hPK_vI_3 : pluckerChunk 199 61 61 25 260 47 31 cML_vI rIL_vI 962 40 161 7372127 527612526 = (8752703, 708866562) := by decide +kernel
private theorem hPK_vI_4 : pluckerChunk 199 61 61 25 260 47 31 cML_vI rIL_vI 962 40 121 8752703 708866562 = (8907823, 734527513) := by decide +kernel
private theorem hPK_vI_5 : pluckerChunk 199 61 61 25 260 47 31 cML_vI rIL_vI 962 40 81 8907823 734527513 = (8907823, 734527513) := by decide +kernel
private theorem hPK_vI_6 : pluckerChunk 199 61 61 25 260 47 31 cML_vI rIL_vI 962 40 41 8907823 734527513 = (8907823, 734527513) := by decide +kernel
private theorem hPK_vI_7 : pluckerChunk 199 61 61 25 260 47 31 cML_vI rIL_vI 962 40 1 8907823 734527513 = (8907823, 734527513) := by decide +kernel
private theorem hPK_vI_8 : pluckerChunk 199 61 61 25 260 47 31 cML_vI rIL_vI 962 1 0 8907823 734527513 = (8907823, 734527513) := by decide +kernel
private theorem hPK_vI : pluckerUGFast 199 61 61 25 260 47 = (8907823, 734527513) := by
  apply pluckerUGFast_of_chunk hMF_vI hsB_vI hML_vI hRL_vI
  rw [show 61 + 260 = 40 + 281 by decide, pluckerChunk_add, Nat.zero_add, hPK_vI_0]
  rw [show 281 = 40 + 241 by decide, pluckerChunk_add, Nat.zero_add, hPK_vI_1]
  rw [show 241 = 40 + 201 by decide, pluckerChunk_add, Nat.zero_add, hPK_vI_2]
  rw [show 201 = 40 + 161 by decide, pluckerChunk_add, Nat.zero_add, hPK_vI_3]
  rw [show 161 = 40 + 121 by decide, pluckerChunk_add, Nat.zero_add, hPK_vI_4]
  rw [show 121 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_vI_5]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_vI_6]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_vI_7]
  exact hPK_vI_8

theorem win7_skewI :
    skewCheck win7.lo win7.hi 25000 win7.mI win7.skI = true := by
  change skewCheck 3301 3510 25000 12 ⟨146, 199, 61, 61, 25, 47, 143⟩ = true
  exact skewCheck_of_vals hTS_vI hTR_vI hPK_zI hPK_vI (by decide +kernel)

private def cML_zT : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 280, 296, 311, 325, 338, 350, 361, 371, 380, 388, 395, 401, 406, 410, 413, 415]
private def rIL_zT : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396]
private theorem hMF_zT : cFastB 40 40 15 175 40 40 = 416 := by decide +kernel
private theorem hsB_zT : Nat.sqrt 416 = 20 := by decide +kernel
private theorem hML_zT : buildCMid 40 40 15 175 (nmin (135 + 1) 40) 0 = cML_zT := by decide +kernel
private theorem hRL_zT : buildRInf 15 416 200 1 = rIL_zT := by decide +kernel
private theorem hPK_zT_0 : pluckerChunk 135 40 40 15 175 15 20 cML_zT rIL_zT 416 40 175 0 0 = (602171, 11523947) := by decide +kernel
private theorem hPK_zT_1 : pluckerChunk 135 40 40 15 175 15 20 cML_zT rIL_zT 416 40 135 602171 11523947 = (1865697, 60301330) := by decide +kernel
private theorem hPK_zT_2 : pluckerChunk 135 40 40 15 175 15 20 cML_zT rIL_zT 416 40 95 1865697 60301330 = (2463857, 106327629) := by decide +kernel
private theorem hPK_zT_3 : pluckerChunk 135 40 40 15 175 15 20 cML_zT rIL_zT 416 40 55 2463857 106327629 = (2523791, 112847781) := by decide +kernel
private theorem hPK_zT_4 : pluckerChunk 135 40 40 15 175 15 20 cML_zT rIL_zT 416 40 15 2523791 112847781 = (2523791, 112847781) := by decide +kernel
private theorem hPK_zT_5 : pluckerChunk 135 40 40 15 175 15 20 cML_zT rIL_zT 416 15 0 2523791 112847781 = (2523791, 112847781) := by decide +kernel
private theorem hPK_zT : pluckerUGFast 135 40 40 15 175 15 = (2523791, 112847781) := by
  apply pluckerUGFast_of_chunk hMF_zT hsB_zT hML_zT hRL_zT
  rw [show 40 + 175 = 40 + 175 by decide, pluckerChunk_add, Nat.zero_add, hPK_zT_0]
  rw [show 175 = 40 + 135 by decide, pluckerChunk_add, Nat.zero_add, hPK_zT_1]
  rw [show 135 = 40 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_zT_2]
  rw [show 95 = 40 + 55 by decide, pluckerChunk_add, Nat.zero_add, hPK_zT_3]
  rw [show 55 = 40 + 15 by decide, pluckerChunk_add, Nat.zero_add, hPK_zT_4]
  exact hPK_zT_5
private def cML_vT : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 280, 296, 311, 325, 338, 350, 361, 371, 380, 388, 395, 401, 406, 410, 413, 415]
private def rIL_vT : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391]
private theorem hMF_vT : cFastB 40 40 15 175 40 40 = 416 := by decide +kernel
private theorem hsB_vT : Nat.sqrt 416 = 20 := by decide +kernel
private theorem hML_vT : buildCMid 40 40 15 175 (nmin (135 + 1) 40) 0 = cML_vT := by decide +kernel
private theorem hRL_vT : buildRInf 19 416 200 1 = rIL_vT := by decide +kernel
private theorem hTS_vT : triStatsFast 135 40 40 15 = (48256, 3723720, 1215920) := by decide +kernel
private theorem hTR_vT_0 : triRankChunk 99 40 40 15 80 56 0 = 470246 := by decide +kernel
private theorem hTR_vT_1 : triRankChunk 99 40 40 15 56 0 470246 = 1407390 := by decide +kernel
private theorem hTR_vT : triRankFastB 99 135 40 40 15 = 1407390 := by
  apply triRankFastB_of_chunk
  rw [show 135 + 1 = 80 + 56 by decide, triRankChunk_add, Nat.zero_add, hTR_vT_0]
  exact hTR_vT_1
private theorem hPK_vT_0 : pluckerChunk 135 40 40 15 175 19 20 cML_vT rIL_vT 416 40 175 0 0 = (578651, 13389955) := by decide +kernel
private theorem hPK_vT_1 : pluckerChunk 135 40 40 15 175 19 20 cML_vT rIL_vT 416 40 135 578651 13389955 = (1772124, 64397098) := by decide +kernel
private theorem hPK_vT_2 : pluckerChunk 135 40 40 15 175 19 20 cML_vT rIL_vT 416 40 95 1772124 64397098 = (2299980, 107049443) := by decide +kernel
private theorem hPK_vT_3 : pluckerChunk 135 40 40 15 175 19 20 cML_vT rIL_vT 416 40 55 2299980 107049443 = (2335005, 110986342) := by decide +kernel
private theorem hPK_vT_4 : pluckerChunk 135 40 40 15 175 19 20 cML_vT rIL_vT 416 40 15 2335005 110986342 = (2335005, 110986342) := by decide +kernel
private theorem hPK_vT_5 : pluckerChunk 135 40 40 15 175 19 20 cML_vT rIL_vT 416 15 0 2335005 110986342 = (2335005, 110986342) := by decide +kernel
private theorem hPK_vT : pluckerUGFast 135 40 40 15 175 19 = (2335005, 110986342) := by
  apply pluckerUGFast_of_chunk hMF_vT hsB_vT hML_vT hRL_vT
  rw [show 40 + 175 = 40 + 175 by decide, pluckerChunk_add, Nat.zero_add, hPK_vT_0]
  rw [show 175 = 40 + 135 by decide, pluckerChunk_add, Nat.zero_add, hPK_vT_1]
  rw [show 135 = 40 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_vT_2]
  rw [show 95 = 40 + 55 by decide, pluckerChunk_add, Nat.zero_add, hPK_vT_3]
  rw [show 55 = 40 + 15 by decide, pluckerChunk_add, Nat.zero_add, hPK_vT_4]
  exact hPK_vT_5

theorem win7_skewT :
    skewCheck win7.lo win7.hi 25000 win7.mT win7.skT = true := by
  change skewCheck 3301 3510 25000 15 ⟨99, 135, 40, 40, 15, 19, 139⟩ = true
  exact skewCheck_of_vals hTS_vT hTR_vT hPK_zT hPK_vT (by decide +kernel)

private def cML_zU : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 437, 460, 483, 506, 529, 552, 575, 598, 621, 644, 666, 687, 707, 726, 744, 761, 777, 792, 806, 819, 831, 842, 852, 861, 869, 876, 882, 887, 891, 894, 896]
private def rIL_zU : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 431, 466, 501, 537, 573, 610, 647, 685, 723, 762, 801, 841, 881]
private theorem hMF_zU : cFastB 60 60 22 258 60 60 = 897 := by decide +kernel
private theorem hsB_zU : Nat.sqrt 897 = 29 := by decide +kernel
private theorem hML_zU : buildCMid 60 60 22 258 (nmin (198 + 1) 60) 0 = cML_zU := by decide +kernel
private theorem hRL_zU : buildRInf 22 897 200 1 = rIL_zU := by decide +kernel
private theorem hPK_zU_0 : pluckerChunk 198 60 60 22 258 22 29 cML_zU rIL_zU 897 40 278 0 0 = (942851, 24527970) := by decide +kernel
private theorem hPK_zU_1 : pluckerChunk 198 60 60 22 258 22 29 cML_zU rIL_zU 897 40 238 942851 24527970 = (5165854, 171712429) := by decide +kernel
private theorem hPK_zU_2 : pluckerChunk 198 60 60 22 258 22 29 cML_zU rIL_zU 897 40 198 5165854 171712429 = (8734194, 416838789) := by decide +kernel
private theorem hPK_zU_3 : pluckerChunk 198 60 60 22 258 22 29 cML_zU rIL_zU 897 40 158 8734194 416838789 = (10867334, 647475549) := by decide +kernel
private theorem hPK_zU_4 : pluckerChunk 198 60 60 22 258 22 29 cML_zU rIL_zU 897 40 118 10867334 647475549 = (11586010, 752040138) := by decide +kernel
private theorem hPK_zU_5 : pluckerChunk 198 60 60 22 258 22 29 cML_zU rIL_zU 897 40 78 11586010 752040138 = (11598403, 754280841) := by decide +kernel
private theorem hPK_zU_6 : pluckerChunk 198 60 60 22 258 22 29 cML_zU rIL_zU 897 40 38 11598403 754280841 = (11598403, 754280841) := by decide +kernel
private theorem hPK_zU_7 : pluckerChunk 198 60 60 22 258 22 29 cML_zU rIL_zU 897 38 0 11598403 754280841 = (11598403, 754280841) := by decide +kernel
private theorem hPK_zU : pluckerUGFast 198 60 60 22 258 22 = (11598403, 754280841) := by
  apply pluckerUGFast_of_chunk hMF_zU hsB_zU hML_zU hRL_zU
  rw [show 60 + 258 = 40 + 278 by decide, pluckerChunk_add, Nat.zero_add, hPK_zU_0]
  rw [show 278 = 40 + 238 by decide, pluckerChunk_add, Nat.zero_add, hPK_zU_1]
  rw [show 238 = 40 + 198 by decide, pluckerChunk_add, Nat.zero_add, hPK_zU_2]
  rw [show 198 = 40 + 158 by decide, pluckerChunk_add, Nat.zero_add, hPK_zU_3]
  rw [show 158 = 40 + 118 by decide, pluckerChunk_add, Nat.zero_add, hPK_zU_4]
  rw [show 118 = 40 + 78 by decide, pluckerChunk_add, Nat.zero_add, hPK_zU_5]
  rw [show 78 = 40 + 38 by decide, pluckerChunk_add, Nat.zero_add, hPK_zU_6]
  exact hPK_zU_7
private def cML_vU : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 437, 460, 483, 506, 529, 552, 575, 598, 621, 644, 666, 687, 707, 726, 744, 761, 777, 792, 806, 819, 831, 842, 852, 861, 869, 876, 882, 887, 891, 894, 896]
private def rIL_vU : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867]
private theorem hMF_vU : cFastB 60 60 22 258 60 60 = 897 := by decide +kernel
private theorem hsB_vU : Nat.sqrt 897 = 29 := by decide +kernel
private theorem hML_vU : buildCMid 60 60 22 258 (nmin (198 + 1) 60) 0 = cML_vU := by decide +kernel
private theorem hRL_vU : buildRInf 34 897 200 1 = rIL_vU := by decide +kernel
private theorem hTS_vU : triStatsFast 198 60 60 22 = (151593, 17205058, 5720169) := by decide +kernel
private theorem hTR_vU_0 : triRankChunk 145 60 60 22 80 119 0 = 654917 := by decide +kernel
private theorem hTR_vU_1 : triRankChunk 145 60 60 22 80 39 654917 = 5269786 := by decide +kernel
private theorem hTR_vU_2 : triRankChunk 145 60 60 22 39 0 5269786 = 6421304 := by decide +kernel
private theorem hTR_vU : triRankFastB 145 198 60 60 22 = 6421304 := by
  apply triRankFastB_of_chunk
  rw [show 198 + 1 = 80 + 119 by decide, triRankChunk_add, Nat.zero_add, hTR_vU_0]
  rw [show 119 = 80 + 39 by decide, triRankChunk_add, Nat.zero_add, hTR_vU_1]
  exact hTR_vU_2
private theorem hPK_vU_0 : pluckerChunk 198 60 60 22 258 34 29 cML_vU rIL_vU 897 40 278 0 0 = (871451, 33130914) := by decide +kernel
private theorem hPK_vU_1 : pluckerChunk 198 60 60 22 258 34 29 cML_vU rIL_vU 897 40 238 871451 33130914 = (4716024, 213882363) := by decide +kernel
private theorem hPK_vU_2 : pluckerChunk 198 60 60 22 258 34 29 cML_vU rIL_vU 897 40 198 4716024 213882363 = (7839484, 466921563) := by decide +kernel
private theorem hPK_vU_3 : pluckerChunk 198 60 60 22 258 34 29 cML_vU rIL_vU 897 40 158 7839484 466921563 = (9527744, 669880757) := by decide +kernel
private theorem hPK_vU_4 : pluckerChunk 198 60 60 22 258 34 29 cML_vU rIL_vU 897 40 118 9527744 669880757 = (9885758, 725609389) := by decide +kernel
private theorem hPK_vU_5 : pluckerChunk 198 60 60 22 258 34 29 cML_vU rIL_vU 897 40 78 9885758 725609389 = (9885758, 725609389) := by decide +kernel
private theorem hPK_vU_6 : pluckerChunk 198 60 60 22 258 34 29 cML_vU rIL_vU 897 40 38 9885758 725609389 = (9885758, 725609389) := by decide +kernel
private theorem hPK_vU_7 : pluckerChunk 198 60 60 22 258 34 29 cML_vU rIL_vU 897 38 0 9885758 725609389 = (9885758, 725609389) := by decide +kernel
private theorem hPK_vU : pluckerUGFast 198 60 60 22 258 34 = (9885758, 725609389) := by
  apply pluckerUGFast_of_chunk hMF_vU hsB_vU hML_vU hRL_vU
  rw [show 60 + 258 = 40 + 278 by decide, pluckerChunk_add, Nat.zero_add, hPK_vU_0]
  rw [show 278 = 40 + 238 by decide, pluckerChunk_add, Nat.zero_add, hPK_vU_1]
  rw [show 238 = 40 + 198 by decide, pluckerChunk_add, Nat.zero_add, hPK_vU_2]
  rw [show 198 = 40 + 158 by decide, pluckerChunk_add, Nat.zero_add, hPK_vU_3]
  rw [show 158 = 40 + 118 by decide, pluckerChunk_add, Nat.zero_add, hPK_vU_4]
  rw [show 118 = 40 + 78 by decide, pluckerChunk_add, Nat.zero_add, hPK_vU_5]
  rw [show 78 = 40 + 38 by decide, pluckerChunk_add, Nat.zero_add, hPK_vU_6]
  exact hPK_vU_7

theorem win7_skewU :
    skewCheck win7.lo win7.hi 25000 win7.mU win7.skU = true := by
  change skewCheck 3301 3510 25000 22 ⟨145, 198, 60, 60, 22, 34, 174⟩ = true
  exact skewCheck_of_vals hTS_vU hTR_vU hPK_zU hPK_vU (by decide +kernel)

theorem win7_ok : windowCheck win7 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h0_ok

end Koala7000.MiddleBanks
