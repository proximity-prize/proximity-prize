import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks
def cell8 : WindowCert :=
  { lo := 2031, hi := 2340
    ones := ![
    ⟨192, 261, 84, 84, 40, 3, 195727⟩,
    ⟨192, 261, 84, 84, 40, 3, 195727⟩,
    ⟨192, 261, 84, 84, 40, 3, 195727⟩,
    ⟨192, 261, 84, 84, 40, 3, 195727⟩,
    ⟨192, 261, 84, 84, 40, 3, 195727⟩,
    ⟨192, 261, 84, 84, 40, 3, 195727⟩,
    ⟨255, 347, 112, 112, 54, 8, 75645⟩,
    ⟨242, 329, 107, 107, 50, 7, 112536⟩,
    ⟨242, 329, 107, 107, 50, 7, 112536⟩,
    ⟨234, 318, 103, 103, 48, 3, 1577⟩]
    h0 := ⟨67, 91, 30, 30, 14, 1, 76⟩
    h1 := ⟨67, 91, 30, 30, 14, 1, 76⟩
    mI := 0
    skI := ⟨67, 202, 69, 69, 32, 239, 2⟩
    mT := 0
    skT := ⟨67, 202, 69, 69, 32, 239, 2⟩
    mU := 0
    skU := ⟨67, 202, 69, 69, 32, 239, 2⟩
  }

private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 902, 943, 984, 1025, 1065, 1104, 1142, 1179, 1215, 1250, 1284, 1317, 1349, 1380, 1410, 1439, 1467, 1494, 1520, 1545, 1569, 1592, 1614, 1635, 1655, 1674, 1692, 1709, 1725, 1740, 1754, 1767, 1779, 1790, 1800, 1809, 1817, 1824, 1830, 1835, 1839, 1842, 1844]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138, 1172, 1207, 1242, 1278, 1314, 1351, 1388, 1426, 1464, 1503, 1542, 1582, 1622, 1663, 1704, 1746, 1788, 1831]
private theorem hMF_o4 : cFastB 84 84 40 345 84 84 = 1845 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1845 = 42 := by decide +kernel
private theorem hML_o4 : buildCMid 84 84 40 345 (nmin (261 + 1) 84) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 3 1845 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 261 84 84 40 = (405900, 61209105, 22070710) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 192 84 84 40 80 182 0 = 1086313 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 192 84 84 40 80 102 1086313 = 8974510 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 192 84 84 40 80 22 8974510 = 22241875 := by decide +kernel
private theorem hTR_o4_3 : triRankChunk 192 84 84 40 22 0 22241875 = 22598605 := by decide +kernel
private theorem hTR_o4 : triRankFastB 192 261 84 84 40 = 22598605 := by
  apply triRankFastB_of_chunk
  rw [show 261 + 1 = 80 + 182 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 182 = 80 + 102 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  rw [show 102 = 80 + 22 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_2]
  exact hTR_o4_3
private theorem hPK_o4_0 : pluckerChunk 261 84 84 40 345 3 42 cML_o4 rIL_o4 1845 40 389 0 0 = (1430751, 10015899) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 261 84 84 40 345 3 42 cML_o4 rIL_o4 1845 40 349 1430751 10015899 = (10018391, 104351569) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 261 84 84 40 345 3 42 cML_o4 rIL_o4 1845 40 309 10018391 104351569 = (24600324, 417369451) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 261 84 84 40 345 3 42 cML_o4 rIL_o4 1845 40 269 24600324 417369451 = (37017994, 1049287473) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 261 84 84 40 345 3 42 cML_o4 rIL_o4 1845 40 229 37017994 1049287473 = (46542694, 1902551573) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 261 84 84 40 345 3 42 cML_o4 rIL_o4 1845 40 189 46542694 1902551573 = (53115394, 2750271673) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 261 84 84 40 345 3 42 cML_o4 rIL_o4 1845 40 149 53115394 2750271673 = (56745890, 3358153661) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 261 84 84 40 345 3 42 cML_o4 rIL_o4 1845 40 109 56745890 3358153661 = (57840680, 3581243468) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 261 84 84 40 345 3 42 cML_o4 rIL_o4 1845 40 69 57840680 3581243468 = (57876194, 3589704181) := by decide +kernel
private theorem hPK_o4_9 : pluckerChunk 261 84 84 40 345 3 42 cML_o4 rIL_o4 1845 40 29 57876194 3589704181 = (57876194, 3589704181) := by decide +kernel
private theorem hPK_o4_10 : pluckerChunk 261 84 84 40 345 3 42 cML_o4 rIL_o4 1845 29 0 57876194 3589704181 = (57876194, 3589704181) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 261 84 84 40 345 3 = (57876194, 3589704181) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 84 + 345 = 40 + 389 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 389 = 40 + 349 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 349 = 40 + 309 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 309 = 40 + 269 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 269 = 40 + 229 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 229 = 40 + 189 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 189 = 40 + 149 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 149 = 40 + 109 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  rw [show 109 = 40 + 69 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_8]
  rw [show 69 = 40 + 29 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_9]
  exact hPK_o4_10
private theorem row_o4_ok : rowCheck cell8.lo cell8.hi 1 (cell8.ones 4) = true := by
  change rowCheck 2031 2340 1 ⟨192, 261, 84, 84, 40, 3, 195727⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1595, 1650, 1705, 1760, 1814, 1867, 1919, 1970, 2020, 2069, 2117, 2164, 2210, 2255, 2299, 2342, 2384, 2425, 2465, 2504, 2542, 2579, 2615, 2650, 2684, 2717, 2749, 2780, 2810, 2839, 2867, 2894, 2920, 2945, 2969, 2992, 3014, 3035, 3055, 3074, 3092, 3109, 3125, 3140, 3154, 3167, 3179, 3190, 3200, 3209, 3217, 3224, 3230, 3235, 3239, 3242, 3244]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101, 2148, 2196, 2244, 2293, 2342, 2392, 2442, 2493, 2544, 2596, 2648, 2701, 2754, 2808, 2862, 2917, 2972, 3028, 3084, 3141, 3198]
private theorem hMF_o6 : cFastB 112 112 54 459 112 112 = 3245 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 3245 = 56 := by decide +kernel
private theorem hML_o6 : buildCMid 112 112 54 459 (nmin (347 + 1) 112) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 8 3245 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 347 112 112 54 = (947540, 190049915, 68792790) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 255 112 112 54 50 298 0 = 358828 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 255 112 112 54 50 248 358828 = 2778453 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 255 112 112 54 50 198 2778453 = 9610573 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 255 112 112 54 50 148 9610573 = 23137423 := by decide +kernel
private theorem hTR_o6_4 : triRankChunk 255 112 112 54 50 98 23137423 = 44549469 := by decide +kernel
private theorem hTR_o6_5 : triRankChunk 255 112 112 54 50 48 44549469 = 65535629 := by decide +kernel
private theorem hTR_o6_6 : triRankChunk 255 112 112 54 48 0 65535629 = 69842729 := by decide +kernel
private theorem hTR_o6 : triRankFastB 255 347 112 112 54 = 69842729 := by
  apply triRankFastB_of_chunk
  rw [show 347 + 1 = 50 + 298 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 298 = 50 + 248 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 248 = 50 + 198 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  rw [show 198 = 50 + 148 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_3]
  rw [show 148 = 50 + 98 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_4]
  rw [show 98 = 50 + 48 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_5]
  exact hTR_o6_6
private theorem hPK_o6_0 : pluckerChunk 347 112 112 54 459 8 56 cML_o6 rIL_o6 3245 28 543 0 0 = (698050, 7670776) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 347 112 112 54 459 8 56 cML_o6 rIL_o6 3245 28 515 698050 7670776 = (4973993, 66368355) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 347 112 112 54 459 8 56 cML_o6 rIL_o6 3245 28 487 4973993 66368355 = (15689821, 246753726) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 347 112 112 54 459 8 56 cML_o6 rIL_o6 3245 28 459 15689821 246753726 = (35143213, 637471631) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 347 112 112 54 459 8 56 cML_o6 rIL_o6 3245 28 431 35143213 637471631 = (59071446, 1330653448) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 347 112 112 54 459 8 56 cML_o6 rIL_o6 3245 28 403 59071446 1330653448 = (81221829, 2396846917) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 347 112 112 54 459 8 56 cML_o6 rIL_o6 3245 28 375 81221829 2396846917 = (101107861, 3842827273) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 347 112 112 54 459 8 56 cML_o6 rIL_o6 3245 28 347 101107861 3842827273 = (118490149, 5583047069) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 347 112 112 54 459 8 56 cML_o6 rIL_o6 3245 28 319 118490149 5583047069 = (133328427, 7482562771) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 347 112 112 54 459 8 56 cML_o6 rIL_o6 3245 28 291 133328427 7482562771 = (145622625, 9398916441) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 347 112 112 54 459 8 56 cML_o6 rIL_o6 3245 28 263 145622625 9398916441 = (155372743, 11189639599) := by decide +kernel
private theorem hPK_o6_11 : pluckerChunk 347 112 112 54 459 8 56 cML_o6 rIL_o6 3245 28 235 155372743 11189639599 = (162578781, 12712263765) := by decide +kernel
private theorem hPK_o6_12 : pluckerChunk 347 112 112 54 459 8 56 cML_o6 rIL_o6 3245 28 207 162578781 12712263765 = (167262093, 13829732980) := by decide +kernel
private theorem hPK_o6_13 : pluckerChunk 347 112 112 54 459 8 56 cML_o6 rIL_o6 3245 28 179 167262093 13829732980 = (169688587, 14474492201) := by decide +kernel
private theorem hPK_o6_14 : pluckerChunk 347 112 112 54 459 8 56 cML_o6 rIL_o6 3245 28 151 169688587 14474492201 = (170472209, 14704464990) := by decide +kernel
private theorem hPK_o6_15 : pluckerChunk 347 112 112 54 459 8 56 cML_o6 rIL_o6 3245 28 123 170472209 14704464990 = (170524568, 14721298729) := by decide +kernel
private theorem hPK_o6_16 : pluckerChunk 347 112 112 54 459 8 56 cML_o6 rIL_o6 3245 28 95 170524568 14721298729 = (170524568, 14721298729) := by decide +kernel
private theorem hPK_o6_17 : pluckerChunk 347 112 112 54 459 8 56 cML_o6 rIL_o6 3245 28 67 170524568 14721298729 = (170524568, 14721298729) := by decide +kernel
private theorem hPK_o6_18 : pluckerChunk 347 112 112 54 459 8 56 cML_o6 rIL_o6 3245 28 39 170524568 14721298729 = (170524568, 14721298729) := by decide +kernel
private theorem hPK_o6_19 : pluckerChunk 347 112 112 54 459 8 56 cML_o6 rIL_o6 3245 28 11 170524568 14721298729 = (170524568, 14721298729) := by decide +kernel
private theorem hPK_o6_20 : pluckerChunk 347 112 112 54 459 8 56 cML_o6 rIL_o6 3245 11 0 170524568 14721298729 = (170524568, 14721298729) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 347 112 112 54 459 8 = (170524568, 14721298729) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 112 + 459 = 28 + 543 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 543 = 28 + 515 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 515 = 28 + 487 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 487 = 28 + 459 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 459 = 28 + 431 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 431 = 28 + 403 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 403 = 28 + 375 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 375 = 28 + 347 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 347 = 28 + 319 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 319 = 28 + 291 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  rw [show 291 = 28 + 263 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_10]
  rw [show 263 = 28 + 235 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_11]
  rw [show 235 = 28 + 207 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_12]
  rw [show 207 = 28 + 179 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_13]
  rw [show 179 = 28 + 151 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_14]
  rw [show 151 = 28 + 123 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_15]
  rw [show 123 = 28 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_16]
  rw [show 95 = 28 + 67 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_17]
  rw [show 67 = 28 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_18]
  rw [show 39 = 28 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_19]
  exact hPK_o6_20
private theorem row_o6_ok : rowCheck cell8.lo cell8.hi 1 (cell8.ones 6) = true := by
  change rowCheck 2031 2340 1 ⟨255, 347, 112, 112, 54, 8, 75645⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1377, 1428, 1479, 1530, 1581, 1632, 1683, 1733, 1782, 1830, 1877, 1923, 1968, 2012, 2055, 2097, 2138, 2178, 2217, 2255, 2292, 2328, 2363, 2397, 2430, 2462, 2493, 2523, 2552, 2580, 2607, 2633, 2658, 2682, 2705, 2727, 2748, 2768, 2787, 2805, 2822, 2838, 2853, 2867, 2880, 2892, 2903, 2913, 2922, 2930, 2937, 2943, 2948, 2952, 2955, 2957]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852, 1896, 1941, 1986, 2032, 2078, 2125, 2172, 2220, 2268, 2317, 2366, 2416, 2466, 2517, 2568, 2620, 2672, 2725, 2778, 2832, 2886, 2941]
private theorem hMF_o7 : cFastB 107 107 50 436 107 107 = 2958 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 2958 = 54 := by decide +kernel
private theorem hML_o7 : buildCMid 107 107 50 436 (nmin (329 + 1) 107) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 2958 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 329 107 107 50 = (817887, 155685949, 56623600) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 242 107 107 50 50 280 0 = 357780 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 242 107 107 50 50 230 357780 = 2730144 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 242 107 107 50 50 180 2730144 = 9367317 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 242 107 107 50 50 130 9367317 = 22373307 := by decide +kernel
private theorem hTR_o7_4 : triRankChunk 242 107 107 50 50 80 22373307 = 42141360 := by decide +kernel
private theorem hTR_o7_5 : triRankChunk 242 107 107 50 50 30 42141360 = 56128572 := by decide +kernel
private theorem hTR_o7_6 : triRankChunk 242 107 107 50 30 0 56128572 = 57221012 := by decide +kernel
private theorem hTR_o7 : triRankFastB 242 329 107 107 50 = 57221012 := by
  apply triRankFastB_of_chunk
  rw [show 329 + 1 = 50 + 280 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 280 = 50 + 230 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 230 = 50 + 180 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  rw [show 180 = 50 + 130 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_3]
  rw [show 130 = 50 + 80 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_4]
  rw [show 80 = 50 + 30 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_5]
  exact hTR_o7_6
private theorem hPK_o7_0 : pluckerChunk 329 107 107 50 436 7 54 cML_o7 rIL_o7 2958 28 515 0 0 = (661755, 6610541) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 329 107 107 50 436 7 54 cML_o7 rIL_o7 2958 28 487 661755 6610541 = (4704815, 58082881) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 329 107 107 50 436 7 54 cML_o7 rIL_o7 2958 28 459 4704815 58082881 = (14804580, 218110993) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 329 107 107 50 436 7 54 cML_o7 rIL_o7 2958 28 431 14804580 218110993 = (32913095, 567061657) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 329 107 107 50 436 7 54 cML_o7 rIL_o7 2958 28 403 32913095 567061657 = (53325369, 1185314215) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 329 107 107 50 436 7 54 cML_o7 rIL_o7 2958 28 375 53325369 1185314215 = (72028257, 2129816938) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 329 107 107 50 436 7 54 cML_o7 rIL_o7 2958 28 347 72028257 2129816938 = (88599773, 3387829466) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 329 107 107 50 436 7 54 cML_o7 rIL_o7 2958 28 319 88599773 3387829466 = (102868489, 4865860608) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 329 107 107 50 436 7 54 cML_o7 rIL_o7 2958 28 291 102868489 4865860608 = (114818133, 6436782422) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 329 107 107 50 436 7 54 cML_o7 rIL_o7 2958 28 263 114818133 6436782422 = (124448705, 7970726876) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 329 107 107 50 436 7 54 cML_o7 rIL_o7 2958 28 235 124448705 7970726876 = (131760205, 9337825938) := by decide +kernel
private theorem hPK_o7_11 : pluckerChunk 329 107 107 50 436 7 54 cML_o7 rIL_o7 2958 28 207 131760205 9337825938 = (136754964, 10408747454) := by decide +kernel
private theorem hPK_o7_12 : pluckerChunk 329 107 107 50 436 7 54 cML_o7 rIL_o7 2958 28 179 136754964 10408747454 = (139561565, 11086474816) := by decide +kernel
private theorem hPK_o7_13 : pluckerChunk 329 107 107 50 436 7 54 cML_o7 rIL_o7 2958 28 151 139561565 11086474816 = (140645522, 11377808177) := by decide +kernel
private theorem hPK_o7_14 : pluckerChunk 329 107 107 50 436 7 54 cML_o7 rIL_o7 2958 28 123 140645522 11377808177 = (140785961, 11419408238) := by decide +kernel
private theorem hPK_o7_15 : pluckerChunk 329 107 107 50 436 7 54 cML_o7 rIL_o7 2958 28 95 140785961 11419408238 = (140785961, 11419408238) := by decide +kernel
private theorem hPK_o7_16 : pluckerChunk 329 107 107 50 436 7 54 cML_o7 rIL_o7 2958 28 67 140785961 11419408238 = (140785961, 11419408238) := by decide +kernel
private theorem hPK_o7_17 : pluckerChunk 329 107 107 50 436 7 54 cML_o7 rIL_o7 2958 28 39 140785961 11419408238 = (140785961, 11419408238) := by decide +kernel
private theorem hPK_o7_18 : pluckerChunk 329 107 107 50 436 7 54 cML_o7 rIL_o7 2958 28 11 140785961 11419408238 = (140785961, 11419408238) := by decide +kernel
private theorem hPK_o7_19 : pluckerChunk 329 107 107 50 436 7 54 cML_o7 rIL_o7 2958 11 0 140785961 11419408238 = (140785961, 11419408238) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 329 107 107 50 436 7 = (140785961, 11419408238) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 107 + 436 = 28 + 515 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 515 = 28 + 487 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 487 = 28 + 459 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 459 = 28 + 431 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 431 = 28 + 403 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 403 = 28 + 375 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 375 = 28 + 347 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 347 = 28 + 319 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 319 = 28 + 291 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 291 = 28 + 263 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  rw [show 263 = 28 + 235 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_10]
  rw [show 235 = 28 + 207 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_11]
  rw [show 207 = 28 + 179 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_12]
  rw [show 179 = 28 + 151 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_13]
  rw [show 151 = 28 + 123 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_14]
  rw [show 123 = 28 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_15]
  rw [show 95 = 28 + 67 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_16]
  rw [show 67 = 28 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_17]
  rw [show 39 = 28 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_18]
  exact hPK_o7_19
private theorem row_o7_ok : rowCheck cell8.lo cell8.hi 1 (cell8.ones 7) = true := by
  change rowCheck 2031 2340 1 ⟨242, 329, 107, 107, 50, 7, 112536⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1377, 1428, 1479, 1530, 1581, 1632, 1683, 1733, 1782, 1830, 1877, 1923, 1968, 2012, 2055, 2097, 2138, 2178, 2217, 2255, 2292, 2328, 2363, 2397, 2430, 2462, 2493, 2523, 2552, 2580, 2607, 2633, 2658, 2682, 2705, 2727, 2748, 2768, 2787, 2805, 2822, 2838, 2853, 2867, 2880, 2892, 2903, 2913, 2922, 2930, 2937, 2943, 2948, 2952, 2955, 2957]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852, 1896, 1941, 1986, 2032, 2078, 2125, 2172, 2220, 2268, 2317, 2366, 2416, 2466, 2517, 2568, 2620, 2672, 2725, 2778, 2832, 2886, 2941]
private theorem hMF_o8 : cFastB 107 107 50 436 107 107 = 2958 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 2958 = 54 := by decide +kernel
private theorem hML_o8 : buildCMid 107 107 50 436 (nmin (329 + 1) 107) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 7 2958 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 329 107 107 50 = (817887, 155685949, 56623600) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 242 107 107 50 50 280 0 = 357780 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 242 107 107 50 50 230 357780 = 2730144 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 242 107 107 50 50 180 2730144 = 9367317 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 242 107 107 50 50 130 9367317 = 22373307 := by decide +kernel
private theorem hTR_o8_4 : triRankChunk 242 107 107 50 50 80 22373307 = 42141360 := by decide +kernel
private theorem hTR_o8_5 : triRankChunk 242 107 107 50 50 30 42141360 = 56128572 := by decide +kernel
private theorem hTR_o8_6 : triRankChunk 242 107 107 50 30 0 56128572 = 57221012 := by decide +kernel
private theorem hTR_o8 : triRankFastB 242 329 107 107 50 = 57221012 := by
  apply triRankFastB_of_chunk
  rw [show 329 + 1 = 50 + 280 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 280 = 50 + 230 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 230 = 50 + 180 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  rw [show 180 = 50 + 130 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_3]
  rw [show 130 = 50 + 80 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_4]
  rw [show 80 = 50 + 30 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_5]
  exact hTR_o8_6
private theorem hPK_o8_0 : pluckerChunk 329 107 107 50 436 7 54 cML_o8 rIL_o8 2958 28 515 0 0 = (661755, 6610541) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 329 107 107 50 436 7 54 cML_o8 rIL_o8 2958 28 487 661755 6610541 = (4704815, 58082881) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 329 107 107 50 436 7 54 cML_o8 rIL_o8 2958 28 459 4704815 58082881 = (14804580, 218110993) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 329 107 107 50 436 7 54 cML_o8 rIL_o8 2958 28 431 14804580 218110993 = (32913095, 567061657) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 329 107 107 50 436 7 54 cML_o8 rIL_o8 2958 28 403 32913095 567061657 = (53325369, 1185314215) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 329 107 107 50 436 7 54 cML_o8 rIL_o8 2958 28 375 53325369 1185314215 = (72028257, 2129816938) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 329 107 107 50 436 7 54 cML_o8 rIL_o8 2958 28 347 72028257 2129816938 = (88599773, 3387829466) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 329 107 107 50 436 7 54 cML_o8 rIL_o8 2958 28 319 88599773 3387829466 = (102868489, 4865860608) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 329 107 107 50 436 7 54 cML_o8 rIL_o8 2958 28 291 102868489 4865860608 = (114818133, 6436782422) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 329 107 107 50 436 7 54 cML_o8 rIL_o8 2958 28 263 114818133 6436782422 = (124448705, 7970726876) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 329 107 107 50 436 7 54 cML_o8 rIL_o8 2958 28 235 124448705 7970726876 = (131760205, 9337825938) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 329 107 107 50 436 7 54 cML_o8 rIL_o8 2958 28 207 131760205 9337825938 = (136754964, 10408747454) := by decide +kernel
private theorem hPK_o8_12 : pluckerChunk 329 107 107 50 436 7 54 cML_o8 rIL_o8 2958 28 179 136754964 10408747454 = (139561565, 11086474816) := by decide +kernel
private theorem hPK_o8_13 : pluckerChunk 329 107 107 50 436 7 54 cML_o8 rIL_o8 2958 28 151 139561565 11086474816 = (140645522, 11377808177) := by decide +kernel
private theorem hPK_o8_14 : pluckerChunk 329 107 107 50 436 7 54 cML_o8 rIL_o8 2958 28 123 140645522 11377808177 = (140785961, 11419408238) := by decide +kernel
private theorem hPK_o8_15 : pluckerChunk 329 107 107 50 436 7 54 cML_o8 rIL_o8 2958 28 95 140785961 11419408238 = (140785961, 11419408238) := by decide +kernel
private theorem hPK_o8_16 : pluckerChunk 329 107 107 50 436 7 54 cML_o8 rIL_o8 2958 28 67 140785961 11419408238 = (140785961, 11419408238) := by decide +kernel
private theorem hPK_o8_17 : pluckerChunk 329 107 107 50 436 7 54 cML_o8 rIL_o8 2958 28 39 140785961 11419408238 = (140785961, 11419408238) := by decide +kernel
private theorem hPK_o8_18 : pluckerChunk 329 107 107 50 436 7 54 cML_o8 rIL_o8 2958 28 11 140785961 11419408238 = (140785961, 11419408238) := by decide +kernel
private theorem hPK_o8_19 : pluckerChunk 329 107 107 50 436 7 54 cML_o8 rIL_o8 2958 11 0 140785961 11419408238 = (140785961, 11419408238) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 329 107 107 50 436 7 = (140785961, 11419408238) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 107 + 436 = 28 + 515 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 515 = 28 + 487 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 487 = 28 + 459 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 459 = 28 + 431 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 431 = 28 + 403 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 403 = 28 + 375 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 375 = 28 + 347 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 347 = 28 + 319 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 319 = 28 + 291 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 291 = 28 + 263 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 263 = 28 + 235 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  rw [show 235 = 28 + 207 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_11]
  rw [show 207 = 28 + 179 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_12]
  rw [show 179 = 28 + 151 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_13]
  rw [show 151 = 28 + 123 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_14]
  rw [show 123 = 28 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_15]
  rw [show 95 = 28 + 67 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_16]
  rw [show 67 = 28 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_17]
  rw [show 39 = 28 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_18]
  exact hPK_o8_19
private theorem row_o8_ok : rowCheck cell8.lo cell8.hi 1 (cell8.ones 8) = true := by
  change rowCheck 2031 2340 1 ⟨242, 329, 107, 107, 50, 7, 112536⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1274, 1323, 1372, 1421, 1470, 1519, 1568, 1616, 1663, 1709, 1754, 1798, 1841, 1883, 1924, 1964, 2003, 2041, 2078, 2114, 2149, 2183, 2216, 2248, 2279, 2309, 2338, 2366, 2393, 2419, 2444, 2468, 2491, 2513, 2534, 2554, 2573, 2591, 2608, 2624, 2639, 2653, 2666, 2678, 2689, 2699, 2708, 2716, 2723, 2729, 2734, 2738, 2741, 2743]
private def rIL_o9 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138, 1172, 1207, 1242, 1278, 1314, 1351, 1388, 1426, 1464, 1503, 1542, 1582, 1622, 1663, 1704, 1746, 1788, 1831, 1874, 1918, 1962, 2007, 2052, 2098, 2144, 2191, 2238, 2286, 2334, 2383, 2432, 2482, 2532, 2583, 2634, 2686, 2738]
private theorem hMF_o9 : cFastB 103 103 48 421 103 103 = 2744 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 2744 = 52 := by decide +kernel
private theorem hML_o9 : buildCMid 103 103 48 421 (nmin (318 + 1) 103) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 3 2744 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 318 103 103 48 = (734020, 134977360, 48909840) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 234 103 103 48 50 269 0 = 338030 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 234 103 103 48 50 219 338030 = 2614780 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 234 103 103 48 50 169 2614780 = 8998535 := by decide +kernel
private theorem hTR_o9_3 : triRankChunk 234 103 103 48 50 119 8998535 = 21448805 := by decide +kernel
private theorem hTR_o9_4 : triRankChunk 234 103 103 48 50 69 21448805 = 39606210 := by decide +kernel
private theorem hTR_o9_5 : triRankChunk 234 103 103 48 50 19 39606210 = 49432460 := by decide +kernel
private theorem hTR_o9_6 : triRankChunk 234 103 103 48 19 0 49432460 = 49725725 := by decide +kernel
private theorem hTR_o9 : triRankFastB 234 318 103 103 48 = 49725725 := by
  apply triRankFastB_of_chunk
  rw [show 318 + 1 = 50 + 269 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 269 = 50 + 219 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  rw [show 219 = 50 + 169 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_2]
  rw [show 169 = 50 + 119 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_3]
  rw [show 119 = 50 + 69 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_4]
  rw [show 69 = 50 + 19 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_5]
  exact hTR_o9_6
private theorem hPK_o9_0 : pluckerChunk 318 103 103 48 421 3 52 cML_o9 rIL_o9 2744 28 496 0 0 = (646810, 3874166) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 318 103 103 48 421 3 52 cML_o9 rIL_o9 2744 28 468 646810 3874166 = (4593977, 38343422) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 318 103 103 48 421 3 52 cML_o9 rIL_o9 2744 28 440 4593977 38343422 = (14440069, 155017165) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 318 103 103 48 421 3 52 cML_o9 rIL_o9 2744 28 412 14440069 155017165 = (31721063, 423560055) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 318 103 103 48 421 3 52 cML_o9 rIL_o9 2744 28 384 31721063 423560055 = (50241974, 917362638) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 318 103 103 48 421 3 52 cML_o9 rIL_o9 2744 28 356 50241974 917362638 = (67262446, 1695748120) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 318 103 103 48 421 3 52 cML_o9 rIL_o9 2744 28 328 67262446 1695748120 = (82340174, 2760976801) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 318 103 103 48 421 3 52 cML_o9 rIL_o9 2744 28 300 82340174 2760976801 = (95286253, 4032673568) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 318 103 103 48 421 3 52 cML_o9 rIL_o9 2744 28 272 95286253 4032673568 = (106081037, 5393642716) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 318 103 103 48 421 3 52 cML_o9 rIL_o9 2744 28 244 106081037 5393642716 = (114724525, 6723411800) := by decide +kernel
private theorem hPK_o9_10 : pluckerChunk 318 103 103 48 421 3 52 cML_o9 rIL_o9 2744 28 216 114724525 6723411800 = (121216717, 7901508244) := by decide +kernel
private theorem hPK_o9_11 : pluckerChunk 318 103 103 48 421 3 52 cML_o9 rIL_o9 2744 28 188 121216717 7901508244 = (125565892, 8809321455) := by decide +kernel
private theorem hPK_o9_12 : pluckerChunk 318 103 103 48 421 3 52 cML_o9 rIL_o9 2744 28 160 125565892 8809321455 = (127929148, 9366102290) := by decide +kernel
private theorem hPK_o9_13 : pluckerChunk 318 103 103 48 421 3 52 cML_o9 rIL_o9 2744 28 132 127929148 9366102290 = (128767132, 9586272020) := by decide +kernel
private theorem hPK_o9_14 : pluckerChunk 318 103 103 48 421 3 52 cML_o9 rIL_o9 2744 28 104 128767132 9586272020 = (128845298, 9608928060) := by decide +kernel
private theorem hPK_o9_15 : pluckerChunk 318 103 103 48 421 3 52 cML_o9 rIL_o9 2744 28 76 128845298 9608928060 = (128845298, 9608928060) := by decide +kernel
private theorem hPK_o9_16 : pluckerChunk 318 103 103 48 421 3 52 cML_o9 rIL_o9 2744 28 48 128845298 9608928060 = (128845298, 9608928060) := by decide +kernel
private theorem hPK_o9_17 : pluckerChunk 318 103 103 48 421 3 52 cML_o9 rIL_o9 2744 28 20 128845298 9608928060 = (128845298, 9608928060) := by decide +kernel
private theorem hPK_o9_18 : pluckerChunk 318 103 103 48 421 3 52 cML_o9 rIL_o9 2744 20 0 128845298 9608928060 = (128845298, 9608928060) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 318 103 103 48 421 3 = (128845298, 9608928060) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 103 + 421 = 28 + 496 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 496 = 28 + 468 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 468 = 28 + 440 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 440 = 28 + 412 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 412 = 28 + 384 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 384 = 28 + 356 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 356 = 28 + 328 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 328 = 28 + 300 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  rw [show 300 = 28 + 272 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_8]
  rw [show 272 = 28 + 244 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_9]
  rw [show 244 = 28 + 216 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_10]
  rw [show 216 = 28 + 188 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_11]
  rw [show 188 = 28 + 160 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_12]
  rw [show 160 = 28 + 132 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_13]
  rw [show 132 = 28 + 104 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_14]
  rw [show 104 = 28 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_15]
  rw [show 76 = 28 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_16]
  rw [show 48 = 28 + 20 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_17]
  exact hPK_o9_18
private theorem row_o9_ok : rowCheck cell8.lo cell8.hi 1 (cell8.ones 9) = true := by
  change rowCheck 2031 2340 1 ⟨234, 318, 103, 103, 48, 3, 1577⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 164, 177, 189, 200, 210, 219, 227, 234, 240, 245, 249, 252, 254]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253]
private theorem hMF_h0 : cFastB 30 30 14 121 30 30 = 255 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 255 = 15 := by decide +kernel
private theorem hML_h0 : buildCMid 30 30 14 121 (nmin (91 + 1) 30) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 255 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 91 30 30 14 = (19635, 1035215, 377970) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 67 30 30 14 80 12 0 = 362486 := by decide +kernel
private theorem hTR_h0_1 : triRankChunk 67 30 30 14 12 0 362486 = 383871 := by decide +kernel
private theorem hTR_h0 : triRankFastB 67 91 30 30 14 = 383871 := by
  apply triRankFastB_of_chunk
  rw [show 91 + 1 = 80 + 12 by decide, triRankChunk_add, Nat.zero_add, hTR_h0_0]
  exact hTR_h0_1
private theorem hPK_h0_0 : pluckerChunk 91 30 30 14 121 1 15 cML_h0 rIL_h0 255 40 111 0 0 = (377841, 2163988) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 91 30 30 14 121 1 15 cML_h0 rIL_h0 255 40 71 377841 2163988 = (871740, 14951386) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 91 30 30 14 121 1 15 cML_h0 rIL_h0 255 40 31 871740 14951386 = (983220, 21495263) := by decide +kernel
private theorem hPK_h0_3 : pluckerChunk 91 30 30 14 121 1 15 cML_h0 rIL_h0 255 31 0 983220 21495263 = (983220, 21495263) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 91 30 30 14 121 1 = (983220, 21495263) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 30 + 121 = 40 + 111 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 111 = 40 + 71 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  rw [show 71 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_2]
  exact hPK_h0_3
private theorem row_h0_ok : rowCheck cell8.lo cell8.hi 2 (cell8.h0) = true := by
  change rowCheck 2031 2340 2 ⟨67, 91, 30, 30, 14, 1, 76⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

theorem window8_ok : windowCheck cell8 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h0_ok

private def cML_z0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 573, 599, 624, 648, 671, 693, 714, 734, 753, 771, 788, 804, 819, 833, 846, 858, 869, 879, 888, 896, 903, 909, 914, 918, 921, 923]
private def rIL_z0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916]
private theorem hMF_z0 : cFastB 59 59 27 244 59 59 = 924 := by decide +kernel
private theorem hsB_z0 : Nat.sqrt 924 = 30 := by decide +kernel
private theorem hML_z0 : buildCMid 59 59 27 244 (nmin (185 + 1) 59) 0 = cML_z0 := by decide +kernel
private theorem hRL_z0 : buildRInf 8 924 200 1 = rIL_z0 := by decide +kernel
private theorem hPK_z0_0 : pluckerChunk 185 59 59 27 244 8 30 cML_z0 rIL_z0 924 40 263 0 0 = (948801, 11399295) := by decide +kernel
private theorem hPK_z0_1 : pluckerChunk 185 59 59 27 244 8 30 cML_z0 rIL_z0 924 40 223 948801 11399295 = (5378624, 96705369) := by decide +kernel
private theorem hPK_z0_2 : pluckerChunk 185 59 59 27 244 8 30 cML_z0 rIL_z0 924 40 183 5378624 96705369 = (9300139, 289762611) := by decide +kernel
private theorem hPK_z0_3 : pluckerChunk 185 59 59 27 244 8 30 cML_z0 rIL_z0 924 40 143 9300139 289762611 = (11746619, 505963131) := by decide +kernel
private theorem hPK_z0_4 : pluckerChunk 185 59 59 27 244 8 30 cML_z0 rIL_z0 924 40 103 11746619 505963131 = (12730369, 629661171) := by decide +kernel
private theorem hPK_z0_5 : pluckerChunk 185 59 59 27 244 8 30 cML_z0 rIL_z0 924 40 63 12730369 629661171 = (12799505, 640593339) := by decide +kernel
private theorem hPK_z0_6 : pluckerChunk 185 59 59 27 244 8 30 cML_z0 rIL_z0 924 40 23 12799505 640593339 = (12799505, 640593339) := by decide +kernel
private theorem hPK_z0_7 : pluckerChunk 185 59 59 27 244 8 30 cML_z0 rIL_z0 924 23 0 12799505 640593339 = (12799505, 640593339) := by decide +kernel
private theorem hPK_z0 : pluckerUGFast 185 59 59 27 244 8 = (12799505, 640593339) := by
  apply pluckerUGFast_of_chunk hMF_z0 hsB_z0 hML_z0 hRL_z0
  rw [show 59 + 244 = 40 + 263 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_0]
  rw [show 263 = 40 + 223 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_1]
  rw [show 223 = 40 + 183 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_2]
  rw [show 183 = 40 + 143 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_3]
  rw [show 143 = 40 + 103 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_4]
  rw [show 103 = 40 + 63 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_5]
  rw [show 63 = 40 + 23 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_6]
  exact hPK_z0_7
private def cML_v0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 573, 599, 624, 648, 671, 693, 714, 734, 753, 771, 788, 804, 819, 833, 846, 858, 869, 879, 888, 896, 903, 909, 914, 918, 921, 923]
private def rIL_v0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919]
private theorem hMF_v0 : cFastB 59 59 27 244 59 59 = 924 := by decide +kernel
private theorem hsB_v0 : Nat.sqrt 924 = 30 := by decide +kernel
private theorem hML_v0 : buildCMid 59 59 27 244 (nmin (185 + 1) 59) 0 = cML_v0 := by decide +kernel
private theorem hRL_v0 : buildRInf 43 924 200 1 = rIL_v0 := by decide +kernel
private theorem hTS_v0 : triStatsFast 185 59 59 27 = (144606, 15436960, 5502140) := by decide +kernel
private theorem hTR_v0_0 : triRankChunk 136 59 59 27 80 106 0 = 775054 := by decide +kernel
private theorem hTR_v0_1 : triRankChunk 136 59 59 27 80 26 775054 = 5334574 := by decide +kernel
private theorem hTR_v0_2 : triRankChunk 136 59 59 27 26 0 5334574 = 5718685 := by decide +kernel
private theorem hTR_v0 : triRankFastB 136 185 59 59 27 = 5718685 := by
  apply triRankFastB_of_chunk
  rw [show 185 + 1 = 80 + 106 by decide, triRankChunk_add, Nat.zero_add, hTR_v0_0]
  rw [show 106 = 80 + 26 by decide, triRankChunk_add, Nat.zero_add, hTR_v0_1]
  exact hTR_v0_2
private theorem hPK_v0_0 : pluckerChunk 185 59 59 27 244 43 30 cML_v0 rIL_v0 924 40 263 0 0 = (740551, 34825215) := by decide +kernel
private theorem hPK_v0_1 : pluckerChunk 185 59 59 27 244 43 30 cML_v0 rIL_v0 924 40 223 740551 34825215 = (3995522, 216772770) := by decide +kernel
private theorem hPK_v0_2 : pluckerChunk 185 59 59 27 244 43 30 cML_v0 rIL_v0 924 40 183 3995522 216772770 = (6412442, 433657010) := by decide +kernel
private theorem hPK_v0_3 : pluckerChunk 185 59 59 27 244 43 30 cML_v0 rIL_v0 924 40 143 6412442 433657010 = (7357523, 554293315) := by decide +kernel
private theorem hPK_v0_4 : pluckerChunk 185 59 59 27 244 43 30 cML_v0 rIL_v0 924 40 103 7357523 554293315 = (7395944, 560505706) := by decide +kernel
private theorem hPK_v0_5 : pluckerChunk 185 59 59 27 244 43 30 cML_v0 rIL_v0 924 40 63 7395944 560505706 = (7395944, 560505706) := by decide +kernel
private theorem hPK_v0_6 : pluckerChunk 185 59 59 27 244 43 30 cML_v0 rIL_v0 924 40 23 7395944 560505706 = (7395944, 560505706) := by decide +kernel
private theorem hPK_v0_7 : pluckerChunk 185 59 59 27 244 43 30 cML_v0 rIL_v0 924 23 0 7395944 560505706 = (7395944, 560505706) := by decide +kernel
private theorem hPK_v0 : pluckerUGFast 185 59 59 27 244 43 = (7395944, 560505706) := by
  apply pluckerUGFast_of_chunk hMF_v0 hsB_v0 hML_v0 hRL_v0
  rw [show 59 + 244 = 40 + 263 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_0]
  rw [show 263 = 40 + 223 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_1]
  rw [show 223 = 40 + 183 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_2]
  rw [show 183 = 40 + 143 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_3]
  rw [show 143 = 40 + 103 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_4]
  rw [show 103 = 40 + 63 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_5]
  rw [show 63 = 40 + 23 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_6]
  exact hPK_v0_7

theorem proof8stage0 :
    skewCheck cell8.lo cell8.hi 25000 8 ⟨136, 185, 59, 59, 27, 43, 131⟩ = true := by
  change skewCheck 2031 2340 25000 8 ⟨136, 185, 59, 59, 27, 43, 131⟩ = true
  exact skewCheck_of_vals hTS_v0 hTR_v0 hPK_z0 hPK_v0 (by decide +kernel)

private def cML_z1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 532, 556, 579, 601, 622, 642, 661, 679, 696, 712, 727, 741, 754, 766, 777, 787, 796, 804, 811, 817, 822, 826, 829, 831]
private def rIL_z1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308, 331, 354, 378, 402, 427, 452, 478, 504, 531, 558, 586, 614, 643, 672, 702, 732, 763, 794, 826]
private theorem hMF_z1 : cFastB 56 56 25 231 56 56 = 832 := by decide +kernel
private theorem hsB_z1 : Nat.sqrt 832 = 28 := by decide +kernel
private theorem hML_z1 : buildCMid 56 56 25 231 (nmin (175 + 1) 56) 0 = cML_z1 := by decide +kernel
private theorem hRL_z1 : buildRInf 11 832 200 1 = rIL_z1 := by decide +kernel
private theorem hPK_z1_0 : pluckerChunk 175 56 56 25 231 11 28 cML_z1 rIL_z1 832 40 247 0 0 = (871451, 13087541) := by decide +kernel
private theorem hPK_z1_1 : pluckerChunk 175 56 56 25 231 11 28 cML_z1 rIL_z1 832 40 207 871451 13087541 = (4604183, 102366358) := by decide +kernel
private theorem hPK_z1_2 : pluckerChunk 175 56 56 25 231 11 28 cML_z1 rIL_z1 832 40 167 4604183 102366358 = (7580126, 272842363) := by decide +kernel
private theorem hPK_z1_3 : pluckerChunk 175 56 56 25 231 11 28 cML_z1 rIL_z1 832 40 127 7580126 272842363 = (9224926, 431128083) := by decide +kernel
private theorem hPK_z1_4 : pluckerChunk 175 56 56 25 231 11 28 cML_z1 rIL_z1 832 40 87 9224926 431128083 = (9628552, 484195713) := by decide +kernel
private theorem hPK_z1_5 : pluckerChunk 175 56 56 25 231 11 28 cML_z1 rIL_z1 832 40 47 9628552 484195713 = (9629271, 484316011) := by decide +kernel
private theorem hPK_z1_6 : pluckerChunk 175 56 56 25 231 11 28 cML_z1 rIL_z1 832 40 7 9629271 484316011 = (9629271, 484316011) := by decide +kernel
private theorem hPK_z1_7 : pluckerChunk 175 56 56 25 231 11 28 cML_z1 rIL_z1 832 7 0 9629271 484316011 = (9629271, 484316011) := by decide +kernel
private theorem hPK_z1 : pluckerUGFast 175 56 56 25 231 11 = (9629271, 484316011) := by
  apply pluckerUGFast_of_chunk hMF_z1 hsB_z1 hML_z1 hRL_z1
  rw [show 56 + 231 = 40 + 247 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_0]
  rw [show 247 = 40 + 207 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_1]
  rw [show 207 = 40 + 167 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_2]
  rw [show 167 = 40 + 127 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_3]
  rw [show 127 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_4]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_5]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_6]
  exact hPK_z1_7
private def cML_v1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 532, 556, 579, 601, 622, 642, 661, 679, 696, 712, 727, 741, 754, 766, 777, 787, 796, 804, 811, 817, 822, 826, 829, 831]
private def rIL_v1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817]
private theorem hMF_v1 : cFastB 56 56 25 231 56 56 = 832 := by decide +kernel
private theorem hsB_v1 : Nat.sqrt 832 = 28 := by decide +kernel
private theorem hML_v1 : buildCMid 56 56 25 231 (nmin (175 + 1) 56) 0 = cML_v1 := by decide +kernel
private theorem hRL_v1 : buildRInf 34 832 200 1 = rIL_v1 := by decide +kernel
private theorem hTS_v1 : triStatsFast 175 56 56 25 = (123136, 12439440, 4436380) := by decide +kernel
private theorem hTR_v1_0 : triRankChunk 129 56 56 25 80 96 0 = 752602 := by decide +kernel
private theorem hTR_v1_1 : triRankChunk 129 56 56 25 80 16 752602 = 4539212 := by decide +kernel
private theorem hTR_v1_2 : triRankChunk 129 56 56 25 16 0 4539212 = 4635296 := by decide +kernel
private theorem hTR_v1 : triRankFastB 129 175 56 56 25 = 4635296 := by
  apply triRankFastB_of_chunk
  rw [show 175 + 1 = 80 + 96 by decide, triRankChunk_add, Nat.zero_add, hTR_v1_0]
  rw [show 96 = 80 + 16 by decide, triRankChunk_add, Nat.zero_add, hTR_v1_1]
  exact hTR_v1_2
private theorem hPK_v1_0 : pluckerChunk 175 56 56 25 231 34 28 cML_v1 rIL_v1 832 40 247 0 0 = (734601, 27934317) := by decide +kernel
private theorem hPK_v1_1 : pluckerChunk 175 56 56 25 231 34 28 cML_v1 rIL_v1 832 40 207 734601 27934317 = (3738595, 172611400) := by decide +kernel
private theorem hPK_v1_2 : pluckerChunk 175 56 56 25 231 34 28 cML_v1 rIL_v1 832 40 167 3738595 172611400 = (5841915, 347859600) := by decide +kernel
private theorem hPK_v1_3 : pluckerChunk 175 56 56 25 231 34 28 cML_v1 rIL_v1 832 40 127 5841915 347859600 = (6622180, 442186188) := by decide +kernel
private theorem hPK_v1_4 : pluckerChunk 175 56 56 25 231 34 28 cML_v1 rIL_v1 832 40 87 6622180 442186188 = (6643901, 445552138) := by decide +kernel
private theorem hPK_v1_5 : pluckerChunk 175 56 56 25 231 34 28 cML_v1 rIL_v1 832 40 47 6643901 445552138 = (6643901, 445552138) := by decide +kernel
private theorem hPK_v1_6 : pluckerChunk 175 56 56 25 231 34 28 cML_v1 rIL_v1 832 40 7 6643901 445552138 = (6643901, 445552138) := by decide +kernel
private theorem hPK_v1_7 : pluckerChunk 175 56 56 25 231 34 28 cML_v1 rIL_v1 832 7 0 6643901 445552138 = (6643901, 445552138) := by decide +kernel
private theorem hPK_v1 : pluckerUGFast 175 56 56 25 231 34 = (6643901, 445552138) := by
  apply pluckerUGFast_of_chunk hMF_v1 hsB_v1 hML_v1 hRL_v1
  rw [show 56 + 231 = 40 + 247 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_0]
  rw [show 247 = 40 + 207 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_1]
  rw [show 207 = 40 + 167 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_2]
  rw [show 167 = 40 + 127 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_3]
  rw [show 127 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_4]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_5]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_6]
  exact hPK_v1_7

theorem proof8stage1 :
    skewCheck cell8.lo cell8.hi 25000 11 ⟨129, 175, 56, 56, 25, 34, 139⟩ = true := by
  change skewCheck 2031 2340 25000 11 ⟨129, 175, 56, 56, 25, 34, 139⟩ = true
  exact skewCheck_of_vals hTS_v1 hTR_v1 hPK_z1 hPK_v1 (by decide +kernel)

private def cML_z2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 474, 497, 519, 540, 560, 579, 597, 614, 630, 645, 659, 672, 684, 695, 705, 714, 722, 729, 735, 740, 744, 747, 749]
private def rIL_z2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352, 377, 403, 429, 456, 483, 511, 539, 568, 597, 627, 657, 688, 719]
private theorem hMF_z2 : cFastB 53 53 24 219 53 53 = 750 := by decide +kernel
private theorem hsB_z2 : Nat.sqrt 750 = 27 := by decide +kernel
private theorem hML_z2 : buildCMid 53 53 24 219 (nmin (166 + 1) 53) 0 = cML_z2 := by decide +kernel
private theorem hRL_z2 : buildRInf 13 750 200 1 = rIL_z2 := by decide +kernel
private theorem hPK_z2_0 : pluckerChunk 166 53 53 24 219 13 27 cML_z2 rIL_z2 750 40 232 0 0 = (806001, 13719564) := by decide +kernel
private theorem hPK_z2_1 : pluckerChunk 166 53 53 24 219 13 27 cML_z2 rIL_z2 750 40 192 806001 13719564 = (3953319, 100557049) := by decide +kernel
private theorem hPK_z2_2 : pluckerChunk 166 53 53 24 219 13 27 cML_z2 rIL_z2 750 40 152 3953319 100557049 = (6232919, 244290149) := by decide +kernel
private theorem hPK_z2_3 : pluckerChunk 166 53 53 24 219 13 27 cML_z2 rIL_z2 750 40 112 6232919 244290149 = (7312669, 353807997) := by decide +kernel
private theorem hPK_z2_4 : pluckerChunk 166 53 53 24 219 13 27 cML_z2 rIL_z2 750 40 72 7312669 353807997 = (7439204, 370811752) := by decide +kernel
private theorem hPK_z2_5 : pluckerChunk 166 53 53 24 219 13 27 cML_z2 rIL_z2 750 40 32 7439204 370811752 = (7439204, 370811752) := by decide +kernel
private theorem hPK_z2_6 : pluckerChunk 166 53 53 24 219 13 27 cML_z2 rIL_z2 750 32 0 7439204 370811752 = (7439204, 370811752) := by decide +kernel
private theorem hPK_z2 : pluckerUGFast 166 53 53 24 219 13 = (7439204, 370811752) := by
  apply pluckerUGFast_of_chunk hMF_z2 hsB_z2 hML_z2 hRL_z2
  rw [show 53 + 219 = 40 + 232 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_0]
  rw [show 232 = 40 + 192 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_1]
  rw [show 192 = 40 + 152 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_2]
  rw [show 152 = 40 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_3]
  rw [show 112 = 40 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_4]
  rw [show 72 = 40 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_5]
  exact hPK_z2_6
private def cML_v2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 474, 497, 519, 540, 560, 579, 597, 614, 630, 645, 659, 672, 684, 695, 705, 714, 722, 729, 735, 740, 744, 747, 749]
private def rIL_v2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 630, 672, 715]
private theorem hMF_v2 : cFastB 53 53 24 219 53 53 = 750 := by decide +kernel
private theorem hsB_v2 : Nat.sqrt 750 = 27 := by decide +kernel
private theorem hML_v2 : buildCMid 53 53 24 219 (nmin (166 + 1) 53) 0 = cML_v2 := by decide +kernel
private theorem hRL_v2 : buildRInf 27 750 200 1 = rIL_v2 := by decide +kernel
private theorem hTS_v2 : triStatsFast 166 53 53 24 = (105375, 10094750, 3596450) := by decide +kernel
private theorem hTR_v2_0 : triRankChunk 122 53 53 24 80 87 0 = 706242 := by decide +kernel
private theorem hTR_v2_1 : triRankChunk 122 53 53 24 80 7 706242 = 3729346 := by decide +kernel
private theorem hTR_v2_2 : triRankChunk 122 53 53 24 7 0 3729346 = 3739216 := by decide +kernel
private theorem hTR_v2 : triRankFastB 122 166 53 53 24 = 3739216 := by
  apply triRankFastB_of_chunk
  rw [show 166 + 1 = 80 + 87 by decide, triRankChunk_add, Nat.zero_add, hTR_v2_0]
  rw [show 87 = 80 + 7 by decide, triRankChunk_add, Nat.zero_add, hTR_v2_1]
  exact hTR_v2_2
private theorem hPK_v2_0 : pluckerChunk 166 53 53 24 219 27 27 cML_v2 rIL_v2 750 40 232 0 0 = (722701, 22423532) := by decide +kernel
private theorem hPK_v2_1 : pluckerChunk 166 53 53 24 219 27 27 cML_v2 rIL_v2 750 40 192 722701 22423532 = (3451995, 138416891) := by decide +kernel
private theorem hPK_v2_2 : pluckerChunk 166 53 53 24 219 27 27 cML_v2 rIL_v2 750 40 152 3451995 138416891 = (5254755, 280438391) := by decide +kernel
private theorem hPK_v2_3 : pluckerChunk 166 53 53 24 219 27 27 cML_v2 rIL_v2 750 40 112 5254755 280438391 = (5869670, 351649672) := by decide +kernel
private theorem hPK_v2_4 : pluckerChunk 166 53 53 24 219 27 27 cML_v2 rIL_v2 750 40 72 5869670 351649672 = (5878420, 352964700) := by decide +kernel
private theorem hPK_v2_5 : pluckerChunk 166 53 53 24 219 27 27 cML_v2 rIL_v2 750 40 32 5878420 352964700 = (5878420, 352964700) := by decide +kernel
private theorem hPK_v2_6 : pluckerChunk 166 53 53 24 219 27 27 cML_v2 rIL_v2 750 32 0 5878420 352964700 = (5878420, 352964700) := by decide +kernel
private theorem hPK_v2 : pluckerUGFast 166 53 53 24 219 27 = (5878420, 352964700) := by
  apply pluckerUGFast_of_chunk hMF_v2 hsB_v2 hML_v2 hRL_v2
  rw [show 53 + 219 = 40 + 232 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_0]
  rw [show 232 = 40 + 192 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_1]
  rw [show 192 = 40 + 152 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_2]
  rw [show 152 = 40 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_3]
  rw [show 112 = 40 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_4]
  rw [show 72 = 40 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_5]
  exact hPK_v2_6

theorem proof8stage2 :
    skewCheck cell8.lo cell8.hi 25000 13 ⟨122, 166, 53, 53, 24, 27, 139⟩ = true := by
  change skewCheck 2031 2340 25000 13 ⟨122, 166, 53, 53, 24, 27, 139⟩ = true
  exact skewCheck_of_vals hTS_v2 hTR_v2 hPK_z2 hPK_v2 (by decide +kernel)

private def cML_z3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 424, 447, 469, 490, 510, 529, 547, 564, 580, 595, 609, 622, 634, 645, 655, 664, 672, 679, 685, 690, 694, 697, 699]
private def rIL_z3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510, 540, 570, 601, 632, 664, 696]
private theorem hMF_z3 : cFastB 51 51 24 213 51 51 = 700 := by decide +kernel
private theorem hsB_z3 : Nat.sqrt 700 = 26 := by decide +kernel
private theorem hML_z3 : buildCMid 51 51 24 213 (nmin (162 + 1) 51) 0 = cML_z3 := by decide +kernel
private theorem hRL_z3 : buildRInf 15 700 200 1 = rIL_z3 := by decide +kernel
private theorem hPK_z3_0 : pluckerChunk 162 51 51 24 213 15 26 cML_z3 rIL_z3 700 40 224 0 0 = (770301, 14654232) := by decide +kernel
private theorem hPK_z3_1 : pluckerChunk 162 51 51 24 213 15 26 cML_z3 rIL_z3 700 40 184 770301 14654232 = (3585854, 101558258) := by decide +kernel
private theorem hPK_z3_2 : pluckerChunk 162 51 51 24 213 15 26 cML_z3 rIL_z3 700 40 144 3585854 101558258 = (5502734, 230857658) := by decide +kernel
private theorem hPK_z3_3 : pluckerChunk 162 51 51 24 213 15 26 cML_z3 rIL_z3 700 40 104 5502734 230857658 = (6301399, 314921857) := by decide +kernel
private theorem hPK_z3_4 : pluckerChunk 162 51 51 24 213 15 26 cML_z3 rIL_z3 700 40 64 6301399 314921857 = (6348302, 321381491) := by decide +kernel
private theorem hPK_z3_5 : pluckerChunk 162 51 51 24 213 15 26 cML_z3 rIL_z3 700 40 24 6348302 321381491 = (6348302, 321381491) := by decide +kernel
private theorem hPK_z3_6 : pluckerChunk 162 51 51 24 213 15 26 cML_z3 rIL_z3 700 24 0 6348302 321381491 = (6348302, 321381491) := by decide +kernel
private theorem hPK_z3 : pluckerUGFast 162 51 51 24 213 15 = (6348302, 321381491) := by
  apply pluckerUGFast_of_chunk hMF_z3 hsB_z3 hML_z3 hRL_z3
  rw [show 51 + 213 = 40 + 224 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_0]
  rw [show 224 = 40 + 184 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_1]
  rw [show 184 = 40 + 144 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_2]
  rw [show 144 = 40 + 104 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_3]
  rw [show 104 = 40 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_4]
  rw [show 64 = 40 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_5]
  exact hPK_z3_6
private def cML_v3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 424, 447, 469, 490, 510, 529, 547, 564, 580, 595, 609, 622, 634, 645, 655, 664, 672, 679, 685, 690, 694, 697, 699]
private def rIL_v3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 431, 466, 501, 537, 573, 610, 647, 685]
private theorem hMF_v3 : cFastB 51 51 24 213 51 51 = 700 := by decide +kernel
private theorem hsB_v3 : Nat.sqrt 700 = 26 := by decide +kernel
private theorem hML_v3 : buildCMid 51 51 24 213 (nmin (162 + 1) 51) 0 = cML_v3 := by decide +kernel
private theorem hRL_v3 : buildRInf 22 700 200 1 = rIL_v3 := by decide +kernel
private theorem hTS_v3 : triStatsFast 162 51 51 24 = (96250, 8982400, 3169800) := by decide +kernel
private theorem hTR_v3_0 : triRankChunk 119 51 51 24 80 83 0 = 669540 := by decide +kernel
private theorem hTR_v3_1 : triRankChunk 119 51 51 24 80 3 669540 = 3336720 := by decide +kernel
private theorem hTR_v3_2 : triRankChunk 119 51 51 24 3 0 3336720 = 3337895 := by decide +kernel
private theorem hTR_v3 : triRankFastB 119 162 51 51 24 = 3337895 := by
  apply triRankFastB_of_chunk
  rw [show 162 + 1 = 80 + 83 by decide, triRankChunk_add, Nat.zero_add, hTR_v3_0]
  rw [show 83 = 80 + 3 by decide, triRankChunk_add, Nat.zero_add, hTR_v3_1]
  exact hTR_v3_2
private theorem hPK_v3_0 : pluckerChunk 162 51 51 24 213 22 26 cML_v3 rIL_v3 700 40 224 0 0 = (728651, 18964566) := by decide +kernel
private theorem hPK_v3_1 : pluckerChunk 162 51 51 24 213 22 26 cML_v3 rIL_v3 700 40 184 728651 18964566 = (3343682, 119332551) := by decide +kernel
private theorem hPK_v3_2 : pluckerChunk 162 51 51 24 213 22 26 cML_v3 rIL_v3 700 40 144 3343682 119332551 = (5037842, 246918111) := by decide +kernel
private theorem hPK_v3_3 : pluckerChunk 162 51 51 24 213 22 26 cML_v3 rIL_v3 700 40 104 5037842 246918111 = (5622002, 312502469) := by decide +kernel
private theorem hPK_v3_4 : pluckerChunk 162 51 51 24 213 22 26 cML_v3 rIL_v3 700 40 64 5622002 312502469 = (5631056, 313826494) := by decide +kernel
private theorem hPK_v3_5 : pluckerChunk 162 51 51 24 213 22 26 cML_v3 rIL_v3 700 40 24 5631056 313826494 = (5631056, 313826494) := by decide +kernel
private theorem hPK_v3_6 : pluckerChunk 162 51 51 24 213 22 26 cML_v3 rIL_v3 700 24 0 5631056 313826494 = (5631056, 313826494) := by decide +kernel
private theorem hPK_v3 : pluckerUGFast 162 51 51 24 213 22 = (5631056, 313826494) := by
  apply pluckerUGFast_of_chunk hMF_v3 hsB_v3 hML_v3 hRL_v3
  rw [show 51 + 213 = 40 + 224 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_0]
  rw [show 224 = 40 + 184 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_1]
  rw [show 184 = 40 + 144 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_2]
  rw [show 144 = 40 + 104 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_3]
  rw [show 104 = 40 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_4]
  rw [show 64 = 40 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_5]
  exact hPK_v3_6

theorem proof8stage3 :
    skewCheck cell8.lo cell8.hi 25000 15 ⟨119, 162, 51, 51, 24, 22, 137⟩ = true := by
  change skewCheck 2031 2340 25000 15 ⟨119, 162, 51, 51, 24, 22, 137⟩ = true
  exact skewCheck_of_vals hTS_v3 hTR_v3 hPK_z3 hPK_v3 (by decide +kernel)

private def cML_z4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 443, 465, 486, 506, 525, 543, 560, 576, 591, 605, 618, 630, 641, 651, 660, 668, 675, 681, 686, 690, 693, 695]
private def rIL_z4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511, 543, 576, 609, 643, 677]
private theorem hMF_z4 : cFastB 51 51 23 214 51 51 = 696 := by decide +kernel
private theorem hsB_z4 : Nat.sqrt 696 = 26 := by decide +kernel
private theorem hML_z4 : buildCMid 51 51 23 214 (nmin (163 + 1) 51) 0 = cML_z4 := by decide +kernel
private theorem hRL_z4 : buildRInf 18 696 200 1 = rIL_z4 := by decide +kernel
private theorem hPK_z4_0 : pluckerChunk 163 51 51 23 214 18 26 cML_z4 rIL_z4 696 40 225 0 0 = (758401, 16703657) := by decide +kernel
private theorem hPK_z4_1 : pluckerChunk 163 51 51 23 214 18 26 cML_z4 rIL_z4 696 40 185 758401 16703657 = (3498244, 110463020) := by decide +kernel
private theorem hPK_z4_2 : pluckerChunk 163 51 51 23 214 18 26 cML_z4 rIL_z4 696 40 145 3498244 110463020 = (5330684, 240743140) := by decide +kernel
private theorem hPK_z4_3 : pluckerChunk 163 51 51 23 214 18 26 cML_z4 rIL_z4 696 40 105 5330684 240743140 = (6052688, 319227577) := by decide +kernel
private theorem hPK_z4_4 : pluckerChunk 163 51 51 23 214 18 26 cML_z4 rIL_z4 696 40 65 6052688 319227577 = (6081990, 323374536) := by decide +kernel
private theorem hPK_z4_5 : pluckerChunk 163 51 51 23 214 18 26 cML_z4 rIL_z4 696 40 25 6081990 323374536 = (6081990, 323374536) := by decide +kernel
private theorem hPK_z4_6 : pluckerChunk 163 51 51 23 214 18 26 cML_z4 rIL_z4 696 25 0 6081990 323374536 = (6081990, 323374536) := by decide +kernel
private theorem hPK_z4 : pluckerUGFast 163 51 51 23 214 18 = (6081990, 323374536) := by
  apply pluckerUGFast_of_chunk hMF_z4 hsB_z4 hML_z4 hRL_z4
  rw [show 51 + 214 = 40 + 225 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_0]
  rw [show 225 = 40 + 185 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_1]
  rw [show 185 = 40 + 145 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_2]
  rw [show 145 = 40 + 105 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_3]
  rw [show 105 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_4]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_5]
  exact hPK_z4_6
private def cML_v4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 443, 465, 486, 506, 525, 543, 560, 576, 591, 605, 618, 630, 641, 651, 660, 668, 675, 681, 686, 690, 693, 695]
private def rIL_v4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 362, 394, 426, 459, 492, 526, 560, 595, 630, 666]
private theorem hMF_v4 : cFastB 51 51 23 214 51 51 = 696 := by decide +kernel
private theorem hsB_v4 : Nat.sqrt 696 = 26 := by decide +kernel
private theorem hML_v4 : buildCMid 51 51 23 214 (nmin (163 + 1) 51) 0 = cML_v4 := by decide +kernel
private theorem hRL_v4 : buildRInf 20 696 200 1 = rIL_v4 := by decide +kernel
private theorem hTS_v4 : triStatsFast 163 51 51 23 = (96396, 9044288, 3166032) := by decide +kernel
private theorem hTR_v4_0 : triRankChunk 120 51 51 23 80 84 0 = 665666 := by decide +kernel
private theorem hTR_v4_1 : triRankChunk 120 51 51 23 80 4 665666 = 3382428 := by decide +kernel
private theorem hTR_v4_2 : triRankChunk 120 51 51 23 4 0 3382428 = 3384783 := by decide +kernel
private theorem hTR_v4 : triRankFastB 120 163 51 51 23 = 3384783 := by
  apply triRankFastB_of_chunk
  rw [show 163 + 1 = 80 + 84 by decide, triRankChunk_add, Nat.zero_add, hTR_v4_0]
  rw [show 84 = 80 + 4 by decide, triRankChunk_add, Nat.zero_add, hTR_v4_1]
  exact hTR_v4_2
private theorem hPK_v4_0 : pluckerChunk 163 51 51 23 214 20 26 cML_v4 rIL_v4 696 40 225 0 0 = (746501, 17935181) := by decide +kernel
private theorem hPK_v4_1 : pluckerChunk 163 51 51 23 214 20 26 cML_v4 rIL_v4 696 40 185 746501 17935181 = (3429836, 115474751) := by decide +kernel
private theorem hPK_v4_2 : pluckerChunk 163 51 51 23 214 20 26 cML_v4 rIL_v4 696 40 145 3429836 115474751 = (5200076, 245235591) := by decide +kernel
private theorem hPK_v4_3 : pluckerChunk 163 51 51 23 214 20 26 cML_v4 rIL_v4 696 40 105 5200076 245235591 = (5861936, 318487333) := by decide +kernel
private theorem hPK_v4_4 : pluckerChunk 163 51 51 23 214 20 26 cML_v4 rIL_v4 696 40 65 5861936 318487333 = (5880677, 321183972) := by decide +kernel
private theorem hPK_v4_5 : pluckerChunk 163 51 51 23 214 20 26 cML_v4 rIL_v4 696 40 25 5880677 321183972 = (5880677, 321183972) := by decide +kernel
private theorem hPK_v4_6 : pluckerChunk 163 51 51 23 214 20 26 cML_v4 rIL_v4 696 25 0 5880677 321183972 = (5880677, 321183972) := by decide +kernel
private theorem hPK_v4 : pluckerUGFast 163 51 51 23 214 20 = (5880677, 321183972) := by
  apply pluckerUGFast_of_chunk hMF_v4 hsB_v4 hML_v4 hRL_v4
  rw [show 51 + 214 = 40 + 225 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_0]
  rw [show 225 = 40 + 185 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_1]
  rw [show 185 = 40 + 145 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_2]
  rw [show 145 = 40 + 105 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_3]
  rw [show 105 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_4]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_5]
  exact hPK_v4_6

theorem proof8stage4 :
    skewCheck cell8.lo cell8.hi 25000 18 ⟨120, 163, 51, 51, 23, 20, 146⟩ = true := by
  change skewCheck 2031 2340 25000 18 ⟨120, 163, 51, 51, 23, 20, 146⟩ = true
  exact skewCheck_of_vals hTS_v4 hTR_v4 hPK_z4 hPK_v4 (by decide +kernel)

private def cML_z5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 390, 410, 430, 449, 467, 484, 500, 515, 529, 542, 554, 565, 575, 584, 592, 599, 605, 610, 614, 617, 619]
private def rIL_z5 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454, 486, 519, 552, 586]
private theorem hMF_z5 : cFastB 49 49 19 209 49 49 = 620 := by decide +kernel
private theorem hsB_z5 : Nat.sqrt 620 = 24 := by decide +kernel
private theorem hML_z5 : buildCMid 49 49 19 209 (nmin (160 + 1) 49) 0 = cML_z5 := by decide +kernel
private theorem hRL_z5 : buildRInf 19 620 200 1 = rIL_z5 := by decide +kernel
private theorem hPK_z5_0 : pluckerChunk 160 49 49 19 209 19 24 cML_z5 rIL_z5 620 40 218 0 0 = (734601, 16915302) := by decide +kernel
private theorem hPK_z5_1 : pluckerChunk 160 49 49 19 209 19 24 cML_z5 rIL_z5 620 40 178 734601 16915302 = (3111161, 104222297) := by decide +kernel
private theorem hPK_z5_2 : pluckerChunk 160 49 49 19 209 19 24 cML_z5 rIL_z5 620 40 138 3111161 104222297 = (4609361, 215697097) := by decide +kernel
private theorem hPK_z5_3 : pluckerChunk 160 49 49 19 209 19 24 cML_z5 rIL_z5 620 40 98 4609361 215697097 = (5123706, 272960098) := by decide +kernel
private theorem hPK_z5_4 : pluckerChunk 160 49 49 19 209 19 24 cML_z5 rIL_z5 620 40 58 5123706 272960098 = (5130986, 274017128) := by decide +kernel
private theorem hPK_z5_5 : pluckerChunk 160 49 49 19 209 19 24 cML_z5 rIL_z5 620 40 18 5130986 274017128 = (5130986, 274017128) := by decide +kernel
private theorem hPK_z5_6 : pluckerChunk 160 49 49 19 209 19 24 cML_z5 rIL_z5 620 18 0 5130986 274017128 = (5130986, 274017128) := by decide +kernel
private theorem hPK_z5 : pluckerUGFast 160 49 49 19 209 19 = (5130986, 274017128) := by
  apply pluckerUGFast_of_chunk hMF_z5 hsB_z5 hML_z5 hRL_z5
  rw [show 49 + 209 = 40 + 218 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_0]
  rw [show 218 = 40 + 178 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_1]
  rw [show 178 = 40 + 138 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_2]
  rw [show 138 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_3]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_4]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_5]
  exact hPK_z5_6
private def cML_v5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 390, 410, 430, 449, 467, 484, 500, 515, 529, 542, 554, 565, 575, 584, 592, 599, 605, 610, 614, 617, 619]
private def rIL_v5 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510, 540, 570, 601]
private theorem hMF_v5 : cFastB 49 49 19 209 49 49 = 620 := by decide +kernel
private theorem hsB_v5 : Nat.sqrt 620 = 24 := by decide +kernel
private theorem hML_v5 : buildCMid 49 49 19 209 (nmin (160 + 1) 49) 0 = cML_v5 := by decide +kernel
private theorem hRL_v5 : buildRInf 15 620 200 1 = rIL_v5 := by decide +kernel
private theorem hTS_v5 : triStatsFast 160 49 49 19 = (84630, 7772010, 2625660) := by decide +kernel
private theorem hTR_v5_0 : triRankChunk 117 49 49 19 80 81 0 = 580646 := by decide +kernel
private theorem hTR_v5_1 : triRankChunk 117 49 49 19 80 1 580646 = 2884424 := by decide +kernel
private theorem hTR_v5_2 : triRankChunk 117 49 49 19 1 0 2884424 = 2884541 := by decide +kernel
private theorem hTR_v5 : triRankFastB 117 160 49 49 19 = 2884541 := by
  apply triRankFastB_of_chunk
  rw [show 160 + 1 = 80 + 81 by decide, triRankChunk_add, Nat.zero_add, hTR_v5_0]
  rw [show 81 = 80 + 1 by decide, triRankChunk_add, Nat.zero_add, hTR_v5_1]
  exact hTR_v5_2
private theorem hPK_v5_0 : pluckerChunk 160 49 49 19 209 15 24 cML_v5 rIL_v5 620 40 218 0 0 = (758401, 14428454) := by decide +kernel
private theorem hPK_v5_1 : pluckerChunk 160 49 49 19 209 15 24 cML_v5 rIL_v5 620 40 178 758401 14428454 = (3239787, 94832119) := by decide +kernel
private theorem hPK_v5_2 : pluckerChunk 160 49 49 19 209 15 24 cML_v5 rIL_v5 620 40 138 3239787 94832119 = (4851547, 207474479) := by decide +kernel
private theorem hPK_v5_3 : pluckerChunk 160 49 49 19 209 15 24 cML_v5 rIL_v5 620 40 98 4851547 207474479 = (5474471, 274353338) := by decide +kernel
private theorem hPK_v5_4 : pluckerChunk 160 49 49 19 209 15 24 cML_v5 rIL_v5 620 40 58 5474471 274353338 = (5496791, 277479825) := by decide +kernel
private theorem hPK_v5_5 : pluckerChunk 160 49 49 19 209 15 24 cML_v5 rIL_v5 620 40 18 5496791 277479825 = (5496791, 277479825) := by decide +kernel
private theorem hPK_v5_6 : pluckerChunk 160 49 49 19 209 15 24 cML_v5 rIL_v5 620 18 0 5496791 277479825 = (5496791, 277479825) := by decide +kernel
private theorem hPK_v5 : pluckerUGFast 160 49 49 19 209 15 = (5496791, 277479825) := by
  apply pluckerUGFast_of_chunk hMF_v5 hsB_v5 hML_v5 hRL_v5
  rw [show 49 + 209 = 40 + 218 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_0]
  rw [show 218 = 40 + 178 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_1]
  rw [show 178 = 40 + 138 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_2]
  rw [show 138 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_3]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_4]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_5]
  exact hPK_v5_6

theorem proof8stage5 :
    skewCheck cell8.lo cell8.hi 25000 19 ⟨117, 160, 49, 49, 19, 15, 143⟩ = true := by
  change skewCheck 2031 2340 25000 19 ⟨117, 160, 49, 49, 19, 15, 143⟩ = true
  exact skewCheck_of_vals hTS_v5 hTR_v5 hPK_z5 hPK_v5 (by decide +kernel)

private def cML_z6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 323, 342, 361, 379, 396, 412, 427, 441, 454, 466, 477, 487, 496, 504, 511, 517, 522, 526, 529, 531]
private def rIL_z6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511]
private theorem hMF_z6 : cFastB 45 45 18 195 45 45 = 532 := by decide +kernel
private theorem hsB_z6 : Nat.sqrt 532 = 23 := by decide +kernel
private theorem hML_z6 : buildCMid 45 45 18 195 (nmin (150 + 1) 45) 0 = cML_z6 := by decide +kernel
private theorem hRL_z6 : buildRInf 18 532 200 1 = rIL_z6 := by decide +kernel
private theorem hPK_z6_0 : pluckerChunk 150 45 45 18 195 18 23 cML_z6 rIL_z6 532 40 200 0 0 = (680693, 14999459) := by decide +kernel
private theorem hPK_z6_1 : pluckerChunk 150 45 45 18 195 18 23 cML_z6 rIL_z6 532 40 160 680693 14999459 = (2561385, 86467101) := by decide +kernel
private theorem hPK_z6_2 : pluckerChunk 150 45 45 18 195 18 23 cML_z6 rIL_z6 532 40 120 2561385 86467101 = (3624305, 167686381) := by decide +kernel
private theorem hPK_z6_3 : pluckerChunk 150 45 45 18 195 18 23 cML_z6 rIL_z6 532 40 80 3624305 167686381 = (3874111, 195419895) := by decide +kernel
private theorem hPK_z6_4 : pluckerChunk 150 45 45 18 195 18 23 cML_z6 rIL_z6 532 40 40 3874111 195419895 = (3874111, 195419895) := by decide +kernel
private theorem hPK_z6_5 : pluckerChunk 150 45 45 18 195 18 23 cML_z6 rIL_z6 532 40 0 3874111 195419895 = (3874111, 195419895) := by decide +kernel
private theorem hPK_z6 : pluckerUGFast 150 45 45 18 195 18 = (3874111, 195419895) := by
  apply pluckerUGFast_of_chunk hMF_z6 hsB_z6 hML_z6 hRL_z6
  rw [show 45 + 195 = 40 + 200 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_0]
  rw [show 200 = 40 + 160 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_1]
  rw [show 160 = 40 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_2]
  rw [show 120 = 40 + 80 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_3]
  rw [show 80 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_4]
  exact hPK_z6_5
private def cML_v6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 323, 342, 361, 379, 396, 412, 427, 441, 454, 466, 477, 487, 496, 504, 511, 517, 522, 526, 529, 531]
private def rIL_v6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526]
private theorem hMF_v6 : cFastB 45 45 18 195 45 45 = 532 := by decide +kernel
private theorem hsB_v6 : Nat.sqrt 532 = 23 := by decide +kernel
private theorem hML_v6 : buildCMid 45 45 18 195 (nmin (150 + 1) 45) 0 = cML_v6 := by decide +kernel
private theorem hRL_v6 : buildRInf 14 532 200 1 = rIL_v6 := by decide +kernel
private theorem hTS_v6 : triStatsFast 150 45 45 18 = (68362, 5870886, 1956240) := by decide +kernel
private theorem hTR_v6_0 : triRankChunk 110 45 45 18 80 71 0 = 537336 := by decide +kernel
private theorem hTR_v6_1 : triRankChunk 110 45 45 18 71 0 537336 = 2207589 := by decide +kernel
private theorem hTR_v6 : triRankFastB 110 150 45 45 18 = 2207589 := by
  apply triRankFastB_of_chunk
  rw [show 150 + 1 = 80 + 71 by decide, triRankChunk_add, Nat.zero_add, hTR_v6_0]
  exact hTR_v6_1
private theorem hPK_v6_0 : pluckerChunk 150 45 45 18 195 14 23 cML_v6 rIL_v6 532 40 200 0 0 = (704481, 12704343) := by decide +kernel
private theorem hPK_v6_1 : pluckerChunk 150 45 45 18 195 14 23 cML_v6 rIL_v6 532 40 160 704481 12704343 = (2677771, 79107437) := by decide +kernel
private theorem hPK_v6_2 : pluckerChunk 150 45 45 18 195 14 23 cML_v6 rIL_v6 532 40 120 2677771 79107437 = (3837211, 162577037) := by decide +kernel
private theorem hPK_v6_3 : pluckerChunk 150 45 45 18 195 14 23 cML_v6 rIL_v6 532 40 80 3837211 162577037 = (4165857, 197931725) := by decide +kernel
private theorem hPK_v6_4 : pluckerChunk 150 45 45 18 195 14 23 cML_v6 rIL_v6 532 40 40 4165857 197931725 = (4166516, 198025663) := by decide +kernel
private theorem hPK_v6_5 : pluckerChunk 150 45 45 18 195 14 23 cML_v6 rIL_v6 532 40 0 4166516 198025663 = (4166516, 198025663) := by decide +kernel
private theorem hPK_v6 : pluckerUGFast 150 45 45 18 195 14 = (4166516, 198025663) := by
  apply pluckerUGFast_of_chunk hMF_v6 hsB_v6 hML_v6 hRL_v6
  rw [show 45 + 195 = 40 + 200 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_0]
  rw [show 200 = 40 + 160 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_1]
  rw [show 160 = 40 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_2]
  rw [show 120 = 40 + 80 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_3]
  rw [show 80 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_4]
  exact hPK_v6_5

theorem proof8stage6 :
    skewCheck cell8.lo cell8.hi 25000 18 ⟨110, 150, 45, 45, 18, 14, 149⟩ = true := by
  change skewCheck 2031 2340 25000 18 ⟨110, 150, 45, 45, 18, 14, 149⟩ = true
  exact skewCheck_of_vals hTS_v6 hTR_v6 hPK_z6 hPK_v6 (by decide +kernel)

private def cML_z7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 349, 367, 384, 400, 415, 429, 442, 454, 465, 475, 484, 492, 499, 505, 510, 514, 517, 519]
private def rIL_z7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454, 486, 519]
private theorem hMF_z7 : cFastB 44 44 19 188 44 44 = 520 := by decide +kernel
private theorem hsB_z7 : Nat.sqrt 520 = 22 := by decide +kernel
private theorem hML_z7 : buildCMid 44 44 19 188 (nmin (144 + 1) 44) 0 = cML_z7 := by decide +kernel
private theorem hRL_z7 : buildRInf 19 520 200 1 = rIL_z7 := by decide +kernel
private theorem hPK_z7_0 : pluckerChunk 144 44 44 19 188 19 22 cML_z7 rIL_z7 520 40 192 0 0 = (639401, 14728278) := by decide +kernel
private theorem hPK_z7_1 : pluckerChunk 144 44 44 19 188 19 22 cML_z7 rIL_z7 520 40 152 639401 14728278 = (2337015, 81717304) := by decide +kernel
private theorem hPK_z7_2 : pluckerChunk 144 44 44 19 188 19 22 cML_z7 rIL_z7 520 40 112 2337015 81717304 = (3224335, 150743904) := by decide +kernel
private theorem hPK_z7_3 : pluckerChunk 144 44 44 19 188 19 22 cML_z7 rIL_z7 520 40 72 3224335 150743904 = (3368240, 166696162) := by decide +kernel
private theorem hPK_z7_4 : pluckerChunk 144 44 44 19 188 19 22 cML_z7 rIL_z7 520 40 32 3368240 166696162 = (3368240, 166696162) := by decide +kernel
private theorem hPK_z7_5 : pluckerChunk 144 44 44 19 188 19 22 cML_z7 rIL_z7 520 32 0 3368240 166696162 = (3368240, 166696162) := by decide +kernel
private theorem hPK_z7 : pluckerUGFast 144 44 44 19 188 19 = (3368240, 166696162) := by
  apply pluckerUGFast_of_chunk hMF_z7 hsB_z7 hML_z7 hRL_z7
  rw [show 44 + 188 = 40 + 192 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_0]
  rw [show 192 = 40 + 152 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_1]
  rw [show 152 = 40 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_2]
  rw [show 112 = 40 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_3]
  rw [show 72 = 40 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_4]
  exact hPK_z7_5
private def cML_v7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 349, 367, 384, 400, 415, 429, 442, 454, 465, 475, 484, 492, 499, 505, 510, 514, 517, 519]
private def rIL_v7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442, 468, 495]
private theorem hMF_v7 : cFastB 44 44 19 188 44 44 = 520 := by decide +kernel
private theorem hsB_v7 : Nat.sqrt 520 = 22 := by decide +kernel
private theorem hML_v7 : buildCMid 44 44 19 188 (nmin (144 + 1) 44) 0 = cML_v7 := by decide +kernel
private theorem hRL_v7 : buildRInf 12 520 200 1 = rIL_v7 := by decide +kernel
private theorem hTS_v7 : triStatsFast 144 44 44 19 = (63960, 5285410, 1804610) := by decide +kernel
private theorem hTR_v7_0 : triRankChunk 106 44 44 19 80 65 0 = 562037 := by decide +kernel
private theorem hTR_v7_1 : triRankChunk 106 44 44 19 65 0 562037 = 1993991 := by decide +kernel
private theorem hTR_v7 : triRankFastB 106 144 44 44 19 = 1993991 := by
  apply triRankFastB_of_chunk
  rw [show 144 + 1 = 80 + 65 by decide, triRankChunk_add, Nat.zero_add, hTR_v7_0]
  exact hTR_v7_1
private theorem hPK_v7_0 : pluckerChunk 144 44 44 19 188 12 22 cML_v7 rIL_v7 520 40 192 0 0 = (681051, 10917744) := by decide +kernel
private theorem hPK_v7_1 : pluckerChunk 144 44 44 19 188 12 22 cML_v7 rIL_v7 520 40 152 681051 10917744 = (2539908, 69957782) := by decide +kernel
private theorem hPK_v7_2 : pluckerChunk 144 44 44 19 188 12 22 cML_v7 rIL_v7 520 40 112 2539908 69957782 = (3594948, 143820222) := by decide +kernel
private theorem hPK_v7_3 : pluckerChunk 144 44 44 19 188 12 22 cML_v7 rIL_v7 520 40 72 3594948 143820222 = (3854024, 170939898) := by decide +kernel
private theorem hPK_v7_4 : pluckerChunk 144 44 44 19 188 12 22 cML_v7 rIL_v7 520 40 32 3854024 170939898 = (3854049, 170943433) := by decide +kernel
private theorem hPK_v7_5 : pluckerChunk 144 44 44 19 188 12 22 cML_v7 rIL_v7 520 32 0 3854049 170943433 = (3854049, 170943433) := by decide +kernel
private theorem hPK_v7 : pluckerUGFast 144 44 44 19 188 12 = (3854049, 170943433) := by
  apply pluckerUGFast_of_chunk hMF_v7 hsB_v7 hML_v7 hRL_v7
  rw [show 44 + 188 = 40 + 192 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_0]
  rw [show 192 = 40 + 152 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_1]
  rw [show 152 = 40 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_2]
  rw [show 112 = 40 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_3]
  rw [show 72 = 40 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_4]
  exact hPK_v7_5

theorem proof8stage7 :
    skewCheck cell8.lo cell8.hi 25000 19 ⟨106, 144, 44, 44, 19, 12, 142⟩ = true := by
  change skewCheck 2031 2340 25000 19 ⟨106, 144, 44, 44, 19, 12, 142⟩ = true
  exact skewCheck_of_vals hTS_v7 hTR_v7 hPK_z7 hPK_v7 (by decide +kernel)


end Koala7039
