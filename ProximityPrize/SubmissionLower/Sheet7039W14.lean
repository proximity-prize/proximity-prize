import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks
def cell14 : WindowCert :=
  { lo := 3101, hi := 3200
    ones := ![
    ⟨189, 257, 83, 83, 39, 2, 147998⟩,
    ⟨189, 257, 83, 83, 39, 2, 147998⟩,
    ⟨189, 257, 83, 83, 39, 2, 147998⟩,
    ⟨189, 257, 83, 83, 39, 2, 147998⟩,
    ⟨189, 257, 83, 83, 39, 2, 147998⟩,
    ⟨189, 257, 83, 83, 39, 2, 147998⟩,
    ⟨262, 356, 115, 115, 56, 6, 99156⟩,
    ⟨296, 403, 130, 130, 61, 8, 172671⟩,
    ⟨296, 403, 130, 130, 61, 8, 172671⟩,
    ⟨300, 407, 134, 134, 63, 3, 1593⟩]
    h0 := ⟨64, 86, 30, 30, 14, 1, 62⟩
    h1 := ⟨64, 86, 30, 30, 14, 1, 62⟩
    mI := 0
    skI := ⟨64, 202, 69, 69, 32, 194, 1⟩
    mT := 0
    skT := ⟨64, 202, 69, 69, 32, 194, 1⟩
    mU := 0
    skU := ⟨64, 202, 69, 69, 32, 194, 1⟩
  }

private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 860, 900, 940, 980, 1020, 1059, 1097, 1134, 1170, 1205, 1239, 1272, 1304, 1335, 1365, 1394, 1422, 1449, 1475, 1500, 1524, 1547, 1569, 1590, 1610, 1629, 1647, 1664, 1680, 1695, 1709, 1722, 1734, 1745, 1755, 1764, 1772, 1779, 1785, 1790, 1794, 1797, 1799]
private def rIL_o4 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891, 921, 952, 983, 1015, 1047, 1080, 1113, 1147, 1181, 1216, 1251, 1287, 1323, 1360, 1397, 1435, 1473, 1512, 1551, 1591, 1631, 1672, 1713, 1755, 1797]
private theorem hMF_o4 : cFastB 83 83 39 340 83 83 = 1800 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1800 = 42 := by decide +kernel
private theorem hML_o4 : buildCMid 83 83 39 340 (nmin (257 + 1) 83) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 2 1800 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 257 83 83 39 = (389700, 57891000, 20920360) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 189 83 83 39 80 178 0 = 1080441 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 189 83 83 39 80 98 1080441 = 8887195 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 189 83 83 39 80 18 8887195 = 21136570 := by decide +kernel
private theorem hTR_o4_3 : triRankChunk 189 83 83 39 18 0 21136570 = 21337495 := by decide +kernel
private theorem hTR_o4 : triRankFastB 189 257 83 83 39 = 21337495 := by
  apply triRankFastB_of_chunk
  rw [show 257 + 1 = 80 + 178 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 178 = 80 + 98 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  rw [show 98 = 80 + 18 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_2]
  exact hTR_o4_3
private theorem hPK_o4_0 : pluckerChunk 257 83 83 39 340 2 42 cML_o4 rIL_o4 1800 40 383 0 0 = (1412901, 8478531) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 257 83 83 39 340 2 42 cML_o4 rIL_o4 1800 40 343 1412901 8478531 = (9883091, 93075011) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 257 83 83 39 340 2 42 cML_o4 rIL_o4 1800 40 303 9883091 93075011 = (23956124, 381641971) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 257 83 83 39 340 2 42 cML_o4 rIL_o4 1800 40 263 23956124 381641971 = (35916613, 973887236) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 257 83 83 39 340 2 42 cML_o4 rIL_o4 1800 40 223 35916613 973887236 = (45058973, 1779571876) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 257 83 83 39 340 2 42 cML_o4 rIL_o4 1800 40 183 45058973 1779571876 = (51321333, 2577925316) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 257 83 83 39 340 2 42 cML_o4 rIL_o4 1800 40 143 51321333 2577925316 = (54717481, 3141148155) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 257 83 83 39 340 2 42 cML_o4 rIL_o4 1800 40 103 54717481 3141148155 = (55686341, 3336814420) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 257 83 83 39 340 2 42 cML_o4 rIL_o4 1800 40 63 55686341 3336814420 = (55709437, 3342280647) := by decide +kernel
private theorem hPK_o4_9 : pluckerChunk 257 83 83 39 340 2 42 cML_o4 rIL_o4 1800 40 23 55709437 3342280647 = (55709437, 3342280647) := by decide +kernel
private theorem hPK_o4_10 : pluckerChunk 257 83 83 39 340 2 42 cML_o4 rIL_o4 1800 23 0 55709437 3342280647 = (55709437, 3342280647) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 257 83 83 39 340 2 = (55709437, 3342280647) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 83 + 340 = 40 + 383 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 383 = 40 + 343 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 343 = 40 + 303 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 303 = 40 + 263 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 263 = 40 + 223 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 223 = 40 + 183 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 183 = 40 + 143 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 143 = 40 + 103 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  rw [show 103 = 40 + 63 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_8]
  rw [show 63 = 40 + 23 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_9]
  exact hPK_o4_10
private theorem row_o4_ok : rowCheck cell14.lo cell14.hi 1 (cell14.ones 4) = true := by
  change rowCheck 3101 3200 1 ⟨189, 257, 83, 83, 39, 2, 147998⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1710, 1767, 1824, 1880, 1935, 1989, 2042, 2094, 2145, 2195, 2244, 2292, 2339, 2385, 2430, 2474, 2517, 2559, 2600, 2640, 2679, 2717, 2754, 2790, 2825, 2859, 2892, 2924, 2955, 2985, 3014, 3042, 3069, 3095, 3120, 3144, 3167, 3189, 3210, 3230, 3249, 3267, 3284, 3300, 3315, 3329, 3342, 3354, 3365, 3375, 3384, 3392, 3399, 3405, 3410, 3414, 3417, 3419]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659, 1701, 1743, 1786, 1829, 1873, 1917, 1962, 2007, 2053, 2099, 2146, 2193, 2241, 2289, 2338, 2387, 2437, 2487, 2538, 2589, 2641, 2693, 2746, 2799, 2853, 2907, 2962, 3017, 3073, 3129, 3186, 3243, 3301, 3359, 3418]
private theorem hMF_o6 : cFastB 115 115 56 471 115 115 = 3420 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 3420 = 58 := by decide +kernel
private theorem hML_o6 : buildCMid 115 115 56 471 (nmin (356 + 1) 115) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 3420 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 356 115 115 56 = (1024290, 210796260, 76384028) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 262 115 115 56 50 307 0 = 379123 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 262 115 115 56 50 257 379123 = 2887848 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 262 115 115 56 50 207 2887848 = 9939698 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 262 115 115 56 50 157 9939698 = 23903309 := by decide +kernel
private theorem hTR_o6_4 : triRankChunk 262 115 115 56 50 107 23903309 = 46200650 := by decide +kernel
private theorem hTR_o6_5 : triRankChunk 262 115 115 56 50 57 46200650 = 70557280 := by decide +kernel
private theorem hTR_o6_6 : triRankChunk 262 115 115 56 50 7 70557280 = 77687630 := by decide +kernel
private theorem hTR_o6_7 : triRankChunk 262 115 115 56 7 0 77687630 = 77709260 := by decide +kernel
private theorem hTR_o6 : triRankFastB 262 356 115 115 56 = 77709260 := by
  apply triRankFastB_of_chunk
  rw [show 356 + 1 = 50 + 307 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 307 = 50 + 257 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 257 = 50 + 207 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  rw [show 207 = 50 + 157 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_3]
  rw [show 157 = 50 + 107 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_4]
  rw [show 107 = 50 + 57 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_5]
  rw [show 57 = 50 + 7 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_6]
  exact hTR_o6_7
private theorem hPK_o6_0 : pluckerChunk 356 115 115 56 471 6 58 cML_o6 rIL_o6 3420 28 558 0 0 = (721535, 6485546) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 356 115 115 56 471 6 58 cML_o6 rIL_o6 3420 28 530 721535 6485546 = (5148167, 58388918) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 356 115 115 56 471 6 58 cML_o6 rIL_o6 3420 28 502 5148167 58388918 = (16262624, 223182577) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 356 115 115 56 471 6 58 cML_o6 rIL_o6 3420 28 474 16262624 223182577 = (36484199, 588577152) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 356 115 115 56 471 6 58 cML_o6 rIL_o6 3420 28 446 36484199 588577152 = (62697358, 1251006041) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 356 115 115 56 471 6 58 cML_o6 rIL_o6 3420 28 418 62697358 1251006041 = (87326944, 2292952670) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 356 115 115 56 471 6 58 cML_o6 rIL_o6 3420 28 390 87326944 2292952670 = (109720902, 3754133941) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 356 115 115 56 471 6 58 cML_o6 rIL_o6 3420 28 362 109720902 3754133941 = (129534337, 5576382275) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 356 115 115 56 471 6 58 cML_o6 rIL_o6 3420 28 334 129534337 5576382275 = (146669861, 7629685779) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 356 115 115 56 471 6 58 cML_o6 rIL_o6 3420 28 306 146669861 7629685779 = (161124105, 9764459427) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 356 115 115 56 471 6 58 cML_o6 rIL_o6 3420 28 278 161124105 9764459427 = (172897069, 11830551539) := by decide +kernel
private theorem hPK_o6_11 : pluckerChunk 356 115 115 56 471 6 58 cML_o6 rIL_o6 3420 28 250 172897069 11830551539 = (181988753, 13677810435) := by decide +kernel
private theorem hPK_o6_12 : pluckerChunk 356 115 115 56 471 6 58 cML_o6 rIL_o6 3420 28 222 181988753 13677810435 = (188401432, 15156645458) := by decide +kernel
private theorem hPK_o6_13 : pluckerChunk 356 115 115 56 471 6 58 cML_o6 rIL_o6 3420 28 194 188401432 15156645458 = (192256717, 16150087071) := by decide +kernel
private theorem hPK_o6_14 : pluckerChunk 356 115 115 56 471 6 58 cML_o6 rIL_o6 3420 28 166 192256717 16150087071 = (193999710, 16646665541) := by decide +kernel
private theorem hPK_o6_15 : pluckerChunk 356 115 115 56 471 6 58 cML_o6 rIL_o6 3420 28 138 193999710 16646665541 = (194387755, 16768145261) := by decide +kernel
private theorem hPK_o6_16 : pluckerChunk 356 115 115 56 471 6 58 cML_o6 rIL_o6 3420 28 110 194387755 16768145261 = (194391069, 16769284136) := by decide +kernel
private theorem hPK_o6_17 : pluckerChunk 356 115 115 56 471 6 58 cML_o6 rIL_o6 3420 28 82 194391069 16769284136 = (194391069, 16769284136) := by decide +kernel
private theorem hPK_o6_18 : pluckerChunk 356 115 115 56 471 6 58 cML_o6 rIL_o6 3420 28 54 194391069 16769284136 = (194391069, 16769284136) := by decide +kernel
private theorem hPK_o6_19 : pluckerChunk 356 115 115 56 471 6 58 cML_o6 rIL_o6 3420 28 26 194391069 16769284136 = (194391069, 16769284136) := by decide +kernel
private theorem hPK_o6_20 : pluckerChunk 356 115 115 56 471 6 58 cML_o6 rIL_o6 3420 26 0 194391069 16769284136 = (194391069, 16769284136) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 356 115 115 56 471 6 = (194391069, 16769284136) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 115 + 471 = 28 + 558 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 558 = 28 + 530 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 530 = 28 + 502 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 502 = 28 + 474 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 474 = 28 + 446 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 446 = 28 + 418 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 418 = 28 + 390 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 390 = 28 + 362 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 362 = 28 + 334 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 334 = 28 + 306 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  rw [show 306 = 28 + 278 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_10]
  rw [show 278 = 28 + 250 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_11]
  rw [show 250 = 28 + 222 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_12]
  rw [show 222 = 28 + 194 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_13]
  rw [show 194 = 28 + 166 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_14]
  rw [show 166 = 28 + 138 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_15]
  rw [show 138 = 28 + 110 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_16]
  rw [show 110 = 28 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_17]
  rw [show 82 = 28 + 54 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_18]
  rw [show 54 = 28 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_19]
  exact hPK_o6_20
private theorem row_o6_ok : rowCheck cell14.lo cell14.hi 1 (cell14.ones 6) = true := by
  change rowCheck 3101 3200 1 ⟨262, 356, 115, 115, 56, 6, 99156⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2015, 2077, 2139, 2201, 2263, 2325, 2387, 2449, 2510, 2570, 2629, 2687, 2744, 2800, 2855, 2909, 2962, 3014, 3065, 3115, 3164, 3212, 3259, 3305, 3350, 3394, 3437, 3479, 3520, 3560, 3599, 3637, 3674, 3710, 3745, 3779, 3812, 3844, 3875, 3905, 3934, 3962, 3989, 4015, 4040, 4064, 4087, 4109, 4130, 4150, 4169, 4187, 4204, 4220, 4235, 4249, 4262, 4274, 4285, 4295, 4304, 4312, 4319, 4325, 4330, 4334, 4337, 4339]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101, 2148, 2196, 2244, 2293, 2342, 2392, 2442, 2493, 2544, 2596, 2648, 2701, 2754, 2808, 2862, 2917, 2972, 3028, 3084, 3141, 3198, 3256, 3314, 3373, 3432, 3492, 3552, 3613, 3674, 3736, 3798, 3861, 3924, 3988, 4052, 4117, 4182, 4248, 4314]
private theorem hMF_o7 : cFastB 130 130 61 533 130 130 = 4340 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 4340 = 65 := by decide +kernel
private theorem hML_o7 : buildCMid 130 130 61 533 (nmin (403 + 1) 130) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 8 4340 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 403 130 130 61 = (1471260, 342693995, 123881611) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 296 130 130 61 50 354 0 = 422155 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 296 130 130 61 50 304 422155 = 3155680 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 296 130 130 61 50 254 3155680 = 10901705 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 296 130 130 61 50 204 10901705 = 26400009 := by decide +kernel
private theorem hTR_o7_4 : triRankChunk 296 130 130 61 50 154 26400009 = 51931179 := by decide +kernel
private theorem hTR_o7_5 : triRankChunk 296 130 130 61 50 104 51931179 = 87670162 := by decide +kernel
private theorem hTR_o7_6 : triRankChunk 296 130 130 61 50 54 87670162 = 118639394 := by decide +kernel
private theorem hTR_o7_7 : triRankChunk 296 130 130 61 50 4 118639394 = 125736769 := by decide +kernel
private theorem hTR_o7_8 : triRankChunk 296 130 130 61 4 0 125736769 = 125742644 := by decide +kernel
private theorem hTR_o7 : triRankFastB 296 403 130 130 61 = 125742644 := by
  apply triRankFastB_of_chunk
  rw [show 403 + 1 = 50 + 354 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 354 = 50 + 304 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 304 = 50 + 254 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  rw [show 254 = 50 + 204 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_3]
  rw [show 204 = 50 + 154 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_4]
  rw [show 154 = 50 + 104 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_5]
  rw [show 104 = 50 + 54 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_6]
  rw [show 54 = 50 + 4 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_7]
  exact hTR_o7_8
private theorem hPK_o7_0 : pluckerChunk 403 130 130 61 533 8 65 cML_o7 rIL_o7 4340 28 635 0 0 = (817610, 8983416) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 403 130 130 61 533 8 65 cML_o7 rIL_o7 4340 28 607 817610 8983416 = (5860697, 78163467) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 403 130 130 61 533 8 65 cML_o7 rIL_o7 4340 28 579 5860697 78163467 = (18605909, 292338230) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 403 130 130 61 533 8 65 cML_o7 rIL_o7 4340 28 551 18605909 292338230 = (41966459, 760027015) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 403 130 130 61 533 8 65 cML_o7 rIL_o7 4340 28 523 41966459 760027015 = (77303425, 1606560204) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 403 130 130 61 533 8 65 cML_o7 rIL_o7 4340 28 495 77303425 1606560204 = (114107657, 2948256852) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 403 130 130 61 533 8 65 cML_o7 rIL_o7 4340 28 467 114107657 2948256852 = (148477620, 4875970948) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 403 130 130 61 533 8 65 cML_o7 rIL_o7 4340 28 439 148477620 4875970948 = (179841762, 7400372331) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 403 130 130 61 533 8 65 cML_o7 rIL_o7 4340 28 411 179841762 7400372331 = (207885686, 10418964738) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 403 130 130 61 533 8 65 cML_o7 rIL_o7 4340 28 383 207885686 10418964738 = (232528626, 13759075358) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 403 130 130 61 533 8 65 cML_o7 rIL_o7 4340 28 355 232528626 13759075358 = (253769006, 17230451098) := by decide +kernel
private theorem hPK_o7_11 : pluckerChunk 403 130 130 61 533 8 65 cML_o7 rIL_o7 4340 28 327 253769006 17230451098 = (271606826, 20642548598) := by decide +kernel
private theorem hPK_o7_12 : pluckerChunk 403 130 130 61 533 8 65 cML_o7 rIL_o7 4340 28 299 271606826 20642548598 = (286042086, 23804824498) := by decide +kernel
private theorem hPK_o7_13 : pluckerChunk 403 130 130 61 533 8 65 cML_o7 rIL_o7 4340 28 271 286042086 23804824498 = (297074786, 26526735438) := by decide +kernel
private theorem hPK_o7_14 : pluckerChunk 403 130 130 61 533 8 65 cML_o7 rIL_o7 4340 28 243 297074786 26526735438 = (304726280, 28623919090) := by decide +kernel
private theorem hPK_o7_15 : pluckerChunk 403 130 130 61 533 8 65 cML_o7 rIL_o7 4340 28 215 304726280 28623919090 = (309262476, 29990617080) := by decide +kernel
private theorem hPK_o7_16 : pluckerChunk 403 130 130 61 533 8 65 cML_o7 rIL_o7 4340 28 187 309262476 29990617080 = (311297320, 30660086988) := by decide +kernel
private theorem hPK_o7_17 : pluckerChunk 403 130 130 61 533 8 65 cML_o7 rIL_o7 4340 28 159 311297320 30660086988 = (311752796, 30823179729) := by decide +kernel
private theorem hPK_o7_18 : pluckerChunk 403 130 130 61 533 8 65 cML_o7 rIL_o7 4340 28 131 311752796 30823179729 = (311757196, 30824893964) := by decide +kernel
private theorem hPK_o7_19 : pluckerChunk 403 130 130 61 533 8 65 cML_o7 rIL_o7 4340 28 103 311757196 30824893964 = (311757196, 30824893964) := by decide +kernel
private theorem hPK_o7_20 : pluckerChunk 403 130 130 61 533 8 65 cML_o7 rIL_o7 4340 28 75 311757196 30824893964 = (311757196, 30824893964) := by decide +kernel
private theorem hPK_o7_21 : pluckerChunk 403 130 130 61 533 8 65 cML_o7 rIL_o7 4340 28 47 311757196 30824893964 = (311757196, 30824893964) := by decide +kernel
private theorem hPK_o7_22 : pluckerChunk 403 130 130 61 533 8 65 cML_o7 rIL_o7 4340 28 19 311757196 30824893964 = (311757196, 30824893964) := by decide +kernel
private theorem hPK_o7_23 : pluckerChunk 403 130 130 61 533 8 65 cML_o7 rIL_o7 4340 19 0 311757196 30824893964 = (311757196, 30824893964) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 403 130 130 61 533 8 = (311757196, 30824893964) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 130 + 533 = 28 + 635 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 635 = 28 + 607 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 607 = 28 + 579 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 579 = 28 + 551 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 551 = 28 + 523 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 523 = 28 + 495 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 495 = 28 + 467 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 467 = 28 + 439 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 439 = 28 + 411 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 411 = 28 + 383 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  rw [show 383 = 28 + 355 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_10]
  rw [show 355 = 28 + 327 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_11]
  rw [show 327 = 28 + 299 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_12]
  rw [show 299 = 28 + 271 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_13]
  rw [show 271 = 28 + 243 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_14]
  rw [show 243 = 28 + 215 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_15]
  rw [show 215 = 28 + 187 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_16]
  rw [show 187 = 28 + 159 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_17]
  rw [show 159 = 28 + 131 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_18]
  rw [show 131 = 28 + 103 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_19]
  rw [show 103 = 28 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_20]
  rw [show 75 = 28 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_21]
  rw [show 47 = 28 + 19 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_22]
  exact hPK_o7_23
private theorem row_o7_ok : rowCheck cell14.lo cell14.hi 1 (cell14.ones 7) = true := by
  change rowCheck 3101 3200 1 ⟨296, 403, 130, 130, 61, 8, 172671⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2015, 2077, 2139, 2201, 2263, 2325, 2387, 2449, 2510, 2570, 2629, 2687, 2744, 2800, 2855, 2909, 2962, 3014, 3065, 3115, 3164, 3212, 3259, 3305, 3350, 3394, 3437, 3479, 3520, 3560, 3599, 3637, 3674, 3710, 3745, 3779, 3812, 3844, 3875, 3905, 3934, 3962, 3989, 4015, 4040, 4064, 4087, 4109, 4130, 4150, 4169, 4187, 4204, 4220, 4235, 4249, 4262, 4274, 4285, 4295, 4304, 4312, 4319, 4325, 4330, 4334, 4337, 4339]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101, 2148, 2196, 2244, 2293, 2342, 2392, 2442, 2493, 2544, 2596, 2648, 2701, 2754, 2808, 2862, 2917, 2972, 3028, 3084, 3141, 3198, 3256, 3314, 3373, 3432, 3492, 3552, 3613, 3674, 3736, 3798, 3861, 3924, 3988, 4052, 4117, 4182, 4248, 4314]
private theorem hMF_o8 : cFastB 130 130 61 533 130 130 = 4340 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 4340 = 65 := by decide +kernel
private theorem hML_o8 : buildCMid 130 130 61 533 (nmin (403 + 1) 130) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 4340 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 403 130 130 61 = (1471260, 342693995, 123881611) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 296 130 130 61 50 354 0 = 422155 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 296 130 130 61 50 304 422155 = 3155680 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 296 130 130 61 50 254 3155680 = 10901705 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 296 130 130 61 50 204 10901705 = 26400009 := by decide +kernel
private theorem hTR_o8_4 : triRankChunk 296 130 130 61 50 154 26400009 = 51931179 := by decide +kernel
private theorem hTR_o8_5 : triRankChunk 296 130 130 61 50 104 51931179 = 87670162 := by decide +kernel
private theorem hTR_o8_6 : triRankChunk 296 130 130 61 50 54 87670162 = 118639394 := by decide +kernel
private theorem hTR_o8_7 : triRankChunk 296 130 130 61 50 4 118639394 = 125736769 := by decide +kernel
private theorem hTR_o8_8 : triRankChunk 296 130 130 61 4 0 125736769 = 125742644 := by decide +kernel
private theorem hTR_o8 : triRankFastB 296 403 130 130 61 = 125742644 := by
  apply triRankFastB_of_chunk
  rw [show 403 + 1 = 50 + 354 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 354 = 50 + 304 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 304 = 50 + 254 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  rw [show 254 = 50 + 204 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_3]
  rw [show 204 = 50 + 154 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_4]
  rw [show 154 = 50 + 104 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_5]
  rw [show 104 = 50 + 54 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_6]
  rw [show 54 = 50 + 4 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_7]
  exact hTR_o8_8
private theorem hPK_o8_0 : pluckerChunk 403 130 130 61 533 8 65 cML_o8 rIL_o8 4340 28 635 0 0 = (817610, 8983416) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 403 130 130 61 533 8 65 cML_o8 rIL_o8 4340 28 607 817610 8983416 = (5860697, 78163467) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 403 130 130 61 533 8 65 cML_o8 rIL_o8 4340 28 579 5860697 78163467 = (18605909, 292338230) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 403 130 130 61 533 8 65 cML_o8 rIL_o8 4340 28 551 18605909 292338230 = (41966459, 760027015) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 403 130 130 61 533 8 65 cML_o8 rIL_o8 4340 28 523 41966459 760027015 = (77303425, 1606560204) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 403 130 130 61 533 8 65 cML_o8 rIL_o8 4340 28 495 77303425 1606560204 = (114107657, 2948256852) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 403 130 130 61 533 8 65 cML_o8 rIL_o8 4340 28 467 114107657 2948256852 = (148477620, 4875970948) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 403 130 130 61 533 8 65 cML_o8 rIL_o8 4340 28 439 148477620 4875970948 = (179841762, 7400372331) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 403 130 130 61 533 8 65 cML_o8 rIL_o8 4340 28 411 179841762 7400372331 = (207885686, 10418964738) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 403 130 130 61 533 8 65 cML_o8 rIL_o8 4340 28 383 207885686 10418964738 = (232528626, 13759075358) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 403 130 130 61 533 8 65 cML_o8 rIL_o8 4340 28 355 232528626 13759075358 = (253769006, 17230451098) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 403 130 130 61 533 8 65 cML_o8 rIL_o8 4340 28 327 253769006 17230451098 = (271606826, 20642548598) := by decide +kernel
private theorem hPK_o8_12 : pluckerChunk 403 130 130 61 533 8 65 cML_o8 rIL_o8 4340 28 299 271606826 20642548598 = (286042086, 23804824498) := by decide +kernel
private theorem hPK_o8_13 : pluckerChunk 403 130 130 61 533 8 65 cML_o8 rIL_o8 4340 28 271 286042086 23804824498 = (297074786, 26526735438) := by decide +kernel
private theorem hPK_o8_14 : pluckerChunk 403 130 130 61 533 8 65 cML_o8 rIL_o8 4340 28 243 297074786 26526735438 = (304726280, 28623919090) := by decide +kernel
private theorem hPK_o8_15 : pluckerChunk 403 130 130 61 533 8 65 cML_o8 rIL_o8 4340 28 215 304726280 28623919090 = (309262476, 29990617080) := by decide +kernel
private theorem hPK_o8_16 : pluckerChunk 403 130 130 61 533 8 65 cML_o8 rIL_o8 4340 28 187 309262476 29990617080 = (311297320, 30660086988) := by decide +kernel
private theorem hPK_o8_17 : pluckerChunk 403 130 130 61 533 8 65 cML_o8 rIL_o8 4340 28 159 311297320 30660086988 = (311752796, 30823179729) := by decide +kernel
private theorem hPK_o8_18 : pluckerChunk 403 130 130 61 533 8 65 cML_o8 rIL_o8 4340 28 131 311752796 30823179729 = (311757196, 30824893964) := by decide +kernel
private theorem hPK_o8_19 : pluckerChunk 403 130 130 61 533 8 65 cML_o8 rIL_o8 4340 28 103 311757196 30824893964 = (311757196, 30824893964) := by decide +kernel
private theorem hPK_o8_20 : pluckerChunk 403 130 130 61 533 8 65 cML_o8 rIL_o8 4340 28 75 311757196 30824893964 = (311757196, 30824893964) := by decide +kernel
private theorem hPK_o8_21 : pluckerChunk 403 130 130 61 533 8 65 cML_o8 rIL_o8 4340 28 47 311757196 30824893964 = (311757196, 30824893964) := by decide +kernel
private theorem hPK_o8_22 : pluckerChunk 403 130 130 61 533 8 65 cML_o8 rIL_o8 4340 28 19 311757196 30824893964 = (311757196, 30824893964) := by decide +kernel
private theorem hPK_o8_23 : pluckerChunk 403 130 130 61 533 8 65 cML_o8 rIL_o8 4340 19 0 311757196 30824893964 = (311757196, 30824893964) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 403 130 130 61 533 8 = (311757196, 30824893964) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 130 + 533 = 28 + 635 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 635 = 28 + 607 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 607 = 28 + 579 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 579 = 28 + 551 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 551 = 28 + 523 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 523 = 28 + 495 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 495 = 28 + 467 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 467 = 28 + 439 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 439 = 28 + 411 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 411 = 28 + 383 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 383 = 28 + 355 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  rw [show 355 = 28 + 327 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_11]
  rw [show 327 = 28 + 299 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_12]
  rw [show 299 = 28 + 271 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_13]
  rw [show 271 = 28 + 243 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_14]
  rw [show 243 = 28 + 215 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_15]
  rw [show 215 = 28 + 187 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_16]
  rw [show 187 = 28 + 159 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_17]
  rw [show 159 = 28 + 131 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_18]
  rw [show 131 = 28 + 103 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_19]
  rw [show 103 = 28 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_20]
  rw [show 75 = 28 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_21]
  rw [show 47 = 28 + 19 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_22]
  exact hPK_o8_23
private theorem row_o8_ok : rowCheck cell14.lo cell14.hi 1 (cell14.ones 8) = true := by
  change rowCheck 3101 3200 1 ⟨296, 403, 130, 130, 61, 8, 172671⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2080, 2144, 2208, 2272, 2336, 2400, 2464, 2528, 2592, 2655, 2717, 2778, 2838, 2897, 2955, 3012, 3068, 3123, 3177, 3230, 3282, 3333, 3383, 3432, 3480, 3527, 3573, 3618, 3662, 3705, 3747, 3788, 3828, 3867, 3905, 3942, 3978, 4013, 4047, 4080, 4112, 4143, 4173, 4202, 4230, 4257, 4283, 4308, 4332, 4355, 4377, 4398, 4418, 4437, 4455, 4472, 4488, 4503, 4517, 4530, 4542, 4553, 4563, 4572, 4580, 4587, 4593, 4598, 4602, 4605, 4607]
private def rIL_o9 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138, 1172, 1207, 1242, 1278, 1314, 1351, 1388, 1426, 1464, 1503, 1542, 1582, 1622, 1663, 1704, 1746, 1788, 1831, 1874, 1918, 1962, 2007, 2052, 2098, 2144, 2191, 2238, 2286, 2334, 2383, 2432, 2482, 2532, 2583, 2634, 2686, 2738, 2791, 2844, 2898, 2952, 3007, 3062, 3118, 3174, 3231, 3288, 3346, 3404, 3463, 3522, 3582, 3642, 3703, 3764, 3826, 3888, 3951, 4014, 4078, 4142, 4207, 4272, 4338, 4404, 4471, 4538, 4606]
private theorem hMF_o9 : cFastB 134 134 63 541 134 134 = 4608 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 4608 = 67 := by decide +kernel
private theorem hML_o9 : buildCMid 134 134 63 541 (nmin (407 + 1) 134) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 3 4608 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 407 134 134 63 = (1571328, 370623360, 136318176) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 300 134 134 63 50 358 0 = 517313 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 300 134 134 63 50 308 517313 = 3577102 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 300 134 134 63 50 258 3577102 = 11971891 := by decide +kernel
private theorem hTR_o9_3 : triRankChunk 300 134 134 63 50 208 11971891 = 28527078 := by decide +kernel
private theorem hTR_o9_4 : triRankChunk 300 134 134 63 50 158 28527078 = 55648638 := by decide +kernel
private theorem hTR_o9_5 : triRankChunk 300 134 134 63 50 108 55648638 = 93632121 := by decide +kernel
private theorem hTR_o9_6 : triRankChunk 300 134 134 63 50 58 93632121 = 127460583 := by decide +kernel
private theorem hTR_o9_7 : triRankChunk 300 134 134 63 50 8 127460583 = 136228308 := by decide +kernel
private theorem hTR_o9_8 : triRankChunk 300 134 134 63 8 0 136228308 = 136263678 := by decide +kernel
private theorem hTR_o9 : triRankFastB 300 407 134 134 63 = 136263678 := by
  apply triRankFastB_of_chunk
  rw [show 407 + 1 = 50 + 358 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 358 = 50 + 308 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  rw [show 308 = 50 + 258 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_2]
  rw [show 258 = 50 + 208 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_3]
  rw [show 208 = 50 + 158 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_4]
  rw [show 158 = 50 + 108 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_5]
  rw [show 108 = 50 + 58 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_6]
  rw [show 58 = 50 + 8 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_7]
  exact hTR_o9_8
private theorem hPK_o9_0 : pluckerChunk 407 134 134 63 541 3 67 cML_o9 rIL_o9 4608 28 647 0 0 = (836825, 5010251) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 407 134 134 63 541 3 67 cML_o9 rIL_o9 4608 28 619 836825 5010251 = (6003203, 50043095) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 407 134 134 63 541 3 67 cML_o9 rIL_o9 4608 28 591 6003203 50043095 = (19074566, 204291481) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 407 134 134 63 541 3 67 cML_o9 rIL_o9 4608 28 563 19074566 204291481 = (43062911, 564408753) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 407 134 134 63 541 3 67 cML_o9 rIL_o9 4608 28 535 43062911 564408753 = (80056755, 1248389990) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 407 134 134 63 541 3 67 cML_o9 rIL_o9 4608 28 507 80056755 1248389990 = (120511432, 2377934083) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 407 134 134 63 541 3 67 cML_o9 rIL_o9 4608 28 479 120511432 2377934083 = (158848272, 4063459052) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 407 134 134 63 541 3 67 cML_o9 rIL_o9 4608 28 451 158848272 4063459052 = (194394105, 6379348331) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 407 134 134 63 541 3 67 cML_o9 rIL_o9 4608 28 423 194394105 6379348331 = (226613760, 9298982389) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 407 134 134 63 541 3 67 cML_o9 rIL_o9 4608 28 395 226613760 9298982389 = (255259585, 12683990656) := by decide +kernel
private theorem hPK_o9_10 : pluckerChunk 407 134 134 63 541 3 67 cML_o9 rIL_o9 4608 28 367 255259585 12683990656 = (280292873, 16340073660) := by decide +kernel
private theorem hPK_o9_11 : pluckerChunk 407 134 134 63 541 3 67 cML_o9 rIL_o9 4608 28 339 280292873 16340073660 = (301713489, 20064944824) := by decide +kernel
private theorem hPK_o9_12 : pluckerChunk 407 134 134 63 541 3 67 cML_o9 rIL_o9 4608 28 311 301713489 20064944824 = (319521433, 23656294516) := by decide +kernel
private theorem hPK_o9_13 : pluckerChunk 407 134 134 63 541 3 67 cML_o9 rIL_o9 4608 28 283 319521433 23656294516 = (333716705, 26911813104) := by decide +kernel
private theorem hPK_o9_14 : pluckerChunk 407 134 134 63 541 3 67 cML_o9 rIL_o9 4608 28 255 333716705 26911813104 = (344302400, 29630035891) := by decide +kernel
private theorem hPK_o9_15 : pluckerChunk 407 134 134 63 541 3 67 cML_o9 rIL_o9 4608 28 227 344302400 29630035891 = (351391559, 31642754646) := by decide +kernel
private theorem hPK_o9_16 : pluckerChunk 407 134 134 63 541 3 67 cML_o9 rIL_o9 4608 28 199 351391559 31642754646 = (355389210, 32886264690) := by decide +kernel
private theorem hPK_o9_17 : pluckerChunk 407 134 134 63 541 3 67 cML_o9 rIL_o9 4608 28 171 355389210 32886264690 = (357008793, 33435491922) := by decide +kernel
private theorem hPK_o9_18 : pluckerChunk 407 134 134 63 541 3 67 cML_o9 rIL_o9 4608 28 143 357008793 33435491922 = (357271076, 33532081590) := by decide +kernel
private theorem hPK_o9_19 : pluckerChunk 407 134 134 63 541 3 67 cML_o9 rIL_o9 4608 28 115 357271076 33532081590 = (357271078, 33532082403) := by decide +kernel
private theorem hPK_o9_20 : pluckerChunk 407 134 134 63 541 3 67 cML_o9 rIL_o9 4608 28 87 357271078 33532082403 = (357271078, 33532082403) := by decide +kernel
private theorem hPK_o9_21 : pluckerChunk 407 134 134 63 541 3 67 cML_o9 rIL_o9 4608 28 59 357271078 33532082403 = (357271078, 33532082403) := by decide +kernel
private theorem hPK_o9_22 : pluckerChunk 407 134 134 63 541 3 67 cML_o9 rIL_o9 4608 28 31 357271078 33532082403 = (357271078, 33532082403) := by decide +kernel
private theorem hPK_o9_23 : pluckerChunk 407 134 134 63 541 3 67 cML_o9 rIL_o9 4608 28 3 357271078 33532082403 = (357271078, 33532082403) := by decide +kernel
private theorem hPK_o9_24 : pluckerChunk 407 134 134 63 541 3 67 cML_o9 rIL_o9 4608 3 0 357271078 33532082403 = (357271078, 33532082403) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 407 134 134 63 541 3 = (357271078, 33532082403) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 134 + 541 = 28 + 647 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 647 = 28 + 619 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 619 = 28 + 591 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 591 = 28 + 563 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 563 = 28 + 535 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 535 = 28 + 507 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 507 = 28 + 479 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 479 = 28 + 451 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  rw [show 451 = 28 + 423 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_8]
  rw [show 423 = 28 + 395 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_9]
  rw [show 395 = 28 + 367 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_10]
  rw [show 367 = 28 + 339 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_11]
  rw [show 339 = 28 + 311 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_12]
  rw [show 311 = 28 + 283 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_13]
  rw [show 283 = 28 + 255 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_14]
  rw [show 255 = 28 + 227 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_15]
  rw [show 227 = 28 + 199 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_16]
  rw [show 199 = 28 + 171 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_17]
  rw [show 171 = 28 + 143 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_18]
  rw [show 143 = 28 + 115 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_19]
  rw [show 115 = 28 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_20]
  rw [show 87 = 28 + 59 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_21]
  rw [show 59 = 28 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_22]
  rw [show 31 = 28 + 3 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_23]
  exact hPK_o9_24
private theorem row_o9_ok : rowCheck cell14.lo cell14.hi 1 (cell14.ones 9) = true := by
  change rowCheck 3101 3200 1 ⟨300, 407, 134, 134, 63, 3, 1593⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 164, 177, 189, 200, 210, 219, 227, 234, 240, 245, 249, 252, 254]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253]
private theorem hMF_h0 : cFastB 30 30 14 116 30 30 = 255 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 255 = 15 := by decide +kernel
private theorem hML_h0 : buildCMid 30 30 14 116 (nmin (86 + 1) 30) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 255 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 86 30 30 14 = (18360, 921740, 352720) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 64 30 30 14 80 7 0 = 339792 := by decide +kernel
private theorem hTR_h0_1 : triRankChunk 64 30 30 14 7 0 339792 = 344790 := by decide +kernel
private theorem hTR_h0 : triRankFastB 64 86 30 30 14 = 344790 := by
  apply triRankFastB_of_chunk
  rw [show 86 + 1 = 80 + 7 by decide, triRankChunk_add, Nat.zero_add, hTR_h0_0]
  exact hTR_h0_1
private theorem hPK_h0_0 : pluckerChunk 86 30 30 14 116 1 15 cML_h0 rIL_h0 255 40 106 0 0 = (352091, 2016043) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 86 30 30 14 116 1 15 cML_h0 rIL_h0 255 40 66 352091 2016043 = (794990, 13345936) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 86 30 30 14 116 1 15 cML_h0 rIL_h0 255 40 26 794990 13345936 = (873125, 17813253) := by decide +kernel
private theorem hPK_h0_3 : pluckerChunk 86 30 30 14 116 1 15 cML_h0 rIL_h0 255 26 0 873125 17813253 = (873125, 17813253) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 86 30 30 14 116 1 = (873125, 17813253) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 30 + 116 = 40 + 106 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 106 = 40 + 66 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  rw [show 66 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_2]
  exact hPK_h0_3
private theorem row_h0_ok : rowCheck cell14.lo cell14.hi 2 (cell14.h0) = true := by
  change rowCheck 3101 3200 2 ⟨64, 86, 30, 30, 14, 1, 62⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

theorem window14_ok : windowCheck cell14 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h0_ok

private def cML_z0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 650, 679, 707, 734, 760, 785, 809, 832, 854, 875, 895, 914, 932, 949, 965, 980, 994, 1007, 1019, 1030, 1040, 1049, 1057, 1064, 1070, 1075, 1079, 1082, 1084]
private def rIL_z0 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059]
private theorem hMF_z0 : cFastB 64 64 30 263 64 64 = 1085 := by decide +kernel
private theorem hsB_z0 : Nat.sqrt 1085 = 32 := by decide +kernel
private theorem hML_z0 : buildCMid 64 64 30 263 (nmin (199 + 1) 64) 0 = cML_z0 := by decide +kernel
private theorem hRL_z0 : buildRInf 4 1085 200 1 = rIL_z0 := by decide +kernel
private theorem hPK_z0_0 : pluckerChunk 199 64 64 30 263 4 32 cML_z0 rIL_z0 1085 40 287 0 0 = (1055901, 8457993) := by decide +kernel
private theorem hPK_z0_1 : pluckerChunk 199 64 64 30 263 4 32 cML_z0 rIL_z0 1085 40 247 1055901 8457993 = (6536401, 81770038) := by decide +kernel
private theorem hPK_z0_2 : pluckerChunk 199 64 64 30 263 4 32 cML_z0 rIL_z0 1085 40 207 6536401 81770038 = (12199299, 289317662) := by decide +kernel
private theorem hPK_z0_3 : pluckerChunk 199 64 64 30 263 4 32 cML_z0 rIL_z0 1085 40 167 12199299 289317662 = (16172719, 586563682) := by decide +kernel
private theorem hPK_z0_4 : pluckerChunk 199 64 64 30 263 4 32 cML_z0 rIL_z0 1085 40 127 16172719 586563682 = (18410178, 840600606) := by decide +kernel
private theorem hPK_z0_5 : pluckerChunk 199 64 64 30 263 4 32 cML_z0 rIL_z0 1085 40 87 18410178 840600606 = (19055918, 936975149) := by decide +kernel
private theorem hPK_z0_6 : pluckerChunk 199 64 64 30 263 4 32 cML_z0 rIL_z0 1085 40 47 19055918 936975149 = (19066964, 938990673) := by decide +kernel
private theorem hPK_z0_7 : pluckerChunk 199 64 64 30 263 4 32 cML_z0 rIL_z0 1085 40 7 19066964 938990673 = (19066964, 938990673) := by decide +kernel
private theorem hPK_z0_8 : pluckerChunk 199 64 64 30 263 4 32 cML_z0 rIL_z0 1085 7 0 19066964 938990673 = (19066964, 938990673) := by decide +kernel
private theorem hPK_z0 : pluckerUGFast 199 64 64 30 263 4 = (19066964, 938990673) := by
  apply pluckerUGFast_of_chunk hMF_z0 hsB_z0 hML_z0 hRL_z0
  rw [show 64 + 263 = 40 + 287 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_0]
  rw [show 287 = 40 + 247 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_1]
  rw [show 247 = 40 + 207 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_2]
  rw [show 207 = 40 + 167 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_3]
  rw [show 167 = 40 + 127 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_4]
  rw [show 127 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_5]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_6]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_7]
  exact hPK_z0_8
private def cML_v0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 650, 679, 707, 734, 760, 785, 809, 832, 854, 875, 895, 914, 932, 949, 965, 980, 994, 1007, 1019, 1030, 1040, 1049, 1057, 1064, 1070, 1075, 1079, 1082, 1084]
private def rIL_v0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027, 1083]
private theorem hMF_v0 : cFastB 64 64 30 263 64 64 = 1085 := by decide +kernel
private theorem hsB_v0 : Nat.sqrt 1085 = 32 := by decide +kernel
private theorem hML_v0 : buildCMid 64 64 30 263 (nmin (199 + 1) 64) 0 = cML_v0 := by decide +kernel
private theorem hRL_v0 : buildRInf 59 1085 200 1 = rIL_v0 := by decide +kernel
private theorem hTS_v0 : triStatsFast 199 64 64 30 = (182280, 20954605, 7536410) := by decide +kernel
private theorem hTR_v0_0 : triRankChunk 146 64 64 30 80 120 0 = 838550 := by decide +kernel
private theorem hTR_v0_1 : triRankChunk 146 64 64 30 80 40 838550 = 6383720 := by decide +kernel
private theorem hTR_v0_2 : triRankChunk 146 64 64 30 40 0 6383720 = 7702245 := by decide +kernel
private theorem hTR_v0 : triRankFastB 146 199 64 64 30 = 7702245 := by
  apply triRankFastB_of_chunk
  rw [show 199 + 1 = 80 + 120 by decide, triRankChunk_add, Nat.zero_add, hTR_v0_0]
  rw [show 120 = 80 + 40 by decide, triRankChunk_add, Nat.zero_add, hTR_v0_1]
  exact hTR_v0_2
private theorem hPK_v0_0 : pluckerChunk 199 64 64 30 263 59 32 cML_v0 rIL_v0 1085 40 287 0 0 = (728651, 45924653) := by decide +kernel
private theorem hPK_v0_1 : pluckerChunk 199 64 64 30 263 59 32 cML_v0 rIL_v0 1085 40 247 728651 45924653 = (4230149, 291345851) := by decide +kernel
private theorem hPK_v0_2 : pluckerChunk 199 64 64 30 263 59 32 cML_v0 rIL_v0 1085 40 207 4230149 291345851 = (7066289, 578897311) := by decide +kernel
private theorem hPK_v0_3 : pluckerChunk 199 64 64 30 263 59 32 cML_v0 rIL_v0 1085 40 167 7066289 578897311 = (8176429, 733735156) := by decide +kernel
private theorem hPK_v0_4 : pluckerChunk 199 64 64 30 263 59 32 cML_v0 rIL_v0 1085 40 127 8176429 733735156 = (8225443, 742267674) := by decide +kernel
private theorem hPK_v0_5 : pluckerChunk 199 64 64 30 263 59 32 cML_v0 rIL_v0 1085 40 87 8225443 742267674 = (8225443, 742267674) := by decide +kernel
private theorem hPK_v0_6 : pluckerChunk 199 64 64 30 263 59 32 cML_v0 rIL_v0 1085 40 47 8225443 742267674 = (8225443, 742267674) := by decide +kernel
private theorem hPK_v0_7 : pluckerChunk 199 64 64 30 263 59 32 cML_v0 rIL_v0 1085 40 7 8225443 742267674 = (8225443, 742267674) := by decide +kernel
private theorem hPK_v0_8 : pluckerChunk 199 64 64 30 263 59 32 cML_v0 rIL_v0 1085 7 0 8225443 742267674 = (8225443, 742267674) := by decide +kernel
private theorem hPK_v0 : pluckerUGFast 199 64 64 30 263 59 = (8225443, 742267674) := by
  apply pluckerUGFast_of_chunk hMF_v0 hsB_v0 hML_v0 hRL_v0
  rw [show 64 + 263 = 40 + 287 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_0]
  rw [show 287 = 40 + 247 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_1]
  rw [show 247 = 40 + 207 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_2]
  rw [show 207 = 40 + 167 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_3]
  rw [show 167 = 40 + 127 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_4]
  rw [show 127 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_5]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_6]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_7]
  exact hPK_v0_8

theorem proof14stage0 :
    skewCheck cell14.lo cell14.hi 25000 4 ⟨146, 199, 64, 64, 30, 59, 119⟩ = true := by
  change skewCheck 3101 3200 25000 4 ⟨146, 199, 64, 64, 30, 59, 119⟩ = true
  exact skewCheck_of_vals hTS_v0 hTR_v0 hPK_z0 hPK_v0 (by decide +kernel)

private def cML_z1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 545, 571, 596, 620, 643, 665, 686, 706, 725, 743, 760, 776, 791, 805, 818, 830, 841, 851, 860, 868, 875, 881, 886, 890, 893, 895]
private def rIL_z1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884]
private theorem hMF_z1 : cFastB 58 58 27 239 58 58 = 896 := by decide +kernel
private theorem hsB_z1 : Nat.sqrt 896 = 29 := by decide +kernel
private theorem hML_z1 : buildCMid 58 58 27 239 (nmin (181 + 1) 58) 0 = cML_z1 := by decide +kernel
private theorem hRL_z1 : buildRInf 8 896 200 1 = rIL_z1 := by decide +kernel
private theorem hPK_z1_0 : pluckerChunk 181 58 58 27 239 8 29 cML_z1 rIL_z1 896 40 257 0 0 = (925001, 11114339) := by decide +kernel
private theorem hPK_z1_1 : pluckerChunk 181 58 58 27 239 8 29 cML_z1 rIL_z1 896 40 217 925001 11114339 = (5147416, 93744954) := by decide +kernel
private theorem hPK_z1_2 : pluckerChunk 181 58 58 27 239 8 29 cML_z1 rIL_z1 896 40 177 5147416 93744954 = (8788051, 276460243) := by decide +kernel
private theorem hPK_z1_3 : pluckerChunk 181 58 58 27 239 8 29 cML_z1 rIL_z1 896 40 137 8788051 276460243 = (10997331, 473703523) := by decide +kernel
private theorem hPK_z1_4 : pluckerChunk 181 58 58 27 239 8 29 cML_z1 rIL_z1 896 40 97 10997331 473703523 = (11801381, 575145767) := by decide +kernel
private theorem hPK_z1_5 : pluckerChunk 181 58 58 27 239 8 29 cML_z1 rIL_z1 896 40 57 11801381 575145767 = (11836841, 580765517) := by decide +kernel
private theorem hPK_z1_6 : pluckerChunk 181 58 58 27 239 8 29 cML_z1 rIL_z1 896 40 17 11836841 580765517 = (11836841, 580765517) := by decide +kernel
private theorem hPK_z1_7 : pluckerChunk 181 58 58 27 239 8 29 cML_z1 rIL_z1 896 17 0 11836841 580765517 = (11836841, 580765517) := by decide +kernel
private theorem hPK_z1 : pluckerUGFast 181 58 58 27 239 8 = (11836841, 580765517) := by
  apply pluckerUGFast_of_chunk hMF_z1 hsB_z1 hML_z1 hRL_z1
  rw [show 58 + 239 = 40 + 257 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_0]
  rw [show 257 = 40 + 217 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_1]
  rw [show 217 = 40 + 177 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_2]
  rw [show 177 = 40 + 137 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_3]
  rw [show 137 = 40 + 97 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_4]
  rw [show 97 = 40 + 57 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_5]
  rw [show 57 = 40 + 17 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_6]
  exact hPK_z1_7
private def cML_v1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 545, 571, 596, 620, 643, 665, 686, 706, 725, 743, 760, 776, 791, 805, 818, 830, 841, 851, 860, 868, 875, 881, 886, 890, 893, 895]
private def rIL_v1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867]
private theorem hMF_v1 : cFastB 58 58 27 239 58 58 = 896 := by decide +kernel
private theorem hsB_v1 : Nat.sqrt 896 = 29 := by decide +kernel
private theorem hML_v1 : buildCMid 58 58 27 239 (nmin (181 + 1) 58) 0 = cML_v1 := by decide +kernel
private theorem hRL_v1 : buildRInf 39 896 200 1 = rIL_v1 := by decide +kernel
private theorem hTS_v1 : triStatsFast 181 58 58 27 = (137088, 14326816, 5132330) := by decide +kernel
private theorem hTR_v1_0 : triRankChunk 133 58 58 27 80 102 0 = 770563 := by decide +kernel
private theorem hTR_v1_1 : triRankChunk 133 58 58 27 80 22 770563 = 5057507 := by decide +kernel
private theorem hTR_v1_2 : triRankChunk 133 58 58 27 22 0 5057507 = 5294821 := by decide +kernel
private theorem hTR_v1 : triRankFastB 133 181 58 58 27 = 5294821 := by
  apply triRankFastB_of_chunk
  rw [show 181 + 1 = 80 + 102 by decide, triRankChunk_add, Nat.zero_add, hTR_v1_0]
  rw [show 102 = 80 + 22 by decide, triRankChunk_add, Nat.zero_add, hTR_v1_1]
  exact hTR_v1_2
private theorem hPK_v1_0 : pluckerChunk 181 58 58 27 239 39 29 cML_v1 rIL_v1 896 40 257 0 0 = (740551, 31863011) := by decide +kernel
private theorem hPK_v1_1 : pluckerChunk 181 58 58 27 239 39 29 cML_v1 rIL_v1 896 40 217 740551 31863011 = (3932260, 198736204) := by decide +kernel
private theorem hPK_v1_2 : pluckerChunk 181 58 58 27 239 39 29 cML_v1 rIL_v1 896 40 177 3932260 198736204 = (6263300, 400498084) := by decide +kernel
private theorem hPK_v1_3 : pluckerChunk 181 58 58 27 239 39 29 cML_v1 rIL_v1 896 40 137 6263300 400498084 = (7167301, 512944337) := by decide +kernel
private theorem hPK_v1_4 : pluckerChunk 181 58 58 27 239 39 29 cML_v1 rIL_v1 896 40 97 7167301 512944337 = (7201829, 518411800) := by decide +kernel
private theorem hPK_v1_5 : pluckerChunk 181 58 58 27 239 39 29 cML_v1 rIL_v1 896 40 57 7201829 518411800 = (7201829, 518411800) := by decide +kernel
private theorem hPK_v1_6 : pluckerChunk 181 58 58 27 239 39 29 cML_v1 rIL_v1 896 40 17 7201829 518411800 = (7201829, 518411800) := by decide +kernel
private theorem hPK_v1_7 : pluckerChunk 181 58 58 27 239 39 29 cML_v1 rIL_v1 896 17 0 7201829 518411800 = (7201829, 518411800) := by decide +kernel
private theorem hPK_v1 : pluckerUGFast 181 58 58 27 239 39 = (7201829, 518411800) := by
  apply pluckerUGFast_of_chunk hMF_v1 hsB_v1 hML_v1 hRL_v1
  rw [show 58 + 239 = 40 + 257 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_0]
  rw [show 257 = 40 + 217 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_1]
  rw [show 217 = 40 + 177 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_2]
  rw [show 177 = 40 + 137 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_3]
  rw [show 137 = 40 + 97 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_4]
  rw [show 97 = 40 + 57 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_5]
  rw [show 57 = 40 + 17 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_6]
  exact hPK_v1_7

theorem proof14stage1 :
    skewCheck cell14.lo cell14.hi 25000 8 ⟨133, 181, 58, 58, 27, 39, 119⟩ = true := by
  change skewCheck 3101 3200 25000 8 ⟨133, 181, 58, 58, 27, 39, 119⟩ = true
  exact skewCheck_of_vals hTS_v1 hTR_v1 hPK_z1 hPK_v1 (by decide +kernel)

private def cML_z2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 512, 537, 561, 584, 606, 627, 647, 666, 684, 701, 717, 732, 746, 759, 771, 782, 792, 801, 809, 816, 822, 827, 831, 834, 836]
private def rIL_z2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442, 468, 495, 522, 550, 578, 607, 636, 666, 696, 727, 758, 790, 822]
private theorem hMF_z2 : cFastB 56 56 26 234 56 56 = 837 := by decide +kernel
private theorem hsB_z2 : Nat.sqrt 837 = 28 := by decide +kernel
private theorem hML_z2 : buildCMid 56 56 26 234 (nmin (178 + 1) 56) 0 = cML_z2 := by decide +kernel
private theorem hRL_z2 : buildRInf 12 837 200 1 = rIL_z2 := by decide +kernel
private theorem hPK_z2_0 : pluckerChunk 178 56 56 26 234 12 28 cML_z2 rIL_z2 837 40 250 0 0 = (883351, 14149070) := by decide +kernel
private theorem hPK_z2_1 : pluckerChunk 178 56 56 26 234 12 28 cML_z2 rIL_z2 837 40 210 883351 14149070 = (4688267, 109403581) := by decide +kernel
private theorem hPK_z2_2 : pluckerChunk 178 56 56 26 234 12 28 cML_z2 rIL_z2 837 40 170 4688267 109403581 = (7735632, 288375158) := by decide +kernel
private theorem hPK_z2_3 : pluckerChunk 178 56 56 26 234 12 28 cML_z2 rIL_z2 837 40 130 7735632 288375158 = (9443812, 455348678) := by decide +kernel
private theorem hPK_z2_4 : pluckerChunk 178 56 56 26 234 12 28 cML_z2 rIL_z2 837 40 90 9443812 455348678 = (9887458, 514472526) := by decide +kernel
private theorem hPK_z2_5 : pluckerChunk 178 56 56 26 234 12 28 cML_z2 rIL_z2 837 40 50 9887458 514472526 = (9888882, 514712648) := by decide +kernel
private theorem hPK_z2_6 : pluckerChunk 178 56 56 26 234 12 28 cML_z2 rIL_z2 837 40 10 9888882 514712648 = (9888882, 514712648) := by decide +kernel
private theorem hPK_z2_7 : pluckerChunk 178 56 56 26 234 12 28 cML_z2 rIL_z2 837 10 0 9888882 514712648 = (9888882, 514712648) := by decide +kernel
private theorem hPK_z2 : pluckerUGFast 178 56 56 26 234 12 = (9888882, 514712648) := by
  apply pluckerUGFast_of_chunk hMF_z2 hsB_z2 hML_z2 hRL_z2
  rw [show 56 + 234 = 40 + 250 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_0]
  rw [show 250 = 40 + 210 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_1]
  rw [show 210 = 40 + 170 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_2]
  rw [show 170 = 40 + 130 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_3]
  rw [show 130 = 40 + 90 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_4]
  rw [show 90 = 40 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_5]
  rw [show 50 = 40 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_6]
  exact hPK_z2_7
private def cML_v2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 512, 537, 561, 584, 606, 627, 647, 666, 684, 701, 717, 732, 746, 759, 771, 782, 792, 801, 809, 816, 822, 827, 831, 834, 836]
private def rIL_v2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 720, 765, 811]
private theorem hMF_v2 : cFastB 56 56 26 234 56 56 = 837 := by decide +kernel
private theorem hsB_v2 : Nat.sqrt 837 = 28 := by decide +kernel
private theorem hML_v2 : buildCMid 56 56 26 234 (nmin (178 + 1) 56) 0 = cML_v2 := by decide +kernel
private theorem hRL_v2 : buildRInf 29 837 200 1 = rIL_v2 := by decide +kernel
private theorem hTS_v2 : triStatsFast 178 56 56 26 = (126387, 12958992, 4569453) := by decide +kernel
private theorem hTR_v2_0 : triRankChunk 131 56 56 26 80 99 0 = 728769 := by decide +kernel
private theorem hTR_v2_1 : triRankChunk 131 56 56 26 80 19 728769 = 4678213 := by decide +kernel
private theorem hTR_v2_2 : triRankChunk 131 56 56 26 19 0 4678213 = 4834488 := by decide +kernel
private theorem hTR_v2 : triRankFastB 131 178 56 56 26 = 4834488 := by
  apply triRankFastB_of_chunk
  rw [show 178 + 1 = 80 + 99 by decide, triRankChunk_add, Nat.zero_add, hTR_v2_0]
  rw [show 99 = 80 + 19 by decide, triRankChunk_add, Nat.zero_add, hTR_v2_1]
  exact hTR_v2_2
private theorem hPK_v2_0 : pluckerChunk 178 56 56 26 234 29 28 cML_v2 rIL_v2 837 40 250 0 0 = (782201, 25830824) := by decide +kernel
private theorem hPK_v2_1 : pluckerChunk 178 56 56 26 234 29 28 cML_v2 rIL_v2 837 40 210 782201 25830824 = (4040251, 166406066) := by decide +kernel
private theorem hPK_v2_2 : pluckerChunk 178 56 56 26 234 29 28 cML_v2 rIL_v2 837 40 170 4040251 166406066 = (6426711, 353499826) := by decide +kernel
private theorem hPK_v2_3 : pluckerChunk 178 56 56 26 234 29 28 cML_v2 rIL_v2 837 40 130 6426711 353499826 = (7474886, 475835756) := by decide +kernel
private theorem hPK_v2_4 : pluckerChunk 178 56 56 26 234 29 28 cML_v2 rIL_v2 837 40 90 7474886 475835756 = (7553245, 487591087) := by decide +kernel
private theorem hPK_v2_5 : pluckerChunk 178 56 56 26 234 29 28 cML_v2 rIL_v2 837 40 50 7553245 487591087 = (7553245, 487591087) := by decide +kernel
private theorem hPK_v2_6 : pluckerChunk 178 56 56 26 234 29 28 cML_v2 rIL_v2 837 40 10 7553245 487591087 = (7553245, 487591087) := by decide +kernel
private theorem hPK_v2_7 : pluckerChunk 178 56 56 26 234 29 28 cML_v2 rIL_v2 837 10 0 7553245 487591087 = (7553245, 487591087) := by decide +kernel
private theorem hPK_v2 : pluckerUGFast 178 56 56 26 234 29 = (7553245, 487591087) := by
  apply pluckerUGFast_of_chunk hMF_v2 hsB_v2 hML_v2 hRL_v2
  rw [show 56 + 234 = 40 + 250 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_0]
  rw [show 250 = 40 + 210 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_1]
  rw [show 210 = 40 + 170 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_2]
  rw [show 170 = 40 + 130 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_3]
  rw [show 130 = 40 + 90 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_4]
  rw [show 90 = 40 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_5]
  rw [show 50 = 40 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_6]
  exact hPK_v2_7

theorem proof14stage2 :
    skewCheck cell14.lo cell14.hi 25000 12 ⟨131, 178, 56, 56, 26, 29, 119⟩ = true := by
  change skewCheck 3101 3200 25000 12 ⟨131, 178, 56, 56, 26, 29, 119⟩ = true
  exact skewCheck_of_vals hTS_v2 hTR_v2 hPK_z2 hPK_v2 (by decide +kernel)

private def cML_z3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 449, 472, 494, 515, 535, 554, 572, 589, 605, 620, 634, 647, 659, 670, 680, 689, 697, 704, 710, 715, 719, 722, 724]
private def rIL_z3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526, 555, 585, 615, 646, 677, 709]
private theorem hMF_z3 : cFastB 52 52 24 218 52 52 = 725 := by decide +kernel
private theorem hsB_z3 : Nat.sqrt 725 = 26 := by decide +kernel
private theorem hML_z3 : buildCMid 52 52 24 218 (nmin (166 + 1) 52) 0 = cML_z3 := by decide +kernel
private theorem hRL_z3 : buildRInf 14 725 200 1 = rIL_z3 := by decide +kernel
private theorem hPK_z3_0 : pluckerChunk 166 52 52 24 218 14 26 cML_z3 rIL_z3 725 40 230 0 0 = (800051, 14418626) := by decide +kernel
private theorem hPK_z3_1 : pluckerChunk 166 52 52 24 218 14 26 cML_z3 rIL_z3 725 40 190 800051 14418626 = (3834836, 103131762) := by decide +kernel
private theorem hPK_z3_2 : pluckerChunk 166 52 52 24 218 14 26 cML_z3 rIL_z3 725 40 150 3834836 103131762 = (5986456, 243690402) := by decide +kernel
private theorem hPK_z3_3 : pluckerChunk 166 52 52 24 218 14 26 cML_z3 rIL_z3 725 40 110 5986456 243690402 = (6978332, 346448151) := by decide +kernel
private theorem hPK_z3_4 : pluckerChunk 166 52 52 24 218 14 26 cML_z3 rIL_z3 725 40 70 6978332 346448151 = (7078131, 360053491) := by decide +kernel
private theorem hPK_z3_5 : pluckerChunk 166 52 52 24 218 14 26 cML_z3 rIL_z3 725 40 30 7078131 360053491 = (7078131, 360053491) := by decide +kernel
private theorem hPK_z3_6 : pluckerChunk 166 52 52 24 218 14 26 cML_z3 rIL_z3 725 30 0 7078131 360053491 = (7078131, 360053491) := by decide +kernel
private theorem hPK_z3 : pluckerUGFast 166 52 52 24 218 14 = (7078131, 360053491) := by
  apply pluckerUGFast_of_chunk hMF_z3 hsB_z3 hML_z3 hRL_z3
  rw [show 52 + 218 = 40 + 230 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_0]
  rw [show 230 = 40 + 190 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_1]
  rw [show 190 = 40 + 150 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_2]
  rw [show 150 = 40 + 110 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_3]
  rw [show 110 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_4]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_5]
  exact hPK_z3_6
private def cML_v3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 449, 472, 494, 515, 535, 554, 572, 589, 605, 620, 634, 647, 659, 670, 680, 689, 697, 704, 710, 715, 719, 722, 724]
private def rIL_v3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 468, 504, 541, 578, 616, 654, 693]
private theorem hMF_v3 : cFastB 52 52 24 218 52 52 = 725 := by decide +kernel
private theorem hsB_v3 : Nat.sqrt 725 = 26 := by decide +kernel
private theorem hML_v3 : buildCMid 52 52 24 218 (nmin (166 + 1) 52) 0 = cML_v3 := by decide +kernel
private theorem hRL_v3 : buildRInf 23 725 200 1 = rIL_v3 := by decide +kernel
private theorem hTS_v3 : triStatsFast 166 52 52 24 = (102225, 9769375, 3429500) := by decide +kernel
private theorem hTR_v3_0 : triRankChunk 122 52 52 24 80 87 0 = 674849 := by decide +kernel
private theorem hTR_v3_1 : triRankChunk 122 52 52 24 80 7 674849 = 3629650 := by decide +kernel
private theorem hTR_v3_2 : triRankChunk 122 52 52 24 7 0 3629650 = 3639520 := by decide +kernel
private theorem hTR_v3 : triRankFastB 122 166 52 52 24 = 3639520 := by
  apply triRankFastB_of_chunk
  rw [show 166 + 1 = 80 + 87 by decide, triRankChunk_add, Nat.zero_add, hTR_v3_0]
  rw [show 87 = 80 + 7 by decide, triRankChunk_add, Nat.zero_add, hTR_v3_1]
  exact hTR_v3_2
private theorem hPK_v3_0 : pluckerChunk 166 52 52 24 218 23 26 cML_v3 rIL_v3 725 40 230 0 0 = (746501, 20174684) := by decide +kernel
private theorem hPK_v3_1 : pluckerChunk 166 52 52 24 218 23 26 cML_v3 rIL_v3 725 40 190 746501 20174684 = (3515783, 127983418) := by decide +kernel
private theorem hPK_v3_2 : pluckerChunk 166 52 52 24 218 23 26 cML_v3 rIL_v3 725 40 150 3515783 127983418 = (5367003, 267924818) := by decide +kernel
private theorem hPK_v3_3 : pluckerChunk 166 52 52 24 218 23 26 cML_v3 rIL_v3 725 40 110 5367003 267924818 = (6063443, 346661618) := by decide +kernel
private theorem hPK_v3_4 : pluckerChunk 166 52 52 24 218 23 26 cML_v3 rIL_v3 725 40 70 6063443 346661618 = (6083694, 349627160) := by decide +kernel
private theorem hPK_v3_5 : pluckerChunk 166 52 52 24 218 23 26 cML_v3 rIL_v3 725 40 30 6083694 349627160 = (6083694, 349627160) := by decide +kernel
private theorem hPK_v3_6 : pluckerChunk 166 52 52 24 218 23 26 cML_v3 rIL_v3 725 30 0 6083694 349627160 = (6083694, 349627160) := by decide +kernel
private theorem hPK_v3 : pluckerUGFast 166 52 52 24 218 23 = (6083694, 349627160) := by
  apply pluckerUGFast_of_chunk hMF_v3 hsB_v3 hML_v3 hRL_v3
  rw [show 52 + 218 = 40 + 230 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_0]
  rw [show 230 = 40 + 190 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_1]
  rw [show 190 = 40 + 150 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_2]
  rw [show 150 = 40 + 110 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_3]
  rw [show 110 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_4]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_5]
  exact hPK_v3_6

theorem proof14stage3 :
    skewCheck cell14.lo cell14.hi 25000 14 ⟨122, 166, 52, 52, 24, 23, 119⟩ = true := by
  change skewCheck 3101 3200 25000 14 ⟨122, 166, 52, 52, 24, 23, 119⟩ = true
  exact skewCheck_of_vals hTS_v3 hTR_v3 hPK_z3 hPK_v3 (by decide +kernel)

private def cML_z4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 419, 441, 462, 482, 501, 519, 536, 552, 567, 581, 594, 606, 617, 627, 636, 644, 651, 657, 662, 666, 669, 671]
private def rIL_z4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553, 584, 616, 648]
private theorem hMF_z4 : cFastB 50 50 23 210 50 50 = 672 := by decide +kernel
private theorem hsB_z4 : Nat.sqrt 672 = 25 := by decide +kernel
private theorem hML_z4 : buildCMid 50 50 23 210 (nmin (160 + 1) 50) 0 = cML_z4 := by decide +kernel
private theorem hRL_z4 : buildRInf 16 672 200 1 = rIL_z4 := by decide +kernel
private theorem hPK_z4_0 : pluckerChunk 160 50 50 23 210 16 25 cML_z4 rIL_z4 672 40 220 0 0 = (752451, 15068016) := by decide +kernel
private theorem hPK_z4_1 : pluckerChunk 160 50 50 23 210 16 25 cML_z4 rIL_z4 672 40 180 752451 15068016 = (3394718, 101067815) := by decide +kernel
private theorem hPK_z4_2 : pluckerChunk 160 50 50 23 210 16 25 cML_z4 rIL_z4 672 40 140 3394718 101067815 = (5134878, 222186695) := by decide +kernel
private theorem hPK_z4_3 : pluckerChunk 160 50 50 23 210 16 25 cML_z4 rIL_z4 672 40 100 5134878 222186695 = (5803934, 293783552) := by decide +kernel
private theorem hPK_z4_4 : pluckerChunk 160 50 50 23 210 16 25 cML_z4 rIL_z4 672 40 60 5803934 293783552 = (5827922, 297134028) := by decide +kernel
private theorem hPK_z4_5 : pluckerChunk 160 50 50 23 210 16 25 cML_z4 rIL_z4 672 40 20 5827922 297134028 = (5827922, 297134028) := by decide +kernel
private theorem hPK_z4_6 : pluckerChunk 160 50 50 23 210 16 25 cML_z4 rIL_z4 672 20 0 5827922 297134028 = (5827922, 297134028) := by decide +kernel
private theorem hPK_z4 : pluckerUGFast 160 50 50 23 210 16 = (5827922, 297134028) := by
  apply pluckerUGFast_of_chunk hMF_z4 hsB_z4 hML_z4 hRL_z4
  rw [show 50 + 210 = 40 + 220 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_0]
  rw [show 220 = 40 + 180 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_1]
  rw [show 180 = 40 + 140 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_2]
  rw [show 140 = 40 + 100 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_3]
  rw [show 100 = 40 + 60 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_4]
  rw [show 60 = 40 + 20 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_5]
  exact hPK_z4_6
private def cML_v4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 419, 441, 462, 482, 501, 519, 536, 552, 567, 581, 594, 606, 617, 627, 636, 644, 651, 657, 662, 666, 669, 671]
private def rIL_v4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454, 486, 519, 552, 586, 620, 655]
private theorem hMF_v4 : cFastB 50 50 23 210 50 50 = 672 := by decide +kernel
private theorem hsB_v4 : Nat.sqrt 672 = 25 := by decide +kernel
private theorem hML_v4 : buildCMid 50 50 23 210 (nmin (160 + 1) 50) 0 = cML_v4 := by decide +kernel
private theorem hRL_v4 : buildRInf 19 672 200 1 = rIL_v4 := by decide +kernel
private theorem hTS_v4 : triStatsFast 160 50 50 23 = (91392, 8415736, 2946960) := by decide +kernel
private theorem hTR_v4_0 : triRankChunk 117 50 50 23 80 81 0 = 635602 := by decide +kernel
private theorem hTR_v4_1 : triRankChunk 117 50 50 23 80 1 635602 = 3101553 := by decide +kernel
private theorem hTR_v4_2 : triRankChunk 117 50 50 23 1 0 3101553 = 3101670 := by decide +kernel
private theorem hTR_v4 : triRankFastB 117 160 50 50 23 = 3101670 := by
  apply triRankFastB_of_chunk
  rw [show 160 + 1 = 80 + 81 by decide, triRankChunk_add, Nat.zero_add, hTR_v4_0]
  rw [show 81 = 80 + 1 by decide, triRankChunk_add, Nat.zero_add, hTR_v4_1]
  exact hTR_v4_2
private theorem hPK_v4_0 : pluckerChunk 160 50 50 23 210 19 25 cML_v4 rIL_v4 672 40 220 0 0 = (734601, 16915302) := by decide +kernel
private theorem hPK_v4_1 : pluckerChunk 160 50 50 23 210 19 25 cML_v4 rIL_v4 672 40 180 734601 16915302 = (3292773, 108490930) := by decide +kernel
private theorem hPK_v4_2 : pluckerChunk 160 50 50 23 210 19 25 cML_v4 rIL_v4 672 40 140 3292773 108490930 = (4940373, 228769210) := by decide +kernel
private theorem hPK_v4_3 : pluckerChunk 160 50 50 23 210 19 25 cML_v4 rIL_v4 672 40 100 4940373 228769210 = (5520918, 292636776) := by decide +kernel
private theorem hPK_v4_4 : pluckerChunk 160 50 50 23 210 19 25 cML_v4 rIL_v4 672 40 60 5520918 292636776 = (5531834, 294203044) := by decide +kernel
private theorem hPK_v4_5 : pluckerChunk 160 50 50 23 210 19 25 cML_v4 rIL_v4 672 40 20 5531834 294203044 = (5531834, 294203044) := by decide +kernel
private theorem hPK_v4_6 : pluckerChunk 160 50 50 23 210 19 25 cML_v4 rIL_v4 672 20 0 5531834 294203044 = (5531834, 294203044) := by decide +kernel
private theorem hPK_v4 : pluckerUGFast 160 50 50 23 210 19 = (5531834, 294203044) := by
  apply pluckerUGFast_of_chunk hMF_v4 hsB_v4 hML_v4 hRL_v4
  rw [show 50 + 210 = 40 + 220 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_0]
  rw [show 220 = 40 + 180 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_1]
  rw [show 180 = 40 + 140 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_2]
  rw [show 140 = 40 + 100 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_3]
  rw [show 100 = 40 + 60 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_4]
  rw [show 60 = 40 + 20 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_5]
  exact hPK_v4_6

theorem proof14stage4 :
    skewCheck cell14.lo cell14.hi 25000 16 ⟨117, 160, 50, 50, 23, 19, 119⟩ = true := by
  change skewCheck 3101 3200 25000 16 ⟨117, 160, 50, 50, 23, 19, 119⟩ = true
  exact skewCheck_of_vals hTS_v4 hTR_v4 hPK_z4 hPK_v4 (by decide +kernel)

private def cML_z5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 335, 354, 372, 389, 405, 420, 434, 447, 459, 470, 480, 489, 497, 504, 510, 515, 519, 522, 524]
private def rIL_z5 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510]
private theorem hMF_z5 : cFastB 44 44 20 186 44 44 = 525 := by decide +kernel
private theorem hsB_z5 : Nat.sqrt 525 = 22 := by decide +kernel
private theorem hML_z5 : buildCMid 44 44 20 186 (nmin (142 + 1) 44) 0 = cML_z5 := by decide +kernel
private theorem hRL_z5 : buildRInf 15 525 200 1 = rIL_z5 := by decide +kernel
private theorem hPK_z5_0 : pluckerChunk 142 44 44 20 186 15 22 cML_z5 rIL_z5 525 40 190 0 0 = (651301, 12396452) := by decide +kernel
private theorem hPK_z5_1 : pluckerChunk 142 44 44 20 186 15 22 cML_z5 rIL_z5 525 40 150 651301 12396452 = (2414834, 74252000) := by decide +kernel
private theorem hPK_z5_2 : pluckerChunk 142 44 44 20 186 15 22 cML_z5 rIL_z5 525 40 110 2414834 74252000 = (3363334, 143826400) := by decide +kernel
private theorem hPK_z5_3 : pluckerChunk 142 44 44 20 186 15 22 cML_z5 rIL_z5 525 40 70 3363334 143826400 = (3541624, 162874909) := by decide +kernel
private theorem hPK_z5_4 : pluckerChunk 142 44 44 20 186 15 22 cML_z5 rIL_z5 525 40 30 3541624 162874909 = (3541624, 162874909) := by decide +kernel
private theorem hPK_z5_5 : pluckerChunk 142 44 44 20 186 15 22 cML_z5 rIL_z5 525 30 0 3541624 162874909 = (3541624, 162874909) := by decide +kernel
private theorem hPK_z5 : pluckerUGFast 142 44 44 20 186 15 = (3541624, 162874909) := by
  apply pluckerUGFast_of_chunk hMF_z5 hsB_z5 hML_z5 hRL_z5
  rw [show 44 + 186 = 40 + 190 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_0]
  rw [show 190 = 40 + 150 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_1]
  rw [show 150 = 40 + 110 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_2]
  rw [show 110 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_3]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_4]
  exact hPK_z5_5
private def cML_v5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 335, 354, 372, 389, 405, 420, 434, 447, 459, 470, 480, 489, 497, 504, 510, 515, 519, 522, 524]
private def rIL_v5 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522]
private theorem hMF_v5 : cFastB 44 44 20 186 44 44 = 525 := by decide +kernel
private theorem hsB_v5 : Nat.sqrt 525 = 22 := by decide +kernel
private theorem hML_v5 : buildCMid 44 44 20 186 (nmin (142 + 1) 44) 0 = cML_v5 := by decide +kernel
private theorem hRL_v5 : buildRInf 16 525 200 1 = rIL_v5 := by decide +kernel
private theorem hTS_v5 : triStatsFast 142 44 44 20 = (63525, 5185775, 1799910) := by decide +kernel
private theorem hTR_v5_0 : triRankChunk 104 44 44 20 80 63 0 = 567412 := by decide +kernel
private theorem hTR_v5_1 : triRankChunk 104 44 44 20 63 0 567412 = 1925241 := by decide +kernel
private theorem hTR_v5 : triRankFastB 104 142 44 44 20 = 1925241 := by
  apply triRankFastB_of_chunk
  rw [show 142 + 1 = 80 + 63 by decide, triRankChunk_add, Nat.zero_add, hTR_v5_0]
  exact hTR_v5_1
private theorem hPK_v5_0 : pluckerChunk 142 44 44 20 186 16 22 cML_v5 rIL_v5 525 40 190 0 0 = (645351, 12928914) := by decide +kernel
private theorem hPK_v5_1 : pluckerChunk 142 44 44 20 186 16 22 cML_v5 rIL_v5 525 40 150 645351 12928914 = (2385650, 75882337) := by decide +kernel
private theorem hPK_v5_2 : pluckerChunk 142 44 44 20 186 16 22 cML_v5 rIL_v5 525 40 110 2385650 75882337 = (3310030, 144708537) := by decide +kernel
private theorem hPK_v5_3 : pluckerChunk 142 44 44 20 186 16 22 cML_v5 rIL_v5 525 40 70 3310030 144708537 = (3473004, 162265958) := by decide +kernel
private theorem hPK_v5_4 : pluckerChunk 142 44 44 20 186 16 22 cML_v5 rIL_v5 525 40 30 3473004 162265958 = (3473004, 162265958) := by decide +kernel
private theorem hPK_v5_5 : pluckerChunk 142 44 44 20 186 16 22 cML_v5 rIL_v5 525 30 0 3473004 162265958 = (3473004, 162265958) := by decide +kernel
private theorem hPK_v5 : pluckerUGFast 142 44 44 20 186 16 = (3473004, 162265958) := by
  apply pluckerUGFast_of_chunk hMF_v5 hsB_v5 hML_v5 hRL_v5
  rw [show 44 + 186 = 40 + 190 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_0]
  rw [show 190 = 40 + 150 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_1]
  rw [show 150 = 40 + 110 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_2]
  rw [show 110 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_3]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_4]
  exact hPK_v5_5

theorem proof14stage5 :
    skewCheck cell14.lo cell14.hi 25000 15 ⟨104, 142, 44, 44, 20, 16, 118⟩ = true := by
  change skewCheck 3101 3200 25000 15 ⟨104, 142, 44, 44, 20, 16, 118⟩ = true
  exact skewCheck_of_vals hTS_v5 hTR_v5 hPK_z5 hPK_v5 (by decide +kernel)

private def cML_z6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 315, 333, 351, 369, 387, 405, 422, 438, 453, 467, 480, 492, 503, 513, 522, 530, 537, 543, 548, 552, 555, 557]
private def rIL_z6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441, 471, 502, 533]
private theorem hMF_z6 : cFastB 47 47 17 203 47 47 = 558 := by decide +kernel
private theorem hsB_z6 : Nat.sqrt 558 = 23 := by decide +kernel
private theorem hML_z6 : buildCMid 47 47 17 203 (nmin (156 + 1) 47) 0 = cML_z6 := by decide +kernel
private theorem hRL_z6 : buildRInf 17 558 200 1 = rIL_z6 := by decide +kernel
private theorem hPK_z6_0 : pluckerChunk 156 47 47 17 203 17 23 cML_z6 rIL_z6 558 40 210 0 0 = (721061, 15176521) := by decide +kernel
private theorem hPK_z6_1 : pluckerChunk 156 47 47 17 203 17 23 cML_z6 rIL_z6 558 40 170 721061 15176521 = (2834312, 91340371) := by decide +kernel
private theorem hPK_z6_2 : pluckerChunk 156 47 47 17 203 17 23 cML_z6 rIL_z6 558 40 130 2834312 91340371 = (4118152, 186586551) := by decide +kernel
private theorem hPK_z6_3 : pluckerChunk 156 47 47 17 203 17 23 cML_z6 rIL_z6 558 40 90 4118152 186586551 = (4521342, 231163888) := by decide +kernel
private theorem hPK_z6_4 : pluckerChunk 156 47 47 17 203 17 23 cML_z6 rIL_z6 558 40 50 4521342 231163888 = (4523754, 231513943) := by decide +kernel
private theorem hPK_z6_5 : pluckerChunk 156 47 47 17 203 17 23 cML_z6 rIL_z6 558 40 10 4523754 231513943 = (4523754, 231513943) := by decide +kernel
private theorem hPK_z6_6 : pluckerChunk 156 47 47 17 203 17 23 cML_z6 rIL_z6 558 10 0 4523754 231513943 = (4523754, 231513943) := by decide +kernel
private theorem hPK_z6 : pluckerUGFast 156 47 47 17 203 17 = (4523754, 231513943) := by
  apply pluckerUGFast_of_chunk hMF_z6 hsB_z6 hML_z6 hRL_z6
  rw [show 47 + 203 = 40 + 210 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_0]
  rw [show 210 = 40 + 170 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_1]
  rw [show 170 = 40 + 130 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_2]
  rw [show 130 = 40 + 90 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_3]
  rw [show 90 = 40 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_4]
  rw [show 50 = 40 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_5]
  exact hPK_z6_6
private def cML_v6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 315, 333, 351, 369, 387, 405, 422, 438, 453, 467, 480, 492, 503, 513, 522, 530, 537, 543, 548, 552, 555, 557]
private def rIL_v6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526, 555]
private theorem hMF_v6 : cFastB 47 47 17 203 47 47 = 558 := by decide +kernel
private theorem hsB_v6 : Nat.sqrt 558 = 23 := by decide +kernel
private theorem hML_v6 : buildCMid 47 47 17 203 (nmin (156 + 1) 47) 0 = cML_v6 := by decide +kernel
private theorem hRL_v6 : buildRInf 14 558 200 1 = rIL_v6 := by decide +kernel
private theorem hTS_v6 : triStatsFast 156 47 47 17 = (74493, 6655917, 2194755) := by decide +kernel
private theorem hTR_v6_0 : triRankChunk 114 47 47 17 80 77 0 = 532659 := by decide +kernel
private theorem hTR_v6_1 : triRankChunk 114 47 47 17 77 0 532659 = 2480775 := by decide +kernel
private theorem hTR_v6 : triRankFastB 114 156 47 47 17 = 2480775 := by
  apply triRankFastB_of_chunk
  rw [show 156 + 1 = 80 + 77 by decide, triRankChunk_add, Nat.zero_add, hTR_v6_0]
  exact hTR_v6_1
private theorem hPK_v6_0 : pluckerChunk 156 47 47 17 203 14 23 cML_v6 rIL_v6 558 40 210 0 0 = (738872, 13333813) := by decide +kernel
private theorem hPK_v6_1 : pluckerChunk 156 47 47 17 203 14 23 cML_v6 rIL_v6 558 40 170 738872 13333813 = (2925032, 84918186) := by decide +kernel
private theorem hPK_v6_2 : pluckerChunk 156 47 47 17 203 14 23 cML_v6 rIL_v6 558 40 130 2925032 84918186 = (4286632, 181265206) := by decide +kernel
private theorem hPK_v6_3 : pluckerChunk 156 47 47 17 203 14 23 cML_v6 rIL_v6 558 40 90 4286632 181265206 = (4761988, 232444137) := by decide +kernel
private theorem hPK_v6_4 : pluckerChunk 156 47 47 17 203 14 23 cML_v6 rIL_v6 558 40 50 4761988 232444137 = (4770221, 233603350) := by decide +kernel
private theorem hPK_v6_5 : pluckerChunk 156 47 47 17 203 14 23 cML_v6 rIL_v6 558 40 10 4770221 233603350 = (4770221, 233603350) := by decide +kernel
private theorem hPK_v6_6 : pluckerChunk 156 47 47 17 203 14 23 cML_v6 rIL_v6 558 10 0 4770221 233603350 = (4770221, 233603350) := by decide +kernel
private theorem hPK_v6 : pluckerUGFast 156 47 47 17 203 14 = (4770221, 233603350) := by
  apply pluckerUGFast_of_chunk hMF_v6 hsB_v6 hML_v6 hRL_v6
  rw [show 47 + 203 = 40 + 210 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_0]
  rw [show 210 = 40 + 170 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_1]
  rw [show 170 = 40 + 130 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_2]
  rw [show 130 = 40 + 90 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_3]
  rw [show 90 = 40 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_4]
  rw [show 50 = 40 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_5]
  exact hPK_v6_6

theorem proof14stage6 :
    skewCheck cell14.lo cell14.hi 25000 17 ⟨114, 156, 47, 47, 17, 14, 119⟩ = true := by
  change skewCheck 3101 3200 25000 17 ⟨114, 156, 47, 47, 17, 14, 119⟩ = true
  exact skewCheck_of_vals hTS_v6 hTR_v6 hPK_z6 hPK_v6 (by decide +kernel)

private def cML_z7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 280, 296, 312, 327, 341, 354, 366, 377, 387, 396, 404, 411, 417, 422, 426, 429, 431]
private def rIL_z7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424]
private theorem hMF_z7 : cFastB 41 41 15 176 41 41 = 432 := by decide +kernel
private theorem hsB_z7 : Nat.sqrt 432 = 20 := by decide +kernel
private theorem hML_z7 : buildCMid 41 41 15 176 (nmin (135 + 1) 41) 0 = cML_z7 := by decide +kernel
private theorem hRL_z7 : buildRInf 15 432 200 1 = rIL_z7 := by decide +kernel
private theorem hPK_z7_0 : pluckerChunk 135 41 41 15 176 15 20 cML_z7 rIL_z7 432 40 177 0 0 = (602171, 11523947) := by decide +kernel
private theorem hPK_z7_1 : pluckerChunk 135 41 41 15 176 15 20 cML_z7 rIL_z7 432 40 137 602171 11523947 = (1918249, 61344726) := by decide +kernel
private theorem hPK_z7_2 : pluckerChunk 135 41 41 15 176 15 20 cML_z7 rIL_z7 432 40 97 1918249 61344726 = (2545209, 109105505) := by decide +kernel
private theorem hPK_z7_3 : pluckerChunk 135 41 41 15 176 15 20 cML_z7 rIL_z7 432 40 57 2545209 109105505 = (2610143, 116130482) := by decide +kernel
private theorem hPK_z7_4 : pluckerChunk 135 41 41 15 176 15 20 cML_z7 rIL_z7 432 40 17 2610143 116130482 = (2610143, 116130482) := by decide +kernel
private theorem hPK_z7_5 : pluckerChunk 135 41 41 15 176 15 20 cML_z7 rIL_z7 432 17 0 2610143 116130482 = (2610143, 116130482) := by decide +kernel
private theorem hPK_z7 : pluckerUGFast 135 41 41 15 176 15 = (2610143, 116130482) := by
  apply pluckerUGFast_of_chunk hMF_z7 hsB_z7 hML_z7 hRL_z7
  rw [show 41 + 176 = 40 + 177 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_0]
  rw [show 177 = 40 + 137 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_1]
  rw [show 137 = 40 + 97 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_2]
  rw [show 97 = 40 + 57 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_3]
  rw [show 57 = 40 + 17 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_4]
  exact hPK_z7_5
private def cML_v7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 280, 296, 312, 327, 341, 354, 366, 377, 387, 396, 404, 411, 417, 422, 426, 429, 431]
private def rIL_v7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416]
private theorem hMF_v7 : cFastB 41 41 15 176 41 41 = 432 := by decide +kernel
private theorem hsB_v7 : Nat.sqrt 432 = 20 := by decide +kernel
private theorem hML_v7 : buildCMid 41 41 15 176 (nmin (135 + 1) 41) 0 = cML_v7 := by decide +kernel
private theorem hRL_v7 : buildRInf 12 432 200 1 = rIL_v7 := by decide +kernel
private theorem hTS_v7 : triStatsFast 135 41 41 15 = (49896, 3861720, 1283160) := by decide +kernel
private theorem hTR_v7_0 : triRankChunk 99 41 41 15 80 56 0 = 492347 := by decide +kernel
private theorem hTR_v7_1 : triRankChunk 99 41 41 15 56 0 492347 = 1449371 := by decide +kernel
private theorem hTR_v7 : triRankFastB 99 135 41 41 15 = 1449371 := by
  apply triRankFastB_of_chunk
  rw [show 135 + 1 = 80 + 56 by decide, triRankChunk_add, Nat.zero_add, hTR_v7_0]
  exact hTR_v7_1
private theorem hPK_v7_0 : pluckerChunk 135 41 41 15 176 12 20 cML_v7 rIL_v7 432 40 177 0 0 = (619811, 10000961) := by decide +kernel
private theorem hPK_v7_1 : pluckerChunk 135 41 41 15 176 12 20 cML_v7 rIL_v7 432 40 137 619811 10000961 = (1995031, 57434528) := by decide +kernel
private theorem hPK_v7_2 : pluckerChunk 135 41 41 15 176 12 20 cML_v7 rIL_v7 432 40 97 1995031 57434528 = (2682431, 107532568) := by decide +kernel
private theorem hPK_v7_3 : pluckerChunk 135 41 41 15 176 12 20 cML_v7 rIL_v7 432 40 57 2682431 107532568 = (2775776, 117361422) := by decide +kernel
private theorem hPK_v7_4 : pluckerChunk 135 41 41 15 176 12 20 cML_v7 rIL_v7 432 40 17 2775776 117361422 = (2775776, 117361422) := by decide +kernel
private theorem hPK_v7_5 : pluckerChunk 135 41 41 15 176 12 20 cML_v7 rIL_v7 432 17 0 2775776 117361422 = (2775776, 117361422) := by decide +kernel
private theorem hPK_v7 : pluckerUGFast 135 41 41 15 176 12 = (2775776, 117361422) := by
  apply pluckerUGFast_of_chunk hMF_v7 hsB_v7 hML_v7 hRL_v7
  rw [show 41 + 176 = 40 + 177 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_0]
  rw [show 177 = 40 + 137 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_1]
  rw [show 137 = 40 + 97 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_2]
  rw [show 97 = 40 + 57 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_3]
  rw [show 57 = 40 + 17 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_4]
  exact hPK_v7_5

theorem proof14stage7 :
    skewCheck cell14.lo cell14.hi 25000 15 ⟨99, 135, 41, 41, 15, 12, 116⟩ = true := by
  change skewCheck 3101 3200 25000 15 ⟨99, 135, 41, 41, 15, 12, 116⟩ = true
  exact skewCheck_of_vals hTS_v7 hTR_v7 hPK_z7 hPK_v7 (by decide +kernel)

private def cML_z8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 217, 231, 245, 259, 272, 284, 295, 305, 314, 322, 329, 335, 340, 344, 347, 349]
private def rIL_z8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327]
private theorem hMF_z8 : cFastB 37 37 13 160 37 37 = 350 := by decide +kernel
private theorem hsB_z8 : Nat.sqrt 350 = 18 := by decide +kernel
private theorem hML_z8 : buildCMid 37 37 13 160 (nmin (123 + 1) 37) 0 = cML_z8 := by decide +kernel
private theorem hRL_z8 : buildRInf 13 350 200 1 = rIL_z8 := by decide +kernel
private theorem hPK_z8_0 : pluckerChunk 123 37 37 13 160 13 18 cML_z8 rIL_z8 350 40 157 0 0 = (526735, 9172972) := by decide +kernel
private theorem hPK_z8_1 : pluckerChunk 123 37 37 13 160 13 18 cML_z8 rIL_z8 350 40 117 526735 9172972 = (1432509, 44537646) := by decide +kernel
private theorem hPK_z8_2 : pluckerChunk 123 37 37 13 160 13 18 cML_z8 rIL_z8 350 40 77 1432509 44537646 = (1778974, 70941837) := by decide +kernel
private theorem hPK_z8_3 : pluckerChunk 123 37 37 13 160 13 18 cML_z8 rIL_z8 350 40 37 1778974 70941837 = (1787332, 71842786) := by decide +kernel
private theorem hPK_z8_4 : pluckerChunk 123 37 37 13 160 13 18 cML_z8 rIL_z8 350 37 0 1787332 71842786 = (1787332, 71842786) := by decide +kernel
private theorem hPK_z8 : pluckerUGFast 123 37 37 13 160 13 = (1787332, 71842786) := by
  apply pluckerUGFast_of_chunk hMF_z8 hsB_z8 hML_z8 hRL_z8
  rw [show 37 + 160 = 40 + 157 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_0]
  rw [show 157 = 40 + 117 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_1]
  rw [show 117 = 40 + 77 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_2]
  rw [show 77 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_3]
  exact hPK_z8_4
private def cML_v8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 217, 231, 245, 259, 272, 284, 295, 305, 314, 322, 329, 335, 340, 344, 347, 349]
private def rIL_v8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308, 331]
private theorem hMF_v8 : cFastB 37 37 13 160 37 37 = 350 := by decide +kernel
private theorem hsB_v8 : Nat.sqrt 350 = 18 := by decide +kernel
private theorem hML_v8 : buildCMid 37 37 13 160 (nmin (123 + 1) 37) 0 = cML_v8 := by decide +kernel
private theorem hRL_v8 : buildRInf 11 350 200 1 = rIL_v8 := by decide +kernel
private theorem hTS_v8 : triStatsFast 123 37 37 13 = (36925, 2600500, 851235) := by decide +kernel
private theorem hTR_v8_0 : triRankChunk 90 37 37 13 80 44 0 = 434305 := by decide +kernel
private theorem hTR_v8_1 : triRankChunk 90 37 37 13 44 0 434305 = 975055 := by decide +kernel
private theorem hTR_v8 : triRankFastB 90 123 37 37 13 = 975055 := by
  apply triRankFastB_of_chunk
  rw [show 123 + 1 = 80 + 44 by decide, triRankChunk_add, Nat.zero_add, hTR_v8_0]
  exact hTR_v8_1
private theorem hPK_v8_0 : pluckerChunk 123 37 37 13 160 11 18 cML_v8 rIL_v8 350 40 157 0 0 = (538200, 8290750) := by decide +kernel
private theorem hPK_v8_1 : pluckerChunk 123 37 37 13 160 11 18 cML_v8 rIL_v8 350 40 117 538200 8290750 = (1476504, 42789996) := by decide +kernel
private theorem hPK_v8_2 : pluckerChunk 123 37 37 13 160 11 18 cML_v8 rIL_v8 350 40 77 1476504 42789996 = (1855360, 70898772) := by decide +kernel
private theorem hPK_v8_3 : pluckerChunk 123 37 37 13 160 11 18 cML_v8 rIL_v8 350 40 37 1855360 70898772 = (1869479, 72387544) := by decide +kernel
private theorem hPK_v8_4 : pluckerChunk 123 37 37 13 160 11 18 cML_v8 rIL_v8 350 37 0 1869479 72387544 = (1869479, 72387544) := by decide +kernel
private theorem hPK_v8 : pluckerUGFast 123 37 37 13 160 11 = (1869479, 72387544) := by
  apply pluckerUGFast_of_chunk hMF_v8 hsB_v8 hML_v8 hRL_v8
  rw [show 37 + 160 = 40 + 157 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_0]
  rw [show 157 = 40 + 117 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_1]
  rw [show 117 = 40 + 77 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_2]
  rw [show 77 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_3]
  exact hPK_v8_4

theorem proof14stage8 :
    skewCheck cell14.lo cell14.hi 25000 13 ⟨90, 123, 37, 37, 13, 11, 119⟩ = true := by
  change skewCheck 3101 3200 25000 13 ⟨90, 123, 37, 37, 13, 11, 119⟩ = true
  exact skewCheck_of_vals hTS_v8 hTR_v8 hPK_z8 hPK_v8 (by decide +kernel)

private def cML_z9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 239, 252, 264, 275, 285, 294, 302, 309, 315, 320, 324, 327, 329]
private def rIL_z9 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310]
private theorem hMF_z9 : cFastB 35 35 14 150 35 35 = 330 := by decide +kernel
private theorem hsB_z9 : Nat.sqrt 330 = 18 := by decide +kernel
private theorem hML_z9 : buildCMid 35 35 14 150 (nmin (115 + 1) 35) 0 = cML_z9 := by decide +kernel
private theorem hRL_z9 : buildRInf 14 330 200 1 = rIL_z9 := by decide +kernel
private theorem hPK_z9_0 : pluckerChunk 115 35 35 14 150 14 18 cML_z9 rIL_z9 330 40 145 0 0 = (473096, 8794022) := by decide +kernel
private theorem hPK_z9_1 : pluckerChunk 115 35 35 14 150 14 18 cML_z9 rIL_z9 330 40 105 473096 8794022 = (1200895, 38809180) := by decide +kernel
private theorem hPK_z9_2 : pluckerChunk 115 35 35 14 150 14 18 cML_z9 rIL_z9 330 40 65 1200895 38809180 = (1408825, 54699244) := by decide +kernel
private theorem hPK_z9_3 : pluckerChunk 115 35 35 14 150 14 18 cML_z9 rIL_z9 330 40 25 1408825 54699244 = (1408910, 54708690) := by decide +kernel
private theorem hPK_z9_4 : pluckerChunk 115 35 35 14 150 14 18 cML_z9 rIL_z9 330 25 0 1408910 54708690 = (1408910, 54708690) := by decide +kernel
private theorem hPK_z9 : pluckerUGFast 115 35 35 14 150 14 = (1408910, 54708690) := by
  apply pluckerUGFast_of_chunk hMF_z9 hsB_z9 hML_z9 hRL_z9
  rw [show 35 + 150 = 40 + 145 by decide, pluckerChunk_add, Nat.zero_add, hPK_z9_0]
  rw [show 145 = 40 + 105 by decide, pluckerChunk_add, Nat.zero_add, hPK_z9_1]
  rw [show 105 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_z9_2]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_z9_3]
  exact hPK_z9_4
private def cML_v9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 239, 252, 264, 275, 285, 294, 302, 309, 315, 320, 324, 327, 329]
private def rIL_v9 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276, 297, 319]
private theorem hMF_v9 : cFastB 35 35 14 150 35 35 = 330 := by decide +kernel
private theorem hsB_v9 : Nat.sqrt 330 = 18 := by decide +kernel
private theorem hML_v9 : buildCMid 35 35 14 150 (nmin (115 + 1) 35) 0 = cML_v9 := by decide +kernel
private theorem hRL_v9 : buildRInf 10 330 200 1 = rIL_v9 := by decide +kernel
private theorem hTS_v9 : triStatsFast 115 35 35 14 = (32505, 2143735, 721770) := by decide +kernel
private theorem hTR_v9_0 : triRankChunk 84 35 35 14 80 36 0 = 435075 := by decide +kernel
private theorem hTR_v9_1 : triRankChunk 84 35 35 14 36 0 435075 = 797360 := by decide +kernel
private theorem hTR_v9 : triRankFastB 84 115 35 35 14 = 797360 := by
  apply triRankFastB_of_chunk
  rw [show 115 + 1 = 80 + 36 by decide, triRankChunk_add, Nat.zero_add, hTR_v9_0]
  exact hTR_v9_1
private theorem hPK_v9_0 : pluckerChunk 115 35 35 14 150 10 18 cML_v9 rIL_v9 330 40 145 0 0 = (496128, 7209876) := by decide +kernel
private theorem hPK_v9_1 : pluckerChunk 115 35 35 14 150 10 18 cML_v9 rIL_v9 330 40 105 496128 7209876 = (1284874, 36193460) := by decide +kernel
private theorem hPK_v9_2 : pluckerChunk 115 35 35 14 150 10 18 cML_v9 rIL_v9 330 40 65 1284874 36193460 = (1548943, 55442567) := by decide +kernel
private theorem hPK_v9_3 : pluckerChunk 115 35 35 14 150 10 18 cML_v9 rIL_v9 330 40 25 1548943 55442567 = (1551107, 55669014) := by decide +kernel
private theorem hPK_v9_4 : pluckerChunk 115 35 35 14 150 10 18 cML_v9 rIL_v9 330 25 0 1551107 55669014 = (1551107, 55669014) := by decide +kernel
private theorem hPK_v9 : pluckerUGFast 115 35 35 14 150 10 = (1551107, 55669014) := by
  apply pluckerUGFast_of_chunk hMF_v9 hsB_v9 hML_v9 hRL_v9
  rw [show 35 + 150 = 40 + 145 by decide, pluckerChunk_add, Nat.zero_add, hPK_v9_0]
  rw [show 145 = 40 + 105 by decide, pluckerChunk_add, Nat.zero_add, hPK_v9_1]
  rw [show 105 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_v9_2]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_v9_3]
  exact hPK_v9_4

theorem proof14stage9 :
    skewCheck cell14.lo cell14.hi 25000 14 ⟨84, 115, 35, 35, 14, 10, 120⟩ = true := by
  change skewCheck 3101 3200 25000 14 ⟨84, 115, 35, 35, 14, 10, 120⟩ = true
  exact skewCheck_of_vals hTS_v9 hTR_v9 hPK_z9 hPK_v9 (by decide +kernel)


end Koala7039
