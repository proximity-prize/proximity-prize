import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks
def cell12 : WindowCert :=
  { lo := 2901, hi := 3000
    ones := ![
    ⟨187, 254, 82, 82, 38, 2, 133075⟩,
    ⟨187, 254, 82, 82, 38, 2, 133075⟩,
    ⟨187, 254, 82, 82, 38, 2, 133075⟩,
    ⟨187, 254, 82, 82, 38, 2, 133075⟩,
    ⟨187, 254, 82, 82, 38, 2, 133075⟩,
    ⟨187, 254, 82, 82, 38, 2, 133075⟩,
    ⟨270, 367, 119, 119, 56, 7, 130377⟩,
    ⟨286, 389, 126, 126, 59, 8, 145066⟩,
    ⟨302, 410, 133, 133, 62, 9, 320469⟩,
    ⟨279, 379, 124, 124, 58, 3, 1593⟩]
    h0 := ⟨66, 89, 30, 30, 14, 1, 63⟩
    h1 := ⟨66, 89, 30, 30, 14, 1, 63⟩
    mI := 0
    skI := ⟨66, 202, 69, 69, 32, 202, 1⟩
    mT := 0
    skT := ⟨66, 202, 69, 69, 32, 202, 1⟩
    mU := 0
    skU := ⟨66, 202, 69, 69, 32, 202, 1⟩
  }

private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 819, 858, 897, 936, 975, 1014, 1052, 1089, 1125, 1160, 1194, 1227, 1259, 1290, 1320, 1349, 1377, 1404, 1430, 1455, 1479, 1502, 1524, 1545, 1565, 1584, 1602, 1619, 1635, 1650, 1664, 1677, 1689, 1700, 1710, 1719, 1727, 1734, 1740, 1745, 1749, 1752, 1754]
private def rIL_o4 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891, 921, 952, 983, 1015, 1047, 1080, 1113, 1147, 1181, 1216, 1251, 1287, 1323, 1360, 1397, 1435, 1473, 1512, 1551, 1591, 1631, 1672, 1713]
private theorem hMF_o4 : cFastB 82 82 38 336 82 82 = 1755 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1755 = 41 := by decide +kernel
private theorem hML_o4 : buildCMid 82 82 38 336 (nmin (254 + 1) 82) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 2 1755 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 254 82 82 38 = (375570, 55137420, 19901570) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 187 82 82 38 80 175 0 = 1074079 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 187 82 82 38 80 95 1074079 = 8795445 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 187 82 82 38 80 15 8795445 = 20259595 := by decide +kernel
private theorem hTR_o4_3 : triRankChunk 187 82 82 38 15 0 20259595 = 20379615 := by decide +kernel
private theorem hTR_o4 : triRankFastB 187 254 82 82 38 = 20379615 := by
  apply triRankFastB_of_chunk
  rw [show 254 + 1 = 80 + 175 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 175 = 80 + 95 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  rw [show 95 = 80 + 15 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_2]
  exact hTR_o4_3
private theorem hPK_o4_0 : pluckerChunk 254 82 82 38 336 2 41 cML_o4 rIL_o4 1755 40 378 0 0 = (1395051, 8371914) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 254 82 82 38 336 2 41 cML_o4 rIL_o4 1755 40 338 1395051 8371914 = (9747144, 91816646) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 254 82 82 38 336 2 41 cML_o4 rIL_o4 1755 40 298 9747144 91816646 = (23279391, 375551612) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 254 82 82 38 336 2 41 cML_o4 rIL_o4 1755 40 258 23279391 375551612 = (34690163, 952385165) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 254 82 82 38 336 2 41 cML_o4 rIL_o4 1755 40 218 34690163 952385165 = (43343703, 1725192065) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 254 82 82 38 336 2 41 cML_o4 rIL_o4 1755 40 178 43343703 1725192065 = (49189243, 2477050165) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 254 82 82 38 336 2 41 cML_o4 rIL_o4 1755 40 138 49189243 2477050165 = (52247649, 2987275828) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 254 82 82 38 336 2 41 cML_o4 rIL_o4 1755 40 98 52247649 2987275828 = (53026179, 3144991713) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 254 82 82 38 336 2 41 cML_o4 rIL_o4 1755 40 58 53026179 3144991713 = (53035124, 3147122423) := by decide +kernel
private theorem hPK_o4_9 : pluckerChunk 254 82 82 38 336 2 41 cML_o4 rIL_o4 1755 40 18 53035124 3147122423 = (53035124, 3147122423) := by decide +kernel
private theorem hPK_o4_10 : pluckerChunk 254 82 82 38 336 2 41 cML_o4 rIL_o4 1755 18 0 53035124 3147122423 = (53035124, 3147122423) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 254 82 82 38 336 2 = (53035124, 3147122423) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 82 + 336 = 40 + 378 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 378 = 40 + 338 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 338 = 40 + 298 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 298 = 40 + 258 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 258 = 40 + 218 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 218 = 40 + 178 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 178 = 40 + 138 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 138 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_8]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_9]
  exact hPK_o4_10
private theorem row_o4_ok : rowCheck cell12.lo cell12.hi 1 (cell12.ones 4) = true := by
  change rowCheck 2901 3000 1 ⟨187, 254, 82, 82, 38, 2, 133075⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1710, 1767, 1824, 1881, 1938, 1995, 2052, 2108, 2163, 2217, 2270, 2322, 2373, 2423, 2472, 2520, 2567, 2613, 2658, 2702, 2745, 2787, 2828, 2868, 2907, 2945, 2982, 3018, 3053, 3087, 3120, 3152, 3183, 3213, 3242, 3270, 3297, 3323, 3348, 3372, 3395, 3417, 3438, 3458, 3477, 3495, 3512, 3528, 3543, 3557, 3570, 3582, 3593, 3603, 3612, 3620, 3627, 3633, 3638, 3642, 3645, 3647]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852, 1896, 1941, 1986, 2032, 2078, 2125, 2172, 2220, 2268, 2317, 2366, 2416, 2466, 2517, 2568, 2620, 2672, 2725, 2778, 2832, 2886, 2941, 2996, 3052, 3108, 3165, 3222, 3280, 3338, 3397, 3456, 3516, 3576, 3637]
private theorem hMF_o6 : cFastB 119 119 56 486 119 119 = 3648 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 3648 = 60 := by decide +kernel
private theorem hML_o6 : buildCMid 119 119 56 486 (nmin (367 + 1) 119) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 7 3648 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 367 119 119 56 = (1125408, 238877120, 86721852) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 270 119 119 56 50 318 0 = 399908 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 270 119 119 56 50 268 399908 = 2995680 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 270 119 119 56 50 218 2995680 = 10277494 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 270 119 119 56 50 168 10277494 = 24717094 := by decide +kernel
private theorem hTR_o6_4 : triRankChunk 270 119 119 56 50 118 24717094 = 47974538 := by decide +kernel
private theorem hTR_o6_5 : triRankChunk 270 119 119 56 50 68 47974538 = 75911463 := by decide +kernel
private theorem hTR_o6_6 : triRankChunk 270 119 119 56 50 18 75911463 = 87584465 := by decide +kernel
private theorem hTR_o6_7 : triRankChunk 270 119 119 56 18 0 87584465 = 87877730 := by decide +kernel
private theorem hTR_o6 : triRankFastB 270 367 119 119 56 = 87877730 := by
  apply triRankFastB_of_chunk
  rw [show 367 + 1 = 50 + 318 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 318 = 50 + 268 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 268 = 50 + 218 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  rw [show 218 = 50 + 168 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_3]
  rw [show 168 = 50 + 118 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_4]
  rw [show 118 = 50 + 68 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_5]
  rw [show 68 = 50 + 18 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_6]
  exact hTR_o6_7
private theorem hPK_o6_0 : pluckerChunk 367 119 119 56 486 7 60 cML_o6 rIL_o6 3648 28 577 0 0 = (742885, 7420131) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 367 119 119 56 486 7 60 cML_o6 rIL_o6 3648 28 549 742885 7420131 = (5306507, 65485015) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 367 119 119 56 486 7 60 cML_o6 rIL_o6 3648 28 521 5306507 65485015 = (16783354, 247064561) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 367 119 119 56 486 7 60 cML_o6 rIL_o6 3648 28 493 16783354 247064561 = (37702479, 645727841) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 367 119 119 56 486 7 60 cML_o6 rIL_o6 3648 28 465 37702479 645727841 = (66279979, 1365528693) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 367 119 119 56 486 7 60 cML_o6 rIL_o6 3648 28 437 66279979 1365528693 = (93571234, 2495720472) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 367 119 119 56 486 7 60 cML_o6 rIL_o6 3648 28 409 93571234 2495720472 = (118546394, 4086165128) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 367 119 119 56 486 7 60 cML_o6 rIL_o6 3648 28 381 118546394 4086165128 = (140809404, 6089390829) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 367 119 119 56 486 7 60 cML_o6 rIL_o6 3648 28 353 140809404 6089390829 = (160221384, 8375837425) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 367 119 119 56 486 7 60 cML_o6 rIL_o6 3648 28 325 160221384 8375837425 = (176773332, 10786954133) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 367 119 119 56 486 7 60 cML_o6 rIL_o6 3648 28 297 176773332 10786954133 = (190465248, 13162579161) := by decide +kernel
private theorem hPK_o6_11 : pluckerChunk 367 119 119 56 486 7 60 cML_o6 rIL_o6 3648 28 269 190465248 13162579161 = (201297132, 15342550717) := by decide +kernel
private theorem hPK_o6_12 : pluckerChunk 367 119 119 56 486 7 60 cML_o6 rIL_o6 3648 28 241 201297132 15342550717 = (209269000, 17166710913) := by decide +kernel
private theorem hPK_o6_13 : pluckerChunk 367 119 119 56 486 7 60 cML_o6 rIL_o6 3648 28 213 209269000 17166710913 = (214431390, 18488579848) := by decide +kernel
private theorem hPK_o6_14 : pluckerChunk 367 119 119 56 486 7 60 cML_o6 rIL_o6 3648 28 185 214431390 18488579848 = (217126341, 19251814354) := by decide +kernel
private theorem hPK_o6_15 : pluckerChunk 367 119 119 56 486 7 60 cML_o6 rIL_o6 3648 28 157 217126341 19251814354 = (218023384, 19530981371) := by decide +kernel
private theorem hPK_o6_16 : pluckerChunk 367 119 119 56 486 7 60 cML_o6 rIL_o6 3648 28 129 218023384 19530981371 = (218092329, 19554393115) := by decide +kernel
private theorem hPK_o6_17 : pluckerChunk 367 119 119 56 486 7 60 cML_o6 rIL_o6 3648 28 101 218092329 19554393115 = (218092329, 19554393115) := by decide +kernel
private theorem hPK_o6_18 : pluckerChunk 367 119 119 56 486 7 60 cML_o6 rIL_o6 3648 28 73 218092329 19554393115 = (218092329, 19554393115) := by decide +kernel
private theorem hPK_o6_19 : pluckerChunk 367 119 119 56 486 7 60 cML_o6 rIL_o6 3648 28 45 218092329 19554393115 = (218092329, 19554393115) := by decide +kernel
private theorem hPK_o6_20 : pluckerChunk 367 119 119 56 486 7 60 cML_o6 rIL_o6 3648 28 17 218092329 19554393115 = (218092329, 19554393115) := by decide +kernel
private theorem hPK_o6_21 : pluckerChunk 367 119 119 56 486 7 60 cML_o6 rIL_o6 3648 17 0 218092329 19554393115 = (218092329, 19554393115) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 367 119 119 56 486 7 = (218092329, 19554393115) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 119 + 486 = 28 + 577 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 577 = 28 + 549 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 549 = 28 + 521 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 521 = 28 + 493 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 493 = 28 + 465 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 465 = 28 + 437 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 437 = 28 + 409 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 409 = 28 + 381 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 381 = 28 + 353 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 353 = 28 + 325 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  rw [show 325 = 28 + 297 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_10]
  rw [show 297 = 28 + 269 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_11]
  rw [show 269 = 28 + 241 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_12]
  rw [show 241 = 28 + 213 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_13]
  rw [show 213 = 28 + 185 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_14]
  rw [show 185 = 28 + 157 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_15]
  rw [show 157 = 28 + 129 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_16]
  rw [show 129 = 28 + 101 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_17]
  rw [show 101 = 28 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_18]
  rw [show 73 = 28 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_19]
  rw [show 45 = 28 + 17 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_20]
  exact hPK_o6_21
private theorem row_o6_ok : rowCheck cell12.lo cell12.hi 1 (cell12.ones 6) = true := by
  change rowCheck 2901 3000 1 ⟨270, 367, 119, 119, 56, 7, 130377⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1890, 1950, 2010, 2070, 2130, 2190, 2250, 2310, 2369, 2427, 2484, 2540, 2595, 2649, 2702, 2754, 2805, 2855, 2904, 2952, 2999, 3045, 3090, 3134, 3177, 3219, 3260, 3300, 3339, 3377, 3414, 3450, 3485, 3519, 3552, 3584, 3615, 3645, 3674, 3702, 3729, 3755, 3780, 3804, 3827, 3849, 3870, 3890, 3909, 3927, 3944, 3960, 3975, 3989, 4002, 4014, 4025, 4035, 4044, 4052, 4059, 4065, 4070, 4074, 4077, 4079]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101, 2148, 2196, 2244, 2293, 2342, 2392, 2442, 2493, 2544, 2596, 2648, 2701, 2754, 2808, 2862, 2917, 2972, 3028, 3084, 3141, 3198, 3256, 3314, 3373, 3432, 3492, 3552, 3613, 3674, 3736, 3798, 3861, 3924, 3988, 4052]
private theorem hMF_o7 : cFastB 126 126 59 515 126 126 = 4080 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 4080 = 63 := by decide +kernel
private theorem hML_o7 : buildCMid 126 126 59 515 (nmin (389 + 1) 126) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 8 4080 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 389 126 126 59 = (1334160, 300122420, 108845590) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 286 126 126 59 50 340 0 = 421952 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 286 126 126 59 50 290 421952 = 3131380 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 286 126 126 59 50 240 3131380 = 10754141 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 286 126 126 59 50 190 10754141 = 25936525 := by decide +kernel
private theorem hTR_o7_4 : triRankChunk 286 126 126 59 50 140 25936525 = 50736110 := by decide +kernel
private theorem hTR_o7_5 : triRankChunk 286 126 126 59 50 90 50736110 = 84142469 := by decide +kernel
private theorem hTR_o7_6 : triRankChunk 286 126 126 59 50 40 84142469 = 107305960 := by decide +kernel
private theorem hTR_o7_7 : triRankChunk 286 126 126 59 40 0 107305960 = 110253450 := by decide +kernel
private theorem hTR_o7 : triRankFastB 286 389 126 126 59 = 110253450 := by
  apply triRankFastB_of_chunk
  rw [show 389 + 1 = 50 + 340 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 340 = 50 + 290 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 290 = 50 + 240 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  rw [show 240 = 50 + 190 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_3]
  rw [show 190 = 50 + 140 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_4]
  rw [show 140 = 50 + 90 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_5]
  rw [show 90 = 50 + 40 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_6]
  exact hTR_o7_7
private theorem hPK_o7_0 : pluckerChunk 389 126 126 59 515 8 63 cML_o7 rIL_o7 4080 28 613 0 0 = (787720, 8655256) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 389 126 126 59 515 8 63 cML_o7 rIL_o7 4080 28 585 787720 8655256 = (5639021, 75214689) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 389 126 126 59 515 8 63 cML_o7 rIL_o7 4080 28 557 5639021 75214689 = (17876887, 280942104) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 389 126 126 59 515 8 63 cML_o7 rIL_o7 4080 28 529 17876887 280942104 = (40260867, 729388337) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 389 126 126 59 515 8 63 cML_o7 rIL_o7 4080 28 501 40260867 729388337 = (73145446, 1538460410) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 389 126 126 59 515 8 63 cML_o7 rIL_o7 4080 28 473 73145446 1538460410 = (106111118, 2813463919) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 389 126 126 59 515 8 63 cML_o7 rIL_o7 4080 28 445 106111118 2813463919 = (136659533, 4628970773) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 389 126 126 59 515 8 63 cML_o7 rIL_o7 4080 28 417 136659533 4628970773 = (164288697, 6968580187) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 389 126 126 59 515 8 63 cML_o7 rIL_o7 4080 28 389 164288697 6968580187 = (188758835, 9714052385) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 389 126 126 59 515 8 63 cML_o7 rIL_o7 4080 28 361 188758835 9714052385 = (210030323, 12694298969) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 389 126 126 59 515 8 63 cML_o7 rIL_o7 4080 28 333 210030323 12694298969 = (228103091, 15730203281) := by decide +kernel
private theorem hPK_o7_11 : pluckerChunk 389 126 126 59 515 8 63 cML_o7 rIL_o7 4080 28 305 228103091 15730203281 = (242977139, 18642637001) := by decide +kernel
private theorem hPK_o7_12 : pluckerChunk 389 126 126 59 515 8 63 cML_o7 rIL_o7 4080 28 277 242977139 18642637001 = (254652467, 21252471809) := by decide +kernel
private theorem hPK_o7_13 : pluckerChunk 389 126 126 59 515 8 63 cML_o7 rIL_o7 4080 28 249 254652467 21252471809 = (263129989, 23380823417) := by decide +kernel
private theorem hPK_o7_14 : pluckerChunk 389 126 126 59 515 8 63 cML_o7 rIL_o7 4080 28 221 263129989 23380823417 = (268515593, 24879562708) := by decide +kernel
private theorem hPK_o7_15 : pluckerChunk 389 126 126 59 515 8 63 cML_o7 rIL_o7 4080 28 193 268515593 24879562708 = (271257941, 25717670658) := by decide +kernel
private theorem hPK_o7_16 : pluckerChunk 389 126 126 59 515 8 63 cML_o7 rIL_o7 4080 28 165 271257941 25717670658 = (272125353, 26007444276) := by decide +kernel
private theorem hPK_o7_17 : pluckerChunk 389 126 126 59 515 8 63 cML_o7 rIL_o7 4080 28 137 272125353 26007444276 = (272180517, 26027470517) := by decide +kernel
private theorem hPK_o7_18 : pluckerChunk 389 126 126 59 515 8 63 cML_o7 rIL_o7 4080 28 109 272180517 26027470517 = (272180517, 26027470517) := by decide +kernel
private theorem hPK_o7_19 : pluckerChunk 389 126 126 59 515 8 63 cML_o7 rIL_o7 4080 28 81 272180517 26027470517 = (272180517, 26027470517) := by decide +kernel
private theorem hPK_o7_20 : pluckerChunk 389 126 126 59 515 8 63 cML_o7 rIL_o7 4080 28 53 272180517 26027470517 = (272180517, 26027470517) := by decide +kernel
private theorem hPK_o7_21 : pluckerChunk 389 126 126 59 515 8 63 cML_o7 rIL_o7 4080 28 25 272180517 26027470517 = (272180517, 26027470517) := by decide +kernel
private theorem hPK_o7_22 : pluckerChunk 389 126 126 59 515 8 63 cML_o7 rIL_o7 4080 25 0 272180517 26027470517 = (272180517, 26027470517) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 389 126 126 59 515 8 = (272180517, 26027470517) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 126 + 515 = 28 + 613 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 613 = 28 + 585 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 585 = 28 + 557 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 557 = 28 + 529 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 529 = 28 + 501 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 501 = 28 + 473 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 473 = 28 + 445 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 445 = 28 + 417 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 417 = 28 + 389 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 389 = 28 + 361 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  rw [show 361 = 28 + 333 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_10]
  rw [show 333 = 28 + 305 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_11]
  rw [show 305 = 28 + 277 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_12]
  rw [show 277 = 28 + 249 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_13]
  rw [show 249 = 28 + 221 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_14]
  rw [show 221 = 28 + 193 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_15]
  rw [show 193 = 28 + 165 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_16]
  rw [show 165 = 28 + 137 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_17]
  rw [show 137 = 28 + 109 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_18]
  rw [show 109 = 28 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_19]
  rw [show 81 = 28 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_20]
  rw [show 53 = 28 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_21]
  exact hPK_o7_22
private theorem row_o7_ok : rowCheck cell12.lo cell12.hi 1 (cell12.ones 7) = true := by
  change rowCheck 2901 3000 1 ⟨286, 389, 126, 126, 59, 8, 145066⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2079, 2142, 2205, 2268, 2331, 2394, 2457, 2520, 2583, 2645, 2706, 2766, 2825, 2883, 2940, 2996, 3051, 3105, 3158, 3210, 3261, 3311, 3360, 3408, 3455, 3501, 3546, 3590, 3633, 3675, 3716, 3756, 3795, 3833, 3870, 3906, 3941, 3975, 4008, 4040, 4071, 4101, 4130, 4158, 4185, 4211, 4236, 4260, 4283, 4305, 4326, 4346, 4365, 4383, 4400, 4416, 4431, 4445, 4458, 4470, 4481, 4491, 4500, 4508, 4515, 4521, 4526, 4530, 4533, 4535]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306, 327, 349, 371, 394, 417, 441, 465, 490, 515, 541, 567, 594, 621, 649, 677, 706, 735, 765, 795, 826, 857, 889, 921, 954, 987, 1021, 1055, 1090, 1125, 1161, 1197, 1234, 1271, 1309, 1347, 1386, 1425, 1465, 1505, 1546, 1587, 1629, 1671, 1714, 1757, 1801, 1845, 1890, 1935, 1981, 2027, 2074, 2121, 2169, 2217, 2266, 2315, 2365, 2415, 2466, 2517, 2569, 2621, 2674, 2727, 2781, 2835, 2890, 2945, 3001, 3057, 3114, 3171, 3229, 3287, 3346, 3405, 3465, 3525, 3586, 3647, 3709, 3771, 3834, 3897, 3961, 4025, 4090, 4155, 4221, 4287, 4354, 4421, 4489]
private theorem hMF_o8 : cFastB 133 133 62 543 133 133 = 4536 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 4536 = 67 := by decide +kernel
private theorem hML_o8 : buildCMid 133 133 62 543 (nmin (410 + 1) 133) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 9 4536 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 410 133 133 62 = (1562652, 370572300, 134546244) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 302 133 133 62 50 361 0 = 468028 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 302 133 133 62 50 311 468028 = 3364377 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 302 133 133 62 50 261 3364377 = 11452602 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 302 133 133 62 50 211 11452602 = 27536898 := by decide +kernel
private theorem hTR_o8_4 : triRankChunk 302 133 133 62 50 161 27536898 = 54008658 := by decide +kernel
private theorem hTR_o8_5 : triRankChunk 302 133 133 62 50 111 54008658 = 91394900 := by decide +kernel
private theorem hTR_o8_6 : triRankChunk 302 133 133 62 50 61 91394900 = 126440535 := by decide +kernel
private theorem hTR_o8_7 : triRankChunk 302 133 133 62 50 11 126440535 = 136562035 := by decide +kernel
private theorem hTR_o8_8 : triRankChunk 302 133 133 62 11 0 136562035 = 136646262 := by decide +kernel
private theorem hTR_o8 : triRankFastB 302 410 133 133 62 = 136646262 := by
  apply triRankFastB_of_chunk
  rw [show 410 + 1 = 50 + 361 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 361 = 50 + 311 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 311 = 50 + 261 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  rw [show 261 = 50 + 211 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_3]
  rw [show 211 = 50 + 161 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_4]
  rw [show 161 = 50 + 111 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_5]
  rw [show 111 = 50 + 61 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_6]
  rw [show 61 = 50 + 11 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_7]
  exact hTR_o8_8
private theorem hPK_o8_0 : pluckerChunk 410 133 133 62 543 9 67 cML_o8 rIL_o8 4536 28 648 0 0 = (830420, 9954476) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 410 133 133 62 543 9 67 cML_o8 rIL_o8 4536 28 620 830420 9954476 = (5955701, 85382930) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 410 133 133 62 543 9 67 cML_o8 rIL_o8 4536 28 592 5955701 85382930 = (18918347, 316140631) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 410 133 133 62 543 9 67 cML_o8 rIL_o8 4536 28 564 18918347 316140631 = (42697427, 815855304) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 410 133 133 62 543 9 67 cML_o8 rIL_o8 4536 28 536 42697427 815855304 = (79197597, 1715488641) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 410 133 133 62 543 9 67 cML_o8 rIL_o8 4536 28 508 79197597 1715488641 = (118391090, 3137529555) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 410 133 133 62 543 9 67 cML_o8 rIL_o8 4536 28 480 118391090 3137529555 = (155082307, 5177394829) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 410 133 133 62 543 9 67 cML_o8 rIL_o8 4536 28 452 155082307 5177394829 = (188674288, 7853133727) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 410 133 133 62 543 9 67 cML_o8 rIL_o8 4536 28 424 188674288 7853133727 = (218818879, 11066864388) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 410 133 133 62 543 9 67 cML_o8 rIL_o8 4536 28 396 218818879 11066864388 = (245410703, 14643534268) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 410 133 133 62 543 9 67 cML_o8 rIL_o8 4536 28 368 245410703 14643534268 = (268446303, 18384652852) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 410 133 133 62 543 9 67 cML_o8 rIL_o8 4536 28 340 268446303 18384652852 = (287925679, 22091071596) := by decide +kernel
private theorem hPK_o8_12 : pluckerChunk 410 133 133 62 543 9 67 cML_o8 rIL_o8 4536 28 312 287925679 22091071596 = (303848831, 25563641956) := by decide +kernel
private theorem hPK_o8_13 : pluckerChunk 410 133 133 62 543 9 67 cML_o8 rIL_o8 4536 28 284 303848831 25563641956 = (316215759, 28603215388) := by decide +kernel
private theorem hPK_o8_14 : pluckerChunk 410 133 133 62 543 9 67 cML_o8 rIL_o8 4536 28 256 316215759 28603215388 = (325034278, 31012899881) := by decide +kernel
private theorem hPK_o8_15 : pluckerChunk 410 133 133 62 543 9 67 cML_o8 rIL_o8 4536 28 228 325034278 31012899881 = (330503672, 32656490476) := by decide +kernel
private theorem hPK_o8_16 : pluckerChunk 410 133 133 62 543 9 67 cML_o8 rIL_o8 4536 28 200 330503672 32656490476 = (333190258, 33537935934) := by decide +kernel
private theorem hPK_o8_17 : pluckerChunk 410 133 133 62 543 9 67 cML_o8 rIL_o8 4536 28 172 333190258 33537935934 = (333972116, 33817112979) := by decide +kernel
private theorem hPK_o8_18 : pluckerChunk 410 133 133 62 543 9 67 cML_o8 rIL_o8 4536 28 144 333972116 33817112979 = (334007207, 33830686895) := by decide +kernel
private theorem hPK_o8_19 : pluckerChunk 410 133 133 62 543 9 67 cML_o8 rIL_o8 4536 28 116 334007207 33830686895 = (334007207, 33830686895) := by decide +kernel
private theorem hPK_o8_20 : pluckerChunk 410 133 133 62 543 9 67 cML_o8 rIL_o8 4536 28 88 334007207 33830686895 = (334007207, 33830686895) := by decide +kernel
private theorem hPK_o8_21 : pluckerChunk 410 133 133 62 543 9 67 cML_o8 rIL_o8 4536 28 60 334007207 33830686895 = (334007207, 33830686895) := by decide +kernel
private theorem hPK_o8_22 : pluckerChunk 410 133 133 62 543 9 67 cML_o8 rIL_o8 4536 28 32 334007207 33830686895 = (334007207, 33830686895) := by decide +kernel
private theorem hPK_o8_23 : pluckerChunk 410 133 133 62 543 9 67 cML_o8 rIL_o8 4536 28 4 334007207 33830686895 = (334007207, 33830686895) := by decide +kernel
private theorem hPK_o8_24 : pluckerChunk 410 133 133 62 543 9 67 cML_o8 rIL_o8 4536 4 0 334007207 33830686895 = (334007207, 33830686895) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 410 133 133 62 543 9 = (334007207, 33830686895) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 133 + 543 = 28 + 648 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 648 = 28 + 620 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 620 = 28 + 592 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 592 = 28 + 564 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 564 = 28 + 536 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 536 = 28 + 508 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 508 = 28 + 480 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 480 = 28 + 452 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 452 = 28 + 424 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 424 = 28 + 396 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 396 = 28 + 368 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  rw [show 368 = 28 + 340 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_11]
  rw [show 340 = 28 + 312 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_12]
  rw [show 312 = 28 + 284 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_13]
  rw [show 284 = 28 + 256 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_14]
  rw [show 256 = 28 + 228 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_15]
  rw [show 228 = 28 + 200 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_16]
  rw [show 200 = 28 + 172 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_17]
  rw [show 172 = 28 + 144 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_18]
  rw [show 144 = 28 + 116 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_19]
  rw [show 116 = 28 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_20]
  rw [show 88 = 28 + 60 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_21]
  rw [show 60 = 28 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_22]
  rw [show 32 = 28 + 4 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_23]
  exact hPK_o8_24
private theorem row_o8_ok : rowCheck cell12.lo cell12.hi 1 (cell12.ones 8) = true := by
  change rowCheck 2901 3000 1 ⟨302, 410, 133, 133, 62, 9, 320469⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1829, 1888, 1947, 2006, 2065, 2124, 2183, 2242, 2300, 2357, 2413, 2468, 2522, 2575, 2627, 2678, 2728, 2777, 2825, 2872, 2918, 2963, 3007, 3050, 3092, 3133, 3173, 3212, 3250, 3287, 3323, 3358, 3392, 3425, 3457, 3488, 3518, 3547, 3575, 3602, 3628, 3653, 3677, 3700, 3722, 3743, 3763, 3782, 3800, 3817, 3833, 3848, 3862, 3875, 3887, 3898, 3908, 3917, 3925, 3932, 3938, 3943, 3947, 3950, 3952]
private def rIL_o9 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138, 1172, 1207, 1242, 1278, 1314, 1351, 1388, 1426, 1464, 1503, 1542, 1582, 1622, 1663, 1704, 1746, 1788, 1831, 1874, 1918, 1962, 2007, 2052, 2098, 2144, 2191, 2238, 2286, 2334, 2383, 2432, 2482, 2532, 2583, 2634, 2686, 2738, 2791, 2844, 2898, 2952, 3007, 3062, 3118, 3174, 3231, 3288, 3346, 3404, 3463, 3522, 3582, 3642, 3703, 3764, 3826, 3888, 3951]
private theorem hMF_o9 : cFastB 124 124 58 503 124 124 = 3953 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 3953 = 62 := by decide +kernel
private theorem hML_o9 : buildCMid 124 124 58 503 (nmin (379 + 1) 124) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 3 3953 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 379 124 124 58 = (1257054, 275868011, 100885162) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 279 124 124 58 50 330 0 = 444205 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 279 124 124 58 50 280 444205 = 3212230 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 279 124 124 58 50 230 3212230 = 10895255 := by decide +kernel
private theorem hTR_o9_3 : triRankChunk 279 124 124 58 50 180 10895255 = 26087584 := by decide +kernel
private theorem hTR_o9_4 : triRankChunk 279 124 124 58 50 130 26087584 = 50701795 := by decide +kernel
private theorem hTR_o9_5 : triRankChunk 279 124 124 58 50 80 50701795 = 82334085 := by decide +kernel
private theorem hTR_o9_6 : triRankChunk 279 124 124 58 50 30 82334085 = 100063765 := by decide +kernel
private theorem hTR_o9_7 : triRankChunk 279 124 124 58 30 0 100063765 = 101339725 := by decide +kernel
private theorem hTR_o9 : triRankFastB 279 379 124 124 58 = 101339725 := by
  apply triRankFastB_of_chunk
  rw [show 379 + 1 = 50 + 330 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 330 = 50 + 280 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  rw [show 280 = 50 + 230 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_2]
  rw [show 230 = 50 + 180 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_3]
  rw [show 180 = 50 + 130 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_4]
  rw [show 130 = 50 + 80 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_5]
  rw [show 80 = 50 + 30 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_6]
  exact hTR_o9_7
private theorem hPK_o9_0 : pluckerChunk 379 124 124 58 503 3 62 cML_o9 rIL_o9 3953 28 599 0 0 = (777045, 4652831) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 379 124 124 58 503 3 62 cML_o9 rIL_o9 3953 28 571 777045 4652831 = (5559851, 46362299) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 379 124 124 58 503 3 62 cML_o9 rIL_o9 3953 28 543 5559851 46362299 = (17616522, 188789449) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 379 124 124 58 503 3 62 cML_o9 rIL_o9 3953 28 515 17616522 188789449 = (39651727, 520187317) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 379 124 124 58 503 3 62 cML_o9 rIL_o9 3953 28 487 39651727 520187317 = (71491409, 1145834470) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 379 124 124 58 503 3 62 cML_o9 rIL_o9 3953 28 459 71491409 1145834470 = (103146414, 2167958447) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 379 124 124 58 503 3 62 cML_o9 rIL_o9 3953 28 431 103146414 2167958447 = (132690084, 3672458165) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 379 124 124 58 503 3 62 cML_o9 rIL_o9 3953 28 403 132690084 3672458165 = (159545598, 5681795138) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 379 124 124 58 503 3 62 cML_o9 rIL_o9 3953 28 375 159545598 5681795138 = (183382856, 8110503858) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 379 124 124 58 503 3 62 cML_o9 rIL_o9 3953 28 347 183382856 8110503858 = (204122834, 10801576900) := by decide +kernel
private theorem hPK_o9_10 : pluckerChunk 379 124 124 58 503 3 62 cML_o9 rIL_o9 3953 28 319 204122834 10801576900 = (221763660, 13581782118) := by decide +kernel
private theorem hPK_o9_11 : pluckerChunk 379 124 124 58 503 3 62 cML_o9 rIL_o9 3953 28 291 221763660 13581782118 = (236305334, 16277567000) := by decide +kernel
private theorem hPK_o9_12 : pluckerChunk 379 124 124 58 503 3 62 cML_o9 rIL_o9 3953 28 263 236305334 16277567000 = (247747856, 18715379034) := by decide +kernel
private theorem hPK_o9_13 : pluckerChunk 379 124 124 58 503 3 62 cML_o9 rIL_o9 3953 28 235 247747856 18715379034 = (256094321, 20722460882) := by decide +kernel
private theorem hPK_o9_14 : pluckerChunk 379 124 124 58 503 3 62 cML_o9 rIL_o9 3953 28 207 256094321 20722460882 = (261457770, 22157453089) := by decide +kernel
private theorem hPK_o9_15 : pluckerChunk 379 124 124 58 503 3 62 cML_o9 rIL_o9 3953 28 179 261457770 22157453089 = (264243231, 22978276150) := by decide +kernel
private theorem hPK_o9_16 : pluckerChunk 379 124 124 58 503 3 62 cML_o9 rIL_o9 3953 28 151 264243231 22978276150 = (265164144, 23275593744) := by decide +kernel
private theorem hPK_o9_17 : pluckerChunk 379 124 124 58 503 3 62 cML_o9 rIL_o9 3953 28 123 265164144 23275593744 = (265233659, 23300026250) := by decide +kernel
private theorem hPK_o9_18 : pluckerChunk 379 124 124 58 503 3 62 cML_o9 rIL_o9 3953 28 95 265233659 23300026250 = (265233659, 23300026250) := by decide +kernel
private theorem hPK_o9_19 : pluckerChunk 379 124 124 58 503 3 62 cML_o9 rIL_o9 3953 28 67 265233659 23300026250 = (265233659, 23300026250) := by decide +kernel
private theorem hPK_o9_20 : pluckerChunk 379 124 124 58 503 3 62 cML_o9 rIL_o9 3953 28 39 265233659 23300026250 = (265233659, 23300026250) := by decide +kernel
private theorem hPK_o9_21 : pluckerChunk 379 124 124 58 503 3 62 cML_o9 rIL_o9 3953 28 11 265233659 23300026250 = (265233659, 23300026250) := by decide +kernel
private theorem hPK_o9_22 : pluckerChunk 379 124 124 58 503 3 62 cML_o9 rIL_o9 3953 11 0 265233659 23300026250 = (265233659, 23300026250) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 379 124 124 58 503 3 = (265233659, 23300026250) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 124 + 503 = 28 + 599 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 599 = 28 + 571 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 571 = 28 + 543 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 543 = 28 + 515 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 515 = 28 + 487 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 487 = 28 + 459 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 459 = 28 + 431 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 431 = 28 + 403 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  rw [show 403 = 28 + 375 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_8]
  rw [show 375 = 28 + 347 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_9]
  rw [show 347 = 28 + 319 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_10]
  rw [show 319 = 28 + 291 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_11]
  rw [show 291 = 28 + 263 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_12]
  rw [show 263 = 28 + 235 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_13]
  rw [show 235 = 28 + 207 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_14]
  rw [show 207 = 28 + 179 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_15]
  rw [show 179 = 28 + 151 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_16]
  rw [show 151 = 28 + 123 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_17]
  rw [show 123 = 28 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_18]
  rw [show 95 = 28 + 67 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_19]
  rw [show 67 = 28 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_20]
  rw [show 39 = 28 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_21]
  exact hPK_o9_22
private theorem row_o9_ok : rowCheck cell12.lo cell12.hi 1 (cell12.ones 9) = true := by
  change rowCheck 2901 3000 1 ⟨279, 379, 124, 124, 58, 3, 1593⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 164, 177, 189, 200, 210, 219, 227, 234, 240, 245, 249, 252, 254]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253]
private theorem hMF_h0 : cFastB 30 30 14 119 30 30 = 255 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 255 = 15 := by decide +kernel
private theorem hML_h0 : buildCMid 30 30 14 119 (nmin (89 + 1) 30) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 255 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 89 30 30 14 = (19125, 989060, 367870) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 66 30 30 14 80 10 0 = 357549 := by decide +kernel
private theorem hTR_h0_1 : triRankChunk 66 30 30 14 10 0 357549 = 370584 := by decide +kernel
private theorem hTR_h0 : triRankFastB 66 89 30 30 14 = 370584 := by
  apply triRankFastB_of_chunk
  rw [show 89 + 1 = 80 + 10 by decide, triRankChunk_add, Nat.zero_add, hTR_h0_0]
  exact hTR_h0_1
private theorem hPK_h0_0 : pluckerChunk 89 30 30 14 119 1 15 cML_h0 rIL_h0 255 40 109 0 0 = (367541, 2104810) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 89 30 30 14 119 1 15 cML_h0 rIL_h0 255 40 69 367541 2104810 = (841040, 14309206) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 89 30 30 14 119 1 15 cML_h0 rIL_h0 255 40 29 841040 14309206 = (938417, 19965339) := by decide +kernel
private theorem hPK_h0_3 : pluckerChunk 89 30 30 14 119 1 15 cML_h0 rIL_h0 255 29 0 938417 19965339 = (938417, 19965339) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 89 30 30 14 119 1 = (938417, 19965339) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 30 + 119 = 40 + 109 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 109 = 40 + 69 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  rw [show 69 = 40 + 29 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_2]
  exact hPK_h0_3
private theorem row_h0_ok : rowCheck cell12.lo cell12.hi 2 (cell12.h0) = true := by
  change rowCheck 2901 3000 2 ⟨66, 89, 30, 30, 14, 1, 63⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

theorem window12_ok : windowCheck cell12 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h0_ok

private def cML_z0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 650, 679, 707, 734, 760, 785, 809, 832, 854, 875, 895, 914, 932, 949, 965, 980, 994, 1007, 1019, 1030, 1040, 1049, 1057, 1064, 1070, 1075, 1079, 1082, 1084]
private def rIL_z0 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059]
private theorem hMF_z0 : cFastB 64 64 30 261 64 64 = 1085 := by decide +kernel
private theorem hsB_z0 : Nat.sqrt 1085 = 32 := by decide +kernel
private theorem hML_z0 : buildCMid 64 64 30 261 (nmin (197 + 1) 64) 0 = cML_z0 := by decide +kernel
private theorem hRL_z0 : buildRInf 4 1085 200 1 = rIL_z0 := by decide +kernel
private theorem hPK_z0_0 : pluckerChunk 197 64 64 30 261 4 32 cML_z0 rIL_z0 1085 40 285 0 0 = (1044001, 8363115) := by decide +kernel
private theorem hPK_z0_1 : pluckerChunk 197 64 64 30 261 4 32 cML_z0 rIL_z0 1085 40 245 1044001 8363115 = (6454871, 80750860) := by decide +kernel
private theorem hPK_z0_2 : pluckerChunk 197 64 64 30 261 4 32 cML_z0 rIL_z0 1085 40 205 6454871 80750860 = (12030969, 285041880) := by decide +kernel
private theorem hPK_z0_3 : pluckerChunk 197 64 64 30 261 4 32 cML_z0 rIL_z0 1085 40 165 12030969 285041880 = (15917589, 575652340) := by decide +kernel
private theorem hPK_z0_4 : pluckerChunk 197 64 64 30 261 4 32 cML_z0 rIL_z0 1085 40 125 15917589 575652340 = (18068358, 819596663) := by decide +kernel
private theorem hPK_z0_5 : pluckerChunk 197 64 64 30 261 4 32 cML_z0 rIL_z0 1085 40 85 18068358 819596663 = (18652058, 906496034) := by decide +kernel
private theorem hPK_z0_6 : pluckerChunk 197 64 64 30 261 4 32 cML_z0 rIL_z0 1085 40 45 18652058 906496034 = (18658733, 907714680) := by decide +kernel
private theorem hPK_z0_7 : pluckerChunk 197 64 64 30 261 4 32 cML_z0 rIL_z0 1085 40 5 18658733 907714680 = (18658733, 907714680) := by decide +kernel
private theorem hPK_z0_8 : pluckerChunk 197 64 64 30 261 4 32 cML_z0 rIL_z0 1085 5 0 18658733 907714680 = (18658733, 907714680) := by decide +kernel
private theorem hPK_z0 : pluckerUGFast 197 64 64 30 261 4 = (18658733, 907714680) := by
  apply pluckerUGFast_of_chunk hMF_z0 hsB_z0 hML_z0 hRL_z0
  rw [show 64 + 261 = 40 + 285 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_0]
  rw [show 285 = 40 + 245 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_1]
  rw [show 245 = 40 + 205 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_2]
  rw [show 205 = 40 + 165 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_3]
  rw [show 165 = 40 + 125 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_4]
  rw [show 125 = 40 + 85 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_5]
  rw [show 85 = 40 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_6]
  rw [show 45 = 40 + 5 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_7]
  exact hPK_z0_8
private def cML_v0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 650, 679, 707, 734, 760, 785, 809, 832, 854, 875, 895, 914, 932, 949, 965, 980, 994, 1007, 1019, 1030, 1040, 1049, 1057, 1064, 1070, 1075, 1079, 1082, 1084]
private def rIL_v0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027, 1083]
private theorem hMF_v0 : cFastB 64 64 30 261 64 64 = 1085 := by decide +kernel
private theorem hsB_v0 : Nat.sqrt 1085 = 32 := by decide +kernel
private theorem hML_v0 : buildCMid 64 64 30 261 (nmin (197 + 1) 64) 0 = cML_v0 := by decide +kernel
private theorem hRL_v0 : buildRInf 61 1085 200 1 = rIL_v0 := by decide +kernel
private theorem hTS_v0 : triStatsFast 197 64 64 30 = (180110, 20523860, 7444340) := by decide +kernel
private theorem hTR_v0_0 : triRankChunk 145 64 64 30 80 118 0 = 870994 := by decide +kernel
private theorem hTR_v0_1 : triRankChunk 145 64 64 30 80 38 870994 = 6430288 := by decide +kernel
private theorem hTR_v0_2 : triRankChunk 145 64 64 30 38 0 6430288 = 7578435 := by decide +kernel
private theorem hTR_v0 : triRankFastB 145 197 64 64 30 = 7578435 := by
  apply triRankFastB_of_chunk
  rw [show 197 + 1 = 80 + 118 by decide, triRankChunk_add, Nat.zero_add, hTR_v0_0]
  rw [show 118 = 80 + 38 by decide, triRankChunk_add, Nat.zero_add, hTR_v0_1]
  exact hTR_v0_2
private theorem hPK_v0_0 : pluckerChunk 197 64 64 30 261 61 32 cML_v0 rIL_v0 1085 40 285 0 0 = (704851, 45835599) := by decide +kernel
private theorem hPK_v0_1 : pluckerChunk 197 64 64 30 261 61 32 cML_v0 rIL_v0 1085 40 245 704851 45835599 = (4067089, 288216665) := by decide +kernel
private theorem hPK_v0_2 : pluckerChunk 197 64 64 30 261 61 32 cML_v0 rIL_v0 1085 40 205 4067089 288216665 = (6729629, 563272965) := by decide +kernel
private theorem hPK_v0_3 : pluckerChunk 197 64 64 30 261 61 32 cML_v0 rIL_v0 1085 40 165 6729629 563272965 = (7676905, 696848408) := by decide +kernel
private theorem hPK_v0_4 : pluckerChunk 197 64 64 30 261 61 32 cML_v0 rIL_v0 1085 40 125 7676905 696848408 = (7700649, 701035446) := by decide +kernel
private theorem hPK_v0_5 : pluckerChunk 197 64 64 30 261 61 32 cML_v0 rIL_v0 1085 40 85 7700649 701035446 = (7700649, 701035446) := by decide +kernel
private theorem hPK_v0_6 : pluckerChunk 197 64 64 30 261 61 32 cML_v0 rIL_v0 1085 40 45 7700649 701035446 = (7700649, 701035446) := by decide +kernel
private theorem hPK_v0_7 : pluckerChunk 197 64 64 30 261 61 32 cML_v0 rIL_v0 1085 40 5 7700649 701035446 = (7700649, 701035446) := by decide +kernel
private theorem hPK_v0_8 : pluckerChunk 197 64 64 30 261 61 32 cML_v0 rIL_v0 1085 5 0 7700649 701035446 = (7700649, 701035446) := by decide +kernel
private theorem hPK_v0 : pluckerUGFast 197 64 64 30 261 61 = (7700649, 701035446) := by
  apply pluckerUGFast_of_chunk hMF_v0 hsB_v0 hML_v0 hRL_v0
  rw [show 64 + 261 = 40 + 285 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_0]
  rw [show 285 = 40 + 245 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_1]
  rw [show 245 = 40 + 205 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_2]
  rw [show 205 = 40 + 165 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_3]
  rw [show 165 = 40 + 125 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_4]
  rw [show 125 = 40 + 85 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_5]
  rw [show 85 = 40 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_6]
  rw [show 45 = 40 + 5 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_7]
  exact hPK_v0_8

theorem proof12stage0 :
    skewCheck cell12.lo cell12.hi 25000 4 ⟨145, 197, 64, 64, 30, 61, 123⟩ = true := by
  change skewCheck 2901 3000 25000 4 ⟨145, 197, 64, 64, 30, 61, 123⟩ = true
  exact skewCheck_of_vals hTS_v0 hTR_v0 hPK_z0 hPK_v0 (by decide +kernel)

private def cML_z1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 545, 571, 596, 620, 643, 665, 686, 706, 725, 743, 760, 776, 791, 805, 818, 830, 841, 851, 860, 868, 875, 881, 886, 890, 893, 895]
private def rIL_z1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884]
private theorem hMF_z1 : cFastB 58 58 27 240 58 58 = 896 := by decide +kernel
private theorem hsB_z1 : Nat.sqrt 896 = 29 := by decide +kernel
private theorem hML_z1 : buildCMid 58 58 27 240 (nmin (182 + 1) 58) 0 = cML_z1 := by decide +kernel
private theorem hRL_z1 : buildRInf 8 896 200 1 = rIL_z1 := by decide +kernel
private theorem hPK_z1_0 : pluckerChunk 182 58 58 27 240 8 29 cML_z1 rIL_z1 896 40 258 0 0 = (930951, 11185578) := by decide +kernel
private theorem hPK_z1_1 : pluckerChunk 182 58 58 27 240 8 29 cML_z1 rIL_z1 896 40 218 930951 11185578 = (5184670, 94432248) := by decide +kernel
private theorem hPK_z1_2 : pluckerChunk 182 58 58 27 240 8 29 cML_z1 rIL_z1 896 40 178 5184670 94432248 = (8861145, 278990422) := by decide +kernel
private theorem hPK_z1_3 : pluckerChunk 182 58 58 27 240 8 29 cML_z1 rIL_z1 896 40 138 8861145 278990422 = (11106265, 479507942) := by decide +kernel
private theorem hPK_z1_4 : pluckerChunk 182 58 58 27 240 8 29 cML_z1 rIL_z1 896 40 98 11106265 479507942 = (11942470, 585125342) := by decide +kernel
private theorem hPK_z1_5 : pluckerChunk 182 58 58 27 240 8 29 cML_z1 rIL_z1 896 40 58 11942470 585125342 = (11983535, 591637808) := by decide +kernel
private theorem hPK_z1_6 : pluckerChunk 182 58 58 27 240 8 29 cML_z1 rIL_z1 896 40 18 11983535 591637808 = (11983535, 591637808) := by decide +kernel
private theorem hPK_z1_7 : pluckerChunk 182 58 58 27 240 8 29 cML_z1 rIL_z1 896 18 0 11983535 591637808 = (11983535, 591637808) := by decide +kernel
private theorem hPK_z1 : pluckerUGFast 182 58 58 27 240 8 = (11983535, 591637808) := by
  apply pluckerUGFast_of_chunk hMF_z1 hsB_z1 hML_z1 hRL_z1
  rw [show 58 + 240 = 40 + 258 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_0]
  rw [show 258 = 40 + 218 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_1]
  rw [show 218 = 40 + 178 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_2]
  rw [show 178 = 40 + 138 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_3]
  rw [show 138 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_4]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_5]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_6]
  exact hPK_z1_7
private def cML_v1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 545, 571, 596, 620, 643, 665, 686, 706, 725, 743, 760, 776, 791, 805, 818, 830, 841, 851, 860, 868, 875, 881, 886, 890, 893, 895]
private def rIL_v1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867]
private theorem hMF_v1 : cFastB 58 58 27 240 58 58 = 896 := by decide +kernel
private theorem hsB_v1 : Nat.sqrt 896 = 29 := by decide +kernel
private theorem hML_v1 : buildCMid 58 58 27 240 (nmin (182 + 1) 58) 0 = cML_v1 := by decide +kernel
private theorem hRL_v1 : buildRInf 39 896 200 1 = rIL_v1 := by decide +kernel
private theorem hTS_v1 : triStatsFast 182 58 58 27 = (137984, 14489888, 5166756) := by decide +kernel
private theorem hTR_v1_0 : triRankChunk 134 58 58 27 80 103 0 = 770563 := by decide +kernel
private theorem hTR_v1_1 : triRankChunk 134 58 58 27 80 23 770563 = 5118651 := by decide +kernel
private theorem hTR_v1_2 : triRankChunk 134 58 58 27 23 0 5118651 = 5388901 := by decide +kernel
private theorem hTR_v1 : triRankFastB 134 182 58 58 27 = 5388901 := by
  apply triRankFastB_of_chunk
  rw [show 182 + 1 = 80 + 103 by decide, triRankChunk_add, Nat.zero_add, hTR_v1_0]
  rw [show 103 = 80 + 23 by decide, triRankChunk_add, Nat.zero_add, hTR_v1_1]
  exact hTR_v1_2
private theorem hPK_v1_0 : pluckerChunk 182 58 58 27 240 39 29 cML_v1 rIL_v1 896 40 258 0 0 = (746501, 32118700) := by decide +kernel
private theorem hPK_v1_1 : pluckerChunk 182 58 58 27 240 39 29 cML_v1 rIL_v1 896 40 218 746501 32118700 = (3969514, 200638654) := by decide +kernel
private theorem hPK_v1_2 : pluckerChunk 182 58 58 27 240 39 29 cML_v1 rIL_v1 896 40 178 3969514 200638654 = (6336394, 405553014) := by decide +kernel
private theorem hPK_v1_3 : pluckerChunk 182 58 58 27 240 39 29 cML_v1 rIL_v1 896 40 138 6336394 405553014 = (7274894, 522402808) := by decide +kernel
private theorem hPK_v1_4 : pluckerChunk 182 58 58 27 240 39 29 cML_v1 rIL_v1 896 40 98 7274894 522402808 = (7315727, 528868346) := by decide +kernel
private theorem hPK_v1_5 : pluckerChunk 182 58 58 27 240 39 29 cML_v1 rIL_v1 896 40 58 7315727 528868346 = (7315727, 528868346) := by decide +kernel
private theorem hPK_v1_6 : pluckerChunk 182 58 58 27 240 39 29 cML_v1 rIL_v1 896 40 18 7315727 528868346 = (7315727, 528868346) := by decide +kernel
private theorem hPK_v1_7 : pluckerChunk 182 58 58 27 240 39 29 cML_v1 rIL_v1 896 18 0 7315727 528868346 = (7315727, 528868346) := by decide +kernel
private theorem hPK_v1 : pluckerUGFast 182 58 58 27 240 39 = (7315727, 528868346) := by
  apply pluckerUGFast_of_chunk hMF_v1 hsB_v1 hML_v1 hRL_v1
  rw [show 58 + 240 = 40 + 258 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_0]
  rw [show 258 = 40 + 218 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_1]
  rw [show 218 = 40 + 178 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_2]
  rw [show 178 = 40 + 138 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_3]
  rw [show 138 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_4]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_5]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_6]
  exact hPK_v1_7

theorem proof12stage1 :
    skewCheck cell12.lo cell12.hi 25000 8 ⟨134, 182, 58, 58, 27, 39, 119⟩ = true := by
  change skewCheck 2901 3000 25000 8 ⟨134, 182, 58, 58, 27, 39, 119⟩ = true
  exact skewCheck_of_vals hTS_v1 hTR_v1 hPK_z1 hPK_v1 (by decide +kernel)

private def cML_z2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 512, 537, 561, 584, 606, 627, 647, 666, 684, 701, 717, 732, 746, 759, 771, 782, 792, 801, 809, 816, 822, 827, 831, 834, 836]
private def rIL_z2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442, 468, 495, 522, 550, 578, 607, 636, 666, 696, 727, 758, 790, 822]
private theorem hMF_z2 : cFastB 56 56 26 233 56 56 = 837 := by decide +kernel
private theorem hsB_z2 : Nat.sqrt 837 = 28 := by decide +kernel
private theorem hML_z2 : buildCMid 56 56 26 233 (nmin (177 + 1) 56) 0 = cML_z2 := by decide +kernel
private theorem hRL_z2 : buildRInf 12 837 200 1 = rIL_z2 := by decide +kernel
private theorem hPK_z2_0 : pluckerChunk 177 56 56 26 233 12 28 cML_z2 rIL_z2 837 40 249 0 0 = (877401, 14054031) := by decide +kernel
private theorem hPK_z2_1 : pluckerChunk 177 56 56 26 233 12 28 cML_z2 rIL_z2 837 40 209 877401 14054031 = (4652348, 108550341) := by decide +kernel
private theorem hPK_z2_2 : pluckerChunk 177 56 56 26 233 12 28 cML_z2 rIL_z2 837 40 169 4652348 108550341 = (7666233, 285513803) := by decide +kernel
private theorem hPK_z2_3 : pluckerChunk 177 56 56 26 233 12 28 cML_z2 rIL_z2 837 40 129 7666233 285513803 = (9340933, 449140023) := by decide +kernel
private theorem hPK_z2_4 : pluckerChunk 177 56 56 26 233 12 28 cML_z2 rIL_z2 837 40 89 9340933 449140023 = (9759596, 504844989) := by decide +kernel
private theorem hPK_z2_5 : pluckerChunk 177 56 56 26 233 12 28 cML_z2 rIL_z2 837 40 49 9759596 504844989 = (9760457, 504990399) := by decide +kernel
private theorem hPK_z2_6 : pluckerChunk 177 56 56 26 233 12 28 cML_z2 rIL_z2 837 40 9 9760457 504990399 = (9760457, 504990399) := by decide +kernel
private theorem hPK_z2_7 : pluckerChunk 177 56 56 26 233 12 28 cML_z2 rIL_z2 837 9 0 9760457 504990399 = (9760457, 504990399) := by decide +kernel
private theorem hPK_z2 : pluckerUGFast 177 56 56 26 233 12 = (9760457, 504990399) := by
  apply pluckerUGFast_of_chunk hMF_z2 hsB_z2 hML_z2 hRL_z2
  rw [show 56 + 233 = 40 + 249 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_0]
  rw [show 249 = 40 + 209 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_1]
  rw [show 209 = 40 + 169 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_2]
  rw [show 169 = 40 + 129 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_3]
  rw [show 129 = 40 + 89 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_4]
  rw [show 89 = 40 + 49 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_5]
  rw [show 49 = 40 + 9 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_6]
  exact hPK_z2_7
private def cML_v2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 512, 537, 561, 584, 606, 627, 647, 666, 684, 701, 717, 732, 746, 759, 771, 782, 792, 801, 809, 816, 822, 827, 831, 834, 836]
private def rIL_v2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 767, 814]
private theorem hMF_v2 : cFastB 56 56 26 233 56 56 = 837 := by decide +kernel
private theorem hsB_v2 : Nat.sqrt 837 = 28 := by decide +kernel
private theorem hML_v2 : buildCMid 56 56 26 233 (nmin (177 + 1) 56) 0 = cML_v2 := by decide +kernel
private theorem hRL_v2 : buildRInf 30 837 200 1 = rIL_v2 := by decide +kernel
private theorem hTS_v2 : triStatsFast 177 56 56 26 = (125550, 12810006, 4538412) := by decide +kernel
private theorem hTR_v2_0 : triRankChunk 130 56 56 26 80 98 0 = 728769 := by decide +kernel
private theorem hTR_v2_1 : triRankChunk 130 56 56 26 80 18 728769 = 4614612 := by decide +kernel
private theorem hTR_v2_2 : triRankChunk 130 56 56 26 18 0 4614612 = 4748277 := by decide +kernel
private theorem hTR_v2 : triRankFastB 130 177 56 56 26 = 4748277 := by
  apply triRankFastB_of_chunk
  rw [show 177 + 1 = 80 + 98 by decide, triRankChunk_add, Nat.zero_add, hTR_v2_0]
  rw [show 98 = 80 + 18 by decide, triRankChunk_add, Nat.zero_add, hTR_v2_1]
  exact hTR_v2_2
private theorem hPK_v2_0 : pluckerChunk 177 56 56 26 233 30 28 cML_v2 rIL_v2 837 40 249 0 0 = (770301, 26208747) := by decide +kernel
private theorem hPK_v2_1 : pluckerChunk 177 56 56 26 233 30 28 cML_v2 rIL_v2 837 40 209 770301 26208747 = (3968266, 167381162) := by decide +kernel
private theorem hPK_v2_2 : pluckerChunk 177 56 56 26 233 30 28 cML_v2 rIL_v2 837 40 169 3968266 167381162 = (6287526, 351455982) := by decide +kernel
private theorem hPK_v2_3 : pluckerChunk 177 56 56 26 233 30 28 cML_v2 rIL_v2 837 40 129 6287526 351455982 = (7269371, 466848615) := by decide +kernel
private theorem hPK_v2_4 : pluckerChunk 177 56 56 26 233 30 28 cML_v2 rIL_v2 837 40 89 7269371 466848615 = (7329535, 475925988) := by decide +kernel
private theorem hPK_v2_5 : pluckerChunk 177 56 56 26 233 30 28 cML_v2 rIL_v2 837 40 49 7329535 475925988 = (7329535, 475925988) := by decide +kernel
private theorem hPK_v2_6 : pluckerChunk 177 56 56 26 233 30 28 cML_v2 rIL_v2 837 40 9 7329535 475925988 = (7329535, 475925988) := by decide +kernel
private theorem hPK_v2_7 : pluckerChunk 177 56 56 26 233 30 28 cML_v2 rIL_v2 837 9 0 7329535 475925988 = (7329535, 475925988) := by decide +kernel
private theorem hPK_v2 : pluckerUGFast 177 56 56 26 233 30 = (7329535, 475925988) := by
  apply pluckerUGFast_of_chunk hMF_v2 hsB_v2 hML_v2 hRL_v2
  rw [show 56 + 233 = 40 + 249 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_0]
  rw [show 249 = 40 + 209 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_1]
  rw [show 209 = 40 + 169 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_2]
  rw [show 169 = 40 + 129 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_3]
  rw [show 129 = 40 + 89 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_4]
  rw [show 89 = 40 + 49 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_5]
  rw [show 49 = 40 + 9 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_6]
  exact hPK_v2_7

theorem proof12stage2 :
    skewCheck cell12.lo cell12.hi 25000 12 ⟨130, 177, 56, 56, 26, 30, 123⟩ = true := by
  change skewCheck 2901 3000 25000 12 ⟨130, 177, 56, 56, 26, 30, 123⟩ = true
  exact skewCheck_of_vals hTS_v2 hTR_v2 hPK_z2 hPK_v2 (by decide +kernel)

private def cML_z3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 424, 447, 469, 490, 510, 529, 547, 564, 580, 595, 609, 622, 634, 645, 655, 664, 672, 679, 685, 690, 694, 697, 699]
private def rIL_z3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352, 377, 403, 429, 456, 483, 511, 539, 568, 597, 627, 657, 688]
private theorem hMF_z3 : cFastB 51 51 24 211 51 51 = 700 := by decide +kernel
private theorem hsB_z3 : Nat.sqrt 700 = 26 := by decide +kernel
private theorem hML_z3 : buildCMid 51 51 24 211 (nmin (160 + 1) 51) 0 = cML_z3 := by decide +kernel
private theorem hRL_z3 : buildRInf 13 700 200 1 = rIL_z3 := by decide +kernel
private theorem hPK_z3_0 : pluckerChunk 160 51 51 24 211 13 26 cML_z3 rIL_z3 700 40 222 0 0 = (770301, 13113630) := by decide +kernel
private theorem hPK_z3_1 : pluckerChunk 160 51 51 24 211 13 26 cML_z3 rIL_z3 700 40 182 770301 13113630 = (3594574, 93778421) := by decide +kernel
private theorem hPK_z3_2 : pluckerChunk 160 51 51 24 211 13 26 cML_z3 rIL_z3 700 40 142 3594574 93778421 = (5527934, 219110301) := by decide +kernel
private theorem hPK_z3_3 : pluckerChunk 160 51 51 24 211 13 26 cML_z3 rIL_z3 700 40 102 5527934 219110301 = (6343079, 302762615) := by decide +kernel
private theorem hPK_z3_4 : pluckerChunk 160 51 51 24 211 13 26 cML_z3 rIL_z3 700 40 62 6343079 302762615 = (6396176, 309927507) := by decide +kernel
private theorem hPK_z3_5 : pluckerChunk 160 51 51 24 211 13 26 cML_z3 rIL_z3 700 40 22 6396176 309927507 = (6396176, 309927507) := by decide +kernel
private theorem hPK_z3_6 : pluckerChunk 160 51 51 24 211 13 26 cML_z3 rIL_z3 700 22 0 6396176 309927507 = (6396176, 309927507) := by decide +kernel
private theorem hPK_z3 : pluckerUGFast 160 51 51 24 211 13 = (6396176, 309927507) := by
  apply pluckerUGFast_of_chunk hMF_z3 hsB_z3 hML_z3 hRL_z3
  rw [show 51 + 211 = 40 + 222 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_0]
  rw [show 222 = 40 + 182 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_1]
  rw [show 182 = 40 + 142 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_2]
  rw [show 142 = 40 + 102 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_3]
  rw [show 102 = 40 + 62 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_4]
  rw [show 62 = 40 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_5]
  exact hPK_z3_6
private def cML_v3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 424, 447, 469, 490, 510, 529, 547, 564, 580, 595, 609, 622, 634, 645, 655, 664, 672, 679, 685, 690, 694, 697, 699]
private def rIL_v3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 468, 504, 541, 578, 616, 654, 693]
private theorem hMF_v3 : cFastB 51 51 24 211 51 51 = 700 := by decide +kernel
private theorem hsB_v3 : Nat.sqrt 700 = 26 := by decide +kernel
private theorem hML_v3 : buildCMid 51 51 24 211 (nmin (160 + 1) 51) 0 = cML_v3 := by decide +kernel
private theorem hRL_v3 : buildRInf 23 700 200 1 = rIL_v3 := by decide +kernel
private theorem hTS_v3 : triStatsFast 160 51 51 24 = (94850, 8756300, 3122500) := by decide +kernel
private theorem hTR_v3_0 : triRankChunk 118 51 51 24 80 81 0 = 695611 := by decide +kernel
private theorem hTR_v3_1 : triRankChunk 118 51 51 24 80 1 695611 = 3272273 := by decide +kernel
private theorem hTR_v3_2 : triRankChunk 118 51 51 24 1 0 3272273 = 3272391 := by decide +kernel
private theorem hTR_v3 : triRankFastB 118 160 51 51 24 = 3272391 := by
  apply triRankFastB_of_chunk
  rw [show 160 + 1 = 80 + 81 by decide, triRankChunk_add, Nat.zero_add, hTR_v3_0]
  rw [show 81 = 80 + 1 by decide, triRankChunk_add, Nat.zero_add, hTR_v3_1]
  exact hTR_v3_2
private theorem hPK_v3_0 : pluckerChunk 160 51 51 24 211 23 26 cML_v3 rIL_v3 700 40 222 0 0 = (710801, 19211750) := by decide +kernel
private theorem hPK_v3_1 : pluckerChunk 160 51 51 24 211 23 26 cML_v3 rIL_v3 700 40 182 710801 19211750 = (3245701, 119069566) := by decide +kernel
private theorem hPK_v3_2 : pluckerChunk 160 51 51 24 211 23 26 cML_v3 rIL_v3 700 40 142 3245701 119069566 = (4854421, 241780006) := by decide +kernel
private theorem hPK_v3_3 : pluckerChunk 160 51 51 24 211 23 26 cML_v3 rIL_v3 700 40 102 4854421 241780006 = (5360631, 298860258) := by decide +kernel
private theorem hPK_v3_4 : pluckerChunk 160 51 51 24 211 23 26 cML_v3 rIL_v3 700 40 62 5360631 298860258 = (5364079, 299370057) := by decide +kernel
private theorem hPK_v3_5 : pluckerChunk 160 51 51 24 211 23 26 cML_v3 rIL_v3 700 40 22 5364079 299370057 = (5364079, 299370057) := by decide +kernel
private theorem hPK_v3_6 : pluckerChunk 160 51 51 24 211 23 26 cML_v3 rIL_v3 700 22 0 5364079 299370057 = (5364079, 299370057) := by decide +kernel
private theorem hPK_v3 : pluckerUGFast 160 51 51 24 211 23 = (5364079, 299370057) := by
  apply pluckerUGFast_of_chunk hMF_v3 hsB_v3 hML_v3 hRL_v3
  rw [show 51 + 211 = 40 + 222 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_0]
  rw [show 222 = 40 + 182 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_1]
  rw [show 182 = 40 + 142 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_2]
  rw [show 142 = 40 + 102 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_3]
  rw [show 102 = 40 + 62 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_4]
  rw [show 62 = 40 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_5]
  exact hPK_v3_6

theorem proof12stage3 :
    skewCheck cell12.lo cell12.hi 25000 13 ⟨118, 160, 51, 51, 24, 23, 119⟩ = true := by
  change skewCheck 2901 3000 25000 13 ⟨118, 160, 51, 51, 24, 23, 119⟩ = true
  exact skewCheck_of_vals hTS_v3 hTR_v3 hPK_z3 hPK_v3 (by decide +kernel)

private def cML_z4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 474, 497, 519, 540, 560, 579, 597, 614, 630, 645, 659, 672, 684, 695, 705, 714, 722, 729, 735, 740, 744, 747, 749]
private def rIL_z4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441, 471, 502, 533, 565, 597, 630, 663, 697, 731]
private theorem hMF_z4 : cFastB 53 53 24 219 53 53 = 750 := by decide +kernel
private theorem hsB_z4 : Nat.sqrt 750 = 27 := by decide +kernel
private theorem hML_z4 : buildCMid 53 53 24 219 (nmin (166 + 1) 53) 0 = cML_z4 := by decide +kernel
private theorem hRL_z4 : buildRInf 17 750 200 1 = rIL_z4 := by decide +kernel
private theorem hPK_z4_0 : pluckerChunk 166 53 53 24 219 17 27 cML_z4 rIL_z4 750 40 232 0 0 = (782201, 16444412) := by decide +kernel
private theorem hPK_z4_1 : pluckerChunk 166 53 53 24 219 17 27 cML_z4 rIL_z4 750 40 192 782201 16444412 = (3802718, 113386207) := by decide +kernel
private theorem hPK_z4_2 : pluckerChunk 166 53 53 24 219 17 27 cML_z4 rIL_z4 750 40 152 3802718 113386207 = (5929638, 258305307) := by decide +kernel
private theorem hPK_z4_3 : pluckerChunk 166 53 53 24 219 17 27 cML_z4 rIL_z4 750 40 112 5929638 258305307 = (6857473, 356885329) := by decide +kernel
private theorem hPK_z4_4 : pluckerChunk 166 53 53 24 219 17 27 cML_z4 rIL_z4 750 40 72 6857473 356885329 = (6926623, 366500778) := by decide +kernel
private theorem hPK_z4_5 : pluckerChunk 166 53 53 24 219 17 27 cML_z4 rIL_z4 750 40 32 6926623 366500778 = (6926623, 366500778) := by decide +kernel
private theorem hPK_z4_6 : pluckerChunk 166 53 53 24 219 17 27 cML_z4 rIL_z4 750 32 0 6926623 366500778 = (6926623, 366500778) := by decide +kernel
private theorem hPK_z4 : pluckerUGFast 166 53 53 24 219 17 = (6926623, 366500778) := by
  apply pluckerUGFast_of_chunk hMF_z4 hsB_z4 hML_z4 hRL_z4
  rw [show 53 + 219 = 40 + 232 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_0]
  rw [show 232 = 40 + 192 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_1]
  rw [show 192 = 40 + 152 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_2]
  rw [show 152 = 40 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_3]
  rw [show 112 = 40 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_4]
  rw [show 72 = 40 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_5]
  exact hPK_z4_6
private def cML_v4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 474, 497, 519, 540, 560, 579, 597, 614, 630, 645, 659, 672, 684, 695, 705, 714, 722, 729, 735, 740, 744, 747, 749]
private def rIL_v4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454, 486, 519, 552, 586, 620, 655, 690, 726]
private theorem hMF_v4 : cFastB 53 53 24 219 53 53 = 750 := by decide +kernel
private theorem hsB_v4 : Nat.sqrt 750 = 27 := by decide +kernel
private theorem hML_v4 : buildCMid 53 53 24 219 (nmin (166 + 1) 53) 0 = cML_v4 := by decide +kernel
private theorem hRL_v4 : buildRInf 19 750 200 1 = rIL_v4 := by decide +kernel
private theorem hTS_v4 : triStatsFast 166 53 53 24 = (105375, 10094750, 3596450) := by decide +kernel
private theorem hTR_v4_0 : triRankChunk 122 53 53 24 80 87 0 = 706242 := by decide +kernel
private theorem hTR_v4_1 : triRankChunk 122 53 53 24 80 7 706242 = 3729346 := by decide +kernel
private theorem hTR_v4_2 : triRankChunk 122 53 53 24 7 0 3729346 = 3739216 := by decide +kernel
private theorem hTR_v4 : triRankFastB 122 166 53 53 24 = 3739216 := by
  apply triRankFastB_of_chunk
  rw [show 166 + 1 = 80 + 87 by decide, triRankChunk_add, Nat.zero_add, hTR_v4_0]
  rw [show 87 = 80 + 7 by decide, triRankChunk_add, Nat.zero_add, hTR_v4_1]
  exact hTR_v4_2
private theorem hPK_v4_0 : pluckerChunk 166 53 53 24 219 19 27 cML_v4 rIL_v4 750 40 232 0 0 = (770301, 17735436) := by decide +kernel
private theorem hPK_v4_1 : pluckerChunk 166 53 53 24 219 19 27 cML_v4 rIL_v4 750 40 192 770301 17735436 = (3730136, 119130179) := by decide +kernel
private theorem hPK_v4_2 : pluckerChunk 166 53 53 24 219 19 27 cML_v4 rIL_v4 750 40 152 3730136 119130179 = (5787296, 264045199) := by decide +kernel
private theorem hPK_v4_3 : pluckerChunk 166 53 53 24 219 19 27 cML_v4 rIL_v4 750 40 112 5787296 264045199 = (6646241, 357147776) := by decide +kernel
private theorem hPK_v4_4 : pluckerChunk 166 53 53 24 219 19 27 cML_v4 rIL_v4 750 40 72 6646241 357147776 = (6695791, 364148986) := by decide +kernel
private theorem hPK_v4_5 : pluckerChunk 166 53 53 24 219 19 27 cML_v4 rIL_v4 750 40 32 6695791 364148986 = (6695791, 364148986) := by decide +kernel
private theorem hPK_v4_6 : pluckerChunk 166 53 53 24 219 19 27 cML_v4 rIL_v4 750 32 0 6695791 364148986 = (6695791, 364148986) := by decide +kernel
private theorem hPK_v4 : pluckerUGFast 166 53 53 24 219 19 = (6695791, 364148986) := by
  apply pluckerUGFast_of_chunk hMF_v4 hsB_v4 hML_v4 hRL_v4
  rw [show 53 + 219 = 40 + 232 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_0]
  rw [show 232 = 40 + 192 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_1]
  rw [show 192 = 40 + 152 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_2]
  rw [show 152 = 40 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_3]
  rw [show 112 = 40 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_4]
  rw [show 72 = 40 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_5]
  exact hPK_v4_6

theorem proof12stage4 :
    skewCheck cell12.lo cell12.hi 25000 17 ⟨122, 166, 53, 53, 24, 19, 119⟩ = true := by
  change skewCheck 2901 3000 25000 17 ⟨122, 166, 53, 53, 24, 19, 119⟩ = true
  exact skewCheck_of_vals hTS_v4 hTR_v4 hPK_z4 hPK_v4 (by decide +kernel)

private def cML_z5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 390, 411, 431, 450, 468, 485, 501, 516, 530, 543, 555, 566, 576, 585, 593, 600, 606, 611, 615, 618, 620]
private def rIL_z5 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441, 471, 502, 533, 565, 597]
private theorem hMF_z5 : cFastB 48 48 22 202 48 48 = 621 := by decide +kernel
private theorem hsB_z5 : Nat.sqrt 621 = 24 := by decide +kernel
private theorem hML_z5 : buildCMid 48 48 22 202 (nmin (154 + 1) 48) 0 = cML_z5 := by decide +kernel
private theorem hRL_z5 : buildRInf 17 621 200 1 = rIL_z5 := by decide +kernel
private theorem hPK_z5_0 : pluckerChunk 154 48 48 22 202 17 24 cML_z5 rIL_z5 621 40 210 0 0 = (710801, 14946944) := by decide +kernel
private theorem hPK_z5_1 : pluckerChunk 154 48 48 22 202 17 24 cML_z5 rIL_z5 621 40 170 710801 14946944 = (3009746, 94881162) := by decide +kernel
private theorem hPK_z5_2 : pluckerChunk 154 48 48 22 202 17 24 cML_z5 rIL_z5 621 40 130 3009746 94881162 = (4417206, 196838202) := by decide +kernel
private theorem hPK_z5_3 : pluckerChunk 154 48 48 22 202 17 24 cML_z5 rIL_z5 621 40 90 4417206 196838202 = (4848521, 243671926) := by decide +kernel
private theorem hPK_z5_4 : pluckerChunk 154 48 48 22 202 17 24 cML_z5 rIL_z5 621 40 50 4848521 243671926 = (4850961, 244021037) := by decide +kernel
private theorem hPK_z5_5 : pluckerChunk 154 48 48 22 202 17 24 cML_z5 rIL_z5 621 40 10 4850961 244021037 = (4850961, 244021037) := by decide +kernel
private theorem hPK_z5_6 : pluckerChunk 154 48 48 22 202 17 24 cML_z5 rIL_z5 621 10 0 4850961 244021037 = (4850961, 244021037) := by decide +kernel
private theorem hPK_z5 : pluckerUGFast 154 48 48 22 202 17 = (4850961, 244021037) := by
  apply pluckerUGFast_of_chunk hMF_z5 hsB_z5 hML_z5 hRL_z5
  rw [show 48 + 202 = 40 + 210 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_0]
  rw [show 210 = 40 + 170 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_1]
  rw [show 170 = 40 + 130 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_2]
  rw [show 130 = 40 + 90 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_3]
  rw [show 90 = 40 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_4]
  rw [show 50 = 40 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_5]
  exact hPK_z5_6
private def cML_v5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 390, 411, 431, 450, 468, 485, 501, 516, 530, 543, 555, 566, 576, 585, 593, 600, 606, 611, 615, 618, 620]
private def rIL_v5 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553, 584, 616]
private theorem hMF_v5 : cFastB 48 48 22 202 48 48 = 621 := by decide +kernel
private theorem hsB_v5 : Nat.sqrt 621 = 24 := by decide +kernel
private theorem hML_v5 : buildCMid 48 48 22 202 (nmin (154 + 1) 48) 0 = cML_v5 := by decide +kernel
private theorem hRL_v5 : buildRInf 16 621 200 1 = rIL_v5 := by decide +kernel
private theorem hTS_v5 : triStatsFast 154 48 48 22 = (81351, 7207740, 2517143) := by decide +kernel
private theorem hTR_v5_0 : triRankChunk 113 48 48 22 80 75 0 = 621232 := by decide +kernel
private theorem hTR_v5_1 : triRankChunk 113 48 48 22 75 0 621232 = 2680906 := by decide +kernel
private theorem hTR_v5 : triRankFastB 113 154 48 48 22 = 2680906 := by
  apply triRankFastB_of_chunk
  rw [show 154 + 1 = 80 + 75 by decide, triRankChunk_add, Nat.zero_add, hTR_v5_0]
  exact hTR_v5_1
private theorem hPK_v5_0 : pluckerChunk 154 48 48 22 202 16 24 cML_v5 rIL_v5 621 40 210 0 0 = (716751, 14354982) := by decide +kernel
private theorem hPK_v5_1 : pluckerChunk 154 48 48 22 202 16 24 cML_v5 rIL_v5 621 40 170 716751 14354982 = (3042271, 92674130) := by decide +kernel
private theorem hPK_v5_2 : pluckerChunk 154 48 48 22 202 16 24 cML_v5 rIL_v5 621 40 130 3042271 92674130 = (4478411, 195079010) := by decide +kernel
private theorem hPK_v5_3 : pluckerChunk 154 48 48 22 202 16 24 cML_v5 rIL_v5 621 40 90 4478411 195079010 = (4935557, 244286454) := by decide +kernel
private theorem hPK_v5_4 : pluckerChunk 154 48 48 22 202 16 24 cML_v5 rIL_v5 621 40 50 4935557 244286454 = (4939492, 244843409) := by decide +kernel
private theorem hPK_v5_5 : pluckerChunk 154 48 48 22 202 16 24 cML_v5 rIL_v5 621 40 10 4939492 244843409 = (4939492, 244843409) := by decide +kernel
private theorem hPK_v5_6 : pluckerChunk 154 48 48 22 202 16 24 cML_v5 rIL_v5 621 10 0 4939492 244843409 = (4939492, 244843409) := by decide +kernel
private theorem hPK_v5 : pluckerUGFast 154 48 48 22 202 16 = (4939492, 244843409) := by
  apply pluckerUGFast_of_chunk hMF_v5 hsB_v5 hML_v5 hRL_v5
  rw [show 48 + 202 = 40 + 210 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_0]
  rw [show 210 = 40 + 170 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_1]
  rw [show 170 = 40 + 130 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_2]
  rw [show 130 = 40 + 90 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_3]
  rw [show 90 = 40 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_4]
  rw [show 50 = 40 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_5]
  exact hPK_v5_6

theorem proof12stage5 :
    skewCheck cell12.lo cell12.hi 25000 17 ⟨113, 154, 48, 48, 22, 16, 118⟩ = true := by
  change skewCheck 2901 3000 25000 17 ⟨113, 154, 48, 48, 22, 16, 118⟩ = true
  exact skewCheck_of_vals hTS_v5 hTR_v5 hPK_z5 hPK_v5 (by decide +kernel)

private def cML_z6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 390, 410, 430, 450, 469, 487, 504, 520, 535, 549, 562, 574, 585, 595, 604, 612, 619, 625, 630, 634, 637, 639]
private def rIL_z6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454, 486, 519, 552, 586, 620]
private theorem hMF_z6 : cFastB 50 50 19 212 50 50 = 640 := by decide +kernel
private theorem hsB_z6 : Nat.sqrt 640 = 25 := by decide +kernel
private theorem hML_z6 : buildCMid 50 50 19 212 (nmin (162 + 1) 50) 0 = cML_z6 := by decide +kernel
private theorem hRL_z6 : buildRInf 19 640 200 1 = rIL_z6 := by decide +kernel
private theorem hPK_z6_0 : pluckerChunk 162 50 50 19 212 19 25 cML_z6 rIL_z6 640 40 222 0 0 = (746501, 17188680) := by decide +kernel
private theorem hPK_z6_1 : pluckerChunk 162 50 50 19 212 19 25 cML_z6 rIL_z6 640 40 182 746501 17188680 = (3235726, 107400945) := by decide +kernel
private theorem hPK_z6_2 : pluckerChunk 162 50 50 19 212 19 25 cML_z6 rIL_z6 640 40 142 3235726 107400945 = (4842326, 225722545) := by decide +kernel
private theorem hPK_z6_3 : pluckerChunk 162 50 50 19 212 19 25 cML_z6 rIL_z6 640 40 102 4842326 225722545 = (5430146, 290945903) := by decide +kernel
private theorem hPK_z6_4 : pluckerChunk 162 50 50 19 212 19 25 cML_z6 rIL_z6 640 40 62 5430146 290945903 = (5443921, 292935384) := by decide +kernel
private theorem hPK_z6_5 : pluckerChunk 162 50 50 19 212 19 25 cML_z6 rIL_z6 640 40 22 5443921 292935384 = (5443921, 292935384) := by decide +kernel
private theorem hPK_z6_6 : pluckerChunk 162 50 50 19 212 19 25 cML_z6 rIL_z6 640 22 0 5443921 292935384 = (5443921, 292935384) := by decide +kernel
private theorem hPK_z6 : pluckerUGFast 162 50 50 19 212 19 = (5443921, 292935384) := by
  apply pluckerUGFast_of_chunk hMF_z6 hsB_z6 hML_z6 hRL_z6
  rw [show 50 + 212 = 40 + 222 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_0]
  rw [show 222 = 40 + 182 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_1]
  rw [show 182 = 40 + 142 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_2]
  rw [show 142 = 40 + 102 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_3]
  rw [show 102 = 40 + 62 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_4]
  rw [show 62 = 40 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_5]
  exact hPK_z6_6
private def cML_v6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 390, 410, 430, 450, 469, 487, 504, 520, 535, 549, 562, 574, 585, 595, 604, 612, 619, 625, 630, 634, 637, 639]
private def rIL_v6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526, 555, 585, 615]
private theorem hMF_v6 : cFastB 50 50 19 212 50 50 = 640 := by decide +kernel
private theorem hsB_v6 : Nat.sqrt 640 = 25 := by decide +kernel
private theorem hML_v6 : buildCMid 50 50 19 212 (nmin (162 + 1) 50) 0 = cML_v6 := by decide +kernel
private theorem hRL_v6 : buildRInf 14 640 200 1 = rIL_v6 := by decide +kernel
private theorem hTS_v6 : triStatsFast 162 50 50 19 = (88320, 8220000, 2787660) := by decide +kernel
private theorem hTR_v6_0 : triRankChunk 119 50 50 19 80 83 0 = 606334 := by decide +kernel
private theorem hTR_v6_1 : triRankChunk 119 50 50 19 80 3 606334 = 3075219 := by decide +kernel
private theorem hTR_v6_2 : triRankChunk 119 50 50 19 3 0 3075219 = 3076394 := by decide +kernel
private theorem hTR_v6 : triRankFastB 119 162 50 50 19 = 3076394 := by
  apply triRankFastB_of_chunk
  rw [show 162 + 1 = 80 + 83 by decide, triRankChunk_add, Nat.zero_add, hTR_v6_0]
  rw [show 83 = 80 + 3 by decide, triRankChunk_add, Nat.zero_add, hTR_v6_1]
  exact hTR_v6_2
private theorem hPK_v6_0 : pluckerChunk 162 50 50 19 212 14 25 cML_v6 rIL_v6 640 40 222 0 0 = (776251, 13990870) := by decide +kernel
private theorem hPK_v6_1 : pluckerChunk 162 50 50 19 212 14 25 cML_v6 rIL_v6 640 40 182 776251 13990870 = (3400987, 94772425) := by decide +kernel
private theorem hPK_v6_2 : pluckerChunk 162 50 50 19 212 14 25 cML_v6 rIL_v6 640 40 142 3400987 94772425 = (5157187, 213947825) := by decide +kernel
private theorem hPK_v6_3 : pluckerChunk 162 50 50 19 212 14 25 cML_v6 rIL_v6 640 40 102 5157187 213947825 = (5890683, 291500976) := by decide +kernel
private theorem hPK_v6_4 : pluckerChunk 162 50 50 19 212 14 25 cML_v6 rIL_v6 640 40 62 5890683 291500976 = (5933147, 297374708) := by decide +kernel
private theorem hPK_v6_5 : pluckerChunk 162 50 50 19 212 14 25 cML_v6 rIL_v6 640 40 22 5933147 297374708 = (5933147, 297374708) := by decide +kernel
private theorem hPK_v6_6 : pluckerChunk 162 50 50 19 212 14 25 cML_v6 rIL_v6 640 22 0 5933147 297374708 = (5933147, 297374708) := by decide +kernel
private theorem hPK_v6 : pluckerUGFast 162 50 50 19 212 14 = (5933147, 297374708) := by
  apply pluckerUGFast_of_chunk hMF_v6 hsB_v6 hML_v6 hRL_v6
  rw [show 50 + 212 = 40 + 222 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_0]
  rw [show 222 = 40 + 182 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_1]
  rw [show 182 = 40 + 142 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_2]
  rw [show 142 = 40 + 102 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_3]
  rw [show 102 = 40 + 62 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_4]
  rw [show 62 = 40 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_5]
  exact hPK_v6_6

theorem proof12stage6 :
    skewCheck cell12.lo cell12.hi 25000 19 ⟨119, 162, 50, 50, 19, 14, 119⟩ = true := by
  change skewCheck 2901 3000 25000 19 ⟨119, 162, 50, 50, 19, 14, 119⟩ = true
  exact skewCheck_of_vals hTS_v6 hTR_v6 hPK_z6 hPK_v6 (by decide +kernel)

private def cML_z7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 272, 289, 306, 323, 340, 356, 371, 385, 398, 410, 421, 431, 440, 448, 455, 461, 466, 470, 473, 475]
private def rIL_z7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462]
private theorem hMF_z7 : cFastB 43 43 16 185 43 43 = 476 := by decide +kernel
private theorem hsB_z7 : Nat.sqrt 476 = 21 := by decide +kernel
private theorem hML_z7 : buildCMid 43 43 16 185 (nmin (142 + 1) 43) 0 = cML_z7 := by decide +kernel
private theorem hRL_z7 : buildRInf 16 476 200 1 = rIL_z7 := by decide +kernel
private theorem hPK_z7_0 : pluckerChunk 142 43 43 16 185 16 21 cML_z7 rIL_z7 476 40 188 0 0 = (641508, 12884390) := by decide +kernel
private theorem hPK_z7_1 : pluckerChunk 142 43 43 16 185 16 21 cML_z7 rIL_z7 476 40 148 641508 12884390 = (2211353, 71644471) := by decide +kernel
private theorem hPK_z7_2 : pluckerChunk 142 43 43 16 185 16 21 cML_z7 rIL_z7 476 40 108 2211353 71644471 = (3031393, 133900391) := by decide +kernel
private theorem hPK_z7_3 : pluckerChunk 142 43 43 16 185 16 21 cML_z7 rIL_z7 476 40 68 3031393 133900391 = (3167304, 148721428) := by decide +kernel
private theorem hPK_z7_4 : pluckerChunk 142 43 43 16 185 16 21 cML_z7 rIL_z7 476 40 28 3167304 148721428 = (3167304, 148721428) := by decide +kernel
private theorem hPK_z7_5 : pluckerChunk 142 43 43 16 185 16 21 cML_z7 rIL_z7 476 28 0 3167304 148721428 = (3167304, 148721428) := by decide +kernel
private theorem hPK_z7 : pluckerUGFast 142 43 43 16 185 16 = (3167304, 148721428) := by
  apply pluckerUGFast_of_chunk hMF_z7 hsB_z7 hML_z7 hRL_z7
  rw [show 43 + 185 = 40 + 188 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_0]
  rw [show 188 = 40 + 148 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_1]
  rw [show 148 = 40 + 108 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_2]
  rw [show 108 = 40 + 68 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_3]
  rw [show 68 = 40 + 28 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_4]
  exact hPK_z7_5
private def cML_v7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 272, 289, 306, 323, 340, 356, 371, 385, 398, 410, 421, 431, 440, 448, 455, 461, 466, 470, 473, 475]
private def rIL_v7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442, 468]
private theorem hMF_v7 : cFastB 43 43 16 185 43 43 = 476 := by decide +kernel
private theorem hsB_v7 : Nat.sqrt 476 = 21 := by decide +kernel
private theorem hML_v7 : buildCMid 43 43 16 185 (nmin (142 + 1) 43) 0 = cML_v7 := by decide +kernel
private theorem hRL_v7 : buildRInf 12 476 200 1 = rIL_v7 := by decide +kernel
private theorem hTS_v7 : triStatsFast 142 43 43 16 = (57834, 4706688, 1564476) := by decide +kernel
private theorem hTR_v7_0 : triRankChunk 104 43 43 16 80 63 0 = 510692 := by decide +kernel
private theorem hTR_v7_1 : triRankChunk 104 43 43 16 63 0 510692 = 1761621 := by decide +kernel
private theorem hTR_v7 : triRankFastB 104 142 43 43 16 = 1761621 := by
  apply triRankFastB_of_chunk
  rw [show 142 + 1 = 80 + 63 by decide, triRankChunk_add, Nat.zero_add, hTR_v7_0]
  exact hTR_v7_1
private theorem hPK_v7_0 : pluckerChunk 142 43 43 16 185 12 21 cML_v7 rIL_v7 476 40 188 0 0 = (665172, 10697542) := by decide +kernel
private theorem hPK_v7_1 : pluckerChunk 142 43 43 16 185 12 21 cML_v7 rIL_v7 476 40 148 665172 10697542 = (2321310, 65268072) := by decide +kernel
private theorem hPK_v7_2 : pluckerChunk 142 43 43 16 185 12 21 cML_v7 rIL_v7 476 40 108 2321310 65268072 = (3230790, 130190912) := by decide +kernel
private theorem hPK_v7_3 : pluckerChunk 142 43 43 16 185 12 21 cML_v7 rIL_v7 476 40 68 3230790 130190912 = (3425400, 150704784) := by decide +kernel
private theorem hPK_v7_4 : pluckerChunk 142 43 43 16 185 12 21 cML_v7 rIL_v7 476 40 28 3425400 150704784 = (3425400, 150704784) := by decide +kernel
private theorem hPK_v7_5 : pluckerChunk 142 43 43 16 185 12 21 cML_v7 rIL_v7 476 28 0 3425400 150704784 = (3425400, 150704784) := by decide +kernel
private theorem hPK_v7 : pluckerUGFast 142 43 43 16 185 12 = (3425400, 150704784) := by
  apply pluckerUGFast_of_chunk hMF_v7 hsB_v7 hML_v7 hRL_v7
  rw [show 43 + 185 = 40 + 188 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_0]
  rw [show 188 = 40 + 148 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_1]
  rw [show 148 = 40 + 108 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_2]
  rw [show 108 = 40 + 68 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_3]
  rw [show 68 = 40 + 28 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_4]
  exact hPK_v7_5

theorem proof12stage7 :
    skewCheck cell12.lo cell12.hi 25000 16 ⟨104, 142, 43, 43, 16, 12, 116⟩ = true := by
  change skewCheck 2901 3000 25000 16 ⟨104, 142, 43, 43, 16, 12, 116⟩ = true
  exact skewCheck_of_vals hTS_v7 hTR_v7 hPK_z7 hPK_v7 (by decide +kernel)

private def cML_z8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 240, 255, 270, 284, 297, 309, 320, 330, 339, 347, 354, 360, 365, 369, 372, 374]
private def rIL_z8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361]
private theorem hMF_z8 : cFastB 38 38 14 168 38 38 = 375 := by decide +kernel
private theorem hsB_z8 : Nat.sqrt 375 = 19 := by decide +kernel
private theorem hML_z8 : buildCMid 38 38 14 168 (nmin (130 + 1) 38) 0 = cML_z8 := by decide +kernel
private theorem hRL_z8 : buildRInf 14 375 200 1 = rIL_z8 := by decide +kernel
private theorem hPK_z8_0 : pluckerChunk 130 38 38 14 168 14 19 cML_z8 rIL_z8 375 40 166 0 0 = (571551, 10430502) := by decide +kernel
private theorem hPK_z8_1 : pluckerChunk 130 38 38 14 168 14 19 cML_z8 rIL_z8 375 40 126 571551 10430502 = (1638912, 52325605) := by decide +kernel
private theorem hPK_z8_2 : pluckerChunk 130 38 38 14 168 14 19 cML_z8 rIL_z8 375 40 86 1638912 52325605 = (2106388, 88411379) := by decide +kernel
private theorem hPK_z8_3 : pluckerChunk 130 38 38 14 168 14 19 cML_z8 rIL_z8 375 40 46 2106388 88411379 = (2135508, 91571679) := by decide +kernel
private theorem hPK_z8_4 : pluckerChunk 130 38 38 14 168 14 19 cML_z8 rIL_z8 375 40 6 2135508 91571679 = (2135508, 91571679) := by decide +kernel
private theorem hPK_z8_5 : pluckerChunk 130 38 38 14 168 14 19 cML_z8 rIL_z8 375 6 0 2135508 91571679 = (2135508, 91571679) := by decide +kernel
private theorem hPK_z8 : pluckerUGFast 130 38 38 14 168 14 = (2135508, 91571679) := by
  apply pluckerUGFast_of_chunk hMF_z8 hsB_z8 hML_z8 hRL_z8
  rw [show 38 + 168 = 40 + 166 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_0]
  rw [show 166 = 40 + 126 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_1]
  rw [show 126 = 40 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_2]
  rw [show 86 = 40 + 46 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_3]
  rw [show 46 = 40 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_4]
  exact hPK_z8_5
private def cML_v8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 240, 255, 270, 284, 297, 309, 320, 330, 339, 347, 354, 360, 365, 369, 372, 374]
private def rIL_v8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308, 331, 354]
private theorem hMF_v8 : cFastB 38 38 14 168 38 38 = 375 := by decide +kernel
private theorem hsB_v8 : Nat.sqrt 375 = 19 := by decide +kernel
private theorem hML_v8 : buildCMid 38 38 14 168 (nmin (130 + 1) 38) 0 = cML_v8 := by decide +kernel
private theorem hRL_v8 : buildRInf 11 375 200 1 = rIL_v8 := by decide +kernel
private theorem hTS_v8 : triStatsFast 130 38 38 14 = (42000, 3115750, 1002780) := by decide +kernel
private theorem hTR_v8_0 : triRankChunk 95 38 38 14 80 51 0 = 434046 := by decide +kernel
private theorem hTR_v8_1 : triRankChunk 95 38 38 14 51 0 434046 = 1173296 := by decide +kernel
private theorem hTR_v8 : triRankFastB 95 130 38 38 14 = 1173296 := by
  apply triRankFastB_of_chunk
  rw [show 130 + 1 = 80 + 51 by decide, triRankChunk_add, Nat.zero_add, hTR_v8_0]
  exact hTR_v8_1
private theorem hPK_v8_0 : pluckerChunk 130 38 38 14 168 11 19 cML_v8 rIL_v8 375 40 166 0 0 = (589011, 8978152) := by decide +kernel
private theorem hPK_v8_1 : pluckerChunk 130 38 38 14 168 11 19 cML_v8 rIL_v8 375 40 126 589011 8978152 = (1708347, 49101502) := by decide +kernel
private theorem hPK_v8_2 : pluckerChunk 130 38 38 14 168 11 19 cML_v8 rIL_v8 375 40 86 1708347 49101502 = (2228287, 87572541) := by decide +kernel
private theorem hPK_v8_3 : pluckerChunk 130 38 38 14 168 11 19 cML_v8 rIL_v8 375 40 46 2228287 87572541 = (2275300, 92531083) := by decide +kernel
private theorem hPK_v8_4 : pluckerChunk 130 38 38 14 168 11 19 cML_v8 rIL_v8 375 40 6 2275300 92531083 = (2275300, 92531083) := by decide +kernel
private theorem hPK_v8_5 : pluckerChunk 130 38 38 14 168 11 19 cML_v8 rIL_v8 375 6 0 2275300 92531083 = (2275300, 92531083) := by decide +kernel
private theorem hPK_v8 : pluckerUGFast 130 38 38 14 168 11 = (2275300, 92531083) := by
  apply pluckerUGFast_of_chunk hMF_v8 hsB_v8 hML_v8 hRL_v8
  rw [show 38 + 168 = 40 + 166 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_0]
  rw [show 166 = 40 + 126 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_1]
  rw [show 126 = 40 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_2]
  rw [show 86 = 40 + 46 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_3]
  rw [show 46 = 40 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_4]
  exact hPK_v8_5

theorem proof12stage8 :
    skewCheck cell12.lo cell12.hi 25000 14 ⟨95, 130, 38, 38, 14, 11, 119⟩ = true := by
  change skewCheck 2901 3000 25000 14 ⟨95, 130, 38, 38, 14, 11, 119⟩ = true
  exact skewCheck_of_vals hTS_v8 hTR_v8 hPK_z8 hPK_v8 (by decide +kernel)

private def cML_z9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 263, 277, 290, 302, 313, 323, 332, 340, 347, 353, 358, 362, 365, 367]
private def rIL_z9 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342]
private theorem hMF_z9 : cFastB 37 37 15 157 37 37 = 368 := by decide +kernel
private theorem hsB_z9 : Nat.sqrt 368 = 19 := by decide +kernel
private theorem hML_z9 : buildCMid 37 37 15 157 (nmin (120 + 1) 37) 0 = cML_z9 := by decide +kernel
private theorem hRL_z9 : buildRInf 15 368 200 1 = rIL_z9 := by decide +kernel
private theorem hPK_z9_0 : pluckerChunk 120 37 37 15 157 15 19 cML_z9 rIL_z9 368 40 154 0 0 = (509755, 9823080) := by decide +kernel
private theorem hPK_z9_1 : pluckerChunk 120 37 37 15 157 15 19 cML_z9 rIL_z9 368 40 114 509755 9823080 = (1391625, 45686133) := by decide +kernel
private theorem hPK_z9_2 : pluckerChunk 120 37 37 15 157 15 19 cML_z9 rIL_z9 368 40 74 1391625 45686133 = (1687869, 68493766) := by decide +kernel
private theorem hPK_z9_3 : pluckerChunk 120 37 37 15 157 15 19 cML_z9 rIL_z9 368 40 34 1687869 68493766 = (1690029, 68730371) := by decide +kernel
private theorem hPK_z9_4 : pluckerChunk 120 37 37 15 157 15 19 cML_z9 rIL_z9 368 34 0 1690029 68730371 = (1690029, 68730371) := by decide +kernel
private theorem hPK_z9 : pluckerUGFast 120 37 37 15 157 15 = (1690029, 68730371) := by
  apply pluckerUGFast_of_chunk hMF_z9 hsB_z9 hML_z9 hRL_z9
  rw [show 37 + 157 = 40 + 154 by decide, pluckerChunk_add, Nat.zero_add, hPK_z9_0]
  rw [show 154 = 40 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_z9_1]
  rw [show 114 = 40 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_z9_2]
  rw [show 74 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_z9_3]
  exact hPK_z9_4
private def cML_v9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 263, 277, 290, 302, 313, 323, 332, 340, 347, 353, 358, 362, 365, 367]
private def rIL_v9 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276, 297, 319, 341, 364]
private theorem hMF_v9 : cFastB 37 37 15 157 37 37 = 368 := by decide +kernel
private theorem hsB_v9 : Nat.sqrt 368 = 19 := by decide +kernel
private theorem hML_v9 : buildCMid 37 37 15 157 (nmin (120 + 1) 37) 0 = cML_v9 := by decide +kernel
private theorem hRL_v9 : buildRInf 10 368 200 1 = rIL_v9 := by decide +kernel
private theorem hTS_v9 : triStatsFast 120 37 37 15 = (37720, 2600104, 887008) := by decide +kernel
private theorem hTR_v9_0 : triRankChunk 88 37 37 15 80 41 0 = 473307 := by decide +kernel
private theorem hTR_v9_1 : triRankChunk 88 37 37 15 41 0 473307 = 971763 := by decide +kernel
private theorem hTR_v9 : triRankFastB 88 120 37 37 15 = 971763 := by
  apply triRankFastB_of_chunk
  rw [show 120 + 1 = 80 + 41 by decide, triRankChunk_add, Nat.zero_add, hTR_v9_0]
  exact hTR_v9_1
private theorem hPK_v9_0 : pluckerChunk 120 37 37 15 157 10 19 cML_v9 rIL_v9 368 40 154 0 0 = (539060, 7678160) := by decide +kernel
private theorem hPK_v9_1 : pluckerChunk 120 37 37 15 157 10 19 cML_v9 rIL_v9 368 40 114 539060 7678160 = (1506282, 41532372) := by decide +kernel
private theorem hPK_v9_2 : pluckerChunk 120 37 37 15 157 10 19 cML_v9 rIL_v9 368 40 74 1506282 41532372 = (1885987, 68923189) := by decide +kernel
private theorem hPK_v9_3 : pluckerChunk 120 37 37 15 157 10 19 cML_v9 rIL_v9 368 40 34 1885987 68923189 = (1898311, 70194525) := by decide +kernel
private theorem hPK_v9_4 : pluckerChunk 120 37 37 15 157 10 19 cML_v9 rIL_v9 368 34 0 1898311 70194525 = (1898311, 70194525) := by decide +kernel
private theorem hPK_v9 : pluckerUGFast 120 37 37 15 157 10 = (1898311, 70194525) := by
  apply pluckerUGFast_of_chunk hMF_v9 hsB_v9 hML_v9 hRL_v9
  rw [show 37 + 157 = 40 + 154 by decide, pluckerChunk_add, Nat.zero_add, hPK_v9_0]
  rw [show 154 = 40 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_v9_1]
  rw [show 114 = 40 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_v9_2]
  rw [show 74 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_v9_3]
  exact hPK_v9_4

theorem proof12stage9 :
    skewCheck cell12.lo cell12.hi 25000 15 ⟨88, 120, 37, 37, 15, 10, 120⟩ = true := by
  change skewCheck 2901 3000 25000 15 ⟨88, 120, 37, 37, 15, 10, 120⟩ = true
  exact skewCheck_of_vals hTS_v9 hTR_v9 hPK_z9 hPK_v9 (by decide +kernel)


end Koala7039
