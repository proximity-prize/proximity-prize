import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks
def cell16 : WindowCert :=
  { lo := 3281, hi := 3349
    ones := ![
    ⟨191, 260, 84, 84, 39, 2, 106847⟩,
    ⟨191, 260, 84, 84, 39, 2, 106847⟩,
    ⟨191, 260, 84, 84, 39, 2, 106847⟩,
    ⟨191, 260, 84, 84, 39, 2, 106847⟩,
    ⟨191, 260, 84, 84, 39, 2, 106847⟩,
    ⟨191, 260, 84, 84, 39, 2, 106847⟩,
    ⟨286, 389, 125, 125, 59, 7, 171287⟩,
    ⟨303, 412, 134, 134, 62, 8, 131815⟩,
    ⟨303, 412, 134, 134, 62, 8, 131815⟩,
    ⟨315, 428, 140, 140, 66, 4, 1993⟩]
    h0 := ⟨64, 86, 30, 29, 13, 1, 61⟩
    h1 := ⟨64, 86, 30, 29, 13, 1, 61⟩
    mI := 0
    skI := ⟨64, 202, 69, 69, 32, 188, 1⟩
    mT := 0
    skT := ⟨64, 202, 69, 69, 32, 188, 1⟩
    mU := 0
    skU := ⟨64, 202, 69, 69, 32, 188, 1⟩
  }

private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 860, 900, 940, 980, 1020, 1060, 1099, 1137, 1174, 1210, 1245, 1279, 1312, 1344, 1375, 1405, 1434, 1462, 1489, 1515, 1540, 1564, 1587, 1609, 1630, 1650, 1669, 1687, 1704, 1720, 1735, 1749, 1762, 1774, 1785, 1795, 1804, 1812, 1819, 1825, 1830, 1834, 1837, 1839]
private def rIL_o4 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891, 921, 952, 983, 1015, 1047, 1080, 1113, 1147, 1181, 1216, 1251, 1287, 1323, 1360, 1397, 1435, 1473, 1512, 1551, 1591, 1631, 1672, 1713, 1755, 1797]
private theorem hMF_o4 : cFastB 84 84 39 344 84 84 = 1840 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1840 = 42 := by decide +kernel
private theorem hML_o4 : buildCMid 84 84 39 344 (nmin (260 + 1) 84) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 2 1840 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 260 84 84 39 = (402960, 60562220, 21878020) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 191 84 84 39 80 181 0 = 1083053 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 191 84 84 39 80 101 1083053 = 8949915 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 191 84 84 39 80 21 8949915 = 21950159 := by decide +kernel
private theorem hTR_o4_3 : triRankChunk 191 84 84 39 21 0 21950159 = 22261855 := by decide +kernel
private theorem hTR_o4 : triRankFastB 191 260 84 84 39 = 22261855 := by
  apply triRankFastB_of_chunk
  rw [show 260 + 1 = 80 + 181 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 181 = 80 + 101 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  rw [show 101 = 80 + 21 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_2]
  exact hTR_o4_3
private theorem hPK_o4_0 : pluckerChunk 260 84 84 39 344 2 42 cML_o4 rIL_o4 1840 40 388 0 0 = (1430751, 8585148) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 260 84 84 39 344 2 42 cML_o4 rIL_o4 1840 40 348 1430751 8585148 = (10018391, 94333178) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 260 84 84 39 344 2 42 cML_o4 rIL_o4 1840 40 308 10018391 94333178 = (24589664, 387651830) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 260 84 84 39 344 2 42 cML_o4 rIL_o4 1840 40 268 24589664 387651830 = (37071218, 994150322) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 260 84 84 39 344 2 42 cML_o4 rIL_o4 1840 40 228 37071218 994150322 = (46683177, 1830777271) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 260 84 84 39 344 2 42 cML_o4 rIL_o4 1840 40 188 46683177 1830777271 = (53351137, 2673864911) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 260 84 84 39 344 2 42 cML_o4 rIL_o4 1840 40 148 53351137 2673864911 = (57083753, 3289518677) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 260 84 84 39 344 2 42 cML_o4 rIL_o4 1840 40 108 57083753 3289518677 = (58256723, 3525721176) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 260 84 84 39 344 2 42 cML_o4 rIL_o4 1840 40 68 58256723 3525721176 = (58303058, 3536637566) := by decide +kernel
private theorem hPK_o4_9 : pluckerChunk 260 84 84 39 344 2 42 cML_o4 rIL_o4 1840 40 28 58303058 3536637566 = (58303058, 3536637566) := by decide +kernel
private theorem hPK_o4_10 : pluckerChunk 260 84 84 39 344 2 42 cML_o4 rIL_o4 1840 28 0 58303058 3536637566 = (58303058, 3536637566) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 260 84 84 39 344 2 = (58303058, 3536637566) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 84 + 344 = 40 + 388 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 388 = 40 + 348 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 348 = 40 + 308 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 308 = 40 + 268 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 268 = 40 + 228 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 228 = 40 + 188 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 188 = 40 + 148 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 148 = 40 + 108 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  rw [show 108 = 40 + 68 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_8]
  rw [show 68 = 40 + 28 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_9]
  exact hPK_o4_10
private theorem row_o4_ok : rowCheck cell16.lo cell16.hi 1 (cell16.ones 4) = true := by
  change rowCheck 3281 3349 1 ⟨191, 260, 84, 84, 39, 2, 106847⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1890, 1950, 2010, 2070, 2130, 2190, 2250, 2309, 2367, 2424, 2480, 2535, 2589, 2642, 2694, 2745, 2795, 2844, 2892, 2939, 2985, 3030, 3074, 3117, 3159, 3200, 3240, 3279, 3317, 3354, 3390, 3425, 3459, 3492, 3524, 3555, 3585, 3614, 3642, 3669, 3695, 3720, 3744, 3767, 3789, 3810, 3830, 3849, 3867, 3884, 3900, 3915, 3929, 3942, 3954, 3965, 3975, 3984, 3992, 3999, 4005, 4010, 4014, 4017, 4019]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852, 1896, 1941, 1986, 2032, 2078, 2125, 2172, 2220, 2268, 2317, 2366, 2416, 2466, 2517, 2568, 2620, 2672, 2725, 2778, 2832, 2886, 2941, 2996, 3052, 3108, 3165, 3222, 3280, 3338, 3397, 3456, 3516, 3576, 3637, 3698, 3760, 3822, 3885, 3948, 4012]
private theorem hMF_o6 : cFastB 125 125 59 514 125 125 = 4020 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 4020 = 63 := by decide +kernel
private theorem hML_o6 : buildCMid 125 125 59 514 (nmin (389 + 1) 125) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 7 4020 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 389 125 125 59 = (1316550, 295856590, 106626730) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 286 125 125 59 50 340 0 = 400328 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 286 125 125 59 50 290 400328 = 3035525 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 286 125 125 59 50 240 3035525 = 10510514 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 286 125 125 59 50 190 10510514 = 25450919 := by decide +kernel
private theorem hTR_o6_4 : triRankChunk 286 125 125 59 50 140 25450919 = 49884354 := by decide +kernel
private theorem hTR_o6_5 : triRankChunk 286 125 125 59 50 90 49884354 = 82898979 := by decide +kernel
private theorem hTR_o6_6 : triRankChunk 286 125 125 59 50 40 82898979 = 106006074 := by decide +kernel
private theorem hTR_o6_7 : triRankChunk 286 125 125 59 40 0 106006074 = 108953564 := by decide +kernel
private theorem hTR_o6 : triRankFastB 286 389 125 125 59 = 108953564 := by
  apply triRankFastB_of_chunk
  rw [show 389 + 1 = 50 + 340 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 340 = 50 + 290 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 290 = 50 + 240 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  rw [show 240 = 50 + 190 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_3]
  rw [show 190 = 50 + 140 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_4]
  rw [show 140 = 50 + 90 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_5]
  rw [show 90 = 50 + 40 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_6]
  exact hTR_o6_7
private theorem hPK_o6_0 : pluckerChunk 389 125 125 59 514 7 63 cML_o6 rIL_o6 4020 28 611 0 0 = (789855, 7888841) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 389 125 125 59 514 7 63 cML_o6 rIL_o6 4020 28 583 789855 7888841 = (5654855, 69770461) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 389 125 125 59 514 7 63 cML_o6 rIL_o6 4020 28 555 5654855 69770461 = (17928960, 263827153) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 389 125 125 59 514 7 63 cML_o6 rIL_o6 4020 28 527 17928960 263827153 = (40382695, 691194119) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 389 125 125 59 514 7 63 cML_o6 rIL_o6 4020 28 499 40382695 691194119 = (73134981, 1467930793) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 389 125 125 59 514 7 63 cML_o6 rIL_o6 4020 28 471 73134981 1467930793 = (105777125, 2699496417) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 389 125 125 59 514 7 63 cML_o6 rIL_o6 4020 28 443 105777125 2699496417 = (136061638, 4463972404) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 389 125 125 59 514 7 63 cML_o6 rIL_o6 4020 28 415 136061638 4463972404 = (163478676, 6751339008) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 389 125 125 59 514 7 63 cML_o6 rIL_o6 4020 28 387 163478676 6751339008 = (187785204, 9447509440) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 389 125 125 59 514 7 63 cML_o6 rIL_o6 4020 28 359 187785204 9447509440 = (208940156, 12384411492) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 389 125 125 59 514 7 63 cML_o6 rIL_o6 4020 28 331 208940156 12384411492 = (226943428, 15385568616) := by decide +kernel
private theorem hPK_o6_11 : pluckerChunk 389 125 125 59 514 7 63 cML_o6 rIL_o6 4020 28 303 226943428 15385568616 = (241795020, 18274486732) := by decide +kernel
private theorem hPK_o6_12 : pluckerChunk 389 125 125 59 514 7 63 cML_o6 rIL_o6 4020 28 275 241795020 18274486732 = (253494932, 20874671760) := by decide +kernel
private theorem hPK_o6_13 : pluckerChunk 389 125 125 59 514 7 63 cML_o6 rIL_o6 4020 28 247 253494932 20874671760 = (262043788, 23009795604) := by decide +kernel
private theorem hPK_o6_14 : pluckerChunk 389 125 125 59 514 7 63 cML_o6 rIL_o6 4020 28 219 262043788 23009795604 = (267534077, 24530349170) := by decide +kernel
private theorem hPK_o6_15 : pluckerChunk 389 125 125 59 514 7 63 cML_o6 rIL_o6 4020 28 191 267534077 24530349170 = (270382874, 25396936752) := by decide +kernel
private theorem hPK_o6_16 : pluckerChunk 389 125 125 59 514 7 63 cML_o6 rIL_o6 4020 28 163 270382874 25396936752 = (271325571, 25710360788) := by decide +kernel
private theorem hPK_o6_17 : pluckerChunk 389 125 125 59 514 7 63 cML_o6 rIL_o6 4020 28 135 271325571 25710360788 = (271397366, 25736294929) := by decide +kernel
private theorem hPK_o6_18 : pluckerChunk 389 125 125 59 514 7 63 cML_o6 rIL_o6 4020 28 107 271397366 25736294929 = (271397366, 25736294929) := by decide +kernel
private theorem hPK_o6_19 : pluckerChunk 389 125 125 59 514 7 63 cML_o6 rIL_o6 4020 28 79 271397366 25736294929 = (271397366, 25736294929) := by decide +kernel
private theorem hPK_o6_20 : pluckerChunk 389 125 125 59 514 7 63 cML_o6 rIL_o6 4020 28 51 271397366 25736294929 = (271397366, 25736294929) := by decide +kernel
private theorem hPK_o6_21 : pluckerChunk 389 125 125 59 514 7 63 cML_o6 rIL_o6 4020 28 23 271397366 25736294929 = (271397366, 25736294929) := by decide +kernel
private theorem hPK_o6_22 : pluckerChunk 389 125 125 59 514 7 63 cML_o6 rIL_o6 4020 23 0 271397366 25736294929 = (271397366, 25736294929) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 389 125 125 59 514 7 = (271397366, 25736294929) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 125 + 514 = 28 + 611 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 611 = 28 + 583 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 583 = 28 + 555 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 555 = 28 + 527 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 527 = 28 + 499 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 499 = 28 + 471 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 471 = 28 + 443 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 443 = 28 + 415 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 415 = 28 + 387 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 387 = 28 + 359 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  rw [show 359 = 28 + 331 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_10]
  rw [show 331 = 28 + 303 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_11]
  rw [show 303 = 28 + 275 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_12]
  rw [show 275 = 28 + 247 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_13]
  rw [show 247 = 28 + 219 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_14]
  rw [show 219 = 28 + 191 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_15]
  rw [show 191 = 28 + 163 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_16]
  rw [show 163 = 28 + 135 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_17]
  rw [show 135 = 28 + 107 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_18]
  rw [show 107 = 28 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_19]
  rw [show 79 = 28 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_20]
  rw [show 51 = 28 + 23 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_21]
  exact hPK_o6_22
private theorem row_o6_ok : rowCheck cell16.lo cell16.hi 1 (cell16.ones 6) = true := by
  change rowCheck 3281 3349 1 ⟨286, 389, 125, 125, 59, 7, 171287⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2079, 2142, 2205, 2268, 2331, 2394, 2457, 2520, 2583, 2646, 2708, 2769, 2829, 2888, 2946, 3003, 3059, 3114, 3168, 3221, 3273, 3324, 3374, 3423, 3471, 3518, 3564, 3609, 3653, 3696, 3738, 3779, 3819, 3858, 3896, 3933, 3969, 4004, 4038, 4071, 4103, 4134, 4164, 4193, 4221, 4248, 4274, 4299, 4323, 4346, 4368, 4389, 4409, 4428, 4446, 4463, 4479, 4494, 4508, 4521, 4533, 4544, 4554, 4563, 4571, 4578, 4584, 4589, 4593, 4596, 4598]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101, 2148, 2196, 2244, 2293, 2342, 2392, 2442, 2493, 2544, 2596, 2648, 2701, 2754, 2808, 2862, 2917, 2972, 3028, 3084, 3141, 3198, 3256, 3314, 3373, 3432, 3492, 3552, 3613, 3674, 3736, 3798, 3861, 3924, 3988, 4052, 4117, 4182, 4248, 4314, 4381, 4448, 4516, 4584]
private theorem hMF_o7 : cFastB 134 134 62 546 134 134 = 4599 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 4599 = 67 := by decide +kernel
private theorem hML_o7 : buildCMid 134 134 62 546 (nmin (412 + 1) 134) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 8 4599 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 412 134 134 62 = (1591254, 379323987, 137964456) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 303 134 134 62 50 363 0 = 468028 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 303 134 134 62 50 313 468028 = 3366820 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 303 134 134 62 50 263 3366820 = 11476034 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 303 134 134 62 50 213 11476034 = 27621219 := by decide +kernel
private theorem hTR_o7_4 : triRankChunk 303 134 134 62 50 163 27621219 = 54239784 := by decide +kernel
private theorem hTR_o7_5 : triRankChunk 303 134 134 62 50 113 54239784 = 91968874 := by decide +kernel
private theorem hTR_o7_6 : triRankChunk 303 134 134 62 50 63 91968874 = 128040714 := by decide +kernel
private theorem hTR_o7_7 : triRankChunk 303 134 134 62 50 13 128040714 = 139110864 := by decide +kernel
private theorem hTR_o7_8 : triRankChunk 303 134 134 62 13 0 139110864 = 139244634 := by decide +kernel
private theorem hTR_o7 : triRankFastB 303 412 134 134 62 = 139244634 := by
  apply triRankFastB_of_chunk
  rw [show 412 + 1 = 50 + 363 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 363 = 50 + 313 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 313 = 50 + 263 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  rw [show 263 = 50 + 213 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_3]
  rw [show 213 = 50 + 163 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_4]
  rw [show 163 = 50 + 113 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_5]
  rw [show 113 = 50 + 63 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_6]
  rw [show 63 = 50 + 13 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_7]
  exact hTR_o7_8
private theorem hPK_o7_0 : pluckerChunk 412 134 134 62 546 8 67 cML_o7 rIL_o7 4599 28 652 0 0 = (836825, 9194376) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 412 134 134 62 546 8 67 cML_o7 rIL_o7 4599 28 624 836825 9194376 = (6003203, 80059110) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 412 134 134 62 546 8 67 cML_o7 rIL_o7 4599 28 596 6003203 80059110 = (19074566, 299664311) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 412 134 134 62 546 8 67 cML_o7 rIL_o7 4599 28 568 19074566 299664311 = (43062911, 779723308) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 412 134 134 62 546 8 67 cML_o7 rIL_o7 4599 28 540 43062911 779723308 = (80019740, 1650315576) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 412 134 134 62 546 8 67 cML_o7 rIL_o7 4599 28 512 80019740 1650315576 = (120183776, 3036092411) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 412 134 134 62 546 8 67 cML_o7 rIL_o7 4599 28 484 120183776 3036092411 = (157906379, 5038168547) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 412 134 134 62 546 8 67 cML_o7 rIL_o7 4599 28 456 157906379 5038168547 = (192560042, 7690526096) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 412 134 134 62 546 8 67 cML_o7 rIL_o7 4599 28 428 192560042 7690526096 = (223752949, 10909593021) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 412 134 134 62 546 8 67 cML_o7 rIL_o7 4599 28 400 223752949 10909593021 = (251348279, 14525840243) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 412 134 134 62 546 8 67 cML_o7 rIL_o7 4599 28 372 251348279 14525840243 = (275337993, 18338925561) := by decide +kernel
private theorem hPK_o7_11 : pluckerChunk 412 134 134 62 546 8 67 cML_o7 rIL_o7 4599 28 344 275337993 18338925561 = (295722091, 22146934479) := by decide +kernel
private theorem hPK_o7_12 : pluckerChunk 412 134 134 62 546 8 67 cML_o7 rIL_o7 4599 28 316 295722091 22146934479 = (312500573, 25747952501) := by decide +kernel
private theorem hPK_o7_13 : pluckerChunk 412 134 134 62 546 8 67 cML_o7 rIL_o7 4599 28 288 312500573 25747952501 = (325673439, 28940065131) := by decide +kernel
private theorem hPK_o7_14 : pluckerChunk 412 134 134 62 546 8 67 cML_o7 rIL_o7 4599 28 260 325673439 28940065131 = (335244659, 31522493041) := by decide +kernel
private theorem hPK_o7_15 : pluckerChunk 412 134 134 62 546 8 67 cML_o7 rIL_o7 4599 28 232 335244659 31522493041 = (341370534, 33342155852) := by decide +kernel
private theorem hPK_o7_16 : pluckerChunk 412 134 134 62 546 8 67 cML_o7 rIL_o7 4599 28 204 341370534 33342155852 = (344560917, 34377372668) := by decide +kernel
private theorem hPK_o7_17 : pluckerChunk 412 134 134 62 546 8 67 cML_o7 rIL_o7 4599 28 176 344560917 34377372668 = (345639008, 34758111145) := by decide +kernel
private theorem hPK_o7_18 : pluckerChunk 412 134 134 62 546 8 67 cML_o7 rIL_o7 4599 28 148 345639008 34758111145 = (345729913, 34792873781) := by decide +kernel
private theorem hPK_o7_19 : pluckerChunk 412 134 134 62 546 8 67 cML_o7 rIL_o7 4599 28 120 345729913 34792873781 = (345729913, 34792873781) := by decide +kernel
private theorem hPK_o7_20 : pluckerChunk 412 134 134 62 546 8 67 cML_o7 rIL_o7 4599 28 92 345729913 34792873781 = (345729913, 34792873781) := by decide +kernel
private theorem hPK_o7_21 : pluckerChunk 412 134 134 62 546 8 67 cML_o7 rIL_o7 4599 28 64 345729913 34792873781 = (345729913, 34792873781) := by decide +kernel
private theorem hPK_o7_22 : pluckerChunk 412 134 134 62 546 8 67 cML_o7 rIL_o7 4599 28 36 345729913 34792873781 = (345729913, 34792873781) := by decide +kernel
private theorem hPK_o7_23 : pluckerChunk 412 134 134 62 546 8 67 cML_o7 rIL_o7 4599 28 8 345729913 34792873781 = (345729913, 34792873781) := by decide +kernel
private theorem hPK_o7_24 : pluckerChunk 412 134 134 62 546 8 67 cML_o7 rIL_o7 4599 8 0 345729913 34792873781 = (345729913, 34792873781) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 412 134 134 62 546 8 = (345729913, 34792873781) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 134 + 546 = 28 + 652 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 652 = 28 + 624 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 624 = 28 + 596 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 596 = 28 + 568 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 568 = 28 + 540 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 540 = 28 + 512 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 512 = 28 + 484 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 484 = 28 + 456 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 456 = 28 + 428 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 428 = 28 + 400 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  rw [show 400 = 28 + 372 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_10]
  rw [show 372 = 28 + 344 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_11]
  rw [show 344 = 28 + 316 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_12]
  rw [show 316 = 28 + 288 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_13]
  rw [show 288 = 28 + 260 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_14]
  rw [show 260 = 28 + 232 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_15]
  rw [show 232 = 28 + 204 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_16]
  rw [show 204 = 28 + 176 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_17]
  rw [show 176 = 28 + 148 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_18]
  rw [show 148 = 28 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_19]
  rw [show 120 = 28 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_20]
  rw [show 92 = 28 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_21]
  rw [show 64 = 28 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_22]
  rw [show 36 = 28 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_23]
  exact hPK_o7_24
private theorem row_o7_ok : rowCheck cell16.lo cell16.hi 1 (cell16.ones 7) = true := by
  change rowCheck 3281 3349 1 ⟨303, 412, 134, 134, 62, 8, 131815⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2079, 2142, 2205, 2268, 2331, 2394, 2457, 2520, 2583, 2646, 2708, 2769, 2829, 2888, 2946, 3003, 3059, 3114, 3168, 3221, 3273, 3324, 3374, 3423, 3471, 3518, 3564, 3609, 3653, 3696, 3738, 3779, 3819, 3858, 3896, 3933, 3969, 4004, 4038, 4071, 4103, 4134, 4164, 4193, 4221, 4248, 4274, 4299, 4323, 4346, 4368, 4389, 4409, 4428, 4446, 4463, 4479, 4494, 4508, 4521, 4533, 4544, 4554, 4563, 4571, 4578, 4584, 4589, 4593, 4596, 4598]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101, 2148, 2196, 2244, 2293, 2342, 2392, 2442, 2493, 2544, 2596, 2648, 2701, 2754, 2808, 2862, 2917, 2972, 3028, 3084, 3141, 3198, 3256, 3314, 3373, 3432, 3492, 3552, 3613, 3674, 3736, 3798, 3861, 3924, 3988, 4052, 4117, 4182, 4248, 4314, 4381, 4448, 4516, 4584]
private theorem hMF_o8 : cFastB 134 134 62 546 134 134 = 4599 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 4599 = 67 := by decide +kernel
private theorem hML_o8 : buildCMid 134 134 62 546 (nmin (412 + 1) 134) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 4599 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 412 134 134 62 = (1591254, 379323987, 137964456) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 303 134 134 62 50 363 0 = 468028 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 303 134 134 62 50 313 468028 = 3366820 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 303 134 134 62 50 263 3366820 = 11476034 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 303 134 134 62 50 213 11476034 = 27621219 := by decide +kernel
private theorem hTR_o8_4 : triRankChunk 303 134 134 62 50 163 27621219 = 54239784 := by decide +kernel
private theorem hTR_o8_5 : triRankChunk 303 134 134 62 50 113 54239784 = 91968874 := by decide +kernel
private theorem hTR_o8_6 : triRankChunk 303 134 134 62 50 63 91968874 = 128040714 := by decide +kernel
private theorem hTR_o8_7 : triRankChunk 303 134 134 62 50 13 128040714 = 139110864 := by decide +kernel
private theorem hTR_o8_8 : triRankChunk 303 134 134 62 13 0 139110864 = 139244634 := by decide +kernel
private theorem hTR_o8 : triRankFastB 303 412 134 134 62 = 139244634 := by
  apply triRankFastB_of_chunk
  rw [show 412 + 1 = 50 + 363 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 363 = 50 + 313 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 313 = 50 + 263 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  rw [show 263 = 50 + 213 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_3]
  rw [show 213 = 50 + 163 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_4]
  rw [show 163 = 50 + 113 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_5]
  rw [show 113 = 50 + 63 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_6]
  rw [show 63 = 50 + 13 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_7]
  exact hTR_o8_8
private theorem hPK_o8_0 : pluckerChunk 412 134 134 62 546 8 67 cML_o8 rIL_o8 4599 28 652 0 0 = (836825, 9194376) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 412 134 134 62 546 8 67 cML_o8 rIL_o8 4599 28 624 836825 9194376 = (6003203, 80059110) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 412 134 134 62 546 8 67 cML_o8 rIL_o8 4599 28 596 6003203 80059110 = (19074566, 299664311) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 412 134 134 62 546 8 67 cML_o8 rIL_o8 4599 28 568 19074566 299664311 = (43062911, 779723308) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 412 134 134 62 546 8 67 cML_o8 rIL_o8 4599 28 540 43062911 779723308 = (80019740, 1650315576) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 412 134 134 62 546 8 67 cML_o8 rIL_o8 4599 28 512 80019740 1650315576 = (120183776, 3036092411) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 412 134 134 62 546 8 67 cML_o8 rIL_o8 4599 28 484 120183776 3036092411 = (157906379, 5038168547) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 412 134 134 62 546 8 67 cML_o8 rIL_o8 4599 28 456 157906379 5038168547 = (192560042, 7690526096) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 412 134 134 62 546 8 67 cML_o8 rIL_o8 4599 28 428 192560042 7690526096 = (223752949, 10909593021) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 412 134 134 62 546 8 67 cML_o8 rIL_o8 4599 28 400 223752949 10909593021 = (251348279, 14525840243) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 412 134 134 62 546 8 67 cML_o8 rIL_o8 4599 28 372 251348279 14525840243 = (275337993, 18338925561) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 412 134 134 62 546 8 67 cML_o8 rIL_o8 4599 28 344 275337993 18338925561 = (295722091, 22146934479) := by decide +kernel
private theorem hPK_o8_12 : pluckerChunk 412 134 134 62 546 8 67 cML_o8 rIL_o8 4599 28 316 295722091 22146934479 = (312500573, 25747952501) := by decide +kernel
private theorem hPK_o8_13 : pluckerChunk 412 134 134 62 546 8 67 cML_o8 rIL_o8 4599 28 288 312500573 25747952501 = (325673439, 28940065131) := by decide +kernel
private theorem hPK_o8_14 : pluckerChunk 412 134 134 62 546 8 67 cML_o8 rIL_o8 4599 28 260 325673439 28940065131 = (335244659, 31522493041) := by decide +kernel
private theorem hPK_o8_15 : pluckerChunk 412 134 134 62 546 8 67 cML_o8 rIL_o8 4599 28 232 335244659 31522493041 = (341370534, 33342155852) := by decide +kernel
private theorem hPK_o8_16 : pluckerChunk 412 134 134 62 546 8 67 cML_o8 rIL_o8 4599 28 204 341370534 33342155852 = (344560917, 34377372668) := by decide +kernel
private theorem hPK_o8_17 : pluckerChunk 412 134 134 62 546 8 67 cML_o8 rIL_o8 4599 28 176 344560917 34377372668 = (345639008, 34758111145) := by decide +kernel
private theorem hPK_o8_18 : pluckerChunk 412 134 134 62 546 8 67 cML_o8 rIL_o8 4599 28 148 345639008 34758111145 = (345729913, 34792873781) := by decide +kernel
private theorem hPK_o8_19 : pluckerChunk 412 134 134 62 546 8 67 cML_o8 rIL_o8 4599 28 120 345729913 34792873781 = (345729913, 34792873781) := by decide +kernel
private theorem hPK_o8_20 : pluckerChunk 412 134 134 62 546 8 67 cML_o8 rIL_o8 4599 28 92 345729913 34792873781 = (345729913, 34792873781) := by decide +kernel
private theorem hPK_o8_21 : pluckerChunk 412 134 134 62 546 8 67 cML_o8 rIL_o8 4599 28 64 345729913 34792873781 = (345729913, 34792873781) := by decide +kernel
private theorem hPK_o8_22 : pluckerChunk 412 134 134 62 546 8 67 cML_o8 rIL_o8 4599 28 36 345729913 34792873781 = (345729913, 34792873781) := by decide +kernel
private theorem hPK_o8_23 : pluckerChunk 412 134 134 62 546 8 67 cML_o8 rIL_o8 4599 28 8 345729913 34792873781 = (345729913, 34792873781) := by decide +kernel
private theorem hPK_o8_24 : pluckerChunk 412 134 134 62 546 8 67 cML_o8 rIL_o8 4599 8 0 345729913 34792873781 = (345729913, 34792873781) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 412 134 134 62 546 8 = (345729913, 34792873781) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 134 + 546 = 28 + 652 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 652 = 28 + 624 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 624 = 28 + 596 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 596 = 28 + 568 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 568 = 28 + 540 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 540 = 28 + 512 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 512 = 28 + 484 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 484 = 28 + 456 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 456 = 28 + 428 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 428 = 28 + 400 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 400 = 28 + 372 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  rw [show 372 = 28 + 344 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_11]
  rw [show 344 = 28 + 316 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_12]
  rw [show 316 = 28 + 288 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_13]
  rw [show 288 = 28 + 260 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_14]
  rw [show 260 = 28 + 232 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_15]
  rw [show 232 = 28 + 204 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_16]
  rw [show 204 = 28 + 176 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_17]
  rw [show 176 = 28 + 148 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_18]
  rw [show 148 = 28 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_19]
  rw [show 120 = 28 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_20]
  rw [show 92 = 28 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_21]
  rw [show 64 = 28 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_22]
  rw [show 36 = 28 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_23]
  exact hPK_o8_24
private theorem row_o8_ok : rowCheck cell16.lo cell16.hi 1 (cell16.ones 8) = true := by
  change rowCheck 3281 3349 1 ⟨303, 412, 134, 134, 62, 8, 131815⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2080, 2145, 2211, 2278, 2345, 2412, 2479, 2546, 2613, 2680, 2747, 2814, 2880, 2945, 3009, 3072, 3134, 3195, 3255, 3314, 3372, 3429, 3485, 3540, 3594, 3647, 3699, 3750, 3800, 3849, 3897, 3944, 3990, 4035, 4079, 4122, 4164, 4205, 4245, 4284, 4322, 4359, 4395, 4430, 4464, 4497, 4529, 4560, 4590, 4619, 4647, 4674, 4700, 4725, 4749, 4772, 4794, 4815, 4835, 4854, 4872, 4889, 4905, 4920, 4934, 4947, 4959, 4970, 4980, 4989, 4997, 5004, 5010, 5015, 5019, 5022, 5024]
private def rIL_o9 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266, 1302, 1339, 1376, 1414, 1452, 1491, 1530, 1570, 1610, 1651, 1692, 1734, 1776, 1819, 1862, 1906, 1950, 1995, 2040, 2086, 2132, 2179, 2226, 2274, 2322, 2371, 2420, 2470, 2520, 2571, 2622, 2674, 2726, 2779, 2832, 2886, 2940, 2995, 3050, 3106, 3162, 3219, 3276, 3334, 3392, 3451, 3510, 3570, 3630, 3691, 3752, 3814, 3876, 3939, 4002, 4066, 4130, 4195, 4260, 4326, 4392, 4459, 4526, 4594, 4662, 4731, 4800, 4870, 4940, 5011]
private theorem hMF_o9 : cFastB 140 140 66 568 140 140 = 5025 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 5025 = 70 := by decide +kernel
private theorem hML_o9 : buildCMid 140 140 66 568 (nmin (428 + 1) 140) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 4 5025 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 428 140 140 66 = (1803975, 447072575, 163583381) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 315 140 140 66 50 379 0 = 517586 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 315 140 140 66 50 329 517586 = 3612674 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 315 140 140 66 50 279 3612674 = 12190263 := by decide +kernel
private theorem hTR_o9_3 : triRankChunk 315 140 140 66 50 229 12190263 = 29206550 := by decide +kernel
private theorem hTR_o9_4 : triRankChunk 315 140 140 66 50 179 29206550 = 57352414 := by decide +kernel
private theorem hTR_o9_5 : triRankChunk 315 140 140 66 50 129 57352414 = 97876818 := by decide +kernel
private theorem hTR_o9_6 : triRankChunk 315 140 140 66 50 79 97876818 = 142292543 := by decide +kernel
private theorem hTR_o9_7 : triRankChunk 315 140 140 66 50 29 142292543 = 162763569 := by decide +kernel
private theorem hTR_o9_8 : triRankChunk 315 140 140 66 29 0 162763569 = 164085099 := by decide +kernel
private theorem hTR_o9 : triRankFastB 315 428 140 140 66 = 164085099 := by
  apply triRankFastB_of_chunk
  rw [show 428 + 1 = 50 + 379 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 379 = 50 + 329 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  rw [show 329 = 50 + 279 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_2]
  rw [show 279 = 50 + 229 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_3]
  rw [show 229 = 50 + 179 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_4]
  rw [show 179 = 50 + 129 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_5]
  rw [show 129 = 50 + 79 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_6]
  rw [show 79 = 50 + 29 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_7]
  exact hTR_o9_8
private theorem hPK_o9_0 : pluckerChunk 428 140 140 66 568 4 70 cML_o9 rIL_o9 5025 28 680 0 0 = (879525, 6145076) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 428 140 140 66 568 4 70 cML_o9 rIL_o9 5025 28 652 879525 6145076 = (6319883, 58992118) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 428 140 140 66 568 4 70 cML_o9 rIL_o9 5025 28 624 6319883 58992118 = (20116026, 235480387) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 428 140 140 66 568 4 70 cML_o9 rIL_o9 5025 28 596 20116026 235480387 = (45499471, 641494964) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 428 140 140 66 568 4 70 cML_o9 rIL_o9 5025 28 568 45499471 641494964 = (85126055, 1405963208) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 428 140 140 66 568 4 70 cML_o9 rIL_o9 5025 28 540 85126055 1405963208 = (131925133, 2665663559) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 428 140 140 66 568 4 70 cML_o9 rIL_o9 5025 28 512 131925133 2665663559 = (176539626, 4544827920) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 428 140 140 66 568 4 70 cML_o9 rIL_o9 5025 28 484 176539626 4544827920 = (218267083, 7140329461) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 428 140 140 66 568 4 70 cML_o9 rIL_o9 5025 28 456 218267083 7140329461 = (256488868, 10456808403) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 428 140 140 66 568 4 70 cML_o9 rIL_o9 5025 28 428 256488868 10456808403 = (290862362, 14373322408) := by decide +kernel
private theorem hPK_o9_10 : pluckerChunk 428 140 140 66 568 4 70 cML_o9 rIL_o9 5025 28 400 290862362 14373322408 = (321298964, 18689757048) := by decide +kernel
private theorem hPK_o9_11 : pluckerChunk 428 140 140 66 568 4 70 cML_o9 rIL_o9 5025 28 372 321298964 18689757048 = (347795966, 23186016200) := by decide +kernel
private theorem hPK_o9_12 : pluckerChunk 428 140 140 66 568 4 70 cML_o9 rIL_o9 5025 28 344 347795966 23186016200 = (370353368, 27641482264) := by decide +kernel
private theorem hPK_o9_13 : pluckerChunk 428 140 140 66 568 4 70 cML_o9 rIL_o9 5025 28 316 370353368 27641482264 = (388971170, 31835537640) := by decide +kernel
private theorem hPK_o9_14 : pluckerChunk 428 140 140 66 568 4 70 cML_o9 rIL_o9 5025 28 288 388971170 31835537640 = (403649372, 35547564728) := by decide +kernel
private theorem hPK_o9_15 : pluckerChunk 428 140 140 66 568 4 70 cML_o9 rIL_o9 5025 28 260 403649372 35547564728 = (414402725, 38561322428) := by decide +kernel
private theorem hPK_o9_16 : pluckerChunk 428 140 140 66 568 4 70 cML_o9 rIL_o9 5025 28 232 414402725 38561322428 = (421432076, 40721982377) := by decide +kernel
private theorem hPK_o9_17 : pluckerChunk 428 140 140 66 568 4 70 cML_o9 rIL_o9 5025 28 204 421432076 40721982377 = (425253103, 42000889440) := by decide +kernel
private theorem hPK_o9_18 : pluckerChunk 428 140 140 66 568 4 70 cML_o9 rIL_o9 5025 28 176 425253103 42000889440 = (426689006, 42522481570) := by decide +kernel
private theorem hPK_o9_19 : pluckerChunk 428 140 140 66 568 4 70 cML_o9 rIL_o9 5025 28 148 426689006 42522481570 = (426870070, 42593582058) := by decide +kernel
private theorem hPK_o9_20 : pluckerChunk 428 140 140 66 568 4 70 cML_o9 rIL_o9 5025 28 120 426870070 42593582058 = (426870070, 42593582058) := by decide +kernel
private theorem hPK_o9_21 : pluckerChunk 428 140 140 66 568 4 70 cML_o9 rIL_o9 5025 28 92 426870070 42593582058 = (426870070, 42593582058) := by decide +kernel
private theorem hPK_o9_22 : pluckerChunk 428 140 140 66 568 4 70 cML_o9 rIL_o9 5025 28 64 426870070 42593582058 = (426870070, 42593582058) := by decide +kernel
private theorem hPK_o9_23 : pluckerChunk 428 140 140 66 568 4 70 cML_o9 rIL_o9 5025 28 36 426870070 42593582058 = (426870070, 42593582058) := by decide +kernel
private theorem hPK_o9_24 : pluckerChunk 428 140 140 66 568 4 70 cML_o9 rIL_o9 5025 28 8 426870070 42593582058 = (426870070, 42593582058) := by decide +kernel
private theorem hPK_o9_25 : pluckerChunk 428 140 140 66 568 4 70 cML_o9 rIL_o9 5025 8 0 426870070 42593582058 = (426870070, 42593582058) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 428 140 140 66 568 4 = (426870070, 42593582058) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 140 + 568 = 28 + 680 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 680 = 28 + 652 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 652 = 28 + 624 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 624 = 28 + 596 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 596 = 28 + 568 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 568 = 28 + 540 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 540 = 28 + 512 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 512 = 28 + 484 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  rw [show 484 = 28 + 456 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_8]
  rw [show 456 = 28 + 428 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_9]
  rw [show 428 = 28 + 400 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_10]
  rw [show 400 = 28 + 372 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_11]
  rw [show 372 = 28 + 344 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_12]
  rw [show 344 = 28 + 316 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_13]
  rw [show 316 = 28 + 288 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_14]
  rw [show 288 = 28 + 260 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_15]
  rw [show 260 = 28 + 232 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_16]
  rw [show 232 = 28 + 204 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_17]
  rw [show 204 = 28 + 176 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_18]
  rw [show 176 = 28 + 148 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_19]
  rw [show 148 = 28 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_20]
  rw [show 120 = 28 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_21]
  rw [show 92 = 28 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_22]
  rw [show 64 = 28 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_23]
  rw [show 36 = 28 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_24]
  exact hPK_o9_25
private theorem row_o9_ok : rowCheck cell16.lo cell16.hi 1 (cell16.ones 9) = true := by
  change rowCheck 3281 3349 1 ⟨315, 428, 140, 140, 66, 4, 1993⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 174, 186, 197, 207, 216, 224, 231, 237, 242, 246, 249]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237]
private theorem hMF_h0 : cFastB 30 29 13 116 29 30 = 251 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 251 = 15 := by decide +kernel
private theorem hML_h0 : buildCMid 30 29 13 116 (nmin (86 + 1) 29) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 251 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 86 30 29 13 = (18087, 907527, 344748) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 64 30 29 13 80 7 0 = 334970 := by decide +kernel
private theorem hTR_h0_1 : triRankChunk 64 30 29 13 7 0 334970 = 339968 := by decide +kernel
private theorem hTR_h0 : triRankFastB 64 86 30 29 13 = 339968 := by
  apply triRankFastB_of_chunk
  rw [show 86 + 1 = 80 + 7 by decide, triRankChunk_add, Nat.zero_add, hTR_h0_0]
  exact hTR_h0_1
private theorem hPK_h0_0 : pluckerChunk 86 30 29 13 116 1 15 cML_h0 rIL_h0 251 40 106 0 0 = (349144, 2014755) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 86 30 29 13 116 1 15 cML_h0 rIL_h0 251 40 66 349144 2014755 = (783583, 13214187) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 86 30 29 13 116 1 15 cML_h0 rIL_h0 251 40 26 783583 13214187 = (859406, 17563255) := by decide +kernel
private theorem hPK_h0_3 : pluckerChunk 86 30 29 13 116 1 15 cML_h0 rIL_h0 251 26 0 859406 17563255 = (859406, 17563255) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 86 30 29 13 116 1 = (859406, 17563255) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 30 + 116 = 40 + 106 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 106 = 40 + 66 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  rw [show 66 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_2]
  exact hPK_h0_3
private theorem row_h0_ok : rowCheck cell16.lo cell16.hi 2 (cell16.h0) = true := by
  change rowCheck 3281 3349 2 ⟨64, 86, 30, 29, 13, 1, 61⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

theorem window16_ok : windowCheck cell16 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h0_ok

private def cML_z0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 674, 702, 729, 755, 780, 804, 827, 849, 870, 890, 909, 927, 944, 960, 975, 989, 1002, 1014, 1025, 1035, 1044, 1052, 1059, 1065, 1070, 1074, 1077, 1079]
private def rIL_z0 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059]
private theorem hMF_z0 : cFastB 64 64 29 263 64 64 = 1080 := by decide +kernel
private theorem hsB_z0 : Nat.sqrt 1080 = 32 := by decide +kernel
private theorem hML_z0 : buildCMid 64 64 29 263 (nmin (199 + 1) 64) 0 = cML_z0 := by decide +kernel
private theorem hRL_z0 : buildRInf 4 1080 200 1 = rIL_z0 := by decide +kernel
private theorem hPK_z0_0 : pluckerChunk 199 64 64 29 263 4 32 cML_z0 rIL_z0 1080 40 287 0 0 = (1055901, 8457993) := by decide +kernel
private theorem hPK_z0_1 : pluckerChunk 199 64 64 29 263 4 32 cML_z0 rIL_z0 1080 40 247 1055901 8457993 = (6521274, 81758560) := by decide +kernel
private theorem hPK_z0_2 : pluckerChunk 199 64 64 29 263 4 32 cML_z0 rIL_z0 1080 40 207 6521274 81758560 = (12153899, 288780763) := by decide +kernel
private theorem hPK_z0_3 : pluckerChunk 199 64 64 29 263 4 32 cML_z0 rIL_z0 1080 40 167 12153899 288780763 = (16104819, 584760603) := by decide +kernel
private theorem hPK_z0_4 : pluckerChunk 199 64 64 29 263 4 32 cML_z0 rIL_z0 1080 40 127 16104819 584760603 = (18327778, 837395386) := by decide +kernel
private theorem hPK_z0_5 : pluckerChunk 199 64 64 29 263 4 32 cML_z0 rIL_z0 1080 40 87 18327778 837395386 = (18967018, 932875559) := by decide +kernel
private theorem hPK_z0_6 : pluckerChunk 199 64 64 29 263 4 32 cML_z0 rIL_z0 1080 40 47 18967018 932875559 = (18977674, 934821675) := by decide +kernel
private theorem hPK_z0_7 : pluckerChunk 199 64 64 29 263 4 32 cML_z0 rIL_z0 1080 40 7 18977674 934821675 = (18977674, 934821675) := by decide +kernel
private theorem hPK_z0_8 : pluckerChunk 199 64 64 29 263 4 32 cML_z0 rIL_z0 1080 7 0 18977674 934821675 = (18977674, 934821675) := by decide +kernel
private theorem hPK_z0 : pluckerUGFast 199 64 64 29 263 4 = (18977674, 934821675) := by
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
private def cML_v0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 674, 702, 729, 755, 780, 804, 827, 849, 870, 890, 909, 927, 944, 960, 975, 989, 1002, 1014, 1025, 1035, 1044, 1052, 1059, 1065, 1070, 1074, 1077, 1079]
private def rIL_v0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027]
private theorem hMF_v0 : cFastB 64 64 29 263 64 64 = 1080 := by decide +kernel
private theorem hsB_v0 : Nat.sqrt 1080 = 32 := by decide +kernel
private theorem hML_v0 : buildCMid 64 64 29 263 (nmin (199 + 1) 64) 0 = cML_v0 := by decide +kernel
private theorem hRL_v0 : buildRInf 59 1080 200 1 = rIL_v0 := by decide +kernel
private theorem hTS_v0 : triStatsFast 199 64 64 29 = (181440, 20857590, 7484340) := by decide +kernel
private theorem hTR_v0_0 : triRankChunk 146 64 64 29 80 120 0 = 834480 := by decide +kernel
private theorem hTR_v0_1 : triRankChunk 146 64 64 29 80 40 834480 = 6353020 := by decide +kernel
private theorem hTR_v0_2 : triRankChunk 146 64 64 29 40 0 6353020 = 7667120 := by decide +kernel
private theorem hTR_v0 : triRankFastB 146 199 64 64 29 = 7667120 := by
  apply triRankFastB_of_chunk
  rw [show 199 + 1 = 80 + 120 by decide, triRankChunk_add, Nat.zero_add, hTR_v0_0]
  rw [show 120 = 80 + 40 by decide, triRankChunk_add, Nat.zero_add, hTR_v0_1]
  exact hTR_v0_2
private theorem hPK_v0_0 : pluckerChunk 199 64 64 29 263 59 32 cML_v0 rIL_v0 1080 40 287 0 0 = (728651, 45924653) := by decide +kernel
private theorem hPK_v0_1 : pluckerChunk 199 64 64 29 263 59 32 cML_v0 rIL_v0 1080 40 247 728651 45924653 = (4220418, 290756905) := by decide +kernel
private theorem hPK_v0_2 : pluckerChunk 199 64 64 29 263 59 32 cML_v0 rIL_v0 1080 40 207 4220418 290756905 = (7040978, 576914465) := by decide +kernel
private theorem hPK_v0_3 : pluckerChunk 199 64 64 29 263 59 32 cML_v0 rIL_v0 1080 40 167 7040978 576914465 = (8143538, 730775262) := by decide +kernel
private theorem hPK_v0_4 : pluckerChunk 199 64 64 29 263 59 32 cML_v0 rIL_v0 1080 40 127 8143538 730775262 = (8191751, 739173537) := by decide +kernel
private theorem hPK_v0_5 : pluckerChunk 199 64 64 29 263 59 32 cML_v0 rIL_v0 1080 40 87 8191751 739173537 = (8191751, 739173537) := by decide +kernel
private theorem hPK_v0_6 : pluckerChunk 199 64 64 29 263 59 32 cML_v0 rIL_v0 1080 40 47 8191751 739173537 = (8191751, 739173537) := by decide +kernel
private theorem hPK_v0_7 : pluckerChunk 199 64 64 29 263 59 32 cML_v0 rIL_v0 1080 40 7 8191751 739173537 = (8191751, 739173537) := by decide +kernel
private theorem hPK_v0_8 : pluckerChunk 199 64 64 29 263 59 32 cML_v0 rIL_v0 1080 7 0 8191751 739173537 = (8191751, 739173537) := by decide +kernel
private theorem hPK_v0 : pluckerUGFast 199 64 64 29 263 59 = (8191751, 739173537) := by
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

theorem proof16stage0 :
    skewCheck cell16.lo cell16.hi 25000 4 ⟨146, 199, 64, 64, 29, 59, 119⟩ = true := by
  change skewCheck 3281 3349 25000 4 ⟨146, 199, 64, 64, 29, 59, 119⟩ = true
  exact skewCheck_of_vals hTS_v0 hTR_v0 hPK_z0 hPK_v0 (by decide +kernel)

private def cML_z1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 539, 564, 588, 611, 633, 654, 674, 693, 711, 728, 744, 759, 773, 786, 798, 809, 819, 828, 836, 843, 849, 854, 858, 861, 863]
private def rIL_z1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853]
private theorem hMF_z1 : cFastB 57 57 26 238 57 57 = 864 := by decide +kernel
private theorem hsB_z1 : Nat.sqrt 864 = 29 := by decide +kernel
private theorem hML_z1 : buildCMid 57 57 26 238 (nmin (181 + 1) 57) 0 = cML_z1 := by decide +kernel
private theorem hRL_z1 : buildRInf 8 864 200 1 = rIL_z1 := by decide +kernel
private theorem hPK_z1_0 : pluckerChunk 181 57 57 26 238 8 29 cML_z1 rIL_z1 864 40 255 0 0 = (925001, 11114339) := by decide +kernel
private theorem hPK_z1_1 : pluckerChunk 181 57 57 26 238 8 29 cML_z1 rIL_z1 864 40 215 925001 11114339 = (5048954, 93391795) := by decide +kernel
private theorem hPK_z1_2 : pluckerChunk 181 57 57 26 238 8 29 cML_z1 rIL_z1 864 40 175 5048954 93391795 = (8538301, 272374232) := by decide +kernel
private theorem hPK_z1_3 : pluckerChunk 181 57 57 26 238 8 29 cML_z1 rIL_z1 864 40 135 8538301 272374232 = (10646621, 462988232) := by decide +kernel
private theorem hPK_z1_4 : pluckerChunk 181 57 57 26 238 8 29 cML_z1 rIL_z1 864 40 95 10646621 462988232 = (11400911, 558943112) := by decide +kernel
private theorem hPK_z1_5 : pluckerChunk 181 57 57 26 238 8 29 cML_z1 rIL_z1 864 40 55 11400911 558943112 = (11430671, 563690238) := by decide +kernel
private theorem hPK_z1_6 : pluckerChunk 181 57 57 26 238 8 29 cML_z1 rIL_z1 864 40 15 11430671 563690238 = (11430671, 563690238) := by decide +kernel
private theorem hPK_z1_7 : pluckerChunk 181 57 57 26 238 8 29 cML_z1 rIL_z1 864 15 0 11430671 563690238 = (11430671, 563690238) := by decide +kernel
private theorem hPK_z1 : pluckerUGFast 181 57 57 26 238 8 = (11430671, 563690238) := by
  apply pluckerUGFast_of_chunk hMF_z1 hsB_z1 hML_z1 hRL_z1
  rw [show 57 + 238 = 40 + 255 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_0]
  rw [show 255 = 40 + 215 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_1]
  rw [show 215 = 40 + 175 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_2]
  rw [show 175 = 40 + 135 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_3]
  rw [show 135 = 40 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_4]
  rw [show 95 = 40 + 55 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_5]
  rw [show 55 = 40 + 15 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_6]
  exact hPK_z1_7
private def cML_v1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 539, 564, 588, 611, 633, 654, 674, 693, 711, 728, 744, 759, 773, 786, 798, 809, 819, 828, 836, 843, 849, 854, 858, 861, 863]
private def rIL_v1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817]
private theorem hMF_v1 : cFastB 57 57 26 238 57 57 = 864 := by decide +kernel
private theorem hsB_v1 : Nat.sqrt 864 = 29 := by decide +kernel
private theorem hML_v1 : buildCMid 57 57 26 238 (nmin (181 + 1) 57) 0 = cML_v1 := by decide +kernel
private theorem hRL_v1 : buildRInf 39 864 200 1 = rIL_v1 := by decide +kernel
private theorem hTS_v1 : triStatsFast 181 57 57 26 = (132624, 13829328, 4874958) := by decide +kernel
private theorem hTR_v1_0 : triRankChunk 133 57 57 26 80 102 0 = 733260 := by decide +kernel
private theorem hTR_v1_1 : triRankChunk 133 57 57 26 80 22 733260 = 4901005 := by decide +kernel
private theorem hTR_v1_2 : triRankChunk 133 57 57 26 22 0 4901005 = 5138319 := by decide +kernel
private theorem hTR_v1 : triRankFastB 133 181 57 57 26 = 5138319 := by
  apply triRankFastB_of_chunk
  rw [show 181 + 1 = 80 + 102 by decide, triRankChunk_add, Nat.zero_add, hTR_v1_0]
  rw [show 102 = 80 + 22 by decide, triRankChunk_add, Nat.zero_add, hTR_v1_1]
  exact hTR_v1_2
private theorem hPK_v1_0 : pluckerChunk 181 57 57 26 238 39 29 cML_v1 rIL_v1 864 40 255 0 0 = (740551, 31863011) := by decide +kernel
private theorem hPK_v1_1 : pluckerChunk 181 57 57 26 238 39 29 cML_v1 rIL_v1 864 40 215 740551 31863011 = (3855218, 196057198) := by decide +kernel
private theorem hPK_v1_2 : pluckerChunk 181 57 57 26 238 39 29 cML_v1 rIL_v1 864 40 175 3855218 196057198 = (6088458, 391354558) := by decide +kernel
private theorem hPK_v1_3 : pluckerChunk 181 57 57 26 238 39 29 cML_v1 rIL_v1 864 40 135 6088458 391354558 = (6945859, 498709791) := by decide +kernel
private theorem hPK_v1_4 : pluckerChunk 181 57 57 26 238 39 29 cML_v1 rIL_v1 864 40 95 6945859 498709791 = (6976083, 503519449) := by decide +kernel
private theorem hPK_v1_5 : pluckerChunk 181 57 57 26 238 39 29 cML_v1 rIL_v1 864 40 55 6976083 503519449 = (6976083, 503519449) := by decide +kernel
private theorem hPK_v1_6 : pluckerChunk 181 57 57 26 238 39 29 cML_v1 rIL_v1 864 40 15 6976083 503519449 = (6976083, 503519449) := by decide +kernel
private theorem hPK_v1_7 : pluckerChunk 181 57 57 26 238 39 29 cML_v1 rIL_v1 864 15 0 6976083 503519449 = (6976083, 503519449) := by decide +kernel
private theorem hPK_v1 : pluckerUGFast 181 57 57 26 238 39 = (6976083, 503519449) := by
  apply pluckerUGFast_of_chunk hMF_v1 hsB_v1 hML_v1 hRL_v1
  rw [show 57 + 238 = 40 + 255 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_0]
  rw [show 255 = 40 + 215 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_1]
  rw [show 215 = 40 + 175 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_2]
  rw [show 175 = 40 + 135 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_3]
  rw [show 135 = 40 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_4]
  rw [show 95 = 40 + 55 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_5]
  rw [show 55 = 40 + 15 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_6]
  exact hPK_v1_7

theorem proof16stage1 :
    skewCheck cell16.lo cell16.hi 25000 8 ⟨133, 181, 57, 57, 26, 39, 119⟩ = true := by
  change skewCheck 3281 3349 25000 8 ⟨133, 181, 57, 57, 26, 39, 119⟩ = true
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
private def rIL_v2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 720, 765, 811]
private theorem hMF_v2 : cFastB 56 56 26 233 56 56 = 837 := by decide +kernel
private theorem hsB_v2 : Nat.sqrt 837 = 28 := by decide +kernel
private theorem hML_v2 : buildCMid 56 56 26 233 (nmin (177 + 1) 56) 0 = cML_v2 := by decide +kernel
private theorem hRL_v2 : buildRInf 29 837 200 1 = rIL_v2 := by decide +kernel
private theorem hTS_v2 : triStatsFast 177 56 56 26 = (125550, 12810006, 4538412) := by decide +kernel
private theorem hTR_v2_0 : triRankChunk 130 56 56 26 80 98 0 = 728769 := by decide +kernel
private theorem hTR_v2_1 : triRankChunk 130 56 56 26 80 18 728769 = 4614612 := by decide +kernel
private theorem hTR_v2_2 : triRankChunk 130 56 56 26 18 0 4614612 = 4748277 := by decide +kernel
private theorem hTR_v2 : triRankFastB 130 177 56 56 26 = 4748277 := by
  apply triRankFastB_of_chunk
  rw [show 177 + 1 = 80 + 98 by decide, triRankChunk_add, Nat.zero_add, hTR_v2_0]
  rw [show 98 = 80 + 18 by decide, triRankChunk_add, Nat.zero_add, hTR_v2_1]
  exact hTR_v2_2
private theorem hPK_v2_0 : pluckerChunk 177 56 56 26 233 29 28 cML_v2 rIL_v2 837 40 249 0 0 = (776251, 25634635) := by decide +kernel
private theorem hPK_v2_1 : pluckerChunk 177 56 56 26 233 29 28 cML_v2 rIL_v2 837 40 209 776251 25634635 = (4004332, 164904810) := by decide +kernel
private theorem hPK_v2_2 : pluckerChunk 177 56 56 26 233 29 28 cML_v2 rIL_v2 837 40 169 4004332 164904810 = (6357312, 349329550) := by decide +kernel
private theorem hPK_v2_3 : pluckerChunk 177 56 56 26 233 29 28 cML_v2 rIL_v2 837 40 129 6357312 349329550 = (7372388, 467705649) := by decide +kernel
private theorem hPK_v2_4 : pluckerChunk 177 56 56 26 233 29 28 cML_v2 rIL_v2 837 40 89 7372388 467705649 = (7441343, 478044467) := by decide +kernel
private theorem hPK_v2_5 : pluckerChunk 177 56 56 26 233 29 28 cML_v2 rIL_v2 837 40 49 7441343 478044467 = (7441343, 478044467) := by decide +kernel
private theorem hPK_v2_6 : pluckerChunk 177 56 56 26 233 29 28 cML_v2 rIL_v2 837 40 9 7441343 478044467 = (7441343, 478044467) := by decide +kernel
private theorem hPK_v2_7 : pluckerChunk 177 56 56 26 233 29 28 cML_v2 rIL_v2 837 9 0 7441343 478044467 = (7441343, 478044467) := by decide +kernel
private theorem hPK_v2 : pluckerUGFast 177 56 56 26 233 29 = (7441343, 478044467) := by
  apply pluckerUGFast_of_chunk hMF_v2 hsB_v2 hML_v2 hRL_v2
  rw [show 56 + 233 = 40 + 249 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_0]
  rw [show 249 = 40 + 209 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_1]
  rw [show 209 = 40 + 169 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_2]
  rw [show 169 = 40 + 129 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_3]
  rw [show 129 = 40 + 89 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_4]
  rw [show 89 = 40 + 49 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_5]
  rw [show 49 = 40 + 9 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_6]
  exact hPK_v2_7

theorem proof16stage2 :
    skewCheck cell16.lo cell16.hi 25000 12 ⟨130, 177, 56, 56, 26, 29, 119⟩ = true := by
  change skewCheck 3281 3349 25000 12 ⟨130, 177, 56, 56, 26, 29, 119⟩ = true
  exact skewCheck_of_vals hTS_v2 hTR_v2 hPK_z2 hPK_v2 (by decide +kernel)

private def cML_z3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 449, 472, 494, 515, 535, 554, 572, 589, 605, 620, 634, 647, 659, 670, 680, 689, 697, 704, 710, 715, 719, 722, 724]
private def rIL_z3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526, 555, 585, 615, 646, 677, 709]
private theorem hMF_z3 : cFastB 52 52 24 216 52 52 = 725 := by decide +kernel
private theorem hsB_z3 : Nat.sqrt 725 = 26 := by decide +kernel
private theorem hML_z3 : buildCMid 52 52 24 216 (nmin (164 + 1) 52) 0 = cML_z3 := by decide +kernel
private theorem hRL_z3 : buildRInf 14 725 200 1 = rIL_z3 := by decide +kernel
private theorem hPK_z3_0 : pluckerChunk 164 52 52 24 216 14 26 cML_z3 rIL_z3 725 40 228 0 0 = (788151, 14204748) := by decide +kernel
private theorem hPK_z3_1 : pluckerChunk 164 52 52 24 216 14 26 cML_z3 rIL_z3 725 40 188 788151 14204748 = (3768736, 101304434) := by decide +kernel
private theorem hPK_z3_2 : pluckerChunk 164 52 52 24 216 14 26 cML_z3 rIL_z3 725 40 148 3768736 101304434 = (5862356, 237988314) := by decide +kernel
private theorem hPK_z3_3 : pluckerChunk 164 52 52 24 216 14 26 cML_z3 rIL_z3 725 40 108 5862356 237988314 = (6796601, 334594981) := by decide +kernel
private theorem hPK_z3_4 : pluckerChunk 164 52 52 24 216 14 26 cML_z3 rIL_z3 725 40 68 6796601 334594981 = (6876900, 345516031) := by decide +kernel
private theorem hPK_z3_5 : pluckerChunk 164 52 52 24 216 14 26 cML_z3 rIL_z3 725 40 28 6876900 345516031 = (6876900, 345516031) := by decide +kernel
private theorem hPK_z3_6 : pluckerChunk 164 52 52 24 216 14 26 cML_z3 rIL_z3 725 28 0 6876900 345516031 = (6876900, 345516031) := by decide +kernel
private theorem hPK_z3 : pluckerUGFast 164 52 52 24 216 14 = (6876900, 345516031) := by
  apply pluckerUGFast_of_chunk hMF_z3 hsB_z3 hML_z3 hRL_z3
  rw [show 52 + 216 = 40 + 228 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_0]
  rw [show 228 = 40 + 188 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_1]
  rw [show 188 = 40 + 148 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_2]
  rw [show 148 = 40 + 108 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_3]
  rw [show 108 = 40 + 68 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_4]
  rw [show 68 = 40 + 28 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_5]
  exact hPK_z3_6
private def cML_v3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 449, 472, 494, 515, 535, 554, 572, 589, 605, 620, 634, 647, 659, 670, 680, 689, 697, 704, 710, 715, 719, 722, 724]
private def rIL_v3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 468, 504, 541, 578, 616, 654, 693]
private theorem hMF_v3 : cFastB 52 52 24 216 52 52 = 725 := by decide +kernel
private theorem hsB_v3 : Nat.sqrt 725 = 26 := by decide +kernel
private theorem hML_v3 : buildCMid 52 52 24 216 (nmin (164 + 1) 52) 0 = cML_v3 := by decide +kernel
private theorem hRL_v3 : buildRInf 23 725 200 1 = rIL_v3 := by decide +kernel
private theorem hTS_v3 : triStatsFast 164 52 52 24 = (100775, 9529400, 3379600) := by decide +kernel
private theorem hTR_v3_0 : triRankChunk 121 52 52 24 80 85 0 = 701216 := by decide +kernel
private theorem hTR_v3_1 : triRankChunk 121 52 52 24 80 5 701216 = 3565736 := by decide +kernel
private theorem hTR_v3_2 : triRankChunk 121 52 52 24 5 0 3565736 = 3569866 := by decide +kernel
private theorem hTR_v3 : triRankFastB 121 164 52 52 24 = 3569866 := by
  apply triRankFastB_of_chunk
  rw [show 164 + 1 = 80 + 85 by decide, triRankChunk_add, Nat.zero_add, hTR_v3_0]
  rw [show 85 = 80 + 5 by decide, triRankChunk_add, Nat.zero_add, hTR_v3_1]
  exact hTR_v3_2
private theorem hPK_v3_0 : pluckerChunk 164 52 52 24 216 23 26 cML_v3 rIL_v3 725 40 228 0 0 = (734601, 19853706) := by decide +kernel
private theorem hPK_v3_1 : pluckerChunk 164 52 52 24 216 23 26 cML_v3 rIL_v3 725 40 188 734601 19853706 = (3449683, 125517984) := by decide +kernel
private theorem hPK_v3_2 : pluckerChunk 164 52 52 24 216 23 26 cML_v3 rIL_v3 725 40 148 3449683 125517984 = (5242903, 260983824) := by decide +kernel
private theorem hPK_v3_3 : pluckerChunk 164 52 52 24 216 23 26 cML_v3 rIL_v3 725 40 108 5242903 260983824 = (5884268, 333296036) := by decide +kernel
private theorem hPK_v3_4 : pluckerChunk 164 52 52 24 216 23 26 cML_v3 rIL_v3 725 40 68 5884268 333296036 = (5897483, 335232424) := by decide +kernel
private theorem hPK_v3_5 : pluckerChunk 164 52 52 24 216 23 26 cML_v3 rIL_v3 725 40 28 5897483 335232424 = (5897483, 335232424) := by decide +kernel
private theorem hPK_v3_6 : pluckerChunk 164 52 52 24 216 23 26 cML_v3 rIL_v3 725 28 0 5897483 335232424 = (5897483, 335232424) := by decide +kernel
private theorem hPK_v3 : pluckerUGFast 164 52 52 24 216 23 = (5897483, 335232424) := by
  apply pluckerUGFast_of_chunk hMF_v3 hsB_v3 hML_v3 hRL_v3
  rw [show 52 + 216 = 40 + 228 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_0]
  rw [show 228 = 40 + 188 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_1]
  rw [show 188 = 40 + 148 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_2]
  rw [show 148 = 40 + 108 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_3]
  rw [show 108 = 40 + 68 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_4]
  rw [show 68 = 40 + 28 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_5]
  exact hPK_v3_6

theorem proof16stage3 :
    skewCheck cell16.lo cell16.hi 25000 14 ⟨121, 164, 52, 52, 24, 23, 119⟩ = true := by
  change skewCheck 3281 3349 25000 14 ⟨121, 164, 52, 52, 24, 23, 119⟩ = true
  exact skewCheck_of_vals hTS_v3 hTR_v3 hPK_z3 hPK_v3 (by decide +kernel)

private def cML_z4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 436, 457, 477, 496, 514, 531, 547, 562, 576, 589, 601, 612, 622, 631, 639, 646, 652, 657, 661, 664, 666]
private def rIL_z4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553, 584, 616, 648]
private theorem hMF_z4 : cFastB 50 50 22 208 50 50 = 667 := by decide +kernel
private theorem hsB_z4 : Nat.sqrt 667 = 25 := by decide +kernel
private theorem hML_z4 : buildCMid 50 50 22 208 (nmin (158 + 1) 50) 0 = cML_z4 := by decide +kernel
private theorem hRL_z4 : buildRInf 16 667 200 1 = rIL_z4 := by decide +kernel
private theorem hPK_z4_0 : pluckerChunk 158 50 50 22 208 16 25 cML_z4 rIL_z4 667 40 218 0 0 = (740551, 14830338) := by decide +kernel
private theorem hPK_z4_1 : pluckerChunk 158 50 50 22 208 16 25 cML_z4 rIL_z4 667 40 178 740551 14830338 = (3313969, 98714631) := by decide +kernel
private theorem hPK_z4_2 : pluckerChunk 158 50 50 22 208 16 25 cML_z4 rIL_z4 667 40 138 3313969 98714631 = (4985469, 215129171) := by decide +kernel
private theorem hPK_z4_3 : pluckerChunk 158 50 50 22 208 16 25 cML_z4 rIL_z4 667 40 98 4985469 215129171 = (5596330, 280372481) := by decide +kernel
private theorem hPK_z4_4 : pluckerChunk 158 50 50 22 208 16 25 cML_z4 rIL_z4 667 40 58 5596330 280372481 = (5612304, 282605047) := by decide +kernel
private theorem hPK_z4_5 : pluckerChunk 158 50 50 22 208 16 25 cML_z4 rIL_z4 667 40 18 5612304 282605047 = (5612304, 282605047) := by decide +kernel
private theorem hPK_z4_6 : pluckerChunk 158 50 50 22 208 16 25 cML_z4 rIL_z4 667 18 0 5612304 282605047 = (5612304, 282605047) := by decide +kernel
private theorem hPK_z4 : pluckerUGFast 158 50 50 22 208 16 = (5612304, 282605047) := by
  apply pluckerUGFast_of_chunk hMF_z4 hsB_z4 hML_z4 hRL_z4
  rw [show 50 + 208 = 40 + 218 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_0]
  rw [show 218 = 40 + 178 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_1]
  rw [show 178 = 40 + 138 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_2]
  rw [show 138 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_3]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_4]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_5]
  exact hPK_z4_6
private def cML_v4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 436, 457, 477, 496, 514, 531, 547, 562, 576, 589, 601, 612, 622, 631, 639, 646, 652, 657, 661, 664, 666]
private def rIL_v4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454, 486, 519, 552, 586, 620, 655]
private theorem hMF_v4 : cFastB 50 50 22 208 50 50 = 667 := by decide +kernel
private theorem hsB_v4 : Nat.sqrt 667 = 25 := by decide +kernel
private theorem hML_v4 : buildCMid 50 50 22 208 (nmin (158 + 1) 50) 0 = cML_v4 := by decide +kernel
private theorem hRL_v4 : buildRInf 19 667 200 1 = rIL_v4 := by decide +kernel
private theorem hTS_v4 : triStatsFast 158 50 50 22 = (89378, 8140068, 2870354) := by decide +kernel
private theorem hTR_v4_0 : triRankChunk 116 50 50 22 80 79 0 = 655697 := by decide +kernel
private theorem hTR_v4_1 : triRankChunk 116 50 50 22 79 0 655697 = 3017472 := by decide +kernel
private theorem hTR_v4 : triRankFastB 116 158 50 50 22 = 3017472 := by
  apply triRankFastB_of_chunk
  rw [show 158 + 1 = 80 + 79 by decide, triRankChunk_add, Nat.zero_add, hTR_v4_0]
  exact hTR_v4_1
private theorem hPK_v4_0 : pluckerChunk 158 50 50 22 208 19 25 cML_v4 rIL_v4 667 40 218 0 0 = (722701, 16641924) := by decide +kernel
private theorem hPK_v4_1 : pluckerChunk 158 50 50 22 208 19 25 cML_v4 rIL_v4 667 40 178 722701 16641924 = (3212642, 105883337) := by decide +kernel
private theorem hPK_v4_2 : pluckerChunk 158 50 50 22 208 19 25 cML_v4 rIL_v4 667 40 138 3212642 105883337 = (4792382, 221263357) := by decide +kernel
private theorem hPK_v4_3 : pluckerChunk 158 50 50 22 208 19 25 cML_v4 rIL_v4 667 40 98 4792382 221263357 = (5317077, 278847003) := by decide +kernel
private theorem hPK_v4_4 : pluckerChunk 158 50 50 22 208 19 25 cML_v4 rIL_v4 667 40 58 5317077 278847003 = (5323312, 279743610) := by decide +kernel
private theorem hPK_v4_5 : pluckerChunk 158 50 50 22 208 19 25 cML_v4 rIL_v4 667 40 18 5323312 279743610 = (5323312, 279743610) := by decide +kernel
private theorem hPK_v4_6 : pluckerChunk 158 50 50 22 208 19 25 cML_v4 rIL_v4 667 18 0 5323312 279743610 = (5323312, 279743610) := by decide +kernel
private theorem hPK_v4 : pluckerUGFast 158 50 50 22 208 19 = (5323312, 279743610) := by
  apply pluckerUGFast_of_chunk hMF_v4 hsB_v4 hML_v4 hRL_v4
  rw [show 50 + 208 = 40 + 218 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_0]
  rw [show 218 = 40 + 178 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_1]
  rw [show 178 = 40 + 138 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_2]
  rw [show 138 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_3]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_4]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_5]
  exact hPK_v4_6

theorem proof16stage4 :
    skewCheck cell16.lo cell16.hi 25000 16 ⟨116, 158, 50, 50, 22, 19, 119⟩ = true := by
  change skewCheck 3281 3349 25000 16 ⟨116, 158, 50, 50, 22, 19, 119⟩ = true
  exact skewCheck_of_vals hTS_v4 hTR_v4 hPK_z4 hPK_v4 (by decide +kernel)

private def cML_z5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 356, 375, 393, 410, 426, 441, 455, 468, 480, 491, 501, 510, 518, 525, 531, 536, 540, 543, 545]
private def rIL_z5 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522]
private theorem hMF_z5 : cFastB 45 45 20 191 45 45 = 546 := by decide +kernel
private theorem hsB_z5 : Nat.sqrt 546 = 23 := by decide +kernel
private theorem hML_z5 : buildCMid 45 45 20 191 (nmin (146 + 1) 45) 0 = cML_z5 := by decide +kernel
private theorem hRL_z5 : buildRInf 16 546 200 1 = rIL_z5 := by decide +kernel
private theorem hPK_z5_0 : pluckerChunk 146 45 45 20 191 16 23 cML_z5 rIL_z5 546 40 196 0 0 = (669151, 13404270) := by decide +kernel
private theorem hPK_z5_1 : pluckerChunk 146 45 45 20 191 16 23 cML_z5 rIL_z5 546 40 156 669151 13404270 = (2562892, 80753861) := by decide +kernel
private theorem hPK_z5_2 : pluckerChunk 146 45 45 20 191 16 23 cML_z5 rIL_z5 546 40 116 2562892 80753861 = (3620412, 158801641) := by decide +kernel
private theorem hPK_z5_3 : pluckerChunk 146 45 45 20 191 16 23 cML_z5 rIL_z5 546 40 76 3620412 158801641 = (3853585, 183993101) := by decide +kernel
private theorem hPK_z5_4 : pluckerChunk 146 45 45 20 191 16 23 cML_z5 rIL_z5 546 40 36 3853585 183993101 = (3853585, 183993101) := by decide +kernel
private theorem hPK_z5_5 : pluckerChunk 146 45 45 20 191 16 23 cML_z5 rIL_z5 546 36 0 3853585 183993101 = (3853585, 183993101) := by decide +kernel
private theorem hPK_z5 : pluckerUGFast 146 45 45 20 191 16 = (3853585, 183993101) := by
  apply pluckerUGFast_of_chunk hMF_z5 hsB_z5 hML_z5 hRL_z5
  rw [show 45 + 191 = 40 + 196 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_0]
  rw [show 196 = 40 + 156 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_1]
  rw [show 156 = 40 + 116 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_2]
  rw [show 116 = 40 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_3]
  rw [show 76 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_4]
  exact hPK_z5_5
private def cML_v5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 356, 375, 393, 410, 426, 441, 455, 468, 480, 491, 501, 510, 518, 525, 531, 536, 540, 543, 545]
private def rIL_v5 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522]
private theorem hMF_v5 : cFastB 45 45 20 191 45 45 = 546 := by decide +kernel
private theorem hsB_v5 : Nat.sqrt 546 = 23 := by decide +kernel
private theorem hML_v5 : buildCMid 45 45 20 191 (nmin (146 + 1) 45) 0 = cML_v5 := by decide +kernel
private theorem hRL_v5 : buildRInf 16 546 200 1 = rIL_v5 := by decide +kernel
private theorem hTS_v5 : triStatsFast 146 45 45 20 = (67977, 5701696, 1966790) := by decide +kernel
private theorem hTR_v5_0 : triRankChunk 107 45 45 20 80 67 0 = 572995 := by decide +kernel
private theorem hTR_v5_1 : triRankChunk 107 45 45 20 67 0 572995 = 2123019 := by decide +kernel
private theorem hTR_v5 : triRankFastB 107 146 45 45 20 = 2123019 := by
  apply triRankFastB_of_chunk
  rw [show 146 + 1 = 80 + 67 by decide, triRankChunk_add, Nat.zero_add, hTR_v5_0]
  exact hTR_v5_1
private theorem hPK_v5_0 : pluckerChunk 146 45 45 20 191 16 23 cML_v5 rIL_v5 546 40 196 0 0 = (669151, 13404270) := by decide +kernel
private theorem hPK_v5_1 : pluckerChunk 146 45 45 20 191 16 23 cML_v5 rIL_v5 546 40 156 669151 13404270 = (2562892, 80753861) := by decide +kernel
private theorem hPK_v5_2 : pluckerChunk 146 45 45 20 191 16 23 cML_v5 rIL_v5 546 40 116 2562892 80753861 = (3620412, 158801641) := by decide +kernel
private theorem hPK_v5_3 : pluckerChunk 146 45 45 20 191 16 23 cML_v5 rIL_v5 546 40 76 3620412 158801641 = (3853585, 183993101) := by decide +kernel
private theorem hPK_v5_4 : pluckerChunk 146 45 45 20 191 16 23 cML_v5 rIL_v5 546 40 36 3853585 183993101 = (3853585, 183993101) := by decide +kernel
private theorem hPK_v5_5 : pluckerChunk 146 45 45 20 191 16 23 cML_v5 rIL_v5 546 36 0 3853585 183993101 = (3853585, 183993101) := by decide +kernel
private theorem hPK_v5 : pluckerUGFast 146 45 45 20 191 16 = (3853585, 183993101) := by
  apply pluckerUGFast_of_chunk hMF_v5 hsB_v5 hML_v5 hRL_v5
  rw [show 45 + 191 = 40 + 196 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_0]
  rw [show 196 = 40 + 156 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_1]
  rw [show 156 = 40 + 116 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_2]
  rw [show 116 = 40 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_3]
  rw [show 76 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_4]
  exact hPK_v5_5

theorem proof16stage5 :
    skewCheck cell16.lo cell16.hi 25000 16 ⟨107, 146, 45, 45, 20, 16, 118⟩ = true := by
  change skewCheck 3281 3349 25000 16 ⟨107, 146, 45, 45, 20, 16, 118⟩ = true
  exact skewCheck_of_vals hTS_v5 hTR_v5 hPK_z5 hPK_v5 (by decide +kernel)

private def cML_z6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 272, 289, 306, 323, 340, 357, 374, 390, 405, 419, 432, 444, 455, 465, 474, 482, 489, 495, 500, 504, 507, 509]
private def rIL_z6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492]
private theorem hMF_z6 : cFastB 45 45 16 194 45 45 = 510 := by decide +kernel
private theorem hsB_z6 : Nat.sqrt 510 = 22 := by decide +kernel
private theorem hML_z6 : buildCMid 45 45 16 194 (nmin (149 + 1) 45) 0 = cML_z6 := by decide +kernel
private theorem hRL_z6 : buildRInf 16 510 200 1 = rIL_z6 := by decide +kernel
private theorem hPK_z6_0 : pluckerChunk 149 45 45 16 194 16 22 cML_z6 rIL_z6 510 40 199 0 0 = (682920, 13713610) := by decide +kernel
private theorem hPK_z6_1 : pluckerChunk 149 45 45 16 194 16 22 cML_z6 rIL_z6 510 40 159 682920 13713610 = (2502902, 79733230) := by decide +kernel
private theorem hPK_z6_2 : pluckerChunk 149 45 45 16 194 16 22 cML_z6 rIL_z6 510 40 119 2502902 79733230 = (3537862, 157036850) := by decide +kernel
private theorem hPK_z6_3 : pluckerChunk 149 45 45 16 194 16 22 cML_z6 rIL_z6 510 40 79 3537862 157036850 = (3789542, 184606724) := by decide +kernel
private theorem hPK_z6_4 : pluckerChunk 149 45 45 16 194 16 22 cML_z6 rIL_z6 510 40 39 3789542 184606724 = (3789542, 184606724) := by decide +kernel
private theorem hPK_z6_5 : pluckerChunk 149 45 45 16 194 16 22 cML_z6 rIL_z6 510 39 0 3789542 184606724 = (3789542, 184606724) := by decide +kernel
private theorem hPK_z6 : pluckerUGFast 149 45 45 16 194 16 = (3789542, 184606724) := by
  apply pluckerUGFast_of_chunk hMF_z6 hsB_z6 hML_z6 hRL_z6
  rw [show 45 + 194 = 40 + 199 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_0]
  rw [show 199 = 40 + 159 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_1]
  rw [show 159 = 40 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_2]
  rw [show 119 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_3]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_4]
  exact hPK_z6_5
private def cML_v6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 272, 289, 306, 323, 340, 357, 374, 390, 405, 419, 432, 444, 455, 465, 474, 482, 489, 495, 500, 504, 507, 509]
private def rIL_v6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497]
private theorem hMF_v6 : cFastB 45 45 16 194 45 45 = 510 := by decide +kernel
private theorem hsB_v6 : Nat.sqrt 510 = 22 := by decide +kernel
private theorem hML_v6 : buildCMid 45 45 16 194 (nmin (149 + 1) 45) 0 = cML_v6 := by decide +kernel
private theorem hRL_v6 : buildRInf 14 510 200 1 = rIL_v6 := by decide +kernel
private theorem hTS_v6 : triStatsFast 149 45 45 16 = (65025, 5550670, 1828775) := by decide +kernel
private theorem hTR_v6_0 : triRankChunk 109 45 45 16 80 70 0 = 516179 := by decide +kernel
private theorem hTR_v6_1 : triRankChunk 109 45 45 16 70 0 516179 = 2073673 := by decide +kernel
private theorem hTR_v6 : triRankFastB 109 149 45 45 16 = 2073673 := by
  apply triRankFastB_of_chunk
  rw [show 149 + 1 = 80 + 70 by decide, triRankChunk_add, Nat.zero_add, hTR_v6_0]
  exact hTR_v6_1
private theorem hPK_v6_0 : pluckerChunk 149 45 45 16 194 14 22 cML_v6 rIL_v6 510 40 199 0 0 = (694752, 12561026) := by decide +kernel
private theorem hPK_v6_1 : pluckerChunk 149 45 45 16 194 14 22 cML_v6 rIL_v6 510 40 159 694752 12561026 = (2559732, 76109097) := by decide +kernel
private theorem hPK_v6_2 : pluckerChunk 149 45 45 16 194 14 22 cML_v6 rIL_v6 510 40 119 2559732 76109097 = (3641772, 154493797) := by decide +kernel
private theorem hPK_v6_3 : pluckerChunk 149 45 45 16 194 14 22 cML_v6 rIL_v6 510 40 79 3641772 154493797 = (3931731, 185749954) := by decide +kernel
private theorem hPK_v6_4 : pluckerChunk 149 45 45 16 194 14 22 cML_v6 rIL_v6 510 40 39 3931731 185749954 = (3931921, 185777306) := by decide +kernel
private theorem hPK_v6_5 : pluckerChunk 149 45 45 16 194 14 22 cML_v6 rIL_v6 510 39 0 3931921 185777306 = (3931921, 185777306) := by decide +kernel
private theorem hPK_v6 : pluckerUGFast 149 45 45 16 194 14 = (3931921, 185777306) := by
  apply pluckerUGFast_of_chunk hMF_v6 hsB_v6 hML_v6 hRL_v6
  rw [show 45 + 194 = 40 + 199 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_0]
  rw [show 199 = 40 + 159 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_1]
  rw [show 159 = 40 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_2]
  rw [show 119 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_3]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_4]
  exact hPK_v6_5

theorem proof16stage6 :
    skewCheck cell16.lo cell16.hi 25000 16 ⟨109, 149, 45, 45, 16, 14, 119⟩ = true := by
  change skewCheck 3281 3349 25000 16 ⟨109, 149, 45, 45, 16, 14, 119⟩ = true
  exact skewCheck_of_vals hTS_v6 hTR_v6 hPK_z6 hPK_v6 (by decide +kernel)

private def cML_z7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 240, 255, 270, 285, 299, 312, 324, 335, 345, 354, 362, 369, 375, 380, 384, 387, 389]
private def rIL_z7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387]
private theorem hMF_z7 : cFastB 39 39 14 169 39 39 = 390 := by decide +kernel
private theorem hsB_z7 : Nat.sqrt 390 = 19 := by decide +kernel
private theorem hML_z7 : buildCMid 39 39 14 169 (nmin (130 + 1) 39) 0 = cML_z7 := by decide +kernel
private theorem hRL_z7 : buildRInf 14 390 200 1 = rIL_z7 := by decide +kernel
private theorem hPK_z7_0 : pluckerChunk 130 39 39 14 169 14 19 cML_z7 rIL_z7 390 40 168 0 0 = (573015, 10435271) := by decide +kernel
private theorem hPK_z7_1 : pluckerChunk 130 39 39 14 169 14 19 cML_z7 rIL_z7 390 40 128 573015 10435271 = (1688090, 53320285) := by decide +kernel
private theorem hPK_z7_2 : pluckerChunk 130 39 39 14 169 14 19 cML_z7 rIL_z7 390 40 88 1688090 53320285 = (2179386, 90877683) := by decide +kernel
private theorem hPK_z7_3 : pluckerChunk 130 39 39 14 169 14 19 cML_z7 rIL_z7 390 40 48 2179386 90877683 = (2211416, 94334951) := by decide +kernel
private theorem hPK_z7_4 : pluckerChunk 130 39 39 14 169 14 19 cML_z7 rIL_z7 390 40 8 2211416 94334951 = (2211416, 94334951) := by decide +kernel
private theorem hPK_z7_5 : pluckerChunk 130 39 39 14 169 14 19 cML_z7 rIL_z7 390 8 0 2211416 94334951 = (2211416, 94334951) := by decide +kernel
private theorem hPK_z7 : pluckerUGFast 130 39 39 14 169 14 = (2211416, 94334951) := by
  apply pluckerUGFast_of_chunk hMF_z7 hsB_z7 hML_z7 hRL_z7
  rw [show 39 + 169 = 40 + 168 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_0]
  rw [show 168 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_1]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_2]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_3]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_4]
  exact hPK_z7_5
private def cML_v7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 240, 255, 270, 285, 299, 312, 324, 335, 345, 354, 362, 369, 375, 380, 384, 387, 389]
private def rIL_v7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366]
private theorem hMF_v7 : cFastB 39 39 14 169 39 39 = 390 := by decide +kernel
private theorem hsB_v7 : Nat.sqrt 390 = 19 := by decide +kernel
private theorem hML_v7 : buildCMid 39 39 14 169 (nmin (130 + 1) 39) 0 = cML_v7 := by decide +kernel
private theorem hRL_v7 : buildRInf 12 390 200 1 = rIL_v7 := by decide +kernel
private theorem hTS_v7 : triStatsFast 130 39 39 14 = (43485, 3235895, 1060695) := by decide +kernel
private theorem hTR_v7_0 : triRankChunk 95 39 39 14 80 51 0 = 454885 := by decide +kernel
private theorem hTR_v7_1 : triRankChunk 95 39 39 14 51 0 454885 = 1209665 := by decide +kernel
private theorem hTR_v7 : triRankFastB 95 130 39 39 14 = 1209665 := by
  apply triRankFastB_of_chunk
  rw [show 130 + 1 = 80 + 51 by decide, triRankChunk_add, Nat.zero_add, hTR_v7_0]
  exact hTR_v7_1
private theorem hPK_v7_0 : pluckerChunk 130 39 39 14 169 12 19 cML_v7 rIL_v7 390 40 168 0 0 = (584665, 9477321) := by decide +kernel
private theorem hPK_v7_1 : pluckerChunk 130 39 39 14 169 12 19 cML_v7 rIL_v7 390 40 128 584665 9477321 = (1735372, 51152150) := by decide +kernel
private theorem hPK_v7_2 : pluckerChunk 130 39 39 14 169 12 19 cML_v7 rIL_v7 390 40 88 1735372 51152150 = (2262693, 90349302) := by decide +kernel
private theorem hPK_v7_3 : pluckerChunk 130 39 39 14 169 12 19 cML_v7 rIL_v7 390 40 48 2262693 90349302 = (2306759, 95015769) := by decide +kernel
private theorem hPK_v7_4 : pluckerChunk 130 39 39 14 169 12 19 cML_v7 rIL_v7 390 40 8 2306759 95015769 = (2306759, 95015769) := by decide +kernel
private theorem hPK_v7_5 : pluckerChunk 130 39 39 14 169 12 19 cML_v7 rIL_v7 390 8 0 2306759 95015769 = (2306759, 95015769) := by decide +kernel
private theorem hPK_v7 : pluckerUGFast 130 39 39 14 169 12 = (2306759, 95015769) := by
  apply pluckerUGFast_of_chunk hMF_v7 hsB_v7 hML_v7 hRL_v7
  rw [show 39 + 169 = 40 + 168 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_0]
  rw [show 168 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_1]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_2]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_3]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_4]
  exact hPK_v7_5

theorem proof16stage7 :
    skewCheck cell16.lo cell16.hi 25000 14 ⟨95, 130, 39, 39, 14, 12, 116⟩ = true := by
  change skewCheck 3281 3349 25000 14 ⟨95, 130, 39, 39, 14, 12, 116⟩ = true
  exact skewCheck_of_vals hTS_v7 hTR_v7 hPK_z7 hPK_v7 (by decide +kernel)

private def cML_z8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 195, 208, 221, 234, 246, 257, 267, 276, 284, 291, 297, 302, 306, 309, 311]
private def rIL_z8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295]
private theorem hMF_z8 : cFastB 35 35 12 154 35 35 = 312 := by decide +kernel
private theorem hsB_z8 : Nat.sqrt 312 = 17 := by decide +kernel
private theorem hML_z8 : buildCMid 35 35 12 154 (nmin (119 + 1) 35) 0 = cML_z8 := by decide +kernel
private theorem hRL_z8 : buildRInf 12 312 200 1 = rIL_z8 := by decide +kernel
private theorem hPK_z8_0 : pluckerChunk 119 35 35 12 154 12 17 cML_z8 rIL_z8 312 40 149 0 0 = (492122, 8242517) := by decide +kernel
private theorem hPK_z8_1 : pluckerChunk 119 35 35 12 154 12 17 cML_z8 rIL_z8 312 40 109 492122 8242517 = (1252347, 38413434) := by decide +kernel
private theorem hPK_z8_2 : pluckerChunk 119 35 35 12 154 12 17 cML_z8 rIL_z8 312 40 69 1252347 38413434 = (1515172, 58432677) := by decide +kernel
private theorem hPK_z8_3 : pluckerChunk 119 35 35 12 154 12 17 cML_z8 rIL_z8 312 40 29 1515172 58432677 = (1517636, 58699340) := by decide +kernel
private theorem hPK_z8_4 : pluckerChunk 119 35 35 12 154 12 17 cML_z8 rIL_z8 312 29 0 1517636 58699340 = (1517636, 58699340) := by decide +kernel
private theorem hPK_z8 : pluckerUGFast 119 35 35 12 154 12 = (1517636, 58699340) := by
  apply pluckerUGFast_of_chunk hMF_z8 hsB_z8 hML_z8 hRL_z8
  rw [show 35 + 154 = 40 + 149 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_0]
  rw [show 149 = 40 + 109 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_1]
  rw [show 109 = 40 + 69 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_2]
  rw [show 69 = 40 + 29 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_3]
  exact hPK_z8_4
private def cML_v8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 195, 208, 221, 234, 246, 257, 267, 276, 284, 291, 297, 302, 306, 309, 311]
private def rIL_v8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308]
private theorem hMF_v8 : cFastB 35 35 12 154 35 35 = 312 := by decide +kernel
private theorem hsB_v8 : Nat.sqrt 312 = 17 := by decide +kernel
private theorem hML_v8 : buildCMid 35 35 12 154 (nmin (119 + 1) 35) 0 = cML_v8 := by decide +kernel
private theorem hRL_v8 : buildRInf 11 312 200 1 = rIL_v8 := by decide +kernel
private theorem hTS_v8 : triStatsFast 119 35 35 12 = (31980, 2172976, 694902) := by decide +kernel
private theorem hTR_v8_0 : triRankChunk 87 35 35 12 80 40 0 = 396938 := by decide +kernel
private theorem hTR_v8_1 : triRankChunk 87 35 35 12 40 0 396938 = 819022 := by decide +kernel
private theorem hTR_v8 : triRankFastB 87 119 35 35 12 = 819022 := by
  apply triRankFastB_of_chunk
  rw [show 119 + 1 = 80 + 40 by decide, triRankChunk_add, Nat.zero_add, hTR_v8_0]
  exact hTR_v8_1
private theorem hPK_v8_0 : pluckerChunk 119 35 35 12 154 11 17 cML_v8 rIL_v8 312 40 149 0 0 = (497714, 7831654) := by decide +kernel
private theorem hPK_v8_1 : pluckerChunk 119 35 35 12 154 11 17 cML_v8 rIL_v8 312 40 109 497714 7831654 = (1272343, 37700064) := by decide +kernel
private theorem hPK_v8_2 : pluckerChunk 119 35 35 12 154 11 17 cML_v8 rIL_v8 312 40 69 1272343 37700064 = (1549119, 58522916) := by decide +kernel
private theorem hPK_v8_3 : pluckerChunk 119 35 35 12 154 11 17 cML_v8 rIL_v8 312 40 29 1549119 58522916 = (1552839, 58920624) := by decide +kernel
private theorem hPK_v8_4 : pluckerChunk 119 35 35 12 154 11 17 cML_v8 rIL_v8 312 29 0 1552839 58920624 = (1552839, 58920624) := by decide +kernel
private theorem hPK_v8 : pluckerUGFast 119 35 35 12 154 11 = (1552839, 58920624) := by
  apply pluckerUGFast_of_chunk hMF_v8 hsB_v8 hML_v8 hRL_v8
  rw [show 35 + 154 = 40 + 149 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_0]
  rw [show 149 = 40 + 109 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_1]
  rw [show 109 = 40 + 69 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_2]
  rw [show 69 = 40 + 29 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_3]
  exact hPK_v8_4

theorem proof16stage8 :
    skewCheck cell16.lo cell16.hi 25000 12 ⟨87, 119, 35, 35, 12, 11, 119⟩ = true := by
  change skewCheck 3281 3349 25000 12 ⟨87, 119, 35, 35, 12, 11, 119⟩ = true
  exact skewCheck_of_vals hTS_v8 hTR_v8 hPK_z8 hPK_v8 (by decide +kernel)

private def cML_z9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 224, 237, 249, 260, 270, 279, 287, 294, 300, 305, 309, 312, 314]
private def rIL_z9 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310]
private theorem hMF_z9 : cFastB 34 34 14 147 34 34 = 315 := by decide +kernel
private theorem hsB_z9 : Nat.sqrt 315 = 17 := by decide +kernel
private theorem hML_z9 : buildCMid 34 34 14 147 (nmin (113 + 1) 34) 0 = cML_z9 := by decide +kernel
private theorem hRL_z9 : buildRInf 14 315 200 1 = rIL_z9 := by decide +kernel
private theorem hPK_z9_0 : pluckerChunk 113 34 34 14 147 14 17 cML_z9 rIL_z9 315 40 141 0 0 = (455571, 8548416) := by decide +kernel
private theorem hPK_z9_1 : pluckerChunk 113 34 34 14 147 14 17 cML_z9 rIL_z9 315 40 101 455571 8548416 = (1120671, 36466616) := by decide +kernel
private theorem hPK_z9_2 : pluckerChunk 113 34 34 14 147 14 17 cML_z9 rIL_z9 315 40 61 1120671 36466616 = (1293856, 49715859) := by decide +kernel
private theorem hPK_z9_3 : pluckerChunk 113 34 34 14 147 14 17 cML_z9 rIL_z9 315 40 21 1293856 49715859 = (1293856, 49715859) := by decide +kernel
private theorem hPK_z9_4 : pluckerChunk 113 34 34 14 147 14 17 cML_z9 rIL_z9 315 21 0 1293856 49715859 = (1293856, 49715859) := by decide +kernel
private theorem hPK_z9 : pluckerUGFast 113 34 34 14 147 14 = (1293856, 49715859) := by
  apply pluckerUGFast_of_chunk hMF_z9 hsB_z9 hML_z9 hRL_z9
  rw [show 34 + 147 = 40 + 141 by decide, pluckerChunk_add, Nat.zero_add, hPK_z9_0]
  rw [show 141 = 40 + 101 by decide, pluckerChunk_add, Nat.zero_add, hPK_z9_1]
  rw [show 101 = 40 + 61 by decide, pluckerChunk_add, Nat.zero_add, hPK_z9_2]
  rw [show 61 = 40 + 21 by decide, pluckerChunk_add, Nat.zero_add, hPK_z9_3]
  exact hPK_z9_4
private def cML_v9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 224, 237, 249, 260, 270, 279, 287, 294, 300, 305, 309, 312, 314]
private def rIL_v9 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276, 297]
private theorem hMF_v9 : cFastB 34 34 14 147 34 34 = 315 := by decide +kernel
private theorem hsB_v9 : Nat.sqrt 315 = 17 := by decide +kernel
private theorem hML_v9 : buildCMid 34 34 14 147 (nmin (113 + 1) 34) 0 = cML_v9 := by decide +kernel
private theorem hRL_v9 : buildRInf 10 315 200 1 = rIL_v9 := by decide +kernel
private theorem hTS_v9 : triStatsFast 113 34 34 14 = (30555, 1977360, 661570) := by decide +kernel
private theorem hTR_v9_0 : triRankChunk 83 34 34 14 80 34 0 = 428285 := by decide +kernel
private theorem hTR_v9_1 : triRankChunk 83 34 34 14 34 0 428285 = 747590 := by decide +kernel
private theorem hTR_v9 : triRankFastB 83 113 34 34 14 = 747590 := by
  apply triRankFastB_of_chunk
  rw [show 113 + 1 = 80 + 34 by decide, triRankChunk_add, Nat.zero_add, hTR_v9_0]
  exact hTR_v9_1
private theorem hPK_v9_0 : pluckerChunk 113 34 34 14 147 10 17 cML_v9 rIL_v9 315 40 141 0 0 = (478408, 7028518) := by decide +kernel
private theorem hPK_v9_1 : pluckerChunk 113 34 34 14 147 10 17 cML_v9 rIL_v9 315 40 101 478408 7028518 = (1201122, 34158736) := by decide +kernel
private theorem hPK_v9_2 : pluckerChunk 113 34 34 14 147 10 17 cML_v9 rIL_v9 315 40 61 1201122 34158736 = (1425052, 50540120) := by decide +kernel
private theorem hPK_v9_3 : pluckerChunk 113 34 34 14 147 10 17 cML_v9 rIL_v9 315 40 21 1425052 50540120 = (1425738, 50612556) := by decide +kernel
private theorem hPK_v9_4 : pluckerChunk 113 34 34 14 147 10 17 cML_v9 rIL_v9 315 21 0 1425738 50612556 = (1425738, 50612556) := by decide +kernel
private theorem hPK_v9 : pluckerUGFast 113 34 34 14 147 10 = (1425738, 50612556) := by
  apply pluckerUGFast_of_chunk hMF_v9 hsB_v9 hML_v9 hRL_v9
  rw [show 34 + 147 = 40 + 141 by decide, pluckerChunk_add, Nat.zero_add, hPK_v9_0]
  rw [show 141 = 40 + 101 by decide, pluckerChunk_add, Nat.zero_add, hPK_v9_1]
  rw [show 101 = 40 + 61 by decide, pluckerChunk_add, Nat.zero_add, hPK_v9_2]
  rw [show 61 = 40 + 21 by decide, pluckerChunk_add, Nat.zero_add, hPK_v9_3]
  exact hPK_v9_4

theorem proof16stage9 :
    skewCheck cell16.lo cell16.hi 25000 14 ⟨83, 113, 34, 34, 14, 10, 119⟩ = true := by
  change skewCheck 3281 3349 25000 14 ⟨83, 113, 34, 34, 14, 10, 119⟩ = true
  exact skewCheck_of_vals hTS_v9 hTR_v9 hPK_z9 hPK_v9 (by decide +kernel)


end Koala7039
