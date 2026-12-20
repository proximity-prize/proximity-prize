import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks
def cell16 : WindowCert :=
  { lo := 3001, hi := 3100
    ones := ![
    ⟨193, 262, 85, 85, 39, 2, 62408⟩,
    ⟨211, 287, 93, 93, 43, 3, 61172⟩,
    ⟨211, 287, 93, 93, 43, 3, 61172⟩,
    ⟨211, 287, 93, 93, 43, 3, 61172⟩,
    ⟨211, 287, 93, 93, 43, 3, 61172⟩,
    ⟨211, 287, 93, 93, 43, 3, 61172⟩,
    ⟨280, 381, 124, 124, 59, 7, 126141⟩,
    ⟨298, 405, 131, 131, 61, 8, 216296⟩,
    ⟨298, 405, 131, 131, 61, 8, 216296⟩,
    ⟨311, 423, 137, 137, 64, 3, 1580⟩]
    h0 := ⟨62, 84, 29, 28, 13, 1, 64⟩
    h1 := ⟨62, 84, 29, 28, 13, 1, 64⟩
    mI := 0
    skI := ⟨62, 203, 66, 66, 31, 176, 1⟩
    mT := 0
    skT := ⟨62, 203, 66, 66, 31, 176, 1⟩
    mU := 0
    skU := ⟨62, 203, 66, 66, 31, 176, 1⟩
  }

private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1034, 1078, 1122, 1166, 1210, 1254, 1298, 1341, 1383, 1424, 1464, 1503, 1541, 1578, 1614, 1649, 1683, 1716, 1748, 1779, 1809, 1838, 1866, 1893, 1919, 1944, 1968, 1991, 2013, 2034, 2054, 2073, 2091, 2108, 2124, 2139, 2153, 2166, 2178, 2189, 2199, 2208, 2216, 2223, 2229, 2234, 2238, 2241, 2243]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138, 1172, 1207, 1242, 1278, 1314, 1351, 1388, 1426, 1464, 1503, 1542, 1582, 1622, 1663, 1704, 1746, 1788, 1831, 1874, 1918, 1962, 2007, 2052, 2098, 2144, 2191, 2238]
private theorem hMF_o4 : cFastB 93 93 43 380 93 93 = 2244 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 2244 = 47 := by decide +kernel
private theorem hML_o4 : buildCMid 93 93 43 380 (nmin (287 + 1) 93) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 3 2244 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 287 93 93 43 = (541926, 89942138, 32576038) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 211 93 93 43 80 208 0 = 1203923 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 211 93 93 43 80 128 1203923 = 9928357 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 211 93 93 43 80 48 9928357 = 29634791 := by decide +kernel
private theorem hTR_o4_3 : triRankChunk 211 93 93 43 48 0 29634791 = 33076196 := by decide +kernel
private theorem hTR_o4 : triRankFastB 211 287 93 93 43 = 33076196 := by
  apply triRankFastB_of_chunk
  rw [show 287 + 1 = 80 + 208 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 208 = 80 + 128 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  rw [show 128 = 80 + 48 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_2]
  exact hTR_o4_3
private theorem hPK_o4_0 : pluckerChunk 287 93 93 43 380 3 47 cML_o4 rIL_o4 2244 40 433 0 0 = (1585451, 11094613) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 287 93 93 43 380 3 47 cML_o4 rIL_o4 2244 40 393 1585451 11094613 = (11190991, 116428283) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 287 93 93 43 380 3 47 cML_o4 rIL_o4 2244 40 353 11190991 116428283 = (30418082, 473346774) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 287 93 93 43 380 3 47 cML_o4 rIL_o4 2244 40 313 30418082 473346774 = (48204994, 1235346964) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 287 93 93 43 380 3 47 cML_o4 rIL_o4 2244 40 273 48204994 1235346964 = (62642677, 2383418425) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 287 93 93 43 380 3 47 cML_o4 rIL_o4 2244 40 233 62642677 2383418425 = (73492917, 3675633625) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 287 93 93 43 380 3 47 cML_o4 rIL_o4 2244 40 193 73492917 3675633625 = (80752757, 4825170425) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 287 93 93 43 380 3 47 cML_o4 rIL_o4 2244 40 153 80752757 4825170425 = (84480797, 5557596198) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 287 93 93 43 380 3 47 cML_o4 rIL_o4 2244 40 113 84480797 5557596198 = (85435747, 5779848903) := by decide +kernel
private theorem hPK_o4_9 : pluckerChunk 287 93 93 43 380 3 47 cML_o4 rIL_o4 2244 40 73 85435747 5779848903 = (85449362, 5783514453) := by decide +kernel
private theorem hPK_o4_10 : pluckerChunk 287 93 93 43 380 3 47 cML_o4 rIL_o4 2244 40 33 85449362 5783514453 = (85449362, 5783514453) := by decide +kernel
private theorem hPK_o4_11 : pluckerChunk 287 93 93 43 380 3 47 cML_o4 rIL_o4 2244 33 0 85449362 5783514453 = (85449362, 5783514453) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 287 93 93 43 380 3 = (85449362, 5783514453) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 93 + 380 = 40 + 433 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 433 = 40 + 393 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 393 = 40 + 353 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 353 = 40 + 313 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 313 = 40 + 273 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 273 = 40 + 233 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 233 = 40 + 193 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 193 = 40 + 153 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  rw [show 153 = 40 + 113 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_8]
  rw [show 113 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_9]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_10]
  exact hPK_o4_11
private theorem row_o4_ok : rowCheck cell16.lo cell16.hi 1 (cell16.ones 4) = true := by
  change rowCheck 3001 3100 1 ⟨211, 287, 93, 93, 43, 3, 61172⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

private def cML_o0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 860, 900, 940, 980, 1020, 1060, 1100, 1139, 1177, 1214, 1250, 1285, 1319, 1352, 1384, 1415, 1445, 1474, 1502, 1529, 1555, 1580, 1604, 1627, 1649, 1670, 1690, 1709, 1727, 1744, 1760, 1775, 1789, 1802, 1814, 1825, 1835, 1844, 1852, 1859, 1865, 1870, 1874, 1877, 1879]
private def rIL_o0 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891, 921, 952, 983, 1015, 1047, 1080, 1113, 1147, 1181, 1216, 1251, 1287, 1323, 1360, 1397, 1435, 1473, 1512, 1551, 1591, 1631, 1672, 1713, 1755, 1797, 1840]
private theorem hMF_o0 : cFastB 85 85 39 347 85 85 = 1880 := by decide +kernel
private theorem hsB_o0 : Nat.sqrt 1880 = 43 := by decide +kernel
private theorem hML_o0 : buildCMid 85 85 39 347 (nmin (262 + 1) 85) 0 = cML_o0 := by decide +kernel
private theorem hRL_o0 : buildRInf 2 1880 200 1 = rIL_o0 := by decide +kernel
private theorem hTS_o0 : triStatsFast 262 85 85 39 = (414540, 62815500, 22754520) := by decide +kernel
private theorem hTR_o0_0 : triRankChunk 193 85 85 39 80 183 0 = 1126940 := by decide +kernel
private theorem hTR_o0_1 : triRankChunk 193 85 85 39 80 103 1126940 = 9178005 := by decide +kernel
private theorem hTR_o0_2 : triRankChunk 193 85 85 39 80 23 9178005 = 22804375 := by decide +kernel
private theorem hTR_o0_3 : triRankChunk 193 85 85 39 23 0 22804375 = 23210325 := by decide +kernel
private theorem hTR_o0 : triRankFastB 193 262 85 85 39 = 23210325 := by
  apply triRankFastB_of_chunk
  rw [show 262 + 1 = 80 + 183 by decide, triRankChunk_add, Nat.zero_add, hTR_o0_0]
  rw [show 183 = 80 + 103 by decide, triRankChunk_add, Nat.zero_add, hTR_o0_1]
  rw [show 103 = 80 + 23 by decide, triRankChunk_add, Nat.zero_add, hTR_o0_2]
  exact hTR_o0_3
private theorem hPK_o0_0 : pluckerChunk 262 85 85 39 347 2 43 cML_o0 rIL_o0 1880 40 392 0 0 = (1442651, 8656226) := by decide +kernel
private theorem hPK_o0_1 : pluckerChunk 262 85 85 39 347 2 43 cML_o0 rIL_o0 1880 40 352 1442651 8656226 = (10108591, 95171956) := by decide +kernel
private theorem hPK_o0_2 : pluckerChunk 262 85 85 39 347 2 43 cML_o0 rIL_o0 1880 40 312 10108591 95171956 = (25102764, 391755960) := by decide +kernel
private theorem hPK_o0_3 : pluckerChunk 262 85 85 39 347 2 43 cML_o0 rIL_o0 1880 40 272 25102764 391755960 = (38039461, 1008665008) := by decide +kernel
private theorem hPK_o0_4 : pluckerChunk 262 85 85 39 347 2 43 cML_o0 rIL_o0 1880 40 232 38039461 1008665008 = (48057006, 1869649245) := by decide +kernel
private theorem hPK_o0_5 : pluckerChunk 262 85 85 39 347 2 43 cML_o0 rIL_o0 1880 40 192 48057006 1869649245 = (55066566, 2748452605) := by decide +kernel
private theorem hPK_o0_6 : pluckerChunk 262 85 85 39 347 2 43 cML_o0 rIL_o0 1880 40 152 55066566 2748452605 = (59074250, 3405581161) := by decide +kernel
private theorem hPK_o0_7 : pluckerChunk 262 85 85 39 347 2 43 cML_o0 rIL_o0 1880 40 112 59074250 3405581161 = (60416560, 3674871234) := by decide +kernel
private theorem hPK_o0_8 : pluckerChunk 262 85 85 39 347 2 43 cML_o0 rIL_o0 1880 40 72 60416560 3674871234 = (60488005, 3691637866) := by decide +kernel
private theorem hPK_o0_9 : pluckerChunk 262 85 85 39 347 2 43 cML_o0 rIL_o0 1880 40 32 60488005 3691637866 = (60488005, 3691637866) := by decide +kernel
private theorem hPK_o0_10 : pluckerChunk 262 85 85 39 347 2 43 cML_o0 rIL_o0 1880 32 0 60488005 3691637866 = (60488005, 3691637866) := by decide +kernel
private theorem hPK_o0 : pluckerUGFast 262 85 85 39 347 2 = (60488005, 3691637866) := by
  apply pluckerUGFast_of_chunk hMF_o0 hsB_o0 hML_o0 hRL_o0
  rw [show 85 + 347 = 40 + 392 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_0]
  rw [show 392 = 40 + 352 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_1]
  rw [show 352 = 40 + 312 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_2]
  rw [show 312 = 40 + 272 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_3]
  rw [show 272 = 40 + 232 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_4]
  rw [show 232 = 40 + 192 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_5]
  rw [show 192 = 40 + 152 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_6]
  rw [show 152 = 40 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_7]
  rw [show 112 = 40 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_8]
  rw [show 72 = 40 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_9]
  exact hPK_o0_10
private theorem row_o0_ok : rowCheck cell16.lo cell16.hi 1 (cell16.ones 0) = true := by
  change rowCheck 3001 3100 1 ⟨193, 262, 85, 85, 39, 2, 62408⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1890, 1950, 2010, 2070, 2130, 2190, 2249, 2307, 2364, 2420, 2475, 2529, 2582, 2634, 2685, 2735, 2784, 2832, 2879, 2925, 2970, 3014, 3057, 3099, 3140, 3180, 3219, 3257, 3294, 3330, 3365, 3399, 3432, 3464, 3495, 3525, 3554, 3582, 3609, 3635, 3660, 3684, 3707, 3729, 3750, 3770, 3789, 3807, 3824, 3840, 3855, 3869, 3882, 3894, 3905, 3915, 3924, 3932, 3939, 3945, 3950, 3954, 3957, 3959]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852, 1896, 1941, 1986, 2032, 2078, 2125, 2172, 2220, 2268, 2317, 2366, 2416, 2466, 2517, 2568, 2620, 2672, 2725, 2778, 2832, 2886, 2941, 2996, 3052, 3108, 3165, 3222, 3280, 3338, 3397, 3456, 3516, 3576, 3637, 3698, 3760, 3822, 3885, 3948]
private theorem hMF_o6 : cFastB 124 124 59 505 124 124 = 3960 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 3960 = 62 := by decide +kernel
private theorem hML_o6 : buildCMid 124 124 59 505 (nmin (381 + 1) 124) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 7 3960 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 381 124 124 59 = (1267200, 279372390, 101807180) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 280 124 124 59 50 332 0 = 421952 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 280 124 124 59 50 282 421952 = 3124227 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 280 124 124 59 50 232 3124227 = 10697752 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 280 124 124 59 50 182 10697752 = 25742415 := by decide +kernel
private theorem hTR_o6_4 : triRankChunk 280 124 124 59 50 132 25742415 = 50203290 := by decide +kernel
private theorem hTR_o6_5 : triRankChunk 280 124 124 59 50 82 50203290 = 82069729 := by decide +kernel
private theorem hTR_o6_6 : triRankChunk 280 124 124 59 50 32 82069729 = 100845508 := by decide +kernel
private theorem hTR_o6_7 : triRankChunk 280 124 124 59 32 0 100845508 = 102381900 := by decide +kernel
private theorem hTR_o6 : triRankFastB 280 381 124 124 59 = 102381900 := by
  apply triRankFastB_of_chunk
  rw [show 381 + 1 = 50 + 332 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 332 = 50 + 282 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 282 = 50 + 232 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  rw [show 232 = 50 + 182 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_3]
  rw [show 182 = 50 + 132 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_4]
  rw [show 132 = 50 + 82 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_5]
  rw [show 82 = 50 + 32 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_6]
  exact hTR_o6_7
private theorem hPK_o6_0 : pluckerChunk 381 124 124 59 505 7 62 cML_o6 rIL_o6 3960 28 601 0 0 = (772775, 7718401) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 381 124 124 59 505 7 62 cML_o6 rIL_o6 3960 28 573 772775 7718401 = (5528183, 68212117) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 381 124 124 59 505 7 62 cML_o6 rIL_o6 3960 28 545 5528183 68212117 = (17512376, 257731665) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 381 124 124 59 505 7 62 cML_o6 rIL_o6 3960 28 517 17512376 257731665 = (39408071, 674660927) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 381 124 124 59 505 7 62 cML_o6 rIL_o6 3960 28 489 39408071 674660927 = (71045531, 1431199597) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 381 124 124 59 505 7 62 cML_o6 rIL_o6 3960 28 461 71045531 1431199597 = (102305875, 2627772203) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 381 124 124 59 505 7 62 cML_o6 rIL_o6 3960 28 433 102305875 2627772203 = (131212077, 4335835698) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 381 124 124 59 505 7 62 cML_o6 rIL_o6 3960 28 405 131212077 4335835698 = (157271652, 6536720840) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 381 124 124 59 505 7 62 cML_o6 rIL_o6 3960 28 377 157271652 6536720840 = (180260065, 9111830559) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 381 124 124 59 505 7 62 cML_o6 rIL_o6 3960 28 349 180260065 9111830559 = (200143873, 11893873039) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 381 124 124 59 505 7 62 cML_o6 rIL_o6 3960 28 321 200143873 11893873039 = (216923041, 14708994047) := by decide +kernel
private theorem hPK_o6_11 : pluckerChunk 381 124 124 59 505 7 62 cML_o6 rIL_o6 3960 28 293 216923041 14708994047 = (230597569, 17383333743) := by decide +kernel
private theorem hPK_o6_12 : pluckerChunk 381 124 124 59 505 7 62 cML_o6 rIL_o6 3960 28 265 230597569 17383333743 = (241167457, 19743032287) := by decide +kernel
private theorem hPK_o6_13 : pluckerChunk 381 124 124 59 505 7 62 cML_o6 rIL_o6 3960 28 237 241167457 19743032287 = (248638771, 21615847953) := by decide +kernel
private theorem hPK_o6_14 : pluckerChunk 381 124 124 59 505 7 62 cML_o6 rIL_o6 3960 28 209 248638771 21615847953 = (253181764, 22877908468) := by decide +kernel
private theorem hPK_o6_15 : pluckerChunk 381 124 124 59 505 7 62 cML_o6 rIL_o6 3960 28 181 253181764 22877908468 = (255309057, 23527187601) := by decide +kernel
private theorem hPK_o6_16 : pluckerChunk 381 124 124 59 505 7 62 cML_o6 rIL_o6 3960 28 153 255309057 23527187601 = (255843850, 23705730071) := by decide +kernel
private theorem hPK_o6_17 : pluckerChunk 381 124 124 59 505 7 62 cML_o6 rIL_o6 3960 28 125 255843850 23705730071 = (255854775, 23709706403) := by decide +kernel
private theorem hPK_o6_18 : pluckerChunk 381 124 124 59 505 7 62 cML_o6 rIL_o6 3960 28 97 255854775 23709706403 = (255854775, 23709706403) := by decide +kernel
private theorem hPK_o6_19 : pluckerChunk 381 124 124 59 505 7 62 cML_o6 rIL_o6 3960 28 69 255854775 23709706403 = (255854775, 23709706403) := by decide +kernel
private theorem hPK_o6_20 : pluckerChunk 381 124 124 59 505 7 62 cML_o6 rIL_o6 3960 28 41 255854775 23709706403 = (255854775, 23709706403) := by decide +kernel
private theorem hPK_o6_21 : pluckerChunk 381 124 124 59 505 7 62 cML_o6 rIL_o6 3960 28 13 255854775 23709706403 = (255854775, 23709706403) := by decide +kernel
private theorem hPK_o6_22 : pluckerChunk 381 124 124 59 505 7 62 cML_o6 rIL_o6 3960 13 0 255854775 23709706403 = (255854775, 23709706403) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 381 124 124 59 505 7 = (255854775, 23709706403) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 124 + 505 = 28 + 601 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 601 = 28 + 573 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 573 = 28 + 545 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 545 = 28 + 517 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 517 = 28 + 489 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 489 = 28 + 461 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 461 = 28 + 433 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 433 = 28 + 405 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 405 = 28 + 377 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 377 = 28 + 349 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  rw [show 349 = 28 + 321 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_10]
  rw [show 321 = 28 + 293 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_11]
  rw [show 293 = 28 + 265 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_12]
  rw [show 265 = 28 + 237 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_13]
  rw [show 237 = 28 + 209 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_14]
  rw [show 209 = 28 + 181 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_15]
  rw [show 181 = 28 + 153 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_16]
  rw [show 153 = 28 + 125 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_17]
  rw [show 125 = 28 + 97 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_18]
  rw [show 97 = 28 + 69 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_19]
  rw [show 69 = 28 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_20]
  rw [show 41 = 28 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_21]
  exact hPK_o6_22
private theorem row_o6_ok : rowCheck cell16.lo cell16.hi 1 (cell16.ones 6) = true := by
  change rowCheck 3001 3100 1 ⟨280, 381, 124, 124, 59, 7, 126141⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2015, 2077, 2139, 2201, 2263, 2325, 2387, 2449, 2511, 2572, 2632, 2691, 2749, 2806, 2862, 2917, 2971, 3024, 3076, 3127, 3177, 3226, 3274, 3321, 3367, 3412, 3456, 3499, 3541, 3582, 3622, 3661, 3699, 3736, 3772, 3807, 3841, 3874, 3906, 3937, 3967, 3996, 4024, 4051, 4077, 4102, 4126, 4149, 4171, 4192, 4212, 4231, 4249, 4266, 4282, 4297, 4311, 4324, 4336, 4347, 4357, 4366, 4374, 4381, 4387, 4392, 4396, 4399, 4401]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101, 2148, 2196, 2244, 2293, 2342, 2392, 2442, 2493, 2544, 2596, 2648, 2701, 2754, 2808, 2862, 2917, 2972, 3028, 3084, 3141, 3198, 3256, 3314, 3373, 3432, 3492, 3552, 3613, 3674, 3736, 3798, 3861, 3924, 3988, 4052, 4117, 4182, 4248, 4314, 4381]
private theorem hMF_o7 : cFastB 131 131 61 536 131 131 = 4402 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 4402 = 66 := by decide +kernel
private theorem hML_o7 : buildCMid 131 131 61 536 (nmin (405 + 1) 131) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 8 4402 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 405 131 131 61 = (1498881, 350982465, 127112400) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 298 131 131 61 50 356 0 = 444625 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 298 131 131 61 50 306 444625 = 3254238 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 298 131 131 61 50 256 3254238 = 11150727 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 298 131 131 61 50 206 11150727 = 26894324 := by decide +kernel
private theorem hTR_o7_4 : triRankChunk 298 131 131 61 50 156 26894324 = 52793293 := by decide +kernel
private theorem hTR_o7_5 : triRankChunk 298 131 131 61 50 106 52793293 = 89115993 := by decide +kernel
private theorem hTR_o7_6 : triRankChunk 298 131 131 61 50 56 89115993 = 121296338 := by decide +kernel
private theorem hTR_o7_7 : triRankChunk 298 131 131 61 50 6 121296338 = 129202138 := by decide +kernel
private theorem hTR_o7_8 : triRankChunk 298 131 131 61 6 0 129202138 = 129218616 := by decide +kernel
private theorem hTR_o7 : triRankFastB 298 405 131 131 61 = 129218616 := by
  apply triRankFastB_of_chunk
  rw [show 405 + 1 = 50 + 356 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 356 = 50 + 306 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 306 = 50 + 256 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  rw [show 256 = 50 + 206 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_3]
  rw [show 206 = 50 + 156 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_4]
  rw [show 156 = 50 + 106 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_5]
  rw [show 106 = 50 + 56 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_6]
  rw [show 56 = 50 + 6 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_7]
  exact hTR_o7_8
private theorem hPK_o7_0 : pluckerChunk 405 131 131 61 536 8 66 cML_o7 rIL_o7 4402 28 639 0 0 = (821880, 9030296) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 405 131 131 61 536 8 66 cML_o7 rIL_o7 4402 28 611 821880 9030296 = (5892365, 78584721) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 405 131 131 61 536 8 66 cML_o7 rIL_o7 4402 28 583 5892365 78584721 = (18710055, 293966248) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 405 131 131 61 536 8 66 cML_o7 rIL_o7 4402 28 555 18710055 293966248 = (42210115, 764403969) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 405 131 131 61 536 8 66 cML_o7 rIL_o7 4402 28 527 42210115 764403969 = (77939576, 1616324495) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 405 131 131 61 536 8 66 cML_o7 rIL_o7 4402 28 499 77939576 1616324495 = (115517196, 2967941542) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 405 131 131 61 536 8 66 cML_o7 rIL_o7 4402 28 471 115517196 2967941542 = (150658984, 4912455399) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 405 131 131 61 536 8 66 cML_o7 rIL_o7 4402 28 443 150658984 4912455399 = (182779091, 7466145167) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 405 131 131 61 536 8 66 cML_o7 rIL_o7 4402 28 415 182779091 7466145167 = (211543958, 10530865176) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 405 131 131 61 536 8 66 cML_o7 rIL_o7 4402 28 387 211543958 10530865176 = (236860186, 13934331550) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 405 131 131 61 536 8 66 cML_o7 rIL_o7 4402 28 359 236860186 13934331550 = (258725246, 17483751284) := by decide +kernel
private theorem hPK_o7_11 : pluckerChunk 405 131 131 61 536 8 66 cML_o7 rIL_o7 4402 28 331 258725246 17483751284 = (277139138, 20985858970) := by decide +kernel
private theorem hPK_o7_12 : pluckerChunk 405 131 131 61 536 8 66 cML_o7 rIL_o7 4402 28 303 277139138 20985858970 = (292101862, 24247389200) := by decide +kernel
private theorem hPK_o7_13 : pluckerChunk 405 131 131 61 536 8 66 cML_o7 rIL_o7 4402 28 275 292101862 24247389200 = (303613418, 27075076566) := by decide +kernel
private theorem hPK_o7_14 : pluckerChunk 405 131 131 61 536 8 66 cML_o7 rIL_o7 4402 28 247 303613418 27075076566 = (311689476, 29280178102) := by decide +kernel
private theorem hPK_o7_15 : pluckerChunk 405 131 131 61 536 8 66 cML_o7 rIL_o7 4402 28 219 311689476 29280178102 = (316570100, 30745572867) := by decide +kernel
private theorem hPK_o7_16 : pluckerChunk 405 131 131 61 536 8 66 cML_o7 rIL_o7 4402 28 191 316570100 30745572867 = (318846668, 31492038994) := by decide +kernel
private theorem hPK_o7_17 : pluckerChunk 405 131 131 61 536 8 66 cML_o7 rIL_o7 4402 28 163 318846668 31492038994 = (319419212, 31696402293) := by decide +kernel
private theorem hPK_o7_18 : pluckerChunk 405 131 131 61 536 8 66 cML_o7 rIL_o7 4402 28 135 319419212 31696402293 = (319431222, 31701055967) := by decide +kernel
private theorem hPK_o7_19 : pluckerChunk 405 131 131 61 536 8 66 cML_o7 rIL_o7 4402 28 107 319431222 31701055967 = (319431222, 31701055967) := by decide +kernel
private theorem hPK_o7_20 : pluckerChunk 405 131 131 61 536 8 66 cML_o7 rIL_o7 4402 28 79 319431222 31701055967 = (319431222, 31701055967) := by decide +kernel
private theorem hPK_o7_21 : pluckerChunk 405 131 131 61 536 8 66 cML_o7 rIL_o7 4402 28 51 319431222 31701055967 = (319431222, 31701055967) := by decide +kernel
private theorem hPK_o7_22 : pluckerChunk 405 131 131 61 536 8 66 cML_o7 rIL_o7 4402 28 23 319431222 31701055967 = (319431222, 31701055967) := by decide +kernel
private theorem hPK_o7_23 : pluckerChunk 405 131 131 61 536 8 66 cML_o7 rIL_o7 4402 23 0 319431222 31701055967 = (319431222, 31701055967) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 405 131 131 61 536 8 = (319431222, 31701055967) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 131 + 536 = 28 + 639 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 639 = 28 + 611 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 611 = 28 + 583 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 583 = 28 + 555 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 555 = 28 + 527 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 527 = 28 + 499 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 499 = 28 + 471 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 471 = 28 + 443 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 443 = 28 + 415 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 415 = 28 + 387 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  rw [show 387 = 28 + 359 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_10]
  rw [show 359 = 28 + 331 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_11]
  rw [show 331 = 28 + 303 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_12]
  rw [show 303 = 28 + 275 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_13]
  rw [show 275 = 28 + 247 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_14]
  rw [show 247 = 28 + 219 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_15]
  rw [show 219 = 28 + 191 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_16]
  rw [show 191 = 28 + 163 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_17]
  rw [show 163 = 28 + 135 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_18]
  rw [show 135 = 28 + 107 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_19]
  rw [show 107 = 28 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_20]
  rw [show 79 = 28 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_21]
  rw [show 51 = 28 + 23 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_22]
  exact hPK_o7_23
private theorem row_o7_ok : rowCheck cell16.lo cell16.hi 1 (cell16.ones 7) = true := by
  change rowCheck 3001 3100 1 ⟨298, 405, 131, 131, 61, 8, 216296⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2080, 2145, 2210, 2275, 2340, 2405, 2470, 2535, 2600, 2665, 2730, 2794, 2857, 2919, 2980, 3040, 3099, 3157, 3214, 3270, 3325, 3379, 3432, 3484, 3535, 3585, 3634, 3682, 3729, 3775, 3820, 3864, 3907, 3949, 3990, 4030, 4069, 4107, 4144, 4180, 4215, 4249, 4282, 4314, 4345, 4375, 4404, 4432, 4459, 4485, 4510, 4534, 4557, 4579, 4600, 4620, 4639, 4657, 4674, 4690, 4705, 4719, 4732, 4744, 4755, 4765, 4774, 4782, 4789, 4795, 4800, 4804, 4807, 4809]
private def rIL_o9 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138, 1172, 1207, 1242, 1278, 1314, 1351, 1388, 1426, 1464, 1503, 1542, 1582, 1622, 1663, 1704, 1746, 1788, 1831, 1874, 1918, 1962, 2007, 2052, 2098, 2144, 2191, 2238, 2286, 2334, 2383, 2432, 2482, 2532, 2583, 2634, 2686, 2738, 2791, 2844, 2898, 2952, 3007, 3062, 3118, 3174, 3231, 3288, 3346, 3404, 3463, 3522, 3582, 3642, 3703, 3764, 3826, 3888, 3951, 4014, 4078, 4142, 4207, 4272, 4338, 4404, 4471, 4538, 4606, 4674, 4743]
private theorem hMF_o9 : cFastB 137 137 64 560 137 137 = 4810 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 4810 = 69 := by decide +kernel
private theorem hML_o9 : buildCMid 137 137 64 560 (nmin (423 + 1) 137) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 3 4810 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 423 137 137 64 = (1709955, 418277600, 151695115) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 311 137 137 64 50 374 0 = 468189 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 311 137 137 64 50 324 468189 = 3387156 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 311 137 137 64 50 274 3387156 = 11594670 := by decide +kernel
private theorem hTR_o9_3 : triRankChunk 311 137 137 64 50 224 11594670 = 27982838 := by decide +kernel
private theorem hTR_o9_4 : triRankChunk 311 137 137 64 50 174 27982838 = 55136549 := by decide +kernel
private theorem hTR_o9_5 : triRankChunk 311 137 137 64 50 124 55136549 = 94134079 := by decide +kernel
private theorem hTR_o9_6 : triRankChunk 311 137 137 64 50 74 94134079 = 135648929 := by decide +kernel
private theorem hTR_o9_7 : triRankChunk 311 137 137 64 50 24 135648929 = 152859954 := by decide +kernel
private theorem hTR_o9_8 : triRankChunk 311 137 137 64 24 0 152859954 = 153623704 := by decide +kernel
private theorem hTR_o9 : triRankFastB 311 423 137 137 64 = 153623704 := by
  apply triRankFastB_of_chunk
  rw [show 423 + 1 = 50 + 374 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 374 = 50 + 324 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  rw [show 324 = 50 + 274 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_2]
  rw [show 274 = 50 + 224 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_3]
  rw [show 224 = 50 + 174 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_4]
  rw [show 174 = 50 + 124 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_5]
  rw [show 124 = 50 + 74 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_6]
  rw [show 74 = 50 + 24 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_7]
  exact hTR_o9_8
private theorem hPK_o9_0 : pluckerChunk 423 137 137 64 560 3 69 cML_o9 rIL_o9 4810 28 669 0 0 = (870985, 5214491) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 423 137 137 64 560 3 69 cML_o9 rIL_o9 4810 28 641 870985 5214491 = (6256547, 52146407) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 423 137 137 64 560 3 69 cML_o9 rIL_o9 4810 28 613 6256547 52146407 = (19907734, 213149785) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 423 137 137 64 560 3 69 cML_o9 rIL_o9 4810 28 585 19907734 213149785 = (45012159, 589678145) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 423 137 137 64 560 3 69 cML_o9 rIL_o9 4810 28 557 45012159 589678145 = (84087596, 1306328234) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 423 137 137 64 560 3 69 cML_o9 rIL_o9 4810 28 529 84087596 1306328234 = (128423829, 2494637787) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 423 137 137 64 560 3 69 cML_o9 rIL_o9 4810 28 501 128423829 2494637787 = (170642022, 4276085446) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 423 137 137 64 560 3 69 cML_o9 rIL_o9 4810 28 473 170642022 4276085446 = (210056074, 6742596855) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 423 137 137 64 560 3 69 cML_o9 rIL_o9 4810 28 445 210056074 6742596855 = (246077094, 9892190639) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 423 137 137 64 560 3 69 cML_o9 rIL_o9 4810 28 417 246077094 9892190639 = (278395483, 13601229247) := by decide +kernel
private theorem hPK_o9_10 : pluckerChunk 423 137 137 64 560 3 69 cML_o9 rIL_o9 4810 28 389 278395483 13601229247 = (306943947, 17673755873) := by decide +kernel
private theorem hPK_o9_11 : pluckerChunk 423 137 137 64 560 3 69 cML_o9 rIL_o9 4810 28 361 306943947 17673755873 = (331721371, 21898802643) := by decide +kernel
private theorem hPK_o9_12 : pluckerChunk 423 137 137 64 560 3 69 cML_o9 rIL_o9 4810 28 333 331721371 21898802643 = (352727755, 26065191317) := by decide +kernel
private theorem hPK_o9_13 : pluckerChunk 423 137 137 64 560 3 69 cML_o9 rIL_o9 4810 28 305 352727755 26065191317 = (369963099, 29961743655) := by decide +kernel
private theorem hPK_o9_14 : pluckerChunk 423 137 137 64 560 3 69 cML_o9 rIL_o9 4810 28 277 369963099 29961743655 = (383427403, 33377281417) := by decide +kernel
private theorem hPK_o9_15 : pluckerChunk 423 137 137 64 560 3 69 cML_o9 rIL_o9 4810 28 249 383427403 33377281417 = (393144133, 36107597359) := by decide +kernel
private theorem hPK_o9_16 : pluckerChunk 423 137 137 64 560 3 69 cML_o9 rIL_o9 4810 28 221 393144133 36107597359 = (399341296, 38016781807) := by decide +kernel
private theorem hPK_o9_17 : pluckerChunk 423 137 137 64 560 3 69 cML_o9 rIL_o9 4810 28 193 399341296 38016781807 = (402556711, 39095416224) := by decide +kernel
private theorem hPK_o9_18 : pluckerChunk 423 137 137 64 560 3 69 cML_o9 rIL_o9 4810 28 165 402556711 39095416224 = (403635530, 39488328289) := by decide +kernel
private theorem hPK_o9_19 : pluckerChunk 423 137 137 64 560 3 69 cML_o9 rIL_o9 4810 28 137 403635530 39488328289 = (403724235, 39523239809) := by decide +kernel
private theorem hPK_o9_20 : pluckerChunk 423 137 137 64 560 3 69 cML_o9 rIL_o9 4810 28 109 403724235 39523239809 = (403724235, 39523239809) := by decide +kernel
private theorem hPK_o9_21 : pluckerChunk 423 137 137 64 560 3 69 cML_o9 rIL_o9 4810 28 81 403724235 39523239809 = (403724235, 39523239809) := by decide +kernel
private theorem hPK_o9_22 : pluckerChunk 423 137 137 64 560 3 69 cML_o9 rIL_o9 4810 28 53 403724235 39523239809 = (403724235, 39523239809) := by decide +kernel
private theorem hPK_o9_23 : pluckerChunk 423 137 137 64 560 3 69 cML_o9 rIL_o9 4810 28 25 403724235 39523239809 = (403724235, 39523239809) := by decide +kernel
private theorem hPK_o9_24 : pluckerChunk 423 137 137 64 560 3 69 cML_o9 rIL_o9 4810 25 0 403724235 39523239809 = (403724235, 39523239809) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 423 137 137 64 560 3 = (403724235, 39523239809) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 137 + 560 = 28 + 669 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 669 = 28 + 641 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 641 = 28 + 613 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 613 = 28 + 585 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 585 = 28 + 557 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 557 = 28 + 529 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 529 = 28 + 501 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 501 = 28 + 473 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  rw [show 473 = 28 + 445 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_8]
  rw [show 445 = 28 + 417 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_9]
  rw [show 417 = 28 + 389 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_10]
  rw [show 389 = 28 + 361 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_11]
  rw [show 361 = 28 + 333 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_12]
  rw [show 333 = 28 + 305 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_13]
  rw [show 305 = 28 + 277 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_14]
  rw [show 277 = 28 + 249 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_15]
  rw [show 249 = 28 + 221 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_16]
  rw [show 221 = 28 + 193 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_17]
  rw [show 193 = 28 + 165 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_18]
  rw [show 165 = 28 + 137 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_19]
  rw [show 137 = 28 + 109 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_20]
  rw [show 109 = 28 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_21]
  rw [show 81 = 28 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_22]
  rw [show 53 = 28 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_23]
  exact hPK_o9_24
private theorem row_o9_ok : rowCheck cell16.lo cell16.hi 1 (cell16.ones 9) = true := by
  change rowCheck 3001 3100 1 ⟨311, 423, 137, 137, 64, 3, 1580⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 160, 172, 183, 193, 202, 210, 217, 223, 228, 232, 235]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222]
private theorem hMF_h0 : cFastB 29 28 13 113 28 29 = 237 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 237 = 15 := by decide +kernel
private theorem hML_h0 : buildCMid 29 28 13 113 (nmin (84 + 1) 28) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 237 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 84 29 28 13 = (16723, 818412, 309078) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 62 29 28 13 80 5 0 = 299735 := by decide +kernel
private theorem hTR_h0_1 : triRankChunk 62 29 28 13 5 0 299735 = 301800 := by decide +kernel
private theorem hTR_h0 : triRankFastB 62 84 29 28 13 = 301800 := by
  apply triRankFastB_of_chunk
  rw [show 84 + 1 = 80 + 5 by decide, triRankChunk_add, Nat.zero_add, hTR_h0_0]
  exact hTR_h0_1
private theorem hPK_h0_0 : pluckerChunk 84 29 28 13 113 1 15 cML_h0 rIL_h0 237 40 102 0 0 = (330254, 1951238) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 84 29 28 13 113 1 15 cML_h0 rIL_h0 237 40 62 330254 1951238 = (716589, 12208895) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 84 29 28 13 113 1 15 cML_h0 rIL_h0 237 40 22 716589 12208895 = (774179, 15526518) := by decide +kernel
private theorem hPK_h0_3 : pluckerChunk 84 29 28 13 113 1 15 cML_h0 rIL_h0 237 22 0 774179 15526518 = (774179, 15526518) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 84 29 28 13 113 1 = (774179, 15526518) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 29 + 113 = 40 + 102 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 102 = 40 + 62 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  rw [show 62 = 40 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_2]
  exact hPK_h0_3
private theorem row_h0_ok : rowCheck cell16.lo cell16.hi 2 (cell16.h0) = true := by
  change rowCheck 3001 3100 2 ⟨62, 84, 29, 28, 13, 1, 64⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

theorem window16_ok : windowCheck cell16 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o6_ok row_o7_ok row_o7_ok row_o9_ok
    row_h0_ok row_h0_ok

private def cML_z0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 624, 656, 687, 717, 746, 774, 801, 827, 852, 876, 899, 921, 942, 962, 981, 999, 1016, 1032, 1047, 1061, 1074, 1086, 1097, 1107, 1116, 1124, 1131, 1137, 1142, 1146, 1149, 1151]
private def rIL_z0 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126]
private theorem hMF_z0 : cFastB 66 66 31 269 66 66 = 1152 := by decide +kernel
private theorem hsB_z0 : Nat.sqrt 1152 = 33 := by decide +kernel
private theorem hML_z0 : buildCMid 66 66 31 269 (nmin (203 + 1) 66) 0 = cML_z0 := by decide +kernel
private theorem hRL_z0 : buildRInf 4 1152 200 1 = rIL_z0 := by decide +kernel
private theorem hPK_z0_0 : pluckerChunk 203 66 66 31 269 4 33 cML_z0 rIL_z0 1152 40 295 0 0 = (1079701, 8647749) := by decide +kernel
private theorem hPK_z0_1 : pluckerChunk 203 66 66 31 269 4 33 cML_z0 rIL_z0 1152 40 255 1079701 8647749 = (6851163, 83933523) := by decide +kernel
private theorem hPK_z0_2 : pluckerChunk 203 66 66 31 269 4 33 cML_z0 rIL_z0 1152 40 215 6851163 83933523 = (13088813, 301412801) := by decide +kernel
private theorem hPK_z0_3 : pluckerChunk 203 66 66 31 269 4 33 cML_z0 rIL_z0 1152 40 175 13088813 301412801 = (17551493, 625344281) := by decide +kernel
private theorem hPK_z0_4 : pluckerChunk 203 66 66 31 269 4 33 cML_z0 rIL_z0 1152 40 135 17551493 625344281 = (20170973, 917374961) := by decide +kernel
private theorem hPK_z0_5 : pluckerChunk 203 66 66 31 269 4 33 cML_z0 rIL_z0 1152 40 95 20170973 917374961 = (21050048, 1047351493) := by decide +kernel
private theorem hPK_z0_6 : pluckerChunk 203 66 66 31 269 4 33 cML_z0 rIL_z0 1152 40 55 21050048 1047351493 = (21085280, 1053709567) := by decide +kernel
private theorem hPK_z0_7 : pluckerChunk 203 66 66 31 269 4 33 cML_z0 rIL_z0 1152 40 15 21085280 1053709567 = (21085280, 1053709567) := by decide +kernel
private theorem hPK_z0_8 : pluckerChunk 203 66 66 31 269 4 33 cML_z0 rIL_z0 1152 15 0 21085280 1053709567 = (21085280, 1053709567) := by decide +kernel
private theorem hPK_z0 : pluckerUGFast 203 66 66 31 269 4 = (21085280, 1053709567) := by
  apply pluckerUGFast_of_chunk hMF_z0 hsB_z0 hML_z0 hRL_z0
  rw [show 66 + 269 = 40 + 295 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_0]
  rw [show 295 = 40 + 255 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_1]
  rw [show 255 = 40 + 215 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_2]
  rw [show 215 = 40 + 175 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_3]
  rw [show 175 = 40 + 135 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_4]
  rw [show 135 = 40 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_5]
  rw [show 95 = 40 + 55 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_6]
  rw [show 55 = 40 + 15 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_7]
  exact hPK_z0_8
private def cML_v0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 624, 656, 687, 717, 746, 774, 801, 827, 852, 876, 899, 921, 942, 962, 981, 999, 1016, 1032, 1047, 1061, 1074, 1086, 1097, 1107, 1116, 1124, 1131, 1137, 1142, 1146, 1149, 1151]
private def rIL_v0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027, 1083, 1141]
private theorem hMF_v0 : cFastB 66 66 31 269 66 66 = 1152 := by decide +kernel
private theorem hsB_v0 : Nat.sqrt 1152 = 33 := by decide +kernel
private theorem hML_v0 : buildCMid 66 66 31 269 (nmin (203 + 1) 66) 0 = cML_v0 := by decide +kernel
private theorem hRL_v0 : buildRInf 59 1152 200 1 = rIL_v0 := by decide +kernel
private theorem hTS_v0 : triStatsFast 203 66 66 31 = (196992, 23133792, 8398608) := by decide +kernel
private theorem hTR_v0_0 : triRankChunk 149 66 66 31 80 124 0 = 883101 := by decide +kernel
private theorem hTR_v0_1 : triRankChunk 149 66 66 31 80 44 883101 = 6762717 := by decide +kernel
private theorem hTR_v0_2 : triRankChunk 149 66 66 31 44 0 6762717 = 8482467 := by decide +kernel
private theorem hTR_v0 : triRankFastB 149 203 66 66 31 = 8482467 := by
  apply triRankFastB_of_chunk
  rw [show 203 + 1 = 80 + 124 by decide, triRankChunk_add, Nat.zero_add, hTR_v0_0]
  rw [show 124 = 80 + 44 by decide, triRankChunk_add, Nat.zero_add, hTR_v0_1]
  exact hTR_v0_2
private theorem hPK_v0_0 : pluckerChunk 203 66 66 31 269 59 33 cML_v0 rIL_v0 1152 40 295 0 0 = (752451, 47423409) := by decide +kernel
private theorem hPK_v0_1 : pluckerChunk 203 66 66 31 269 59 33 cML_v0 rIL_v0 1152 40 255 752451 47423409 = (4501516, 307876006) := by decide +kernel
private theorem hPK_v0_2 : pluckerChunk 203 66 66 31 269 59 33 cML_v0 rIL_v0 1152 40 215 4501516 307876006 = (7732796, 630172886) := by decide +kernel
private theorem hPK_v0_3 : pluckerChunk 203 66 66 31 269 59 33 cML_v0 rIL_v0 1152 40 175 7732796 630172886 = (9124972, 822648280) := by decide +kernel
private theorem hPK_v0_4 : pluckerChunk 203 66 66 31 269 59 33 cML_v0 rIL_v0 1152 40 135 9124972 822648280 = (9228988, 840615098) := by decide +kernel
private theorem hPK_v0_5 : pluckerChunk 203 66 66 31 269 59 33 cML_v0 rIL_v0 1152 40 95 9228988 840615098 = (9228988, 840615098) := by decide +kernel
private theorem hPK_v0_6 : pluckerChunk 203 66 66 31 269 59 33 cML_v0 rIL_v0 1152 40 55 9228988 840615098 = (9228988, 840615098) := by decide +kernel
private theorem hPK_v0_7 : pluckerChunk 203 66 66 31 269 59 33 cML_v0 rIL_v0 1152 40 15 9228988 840615098 = (9228988, 840615098) := by decide +kernel
private theorem hPK_v0_8 : pluckerChunk 203 66 66 31 269 59 33 cML_v0 rIL_v0 1152 15 0 9228988 840615098 = (9228988, 840615098) := by decide +kernel
private theorem hPK_v0 : pluckerUGFast 203 66 66 31 269 59 = (9228988, 840615098) := by
  apply pluckerUGFast_of_chunk hMF_v0 hsB_v0 hML_v0 hRL_v0
  rw [show 66 + 269 = 40 + 295 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_0]
  rw [show 295 = 40 + 255 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_1]
  rw [show 255 = 40 + 215 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_2]
  rw [show 215 = 40 + 175 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_3]
  rw [show 175 = 40 + 135 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_4]
  rw [show 135 = 40 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_5]
  rw [show 95 = 40 + 55 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_6]
  rw [show 55 = 40 + 15 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_7]
  exact hPK_v0_8

theorem proof16stage0 :
    skewCheck cell16.lo cell16.hi 25000 4 ⟨149, 203, 66, 66, 31, 59, 119⟩ = true := by
  change skewCheck 3001 3100 25000 4 ⟨149, 203, 66, 66, 31, 59, 119⟩ = true
  exact skewCheck_of_vals hTS_v0 hTR_v0 hPK_z0 hPK_v0 (by decide +kernel)

private def cML_z1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 573, 599, 624, 648, 671, 693, 714, 734, 753, 771, 788, 804, 819, 833, 846, 858, 869, 879, 888, 896, 903, 909, 914, 918, 921, 923]
private def rIL_z1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916]
private theorem hMF_z1 : cFastB 59 59 27 245 59 59 = 924 := by decide +kernel
private theorem hsB_z1 : Nat.sqrt 924 = 30 := by decide +kernel
private theorem hML_z1 : buildCMid 59 59 27 245 (nmin (186 + 1) 59) 0 = cML_z1 := by decide +kernel
private theorem hRL_z1 : buildRInf 8 924 200 1 = rIL_z1 := by decide +kernel
private theorem hPK_z1_0 : pluckerChunk 186 59 59 27 245 8 30 cML_z1 rIL_z1 924 40 264 0 0 = (954751, 11470534) := by decide +kernel
private theorem hPK_z1_1 : pluckerChunk 186 59 59 27 245 8 30 cML_z1 rIL_z1 924 40 224 954751 11470534 = (5416466, 97393085) := by decide +kernel
private theorem hPK_z1_2 : pluckerChunk 186 59 59 27 245 8 30 cML_z1 rIL_z1 924 40 184 5416466 97393085 = (9374941, 292313052) := by decide +kernel
private theorem hPK_z1_3 : pluckerChunk 186 59 59 27 245 8 30 cML_z1 rIL_z1 924 40 144 9374941 292313052 = (11858381, 511851332) := by decide +kernel
private theorem hPK_z1_4 : pluckerChunk 186 59 59 27 245 8 30 cML_z1 rIL_z1 924 40 104 11858381 511851332 = (12876697, 640019082) := by decide +kernel
private theorem hPK_z1_5 : pluckerChunk 186 59 59 27 245 8 30 cML_z1 rIL_z1 924 40 64 12876697 640019082 = (12954411, 652319856) := by decide +kernel
private theorem hPK_z1_6 : pluckerChunk 186 59 59 27 245 8 30 cML_z1 rIL_z1 924 40 24 12954411 652319856 = (12954411, 652319856) := by decide +kernel
private theorem hPK_z1_7 : pluckerChunk 186 59 59 27 245 8 30 cML_z1 rIL_z1 924 24 0 12954411 652319856 = (12954411, 652319856) := by decide +kernel
private theorem hPK_z1 : pluckerUGFast 186 59 59 27 245 8 = (12954411, 652319856) := by
  apply pluckerUGFast_of_chunk hMF_z1 hsB_z1 hML_z1 hRL_z1
  rw [show 59 + 245 = 40 + 264 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_0]
  rw [show 264 = 40 + 224 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_1]
  rw [show 224 = 40 + 184 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_2]
  rw [show 184 = 40 + 144 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_3]
  rw [show 144 = 40 + 104 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_4]
  rw [show 104 = 40 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_5]
  rw [show 64 = 40 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_6]
  exact hPK_z1_7
private def cML_v1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 573, 599, 624, 648, 671, 693, 714, 734, 753, 771, 788, 804, 819, 833, 846, 858, 869, 879, 888, 896, 903, 909, 914, 918, 921, 923]
private def rIL_v1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919]
private theorem hMF_v1 : cFastB 59 59 27 245 59 59 = 924 := by decide +kernel
private theorem hsB_v1 : Nat.sqrt 924 = 30 := by decide +kernel
private theorem hML_v1 : buildCMid 59 59 27 245 (nmin (186 + 1) 59) 0 = cML_v1 := by decide +kernel
private theorem hRL_v1 : buildRInf 41 924 200 1 = rIL_v1 := by decide +kernel
private theorem hTS_v1 : triStatsFast 186 59 59 27 = (145530, 15608824, 5538218) := by decide +kernel
private theorem hTR_v1_0 : triRankChunk 137 59 59 27 80 107 0 = 775054 := by decide +kernel
private theorem hTR_v1_1 : triRankChunk 137 59 59 27 80 27 775054 = 5388670 := by decide +kernel
private theorem hTR_v1_2 : triRankChunk 137 59 59 27 27 0 5388670 = 5818015 := by decide +kernel
private theorem hTR_v1 : triRankFastB 137 186 59 59 27 = 5818015 := by
  apply triRankFastB_of_chunk
  rw [show 186 + 1 = 80 + 107 by decide, triRankChunk_add, Nat.zero_add, hTR_v1_0]
  rw [show 107 = 80 + 27 by decide, triRankChunk_add, Nat.zero_add, hTR_v1_1]
  exact hTR_v1_2
private theorem hPK_v1_0 : pluckerChunk 186 59 59 27 245 41 30 cML_v1 rIL_v1 924 40 264 0 0 = (758401, 34146880) := by decide +kernel
private theorem hPK_v1_1 : pluckerChunk 186 59 59 27 245 41 30 cML_v1 rIL_v1 924 40 224 758401 34146880 = (4109048, 214767128) := by decide +kernel
private theorem hPK_v1_2 : pluckerChunk 186 59 59 27 245 41 30 cML_v1 rIL_v1 924 40 184 4109048 214767128 = (6636848, 436697728) := by decide +kernel
private theorem hPK_v1_3 : pluckerChunk 186 59 59 27 245 41 30 cML_v1 rIL_v1 924 40 144 6636848 436697728 = (7689412, 569294349) := by decide +kernel
private theorem hPK_v1_4 : pluckerChunk 186 59 59 27 245 41 30 cML_v1 rIL_v1 924 40 104 7689412 569294349 = (7750337, 579026355) := by decide +kernel
private theorem hPK_v1_5 : pluckerChunk 186 59 59 27 245 41 30 cML_v1 rIL_v1 924 40 64 7750337 579026355 = (7750337, 579026355) := by decide +kernel
private theorem hPK_v1_6 : pluckerChunk 186 59 59 27 245 41 30 cML_v1 rIL_v1 924 40 24 7750337 579026355 = (7750337, 579026355) := by decide +kernel
private theorem hPK_v1_7 : pluckerChunk 186 59 59 27 245 41 30 cML_v1 rIL_v1 924 24 0 7750337 579026355 = (7750337, 579026355) := by decide +kernel
private theorem hPK_v1 : pluckerUGFast 186 59 59 27 245 41 = (7750337, 579026355) := by
  apply pluckerUGFast_of_chunk hMF_v1 hsB_v1 hML_v1 hRL_v1
  rw [show 59 + 245 = 40 + 264 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_0]
  rw [show 264 = 40 + 224 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_1]
  rw [show 224 = 40 + 184 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_2]
  rw [show 184 = 40 + 144 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_3]
  rw [show 144 = 40 + 104 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_4]
  rw [show 104 = 40 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_5]
  rw [show 64 = 40 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_6]
  exact hPK_v1_7

theorem proof16stage1 :
    skewCheck cell16.lo cell16.hi 25000 8 ⟨137, 186, 59, 59, 27, 41, 124⟩ = true := by
  change skewCheck 3001 3100 25000 8 ⟨137, 186, 59, 59, 27, 41, 124⟩ = true
  exact skewCheck_of_vals hTS_v1 hTR_v1 hPK_z1 hPK_v1 (by decide +kernel)

private def cML_z2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 545, 571, 596, 620, 643, 665, 686, 706, 725, 743, 760, 776, 791, 805, 818, 830, 841, 851, 860, 868, 875, 881, 886, 890, 893, 895]
private def rIL_z2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442, 468, 495, 522, 550, 578, 607, 636, 666, 696, 727, 758, 790, 822, 855, 888]
private theorem hMF_z2 : cFastB 58 58 27 240 58 58 = 896 := by decide +kernel
private theorem hsB_z2 : Nat.sqrt 896 = 29 := by decide +kernel
private theorem hML_z2 : buildCMid 58 58 27 240 (nmin (182 + 1) 58) 0 = cML_z2 := by decide +kernel
private theorem hRL_z2 : buildRInf 12 896 200 1 = rIL_z2 := by decide +kernel
private theorem hPK_z2_0 : pluckerChunk 182 58 58 27 240 12 29 cML_z2 rIL_z2 896 40 258 0 0 = (907151, 14529226) := by decide +kernel
private theorem hPK_z2_1 : pluckerChunk 182 58 58 27 240 12 29 cML_z2 rIL_z2 896 40 218 907151 14529226 = (5013494, 113961070) := by decide +kernel
private theorem hPK_z2_2 : pluckerChunk 182 58 58 27 240 12 29 cML_z2 rIL_z2 896 40 178 5013494 113961070 = (8457366, 309328724) := by decide +kernel
private theorem hPK_z2_3 : pluckerChunk 182 58 58 27 240 12 29 cML_z2 rIL_z2 896 40 138 8457366 309328724 = (10467806, 502086244) := by decide +kernel
private theorem hPK_z2_4 : pluckerChunk 182 58 58 27 240 12 29 cML_z2 rIL_z2 896 40 98 10467806 502086244 = (11091395, 584568240) := by decide +kernel
private theorem hPK_z2_5 : pluckerChunk 182 58 58 27 240 12 29 cML_z2 rIL_z2 896 40 58 11091395 584568240 = (11101162, 586189577) := by decide +kernel
private theorem hPK_z2_6 : pluckerChunk 182 58 58 27 240 12 29 cML_z2 rIL_z2 896 40 18 11101162 586189577 = (11101162, 586189577) := by decide +kernel
private theorem hPK_z2_7 : pluckerChunk 182 58 58 27 240 12 29 cML_z2 rIL_z2 896 18 0 11101162 586189577 = (11101162, 586189577) := by decide +kernel
private theorem hPK_z2 : pluckerUGFast 182 58 58 27 240 12 = (11101162, 586189577) := by
  apply pluckerUGFast_of_chunk hMF_z2 hsB_z2 hML_z2 hRL_z2
  rw [show 58 + 240 = 40 + 258 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_0]
  rw [show 258 = 40 + 218 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_1]
  rw [show 218 = 40 + 178 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_2]
  rw [show 178 = 40 + 138 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_3]
  rw [show 138 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_4]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_5]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_6]
  exact hPK_z2_7
private def cML_v2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 545, 571, 596, 620, 643, 665, 686, 706, 725, 743, 760, 776, 791, 805, 818, 830, 841, 851, 860, 868, 875, 881, 886, 890, 893, 895]
private def rIL_v2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 816, 864]
private theorem hMF_v2 : cFastB 58 58 27 240 58 58 = 896 := by decide +kernel
private theorem hsB_v2 : Nat.sqrt 896 = 29 := by decide +kernel
private theorem hML_v2 : buildCMid 58 58 27 240 (nmin (182 + 1) 58) 0 = cML_v2 := by decide +kernel
private theorem hRL_v2 : buildRInf 31 896 200 1 = rIL_v2 := by decide +kernel
private theorem hTS_v2 : triStatsFast 182 58 58 27 = (137984, 14489888, 5166756) := by decide +kernel
private theorem hTR_v2_0 : triRankChunk 134 58 58 27 80 103 0 = 770563 := by decide +kernel
private theorem hTR_v2_1 : triRankChunk 134 58 58 27 80 23 770563 = 5118651 := by decide +kernel
private theorem hTR_v2_2 : triRankChunk 134 58 58 27 23 0 5118651 = 5388901 := by decide +kernel
private theorem hTR_v2 : triRankFastB 134 182 58 58 27 = 5388901 := by
  apply triRankFastB_of_chunk
  rw [show 182 + 1 = 80 + 103 by decide, triRankChunk_add, Nat.zero_add, hTR_v2_0]
  rw [show 103 = 80 + 23 by decide, triRankChunk_add, Nat.zero_add, hTR_v2_1]
  exact hTR_v2_2
private theorem hPK_v2_0 : pluckerChunk 182 58 58 27 240 31 29 cML_v2 rIL_v2 896 40 258 0 0 = (794101, 27811404) := by decide +kernel
private theorem hPK_v2_1 : pluckerChunk 182 58 58 27 240 31 29 cML_v2 rIL_v2 896 40 218 794101 27811404 = (4267662, 181709664) := by decide +kernel
private theorem hPK_v2_2 : pluckerChunk 182 58 58 27 240 31 29 cML_v2 rIL_v2 896 40 178 4267662 181709664 = (6921422, 390614304) := by decide +kernel
private theorem hPK_v2_3 : pluckerChunk 182 58 58 27 240 31 29 cML_v2 rIL_v2 896 40 138 6921422 390614304 = (8141992, 533750138) := by decide +kernel
private theorem hPK_v2_4 : pluckerChunk 182 58 58 27 240 31 29 cML_v2 rIL_v2 896 40 98 8141992 533750138 = (8259702, 551507406) := by decide +kernel
private theorem hPK_v2_5 : pluckerChunk 182 58 58 27 240 31 29 cML_v2 rIL_v2 896 40 58 8259702 551507406 = (8259702, 551507406) := by decide +kernel
private theorem hPK_v2_6 : pluckerChunk 182 58 58 27 240 31 29 cML_v2 rIL_v2 896 40 18 8259702 551507406 = (8259702, 551507406) := by decide +kernel
private theorem hPK_v2_7 : pluckerChunk 182 58 58 27 240 31 29 cML_v2 rIL_v2 896 18 0 8259702 551507406 = (8259702, 551507406) := by decide +kernel
private theorem hPK_v2 : pluckerUGFast 182 58 58 27 240 31 = (8259702, 551507406) := by
  apply pluckerUGFast_of_chunk hMF_v2 hsB_v2 hML_v2 hRL_v2
  rw [show 58 + 240 = 40 + 258 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_0]
  rw [show 258 = 40 + 218 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_1]
  rw [show 218 = 40 + 178 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_2]
  rw [show 178 = 40 + 138 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_3]
  rw [show 138 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_4]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_5]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_6]
  exact hPK_v2_7

theorem proof16stage2 :
    skewCheck cell16.lo cell16.hi 25000 12 ⟨134, 182, 58, 58, 27, 31, 125⟩ = true := by
  change skewCheck 3001 3100 25000 12 ⟨134, 182, 58, 58, 27, 31, 125⟩ = true
  exact skewCheck_of_vals hTS_v2 hTR_v2 hPK_z2 hPK_v2 (by decide +kernel)

private def cML_z3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 468, 491, 513, 534, 554, 573, 591, 608, 624, 639, 653, 666, 678, 689, 699, 708, 716, 723, 729, 734, 738, 741, 743]
private def rIL_z3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441, 471, 502, 533, 565, 597, 630, 663, 697, 731]
private theorem hMF_z3 : cFastB 53 53 23 221 53 53 = 744 := by decide +kernel
private theorem hsB_z3 : Nat.sqrt 744 = 27 := by decide +kernel
private theorem hML_z3 : buildCMid 53 53 23 221 (nmin (168 + 1) 53) 0 = cML_z3 := by decide +kernel
private theorem hRL_z3 : buildRInf 17 744 200 1 = rIL_z3 := by decide +kernel
private theorem hPK_z3_0 : pluckerChunk 168 53 53 23 221 17 27 cML_z3 rIL_z3 744 40 234 0 0 = (794101, 16693990) := by decide +kernel
private theorem hPK_z3_1 : pluckerChunk 168 53 53 23 221 17 27 cML_z3 rIL_z3 744 40 194 794101 16693990 = (3848915, 114966473) := by decide +kernel
private theorem hPK_z3_2 : pluckerChunk 168 53 53 23 221 17 27 cML_z3 rIL_z3 744 40 154 3848915 114966473 = (6015315, 262903473) := by decide +kernel
private theorem hPK_z3_3 : pluckerChunk 168 53 53 23 221 17 27 cML_z3 rIL_z3 744 40 114 6015315 262903473 = (6991725, 366951585) := by decide +kernel
private theorem hPK_z3_4 : pluckerChunk 168 53 53 23 221 17 27 cML_z3 rIL_z3 744 40 74 6991725 366951585 = (7077276, 378883091) := by decide +kernel
private theorem hPK_z3_5 : pluckerChunk 168 53 53 23 221 17 27 cML_z3 rIL_z3 744 40 34 7077276 378883091 = (7077276, 378883091) := by decide +kernel
private theorem hPK_z3_6 : pluckerChunk 168 53 53 23 221 17 27 cML_z3 rIL_z3 744 34 0 7077276 378883091 = (7077276, 378883091) := by decide +kernel
private theorem hPK_z3 : pluckerUGFast 168 53 53 23 221 17 = (7077276, 378883091) := by
  apply pluckerUGFast_of_chunk hMF_z3 hsB_z3 hML_z3 hRL_z3
  rw [show 53 + 221 = 40 + 234 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_0]
  rw [show 234 = 40 + 194 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_1]
  rw [show 194 = 40 + 154 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_2]
  rw [show 154 = 40 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_3]
  rw [show 114 = 40 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_4]
  rw [show 74 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_5]
  exact hPK_z3_6
private def cML_v3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 468, 491, 513, 534, 554, 573, 591, 608, 624, 639, 653, 666, 678, 689, 699, 708, 716, 723, 729, 734, 738, 741, 743]
private def rIL_v3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 362, 394, 426, 459, 492, 526, 560, 595, 630, 666, 702, 739]
private theorem hMF_v3 : cFastB 53 53 23 221 53 53 = 744 := by decide +kernel
private theorem hsB_v3 : Nat.sqrt 744 = 27 := by decide +kernel
private theorem hML_v3 : buildCMid 53 53 23 221 (nmin (168 + 1) 53) 0 = cML_v3 := by decide +kernel
private theorem hRL_v3 : buildRInf 20 744 200 1 = rIL_v3 := by decide +kernel
private theorem hTS_v3 : triStatsFast 168 53 53 23 = (106020, 10262860, 3605840) := by decide +kernel
private theorem hTR_v3_0 : triRankChunk 123 53 53 23 80 89 0 = 674200 := by decide +kernel
private theorem hTR_v3_1 : triRankChunk 123 53 53 23 80 9 674200 = 3762270 := by decide +kernel
private theorem hTR_v3_2 : triRankChunk 123 53 53 23 9 0 3762270 = 3781575 := by decide +kernel
private theorem hTR_v3 : triRankFastB 123 168 53 53 23 = 3781575 := by
  apply triRankFastB_of_chunk
  rw [show 168 + 1 = 80 + 89 by decide, triRankChunk_add, Nat.zero_add, hTR_v3_0]
  rw [show 89 = 80 + 9 by decide, triRankChunk_add, Nat.zero_add, hTR_v3_1]
  exact hTR_v3_2
private theorem hPK_v3_0 : pluckerChunk 168 53 53 23 221 20 27 cML_v3 rIL_v3 744 40 234 0 0 = (776251, 18648376) := by decide +kernel
private theorem hPK_v3_1 : pluckerChunk 168 53 53 23 221 20 27 cML_v3 rIL_v3 744 40 194 776251 18648376 = (3741256, 123590126) := by decide +kernel
private theorem hPK_v3_2 : pluckerChunk 168 53 53 23 221 20 27 cML_v3 rIL_v3 744 40 154 3741256 123590126 = (5805216, 271585926) := by decide +kernel
private theorem hPK_v3_3 : pluckerChunk 168 53 53 23 221 20 27 cML_v3 rIL_v3 744 40 114 5805216 271585926 = (6680072, 367606339) := by decide +kernel
private theorem hPK_v3_4 : pluckerChunk 168 53 53 23 221 20 27 cML_v3 rIL_v3 744 40 74 6680072 367606339 = (6733982, 375300217) := by decide +kernel
private theorem hPK_v3_5 : pluckerChunk 168 53 53 23 221 20 27 cML_v3 rIL_v3 744 40 34 6733982 375300217 = (6733982, 375300217) := by decide +kernel
private theorem hPK_v3_6 : pluckerChunk 168 53 53 23 221 20 27 cML_v3 rIL_v3 744 34 0 6733982 375300217 = (6733982, 375300217) := by decide +kernel
private theorem hPK_v3 : pluckerUGFast 168 53 53 23 221 20 = (6733982, 375300217) := by
  apply pluckerUGFast_of_chunk hMF_v3 hsB_v3 hML_v3 hRL_v3
  rw [show 53 + 221 = 40 + 234 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_0]
  rw [show 234 = 40 + 194 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_1]
  rw [show 194 = 40 + 154 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_2]
  rw [show 154 = 40 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_3]
  rw [show 114 = 40 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_4]
  rw [show 74 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_5]
  exact hPK_v3_6

theorem proof16stage3 :
    skewCheck cell16.lo cell16.hi 25000 17 ⟨123, 168, 53, 53, 23, 20, 125⟩ = true := by
  change skewCheck 3001 3100 25000 17 ⟨123, 168, 53, 53, 23, 20, 125⟩ = true
  exact skewCheck_of_vals hTS_v3 hTR_v3 hPK_z3 hPK_v3 (by decide +kernel)

private def cML_z4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 406, 426, 445, 463, 480, 496, 511, 525, 538, 550, 561, 571, 580, 588, 595, 601, 606, 610, 613, 615]
private def rIL_z4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441, 471, 502, 533, 565, 597]
private theorem hMF_z4 : cFastB 48 48 21 203 48 48 = 616 := by decide +kernel
private theorem hsB_z4 : Nat.sqrt 616 = 24 := by decide +kernel
private theorem hML_z4 : buildCMid 48 48 21 203 (nmin (155 + 1) 48) 0 = cML_z4 := by decide +kernel
private theorem hRL_z4 : buildRInf 17 616 200 1 = rIL_z4 := by decide +kernel
private theorem hPK_z4_0 : pluckerChunk 155 48 48 21 203 17 24 cML_z4 rIL_z4 616 40 211 0 0 = (716751, 15071733) := by decide +kernel
private theorem hPK_z4_1 : pluckerChunk 155 48 48 21 203 17 24 cML_z4 rIL_z4 616 40 171 716751 15071733 = (3021761, 95394201) := by decide +kernel
private theorem hPK_z4_2 : pluckerChunk 155 48 48 21 203 17 24 cML_z4 rIL_z4 616 40 131 3021761 95394201 = (4440361, 198343321) := by decide +kernel
private theorem hPK_z4_3 : pluckerChunk 155 48 48 21 203 17 24 cML_z4 rIL_z4 616 40 91 4440361 198343321 = (4887987, 247087094) := by decide +kernel
private theorem hPK_z4_4 : pluckerChunk 155 48 48 21 203 17 24 cML_z4 rIL_z4 616 40 51 4887987 247087094 = (4891313, 247563017) := by decide +kernel
private theorem hPK_z4_5 : pluckerChunk 155 48 48 21 203 17 24 cML_z4 rIL_z4 616 40 11 4891313 247563017 = (4891313, 247563017) := by decide +kernel
private theorem hPK_z4_6 : pluckerChunk 155 48 48 21 203 17 24 cML_z4 rIL_z4 616 11 0 4891313 247563017 = (4891313, 247563017) := by decide +kernel
private theorem hPK_z4 : pluckerUGFast 155 48 48 21 203 17 = (4891313, 247563017) := by
  apply pluckerUGFast_of_chunk hMF_z4 hsB_z4 hML_z4 hRL_z4
  rw [show 48 + 203 = 40 + 211 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_0]
  rw [show 211 = 40 + 171 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_1]
  rw [show 171 = 40 + 131 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_2]
  rw [show 131 = 40 + 91 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_3]
  rw [show 91 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_4]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_5]
  exact hPK_z4_6
private def cML_v4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 406, 426, 445, 463, 480, 496, 511, 525, 538, 550, 561, 571, 580, 588, 595, 601, 606, 610, 613, 615]
private def rIL_v4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441, 471, 502, 533, 565, 597]
private theorem hMF_v4 : cFastB 48 48 21 203 48 48 = 616 := by decide +kernel
private theorem hsB_v4 : Nat.sqrt 616 = 24 := by decide +kernel
private theorem hML_v4 : buildCMid 48 48 21 203 (nmin (155 + 1) 48) 0 = cML_v4 := by decide +kernel
private theorem hRL_v4 : buildRInf 17 616 200 1 = rIL_v4 := by decide +kernel
private theorem hTS_v4 : triStatsFast 155 48 48 21 = (81312, 7244930, 2506504) := by decide +kernel
private theorem hTR_v4_0 : triRankChunk 114 48 48 21 80 76 0 = 616242 := by decide +kernel
private theorem hTR_v4_1 : triRankChunk 114 48 48 21 76 0 616242 = 2715031 := by decide +kernel
private theorem hTR_v4 : triRankFastB 114 155 48 48 21 = 2715031 := by
  apply triRankFastB_of_chunk
  rw [show 155 + 1 = 80 + 76 by decide, triRankChunk_add, Nat.zero_add, hTR_v4_0]
  exact hTR_v4_1
private theorem hPK_v4_0 : pluckerChunk 155 48 48 21 203 17 24 cML_v4 rIL_v4 616 40 211 0 0 = (716751, 15071733) := by decide +kernel
private theorem hPK_v4_1 : pluckerChunk 155 48 48 21 203 17 24 cML_v4 rIL_v4 616 40 171 716751 15071733 = (3021761, 95394201) := by decide +kernel
private theorem hPK_v4_2 : pluckerChunk 155 48 48 21 203 17 24 cML_v4 rIL_v4 616 40 131 3021761 95394201 = (4440361, 198343321) := by decide +kernel
private theorem hPK_v4_3 : pluckerChunk 155 48 48 21 203 17 24 cML_v4 rIL_v4 616 40 91 4440361 198343321 = (4887987, 247087094) := by decide +kernel
private theorem hPK_v4_4 : pluckerChunk 155 48 48 21 203 17 24 cML_v4 rIL_v4 616 40 51 4887987 247087094 = (4891313, 247563017) := by decide +kernel
private theorem hPK_v4_5 : pluckerChunk 155 48 48 21 203 17 24 cML_v4 rIL_v4 616 40 11 4891313 247563017 = (4891313, 247563017) := by decide +kernel
private theorem hPK_v4_6 : pluckerChunk 155 48 48 21 203 17 24 cML_v4 rIL_v4 616 11 0 4891313 247563017 = (4891313, 247563017) := by decide +kernel
private theorem hPK_v4 : pluckerUGFast 155 48 48 21 203 17 = (4891313, 247563017) := by
  apply pluckerUGFast_of_chunk hMF_v4 hsB_v4 hML_v4 hRL_v4
  rw [show 48 + 203 = 40 + 211 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_0]
  rw [show 211 = 40 + 171 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_1]
  rw [show 171 = 40 + 131 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_2]
  rw [show 131 = 40 + 91 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_3]
  rw [show 91 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_4]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_5]
  exact hPK_v4_6

theorem proof16stage4 :
    skewCheck cell16.lo cell16.hi 25000 17 ⟨114, 155, 48, 48, 21, 17, 125⟩ = true := by
  change skewCheck 3001 3100 25000 17 ⟨114, 155, 48, 48, 21, 17, 125⟩ = true
  exact skewCheck_of_vals hTS_v4 hTR_v4 hPK_z4 hPK_v4 (by decide +kernel)

private def cML_z5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 390, 410, 430, 450, 469, 487, 504, 520, 535, 549, 562, 574, 585, 595, 604, 612, 619, 625, 630, 634, 637, 639]
private def rIL_z5 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454, 486, 519, 552, 586, 620]
private theorem hMF_z5 : cFastB 50 50 19 215 50 50 = 640 := by decide +kernel
private theorem hsB_z5 : Nat.sqrt 640 = 25 := by decide +kernel
private theorem hML_z5 : buildCMid 50 50 19 215 (nmin (165 + 1) 50) 0 = cML_z5 := by decide +kernel
private theorem hRL_z5 : buildRInf 19 640 200 1 = rIL_z5 := by decide +kernel
private theorem hPK_z5_0 : pluckerChunk 165 50 50 19 215 19 25 cML_z5 rIL_z5 640 40 225 0 0 = (764351, 17598747) := by decide +kernel
private theorem hPK_z5_1 : pluckerChunk 165 50 50 19 215 19 25 cML_z5 rIL_z5 640 40 185 764351 17598747 = (3327076, 110527587) := by decide +kernel
private theorem hPK_z5_2 : pluckerChunk 165 50 50 19 215 19 25 cML_z5 rIL_z5 640 40 145 3327076 110527587 = (5010476, 234627787) := by decide +kernel
private theorem hPK_z5_3 : pluckerChunk 165 50 50 19 215 19 25 cML_z5 rIL_z5 640 40 105 5010476 234627787 = (5672277, 308350848) := by decide +kernel
private theorem hPK_z5_4 : pluckerChunk 165 50 50 19 215 19 25 cML_z5 rIL_z5 640 40 65 5672277 308350848 = (5697046, 311928451) := by decide +kernel
private theorem hPK_z5_5 : pluckerChunk 165 50 50 19 215 19 25 cML_z5 rIL_z5 640 40 25 5697046 311928451 = (5697046, 311928451) := by decide +kernel
private theorem hPK_z5_6 : pluckerChunk 165 50 50 19 215 19 25 cML_z5 rIL_z5 640 25 0 5697046 311928451 = (5697046, 311928451) := by decide +kernel
private theorem hPK_z5 : pluckerUGFast 165 50 50 19 215 19 = (5697046, 311928451) := by
  apply pluckerUGFast_of_chunk hMF_z5 hsB_z5 hML_z5 hRL_z5
  rw [show 50 + 215 = 40 + 225 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_0]
  rw [show 225 = 40 + 185 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_1]
  rw [show 185 = 40 + 145 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_2]
  rw [show 145 = 40 + 105 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_3]
  rw [show 105 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_4]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_5]
  exact hPK_z5_6
private def cML_v5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 390, 410, 430, 450, 469, 487, 504, 520, 535, 549, 562, 574, 585, 595, 604, 612, 619, 625, 630, 634, 637, 639]
private def rIL_v5 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526, 555, 585, 615]
private theorem hMF_v5 : cFastB 50 50 19 215 50 50 = 640 := by decide +kernel
private theorem hsB_v5 : Nat.sqrt 640 = 25 := by decide +kernel
private theorem hML_v5 : buildCMid 50 50 19 215 (nmin (165 + 1) 50) 0 = cML_v5 := by decide +kernel
private theorem hRL_v5 : buildRInf 14 640 200 1 = rIL_v5 := by decide +kernel
private theorem hTS_v5 : triStatsFast 165 50 50 19 = (90240, 8534880, 2849910) := by decide +kernel
private theorem hTR_v5_0 : triRankChunk 121 50 50 19 80 86 0 = 583096 := by decide +kernel
private theorem hTR_v5_1 : triRankChunk 121 50 50 19 80 6 583096 = 3192095 := by decide +kernel
private theorem hTR_v5_2 : triRankChunk 121 50 50 19 6 0 3192095 = 3198661 := by decide +kernel
private theorem hTR_v5 : triRankFastB 121 165 50 50 19 = 3198661 := by
  apply triRankFastB_of_chunk
  rw [show 165 + 1 = 80 + 86 by decide, triRankChunk_add, Nat.zero_add, hTR_v5_0]
  rw [show 86 = 80 + 6 by decide, triRankChunk_add, Nat.zero_add, hTR_v5_1]
  exact hTR_v5_2
private theorem hPK_v5_0 : pluckerChunk 165 50 50 19 215 14 25 cML_v5 rIL_v5 640 40 225 0 0 = (794101, 14311687) := by decide +kernel
private theorem hPK_v5_1 : pluckerChunk 165 50 50 19 215 14 25 cML_v5 rIL_v5 640 40 185 794101 14311687 = (3492337, 97403284) := by decide +kernel
private theorem hPK_v5_2 : pluckerChunk 165 50 50 19 215 14 25 cML_v5 rIL_v5 640 40 145 3492337 97403284 = (5325337, 221908484) := by decide +kernel
private theorem hPK_v5_3 : pluckerChunk 165 50 50 19 215 14 25 cML_v5 rIL_v5 640 40 105 5325337 221908484 = (6134747, 307757376) := by decide +kernel
private theorem hPK_v5_4 : pluckerChunk 165 50 50 19 215 14 25 cML_v5 rIL_v5 640 40 65 6134747 307757376 = (6197492, 316459122) := by decide +kernel
private theorem hPK_v5_5 : pluckerChunk 165 50 50 19 215 14 25 cML_v5 rIL_v5 640 40 25 6197492 316459122 = (6197492, 316459122) := by decide +kernel
private theorem hPK_v5_6 : pluckerChunk 165 50 50 19 215 14 25 cML_v5 rIL_v5 640 25 0 6197492 316459122 = (6197492, 316459122) := by decide +kernel
private theorem hPK_v5 : pluckerUGFast 165 50 50 19 215 14 = (6197492, 316459122) := by
  apply pluckerUGFast_of_chunk hMF_v5 hsB_v5 hML_v5 hRL_v5
  rw [show 50 + 215 = 40 + 225 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_0]
  rw [show 225 = 40 + 185 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_1]
  rw [show 185 = 40 + 145 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_2]
  rw [show 145 = 40 + 105 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_3]
  rw [show 105 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_4]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_5]
  exact hPK_v5_6

theorem proof16stage5 :
    skewCheck cell16.lo cell16.hi 25000 19 ⟨121, 165, 50, 50, 19, 14, 119⟩ = true := by
  change skewCheck 3001 3100 25000 19 ⟨121, 165, 50, 50, 19, 14, 119⟩ = true
  exact skewCheck_of_vals hTS_v5 hTR_v5 hPK_z5 hPK_v5 (by decide +kernel)

private def cML_z6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 280, 296, 312, 328, 344, 359, 373, 386, 398, 409, 419, 428, 436, 443, 449, 454, 458, 461, 463]
private def rIL_z6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452]
private theorem hMF_z6 : cFastB 43 43 15 185 43 43 = 464 := by decide +kernel
private theorem hsB_z6 : Nat.sqrt 464 = 21 := by decide +kernel
private theorem hML_z6 : buildCMid 43 43 15 185 (nmin (142 + 1) 43) 0 = cML_z6 := by decide +kernel
private theorem hRL_z6 : buildRInf 15 464 200 1 = rIL_z6 := by decide +kernel
private theorem hPK_z6_0 : pluckerChunk 142 43 43 15 185 15 21 cML_z6 rIL_z6 464 40 188 0 0 = (643331, 12308990) := by decide +kernel
private theorem hPK_z6_1 : pluckerChunk 142 43 43 15 185 15 21 cML_z6 rIL_z6 464 40 148 643331 12308990 = (2189781, 68910536) := by decide +kernel
private theorem hPK_z6_2 : pluckerChunk 142 43 43 15 185 15 21 cML_z6 rIL_z6 464 40 108 2189781 68910536 = (3005381, 130174536) := by decide +kernel
private theorem hPK_z6_3 : pluckerChunk 142 43 43 15 185 15 21 cML_z6 rIL_z6 464 40 68 3005381 130174536 = (3147429, 145579311) := by decide +kernel
private theorem hPK_z6_4 : pluckerChunk 142 43 43 15 185 15 21 cML_z6 rIL_z6 464 40 28 3147429 145579311 = (3147429, 145579311) := by decide +kernel
private theorem hPK_z6_5 : pluckerChunk 142 43 43 15 185 15 21 cML_z6 rIL_z6 464 28 0 3147429 145579311 = (3147429, 145579311) := by decide +kernel
private theorem hPK_z6 : pluckerUGFast 142 43 43 15 185 15 = (3147429, 145579311) := by
  apply pluckerUGFast_of_chunk hMF_z6 hsB_z6 hML_z6 hRL_z6
  rw [show 43 + 185 = 40 + 188 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_0]
  rw [show 188 = 40 + 148 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_1]
  rw [show 148 = 40 + 108 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_2]
  rw [show 108 = 40 + 68 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_3]
  rw [show 68 = 40 + 28 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_4]
  exact hPK_z6_5
private def cML_v6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 280, 296, 312, 328, 344, 359, 373, 386, 398, 409, 419, 428, 436, 443, 449, 454, 458, 461, 463]
private def rIL_v6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352, 377, 403, 429, 456]
private theorem hMF_v6 : cFastB 43 43 15 185 43 43 = 464 := by decide +kernel
private theorem hsB_v6 : Nat.sqrt 464 = 21 := by decide +kernel
private theorem hML_v6 : buildCMid 43 43 15 185 (nmin (142 + 1) 43) 0 = cML_v6 := by decide +kernel
private theorem hRL_v6 : buildRInf 13 464 200 1 = rIL_v6 := by decide +kernel
private theorem hTS_v6 : triStatsFast 142 43 43 15 = (56376, 4587568, 1509944) := by decide +kernel
private theorem hTR_v6_0 : triRankChunk 104 43 43 15 80 63 0 = 498442 := by decide +kernel
private theorem hTR_v6_1 : triRankChunk 104 43 43 15 63 0 498442 = 1718299 := by decide +kernel
private theorem hTR_v6 : triRankFastB 104 142 43 43 15 = 1718299 := by
  apply triRankFastB_of_chunk
  rw [show 142 + 1 = 80 + 63 by decide, triRankChunk_add, Nat.zero_add, hTR_v6_0]
  exact hTR_v6_1
private theorem hPK_v6_0 : pluckerChunk 142 43 43 15 185 13 21 cML_v6 rIL_v6 464 40 188 0 0 = (655091, 11223106) := by decide +kernel
private theorem hPK_v6_1 : pluckerChunk 142 43 43 15 185 13 21 cML_v6 rIL_v6 464 40 148 655091 11223106 = (2243341, 65817144) := by decide +kernel
private theorem hPK_v6_2 : pluckerChunk 142 43 43 15 185 13 21 cML_v6 rIL_v6 464 40 108 2243341 65817144 = (3102141, 128397144) := by decide +kernel
private theorem hPK_v6_3 : pluckerChunk 142 43 43 15 185 13 21 cML_v6 rIL_v6 464 40 68 3102141 128397144 = (3272159, 146527336) := by decide +kernel
private theorem hPK_v6_4 : pluckerChunk 142 43 43 15 185 13 21 cML_v6 rIL_v6 464 40 28 3272159 146527336 = (3272159, 146527336) := by decide +kernel
private theorem hPK_v6_5 : pluckerChunk 142 43 43 15 185 13 21 cML_v6 rIL_v6 464 28 0 3272159 146527336 = (3272159, 146527336) := by decide +kernel
private theorem hPK_v6 : pluckerUGFast 142 43 43 15 185 13 = (3272159, 146527336) := by
  apply pluckerUGFast_of_chunk hMF_v6 hsB_v6 hML_v6 hRL_v6
  rw [show 43 + 185 = 40 + 188 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_0]
  rw [show 188 = 40 + 148 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_1]
  rw [show 148 = 40 + 108 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_2]
  rw [show 108 = 40 + 68 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_3]
  rw [show 68 = 40 + 28 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_4]
  exact hPK_v6_5

theorem proof16stage6 :
    skewCheck cell16.lo cell16.hi 25000 15 ⟨104, 142, 43, 43, 15, 13, 125⟩ = true := by
  change skewCheck 3001 3100 25000 15 ⟨104, 142, 43, 43, 15, 13, 125⟩ = true
  exact skewCheck_of_vals hTS_v6 hTR_v6 hPK_z6 hPK_v6 (by decide +kernel)

private def cML_z7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 240, 255, 270, 285, 299, 312, 324, 335, 345, 354, 362, 369, 375, 380, 384, 387, 389]
private def rIL_z7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387]
private theorem hMF_z7 : cFastB 39 39 14 167 39 39 = 390 := by decide +kernel
private theorem hsB_z7 : Nat.sqrt 390 = 19 := by decide +kernel
private theorem hML_z7 : buildCMid 39 39 14 167 (nmin (128 + 1) 39) 0 = cML_z7 := by decide +kernel
private theorem hRL_z7 : buildRInf 14 390 200 1 = rIL_z7 := by decide +kernel
private theorem hPK_z7_0 : pluckerChunk 128 39 39 14 167 14 19 cML_z7 rIL_z7 390 40 166 0 0 = (561365, 10223891) := by decide +kernel
private theorem hPK_z7_1 : pluckerChunk 128 39 39 14 167 14 19 cML_z7 rIL_z7 390 40 126 561365 10223891 = (1645240, 51860255) := by decide +kernel
private theorem hPK_z7_2 : pluckerChunk 128 39 39 14 167 14 19 cML_z7 rIL_z7 390 40 86 1645240 51860255 = (2105401, 86927088) := by decide +kernel
private theorem hPK_z7_3 : pluckerChunk 128 39 39 14 167 14 19 cML_z7 rIL_z7 390 40 46 2105401 86927088 = (2129182, 89488066) := by decide +kernel
private theorem hPK_z7_4 : pluckerChunk 128 39 39 14 167 14 19 cML_z7 rIL_z7 390 40 6 2129182 89488066 = (2129182, 89488066) := by decide +kernel
private theorem hPK_z7_5 : pluckerChunk 128 39 39 14 167 14 19 cML_z7 rIL_z7 390 6 0 2129182 89488066 = (2129182, 89488066) := by decide +kernel
private theorem hPK_z7 : pluckerUGFast 128 39 39 14 167 14 = (2129182, 89488066) := by
  apply pluckerUGFast_of_chunk hMF_z7 hsB_z7 hML_z7 hRL_z7
  rw [show 39 + 167 = 40 + 166 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_0]
  rw [show 166 = 40 + 126 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_1]
  rw [show 126 = 40 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_2]
  rw [show 86 = 40 + 46 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_3]
  rw [show 46 = 40 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_4]
  exact hPK_z7_5
private def cML_v7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 240, 255, 270, 285, 299, 312, 324, 335, 345, 354, 362, 369, 375, 380, 384, 387, 389]
private def rIL_v7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308, 331, 354, 378]
private theorem hMF_v7 : cFastB 39 39 14 167 39 39 = 390 := by decide +kernel
private theorem hsB_v7 : Nat.sqrt 390 = 19 := by decide +kernel
private theorem hML_v7 : buildCMid 39 39 14 167 (nmin (128 + 1) 39) 0 = cML_v7 := by decide +kernel
private theorem hRL_v7 : buildRInf 11 390 200 1 = rIL_v7 := by decide +kernel
private theorem hTS_v7 : triStatsFast 128 39 39 14 = (42705, 3134885, 1041145) := by decide +kernel
private theorem hTR_v7_0 : triRankChunk 94 39 39 14 80 49 0 = 472424 := by decide +kernel
private theorem hTR_v7_1 : triRankChunk 94 39 39 14 49 0 472424 = 1180209 := by decide +kernel
private theorem hTR_v7 : triRankFastB 94 128 39 39 14 = 1180209 := by
  apply triRankFastB_of_chunk
  rw [show 128 + 1 = 80 + 49 by decide, triRankChunk_add, Nat.zero_add, hTR_v7_0]
  exact hTR_v7_1
private theorem hPK_v7_0 : pluckerChunk 128 39 39 14 167 11 19 cML_v7 rIL_v7 390 40 166 0 0 = (578840, 8804441) := by decide +kernel
private theorem hPK_v7_1 : pluckerChunk 128 39 39 14 167 11 19 cML_v7 rIL_v7 390 40 126 578840 8804441 = (1717142, 48638202) := by decide +kernel
private theorem hPK_v7_2 : pluckerChunk 128 39 39 14 167 11 19 cML_v7 rIL_v7 390 40 86 1717142 48638202 = (2232467, 86251909) := by decide +kernel
private theorem hPK_v7_3 : pluckerChunk 128 39 39 14 167 11 19 cML_v7 rIL_v7 390 40 46 2232467 86251909 = (2272957, 90482298) := by decide +kernel
private theorem hPK_v7_4 : pluckerChunk 128 39 39 14 167 11 19 cML_v7 rIL_v7 390 40 6 2272957 90482298 = (2272957, 90482298) := by decide +kernel
private theorem hPK_v7_5 : pluckerChunk 128 39 39 14 167 11 19 cML_v7 rIL_v7 390 6 0 2272957 90482298 = (2272957, 90482298) := by decide +kernel
private theorem hPK_v7 : pluckerUGFast 128 39 39 14 167 11 = (2272957, 90482298) := by
  apply pluckerUGFast_of_chunk hMF_v7 hsB_v7 hML_v7 hRL_v7
  rw [show 39 + 167 = 40 + 166 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_0]
  rw [show 166 = 40 + 126 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_1]
  rw [show 126 = 40 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_2]
  rw [show 86 = 40 + 46 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_3]
  rw [show 46 = 40 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_4]
  exact hPK_v7_5

theorem proof16stage7 :
    skewCheck cell16.lo cell16.hi 25000 14 ⟨94, 128, 39, 39, 14, 11, 119⟩ = true := by
  change skewCheck 3001 3100 25000 14 ⟨94, 128, 39, 39, 14, 11, 119⟩ = true
  exact skewCheck_of_vals hTS_v7 hTR_v7 hPK_z7 hPK_v7 (by decide +kernel)

private def cML_z8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 240, 254, 267, 279, 290, 300, 309, 317, 324, 330, 335, 339, 342, 344]
private def rIL_z8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335]
private theorem hMF_z8 : cFastB 36 36 14 155 36 36 = 345 := by decide +kernel
private theorem hsB_z8 : Nat.sqrt 345 = 18 := by decide +kernel
private theorem hML_z8 : buildCMid 36 36 14 155 (nmin (119 + 1) 36) 0 = cML_z8 := by decide +kernel
private theorem hRL_z8 : buildRInf 14 345 200 1 = rIL_z8 := by decide +kernel
private theorem hPK_z8_0 : pluckerChunk 119 36 36 14 155 14 18 cML_z8 rIL_z8 345 40 151 0 0 = (501084, 9240799) := by decide +kernel
private theorem hPK_z8_1 : pluckerChunk 119 36 36 14 155 14 18 cML_z8 rIL_z8 345 40 111 501084 9240799 = (1321973, 42542376) := by decide +kernel
private theorem hPK_z8_2 : pluckerChunk 119 36 36 14 155 14 18 cML_z8 rIL_z8 345 40 71 1321973 42542376 = (1594037, 63430123) := by decide +kernel
private theorem hPK_z8_3 : pluckerChunk 119 36 36 14 155 14 18 cML_z8 rIL_z8 345 40 31 1594037 63430123 = (1595693, 63611187) := by decide +kernel
private theorem hPK_z8_4 : pluckerChunk 119 36 36 14 155 14 18 cML_z8 rIL_z8 345 31 0 1595693 63611187 = (1595693, 63611187) := by decide +kernel
private theorem hPK_z8 : pluckerUGFast 119 36 36 14 155 14 = (1595693, 63611187) := by
  apply pluckerUGFast_of_chunk hMF_z8 hsB_z8 hML_z8 hRL_z8
  rw [show 36 + 155 = 40 + 151 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_0]
  rw [show 151 = 40 + 111 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_1]
  rw [show 111 = 40 + 71 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_2]
  rw [show 71 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_3]
  exact hPK_z8_4
private def cML_v8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 240, 254, 267, 279, 290, 300, 309, 317, 324, 330, 335, 339, 342, 344]
private def rIL_v8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276, 297, 319, 341]
private theorem hMF_v8 : cFastB 36 36 14 155 36 36 = 345 := by decide +kernel
private theorem hsB_v8 : Nat.sqrt 345 = 18 := by decide +kernel
private theorem hML_v8 : buildCMid 36 36 14 155 (nmin (119 + 1) 36) 0 = cML_v8 := by decide +kernel
private theorem hRL_v8 : buildRInf 10 345 200 1 = rIL_v8 := by decide +kernel
private theorem hTS_v8 : triStatsFast 119 36 36 14 = (35190, 2399705, 801010) := by decide +kernel
private theorem hTR_v8_0 : triRankChunk 87 36 36 14 80 40 0 = 441070 := by decide +kernel
private theorem hTR_v8_1 : triRankChunk 87 36 36 14 40 0 441070 = 895895 := by decide +kernel
private theorem hTR_v8 : triRankFastB 87 119 36 36 14 = 895895 := by
  apply triRankFastB_of_chunk
  rw [show 119 + 1 = 80 + 40 by decide, triRankChunk_add, Nat.zero_add, hTR_v8_0]
  exact hTR_v8_1
private theorem hPK_v8_0 : pluckerChunk 119 36 36 14 155 10 18 cML_v8 rIL_v8 345 40 151 0 0 = (524236, 7551671) := by decide +kernel
private theorem hPK_v8_1 : pluckerChunk 119 36 36 14 155 10 18 cML_v8 rIL_v8 345 40 111 524236 7551671 = (1409281, 39434044) := by decide +kernel
private theorem hPK_v8_2 : pluckerChunk 119 36 36 14 155 10 18 cML_v8 rIL_v8 345 40 71 1409281 39434044 = (1743576, 63823330) := by decide +kernel
private theorem hPK_v8_3 : pluckerChunk 119 36 36 14 155 10 18 cML_v8 rIL_v8 345 40 31 1743576 63823330 = (1751528, 64650917) := by decide +kernel
private theorem hPK_v8_4 : pluckerChunk 119 36 36 14 155 10 18 cML_v8 rIL_v8 345 31 0 1751528 64650917 = (1751528, 64650917) := by decide +kernel
private theorem hPK_v8 : pluckerUGFast 119 36 36 14 155 10 = (1751528, 64650917) := by
  apply pluckerUGFast_of_chunk hMF_v8 hsB_v8 hML_v8 hRL_v8
  rw [show 36 + 155 = 40 + 151 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_0]
  rw [show 151 = 40 + 111 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_1]
  rw [show 111 = 40 + 71 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_2]
  rw [show 71 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_3]
  exact hPK_v8_4

theorem proof16stage8 :
    skewCheck cell16.lo cell16.hi 25000 14 ⟨87, 119, 36, 36, 14, 10, 119⟩ = true := by
  change skewCheck 3001 3100 25000 14 ⟨87, 119, 36, 36, 14, 10, 119⟩ = true
  exact skewCheck_of_vals hTS_v8 hTR_v8 hPK_z8 hPK_v8 (by decide +kernel)

private def cML_z9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 181, 192, 202, 211, 219, 226, 232, 237, 241, 244, 246]
private def rIL_z9 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228]
private theorem hMF_z9 : cFastB 30 30 12 129 30 30 = 247 := by decide +kernel
private theorem hsB_z9 : Nat.sqrt 247 = 15 := by decide +kernel
private theorem hML_z9 : buildCMid 30 30 12 129 (nmin (99 + 1) 30) 0 = cML_z9 := by decide +kernel
private theorem hRL_z9 : buildRInf 12 247 200 1 = rIL_z9 := by decide +kernel
private theorem hPK_z9_0 : pluckerChunk 99 30 30 12 129 12 15 cML_z9 rIL_z9 247 40 119 0 0 = (350103, 6222913) := by decide +kernel
private theorem hPK_z9_1 : pluckerChunk 99 30 30 12 129 12 15 cML_z9 rIL_z9 247 40 79 350103 6222913 = (737683, 22765073) := by decide +kernel
private theorem hPK_z9_2 : pluckerChunk 99 30 30 12 129 12 15 cML_z9 rIL_z9 247 40 39 737683 22765073 = (785759, 26320147) := by decide +kernel
private theorem hPK_z9_3 : pluckerChunk 99 30 30 12 129 12 15 cML_z9 rIL_z9 247 39 0 785759 26320147 = (785759, 26320147) := by decide +kernel
private theorem hPK_z9 : pluckerUGFast 99 30 30 12 129 12 = (785759, 26320147) := by
  apply pluckerUGFast_of_chunk hMF_z9 hsB_z9 hML_z9 hRL_z9
  rw [show 30 + 129 = 40 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_z9_0]
  rw [show 119 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_z9_1]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_z9_2]
  exact hPK_z9_3
private def cML_v9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 181, 192, 202, 211, 219, 226, 232, 237, 241, 244, 246]
private def rIL_v9 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240]
private theorem hMF_v9 : cFastB 30 30 12 129 30 30 = 247 := by decide +kernel
private theorem hsB_v9 : Nat.sqrt 247 = 15 := by decide +kernel
private theorem hML_v9 : buildCMid 30 30 12 129 (nmin (99 + 1) 30) 0 = cML_v9 := by decide +kernel
private theorem hRL_v9 : buildRInf 7 247 200 1 = rIL_v9 := by decide +kernel
private theorem hTS_v9 : triStatsFast 99 30 30 12 = (20995, 1191281, 399087) := by decide +kernel
private theorem hTR_v9_0 : triRankChunk 73 30 30 12 80 20 0 = 368568 := by decide +kernel
private theorem hTR_v9_1 : triRankChunk 73 30 30 12 20 0 368568 = 454327 := by decide +kernel
private theorem hTR_v9 : triRankFastB 73 99 30 30 12 = 454327 := by
  apply triRankFastB_of_chunk
  rw [show 99 + 1 = 80 + 20 by decide, triRankChunk_add, Nat.zero_add, hTR_v9_0]
  exact hTR_v9_1
private theorem hPK_v9_0 : pluckerChunk 99 30 30 12 129 7 15 cML_v9 rIL_v9 247 40 119 0 0 = (376850, 4719378) := by decide +kernel
private theorem hPK_v9_1 : pluckerChunk 99 30 30 12 129 7 15 cML_v9 rIL_v9 247 40 79 376850 4719378 = (824175, 21251460) := by decide +kernel
private theorem hPK_v9_2 : pluckerChunk 99 30 30 12 129 7 15 cML_v9 rIL_v9 247 40 39 824175 21251460 = (906509, 26968442) := by decide +kernel
private theorem hPK_v9_3 : pluckerChunk 99 30 30 12 129 7 15 cML_v9 rIL_v9 247 39 0 906509 26968442 = (906509, 26968442) := by decide +kernel
private theorem hPK_v9 : pluckerUGFast 99 30 30 12 129 7 = (906509, 26968442) := by
  apply pluckerUGFast_of_chunk hMF_v9 hsB_v9 hML_v9 hRL_v9
  rw [show 30 + 129 = 40 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_v9_0]
  rw [show 119 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_v9_1]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_v9_2]
  exact hPK_v9_3

theorem proof16stage9 :
    skewCheck cell16.lo cell16.hi 25000 12 ⟨73, 99, 30, 30, 12, 7, 119⟩ = true := by
  change skewCheck 3001 3100 25000 12 ⟨73, 99, 30, 30, 12, 7, 119⟩ = true
  exact skewCheck_of_vals hTS_v9 hTR_v9 hPK_z9 hPK_v9 (by decide +kernel)

end Koala7039
