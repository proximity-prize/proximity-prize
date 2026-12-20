import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks
def cell6 : WindowCert :=
  { lo := 1481, hi := 1760
    ones := ![
    ⟨191, 260, 84, 84, 39, 4, 77637⟩,
    ⟨191, 260, 84, 84, 39, 4, 77637⟩,
    ⟨191, 260, 84, 84, 39, 4, 77637⟩,
    ⟨191, 260, 84, 84, 39, 4, 77637⟩,
    ⟨191, 260, 84, 84, 39, 4, 77637⟩,
    ⟨191, 260, 84, 84, 39, 4, 77637⟩,
    ⟨210, 286, 92, 92, 43, 6, 68505⟩,
    ⟨244, 332, 108, 108, 50, 10, 111422⟩,
    ⟨253, 344, 112, 112, 52, 11, 53608⟩,
    ⟨212, 288, 94, 94, 43, 1, 797⟩]
    h0 := ⟨78, 106, 34, 34, 16, 2, 102⟩
    h1 := ⟨78, 106, 34, 34, 16, 2, 102⟩
    mI := 0
    skI := ⟨78, 202, 69, 69, 32, 300, 2⟩
    mT := 0
    skT := ⟨78, 202, 69, 69, 32, 300, 2⟩
    mU := 0
    skU := ⟨78, 202, 69, 69, 32, 300, 2⟩
  }

private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 860, 900, 940, 980, 1020, 1060, 1099, 1137, 1174, 1210, 1245, 1279, 1312, 1344, 1375, 1405, 1434, 1462, 1489, 1515, 1540, 1564, 1587, 1609, 1630, 1650, 1669, 1687, 1704, 1720, 1735, 1749, 1762, 1774, 1785, 1795, 1804, 1812, 1819, 1825, 1830, 1834, 1837, 1839]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266, 1302, 1339, 1376, 1414, 1452, 1491, 1530, 1570, 1610, 1651, 1692, 1734, 1776, 1819]
private theorem hMF_o4 : cFastB 84 84 39 344 84 84 = 1840 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1840 = 42 := by decide +kernel
private theorem hML_o4 : buildCMid 84 84 39 344 (nmin (260 + 1) 84) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1840 200 1 = rIL_o4 := by decide +kernel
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
private theorem hPK_o4_0 : pluckerChunk 260 84 84 39 344 4 42 cML_o4 rIL_o4 1840 40 388 0 0 = (1418851, 11351772) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 260 84 84 39 344 4 42 cML_o4 rIL_o4 1840 40 348 1418851 11351772 = (9928191, 113350782) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 260 84 84 39 344 4 42 cML_o4 rIL_o4 1840 40 308 9928191 113350782 = (24291015, 442519353) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 260 84 84 39 344 4 42 cML_o4 rIL_o4 1840 40 268 24291015 442519353 = (36424119, 1089002128) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 260 84 84 39 344 4 42 cML_o4 rIL_o4 1840 40 228 36424119 1089002128 = (45659639, 1940264088) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 260 84 84 39 344 4 42 cML_o4 rIL_o4 1840 40 188 45659639 1940264088 = (51951159, 2767871648) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 260 84 84 39 344 4 42 cML_o4 rIL_o4 1840 40 148 51951159 2767871648 = (55313430, 3339140770) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 260 84 84 39 344 4 42 cML_o4 rIL_o4 1840 40 108 55313430 3339140770 = (56228920, 3527756474) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 260 84 84 39 344 4 42 cML_o4 rIL_o4 1840 40 68 56228920 3527756474 = (56245902, 3531853367) := by decide +kernel
private theorem hPK_o4_9 : pluckerChunk 260 84 84 39 344 4 42 cML_o4 rIL_o4 1840 40 28 56245902 3531853367 = (56245902, 3531853367) := by decide +kernel
private theorem hPK_o4_10 : pluckerChunk 260 84 84 39 344 4 42 cML_o4 rIL_o4 1840 28 0 56245902 3531853367 = (56245902, 3531853367) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 260 84 84 39 344 4 = (56245902, 3531853367) := by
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
private theorem row_o4_ok : rowCheck cell6.lo cell6.hi 1 (cell6.ones 4) = true := by
  change rowCheck 1481 1760 1 ⟨191, 260, 84, 84, 39, 4, 77637⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1034, 1078, 1122, 1166, 1210, 1254, 1297, 1339, 1380, 1420, 1459, 1497, 1534, 1570, 1605, 1639, 1672, 1704, 1735, 1765, 1794, 1822, 1849, 1875, 1900, 1924, 1947, 1969, 1990, 2010, 2029, 2047, 2064, 2080, 2095, 2109, 2122, 2134, 2145, 2155, 2164, 2172, 2179, 2185, 2190, 2194, 2197, 2199]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659, 1701, 1743, 1786, 1829, 1873, 1917, 1962, 2007, 2053, 2099, 2146, 2193]
private theorem hMF_o6 : cFastB 92 92 43 378 92 92 = 2200 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 2200 = 46 := by decide +kernel
private theorem hML_o6 : buildCMid 92 92 43 378 (nmin (286 + 1) 92) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 2200 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 286 92 92 43 = (530200, 87606750, 31555810) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 210 92 92 43 50 237 0 = 283437 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 210 92 92 43 50 187 283437 = 2291634 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 210 92 92 43 50 137 2291634 = 7961630 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 210 92 92 43 50 87 7961630 = 18794775 := by decide +kernel
private theorem hTR_o6_4 : triRankChunk 210 92 92 43 50 37 18794775 = 30521858 := by decide +kernel
private theorem hTR_o6_5 : triRankChunk 210 92 92 43 37 0 30521858 = 32194295 := by decide +kernel
private theorem hTR_o6 : triRankFastB 210 286 92 92 43 = 32194295 := by
  apply triRankFastB_of_chunk
  rw [show 286 + 1 = 50 + 237 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 237 = 50 + 187 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 187 = 50 + 137 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  rw [show 137 = 50 + 87 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_3]
  rw [show 87 = 50 + 37 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_4]
  exact hTR_o6_5
private theorem hPK_o6_0 : pluckerChunk 286 92 92 43 378 6 46 cML_o6 rIL_o6 2200 40 430 0 0 = (1561651, 15613610) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 286 92 92 43 378 6 46 cML_o6 rIL_o6 2200 40 390 1561651 15613610 = (11010591, 147602100) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 286 92 92 43 378 6 46 cML_o6 rIL_o6 2200 40 350 11010591 147602100 = (29582874, 564667450) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 286 92 92 43 378 6 46 cML_o6 rIL_o6 2200 40 310 29582874 564667450 = (46347585, 1401100143) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 286 92 92 43 378 6 46 cML_o6 rIL_o6 2200 40 270 46347585 1401100143 = (59718061, 2577294153) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 286 92 92 43 378 6 46 cML_o6 rIL_o6 2200 40 230 59718061 2577294153 = (69568701, 3833998393) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 286 92 92 43 378 6 46 cML_o6 rIL_o6 2200 40 190 69568701 3833998393 = (75899341, 4889633833) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 286 92 92 43 378 6 46 cML_o6 rIL_o6 2200 40 150 75899341 4889633833 = (78817621, 5486796794) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 286 92 92 43 378 6 46 cML_o6 rIL_o6 2200 40 110 78817621 5486796794 = (79345171, 5613465615) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 286 92 92 43 378 6 46 cML_o6 rIL_o6 2200 40 70 79345171 5613465615 = (79345239, 5613484807) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 286 92 92 43 378 6 46 cML_o6 rIL_o6 2200 40 30 79345239 5613484807 = (79345239, 5613484807) := by decide +kernel
private theorem hPK_o6_11 : pluckerChunk 286 92 92 43 378 6 46 cML_o6 rIL_o6 2200 30 0 79345239 5613484807 = (79345239, 5613484807) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 286 92 92 43 378 6 = (79345239, 5613484807) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 92 + 378 = 40 + 430 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 430 = 40 + 390 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 390 = 40 + 350 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 350 = 40 + 310 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 310 = 40 + 270 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 270 = 40 + 230 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 230 = 40 + 190 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 190 = 40 + 150 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 150 = 40 + 110 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 110 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_10]
  exact hPK_o6_11
private theorem row_o6_ok : rowCheck cell6.lo cell6.hi 1 (cell6.ones 6) = true := by
  change rowCheck 1481 1760 1 ⟨210, 286, 92, 92, 43, 6, 68505⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1377, 1428, 1479, 1530, 1581, 1632, 1683, 1734, 1784, 1833, 1881, 1928, 1974, 2019, 2063, 2106, 2148, 2189, 2229, 2268, 2306, 2343, 2379, 2414, 2448, 2481, 2513, 2544, 2574, 2603, 2631, 2658, 2684, 2709, 2733, 2756, 2778, 2799, 2819, 2838, 2856, 2873, 2889, 2904, 2918, 2931, 2943, 2954, 2964, 2973, 2981, 2988, 2994, 2999, 3003, 3006, 3008]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276, 297, 319, 341, 364, 387, 411, 435, 460, 485, 511, 537, 564, 591, 619, 647, 676, 705, 735, 765, 796, 827, 859, 891, 924, 957, 991, 1025, 1060, 1095, 1131, 1167, 1204, 1241, 1279, 1317, 1356, 1395, 1435, 1475, 1516, 1557, 1599, 1641, 1684, 1727, 1771, 1815, 1860, 1905, 1951, 1997, 2044, 2091, 2139, 2187, 2236, 2285, 2335, 2385, 2436, 2487, 2539, 2591, 2644, 2697, 2751, 2805, 2860, 2915, 2971]
private theorem hMF_o7 : cFastB 108 108 50 440 108 108 = 3009 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 3009 = 54 := by decide +kernel
private theorem hML_o7 : buildCMid 108 108 50 440 (nmin (332 + 1) 108) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 10 3009 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 332 108 108 50 = (839511, 161263343, 58630909) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 244 108 108 50 50 283 0 = 357784 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 244 108 108 50 50 233 357784 = 2734887 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 244 108 108 50 50 183 2734887 = 9399927 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 244 108 108 50 50 133 9399927 = 22490488 := by decide +kernel
private theorem hTR_o7_4 : triRankChunk 244 108 108 50 50 83 22490488 = 42573538 := by decide +kernel
private theorem hTR_o7_5 : triRankChunk 244 108 108 50 50 33 42573538 = 57707229 := by decide +kernel
private theorem hTR_o7_6 : triRankChunk 244 108 108 50 33 0 57707229 = 59147129 := by decide +kernel
private theorem hTR_o7 : triRankFastB 244 332 108 108 50 = 59147129 := by
  apply triRankFastB_of_chunk
  rw [show 332 + 1 = 50 + 283 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 283 = 50 + 233 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 233 = 50 + 183 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  rw [show 183 = 50 + 133 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_3]
  rw [show 133 = 50 + 83 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_4]
  rw [show 83 = 50 + 33 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_5]
  exact hTR_o7_6
private theorem hPK_o7_0 : pluckerChunk 332 108 108 50 440 10 54 cML_o7 rIL_o7 3009 28 520 0 0 = (661755, 8595806) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 332 108 108 50 440 10 54 cML_o7 rIL_o7 3009 28 492 661755 8595806 = (4704815, 72197326) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 332 108 108 50 440 10 54 cML_o7 rIL_o7 3009 28 464 4704815 72197326 = (14804580, 262524733) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 332 108 108 50 440 10 54 cML_o7 rIL_o7 3009 28 436 14804580 262524733 = (32962190, 666295694) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 332 108 108 50 440 10 54 cML_o7 rIL_o7 3009 28 408 32962190 666295694 = (53638026, 1365895092) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 332 108 108 50 440 10 54 cML_o7 rIL_o7 3009 28 380 53638026 1365895092 = (72470005, 2407832001) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 332 108 108 50 440 10 54 cML_o7 rIL_o7 3009 28 352 72470005 2407832001 = (89084137, 3759978034) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 332 108 108 50 440 10 54 cML_o7 rIL_o7 3009 28 324 89084137 3759978034 = (103346511, 5317501106) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 332 108 108 50 440 10 54 cML_o7 rIL_o7 3009 28 296 103346511 5317501106 = (115249829, 6949486930) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 332 108 108 50 440 10 54 cML_o7 rIL_o7 3009 28 268 115249829 6949486930 = (124794091, 8523828370) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 332 108 108 50 440 10 54 cML_o7 rIL_o7 3009 28 240 124794091 8523828370 = (131979297, 9908418290) := by decide +kernel
private theorem hPK_o7_11 : pluckerChunk 332 108 108 50 440 10 54 cML_o7 rIL_o7 3009 28 212 131979297 9908418290 = (136807843, 10971713008) := by decide +kernel
private theorem hPK_o7_12 : pluckerChunk 332 108 108 50 440 10 54 cML_o7 rIL_o7 3009 28 184 136807843 10971713008 = (139426102, 11619571753) := by decide +kernel
private theorem hPK_o7_13 : pluckerChunk 332 108 108 50 440 10 54 cML_o7 rIL_o7 3009 28 156 139426102 11619571753 = (140359349, 11876229681) := by decide +kernel
private theorem hPK_o7_14 : pluckerChunk 332 108 108 50 440 10 54 cML_o7 rIL_o7 3009 28 128 140359349 11876229681 = (140450352, 11903771233) := by decide +kernel
private theorem hPK_o7_15 : pluckerChunk 332 108 108 50 440 10 54 cML_o7 rIL_o7 3009 28 100 140450352 11903771233 = (140450352, 11903771233) := by decide +kernel
private theorem hPK_o7_16 : pluckerChunk 332 108 108 50 440 10 54 cML_o7 rIL_o7 3009 28 72 140450352 11903771233 = (140450352, 11903771233) := by decide +kernel
private theorem hPK_o7_17 : pluckerChunk 332 108 108 50 440 10 54 cML_o7 rIL_o7 3009 28 44 140450352 11903771233 = (140450352, 11903771233) := by decide +kernel
private theorem hPK_o7_18 : pluckerChunk 332 108 108 50 440 10 54 cML_o7 rIL_o7 3009 28 16 140450352 11903771233 = (140450352, 11903771233) := by decide +kernel
private theorem hPK_o7_19 : pluckerChunk 332 108 108 50 440 10 54 cML_o7 rIL_o7 3009 16 0 140450352 11903771233 = (140450352, 11903771233) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 332 108 108 50 440 10 = (140450352, 11903771233) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 108 + 440 = 28 + 520 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 520 = 28 + 492 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 492 = 28 + 464 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 464 = 28 + 436 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 436 = 28 + 408 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 408 = 28 + 380 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 380 = 28 + 352 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 352 = 28 + 324 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 324 = 28 + 296 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 296 = 28 + 268 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  rw [show 268 = 28 + 240 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_10]
  rw [show 240 = 28 + 212 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_11]
  rw [show 212 = 28 + 184 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_12]
  rw [show 184 = 28 + 156 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_13]
  rw [show 156 = 28 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_14]
  rw [show 128 = 28 + 100 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_15]
  rw [show 100 = 28 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_16]
  rw [show 72 = 28 + 44 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_17]
  rw [show 44 = 28 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_18]
  exact hPK_o7_19
private theorem row_o7_ok : rowCheck cell6.lo cell6.hi 1 (cell6.ones 7) = true := by
  change rowCheck 1481 1760 1 ⟨244, 332, 108, 108, 50, 10, 111422⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1484, 1537, 1590, 1643, 1696, 1749, 1802, 1855, 1907, 1958, 2008, 2057, 2105, 2152, 2198, 2243, 2287, 2330, 2372, 2413, 2453, 2492, 2530, 2567, 2603, 2638, 2672, 2705, 2737, 2768, 2798, 2827, 2855, 2882, 2908, 2933, 2957, 2980, 3002, 3023, 3043, 3062, 3080, 3097, 3113, 3128, 3142, 3155, 3167, 3178, 3188, 3197, 3205, 3212, 3218, 3223, 3227, 3230, 3232]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308, 331, 354, 378, 402, 427, 452, 478, 504, 531, 558, 586, 614, 643, 672, 702, 732, 763, 794, 826, 858, 891, 924, 958, 992, 1027, 1062, 1098, 1134, 1171, 1208, 1246, 1284, 1323, 1362, 1402, 1442, 1483, 1524, 1566, 1608, 1651, 1694, 1738, 1782, 1827, 1872, 1918, 1964, 2011, 2058, 2106, 2154, 2203, 2252, 2302, 2352, 2403, 2454, 2506, 2558, 2611, 2664, 2718, 2772, 2827, 2882, 2938, 2994, 3051, 3108, 3166, 3224]
private theorem hMF_o8 : cFastB 112 112 52 456 112 112 = 3233 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 3233 = 56 := by decide +kernel
private theorem hML_o8 : buildCMid 112 112 52 456 (nmin (344 + 1) 112) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 11 3233 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 344 112 112 52 = (934337, 185988024, 67688526) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 253 112 112 52 50 295 0 = 378251 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 253 112 112 52 50 245 378251 = 2851626 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 253 112 112 52 50 195 2851626 = 9769892 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 253 112 112 52 50 145 9769892 = 23399156 := by decide +kernel
private theorem hTR_o8_4 : triRankChunk 253 112 112 52 50 95 23399156 = 44830215 := by decide +kernel
private theorem hTR_o8_5 : triRankChunk 253 112 112 52 50 45 44830215 = 64735003 := by decide +kernel
private theorem hTR_o8_6 : triRankChunk 253 112 112 52 45 0 64735003 = 68302303 := by decide +kernel
private theorem hTR_o8 : triRankFastB 253 344 112 112 52 = 68302303 := by
  apply triRankFastB_of_chunk
  rw [show 344 + 1 = 50 + 295 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 295 = 50 + 245 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 245 = 50 + 195 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  rw [show 195 = 50 + 145 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_3]
  rw [show 145 = 50 + 95 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_4]
  rw [show 95 = 50 + 45 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_5]
  exact hTR_o8_6
private theorem hPK_o8_0 : pluckerChunk 344 112 112 52 456 11 56 cML_o8 rIL_o8 3233 28 540 0 0 = (685240, 9585856) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 344 112 112 52 456 11 56 cML_o8 rIL_o8 3233 28 512 685240 9585856 = (4878989, 79741560) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 344 112 112 52 456 11 56 cML_o8 rIL_o8 3233 28 484 4878989 79741560 = (15377383, 288001821) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 344 112 112 52 456 11 56 cML_o8 rIL_o8 3233 28 456 15377383 288001821 = (34403257, 727571087) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 344 112 112 52 456 11 56 cML_o8 rIL_o8 3233 28 428 34403257 727571087 = (57619523, 1490210004) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 344 112 112 52 456 11 56 cML_o8 rIL_o8 3233 28 400 57619523 1490210004 = (78922128, 2632199719) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 344 112 112 52 456 11 56 cML_o8 rIL_o8 3233 28 372 78922128 2632199719 = (97889104, 4132840353) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 344 112 112 52 456 11 56 cML_o8 rIL_o8 3233 28 344 97889104 4132840353 = (114338502, 5890095545) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 344 112 112 52 456 11 56 cML_o8 rIL_o8 3233 28 316 114338502 5890095545 = (128253228, 7765026001) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 344 112 112 52 456 11 56 cML_o8 rIL_o8 3233 28 288 128253228 7765026001 = (139633282, 9615690089) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 344 112 112 52 456 11 56 cML_o8 rIL_o8 3233 28 260 139633282 9615690089 = (148478664, 11300146177) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 344 112 112 52 456 11 56 cML_o8 rIL_o8 3233 28 232 148478664 11300146177 = (154789379, 12676453798) := by decide +kernel
private theorem hPK_o8_12 : pluckerChunk 344 112 112 52 456 11 56 cML_o8 rIL_o8 3233 28 204 154789379 12676453798 = (158617147, 13616000749) := by decide +kernel
private theorem hPK_o8_13 : pluckerChunk 344 112 112 52 456 11 56 cML_o8 rIL_o8 3233 28 176 158617147 13616000749 = (160352237, 14089455642) := by decide +kernel
private theorem hPK_o8_14 : pluckerChunk 344 112 112 52 456 11 56 cML_o8 rIL_o8 3233 28 148 160352237 14089455642 = (160740807, 14206428829) := by decide +kernel
private theorem hPK_o8_15 : pluckerChunk 344 112 112 52 456 11 56 cML_o8 rIL_o8 3233 28 120 160740807 14206428829 = (160744283, 14207581174) := by decide +kernel
private theorem hPK_o8_16 : pluckerChunk 344 112 112 52 456 11 56 cML_o8 rIL_o8 3233 28 92 160744283 14207581174 = (160744283, 14207581174) := by decide +kernel
private theorem hPK_o8_17 : pluckerChunk 344 112 112 52 456 11 56 cML_o8 rIL_o8 3233 28 64 160744283 14207581174 = (160744283, 14207581174) := by decide +kernel
private theorem hPK_o8_18 : pluckerChunk 344 112 112 52 456 11 56 cML_o8 rIL_o8 3233 28 36 160744283 14207581174 = (160744283, 14207581174) := by decide +kernel
private theorem hPK_o8_19 : pluckerChunk 344 112 112 52 456 11 56 cML_o8 rIL_o8 3233 28 8 160744283 14207581174 = (160744283, 14207581174) := by decide +kernel
private theorem hPK_o8_20 : pluckerChunk 344 112 112 52 456 11 56 cML_o8 rIL_o8 3233 8 0 160744283 14207581174 = (160744283, 14207581174) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 344 112 112 52 456 11 = (160744283, 14207581174) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 112 + 456 = 28 + 540 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 540 = 28 + 512 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 512 = 28 + 484 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 484 = 28 + 456 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 456 = 28 + 428 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 428 = 28 + 400 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 400 = 28 + 372 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 372 = 28 + 344 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 344 = 28 + 316 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 316 = 28 + 288 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 288 = 28 + 260 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  rw [show 260 = 28 + 232 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_11]
  rw [show 232 = 28 + 204 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_12]
  rw [show 204 = 28 + 176 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_13]
  rw [show 176 = 28 + 148 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_14]
  rw [show 148 = 28 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_15]
  rw [show 120 = 28 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_16]
  rw [show 92 = 28 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_17]
  rw [show 64 = 28 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_18]
  rw [show 36 = 28 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_19]
  exact hPK_o8_20
private theorem row_o8_ok : rowCheck cell6.lo cell6.hi 1 (cell6.ones 8) = true := by
  change rowCheck 1481 1760 1 ⟨253, 344, 112, 112, 52, 11, 53608⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1034, 1078, 1122, 1166, 1210, 1254, 1298, 1342, 1385, 1427, 1468, 1508, 1547, 1585, 1622, 1658, 1693, 1727, 1760, 1792, 1823, 1853, 1882, 1910, 1937, 1963, 1988, 2012, 2035, 2057, 2078, 2098, 2117, 2135, 2152, 2168, 2183, 2197, 2210, 2222, 2233, 2243, 2252, 2260, 2267, 2273, 2278, 2282, 2285, 2287]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222, 1257, 1293, 1329, 1366, 1403, 1441, 1479, 1518, 1557, 1597, 1637, 1678, 1719, 1761, 1803, 1846, 1889, 1933, 1977, 2022, 2067, 2113, 2159, 2206, 2253]
private theorem hMF_o9 : cFastB 94 94 43 382 94 94 = 2288 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 2288 = 47 := by decide +kernel
private theorem hML_o9 : buildCMid 94 94 43 382 (nmin (288 + 1) 94) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 2288 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 288 94 94 43 = (553696, 92301924, 33609884) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 212 94 94 43 50 239 0 = 317243 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 212 94 94 43 50 189 317243 = 2447493 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 212 94 94 43 50 139 2447493 = 8368724 := by decide +kernel
private theorem hTR_o9_3 : triRankChunk 212 94 94 43 50 89 8368724 = 19636368 := by decide +kernel
private theorem hTR_o9_4 : triRankChunk 212 94 94 43 50 39 19636368 = 32012556 := by decide +kernel
private theorem hTR_o9_5 : triRankChunk 212 94 94 43 39 0 32012556 = 33968666 := by decide +kernel
private theorem hTR_o9 : triRankFastB 212 288 94 94 43 = 33968666 := by
  apply triRankFastB_of_chunk
  rw [show 288 + 1 = 50 + 239 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 239 = 50 + 189 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  rw [show 189 = 50 + 139 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_2]
  rw [show 139 = 50 + 89 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_3]
  rw [show 89 = 50 + 39 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_4]
  exact hTR_o9_5
private theorem hPK_o9_0 : pluckerChunk 288 94 94 43 382 1 47 cML_o9 rIL_o9 2288 40 436 0 0 = (1603301, 8012478) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 288 94 94 43 382 1 47 cML_o9 rIL_o9 2288 40 396 1603301 8012478 = (11326291, 95169168) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 288 94 94 43 382 1 47 cML_o9 rIL_o9 2288 40 356 11326291 95169168 = (31095536, 410858152) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 288 94 94 43 382 1 47 cML_o9 rIL_o9 2288 40 316 31095536 410858152 = (49740524, 1117550386) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 288 94 94 43 382 1 47 cML_o9 rIL_o9 2288 40 276 49740524 1117550386 = (65097343, 2239979555) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 288 94 94 43 382 1 47 cML_o9 rIL_o9 2288 40 236 65097343 2239979555 = (76803223, 3557941635) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 288 94 94 43 382 1 47 cML_o9 rIL_o9 2288 40 196 76803223 3557941635 = (84848303, 4780028515) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 288 94 94 43 382 1 47 cML_o9 rIL_o9 2288 40 156 84848303 4780028515 = (89265783, 5620449310) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 288 94 94 43 382 1 47 cML_o9 rIL_o9 2288 40 116 89265783 5620449310 = (90642523, 5932899143) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 288 94 94 43 382 1 47 cML_o9 rIL_o9 2288 40 76 90642523 5932899143 = (90700593, 5948114728) := by decide +kernel
private theorem hPK_o9_10 : pluckerChunk 288 94 94 43 382 1 47 cML_o9 rIL_o9 2288 40 36 90700593 5948114728 = (90700593, 5948114728) := by decide +kernel
private theorem hPK_o9_11 : pluckerChunk 288 94 94 43 382 1 47 cML_o9 rIL_o9 2288 36 0 90700593 5948114728 = (90700593, 5948114728) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 288 94 94 43 382 1 = (90700593, 5948114728) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 94 + 382 = 40 + 436 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 436 = 40 + 396 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 396 = 40 + 356 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 356 = 40 + 316 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 316 = 40 + 276 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 276 = 40 + 236 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 236 = 40 + 196 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 196 = 40 + 156 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  rw [show 156 = 40 + 116 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_8]
  rw [show 116 = 40 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_9]
  rw [show 76 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_10]
  exact hPK_o9_11
private theorem row_o9_ok : rowCheck cell6.lo cell6.hi 1 (cell6.ones 9) = true := by
  change rowCheck 1481 1760 1 ⟨212, 288, 94, 94, 43, 1, 797⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 203, 218, 232, 245, 257, 268, 278, 287, 295, 302, 308, 313, 317, 320, 322]
private def rIL_h0 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315]
private theorem hMF_h0 : cFastB 34 34 16 140 34 34 = 323 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 323 = 17 := by decide +kernel
private theorem hML_h0 : buildCMid 34 34 16 140 (nmin (106 + 1) 34) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 2 323 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 106 34 34 16 = (29070, 1779084, 635868) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 78 34 34 16 80 27 0 = 467553 := by decide +kernel
private theorem hTR_h0_1 : triRankChunk 78 34 34 16 27 0 467553 = 662927 := by decide +kernel
private theorem hTR_h0 : triRankFastB 78 106 34 34 16 = 662927 := by
  apply triRankFastB_of_chunk
  rw [show 106 + 1 = 80 + 27 by decide, triRankChunk_add, Nat.zero_add, hTR_h0_0]
  exact hTR_h0_1
private theorem hPK_h0_0 : pluckerChunk 106 34 34 16 140 2 17 cML_h0 rIL_h0 323 40 134 0 0 = (491393, 3103702) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 106 34 34 16 140 2 17 cML_h0 rIL_h0 323 40 94 491393 3103702 = (1309903, 23358080) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 106 34 34 16 140 2 17 cML_h0 rIL_h0 323 40 54 1309903 23358080 = (1621054, 42195477) := by decide +kernel
private theorem hPK_h0_3 : pluckerChunk 106 34 34 16 140 2 17 cML_h0 rIL_h0 323 40 14 1621054 42195477 = (1631058, 43097842) := by decide +kernel
private theorem hPK_h0_4 : pluckerChunk 106 34 34 16 140 2 17 cML_h0 rIL_h0 323 14 0 1631058 43097842 = (1631058, 43097842) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 106 34 34 16 140 2 = (1631058, 43097842) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 34 + 140 = 40 + 134 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 134 = 40 + 94 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  rw [show 94 = 40 + 54 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_2]
  rw [show 54 = 40 + 14 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_3]
  exact hPK_h0_4
private theorem row_h0_ok : rowCheck cell6.lo cell6.hi 2 (cell6.h0) = true := by
  change rowCheck 1481 1760 2 ⟨78, 106, 34, 34, 16, 2, 102⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

theorem window6_ok : windowCheck cell6 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h0_ok

private def cML_z0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 614, 642, 669, 695, 720, 744, 767, 789, 810, 830, 849, 867, 884, 900, 915, 929, 942, 954, 965, 975, 984, 992, 999, 1005, 1010, 1014, 1017, 1019]
private def rIL_z0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306, 327, 349, 371, 394, 417, 441, 465, 490, 515, 541, 567, 594, 621, 649, 677, 706, 735, 765, 795, 826, 857, 889, 921, 954, 987]
private theorem hMF_z0 : cFastB 62 62 29 257 62 62 = 1020 := by decide +kernel
private theorem hsB_z0 : Nat.sqrt 1020 = 31 := by decide +kernel
private theorem hML_z0 : buildCMid 62 62 29 257 (nmin (195 + 1) 62) 0 = cML_z0 := by decide +kernel
private theorem hRL_z0 : buildRInf 9 1020 200 1 = rIL_z0 := by decide +kernel
private theorem hPK_z0_0 : pluckerChunk 195 62 62 29 257 9 31 cML_z0 rIL_z0 1020 40 279 0 0 = (1002351, 13042797) := by decide +kernel
private theorem hPK_z0_1 : pluckerChunk 195 62 62 29 257 9 31 cML_z0 rIL_z0 1020 40 239 1002351 13042797 = (5988884, 110122911) := by decide +kernel
private theorem hPK_z0_2 : pluckerChunk 195 62 62 29 257 9 31 cML_z0 rIL_z0 1020 40 199 5988884 110122911 = (10723985, 337048751) := by decide +kernel
private theorem hPK_z0_3 : pluckerChunk 195 62 62 29 257 9 31 cML_z0 rIL_z0 1020 40 159 10723985 337048751 = (13833825, 608013911) := by decide +kernel
private theorem hPK_z0_4 : pluckerChunk 195 62 62 29 257 9 31 cML_z0 rIL_z0 1020 40 119 13833825 608013911 = (15314051, 793553217) := by decide +kernel
private theorem hPK_z0_5 : pluckerChunk 195 62 62 29 257 9 31 cML_z0 rIL_z0 1020 40 79 15314051 793553217 = (15525055, 827077559) := by decide +kernel
private theorem hPK_z0_6 : pluckerChunk 195 62 62 29 257 9 31 cML_z0 rIL_z0 1020 40 39 15525055 827077559 = (15525055, 827077559) := by decide +kernel
private theorem hPK_z0_7 : pluckerChunk 195 62 62 29 257 9 31 cML_z0 rIL_z0 1020 39 0 15525055 827077559 = (15525055, 827077559) := by decide +kernel
private theorem hPK_z0 : pluckerUGFast 195 62 62 29 257 9 = (15525055, 827077559) := by
  apply pluckerUGFast_of_chunk hMF_z0 hsB_z0 hML_z0 hRL_z0
  rw [show 62 + 257 = 40 + 279 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_0]
  rw [show 279 = 40 + 239 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_1]
  rw [show 239 = 40 + 199 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_2]
  rw [show 199 = 40 + 159 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_3]
  rw [show 159 = 40 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_4]
  rw [show 119 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_5]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_6]
  exact hPK_z0_7
private def cML_v0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 614, 642, 669, 695, 720, 744, 767, 789, 810, 830, 849, 867, 884, 900, 915, 929, 942, 954, 965, 975, 984, 992, 999, 1005, 1010, 1014, 1017, 1019]
private def rIL_v0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972]
private theorem hMF_v0 : cFastB 62 62 29 257 62 62 = 1020 := by decide +kernel
private theorem hsB_v0 : Nat.sqrt 1020 = 31 := by decide +kernel
private theorem hML_v0 : buildCMid 62 62 29 257 (nmin (195 + 1) 62) 0 = cML_v0 := by decide +kernel
private theorem hRL_v0 : buildRInf 45 1020 200 1 = rIL_v0 := by decide +kernel
private theorem hTS_v0 : triStatsFast 195 62 62 29 = (168300, 18930605, 6741385) := by decide +kernel
private theorem hTR_v0_0 : triRankChunk 143 62 62 29 80 116 0 = 795399 := by decide +kernel
private theorem hTR_v0_1 : triRankChunk 143 62 62 29 80 36 795399 = 5997857 := by decide +kernel
private theorem hTR_v0_2 : triRankChunk 143 62 62 29 36 0 5997857 = 6976209 := by decide +kernel
private theorem hTR_v0 : triRankFastB 143 195 62 62 29 = 6976209 := by
  apply triRankFastB_of_chunk
  rw [show 195 + 1 = 80 + 116 by decide, triRankChunk_add, Nat.zero_add, hTR_v0_0]
  rw [show 116 = 80 + 36 by decide, triRankChunk_add, Nat.zero_add, hTR_v0_1]
  exact hTR_v0_2
private theorem hPK_v0_0 : pluckerChunk 195 62 62 29 257 45 31 cML_v0 rIL_v0 1020 40 279 0 0 = (788151, 38637429) := by decide +kernel
private theorem hPK_v0_1 : pluckerChunk 195 62 62 29 257 45 31 cML_v0 rIL_v0 1020 40 239 788151 38637429 = (4512163, 250067382) := by decide +kernel
private theorem hPK_v0_2 : pluckerChunk 195 62 62 29 257 45 31 cML_v0 rIL_v0 1020 40 199 4512163 250067382 = (7555003, 521713102) := by decide +kernel
private theorem hPK_v0_3 : pluckerChunk 195 62 62 29 257 45 31 cML_v0 rIL_v0 1020 40 159 7555003 521713102 = (8966468, 702305829) := by decide +kernel
private theorem hPK_v0_4 : pluckerChunk 195 62 62 29 257 45 31 cML_v0 rIL_v0 1020 40 119 8966468 702305829 = (9112705, 725996709) := by decide +kernel
private theorem hPK_v0_5 : pluckerChunk 195 62 62 29 257 45 31 cML_v0 rIL_v0 1020 40 79 9112705 725996709 = (9112705, 725996709) := by decide +kernel
private theorem hPK_v0_6 : pluckerChunk 195 62 62 29 257 45 31 cML_v0 rIL_v0 1020 40 39 9112705 725996709 = (9112705, 725996709) := by decide +kernel
private theorem hPK_v0_7 : pluckerChunk 195 62 62 29 257 45 31 cML_v0 rIL_v0 1020 39 0 9112705 725996709 = (9112705, 725996709) := by decide +kernel
private theorem hPK_v0 : pluckerUGFast 195 62 62 29 257 45 = (9112705, 725996709) := by
  apply pluckerUGFast_of_chunk hMF_v0 hsB_v0 hML_v0 hRL_v0
  rw [show 62 + 257 = 40 + 279 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_0]
  rw [show 279 = 40 + 239 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_1]
  rw [show 239 = 40 + 199 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_2]
  rw [show 199 = 40 + 159 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_3]
  rw [show 159 = 40 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_4]
  rw [show 119 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_5]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_6]
  exact hPK_v0_7

theorem proof6stage0 :
    skewCheck cell6.lo cell6.hi 25000 9 ⟨143, 195, 62, 62, 29, 45, 137⟩ = true := by
  change skewCheck 1481 1760 25000 9 ⟨143, 195, 62, 62, 29, 45, 137⟩ = true
  exact skewCheck_of_vals hTS_v0 hTR_v0 hPK_z0 hPK_v0 (by decide +kernel)

private def cML_z1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 579, 606, 632, 657, 681, 704, 726, 747, 767, 786, 804, 821, 837, 852, 866, 879, 891, 902, 912, 921, 929, 936, 942, 947, 951, 954, 956]
private def rIL_z1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352, 377, 403, 429, 456, 483, 511, 539, 568, 597, 627, 657, 688, 719, 751, 783, 816, 849, 883, 917, 952]
private theorem hMF_z1 : cFastB 60 60 28 249 60 60 = 957 := by decide +kernel
private theorem hsB_z1 : Nat.sqrt 957 = 30 := by decide +kernel
private theorem hML_z1 : buildCMid 60 60 28 249 (nmin (189 + 1) 60) 0 = cML_z1 := by decide +kernel
private theorem hRL_z1 : buildRInf 13 957 200 1 = rIL_z1 := by decide +kernel
private theorem hPK_z1_0 : pluckerChunk 189 60 60 28 249 13 30 cML_z1 rIL_z1 957 40 269 0 0 = (942851, 16042311) := by decide +kernel
private theorem hPK_z1_1 : pluckerChunk 189 60 60 28 249 13 30 cML_z1 rIL_z1 957 40 229 942851 16042311 = (5410597, 125915282) := by decide +kernel
private theorem hPK_z1_2 : pluckerChunk 189 60 60 28 249 13 30 cML_z1 rIL_z1 957 40 189 5410597 125915282 = (9341252, 347001109) := by decide +kernel
private theorem hPK_z1_3 : pluckerChunk 189 60 60 28 249 13 30 cML_z1 rIL_z1 957 40 149 9341252 347001109 = (11741072, 576293649) := by decide +kernel
private theorem hPK_z1_4 : pluckerChunk 189 60 60 28 249 13 30 cML_z1 rIL_z1 957 40 109 11741072 576293649 = (12629933, 694363629) := by decide +kernel
private theorem hPK_z1_5 : pluckerChunk 189 60 60 28 249 13 30 cML_z1 rIL_z1 957 40 69 12629933 694363629 = (12668098, 700697879) := by decide +kernel
private theorem hPK_z1_6 : pluckerChunk 189 60 60 28 249 13 30 cML_z1 rIL_z1 957 40 29 12668098 700697879 = (12668098, 700697879) := by decide +kernel
private theorem hPK_z1_7 : pluckerChunk 189 60 60 28 249 13 30 cML_z1 rIL_z1 957 29 0 12668098 700697879 = (12668098, 700697879) := by decide +kernel
private theorem hPK_z1 : pluckerUGFast 189 60 60 28 249 13 = (12668098, 700697879) := by
  apply pluckerUGFast_of_chunk hMF_z1 hsB_z1 hML_z1 hRL_z1
  rw [show 60 + 249 = 40 + 269 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_0]
  rw [show 269 = 40 + 229 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_1]
  rw [show 229 = 40 + 189 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_2]
  rw [show 189 = 40 + 149 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_3]
  rw [show 149 = 40 + 109 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_4]
  rw [show 109 = 40 + 69 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_5]
  rw [show 69 = 40 + 29 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_6]
  exact hPK_z1_7
private def cML_v1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 579, 606, 632, 657, 681, 704, 726, 747, 767, 786, 804, 821, 837, 852, 866, 879, 891, 902, 912, 921, 929, 936, 942, 947, 951, 954, 956]
private def rIL_v1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919]
private theorem hMF_v1 : cFastB 60 60 28 249 60 60 = 957 := by decide +kernel
private theorem hsB_v1 : Nat.sqrt 957 = 30 := by decide +kernel
private theorem hML_v1 : buildCMid 60 60 28 249 (nmin (189 + 1) 60) 0 = cML_v1 := by decide +kernel
private theorem hRL_v1 : buildRInf 36 957 200 1 = rIL_v1 := by decide +kernel
private theorem hTS_v1 : triStatsFast 189 60 60 28 = (153120, 16689761, 5933922) := by decide +kernel
private theorem hTR_v1_0 : triRankChunk 139 60 60 28 80 110 0 = 783291 := by decide +kernel
private theorem hTR_v1_1 : triRankChunk 139 60 60 28 80 30 783291 = 5615039 := by decide +kernel
private theorem hTR_v1_2 : triRankChunk 139 60 60 28 30 0 5615039 = 6196489 := by decide +kernel
private theorem hTR_v1 : triRankFastB 139 189 60 60 28 = 6196489 := by
  apply triRankFastB_of_chunk
  rw [show 189 + 1 = 80 + 110 by decide, triRankChunk_add, Nat.zero_add, hTR_v1_0]
  rw [show 110 = 80 + 30 by decide, triRankChunk_add, Nat.zero_add, hTR_v1_1]
  exact hTR_v1_2
private theorem hPK_v1_0 : pluckerChunk 189 60 60 28 249 36 30 cML_v1 rIL_v1 957 40 269 0 0 = (806001, 32257587) := by decide +kernel
private theorem hPK_v1_1 : pluckerChunk 189 60 60 28 249 36 30 cML_v1 rIL_v1 957 40 229 806001 32257587 = (4491556, 211072541) := by decide +kernel
private theorem hPK_v1_2 : pluckerChunk 189 60 60 28 249 36 30 cML_v1 rIL_v1 957 40 189 4491556 211072541 = (7431856, 452285481) := by decide +kernel
private theorem hPK_v1_3 : pluckerChunk 189 60 60 28 249 36 30 cML_v1 rIL_v1 957 40 149 7431856 452285481 = (8841106, 622499389) := by decide +kernel
private theorem hPK_v1_4 : pluckerChunk 189 60 60 28 249 36 30 cML_v1 rIL_v1 957 40 109 8841106 622499389 = (9010051, 648643168) := by decide +kernel
private theorem hPK_v1_5 : pluckerChunk 189 60 60 28 249 36 30 cML_v1 rIL_v1 957 40 69 9010051 648643168 = (9010051, 648643168) := by decide +kernel
private theorem hPK_v1_6 : pluckerChunk 189 60 60 28 249 36 30 cML_v1 rIL_v1 957 40 29 9010051 648643168 = (9010051, 648643168) := by decide +kernel
private theorem hPK_v1_7 : pluckerChunk 189 60 60 28 249 36 30 cML_v1 rIL_v1 957 29 0 9010051 648643168 = (9010051, 648643168) := by decide +kernel
private theorem hPK_v1 : pluckerUGFast 189 60 60 28 249 36 = (9010051, 648643168) := by
  apply pluckerUGFast_of_chunk hMF_v1 hsB_v1 hML_v1 hRL_v1
  rw [show 60 + 249 = 40 + 269 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_0]
  rw [show 269 = 40 + 229 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_1]
  rw [show 229 = 40 + 189 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_2]
  rw [show 189 = 40 + 149 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_3]
  rw [show 149 = 40 + 109 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_4]
  rw [show 109 = 40 + 69 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_5]
  rw [show 69 = 40 + 29 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_6]
  exact hPK_v1_7

theorem proof6stage1 :
    skewCheck cell6.lo cell6.hi 25000 13 ⟨139, 189, 60, 60, 28, 36, 147⟩ = true := by
  change skewCheck 1481 1760 25000 13 ⟨139, 189, 60, 60, 28, 36, 147⟩ = true
  exact skewCheck_of_vals hTS_v1 hTR_v1 hPK_z1 hPK_v1 (by decide +kernel)

private def cML_z2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 506, 530, 553, 575, 596, 616, 635, 653, 670, 686, 701, 715, 728, 740, 751, 761, 770, 778, 785, 791, 796, 800, 803, 805]
private def rIL_z2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 362, 394, 426, 459, 492, 526, 560, 595, 630, 666, 702, 739, 776]
private theorem hMF_z2 : cFastB 55 55 25 231 55 55 = 806 := by decide +kernel
private theorem hsB_z2 : Nat.sqrt 806 = 28 := by decide +kernel
private theorem hML_z2 : buildCMid 55 55 25 231 (nmin (176 + 1) 55) 0 = cML_z2 := by decide +kernel
private theorem hRL_z2 : buildRInf 20 806 200 1 = rIL_z2 := by decide +kernel
private theorem hPK_z2_0 : pluckerChunk 176 55 55 25 231 20 28 cML_z2 rIL_z2 806 40 246 0 0 = (823851, 19789488) := by decide +kernel
private theorem hPK_z2_1 : pluckerChunk 176 55 55 25 231 20 28 cML_z2 rIL_z2 806 40 206 823851 19789488 = (4207897, 136133548) := by decide +kernel
private theorem hPK_z2_2 : pluckerChunk 176 55 55 25 231 20 28 cML_z2 rIL_z2 806 40 166 4207897 136133548 = (6733097, 312668288) := by decide +kernel
private theorem hPK_z2_3 : pluckerChunk 176 55 55 25 231 20 28 cML_z2 rIL_z2 806 40 126 6733097 312668288 = (7968713, 446841132) := by decide +kernel
private theorem hPK_z2_4 : pluckerChunk 176 55 55 25 231 20 28 cML_z2 rIL_z2 806 40 86 7968713 446841132 = (8131253, 469942304) := by decide +kernel
private theorem hPK_z2_5 : pluckerChunk 176 55 55 25 231 20 28 cML_z2 rIL_z2 806 40 46 8131253 469942304 = (8131253, 469942304) := by decide +kernel
private theorem hPK_z2_6 : pluckerChunk 176 55 55 25 231 20 28 cML_z2 rIL_z2 806 40 6 8131253 469942304 = (8131253, 469942304) := by decide +kernel
private theorem hPK_z2_7 : pluckerChunk 176 55 55 25 231 20 28 cML_z2 rIL_z2 806 6 0 8131253 469942304 = (8131253, 469942304) := by decide +kernel
private theorem hPK_z2 : pluckerUGFast 176 55 55 25 231 20 = (8131253, 469942304) := by
  apply pluckerUGFast_of_chunk hMF_z2 hsB_z2 hML_z2 hRL_z2
  rw [show 55 + 231 = 40 + 246 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_0]
  rw [show 246 = 40 + 206 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_1]
  rw [show 206 = 40 + 166 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_2]
  rw [show 166 = 40 + 126 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_3]
  rw [show 126 = 40 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_4]
  rw [show 86 = 40 + 46 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_5]
  rw [show 46 = 40 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_6]
  exact hPK_z2_7
private def cML_v2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 506, 530, 553, 575, 596, 616, 635, 653, 670, 686, 701, 715, 728, 740, 751, 761, 770, 778, 785, 791, 796, 800, 803, 805]
private def rIL_v2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 431, 466, 501, 537, 573, 610, 647, 685, 723, 762, 801]
private theorem hMF_v2 : cFastB 55 55 25 231 55 55 = 806 := by decide +kernel
private theorem hsB_v2 : Nat.sqrt 806 = 28 := by decide +kernel
private theorem hML_v2 : buildCMid 55 55 25 231 (nmin (176 + 1) 55) 0 = cML_v2 := by decide +kernel
private theorem hRL_v2 : buildRInf 22 806 200 1 = rIL_v2 := by decide +kernel
private theorem hTS_v2 : triStatsFast 176 55 55 25 = (120497, 12205661, 4272775) := by decide +kernel
private theorem hTR_v2_0 : triRankChunk 129 55 55 25 80 97 0 = 692798 := by decide +kernel
private theorem hTR_v2_1 : triRankChunk 129 55 55 25 80 17 692798 = 4406427 := by decide +kernel
private theorem hTR_v2_2 : triRankChunk 129 55 55 25 17 0 4406427 = 4519800 := by decide +kernel
private theorem hTR_v2 : triRankFastB 129 176 55 55 25 = 4519800 := by
  apply triRankFastB_of_chunk
  rw [show 176 + 1 = 80 + 97 by decide, triRankChunk_add, Nat.zero_add, hTR_v2_0]
  rw [show 97 = 80 + 17 by decide, triRankChunk_add, Nat.zero_add, hTR_v2_1]
  exact hTR_v2_2
private theorem hPK_v2_0 : pluckerChunk 176 55 55 25 231 22 28 cML_v2 rIL_v2 806 40 246 0 0 = (811951, 21128112) := by decide +kernel
private theorem hPK_v2_1 : pluckerChunk 176 55 55 25 231 22 28 cML_v2 rIL_v2 806 40 206 811951 21128112 = (4134154, 142334887) := by decide +kernel
private theorem hPK_v2_2 : pluckerChunk 176 55 55 25 231 22 28 cML_v2 rIL_v2 806 40 166 4134154 142334887 = (6588114, 319277107) := by decide +kernel
private theorem hPK_v2_3 : pluckerChunk 176 55 55 25 231 22 28 cML_v2 rIL_v2 806 40 126 6588114 319277107 = (7752555, 448165359) := by decide +kernel
private theorem hPK_v2_4 : pluckerChunk 176 55 55 25 231 22 28 cML_v2 rIL_v2 806 40 86 7752555 448165359 = (7883020, 466957775) := by decide +kernel
private theorem hPK_v2_5 : pluckerChunk 176 55 55 25 231 22 28 cML_v2 rIL_v2 806 40 46 7883020 466957775 = (7883020, 466957775) := by decide +kernel
private theorem hPK_v2_6 : pluckerChunk 176 55 55 25 231 22 28 cML_v2 rIL_v2 806 40 6 7883020 466957775 = (7883020, 466957775) := by decide +kernel
private theorem hPK_v2_7 : pluckerChunk 176 55 55 25 231 22 28 cML_v2 rIL_v2 806 6 0 7883020 466957775 = (7883020, 466957775) := by decide +kernel
private theorem hPK_v2 : pluckerUGFast 176 55 55 25 231 22 = (7883020, 466957775) := by
  apply pluckerUGFast_of_chunk hMF_v2 hsB_v2 hML_v2 hRL_v2
  rw [show 55 + 231 = 40 + 246 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_0]
  rw [show 246 = 40 + 206 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_1]
  rw [show 206 = 40 + 166 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_2]
  rw [show 166 = 40 + 126 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_3]
  rw [show 126 = 40 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_4]
  rw [show 86 = 40 + 46 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_5]
  rw [show 46 = 40 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_6]
  exact hPK_v2_7

theorem proof6stage2 :
    skewCheck cell6.lo cell6.hi 25000 20 ⟨129, 176, 55, 55, 25, 22, 160⟩ = true := by
  change skewCheck 1481 1760 25000 20 ⟨129, 176, 55, 55, 25, 22, 160⟩ = true
  exact skewCheck_of_vals hTS_v2 hTR_v2 hPK_z2 hPK_v2 (by decide +kernel)

private def cML_z3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 437, 459, 480, 500, 519, 537, 554, 570, 585, 599, 612, 624, 635, 645, 654, 662, 669, 675, 680, 684, 687, 689]
private def rIL_z3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 431, 466, 501, 537, 573, 610, 647, 685]
private theorem hMF_z3 : cFastB 51 51 22 215 51 51 = 690 := by decide +kernel
private theorem hsB_z3 : Nat.sqrt 690 = 26 := by decide +kernel
private theorem hML_z3 : buildCMid 51 51 22 215 (nmin (164 + 1) 51) 0 = cML_z3 := by decide +kernel
private theorem hRL_z3 : buildRInf 22 690 200 1 = rIL_z3 := by decide +kernel
private theorem hPK_z3_0 : pluckerChunk 164 51 51 22 215 22 26 cML_z3 rIL_z3 690 40 226 0 0 = (740551, 19273644) := by decide +kernel
private theorem hPK_z3_1 : pluckerChunk 164 51 51 22 215 22 26 cML_z3 rIL_z3 690 40 186 740551 19273644 = (3374382, 120683998) := by decide +kernel
private theorem hPK_z3_2 : pluckerChunk 164 51 51 22 215 22 26 cML_z3 rIL_z3 690 40 146 3374382 120683998 = (5095142, 250669538) := by decide +kernel
private theorem hPK_z3_3 : pluckerChunk 164 51 51 22 215 22 26 cML_z3 rIL_z3 690 40 106 5095142 250669538 = (5718463, 320975531) := by decide +kernel
private theorem hPK_z3_4 : pluckerChunk 164 51 51 22 215 22 26 cML_z3 rIL_z3 690 40 66 5718463 320975531 = (5732154, 322979766) := by decide +kernel
private theorem hPK_z3_5 : pluckerChunk 164 51 51 22 215 22 26 cML_z3 rIL_z3 690 40 26 5732154 322979766 = (5732154, 322979766) := by decide +kernel
private theorem hPK_z3_6 : pluckerChunk 164 51 51 22 215 22 26 cML_z3 rIL_z3 690 26 0 5732154 322979766 = (5732154, 322979766) := by decide +kernel
private theorem hPK_z3 : pluckerUGFast 164 51 51 22 215 22 = (5732154, 322979766) := by
  apply pluckerUGFast_of_chunk hMF_z3 hsB_z3 hML_z3 hRL_z3
  rw [show 51 + 215 = 40 + 226 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_0]
  rw [show 226 = 40 + 186 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_1]
  rw [show 186 = 40 + 146 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_2]
  rw [show 146 = 40 + 106 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_3]
  rw [show 106 = 40 + 66 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_4]
  rw [show 66 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_5]
  exact hPK_z3_6
private def cML_v3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 437, 459, 480, 500, 519, 537, 554, 570, 585, 599, 612, 624, 635, 645, 654, 662, 669, 675, 680, 684, 687, 689]
private def rIL_v3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553, 584, 616, 648, 681]
private theorem hMF_v3 : cFastB 51 51 22 215 51 51 = 690 := by decide +kernel
private theorem hsB_v3 : Nat.sqrt 690 = 26 := by decide +kernel
private theorem hML_v3 : buildCMid 51 51 22 215 (nmin (164 + 1) 51) 0 = cML_v3 := by decide +kernel
private theorem hRL_v3 : buildRInf 16 690 200 1 = rIL_v3 := by decide +kernel
private theorem hTS_v3 : triStatsFast 164 51 51 22 = (96255, 9079135, 3148907) := by decide +kernel
private theorem hTR_v3_0 : triRankChunk 120 51 51 22 80 85 0 = 634908 := by decide +kernel
private theorem hTR_v3_1 : triRankChunk 120 51 51 22 80 5 634908 = 3351953 := by decide +kernel
private theorem hTR_v3_2 : triRankChunk 120 51 51 22 5 0 3351953 = 3356048 := by decide +kernel
private theorem hTR_v3 : triRankFastB 120 164 51 51 22 = 3356048 := by
  apply triRankFastB_of_chunk
  rw [show 164 + 1 = 80 + 85 by decide, triRankChunk_add, Nat.zero_add, hTR_v3_0]
  rw [show 85 = 80 + 5 by decide, triRankChunk_add, Nat.zero_add, hTR_v3_1]
  exact hTR_v3_2
private theorem hPK_v3_0 : pluckerChunk 164 51 51 22 215 16 26 cML_v3 rIL_v3 690 40 226 0 0 = (776251, 15543372) := by decide +kernel
private theorem hPK_v3_1 : pluckerChunk 164 51 51 22 215 16 26 cML_v3 rIL_v3 690 40 186 776251 15543372 = (3578360, 105535611) := by decide +kernel
private theorem hPK_v3_2 : pluckerChunk 164 51 51 22 215 16 26 cML_v3 rIL_v3 690 40 146 3578360 105535611 = (5484360, 236882911) := by decide +kernel
private theorem hPK_v3_3 : pluckerChunk 164 51 51 22 215 16 26 cML_v3 rIL_v3 690 40 106 5484360 236882911 = (6287656, 322696993) := by decide +kernel
private theorem hPK_v3_4 : pluckerChunk 164 51 51 22 215 16 26 cML_v3 rIL_v3 690 40 66 6287656 322696993 = (6336525, 329510858) := by decide +kernel
private theorem hPK_v3_5 : pluckerChunk 164 51 51 22 215 16 26 cML_v3 rIL_v3 690 40 26 6336525 329510858 = (6336525, 329510858) := by decide +kernel
private theorem hPK_v3_6 : pluckerChunk 164 51 51 22 215 16 26 cML_v3 rIL_v3 690 26 0 6336525 329510858 = (6336525, 329510858) := by decide +kernel
private theorem hPK_v3 : pluckerUGFast 164 51 51 22 215 16 = (6336525, 329510858) := by
  apply pluckerUGFast_of_chunk hMF_v3 hsB_v3 hML_v3 hRL_v3
  rw [show 51 + 215 = 40 + 226 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_0]
  rw [show 226 = 40 + 186 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_1]
  rw [show 186 = 40 + 146 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_2]
  rw [show 146 = 40 + 106 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_3]
  rw [show 106 = 40 + 66 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_4]
  rw [show 66 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_5]
  exact hPK_v3_6

theorem proof6stage3 :
    skewCheck cell6.lo cell6.hi 25000 22 ⟨120, 164, 51, 51, 22, 16, 169⟩ = true := by
  change skewCheck 1481 1760 25000 22 ⟨120, 164, 51, 51, 22, 16, 169⟩ = true
  exact skewCheck_of_vals hTS_v3 hTR_v3 hPK_z3 hPK_v3 (by decide +kernel)

private def cML_z4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 404, 429, 453, 476, 498, 519, 539, 558, 576, 593, 609, 624, 638, 651, 663, 674, 684, 693, 701, 708, 714, 719, 723, 726, 728]
private def rIL_z4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 587, 628, 669, 711]
private theorem hMF_z4 : cFastB 52 52 26 220 52 52 = 729 := by decide +kernel
private theorem hsB_z4 : Nat.sqrt 729 = 27 := by decide +kernel
private theorem hML_z4 : buildCMid 52 52 26 220 (nmin (168 + 1) 52) 0 = cML_z4 := by decide +kernel
private theorem hRL_z4 : buildRInf 26 729 200 1 = rIL_z4 := by decide +kernel
private theorem hPK_z4_0 : pluckerChunk 168 52 52 26 220 26 27 cML_z4 rIL_z4 729 40 232 0 0 = (740551, 22235848) := by decide +kernel
private theorem hPK_z4_1 : pluckerChunk 168 52 52 26 220 26 27 cML_z4 rIL_z4 729 40 192 740551 22235848 = (3493525, 137724313) := by decide +kernel
private theorem hPK_z4_2 : pluckerChunk 168 52 52 26 220 26 27 cML_z4 rIL_z4 729 40 152 3493525 137724313 = (5324945, 281677073) := by decide +kernel
private theorem hPK_z4_3 : pluckerChunk 168 52 52 26 220 26 27 cML_z4 rIL_z4 729 40 112 5324945 281677073 = (5996526, 359539452) := by decide +kernel
private theorem hPK_z4_4 : pluckerChunk 168 52 52 26 220 26 27 cML_z4 rIL_z4 729 40 72 5996526 359539452 = (6012661, 361952358) := by decide +kernel
private theorem hPK_z4_5 : pluckerChunk 168 52 52 26 220 26 27 cML_z4 rIL_z4 729 40 32 6012661 361952358 = (6012661, 361952358) := by decide +kernel
private theorem hPK_z4_6 : pluckerChunk 168 52 52 26 220 26 27 cML_z4 rIL_z4 729 32 0 6012661 361952358 = (6012661, 361952358) := by decide +kernel
private theorem hPK_z4 : pluckerUGFast 168 52 52 26 220 26 = (6012661, 361952358) := by
  apply pluckerUGFast_of_chunk hMF_z4 hsB_z4 hML_z4 hRL_z4
  rw [show 52 + 220 = 40 + 232 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_0]
  rw [show 232 = 40 + 192 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_1]
  rw [show 192 = 40 + 152 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_2]
  rw [show 152 = 40 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_3]
  rw [show 112 = 40 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_4]
  rw [show 72 = 40 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_5]
  exact hPK_z4_6
private def cML_v4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 404, 429, 453, 476, 498, 519, 539, 558, 576, 593, 609, 624, 638, 651, 663, 674, 684, 693, 701, 708, 714, 719, 723, 726, 728]
private def rIL_v4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553, 584, 616, 648, 681, 714]
private theorem hMF_v4 : cFastB 52 52 26 220 52 52 = 729 := by decide +kernel
private theorem hsB_v4 : Nat.sqrt 729 = 27 := by decide +kernel
private theorem hML_v4 : buildCMid 52 52 26 220 (nmin (168 + 1) 52) 0 = cML_v4 := by decide +kernel
private theorem hRL_v4 : buildRInf 16 729 200 1 = rIL_v4 := by decide +kernel
private theorem hTS_v4 : triStatsFast 168 52 52 26 = (104247, 10067733, 3508713) := by decide +kernel
private theorem hTR_v4_0 : triRankChunk 123 52 52 26 80 89 0 = 652845 := by decide +kernel
private theorem hTR_v4_1 : triRankChunk 123 52 52 26 80 9 652845 = 3710922 := by decide +kernel
private theorem hTR_v4_2 : triRankChunk 123 52 52 26 9 0 3710922 = 3730227 := by decide +kernel
private theorem hTR_v4 : triRankFastB 123 168 52 52 26 = 3730227 := by
  apply triRankFastB_of_chunk
  rw [show 168 + 1 = 80 + 89 by decide, triRankChunk_add, Nat.zero_add, hTR_v4_0]
  rw [show 89 = 80 + 9 by decide, triRankChunk_add, Nat.zero_add, hTR_v4_1]
  exact hTR_v4_2
private theorem hPK_v4_0 : pluckerChunk 168 52 52 26 220 16 27 cML_v4 rIL_v4 729 40 232 0 0 = (800051, 16018728) := by decide +kernel
private theorem hPK_v4_1 : pluckerChunk 168 52 52 26 220 16 27 cML_v4 rIL_v4 729 40 192 800051 16018728 = (3840943, 111676371) := by decide +kernel
private theorem hPK_v4_2 : pluckerChunk 168 52 52 26 220 16 27 cML_v4 rIL_v4 729 40 152 3840943 111676371 = (5991323, 257484051) := by decide +kernel
private theorem hPK_v4_3 : pluckerChunk 168 52 52 26 220 16 27 cML_v4 rIL_v4 729 40 112 5991323 257484051 = (6975559, 361900833) := by decide +kernel
private theorem hPK_v4_4 : pluckerChunk 168 52 52 26 220 16 27 cML_v4 rIL_v4 729 40 72 6975559 361900833 = (7069053, 374880668) := by decide +kernel
private theorem hPK_v4_5 : pluckerChunk 168 52 52 26 220 16 27 cML_v4 rIL_v4 729 40 32 7069053 374880668 = (7069053, 374880668) := by decide +kernel
private theorem hPK_v4_6 : pluckerChunk 168 52 52 26 220 16 27 cML_v4 rIL_v4 729 32 0 7069053 374880668 = (7069053, 374880668) := by decide +kernel
private theorem hPK_v4 : pluckerUGFast 168 52 52 26 220 16 = (7069053, 374880668) := by
  apply pluckerUGFast_of_chunk hMF_v4 hsB_v4 hML_v4 hRL_v4
  rw [show 52 + 220 = 40 + 232 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_0]
  rw [show 232 = 40 + 192 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_1]
  rw [show 192 = 40 + 152 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_2]
  rw [show 152 = 40 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_3]
  rw [show 112 = 40 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_4]
  rw [show 72 = 40 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_5]
  exact hPK_v4_6

theorem proof6stage4 :
    skewCheck cell6.lo cell6.hi 25000 26 ⟨123, 168, 52, 52, 26, 16, 186⟩ = true := by
  change skewCheck 1481 1760 25000 26 ⟨123, 168, 52, 52, 26, 16, 186⟩ = true
  exact skewCheck_of_vals hTS_v4 hTR_v4 hPK_z4 hPK_v4 (by decide +kernel)


end Koala7039
