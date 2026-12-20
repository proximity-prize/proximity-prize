import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks
def cell8 : WindowCert :=
  { lo := 1481, hi := 1760
    ones := ![
    ⟨195, 265, 86, 86, 40, 4, 167468⟩,
    ⟨195, 265, 86, 86, 40, 4, 167468⟩,
    ⟨195, 265, 86, 86, 40, 4, 167468⟩,
    ⟨195, 265, 86, 86, 40, 4, 167468⟩,
    ⟨195, 265, 86, 86, 40, 4, 167468⟩,
    ⟨195, 265, 86, 86, 40, 4, 167468⟩,
    ⟨215, 292, 94, 94, 44, 6, 181694⟩,
    ⟨250, 340, 111, 111, 51, 10, 86892⟩,
    ⟨259, 352, 114, 114, 53, 11, 116694⟩,
    ⟨222, 302, 98, 98, 45, 1, 795⟩]
    h0 := ⟨78, 106, 34, 34, 16, 2, 104⟩
    h1 := ⟨78, 106, 34, 34, 16, 2, 104⟩
    mI := 0
    skI := ⟨78, 199, 63, 63, 30, 300, 2⟩
    mT := 0
    skT := ⟨78, 199, 63, 63, 30, 300, 2⟩
    mU := 0
    skU := ⟨78, 199, 63, 63, 30, 300, 2⟩
  }

private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 902, 943, 984, 1025, 1066, 1107, 1147, 1186, 1224, 1261, 1297, 1332, 1366, 1399, 1431, 1462, 1492, 1521, 1549, 1576, 1602, 1627, 1651, 1674, 1696, 1717, 1737, 1756, 1774, 1791, 1807, 1822, 1836, 1849, 1861, 1872, 1882, 1891, 1899, 1906, 1912, 1917, 1921, 1924, 1926]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266, 1302, 1339, 1376, 1414, 1452, 1491, 1530, 1570, 1610, 1651, 1692, 1734, 1776, 1819, 1862, 1906]
private theorem hMF_o4 : cFastB 86 86 40 351 86 86 = 1927 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1927 = 43 := by decide +kernel
private theorem hML_o4 : buildCMid 86 86 40 351 (nmin (265 + 1) 86) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1927 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 265 86 86 40 = (429721, 65864860, 23888035) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 195 86 86 40 80 186 0 = 1133471 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 195 86 86 40 80 106 1133471 = 9269276 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 195 86 86 40 80 26 9269276 = 23693576 := by decide +kernel
private theorem hTR_o4_3 : triRankChunk 195 86 86 40 26 0 23693576 = 24270971 := by decide +kernel
private theorem hTR_o4 : triRankFastB 195 265 86 86 40 = 24270971 := by
  apply triRankFastB_of_chunk
  rw [show 265 + 1 = 80 + 186 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 186 = 80 + 106 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  rw [show 106 = 80 + 26 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_2]
  exact hTR_o4_3
private theorem hPK_o4_0 : pluckerChunk 265 86 86 40 351 4 43 cML_o4 rIL_o4 1927 40 397 0 0 = (1448601, 11588967) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 265 86 86 40 351 4 43 cML_o4 rIL_o4 1927 40 357 1448601 11588967 = (10153691, 115898727) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 265 86 86 40 351 4 43 cML_o4 rIL_o4 1927 40 317 10153691 115898727 = (25492146, 454384203) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 265 86 86 40 351 4 43 cML_o4 rIL_o4 1927 40 277 25492146 454384203 = (38665676, 1130121028) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 265 86 86 40 351 4 43 cML_o4 rIL_o4 1927 40 237 38665676 1130121028 = (48824216, 2043467308) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 265 86 86 40 351 4 43 cML_o4 rIL_o4 1927 40 197 48824216 2043467308 = (55899556, 2958615188) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 265 86 86 40 351 4 43 cML_o4 rIL_o4 1927 40 157 55899556 2958615188 = (59898021, 3630114741) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 265 86 86 40 351 4 43 cML_o4 rIL_o4 1927 40 117 59898021 3630114741 = (61190681, 3894588218) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 265 86 86 40 351 4 43 cML_o4 rIL_o4 1927 40 77 61190681 3894588218 = (61250311, 3908834922) := by decide +kernel
private theorem hPK_o4_9 : pluckerChunk 265 86 86 40 351 4 43 cML_o4 rIL_o4 1927 40 37 61250311 3908834922 = (61250311, 3908834922) := by decide +kernel
private theorem hPK_o4_10 : pluckerChunk 265 86 86 40 351 4 43 cML_o4 rIL_o4 1927 37 0 61250311 3908834922 = (61250311, 3908834922) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 265 86 86 40 351 4 = (61250311, 3908834922) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 86 + 351 = 40 + 397 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 397 = 40 + 357 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 357 = 40 + 317 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 317 = 40 + 277 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 277 = 40 + 237 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 237 = 40 + 197 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 197 = 40 + 157 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 157 = 40 + 117 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  rw [show 117 = 40 + 77 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_8]
  rw [show 77 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_9]
  exact hPK_o4_10
private theorem row_o4_ok : rowCheck cell8.lo cell8.hi 1 (cell8.ones 4) = true := by
  change rowCheck 1481 1760 1 ⟨195, 265, 86, 86, 40, 4, 167468⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1080, 1125, 1170, 1215, 1260, 1305, 1349, 1392, 1434, 1475, 1515, 1554, 1592, 1629, 1665, 1700, 1734, 1767, 1799, 1830, 1860, 1889, 1917, 1944, 1970, 1995, 2019, 2042, 2064, 2085, 2105, 2124, 2142, 2159, 2175, 2190, 2204, 2217, 2229, 2240, 2250, 2259, 2267, 2274, 2280, 2285, 2289, 2292, 2294]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659, 1701, 1743, 1786, 1829, 1873, 1917, 1962, 2007, 2053, 2099, 2146, 2193, 2241, 2289]
private theorem hMF_o6 : cFastB 94 94 44 386 94 94 = 2295 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 2295 = 47 := by decide +kernel
private theorem hML_o6 : buildCMid 94 94 44 386 (nmin (292 + 1) 94) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 2295 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 292 94 94 44 = (564570, 95252445, 34336710) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 215 94 94 44 80 213 0 = 1209523 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 215 94 94 44 80 133 1209523 = 10009154 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 215 94 94 44 80 53 10009154 = 30624767 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 215 94 94 44 53 0 30624767 = 35221704 := by decide +kernel
private theorem hTR_o6 : triRankFastB 215 292 94 94 44 = 35221704 := by
  apply triRankFastB_of_chunk
  rw [show 292 + 1 = 80 + 213 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 213 = 80 + 133 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 133 = 80 + 53 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  exact hTR_o6_3
private theorem hPK_o6_0 : pluckerChunk 292 94 94 44 386 6 47 cML_o6 rIL_o6 2295 40 440 0 0 = (1597351, 15969644) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 292 94 94 44 386 6 47 cML_o6 rIL_o6 2295 40 400 1597351 15969644 = (11281191, 151200834) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 292 94 94 44 386 6 47 cML_o6 rIL_o6 2295 40 360 11281191 151200834 = (30926346, 580364832) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 292 94 94 44 386 6 47 cML_o6 rIL_o6 2295 40 320 30926346 580364832 = (49045994, 1451682846) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 292 94 94 44 386 6 47 cML_o6 rIL_o6 2295 40 280 49045994 1451682846 = (63662588, 2704649341) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 292 94 94 44 386 6 47 cML_o6 rIL_o6 2295 40 240 63662588 2704649341 = (74607928, 4076710121) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 292 94 94 44 386 6 47 cML_o6 rIL_o6 2295 40 200 74607928 4076710121 = (81881268, 5274206101) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 292 94 94 44 386 6 47 cML_o6 rIL_o6 2295 40 160 81881268 5274206101 = (85542378, 6016757180) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 292 94 94 44 386 6 47 cML_o6 rIL_o6 2295 40 120 85542378 6016757180 = (86421608, 6227010926) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 292 94 94 44 386 6 47 cML_o6 rIL_o6 2295 40 80 86421608 6227010926 = (86429728, 6229256035) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 292 94 94 44 386 6 47 cML_o6 rIL_o6 2295 40 40 86429728 6229256035 = (86429728, 6229256035) := by decide +kernel
private theorem hPK_o6_11 : pluckerChunk 292 94 94 44 386 6 47 cML_o6 rIL_o6 2295 40 0 86429728 6229256035 = (86429728, 6229256035) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 292 94 94 44 386 6 = (86429728, 6229256035) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 94 + 386 = 40 + 440 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 440 = 40 + 400 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 400 = 40 + 360 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 360 = 40 + 320 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 320 = 40 + 280 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 280 = 40 + 240 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 240 = 40 + 200 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 200 = 40 + 160 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 160 = 40 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 120 = 40 + 80 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  rw [show 80 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_10]
  exact hPK_o6_11
private theorem row_o6_ok : rowCheck cell8.lo cell8.hi 1 (cell8.ones 6) = true := by
  change rowCheck 1481 1760 1 ⟨215, 292, 94, 94, 44, 6, 181694⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1430, 1482, 1534, 1586, 1638, 1690, 1742, 1794, 1846, 1897, 1947, 1996, 2044, 2091, 2137, 2182, 2226, 2269, 2311, 2352, 2392, 2431, 2469, 2506, 2542, 2577, 2611, 2644, 2676, 2707, 2737, 2766, 2794, 2821, 2847, 2872, 2896, 2919, 2941, 2962, 2982, 3001, 3019, 3036, 3052, 3067, 3081, 3094, 3106, 3117, 3127, 3136, 3144, 3151, 3157, 3162, 3166, 3169, 3171]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276, 297, 319, 341, 364, 387, 411, 435, 460, 485, 511, 537, 564, 591, 619, 647, 676, 705, 735, 765, 796, 827, 859, 891, 924, 957, 991, 1025, 1060, 1095, 1131, 1167, 1204, 1241, 1279, 1317, 1356, 1395, 1435, 1475, 1516, 1557, 1599, 1641, 1684, 1727, 1771, 1815, 1860, 1905, 1951, 1997, 2044, 2091, 2139, 2187, 2236, 2285, 2335, 2385, 2436, 2487, 2539, 2591, 2644, 2697, 2751, 2805, 2860, 2915, 2971, 3027, 3084, 3141]
private theorem hMF_o7 : cFastB 111 111 51 451 111 111 = 3172 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 3172 = 56 := by decide +kernel
private theorem hML_o7 : buildCMid 111 111 51 451 (nmin (340 + 1) 111) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 10 3172 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 340 111 111 51 = (905606, 178234680, 64968150) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 250 111 111 51 50 291 0 = 377921 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 250 111 111 51 50 241 377921 = 2839407 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 250 111 111 51 50 191 2839407 = 9712936 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 250 111 111 51 50 141 9712936 = 23228161 := by decide +kernel
private theorem hTR_o7_4 : triRankChunk 250 111 111 51 50 91 23228161 = 44322317 := by decide +kernel
private theorem hTR_o7_5 : triRankChunk 250 111 111 51 50 41 44322317 = 62653162 := by decide +kernel
private theorem hTR_o7_6 : triRankChunk 250 111 111 51 41 0 62653162 = 65368182 := by decide +kernel
private theorem hTR_o7 : triRankFastB 250 340 111 111 51 = 65368182 := by
  apply triRankFastB_of_chunk
  rw [show 340 + 1 = 50 + 291 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 291 = 50 + 241 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 241 = 50 + 191 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  rw [show 191 = 50 + 141 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_3]
  rw [show 141 = 50 + 91 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_4]
  rw [show 91 = 50 + 41 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_5]
  exact hTR_o7_6
private theorem hPK_o7_0 : pluckerChunk 340 111 111 51 451 10 56 cML_o7 rIL_o7 3172 28 534 0 0 = (678835, 8817486) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 340 111 111 51 451 10 56 cML_o7 rIL_o7 3172 28 506 678835 8817486 = (4831487, 74135686) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 340 111 111 51 451 10 56 cML_o7 rIL_o7 3172 28 478 4831487 74135686 = (15221164, 269869973) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 340 111 111 51 451 10 56 cML_o7 rIL_o7 3172 28 450 15221164 269869973 = (34027589, 685852915) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 340 111 111 51 451 10 56 cML_o7 rIL_o7 3172 28 422 34027589 685852915 = (56553630, 1410714787) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 340 111 111 51 451 10 56 cML_o7 rIL_o7 3172 28 394 56553630 1410714787 = (77217603, 2500774691) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 340 111 111 51 451 10 56 cML_o7 rIL_o7 3172 28 366 77217603 2500774691 = (95595614, 3937717511) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 340 111 111 51 451 10 56 cML_o7 rIL_o7 3172 28 338 95595614 3937717511 = (111504682, 5622098643) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 340 111 111 51 451 10 56 cML_o7 rIL_o7 3172 28 310 111504682 5622098643 = (124926902, 7417760735) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 340 111 111 51 451 10 56 cML_o7 rIL_o7 3172 28 282 124926902 7417760735 = (135862274, 9185440299) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 340 111 111 51 451 10 56 cML_o7 rIL_o7 3172 28 254 135862274 9185440299 = (144310798, 10785873847) := by decide +kernel
private theorem hPK_o7_11 : pluckerChunk 340 111 111 51 451 10 56 cML_o7 rIL_o7 3172 28 226 144310798 10785873847 = (150272555, 12079816682) := by decide +kernel
private theorem hPK_o7_12 : pluckerChunk 340 111 111 51 451 10 56 cML_o7 rIL_o7 3172 28 198 150272555 12079816682 = (153818173, 12946137964) := by decide +kernel
private theorem hPK_o7_13 : pluckerChunk 340 111 111 51 451 10 56 cML_o7 rIL_o7 3172 28 170 153818173 12946137964 = (155365978, 13366724431) := by decide +kernel
private theorem hPK_o7_14 : pluckerChunk 340 111 111 51 451 10 56 cML_o7 rIL_o7 3172 28 142 155365978 13366724431 = (155673299, 13458850458) := by decide +kernel
private theorem hPK_o7_15 : pluckerChunk 340 111 111 51 451 10 56 cML_o7 rIL_o7 3172 28 114 155673299 13458850458 = (155674178, 13459141861) := by decide +kernel
private theorem hPK_o7_16 : pluckerChunk 340 111 111 51 451 10 56 cML_o7 rIL_o7 3172 28 86 155674178 13459141861 = (155674178, 13459141861) := by decide +kernel
private theorem hPK_o7_17 : pluckerChunk 340 111 111 51 451 10 56 cML_o7 rIL_o7 3172 28 58 155674178 13459141861 = (155674178, 13459141861) := by decide +kernel
private theorem hPK_o7_18 : pluckerChunk 340 111 111 51 451 10 56 cML_o7 rIL_o7 3172 28 30 155674178 13459141861 = (155674178, 13459141861) := by decide +kernel
private theorem hPK_o7_19 : pluckerChunk 340 111 111 51 451 10 56 cML_o7 rIL_o7 3172 28 2 155674178 13459141861 = (155674178, 13459141861) := by decide +kernel
private theorem hPK_o7_20 : pluckerChunk 340 111 111 51 451 10 56 cML_o7 rIL_o7 3172 2 0 155674178 13459141861 = (155674178, 13459141861) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 340 111 111 51 451 10 = (155674178, 13459141861) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 111 + 451 = 28 + 534 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 534 = 28 + 506 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 506 = 28 + 478 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 478 = 28 + 450 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 450 = 28 + 422 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 422 = 28 + 394 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 394 = 28 + 366 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 366 = 28 + 338 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 338 = 28 + 310 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 310 = 28 + 282 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  rw [show 282 = 28 + 254 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_10]
  rw [show 254 = 28 + 226 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_11]
  rw [show 226 = 28 + 198 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_12]
  rw [show 198 = 28 + 170 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_13]
  rw [show 170 = 28 + 142 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_14]
  rw [show 142 = 28 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_15]
  rw [show 114 = 28 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_16]
  rw [show 86 = 28 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_17]
  rw [show 58 = 28 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_18]
  rw [show 30 = 28 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_19]
  exact hPK_o7_20
private theorem row_o7_ok : rowCheck cell8.lo cell8.hi 1 (cell8.ones 7) = true := by
  change rowCheck 1481 1760 1 ⟨250, 340, 111, 111, 51, 10, 86892⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1539, 1593, 1647, 1701, 1755, 1809, 1863, 1917, 1970, 2022, 2073, 2123, 2172, 2220, 2267, 2313, 2358, 2402, 2445, 2487, 2528, 2568, 2607, 2645, 2682, 2718, 2753, 2787, 2820, 2852, 2883, 2913, 2942, 2970, 2997, 3023, 3048, 3072, 3095, 3117, 3138, 3158, 3177, 3195, 3212, 3228, 3243, 3257, 3270, 3282, 3293, 3303, 3312, 3320, 3327, 3333, 3338, 3342, 3345, 3347]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308, 331, 354, 378, 402, 427, 452, 478, 504, 531, 558, 586, 614, 643, 672, 702, 732, 763, 794, 826, 858, 891, 924, 958, 992, 1027, 1062, 1098, 1134, 1171, 1208, 1246, 1284, 1323, 1362, 1402, 1442, 1483, 1524, 1566, 1608, 1651, 1694, 1738, 1782, 1827, 1872, 1918, 1964, 2011, 2058, 2106, 2154, 2203, 2252, 2302, 2352, 2403, 2454, 2506, 2558, 2611, 2664, 2718, 2772, 2827, 2882, 2938, 2994, 3051, 3108, 3166, 3224, 3283, 3342]
private theorem hMF_o8 : cFastB 114 114 53 466 114 114 = 3348 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 3348 = 57 := by decide +kernel
private theorem hML_o8 : buildCMid 114 114 53 466 (nmin (352 + 1) 114) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 11 3348 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 352 114 114 53 = (991008, 201718395, 73098126) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 259 114 114 53 50 303 0 = 378536 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 259 114 114 53 50 253 378536 = 2867372 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 259 114 114 53 50 203 2867372 = 9855336 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 259 114 114 53 50 153 9855336 = 23672078 := by decide +kernel
private theorem hTR_o8_4 : triRankChunk 259 114 114 53 50 103 23672078 = 45641382 := by decide +kernel
private theorem hTR_o8_5 : triRankChunk 259 114 114 53 50 53 45641382 = 68500760 := by decide +kernel
private theorem hTR_o8_6 : triRankChunk 259 114 114 53 50 3 68500760 = 74269885 := by decide +kernel
private theorem hTR_o8_7 : triRankChunk 259 114 114 53 3 0 74269885 = 74272460 := by decide +kernel
private theorem hTR_o8 : triRankFastB 259 352 114 114 53 = 74272460 := by
  apply triRankFastB_of_chunk
  rw [show 352 + 1 = 50 + 303 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 303 = 50 + 253 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 253 = 50 + 203 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  rw [show 203 = 50 + 153 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_3]
  rw [show 153 = 50 + 103 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_4]
  rw [show 103 = 50 + 53 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_5]
  rw [show 53 = 50 + 3 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_6]
  exact hTR_o8_7
private theorem hPK_o8_0 : pluckerChunk 352 114 114 53 466 11 57 cML_o8 rIL_o8 3348 28 552 0 0 = (702320, 9824616) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 352 114 114 53 466 11 57 cML_o8 rIL_o8 3348 28 524 702320 9824616 = (5005661, 81806592) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 352 114 114 53 466 11 57 cML_o8 rIL_o8 3348 28 496 5005661 81806592 = (15793967, 295763645) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 352 114 114 53 466 11 57 cML_o8 rIL_o8 3348 28 468 15793967 295763645 = (35383874, 748008766) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 352 114 114 53 466 11 57 cML_o8 rIL_o8 3348 28 440 35383874 748008766 = (60143612, 1535914608) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 352 114 114 53 466 11 57 cML_o8 rIL_o8 3348 28 412 60143612 1535914608 = (83021436, 2723929456) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 352 114 114 53 466 11 57 cML_o8 rIL_o8 3348 28 384 83021436 2723929456 = (103519626, 4302408580) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 352 114 114 53 466 11 57 cML_o8 rIL_o8 3348 28 356 103519626 4302408580 = (121421309, 6174688514) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 352 114 114 53 466 11 57 cML_o8 rIL_o8 3348 28 328 121421309 6174688514 = (136698165, 8199016666) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 352 114 114 53 466 11 57 cML_o8 rIL_o8 3348 28 300 136698165 8199016666 = (149350189, 10228403186) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 352 114 114 53 466 11 57 cML_o8 rIL_o8 3348 28 272 149350189 10228403186 = (159377381, 12115857482) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 352 114 114 53 466 11 57 cML_o8 rIL_o8 3348 28 244 159377381 12115857482 = (166779741, 13714388962) := by decide +kernel
private theorem hPK_o8_12 : pluckerChunk 352 114 114 53 466 11 57 cML_o8 rIL_o8 3348 28 216 166779741 13714388962 = (171574044, 14881318110) := by decide +kernel
private theorem hPK_o8_13 : pluckerChunk 352 114 114 53 466 11 57 cML_o8 rIL_o8 3348 28 188 171574044 14881318110 = (174031520, 15546626065) := by decide +kernel
private theorem hPK_o8_14 : pluckerChunk 352 114 114 53 466 11 57 cML_o8 rIL_o8 3348 28 160 174031520 15546626065 = (174807708, 15778513563) := by decide +kernel
private theorem hPK_o8_15 : pluckerChunk 352 114 114 53 466 11 57 cML_o8 rIL_o8 3348 28 132 174807708 15778513563 = (174855426, 15794120968) := by decide +kernel
private theorem hPK_o8_16 : pluckerChunk 352 114 114 53 466 11 57 cML_o8 rIL_o8 3348 28 104 174855426 15794120968 = (174855426, 15794120968) := by decide +kernel
private theorem hPK_o8_17 : pluckerChunk 352 114 114 53 466 11 57 cML_o8 rIL_o8 3348 28 76 174855426 15794120968 = (174855426, 15794120968) := by decide +kernel
private theorem hPK_o8_18 : pluckerChunk 352 114 114 53 466 11 57 cML_o8 rIL_o8 3348 28 48 174855426 15794120968 = (174855426, 15794120968) := by decide +kernel
private theorem hPK_o8_19 : pluckerChunk 352 114 114 53 466 11 57 cML_o8 rIL_o8 3348 28 20 174855426 15794120968 = (174855426, 15794120968) := by decide +kernel
private theorem hPK_o8_20 : pluckerChunk 352 114 114 53 466 11 57 cML_o8 rIL_o8 3348 20 0 174855426 15794120968 = (174855426, 15794120968) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 352 114 114 53 466 11 = (174855426, 15794120968) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 114 + 466 = 28 + 552 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 552 = 28 + 524 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 524 = 28 + 496 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 496 = 28 + 468 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 468 = 28 + 440 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 440 = 28 + 412 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 412 = 28 + 384 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 384 = 28 + 356 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 356 = 28 + 328 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 328 = 28 + 300 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 300 = 28 + 272 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  rw [show 272 = 28 + 244 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_11]
  rw [show 244 = 28 + 216 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_12]
  rw [show 216 = 28 + 188 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_13]
  rw [show 188 = 28 + 160 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_14]
  rw [show 160 = 28 + 132 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_15]
  rw [show 132 = 28 + 104 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_16]
  rw [show 104 = 28 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_17]
  rw [show 76 = 28 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_18]
  rw [show 48 = 28 + 20 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_19]
  exact hPK_o8_20
private theorem row_o8_ok : rowCheck cell8.lo cell8.hi 1 (cell8.ones 8) = true := by
  change rowCheck 1481 1760 1 ⟨259, 352, 114, 114, 53, 11, 116694⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1127, 1173, 1219, 1265, 1311, 1357, 1403, 1449, 1494, 1538, 1581, 1623, 1664, 1704, 1743, 1781, 1818, 1854, 1889, 1923, 1956, 1988, 2019, 2049, 2078, 2106, 2133, 2159, 2184, 2208, 2231, 2253, 2274, 2294, 2313, 2331, 2348, 2364, 2379, 2393, 2406, 2418, 2429, 2439, 2448, 2456, 2463, 2469, 2474, 2478, 2481, 2483]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222, 1257, 1293, 1329, 1366, 1403, 1441, 1479, 1518, 1557, 1597, 1637, 1678, 1719, 1761, 1803, 1846, 1889, 1933, 1977, 2022, 2067, 2113, 2159, 2206, 2253, 2301, 2349, 2398, 2447]
private theorem hMF_o9 : cFastB 98 98 45 400 98 98 = 2484 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 2484 = 49 := by decide +kernel
private theorem hML_o9 : buildCMid 98 98 45 400 (nmin (302 + 1) 98) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 2484 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 302 98 98 45 = (630936, 110208663, 39952104) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 222 98 98 45 50 253 0 = 318481 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 222 98 98 45 50 203 318481 = 2487495 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 222 98 98 45 50 153 2487495 = 8570036 := by decide +kernel
private theorem hTR_o9_3 : triRankChunk 222 98 98 45 50 103 8570036 = 20318871 := by decide +kernel
private theorem hTR_o9_4 : triRankChunk 222 98 98 45 50 53 20318871 = 35703801 := by decide +kernel
private theorem hTR_o9_5 : triRankChunk 222 98 98 45 50 3 35703801 = 40488195 := by decide +kernel
private theorem hTR_o9_6 : triRankChunk 222 98 98 45 3 0 40488195 = 40490400 := by decide +kernel
private theorem hTR_o9 : triRankFastB 222 302 98 98 45 = 40490400 := by
  apply triRankFastB_of_chunk
  rw [show 302 + 1 = 50 + 253 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 253 = 50 + 203 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  rw [show 203 = 50 + 153 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_2]
  rw [show 153 = 50 + 103 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_3]
  rw [show 103 = 50 + 53 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_4]
  rw [show 53 = 50 + 3 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_5]
  exact hTR_o9_6
private theorem hPK_o9_0 : pluckerChunk 302 98 98 45 400 1 49 cML_o9 rIL_o9 2484 28 470 0 0 = (616920, 2461616) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 302 98 98 45 400 1 49 cML_o9 rIL_o9 2484 28 442 616920 2461616 = (4372301, 27758422) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 302 98 98 45 400 1 49 cML_o9 rIL_o9 2484 28 414 4372301 27758422 = (13711047, 119844055) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 302 98 98 45 400 1 49 cML_o9 rIL_o9 2484 28 386 13711047 119844055 = (29377047, 340152529) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 302 98 98 45 400 1 49 cML_o9 rIL_o9 2484 28 358 29377047 340152529 = (45240118, 754043775) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 302 98 98 45 400 1 49 cML_o9 rIL_o9 2484 28 330 45240118 754043775 = (59717413, 1413249522) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 302 98 98 45 400 1 49 cML_o9 rIL_o9 2484 28 302 59717413 1413249522 = (72406056, 2312718723) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 302 98 98 45 400 1 49 cML_o9 rIL_o9 2484 28 274 72406056 2312718723 = (83157104, 3372602359) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 302 98 98 45 400 1 49 cML_o9 rIL_o9 2484 28 246 83157104 3372602359 = (91960696, 4485362091) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 302 98 98 45 400 1 49 cML_o9 rIL_o9 2484 28 218 91960696 4485362091 = (98816832, 5541940383) := by decide +kernel
private theorem hPK_o9_10 : pluckerChunk 302 98 98 45 400 1 49 cML_o9 rIL_o9 2484 28 190 98816832 5541940383 = (103725627, 6433302354) := by decide +kernel
private theorem hPK_o9_11 : pluckerChunk 302 98 98 45 400 1 49 cML_o9 rIL_o9 2484 28 162 103725627 6433302354 = (106728165, 7059608585) := by decide +kernel
private theorem hPK_o9_12 : pluckerChunk 302 98 98 45 400 1 49 cML_o9 rIL_o9 2484 28 134 106728165 7059608585 = (108089399, 7379975497) := by decide +kernel
private theorem hPK_o9_13 : pluckerChunk 302 98 98 45 400 1 49 cML_o9 rIL_o9 2484 28 106 108089399 7379975497 = (108380081, 7456250713) := by decide +kernel
private theorem hPK_o9_14 : pluckerChunk 302 98 98 45 400 1 49 cML_o9 rIL_o9 2484 28 78 108380081 7456250713 = (108381612, 7456698012) := by decide +kernel
private theorem hPK_o9_15 : pluckerChunk 302 98 98 45 400 1 49 cML_o9 rIL_o9 2484 28 50 108381612 7456698012 = (108381612, 7456698012) := by decide +kernel
private theorem hPK_o9_16 : pluckerChunk 302 98 98 45 400 1 49 cML_o9 rIL_o9 2484 28 22 108381612 7456698012 = (108381612, 7456698012) := by decide +kernel
private theorem hPK_o9_17 : pluckerChunk 302 98 98 45 400 1 49 cML_o9 rIL_o9 2484 22 0 108381612 7456698012 = (108381612, 7456698012) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 302 98 98 45 400 1 = (108381612, 7456698012) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 98 + 400 = 28 + 470 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 470 = 28 + 442 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 442 = 28 + 414 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 414 = 28 + 386 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 386 = 28 + 358 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 358 = 28 + 330 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 330 = 28 + 302 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 302 = 28 + 274 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  rw [show 274 = 28 + 246 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_8]
  rw [show 246 = 28 + 218 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_9]
  rw [show 218 = 28 + 190 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_10]
  rw [show 190 = 28 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_11]
  rw [show 162 = 28 + 134 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_12]
  rw [show 134 = 28 + 106 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_13]
  rw [show 106 = 28 + 78 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_14]
  rw [show 78 = 28 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_15]
  rw [show 50 = 28 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_16]
  exact hPK_o9_17
private theorem row_o9_ok : rowCheck cell8.lo cell8.hi 1 (cell8.ones 9) = true := by
  change rowCheck 1481 1760 1 ⟨222, 302, 98, 98, 45, 1, 795⟩ = true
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
private theorem row_h0_ok : rowCheck cell8.lo cell8.hi 2 (cell8.h0) = true := by
  change rowCheck 1481 1760 2 ⟨78, 106, 34, 34, 16, 2, 104⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

theorem window8_ok : windowCheck cell8 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h0_ok

private def cML_z0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 619, 648, 676, 703, 729, 754, 778, 801, 823, 844, 864, 883, 901, 918, 934, 949, 963, 976, 988, 999, 1009, 1018, 1026, 1033, 1039, 1044, 1048, 1051, 1053]
private def rIL_z0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306, 327, 349, 371, 394, 417, 441, 465, 490, 515, 541, 567, 594, 621, 649, 677, 706, 735, 765, 795, 826, 857, 889, 921, 954, 987, 1021]
private theorem hMF_z0 : cFastB 63 63 30 262 63 63 = 1054 := by decide +kernel
private theorem hsB_z0 : Nat.sqrt 1054 = 32 := by decide +kernel
private theorem hML_z0 : buildCMid 63 63 30 262 (nmin (199 + 1) 63) 0 = cML_z0 := by decide +kernel
private theorem hRL_z0 : buildRInf 9 1054 200 1 = rIL_z0 := by decide +kernel
private theorem hPK_z0_0 : pluckerChunk 199 63 63 30 262 9 32 cML_z0 rIL_z0 1054 40 285 0 0 = (1026151, 13351553) := by decide +kernel
private theorem hPK_z0_1 : pluckerChunk 199 63 63 30 262 9 32 cML_z0 rIL_z0 1054 40 245 1026151 13351553 = (6236809, 113288566) := by decide +kernel
private theorem hPK_z0_2 : pluckerChunk 199 63 63 30 262 9 32 cML_z0 rIL_z0 1054 40 205 6236809 113288566 = (11322205, 351845242) := by decide +kernel
private theorem hPK_z0_3 : pluckerChunk 199 63 63 30 262 9 32 cML_z0 rIL_z0 1054 40 165 11322205 351845242 = (14730525, 645288262) := by decide +kernel
private theorem hPK_z0_4 : pluckerChunk 199 63 63 30 262 9 32 cML_z0 rIL_z0 1054 40 125 14730525 645288262 = (16453070, 859872980) := by decide +kernel
private theorem hPK_z0_5 : pluckerChunk 199 63 63 30 262 9 32 cML_z0 rIL_z0 1054 40 85 16453070 859872980 = (16766660, 909686273) := by decide +kernel
private theorem hPK_z0_6 : pluckerChunk 199 63 63 30 262 9 32 cML_z0 rIL_z0 1054 40 45 16766660 909686273 = (16766660, 909686273) := by decide +kernel
private theorem hPK_z0_7 : pluckerChunk 199 63 63 30 262 9 32 cML_z0 rIL_z0 1054 40 5 16766660 909686273 = (16766660, 909686273) := by decide +kernel
private theorem hPK_z0_8 : pluckerChunk 199 63 63 30 262 9 32 cML_z0 rIL_z0 1054 5 0 16766660 909686273 = (16766660, 909686273) := by decide +kernel
private theorem hPK_z0 : pluckerUGFast 199 63 63 30 262 9 = (16766660, 909686273) := by
  apply pluckerUGFast_of_chunk hMF_z0 hsB_z0 hML_z0 hRL_z0
  rw [show 63 + 262 = 40 + 285 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_0]
  rw [show 285 = 40 + 245 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_1]
  rw [show 245 = 40 + 205 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_2]
  rw [show 205 = 40 + 165 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_3]
  rw [show 165 = 40 + 125 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_4]
  rw [show 125 = 40 + 85 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_5]
  rw [show 85 = 40 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_6]
  rw [show 45 = 40 + 5 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_7]
  exact hPK_z0_8
private def cML_v0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 619, 648, 676, 703, 729, 754, 778, 801, 823, 844, 864, 883, 901, 918, 934, 949, 963, 976, 988, 999, 1009, 1018, 1026, 1033, 1039, 1044, 1048, 1051, 1053]
private def rIL_v0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027]
private theorem hMF_v0 : cFastB 63 63 30 262 63 63 = 1054 := by decide +kernel
private theorem hsB_v0 : Nat.sqrt 1054 = 32 := by decide +kernel
private theorem hML_v0 : buildCMid 63 63 30 262 (nmin (199 + 1) 63) 0 = cML_v0 := by decide +kernel
private theorem hRL_v0 : buildRInf 45 1054 200 1 = rIL_v0 := by decide +kernel
private theorem hTS_v0 : triStatsFast 199 63 63 30 = (177599, 20375401, 7236826) := by decide +kernel
private theorem hTR_v0_0 : triRankChunk 146 63 63 30 80 120 0 = 802667 := by decide +kernel
private theorem hTR_v0_1 : triRankChunk 146 63 63 30 80 40 802667 = 6209148 := by decide +kernel
private theorem hTR_v0_2 : triRankChunk 146 63 63 30 40 0 6209148 = 7525391 := by decide +kernel
private theorem hTR_v0 : triRankFastB 146 199 63 63 30 = 7525391 := by
  apply triRankFastB_of_chunk
  rw [show 199 + 1 = 80 + 120 by decide, triRankChunk_add, Nat.zero_add, hTR_v0_0]
  rw [show 120 = 80 + 40 by decide, triRankChunk_add, Nat.zero_add, hTR_v0_1]
  exact hTR_v0_2
private theorem hPK_v0_0 : pluckerChunk 199 63 63 30 262 45 32 cML_v0 rIL_v0 1054 40 285 0 0 = (811951, 39802985) := by decide +kernel
private theorem hPK_v0_1 : pluckerChunk 199 63 63 30 262 45 32 cML_v0 rIL_v0 1054 40 245 811951 39802985 = (4741220, 261489140) := by decide +kernel
private theorem hPK_v0_2 : pluckerChunk 199 63 63 30 262 45 32 cML_v0 rIL_v0 1054 40 205 4741220 261489140 = (8071420, 556024240) := by decide +kernel
private theorem hPK_v0_3 : pluckerChunk 199 63 63 30 262 45 32 cML_v0 rIL_v0 1054 40 165 8071420 556024240 = (9715301, 765368722) := by decide +kernel
private theorem hPK_v0_4 : pluckerChunk 199 63 63 30 262 45 32 cML_v0 rIL_v0 1054 40 125 9715301 765368722 = (9946373, 802758149) := by decide +kernel
private theorem hPK_v0_5 : pluckerChunk 199 63 63 30 262 45 32 cML_v0 rIL_v0 1054 40 85 9946373 802758149 = (9946373, 802758149) := by decide +kernel
private theorem hPK_v0_6 : pluckerChunk 199 63 63 30 262 45 32 cML_v0 rIL_v0 1054 40 45 9946373 802758149 = (9946373, 802758149) := by decide +kernel
private theorem hPK_v0_7 : pluckerChunk 199 63 63 30 262 45 32 cML_v0 rIL_v0 1054 40 5 9946373 802758149 = (9946373, 802758149) := by decide +kernel
private theorem hPK_v0_8 : pluckerChunk 199 63 63 30 262 45 32 cML_v0 rIL_v0 1054 5 0 9946373 802758149 = (9946373, 802758149) := by decide +kernel
private theorem hPK_v0 : pluckerUGFast 199 63 63 30 262 45 = (9946373, 802758149) := by
  apply pluckerUGFast_of_chunk hMF_v0 hsB_v0 hML_v0 hRL_v0
  rw [show 63 + 262 = 40 + 285 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_0]
  rw [show 285 = 40 + 245 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_1]
  rw [show 245 = 40 + 205 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_2]
  rw [show 205 = 40 + 165 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_3]
  rw [show 165 = 40 + 125 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_4]
  rw [show 125 = 40 + 85 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_5]
  rw [show 85 = 40 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_6]
  rw [show 45 = 40 + 5 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_7]
  exact hPK_v0_8

theorem proof8stage0 :
    skewCheck cell8.lo cell8.hi 25000 9 ⟨146, 199, 63, 63, 30, 45, 137⟩ = true := by
  change skewCheck 1481 1760 25000 9 ⟨146, 199, 63, 63, 30, 45, 137⟩ = true
  exact skewCheck_of_vals hTS_v0 hTR_v0 hPK_z0 hPK_v0 (by decide +kernel)

private def cML_z1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 608, 635, 661, 686, 710, 733, 755, 776, 796, 815, 833, 850, 866, 881, 895, 908, 920, 931, 941, 950, 958, 965, 971, 976, 980, 983, 985]
private def rIL_z1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352, 377, 403, 429, 456, 483, 511, 539, 568, 597, 627, 657, 688, 719, 751, 783, 816, 849, 883, 917, 952]
private theorem hMF_z1 : cFastB 61 61 28 253 61 61 = 986 := by decide +kernel
private theorem hsB_z1 : Nat.sqrt 986 = 31 := by decide +kernel
private theorem hML_z1 : buildCMid 61 61 28 253 (nmin (192 + 1) 61) 0 = cML_z1 := by decide +kernel
private theorem hRL_z1 : buildRInf 13 986 200 1 = rIL_z1 := by decide +kernel
private theorem hPK_z1_0 : pluckerChunk 192 61 61 28 253 13 31 cML_z1 rIL_z1 986 40 274 0 0 = (960701, 16345278) := by decide +kernel
private theorem hPK_z1_1 : pluckerChunk 192 61 61 28 253 13 31 cML_z1 rIL_z1 986 40 234 960701 16345278 = (5605245, 129018192) := by decide +kernel
private theorem hPK_z1_2 : pluckerChunk 192 61 61 28 253 13 31 cML_z1 rIL_z1 986 40 194 5605245 129018192 = (9792530, 360586339) := by decide +kernel
private theorem hPK_z1_3 : pluckerChunk 192 61 61 28 253 13 31 cML_z1 rIL_z1 986 40 154 9792530 360586339 = (12402890, 607660239) := by decide +kernel
private theorem hPK_z1_4 : pluckerChunk 192 61 61 28 253 13 31 cML_z1 rIL_z1 986 40 114 12402890 607660239 = (13447679, 745892336) := by decide +kernel
private theorem hPK_z1_5 : pluckerChunk 192 61 61 28 253 13 31 cML_z1 rIL_z1 986 40 74 13447679 745892336 = (13513426, 756768123) := by decide +kernel
private theorem hPK_z1_6 : pluckerChunk 192 61 61 28 253 13 31 cML_z1 rIL_z1 986 40 34 13513426 756768123 = (13513426, 756768123) := by decide +kernel
private theorem hPK_z1_7 : pluckerChunk 192 61 61 28 253 13 31 cML_z1 rIL_z1 986 34 0 13513426 756768123 = (13513426, 756768123) := by decide +kernel
private theorem hPK_z1 : pluckerUGFast 192 61 61 28 253 13 = (13513426, 756768123) := by
  apply pluckerUGFast_of_chunk hMF_z1 hsB_z1 hML_z1 hRL_z1
  rw [show 61 + 253 = 40 + 274 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_0]
  rw [show 274 = 40 + 234 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_1]
  rw [show 234 = 40 + 194 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_2]
  rw [show 194 = 40 + 154 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_3]
  rw [show 154 = 40 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_4]
  rw [show 114 = 40 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_5]
  rw [show 74 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_6]
  exact hPK_z1_7
private def cML_v1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 608, 635, 661, 686, 710, 733, 755, 776, 796, 815, 833, 850, 866, 881, 895, 908, 920, 931, 941, 950, 958, 965, 971, 976, 980, 983, 985]
private def rIL_v1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972]
private theorem hMF_v1 : cFastB 61 61 28 253 61 61 = 986 := by decide +kernel
private theorem hsB_v1 : Nat.sqrt 986 = 31 := by decide +kernel
private theorem hML_v1 : buildCMid 61 61 28 253 (nmin (192 + 1) 61) 0 = cML_v1 := by decide +kernel
private theorem hRL_v1 : buildRInf 36 986 200 1 = rIL_v1 := by decide +kernel
private theorem hTS_v1 : triStatsFast 192 61 61 28 = (160225, 17743070, 6306340) := by decide +kernel
private theorem hTR_v1_0 : triRankChunk 141 61 61 28 80 113 0 = 787539 := by decide +kernel
private theorem hTR_v1_1 : triRankChunk 141 61 61 28 80 33 787539 = 5799305 := by decide +kernel
private theorem hTR_v1_2 : triRankChunk 141 61 61 28 33 0 5799305 = 6562875 := by decide +kernel
private theorem hTR_v1 : triRankFastB 141 192 61 61 28 = 6562875 := by
  apply triRankFastB_of_chunk
  rw [show 192 + 1 = 80 + 113 by decide, triRankChunk_add, Nat.zero_add, hTR_v1_0]
  rw [show 113 = 80 + 33 by decide, triRankChunk_add, Nat.zero_add, hTR_v1_1]
  exact hTR_v1_2
private theorem hPK_v1_0 : pluckerChunk 192 61 61 28 253 36 31 cML_v1 rIL_v1 986 40 274 0 0 = (823851, 32971104) := by decide +kernel
private theorem hPK_v1_1 : pluckerChunk 192 61 61 28 253 36 31 cML_v1 rIL_v1 986 40 234 823851 32971104 = (4674269, 218396263) := by decide +kernel
private theorem hPK_v1_2 : pluckerChunk 192 61 61 28 253 36 31 cML_v1 rIL_v1 986 40 194 4674269 218396263 = (7836109, 475292643) := by decide +kernel
private theorem hPK_v1_3 : pluckerChunk 192 61 61 28 253 36 31 cML_v1 rIL_v1 986 40 154 7836109 475292643 = (9420365, 665673165) := by decide +kernel
private theorem hPK_v1_4 : pluckerChunk 192 61 61 28 253 36 31 cML_v1 rIL_v1 986 40 114 9420365 665673165 = (9656845, 702222667) := by decide +kernel
private theorem hPK_v1_5 : pluckerChunk 192 61 61 28 253 36 31 cML_v1 rIL_v1 986 40 74 9656845 702222667 = (9656845, 702222667) := by decide +kernel
private theorem hPK_v1_6 : pluckerChunk 192 61 61 28 253 36 31 cML_v1 rIL_v1 986 40 34 9656845 702222667 = (9656845, 702222667) := by decide +kernel
private theorem hPK_v1_7 : pluckerChunk 192 61 61 28 253 36 31 cML_v1 rIL_v1 986 34 0 9656845 702222667 = (9656845, 702222667) := by decide +kernel
private theorem hPK_v1 : pluckerUGFast 192 61 61 28 253 36 = (9656845, 702222667) := by
  apply pluckerUGFast_of_chunk hMF_v1 hsB_v1 hML_v1 hRL_v1
  rw [show 61 + 253 = 40 + 274 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_0]
  rw [show 274 = 40 + 234 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_1]
  rw [show 234 = 40 + 194 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_2]
  rw [show 194 = 40 + 154 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_3]
  rw [show 154 = 40 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_4]
  rw [show 114 = 40 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_5]
  rw [show 74 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_6]
  exact hPK_v1_7

theorem proof8stage1 :
    skewCheck cell8.lo cell8.hi 25000 13 ⟨141, 192, 61, 61, 28, 36, 147⟩ = true := by
  change skewCheck 1481 1760 25000 13 ⟨141, 192, 61, 61, 28, 36, 147⟩ = true
  exact skewCheck_of_vals hTS_v1 hTR_v1 hPK_z1 hPK_v1 (by decide +kernel)

private def cML_z2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 532, 556, 579, 601, 622, 642, 661, 679, 696, 712, 727, 741, 754, 766, 777, 787, 796, 804, 811, 817, 822, 826, 829, 831]
private def rIL_z2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 362, 394, 426, 459, 492, 526, 560, 595, 630, 666, 702, 739, 776, 814]
private theorem hMF_z2 : cFastB 56 56 25 235 56 56 = 832 := by decide +kernel
private theorem hsB_z2 : Nat.sqrt 832 = 28 := by decide +kernel
private theorem hML_z2 : buildCMid 56 56 25 235 (nmin (179 + 1) 56) 0 = cML_z2 := by decide +kernel
private theorem hRL_z2 : buildRInf 20 832 200 1 = rIL_z2 := by decide +kernel
private theorem hPK_z2_0 : pluckerChunk 179 56 56 25 235 20 28 cML_z2 rIL_z2 832 40 251 0 0 = (841701, 20217405) := by decide +kernel
private theorem hPK_z2_1 : pluckerChunk 179 56 56 25 235 20 28 cML_z2 rIL_z2 832 40 211 841701 20217405 = (4391604, 140716400) := by decide +kernel
private theorem hPK_z2_2 : pluckerChunk 179 56 56 25 235 20 28 cML_z2 rIL_z2 832 40 171 4391604 140716400 = (7111484, 328590600) := by decide +kernel
private theorem hPK_z2_3 : pluckerChunk 179 56 56 25 235 20 28 cML_z2 rIL_z2 832 40 131 7111484 328590600 = (8500164, 478464674) := by decide +kernel
private theorem hPK_z2_4 : pluckerChunk 179 56 56 25 235 20 28 cML_z2 rIL_z2 832 40 91 8500164 478464674 = (8725855, 510509232) := by decide +kernel
private theorem hPK_z2_5 : pluckerChunk 179 56 56 25 235 20 28 cML_z2 rIL_z2 832 40 51 8725855 510509232 = (8725855, 510509232) := by decide +kernel
private theorem hPK_z2_6 : pluckerChunk 179 56 56 25 235 20 28 cML_z2 rIL_z2 832 40 11 8725855 510509232 = (8725855, 510509232) := by decide +kernel
private theorem hPK_z2_7 : pluckerChunk 179 56 56 25 235 20 28 cML_z2 rIL_z2 832 11 0 8725855 510509232 = (8725855, 510509232) := by decide +kernel
private theorem hPK_z2 : pluckerUGFast 179 56 56 25 235 20 = (8725855, 510509232) := by
  apply pluckerUGFast_of_chunk hMF_z2 hsB_z2 hML_z2 hRL_z2
  rw [show 56 + 235 = 40 + 251 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_0]
  rw [show 251 = 40 + 211 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_1]
  rw [show 211 = 40 + 171 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_2]
  rw [show 171 = 40 + 131 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_3]
  rw [show 131 = 40 + 91 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_4]
  rw [show 91 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_5]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_6]
  exact hPK_z2_7
private def cML_v2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 532, 556, 579, 601, 622, 642, 661, 679, 696, 712, 727, 741, 754, 766, 777, 787, 796, 804, 811, 817, 822, 826, 829, 831]
private def rIL_v2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 431, 466, 501, 537, 573, 610, 647, 685, 723, 762, 801]
private theorem hMF_v2 : cFastB 56 56 25 235 56 56 = 832 := by decide +kernel
private theorem hsB_v2 : Nat.sqrt 832 = 28 := by decide +kernel
private theorem hML_v2 : buildCMid 56 56 25 235 (nmin (179 + 1) 56) 0 = cML_v2 := by decide +kernel
private theorem hRL_v2 : buildRInf 22 832 200 1 = rIL_v2 := by decide +kernel
private theorem hTS_v2 : triStatsFast 179 56 56 25 = (126464, 13030160, 4559464) := by decide +kernel
private theorem hTR_v2_0 : triRankChunk 131 56 56 25 80 100 0 = 696812 := by decide +kernel
private theorem hTR_v2_1 : triRankChunk 131 56 56 25 80 20 696812 = 4626187 := by decide +kernel
private theorem hTR_v2_2 : triRankChunk 131 56 56 25 20 0 4626187 = 4805982 := by decide +kernel
private theorem hTR_v2 : triRankFastB 131 179 56 56 25 = 4805982 := by
  apply triRankFastB_of_chunk
  rw [show 179 + 1 = 80 + 100 by decide, triRankChunk_add, Nat.zero_add, hTR_v2_0]
  rw [show 100 = 80 + 20 by decide, triRankChunk_add, Nat.zero_add, hTR_v2_1]
  exact hTR_v2_2
private theorem hPK_v2_0 : pluckerChunk 179 56 56 25 235 22 28 cML_v2 rIL_v2 832 40 251 0 0 = (829801, 21591729) := by decide +kernel
private theorem hPK_v2_1 : pluckerChunk 179 56 56 25 235 22 28 cML_v2 rIL_v2 832 40 211 829801 21591729 = (4316484, 147289341) := by decide +kernel
private theorem hPK_v2_2 : pluckerChunk 179 56 56 25 235 22 28 cML_v2 rIL_v2 832 40 171 4316484 147289341 = (6962324, 335909661) := by decide +kernel
private theorem hPK_v2_3 : pluckerChunk 179 56 56 25 235 22 28 cML_v2 rIL_v2 832 40 131 6962324 335909661 = (8276969, 480606669) := by decide +kernel
private theorem hPK_v2_4 : pluckerChunk 179 56 56 25 235 22 28 cML_v2 rIL_v2 832 40 91 8276969 480606669 = (8463000, 507368154) := by decide +kernel
private theorem hPK_v2_5 : pluckerChunk 179 56 56 25 235 22 28 cML_v2 rIL_v2 832 40 51 8463000 507368154 = (8463000, 507368154) := by decide +kernel
private theorem hPK_v2_6 : pluckerChunk 179 56 56 25 235 22 28 cML_v2 rIL_v2 832 40 11 8463000 507368154 = (8463000, 507368154) := by decide +kernel
private theorem hPK_v2_7 : pluckerChunk 179 56 56 25 235 22 28 cML_v2 rIL_v2 832 11 0 8463000 507368154 = (8463000, 507368154) := by decide +kernel
private theorem hPK_v2 : pluckerUGFast 179 56 56 25 235 22 = (8463000, 507368154) := by
  apply pluckerUGFast_of_chunk hMF_v2 hsB_v2 hML_v2 hRL_v2
  rw [show 56 + 235 = 40 + 251 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_0]
  rw [show 251 = 40 + 211 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_1]
  rw [show 211 = 40 + 171 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_2]
  rw [show 171 = 40 + 131 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_3]
  rw [show 131 = 40 + 91 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_4]
  rw [show 91 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_5]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_6]
  exact hPK_v2_7

theorem proof8stage2 :
    skewCheck cell8.lo cell8.hi 25000 20 ⟨131, 179, 56, 56, 25, 22, 160⟩ = true := by
  change skewCheck 1481 1760 25000 20 ⟨131, 179, 56, 56, 25, 22, 160⟩ = true
  exact skewCheck_of_vals hTS_v2 hTR_v2 hPK_z2 hPK_v2 (by decide +kernel)

private def cML_z3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 437, 460, 482, 503, 523, 542, 560, 577, 593, 608, 622, 635, 647, 658, 668, 677, 685, 692, 698, 703, 707, 710, 712]
private def rIL_z3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 431, 466, 501, 537, 573, 610, 647, 685]
private theorem hMF_z3 : cFastB 52 52 22 218 52 52 = 713 := by decide +kernel
private theorem hsB_z3 : Nat.sqrt 713 = 26 := by decide +kernel
private theorem hML_z3 : buildCMid 52 52 22 218 (nmin (166 + 1) 52) 0 = cML_z3 := by decide +kernel
private theorem hRL_z3 : buildRInf 22 713 200 1 = rIL_z3 := by decide +kernel
private theorem hPK_z3_0 : pluckerChunk 166 52 52 22 218 22 26 cML_z3 rIL_z3 713 40 230 0 0 = (752451, 19582722) := by decide +kernel
private theorem hPK_z3_1 : pluckerChunk 166 52 52 22 218 22 26 cML_z3 rIL_z3 713 40 190 752451 19582722 = (3508909, 124401719) := by decide +kernel
private theorem hPK_z3_2 : pluckerChunk 166 52 52 22 218 22 26 cML_z3 rIL_z3 713 40 150 3508909 124401719 = (5354329, 262368559) := by decide +kernel
private theorem hPK_z3_3 : pluckerChunk 166 52 52 22 218 22 26 cML_z3 rIL_z3 713 40 110 5354329 262368559 = (6063045, 341994013) := by decide +kernel
private theorem hPK_z3_4 : pluckerChunk 166 52 52 22 218 22 26 cML_z3 rIL_z3 713 40 70 6063045 341994013 = (6086579, 345422094) := by decide +kernel
private theorem hPK_z3_5 : pluckerChunk 166 52 52 22 218 22 26 cML_z3 rIL_z3 713 40 30 6086579 345422094 = (6086579, 345422094) := by decide +kernel
private theorem hPK_z3_6 : pluckerChunk 166 52 52 22 218 22 26 cML_z3 rIL_z3 713 30 0 6086579 345422094 = (6086579, 345422094) := by decide +kernel
private theorem hPK_z3 : pluckerUGFast 166 52 52 22 218 22 = (6086579, 345422094) := by
  apply pluckerUGFast_of_chunk hMF_z3 hsB_z3 hML_z3 hRL_z3
  rw [show 52 + 218 = 40 + 230 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_0]
  rw [show 230 = 40 + 190 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_1]
  rw [show 190 = 40 + 150 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_2]
  rw [show 150 = 40 + 110 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_3]
  rw [show 110 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_4]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_5]
  exact hPK_z3_6
private def cML_v3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 437, 460, 482, 503, 523, 542, 560, 577, 593, 608, 622, 635, 647, 658, 668, 677, 685, 692, 698, 703, 707, 710, 712]
private def rIL_v3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553, 584, 616, 648, 681]
private theorem hMF_v3 : cFastB 52 52 22 218 52 52 = 713 := by decide +kernel
private theorem hsB_v3 : Nat.sqrt 713 = 26 := by decide +kernel
private theorem hML_v3 : buildCMid 52 52 22 218 (nmin (166 + 1) 52) 0 = cML_v3 := by decide +kernel
private theorem hRL_v3 : buildRInf 16 713 200 1 = rIL_v3 := by decide +kernel
private theorem hTS_v3 : triStatsFast 166 52 52 22 = (100533, 9606962, 3345925) := by decide +kernel
private theorem hTR_v3_0 : triRankChunk 122 52 52 22 80 87 0 = 663781 := by decide +kernel
private theorem hTR_v3_1 : triRankChunk 122 52 52 22 80 7 663781 = 3570251 := by decide +kernel
private theorem hTR_v3_2 : triRankChunk 122 52 52 22 7 0 3570251 = 3580121 := by decide +kernel
private theorem hTR_v3 : triRankFastB 122 166 52 52 22 = 3580121 := by
  apply triRankFastB_of_chunk
  rw [show 166 + 1 = 80 + 87 by decide, triRankChunk_add, Nat.zero_add, hTR_v3_0]
  rw [show 87 = 80 + 7 by decide, triRankChunk_add, Nat.zero_add, hTR_v3_1]
  exact hTR_v3_2
private theorem hPK_v3_0 : pluckerChunk 166 52 52 22 218 16 26 cML_v3 rIL_v3 713 40 230 0 0 = (788151, 15781050) := by decide +kernel
private theorem hPK_v3_1 : pluckerChunk 166 52 52 22 218 16 26 cML_v3 rIL_v3 713 40 190 788151 15781050 = (3717219, 108428248) := by decide +kernel
private theorem hPK_v3_2 : pluckerChunk 166 52 52 22 218 16 26 cML_v3 rIL_v3 713 40 150 3717219 108428248 = (5755239, 247174208) := by decide +kernel
private theorem hPK_v3_3 : pluckerChunk 166 52 52 22 218 16 26 cML_v3 rIL_v3 713 40 110 5755239 247174208 = (6653084, 342549650) := by decide +kernel
private theorem hPK_v3_4 : pluckerChunk 166 52 52 22 218 16 26 cML_v3 rIL_v3 713 40 70 6653084 342549650 = (6722852, 352245669) := by decide +kernel
private theorem hPK_v3_5 : pluckerChunk 166 52 52 22 218 16 26 cML_v3 rIL_v3 713 40 30 6722852 352245669 = (6722852, 352245669) := by decide +kernel
private theorem hPK_v3_6 : pluckerChunk 166 52 52 22 218 16 26 cML_v3 rIL_v3 713 30 0 6722852 352245669 = (6722852, 352245669) := by decide +kernel
private theorem hPK_v3 : pluckerUGFast 166 52 52 22 218 16 = (6722852, 352245669) := by
  apply pluckerUGFast_of_chunk hMF_v3 hsB_v3 hML_v3 hRL_v3
  rw [show 52 + 218 = 40 + 230 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_0]
  rw [show 230 = 40 + 190 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_1]
  rw [show 190 = 40 + 150 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_2]
  rw [show 150 = 40 + 110 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_3]
  rw [show 110 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_4]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_5]
  exact hPK_v3_6

theorem proof8stage3 :
    skewCheck cell8.lo cell8.hi 25000 22 ⟨122, 166, 52, 52, 22, 16, 169⟩ = true := by
  change skewCheck 1481 1760 25000 22 ⟨122, 166, 52, 52, 22, 16, 169⟩ = true
  exact skewCheck_of_vals hTS_v3 hTR_v3 hPK_z3 hPK_v3 (by decide +kernel)

private def cML_z4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 431, 456, 480, 503, 525, 546, 566, 585, 603, 620, 636, 651, 665, 678, 690, 701, 711, 720, 728, 735, 741, 746, 750, 753, 755]
private def rIL_z4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 587, 628, 669, 711, 753]
private theorem hMF_z4 : cFastB 53 53 26 223 53 53 = 756 := by decide +kernel
private theorem hsB_z4 : Nat.sqrt 756 = 27 := by decide +kernel
private theorem hML_z4 : buildCMid 53 53 26 223 (nmin (170 + 1) 53) 0 = cML_z4 := by decide +kernel
private theorem hRL_z4 : buildRInf 26 756 200 1 = rIL_z4 := by decide +kernel
private theorem hPK_z4_0 : pluckerChunk 170 53 53 26 223 26 27 cML_z4 rIL_z4 756 40 236 0 0 = (752451, 22592526) := by decide +kernel
private theorem hPK_z4_1 : pluckerChunk 170 53 53 26 223 26 27 cML_z4 rIL_z4 756 40 196 752451 22592526 = (3639581, 142318882) := by decide +kernel
private theorem hPK_z4_2 : pluckerChunk 170 53 53 26 223 26 27 cML_z4 rIL_z4 756 40 156 3639581 142318882 = (5610981, 295681562) := by decide +kernel
private theorem hPK_z4_3 : pluckerChunk 170 53 53 26 223 26 27 cML_z4 rIL_z4 756 40 116 5610981 295681562 = (6376877, 384107241) := by decide +kernel
private theorem hPK_z4_4 : pluckerChunk 170 53 53 26 223 26 27 cML_z4 rIL_z4 756 40 76 6376877 384107241 = (6404314, 388188853) := by decide +kernel
private theorem hPK_z4_5 : pluckerChunk 170 53 53 26 223 26 27 cML_z4 rIL_z4 756 40 36 6404314 388188853 = (6404314, 388188853) := by decide +kernel
private theorem hPK_z4_6 : pluckerChunk 170 53 53 26 223 26 27 cML_z4 rIL_z4 756 36 0 6404314 388188853 = (6404314, 388188853) := by decide +kernel
private theorem hPK_z4 : pluckerUGFast 170 53 53 26 223 26 = (6404314, 388188853) := by
  apply pluckerUGFast_of_chunk hMF_z4 hsB_z4 hML_z4 hRL_z4
  rw [show 53 + 223 = 40 + 236 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_0]
  rw [show 236 = 40 + 196 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_1]
  rw [show 196 = 40 + 156 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_2]
  rw [show 156 = 40 + 116 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_3]
  rw [show 116 = 40 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_4]
  rw [show 76 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_5]
  exact hPK_z4_6
private def cML_v4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 431, 456, 480, 503, 525, 546, 566, 585, 603, 620, 636, 651, 665, 678, 690, 701, 711, 720, 728, 735, 741, 746, 750, 753, 755]
private def rIL_v4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553, 584, 616, 648, 681, 714, 748]
private theorem hMF_v4 : cFastB 53 53 26 223 53 53 = 756 := by decide +kernel
private theorem hsB_v4 : Nat.sqrt 756 = 27 := by decide +kernel
private theorem hML_v4 : buildCMid 53 53 26 223 (nmin (170 + 1) 53) 0 = cML_v4 := by decide +kernel
private theorem hRL_v4 : buildRInf 16 756 200 1 = rIL_v4 := by decide +kernel
private theorem hTS_v4 : triStatsFast 170 53 53 26 = (109242, 10685430, 3746484) := by decide +kernel
private theorem hTR_v4_0 : triRankChunk 125 53 53 26 80 91 0 = 685188 := by decide +kernel
private theorem hTR_v4_1 : triRankChunk 125 53 53 26 80 11 685188 = 3956458 := by decide +kernel
private theorem hTR_v4_2 : triRankChunk 125 53 53 26 11 0 3956458 = 3990063 := by decide +kernel
private theorem hTR_v4 : triRankFastB 125 170 53 53 26 = 3990063 := by
  apply triRankFastB_of_chunk
  rw [show 170 + 1 = 80 + 91 by decide, triRankChunk_add, Nat.zero_add, hTR_v4_0]
  rw [show 91 = 80 + 11 by decide, triRankChunk_add, Nat.zero_add, hTR_v4_1]
  exact hTR_v4_2
private theorem hPK_v4_0 : pluckerChunk 170 53 53 26 223 16 27 cML_v4 rIL_v4 756 40 236 0 0 = (811951, 16256406) := by decide +kernel
private theorem hPK_v4_1 : pluckerChunk 170 53 53 26 223 16 27 cML_v4 rIL_v4 756 40 196 811951 16256406 = (3995322, 114780442) := by decide +kernel
private theorem hPK_v4_2 : pluckerChunk 170 53 53 26 223 16 27 cML_v4 rIL_v4 756 40 156 3995322 114780442 = (6299922, 268944442) := by decide +kernel
private theorem hPK_v4_3 : pluckerChunk 170 53 53 26 223 16 27 cML_v4 rIL_v4 756 40 116 6299922 268944442 = (7395003, 384314304) := by decide +kernel
private theorem hPK_v4_4 : pluckerChunk 170 53 53 26 223 16 27 cML_v4 rIL_v4 756 40 76 7395003 384314304 = (7521363, 401800977) := by decide +kernel
private theorem hPK_v4_5 : pluckerChunk 170 53 53 26 223 16 27 cML_v4 rIL_v4 756 40 36 7521363 401800977 = (7521363, 401800977) := by decide +kernel
private theorem hPK_v4_6 : pluckerChunk 170 53 53 26 223 16 27 cML_v4 rIL_v4 756 36 0 7521363 401800977 = (7521363, 401800977) := by decide +kernel
private theorem hPK_v4 : pluckerUGFast 170 53 53 26 223 16 = (7521363, 401800977) := by
  apply pluckerUGFast_of_chunk hMF_v4 hsB_v4 hML_v4 hRL_v4
  rw [show 53 + 223 = 40 + 236 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_0]
  rw [show 236 = 40 + 196 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_1]
  rw [show 196 = 40 + 156 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_2]
  rw [show 156 = 40 + 116 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_3]
  rw [show 116 = 40 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_4]
  rw [show 76 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_5]
  exact hPK_v4_6

theorem proof8stage4 :
    skewCheck cell8.lo cell8.hi 25000 26 ⟨125, 170, 53, 53, 26, 16, 184⟩ = true := by
  change skewCheck 1481 1760 25000 26 ⟨125, 170, 53, 53, 26, 16, 184⟩ = true
  exact skewCheck_of_vals hTS_v4 hTR_v4 hPK_z4 hPK_v4 (by decide +kernel)

end Koala7039
