import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks
def cell11 : WindowCert :=
  { lo := 2186, hi := 2340
    ones := ![
    ⟨210, 286, 92, 92, 43, 4, 84664⟩,
    ⟨210, 286, 92, 92, 43, 4, 84664⟩,
    ⟨210, 286, 92, 92, 43, 4, 84664⟩,
    ⟨210, 286, 92, 92, 43, 4, 84664⟩,
    ⟨210, 286, 92, 92, 43, 4, 84664⟩,
    ⟨210, 286, 92, 92, 43, 4, 84664⟩,
    ⟨261, 355, 115, 115, 55, 8, 57336⟩,
    ⟨248, 337, 110, 110, 51, 7, 75045⟩,
    ⟨261, 355, 115, 115, 53, 8, 80346⟩,
    ⟨243, 330, 107, 107, 50, 3, 1565⟩]
    h0 := ⟨64, 86, 30, 29, 13, 1, 79⟩
    h1 := ⟨64, 86, 30, 29, 13, 1, 79⟩
    mI := 0
    skI := ⟨64, 189, 60, 60, 27, 207, 2⟩
    mT := 0
    skT := ⟨64, 189, 60, 60, 27, 207, 2⟩
    mU := 0
    skU := ⟨64, 189, 60, 60, 27, 207, 2⟩
  }

private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1034, 1078, 1122, 1166, 1210, 1254, 1297, 1339, 1380, 1420, 1459, 1497, 1534, 1570, 1605, 1639, 1672, 1704, 1735, 1765, 1794, 1822, 1849, 1875, 1900, 1924, 1947, 1969, 1990, 2010, 2029, 2047, 2064, 2080, 2095, 2109, 2122, 2134, 2145, 2155, 2164, 2172, 2179, 2185, 2190, 2194, 2197, 2199]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266, 1302, 1339, 1376, 1414, 1452, 1491, 1530, 1570, 1610, 1651, 1692, 1734, 1776, 1819, 1862, 1906, 1950, 1995, 2040, 2086, 2132, 2179]
private theorem hMF_o4 : cFastB 92 92 43 378 92 92 = 2200 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 2200 = 46 := by decide +kernel
private theorem hML_o4 : buildCMid 92 92 43 378 (nmin (286 + 1) 92) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 2200 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 286 92 92 43 = (530200, 87606750, 31555810) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 210 92 92 43 80 207 0 = 1157572 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 210 92 92 43 80 127 1157572 = 9690886 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 210 92 92 43 80 47 9690886 = 28962528 := by decide +kernel
private theorem hTR_o4_3 : triRankChunk 210 92 92 43 47 0 28962528 = 32194295 := by decide +kernel
private theorem hTR_o4 : triRankFastB 210 286 92 92 43 = 32194295 := by
  apply triRankFastB_of_chunk
  rw [show 286 + 1 = 80 + 207 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 207 = 80 + 127 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  rw [show 127 = 80 + 47 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_2]
  exact hTR_o4_3
private theorem hPK_o4_0 : pluckerChunk 286 92 92 43 378 4 46 cML_o4 rIL_o4 2200 40 430 0 0 = (1573551, 12585186) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 286 92 92 43 378 4 46 cML_o4 rIL_o4 2200 40 390 1573551 12585186 = (11100791, 126600096) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 286 92 92 43 378 4 46 cML_o4 rIL_o4 2200 40 350 11100791 126600096 = (29881740, 502583706) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 286 92 92 43 378 4 46 cML_o4 rIL_o4 2200 40 310 29881740 502583706 = (47013882, 1286417512) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 286 92 92 43 378 4 46 cML_o4 rIL_o4 2200 40 270 47013882 1286417512 = (60804719, 2433158302) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 286 92 92 43 378 4 46 cML_o4 rIL_o4 2200 40 230 60804719 2433158302 = (71076639, 3693986982) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 286 92 92 43 378 4 46 cML_o4 rIL_o4 2200 40 190 71076639 3693986982 = (77828559, 4787449262) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 286 92 92 43 378 4 46 cML_o4 rIL_o4 2200 40 150 77828559 4787449262 = (81138440, 5449196699) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 286 92 92 43 378 4 46 cML_o4 rIL_o4 2200 40 110 81138440 5449196699 = (81870390, 5621809871) := by decide +kernel
private theorem hPK_o4_9 : pluckerChunk 286 92 92 43 378 4 46 cML_o4 rIL_o4 2200 40 70 81870390 5621809871 = (81873564, 5622679580) := by decide +kernel
private theorem hPK_o4_10 : pluckerChunk 286 92 92 43 378 4 46 cML_o4 rIL_o4 2200 40 30 81873564 5622679580 = (81873564, 5622679580) := by decide +kernel
private theorem hPK_o4_11 : pluckerChunk 286 92 92 43 378 4 46 cML_o4 rIL_o4 2200 30 0 81873564 5622679580 = (81873564, 5622679580) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 286 92 92 43 378 4 = (81873564, 5622679580) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 92 + 378 = 40 + 430 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 430 = 40 + 390 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 390 = 40 + 350 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 350 = 40 + 310 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 310 = 40 + 270 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 270 = 40 + 230 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 230 = 40 + 190 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 190 = 40 + 150 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  rw [show 150 = 40 + 110 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_8]
  rw [show 110 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_9]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_10]
  exact hPK_o4_11
private theorem row_o4_ok : rowCheck cell11.lo cell11.hi 1 (cell11.ones 4) = true := by
  change rowCheck 2186 2340 1 ⟨210, 286, 92, 92, 43, 4, 84664⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1652, 1708, 1764, 1820, 1876, 1931, 1985, 2038, 2090, 2141, 2191, 2240, 2288, 2335, 2381, 2426, 2470, 2513, 2555, 2596, 2636, 2675, 2713, 2750, 2786, 2821, 2855, 2888, 2920, 2951, 2981, 3010, 3038, 3065, 3091, 3116, 3140, 3163, 3185, 3206, 3226, 3245, 3263, 3280, 3296, 3311, 3325, 3338, 3350, 3361, 3371, 3380, 3388, 3395, 3401, 3406, 3410, 3413, 3415]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101, 2148, 2196, 2244, 2293, 2342, 2392, 2442, 2493, 2544, 2596, 2648, 2701, 2754, 2808, 2862, 2917, 2972, 3028, 3084, 3141, 3198, 3256, 3314, 3373]
private theorem hMF_o6 : cFastB 115 115 55 470 115 115 = 3416 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 3416 = 58 := by decide +kernel
private theorem hML_o6 : buildCMid 115 115 55 470 (nmin (355 + 1) 115) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 8 3416 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 355 115 115 55 = (1019676, 209332480, 75986960) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 261 115 115 55 50 306 0 = 378975 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 261 115 115 55 50 256 378975 = 2884000 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 261 115 115 55 50 206 2884000 = 9927149 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 261 115 115 55 50 156 9927149 = 23874655 := by decide +kernel
private theorem hTR_o6_4 : triRankChunk 261 115 115 55 50 106 23874655 = 46139041 := by decide +kernel
private theorem hTR_o6_5 : triRankChunk 261 115 115 55 50 56 46139041 = 70139636 := by decide +kernel
private theorem hTR_o6_6 : triRankChunk 261 115 115 55 50 6 70139636 = 76905836 := by decide +kernel
private theorem hTR_o6_7 : triRankChunk 261 115 115 55 6 0 76905836 = 76920242 := by decide +kernel
private theorem hTR_o6 : triRankFastB 261 355 115 115 55 = 76920242 := by
  apply triRankFastB_of_chunk
  rw [show 355 + 1 = 50 + 306 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 306 = 50 + 256 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 256 = 50 + 206 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  rw [show 206 = 50 + 156 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_3]
  rw [show 156 = 50 + 106 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_4]
  rw [show 106 = 50 + 56 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_5]
  rw [show 56 = 50 + 6 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_6]
  exact hTR_o6_7
private theorem hPK_o6_0 : pluckerChunk 355 115 115 55 470 8 58 cML_o6 rIL_o6 3416 28 557 0 0 = (715130, 7858296) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 355 115 115 55 470 8 58 cML_o6 rIL_o6 3416 28 529 715130 7858296 = (5100665, 68053371) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 355 115 115 55 470 8 58 cML_o6 rIL_o6 3416 28 501 5100665 68053371 = (16106405, 253265798) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 355 115 115 55 470 8 58 cML_o6 rIL_o6 3416 28 473 16106405 253265798 = (36118715, 654980119) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 355 115 115 55 470 8 58 cML_o6 rIL_o6 3416 28 445 36118715 654980119 = (61976316, 1370828954) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 355 115 115 55 470 8 58 cML_o6 rIL_o6 3416 28 417 61976316 1370828954 = (86141401, 2478657360) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 355 115 115 55 470 8 58 cML_o6 rIL_o6 3416 28 389 86141401 2478657360 = (107993507, 4000862583) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 355 115 115 55 470 8 58 cML_o6 rIL_o6 3416 28 361 107993507 4000862583 = (127237901, 5862462441) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 355 115 115 55 470 8 58 cML_o6 rIL_o6 3416 28 333 127237901 5862462441 = (143805109, 7927233009) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 355 115 115 55 470 8 58 cML_o6 rIL_o6 3416 28 305 143805109 7927233009 = (157694173, 10045353209) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 355 115 115 55 470 8 58 cML_o6 rIL_o6 3416 28 277 157694173 10045353209 = (168905093, 12066846977) := by decide +kernel
private theorem hPK_o6_11 : pluckerChunk 355 115 115 55 470 8 58 cML_o6 rIL_o6 3416 28 249 168905093 12066846977 = (177437869, 13841738249) := by decide +kernel
private theorem hPK_o6_12 : pluckerChunk 355 115 115 55 470 8 58 cML_o6 rIL_o6 3416 28 221 177437869 13841738249 = (183297511, 15221307184) := by decide +kernel
private theorem hPK_o6_13 : pluckerChunk 355 115 115 55 470 8 58 cML_o6 rIL_o6 3416 28 193 183297511 15221307184 = (186651463, 16101948245) := by decide +kernel
private theorem hPK_o6_14 : pluckerChunk 355 115 115 55 470 8 58 cML_o6 rIL_o6 3416 28 165 186651463 16101948245 = (188021503, 16499317223) := by decide +kernel
private theorem hPK_o6_15 : pluckerChunk 355 115 115 55 470 8 58 cML_o6 rIL_o6 3416 28 137 188021503 16499317223 = (188241807, 16569401030) := by decide +kernel
private theorem hPK_o6_16 : pluckerChunk 355 115 115 55 470 8 58 cML_o6 rIL_o6 3416 28 109 188241807 16569401030 = (188241807, 16569401030) := by decide +kernel
private theorem hPK_o6_17 : pluckerChunk 355 115 115 55 470 8 58 cML_o6 rIL_o6 3416 28 81 188241807 16569401030 = (188241807, 16569401030) := by decide +kernel
private theorem hPK_o6_18 : pluckerChunk 355 115 115 55 470 8 58 cML_o6 rIL_o6 3416 28 53 188241807 16569401030 = (188241807, 16569401030) := by decide +kernel
private theorem hPK_o6_19 : pluckerChunk 355 115 115 55 470 8 58 cML_o6 rIL_o6 3416 28 25 188241807 16569401030 = (188241807, 16569401030) := by decide +kernel
private theorem hPK_o6_20 : pluckerChunk 355 115 115 55 470 8 58 cML_o6 rIL_o6 3416 25 0 188241807 16569401030 = (188241807, 16569401030) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 355 115 115 55 470 8 = (188241807, 16569401030) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 115 + 470 = 28 + 557 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 557 = 28 + 529 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 529 = 28 + 501 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 501 = 28 + 473 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 473 = 28 + 445 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 445 = 28 + 417 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 417 = 28 + 389 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 389 = 28 + 361 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 361 = 28 + 333 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 333 = 28 + 305 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  rw [show 305 = 28 + 277 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_10]
  rw [show 277 = 28 + 249 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_11]
  rw [show 249 = 28 + 221 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_12]
  rw [show 221 = 28 + 193 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_13]
  rw [show 193 = 28 + 165 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_14]
  rw [show 165 = 28 + 137 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_15]
  rw [show 137 = 28 + 109 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_16]
  rw [show 109 = 28 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_17]
  rw [show 81 = 28 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_18]
  rw [show 53 = 28 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_19]
  exact hPK_o6_20
private theorem row_o6_ok : rowCheck cell11.lo cell11.hi 1 (cell11.ones 6) = true := by
  change rowCheck 2186 2340 1 ⟨261, 355, 115, 115, 55, 8, 57336⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1430, 1482, 1534, 1586, 1638, 1690, 1742, 1794, 1845, 1895, 1944, 1992, 2039, 2085, 2130, 2174, 2217, 2259, 2300, 2340, 2379, 2417, 2454, 2490, 2525, 2559, 2592, 2624, 2655, 2685, 2714, 2742, 2769, 2795, 2820, 2844, 2867, 2889, 2910, 2930, 2949, 2967, 2984, 3000, 3015, 3029, 3042, 3054, 3065, 3075, 3084, 3092, 3099, 3105, 3110, 3114, 3117, 3119]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852, 1896, 1941, 1986, 2032, 2078, 2125, 2172, 2220, 2268, 2317, 2366, 2416, 2466, 2517, 2568, 2620, 2672, 2725, 2778, 2832, 2886, 2941, 2996, 3052, 3108]
private theorem hMF_o7 : cFastB 110 110 51 447 110 110 = 3120 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 3120 = 55 := by decide +kernel
private theorem hML_o7 : buildCMid 110 110 51 447 (nmin (337 + 1) 110) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 3120 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 337 110 110 51 = (882960, 172240900, 62810202) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 248 110 110 51 50 288 0 = 377920 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 248 110 110 51 50 238 377920 = 2835159 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 248 110 110 51 50 188 2835159 = 9682149 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 248 110 110 51 50 138 9682149 = 23117610 := by decide +kernel
private theorem hTR_o7_4 : triRankChunk 248 110 110 51 50 88 23117610 = 43942396 := by decide +kernel
private theorem hTR_o7_5 : triRankChunk 248 110 110 51 50 38 43942396 = 61122720 := by decide +kernel
private theorem hTR_o7_6 : triRankChunk 248 110 110 51 38 0 61122720 = 63298790 := by decide +kernel
private theorem hTR_o7 : triRankFastB 248 337 110 110 51 = 63298790 := by
  apply triRankFastB_of_chunk
  rw [show 337 + 1 = 50 + 288 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 288 = 50 + 238 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 238 = 50 + 188 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  rw [show 188 = 50 + 138 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_3]
  rw [show 138 = 50 + 88 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_4]
  rw [show 88 = 50 + 38 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_5]
  exact hTR_o7_6
private theorem hPK_o7_0 : pluckerChunk 337 110 110 51 447 7 55 cML_o7 rIL_o7 3120 28 529 0 0 = (678835, 6780981) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 337 110 110 51 447 7 55 cML_o7 rIL_o7 3120 28 501 678835 6780981 = (4831487, 59641225) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 337 110 110 51 447 7 55 cML_o7 rIL_o7 3120 28 473 4831487 59641225 = (15221164, 224206481) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 337 110 110 51 447 7 55 cML_o7 rIL_o7 3120 28 445 15221164 224206481 = (34014669, 583703596) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 337 110 110 51 447 7 55 cML_o7 rIL_o7 3120 28 417 34014669 583703596 = (56248930, 1223874146) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 337 110 110 51 447 7 55 cML_o7 rIL_o7 3120 28 389 56248930 1223874146 = (76764607, 2209592750) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 337 110 110 51 447 7 55 cML_o7 rIL_o7 3120 28 361 76764607 2209592750 = (95091818, 3542823823) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 337 110 110 51 447 7 55 cML_o7 rIL_o7 3120 28 333 95091818 3542823823 = (111006311, 5137572776) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 337 110 110 51 447 7 55 cML_o7 rIL_o7 3120 28 305 111006311 5137572776 = (124474759, 6862799440) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 337 110 110 51 447 7 55 cML_o7 rIL_o7 3120 28 277 124474759 6862799440 = (135497127, 8581528312) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 337 110 110 51 447 7 55 cML_o7 rIL_o7 3120 28 249 135497127 8581528312 = (144073415, 10156778912) := by decide +kernel
private theorem hPK_o7_11 : pluckerChunk 337 110 110 51 447 7 55 cML_o7 rIL_o7 3120 28 221 144073415 10156778912 = (150203704, 11451589147) := by decide +kernel
private theorem hPK_o7_12 : pluckerChunk 337 110 110 51 447 7 55 cML_o7 rIL_o7 3120 28 193 150203704 11451589147 = (153950797, 12344840040) := by decide +kernel
private theorem hPK_o7_13 : pluckerChunk 337 110 110 51 447 7 55 cML_o7 rIL_o7 3120 28 165 153950797 12344840040 = (155682030, 12804545587) := by decide +kernel
private theorem hPK_o7_14 : pluckerChunk 337 110 110 51 447 7 55 cML_o7 rIL_o7 3120 28 137 155682030 12804545587 = (156088891, 12923932538) := by decide +kernel
private theorem hPK_o7_15 : pluckerChunk 337 110 110 51 447 7 55 cML_o7 rIL_o7 3120 28 109 156088891 12923932538 = (156093981, 12925577589) := by decide +kernel
private theorem hPK_o7_16 : pluckerChunk 337 110 110 51 447 7 55 cML_o7 rIL_o7 3120 28 81 156093981 12925577589 = (156093981, 12925577589) := by decide +kernel
private theorem hPK_o7_17 : pluckerChunk 337 110 110 51 447 7 55 cML_o7 rIL_o7 3120 28 53 156093981 12925577589 = (156093981, 12925577589) := by decide +kernel
private theorem hPK_o7_18 : pluckerChunk 337 110 110 51 447 7 55 cML_o7 rIL_o7 3120 28 25 156093981 12925577589 = (156093981, 12925577589) := by decide +kernel
private theorem hPK_o7_19 : pluckerChunk 337 110 110 51 447 7 55 cML_o7 rIL_o7 3120 25 0 156093981 12925577589 = (156093981, 12925577589) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 337 110 110 51 447 7 = (156093981, 12925577589) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 110 + 447 = 28 + 529 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 529 = 28 + 501 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 501 = 28 + 473 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 473 = 28 + 445 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 445 = 28 + 417 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 417 = 28 + 389 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 389 = 28 + 361 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 361 = 28 + 333 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 333 = 28 + 305 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 305 = 28 + 277 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  rw [show 277 = 28 + 249 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_10]
  rw [show 249 = 28 + 221 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_11]
  rw [show 221 = 28 + 193 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_12]
  rw [show 193 = 28 + 165 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_13]
  rw [show 165 = 28 + 137 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_14]
  rw [show 137 = 28 + 109 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_15]
  rw [show 109 = 28 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_16]
  rw [show 81 = 28 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_17]
  rw [show 53 = 28 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_18]
  exact hPK_o7_19
private theorem row_o7_ok : rowCheck cell11.lo cell11.hi 1 (cell11.ones 7) = true := by
  change rowCheck 2186 2340 1 ⟨248, 337, 110, 110, 51, 7, 75045⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1539, 1593, 1647, 1701, 1755, 1809, 1863, 1917, 1971, 2024, 2076, 2127, 2177, 2226, 2274, 2321, 2367, 2412, 2456, 2499, 2541, 2582, 2622, 2661, 2699, 2736, 2772, 2807, 2841, 2874, 2906, 2937, 2967, 2996, 3024, 3051, 3077, 3102, 3126, 3149, 3171, 3192, 3212, 3231, 3249, 3266, 3282, 3297, 3311, 3324, 3336, 3347, 3357, 3366, 3374, 3381, 3387, 3392, 3396, 3399, 3401]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101, 2148, 2196, 2244, 2293, 2342, 2392, 2442, 2493, 2544, 2596, 2648, 2701, 2754, 2808, 2862, 2917, 2972, 3028, 3084, 3141, 3198, 3256, 3314, 3373]
private theorem hMF_o8 : cFastB 115 115 53 470 115 115 = 3402 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 3402 = 58 := by decide +kernel
private theorem hML_o8 : buildCMid 115 115 53 470 (nmin (355 + 1) 115) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 3402 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 355 115 115 53 = (1015497, 208470591, 75519270) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 261 115 115 53 50 306 0 = 378536 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 261 115 115 53 50 256 378536 = 2871161 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 261 115 115 53 50 206 2871161 = 9884372 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 261 115 115 53 50 156 9884372 = 23775506 := by decide +kernel
private theorem hTR_o8_4 : triRankChunk 261 115 115 53 50 106 23775506 = 45948542 := by decide +kernel
private theorem hTR_o8_5 : triRankChunk 261 115 115 53 50 56 45948542 = 69827882 := by decide +kernel
private theorem hTR_o8_6 : triRankChunk 261 115 115 53 50 6 69827882 = 76593257 := by decide +kernel
private theorem hTR_o8_7 : triRankChunk 261 115 115 53 6 0 76593257 = 76607663 := by decide +kernel
private theorem hTR_o8 : triRankFastB 261 355 115 115 53 = 76607663 := by
  apply triRankFastB_of_chunk
  rw [show 355 + 1 = 50 + 306 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 306 = 50 + 256 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 256 = 50 + 206 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  rw [show 206 = 50 + 156 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_3]
  rw [show 156 = 50 + 106 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_4]
  rw [show 106 = 50 + 56 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_5]
  rw [show 56 = 50 + 6 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_6]
  exact hTR_o8_7
private theorem hPK_o8_0 : pluckerChunk 355 115 115 53 470 8 58 cML_o8 rIL_o8 3402 28 557 0 0 = (715130, 7858296) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 355 115 115 53 470 8 58 cML_o8 rIL_o8 3402 28 529 715130 7858296 = (5100665, 68053371) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 355 115 115 53 470 8 58 cML_o8 rIL_o8 3402 28 501 5100665 68053371 = (16106405, 253265798) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 355 115 115 53 470 8 58 cML_o8 rIL_o8 3402 28 473 16106405 253265798 = (36114803, 654977263) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 355 115 115 53 470 8 58 cML_o8 rIL_o8 3402 28 445 36114803 654977263 = (61858949, 1370677206) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 355 115 115 53 470 8 58 cML_o8 rIL_o8 3402 28 417 61858949 1370677206 = (85910217, 2477312155) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 355 115 115 53 470 8 58 cML_o8 rIL_o8 3402 28 389 85910217 2477312155 = (107658536, 3995778372) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 355 115 115 53 470 8 58 cML_o8 rIL_o8 3402 28 361 107658536 3995778372 = (126809485, 5851517347) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 355 115 115 53 470 8 58 cML_o8 rIL_o8 3402 28 333 126809485 5851517347 = (143294177, 7908782977) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 355 115 115 53 470 8 58 cML_o8 rIL_o8 3402 28 305 143294177 7908782977 = (157111701, 10018361007) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 355 115 115 53 470 8 58 cML_o8 rIL_o8 3402 28 277 157111701 10018361007 = (168262057, 12030890029) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 355 115 115 53 470 8 58 cML_o8 rIL_o8 3402 28 249 168262057 12030890029 = (176745245, 13797008635) := by decide +kernel
private theorem hPK_o8_12 : pluckerChunk 355 115 115 53 470 8 58 cML_o8 rIL_o8 3402 28 221 176745245 13797008635 = (182566275, 15168611640) := by decide +kernel
private theorem hPK_o8_13 : pluckerChunk 355 115 115 53 470 8 58 cML_o8 rIL_o8 3402 28 193 182566275 15168611640 = (185892591, 16042715784) := by decide +kernel
private theorem hPK_o8_14 : pluckerChunk 355 115 115 53 470 8 58 cML_o8 rIL_o8 3402 28 165 185892591 16042715784 = (187245971, 16435602433) := by decide +kernel
private theorem hPK_o8_15 : pluckerChunk 355 115 115 53 470 8 58 cML_o8 rIL_o8 3402 28 137 187245971 16435602433 = (187460591, 16503931250) := by decide +kernel
private theorem hPK_o8_16 : pluckerChunk 355 115 115 53 470 8 58 cML_o8 rIL_o8 3402 28 109 187460591 16503931250 = (187460591, 16503931250) := by decide +kernel
private theorem hPK_o8_17 : pluckerChunk 355 115 115 53 470 8 58 cML_o8 rIL_o8 3402 28 81 187460591 16503931250 = (187460591, 16503931250) := by decide +kernel
private theorem hPK_o8_18 : pluckerChunk 355 115 115 53 470 8 58 cML_o8 rIL_o8 3402 28 53 187460591 16503931250 = (187460591, 16503931250) := by decide +kernel
private theorem hPK_o8_19 : pluckerChunk 355 115 115 53 470 8 58 cML_o8 rIL_o8 3402 28 25 187460591 16503931250 = (187460591, 16503931250) := by decide +kernel
private theorem hPK_o8_20 : pluckerChunk 355 115 115 53 470 8 58 cML_o8 rIL_o8 3402 25 0 187460591 16503931250 = (187460591, 16503931250) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 355 115 115 53 470 8 = (187460591, 16503931250) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 115 + 470 = 28 + 557 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 557 = 28 + 529 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 529 = 28 + 501 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 501 = 28 + 473 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 473 = 28 + 445 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 445 = 28 + 417 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 417 = 28 + 389 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 389 = 28 + 361 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 361 = 28 + 333 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 333 = 28 + 305 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 305 = 28 + 277 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  rw [show 277 = 28 + 249 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_11]
  rw [show 249 = 28 + 221 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_12]
  rw [show 221 = 28 + 193 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_13]
  rw [show 193 = 28 + 165 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_14]
  rw [show 165 = 28 + 137 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_15]
  rw [show 137 = 28 + 109 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_16]
  rw [show 109 = 28 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_17]
  rw [show 81 = 28 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_18]
  rw [show 53 = 28 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_19]
  exact hPK_o8_20
private theorem row_o8_ok : rowCheck cell11.lo cell11.hi 1 (cell11.ones 8) = true := by
  change rowCheck 2186 2340 1 ⟨261, 355, 115, 115, 53, 8, 80346⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1377, 1428, 1479, 1530, 1581, 1632, 1683, 1733, 1782, 1830, 1877, 1923, 1968, 2012, 2055, 2097, 2138, 2178, 2217, 2255, 2292, 2328, 2363, 2397, 2430, 2462, 2493, 2523, 2552, 2580, 2607, 2633, 2658, 2682, 2705, 2727, 2748, 2768, 2787, 2805, 2822, 2838, 2853, 2867, 2880, 2892, 2903, 2913, 2922, 2930, 2937, 2943, 2948, 2952, 2955, 2957]
private def rIL_o9 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138, 1172, 1207, 1242, 1278, 1314, 1351, 1388, 1426, 1464, 1503, 1542, 1582, 1622, 1663, 1704, 1746, 1788, 1831, 1874, 1918, 1962, 2007, 2052, 2098, 2144, 2191, 2238, 2286, 2334, 2383, 2432, 2482, 2532, 2583, 2634, 2686, 2738, 2791, 2844, 2898, 2952]
private theorem hMF_o9 : cFastB 107 107 50 437 107 107 = 2958 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 2958 = 54 := by decide +kernel
private theorem hML_o9 : buildCMid 107 107 50 437 (nmin (330 + 1) 107) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 3 2958 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 330 107 107 50 = (820845, 156662089, 56833703) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 243 107 107 50 50 281 0 = 357780 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 243 107 107 50 50 231 357780 = 2730144 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 243 107 107 50 50 181 2730144 = 9367317 := by decide +kernel
private theorem hTR_o9_3 : triRankChunk 243 107 107 50 50 131 9367317 = 22373307 := by decide +kernel
private theorem hTR_o9_4 : triRankChunk 243 107 107 50 50 81 22373307 = 42199320 := by decide +kernel
private theorem hTR_o9_5 : triRankChunk 243 107 107 50 50 31 42199320 = 56578505 := by decide +kernel
private theorem hTR_o9_6 : triRankChunk 243 107 107 50 31 0 56578505 = 57781553 := by decide +kernel
private theorem hTR_o9 : triRankFastB 243 330 107 107 50 = 57781553 := by
  apply triRankFastB_of_chunk
  rw [show 330 + 1 = 50 + 281 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 281 = 50 + 231 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  rw [show 231 = 50 + 181 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_2]
  rw [show 181 = 50 + 131 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_3]
  rw [show 131 = 50 + 81 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_4]
  rw [show 81 = 50 + 31 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_5]
  exact hTR_o9_6
private theorem hPK_o9_0 : pluckerChunk 330 107 107 50 437 3 54 cML_o9 rIL_o9 2958 28 516 0 0 = (672430, 4027346) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 330 107 107 50 437 3 54 cML_o9 rIL_o9 2958 28 488 672430 4027346 = (4783985, 39920906) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 330 107 107 50 437 3 54 cML_o9 rIL_o9 2958 28 460 4783985 39920906 = (15064945, 161660893) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 330 107 107 50 437 3 54 cML_o9 rIL_o9 2958 28 432 15064945 161660893 = (33521600, 442714509) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 330 107 107 50 437 3 54 cML_o9 rIL_o9 2958 28 404 33521600 442714509 = (54473608, 962901047) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 330 107 107 50 437 3 54 cML_o9 rIL_o9 2958 28 376 54473608 962901047 = (73918686, 1791099759) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 330 107 107 50 437 3 54 cML_o9 rIL_o9 2958 28 348 73918686 1791099759 = (91358906, 2948931663) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 330 107 107 50 437 3 54 cML_o9 rIL_o9 2958 28 320 91358906 2948931663 = (106527613, 4368968912) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 330 107 107 50 437 3 54 cML_o9 rIL_o9 2958 28 292 106527613 4368968912 = (119377597, 5929945714) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 330 107 107 50 437 3 54 cML_o9 rIL_o9 2958 28 264 119377597 5929945714 = (129908509, 7502045124) := by decide +kernel
private theorem hPK_o9_10 : pluckerChunk 330 107 107 50 437 3 54 cML_o9 rIL_o9 2958 28 236 129908509 7502045124 = (138120349, 8955399110) := by decide +kernel
private theorem hPK_o9_11 : pluckerChunk 330 107 107 50 437 3 54 cML_o9 rIL_o9 2958 28 208 138120349 8955399110 = (144013492, 10160222140) := by decide +kernel
private theorem hPK_o9_12 : pluckerChunk 330 107 107 50 437 3 54 cML_o9 rIL_o9 2958 28 180 144013492 10160222140 = (147651588, 11002376082) := by decide +kernel
private theorem hPK_o9_13 : pluckerChunk 330 107 107 50 437 3 54 cML_o9 rIL_o9 2958 28 152 147651588 11002376082 = (149361436, 11444233957) := by decide +kernel
private theorem hPK_o9_14 : pluckerChunk 330 107 107 50 437 3 54 cML_o9 rIL_o9 2958 28 124 149361436 11444233957 = (149779644, 11563858983) := by decide +kernel
private theorem hPK_o9_15 : pluckerChunk 330 107 107 50 437 3 54 cML_o9 rIL_o9 2958 28 96 149779644 11563858983 = (149786314, 11565961311) := by decide +kernel
private theorem hPK_o9_16 : pluckerChunk 330 107 107 50 437 3 54 cML_o9 rIL_o9 2958 28 68 149786314 11565961311 = (149786314, 11565961311) := by decide +kernel
private theorem hPK_o9_17 : pluckerChunk 330 107 107 50 437 3 54 cML_o9 rIL_o9 2958 28 40 149786314 11565961311 = (149786314, 11565961311) := by decide +kernel
private theorem hPK_o9_18 : pluckerChunk 330 107 107 50 437 3 54 cML_o9 rIL_o9 2958 28 12 149786314 11565961311 = (149786314, 11565961311) := by decide +kernel
private theorem hPK_o9_19 : pluckerChunk 330 107 107 50 437 3 54 cML_o9 rIL_o9 2958 12 0 149786314 11565961311 = (149786314, 11565961311) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 330 107 107 50 437 3 = (149786314, 11565961311) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 107 + 437 = 28 + 516 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 516 = 28 + 488 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 488 = 28 + 460 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 460 = 28 + 432 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 432 = 28 + 404 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 404 = 28 + 376 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 376 = 28 + 348 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 348 = 28 + 320 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  rw [show 320 = 28 + 292 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_8]
  rw [show 292 = 28 + 264 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_9]
  rw [show 264 = 28 + 236 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_10]
  rw [show 236 = 28 + 208 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_11]
  rw [show 208 = 28 + 180 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_12]
  rw [show 180 = 28 + 152 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_13]
  rw [show 152 = 28 + 124 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_14]
  rw [show 124 = 28 + 96 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_15]
  rw [show 96 = 28 + 68 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_16]
  rw [show 68 = 28 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_17]
  rw [show 40 = 28 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_18]
  exact hPK_o9_19
private theorem row_o9_ok : rowCheck cell11.lo cell11.hi 1 (cell11.ones 9) = true := by
  change rowCheck 2186 2340 1 ⟨243, 330, 107, 107, 50, 3, 1565⟩ = true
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
private theorem row_h0_ok : rowCheck cell11.lo cell11.hi 2 (cell11.h0) = true := by
  change rowCheck 2186 2340 2 ⟨64, 86, 30, 29, 13, 1, 79⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

theorem window11_ok : windowCheck cell11 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h0_ok

private def cML_z0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 601, 627, 652, 676, 699, 721, 742, 762, 781, 799, 816, 832, 847, 861, 874, 886, 897, 907, 916, 924, 931, 937, 942, 946, 949, 951]
private def rIL_z0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948]
private theorem hMF_z0 : cFastB 60 60 27 249 60 60 = 952 := by decide +kernel
private theorem hsB_z0 : Nat.sqrt 952 = 30 := by decide +kernel
private theorem hML_z0 : buildCMid 60 60 27 249 (nmin (189 + 1) 60) 0 = cML_z0 := by decide +kernel
private theorem hRL_z0 : buildRInf 8 952 200 1 = rIL_z0 := by decide +kernel
private theorem hPK_z0_0 : pluckerChunk 189 60 60 27 249 8 30 cML_z0 rIL_z0 952 40 269 0 0 = (972601, 11684251) := by decide +kernel
private theorem hPK_z0_1 : pluckerChunk 189 60 60 27 249 8 30 cML_z0 rIL_z0 952 40 229 972601 11684251 = (5610058, 99640850) := by decide +kernel
private theorem hPK_z0_2 : pluckerChunk 189 60 60 27 249 8 30 cML_z0 rIL_z0 952 40 189 5610058 99640850 = (9822026, 303016662) := by decide +kernel
private theorem hPK_z0_3 : pluckerChunk 189 60 60 27 249 8 30 cML_z0 rIL_z0 952 40 149 9822026 303016662 = (12515626, 538584182) := by decide +kernel
private theorem hPK_z0_4 : pluckerChunk 189 60 60 27 249 8 30 cML_z0 rIL_z0 952 40 109 12515626 538584182 = (13693676, 686113218) := by decide +kernel
private theorem hPK_z0_5 : pluckerChunk 189 60 60 27 249 8 30 cML_z0 rIL_z0 952 40 69 13693676 686113218 = (13812596, 704899453) := by decide +kernel
private theorem hPK_z0_6 : pluckerChunk 189 60 60 27 249 8 30 cML_z0 rIL_z0 952 40 29 13812596 704899453 = (13812596, 704899453) := by decide +kernel
private theorem hPK_z0_7 : pluckerChunk 189 60 60 27 249 8 30 cML_z0 rIL_z0 952 29 0 13812596 704899453 = (13812596, 704899453) := by decide +kernel
private theorem hPK_z0 : pluckerUGFast 189 60 60 27 249 8 = (13812596, 704899453) := by
  apply pluckerUGFast_of_chunk hMF_z0 hsB_z0 hML_z0 hRL_z0
  rw [show 60 + 249 = 40 + 269 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_0]
  rw [show 269 = 40 + 229 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_1]
  rw [show 229 = 40 + 189 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_2]
  rw [show 189 = 40 + 149 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_3]
  rw [show 149 = 40 + 109 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_4]
  rw [show 109 = 40 + 69 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_5]
  rw [show 69 = 40 + 29 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_6]
  exact hPK_z0_7
private def cML_v0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 601, 627, 652, 676, 699, 721, 742, 762, 781, 799, 816, 832, 847, 861, 874, 886, 897, 907, 916, 924, 931, 937, 942, 946, 949, 951]
private def rIL_v0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919]
private theorem hMF_v0 : cFastB 60 60 27 249 60 60 = 952 := by decide +kernel
private theorem hsB_v0 : Nat.sqrt 952 = 30 := by decide +kernel
private theorem hML_v0 : buildCMid 60 60 27 249 (nmin (189 + 1) 60) 0 = cML_v0 := by decide +kernel
private theorem hRL_v0 : buildRInf 51 952 200 1 = rIL_v0 := by decide +kernel
private theorem hTS_v0 : triStatsFast 189 60 60 27 = (152320, 16602166, 5887532) := by decide +kernel
private theorem hTR_v0_0 : triRankChunk 139 60 60 27 80 110 0 = 779068 := by decide +kernel
private theorem hTR_v0_1 : triRankChunk 139 60 60 27 80 30 779068 = 5583340 := by decide +kernel
private theorem hTR_v0_2 : triRankChunk 139 60 60 27 30 0 5583340 = 6164459 := by decide +kernel
private theorem hTR_v0 : triRankFastB 139 189 60 60 27 = 6164459 := by
  apply triRankFastB_of_chunk
  rw [show 189 + 1 = 80 + 110 by decide, triRankChunk_add, Nat.zero_add, hTR_v0_0]
  rw [show 110 = 80 + 30 by decide, triRankChunk_add, Nat.zero_add, hTR_v0_1]
  exact hTR_v0_2
private theorem hPK_v0_0 : pluckerChunk 189 60 60 27 249 51 30 cML_v0 rIL_v0 952 40 269 0 0 = (716751, 39441267) := by decide +kernel
private theorem hPK_v0_1 : pluckerChunk 189 60 60 27 249 51 30 cML_v0 rIL_v0 952 40 229 716751 39441267 = (3902285, 241782023) := by decide +kernel
private theorem hPK_v0_2 : pluckerChunk 189 60 60 27 249 51 30 cML_v0 rIL_v0 952 40 189 3902285 241782023 = (6253685, 469460663) := by decide +kernel
private theorem hPK_v0_3 : pluckerChunk 189 60 60 27 249 51 30 cML_v0 rIL_v0 952 40 149 6253685 469460663 = (7096526, 582738639) := by decide +kernel
private theorem hPK_v0_4 : pluckerChunk 189 60 60 27 249 51 30 cML_v0 rIL_v0 952 40 109 7096526 582738639 = (7116875, 586182340) := by decide +kernel
private theorem hPK_v0_5 : pluckerChunk 189 60 60 27 249 51 30 cML_v0 rIL_v0 952 40 69 7116875 586182340 = (7116875, 586182340) := by decide +kernel
private theorem hPK_v0_6 : pluckerChunk 189 60 60 27 249 51 30 cML_v0 rIL_v0 952 40 29 7116875 586182340 = (7116875, 586182340) := by decide +kernel
private theorem hPK_v0_7 : pluckerChunk 189 60 60 27 249 51 30 cML_v0 rIL_v0 952 29 0 7116875 586182340 = (7116875, 586182340) := by decide +kernel
private theorem hPK_v0 : pluckerUGFast 189 60 60 27 249 51 = (7116875, 586182340) := by
  apply pluckerUGFast_of_chunk hMF_v0 hsB_v0 hML_v0 hRL_v0
  rw [show 60 + 249 = 40 + 269 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_0]
  rw [show 269 = 40 + 229 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_1]
  rw [show 229 = 40 + 189 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_2]
  rw [show 189 = 40 + 149 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_3]
  rw [show 149 = 40 + 109 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_4]
  rw [show 109 = 40 + 69 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_5]
  rw [show 69 = 40 + 29 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_6]
  exact hPK_v0_7

theorem proof11stage0 :
    skewCheck cell11.lo cell11.hi 25000 8 ⟨139, 189, 60, 60, 27, 51, 155⟩ = true := by
  change skewCheck 2186 2340 25000 8 ⟨139, 189, 60, 60, 27, 51, 155⟩ = true
  exact skewCheck_of_vals hTS_v0 hTR_v0 hPK_z0 hPK_v0 (by decide +kernel)

private def cML_z1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 545, 571, 596, 620, 643, 665, 686, 706, 725, 743, 760, 776, 791, 805, 818, 830, 841, 851, 860, 868, 875, 881, 886, 890, 893, 895]
private def rIL_z1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442, 468, 495, 522, 550, 578, 607, 636, 666, 696, 727, 758, 790, 822, 855, 888]
private theorem hMF_z1 : cFastB 58 58 27 240 58 58 = 896 := by decide +kernel
private theorem hsB_z1 : Nat.sqrt 896 = 29 := by decide +kernel
private theorem hML_z1 : buildCMid 58 58 27 240 (nmin (182 + 1) 58) 0 = cML_z1 := by decide +kernel
private theorem hRL_z1 : buildRInf 12 896 200 1 = rIL_z1 := by decide +kernel
private theorem hPK_z1_0 : pluckerChunk 182 58 58 27 240 12 29 cML_z1 rIL_z1 896 40 258 0 0 = (907151, 14529226) := by decide +kernel
private theorem hPK_z1_1 : pluckerChunk 182 58 58 27 240 12 29 cML_z1 rIL_z1 896 40 218 907151 14529226 = (5013494, 113961070) := by decide +kernel
private theorem hPK_z1_2 : pluckerChunk 182 58 58 27 240 12 29 cML_z1 rIL_z1 896 40 178 5013494 113961070 = (8457366, 309328724) := by decide +kernel
private theorem hPK_z1_3 : pluckerChunk 182 58 58 27 240 12 29 cML_z1 rIL_z1 896 40 138 8457366 309328724 = (10467806, 502086244) := by decide +kernel
private theorem hPK_z1_4 : pluckerChunk 182 58 58 27 240 12 29 cML_z1 rIL_z1 896 40 98 10467806 502086244 = (11091395, 584568240) := by decide +kernel
private theorem hPK_z1_5 : pluckerChunk 182 58 58 27 240 12 29 cML_z1 rIL_z1 896 40 58 11091395 584568240 = (11101162, 586189577) := by decide +kernel
private theorem hPK_z1_6 : pluckerChunk 182 58 58 27 240 12 29 cML_z1 rIL_z1 896 40 18 11101162 586189577 = (11101162, 586189577) := by decide +kernel
private theorem hPK_z1_7 : pluckerChunk 182 58 58 27 240 12 29 cML_z1 rIL_z1 896 18 0 11101162 586189577 = (11101162, 586189577) := by decide +kernel
private theorem hPK_z1 : pluckerUGFast 182 58 58 27 240 12 = (11101162, 586189577) := by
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
private theorem hRL_v1 : buildRInf 38 896 200 1 = rIL_v1 := by decide +kernel
private theorem hTS_v1 : triStatsFast 182 58 58 27 = (137984, 14489888, 5166756) := by decide +kernel
private theorem hTR_v1_0 : triRankChunk 134 58 58 27 80 103 0 = 770563 := by decide +kernel
private theorem hTR_v1_1 : triRankChunk 134 58 58 27 80 23 770563 = 5118651 := by decide +kernel
private theorem hTR_v1_2 : triRankChunk 134 58 58 27 23 0 5118651 = 5388901 := by decide +kernel
private theorem hTR_v1 : triRankFastB 134 182 58 58 27 = 5388901 := by
  apply triRankFastB_of_chunk
  rw [show 182 + 1 = 80 + 103 by decide, triRankChunk_add, Nat.zero_add, hTR_v1_0]
  rw [show 103 = 80 + 23 by decide, triRankChunk_add, Nat.zero_add, hTR_v1_1]
  exact hTR_v1_2
private theorem hPK_v1_0 : pluckerChunk 182 58 58 27 240 38 29 cML_v1 rIL_v1 896 40 258 0 0 = (752451, 31621938) := by decide +kernel
private theorem hPK_v1_1 : pluckerChunk 182 58 58 27 240 38 29 cML_v1 rIL_v1 896 40 218 752451 31621938 = (4006768, 198534336) := by decide +kernel
private theorem hPK_v1_2 : pluckerChunk 182 58 58 27 240 38 29 cML_v1 rIL_v1 896 40 178 4006768 198534336 = (6409488, 404198456) := by decide +kernel
private theorem hPK_v1_3 : pluckerChunk 182 58 58 27 240 38 29 cML_v1 rIL_v1 896 40 138 6409488 404198456 = (7382704, 524508200) := by decide +kernel
private theorem hPK_v1_4 : pluckerChunk 182 58 58 27 240 38 29 cML_v1 rIL_v1 896 40 98 7382704 524508200 = (7430521, 532032355) := by decide +kernel
private theorem hPK_v1_5 : pluckerChunk 182 58 58 27 240 38 29 cML_v1 rIL_v1 896 40 58 7430521 532032355 = (7430521, 532032355) := by decide +kernel
private theorem hPK_v1_6 : pluckerChunk 182 58 58 27 240 38 29 cML_v1 rIL_v1 896 40 18 7430521 532032355 = (7430521, 532032355) := by decide +kernel
private theorem hPK_v1_7 : pluckerChunk 182 58 58 27 240 38 29 cML_v1 rIL_v1 896 18 0 7430521 532032355 = (7430521, 532032355) := by decide +kernel
private theorem hPK_v1 : pluckerUGFast 182 58 58 27 240 38 = (7430521, 532032355) := by
  apply pluckerUGFast_of_chunk hMF_v1 hsB_v1 hML_v1 hRL_v1
  rw [show 58 + 240 = 40 + 258 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_0]
  rw [show 258 = 40 + 218 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_1]
  rw [show 218 = 40 + 178 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_2]
  rw [show 178 = 40 + 138 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_3]
  rw [show 138 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_4]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_5]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_6]
  exact hPK_v1_7

theorem proof11stage1 :
    skewCheck cell11.lo cell11.hi 25000 12 ⟨134, 182, 58, 58, 27, 38, 155⟩ = true := by
  change skewCheck 2186 2340 25000 12 ⟨134, 182, 58, 58, 27, 38, 155⟩ = true
  exact skewCheck_of_vals hTS_v1 hTR_v1 hPK_z1 hPK_v1 (by decide +kernel)

private def cML_z2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 467, 489, 510, 530, 549, 567, 584, 600, 615, 629, 642, 654, 665, 675, 684, 692, 699, 705, 710, 714, 717, 719]
private def rIL_z2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511, 543, 576, 609, 643, 677, 712]
private theorem hMF_z2 : cFastB 52 52 23 220 52 52 = 720 := by decide +kernel
private theorem hsB_z2 : Nat.sqrt 720 = 26 := by decide +kernel
private theorem hML_z2 : buildCMid 52 52 23 220 (nmin (168 + 1) 52) 0 = cML_z2 := by decide +kernel
private theorem hRL_z2 : buildRInf 18 720 200 1 = rIL_z2 := by decide +kernel
private theorem hPK_z2_0 : pluckerChunk 168 52 52 23 220 18 26 cML_z2 rIL_z2 720 40 232 0 0 = (788151, 17357352) := by decide +kernel
private theorem hPK_z2_1 : pluckerChunk 168 52 52 23 220 18 26 cML_z2 rIL_z2 720 40 192 788151 17357352 = (3737372, 116875416) := by decide +kernel
private theorem hPK_z2_2 : pluckerChunk 168 52 52 23 220 18 26 cML_z2 rIL_z2 720 40 152 3737372 116875416 = (5788532, 261136656) := by decide +kernel
private theorem hPK_z2_3 : pluckerChunk 168 52 52 23 220 18 26 cML_z2 rIL_z2 720 40 112 5788532 261136656 = (6688317, 358748628) := by decide +kernel
private theorem hPK_z2_4 : pluckerChunk 168 52 52 23 220 18 26 cML_z2 rIL_z2 720 40 72 6688317 358748628 = (6755369, 368219780) := by decide +kernel
private theorem hPK_z2_5 : pluckerChunk 168 52 52 23 220 18 26 cML_z2 rIL_z2 720 40 32 6755369 368219780 = (6755369, 368219780) := by decide +kernel
private theorem hPK_z2_6 : pluckerChunk 168 52 52 23 220 18 26 cML_z2 rIL_z2 720 32 0 6755369 368219780 = (6755369, 368219780) := by decide +kernel
private theorem hPK_z2 : pluckerUGFast 168 52 52 23 220 18 = (6755369, 368219780) := by
  apply pluckerUGFast_of_chunk hMF_z2 hsB_z2 hML_z2 hRL_z2
  rw [show 52 + 220 = 40 + 232 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_0]
  rw [show 232 = 40 + 192 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_1]
  rw [show 192 = 40 + 152 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_2]
  rw [show 152 = 40 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_3]
  rw [show 112 = 40 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_4]
  rw [show 72 = 40 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_5]
  exact hPK_z2_6
private def cML_v2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 467, 489, 510, 530, 549, 567, 584, 600, 615, 629, 642, 654, 665, 675, 684, 692, 699, 705, 710, 714, 717, 719]
private def rIL_v2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 431, 466, 501, 537, 573, 610, 647, 685]
private theorem hMF_v2 : cFastB 52 52 23 220 52 52 = 720 := by decide +kernel
private theorem hsB_v2 : Nat.sqrt 720 = 26 := by decide +kernel
private theorem hML_v2 : buildCMid 52 52 23 220 (nmin (168 + 1) 52) 0 = cML_v2 := by decide +kernel
private theorem hRL_v2 : buildRInf 22 720 200 1 = rIL_v2 := by decide +kernel
private theorem hTS_v2 : triStatsFast 168 52 52 23 = (102960, 9942900, 3443660) := by decide +kernel
private theorem hTR_v2_0 : triRankChunk 123 52 52 23 80 89 0 = 644640 := by decide +kernel
private theorem hTR_v2_1 : triRankChunk 123 52 52 23 80 9 644640 = 3665289 := by decide +kernel
private theorem hTR_v2_2 : triRankChunk 123 52 52 23 9 0 3665289 = 3684594 := by decide +kernel
private theorem hTR_v2 : triRankFastB 123 168 52 52 23 = 3684594 := by
  apply triRankFastB_of_chunk
  rw [show 168 + 1 = 80 + 89 by decide, triRankChunk_add, Nat.zero_add, hTR_v2_0]
  rw [show 89 = 80 + 9 by decide, triRankChunk_add, Nat.zero_add, hTR_v2_1]
  exact hTR_v2_2
private theorem hPK_v2_0 : pluckerChunk 168 52 52 23 220 22 26 cML_v2 rIL_v2 720 40 232 0 0 = (764351, 19891800) := by decide +kernel
private theorem hPK_v2_1 : pluckerChunk 168 52 52 23 220 22 26 cML_v2 rIL_v2 720 40 192 764351 19891800 = (3598893, 127502360) := by decide +kernel
private theorem hPK_v2_2 : pluckerChunk 168 52 52 23 220 22 26 cML_v2 rIL_v2 720 40 152 3598893 127502360 = (5523053, 271221000) := by decide +kernel
private theorem hPK_v2_3 : pluckerChunk 168 52 52 23 220 22 26 cML_v2 rIL_v2 720 40 112 5523053 271221000 = (6297614, 358354420) := by decide +kernel
private theorem hPK_v2_4 : pluckerChunk 168 52 52 23 220 22 26 cML_v2 rIL_v2 720 40 72 6297614 358354420 = (6332051, 363365538) := by decide +kernel
private theorem hPK_v2_5 : pluckerChunk 168 52 52 23 220 22 26 cML_v2 rIL_v2 720 40 32 6332051 363365538 = (6332051, 363365538) := by decide +kernel
private theorem hPK_v2_6 : pluckerChunk 168 52 52 23 220 22 26 cML_v2 rIL_v2 720 32 0 6332051 363365538 = (6332051, 363365538) := by decide +kernel
private theorem hPK_v2 : pluckerUGFast 168 52 52 23 220 22 = (6332051, 363365538) := by
  apply pluckerUGFast_of_chunk hMF_v2 hsB_v2 hML_v2 hRL_v2
  rw [show 52 + 220 = 40 + 232 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_0]
  rw [show 232 = 40 + 192 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_1]
  rw [show 192 = 40 + 152 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_2]
  rw [show 152 = 40 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_3]
  rw [show 112 = 40 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_4]
  rw [show 72 = 40 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_5]
  exact hPK_v2_6

theorem proof11stage2 :
    skewCheck cell11.lo cell11.hi 25000 18 ⟨123, 168, 52, 52, 23, 22, 152⟩ = true := by
  change skewCheck 2186 2340 25000 18 ⟨123, 168, 52, 52, 23, 22, 152⟩ = true
  exact skewCheck_of_vals hTS_v2 hTR_v2 hPK_z2 hPK_v2 (by decide +kernel)

private def cML_z3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 378, 399, 420, 441, 461, 480, 498, 515, 531, 546, 560, 573, 585, 596, 606, 615, 623, 630, 636, 641, 645, 648, 650]
private def rIL_z3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 362, 394, 426, 459, 492, 526, 560, 595, 630]
private theorem hMF_z3 : cFastB 50 50 20 215 50 50 = 651 := by decide +kernel
private theorem hsB_z3 : Nat.sqrt 651 = 25 := by decide +kernel
private theorem hML_z3 : buildCMid 50 50 20 215 (nmin (165 + 1) 50) 0 = cML_z3 := by decide +kernel
private theorem hRL_z3 : buildRInf 20 651 200 1 = rIL_z3 := by decide +kernel
private theorem hPK_z3_0 : pluckerChunk 165 50 50 20 215 20 25 cML_z3 rIL_z3 651 40 225 0 0 = (758401, 18220459) := by decide +kernel
private theorem hPK_z3_1 : pluckerChunk 165 50 50 20 215 20 25 cML_z3 rIL_z3 651 40 185 758401 18220459 = (3338715, 114085754) := by decide +kernel
private theorem hPK_z3_2 : pluckerChunk 165 50 50 20 215 20 25 cML_z3 rIL_z3 651 40 145 3338715 114085754 = (5027535, 240052434) := by decide +kernel
private theorem hPK_z3_3 : pluckerChunk 165 50 50 20 215 20 25 cML_z3 rIL_z3 651 40 105 5027535 240052434 = (5677919, 312988896) := by decide +kernel
private theorem hPK_z3_4 : pluckerChunk 165 50 50 20 215 20 25 cML_z3 rIL_z3 651 40 65 5677919 312988896 = (5699220, 316082641) := by decide +kernel
private theorem hPK_z3_5 : pluckerChunk 165 50 50 20 215 20 25 cML_z3 rIL_z3 651 40 25 5699220 316082641 = (5699220, 316082641) := by decide +kernel
private theorem hPK_z3_6 : pluckerChunk 165 50 50 20 215 20 25 cML_z3 rIL_z3 651 25 0 5699220 316082641 = (5699220, 316082641) := by decide +kernel
private theorem hPK_z3 : pluckerUGFast 165 50 50 20 215 20 = (5699220, 316082641) := by
  apply pluckerUGFast_of_chunk hMF_z3 hsB_z3 hML_z3 hRL_z3
  rw [show 50 + 215 = 40 + 225 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_0]
  rw [show 225 = 40 + 185 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_1]
  rw [show 185 = 40 + 145 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_2]
  rw [show 145 = 40 + 105 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_3]
  rw [show 105 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_4]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_5]
  exact hPK_z3_6
private def cML_v3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 378, 399, 420, 441, 461, 480, 498, 515, 531, 546, 560, 573, 585, 596, 606, 615, 623, 630, 636, 641, 645, 648, 650]
private def rIL_v3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441, 471, 502, 533, 565, 597, 630]
private theorem hMF_v3 : cFastB 50 50 20 215 50 50 = 651 := by decide +kernel
private theorem hsB_v3 : Nat.sqrt 651 = 25 := by decide +kernel
private theorem hML_v3 : buildCMid 50 50 20 215 (nmin (165 + 1) 50) 0 = cML_v3 := by decide +kernel
private theorem hRL_v3 : buildRInf 17 651 200 1 = rIL_v3 := by decide +kernel
private theorem hTS_v3 : triStatsFast 165 50 50 20 = (91791, 8682170, 2919595) := by decide +kernel
private theorem hTR_v3_0 : triRankChunk 121 50 50 20 80 86 0 = 592556 := by decide +kernel
private theorem hTR_v3_1 : triRankChunk 121 50 50 20 80 6 592556 = 3245896 := by decide +kernel
private theorem hTR_v3_2 : triRankChunk 121 50 50 20 6 0 3245896 = 3252462 := by decide +kernel
private theorem hTR_v3 : triRankFastB 121 165 50 50 20 = 3252462 := by
  apply triRankFastB_of_chunk
  rw [show 165 + 1 = 80 + 86 by decide, triRankChunk_add, Nat.zero_add, hTR_v3_0]
  rw [show 86 = 80 + 6 by decide, triRankChunk_add, Nat.zero_add, hTR_v3_1]
  exact hTR_v3_2
private theorem hPK_v3_0 : pluckerChunk 165 50 50 20 215 17 25 cML_v3 rIL_v3 651 40 225 0 0 = (776251, 16319623) := by decide +kernel
private theorem hPK_v3_1 : pluckerChunk 165 50 50 20 215 17 25 cML_v3 rIL_v3 651 40 185 776251 16319623 = (3436779, 106671824) := by decide +kernel
private theorem hPK_v3_2 : pluckerChunk 165 50 50 20 215 17 25 cML_v3 rIL_v3 651 40 145 3436779 106671824 = (5212519, 233268144) := by decide +kernel
private theorem hPK_v3_3 : pluckerChunk 165 50 50 20 215 17 25 cML_v3 rIL_v3 651 40 105 5212519 233268144 = (5947955, 313550702) := by decide +kernel
private theorem hPK_v3_4 : pluckerChunk 165 50 50 20 215 17 25 cML_v3 rIL_v3 651 40 65 5947955 313550702 = (5986845, 319067208) := by decide +kernel
private theorem hPK_v3_5 : pluckerChunk 165 50 50 20 215 17 25 cML_v3 rIL_v3 651 40 25 5986845 319067208 = (5986845, 319067208) := by decide +kernel
private theorem hPK_v3_6 : pluckerChunk 165 50 50 20 215 17 25 cML_v3 rIL_v3 651 25 0 5986845 319067208 = (5986845, 319067208) := by decide +kernel
private theorem hPK_v3 : pluckerUGFast 165 50 50 20 215 17 = (5986845, 319067208) := by
  apply pluckerUGFast_of_chunk hMF_v3 hsB_v3 hML_v3 hRL_v3
  rw [show 50 + 215 = 40 + 225 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_0]
  rw [show 225 = 40 + 185 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_1]
  rw [show 185 = 40 + 145 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_2]
  rw [show 145 = 40 + 105 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_3]
  rw [show 105 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_4]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_5]
  exact hPK_v3_6

theorem proof11stage3 :
    skewCheck cell11.lo cell11.hi 25000 20 ⟨121, 165, 50, 50, 20, 17, 152⟩ = true := by
  change skewCheck 2186 2340 25000 20 ⟨121, 165, 50, 50, 20, 17, 152⟩ = true
  exact skewCheck_of_vals hTS_v3 hTR_v3 hPK_z3 hPK_v3 (by decide +kernel)

private def cML_z4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 389, 407, 424, 440, 455, 469, 482, 494, 505, 515, 524, 532, 539, 545, 550, 554, 557, 559]
private def rIL_z4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454, 486, 519, 552]
private theorem hMF_z4 : cFastB 46 46 19 198 46 46 = 560 := by decide +kernel
private theorem hsB_z4 : Nat.sqrt 560 = 23 := by decide +kernel
private theorem hML_z4 : buildCMid 46 46 19 198 (nmin (152 + 1) 46) 0 = cML_z4 := by decide +kernel
private theorem hRL_z4 : buildRInf 19 560 200 1 = rIL_z4 := by decide +kernel
private theorem hPK_z4_0 : pluckerChunk 152 46 46 19 198 19 23 cML_z4 rIL_z4 560 40 204 0 0 = (687001, 15821790) := by decide +kernel
private theorem hPK_z4_1 : pluckerChunk 152 46 46 19 198 19 23 cML_z4 rIL_z4 560 40 164 687001 15821790 = (2684469, 92361122) := by decide +kernel
private theorem hPK_z4_2 : pluckerChunk 152 46 46 19 198 19 23 cML_z4 rIL_z4 560 40 124 2684469 92361122 = (3835309, 180467202) := by decide +kernel
private theorem hPK_z4_3 : pluckerChunk 152 46 46 19 198 19 23 cML_z4 rIL_z4 560 40 84 3835309 180467202 = (4123238, 212583066) := by decide +kernel
private theorem hPK_z4_4 : pluckerChunk 152 46 46 19 198 19 23 cML_z4 rIL_z4 560 40 44 4123238 212583066 = (4123246, 212584271) := by decide +kernel
private theorem hPK_z4_5 : pluckerChunk 152 46 46 19 198 19 23 cML_z4 rIL_z4 560 40 4 4123246 212584271 = (4123246, 212584271) := by decide +kernel
private theorem hPK_z4_6 : pluckerChunk 152 46 46 19 198 19 23 cML_z4 rIL_z4 560 4 0 4123246 212584271 = (4123246, 212584271) := by decide +kernel
private theorem hPK_z4 : pluckerUGFast 152 46 46 19 198 19 = (4123246, 212584271) := by
  apply pluckerUGFast_of_chunk hMF_z4 hsB_z4 hML_z4 hRL_z4
  rw [show 46 + 198 = 40 + 204 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_0]
  rw [show 204 = 40 + 164 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_1]
  rw [show 164 = 40 + 124 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_2]
  rw [show 124 = 40 + 84 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_3]
  rw [show 84 = 40 + 44 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_4]
  rw [show 44 = 40 + 4 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_5]
  exact hPK_z4_6
private def cML_v4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 389, 407, 424, 440, 455, 469, 482, 494, 505, 515, 524, 532, 539, 545, 550, 554, 557, 559]
private def rIL_v4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510, 540]
private theorem hMF_v4 : cFastB 46 46 19 198 46 46 = 560 := by decide +kernel
private theorem hsB_v4 : Nat.sqrt 560 = 23 := by decide +kernel
private theorem hML_v4 : buildCMid 46 46 19 198 (nmin (152 + 1) 46) 0 = cML_v4 := by decide +kernel
private theorem hRL_v4 : buildRInf 15 560 200 1 = rIL_v4 := by decide +kernel
private theorem hTS_v4 : triStatsFast 152 46 46 19 = (72800, 6342420, 2137940) := by decide +kernel
private theorem hTR_v4_0 : triRankChunk 111 46 46 19 80 73 0 = 549094 := by decide +kernel
private theorem hTR_v4_1 : triRankChunk 111 46 46 19 73 0 549094 = 2354779 := by decide +kernel
private theorem hTR_v4 : triRankFastB 111 152 46 46 19 = 2354779 := by
  apply triRankFastB_of_chunk
  rw [show 152 + 1 = 80 + 73 by decide, triRankChunk_add, Nat.zero_add, hTR_v4_0]
  exact hTR_v4_1
private theorem hPK_v4_0 : pluckerChunk 152 46 46 19 198 15 23 cML_v4 rIL_v4 560 40 204 0 0 = (710801, 13525342) := by decide +kernel
private theorem hPK_v4_1 : pluckerChunk 152 46 46 19 198 15 23 cML_v4 rIL_v4 560 40 164 710801 13525342 = (2803961, 84736844) := by decide +kernel
private theorem hPK_v4_2 : pluckerChunk 152 46 46 19 198 15 23 cML_v4 rIL_v4 560 40 124 2803961 84736844 = (4054961, 175054444) := by decide +kernel
private theorem hPK_v4_3 : pluckerChunk 152 46 46 19 198 15 23 cML_v4 rIL_v4 560 40 84 4054961 175054444 = (4427325, 215307976) := by decide +kernel
private theorem hPK_v4_4 : pluckerChunk 152 46 46 19 198 15 23 cML_v4 rIL_v4 560 40 44 4427325 215307976 = (4428771, 215514206) := by decide +kernel
private theorem hPK_v4_5 : pluckerChunk 152 46 46 19 198 15 23 cML_v4 rIL_v4 560 40 4 4428771 215514206 = (4428771, 215514206) := by decide +kernel
private theorem hPK_v4_6 : pluckerChunk 152 46 46 19 198 15 23 cML_v4 rIL_v4 560 4 0 4428771 215514206 = (4428771, 215514206) := by decide +kernel
private theorem hPK_v4 : pluckerUGFast 152 46 46 19 198 15 = (4428771, 215514206) := by
  apply pluckerUGFast_of_chunk hMF_v4 hsB_v4 hML_v4 hRL_v4
  rw [show 46 + 198 = 40 + 204 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_0]
  rw [show 204 = 40 + 164 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_1]
  rw [show 164 = 40 + 124 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_2]
  rw [show 124 = 40 + 84 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_3]
  rw [show 84 = 40 + 44 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_4]
  rw [show 44 = 40 + 4 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_5]
  exact hPK_v4_6

theorem proof11stage4 :
    skewCheck cell11.lo cell11.hi 25000 19 ⟨111, 152, 46, 46, 19, 15, 153⟩ = true := by
  change skewCheck 2186 2340 25000 19 ⟨111, 152, 46, 46, 19, 15, 153⟩ = true
  exact skewCheck_of_vals hTS_v4 hTR_v4 hPK_z4 hPK_v4 (by decide +kernel)

private def cML_z5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 323, 342, 360, 377, 393, 408, 422, 435, 447, 458, 468, 477, 485, 492, 498, 503, 507, 510, 512]
private def rIL_z5 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511]
private theorem hMF_z5 : cFastB 44 44 18 189 44 44 = 513 := by decide +kernel
private theorem hsB_z5 : Nat.sqrt 513 = 22 := by decide +kernel
private theorem hML_z5 : buildCMid 44 44 18 189 (nmin (145 + 1) 44) 0 = cML_z5 := by decide +kernel
private theorem hRL_z5 : buildRInf 18 513 200 1 = rIL_z5 := by decide +kernel
private theorem hPK_z5_0 : pluckerChunk 145 44 44 18 189 18 22 cML_z5 rIL_z5 513 40 193 0 0 = (650958, 14345949) := by decide +kernel
private theorem hPK_z5_1 : pluckerChunk 145 44 44 18 189 18 22 cML_z5 rIL_z5 513 40 153 650958 14345949 = (2365609, 80474559) := by decide +kernel
private theorem hPK_z5_2 : pluckerChunk 145 44 44 18 189 18 22 cML_z5 rIL_z5 513 40 113 2365609 80474559 = (3280709, 150917339) := by decide +kernel
private theorem hPK_z5_3 : pluckerChunk 145 44 44 18 189 18 22 cML_z5 rIL_z5 513 40 73 3280709 150917339 = (3446195, 169188540) := by decide +kernel
private theorem hPK_z5_4 : pluckerChunk 145 44 44 18 189 18 22 cML_z5 rIL_z5 513 40 33 3446195 169188540 = (3446195, 169188540) := by decide +kernel
private theorem hPK_z5_5 : pluckerChunk 145 44 44 18 189 18 22 cML_z5 rIL_z5 513 33 0 3446195 169188540 = (3446195, 169188540) := by decide +kernel
private theorem hPK_z5 : pluckerUGFast 145 44 44 18 189 18 = (3446195, 169188540) := by
  apply pluckerUGFast_of_chunk hMF_z5 hsB_z5 hML_z5 hRL_z5
  rw [show 44 + 189 = 40 + 193 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_0]
  rw [show 193 = 40 + 153 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_1]
  rw [show 153 = 40 + 113 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_2]
  rw [show 113 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_3]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_4]
  exact hPK_z5_5
private def cML_v5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 323, 342, 360, 377, 393, 408, 422, 435, 447, 458, 468, 477, 485, 492, 498, 503, 507, 510, 512]
private def rIL_v5 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497]
private theorem hMF_v5 : cFastB 44 44 18 189 44 44 = 513 := by decide +kernel
private theorem hsB_v5 : Nat.sqrt 513 = 22 := by decide +kernel
private theorem hML_v5 : buildCMid 44 44 18 189 (nmin (145 + 1) 44) 0 = cML_v5 := by decide +kernel
private theorem hRL_v5 : buildRInf 14 513 200 1 = rIL_v5 := by decide +kernel
private theorem hTS_v5 : triStatsFast 145 44 44 18 = (63612, 5288346, 1784100) := by decide +kernel
private theorem hTR_v5_0 : triRankChunk 106 44 44 18 80 66 0 = 533603 := by decide +kernel
private theorem hTR_v5_1 : triRankChunk 106 44 44 18 66 0 533603 = 1967619 := by decide +kernel
private theorem hTR_v5 : triRankFastB 106 145 44 44 18 = 1967619 := by
  apply triRankFastB_of_chunk
  rw [show 145 + 1 = 80 + 66 by decide, triRankChunk_add, Nat.zero_add, hTR_v5_0]
  exact hTR_v5_1
private theorem hPK_v5_0 : pluckerChunk 145 44 44 18 189 14 22 cML_v5 rIL_v5 513 40 193 0 0 = (674746, 12169773) := by decide +kernel
private theorem hPK_v5_1 : pluckerChunk 145 44 44 18 189 14 22 cML_v5 rIL_v5 513 40 153 674746 12169773 = (2478885, 73927505) := by decide +kernel
private theorem hPK_v5_2 : pluckerChunk 145 44 44 18 189 14 22 cML_v5 rIL_v5 513 40 113 2478885 73927505 = (3486465, 147106885) := by decide +kernel
private theorem hPK_v5_3 : pluckerChunk 145 44 44 18 189 14 22 cML_v5 rIL_v5 513 40 73 3486465 147106885 = (3715630, 171619809) := by decide +kernel
private theorem hPK_v5_4 : pluckerChunk 145 44 44 18 189 14 22 cML_v5 rIL_v5 513 40 33 3715630 171619809 = (3715630, 171619809) := by decide +kernel
private theorem hPK_v5_5 : pluckerChunk 145 44 44 18 189 14 22 cML_v5 rIL_v5 513 33 0 3715630 171619809 = (3715630, 171619809) := by decide +kernel
private theorem hPK_v5 : pluckerUGFast 145 44 44 18 189 14 = (3715630, 171619809) := by
  apply pluckerUGFast_of_chunk hMF_v5 hsB_v5 hML_v5 hRL_v5
  rw [show 44 + 189 = 40 + 193 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_0]
  rw [show 193 = 40 + 153 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_1]
  rw [show 153 = 40 + 113 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_2]
  rw [show 113 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_3]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_4]
  exact hPK_v5_5

theorem proof11stage5 :
    skewCheck cell11.lo cell11.hi 25000 18 ⟨106, 145, 44, 44, 18, 14, 154⟩ = true := by
  change skewCheck 2186 2340 25000 18 ⟨106, 145, 44, 44, 18, 14, 154⟩ = true
  exact skewCheck_of_vals hTS_v5 hTR_v5 hPK_z5 hPK_v5 (by decide +kernel)

end Koala7039
