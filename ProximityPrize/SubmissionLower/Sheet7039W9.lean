import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks
def cell9 : WindowCert :=
  { lo := 1761, hi := 2030
    ones := ![
    ⟨191, 259, 84, 84, 39, 3, 106789⟩,
    ⟨202, 275, 89, 89, 41, 4, 81214⟩,
    ⟨202, 275, 89, 89, 41, 4, 81214⟩,
    ⟨202, 275, 89, 89, 41, 4, 81214⟩,
    ⟨202, 275, 89, 89, 41, 4, 81214⟩,
    ⟨202, 275, 89, 89, 41, 4, 81214⟩,
    ⟨245, 333, 108, 108, 52, 8, 190768⟩,
    ⟨245, 333, 108, 108, 51, 8, 196576⟩,
    ⟨267, 363, 117, 117, 54, 10, 182215⟩,
    ⟨254, 346, 112, 112, 52, 1, 787⟩]
    h0 := ⟨67, 91, 30, 30, 14, 1, 86⟩
    h1 := ⟨67, 91, 30, 30, 14, 1, 86⟩
    mI := 0
    skI := ⟨67, 208, 67, 67, 30, 258, 1⟩
    mT := 0
    skT := ⟨67, 208, 67, 67, 30, 258, 1⟩
    mU := 0
    skU := ⟨67, 208, 67, 67, 30, 258, 1⟩
  }

private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 945, 987, 1029, 1071, 1113, 1155, 1197, 1238, 1278, 1317, 1355, 1392, 1428, 1463, 1497, 1530, 1562, 1593, 1623, 1652, 1680, 1707, 1733, 1758, 1782, 1805, 1827, 1848, 1868, 1887, 1905, 1922, 1938, 1953, 1967, 1980, 1992, 2003, 2013, 2022, 2030, 2037, 2043, 2048, 2052, 2055, 2057]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266, 1302, 1339, 1376, 1414, 1452, 1491, 1530, 1570, 1610, 1651, 1692, 1734, 1776, 1819, 1862, 1906, 1950, 1995, 2040]
private theorem hMF_o4 : cFastB 89 89 41 364 89 89 = 2058 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 2058 = 45 := by decide +kernel
private theorem hML_o4 : buildCMid 89 89 41 364 (nmin (275 + 1) 89) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 2058 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 275 89 89 41 = (476427, 75752236, 27396859) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 202 89 89 41 80 196 0 = 1144090 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 202 89 89 41 80 116 1144090 = 9471156 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 202 89 89 41 80 36 9471156 = 26334231 := by decide +kernel
private theorem hTR_o4_3 : triRankChunk 202 89 89 41 36 0 26334231 = 27816858 := by decide +kernel
private theorem hTR_o4 : triRankFastB 202 275 89 89 41 = 27816858 := by
  apply triRankFastB_of_chunk
  rw [show 275 + 1 = 80 + 196 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 196 = 80 + 116 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  rw [show 116 = 80 + 36 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_2]
  exact hTR_o4_3
private theorem hPK_o4_0 : pluckerChunk 275 89 89 41 364 4 45 cML_o4 rIL_o4 2058 40 413 0 0 = (1508101, 12063357) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 275 89 89 41 364 4 45 cML_o4 rIL_o4 2058 40 373 1508101 12063357 = (10604691, 120994617) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 275 89 89 41 364 4 45 cML_o4 rIL_o4 2058 40 333 10604691 120994617 = (27587965, 477444839) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 275 89 89 41 364 4 45 cML_o4 rIL_o4 2058 40 293 27587965 477444839 = (42597013, 1205318712) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 275 89 89 41 364 4 45 cML_o4 rIL_o4 2058 40 253 42597013 1205318712 = (54427211, 2229569884) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 275 89 89 41 364 4 45 cML_o4 rIL_o4 2058 40 213 54427211 2229569884 = (62964731, 3306236704) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 275 89 89 41 364 4 45 cML_o4 rIL_o4 2058 40 173 62964731 3306236704 = (68209846, 4171984184) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 275 89 89 41 364 4 45 cML_o4 rIL_o4 2058 40 133 68209846 4171984184 = (70358486, 4606959802) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 275 89 89 41 364 4 45 cML_o4 rIL_o4 2058 40 93 70358486 4606959802 = (70616104, 4667986342) := by decide +kernel
private theorem hPK_o4_9 : pluckerChunk 275 89 89 41 364 4 45 cML_o4 rIL_o4 2058 40 53 70616104 4667986342 = (70616104, 4667986342) := by decide +kernel
private theorem hPK_o4_10 : pluckerChunk 275 89 89 41 364 4 45 cML_o4 rIL_o4 2058 40 13 70616104 4667986342 = (70616104, 4667986342) := by decide +kernel
private theorem hPK_o4_11 : pluckerChunk 275 89 89 41 364 4 45 cML_o4 rIL_o4 2058 13 0 70616104 4667986342 = (70616104, 4667986342) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 275 89 89 41 364 4 = (70616104, 4667986342) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 89 + 364 = 40 + 413 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 413 = 40 + 373 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 373 = 40 + 333 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 333 = 40 + 293 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 293 = 40 + 253 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 253 = 40 + 213 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 213 = 40 + 173 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 173 = 40 + 133 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  rw [show 133 = 40 + 93 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_8]
  rw [show 93 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_9]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_10]
  exact hPK_o4_11
private theorem row_o4_ok : rowCheck cell9.lo cell9.hi 1 (cell9.ones 4) = true := by
  change rowCheck 1761 2030 1 ⟨202, 275, 89, 89, 41, 4, 81214⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

private def cML_o0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 860, 900, 940, 980, 1020, 1060, 1099, 1137, 1174, 1210, 1245, 1279, 1312, 1344, 1375, 1405, 1434, 1462, 1489, 1515, 1540, 1564, 1587, 1609, 1630, 1650, 1669, 1687, 1704, 1720, 1735, 1749, 1762, 1774, 1785, 1795, 1804, 1812, 1819, 1825, 1830, 1834, 1837, 1839]
private def rIL_o0 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138, 1172, 1207, 1242, 1278, 1314, 1351, 1388, 1426, 1464, 1503, 1542, 1582, 1622, 1663, 1704, 1746, 1788, 1831]
private theorem hMF_o0 : cFastB 84 84 39 343 84 84 = 1840 := by decide +kernel
private theorem hsB_o0 : Nat.sqrt 1840 = 42 := by decide +kernel
private theorem hML_o0 : buildCMid 84 84 39 343 (nmin (259 + 1) 84) 0 = cML_o0 := by decide +kernel
private theorem hRL_o0 : buildRInf 3 1840 200 1 = rIL_o0 := by decide +kernel
private theorem hTS_o0 : triStatsFast 259 84 84 39 = (401120, 60083820, 21775520) := by decide +kernel
private theorem hTR_o0_0 : triRankChunk 191 84 84 39 80 180 0 = 1124497 := by decide +kernel
private theorem hTR_o0_1 : triRankChunk 191 84 84 39 80 100 1124497 = 9117085 := by decide +kernel
private theorem hTR_o0_2 : triRankChunk 191 84 84 39 80 20 9117085 = 21989390 := by decide +kernel
private theorem hTR_o0_3 : triRankChunk 191 84 84 39 20 0 21989390 = 22261585 := by decide +kernel
private theorem hTR_o0 : triRankFastB 191 259 84 84 39 = 22261585 := by
  apply triRankFastB_of_chunk
  rw [show 259 + 1 = 80 + 180 by decide, triRankChunk_add, Nat.zero_add, hTR_o0_0]
  rw [show 180 = 80 + 100 by decide, triRankChunk_add, Nat.zero_add, hTR_o0_1]
  rw [show 100 = 80 + 20 by decide, triRankChunk_add, Nat.zero_add, hTR_o0_2]
  exact hTR_o0_3
private theorem hPK_o0_0 : pluckerChunk 259 84 84 39 343 3 42 cML_o0 rIL_o0 1840 40 387 0 0 = (1418851, 9932921) := by decide +kernel
private theorem hPK_o0_1 : pluckerChunk 259 84 84 39 343 3 42 cML_o0 rIL_o0 1840 40 347 1418851 9932921 = (9928191, 103422591) := by decide +kernel
private theorem hPK_o0_2 : pluckerChunk 259 84 84 39 343 3 42 cML_o0 rIL_o0 1840 40 307 9928191 103422591 = (24321991, 413232266) := by decide +kernel
private theorem hPK_o0_3 : pluckerChunk 259 84 84 39 343 3 42 cML_o0 rIL_o0 1840 40 267 24321991 413232266 = (36553144, 1036547218) := by decide +kernel
private theorem hPK_o0_4 : pluckerChunk 259 84 84 39 343 3 42 cML_o0 rIL_o0 1840 40 227 36553144 1036547218 = (45899144, 1874390218) := by decide +kernel
private theorem hPK_o0_5 : pluckerChunk 259 84 84 39 343 3 42 cML_o0 rIL_o0 1840 40 187 45899144 1874390218 = (52301144, 2700361218) := by decide +kernel
private theorem hPK_o0_6 : pluckerChunk 259 84 84 39 343 3 42 cML_o0 rIL_o0 1840 40 147 52301144 2700361218 = (55772565, 3281494040) := by decide +kernel
private theorem hPK_o0_7 : pluckerChunk 259 84 84 39 343 3 42 cML_o0 rIL_o0 1840 40 107 55772565 3281494040 = (56763875, 3483332431) := by decide +kernel
private theorem hPK_o0_8 : pluckerChunk 259 84 84 39 343 3 42 cML_o0 rIL_o0 1840 40 67 56763875 3483332431 = (56787999, 3489084367) := by decide +kernel
private theorem hPK_o0_9 : pluckerChunk 259 84 84 39 343 3 42 cML_o0 rIL_o0 1840 40 27 56787999 3489084367 = (56787999, 3489084367) := by decide +kernel
private theorem hPK_o0_10 : pluckerChunk 259 84 84 39 343 3 42 cML_o0 rIL_o0 1840 27 0 56787999 3489084367 = (56787999, 3489084367) := by decide +kernel
private theorem hPK_o0 : pluckerUGFast 259 84 84 39 343 3 = (56787999, 3489084367) := by
  apply pluckerUGFast_of_chunk hMF_o0 hsB_o0 hML_o0 hRL_o0
  rw [show 84 + 343 = 40 + 387 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_0]
  rw [show 387 = 40 + 347 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_1]
  rw [show 347 = 40 + 307 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_2]
  rw [show 307 = 40 + 267 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_3]
  rw [show 267 = 40 + 227 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_4]
  rw [show 227 = 40 + 187 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_5]
  rw [show 187 = 40 + 147 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_6]
  rw [show 147 = 40 + 107 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_7]
  rw [show 107 = 40 + 67 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_8]
  rw [show 67 = 40 + 27 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_9]
  exact hPK_o0_10
private theorem row_o0_ok : rowCheck cell9.lo cell9.hi 1 (cell9.ones 0) = true := by
  change rowCheck 1761 2030 1 ⟨191, 259, 84, 84, 39, 3, 106789⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1484, 1537, 1590, 1643, 1695, 1746, 1796, 1845, 1893, 1940, 1986, 2031, 2075, 2118, 2160, 2201, 2241, 2280, 2318, 2355, 2391, 2426, 2460, 2493, 2525, 2556, 2586, 2615, 2643, 2670, 2696, 2721, 2745, 2768, 2790, 2811, 2831, 2850, 2868, 2885, 2901, 2916, 2930, 2943, 2955, 2966, 2976, 2985, 2993, 3000, 3006, 3011, 3015, 3018, 3020]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101, 2148, 2196, 2244, 2293, 2342, 2392, 2442, 2493, 2544, 2596, 2648, 2701, 2754, 2808, 2862, 2917, 2972]
private theorem hMF_o6 : cFastB 108 108 52 441 108 108 = 3021 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 3021 = 54 := by decide +kernel
private theorem hML_o6 : buildCMid 108 108 52 441 (nmin (333 + 1) 108) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 8 3021 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 333 108 108 52 = (845880, 162915481, 59200682) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 245 108 108 52 50 284 0 = 358361 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 245 108 108 52 50 234 358361 = 2746989 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 245 108 108 52 50 184 2746989 = 9438867 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 245 108 108 52 50 134 9438867 = 22581328 := by decide +kernel
private theorem hTR_o6_4 : triRankChunk 245 108 108 52 50 84 22581328 = 42796003 := by decide +kernel
private theorem hTR_o6_5 : triRankChunk 245 108 108 52 50 34 42796003 = 58385562 := by decide +kernel
private theorem hTR_o6_6 : triRankChunk 245 108 108 52 34 0 58385562 = 59958147 := by decide +kernel
private theorem hTR_o6 : triRankFastB 245 333 108 108 52 = 59958147 := by
  apply triRankFastB_of_chunk
  rw [show 333 + 1 = 50 + 284 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 284 = 50 + 234 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 234 = 50 + 184 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  rw [show 184 = 50 + 134 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_3]
  rw [show 134 = 50 + 84 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_4]
  rw [show 84 = 50 + 34 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_5]
  exact hTR_o6_6
private theorem hPK_o6_0 : pluckerChunk 333 108 108 52 441 8 54 cML_o6 rIL_o6 3021 28 521 0 0 = (668160, 7342616) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 333 108 108 52 441 8 54 cML_o6 rIL_o6 3021 28 493 668160 7342616 = (4752317, 63419577) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 333 108 108 52 441 8 54 cML_o6 rIL_o6 3021 28 465 4752317 63419577 = (14960799, 235357600) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 333 108 108 52 441 8 54 cML_o6 rIL_o6 3021 28 437 14960799 235357600 = (33349401, 606752366) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 333 108 108 52 441 8 54 cML_o6 rIL_o6 3021 28 409 33349401 606752366 = (54431175, 1260649260) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 333 108 108 52 441 8 54 cML_o6 rIL_o6 3021 28 381 54431175 1260649260 = (73748956, 2254652083) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 333 108 108 52 441 8 54 cML_o6 rIL_o6 3021 28 353 73748956 2254652083 = (90883373, 3573310206) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 333 108 108 52 441 8 54 cML_o6 rIL_o6 3021 28 325 90883373 3573310206 = (105664895, 5120227732) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 333 108 108 52 441 8 54 cML_o6 rIL_o6 3021 28 297 105664895 5120227732 = (118077953, 6765423578) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 333 108 108 52 441 8 54 cML_o6 rIL_o6 3021 28 269 118077953 6765423578 = (128122547, 8376263760) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 333 108 108 52 441 8 54 cML_o6 rIL_o6 3021 28 241 128122547 8376263760 = (135798677, 9820114294) := by decide +kernel
private theorem hPK_o6_11 : pluckerChunk 333 108 108 52 441 8 54 cML_o6 rIL_o6 3021 28 213 135798677 9820114294 = (141107257, 10964552274) := by decide +kernel
private theorem hPK_o6_12 : pluckerChunk 333 108 108 52 441 8 54 cML_o6 rIL_o6 3021 28 185 141107257 10964552274 = (144154175, 11704059193) := by decide +kernel
private theorem hPK_o6_13 : pluckerChunk 333 108 108 52 441 8 54 cML_o6 rIL_o6 3021 28 157 144154175 11704059193 = (145388093, 12037200845) := by decide +kernel
private theorem hPK_o6_14 : pluckerChunk 333 108 108 52 441 8 54 cML_o6 rIL_o6 3021 28 129 145388093 12037200845 = (145577331, 12093517231) := by decide +kernel
private theorem hPK_o6_15 : pluckerChunk 333 108 108 52 441 8 54 cML_o6 rIL_o6 3021 28 101 145577331 12093517231 = (145577331, 12093517231) := by decide +kernel
private theorem hPK_o6_16 : pluckerChunk 333 108 108 52 441 8 54 cML_o6 rIL_o6 3021 28 73 145577331 12093517231 = (145577331, 12093517231) := by decide +kernel
private theorem hPK_o6_17 : pluckerChunk 333 108 108 52 441 8 54 cML_o6 rIL_o6 3021 28 45 145577331 12093517231 = (145577331, 12093517231) := by decide +kernel
private theorem hPK_o6_18 : pluckerChunk 333 108 108 52 441 8 54 cML_o6 rIL_o6 3021 28 17 145577331 12093517231 = (145577331, 12093517231) := by decide +kernel
private theorem hPK_o6_19 : pluckerChunk 333 108 108 52 441 8 54 cML_o6 rIL_o6 3021 17 0 145577331 12093517231 = (145577331, 12093517231) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 333 108 108 52 441 8 = (145577331, 12093517231) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 108 + 441 = 28 + 521 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 521 = 28 + 493 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 493 = 28 + 465 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 465 = 28 + 437 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 437 = 28 + 409 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 409 = 28 + 381 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 381 = 28 + 353 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 353 = 28 + 325 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 325 = 28 + 297 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 297 = 28 + 269 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  rw [show 269 = 28 + 241 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_10]
  rw [show 241 = 28 + 213 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_11]
  rw [show 213 = 28 + 185 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_12]
  rw [show 185 = 28 + 157 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_13]
  rw [show 157 = 28 + 129 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_14]
  rw [show 129 = 28 + 101 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_15]
  rw [show 101 = 28 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_16]
  rw [show 73 = 28 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_17]
  rw [show 45 = 28 + 17 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_18]
  exact hPK_o6_19
private theorem row_o6_ok : rowCheck cell9.lo cell9.hi 1 (cell9.ones 6) = true := by
  change rowCheck 1761 2030 1 ⟨245, 333, 108, 108, 52, 8, 190768⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1430, 1482, 1534, 1586, 1638, 1690, 1741, 1791, 1840, 1888, 1935, 1981, 2026, 2070, 2113, 2155, 2196, 2236, 2275, 2313, 2350, 2386, 2421, 2455, 2488, 2520, 2551, 2581, 2610, 2638, 2665, 2691, 2716, 2740, 2763, 2785, 2806, 2826, 2845, 2863, 2880, 2896, 2911, 2925, 2938, 2950, 2961, 2971, 2980, 2988, 2995, 3001, 3006, 3010, 3013, 3015]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101, 2148, 2196, 2244, 2293, 2342, 2392, 2442, 2493, 2544, 2596, 2648, 2701, 2754, 2808, 2862, 2917, 2972]
private theorem hMF_o7 : cFastB 108 108 51 441 108 108 = 3016 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 3016 = 54 := by decide +kernel
private theorem hML_o7 : buildCMid 108 108 51 441 (nmin (333 + 1) 108) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 8 3016 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 333 108 108 51 = (844480, 162644586, 59052292) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 245 108 108 51 50 284 0 = 358106 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 245 108 108 51 50 234 358106 = 2741859 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 245 108 108 51 50 184 2741859 = 9422502 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 245 108 108 51 50 134 9422502 = 22543338 := by decide +kernel
private theorem hTR_o7_4 : triRankChunk 245 108 108 51 50 84 22543338 = 42723888 := by decide +kernel
private theorem hTR_o7_5 : triRankChunk 245 108 108 51 50 34 42723888 = 58286967 := by decide +kernel
private theorem hTR_o7_6 : triRankChunk 245 108 108 51 34 0 58286967 = 59859552 := by decide +kernel
private theorem hTR_o7 : triRankFastB 245 333 108 108 51 = 59859552 := by
  apply triRankFastB_of_chunk
  rw [show 333 + 1 = 50 + 284 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 284 = 50 + 234 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 234 = 50 + 184 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  rw [show 184 = 50 + 134 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_3]
  rw [show 134 = 50 + 84 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_4]
  rw [show 84 = 50 + 34 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_5]
  exact hTR_o7_6
private theorem hPK_o7_0 : pluckerChunk 333 108 108 51 441 8 54 cML_o7 rIL_o7 3016 28 521 0 0 = (668160, 7342616) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 333 108 108 51 441 8 54 cML_o7 rIL_o7 3016 28 493 668160 7342616 = (4752317, 63419577) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 333 108 108 51 441 8 54 cML_o7 rIL_o7 3016 28 465 4752317 63419577 = (14960799, 235357600) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 333 108 108 51 441 8 54 cML_o7 rIL_o7 3016 28 437 14960799 235357600 = (33340991, 606745641) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 333 108 108 51 441 8 54 cML_o7 rIL_o7 3016 28 409 33340991 606745641 = (54383622, 1260560626) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 333 108 108 51 441 8 54 cML_o7 rIL_o7 3016 28 381 54383622 1260560626 = (73664528, 2253873595) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 333 108 108 51 441 8 54 cML_o7 rIL_o7 3016 28 353 73664528 2253873595 = (90765797, 3571024896) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 333 108 108 51 441 8 54 cML_o7 rIL_o7 3016 28 325 90765797 3571024896 = (105517989, 5115800352) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 333 108 108 51 441 8 54 cML_o7 rIL_o7 3016 28 297 105517989 5115800352 = (117905637, 6758419008) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 333 108 108 51 441 8 54 cML_o7 rIL_o7 3016 28 269 117905637 6758419008 = (127928741, 8366466400) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 333 108 108 51 441 8 54 cML_o7 rIL_o7 3016 28 241 127928741 8366466400 = (135587301, 9807528064) := by decide +kernel
private theorem hPK_o7_11 : pluckerChunk 333 108 108 51 441 8 54 cML_o7 rIL_o7 3016 28 213 135587301 9807528064 = (140882231, 10949400614) := by decide +kernel
private theorem hPK_o7_12 : pluckerChunk 333 108 108 51 441 8 54 cML_o7 rIL_o7 3016 28 185 140882231 10949400614 = (143919419, 11686786940) := by decide +kernel
private theorem hPK_o7_13 : pluckerChunk 333 108 108 51 441 8 54 cML_o7 rIL_o7 3016 28 157 143919419 11686786940 = (145147527, 12018476417) := by decide +kernel
private theorem hPK_o7_14 : pluckerChunk 333 108 108 51 441 8 54 cML_o7 rIL_o7 3016 28 129 145147527 12018476417 = (145334875, 12074247612) := by decide +kernel
private theorem hPK_o7_15 : pluckerChunk 333 108 108 51 441 8 54 cML_o7 rIL_o7 3016 28 101 145334875 12074247612 = (145334875, 12074247612) := by decide +kernel
private theorem hPK_o7_16 : pluckerChunk 333 108 108 51 441 8 54 cML_o7 rIL_o7 3016 28 73 145334875 12074247612 = (145334875, 12074247612) := by decide +kernel
private theorem hPK_o7_17 : pluckerChunk 333 108 108 51 441 8 54 cML_o7 rIL_o7 3016 28 45 145334875 12074247612 = (145334875, 12074247612) := by decide +kernel
private theorem hPK_o7_18 : pluckerChunk 333 108 108 51 441 8 54 cML_o7 rIL_o7 3016 28 17 145334875 12074247612 = (145334875, 12074247612) := by decide +kernel
private theorem hPK_o7_19 : pluckerChunk 333 108 108 51 441 8 54 cML_o7 rIL_o7 3016 17 0 145334875 12074247612 = (145334875, 12074247612) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 333 108 108 51 441 8 = (145334875, 12074247612) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 108 + 441 = 28 + 521 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 521 = 28 + 493 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 493 = 28 + 465 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 465 = 28 + 437 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 437 = 28 + 409 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 409 = 28 + 381 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 381 = 28 + 353 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 353 = 28 + 325 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 325 = 28 + 297 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 297 = 28 + 269 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  rw [show 269 = 28 + 241 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_10]
  rw [show 241 = 28 + 213 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_11]
  rw [show 213 = 28 + 185 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_12]
  rw [show 185 = 28 + 157 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_13]
  rw [show 157 = 28 + 129 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_14]
  rw [show 129 = 28 + 101 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_15]
  rw [show 101 = 28 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_16]
  rw [show 73 = 28 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_17]
  rw [show 45 = 28 + 17 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_18]
  exact hPK_o7_19
private theorem row_o7_ok : rowCheck cell9.lo cell9.hi 1 (cell9.ones 7) = true := by
  change rowCheck 1761 2030 1 ⟨245, 333, 108, 108, 51, 8, 196576⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1595, 1650, 1705, 1760, 1815, 1870, 1925, 1980, 2035, 2089, 2142, 2194, 2245, 2295, 2344, 2392, 2439, 2485, 2530, 2574, 2617, 2659, 2700, 2740, 2779, 2817, 2854, 2890, 2925, 2959, 2992, 3024, 3055, 3085, 3114, 3142, 3169, 3195, 3220, 3244, 3267, 3289, 3310, 3330, 3349, 3367, 3384, 3400, 3415, 3429, 3442, 3454, 3465, 3475, 3484, 3492, 3499, 3505, 3510, 3514, 3517, 3519]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276, 297, 319, 341, 364, 387, 411, 435, 460, 485, 511, 537, 564, 591, 619, 647, 676, 705, 735, 765, 796, 827, 859, 891, 924, 957, 991, 1025, 1060, 1095, 1131, 1167, 1204, 1241, 1279, 1317, 1356, 1395, 1435, 1475, 1516, 1557, 1599, 1641, 1684, 1727, 1771, 1815, 1860, 1905, 1951, 1997, 2044, 2091, 2139, 2187, 2236, 2285, 2335, 2385, 2436, 2487, 2539, 2591, 2644, 2697, 2751, 2805, 2860, 2915, 2971, 3027, 3084, 3141, 3199, 3257, 3316, 3375, 3435, 3495]
private theorem hMF_o8 : cFastB 117 117 54 480 117 117 = 3520 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 3520 = 59 := by decide +kernel
private theorem hML_o8 : buildCMid 117 117 54 480 (nmin (363 + 1) 117) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 10 3520 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 363 117 117 54 = (1075360, 225588000, 81386580) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 267 117 117 54 50 314 0 = 378776 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 267 117 117 54 50 264 378776 = 2885987 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 267 117 117 54 50 214 2885987 = 9966731 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 267 117 117 54 50 164 9966731 = 24037086 := by decide +kernel
private theorem hTR_o8_4 : triRankChunk 267 117 117 54 50 114 24037086 = 46652341 := by decide +kernel
private theorem hTR_o8_5 : triRankChunk 267 117 117 54 50 64 46652341 = 73085216 := by decide +kernel
private theorem hTR_o8_6 : triRankChunk 267 117 117 54 50 14 73085216 = 82962926 := by decide +kernel
private theorem hTR_o8_7 : triRankChunk 267 117 117 54 14 0 82962926 = 83106986 := by decide +kernel
private theorem hTR_o8 : triRankFastB 267 363 117 117 54 = 83106986 := by
  apply triRankFastB_of_chunk
  rw [show 363 + 1 = 50 + 314 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 314 = 50 + 264 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 264 = 50 + 214 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  rw [show 214 = 50 + 164 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_3]
  rw [show 164 = 50 + 114 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_4]
  rw [show 114 = 50 + 64 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_5]
  rw [show 64 = 50 + 14 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_6]
  exact hTR_o8_7
private theorem hPK_o8_0 : pluckerChunk 363 117 117 54 480 10 59 cML_o8 rIL_o8 3520 28 569 0 0 = (727940, 9454816) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 363 117 117 54 480 10 59 cML_o8 rIL_o8 3520 28 541 727940 9454816 = (5195669, 79708471) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 363 117 117 54 480 10 59 cML_o8 rIL_o8 3520 28 513 5195669 79708471 = (16418843, 290987538) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 363 117 117 54 480 10 59 cML_o8 rIL_o8 3520 28 485 16418843 290987538 = (36848757, 741809542) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 363 117 117 54 480 10 59 cML_o8 rIL_o8 3520 28 457 36848757 741809542 = (63900327, 1536264774) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 363 117 117 54 480 10 59 cML_o8 rIL_o8 3520 28 429 63900327 1536264774 = (89292702, 2752701216) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 363 117 117 54 480 10 59 cML_o8 rIL_o8 3520 28 401 89292702 2752701216 = (112280744, 4406822252) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 363 117 117 54 480 10 59 cML_o8 rIL_o8 3520 28 373 112280744 4406822252 = (132575333, 6418365723) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 363 117 117 54 480 10 59 cML_o8 rIL_o8 3520 28 345 132575333 6418365723 = (150110893, 8645982443) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 363 117 117 54 480 10 59 cML_o8 rIL_o8 3520 28 317 150110893 8645982443 = (164886773, 10935237243) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 363 117 117 54 480 10 59 cML_o8 rIL_o8 3520 28 289 164886773 10935237243 = (176902973, 13131588043) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 363 117 117 54 480 10 59 cML_o8 rIL_o8 3520 28 261 176902973 13131588043 = (186159493, 15080492763) := by decide +kernel
private theorem hPK_o8_12 : pluckerChunk 363 117 117 54 480 10 59 cML_o8 rIL_o8 3520 28 233 186159493 15080492763 = (192657248, 16627641481) := by decide +kernel
private theorem hPK_o8_13 : pluckerChunk 363 117 117 54 480 10 59 cML_o8 rIL_o8 3520 28 205 192657248 16627641481 = (196510678, 17650297264) := by decide +kernel
private theorem hPK_o8_14 : pluckerChunk 363 117 117 54 480 10 59 cML_o8 rIL_o8 3520 28 177 196510678 17650297264 = (198206148, 18146900770) := by decide +kernel
private theorem hPK_o8_15 : pluckerChunk 363 117 117 54 480 10 59 cML_o8 rIL_o8 3520 28 149 198206148 18146900770 = (198555882, 18259269873) := by decide +kernel
private theorem hPK_o8_16 : pluckerChunk 363 117 117 54 480 10 59 cML_o8 rIL_o8 3520 28 121 198555882 18259269873 = (198557453, 18259824370) := by decide +kernel
private theorem hPK_o8_17 : pluckerChunk 363 117 117 54 480 10 59 cML_o8 rIL_o8 3520 28 93 198557453 18259824370 = (198557453, 18259824370) := by decide +kernel
private theorem hPK_o8_18 : pluckerChunk 363 117 117 54 480 10 59 cML_o8 rIL_o8 3520 28 65 198557453 18259824370 = (198557453, 18259824370) := by decide +kernel
private theorem hPK_o8_19 : pluckerChunk 363 117 117 54 480 10 59 cML_o8 rIL_o8 3520 28 37 198557453 18259824370 = (198557453, 18259824370) := by decide +kernel
private theorem hPK_o8_20 : pluckerChunk 363 117 117 54 480 10 59 cML_o8 rIL_o8 3520 28 9 198557453 18259824370 = (198557453, 18259824370) := by decide +kernel
private theorem hPK_o8_21 : pluckerChunk 363 117 117 54 480 10 59 cML_o8 rIL_o8 3520 9 0 198557453 18259824370 = (198557453, 18259824370) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 363 117 117 54 480 10 = (198557453, 18259824370) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 117 + 480 = 28 + 569 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 569 = 28 + 541 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 541 = 28 + 513 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 513 = 28 + 485 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 485 = 28 + 457 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 457 = 28 + 429 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 429 = 28 + 401 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 401 = 28 + 373 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 373 = 28 + 345 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 345 = 28 + 317 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 317 = 28 + 289 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  rw [show 289 = 28 + 261 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_11]
  rw [show 261 = 28 + 233 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_12]
  rw [show 233 = 28 + 205 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_13]
  rw [show 205 = 28 + 177 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_14]
  rw [show 177 = 28 + 149 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_15]
  rw [show 149 = 28 + 121 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_16]
  rw [show 121 = 28 + 93 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_17]
  rw [show 93 = 28 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_18]
  rw [show 65 = 28 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_19]
  rw [show 37 = 28 + 9 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_20]
  exact hPK_o8_21
private theorem row_o8_ok : rowCheck cell9.lo cell9.hi 1 (cell9.ones 8) = true := by
  change rowCheck 1761 2030 1 ⟨267, 363, 117, 117, 54, 10, 182215⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1484, 1537, 1590, 1643, 1696, 1749, 1802, 1855, 1907, 1958, 2008, 2057, 2105, 2152, 2198, 2243, 2287, 2330, 2372, 2413, 2453, 2492, 2530, 2567, 2603, 2638, 2672, 2705, 2737, 2768, 2798, 2827, 2855, 2882, 2908, 2933, 2957, 2980, 3002, 3023, 3043, 3062, 3080, 3097, 3113, 3128, 3142, 3155, 3167, 3178, 3188, 3197, 3205, 3212, 3218, 3223, 3227, 3230, 3232]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222, 1257, 1293, 1329, 1366, 1403, 1441, 1479, 1518, 1557, 1597, 1637, 1678, 1719, 1761, 1803, 1846, 1889, 1933, 1977, 2022, 2067, 2113, 2159, 2206, 2253, 2301, 2349, 2398, 2447, 2497, 2547, 2598, 2649, 2701, 2753, 2806, 2859, 2913, 2967, 3022, 3077, 3133, 3189]
private theorem hMF_o9 : cFastB 112 112 52 458 112 112 = 3233 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 3233 = 56 := by decide +kernel
private theorem hML_o9 : buildCMid 112 112 52 458 (nmin (346 + 1) 112) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 3233 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 346 112 112 52 = (940803, 188222027, 68169130) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 254 112 112 52 50 297 0 = 358400 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 254 112 112 52 50 247 358400 = 2767100 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 254 112 112 52 50 197 2767100 = 9573220 := by decide +kernel
private theorem hTR_o9_3 : triRankChunk 254 112 112 52 50 147 9573220 = 23050569 := by decide +kernel
private theorem hTR_o9_4 : triRankChunk 254 112 112 52 50 97 23050569 = 44364835 := by decide +kernel
private theorem hTR_o9_5 : triRankChunk 254 112 112 52 50 47 44364835 = 64898957 := by decide +kernel
private theorem hTR_o9_6 : triRankChunk 254 112 112 52 47 0 64898957 = 68943025 := by decide +kernel
private theorem hTR_o9 : triRankFastB 254 346 112 112 52 = 68943025 := by
  apply triRankFastB_of_chunk
  rw [show 346 + 1 = 50 + 297 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 297 = 50 + 247 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  rw [show 247 = 50 + 197 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_2]
  rw [show 197 = 50 + 147 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_3]
  rw [show 147 = 50 + 97 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_4]
  rw [show 97 = 50 + 47 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_5]
  exact hTR_o9_6
private theorem hPK_o9_0 : pluckerChunk 346 112 112 52 458 1 56 cML_o9 rIL_o9 3233 28 542 0 0 = (710860, 2835396) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 346 112 112 52 458 1 56 cML_o9 rIL_o9 3233 28 514 710860 2835396 = (5068997, 32149138) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 346 112 112 52 458 1 56 cML_o9 rIL_o9 3233 28 486 5068997 32149138 = (16002259, 139621967) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 346 112 112 52 458 1 56 cML_o9 rIL_o9 3233 28 458 16002259 139621967 = (35865125, 399474490) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 346 112 112 52 458 1 56 cML_o9 rIL_o9 3233 28 430 35865125 399474490 = (60404451, 898302662) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 346 112 112 52 458 1 56 cML_o9 rIL_o9 3233 28 402 60404451 898302662 = (83544132, 1718560716) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 346 112 112 52 458 1 56 cML_o9 rIL_o9 3233 28 374 83544132 1718560716 = (104731664, 2916691965) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 346 112 112 52 458 1 56 cML_o9 rIL_o9 3233 28 346 104731664 2916691965 = (123543585, 4468458288) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 346 112 112 52 458 1 56 cML_o9 rIL_o9 3233 28 318 123543585 4468458288 = (139830695, 6263980632) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 346 112 112 52 458 1 56 cML_o9 rIL_o9 3233 28 290 139830695 6263980632 = (153583133, 8163020768) := by decide +kernel
private theorem hPK_o9_10 : pluckerChunk 346 112 112 52 458 1 56 cML_o9 rIL_o9 3233 28 262 153583133 8163020768 = (164800899, 10023637064) := by decide +kernel
private theorem hPK_o9_11 : pluckerChunk 346 112 112 52 458 1 56 cML_o9 rIL_o9 3233 28 234 164800899 10023637064 = (173483993, 11703887888) := by decide +kernel
private theorem hPK_o9_12 : pluckerChunk 346 112 112 52 458 1 56 cML_o9 rIL_o9 3233 28 206 173483993 11703887888 = (179636684, 13062843360) := by decide +kernel
private theorem hPK_o9_13 : pluckerChunk 346 112 112 52 458 1 56 cML_o9 rIL_o9 3233 28 178 179636684 13062843360 = (183372780, 13988802197) := by decide +kernel
private theorem hPK_o9_14 : pluckerChunk 346 112 112 52 458 1 56 cML_o9 rIL_o9 3233 28 150 183372780 13988802197 = (185087332, 14460119612) := by decide +kernel
private theorem hPK_o9_15 : pluckerChunk 346 112 112 52 458 1 56 cML_o9 rIL_o9 3233 28 122 185087332 14460119612 = (185482804, 14579868064) := by decide +kernel
private theorem hPK_o9_16 : pluckerChunk 346 112 112 52 458 1 56 cML_o9 rIL_o9 3233 28 94 185482804 14579868064 = (185487148, 14581313593) := by decide +kernel
private theorem hPK_o9_17 : pluckerChunk 346 112 112 52 458 1 56 cML_o9 rIL_o9 3233 28 66 185487148 14581313593 = (185487148, 14581313593) := by decide +kernel
private theorem hPK_o9_18 : pluckerChunk 346 112 112 52 458 1 56 cML_o9 rIL_o9 3233 28 38 185487148 14581313593 = (185487148, 14581313593) := by decide +kernel
private theorem hPK_o9_19 : pluckerChunk 346 112 112 52 458 1 56 cML_o9 rIL_o9 3233 28 10 185487148 14581313593 = (185487148, 14581313593) := by decide +kernel
private theorem hPK_o9_20 : pluckerChunk 346 112 112 52 458 1 56 cML_o9 rIL_o9 3233 10 0 185487148 14581313593 = (185487148, 14581313593) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 346 112 112 52 458 1 = (185487148, 14581313593) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 112 + 458 = 28 + 542 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 542 = 28 + 514 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 514 = 28 + 486 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 486 = 28 + 458 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 458 = 28 + 430 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 430 = 28 + 402 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 402 = 28 + 374 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 374 = 28 + 346 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  rw [show 346 = 28 + 318 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_8]
  rw [show 318 = 28 + 290 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_9]
  rw [show 290 = 28 + 262 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_10]
  rw [show 262 = 28 + 234 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_11]
  rw [show 234 = 28 + 206 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_12]
  rw [show 206 = 28 + 178 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_13]
  rw [show 178 = 28 + 150 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_14]
  rw [show 150 = 28 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_15]
  rw [show 122 = 28 + 94 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_16]
  rw [show 94 = 28 + 66 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_17]
  rw [show 66 = 28 + 38 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_18]
  rw [show 38 = 28 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_19]
  exact hPK_o9_20
private theorem row_o9_ok : rowCheck cell9.lo cell9.hi 1 (cell9.ones 9) = true := by
  change rowCheck 1761 2030 1 ⟨254, 346, 112, 112, 52, 1, 787⟩ = true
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
private theorem row_h0_ok : rowCheck cell9.lo cell9.hi 2 (cell9.h0) = true := by
  change rowCheck 1761 2030 2 ⟨67, 91, 30, 30, 14, 1, 86⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

theorem window9_ok : windowCheck cell9 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h0_ok

private def cML_z0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 682, 713, 743, 772, 800, 827, 853, 878, 902, 925, 947, 968, 988, 1007, 1025, 1042, 1058, 1073, 1087, 1100, 1112, 1123, 1133, 1142, 1150, 1157, 1163, 1168, 1172, 1175, 1177]
private def rIL_z0 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160]
private theorem hMF_z0 : cFastB 67 67 30 275 67 67 = 1178 := by decide +kernel
private theorem hsB_z0 : Nat.sqrt 1178 = 34 := by decide +kernel
private theorem hML_z0 : buildCMid 67 67 30 275 (nmin (208 + 1) 67) 0 = cML_z0 := by decide +kernel
private theorem hRL_z0 : buildRInf 4 1178 200 1 = rIL_z0 := by decide +kernel
private theorem hPK_z0_0 : pluckerChunk 208 67 67 30 275 4 34 cML_z0 rIL_z0 1178 40 302 0 0 = (1109451, 8884944) := by decide +kernel
private theorem hPK_z0_1 : pluckerChunk 208 67 67 30 275 4 34 cML_z0 rIL_z0 1178 40 262 1109451 8884944 = (7109064, 86522091) := by decide +kernel
private theorem hPK_z0_2 : pluckerChunk 208 67 67 30 275 4 34 cML_z0 rIL_z0 1178 40 222 7109064 86522091 = (13735228, 313032211) := by decide +kernel
private theorem hPK_z0_3 : pluckerChunk 208 67 67 30 275 4 34 cML_z0 rIL_z0 1178 40 182 13735228 313032211 = (18557463, 658711998) := by decide +kernel
private theorem hPK_z0_4 : pluckerChunk 208 67 67 30 275 4 34 cML_z0 rIL_z0 1178 40 142 18557463 658711998 = (21494903, 983996138) := by decide +kernel
private theorem hPK_z0_5 : pluckerChunk 208 67 67 30 275 4 34 cML_z0 rIL_z0 1178 40 102 21494903 983996138 = (22611599, 1148899062) := by decide +kernel
private theorem hPK_z0_6 : pluckerChunk 208 67 67 30 275 4 34 cML_z0 rIL_z0 1178 40 62 22611599 1148899062 = (22689413, 1162923947) := by decide +kernel
private theorem hPK_z0_7 : pluckerChunk 208 67 67 30 275 4 34 cML_z0 rIL_z0 1178 40 22 22689413 1162923947 = (22689413, 1162923947) := by decide +kernel
private theorem hPK_z0_8 : pluckerChunk 208 67 67 30 275 4 34 cML_z0 rIL_z0 1178 22 0 22689413 1162923947 = (22689413, 1162923947) := by decide +kernel
private theorem hPK_z0 : pluckerUGFast 208 67 67 30 275 4 = (22689413, 1162923947) := by
  apply pluckerUGFast_of_chunk hMF_z0 hsB_z0 hML_z0 hRL_z0
  rw [show 67 + 275 = 40 + 302 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_0]
  rw [show 302 = 40 + 262 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_1]
  rw [show 262 = 40 + 222 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_2]
  rw [show 222 = 40 + 182 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_3]
  rw [show 182 = 40 + 142 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_4]
  rw [show 142 = 40 + 102 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_5]
  rw [show 102 = 40 + 62 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_6]
  rw [show 62 = 40 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_7]
  exact hPK_z0_8
private def cML_v0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 682, 713, 743, 772, 800, 827, 853, 878, 902, 925, 947, 968, 988, 1007, 1025, 1042, 1058, 1073, 1087, 1100, 1112, 1123, 1133, 1142, 1150, 1157, 1163, 1168, 1172, 1175, 1177]
private def rIL_v0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027, 1083, 1141]
private theorem hMF_v0 : cFastB 67 67 30 275 67 67 = 1178 := by decide +kernel
private theorem hsB_v0 : Nat.sqrt 1178 = 34 := by decide +kernel
private theorem hML_v0 : buildCMid 67 67 30 275 (nmin (208 + 1) 67) 0 = cML_v0 := by decide +kernel
private theorem hRL_v0 : buildRInf 84 1178 200 1 = rIL_v0 := by decide +kernel
private theorem hTS_v0 : triStatsFast 208 67 67 30 = (206739, 24845787, 8920467) := by decide +kernel
private theorem hTR_v0_0 : triRankChunk 153 67 67 30 80 129 0 = 882395 := by decide +kernel
private theorem hTR_v0_1 : triRankChunk 153 67 67 30 80 49 882395 = 6901109 := by decide +kernel
private theorem hTR_v0_2 : triRankChunk 153 67 67 30 49 0 6901109 = 9182344 := by decide +kernel
private theorem hTR_v0 : triRankFastB 153 208 67 67 30 = 9182344 := by
  apply triRankFastB_of_chunk
  rw [show 208 + 1 = 80 + 129 by decide, triRankChunk_add, Nat.zero_add, hTR_v0_0]
  rw [show 129 = 80 + 49 by decide, triRankChunk_add, Nat.zero_add, hTR_v0_1]
  exact hTR_v0_2
private theorem hPK_v0_0 : pluckerChunk 208 67 67 30 275 84 34 cML_v0 rIL_v0 1178 40 302 0 0 = (633451, 55765904) := by decide +kernel
private theorem hPK_v0_1 : pluckerChunk 208 67 67 30 275 84 34 cML_v0 rIL_v0 1178 40 262 633451 55765904 = (3695743, 344378543) := by decide +kernel
private theorem hPK_v0_2 : pluckerChunk 208 67 67 30 275 84 34 cML_v0 rIL_v0 1178 40 222 3695743 344378543 = (6071463, 637910477) := by decide +kernel
private theorem hPK_v0_3 : pluckerChunk 208 67 67 30 275 84 34 cML_v0 rIL_v0 1178 40 182 6071463 637910477 = (6667359, 733273642) := by decide +kernel
private theorem hPK_v0_4 : pluckerChunk 208 67 67 30 275 84 34 cML_v0 rIL_v0 1178 40 142 6667359 733273642 = (6667811, 733364496) := by decide +kernel
private theorem hPK_v0_5 : pluckerChunk 208 67 67 30 275 84 34 cML_v0 rIL_v0 1178 40 102 6667811 733364496 = (6667811, 733364496) := by decide +kernel
private theorem hPK_v0_6 : pluckerChunk 208 67 67 30 275 84 34 cML_v0 rIL_v0 1178 40 62 6667811 733364496 = (6667811, 733364496) := by decide +kernel
private theorem hPK_v0_7 : pluckerChunk 208 67 67 30 275 84 34 cML_v0 rIL_v0 1178 40 22 6667811 733364496 = (6667811, 733364496) := by decide +kernel
private theorem hPK_v0_8 : pluckerChunk 208 67 67 30 275 84 34 cML_v0 rIL_v0 1178 22 0 6667811 733364496 = (6667811, 733364496) := by decide +kernel
private theorem hPK_v0 : pluckerUGFast 208 67 67 30 275 84 = (6667811, 733364496) := by
  apply pluckerUGFast_of_chunk hMF_v0 hsB_v0 hML_v0 hRL_v0
  rw [show 67 + 275 = 40 + 302 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_0]
  rw [show 302 = 40 + 262 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_1]
  rw [show 262 = 40 + 222 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_2]
  rw [show 222 = 40 + 182 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_3]
  rw [show 182 = 40 + 142 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_4]
  rw [show 142 = 40 + 102 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_5]
  rw [show 102 = 40 + 62 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_6]
  rw [show 62 = 40 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_7]
  exact hPK_v0_8

theorem proof9stage0 :
    skewCheck cell9.lo cell9.hi 25000 4 ⟨153, 208, 67, 67, 30, 84, 167⟩ = true := by
  change skewCheck 1761 2030 25000 4 ⟨153, 208, 67, 67, 30, 84, 167⟩ = true
  exact skewCheck_of_vals hTS_v0 hTR_v0 hPK_z0 hPK_v0 (by decide +kernel)

private def cML_z1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 644, 672, 699, 725, 750, 774, 797, 819, 840, 860, 879, 897, 914, 930, 945, 959, 972, 984, 995, 1005, 1014, 1022, 1029, 1035, 1040, 1044, 1047, 1049]
private def rIL_z1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306, 327, 349, 371, 394, 417, 441, 465, 490, 515, 541, 567, 594, 621, 649, 677, 706, 735, 765, 795, 826, 857, 889, 921, 954, 987, 1021]
private theorem hMF_z1 : cFastB 63 63 29 263 63 63 = 1050 := by decide +kernel
private theorem hsB_z1 : Nat.sqrt 1050 = 32 := by decide +kernel
private theorem hML_z1 : buildCMid 63 63 29 263 (nmin (200 + 1) 63) 0 = cML_z1 := by decide +kernel
private theorem hRL_z1 : buildRInf 9 1050 200 1 = rIL_z1 := by decide +kernel
private theorem hPK_z1_0 : pluckerChunk 200 63 63 29 263 9 32 cML_z1 rIL_z1 1050 40 286 0 0 = (1032101, 13428742) := by decide +kernel
private theorem hPK_z1_1 : pluckerChunk 200 63 63 29 263 9 32 cML_z1 rIL_z1 1050 40 246 1032101 13428742 = (6264875, 113955881) := by decide +kernel
private theorem hPK_z1_2 : pluckerChunk 200 63 63 29 263 9 32 cML_z1 rIL_z1 1050 40 206 6264875 113955881 = (11370051, 353859313) := by decide +kernel
private theorem hPK_z1_3 : pluckerChunk 200 63 63 29 263 9 32 cML_z1 rIL_z1 1050 40 166 11370051 353859313 = (14804451, 649880813) := by decide +kernel
private theorem hPK_z1_4 : pluckerChunk 200 63 63 29 263 9 32 cML_z1 rIL_z1 1050 40 126 14804451 649880813 = (16559261, 868753706) := by decide +kernel
private theorem hPK_z1_5 : pluckerChunk 200 63 63 29 263 9 32 cML_z1 rIL_z1 1050 40 86 16559261 868753706 = (16892281, 921759718) := by decide +kernel
private theorem hPK_z1_6 : pluckerChunk 200 63 63 29 263 9 32 cML_z1 rIL_z1 1050 40 46 16892281 921759718 = (16892281, 921759718) := by decide +kernel
private theorem hPK_z1_7 : pluckerChunk 200 63 63 29 263 9 32 cML_z1 rIL_z1 1050 40 6 16892281 921759718 = (16892281, 921759718) := by decide +kernel
private theorem hPK_z1_8 : pluckerChunk 200 63 63 29 263 9 32 cML_z1 rIL_z1 1050 6 0 16892281 921759718 = (16892281, 921759718) := by decide +kernel
private theorem hPK_z1 : pluckerUGFast 200 63 63 29 263 9 = (16892281, 921759718) := by
  apply pluckerUGFast_of_chunk hMF_z1 hsB_z1 hML_z1 hRL_z1
  rw [show 63 + 263 = 40 + 286 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_0]
  rw [show 286 = 40 + 246 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_1]
  rw [show 246 = 40 + 206 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_2]
  rw [show 206 = 40 + 166 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_3]
  rw [show 166 = 40 + 126 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_4]
  rw [show 126 = 40 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_5]
  rw [show 86 = 40 + 46 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_6]
  rw [show 46 = 40 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_7]
  exact hPK_z1_8
private def cML_v1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 644, 672, 699, 725, 750, 774, 797, 819, 840, 860, 879, 897, 914, 930, 945, 959, 972, 984, 995, 1005, 1014, 1022, 1029, 1035, 1040, 1044, 1047, 1049]
private def rIL_v1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027]
private theorem hMF_v1 : cFastB 63 63 29 263 63 63 = 1050 := by decide +kernel
private theorem hsB_v1 : Nat.sqrt 1050 = 32 := by decide +kernel
private theorem hML_v1 : buildCMid 63 63 29 263 (nmin (200 + 1) 63) 0 = cML_v1 := by decide +kernel
private theorem hRL_v1 : buildRInf 56 1050 200 1 = rIL_v1 := by decide +kernel
private theorem hTS_v1 : triStatsFast 200 63 63 29 = (177975, 20507725, 7239185) := by decide +kernel
private theorem hTR_v1_0 : triRankChunk 147 63 63 29 80 121 0 = 799413 := by decide +kernel
private theorem hTR_v1_1 : triRankChunk 147 63 63 29 80 41 799413 = 6211826 := by decide +kernel
private theorem hTR_v1_2 : triRankChunk 147 63 63 29 41 0 6211826 = 7618344 := by decide +kernel
private theorem hTR_v1 : triRankFastB 147 200 63 63 29 = 7618344 := by
  apply triRankFastB_of_chunk
  rw [show 200 + 1 = 80 + 121 by decide, triRankChunk_add, Nat.zero_add, hTR_v1_0]
  rw [show 121 = 80 + 41 by decide, triRankChunk_add, Nat.zero_add, hTR_v1_1]
  exact hTR_v1_2
private theorem hPK_v1_0 : pluckerChunk 200 63 63 29 263 56 32 cML_v1 rIL_v1 1050 40 286 0 0 = (752451, 45166056) := by decide +kernel
private theorem hPK_v1_1 : pluckerChunk 200 63 63 29 263 56 32 cML_v1 rIL_v1 1050 40 246 752451 45166056 = (4330266, 286432006) := by decide +kernel
private theorem hPK_v1_2 : pluckerChunk 200 63 63 29 263 56 32 cML_v1 rIL_v1 1050 40 206 4330266 286432006 = (7225826, 574084306) := by decide +kernel
private theorem hPK_v1_3 : pluckerChunk 200 63 63 29 263 56 32 cML_v1 rIL_v1 1050 40 166 7225826 574084306 = (8445482, 742014203) := by decide +kernel
private theorem hPK_v1_4 : pluckerChunk 200 63 63 29 263 56 32 cML_v1 rIL_v1 1050 40 126 8445482 742014203 = (8524165, 755538023) := by decide +kernel
private theorem hPK_v1_5 : pluckerChunk 200 63 63 29 263 56 32 cML_v1 rIL_v1 1050 40 86 8524165 755538023 = (8524165, 755538023) := by decide +kernel
private theorem hPK_v1_6 : pluckerChunk 200 63 63 29 263 56 32 cML_v1 rIL_v1 1050 40 46 8524165 755538023 = (8524165, 755538023) := by decide +kernel
private theorem hPK_v1_7 : pluckerChunk 200 63 63 29 263 56 32 cML_v1 rIL_v1 1050 40 6 8524165 755538023 = (8524165, 755538023) := by decide +kernel
private theorem hPK_v1_8 : pluckerChunk 200 63 63 29 263 56 32 cML_v1 rIL_v1 1050 6 0 8524165 755538023 = (8524165, 755538023) := by decide +kernel
private theorem hPK_v1 : pluckerUGFast 200 63 63 29 263 56 = (8524165, 755538023) := by
  apply pluckerUGFast_of_chunk hMF_v1 hsB_v1 hML_v1 hRL_v1
  rw [show 63 + 263 = 40 + 286 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_0]
  rw [show 286 = 40 + 246 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_1]
  rw [show 246 = 40 + 206 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_2]
  rw [show 206 = 40 + 166 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_3]
  rw [show 166 = 40 + 126 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_4]
  rw [show 126 = 40 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_5]
  rw [show 86 = 40 + 46 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_6]
  rw [show 46 = 40 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_7]
  exact hPK_v1_8

theorem proof9stage1 :
    skewCheck cell9.lo cell9.hi 25000 9 ⟨147, 200, 63, 63, 29, 56, 169⟩ = true := by
  change skewCheck 1761 2030 25000 9 ⟨147, 200, 63, 63, 29, 56, 169⟩ = true
  exact skewCheck_of_vals hTS_v1 hTR_v1 hPK_z1 hPK_v1 (by decide +kernel)

private def cML_z2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 573, 599, 624, 648, 671, 693, 714, 734, 753, 771, 788, 804, 819, 833, 846, 858, 869, 879, 888, 896, 903, 909, 914, 918, 921, 923]
private def rIL_z2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553, 584, 616, 648, 681, 714, 748, 782, 817, 852, 888]
private theorem hMF_z2 : cFastB 59 59 27 244 59 59 = 924 := by decide +kernel
private theorem hsB_z2 : Nat.sqrt 924 = 30 := by decide +kernel
private theorem hML_z2 : buildCMid 59 59 27 244 (nmin (185 + 1) 59) 0 = cML_z2 := by decide +kernel
private theorem hRL_z2 : buildRInf 16 924 200 1 = rIL_z2 := by decide +kernel
private theorem hPK_z2_0 : pluckerChunk 185 59 59 27 244 16 30 cML_z2 rIL_z2 924 40 263 0 0 = (901201, 18038991) := by decide +kernel
private theorem hPK_z2_1 : pluckerChunk 185 59 59 27 244 16 30 cML_z2 rIL_z2 924 40 223 901201 18038991 = (5039265, 135164185) := by decide +kernel
private theorem hPK_z2_2 : pluckerChunk 185 59 59 27 244 16 30 cML_z2 rIL_z2 924 40 183 5039265 135164185 = (8513984, 348497510) := by decide +kernel
private theorem hPK_z2_3 : pluckerChunk 185 59 59 27 244 16 30 cML_z2 rIL_z2 924 40 143 8513984 348497510 = (10510304, 549302750) := by decide +kernel
private theorem hPK_z2_4 : pluckerChunk 185 59 59 27 244 16 30 cML_z2 rIL_z2 924 40 103 10510304 549302750 = (11084124, 627837351) := by decide +kernel
private theorem hPK_z2_5 : pluckerChunk 185 59 59 27 244 16 30 cML_z2 rIL_z2 924 40 63 11084124 627837351 = (11088364, 628567413) := by decide +kernel
private theorem hPK_z2_6 : pluckerChunk 185 59 59 27 244 16 30 cML_z2 rIL_z2 924 40 23 11088364 628567413 = (11088364, 628567413) := by decide +kernel
private theorem hPK_z2_7 : pluckerChunk 185 59 59 27 244 16 30 cML_z2 rIL_z2 924 23 0 11088364 628567413 = (11088364, 628567413) := by decide +kernel
private theorem hPK_z2 : pluckerUGFast 185 59 59 27 244 16 = (11088364, 628567413) := by
  apply pluckerUGFast_of_chunk hMF_z2 hsB_z2 hML_z2 hRL_z2
  rw [show 59 + 244 = 40 + 263 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_0]
  rw [show 263 = 40 + 223 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_1]
  rw [show 223 = 40 + 183 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_2]
  rw [show 183 = 40 + 143 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_3]
  rw [show 143 = 40 + 103 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_4]
  rw [show 103 = 40 + 63 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_5]
  rw [show 63 = 40 + 23 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_6]
  exact hPK_z2_7
private def cML_v2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 573, 599, 624, 648, 671, 693, 714, 734, 753, 771, 788, 804, 819, 833, 846, 858, 869, 879, 888, 896, 903, 909, 914, 918, 921, 923]
private def rIL_v2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 918]
private theorem hMF_v2 : cFastB 59 59 27 244 59 59 = 924 := by decide +kernel
private theorem hsB_v2 : Nat.sqrt 924 = 30 := by decide +kernel
private theorem hML_v2 : buildCMid 59 59 27 244 (nmin (185 + 1) 59) 0 = cML_v2 := by decide +kernel
private theorem hRL_v2 : buildRInf 33 924 200 1 = rIL_v2 := by decide +kernel
private theorem hTS_v2 : triStatsFast 185 59 59 27 = (144606, 15436960, 5502140) := by decide +kernel
private theorem hTR_v2_0 : triRankChunk 136 59 59 27 80 106 0 = 775054 := by decide +kernel
private theorem hTR_v2_1 : triRankChunk 136 59 59 27 80 26 775054 = 5334574 := by decide +kernel
private theorem hTR_v2_2 : triRankChunk 136 59 59 27 26 0 5334574 = 5718685 := by decide +kernel
private theorem hTR_v2 : triRankFastB 136 185 59 59 27 = 5718685 := by
  apply triRankFastB_of_chunk
  rw [show 185 + 1 = 80 + 106 by decide, triRankChunk_add, Nat.zero_add, hTR_v2_0]
  rw [show 106 = 80 + 26 by decide, triRankChunk_add, Nat.zero_add, hTR_v2_1]
  exact hTR_v2_2
private theorem hPK_v2_0 : pluckerChunk 185 59 59 27 244 33 30 cML_v2 rIL_v2 924 40 263 0 0 = (800051, 29619595) := by decide +kernel
private theorem hPK_v2_1 : pluckerChunk 185 59 59 27 244 33 30 cML_v2 rIL_v2 924 40 223 800051 29619595 = (4373973, 193739279) := by decide +kernel
private theorem hPK_v2_2 : pluckerChunk 185 59 59 27 244 33 30 cML_v2 rIL_v2 924 40 183 4373973 193739279 = (7160533, 416431279) := by decide +kernel
private theorem hPK_v2_3 : pluckerChunk 185 59 59 27 244 33 30 cML_v2 rIL_v2 924 40 143 7160533 416431279 = (8468949, 571572275) := by decide +kernel
private theorem hPK_v2_4 : pluckerChunk 185 59 59 27 244 33 30 cML_v2 rIL_v2 924 40 103 8468949 571572275 = (8609732, 593019928) := by decide +kernel
private theorem hPK_v2_5 : pluckerChunk 185 59 59 27 244 33 30 cML_v2 rIL_v2 924 40 63 8609732 593019928 = (8609732, 593019928) := by decide +kernel
private theorem hPK_v2_6 : pluckerChunk 185 59 59 27 244 33 30 cML_v2 rIL_v2 924 40 23 8609732 593019928 = (8609732, 593019928) := by decide +kernel
private theorem hPK_v2_7 : pluckerChunk 185 59 59 27 244 33 30 cML_v2 rIL_v2 924 23 0 8609732 593019928 = (8609732, 593019928) := by decide +kernel
private theorem hPK_v2 : pluckerUGFast 185 59 59 27 244 33 = (8609732, 593019928) := by
  apply pluckerUGFast_of_chunk hMF_v2 hsB_v2 hML_v2 hRL_v2
  rw [show 59 + 244 = 40 + 263 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_0]
  rw [show 263 = 40 + 223 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_1]
  rw [show 223 = 40 + 183 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_2]
  rw [show 183 = 40 + 143 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_3]
  rw [show 143 = 40 + 103 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_4]
  rw [show 103 = 40 + 63 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_5]
  rw [show 63 = 40 + 23 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_6]
  exact hPK_v2_7

theorem proof9stage2 :
    skewCheck cell9.lo cell9.hi 25000 16 ⟨136, 185, 59, 59, 27, 33, 167⟩ = true := by
  change skewCheck 1761 2030 25000 16 ⟨136, 185, 59, 59, 27, 33, 167⟩ = true
  exact skewCheck_of_vals hTS_v2 hTR_v2 hPK_z2 hPK_v2 (by decide +kernel)

private def cML_z3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 429, 451, 473, 494, 514, 533, 551, 568, 584, 599, 613, 626, 638, 649, 659, 668, 676, 683, 689, 694, 698, 701, 703]
private def rIL_z3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 396, 429, 463, 497, 532, 567, 603, 639, 676]
private theorem hMF_z3 : cFastB 52 52 21 224 52 52 = 704 := by decide +kernel
private theorem hsB_z3 : Nat.sqrt 704 = 26 := by decide +kernel
private theorem hML_z3 : buildCMid 52 52 21 224 (nmin (172 + 1) 52) 0 = cML_z3 := by decide +kernel
private theorem hRL_z3 : buildRInf 21 704 200 1 = rIL_z3 := by decide +kernel
private theorem hPK_z3_0 : pluckerChunk 172 52 52 21 224 21 26 cML_z3 rIL_z3 704 40 236 0 0 = (794101, 19870394) := by decide +kernel
private theorem hPK_z3_1 : pluckerChunk 172 52 52 21 224 21 26 cML_z3 rIL_z3 704 40 196 794101 19870394 = (3704578, 127938469) := by decide +kernel
private theorem hPK_z3_2 : pluckerChunk 172 52 52 21 224 21 26 cML_z3 rIL_z3 704 40 156 3704578 127938469 = (5721738, 277195069) := by decide +kernel
private theorem hPK_z3_3 : pluckerChunk 172 52 52 21 224 21 26 cML_z3 rIL_z3 704 40 116 5721738 277195069 = (6612908, 377235721) := by decide +kernel
private theorem hPK_z3_4 : pluckerChunk 172 52 52 21 224 21 26 cML_z3 rIL_z3 704 40 76 6612908 377235721 = (6679678, 386930752) := by decide +kernel
private theorem hPK_z3_5 : pluckerChunk 172 52 52 21 224 21 26 cML_z3 rIL_z3 704 40 36 6679678 386930752 = (6679678, 386930752) := by decide +kernel
private theorem hPK_z3_6 : pluckerChunk 172 52 52 21 224 21 26 cML_z3 rIL_z3 704 36 0 6679678 386930752 = (6679678, 386930752) := by decide +kernel
private theorem hPK_z3 : pluckerUGFast 172 52 52 21 224 21 = (6679678, 386930752) := by
  apply pluckerUGFast_of_chunk hMF_z3 hsB_z3 hML_z3 hRL_z3
  rw [show 52 + 224 = 40 + 236 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_0]
  rw [show 236 = 40 + 196 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_1]
  rw [show 196 = 40 + 156 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_2]
  rw [show 156 = 40 + 116 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_3]
  rw [show 116 = 40 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_4]
  rw [show 76 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_5]
  exact hPK_z3_6
private def cML_v3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 429, 451, 473, 494, 514, 533, 551, 568, 584, 599, 613, 626, 638, 649, 659, 668, 676, 683, 689, 694, 698, 701, 703]
private def rIL_v3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511, 543, 576, 609, 643, 677]
private theorem hMF_v3 : cFastB 52 52 21 224 52 52 = 704 := by decide +kernel
private theorem hsB_v3 : Nat.sqrt 704 = 26 := by decide +kernel
private theorem hML_v3 : buildCMid 52 52 21 224 (nmin (172 + 1) 52) 0 = cML_v3 := by decide +kernel
private theorem hRL_v3 : buildRInf 18 704 200 1 = rIL_v3 := by decide +kernel
private theorem hTS_v3 : triStatsFast 172 52 52 21 = (103488, 10201136, 3428623) := by decide +kernel
private theorem hTR_v3_0 : triRankChunk 126 52 52 21 80 93 0 = 606385 := by decide +kernel
private theorem hTR_v3_1 : triRankChunk 126 52 52 21 80 13 606385 = 3759997 := by decide +kernel
private theorem hTR_v3_2 : triRankChunk 126 52 52 21 13 0 3759997 = 3813232 := by decide +kernel
private theorem hTR_v3 : triRankFastB 126 172 52 52 21 = 3813232 := by
  apply triRankFastB_of_chunk
  rw [show 172 + 1 = 80 + 93 by decide, triRankChunk_add, Nat.zero_add, hTR_v3_0]
  rw [show 93 = 80 + 13 by decide, triRankChunk_add, Nat.zero_add, hTR_v3_1]
  exact hTR_v3_2
private theorem hPK_v3_0 : pluckerChunk 172 52 52 21 224 18 26 cML_v3 rIL_v3 704 40 236 0 0 = (811951, 17880308) := by decide +kernel
private theorem hPK_v3_1 : pluckerChunk 172 52 52 21 224 18 26 cML_v3 rIL_v3 704 40 196 811951 17880308 = (3807035, 119582256) := by decide +kernel
private theorem hPK_v3_2 : pluckerChunk 172 52 52 21 224 18 26 cML_v3 rIL_v3 704 40 156 3807035 119582256 = (5917715, 268809256) := by decide +kernel
private theorem hPK_v3_3 : pluckerChunk 172 52 52 21 224 18 26 cML_v3 rIL_v3 704 40 116 5917715 268809256 = (6902076, 376262546) := by decide +kernel
private theorem hPK_v3_4 : pluckerChunk 172 52 52 21 224 18 26 cML_v3 rIL_v3 704 40 76 6902076 376262546 = (7001916, 390458183) := by decide +kernel
private theorem hPK_v3_5 : pluckerChunk 172 52 52 21 224 18 26 cML_v3 rIL_v3 704 40 36 7001916 390458183 = (7001916, 390458183) := by decide +kernel
private theorem hPK_v3_6 : pluckerChunk 172 52 52 21 224 18 26 cML_v3 rIL_v3 704 36 0 7001916 390458183 = (7001916, 390458183) := by decide +kernel
private theorem hPK_v3 : pluckerUGFast 172 52 52 21 224 18 = (7001916, 390458183) := by
  apply pluckerUGFast_of_chunk hMF_v3 hsB_v3 hML_v3 hRL_v3
  rw [show 52 + 224 = 40 + 236 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_0]
  rw [show 236 = 40 + 196 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_1]
  rw [show 196 = 40 + 156 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_2]
  rw [show 156 = 40 + 116 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_3]
  rw [show 116 = 40 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_4]
  rw [show 76 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_5]
  exact hPK_v3_6

theorem proof9stage3 :
    skewCheck cell9.lo cell9.hi 25000 21 ⟨126, 172, 52, 52, 21, 18, 167⟩ = true := by
  change skewCheck 1761 2030 25000 21 ⟨126, 172, 52, 52, 21, 18, 167⟩ = true
  exact skewCheck_of_vals hTS_v3 hTR_v3 hPK_z3 hPK_v3 (by decide +kernel)

private def cML_z4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 378, 399, 420, 440, 459, 477, 494, 510, 525, 539, 552, 564, 575, 585, 594, 602, 609, 615, 620, 624, 627, 629]
private def rIL_z4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 362, 394, 426, 459, 492, 526, 560, 595]
private theorem hMF_z4 : cFastB 49 49 20 211 49 49 = 630 := by decide +kernel
private theorem hsB_z4 : Nat.sqrt 630 = 25 := by decide +kernel
private theorem hML_z4 : buildCMid 49 49 20 211 (nmin (162 + 1) 49) 0 = cML_z4 := by decide +kernel
private theorem hRL_z4 : buildRInf 20 630 200 1 = rIL_z4 := by decide +kernel
private theorem hPK_z4_0 : pluckerChunk 162 49 49 20 211 20 25 cML_z4 rIL_z4 630 40 220 0 0 = (740551, 17792542) := by decide +kernel
private theorem hPK_z4_1 : pluckerChunk 162 49 49 20 211 20 25 cML_z4 rIL_z4 630 40 180 740551 17792542 = (3178644, 109588363) := by decide +kernel
private theorem hPK_z4_2 : pluckerChunk 162 49 49 20 211 20 25 cML_z4 rIL_z4 630 40 140 3178644 109588363 = (4728444, 226342063) := by decide +kernel
private theorem hPK_z4_3 : pluckerChunk 162 49 49 20 211 20 25 cML_z4 rIL_z4 630 40 100 4728444 226342063 = (5276805, 287980397) := by decide +kernel
private theorem hPK_z4_4 : pluckerChunk 162 49 49 20 211 20 25 cML_z4 rIL_z4 630 40 60 5276805 287980397 = (5286519, 289398437) := by decide +kernel
private theorem hPK_z4_5 : pluckerChunk 162 49 49 20 211 20 25 cML_z4 rIL_z4 630 40 20 5286519 289398437 = (5286519, 289398437) := by decide +kernel
private theorem hPK_z4_6 : pluckerChunk 162 49 49 20 211 20 25 cML_z4 rIL_z4 630 20 0 5286519 289398437 = (5286519, 289398437) := by decide +kernel
private theorem hPK_z4 : pluckerUGFast 162 49 49 20 211 20 = (5286519, 289398437) := by
  apply pluckerUGFast_of_chunk hMF_z4 hsB_z4 hML_z4 hRL_z4
  rw [show 49 + 211 = 40 + 220 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_0]
  rw [show 220 = 40 + 180 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_1]
  rw [show 180 = 40 + 140 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_2]
  rw [show 140 = 40 + 100 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_3]
  rw [show 100 = 40 + 60 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_4]
  rw [show 60 = 40 + 20 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_5]
  exact hPK_z4_6
private def cML_v4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 378, 399, 420, 440, 459, 477, 494, 510, 525, 539, 552, 564, 575, 585, 594, 602, 609, 615, 620, 624, 627, 629]
private def rIL_v4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553, 584, 616]
private theorem hMF_v4 : cFastB 49 49 20 211 49 49 = 630 := by decide +kernel
private theorem hsB_v4 : Nat.sqrt 630 = 25 := by decide +kernel
private theorem hML_v4 : buildCMid 49 49 20 211 (nmin (162 + 1) 49) 0 = cML_v4 := by decide +kernel
private theorem hRL_v4 : buildRInf 16 630 200 1 = rIL_v4 := by decide +kernel
private theorem hTS_v4 : triStatsFast 162 49 49 20 = (87255, 8101380, 2726710) := by decide +kernel
private theorem hTR_v4_0 : triRankChunk 119 49 49 20 80 83 0 = 589571 := by decide +kernel
private theorem hTR_v4_1 : triRankChunk 119 49 49 20 80 3 589571 = 3047356 := by decide +kernel
private theorem hTR_v4_2 : triRankChunk 119 49 49 20 3 0 3047356 = 3048531 := by decide +kernel
private theorem hTR_v4 : triRankFastB 119 162 49 49 20 = 3048531 := by
  apply triRankFastB_of_chunk
  rw [show 162 + 1 = 80 + 83 by decide, triRankChunk_add, Nat.zero_add, hTR_v4_0]
  rw [show 83 = 80 + 3 by decide, triRankChunk_add, Nat.zero_add, hTR_v4_1]
  exact hTR_v4_2
private theorem hPK_v4_0 : pluckerChunk 162 49 49 20 211 16 25 cML_v4 rIL_v4 630 40 220 0 0 = (764351, 15305694) := by decide +kernel
private theorem hPK_v4_1 : pluckerChunk 162 49 49 20 211 16 25 cML_v4 rIL_v4 630 40 180 764351 15305694 = (3307406, 100166889) := by decide +kernel
private theorem hPK_v4_2 : pluckerChunk 162 49 49 20 211 16 25 cML_v4 rIL_v4 630 40 140 3307406 100166889 = (4970166, 218084149) := by decide +kernel
private theorem hPK_v4_3 : pluckerChunk 162 49 49 20 211 16 25 cML_v4 rIL_v4 630 40 100 4970166 218084149 = (5627327, 289387081) := by decide +kernel
private theorem hPK_v4_4 : pluckerChunk 162 49 49 20 211 16 25 cML_v4 rIL_v4 630 40 60 5627327 289387081 = (5653864, 293131978) := by decide +kernel
private theorem hPK_v4_5 : pluckerChunk 162 49 49 20 211 16 25 cML_v4 rIL_v4 630 40 20 5653864 293131978 = (5653864, 293131978) := by decide +kernel
private theorem hPK_v4_6 : pluckerChunk 162 49 49 20 211 16 25 cML_v4 rIL_v4 630 20 0 5653864 293131978 = (5653864, 293131978) := by decide +kernel
private theorem hPK_v4 : pluckerUGFast 162 49 49 20 211 16 = (5653864, 293131978) := by
  apply pluckerUGFast_of_chunk hMF_v4 hsB_v4 hML_v4 hRL_v4
  rw [show 49 + 211 = 40 + 220 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_0]
  rw [show 220 = 40 + 180 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_1]
  rw [show 180 = 40 + 140 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_2]
  rw [show 140 = 40 + 100 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_3]
  rw [show 100 = 40 + 60 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_4]
  rw [show 60 = 40 + 20 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_5]
  exact hPK_v4_6

theorem proof9stage4 :
    skewCheck cell9.lo cell9.hi 25000 20 ⟨119, 162, 49, 49, 20, 16, 167⟩ = true := by
  change skewCheck 1761 2030 25000 20 ⟨119, 162, 49, 49, 20, 16, 167⟩ = true
  exact skewCheck_of_vals hTS_v4 hTR_v4 hPK_z4 hPK_v4 (by decide +kernel)

private def cML_z5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 390, 409, 427, 444, 460, 475, 489, 502, 514, 525, 535, 544, 552, 559, 565, 570, 574, 577, 579]
private def rIL_z5 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454, 486, 519, 552]
private theorem hMF_z5 : cFastB 47 47 19 203 47 47 = 580 := by decide +kernel
private theorem hsB_z5 : Nat.sqrt 580 = 24 := by decide +kernel
private theorem hML_z5 : buildCMid 47 47 19 203 (nmin (156 + 1) 47) 0 = cML_z5 := by decide +kernel
private theorem hRL_z5 : buildRInf 19 580 200 1 = rIL_z5 := by decide +kernel
private theorem hPK_z5_0 : pluckerChunk 156 47 47 19 203 19 24 cML_z5 rIL_z5 580 40 210 0 0 = (710801, 16368546) := by decide +kernel
private theorem hPK_z5_1 : pluckerChunk 156 47 47 19 203 19 24 cML_z5 rIL_z5 580 40 170 710801 16368546 = (2863408, 97697710) := by decide +kernel
private theorem hPK_z5_2 : pluckerChunk 156 47 47 19 203 19 24 cML_z5 rIL_z5 580 40 130 2863408 97697710 = (4156248, 195817790) := by decide +kernel
private theorem hPK_z5_3 : pluckerChunk 156 47 47 19 203 19 24 cML_z5 rIL_z5 580 40 90 4156248 195817790 = (4538573, 238590987) := by decide +kernel
private theorem hPK_z5_4 : pluckerChunk 156 47 47 19 203 19 24 cML_z5 rIL_z5 580 40 50 4538573 238590987 = (4539649, 238749498) := by decide +kernel
private theorem hPK_z5_5 : pluckerChunk 156 47 47 19 203 19 24 cML_z5 rIL_z5 580 40 10 4539649 238749498 = (4539649, 238749498) := by decide +kernel
private theorem hPK_z5_6 : pluckerChunk 156 47 47 19 203 19 24 cML_z5 rIL_z5 580 10 0 4539649 238749498 = (4539649, 238749498) := by decide +kernel
private theorem hPK_z5 : pluckerUGFast 156 47 47 19 203 19 = (4539649, 238749498) := by
  apply pluckerUGFast_of_chunk hMF_z5 hsB_z5 hML_z5 hRL_z5
  rw [show 47 + 203 = 40 + 210 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_0]
  rw [show 210 = 40 + 170 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_1]
  rw [show 170 = 40 + 130 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_2]
  rw [show 130 = 40 + 90 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_3]
  rw [show 90 = 40 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_4]
  rw [show 50 = 40 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_5]
  exact hPK_z5_6
private def cML_v5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 390, 409, 427, 444, 460, 475, 489, 502, 514, 525, 535, 544, 552, 559, 565, 570, 574, 577, 579]
private def rIL_v5 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510, 540, 570]
private theorem hMF_v5 : cFastB 47 47 19 203 47 47 = 580 := by decide +kernel
private theorem hsB_v5 : Nat.sqrt 580 = 24 := by decide +kernel
private theorem hML_v5 : buildCMid 47 47 19 203 (nmin (156 + 1) 47) 0 = cML_v5 := by decide +kernel
private theorem hRL_v5 : buildRInf 15 580 200 1 = rIL_v5 := by decide +kernel
private theorem hTS_v5 : triStatsFast 156 47 47 19 = (77430, 6919400, 2317750) := by decide +kernel
private theorem hTR_v5_0 : triRankChunk 114 47 47 19 80 77 0 = 552528 := by decide +kernel
private theorem hTR_v5_1 : triRankChunk 114 47 47 19 77 0 552528 = 2576379 := by decide +kernel
private theorem hTR_v5 : triRankFastB 114 156 47 47 19 = 2576379 := by
  apply triRankFastB_of_chunk
  rw [show 156 + 1 = 80 + 77 by decide, triRankChunk_add, Nat.zero_add, hTR_v5_0]
  exact hTR_v5_1
private theorem hPK_v5_0 : pluckerChunk 156 47 47 19 203 15 24 cML_v5 rIL_v5 580 40 210 0 0 = (734601, 13976898) := by decide +kernel
private theorem hPK_v5_1 : pluckerChunk 156 47 47 19 203 15 24 cML_v5 rIL_v5 580 40 170 734601 13976898 = (2986057, 89331515) := by decide +kernel
private theorem hPK_v5_2 : pluckerChunk 156 47 47 19 203 15 24 cML_v5 rIL_v5 580 40 130 2986057 89331515 = (4383457, 189209115) := by decide +kernel
private theorem hPK_v5_3 : pluckerChunk 156 47 47 19 203 15 24 cML_v5 rIL_v5 580 40 90 4383457 189209115 = (4860997, 240882204) := by decide +kernel
private theorem hPK_v5_4 : pluckerChunk 156 47 47 19 203 15 24 cML_v5 rIL_v5 580 40 50 4860997 240882204 = (4868057, 241880540) := by decide +kernel
private theorem hPK_v5_5 : pluckerChunk 156 47 47 19 203 15 24 cML_v5 rIL_v5 580 40 10 4868057 241880540 = (4868057, 241880540) := by decide +kernel
private theorem hPK_v5_6 : pluckerChunk 156 47 47 19 203 15 24 cML_v5 rIL_v5 580 10 0 4868057 241880540 = (4868057, 241880540) := by decide +kernel
private theorem hPK_v5 : pluckerUGFast 156 47 47 19 203 15 = (4868057, 241880540) := by
  apply pluckerUGFast_of_chunk hMF_v5 hsB_v5 hML_v5 hRL_v5
  rw [show 47 + 203 = 40 + 210 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_0]
  rw [show 210 = 40 + 170 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_1]
  rw [show 170 = 40 + 130 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_2]
  rw [show 130 = 40 + 90 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_3]
  rw [show 90 = 40 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_4]
  rw [show 50 = 40 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_5]
  exact hPK_v5_6

theorem proof9stage5 :
    skewCheck cell9.lo cell9.hi 25000 19 ⟨114, 156, 47, 47, 19, 15, 169⟩ = true := by
  change skewCheck 1761 2030 25000 19 ⟨114, 156, 47, 47, 19, 15, 169⟩ = true
  exact skewCheck_of_vals hTS_v5 hTR_v5 hPK_z5 hPK_v5 (by decide +kernel)

end Koala7039
