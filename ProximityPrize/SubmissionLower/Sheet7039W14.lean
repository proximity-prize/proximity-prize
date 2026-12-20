import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks
def cell14 : WindowCert :=
  { lo := 2751, hi := 2900
    ones := ![
    ⟨207, 281, 91, 91, 42, 3, 190762⟩,
    ⟨224, 305, 99, 99, 46, 4, 49641⟩,
    ⟨224, 305, 99, 99, 46, 4, 49641⟩,
    ⟨224, 305, 99, 99, 46, 4, 49641⟩,
    ⟨224, 305, 99, 99, 46, 4, 49641⟩,
    ⟨224, 305, 99, 99, 46, 4, 49641⟩,
    ⟨224, 305, 98, 98, 46, 4, 115009⟩,
    ⟨288, 391, 127, 127, 59, 8, 198290⟩,
    ⟨304, 414, 134, 134, 62, 9, 111028⟩,
    ⟨329, 448, 145, 145, 67, 2, 1191⟩]
    h0 := ⟨61, 82, 28, 27, 12, 1, 67⟩
    h1 := ⟨61, 82, 28, 27, 12, 1, 67⟩
    mI := 0
    skI := ⟨61, 186, 59, 59, 27, 157, 2⟩
    mT := 0
    skT := ⟨61, 186, 59, 59, 27, 157, 2⟩
    mU := 0
    skU := ⟨61, 186, 59, 59, 27, 157, 2⟩
  }

private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1175, 1222, 1269, 1316, 1363, 1410, 1457, 1503, 1548, 1592, 1635, 1677, 1718, 1758, 1797, 1835, 1872, 1908, 1943, 1977, 2010, 2042, 2073, 2103, 2132, 2160, 2187, 2213, 2238, 2262, 2285, 2307, 2328, 2348, 2367, 2385, 2402, 2418, 2433, 2447, 2460, 2472, 2483, 2493, 2502, 2510, 2517, 2523, 2528, 2532, 2535, 2537]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266, 1302, 1339, 1376, 1414, 1452, 1491, 1530, 1570, 1610, 1651, 1692, 1734, 1776, 1819, 1862, 1906, 1950, 1995, 2040, 2086, 2132, 2179, 2226, 2274, 2322, 2371, 2420, 2470, 2520]
private theorem hMF_o4 : cFastB 99 99 46 404 99 99 = 2538 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 2538 = 50 := by decide +kernel
private theorem hML_o4 : buildCMid 99 99 46 404 (nmin (305 + 1) 99) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 2538 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 305 99 99 46 = (650997, 114847461, 41677344) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 224 99 99 46 50 256 0 = 318980 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 224 99 99 46 50 206 318980 = 2500991 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 224 99 99 46 50 156 2500991 = 8631331 := by decide +kernel
private theorem hTR_o4_3 : triRankChunk 224 99 99 46 50 106 8631331 = 20511881 := by decide +kernel
private theorem hTR_o4_4 : triRankChunk 224 99 99 46 50 56 20511881 = 36487106 := by decide +kernel
private theorem hTR_o4_5 : triRankChunk 224 99 99 46 50 6 36487106 = 42084814 := by decide +kernel
private theorem hTR_o4_6 : triRankChunk 224 99 99 46 6 0 42084814 = 42097148 := by decide +kernel
private theorem hTR_o4 : triRankFastB 224 305 99 99 46 = 42097148 := by
  apply triRankFastB_of_chunk
  rw [show 305 + 1 = 50 + 256 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 256 = 50 + 206 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  rw [show 206 = 50 + 156 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_2]
  rw [show 156 = 50 + 106 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_3]
  rw [show 106 = 50 + 56 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_4]
  rw [show 56 = 50 + 6 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_5]
  exact hTR_o4_6
private theorem hPK_o4_0 : pluckerChunk 305 99 99 46 404 4 50 cML_o4 rIL_o4 2538 28 475 0 0 = (616920, 4312376) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 305 99 99 46 404 4 50 cML_o4 rIL_o4 2538 28 447 616920 4312376 = (4372301, 40875325) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 305 99 99 46 404 4 50 cML_o4 rIL_o4 2538 28 419 4372301 40875325 = (13711047, 160977196) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 305 99 99 46 404 4 50 cML_o4 rIL_o4 2538 28 391 13711047 160977196 = (29533155, 431552715) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 305 99 99 46 404 4 50 cML_o4 rIL_o4 2538 28 363 29533155 431552715 = (45615380, 918863149) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 305 99 99 46 404 4 50 cML_o4 rIL_o4 2538 28 335 45615380 918863149 = (60164481, 1666825367) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 305 99 99 46 404 4 50 cML_o4 rIL_o4 2538 28 307 60164481 1666825367 = (72829890, 2649948601) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 305 99 99 46 404 4 50 cML_o4 rIL_o4 2538 28 279 72829890 2649948601 = (83509594, 3775862495) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 305 99 99 46 404 4 50 cML_o4 rIL_o4 2538 28 251 83509594 3775862495 = (92199506, 4933743989) := by decide +kernel
private theorem hPK_o4_9 : pluckerChunk 305 99 99 46 404 4 50 cML_o4 rIL_o4 2538 28 223 92199506 4933743989 = (98899626, 6012164731) := by decide +kernel
private theorem hPK_o4_10 : pluckerChunk 305 99 99 46 404 4 50 cML_o4 rIL_o4 2538 28 195 98899626 6012164731 = (103610103, 6899726765) := by decide +kernel
private theorem hPK_o4_11 : pluckerChunk 305 99 99 46 404 4 50 cML_o4 rIL_o4 2538 28 167 103610103 6899726765 = (106388319, 7498221239) := by decide +kernel
private theorem hPK_o4_12 : pluckerChunk 305 99 99 46 404 4 50 cML_o4 rIL_o4 2538 28 139 106388319 7498221239 = (107558159, 7781669676) := by decide +kernel
private theorem hPK_o4_13 : pluckerChunk 305 99 99 46 404 4 50 cML_o4 rIL_o4 2538 28 111 107558159 7781669676 = (107756231, 7835007400) := by decide +kernel
private theorem hPK_o4_14 : pluckerChunk 305 99 99 46 404 4 50 cML_o4 rIL_o4 2538 28 83 107756231 7835007400 = (107756249, 7835012851) := by decide +kernel
private theorem hPK_o4_15 : pluckerChunk 305 99 99 46 404 4 50 cML_o4 rIL_o4 2538 28 55 107756249 7835012851 = (107756249, 7835012851) := by decide +kernel
private theorem hPK_o4_16 : pluckerChunk 305 99 99 46 404 4 50 cML_o4 rIL_o4 2538 28 27 107756249 7835012851 = (107756249, 7835012851) := by decide +kernel
private theorem hPK_o4_17 : pluckerChunk 305 99 99 46 404 4 50 cML_o4 rIL_o4 2538 27 0 107756249 7835012851 = (107756249, 7835012851) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 305 99 99 46 404 4 = (107756249, 7835012851) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 99 + 404 = 28 + 475 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 475 = 28 + 447 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 447 = 28 + 419 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 419 = 28 + 391 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 391 = 28 + 363 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 363 = 28 + 335 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 335 = 28 + 307 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 307 = 28 + 279 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  rw [show 279 = 28 + 251 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_8]
  rw [show 251 = 28 + 223 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_9]
  rw [show 223 = 28 + 195 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_10]
  rw [show 195 = 28 + 167 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_11]
  rw [show 167 = 28 + 139 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_12]
  rw [show 139 = 28 + 111 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_13]
  rw [show 111 = 28 + 83 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_14]
  rw [show 83 = 28 + 55 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_15]
  rw [show 55 = 28 + 27 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_16]
  exact hPK_o4_17
private theorem row_o4_ok : rowCheck cell14.lo cell14.hi 1 (cell14.ones 4) = true := by
  change rowCheck 2751 2900 1 ⟨224, 305, 99, 99, 46, 4, 49641⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

private def cML_o0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 989, 1032, 1075, 1118, 1161, 1204, 1247, 1289, 1330, 1370, 1409, 1447, 1484, 1520, 1555, 1589, 1622, 1654, 1685, 1715, 1744, 1772, 1799, 1825, 1850, 1874, 1897, 1919, 1940, 1960, 1979, 1997, 2014, 2030, 2045, 2059, 2072, 2084, 2095, 2105, 2114, 2122, 2129, 2135, 2140, 2144, 2147, 2149]
private def rIL_o0 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138, 1172, 1207, 1242, 1278, 1314, 1351, 1388, 1426, 1464, 1503, 1542, 1582, 1622, 1663, 1704, 1746, 1788, 1831, 1874, 1918, 1962, 2007, 2052, 2098, 2144]
private theorem hMF_o0 : cFastB 91 91 42 372 91 91 = 2150 := by decide +kernel
private theorem hsB_o0 : Nat.sqrt 2150 = 46 := by decide +kernel
private theorem hML_o0 : buildCMid 91 91 42 372 (nmin (281 + 1) 91) 0 = cML_o0 := by decide +kernel
private theorem hRL_o0 : buildRInf 3 2150 200 1 = rIL_o0 := by decide +kernel
private theorem hTS_o0 : triStatsFast 281 91 91 42 = (508475, 82619125, 29902544) := by decide +kernel
private theorem hTR_o0_0 : triRankChunk 207 91 91 42 80 202 0 = 1196041 := by decide +kernel
private theorem hTR_o0_1 : triRankChunk 207 91 91 42 80 122 1196041 = 9791744 := by decide +kernel
private theorem hTR_o0_2 : triRankChunk 207 91 91 42 80 42 9791744 = 28200728 := by decide +kernel
private theorem hTR_o0_3 : triRankChunk 207 91 91 42 42 0 28200728 = 30534983 := by decide +kernel
private theorem hTR_o0 : triRankFastB 207 281 91 91 42 = 30534983 := by
  apply triRankFastB_of_chunk
  rw [show 281 + 1 = 80 + 202 by decide, triRankChunk_add, Nat.zero_add, hTR_o0_0]
  rw [show 202 = 80 + 122 by decide, triRankChunk_add, Nat.zero_add, hTR_o0_1]
  rw [show 122 = 80 + 42 by decide, triRankChunk_add, Nat.zero_add, hTR_o0_2]
  exact hTR_o0_3
private theorem hPK_o0_0 : pluckerChunk 281 91 91 42 372 3 46 cML_o0 rIL_o0 2150 40 423 0 0 = (1549751, 10845679) := by decide +kernel
private theorem hPK_o0_1 : pluckerChunk 281 91 91 42 372 3 46 cML_o0 rIL_o0 2150 40 383 1549751 10845679 = (10920391, 113641349) := by decide +kernel
private theorem hPK_o0_2 : pluckerChunk 281 91 91 42 372 3 46 cML_o0 rIL_o0 2150 40 343 10920391 113641349 = (29077456, 460544585) := by decide +kernel
private theorem hPK_o0_3 : pluckerChunk 281 91 91 42 372 3 46 cML_o0 rIL_o0 2150 40 303 29077456 460544585 = (45537413, 1193500261) := by decide +kernel
private theorem hPK_o0_4 : pluckerChunk 281 91 91 42 372 3 46 cML_o0 rIL_o0 2150 40 263 45537413 1193500261 = (58742228, 2273358622) := by decide +kernel
private theorem hPK_o0_5 : pluckerChunk 281 91 91 42 372 3 46 cML_o0 rIL_o0 2150 40 223 58742228 2273358622 = (68508228, 3458381122) := by decide +kernel
private theorem hPK_o0_6 : pluckerChunk 281 91 91 42 372 3 46 cML_o0 rIL_o0 2150 40 183 68508228 3458381122 = (74834229, 4473523805) := by decide +kernel
private theorem hPK_o0_7 : pluckerChunk 281 91 91 42 372 3 46 cML_o0 rIL_o0 2150 40 143 74834229 4473523805 = (77823319, 5066218801) := by decide +kernel
private theorem hPK_o0_8 : pluckerChunk 281 91 91 42 372 3 46 cML_o0 rIL_o0 2150 40 103 77823319 5066218801 = (78410409, 5203471269) := by decide +kernel
private theorem hPK_o0_9 : pluckerChunk 281 91 91 42 372 3 46 cML_o0 rIL_o0 2150 40 63 78410409 5203471269 = (78410928, 5203613383) := by decide +kernel
private theorem hPK_o0_10 : pluckerChunk 281 91 91 42 372 3 46 cML_o0 rIL_o0 2150 40 23 78410928 5203613383 = (78410928, 5203613383) := by decide +kernel
private theorem hPK_o0_11 : pluckerChunk 281 91 91 42 372 3 46 cML_o0 rIL_o0 2150 23 0 78410928 5203613383 = (78410928, 5203613383) := by decide +kernel
private theorem hPK_o0 : pluckerUGFast 281 91 91 42 372 3 = (78410928, 5203613383) := by
  apply pluckerUGFast_of_chunk hMF_o0 hsB_o0 hML_o0 hRL_o0
  rw [show 91 + 372 = 40 + 423 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_0]
  rw [show 423 = 40 + 383 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_1]
  rw [show 383 = 40 + 343 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_2]
  rw [show 343 = 40 + 303 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_3]
  rw [show 303 = 40 + 263 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_4]
  rw [show 263 = 40 + 223 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_5]
  rw [show 223 = 40 + 183 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_6]
  rw [show 183 = 40 + 143 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_7]
  rw [show 143 = 40 + 103 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_8]
  rw [show 103 = 40 + 63 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_9]
  rw [show 63 = 40 + 23 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_10]
  exact hPK_o0_11
private theorem row_o0_ok : rowCheck cell14.lo cell14.hi 1 (cell14.ones 0) = true := by
  change rowCheck 2751 2900 1 ⟨207, 281, 91, 91, 42, 3, 190762⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1175, 1222, 1269, 1316, 1363, 1410, 1456, 1501, 1545, 1588, 1630, 1671, 1711, 1750, 1788, 1825, 1861, 1896, 1930, 1963, 1995, 2026, 2056, 2085, 2113, 2140, 2166, 2191, 2215, 2238, 2260, 2281, 2301, 2320, 2338, 2355, 2371, 2386, 2400, 2413, 2425, 2436, 2446, 2455, 2463, 2470, 2476, 2481, 2485, 2488, 2490]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266, 1302, 1339, 1376, 1414, 1452, 1491, 1530, 1570, 1610, 1651, 1692, 1734, 1776, 1819, 1862, 1906, 1950, 1995, 2040, 2086, 2132, 2179, 2226, 2274, 2322, 2371, 2420, 2470]
private theorem hMF_o6 : cFastB 98 98 46 403 98 98 = 2491 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 2491 = 49 := by decide +kernel
private theorem hML_o6 : buildCMid 98 98 46 403 (nmin (305 + 1) 98) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 4 2491 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 305 98 98 46 = (640187, 112792480, 40607154) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 224 98 98 46 50 256 0 = 301550 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 224 98 98 46 50 206 301550 = 2420464 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 224 98 98 46 50 156 2420464 = 8421413 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 224 98 98 46 50 106 8421413 = 20080423 := by decide +kernel
private theorem hTR_o6_4 : triRankChunk 224 98 98 46 50 56 20080423 = 35864107 := by decide +kernel
private theorem hTR_o6_5 : triRankChunk 224 98 98 46 50 6 35864107 = 41460797 := by decide +kernel
private theorem hTR_o6_6 : triRankChunk 224 98 98 46 6 0 41460797 = 41473131 := by decide +kernel
private theorem hTR_o6 : triRankFastB 224 305 98 98 46 = 41473131 := by
  apply triRankFastB_of_chunk
  rw [show 305 + 1 = 50 + 256 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 256 = 50 + 206 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 206 = 50 + 156 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  rw [show 156 = 50 + 106 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_3]
  rw [show 106 = 50 + 56 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_4]
  rw [show 56 = 50 + 6 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_5]
  exact hTR_o6_6
private theorem hPK_o6_0 : pluckerChunk 305 98 98 46 403 4 49 cML_o6 rIL_o6 2491 28 473 0 0 = (616920, 4312376) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 305 98 98 46 403 4 49 cML_o6 rIL_o6 2491 28 445 616920 4312376 = (4372301, 40875325) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 305 98 98 46 403 4 49 cML_o6 rIL_o6 2491 28 417 4372301 40875325 = (13711047, 160977196) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 305 98 98 46 403 4 49 cML_o6 rIL_o6 2491 28 389 13711047 160977196 = (29392625, 431444690) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 305 98 98 46 403 4 49 cML_o6 rIL_o6 2491 28 361 29392625 431444690 = (45172174, 918124574) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 305 98 98 46 403 4 49 cML_o6 rIL_o6 2491 28 333 45172174 918124574 = (59422882, 1663482858) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 305 98 98 46 403 4 49 cML_o6 rIL_o6 2491 28 305 59422882 1663482858 = (71812074, 2638731501) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 305 98 98 46 403 4 49 cML_o6 rIL_o6 2491 28 277 71812074 2638731501 = (82251104, 3750931205) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 305 98 98 46 403 4 49 cML_o6 rIL_o6 2491 28 249 82251104 3750931205 = (90737190, 4891127549) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 305 98 98 46 403 4 49 cML_o6 rIL_o6 2491 28 221 90737190 4891127549 = (97270332, 5949955669) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 305 98 98 46 403 4 49 cML_o6 rIL_o6 2491 28 193 97270332 5949955669 = (101850679, 6818081246) := by decide +kernel
private theorem hPK_o6_11 : pluckerChunk 305 98 98 46 403 4 49 cML_o6 rIL_o6 2491 28 165 101850679 6818081246 = (104535613, 7399418676) := by decide +kernel
private theorem hPK_o6_12 : pluckerChunk 305 98 98 46 403 4 49 cML_o6 rIL_o6 2491 28 137 104535613 7399418676 = (105649019, 7670383626) := by decide +kernel
private theorem hPK_o6_13 : pluckerChunk 305 98 98 46 403 4 49 cML_o6 rIL_o6 2491 28 109 105649019 7670383626 = (105827505, 7718617724) := by decide +kernel
private theorem hPK_o6_14 : pluckerChunk 305 98 98 46 403 4 49 cML_o6 rIL_o6 2491 28 81 105827505 7718617724 = (105827505, 7718617724) := by decide +kernel
private theorem hPK_o6_15 : pluckerChunk 305 98 98 46 403 4 49 cML_o6 rIL_o6 2491 28 53 105827505 7718617724 = (105827505, 7718617724) := by decide +kernel
private theorem hPK_o6_16 : pluckerChunk 305 98 98 46 403 4 49 cML_o6 rIL_o6 2491 28 25 105827505 7718617724 = (105827505, 7718617724) := by decide +kernel
private theorem hPK_o6_17 : pluckerChunk 305 98 98 46 403 4 49 cML_o6 rIL_o6 2491 25 0 105827505 7718617724 = (105827505, 7718617724) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 305 98 98 46 403 4 = (105827505, 7718617724) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 98 + 403 = 28 + 473 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 473 = 28 + 445 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 445 = 28 + 417 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 417 = 28 + 389 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 389 = 28 + 361 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 361 = 28 + 333 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 333 = 28 + 305 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 305 = 28 + 277 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 277 = 28 + 249 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 249 = 28 + 221 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  rw [show 221 = 28 + 193 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_10]
  rw [show 193 = 28 + 165 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_11]
  rw [show 165 = 28 + 137 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_12]
  rw [show 137 = 28 + 109 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_13]
  rw [show 109 = 28 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_14]
  rw [show 81 = 28 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_15]
  rw [show 53 = 28 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_16]
  exact hPK_o6_17
private theorem row_o6_ok : rowCheck cell14.lo cell14.hi 1 (cell14.ones 6) = true := by
  change rowCheck 2751 2900 1 ⟨224, 305, 98, 98, 46, 4, 115009⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1890, 1950, 2010, 2070, 2130, 2190, 2250, 2310, 2370, 2429, 2487, 2544, 2600, 2655, 2709, 2762, 2814, 2865, 2915, 2964, 3012, 3059, 3105, 3150, 3194, 3237, 3279, 3320, 3360, 3399, 3437, 3474, 3510, 3545, 3579, 3612, 3644, 3675, 3705, 3734, 3762, 3789, 3815, 3840, 3864, 3887, 3909, 3930, 3950, 3969, 3987, 4004, 4020, 4035, 4049, 4062, 4074, 4085, 4095, 4104, 4112, 4119, 4125, 4130, 4134, 4137, 4139]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101, 2148, 2196, 2244, 2293, 2342, 2392, 2442, 2493, 2544, 2596, 2648, 2701, 2754, 2808, 2862, 2917, 2972, 3028, 3084, 3141, 3198, 3256, 3314, 3373, 3432, 3492, 3552, 3613, 3674, 3736, 3798, 3861, 3924, 3988, 4052, 4117]
private theorem hMF_o7 : cFastB 127 127 59 518 127 127 = 4140 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 4140 = 64 := by decide +kernel
private theorem hML_o7 : buildCMid 127 127 59 518 (nmin (391 + 1) 127) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 8 4140 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 391 127 127 59 = (1359990, 307615800, 111772500) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 288 127 127 59 50 342 0 = 444373 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 288 127 127 59 50 292 444373 = 3229098 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 288 127 127 59 50 242 3229098 = 11000698 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 288 127 127 59 50 192 11000698 = 26425946 := by decide +kernel
private theorem hTR_o7_4 : triRankChunk 288 127 127 59 50 142 26425946 = 51591846 := by decide +kernel
private theorem hTR_o7_5 : triRankChunk 288 127 127 59 50 92 51591846 = 85635471 := by decide +kernel
private theorem hTR_o7_6 : triRankChunk 288 127 127 59 50 42 85635471 = 109993647 := by decide +kernel
private theorem hTR_o7_7 : triRankChunk 288 127 127 59 42 0 109993647 = 113400666 := by decide +kernel
private theorem hTR_o7 : triRankFastB 288 391 127 127 59 = 113400666 := by
  apply triRankFastB_of_chunk
  rw [show 391 + 1 = 50 + 342 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 342 = 50 + 292 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 292 = 50 + 242 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  rw [show 242 = 50 + 192 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_3]
  rw [show 192 = 50 + 142 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_4]
  rw [show 142 = 50 + 92 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_5]
  rw [show 92 = 50 + 42 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_6]
  exact hTR_o7_7
private theorem hPK_o7_0 : pluckerChunk 391 127 127 59 518 8 64 cML_o7 rIL_o7 4140 28 617 0 0 = (791990, 8702136) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 391 127 127 59 518 8 64 cML_o7 rIL_o7 4140 28 589 791990 8702136 = (5670689, 75635943) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 391 127 127 59 518 8 64 cML_o7 rIL_o7 4140 28 561 5670689 75635943 = (17981033, 282570122) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 391 127 127 59 518 8 64 cML_o7 rIL_o7 4140 28 533 17981033 282570122 = (40504523, 733765291) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 391 127 127 59 518 8 64 cML_o7 rIL_o7 4140 28 505 40504523 733765291 = (73834736, 1548311079) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 391 127 127 59 518 8 64 cML_o7 rIL_o7 4140 28 477 73834736 1548311079 = (107523648, 2833342262) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 391 127 127 59 518 8 64 cML_o7 rIL_o7 4140 28 449 107523648 2833342262 = (138792049, 4666246372) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 391 127 127 59 518 8 64 cML_o7 rIL_o7 4140 28 421 138792049 4666246372 = (167121204, 7036224578) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 391 127 127 59 518 8 64 cML_o7 rIL_o7 4140 28 393 167121204 7036224578 = (192252931, 9828305915) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 391 127 127 59 518 8 64 cML_o7 rIL_o7 4140 28 365 192252931 9828305915 = (214139103, 12870627295) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 391 127 127 59 518 8 64 cML_o7 rIL_o7 4140 28 337 214139103 12870627295 = (232779515, 15981460867) := by decide +kernel
private theorem hPK_o7_11 : pluckerChunk 391 127 127 59 518 8 64 cML_o7 rIL_o7 4140 28 309 232779515 15981460867 = (248174167, 18979044071) := by decide +kernel
private theorem hPK_o7_12 : pluckerChunk 391 127 127 59 518 8 64 cML_o7 rIL_o7 4140 28 281 248174167 18979044071 = (260323059, 21681614347) := by decide +kernel
private theorem hPK_o7_13 : pluckerChunk 391 127 127 59 518 8 64 cML_o7 rIL_o7 4140 28 253 260323059 21681614347 = (269226601, 23907518195) := by decide +kernel
private theorem hPK_o7_14 : pluckerChunk 391 127 127 59 518 8 64 cML_o7 rIL_o7 4140 28 225 269226601 23907518195 = (274973293, 25500807645) := by decide +kernel
private theorem hPK_o7_15 : pluckerChunk 391 127 127 59 518 8 64 cML_o7 rIL_o7 4140 28 197 274973293 25500807645 = (277986569, 26418523918) := by decide +kernel
private theorem hPK_o7_16 : pluckerChunk 391 127 127 59 518 8 64 cML_o7 rIL_o7 4140 28 169 277986569 26418523918 = (279012797, 26760156813) := by decide +kernel
private theorem hPK_o7_17 : pluckerChunk 391 127 127 59 518 8 64 cML_o7 rIL_o7 4140 28 141 279012797 26760156813 = (279100777, 26791980971) := by decide +kernel
private theorem hPK_o7_18 : pluckerChunk 391 127 127 59 518 8 64 cML_o7 rIL_o7 4140 28 113 279100777 26791980971 = (279100777, 26791980971) := by decide +kernel
private theorem hPK_o7_19 : pluckerChunk 391 127 127 59 518 8 64 cML_o7 rIL_o7 4140 28 85 279100777 26791980971 = (279100777, 26791980971) := by decide +kernel
private theorem hPK_o7_20 : pluckerChunk 391 127 127 59 518 8 64 cML_o7 rIL_o7 4140 28 57 279100777 26791980971 = (279100777, 26791980971) := by decide +kernel
private theorem hPK_o7_21 : pluckerChunk 391 127 127 59 518 8 64 cML_o7 rIL_o7 4140 28 29 279100777 26791980971 = (279100777, 26791980971) := by decide +kernel
private theorem hPK_o7_22 : pluckerChunk 391 127 127 59 518 8 64 cML_o7 rIL_o7 4140 28 1 279100777 26791980971 = (279100777, 26791980971) := by decide +kernel
private theorem hPK_o7_23 : pluckerChunk 391 127 127 59 518 8 64 cML_o7 rIL_o7 4140 1 0 279100777 26791980971 = (279100777, 26791980971) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 391 127 127 59 518 8 = (279100777, 26791980971) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 127 + 518 = 28 + 617 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 617 = 28 + 589 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 589 = 28 + 561 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 561 = 28 + 533 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 533 = 28 + 505 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 505 = 28 + 477 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 477 = 28 + 449 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 449 = 28 + 421 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 421 = 28 + 393 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 393 = 28 + 365 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  rw [show 365 = 28 + 337 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_10]
  rw [show 337 = 28 + 309 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_11]
  rw [show 309 = 28 + 281 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_12]
  rw [show 281 = 28 + 253 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_13]
  rw [show 253 = 28 + 225 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_14]
  rw [show 225 = 28 + 197 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_15]
  rw [show 197 = 28 + 169 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_16]
  rw [show 169 = 28 + 141 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_17]
  rw [show 141 = 28 + 113 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_18]
  rw [show 113 = 28 + 85 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_19]
  rw [show 85 = 28 + 57 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_20]
  rw [show 57 = 28 + 29 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_21]
  rw [show 29 = 28 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_22]
  exact hPK_o7_23
private theorem row_o7_ok : rowCheck cell14.lo cell14.hi 1 (cell14.ones 7) = true := by
  change rowCheck 2751 2900 1 ⟨288, 391, 127, 127, 59, 8, 198290⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2079, 2142, 2205, 2268, 2331, 2394, 2457, 2520, 2583, 2646, 2708, 2769, 2829, 2888, 2946, 3003, 3059, 3114, 3168, 3221, 3273, 3324, 3374, 3423, 3471, 3518, 3564, 3609, 3653, 3696, 3738, 3779, 3819, 3858, 3896, 3933, 3969, 4004, 4038, 4071, 4103, 4134, 4164, 4193, 4221, 4248, 4274, 4299, 4323, 4346, 4368, 4389, 4409, 4428, 4446, 4463, 4479, 4494, 4508, 4521, 4533, 4544, 4554, 4563, 4571, 4578, 4584, 4589, 4593, 4596, 4598]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306, 327, 349, 371, 394, 417, 441, 465, 490, 515, 541, 567, 594, 621, 649, 677, 706, 735, 765, 795, 826, 857, 889, 921, 954, 987, 1021, 1055, 1090, 1125, 1161, 1197, 1234, 1271, 1309, 1347, 1386, 1425, 1465, 1505, 1546, 1587, 1629, 1671, 1714, 1757, 1801, 1845, 1890, 1935, 1981, 2027, 2074, 2121, 2169, 2217, 2266, 2315, 2365, 2415, 2466, 2517, 2569, 2621, 2674, 2727, 2781, 2835, 2890, 2945, 3001, 3057, 3114, 3171, 3229, 3287, 3346, 3405, 3465, 3525, 3586, 3647, 3709, 3771, 3834, 3897, 3961, 4025, 4090, 4155, 4221, 4287, 4354, 4421, 4489, 4557]
private theorem hMF_o8 : cFastB 134 134 62 548 134 134 = 4599 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 4599 = 67 := by decide +kernel
private theorem hML_o8 : buildCMid 134 134 62 548 (nmin (414 + 1) 134) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 9 4599 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 414 134 134 62 = (1600452, 383127360, 138782532) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 304 134 134 62 50 365 0 = 444716 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 304 134 134 62 50 315 444716 = 3268196 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 304 134 134 62 50 265 3268196 = 11245435 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 304 134 134 62 50 215 11245435 = 27202881 := by decide +kernel
private theorem hTR_o8_4 : triRankChunk 304 134 134 62 50 165 27202881 = 53596896 := by decide +kernel
private theorem hTR_o8_5 : triRankChunk 304 134 134 62 50 115 53596896 = 91178286 := by decide +kernel
private theorem hTR_o8_6 : triRankChunk 304 134 134 62 50 65 91178286 = 128072850 := by decide +kernel
private theorem hTR_o8_7 : triRankChunk 304 134 134 62 50 15 128072850 = 140135989 := by decide +kernel
private theorem hTR_o8_8 : triRankChunk 304 134 134 62 15 0 140135989 = 140335569 := by decide +kernel
private theorem hTR_o8 : triRankFastB 304 414 134 134 62 = 140335569 := by
  apply triRankFastB_of_chunk
  rw [show 414 + 1 = 50 + 365 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 365 = 50 + 315 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 315 = 50 + 265 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  rw [show 265 = 50 + 215 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_3]
  rw [show 215 = 50 + 165 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_4]
  rw [show 165 = 50 + 115 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_5]
  rw [show 115 = 50 + 65 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_6]
  rw [show 65 = 50 + 15 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_7]
  exact hTR_o8_8
private theorem hPK_o8_0 : pluckerChunk 414 134 134 62 548 9 67 cML_o8 rIL_o8 4599 28 654 0 0 = (838960, 10056776) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 414 134 134 62 548 9 67 cML_o8 rIL_o8 4599 28 626 838960 10056776 = (6019037, 86288774) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 414 134 134 62 548 9 67 cML_o8 rIL_o8 4599 28 598 6019037 86288774 = (19126639, 319604959) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 414 134 134 62 548 9 67 cML_o8 rIL_o8 4599 28 570 19126639 319604959 = (43184739, 825096524) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 414 134 134 62 548 9 67 cML_o8 rIL_o8 4599 28 542 43184739 825096524 = (80253309, 1735727319) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 414 134 134 62 548 9 67 cML_o8 rIL_o8 4599 28 514 80253309 1735727319 = (120505202, 3177153927) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 414 134 134 62 548 9 67 cML_o8 rIL_o8 4599 28 486 120505202 3177153927 = (158253616, 5248325078) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 414 134 134 62 548 9 67 cML_o8 rIL_o8 4599 28 458 158253616 5248325078 = (192888322, 7974048057) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 414 134 134 62 548 9 67 cML_o8 rIL_o8 4599 28 430 192888322 7974048057 = (224042301, 11261828337) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 414 134 134 62 548 9 67 cML_o8 rIL_o8 4599 28 402 224042301 11261828337 = (251595799, 14937806447) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 414 134 134 62 548 9 67 cML_o8 rIL_o8 4599 28 374 251595799 14937806447 = (275543681, 18801068829) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 414 134 134 62 548 9 67 cML_o8 rIL_o8 4599 28 346 275543681 18801068829 = (295885947, 22649700987) := by decide +kernel
private theorem hPK_o8_12 : pluckerChunk 414 134 134 62 548 9 67 cML_o8 rIL_o8 4599 28 318 295885947 22649700987 = (312622597, 26281788425) := by decide +kernel
private theorem hPK_o8_13 : pluckerChunk 414 134 134 62 548 9 67 cML_o8 rIL_o8 4599 28 290 312622597 26281788425 = (325753631, 29495416647) := by decide +kernel
private theorem hPK_o8_14 : pluckerChunk 414 134 134 62 548 9 67 cML_o8 rIL_o8 4599 28 262 325753631 29495416647 = (335282178, 32089572057) := by decide +kernel
private theorem hPK_o8_15 : pluckerChunk 414 134 134 62 548 9 67 cML_o8 rIL_o8 4599 28 234 335282178 32089572057 = (341360166, 33910077721) := by decide +kernel
private theorem hPK_o8_16 : pluckerChunk 414 134 134 62 548 9 67 cML_o8 rIL_o8 4599 28 206 341360166 33910077721 = (344505602, 34938661454) := by decide +kernel
private theorem hPK_o8_17 : pluckerChunk 414 134 134 62 548 9 67 cML_o8 rIL_o8 4599 28 178 344505602 34938661454 = (345552662, 35311154197) := by decide +kernel
private theorem hPK_o8_18 : pluckerChunk 414 134 134 62 548 9 67 cML_o8 rIL_o8 4599 28 150 345552662 35311154197 = (345636002, 35343244390) := by decide +kernel
private theorem hPK_o8_19 : pluckerChunk 414 134 134 62 548 9 67 cML_o8 rIL_o8 4599 28 122 345636002 35343244390 = (345636002, 35343244390) := by decide +kernel
private theorem hPK_o8_20 : pluckerChunk 414 134 134 62 548 9 67 cML_o8 rIL_o8 4599 28 94 345636002 35343244390 = (345636002, 35343244390) := by decide +kernel
private theorem hPK_o8_21 : pluckerChunk 414 134 134 62 548 9 67 cML_o8 rIL_o8 4599 28 66 345636002 35343244390 = (345636002, 35343244390) := by decide +kernel
private theorem hPK_o8_22 : pluckerChunk 414 134 134 62 548 9 67 cML_o8 rIL_o8 4599 28 38 345636002 35343244390 = (345636002, 35343244390) := by decide +kernel
private theorem hPK_o8_23 : pluckerChunk 414 134 134 62 548 9 67 cML_o8 rIL_o8 4599 28 10 345636002 35343244390 = (345636002, 35343244390) := by decide +kernel
private theorem hPK_o8_24 : pluckerChunk 414 134 134 62 548 9 67 cML_o8 rIL_o8 4599 10 0 345636002 35343244390 = (345636002, 35343244390) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 414 134 134 62 548 9 = (345636002, 35343244390) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 134 + 548 = 28 + 654 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 654 = 28 + 626 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 626 = 28 + 598 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 598 = 28 + 570 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 570 = 28 + 542 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 542 = 28 + 514 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 514 = 28 + 486 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 486 = 28 + 458 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 458 = 28 + 430 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 430 = 28 + 402 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 402 = 28 + 374 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  rw [show 374 = 28 + 346 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_11]
  rw [show 346 = 28 + 318 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_12]
  rw [show 318 = 28 + 290 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_13]
  rw [show 290 = 28 + 262 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_14]
  rw [show 262 = 28 + 234 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_15]
  rw [show 234 = 28 + 206 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_16]
  rw [show 206 = 28 + 178 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_17]
  rw [show 178 = 28 + 150 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_18]
  rw [show 150 = 28 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_19]
  rw [show 122 = 28 + 94 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_20]
  rw [show 94 = 28 + 66 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_21]
  rw [show 66 = 28 + 38 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_22]
  rw [show 38 = 28 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_23]
  exact hPK_o8_24
private theorem row_o8_ok : rowCheck cell14.lo cell14.hi 1 (cell14.ones 8) = true := by
  change rowCheck 2751 2900 1 ⟨304, 414, 134, 134, 62, 9, 111028⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2080, 2145, 2211, 2278, 2346, 2414, 2482, 2550, 2618, 2686, 2754, 2822, 2890, 2958, 3026, 3094, 3161, 3227, 3292, 3356, 3419, 3481, 3542, 3602, 3661, 3719, 3776, 3832, 3887, 3941, 3994, 4046, 4097, 4147, 4196, 4244, 4291, 4337, 4382, 4426, 4469, 4511, 4552, 4592, 4631, 4669, 4706, 4742, 4777, 4811, 4844, 4876, 4907, 4937, 4966, 4994, 5021, 5047, 5072, 5096, 5119, 5141, 5162, 5182, 5201, 5219, 5236, 5252, 5267, 5281, 5294, 5306, 5317, 5327, 5336, 5344, 5351, 5357, 5362, 5366, 5369, 5371]
private def rIL_o9 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891, 921, 952, 983, 1015, 1047, 1080, 1113, 1147, 1181, 1216, 1251, 1287, 1323, 1360, 1397, 1435, 1473, 1512, 1551, 1591, 1631, 1672, 1713, 1755, 1797, 1840, 1883, 1927, 1971, 2016, 2061, 2107, 2153, 2200, 2247, 2295, 2343, 2392, 2441, 2491, 2541, 2592, 2643, 2695, 2747, 2800, 2853, 2907, 2961, 3016, 3071, 3127, 3183, 3240, 3297, 3355, 3413, 3472, 3531, 3591, 3651, 3712, 3773, 3835, 3897, 3960, 4023, 4087, 4151, 4216, 4281, 4347, 4413, 4480, 4547, 4615, 4683, 4752, 4821, 4891, 4961, 5032, 5103, 5175, 5247, 5320]
private theorem hMF_o9 : cFastB 145 145 67 593 145 145 = 5372 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 5372 = 73 := by decide +kernel
private theorem hML_o9 : buildCMid 145 145 67 593 (nmin (448 + 1) 145) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 2 5372 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 448 145 145 67 = (2022558, 523939218, 189801804) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 329 145 145 67 50 399 0 = 492545 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 329 145 145 67 50 349 492545 = 3523840 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 329 145 145 67 50 299 3523840 = 12075840 := by decide +kernel
private theorem hTR_o9_3 : triRankChunk 329 145 145 67 50 249 12075840 = 29209925 := by decide +kernel
private theorem hTR_o9_4 : triRankChunk 329 145 145 67 50 199 29209925 = 57817436 := by decide +kernel
private theorem hTR_o9_5 : triRankChunk 329 145 145 67 50 149 57817436 = 99585741 := by decide +kernel
private theorem hTR_o9_6 : triRankChunk 329 145 145 67 50 99 99585741 = 150999541 := by decide +kernel
private theorem hTR_o9_7 : triRankChunk 329 145 145 67 50 49 150999541 = 185812580 := by decide +kernel
private theorem hTR_o9_8 : triRankChunk 329 145 145 67 49 0 185812580 = 191914305 := by decide +kernel
private theorem hTR_o9 : triRankFastB 329 448 145 145 67 = 191914305 := by
  apply triRankFastB_of_chunk
  rw [show 448 + 1 = 50 + 399 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 399 = 50 + 349 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  rw [show 349 = 50 + 299 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_2]
  rw [show 299 = 50 + 249 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_3]
  rw [show 249 = 50 + 199 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_4]
  rw [show 199 = 50 + 149 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_5]
  rw [show 149 = 50 + 99 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_6]
  rw [show 99 = 50 + 49 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_7]
  exact hTR_o9_8
private theorem hPK_o9_0 : pluckerChunk 448 145 145 67 593 2 73 cML_o9 rIL_o9 5372 28 710 0 0 = (926495, 4619886) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 448 145 145 67 593 2 73 cML_o9 rIL_o9 5372 28 682 926495 4619886 = (6668231, 48896058) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 448 145 145 67 593 2 73 cML_o9 rIL_o9 5372 28 654 6668231 48896058 = (21261632, 206282897) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 448 145 145 67 593 2 73 cML_o9 rIL_o9 5372 28 626 21261632 206282897 = (48179687, 582561220) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 448 145 145 67 593 2 73 cML_o9 rIL_o9 5372 28 598 48179687 582561220 = (90327012, 1309939425) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 448 145 145 67 593 2 73 cML_o9 rIL_o9 5372 28 570 90327012 1309939425 = (143240234, 2535935235) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 448 145 145 67 593 2 73 cML_o9 rIL_o9 5372 28 542 143240234 2535935235 = (194447316, 4401407674) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 448 145 145 67 593 2 73 cML_o9 rIL_o9 5372 28 514 194447316 4401407674 = (242907966, 7031761953) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 448 145 145 67 593 2 73 cML_o9 rIL_o9 5372 28 486 242907966 7031761953 = (287909541, 10490870792) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 448 145 145 67 593 2 73 cML_o9 rIL_o9 5372 28 458 287909541 10490870792 = (328941783, 14716964246) := by decide +kernel
private theorem hPK_o9_10 : pluckerChunk 448 145 145 67 593 2 73 cML_o9 rIL_o9 5372 28 430 328941783 14716964246 = (365788816, 19532841188) := by decide +kernel
private theorem hPK_o9_11 : pluckerChunk 448 145 145 67 593 2 73 cML_o9 rIL_o9 5372 28 402 365788816 19532841188 = (398424216, 24708538400) := by decide +kernel
private theorem hPK_o9_12 : pluckerChunk 448 145 145 67 593 2 73 cML_o9 rIL_o9 5372 28 374 398424216 24708538400 = (426847968, 30008206396) := by decide +kernel
private theorem hPK_o9_13 : pluckerChunk 448 145 145 67 593 2 73 cML_o9 rIL_o9 5372 28 346 426847968 30008206396 = (451060072, 35195992888) := by decide +kernel
private theorem hPK_o9_14 : pluckerChunk 448 145 145 67 593 2 73 cML_o9 rIL_o9 5372 28 318 451060072 35195992888 = (471060528, 40036045588) := by decide +kernel
private theorem hPK_o9_15 : pluckerChunk 448 145 145 67 593 2 73 cML_o9 rIL_o9 5372 28 290 471060528 40036045588 = (486849337, 44292512494) := by decide +kernel
private theorem hPK_o9_16 : pluckerChunk 448 145 145 67 593 2 73 cML_o9 rIL_o9 5372 28 262 486849337 44292512494 = (498453370, 47737955209) := by decide +kernel
private theorem hPK_o9_17 : pluckerChunk 448 145 145 67 593 2 73 cML_o9 rIL_o9 5372 28 234 498453370 47737955209 = (506104279, 50217052050) := by decide +kernel
private theorem hPK_o9_18 : pluckerChunk 448 145 145 67 593 2 73 cML_o9 rIL_o9 5372 28 206 506104279 50217052050 = (510339888, 51705389267) := by decide +kernel
private theorem hPK_o9_19 : pluckerChunk 448 145 145 67 593 2 73 cML_o9 rIL_o9 5372 28 178 510339888 51705389267 = (512005349, 52338237770) := by decide +kernel
private theorem hPK_o9_20 : pluckerChunk 448 145 145 67 593 2 73 cML_o9 rIL_o9 5372 28 150 512005349 52338237770 = (512253142, 52439761418) := by decide +kernel
private theorem hPK_o9_21 : pluckerChunk 448 145 145 67 593 2 73 cML_o9 rIL_o9 5372 28 122 512253142 52439761418 = (512253142, 52439761418) := by decide +kernel
private theorem hPK_o9_22 : pluckerChunk 448 145 145 67 593 2 73 cML_o9 rIL_o9 5372 28 94 512253142 52439761418 = (512253142, 52439761418) := by decide +kernel
private theorem hPK_o9_23 : pluckerChunk 448 145 145 67 593 2 73 cML_o9 rIL_o9 5372 28 66 512253142 52439761418 = (512253142, 52439761418) := by decide +kernel
private theorem hPK_o9_24 : pluckerChunk 448 145 145 67 593 2 73 cML_o9 rIL_o9 5372 28 38 512253142 52439761418 = (512253142, 52439761418) := by decide +kernel
private theorem hPK_o9_25 : pluckerChunk 448 145 145 67 593 2 73 cML_o9 rIL_o9 5372 28 10 512253142 52439761418 = (512253142, 52439761418) := by decide +kernel
private theorem hPK_o9_26 : pluckerChunk 448 145 145 67 593 2 73 cML_o9 rIL_o9 5372 10 0 512253142 52439761418 = (512253142, 52439761418) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 448 145 145 67 593 2 = (512253142, 52439761418) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 145 + 593 = 28 + 710 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 710 = 28 + 682 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 682 = 28 + 654 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 654 = 28 + 626 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 626 = 28 + 598 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 598 = 28 + 570 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 570 = 28 + 542 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 542 = 28 + 514 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  rw [show 514 = 28 + 486 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_8]
  rw [show 486 = 28 + 458 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_9]
  rw [show 458 = 28 + 430 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_10]
  rw [show 430 = 28 + 402 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_11]
  rw [show 402 = 28 + 374 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_12]
  rw [show 374 = 28 + 346 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_13]
  rw [show 346 = 28 + 318 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_14]
  rw [show 318 = 28 + 290 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_15]
  rw [show 290 = 28 + 262 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_16]
  rw [show 262 = 28 + 234 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_17]
  rw [show 234 = 28 + 206 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_18]
  rw [show 206 = 28 + 178 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_19]
  rw [show 178 = 28 + 150 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_20]
  rw [show 150 = 28 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_21]
  rw [show 122 = 28 + 94 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_22]
  rw [show 94 = 28 + 66 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_23]
  rw [show 66 = 28 + 38 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_24]
  rw [show 38 = 28 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_25]
  exact hPK_o9_26
private theorem row_o9_ok : rowCheck cell14.lo cell14.hi 1 (cell14.ones 9) = true := by
  change rowCheck 2751 2900 1 ⟨329, 448, 145, 145, 67, 2, 1191⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 155, 166, 176, 185, 193, 200, 206, 211, 215, 218]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207]
private theorem hMF_h0 : cFastB 28 27 12 110 27 28 = 220 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 220 = 14 := by decide +kernel
private theorem hML_h0 : buildCMid 28 27 12 110 (nmin (82 + 1) 27) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 220 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 82 28 27 12 = (15194, 724728, 269926) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 61 28 27 12 80 3 0 = 272678 := by decide +kernel
private theorem hTR_h0_1 : triRankChunk 61 28 27 12 3 0 272678 = 273273 := by decide +kernel
private theorem hTR_h0 : triRankFastB 61 82 28 27 12 = 273273 := by
  apply triRankFastB_of_chunk
  rw [show 82 + 1 = 80 + 3 by decide, triRankChunk_add, Nat.zero_add, hTR_h0_0]
  exact hTR_h0_1
private theorem hPK_h0_0 : pluckerChunk 82 28 27 12 110 1 14 cML_h0 rIL_h0 220 40 98 0 0 = (308257, 1885078) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 82 28 27 12 110 1 14 cML_h0 rIL_h0 220 40 58 308257 1885078 = (643301, 11088641) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 82 28 27 12 110 1 14 cML_h0 rIL_h0 220 40 18 643301 11088641 = (684614, 13484981) := by decide +kernel
private theorem hPK_h0_3 : pluckerChunk 82 28 27 12 110 1 14 cML_h0 rIL_h0 220 18 0 684614 13484981 = (684614, 13484981) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 82 28 27 12 110 1 = (684614, 13484981) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 28 + 110 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_2]
  exact hPK_h0_3
private theorem row_h0_ok : rowCheck cell14.lo cell14.hi 2 (cell14.h0) = true := by
  change rowCheck 2751 2900 2 ⟨61, 82, 28, 27, 12, 1, 67⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

theorem window14_ok : windowCheck cell14 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h0_ok

private def cML_z0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 573, 599, 624, 648, 671, 693, 714, 734, 753, 771, 788, 804, 819, 833, 846, 858, 869, 879, 888, 896, 903, 909, 914, 918, 921, 923]
private def rIL_z0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916]
private theorem hMF_z0 : cFastB 59 59 27 245 59 59 = 924 := by decide +kernel
private theorem hsB_z0 : Nat.sqrt 924 = 30 := by decide +kernel
private theorem hML_z0 : buildCMid 59 59 27 245 (nmin (186 + 1) 59) 0 = cML_z0 := by decide +kernel
private theorem hRL_z0 : buildRInf 8 924 200 1 = rIL_z0 := by decide +kernel
private theorem hPK_z0_0 : pluckerChunk 186 59 59 27 245 8 30 cML_z0 rIL_z0 924 40 264 0 0 = (954751, 11470534) := by decide +kernel
private theorem hPK_z0_1 : pluckerChunk 186 59 59 27 245 8 30 cML_z0 rIL_z0 924 40 224 954751 11470534 = (5416466, 97393085) := by decide +kernel
private theorem hPK_z0_2 : pluckerChunk 186 59 59 27 245 8 30 cML_z0 rIL_z0 924 40 184 5416466 97393085 = (9374941, 292313052) := by decide +kernel
private theorem hPK_z0_3 : pluckerChunk 186 59 59 27 245 8 30 cML_z0 rIL_z0 924 40 144 9374941 292313052 = (11858381, 511851332) := by decide +kernel
private theorem hPK_z0_4 : pluckerChunk 186 59 59 27 245 8 30 cML_z0 rIL_z0 924 40 104 11858381 511851332 = (12876697, 640019082) := by decide +kernel
private theorem hPK_z0_5 : pluckerChunk 186 59 59 27 245 8 30 cML_z0 rIL_z0 924 40 64 12876697 640019082 = (12954411, 652319856) := by decide +kernel
private theorem hPK_z0_6 : pluckerChunk 186 59 59 27 245 8 30 cML_z0 rIL_z0 924 40 24 12954411 652319856 = (12954411, 652319856) := by decide +kernel
private theorem hPK_z0_7 : pluckerChunk 186 59 59 27 245 8 30 cML_z0 rIL_z0 924 24 0 12954411 652319856 = (12954411, 652319856) := by decide +kernel
private theorem hPK_z0 : pluckerUGFast 186 59 59 27 245 8 = (12954411, 652319856) := by
  apply pluckerUGFast_of_chunk hMF_z0 hsB_z0 hML_z0 hRL_z0
  rw [show 59 + 245 = 40 + 264 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_0]
  rw [show 264 = 40 + 224 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_1]
  rw [show 224 = 40 + 184 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_2]
  rw [show 184 = 40 + 144 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_3]
  rw [show 144 = 40 + 104 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_4]
  rw [show 104 = 40 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_5]
  rw [show 64 = 40 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_6]
  exact hPK_z0_7
private def cML_v0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 573, 599, 624, 648, 671, 693, 714, 734, 753, 771, 788, 804, 819, 833, 846, 858, 869, 879, 888, 896, 903, 909, 914, 918, 921, 923]
private def rIL_v0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919]
private theorem hMF_v0 : cFastB 59 59 27 245 59 59 = 924 := by decide +kernel
private theorem hsB_v0 : Nat.sqrt 924 = 30 := by decide +kernel
private theorem hML_v0 : buildCMid 59 59 27 245 (nmin (186 + 1) 59) 0 = cML_v0 := by decide +kernel
private theorem hRL_v0 : buildRInf 43 924 200 1 = rIL_v0 := by decide +kernel
private theorem hTS_v0 : triStatsFast 186 59 59 27 = (145530, 15608824, 5538218) := by decide +kernel
private theorem hTR_v0_0 : triRankChunk 137 59 59 27 80 107 0 = 775054 := by decide +kernel
private theorem hTR_v0_1 : triRankChunk 137 59 59 27 80 27 775054 = 5388670 := by decide +kernel
private theorem hTR_v0_2 : triRankChunk 137 59 59 27 27 0 5388670 = 5818015 := by decide +kernel
private theorem hTR_v0 : triRankFastB 137 186 59 59 27 = 5818015 := by
  apply triRankFastB_of_chunk
  rw [show 186 + 1 = 80 + 107 by decide, triRankChunk_add, Nat.zero_add, hTR_v0_0]
  rw [show 107 = 80 + 27 by decide, triRankChunk_add, Nat.zero_add, hTR_v0_1]
  exact hTR_v0_2
private theorem hPK_v0_0 : pluckerChunk 186 59 59 27 245 43 30 cML_v0 rIL_v0 924 40 264 0 0 = (746501, 35104704) := by decide +kernel
private theorem hPK_v0_1 : pluckerChunk 186 59 59 27 245 43 30 cML_v0 rIL_v0 924 40 224 746501 35104704 = (4033364, 218843588) := by decide +kernel
private theorem hPK_v0_2 : pluckerChunk 186 59 59 27 245 43 30 cML_v0 rIL_v0 924 40 184 4033364 218843588 = (6487244, 439095148) := by decide +kernel
private theorem hPK_v0_3 : pluckerChunk 186 59 59 27 245 43 30 cML_v0 rIL_v0 924 40 144 6487244 439095148 = (7467944, 564390825) := by decide +kernel
private theorem hPK_v0_4 : pluckerChunk 186 59 59 27 245 43 30 cML_v0 rIL_v0 924 40 104 7467944 564390825 = (7513151, 571700309) := by decide +kernel
private theorem hPK_v0_5 : pluckerChunk 186 59 59 27 245 43 30 cML_v0 rIL_v0 924 40 64 7513151 571700309 = (7513151, 571700309) := by decide +kernel
private theorem hPK_v0_6 : pluckerChunk 186 59 59 27 245 43 30 cML_v0 rIL_v0 924 40 24 7513151 571700309 = (7513151, 571700309) := by decide +kernel
private theorem hPK_v0_7 : pluckerChunk 186 59 59 27 245 43 30 cML_v0 rIL_v0 924 24 0 7513151 571700309 = (7513151, 571700309) := by decide +kernel
private theorem hPK_v0 : pluckerUGFast 186 59 59 27 245 43 = (7513151, 571700309) := by
  apply pluckerUGFast_of_chunk hMF_v0 hsB_v0 hML_v0 hRL_v0
  rw [show 59 + 245 = 40 + 264 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_0]
  rw [show 264 = 40 + 224 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_1]
  rw [show 224 = 40 + 184 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_2]
  rw [show 184 = 40 + 144 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_3]
  rw [show 144 = 40 + 104 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_4]
  rw [show 104 = 40 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_5]
  rw [show 64 = 40 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_6]
  exact hPK_v0_7

theorem proof14stage0 :
    skewCheck cell14.lo cell14.hi 25000 8 ⟨137, 186, 59, 59, 27, 43, 130⟩ = true := by
  change skewCheck 2751 2900 25000 8 ⟨137, 186, 59, 59, 27, 43, 130⟩ = true
  exact skewCheck_of_vals hTS_v0 hTR_v0 hPK_z0 hPK_v0 (by decide +kernel)

private def cML_z1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 539, 564, 588, 611, 633, 654, 674, 693, 711, 728, 744, 759, 773, 786, 798, 809, 819, 828, 836, 843, 849, 854, 858, 861, 863]
private def rIL_z1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442, 468, 495, 522, 550, 578, 607, 636, 666, 696, 727, 758, 790, 822, 855]
private theorem hMF_z1 : cFastB 57 57 26 237 57 57 = 864 := by decide +kernel
private theorem hsB_z1 : Nat.sqrt 864 = 29 := by decide +kernel
private theorem hML_z1 : buildCMid 57 57 26 237 (nmin (180 + 1) 57) 0 = cML_z1 := by decide +kernel
private theorem hRL_z1 : buildRInf 12 864 200 1 = rIL_z1 := by decide +kernel
private theorem hPK_z1_0 : pluckerChunk 180 57 57 26 237 12 29 cML_z1 rIL_z1 864 40 254 0 0 = (895251, 14339148) := by decide +kernel
private theorem hPK_z1_1 : pluckerChunk 180 57 57 26 237 12 29 cML_z1 rIL_z1 864 40 214 895251 14339148 = (4843120, 111598228) := by decide +kernel
private theorem hPK_z1_2 : pluckerChunk 180 57 57 26 237 12 29 cML_z1 rIL_z1 864 40 174 4843120 111598228 = (8074937, 298318909) := by decide +kernel
private theorem hPK_z1_3 : pluckerChunk 180 57 57 26 237 12 29 cML_z1 rIL_z1 864 40 134 8074937 298318909 = (9924417, 477472549) := by decide +kernel
private theorem hPK_z1_4 : pluckerChunk 180 57 57 26 237 12 29 cML_z1 rIL_z1 864 40 94 9924417 477472549 = (10451048, 547435415) := by decide +kernel
private theorem hPK_z1_5 : pluckerChunk 180 57 57 26 237 12 29 cML_z1 rIL_z1 864 40 54 10451048 547435415 = (10455283, 548143786) := by decide +kernel
private theorem hPK_z1_6 : pluckerChunk 180 57 57 26 237 12 29 cML_z1 rIL_z1 864 40 14 10455283 548143786 = (10455283, 548143786) := by decide +kernel
private theorem hPK_z1_7 : pluckerChunk 180 57 57 26 237 12 29 cML_z1 rIL_z1 864 14 0 10455283 548143786 = (10455283, 548143786) := by decide +kernel
private theorem hPK_z1 : pluckerUGFast 180 57 57 26 237 12 = (10455283, 548143786) := by
  apply pluckerUGFast_of_chunk hMF_z1 hsB_z1 hML_z1 hRL_z1
  rw [show 57 + 237 = 40 + 254 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_0]
  rw [show 254 = 40 + 214 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_1]
  rw [show 214 = 40 + 174 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_2]
  rw [show 174 = 40 + 134 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_3]
  rw [show 134 = 40 + 94 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_4]
  rw [show 94 = 40 + 54 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_5]
  rw [show 54 = 40 + 14 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_6]
  exact hPK_z1_7
private def cML_v1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 539, 564, 588, 611, 633, 654, 674, 693, 711, 728, 744, 759, 773, 786, 798, 809, 819, 828, 836, 843, 849, 854, 858, 861, 863]
private def rIL_v1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817]
private theorem hMF_v1 : cFastB 57 57 26 237 57 57 = 864 := by decide +kernel
private theorem hsB_v1 : Nat.sqrt 864 = 29 := by decide +kernel
private theorem hML_v1 : buildCMid 57 57 26 237 (nmin (180 + 1) 57) 0 = cML_v1 := by decide +kernel
private theorem hRL_v1 : buildRInf 32 864 200 1 = rIL_v1 := by decide +kernel
private theorem hTS_v1 : triStatsFast 180 57 57 26 = (131760, 13672944, 4842378) := by decide +kernel
private theorem hTR_v1_0 : triRankChunk 132 57 57 26 80 101 0 = 733260 := by decide +kernel
private theorem hTR_v1_1 : triRankChunk 132 57 57 26 80 21 733260 = 4840824 := by decide +kernel
private theorem hTR_v1_2 : triRankChunk 132 57 57 26 21 0 4840824 = 5048031 := by decide +kernel
private theorem hTR_v1 : triRankFastB 132 180 57 57 26 = 5048031 := by
  apply triRankFastB_of_chunk
  rw [show 180 + 1 = 80 + 101 by decide, triRankChunk_add, Nat.zero_add, hTR_v1_0]
  rw [show 101 = 80 + 21 by decide, triRankChunk_add, Nat.zero_add, hTR_v1_1]
  exact hTR_v1_2
private theorem hPK_v1_0 : pluckerChunk 180 57 57 26 237 32 29 cML_v1 rIL_v1 864 40 254 0 0 = (776251, 27963388) := by decide +kernel
private theorem hPK_v1_1 : pluckerChunk 180 57 57 26 237 32 29 cML_v1 rIL_v1 864 40 214 776251 27963388 = (4074473, 178813248) := by decide +kernel
private theorem hPK_v1_2 : pluckerChunk 180 57 57 26 237 32 29 cML_v1 rIL_v1 864 40 174 4074473 178813248 = (6515073, 375456728) := by decide +kernel
private theorem hPK_v1_3 : pluckerChunk 180 57 57 26 237 32 29 cML_v1 rIL_v1 864 40 134 6515073 375456728 = (7574569, 501399457) := by decide +kernel
private theorem hPK_v1_4 : pluckerChunk 180 57 57 26 237 32 29 cML_v1 rIL_v1 864 40 94 7574569 501399457 = (7649556, 512821088) := by decide +kernel
private theorem hPK_v1_5 : pluckerChunk 180 57 57 26 237 32 29 cML_v1 rIL_v1 864 40 54 7649556 512821088 = (7649556, 512821088) := by decide +kernel
private theorem hPK_v1_6 : pluckerChunk 180 57 57 26 237 32 29 cML_v1 rIL_v1 864 40 14 7649556 512821088 = (7649556, 512821088) := by decide +kernel
private theorem hPK_v1_7 : pluckerChunk 180 57 57 26 237 32 29 cML_v1 rIL_v1 864 14 0 7649556 512821088 = (7649556, 512821088) := by decide +kernel
private theorem hPK_v1 : pluckerUGFast 180 57 57 26 237 32 = (7649556, 512821088) := by
  apply pluckerUGFast_of_chunk hMF_v1 hsB_v1 hML_v1 hRL_v1
  rw [show 57 + 237 = 40 + 254 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_0]
  rw [show 254 = 40 + 214 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_1]
  rw [show 214 = 40 + 174 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_2]
  rw [show 174 = 40 + 134 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_3]
  rw [show 134 = 40 + 94 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_4]
  rw [show 94 = 40 + 54 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_5]
  rw [show 54 = 40 + 14 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_6]
  exact hPK_v1_7

theorem proof14stage1 :
    skewCheck cell14.lo cell14.hi 25000 12 ⟨132, 180, 57, 57, 26, 32, 131⟩ = true := by
  change skewCheck 2751 2900 25000 12 ⟨132, 180, 57, 57, 26, 32, 131⟩ = true
  exact skewCheck_of_vals hTS_v1 hTR_v1 hPK_z1 hPK_v1 (by decide +kernel)

private def cML_z2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 512, 537, 561, 584, 606, 627, 647, 666, 684, 701, 717, 732, 746, 759, 771, 782, 792, 801, 809, 816, 822, 827, 831, 834, 836]
private def rIL_z2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510, 540, 570, 601, 632, 664, 696, 729, 762, 796, 830]
private theorem hMF_z2 : cFastB 56 56 26 233 56 56 = 837 := by decide +kernel
private theorem hsB_z2 : Nat.sqrt 837 = 28 := by decide +kernel
private theorem hML_z2 : buildCMid 56 56 26 233 (nmin (177 + 1) 56) 0 = cML_z2 := by decide +kernel
private theorem hRL_z2 : buildRInf 15 837 200 1 = rIL_z2 := by decide +kernel
private theorem hPK_z2_0 : pluckerChunk 177 56 56 26 233 15 28 cML_z2 rIL_z2 837 40 249 0 0 = (859551, 16347567) := by decide +kernel
private theorem hPK_z2_1 : pluckerChunk 177 56 56 26 233 15 28 cML_z2 rIL_z2 837 40 209 859551 16347567 = (4530892, 120780663) := by decide +kernel
private theorem hPK_z2_2 : pluckerChunk 177 56 56 26 233 15 28 cML_z2 rIL_z2 837 40 169 4530892 120780663 = (7405832, 301589243) := by decide +kernel
private theorem hPK_z2_3 : pluckerChunk 177 56 56 26 233 15 28 cML_z2 rIL_z2 837 40 129 7405832 301589243 = (8941572, 457945022) := by decide +kernel
private theorem hPK_z2_4 : pluckerChunk 177 56 56 26 233 15 28 cML_z2 rIL_z2 837 40 89 8941572 457945022 = (9257807, 501099838) := by decide +kernel
private theorem hPK_z2_5 : pluckerChunk 177 56 56 26 233 15 28 cML_z2 rIL_z2 837 40 49 9257807 501099838 = (9257807, 501099838) := by decide +kernel
private theorem hPK_z2_6 : pluckerChunk 177 56 56 26 233 15 28 cML_z2 rIL_z2 837 40 9 9257807 501099838 = (9257807, 501099838) := by decide +kernel
private theorem hPK_z2_7 : pluckerChunk 177 56 56 26 233 15 28 cML_z2 rIL_z2 837 9 0 9257807 501099838 = (9257807, 501099838) := by decide +kernel
private theorem hPK_z2 : pluckerUGFast 177 56 56 26 233 15 = (9257807, 501099838) := by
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
private def rIL_v2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 587, 628, 669, 711, 753, 796]
private theorem hMF_v2 : cFastB 56 56 26 233 56 56 = 837 := by decide +kernel
private theorem hsB_v2 : Nat.sqrt 837 = 28 := by decide +kernel
private theorem hML_v2 : buildCMid 56 56 26 233 (nmin (177 + 1) 56) 0 = cML_v2 := by decide +kernel
private theorem hRL_v2 : buildRInf 26 837 200 1 = rIL_v2 := by decide +kernel
private theorem hTS_v2 : triStatsFast 177 56 56 26 = (125550, 12810006, 4538412) := by decide +kernel
private theorem hTR_v2_0 : triRankChunk 130 56 56 26 80 98 0 = 728769 := by decide +kernel
private theorem hTR_v2_1 : triRankChunk 130 56 56 26 80 18 728769 = 4614612 := by decide +kernel
private theorem hTR_v2_2 : triRankChunk 130 56 56 26 18 0 4614612 = 4748277 := by decide +kernel
private theorem hTR_v2 : triRankFastB 130 177 56 56 26 = 4748277 := by
  apply triRankFastB_of_chunk
  rw [show 177 + 1 = 80 + 98 by decide, triRankChunk_add, Nat.zero_add, hTR_v2_0]
  rw [show 98 = 80 + 18 by decide, triRankChunk_add, Nat.zero_add, hTR_v2_1]
  exact hTR_v2_2
private theorem hPK_v2_0 : pluckerChunk 177 56 56 26 233 26 28 cML_v2 rIL_v2 837 40 249 0 0 = (794101, 23840899) := by decide +kernel
private theorem hPK_v2_1 : pluckerChunk 177 56 56 26 233 26 28 cML_v2 rIL_v2 837 40 209 794101 23840899 = (4113151, 156999541) := by decide +kernel
private theorem hPK_v2_2 : pluckerChunk 177 56 56 26 233 26 28 cML_v2 rIL_v2 837 40 169 4113151 156999541 = (6568411, 342060801) := by decide +kernel
private theorem hPK_v2_3 : pluckerChunk 177 56 56 26 233 26 28 cML_v2 rIL_v2 837 40 129 6568411 342060801 = (7684881, 469142463) := by decide +kernel
private theorem hPK_v2_4 : pluckerChunk 177 56 56 26 233 26 28 cML_v2 rIL_v2 837 40 89 7684881 469142463 = (7785341, 483925396) := by decide +kernel
private theorem hPK_v2_5 : pluckerChunk 177 56 56 26 233 26 28 cML_v2 rIL_v2 837 40 49 7785341 483925396 = (7785341, 483925396) := by decide +kernel
private theorem hPK_v2_6 : pluckerChunk 177 56 56 26 233 26 28 cML_v2 rIL_v2 837 40 9 7785341 483925396 = (7785341, 483925396) := by decide +kernel
private theorem hPK_v2_7 : pluckerChunk 177 56 56 26 233 26 28 cML_v2 rIL_v2 837 9 0 7785341 483925396 = (7785341, 483925396) := by decide +kernel
private theorem hPK_v2 : pluckerUGFast 177 56 56 26 233 26 = (7785341, 483925396) := by
  apply pluckerUGFast_of_chunk hMF_v2 hsB_v2 hML_v2 hRL_v2
  rw [show 56 + 233 = 40 + 249 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_0]
  rw [show 249 = 40 + 209 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_1]
  rw [show 209 = 40 + 169 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_2]
  rw [show 169 = 40 + 129 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_3]
  rw [show 129 = 40 + 89 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_4]
  rw [show 89 = 40 + 49 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_5]
  rw [show 49 = 40 + 9 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_6]
  exact hPK_v2_7

theorem proof14stage2 :
    skewCheck cell14.lo cell14.hi 25000 15 ⟨130, 177, 56, 56, 26, 26, 131⟩ = true := by
  change skewCheck 2751 2900 25000 15 ⟨130, 177, 56, 56, 26, 26, 131⟩ = true
  exact skewCheck_of_vals hTS_v2 hTR_v2 hPK_z2 hPK_v2 (by decide +kernel)

private def cML_z3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 475, 500, 524, 547, 569, 590, 610, 629, 647, 664, 680, 695, 709, 722, 734, 745, 755, 764, 772, 779, 785, 790, 794, 797, 799]
private def rIL_z3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511, 543, 576, 609, 643, 677, 712, 747, 783]
private theorem hMF_z3 : cFastB 55 55 24 228 55 55 = 800 := by decide +kernel
private theorem hsB_z3 : Nat.sqrt 800 = 28 := by decide +kernel
private theorem hML_z3 : buildCMid 55 55 24 228 (nmin (173 + 1) 55) 0 = cML_z3 := by decide +kernel
private theorem hRL_z3 : buildRInf 18 800 200 1 = rIL_z3 := by decide +kernel
private theorem hPK_z3_0 : pluckerChunk 173 55 55 24 228 18 28 cML_z3 rIL_z3 800 40 243 0 0 = (817901, 18011047) := by decide +kernel
private theorem hPK_z3_1 : pluckerChunk 173 55 55 24 228 18 28 cML_z3 rIL_z3 800 40 203 817901 18011047 = (4156958, 125809938) := by decide +kernel
private theorem hPK_z3_2 : pluckerChunk 173 55 55 24 228 18 28 cML_z3 rIL_z3 800 40 163 4156958 125809938 = (6638118, 293700418) := by decide +kernel
private theorem hPK_z3_3 : pluckerChunk 173 55 55 24 228 18 28 cML_z3 rIL_z3 800 40 123 6638118 293700418 = (7839317, 421367442) := by decide +kernel
private theorem hPK_z3_4 : pluckerChunk 173 55 55 24 228 18 28 cML_z3 rIL_z3 800 40 83 7839317 421367442 = (7990877, 442547770) := by decide +kernel
private theorem hPK_z3_5 : pluckerChunk 173 55 55 24 228 18 28 cML_z3 rIL_z3 800 40 43 7990877 442547770 = (7990877, 442547770) := by decide +kernel
private theorem hPK_z3_6 : pluckerChunk 173 55 55 24 228 18 28 cML_z3 rIL_z3 800 40 3 7990877 442547770 = (7990877, 442547770) := by decide +kernel
private theorem hPK_z3_7 : pluckerChunk 173 55 55 24 228 18 28 cML_z3 rIL_z3 800 3 0 7990877 442547770 = (7990877, 442547770) := by decide +kernel
private theorem hPK_z3 : pluckerUGFast 173 55 55 24 228 18 = (7990877, 442547770) := by
  apply pluckerUGFast_of_chunk hMF_z3 hsB_z3 hML_z3 hRL_z3
  rw [show 55 + 228 = 40 + 243 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_0]
  rw [show 243 = 40 + 203 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_1]
  rw [show 203 = 40 + 163 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_2]
  rw [show 163 = 40 + 123 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_3]
  rw [show 123 = 40 + 83 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_4]
  rw [show 83 = 40 + 43 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_5]
  rw [show 43 = 40 + 3 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_6]
  exact hPK_z3_7
private def cML_v3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 475, 500, 524, 547, 569, 590, 610, 629, 647, 664, 680, 695, 709, 722, 734, 745, 755, 764, 772, 779, 785, 790, 794, 797, 799]
private def rIL_v3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 396, 429, 463, 497, 532, 567, 603, 639, 676, 713, 751, 789]
private theorem hMF_v3 : cFastB 55 55 24 228 55 55 = 800 := by decide +kernel
private theorem hsB_v3 : Nat.sqrt 800 = 28 := by decide +kernel
private theorem hML_v3 : buildCMid 55 55 24 228 (nmin (173 + 1) 55) 0 = cML_v3 := by decide +kernel
private theorem hRL_v3 : buildRInf 21 800 200 1 = rIL_v3 := by decide +kernel
private theorem hTS_v3 : triStatsFast 173 55 55 24 = (117200, 11694400, 4138700) := by decide +kernel
private theorem hTR_v3_0 : triRankChunk 127 55 55 24 80 94 0 = 714755 := by decide +kernel
private theorem hTR_v3_1 : triRankChunk 127 55 55 24 80 14 714755 = 4259281 := by decide +kernel
private theorem hTR_v3_2 : triRankChunk 127 55 55 24 14 0 4259281 = 4324941 := by decide +kernel
private theorem hTR_v3 : triRankFastB 127 173 55 55 24 = 4324941 := by
  apply triRankFastB_of_chunk
  rw [show 173 + 1 = 80 + 94 by decide, triRankChunk_add, Nat.zero_add, hTR_v3_0]
  rw [show 94 = 80 + 14 by decide, triRankChunk_add, Nat.zero_add, hTR_v3_1]
  exact hTR_v3_2
private theorem hPK_v3_0 : pluckerChunk 173 55 55 24 228 21 28 cML_v3 rIL_v3 800 40 243 0 0 = (800051, 20018983) := by decide +kernel
private theorem hPK_v3_1 : pluckerChunk 173 55 55 24 228 21 28 cML_v3 rIL_v3 800 40 203 800051 20018983 = (4045535, 135171488) := by decide +kernel
private theorem hPK_v3_2 : pluckerChunk 173 55 55 24 228 21 28 cML_v3 rIL_v3 800 40 163 4045535 135171488 = (6417375, 303728928) := by decide +kernel
private theorem hPK_v3_3 : pluckerChunk 173 55 55 24 228 21 28 cML_v3 rIL_v3 800 40 123 6417375 303728928 = (7509471, 423342213) := by decide +kernel
private theorem hPK_v3_4 : pluckerChunk 173 55 55 24 228 21 28 cML_v3 rIL_v3 800 40 83 7509471 423342213 = (7615031, 438414243) := by decide +kernel
private theorem hPK_v3_5 : pluckerChunk 173 55 55 24 228 21 28 cML_v3 rIL_v3 800 40 43 7615031 438414243 = (7615031, 438414243) := by decide +kernel
private theorem hPK_v3_6 : pluckerChunk 173 55 55 24 228 21 28 cML_v3 rIL_v3 800 40 3 7615031 438414243 = (7615031, 438414243) := by decide +kernel
private theorem hPK_v3_7 : pluckerChunk 173 55 55 24 228 21 28 cML_v3 rIL_v3 800 3 0 7615031 438414243 = (7615031, 438414243) := by decide +kernel
private theorem hPK_v3 : pluckerUGFast 173 55 55 24 228 21 = (7615031, 438414243) := by
  apply pluckerUGFast_of_chunk hMF_v3 hsB_v3 hML_v3 hRL_v3
  rw [show 55 + 228 = 40 + 243 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_0]
  rw [show 243 = 40 + 203 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_1]
  rw [show 203 = 40 + 163 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_2]
  rw [show 163 = 40 + 123 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_3]
  rw [show 123 = 40 + 83 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_4]
  rw [show 83 = 40 + 43 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_5]
  rw [show 43 = 40 + 3 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_6]
  exact hPK_v3_7

theorem proof14stage3 :
    skewCheck cell14.lo cell14.hi 25000 18 ⟨127, 173, 55, 55, 24, 21, 131⟩ = true := by
  change skewCheck 2751 2900 25000 18 ⟨127, 173, 55, 55, 24, 21, 131⟩ = true
  exact skewCheck_of_vals hTS_v3 hTR_v3 hPK_z3 hPK_v3 (by decide +kernel)

private def cML_z4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 436, 457, 477, 496, 514, 531, 547, 562, 576, 589, 601, 612, 622, 631, 639, 646, 652, 657, 661, 664, 666]
private def rIL_z4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511, 543, 576, 609, 643]
private theorem hMF_z4 : cFastB 50 50 22 211 50 50 = 667 := by decide +kernel
private theorem hsB_z4 : Nat.sqrt 667 = 25 := by decide +kernel
private theorem hML_z4 : buildCMid 50 50 22 211 (nmin (161 + 1) 50) 0 = cML_z4 := by decide +kernel
private theorem hRL_z4 : buildRInf 18 667 200 1 = rIL_z4 := by decide +kernel
private theorem hPK_z4_0 : pluckerChunk 161 50 50 22 211 18 25 cML_z4 rIL_z4 667 40 221 0 0 = (746501, 16442179) := by decide +kernel
private theorem hPK_z4_1 : pluckerChunk 161 50 50 22 211 18 25 cML_z4 rIL_z4 667 40 181 746501 16442179 = (3340107, 106691898) := by decide +kernel
private theorem hPK_z4_2 : pluckerChunk 161 50 50 22 211 18 25 cML_z4 rIL_z4 667 40 141 3340107 106691898 = (5029687, 228378418) := by decide +kernel
private theorem hPK_z4_3 : pluckerChunk 161 50 50 22 211 18 25 cML_z4 rIL_z4 667 40 101 5029687 228378418 = (5657287, 296982131) := by decide +kernel
private theorem hPK_z4_4 : pluckerChunk 161 50 50 22 211 18 25 cML_z4 rIL_z4 667 40 61 5657287 296982131 = (5674493, 299431643) := by decide +kernel
private theorem hPK_z4_5 : pluckerChunk 161 50 50 22 211 18 25 cML_z4 rIL_z4 667 40 21 5674493 299431643 = (5674493, 299431643) := by decide +kernel
private theorem hPK_z4_6 : pluckerChunk 161 50 50 22 211 18 25 cML_z4 rIL_z4 667 21 0 5674493 299431643 = (5674493, 299431643) := by decide +kernel
private theorem hPK_z4 : pluckerUGFast 161 50 50 22 211 18 = (5674493, 299431643) := by
  apply pluckerUGFast_of_chunk hMF_z4 hsB_z4 hML_z4 hRL_z4
  rw [show 50 + 211 = 40 + 221 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_0]
  rw [show 221 = 40 + 181 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_1]
  rw [show 181 = 40 + 141 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_2]
  rw [show 141 = 40 + 101 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_3]
  rw [show 101 = 40 + 61 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_4]
  rw [show 61 = 40 + 21 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_5]
  exact hPK_z4_6
private def cML_v4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 436, 457, 477, 496, 514, 531, 547, 562, 576, 589, 601, 612, 622, 631, 639, 646, 652, 657, 661, 664, 666]
private def rIL_v4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511, 543, 576, 609, 643]
private theorem hMF_v4 : cFastB 50 50 22 211 50 50 = 667 := by decide +kernel
private theorem hsB_v4 : Nat.sqrt 667 = 25 := by decide +kernel
private theorem hML_v4 : buildCMid 50 50 22 211 (nmin (161 + 1) 50) 0 = cML_v4 := by decide +kernel
private theorem hRL_v4 : buildRInf 18 667 200 1 = rIL_v4 := by decide +kernel
private theorem hTS_v4 : triStatsFast 161 50 50 22 = (91379, 8460228, 2936318) := by decide +kernel
private theorem hTR_v4_0 : triRankChunk 118 50 50 22 80 82 0 = 630872 := by decide +kernel
private theorem hTR_v4_1 : triRankChunk 118 50 50 22 80 2 630872 = 3140437 := by decide +kernel
private theorem hTR_v4_2 : triRankChunk 118 50 50 22 2 0 3140437 = 3140906 := by decide +kernel
private theorem hTR_v4 : triRankFastB 118 161 50 50 22 = 3140906 := by
  apply triRankFastB_of_chunk
  rw [show 161 + 1 = 80 + 82 by decide, triRankChunk_add, Nat.zero_add, hTR_v4_0]
  rw [show 82 = 80 + 2 by decide, triRankChunk_add, Nat.zero_add, hTR_v4_1]
  exact hTR_v4_2
private theorem hPK_v4_0 : pluckerChunk 161 50 50 22 211 18 25 cML_v4 rIL_v4 667 40 221 0 0 = (746501, 16442179) := by decide +kernel
private theorem hPK_v4_1 : pluckerChunk 161 50 50 22 211 18 25 cML_v4 rIL_v4 667 40 181 746501 16442179 = (3340107, 106691898) := by decide +kernel
private theorem hPK_v4_2 : pluckerChunk 161 50 50 22 211 18 25 cML_v4 rIL_v4 667 40 141 3340107 106691898 = (5029687, 228378418) := by decide +kernel
private theorem hPK_v4_3 : pluckerChunk 161 50 50 22 211 18 25 cML_v4 rIL_v4 667 40 101 5029687 228378418 = (5657287, 296982131) := by decide +kernel
private theorem hPK_v4_4 : pluckerChunk 161 50 50 22 211 18 25 cML_v4 rIL_v4 667 40 61 5657287 296982131 = (5674493, 299431643) := by decide +kernel
private theorem hPK_v4_5 : pluckerChunk 161 50 50 22 211 18 25 cML_v4 rIL_v4 667 40 21 5674493 299431643 = (5674493, 299431643) := by decide +kernel
private theorem hPK_v4_6 : pluckerChunk 161 50 50 22 211 18 25 cML_v4 rIL_v4 667 21 0 5674493 299431643 = (5674493, 299431643) := by decide +kernel
private theorem hPK_v4 : pluckerUGFast 161 50 50 22 211 18 = (5674493, 299431643) := by
  apply pluckerUGFast_of_chunk hMF_v4 hsB_v4 hML_v4 hRL_v4
  rw [show 50 + 211 = 40 + 221 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_0]
  rw [show 221 = 40 + 181 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_1]
  rw [show 181 = 40 + 141 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_2]
  rw [show 141 = 40 + 101 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_3]
  rw [show 101 = 40 + 61 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_4]
  rw [show 61 = 40 + 21 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_5]
  exact hPK_v4_6

theorem proof14stage4 :
    skewCheck cell14.lo cell14.hi 25000 18 ⟨118, 161, 50, 50, 22, 18, 131⟩ = true := by
  change skewCheck 2751 2900 25000 18 ⟨118, 161, 50, 50, 22, 18, 131⟩ = true
  exact skewCheck_of_vals hTS_v4 hTR_v4 hPK_z4 hPK_v4 (by decide +kernel)

private def cML_z5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 429, 451, 473, 495, 516, 536, 555, 573, 590, 606, 621, 635, 648, 660, 671, 681, 690, 698, 705, 711, 716, 720, 723, 725]
private def rIL_z5 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 396, 429, 463, 497, 532, 567, 603, 639, 676, 713]
private theorem hMF_z5 : cFastB 53 53 21 228 53 53 = 726 := by decide +kernel
private theorem hsB_z5 : Nat.sqrt 726 = 26 := by decide +kernel
private theorem hML_z5 : buildCMid 53 53 21 228 (nmin (175 + 1) 53) 0 = cML_z5 := by decide +kernel
private theorem hRL_z5 : buildRInf 21 726 200 1 = rIL_z5 := by decide +kernel
private theorem hPK_z5_0 : pluckerChunk 175 53 53 21 228 21 26 cML_z5 rIL_z5 726 40 241 0 0 = (811951, 20316161) := by decide +kernel
private theorem hPK_z5_1 : pluckerChunk 175 53 53 21 228 21 26 cML_z5 rIL_z5 726 40 201 811951 20316161 = (3872620, 132583301) := by decide +kernel
private theorem hPK_z5_2 : pluckerChunk 175 53 53 21 228 21 26 cML_z5 rIL_z5 726 40 161 3872620 132583301 = (6050020, 292033881) := by decide +kernel
private theorem hPK_z5_3 : pluckerChunk 175 53 53 21 228 21 26 cML_z5 rIL_z5 726 40 121 6050020 292033881 = (7065901, 405561193) := by decide +kernel
private theorem hPK_z5_4 : pluckerChunk 175 53 53 21 228 21 26 cML_z5 rIL_z5 726 40 81 7065901 405561193 = (7168223, 420392163) := by decide +kernel
private theorem hPK_z5_5 : pluckerChunk 175 53 53 21 228 21 26 cML_z5 rIL_z5 726 40 41 7168223 420392163 = (7168223, 420392163) := by decide +kernel
private theorem hPK_z5_6 : pluckerChunk 175 53 53 21 228 21 26 cML_z5 rIL_z5 726 40 1 7168223 420392163 = (7168223, 420392163) := by decide +kernel
private theorem hPK_z5_7 : pluckerChunk 175 53 53 21 228 21 26 cML_z5 rIL_z5 726 1 0 7168223 420392163 = (7168223, 420392163) := by decide +kernel
private theorem hPK_z5 : pluckerUGFast 175 53 53 21 228 21 = (7168223, 420392163) := by
  apply pluckerUGFast_of_chunk hMF_z5 hsB_z5 hML_z5 hRL_z5
  rw [show 53 + 228 = 40 + 241 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_0]
  rw [show 241 = 40 + 201 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_1]
  rw [show 201 = 40 + 161 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_2]
  rw [show 161 = 40 + 121 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_3]
  rw [show 121 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_4]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_5]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_6]
  exact hPK_z5_7
private def cML_v5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 429, 451, 473, 495, 516, 536, 555, 573, 590, 606, 621, 635, 648, 660, 671, 681, 690, 698, 705, 711, 716, 720, 723, 725]
private def rIL_v5 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553, 584, 616, 648, 681, 714]
private theorem hMF_v5 : cFastB 53 53 21 228 53 53 = 726 := by decide +kernel
private theorem hsB_v5 : Nat.sqrt 726 = 26 := by decide +kernel
private theorem hML_v5 : buildCMid 53 53 21 228 (nmin (175 + 1) 53) 0 = cML_v5 := by decide +kernel
private theorem hRL_v5 : buildRInf 16 726 200 1 = rIL_v5 := by decide +kernel
private theorem hTS_v5 : triStatsFast 175 53 53 21 = (108537, 10887580, 3656059) := by decide +kernel
private theorem hTR_v5_0 : triRankChunk 128 53 53 21 80 96 0 = 608828 := by decide +kernel
private theorem hTR_v5_1 : triRankChunk 128 53 53 21 80 16 608828 = 3957830 := by decide +kernel
private theorem hTR_v5_2 : triRankChunk 128 53 53 21 16 0 3957830 = 4053098 := by decide +kernel
private theorem hTR_v5 : triRankFastB 128 175 53 53 21 = 4053098 := by
  apply triRankFastB_of_chunk
  rw [show 175 + 1 = 80 + 96 by decide, triRankChunk_add, Nat.zero_add, hTR_v5_0]
  rw [show 96 = 80 + 16 by decide, triRankChunk_add, Nat.zero_add, hTR_v5_1]
  exact hTR_v5_2
private theorem hPK_v5_0 : pluckerChunk 175 53 53 21 228 16 26 cML_v5 rIL_v5 726 40 241 0 0 = (841701, 16850601) := by decide +kernel
private theorem hPK_v5_1 : pluckerChunk 175 53 53 21 228 16 26 cML_v5 rIL_v5 726 40 201 841701 16850601 = (4048568, 117286344) := by decide +kernel
private theorem hPK_v5_2 : pluckerChunk 175 53 53 21 228 16 26 cML_v5 rIL_v5 726 40 161 4048568 117286344 = (6391848, 275562604) := by decide +kernel
private theorem hPK_v5_3 : pluckerChunk 175 53 53 21 228 16 26 cML_v5 rIL_v5 726 40 121 6391848 275562604 = (7573528, 401177938) := by decide +kernel
private theorem hPK_v5_4 : pluckerChunk 175 53 53 21 228 16 26 cML_v5 rIL_v5 726 40 81 7573528 401177938 = (7753592, 426385969) := by decide +kernel
private theorem hPK_v5_5 : pluckerChunk 175 53 53 21 228 16 26 cML_v5 rIL_v5 726 40 41 7753592 426385969 = (7753592, 426385969) := by decide +kernel
private theorem hPK_v5_6 : pluckerChunk 175 53 53 21 228 16 26 cML_v5 rIL_v5 726 40 1 7753592 426385969 = (7753592, 426385969) := by decide +kernel
private theorem hPK_v5_7 : pluckerChunk 175 53 53 21 228 16 26 cML_v5 rIL_v5 726 1 0 7753592 426385969 = (7753592, 426385969) := by decide +kernel
private theorem hPK_v5 : pluckerUGFast 175 53 53 21 228 16 = (7753592, 426385969) := by
  apply pluckerUGFast_of_chunk hMF_v5 hsB_v5 hML_v5 hRL_v5
  rw [show 53 + 228 = 40 + 241 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_0]
  rw [show 241 = 40 + 201 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_1]
  rw [show 201 = 40 + 161 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_2]
  rw [show 161 = 40 + 121 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_3]
  rw [show 121 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_4]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_5]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_6]
  exact hPK_v5_7

theorem proof14stage5 :
    skewCheck cell14.lo cell14.hi 25000 21 ⟨128, 175, 53, 53, 21, 16, 131⟩ = true := by
  change skewCheck 2751 2900 25000 21 ⟨128, 175, 53, 53, 21, 16, 131⟩ = true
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

theorem proof14stage6 :
    skewCheck cell14.lo cell14.hi 25000 18 ⟨110, 150, 45, 45, 18, 14, 131⟩ = true := by
  change skewCheck 2751 2900 25000 18 ⟨110, 150, 45, 45, 18, 14, 131⟩ = true
  exact skewCheck_of_vals hTS_v6 hTR_v6 hPK_z6 hPK_v6 (by decide +kernel)

private def cML_z7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 280, 296, 312, 328, 344, 359, 373, 386, 398, 409, 419, 428, 436, 443, 449, 454, 458, 461, 463]
private def rIL_z7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452]
private theorem hMF_z7 : cFastB 43 43 15 186 43 43 = 464 := by decide +kernel
private theorem hsB_z7 : Nat.sqrt 464 = 21 := by decide +kernel
private theorem hML_z7 : buildCMid 43 43 15 186 (nmin (143 + 1) 43) 0 = cML_z7 := by decide +kernel
private theorem hRL_z7 : buildRInf 15 464 200 1 = rIL_z7 := by decide +kernel
private theorem hPK_z7_0 : pluckerChunk 143 43 43 15 186 15 21 cML_z7 rIL_z7 464 40 189 0 0 = (649211, 12421139) := by decide +kernel
private theorem hPK_z7_1 : pluckerChunk 143 43 43 15 186 15 21 cML_z7 rIL_z7 464 40 149 649211 12421139 = (2214125, 69720891) := by decide +kernel
private theorem hPK_z7_2 : pluckerChunk 143 43 43 15 186 15 21 cML_z7 rIL_z7 464 40 109 2214125 69720891 = (3048285, 132424331) := by decide +kernel
private theorem hPK_z7_3 : pluckerChunk 143 43 43 15 186 15 21 cML_z7 rIL_z7 464 40 69 3048285 132424331 = (3201675, 149095366) := by decide +kernel
private theorem hPK_z7_4 : pluckerChunk 143 43 43 15 186 15 21 cML_z7 rIL_z7 464 40 29 3201675 149095366 = (3201675, 149095366) := by decide +kernel
private theorem hPK_z7_5 : pluckerChunk 143 43 43 15 186 15 21 cML_z7 rIL_z7 464 29 0 3201675 149095366 = (3201675, 149095366) := by decide +kernel
private theorem hPK_z7 : pluckerUGFast 143 43 43 15 186 15 = (3201675, 149095366) := by
  apply pluckerUGFast_of_chunk hMF_z7 hsB_z7 hML_z7 hRL_z7
  rw [show 43 + 186 = 40 + 189 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_0]
  rw [show 189 = 40 + 149 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_1]
  rw [show 149 = 40 + 109 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_2]
  rw [show 109 = 40 + 69 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_3]
  rw [show 69 = 40 + 29 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_4]
  exact hPK_z7_5
private def cML_v7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 280, 296, 312, 328, 344, 359, 373, 386, 398, 409, 419, 428, 436, 443, 449, 454, 458, 461, 463]
private def rIL_v7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352, 377, 403, 429, 456]
private theorem hMF_v7 : cFastB 43 43 15 186 43 43 = 464 := by decide +kernel
private theorem hsB_v7 : Nat.sqrt 464 = 21 := by decide +kernel
private theorem hML_v7 : buildCMid 43 43 15 186 (nmin (143 + 1) 43) 0 = cML_v7 := by decide +kernel
private theorem hRL_v7 : buildRInf 13 464 200 1 = rIL_v7 := by decide +kernel
private theorem hTS_v7 : triStatsFast 143 43 43 15 = (56840, 4653920, 1522720) := by decide +kernel
private theorem hTR_v7_0 : triRankChunk 105 43 43 15 80 64 0 = 498442 := by decide +kernel
private theorem hTR_v7_1 : triRankChunk 105 43 43 15 64 0 498442 = 1757043 := by decide +kernel
private theorem hTR_v7 : triRankFastB 105 143 43 43 15 = 1757043 := by
  apply triRankFastB_of_chunk
  rw [show 143 + 1 = 80 + 64 by decide, triRankChunk_add, Nat.zero_add, hTR_v7_0]
  exact hTR_v7_1
private theorem hPK_v7_0 : pluckerChunk 143 43 43 15 186 13 21 cML_v7 rIL_v7 464 40 189 0 0 = (660971, 11323495) := by decide +kernel
private theorem hPK_v7_1 : pluckerChunk 143 43 43 15 186 13 21 cML_v7 rIL_v7 464 40 149 660971 11323495 = (2267685, 66573939) := by decide +kernel
private theorem hPK_v7_2 : pluckerChunk 143 43 43 15 186 13 21 cML_v7 rIL_v7 464 40 109 2267685 66573939 = (3145045, 130550179) := by decide +kernel
private theorem hPK_v7_3 : pluckerChunk 143 43 43 15 186 13 21 cML_v7 rIL_v7 464 40 69 3145045 130550179 = (3327485, 150050701) := by decide +kernel
private theorem hPK_v7_4 : pluckerChunk 143 43 43 15 186 13 21 cML_v7 rIL_v7 464 40 29 3327485 150050701 = (3327485, 150050701) := by decide +kernel
private theorem hPK_v7_5 : pluckerChunk 143 43 43 15 186 13 21 cML_v7 rIL_v7 464 29 0 3327485 150050701 = (3327485, 150050701) := by decide +kernel
private theorem hPK_v7 : pluckerUGFast 143 43 43 15 186 13 = (3327485, 150050701) := by
  apply pluckerUGFast_of_chunk hMF_v7 hsB_v7 hML_v7 hRL_v7
  rw [show 43 + 186 = 40 + 189 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_0]
  rw [show 189 = 40 + 149 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_1]
  rw [show 149 = 40 + 109 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_2]
  rw [show 109 = 40 + 69 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_3]
  rw [show 69 = 40 + 29 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_4]
  exact hPK_v7_5

theorem proof14stage7 :
    skewCheck cell14.lo cell14.hi 25000 15 ⟨105, 143, 43, 43, 15, 13, 131⟩ = true := by
  change skewCheck 2751 2900 25000 15 ⟨105, 143, 43, 43, 15, 13, 131⟩ = true
  exact skewCheck_of_vals hTS_v7 hTR_v7 hPK_z7 hPK_v7 (by decide +kernel)

private def cML_z8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 279, 293, 306, 318, 329, 339, 348, 356, 363, 369, 374, 378, 381, 383]
private def rIL_z8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369]
private theorem hMF_z8 : cFastB 38 38 15 163 38 38 = 384 := by decide +kernel
private theorem hsB_z8 : Nat.sqrt 384 = 19 := by decide +kernel
private theorem hML_z8 : buildCMid 38 38 15 163 (nmin (125 + 1) 38) 0 = cML_z8 := by decide +kernel
private theorem hRL_z8 : buildRInf 15 384 200 1 = rIL_z8 := by decide +kernel
private theorem hPK_z8_0 : pluckerChunk 125 38 38 15 163 15 19 cML_z8 rIL_z8 384 40 161 0 0 = (541890, 10396600) := by decide +kernel
private theorem hPK_z8_1 : pluckerChunk 125 38 38 15 163 15 19 cML_z8 rIL_z8 384 40 121 541890 10396600 = (1544327, 50483400) := by decide +kernel
private theorem hPK_z8_2 : pluckerChunk 125 38 38 15 163 15 19 cML_z8 rIL_z8 384 40 81 1544327 50483400 = (1933032, 80506424) := by decide +kernel
private theorem hPK_z8_3 : pluckerChunk 125 38 38 15 163 15 19 cML_z8 rIL_z8 384 40 41 1933032 80506424 = (1943609, 81656859) := by decide +kernel
private theorem hPK_z8_4 : pluckerChunk 125 38 38 15 163 15 19 cML_z8 rIL_z8 384 40 1 1943609 81656859 = (1943609, 81656859) := by decide +kernel
private theorem hPK_z8_5 : pluckerChunk 125 38 38 15 163 15 19 cML_z8 rIL_z8 384 1 0 1943609 81656859 = (1943609, 81656859) := by decide +kernel
private theorem hPK_z8 : pluckerUGFast 125 38 38 15 163 15 = (1943609, 81656859) := by
  apply pluckerUGFast_of_chunk hMF_z8 hsB_z8 hML_z8 hRL_z8
  rw [show 38 + 163 = 40 + 161 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_0]
  rw [show 161 = 40 + 121 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_1]
  rw [show 121 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_2]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_3]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_4]
  exact hPK_z8_5
private def cML_v8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 279, 293, 306, 318, 329, 339, 348, 356, 363, 369, 374, 378, 381, 383]
private def rIL_v8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308, 331, 354, 378]
private theorem hMF_v8 : cFastB 38 38 15 163 38 38 = 384 := by decide +kernel
private theorem hsB_v8 : Nat.sqrt 384 = 19 := by decide +kernel
private theorem hML_v8 : buildCMid 38 38 15 163 (nmin (125 + 1) 38) 0 = cML_v8 := by decide +kernel
private theorem hRL_v8 : buildRInf 11 384 200 1 = rIL_v8 := by decide +kernel
private theorem hTS_v8 : triStatsFast 125 38 38 15 = (41088, 2945056, 989512) := by decide +kernel
private theorem hTR_v8_0 : triRankChunk 92 38 38 15 80 46 0 = 479083 := by decide +kernel
private theorem hTR_v8_1 : triRankChunk 92 38 38 15 46 0 479083 = 1114443 := by decide +kernel
private theorem hTR_v8 : triRankFastB 92 125 38 38 15 = 1114443 := by
  apply triRankFastB_of_chunk
  rw [show 125 + 1 = 80 + 46 by decide, triRankChunk_add, Nat.zero_add, hTR_v8_0]
  exact hTR_v8_1
private theorem hPK_v8_0 : pluckerChunk 125 38 38 15 163 11 19 cML_v8 rIL_v8 384 40 161 0 0 = (565385, 8580731) := by decide +kernel
private theorem hPK_v8_1 : pluckerChunk 125 38 38 15 163 11 19 cML_v8 rIL_v8 384 40 121 565385 8580731 = (1638148, 46667853) := by decide +kernel
private theorem hPK_v8_2 : pluckerChunk 125 38 38 15 163 11 19 cML_v8 rIL_v8 384 40 81 1638148 46667853 = (2097269, 80270398) := by decide +kernel
private theorem hPK_v8_3 : pluckerChunk 125 38 38 15 163 11 19 cML_v8 rIL_v8 384 40 41 2097269 80270398 = (2123049, 82960128) := by decide +kernel
private theorem hPK_v8_4 : pluckerChunk 125 38 38 15 163 11 19 cML_v8 rIL_v8 384 40 1 2123049 82960128 = (2123049, 82960128) := by decide +kernel
private theorem hPK_v8_5 : pluckerChunk 125 38 38 15 163 11 19 cML_v8 rIL_v8 384 1 0 2123049 82960128 = (2123049, 82960128) := by decide +kernel
private theorem hPK_v8 : pluckerUGFast 125 38 38 15 163 11 = (2123049, 82960128) := by
  apply pluckerUGFast_of_chunk hMF_v8 hsB_v8 hML_v8 hRL_v8
  rw [show 38 + 163 = 40 + 161 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_0]
  rw [show 161 = 40 + 121 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_1]
  rw [show 121 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_2]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_3]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_4]
  exact hPK_v8_5

theorem proof14stage8 :
    skewCheck cell14.lo cell14.hi 25000 15 ⟨92, 125, 38, 38, 15, 11, 131⟩ = true := by
  change skewCheck 2751 2900 25000 15 ⟨92, 125, 38, 38, 15, 11, 131⟩ = true
  exact skewCheck_of_vals hTS_v8 hTR_v8 hPK_z8 hPK_v8 (by decide +kernel)

end Koala7039
