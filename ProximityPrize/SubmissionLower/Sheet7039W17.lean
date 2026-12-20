import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks
def cell17 : WindowCert :=
  { lo := 3101, hi := 3200
    ones := ![
    ⟨194, 264, 85, 85, 39, 2, 102414⟩,
    ⟨213, 290, 94, 94, 44, 3, 46889⟩,
    ⟨213, 290, 94, 94, 44, 3, 46889⟩,
    ⟨213, 290, 94, 94, 44, 3, 46889⟩,
    ⟨213, 290, 94, 94, 44, 3, 46889⟩,
    ⟨213, 290, 94, 94, 44, 3, 46889⟩,
    ⟨268, 364, 118, 118, 57, 6, 82225⟩,
    ⟨304, 413, 133, 133, 63, 8, 180612⟩,
    ⟨304, 413, 133, 133, 62, 8, 235134⟩,
    ⟨329, 448, 145, 145, 67, 3, 1579⟩]
    h0 := ⟨59, 80, 28, 27, 12, 1, 64⟩
    h1 := ⟨59, 80, 28, 27, 12, 1, 64⟩
    mI := 0
    skI := ⟨59, 203, 66, 66, 31, 171, 1⟩
    mT := 0
    skT := ⟨59, 203, 66, 66, 31, 171, 1⟩
    mU := 0
    skU := ⟨59, 203, 66, 66, 31, 171, 1⟩
  }

private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1080, 1125, 1170, 1215, 1260, 1305, 1349, 1392, 1434, 1475, 1515, 1554, 1592, 1629, 1665, 1700, 1734, 1767, 1799, 1830, 1860, 1889, 1917, 1944, 1970, 1995, 2019, 2042, 2064, 2085, 2105, 2124, 2142, 2159, 2175, 2190, 2204, 2217, 2229, 2240, 2250, 2259, 2267, 2274, 2280, 2285, 2289, 2292, 2294]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138, 1172, 1207, 1242, 1278, 1314, 1351, 1388, 1426, 1464, 1503, 1542, 1582, 1622, 1663, 1704, 1746, 1788, 1831, 1874, 1918, 1962, 2007, 2052, 2098, 2144, 2191, 2238, 2286]
private theorem hMF_o4 : cFastB 94 94 44 384 94 94 = 2295 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 2295 = 47 := by decide +kernel
private theorem hML_o4 : buildCMid 94 94 44 384 (nmin (290 + 1) 94) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 3 2295 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 290 94 94 44 = (559980, 93914460, 34050360) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 213 94 94 44 80 211 0 = 1209523 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 213 94 94 44 80 131 1209523 = 10009154 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 213 94 94 44 80 51 10009154 = 30350814 := by decide +kernel
private theorem hTR_o4_3 : triRankChunk 213 94 94 44 51 0 30350814 = 34452879 := by decide +kernel
private theorem hTR_o4 : triRankFastB 213 290 94 94 44 = 34452879 := by
  apply triRankFastB_of_chunk
  rw [show 290 + 1 = 80 + 211 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 211 = 80 + 131 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  rw [show 131 = 80 + 51 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_2]
  exact hTR_o4_3
private theorem hPK_o4_0 : pluckerChunk 290 94 94 44 384 3 47 cML_o4 rIL_o4 2295 40 438 0 0 = (1603301, 11219080) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 290 94 94 44 384 3 47 cML_o4 rIL_o4 2295 40 398 1603301 11219080 = (11326291, 117821750) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 290 94 94 44 384 3 47 cML_o4 rIL_o4 2295 40 358 11326291 117821750 = (31110240, 479746234) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 290 94 94 44 384 3 47 cML_o4 rIL_o4 2295 40 318 31110240 479746234 = (49613436, 1256437055) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 290 94 94 44 384 3 47 cML_o4 rIL_o4 2295 40 278 49613436 1256437055 = (64718139, 2439833174) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 290 94 94 44 384 3 47 cML_o4 rIL_o4 2295 40 238 64718139 2439833174 = (76155239, 3788482074) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 290 94 94 44 384 3 47 cML_o4 rIL_o4 2295 40 198 76155239 3788482074 = (83920339, 5009250974) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 290 94 94 44 384 3 47 cML_o4 rIL_o4 2295 40 158 83920339 5009250974 = (88056094, 5817666225) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 290 94 94 44 384 3 47 cML_o4 rIL_o4 2295 40 118 88056094 5817666225 = (89237794, 6091839383) := by decide +kernel
private theorem hPK_o4_9 : pluckerChunk 290 94 94 44 384 3 47 cML_o4 rIL_o4 2295 40 78 89237794 6091839383 = (89270314, 6100543461) := by decide +kernel
private theorem hPK_o4_10 : pluckerChunk 290 94 94 44 384 3 47 cML_o4 rIL_o4 2295 40 38 89270314 6100543461 = (89270314, 6100543461) := by decide +kernel
private theorem hPK_o4_11 : pluckerChunk 290 94 94 44 384 3 47 cML_o4 rIL_o4 2295 38 0 89270314 6100543461 = (89270314, 6100543461) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 290 94 94 44 384 3 = (89270314, 6100543461) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 94 + 384 = 40 + 438 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 438 = 40 + 398 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 398 = 40 + 358 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 358 = 40 + 318 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 318 = 40 + 278 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 278 = 40 + 238 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 238 = 40 + 198 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 198 = 40 + 158 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  rw [show 158 = 40 + 118 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_8]
  rw [show 118 = 40 + 78 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_9]
  rw [show 78 = 40 + 38 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_10]
  exact hPK_o4_11
private theorem row_o4_ok : rowCheck cell17.lo cell17.hi 1 (cell17.ones 4) = true := by
  change rowCheck 3101 3200 1 ⟨213, 290, 94, 94, 44, 3, 46889⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

private def cML_o0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 860, 900, 940, 980, 1020, 1060, 1100, 1139, 1177, 1214, 1250, 1285, 1319, 1352, 1384, 1415, 1445, 1474, 1502, 1529, 1555, 1580, 1604, 1627, 1649, 1670, 1690, 1709, 1727, 1744, 1760, 1775, 1789, 1802, 1814, 1825, 1835, 1844, 1852, 1859, 1865, 1870, 1874, 1877, 1879]
private def rIL_o0 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891, 921, 952, 983, 1015, 1047, 1080, 1113, 1147, 1181, 1216, 1251, 1287, 1323, 1360, 1397, 1435, 1473, 1512, 1551, 1591, 1631, 1672, 1713, 1755, 1797, 1840]
private theorem hMF_o0 : cFastB 85 85 39 349 85 85 = 1880 := by decide +kernel
private theorem hsB_o0 : Nat.sqrt 1880 = 43 := by decide +kernel
private theorem hML_o0 : buildCMid 85 85 39 349 (nmin (264 + 1) 85) 0 = cML_o0 := by decide +kernel
private theorem hRL_o0 : buildRInf 2 1880 200 1 = rIL_o0 := by decide +kernel
private theorem hTS_o0 : triStatsFast 264 85 85 39 = (418300, 63806260, 22966320) := by decide +kernel
private theorem hTR_o0_0 : triRankChunk 194 85 85 39 80 185 0 = 1085335 := by decide +kernel
private theorem hTR_o0_1 : triRankChunk 194 85 85 39 80 105 1085335 = 9009075 := by decide +kernel
private theorem hTR_o0_2 : triRankChunk 194 85 85 39 80 25 9009075 = 22980615 := by decide +kernel
private theorem hTR_o0_3 : triRankChunk 194 85 85 39 25 0 22980615 = 23495415 := by decide +kernel
private theorem hTR_o0 : triRankFastB 194 264 85 85 39 = 23495415 := by
  apply triRankFastB_of_chunk
  rw [show 264 + 1 = 80 + 185 by decide, triRankChunk_add, Nat.zero_add, hTR_o0_0]
  rw [show 185 = 80 + 105 by decide, triRankChunk_add, Nat.zero_add, hTR_o0_1]
  rw [show 105 = 80 + 25 by decide, triRankChunk_add, Nat.zero_add, hTR_o0_2]
  exact hTR_o0_3
private theorem hPK_o0_0 : pluckerChunk 264 85 85 39 349 2 43 cML_o0 rIL_o0 1880 40 394 0 0 = (1454551, 8727304) := by decide +kernel
private theorem hPK_o0_1 : pluckerChunk 264 85 85 39 349 2 43 cML_o0 rIL_o0 1880 40 354 1454551 8727304 = (10198791, 96010734) := by decide +kernel
private theorem hPK_o0_2 : pluckerChunk 264 85 85 39 349 2 43 cML_o0 rIL_o0 1880 40 314 10198791 96010734 = (25342164, 395530992) := by decide +kernel
private theorem hPK_o0_3 : pluckerChunk 264 85 85 39 349 2 43 cML_o0 rIL_o0 1880 40 274 25342164 395530992 = (38429261, 1019729846) := by decide +kernel
private theorem hPK_o0_4 : pluckerChunk 264 85 85 39 349 2 43 cML_o0 rIL_o0 1880 40 234 38429261 1019729846 = (48597206, 1893842193) := by decide +kernel
private theorem hPK_o0_5 : pluckerChunk 264 85 85 39 349 2 43 cML_o0 rIL_o0 1880 40 194 48597206 1893842193 = (55757166, 2791789633) := by decide +kernel
private theorem hPK_o0_6 : pluckerChunk 264 85 85 39 349 2 43 cML_o0 rIL_o0 1880 40 154 55757166 2791789633 = (59913307, 3473715468) := by decide +kernel
private theorem hPK_o0_7 : pluckerChunk 264 85 85 39 349 2 43 cML_o0 rIL_o0 1880 40 114 59913307 3473715468 = (61365357, 3765355323) := by decide +kernel
private theorem hPK_o0_8 : pluckerChunk 264 85 85 39 349 2 43 cML_o0 rIL_o0 1880 40 74 61365357 3765355323 = (61457643, 3787024380) := by decide +kernel
private theorem hPK_o0_9 : pluckerChunk 264 85 85 39 349 2 43 cML_o0 rIL_o0 1880 40 34 61457643 3787024380 = (61457643, 3787024380) := by decide +kernel
private theorem hPK_o0_10 : pluckerChunk 264 85 85 39 349 2 43 cML_o0 rIL_o0 1880 34 0 61457643 3787024380 = (61457643, 3787024380) := by decide +kernel
private theorem hPK_o0 : pluckerUGFast 264 85 85 39 349 2 = (61457643, 3787024380) := by
  apply pluckerUGFast_of_chunk hMF_o0 hsB_o0 hML_o0 hRL_o0
  rw [show 85 + 349 = 40 + 394 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_0]
  rw [show 394 = 40 + 354 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_1]
  rw [show 354 = 40 + 314 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_2]
  rw [show 314 = 40 + 274 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_3]
  rw [show 274 = 40 + 234 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_4]
  rw [show 234 = 40 + 194 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_5]
  rw [show 194 = 40 + 154 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_6]
  rw [show 154 = 40 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_7]
  rw [show 114 = 40 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_8]
  rw [show 74 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_9]
  exact hPK_o0_10
private theorem row_o0_ok : rowCheck cell17.lo cell17.hi 1 (cell17.ones 0) = true := by
  change rowCheck 3101 3200 1 ⟨194, 264, 85, 85, 39, 2, 102414⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1769, 1827, 1885, 1943, 2000, 2056, 2111, 2165, 2218, 2270, 2321, 2371, 2420, 2468, 2515, 2561, 2606, 2650, 2693, 2735, 2776, 2816, 2855, 2893, 2930, 2966, 3001, 3035, 3068, 3100, 3131, 3161, 3190, 3218, 3245, 3271, 3296, 3320, 3343, 3365, 3386, 3406, 3425, 3443, 3460, 3476, 3491, 3505, 3518, 3530, 3541, 3551, 3560, 3568, 3575, 3581, 3586, 3590, 3593, 3595]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659, 1701, 1743, 1786, 1829, 1873, 1917, 1962, 2007, 2053, 2099, 2146, 2193, 2241, 2289, 2338, 2387, 2437, 2487, 2538, 2589, 2641, 2693, 2746, 2799, 2853, 2907, 2962, 3017, 3073, 3129, 3186, 3243, 3301, 3359, 3418, 3477, 3537]
private theorem hMF_o6 : cFastB 118 118 57 482 118 118 = 3596 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 3596 = 59 := by decide +kernel
private theorem hML_o6 : buildCMid 118 118 57 482 (nmin (364 + 1) 118) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 3596 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 364 118 118 57 = (1100376, 231649825, 84175748) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 268 118 118 57 50 315 0 = 400067 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 268 118 118 57 50 265 400067 = 2996092 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 268 118 118 57 50 215 2996092 = 10262117 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 268 118 118 57 50 165 10262117 = 24646578 := by decide +kernel
private theorem hTR_o6_4 : triRankChunk 268 118 118 57 50 115 24646578 = 47750358 := by decide +kernel
private theorem hTR_o6_5 : triRankChunk 268 118 118 57 50 65 47750358 = 74861533 := by decide +kernel
private theorem hTR_o6_6 : triRankChunk 268 118 118 57 50 15 74861533 = 85206226 := by decide +kernel
private theorem hTR_o6_7 : triRankChunk 268 118 118 57 15 0 85206226 = 85381326 := by decide +kernel
private theorem hTR_o6 : triRankFastB 268 364 118 118 57 = 85381326 := by
  apply triRankFastB_of_chunk
  rw [show 364 + 1 = 50 + 315 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 315 = 50 + 265 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 265 = 50 + 215 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  rw [show 215 = 50 + 165 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_3]
  rw [show 165 = 50 + 115 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_4]
  rw [show 115 = 50 + 65 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_5]
  rw [show 65 = 50 + 15 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_6]
  exact hTR_o6_7
private theorem hPK_o6_0 : pluckerChunk 364 118 118 57 482 6 59 cML_o6 rIL_o6 3596 28 572 0 0 = (738615, 6638906) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 364 118 118 57 482 6 59 cML_o6 rIL_o6 3596 28 544 738615 6638906 = (5274839, 59820590) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 364 118 118 57 482 6 59 cML_o6 rIL_o6 3596 28 516 5274839 59820590 = (16679208, 228861481) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 364 118 118 57 482 6 59 cML_o6 rIL_o6 3596 28 488 16679208 228861481 = (37458823, 604135720) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 364 118 118 57 482 6 59 cML_o6 rIL_o6 3596 28 460 37458823 604135720 = (65557678, 1286889588) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 364 118 118 57 482 6 59 cML_o6 rIL_o6 3596 28 432 65557678 1286889588 = (92316914, 2365707660) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 364 118 118 57 482 6 59 cML_o6 rIL_o6 3596 28 404 92316914 2365707660 = (116812595, 3893710786) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 364 118 118 57 482 6 59 cML_o6 rIL_o6 3596 28 376 116812595 3893710786 = (138639999, 5827988447) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 364 118 118 57 482 6 59 cML_o6 rIL_o6 3596 28 348 138639999 5827988447 = (157657851, 8041774035) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 364 118 118 57 482 6 59 cML_o6 rIL_o6 3596 28 320 157657851 8041774035 = (173856439, 10378925159) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 364 118 118 57 482 6 59 cML_o6 rIL_o6 3596 28 292 173856439 10378925159 = (187235763, 12681563035) := by decide +kernel
private theorem hPK_o6_11 : pluckerChunk 364 118 118 57 482 6 59 cML_o6 rIL_o6 3596 28 264 187235763 12681563035 = (197795823, 14791808879) := by decide +kernel
private theorem hPK_o6_12 : pluckerChunk 364 118 118 57 482 6 59 cML_o6 rIL_o6 3596 28 236 197795823 14791808879 = (205536700, 16551803590) := by decide +kernel
private theorem hPK_o6_13 : pluckerChunk 364 118 118 57 482 6 59 cML_o6 rIL_o6 3596 28 208 205536700 16551803590 = (210517921, 17819718741) := by decide +kernel
private theorem hPK_o6_14 : pluckerChunk 364 118 118 57 482 6 59 cML_o6 rIL_o6 3596 28 180 210517921 17819718741 = (213088930, 18543808064) := by decide +kernel
private theorem hPK_o6_15 : pluckerChunk 364 118 118 57 482 6 59 cML_o6 rIL_o6 3596 28 152 213088930 18543808064 = (213919263, 18800884246) := by decide +kernel
private theorem hPK_o6_16 : pluckerChunk 364 118 118 57 482 6 59 cML_o6 rIL_o6 3596 28 124 213919263 18800884246 = (213975534, 18819902325) := by decide +kernel
private theorem hPK_o6_17 : pluckerChunk 364 118 118 57 482 6 59 cML_o6 rIL_o6 3596 28 96 213975534 18819902325 = (213975534, 18819902325) := by decide +kernel
private theorem hPK_o6_18 : pluckerChunk 364 118 118 57 482 6 59 cML_o6 rIL_o6 3596 28 68 213975534 18819902325 = (213975534, 18819902325) := by decide +kernel
private theorem hPK_o6_19 : pluckerChunk 364 118 118 57 482 6 59 cML_o6 rIL_o6 3596 28 40 213975534 18819902325 = (213975534, 18819902325) := by decide +kernel
private theorem hPK_o6_20 : pluckerChunk 364 118 118 57 482 6 59 cML_o6 rIL_o6 3596 28 12 213975534 18819902325 = (213975534, 18819902325) := by decide +kernel
private theorem hPK_o6_21 : pluckerChunk 364 118 118 57 482 6 59 cML_o6 rIL_o6 3596 12 0 213975534 18819902325 = (213975534, 18819902325) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 364 118 118 57 482 6 = (213975534, 18819902325) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 118 + 482 = 28 + 572 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 572 = 28 + 544 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 544 = 28 + 516 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 516 = 28 + 488 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 488 = 28 + 460 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 460 = 28 + 432 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 432 = 28 + 404 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 404 = 28 + 376 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 376 = 28 + 348 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 348 = 28 + 320 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  rw [show 320 = 28 + 292 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_10]
  rw [show 292 = 28 + 264 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_11]
  rw [show 264 = 28 + 236 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_12]
  rw [show 236 = 28 + 208 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_13]
  rw [show 208 = 28 + 180 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_14]
  rw [show 180 = 28 + 152 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_15]
  rw [show 152 = 28 + 124 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_16]
  rw [show 124 = 28 + 96 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_17]
  rw [show 96 = 28 + 68 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_18]
  rw [show 68 = 28 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_19]
  rw [show 40 = 28 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_20]
  exact hPK_o6_21
private theorem row_o6_ok : rowCheck cell17.lo cell17.hi 1 (cell17.ones 6) = true := by
  change rowCheck 3101 3200 1 ⟨268, 364, 118, 118, 57, 6, 82225⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2080, 2144, 2208, 2272, 2336, 2400, 2464, 2528, 2591, 2653, 2714, 2774, 2833, 2891, 2948, 3004, 3059, 3113, 3166, 3218, 3269, 3319, 3368, 3416, 3463, 3509, 3554, 3598, 3641, 3683, 3724, 3764, 3803, 3841, 3878, 3914, 3949, 3983, 4016, 4048, 4079, 4109, 4138, 4166, 4193, 4219, 4244, 4268, 4291, 4313, 4334, 4354, 4373, 4391, 4408, 4424, 4439, 4453, 4466, 4478, 4489, 4499, 4508, 4516, 4523, 4529, 4534, 4538, 4541, 4543]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101, 2148, 2196, 2244, 2293, 2342, 2392, 2442, 2493, 2544, 2596, 2648, 2701, 2754, 2808, 2862, 2917, 2972, 3028, 3084, 3141, 3198, 3256, 3314, 3373, 3432, 3492, 3552, 3613, 3674, 3736, 3798, 3861, 3924, 3988, 4052, 4117, 4182, 4248, 4314, 4381, 4448, 4516]
private theorem hMF_o7 : cFastB 133 133 63 546 133 133 = 4544 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 4544 = 67 := by decide +kernel
private theorem hML_o7 : buildCMid 133 133 63 546 (nmin (413 + 1) 133) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 8 4544 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 413 133 133 63 = (1579040, 376845280, 136108000) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 304 133 133 63 50 364 0 = 444786 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 304 133 133 63 50 314 444786 = 3271786 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 304 133 133 63 50 264 3271786 = 11244411 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 304 133 133 63 50 214 11244411 = 27169341 := by decide +kernel
private theorem hTR_o7_4 : triRankChunk 304 133 133 63 50 164 27169341 = 53465226 := by decide +kernel
private theorem hTR_o7_5 : triRankChunk 304 133 133 63 50 114 53465226 = 90820111 := by decide +kernel
private theorem hTR_o7_6 : triRankChunk 304 133 133 63 50 64 90820111 = 127291226 := by decide +kernel
private theorem hTR_o7_7 : triRankChunk 304 133 133 63 50 14 127291226 = 138875326 := by decide +kernel
private theorem hTR_o7_8 : triRankChunk 304 133 133 63 14 0 138875326 = 139040106 := by decide +kernel
private theorem hTR_o7 : triRankFastB 304 413 133 133 63 = 139040106 := by
  apply triRankFastB_of_chunk
  rw [show 413 + 1 = 50 + 364 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 364 = 50 + 314 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 314 = 50 + 264 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  rw [show 264 = 50 + 214 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_3]
  rw [show 214 = 50 + 164 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_4]
  rw [show 164 = 50 + 114 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_5]
  rw [show 114 = 50 + 64 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_6]
  rw [show 64 = 50 + 14 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_7]
  exact hTR_o7_8
private theorem hPK_o7_0 : pluckerChunk 413 133 133 63 546 8 67 cML_o7 rIL_o7 4544 28 651 0 0 = (838960, 9217816) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 413 133 133 63 546 8 67 cML_o7 rIL_o7 4544 28 623 838960 9217816 = (6019037, 80269737) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 413 133 133 63 546 8 67 cML_o7 rIL_o7 4544 28 595 6019037 80269737 = (19126639, 300478320) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 413 133 133 63 546 8 67 cML_o7 rIL_o7 4544 28 567 19126639 300478320 = (43184739, 781911785) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 413 133 133 63 546 8 67 cML_o7 rIL_o7 4544 28 539 43184739 781911785 = (80166236, 1655013370) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 413 133 133 63 546 8 67 cML_o7 rIL_o7 4544 28 511 80166236 1655013370 = (119988274, 3044260610) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 413 133 133 63 546 8 67 cML_o7 rIL_o7 4544 28 483 119988274 3044260610 = (157367580, 5051320921) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 413 133 133 63 546 8 67 cML_o7 rIL_o7 4544 28 455 157367580 5051320921 = (191684623, 7707734334) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 413 133 133 63 546 8 67 cML_o7 rIL_o7 4544 28 427 191684623 7707734334 = (222566846, 10925755525) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 413 133 133 63 546 8 67 cML_o7 rIL_o7 4544 28 399 222566846 10925755525 = (249892438, 14534642597) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 413 133 133 63 546 8 67 cML_o7 rIL_o7 4544 28 371 249892438 14534642597 = (273655534, 18336045573) := by decide +kernel
private theorem hPK_o7_11 : pluckerChunk 413 133 133 63 546 8 67 cML_o7 rIL_o7 4544 28 343 273655534 18336045573 = (293856134, 22130464677) := by decide +kernel
private theorem hPK_o7_12 : pluckerChunk 413 133 133 63 546 8 67 cML_o7 rIL_o7 4544 28 315 293856134 22130464677 = (310494238, 25718400133) := by decide +kernel
private theorem hPK_o7_13 : pluckerChunk 413 133 133 63 546 8 67 cML_o7 rIL_o7 4544 28 287 310494238 25718400133 = (323569846, 28900352165) := by decide +kernel
private theorem hPK_o7_14 : pluckerChunk 413 133 133 63 546 8 67 cML_o7 rIL_o7 4544 28 259 323569846 28900352165 = (333086052, 31477708849) := by decide +kernel
private theorem hPK_o7_15 : pluckerChunk 413 133 133 63 546 8 67 cML_o7 rIL_o7 4544 28 231 333086052 31477708849 = (339188344, 33296556628) := by decide +kernel
private theorem hPK_o7_16 : pluckerChunk 413 133 133 63 546 8 67 cML_o7 rIL_o7 4544 28 203 339188344 33296556628 = (342374548, 34333502813) := by decide +kernel
private theorem hPK_o7_17 : pluckerChunk 413 133 133 63 546 8 67 cML_o7 rIL_o7 4544 28 175 342374548 34333502813 = (343456888, 34716710336) := by decide +kernel
private theorem hPK_o7_18 : pluckerChunk 413 133 133 63 546 8 67 cML_o7 rIL_o7 4544 28 147 343456888 34716710336 = (343549908, 34752359375) := by decide +kernel
private theorem hPK_o7_19 : pluckerChunk 413 133 133 63 546 8 67 cML_o7 rIL_o7 4544 28 119 343549908 34752359375 = (343549908, 34752359375) := by decide +kernel
private theorem hPK_o7_20 : pluckerChunk 413 133 133 63 546 8 67 cML_o7 rIL_o7 4544 28 91 343549908 34752359375 = (343549908, 34752359375) := by decide +kernel
private theorem hPK_o7_21 : pluckerChunk 413 133 133 63 546 8 67 cML_o7 rIL_o7 4544 28 63 343549908 34752359375 = (343549908, 34752359375) := by decide +kernel
private theorem hPK_o7_22 : pluckerChunk 413 133 133 63 546 8 67 cML_o7 rIL_o7 4544 28 35 343549908 34752359375 = (343549908, 34752359375) := by decide +kernel
private theorem hPK_o7_23 : pluckerChunk 413 133 133 63 546 8 67 cML_o7 rIL_o7 4544 28 7 343549908 34752359375 = (343549908, 34752359375) := by decide +kernel
private theorem hPK_o7_24 : pluckerChunk 413 133 133 63 546 8 67 cML_o7 rIL_o7 4544 7 0 343549908 34752359375 = (343549908, 34752359375) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 413 133 133 63 546 8 = (343549908, 34752359375) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 133 + 546 = 28 + 651 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 651 = 28 + 623 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 623 = 28 + 595 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 595 = 28 + 567 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 567 = 28 + 539 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 539 = 28 + 511 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 511 = 28 + 483 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 483 = 28 + 455 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 455 = 28 + 427 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 427 = 28 + 399 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  rw [show 399 = 28 + 371 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_10]
  rw [show 371 = 28 + 343 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_11]
  rw [show 343 = 28 + 315 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_12]
  rw [show 315 = 28 + 287 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_13]
  rw [show 287 = 28 + 259 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_14]
  rw [show 259 = 28 + 231 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_15]
  rw [show 231 = 28 + 203 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_16]
  rw [show 203 = 28 + 175 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_17]
  rw [show 175 = 28 + 147 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_18]
  rw [show 147 = 28 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_19]
  rw [show 119 = 28 + 91 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_20]
  rw [show 91 = 28 + 63 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_21]
  rw [show 63 = 28 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_22]
  rw [show 35 = 28 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_23]
  exact hPK_o7_24
private theorem row_o7_ok : rowCheck cell17.lo cell17.hi 1 (cell17.ones 7) = true := by
  change rowCheck 3101 3200 1 ⟨304, 413, 133, 133, 63, 8, 180612⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2079, 2142, 2205, 2268, 2331, 2394, 2457, 2520, 2583, 2645, 2706, 2766, 2825, 2883, 2940, 2996, 3051, 3105, 3158, 3210, 3261, 3311, 3360, 3408, 3455, 3501, 3546, 3590, 3633, 3675, 3716, 3756, 3795, 3833, 3870, 3906, 3941, 3975, 4008, 4040, 4071, 4101, 4130, 4158, 4185, 4211, 4236, 4260, 4283, 4305, 4326, 4346, 4365, 4383, 4400, 4416, 4431, 4445, 4458, 4470, 4481, 4491, 4500, 4508, 4515, 4521, 4526, 4530, 4533, 4535]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101, 2148, 2196, 2244, 2293, 2342, 2392, 2442, 2493, 2544, 2596, 2648, 2701, 2754, 2808, 2862, 2917, 2972, 3028, 3084, 3141, 3198, 3256, 3314, 3373, 3432, 3492, 3552, 3613, 3674, 3736, 3798, 3861, 3924, 3988, 4052, 4117, 4182, 4248, 4314, 4381, 4448, 4516]
private theorem hMF_o8 : cFastB 133 133 62 546 133 133 = 4536 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 4536 = 67 := by decide +kernel
private theorem hML_o8 : buildCMid 133 133 62 546 (nmin (413 + 1) 133) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 4536 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 413 133 133 62 = (1576260, 376178796, 135748032) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 304 133 133 62 50 364 0 = 444716 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 304 133 133 62 50 314 444716 = 3265914 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 304 133 133 62 50 264 3265914 = 11222739 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 304 133 133 62 50 214 11222739 = 27120369 := by decide +kernel
private theorem hTR_o8_4 : triRankChunk 304 133 133 62 50 164 27120369 = 53370054 := by decide +kernel
private theorem hTR_o8_5 : triRankChunk 304 133 133 62 50 114 53370054 = 90658739 := by decide +kernel
private theorem hTR_o8_6 : triRankChunk 304 133 133 62 50 64 90658739 = 127048659 := by decide +kernel
private theorem hTR_o8_7 : triRankChunk 304 133 133 62 50 14 127048659 = 138632518 := by decide +kernel
private theorem hTR_o8_8 : triRankChunk 304 133 133 62 14 0 138632518 = 138797298 := by decide +kernel
private theorem hTR_o8 : triRankFastB 304 413 133 133 62 = 138797298 := by
  apply triRankFastB_of_chunk
  rw [show 413 + 1 = 50 + 364 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 364 = 50 + 314 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 314 = 50 + 264 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  rw [show 264 = 50 + 214 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_3]
  rw [show 214 = 50 + 164 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_4]
  rw [show 164 = 50 + 114 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_5]
  rw [show 114 = 50 + 64 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_6]
  rw [show 64 = 50 + 14 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_7]
  exact hTR_o8_8
private theorem hPK_o8_0 : pluckerChunk 413 133 133 62 546 8 67 cML_o8 rIL_o8 4536 28 651 0 0 = (838960, 9217816) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 413 133 133 62 546 8 67 cML_o8 rIL_o8 4536 28 623 838960 9217816 = (6019037, 80269737) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 413 133 133 62 546 8 67 cML_o8 rIL_o8 4536 28 595 6019037 80269737 = (19126639, 300478320) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 413 133 133 62 546 8 67 cML_o8 rIL_o8 4536 28 567 19126639 300478320 = (43184739, 781911785) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 413 133 133 62 546 8 67 cML_o8 rIL_o8 4536 28 539 43184739 781911785 = (80137004, 1654988282) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 413 133 133 62 546 8 67 cML_o8 rIL_o8 4536 28 511 80137004 1654988282 = (119881208, 3044097579) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 413 133 133 62 546 8 67 cML_o8 rIL_o8 4536 28 483 119881208 3044097579 = (157184722, 5050250564) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 413 133 133 62 546 8 67 cML_o8 rIL_o8 4536 28 455 157184722 5050250564 = (191431765, 7704022950) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 413 133 133 62 546 8 67 cML_o8 rIL_o8 4536 28 427 191431765 7704022950 = (222249929, 10917903587) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 413 133 133 62 546 8 67 cML_o8 rIL_o8 4536 28 399 222249929 10917903587 = (249517617, 14521434427) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 413 133 133 62 546 8 67 cML_o8 rIL_o8 4536 28 371 249517617 14521434427 = (273229081, 18316593683) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 413 133 133 62 546 8 67 cML_o8 rIL_o8 4536 28 343 273229081 18316593683 = (293384321, 22104232811) := by decide +kernel
private theorem hPK_o8_12 : pluckerChunk 413 133 133 62 546 8 67 cML_o8 rIL_o8 4536 28 315 293384321 22104232811 = (309983337, 25685203267) := by decide +kernel
private theorem hPK_o8_13 : pluckerChunk 413 133 133 62 546 8 67 cML_o8 rIL_o8 4536 28 287 309983337 25685203267 = (323026129, 28860356507) := by decide +kernel
private theorem hPK_o8_14 : pluckerChunk 413 133 133 62 546 8 67 cML_o8 rIL_o8 4536 28 259 323026129 28860356507 = (332515791, 31431431839) := by decide +kernel
private theorem hPK_o8_15 : pluckerChunk 413 133 133 62 546 8 67 cML_o8 rIL_o8 4536 28 231 332515791 31431431839 = (338597811, 33244877037) := by decide +kernel
private theorem hPK_o8_16 : pluckerChunk 413 133 133 62 546 8 67 cML_o8 rIL_o8 4536 28 203 338597811 33244877037 = (341770015, 34277654811) := by decide +kernel
private theorem hPK_o8_17 : pluckerChunk 413 133 133 62 546 8 67 cML_o8 rIL_o8 4536 28 175 341770015 34277654811 = (342844627, 34658275531) := by decide +kernel
private theorem hPK_o8_18 : pluckerChunk 413 133 133 62 546 8 67 cML_o8 rIL_o8 4536 28 147 342844627 34658275531 = (342935967, 34693293479) := by decide +kernel
private theorem hPK_o8_19 : pluckerChunk 413 133 133 62 546 8 67 cML_o8 rIL_o8 4536 28 119 342935967 34693293479 = (342935967, 34693293479) := by decide +kernel
private theorem hPK_o8_20 : pluckerChunk 413 133 133 62 546 8 67 cML_o8 rIL_o8 4536 28 91 342935967 34693293479 = (342935967, 34693293479) := by decide +kernel
private theorem hPK_o8_21 : pluckerChunk 413 133 133 62 546 8 67 cML_o8 rIL_o8 4536 28 63 342935967 34693293479 = (342935967, 34693293479) := by decide +kernel
private theorem hPK_o8_22 : pluckerChunk 413 133 133 62 546 8 67 cML_o8 rIL_o8 4536 28 35 342935967 34693293479 = (342935967, 34693293479) := by decide +kernel
private theorem hPK_o8_23 : pluckerChunk 413 133 133 62 546 8 67 cML_o8 rIL_o8 4536 28 7 342935967 34693293479 = (342935967, 34693293479) := by decide +kernel
private theorem hPK_o8_24 : pluckerChunk 413 133 133 62 546 8 67 cML_o8 rIL_o8 4536 7 0 342935967 34693293479 = (342935967, 34693293479) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 413 133 133 62 546 8 = (342935967, 34693293479) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 133 + 546 = 28 + 651 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 651 = 28 + 623 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 623 = 28 + 595 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 595 = 28 + 567 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 567 = 28 + 539 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 539 = 28 + 511 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 511 = 28 + 483 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 483 = 28 + 455 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 455 = 28 + 427 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 427 = 28 + 399 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 399 = 28 + 371 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  rw [show 371 = 28 + 343 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_11]
  rw [show 343 = 28 + 315 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_12]
  rw [show 315 = 28 + 287 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_13]
  rw [show 287 = 28 + 259 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_14]
  rw [show 259 = 28 + 231 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_15]
  rw [show 231 = 28 + 203 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_16]
  rw [show 203 = 28 + 175 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_17]
  rw [show 175 = 28 + 147 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_18]
  rw [show 147 = 28 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_19]
  rw [show 119 = 28 + 91 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_20]
  rw [show 91 = 28 + 63 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_21]
  rw [show 63 = 28 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_22]
  rw [show 35 = 28 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_23]
  exact hPK_o8_24
private theorem row_o8_ok : rowCheck cell17.lo cell17.hi 1 (cell17.ones 8) = true := by
  change rowCheck 3101 3200 1 ⟨304, 413, 133, 133, 62, 8, 235134⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2080, 2145, 2211, 2278, 2346, 2414, 2482, 2550, 2618, 2686, 2754, 2822, 2890, 2958, 3026, 3094, 3161, 3227, 3292, 3356, 3419, 3481, 3542, 3602, 3661, 3719, 3776, 3832, 3887, 3941, 3994, 4046, 4097, 4147, 4196, 4244, 4291, 4337, 4382, 4426, 4469, 4511, 4552, 4592, 4631, 4669, 4706, 4742, 4777, 4811, 4844, 4876, 4907, 4937, 4966, 4994, 5021, 5047, 5072, 5096, 5119, 5141, 5162, 5182, 5201, 5219, 5236, 5252, 5267, 5281, 5294, 5306, 5317, 5327, 5336, 5344, 5351, 5357, 5362, 5366, 5369, 5371]
private def rIL_o9 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138, 1172, 1207, 1242, 1278, 1314, 1351, 1388, 1426, 1464, 1503, 1542, 1582, 1622, 1663, 1704, 1746, 1788, 1831, 1874, 1918, 1962, 2007, 2052, 2098, 2144, 2191, 2238, 2286, 2334, 2383, 2432, 2482, 2532, 2583, 2634, 2686, 2738, 2791, 2844, 2898, 2952, 3007, 3062, 3118, 3174, 3231, 3288, 3346, 3404, 3463, 3522, 3582, 3642, 3703, 3764, 3826, 3888, 3951, 4014, 4078, 4142, 4207, 4272, 4338, 4404, 4471, 4538, 4606, 4674, 4743, 4812, 4882, 4952, 5023, 5094, 5166, 5238, 5311]
private theorem hMF_o9 : cFastB 145 145 67 593 145 145 = 5372 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 5372 = 73 := by decide +kernel
private theorem hML_o9 : buildCMid 145 145 67 593 (nmin (448 + 1) 145) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 3 5372 200 1 = rIL_o9 := by decide +kernel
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
private theorem hPK_o9_0 : pluckerChunk 448 145 145 67 593 3 73 cML_o9 rIL_o9 5372 28 710 0 0 = (924360, 5533616) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 448 145 145 67 593 3 73 cML_o9 rIL_o9 5372 28 682 924360 5533616 = (6652397, 55432832) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 448 145 145 67 593 3 73 cML_o9 rIL_o9 5372 28 654 6652397 55432832 = (21209559, 226990885) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 448 145 145 67 593 3 73 cML_o9 rIL_o9 5372 28 626 21209559 226990885 = (48057859, 629161570) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 448 145 145 67 593 3 73 cML_o9 rIL_o9 5372 28 598 48057859 629161570 = (90090937, 1396660143) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 448 145 145 67 593 3 73 cML_o9 rIL_o9 5372 28 570 90090937 1396660143 = (142834444, 2678324063) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 448 145 145 67 593 3 73 cML_o9 rIL_o9 5372 28 542 142834444 2678324063 = (193805368, 4613975479) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 448 145 145 67 593 3 73 cML_o9 rIL_o9 5372 28 514 193805368 4613975479 = (241954712, 7325646877) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 448 145 145 67 593 3 73 cML_o9 rIL_o9 5372 28 486 241954712 7325646877 = (286580587, 10866624141) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 448 145 145 67 593 3 73 cML_o9 rIL_o9 5372 28 458 286580587 10866624141 = (327203580, 15161203876) := by decide +kernel
private theorem hPK_o9_10 : pluckerChunk 448 145 145 67 593 3 73 cML_o9 rIL_o9 5372 28 430 327203580 15161203876 = (363634408, 20023869292) := by decide +kernel
private theorem hPK_o9_11 : pluckerChunk 448 145 145 67 593 3 73 cML_o9 rIL_o9 5372 28 402 363634408 20023869292 = (395853588, 25223049460) := by decide +kernel
private theorem hPK_o9_12 : pluckerChunk 448 145 145 67 593 3 73 cML_o9 rIL_o9 5372 28 374 395853588 25223049460 = (423861120, 30522892092) := by decide +kernel
private theorem hPK_o9_13 : pluckerChunk 448 145 145 67 593 3 73 cML_o9 rIL_o9 5372 28 346 423861120 30522892092 = (447657004, 35687544900) := by decide +kernel
private theorem hPK_o9_14 : pluckerChunk 448 145 145 67 593 3 73 cML_o9 rIL_o9 5372 28 318 447657004 35687544900 = (467241240, 40481155596) := by decide +kernel
private theorem hPK_o9_15 : pluckerChunk 448 145 145 67 593 3 73 cML_o9 rIL_o9 5372 28 290 467241240 40481155596 = (482613833, 44667873332) := by decide +kernel
private theorem hPK_o9_16 : pluckerChunk 448 145 145 67 593 3 73 cML_o9 rIL_o9 5372 28 262 482613833 44667873332 = (493808737, 48022572701) := by decide +kernel
private theorem hPK_o9_17 : pluckerChunk 448 145 145 67 593 3 73 cML_o9 rIL_o9 5372 28 234 493808737 48022572701 = (501086385, 50400777477) := by decide +kernel
private theorem hPK_o9_18 : pluckerChunk 448 145 145 67 593 3 73 cML_o9 rIL_o9 5372 28 206 501086385 50400777477 = (505017529, 51793283998) := by decide +kernel
private theorem hPK_o9_19 : pluckerChunk 448 145 145 67 593 3 73 cML_o9 rIL_o9 5372 28 178 505017529 51793283998 = (506480249, 52353540870) := by decide +kernel
private theorem hPK_o9_20 : pluckerChunk 448 145 145 67 593 3 73 cML_o9 rIL_o9 5372 28 150 506480249 52353540870 = (506659585, 52427556239) := by decide +kernel
private theorem hPK_o9_21 : pluckerChunk 448 145 145 67 593 3 73 cML_o9 rIL_o9 5372 28 122 506659585 52427556239 = (506659585, 52427556239) := by decide +kernel
private theorem hPK_o9_22 : pluckerChunk 448 145 145 67 593 3 73 cML_o9 rIL_o9 5372 28 94 506659585 52427556239 = (506659585, 52427556239) := by decide +kernel
private theorem hPK_o9_23 : pluckerChunk 448 145 145 67 593 3 73 cML_o9 rIL_o9 5372 28 66 506659585 52427556239 = (506659585, 52427556239) := by decide +kernel
private theorem hPK_o9_24 : pluckerChunk 448 145 145 67 593 3 73 cML_o9 rIL_o9 5372 28 38 506659585 52427556239 = (506659585, 52427556239) := by decide +kernel
private theorem hPK_o9_25 : pluckerChunk 448 145 145 67 593 3 73 cML_o9 rIL_o9 5372 28 10 506659585 52427556239 = (506659585, 52427556239) := by decide +kernel
private theorem hPK_o9_26 : pluckerChunk 448 145 145 67 593 3 73 cML_o9 rIL_o9 5372 10 0 506659585 52427556239 = (506659585, 52427556239) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 448 145 145 67 593 3 = (506659585, 52427556239) := by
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
private theorem row_o9_ok : rowCheck cell17.lo cell17.hi 1 (cell17.ones 9) = true := by
  change rowCheck 3101 3200 1 ⟨329, 448, 145, 145, 67, 3, 1579⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 155, 166, 176, 185, 193, 200, 206, 211, 215, 218]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207]
private theorem hMF_h0 : cFastB 28 27 12 108 27 28 = 220 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 220 = 14 := by decide +kernel
private theorem hML_h0 : buildCMid 28 27 12 108 (nmin (80 + 1) 27) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 220 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 80 28 27 12 = (14754, 688868, 261870) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 59 28 27 12 80 1 0 = 252726 := by decide +kernel
private theorem hTR_h0_1 : triRankChunk 59 28 27 12 1 0 252726 = 252785 := by decide +kernel
private theorem hTR_h0 : triRankFastB 59 80 28 27 12 = 252785 := by
  apply triRankFastB_of_chunk
  rw [show 80 + 1 = 80 + 1 by decide, triRankChunk_add, Nat.zero_add, hTR_h0_0]
  exact hTR_h0_1
private theorem hPK_h0_0 : pluckerChunk 80 28 27 12 108 1 14 cML_h0 rIL_h0 220 40 96 0 0 = (298713, 1825924) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 80 28 27 12 108 1 14 cML_h0 rIL_h0 220 40 56 298713 1825924 = (616157, 10484055) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 80 28 27 12 108 1 14 cML_h0 rIL_h0 220 40 16 616157 10484055 = (649918, 12422985) := by decide +kernel
private theorem hPK_h0_3 : pluckerChunk 80 28 27 12 108 1 14 cML_h0 rIL_h0 220 16 0 649918 12422985 = (649918, 12422985) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 80 28 27 12 108 1 = (649918, 12422985) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 28 + 108 = 40 + 96 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 96 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_2]
  exact hPK_h0_3
private theorem row_h0_ok : rowCheck cell17.lo cell17.hi 2 (cell17.h0) = true := by
  change rowCheck 3101 3200 2 ⟨59, 80, 28, 27, 12, 1, 64⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

theorem window17_ok : windowCheck cell17 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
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

theorem proof17stage0 :
    skewCheck cell17.lo cell17.hi 25000 4 ⟨149, 203, 66, 66, 31, 59, 119⟩ = true := by
  change skewCheck 3101 3200 25000 4 ⟨149, 203, 66, 66, 31, 59, 119⟩ = true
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

theorem proof17stage1 :
    skewCheck cell17.lo cell17.hi 25000 8 ⟨137, 186, 59, 59, 27, 41, 124⟩ = true := by
  change skewCheck 3101 3200 25000 8 ⟨137, 186, 59, 59, 27, 41, 124⟩ = true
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

theorem proof17stage2 :
    skewCheck cell17.lo cell17.hi 25000 12 ⟨134, 182, 58, 58, 27, 31, 125⟩ = true := by
  change skewCheck 3101 3200 25000 12 ⟨134, 182, 58, 58, 27, 31, 125⟩ = true
  exact skewCheck_of_vals hTS_v2 hTR_v2 hPK_z2 hPK_v2 (by decide +kernel)

private def cML_z3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 573, 599, 624, 648, 671, 693, 714, 734, 753, 771, 788, 804, 819, 833, 846, 858, 869, 879, 888, 896, 903, 909, 914, 918, 921, 923]
private def rIL_z3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553, 584, 616, 648, 681, 714, 748, 782, 817, 852, 888]
private theorem hMF_z3 : cFastB 59 59 27 244 59 59 = 924 := by decide +kernel
private theorem hsB_z3 : Nat.sqrt 924 = 30 := by decide +kernel
private theorem hML_z3 : buildCMid 59 59 27 244 (nmin (185 + 1) 59) 0 = cML_z3 := by decide +kernel
private theorem hRL_z3 : buildRInf 16 924 200 1 = rIL_z3 := by decide +kernel
private theorem hPK_z3_0 : pluckerChunk 185 59 59 27 244 16 30 cML_z3 rIL_z3 924 40 263 0 0 = (901201, 18038991) := by decide +kernel
private theorem hPK_z3_1 : pluckerChunk 185 59 59 27 244 16 30 cML_z3 rIL_z3 924 40 223 901201 18038991 = (5039265, 135164185) := by decide +kernel
private theorem hPK_z3_2 : pluckerChunk 185 59 59 27 244 16 30 cML_z3 rIL_z3 924 40 183 5039265 135164185 = (8513984, 348497510) := by decide +kernel
private theorem hPK_z3_3 : pluckerChunk 185 59 59 27 244 16 30 cML_z3 rIL_z3 924 40 143 8513984 348497510 = (10510304, 549302750) := by decide +kernel
private theorem hPK_z3_4 : pluckerChunk 185 59 59 27 244 16 30 cML_z3 rIL_z3 924 40 103 10510304 549302750 = (11084124, 627837351) := by decide +kernel
private theorem hPK_z3_5 : pluckerChunk 185 59 59 27 244 16 30 cML_z3 rIL_z3 924 40 63 11084124 627837351 = (11088364, 628567413) := by decide +kernel
private theorem hPK_z3_6 : pluckerChunk 185 59 59 27 244 16 30 cML_z3 rIL_z3 924 40 23 11088364 628567413 = (11088364, 628567413) := by decide +kernel
private theorem hPK_z3_7 : pluckerChunk 185 59 59 27 244 16 30 cML_z3 rIL_z3 924 23 0 11088364 628567413 = (11088364, 628567413) := by decide +kernel
private theorem hPK_z3 : pluckerUGFast 185 59 59 27 244 16 = (11088364, 628567413) := by
  apply pluckerUGFast_of_chunk hMF_z3 hsB_z3 hML_z3 hRL_z3
  rw [show 59 + 244 = 40 + 263 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_0]
  rw [show 263 = 40 + 223 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_1]
  rw [show 223 = 40 + 183 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_2]
  rw [show 183 = 40 + 143 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_3]
  rw [show 143 = 40 + 103 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_4]
  rw [show 103 = 40 + 63 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_5]
  rw [show 63 = 40 + 23 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_6]
  exact hPK_z3_7
private def cML_v3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 573, 599, 624, 648, 671, 693, 714, 734, 753, 771, 788, 804, 819, 833, 846, 858, 869, 879, 888, 896, 903, 909, 914, 918, 921, 923]
private def rIL_v3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 546, 585, 625, 665, 706, 747, 789, 831, 874, 917]
private theorem hMF_v3 : cFastB 59 59 27 244 59 59 = 924 := by decide +kernel
private theorem hsB_v3 : Nat.sqrt 924 = 30 := by decide +kernel
private theorem hML_v3 : buildCMid 59 59 27 244 (nmin (185 + 1) 59) 0 = cML_v3 := by decide +kernel
private theorem hRL_v3 : buildRInf 25 924 200 1 = rIL_v3 := by decide +kernel
private theorem hTS_v3 : triStatsFast 185 59 59 27 = (144606, 15436960, 5502140) := by decide +kernel
private theorem hTR_v3_0 : triRankChunk 136 59 59 27 80 106 0 = 775054 := by decide +kernel
private theorem hTR_v3_1 : triRankChunk 136 59 59 27 80 26 775054 = 5334574 := by decide +kernel
private theorem hTR_v3_2 : triRankChunk 136 59 59 27 26 0 5334574 = 5718685 := by decide +kernel
private theorem hTR_v3 : triRankFastB 136 185 59 59 27 = 5718685 := by
  apply triRankFastB_of_chunk
  rw [show 185 + 1 = 80 + 106 by decide, triRankChunk_add, Nat.zero_add, hTR_v3_0]
  rw [show 106 = 80 + 26 by decide, triRankChunk_add, Nat.zero_add, hTR_v3_1]
  exact hTR_v3_2
private theorem hPK_v3_0 : pluckerChunk 185 59 59 27 244 25 30 cML_v3 rIL_v3 924 40 263 0 0 = (847651, 24598299) := by decide +kernel
private theorem hPK_v3_1 : pluckerChunk 185 59 59 27 244 25 30 cML_v3 rIL_v3 924 40 223 847651 24598299 = (4679895, 169613268) := by decide +kernel
private theorem hPK_v3_2 : pluckerChunk 185 59 59 27 244 25 30 cML_v3 rIL_v3 924 40 183 4679895 169613268 = (7768975, 391491228) := by decide +kernel
private theorem hPK_v3_3 : pluckerChunk 185 59 59 27 244 25 30 cML_v3 rIL_v3 924 40 143 7768975 391491228 = (9379655, 569989862) := by decide +kernel
private theorem hPK_v3_4 : pluckerChunk 185 59 59 27 244 25 30 cML_v3 rIL_v3 924 40 103 9379655 569989862 = (9669716, 612175347) := by decide +kernel
private theorem hPK_v3_5 : pluckerChunk 185 59 59 27 244 25 30 cML_v3 rIL_v3 924 40 63 9669716 612175347 = (9669716, 612175347) := by decide +kernel
private theorem hPK_v3_6 : pluckerChunk 185 59 59 27 244 25 30 cML_v3 rIL_v3 924 40 23 9669716 612175347 = (9669716, 612175347) := by decide +kernel
private theorem hPK_v3_7 : pluckerChunk 185 59 59 27 244 25 30 cML_v3 rIL_v3 924 23 0 9669716 612175347 = (9669716, 612175347) := by decide +kernel
private theorem hPK_v3 : pluckerUGFast 185 59 59 27 244 25 = (9669716, 612175347) := by
  apply pluckerUGFast_of_chunk hMF_v3 hsB_v3 hML_v3 hRL_v3
  rw [show 59 + 244 = 40 + 263 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_0]
  rw [show 263 = 40 + 223 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_1]
  rw [show 223 = 40 + 183 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_2]
  rw [show 183 = 40 + 143 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_3]
  rw [show 143 = 40 + 103 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_4]
  rw [show 103 = 40 + 63 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_5]
  rw [show 63 = 40 + 23 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_6]
  exact hPK_v3_7

theorem proof17stage3 :
    skewCheck cell17.lo cell17.hi 25000 16 ⟨136, 185, 59, 59, 27, 25, 125⟩ = true := by
  change skewCheck 3101 3200 25000 16 ⟨136, 185, 59, 59, 27, 25, 125⟩ = true
  exact skewCheck_of_vals hTS_v3 hTR_v3 hPK_z3 hPK_v3 (by decide +kernel)

private def cML_z4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 468, 491, 513, 534, 554, 573, 591, 608, 624, 639, 653, 666, 678, 689, 699, 708, 716, 723, 729, 734, 738, 741, 743]
private def rIL_z4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441, 471, 502, 533, 565, 597, 630, 663, 697, 731]
private theorem hMF_z4 : cFastB 53 53 23 220 53 53 = 744 := by decide +kernel
private theorem hsB_z4 : Nat.sqrt 744 = 27 := by decide +kernel
private theorem hML_z4 : buildCMid 53 53 23 220 (nmin (167 + 1) 53) 0 = cML_z4 := by decide +kernel
private theorem hRL_z4 : buildRInf 17 744 200 1 = rIL_z4 := by decide +kernel
private theorem hPK_z4_0 : pluckerChunk 167 53 53 23 220 17 27 cML_z4 rIL_z4 744 40 233 0 0 = (788151, 16569201) := by decide +kernel
private theorem hPK_z4_1 : pluckerChunk 167 53 53 23 220 17 27 cML_z4 rIL_z4 744 40 193 788151 16569201 = (3815367, 113939628) := by decide +kernel
private theorem hPK_z4_2 : pluckerChunk 167 53 53 23 220 17 27 cML_z4 rIL_z4 744 40 153 3815367 113939628 = (5952007, 259802228) := by decide +kernel
private theorem hPK_z4_3 : pluckerChunk 167 53 53 23 220 17 27 cML_z4 rIL_z4 744 40 113 5952007 259802228 = (6898872, 360611110) := by decide +kernel
private theorem hPK_z4_4 : pluckerChunk 167 53 53 23 220 17 27 cML_z4 rIL_z4 744 40 73 6898872 360611110 = (6975060, 371226746) := by decide +kernel
private theorem hPK_z4_5 : pluckerChunk 167 53 53 23 220 17 27 cML_z4 rIL_z4 744 40 33 6975060 371226746 = (6975060, 371226746) := by decide +kernel
private theorem hPK_z4_6 : pluckerChunk 167 53 53 23 220 17 27 cML_z4 rIL_z4 744 33 0 6975060 371226746 = (6975060, 371226746) := by decide +kernel
private theorem hPK_z4 : pluckerUGFast 167 53 53 23 220 17 = (6975060, 371226746) := by
  apply pluckerUGFast_of_chunk hMF_z4 hsB_z4 hML_z4 hRL_z4
  rw [show 53 + 220 = 40 + 233 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_0]
  rw [show 233 = 40 + 193 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_1]
  rw [show 193 = 40 + 153 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_2]
  rw [show 153 = 40 + 113 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_3]
  rw [show 113 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_4]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_5]
  exact hPK_z4_6
private def cML_v4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 468, 491, 513, 534, 554, 573, 591, 608, 624, 639, 653, 666, 678, 689, 699, 708, 716, 723, 729, 734, 738, 741, 743]
private def rIL_v4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 362, 394, 426, 459, 492, 526, 560, 595, 630, 666, 702, 739]
private theorem hMF_v4 : cFastB 53 53 23 220 53 53 = 744 := by decide +kernel
private theorem hsB_v4 : Nat.sqrt 744 = 27 := by decide +kernel
private theorem hML_v4 : buildCMid 53 53 23 220 (nmin (167 + 1) 53) 0 = cML_v4 := by decide +kernel
private theorem hRL_v4 : buildRInf 20 744 200 1 = rIL_v4 := by decide +kernel
private theorem hTS_v4 : triStatsFast 167 53 53 23 = (105276, 10137868, 3579868) := by decide +kernel
private theorem hTR_v4_0 : triRankChunk 123 53 53 23 80 88 0 = 700627 := by decide +kernel
private theorem hTR_v4_1 : triRankChunk 123 53 53 23 80 8 700627 = 3767391 := by decide +kernel
private theorem hTR_v4_2 : triRankChunk 123 53 53 23 8 0 3767391 = 3781521 := by decide +kernel
private theorem hTR_v4 : triRankFastB 123 167 53 53 23 = 3781521 := by
  apply triRankFastB_of_chunk
  rw [show 167 + 1 = 80 + 88 by decide, triRankChunk_add, Nat.zero_add, hTR_v4_0]
  rw [show 88 = 80 + 8 by decide, triRankChunk_add, Nat.zero_add, hTR_v4_1]
  exact hTR_v4_2
private theorem hPK_v4_0 : pluckerChunk 167 53 53 23 220 20 27 cML_v4 rIL_v4 744 40 233 0 0 = (770301, 18505737) := by decide +kernel
private theorem hPK_v4_1 : pluckerChunk 167 53 53 23 220 20 27 cML_v4 rIL_v4 744 40 193 770301 18505737 = (3707708, 122455622) := by decide +kernel
private theorem hPK_v4_2 : pluckerChunk 167 53 53 23 220 20 27 cML_v4 rIL_v4 744 40 153 3707708 122455622 = (5741908, 268274582) := by decide +kernel
private theorem hPK_v4_3 : pluckerChunk 167 53 53 23 220 20 27 cML_v4 rIL_v4 744 40 113 5741908 268274582 = (6587493, 360987559) := by decide +kernel
private theorem hPK_v4_4 : pluckerChunk 167 53 53 23 220 20 27 cML_v4 rIL_v4 744 40 73 6587493 360987559 = (6634327, 367667938) := by decide +kernel
private theorem hPK_v4_5 : pluckerChunk 167 53 53 23 220 20 27 cML_v4 rIL_v4 744 40 33 6634327 367667938 = (6634327, 367667938) := by decide +kernel
private theorem hPK_v4_6 : pluckerChunk 167 53 53 23 220 20 27 cML_v4 rIL_v4 744 33 0 6634327 367667938 = (6634327, 367667938) := by decide +kernel
private theorem hPK_v4 : pluckerUGFast 167 53 53 23 220 20 = (6634327, 367667938) := by
  apply pluckerUGFast_of_chunk hMF_v4 hsB_v4 hML_v4 hRL_v4
  rw [show 53 + 220 = 40 + 233 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_0]
  rw [show 233 = 40 + 193 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_1]
  rw [show 193 = 40 + 153 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_2]
  rw [show 153 = 40 + 113 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_3]
  rw [show 113 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_4]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_5]
  exact hPK_v4_6

theorem proof17stage4 :
    skewCheck cell17.lo cell17.hi 25000 17 ⟨123, 167, 53, 53, 23, 20, 125⟩ = true := by
  change skewCheck 3101 3200 25000 17 ⟨123, 167, 53, 53, 23, 20, 125⟩ = true
  exact skewCheck_of_vals hTS_v4 hTR_v4 hPK_z4 hPK_v4 (by decide +kernel)

private def cML_z5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 406, 426, 445, 463, 480, 496, 511, 525, 538, 550, 561, 571, 580, 588, 595, 601, 606, 610, 613, 615]
private def rIL_z5 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441, 471, 502, 533, 565, 597]
private theorem hMF_z5 : cFastB 48 48 21 203 48 48 = 616 := by decide +kernel
private theorem hsB_z5 : Nat.sqrt 616 = 24 := by decide +kernel
private theorem hML_z5 : buildCMid 48 48 21 203 (nmin (155 + 1) 48) 0 = cML_z5 := by decide +kernel
private theorem hRL_z5 : buildRInf 17 616 200 1 = rIL_z5 := by decide +kernel
private theorem hPK_z5_0 : pluckerChunk 155 48 48 21 203 17 24 cML_z5 rIL_z5 616 40 211 0 0 = (716751, 15071733) := by decide +kernel
private theorem hPK_z5_1 : pluckerChunk 155 48 48 21 203 17 24 cML_z5 rIL_z5 616 40 171 716751 15071733 = (3021761, 95394201) := by decide +kernel
private theorem hPK_z5_2 : pluckerChunk 155 48 48 21 203 17 24 cML_z5 rIL_z5 616 40 131 3021761 95394201 = (4440361, 198343321) := by decide +kernel
private theorem hPK_z5_3 : pluckerChunk 155 48 48 21 203 17 24 cML_z5 rIL_z5 616 40 91 4440361 198343321 = (4887987, 247087094) := by decide +kernel
private theorem hPK_z5_4 : pluckerChunk 155 48 48 21 203 17 24 cML_z5 rIL_z5 616 40 51 4887987 247087094 = (4891313, 247563017) := by decide +kernel
private theorem hPK_z5_5 : pluckerChunk 155 48 48 21 203 17 24 cML_z5 rIL_z5 616 40 11 4891313 247563017 = (4891313, 247563017) := by decide +kernel
private theorem hPK_z5_6 : pluckerChunk 155 48 48 21 203 17 24 cML_z5 rIL_z5 616 11 0 4891313 247563017 = (4891313, 247563017) := by decide +kernel
private theorem hPK_z5 : pluckerUGFast 155 48 48 21 203 17 = (4891313, 247563017) := by
  apply pluckerUGFast_of_chunk hMF_z5 hsB_z5 hML_z5 hRL_z5
  rw [show 48 + 203 = 40 + 211 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_0]
  rw [show 211 = 40 + 171 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_1]
  rw [show 171 = 40 + 131 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_2]
  rw [show 131 = 40 + 91 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_3]
  rw [show 91 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_4]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_5]
  exact hPK_z5_6
private def cML_v5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 406, 426, 445, 463, 480, 496, 511, 525, 538, 550, 561, 571, 580, 588, 595, 601, 606, 610, 613, 615]
private def rIL_v5 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441, 471, 502, 533, 565, 597]
private theorem hMF_v5 : cFastB 48 48 21 203 48 48 = 616 := by decide +kernel
private theorem hsB_v5 : Nat.sqrt 616 = 24 := by decide +kernel
private theorem hML_v5 : buildCMid 48 48 21 203 (nmin (155 + 1) 48) 0 = cML_v5 := by decide +kernel
private theorem hRL_v5 : buildRInf 17 616 200 1 = rIL_v5 := by decide +kernel
private theorem hTS_v5 : triStatsFast 155 48 48 21 = (81312, 7244930, 2506504) := by decide +kernel
private theorem hTR_v5_0 : triRankChunk 114 48 48 21 80 76 0 = 616242 := by decide +kernel
private theorem hTR_v5_1 : triRankChunk 114 48 48 21 76 0 616242 = 2715031 := by decide +kernel
private theorem hTR_v5 : triRankFastB 114 155 48 48 21 = 2715031 := by
  apply triRankFastB_of_chunk
  rw [show 155 + 1 = 80 + 76 by decide, triRankChunk_add, Nat.zero_add, hTR_v5_0]
  exact hTR_v5_1
private theorem hPK_v5_0 : pluckerChunk 155 48 48 21 203 17 24 cML_v5 rIL_v5 616 40 211 0 0 = (716751, 15071733) := by decide +kernel
private theorem hPK_v5_1 : pluckerChunk 155 48 48 21 203 17 24 cML_v5 rIL_v5 616 40 171 716751 15071733 = (3021761, 95394201) := by decide +kernel
private theorem hPK_v5_2 : pluckerChunk 155 48 48 21 203 17 24 cML_v5 rIL_v5 616 40 131 3021761 95394201 = (4440361, 198343321) := by decide +kernel
private theorem hPK_v5_3 : pluckerChunk 155 48 48 21 203 17 24 cML_v5 rIL_v5 616 40 91 4440361 198343321 = (4887987, 247087094) := by decide +kernel
private theorem hPK_v5_4 : pluckerChunk 155 48 48 21 203 17 24 cML_v5 rIL_v5 616 40 51 4887987 247087094 = (4891313, 247563017) := by decide +kernel
private theorem hPK_v5_5 : pluckerChunk 155 48 48 21 203 17 24 cML_v5 rIL_v5 616 40 11 4891313 247563017 = (4891313, 247563017) := by decide +kernel
private theorem hPK_v5_6 : pluckerChunk 155 48 48 21 203 17 24 cML_v5 rIL_v5 616 11 0 4891313 247563017 = (4891313, 247563017) := by decide +kernel
private theorem hPK_v5 : pluckerUGFast 155 48 48 21 203 17 = (4891313, 247563017) := by
  apply pluckerUGFast_of_chunk hMF_v5 hsB_v5 hML_v5 hRL_v5
  rw [show 48 + 203 = 40 + 211 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_0]
  rw [show 211 = 40 + 171 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_1]
  rw [show 171 = 40 + 131 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_2]
  rw [show 131 = 40 + 91 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_3]
  rw [show 91 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_4]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_5]
  exact hPK_v5_6

theorem proof17stage5 :
    skewCheck cell17.lo cell17.hi 25000 17 ⟨114, 155, 48, 48, 21, 17, 124⟩ = true := by
  change skewCheck 3101 3200 25000 17 ⟨114, 155, 48, 48, 21, 17, 124⟩ = true
  exact skewCheck_of_vals hTS_v5 hTR_v5 hPK_z5 hPK_v5 (by decide +kernel)

private def cML_z6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 390, 410, 430, 449, 467, 484, 500, 515, 529, 542, 554, 565, 575, 584, 592, 599, 605, 610, 614, 617, 619]
private def rIL_z6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454, 486, 519, 552, 586]
private theorem hMF_z6 : cFastB 49 49 19 210 49 49 = 620 := by decide +kernel
private theorem hsB_z6 : Nat.sqrt 620 = 24 := by decide +kernel
private theorem hML_z6 : buildCMid 49 49 19 210 (nmin (161 + 1) 49) 0 = cML_z6 := by decide +kernel
private theorem hRL_z6 : buildRInf 19 620 200 1 = rIL_z6 := by decide +kernel
private theorem hPK_z6_0 : pluckerChunk 161 49 49 19 210 19 24 cML_z6 rIL_z6 620 40 219 0 0 = (740551, 17051991) := by decide +kernel
private theorem hPK_z6_1 : pluckerChunk 161 49 49 19 210 19 24 cML_z6 rIL_z6 620 40 179 740551 17051991 = (3141011, 105255876) := by decide +kernel
private theorem hPK_z6_2 : pluckerChunk 161 49 49 19 210 19 24 cML_z6 rIL_z6 620 40 139 3141011 105255876 = (4664011, 218617676) := by decide +kernel
private theorem hPK_z6_3 : pluckerChunk 161 49 49 19 210 19 24 cML_z6 rIL_z6 620 40 99 4664011 218617676 = (5201572, 278560501) := by decide +kernel
private theorem hPK_z6_4 : pluckerChunk 161 49 49 19 210 19 24 cML_z6 rIL_z6 620 40 59 5201572 278560501 = (5211001, 279928887) := by decide +kernel
private theorem hPK_z6_5 : pluckerChunk 161 49 49 19 210 19 24 cML_z6 rIL_z6 620 40 19 5211001 279928887 = (5211001, 279928887) := by decide +kernel
private theorem hPK_z6_6 : pluckerChunk 161 49 49 19 210 19 24 cML_z6 rIL_z6 620 19 0 5211001 279928887 = (5211001, 279928887) := by decide +kernel
private theorem hPK_z6 : pluckerUGFast 161 49 49 19 210 19 = (5211001, 279928887) := by
  apply pluckerUGFast_of_chunk hMF_z6 hsB_z6 hML_z6 hRL_z6
  rw [show 49 + 210 = 40 + 219 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_0]
  rw [show 219 = 40 + 179 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_1]
  rw [show 179 = 40 + 139 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_2]
  rw [show 139 = 40 + 99 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_3]
  rw [show 99 = 40 + 59 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_4]
  rw [show 59 = 40 + 19 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_5]
  exact hPK_z6_6
private def cML_v6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 390, 410, 430, 449, 467, 484, 500, 515, 529, 542, 554, 565, 575, 584, 592, 599, 605, 610, 614, 617, 619]
private def rIL_v6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526, 555, 585, 615]
private theorem hMF_v6 : cFastB 49 49 19 210 49 49 = 620 := by decide +kernel
private theorem hsB_v6 : Nat.sqrt 620 = 24 := by decide +kernel
private theorem hML_v6 : buildCMid 49 49 19 210 (nmin (161 + 1) 49) 0 = cML_v6 := by decide +kernel
private theorem hRL_v6 : buildRInf 14 620 200 1 = rIL_v6 := by decide +kernel
private theorem hTS_v6 : triStatsFast 161 49 49 19 = (85250, 7871830, 2645410) := by decide +kernel
private theorem hTR_v6_0 : triRankChunk 118 49 49 19 80 82 0 = 580646 := by decide +kernel
private theorem hTR_v6_1 : triRankChunk 118 49 49 19 80 2 580646 = 2942042 := by decide +kernel
private theorem hTR_v6_2 : triRankChunk 118 49 49 19 2 0 2942042 = 2942511 := by decide +kernel
private theorem hTR_v6 : triRankFastB 118 161 49 49 19 = 2942511 := by
  apply triRankFastB_of_chunk
  rw [show 161 + 1 = 80 + 82 by decide, triRankChunk_add, Nat.zero_add, hTR_v6_0]
  rw [show 82 = 80 + 2 by decide, triRankChunk_add, Nat.zero_add, hTR_v6_1]
  exact hTR_v6_2
private theorem hPK_v6_0 : pluckerChunk 161 49 49 19 210 14 24 cML_v6 rIL_v6 620 40 219 0 0 = (770301, 13883931) := by decide +kernel
private theorem hPK_v6_1 : pluckerChunk 161 49 49 19 210 14 24 cML_v6 rIL_v6 620 40 179 770301 13883931 = (3302935, 93108904) := by decide +kernel
private theorem hPK_v6_2 : pluckerChunk 161 49 49 19 210 14 24 cML_v6 rIL_v6 620 40 139 3302935 93108904 = (4969935, 207618904) := by decide +kernel
private theorem hPK_v6_3 : pluckerChunk 161 49 49 19 210 14 24 cML_v6 rIL_v6 620 40 99 4969935 207618904 = (5646720, 279623919) := by decide +kernel
private theorem hPK_v6_4 : pluckerChunk 161 49 49 19 210 14 24 cML_v6 rIL_v6 620 40 59 5646720 279623919 = (5679710, 284205761) := by decide +kernel
private theorem hPK_v6_5 : pluckerChunk 161 49 49 19 210 14 24 cML_v6 rIL_v6 620 40 19 5679710 284205761 = (5679710, 284205761) := by decide +kernel
private theorem hPK_v6_6 : pluckerChunk 161 49 49 19 210 14 24 cML_v6 rIL_v6 620 19 0 5679710 284205761 = (5679710, 284205761) := by decide +kernel
private theorem hPK_v6 : pluckerUGFast 161 49 49 19 210 14 = (5679710, 284205761) := by
  apply pluckerUGFast_of_chunk hMF_v6 hsB_v6 hML_v6 hRL_v6
  rw [show 49 + 210 = 40 + 219 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_0]
  rw [show 219 = 40 + 179 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_1]
  rw [show 179 = 40 + 139 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_2]
  rw [show 139 = 40 + 99 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_3]
  rw [show 99 = 40 + 59 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_4]
  rw [show 59 = 40 + 19 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_5]
  exact hPK_v6_6

theorem proof17stage6 :
    skewCheck cell17.lo cell17.hi 25000 19 ⟨118, 161, 49, 49, 19, 14, 119⟩ = true := by
  change skewCheck 3101 3200 25000 19 ⟨118, 161, 49, 49, 19, 14, 119⟩ = true
  exact skewCheck_of_vals hTS_v6 hTR_v6 hPK_z6 hPK_v6 (by decide +kernel)

private def cML_z7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 280, 296, 312, 327, 341, 354, 366, 377, 387, 396, 404, 411, 417, 422, 426, 429, 431]
private def rIL_z7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424]
private theorem hMF_z7 : cFastB 41 41 15 178 41 41 = 432 := by decide +kernel
private theorem hsB_z7 : Nat.sqrt 432 = 20 := by decide +kernel
private theorem hML_z7 : buildCMid 41 41 15 178 (nmin (137 + 1) 41) 0 = cML_z7 := by decide +kernel
private theorem hRL_z7 : buildRInf 15 432 200 1 = rIL_z7 := by decide +kernel
private theorem hPK_z7_0 : pluckerChunk 137 41 41 15 178 15 20 cML_z7 rIL_z7 432 40 179 0 0 = (613931, 11748245) := by decide +kernel
private theorem hPK_z7_1 : pluckerChunk 137 41 41 15 178 15 20 cML_z7 rIL_z7 432 40 139 613931 11748245 = (1964537, 62925268) := by decide +kernel
private theorem hPK_z7_2 : pluckerChunk 137 41 41 15 178 15 20 cML_z7 rIL_z7 432 40 99 1964537 62925268 = (2626057, 113423827) := by decide +kernel
private theorem hPK_z7_3 : pluckerChunk 137 41 41 15 178 15 20 cML_z7 rIL_z7 432 40 59 2626057 113423827 = (2705923, 122094740) := by decide +kernel
private theorem hPK_z7_4 : pluckerChunk 137 41 41 15 178 15 20 cML_z7 rIL_z7 432 40 19 2705923 122094740 = (2705923, 122094740) := by decide +kernel
private theorem hPK_z7_5 : pluckerChunk 137 41 41 15 178 15 20 cML_z7 rIL_z7 432 19 0 2705923 122094740 = (2705923, 122094740) := by decide +kernel
private theorem hPK_z7 : pluckerUGFast 137 41 41 15 178 15 = (2705923, 122094740) := by
  apply pluckerUGFast_of_chunk hMF_z7 hsB_z7 hML_z7 hRL_z7
  rw [show 41 + 178 = 40 + 179 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_0]
  rw [show 179 = 40 + 139 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_1]
  rw [show 139 = 40 + 99 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_2]
  rw [show 99 = 40 + 59 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_3]
  rw [show 59 = 40 + 19 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_4]
  exact hPK_z7_5
private def cML_v7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 280, 296, 312, 327, 341, 354, 366, 377, 387, 396, 404, 411, 417, 422, 426, 429, 431]
private def rIL_v7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352, 377, 403, 429]
private theorem hMF_v7 : cFastB 41 41 15 178 41 41 = 432 := by decide +kernel
private theorem hsB_v7 : Nat.sqrt 432 = 20 := by decide +kernel
private theorem hML_v7 : buildCMid 41 41 15 178 (nmin (137 + 1) 41) 0 = cML_v7 := by decide +kernel
private theorem hRL_v7 : buildRInf 13 432 200 1 = rIL_v7 := by decide +kernel
private theorem hTS_v7 : triStatsFast 137 41 41 15 = (50760, 3979656, 1305992) := by decide +kernel
private theorem hTR_v7_0 : triRankChunk 100 41 41 15 80 58 0 = 473782 := by decide +kernel
private theorem hTR_v7_1 : triRankChunk 100 41 41 15 58 0 473782 = 1483726 := by decide +kernel
private theorem hTR_v7 : triRankFastB 100 137 41 41 15 = 1483726 := by
  apply triRankFastB_of_chunk
  rw [show 137 + 1 = 80 + 58 by decide, triRankChunk_add, Nat.zero_add, hTR_v7_0]
  exact hTR_v7_1
private theorem hPK_v7_0 : pluckerChunk 137 41 41 15 178 13 20 cML_v7 rIL_v7 432 40 179 0 0 = (625691, 10721161) := by decide +kernel
private theorem hPK_v7_1 : pluckerChunk 137 41 41 15 178 13 20 cML_v7 rIL_v7 432 40 139 625691 10721161 = (2015118, 60296789) := by decide +kernel
private theorem hPK_v7_2 : pluckerChunk 137 41 41 15 178 13 20 cML_v7 rIL_v7 432 40 99 2015118 60296789 = (2716158, 112295109) := by decide +kernel
private theorem hPK_v7_3 : pluckerChunk 137 41 41 15 178 13 20 cML_v7 rIL_v7 432 40 59 2716158 112295109 = (2815898, 122938746) := by decide +kernel
private theorem hPK_v7_4 : pluckerChunk 137 41 41 15 178 13 20 cML_v7 rIL_v7 432 40 19 2815898 122938746 = (2815898, 122938746) := by decide +kernel
private theorem hPK_v7_5 : pluckerChunk 137 41 41 15 178 13 20 cML_v7 rIL_v7 432 19 0 2815898 122938746 = (2815898, 122938746) := by decide +kernel
private theorem hPK_v7 : pluckerUGFast 137 41 41 15 178 13 = (2815898, 122938746) := by
  apply pluckerUGFast_of_chunk hMF_v7 hsB_v7 hML_v7 hRL_v7
  rw [show 41 + 178 = 40 + 179 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_0]
  rw [show 179 = 40 + 139 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_1]
  rw [show 139 = 40 + 99 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_2]
  rw [show 99 = 40 + 59 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_3]
  rw [show 59 = 40 + 19 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_4]
  exact hPK_v7_5

theorem proof17stage7 :
    skewCheck cell17.lo cell17.hi 25000 15 ⟨100, 137, 41, 41, 15, 13, 125⟩ = true := by
  change skewCheck 3101 3200 25000 15 ⟨100, 137, 41, 41, 15, 13, 125⟩ = true
  exact skewCheck_of_vals hTS_v7 hTR_v7 hPK_z7 hPK_v7 (by decide +kernel)

private def cML_z8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 279, 293, 306, 318, 329, 339, 348, 356, 363, 369, 374, 378, 381, 383]
private def rIL_z8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369]
private theorem hMF_z8 : cFastB 38 38 15 164 38 38 = 384 := by decide +kernel
private theorem hsB_z8 : Nat.sqrt 384 = 19 := by decide +kernel
private theorem hML_z8 : buildCMid 38 38 15 164 (nmin (126 + 1) 38) 0 = cML_z8 := by decide +kernel
private theorem hRL_z8 : buildRInf 15 384 200 1 = rIL_z8 := by decide +kernel
private theorem hPK_z8_0 : pluckerChunk 126 38 38 15 164 15 19 cML_z8 rIL_z8 384 40 162 0 0 = (547754, 10508718) := by decide +kernel
private theorem hPK_z8_1 : pluckerChunk 126 38 38 15 164 15 19 cML_z8 rIL_z8 384 40 122 547754 10508718 = (1565551, 51236601) := by decide +kernel
private theorem hPK_z8_2 : pluckerChunk 126 38 38 15 164 15 19 cML_z8 rIL_z8 384 40 82 1565551 51236601 = (1969401, 82495006) := by decide +kernel
private theorem hPK_z8_3 : pluckerChunk 126 38 38 15 164 15 19 cML_z8 rIL_z8 384 40 42 1969401 82495006 = (1982407, 83910368) := by decide +kernel
private theorem hPK_z8_4 : pluckerChunk 126 38 38 15 164 15 19 cML_z8 rIL_z8 384 40 2 1982407 83910368 = (1982407, 83910368) := by decide +kernel
private theorem hPK_z8_5 : pluckerChunk 126 38 38 15 164 15 19 cML_z8 rIL_z8 384 2 0 1982407 83910368 = (1982407, 83910368) := by decide +kernel
private theorem hPK_z8 : pluckerUGFast 126 38 38 15 164 15 = (1982407, 83910368) := by
  apply pluckerUGFast_of_chunk hMF_z8 hsB_z8 hML_z8 hRL_z8
  rw [show 38 + 164 = 40 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_0]
  rw [show 162 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_1]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_2]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_3]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_4]
  exact hPK_z8_5
private def cML_v8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 279, 293, 306, 318, 329, 339, 348, 356, 363, 369, 374, 378, 381, 383]
private def rIL_v8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308, 331, 354, 378]
private theorem hMF_v8 : cFastB 38 38 15 164 38 38 = 384 := by decide +kernel
private theorem hsB_v8 : Nat.sqrt 384 = 19 := by decide +kernel
private theorem hML_v8 : buildCMid 38 38 15 164 (nmin (126 + 1) 38) 0 = cML_v8 := by decide +kernel
private theorem hRL_v8 : buildRInf 11 384 200 1 = rIL_v8 := by decide +kernel
private theorem hTS_v8 : triStatsFast 126 38 38 15 = (41472, 2993440, 999008) := by decide +kernel
private theorem hTR_v8_0 : triRankChunk 92 38 38 15 80 47 0 = 461430 := by decide +kernel
private theorem hTR_v8_1 : triRankChunk 92 38 38 15 47 0 461430 = 1114454 := by decide +kernel
private theorem hTR_v8 : triRankFastB 92 126 38 38 15 = 1114454 := by
  apply triRankFastB_of_chunk
  rw [show 126 + 1 = 80 + 47 by decide, triRankChunk_add, Nat.zero_add, hTR_v8_0]
  exact hTR_v8_1
private theorem hPK_v8_0 : pluckerChunk 126 38 38 15 164 11 19 cML_v8 rIL_v8 384 40 162 0 0 = (571249, 8669354) := by decide +kernel
private theorem hPK_v8_1 : pluckerChunk 126 38 38 15 164 11 19 cML_v8 rIL_v8 384 40 122 571249 8669354 = (1659372, 47327233) := by decide +kernel
private theorem hPK_v8_2 : pluckerChunk 126 38 38 15 164 11 19 cML_v8 rIL_v8 384 40 82 1659372 47327233 = (2133811, 82110514) := by decide +kernel
private theorem hPK_v8_3 : pluckerChunk 126 38 38 15 164 11 19 cML_v8 rIL_v8 384 40 42 2133811 82110514 = (2163621, 85225224) := by decide +kernel
private theorem hPK_v8_4 : pluckerChunk 126 38 38 15 164 11 19 cML_v8 rIL_v8 384 40 2 2163621 85225224 = (2163621, 85225224) := by decide +kernel
private theorem hPK_v8_5 : pluckerChunk 126 38 38 15 164 11 19 cML_v8 rIL_v8 384 2 0 2163621 85225224 = (2163621, 85225224) := by decide +kernel
private theorem hPK_v8 : pluckerUGFast 126 38 38 15 164 11 = (2163621, 85225224) := by
  apply pluckerUGFast_of_chunk hMF_v8 hsB_v8 hML_v8 hRL_v8
  rw [show 38 + 164 = 40 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_0]
  rw [show 162 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_1]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_2]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_3]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_4]
  exact hPK_v8_5

theorem proof17stage8 :
    skewCheck cell17.lo cell17.hi 25000 15 ⟨92, 126, 38, 38, 15, 11, 119⟩ = true := by
  change skewCheck 3101 3200 25000 15 ⟨92, 126, 38, 38, 15, 11, 119⟩ = true
  exact skewCheck_of_vals hTS_v8 hTR_v8 hPK_z8 hPK_v8 (by decide +kernel)

private def cML_z9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 217, 231, 244, 256, 267, 277, 286, 294, 301, 307, 312, 316, 319, 321]
private def rIL_z9 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303]
private theorem hMF_z9 : cFastB 35 35 13 151 35 35 = 322 := by decide +kernel
private theorem hsB_z9 : Nat.sqrt 322 = 17 := by decide +kernel
private theorem hML_z9 : buildCMid 35 35 13 151 (nmin (116 + 1) 35) 0 = cML_z9 := by decide +kernel
private theorem hRL_z9 : buildRInf 13 322 200 1 = rIL_z9 := by decide +kernel
private theorem hPK_z9_0 : pluckerChunk 116 35 35 13 151 13 17 cML_z9 rIL_z9 322 40 146 0 0 = (478460, 8446948) := by decide +kernel
private theorem hPK_z9_1 : pluckerChunk 116 35 35 13 151 13 17 cML_z9 rIL_z9 322 40 106 478460 8446948 = (1213135, 38142150) := by decide +kernel
private theorem hPK_z9_2 : pluckerChunk 116 35 35 13 151 13 17 cML_z9 rIL_z9 322 40 66 1213135 38142150 = (1437830, 55234720) := by decide +kernel
private theorem hPK_z9_3 : pluckerChunk 116 35 35 13 151 13 17 cML_z9 rIL_z9 322 40 26 1437830 55234720 = (1438256, 55281387) := by decide +kernel
private theorem hPK_z9_4 : pluckerChunk 116 35 35 13 151 13 17 cML_z9 rIL_z9 322 26 0 1438256 55281387 = (1438256, 55281387) := by decide +kernel
private theorem hPK_z9 : pluckerUGFast 116 35 35 13 151 13 = (1438256, 55281387) := by
  apply pluckerUGFast_of_chunk hMF_z9 hsB_z9 hML_z9 hRL_z9
  rw [show 35 + 151 = 40 + 146 by decide, pluckerChunk_add, Nat.zero_add, hPK_z9_0]
  rw [show 146 = 40 + 106 by decide, pluckerChunk_add, Nat.zero_add, hPK_z9_1]
  rw [show 106 = 40 + 66 by decide, pluckerChunk_add, Nat.zero_add, hPK_z9_2]
  rw [show 66 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_z9_3]
  exact hPK_z9_4
private def cML_v9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 217, 231, 244, 256, 267, 277, 286, 294, 301, 307, 312, 316, 319, 321]
private def rIL_v9 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276, 297, 319]
private theorem hMF_v9 : cFastB 35 35 13 151 35 35 = 322 := by decide +kernel
private theorem hsB_v9 : Nat.sqrt 322 = 17 := by decide +kernel
private theorem hML_v9 : buildCMid 35 35 13 151 (nmin (116 + 1) 35) 0 = cML_v9 := by decide +kernel
private theorem hRL_v9 : buildRInf 10 322 200 1 = rIL_v9 := by decide +kernel
private theorem hTS_v9 : triStatsFast 116 35 35 13 = (32039, 2128903, 704263) := by decide +kernel
private theorem hTR_v9_0 : triRankChunk 85 35 35 13 80 37 0 = 424743 := by decide +kernel
private theorem hTR_v9_1 : triRankChunk 85 35 35 13 37 0 424743 = 800195 := by decide +kernel
private theorem hTR_v9 : triRankFastB 85 116 35 35 13 = 800195 := by
  apply triRankFastB_of_chunk
  rw [show 116 + 1 = 80 + 37 by decide, triRankChunk_add, Nat.zero_add, hTR_v9_0]
  exact hTR_v9_1
private theorem hPK_v9_0 : pluckerChunk 116 35 35 13 151 10 17 cML_v9 rIL_v9 322 40 146 0 0 = (495526, 7241104) := by decide +kernel
private theorem hPK_v9_1 : pluckerChunk 116 35 35 13 151 10 17 cML_v9 rIL_v9 322 40 106 495526 7241104 = (1275265, 36095653) := by decide +kernel
private theorem hPK_v9_2 : pluckerChunk 116 35 35 13 151 10 17 cML_v9 rIL_v9 322 40 66 1275265 36095653 = (1542341, 55682140) := by decide +kernel
private theorem hPK_v9_3 : pluckerChunk 116 35 35 13 151 10 17 cML_v9 rIL_v9 322 40 26 1542341 55682140 = (1544986, 55959949) := by decide +kernel
private theorem hPK_v9_4 : pluckerChunk 116 35 35 13 151 10 17 cML_v9 rIL_v9 322 26 0 1544986 55959949 = (1544986, 55959949) := by decide +kernel
private theorem hPK_v9 : pluckerUGFast 116 35 35 13 151 10 = (1544986, 55959949) := by
  apply pluckerUGFast_of_chunk hMF_v9 hsB_v9 hML_v9 hRL_v9
  rw [show 35 + 151 = 40 + 146 by decide, pluckerChunk_add, Nat.zero_add, hPK_v9_0]
  rw [show 146 = 40 + 106 by decide, pluckerChunk_add, Nat.zero_add, hPK_v9_1]
  rw [show 106 = 40 + 66 by decide, pluckerChunk_add, Nat.zero_add, hPK_v9_2]
  rw [show 66 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_v9_3]
  exact hPK_v9_4

theorem proof17stage9 :
    skewCheck cell17.lo cell17.hi 25000 13 ⟨85, 116, 35, 35, 13, 10, 119⟩ = true := by
  change skewCheck 3101 3200 25000 13 ⟨85, 116, 35, 35, 13, 10, 119⟩ = true
  exact skewCheck_of_vals hTS_v9 hTR_v9 hPK_z9 hPK_v9 (by decide +kernel)

private def cML_z10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 162, 173, 183, 192, 200, 207, 213, 218, 222, 225, 227]
private def rIL_z10 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222]
private theorem hMF_z10 : cFastB 29 29 11 125 29 29 = 228 := by decide +kernel
private theorem hsB_z10 : Nat.sqrt 228 = 15 := by decide +kernel
private theorem hML_z10 : buildCMid 29 29 11 125 (nmin (96 + 1) 29) 0 = cML_z10 := by decide +kernel
private theorem hRL_z10 : buildRInf 11 228 200 1 = rIL_z10 := by decide +kernel
private theorem hPK_z10_0 : pluckerChunk 96 29 29 11 125 11 15 cML_z10 rIL_z10 228 40 114 0 0 = (325600, 5564686) := by decide +kernel
private theorem hPK_z10_1 : pluckerChunk 96 29 29 11 125 11 15 cML_z10 rIL_z10 228 40 74 325600 5564686 = (661200, 19791966) := by decide +kernel
private theorem hPK_z10_2 : pluckerChunk 96 29 29 11 125 11 15 cML_z10 rIL_z10 228 40 34 661200 19791966 = (695475, 22300828) := by decide +kernel
private theorem hPK_z10_3 : pluckerChunk 96 29 29 11 125 11 15 cML_z10 rIL_z10 228 34 0 695475 22300828 = (695475, 22300828) := by decide +kernel
private theorem hPK_z10 : pluckerUGFast 96 29 29 11 125 11 = (695475, 22300828) := by
  apply pluckerUGFast_of_chunk hMF_z10 hsB_z10 hML_z10 hRL_z10
  rw [show 29 + 125 = 40 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_z10_0]
  rw [show 114 = 40 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_z10_1]
  rw [show 74 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_z10_2]
  exact hPK_z10_3
private def cML_v10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 162, 173, 183, 192, 200, 207, 213, 218, 222, 225, 227]
private def rIL_v10 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222]
private theorem hMF_v10 : cFastB 29 29 11 125 29 29 = 228 := by decide +kernel
private theorem hsB_v10 : Nat.sqrt 228 = 15 := by decide +kernel
private theorem hML_v10 : buildCMid 29 29 11 125 (nmin (96 + 1) 29) 0 = cML_v10 := by decide +kernel
private theorem hRL_v10 : buildRInf 7 228 200 1 = rIL_v10 := by decide +kernel
private theorem hTS_v10 : triStatsFast 96 29 29 11 = (18810, 1034474, 343048) := by decide +kernel
private theorem hTR_v10_0 : triRankChunk 70 29 29 11 80 17 0 = 330805 := by decide +kernel
private theorem hTR_v10_1 : triRankChunk 70 29 29 11 17 0 330805 = 385082 := by decide +kernel
private theorem hTR_v10 : triRankFastB 70 96 29 29 11 = 385082 := by
  apply triRankFastB_of_chunk
  rw [show 96 + 1 = 80 + 17 by decide, triRankChunk_add, Nat.zero_add, hTR_v10_0]
  exact hTR_v10_1
private theorem hPK_v10_0 : pluckerChunk 96 29 29 11 125 7 15 cML_v10 rIL_v10 228 40 114 0 0 = (346290, 4453353) := by decide +kernel
private theorem hPK_v10_1 : pluckerChunk 96 29 29 11 125 7 15 cML_v10 rIL_v10 228 40 74 346290 4453353 = (726089, 18830680) := by decide +kernel
private theorem hPK_v10_2 : pluckerChunk 96 29 29 11 125 7 15 cML_v10 rIL_v10 228 40 34 726089 18830680 = (782329, 22739618) := by decide +kernel
private theorem hPK_v10_3 : pluckerChunk 96 29 29 11 125 7 15 cML_v10 rIL_v10 228 34 0 782329 22739618 = (782329, 22739618) := by decide +kernel
private theorem hPK_v10 : pluckerUGFast 96 29 29 11 125 7 = (782329, 22739618) := by
  apply pluckerUGFast_of_chunk hMF_v10 hsB_v10 hML_v10 hRL_v10
  rw [show 29 + 125 = 40 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_v10_0]
  rw [show 114 = 40 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_v10_1]
  rw [show 74 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_v10_2]
  exact hPK_v10_3

theorem proof17stage10 :
    skewCheck cell17.lo cell17.hi 25000 11 ⟨70, 96, 29, 29, 11, 7, 119⟩ = true := by
  change skewCheck 3101 3200 25000 11 ⟨70, 96, 29, 29, 11, 7, 119⟩ = true
  exact skewCheck_of_vals hTS_v10 hTR_v10 hPK_z10 hPK_v10 (by decide +kernel)

end Koala7039
