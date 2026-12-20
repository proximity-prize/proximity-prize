import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks
def cell7 : WindowCert :=
  { lo := 1181, hi := 1480
    ones := ![
    ⟨204, 278, 90, 90, 42, 6, 96158⟩,
    ⟨213, 290, 94, 94, 44, 7, 19676⟩,
    ⟨213, 290, 94, 94, 44, 7, 19676⟩,
    ⟨213, 290, 94, 94, 44, 7, 19676⟩,
    ⟨213, 290, 94, 94, 44, 7, 19676⟩,
    ⟨213, 290, 94, 94, 44, 7, 19676⟩,
    ⟨204, 278, 90, 90, 42, 6, 96158⟩,
    ⟨241, 328, 107, 107, 51, 11, 33279⟩,
    ⟨255, 347, 112, 112, 52, 13, 98539⟩,
    ⟨204, 278, 90, 90, 42, 1, 785⟩]
    h0 := ⟨89, 121, 39, 39, 18, 2, 109⟩
    h1 := ⟨89, 121, 39, 39, 18, 2, 109⟩
    mI := 0
    skI := ⟨89, 230, 72, 72, 33, 300, 1⟩
    mT := 0
    skT := ⟨89, 230, 72, 72, 33, 300, 1⟩
    mU := 0
    skU := ⟨89, 230, 72, 72, 33, 300, 1⟩
  }

private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1080, 1125, 1170, 1215, 1260, 1305, 1349, 1392, 1434, 1475, 1515, 1554, 1592, 1629, 1665, 1700, 1734, 1767, 1799, 1830, 1860, 1889, 1917, 1944, 1970, 1995, 2019, 2042, 2064, 2085, 2105, 2124, 2142, 2159, 2175, 2190, 2204, 2217, 2229, 2240, 2250, 2259, 2267, 2274, 2280, 2285, 2289, 2292, 2294]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852, 1896, 1941, 1986, 2032, 2078, 2125, 2172, 2220, 2268]
private theorem hMF_o4 : cFastB 94 94 44 384 94 94 = 2295 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 2295 = 47 := by decide +kernel
private theorem hML_o4 : buildCMid 94 94 44 384 (nmin (290 + 1) 94) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 7 2295 200 1 = rIL_o4 := by decide +kernel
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
private theorem hPK_o4_0 : pluckerChunk 290 94 94 44 384 7 47 cML_o4 rIL_o4 2295 40 438 0 0 = (1579501, 17371128) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 290 94 94 44 384 7 47 cML_o4 rIL_o4 2295 40 398 1579501 17371128 = (11145891, 160547358) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 290 94 94 44 384 7 47 cML_o4 rIL_o4 2295 40 358 11145891 160547358 = (30512474, 606625474) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 290 94 94 44 384 7 47 cML_o4 rIL_o4 2295 40 318 30512474 606625474 = (48266656, 1495248778) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 290 94 94 44 384 7 47 cML_o4 rIL_o4 2295 40 278 48266656 1495248778 = (62491876, 2747033814) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 290 94 94 44 384 7 47 cML_o4 rIL_o4 2295 40 238 62491876 2747033814 = (73045416, 4093972234) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 290 94 94 44 384 7 47 cML_o4 rIL_o4 2295 40 198 73045416 4093972234 = (79926956, 5242345854) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 290 94 94 44 384 7 47 cML_o4 rIL_o4 2295 40 158 79926956 5242345854 = (83222166, 5917676633) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 290 94 94 44 384 7 47 cML_o4 rIL_o4 2295 40 118 83222166 5917676633 = (83899466, 6080862273) := by decide +kernel
private theorem hPK_o4_9 : pluckerChunk 290 94 94 44 384 7 47 cML_o4 rIL_o4 2295 40 78 83899466 6080862273 = (83900827, 6081244029) := by decide +kernel
private theorem hPK_o4_10 : pluckerChunk 290 94 94 44 384 7 47 cML_o4 rIL_o4 2295 40 38 83900827 6081244029 = (83900827, 6081244029) := by decide +kernel
private theorem hPK_o4_11 : pluckerChunk 290 94 94 44 384 7 47 cML_o4 rIL_o4 2295 38 0 83900827 6081244029 = (83900827, 6081244029) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 290 94 94 44 384 7 = (83900827, 6081244029) := by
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
private theorem row_o4_ok : rowCheck cell7.lo cell7.hi 1 (cell7.ones 4) = true := by
  change rowCheck 1181 1480 1 ⟨213, 290, 94, 94, 44, 7, 19676⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

private def cML_o0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 989, 1032, 1075, 1118, 1161, 1204, 1246, 1287, 1327, 1366, 1404, 1441, 1477, 1512, 1546, 1579, 1611, 1642, 1672, 1701, 1729, 1756, 1782, 1807, 1831, 1854, 1876, 1897, 1917, 1936, 1954, 1971, 1987, 2002, 2016, 2029, 2041, 2052, 2062, 2071, 2079, 2086, 2092, 2097, 2101, 2104, 2106]
private def rIL_o0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659, 1701, 1743, 1786, 1829, 1873, 1917, 1962, 2007, 2053, 2099]
private theorem hMF_o0 : cFastB 90 90 42 368 90 90 = 2107 := by decide +kernel
private theorem hsB_o0 : Nat.sqrt 2107 = 45 := by decide +kernel
private theorem hML_o0 : buildCMid 90 90 42 368 (nmin (278 + 1) 90) 0 = cML_o0 := by decide +kernel
private theorem hRL_o0 : buildRInf 6 2107 200 1 = rIL_o0 := by decide +kernel
private theorem hTS_o0 : triStatsFast 278 90 90 42 = (493038, 79252698, 28695534) := by decide +kernel
private theorem hTR_o0_0 : triRankChunk 204 90 90 42 80 199 0 = 1149991 := by decide +kernel
private theorem hTR_o0_1 : triRankChunk 204 90 90 42 80 119 1149991 = 9555755 := by decide +kernel
private theorem hTR_o0_2 : triRankChunk 204 90 90 42 80 39 9555755 = 27157840 := by decide +kernel
private theorem hTR_o0_3 : triRankChunk 204 90 90 42 39 0 27157840 = 29028670 := by decide +kernel
private theorem hTR_o0 : triRankFastB 204 278 90 90 42 = 29028670 := by
  apply triRankFastB_of_chunk
  rw [show 278 + 1 = 80 + 199 by decide, triRankChunk_add, Nat.zero_add, hTR_o0_0]
  rw [show 199 = 80 + 119 by decide, triRankChunk_add, Nat.zero_add, hTR_o0_1]
  rw [show 119 = 80 + 39 by decide, triRankChunk_add, Nat.zero_add, hTR_o0_2]
  exact hTR_o0_3
private theorem hPK_o0_0 : pluckerChunk 278 90 90 42 368 6 45 cML_o0 rIL_o0 2107 40 418 0 0 = (1514051, 15138898) := by decide +kernel
private theorem hPK_o0_1 : pluckerChunk 278 90 90 42 368 6 45 cML_o0 rIL_o0 2107 40 378 1514051 15138898 = (10649791, 142803788) := by decide +kernel
private theorem hPK_o0_2 : pluckerChunk 278 90 90 42 368 6 45 cML_o0 rIL_o0 2107 40 338 10649791 142803788 = (27983787, 543909604) := by decide +kernel
private theorem hPK_o0_3 : pluckerChunk 278 90 90 42 368 6 45 cML_o0 rIL_o0 2107 40 298 27983787 543909604 = (43286448, 1335919241) := by decide +kernel
private theorem hPK_o0_4 : pluckerChunk 278 90 90 42 368 6 45 cML_o0 rIL_o0 2107 40 258 43286448 1335919241 = (55308933, 2420373323) := by decide +kernel
private theorem hPK_o0_5 : pluckerChunk 278 90 90 42 368 6 45 cML_o0 rIL_o0 2107 40 218 55308933 2420373323 = (63960233, 3542916823) := by decide +kernel
private theorem hPK_o0_6 : pluckerChunk 278 90 90 42 368 6 45 cML_o0 rIL_o0 2107 40 178 63960233 3542916823 = (69240589, 4433904418) := by decide +kernel
private theorem hPK_o0_7 : pluckerChunk 278 90 90 42 368 6 45 cML_o0 rIL_o0 2107 40 138 69240589 4433904418 = (71357599, 4870386272) := by decide +kernel
private theorem hPK_o0_8 : pluckerChunk 278 90 90 42 368 6 45 cML_o0 rIL_o0 2107 40 98 71357599 4870386272 = (71593639, 4927206434) := by decide +kernel
private theorem hPK_o0_9 : pluckerChunk 278 90 90 42 368 6 45 cML_o0 rIL_o0 2107 40 58 71593639 4927206434 = (71593639, 4927206434) := by decide +kernel
private theorem hPK_o0_10 : pluckerChunk 278 90 90 42 368 6 45 cML_o0 rIL_o0 2107 40 18 71593639 4927206434 = (71593639, 4927206434) := by decide +kernel
private theorem hPK_o0_11 : pluckerChunk 278 90 90 42 368 6 45 cML_o0 rIL_o0 2107 18 0 71593639 4927206434 = (71593639, 4927206434) := by decide +kernel
private theorem hPK_o0 : pluckerUGFast 278 90 90 42 368 6 = (71593639, 4927206434) := by
  apply pluckerUGFast_of_chunk hMF_o0 hsB_o0 hML_o0 hRL_o0
  rw [show 90 + 368 = 40 + 418 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_0]
  rw [show 418 = 40 + 378 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_1]
  rw [show 378 = 40 + 338 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_2]
  rw [show 338 = 40 + 298 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_3]
  rw [show 298 = 40 + 258 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_4]
  rw [show 258 = 40 + 218 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_5]
  rw [show 218 = 40 + 178 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_6]
  rw [show 178 = 40 + 138 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_7]
  rw [show 138 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_8]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_9]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_10]
  exact hPK_o0_11
private theorem row_o0_ok : rowCheck cell7.lo cell7.hi 1 (cell7.ones 0) = true := by
  change rowCheck 1181 1480 1 ⟨204, 278, 90, 90, 42, 6, 96158⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1430, 1482, 1534, 1586, 1638, 1689, 1739, 1788, 1836, 1883, 1929, 1974, 2018, 2061, 2103, 2144, 2184, 2223, 2261, 2298, 2334, 2369, 2403, 2436, 2468, 2499, 2529, 2558, 2586, 2613, 2639, 2664, 2688, 2711, 2733, 2754, 2774, 2793, 2811, 2828, 2844, 2859, 2873, 2886, 2898, 2909, 2919, 2928, 2936, 2943, 2949, 2954, 2958, 2961, 2963]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308, 331, 354, 378, 402, 427, 452, 478, 504, 531, 558, 586, 614, 643, 672, 702, 732, 763, 794, 826, 858, 891, 924, 958, 992, 1027, 1062, 1098, 1134, 1171, 1208, 1246, 1284, 1323, 1362, 1402, 1442, 1483, 1524, 1566, 1608, 1651, 1694, 1738, 1782, 1827, 1872, 1918, 1964, 2011, 2058, 2106, 2154, 2203, 2252, 2302, 2352, 2403, 2454, 2506, 2558, 2611, 2664, 2718, 2772, 2827, 2882, 2938]
private theorem hMF_o7 : cFastB 107 107 51 435 107 107 = 2964 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 2964 = 54 := by decide +kernel
private theorem hML_o7 : buildCMid 107 107 51 435 (nmin (328 + 1) 107) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 11 2964 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 328 107 107 51 = (816582, 155028068, 56586218) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 241 107 107 51 50 279 0 = 358090 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 241 107 107 51 50 229 358090 = 2736304 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 241 107 107 51 50 179 2736304 = 9387026 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 241 107 107 51 50 129 9387026 = 22419266 := by decide +kernel
private theorem hTR_o7_4 : triRankChunk 241 107 107 51 50 79 22419266 = 42166451 := by decide +kernel
private theorem hTR_o7_5 : triRankChunk 241 107 107 51 50 29 42166451 = 55788560 := by decide +kernel
private theorem hTR_o7_6 : triRankChunk 241 107 107 51 29 0 55788560 = 56777460 := by decide +kernel
private theorem hTR_o7 : triRankFastB 241 328 107 107 51 = 56777460 := by
  apply triRankFastB_of_chunk
  rw [show 328 + 1 = 50 + 279 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 279 = 50 + 229 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 229 = 50 + 179 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  rw [show 179 = 50 + 129 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_3]
  rw [show 129 = 50 + 79 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_4]
  rw [show 79 = 50 + 29 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_5]
  exact hTR_o7_6
private theorem hPK_o7_0 : pluckerChunk 328 107 107 51 435 11 54 cML_o7 rIL_o7 2964 28 514 0 0 = (651080, 9108336) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 328 107 107 51 435 11 54 cML_o7 rIL_o7 2964 28 486 651080 9108336 = (4625645, 75611496) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 328 107 107 51 435 11 54 cML_o7 rIL_o7 2964 28 458 4625645 75611496 = (14544215, 272478173) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 328 107 107 51 435 11 54 cML_o7 rIL_o7 2964 28 430 14544215 272478173 = (32317005, 686538546) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 328 107 107 51 435 11 54 cML_o7 rIL_o7 2964 28 402 32317005 686538546 = (52236884, 1397424082) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 328 107 107 51 435 11 54 cML_o7 rIL_o7 2964 28 374 52236884 1397424082 = (70278045, 2442775036) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 328 107 107 51 435 11 54 cML_o7 rIL_o7 2964 28 346 70278045 2442775036 = (86102116, 3778702504) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 328 107 107 51 435 11 54 cML_o7 rIL_o7 2964 28 318 86102116 3778702504 = (99605676, 5295184800) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 328 107 107 51 435 11 54 cML_o7 rIL_o7 2964 28 290 99605676 5295184800 = (110785460, 6862600440) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 328 107 107 51 435 11 54 cML_o7 rIL_o7 2964 28 262 110785460 6862600440 = (119641468, 8350817968) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 328 107 107 51 435 11 54 cML_o7 rIL_o7 2964 28 234 119641468 8350817968 = (126173700, 9629705928) := by decide +kernel
private theorem hPK_o7_11 : pluckerChunk 328 107 107 51 435 11 54 cML_o7 rIL_o7 2964 28 206 126173700 9629705928 = (130390175, 10571033901) := by decide +kernel
private theorem hPK_o7_12 : pluckerChunk 328 107 107 51 435 11 54 cML_o7 rIL_o7 2964 28 178 130390175 10571033901 = (132505771, 11101018310) := by decide +kernel
private theorem hPK_o7_13 : pluckerChunk 328 107 107 51 435 11 54 cML_o7 rIL_o7 2964 28 150 132505771 11101018310 = (133128239, 11274244651) := by decide +kernel
private theorem hPK_o7_14 : pluckerChunk 328 107 107 51 435 11 54 cML_o7 rIL_o7 2964 28 122 133128239 11274244651 = (133155665, 11282649956) := by decide +kernel
private theorem hPK_o7_15 : pluckerChunk 328 107 107 51 435 11 54 cML_o7 rIL_o7 2964 28 94 133155665 11282649956 = (133155665, 11282649956) := by decide +kernel
private theorem hPK_o7_16 : pluckerChunk 328 107 107 51 435 11 54 cML_o7 rIL_o7 2964 28 66 133155665 11282649956 = (133155665, 11282649956) := by decide +kernel
private theorem hPK_o7_17 : pluckerChunk 328 107 107 51 435 11 54 cML_o7 rIL_o7 2964 28 38 133155665 11282649956 = (133155665, 11282649956) := by decide +kernel
private theorem hPK_o7_18 : pluckerChunk 328 107 107 51 435 11 54 cML_o7 rIL_o7 2964 28 10 133155665 11282649956 = (133155665, 11282649956) := by decide +kernel
private theorem hPK_o7_19 : pluckerChunk 328 107 107 51 435 11 54 cML_o7 rIL_o7 2964 10 0 133155665 11282649956 = (133155665, 11282649956) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 328 107 107 51 435 11 = (133155665, 11282649956) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 107 + 435 = 28 + 514 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 514 = 28 + 486 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 486 = 28 + 458 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 458 = 28 + 430 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 430 = 28 + 402 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 402 = 28 + 374 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 374 = 28 + 346 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 346 = 28 + 318 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 318 = 28 + 290 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 290 = 28 + 262 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  rw [show 262 = 28 + 234 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_10]
  rw [show 234 = 28 + 206 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_11]
  rw [show 206 = 28 + 178 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_12]
  rw [show 178 = 28 + 150 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_13]
  rw [show 150 = 28 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_14]
  rw [show 122 = 28 + 94 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_15]
  rw [show 94 = 28 + 66 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_16]
  rw [show 66 = 28 + 38 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_17]
  rw [show 38 = 28 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_18]
  exact hPK_o7_19
private theorem row_o7_ok : rowCheck cell7.lo cell7.hi 1 (cell7.ones 7) = true := by
  change rowCheck 1181 1480 1 ⟨241, 328, 107, 107, 51, 11, 33279⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1484, 1537, 1590, 1643, 1696, 1749, 1802, 1855, 1907, 1958, 2008, 2057, 2105, 2152, 2198, 2243, 2287, 2330, 2372, 2413, 2453, 2492, 2530, 2567, 2603, 2638, 2672, 2705, 2737, 2768, 2798, 2827, 2855, 2882, 2908, 2933, 2957, 2980, 3002, 3023, 3043, 3062, 3080, 3097, 3113, 3128, 3142, 3155, 3167, 3178, 3188, 3197, 3205, 3212, 3218, 3223, 3227, 3230, 3232]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352, 377, 403, 429, 456, 483, 511, 539, 568, 597, 627, 657, 688, 719, 751, 783, 816, 849, 883, 917, 952, 987, 1023, 1059, 1096, 1133, 1171, 1209, 1248, 1287, 1327, 1367, 1408, 1449, 1491, 1533, 1576, 1619, 1663, 1707, 1752, 1797, 1843, 1889, 1936, 1983, 2031, 2079, 2128, 2177, 2227, 2277, 2328, 2379, 2431, 2483, 2536, 2589, 2643, 2697, 2752, 2807, 2863, 2919, 2976, 3033, 3091, 3149, 3208]
private theorem hMF_o8 : cFastB 112 112 52 459 112 112 = 3233 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 3233 = 56 := by decide +kernel
private theorem hML_o8 : buildCMid 112 112 52 459 (nmin (347 + 1) 112) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 13 3233 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 347 112 112 52 = (944036, 189343878, 68409432) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 255 112 112 52 50 298 0 = 358400 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 255 112 112 52 50 248 358400 = 2767100 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 255 112 112 52 50 198 2767100 = 9573220 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 255 112 112 52 50 148 9573220 = 23050569 := by decide +kernel
private theorem hTR_o8_4 : triRankChunk 255 112 112 52 50 98 23050569 = 44383115 := by decide +kernel
private theorem hTR_o8_5 : triRankChunk 255 112 112 52 50 48 44383115 = 65279292 := by decide +kernel
private theorem hTR_o8_6 : triRankChunk 255 112 112 52 48 0 65279292 = 69586392 := by decide +kernel
private theorem hTR_o8 : triRankFastB 255 347 112 112 52 = 69586392 := by
  apply triRankFastB_of_chunk
  rw [show 347 + 1 = 50 + 298 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 298 = 50 + 248 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 248 = 50 + 198 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  rw [show 198 = 50 + 148 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_3]
  rw [show 148 = 50 + 98 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_4]
  rw [show 98 = 50 + 48 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_5]
  exact hTR_o8_6
private theorem hPK_o8_0 : pluckerChunk 347 112 112 52 459 13 56 cML_o8 rIL_o8 3233 28 543 0 0 = (687375, 10990451) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 347 112 112 52 459 13 56 cML_o8 rIL_o8 3233 28 515 687375 10990451 = (4894823, 89789335) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 347 112 112 52 459 13 56 cML_o8 rIL_o8 3233 28 487 4894823 89789335 = (15429456, 319830961) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 347 112 112 52 459 13 56 cML_o8 rIL_o8 3233 28 459 15429456 319830961 = (34524983, 799193242) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 347 112 112 52 459 13 56 cML_o8 rIL_o8 3233 28 431 34524983 799193242 = (57785558, 1621429094) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 347 112 112 52 459 13 56 cML_o8 rIL_o8 3233 28 403 57785558 1621429094 = (79051688, 2834089037) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 347 112 112 52 459 13 56 cML_o8 rIL_o8 3233 28 375 79051688 2834089037 = (97937378, 4403016667) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 347 112 112 52 459 13 56 cML_o8 rIL_o8 3233 28 347 97937378 4403016667 = (114296924, 6217445269) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 347 112 112 52 459 13 56 cML_o8 rIL_o8 3233 28 319 114296924 6217445269 = (128121798, 8136913407) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 347 112 112 52 459 13 56 cML_o8 rIL_o8 3233 28 291 128121798 8136913407 = (139412000, 10019479449) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 347 112 112 52 459 13 56 cML_o8 rIL_o8 3233 28 263 139412000 10019479449 = (148167530, 11723201763) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 347 112 112 52 459 13 56 cML_o8 rIL_o8 3233 28 235 148167530 11723201763 = (154388389, 13106138954) := by decide +kernel
private theorem hPK_o8_12 : pluckerChunk 347 112 112 52 459 13 56 cML_o8 rIL_o8 3233 28 207 154388389 13106138954 = (158122139, 14038752028) := by decide +kernel
private theorem hPK_o8_13 : pluckerChunk 347 112 112 52 459 13 56 cML_o8 rIL_o8 3233 28 179 158122139 14038752028 = (159770184, 14495843164) := by decide +kernel
private theorem hPK_o8_14 : pluckerChunk 347 112 112 52 459 13 56 cML_o8 rIL_o8 3233 28 151 159770184 14495843164 = (160111105, 14600027807) := by decide +kernel
private theorem hPK_o8_15 : pluckerChunk 347 112 112 52 459 13 56 cML_o8 rIL_o8 3233 28 123 160111105 14600027807 = (160112649, 14600548175) := by decide +kernel
private theorem hPK_o8_16 : pluckerChunk 347 112 112 52 459 13 56 cML_o8 rIL_o8 3233 28 95 160112649 14600548175 = (160112649, 14600548175) := by decide +kernel
private theorem hPK_o8_17 : pluckerChunk 347 112 112 52 459 13 56 cML_o8 rIL_o8 3233 28 67 160112649 14600548175 = (160112649, 14600548175) := by decide +kernel
private theorem hPK_o8_18 : pluckerChunk 347 112 112 52 459 13 56 cML_o8 rIL_o8 3233 28 39 160112649 14600548175 = (160112649, 14600548175) := by decide +kernel
private theorem hPK_o8_19 : pluckerChunk 347 112 112 52 459 13 56 cML_o8 rIL_o8 3233 28 11 160112649 14600548175 = (160112649, 14600548175) := by decide +kernel
private theorem hPK_o8_20 : pluckerChunk 347 112 112 52 459 13 56 cML_o8 rIL_o8 3233 11 0 160112649 14600548175 = (160112649, 14600548175) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 347 112 112 52 459 13 = (160112649, 14600548175) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 112 + 459 = 28 + 543 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 543 = 28 + 515 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 515 = 28 + 487 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 487 = 28 + 459 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 459 = 28 + 431 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 431 = 28 + 403 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 403 = 28 + 375 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 375 = 28 + 347 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 347 = 28 + 319 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 319 = 28 + 291 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 291 = 28 + 263 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  rw [show 263 = 28 + 235 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_11]
  rw [show 235 = 28 + 207 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_12]
  rw [show 207 = 28 + 179 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_13]
  rw [show 179 = 28 + 151 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_14]
  rw [show 151 = 28 + 123 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_15]
  rw [show 123 = 28 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_16]
  rw [show 95 = 28 + 67 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_17]
  rw [show 67 = 28 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_18]
  rw [show 39 = 28 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_19]
  exact hPK_o8_20
private theorem row_o8_ok : rowCheck cell7.lo cell7.hi 1 (cell7.ones 8) = true := by
  change rowCheck 1181 1480 1 ⟨255, 347, 112, 112, 52, 13, 98539⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 989, 1032, 1075, 1118, 1161, 1204, 1246, 1287, 1327, 1366, 1404, 1441, 1477, 1512, 1546, 1579, 1611, 1642, 1672, 1701, 1729, 1756, 1782, 1807, 1831, 1854, 1876, 1897, 1917, 1936, 1954, 1971, 1987, 2002, 2016, 2029, 2041, 2052, 2062, 2071, 2079, 2086, 2092, 2097, 2101, 2104, 2106]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222, 1257, 1293, 1329, 1366, 1403, 1441, 1479, 1518, 1557, 1597, 1637, 1678, 1719, 1761, 1803, 1846, 1889, 1933, 1977, 2022, 2067]
private theorem hMF_o9 : cFastB 90 90 42 368 90 90 = 2107 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 2107 = 45 := by decide +kernel
private theorem hML_o9 : buildCMid 90 90 42 368 (nmin (278 + 1) 90) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 2107 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 278 90 90 42 = (493038, 79252698, 28695534) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 204 90 90 42 80 199 0 = 1149991 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 204 90 90 42 80 119 1149991 = 9555755 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 204 90 90 42 80 39 9555755 = 27157840 := by decide +kernel
private theorem hTR_o9_3 : triRankChunk 204 90 90 42 39 0 27157840 = 29028670 := by decide +kernel
private theorem hTR_o9 : triRankFastB 204 278 90 90 42 = 29028670 := by
  apply triRankFastB_of_chunk
  rw [show 278 + 1 = 80 + 199 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 199 = 80 + 119 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  rw [show 119 = 80 + 39 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_2]
  exact hTR_o9_3
private theorem hPK_o9_0 : pluckerChunk 278 90 90 42 368 1 45 cML_o9 rIL_o9 2107 40 418 0 0 = (1543801, 7716588) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 278 90 90 42 368 1 45 cML_o9 rIL_o9 2107 40 378 1543801 7716588 = (10875291, 91426278) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 278 90 90 42 368 1 45 cML_o9 rIL_o9 2107 40 338 10875291 91426278 = (28730926, 392625810) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 278 90 90 42 368 1 45 cML_o9 rIL_o9 2107 40 298 28730926 392625810 = (44959542, 1056557964) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 278 90 90 42 368 1 45 cML_o9 rIL_o9 2107 40 258 44959542 1056557964 = (58048833, 2070832148) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 278 90 90 42 368 1 45 cML_o9 rIL_o9 2107 40 218 58048833 2070832148 = (67769253, 3208414168) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 278 90 90 42 368 1 45 cML_o9 rIL_o9 2107 40 178 67769253 3208414168 = (74118478, 4199921883) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 278 90 90 42 368 1 45 cML_o9 rIL_o9 2107 40 138 74118478 4199921883 = (77186758, 4795137430) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 278 90 90 42 368 1 45 cML_o9 rIL_o9 2107 40 98 77186758 4795137430 = (77831838, 4943213782) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 278 90 90 42 368 1 45 cML_o9 rIL_o9 2107 40 58 77831838 4943213782 = (77833334, 4943615100) := by decide +kernel
private theorem hPK_o9_10 : pluckerChunk 278 90 90 42 368 1 45 cML_o9 rIL_o9 2107 40 18 77833334 4943615100 = (77833334, 4943615100) := by decide +kernel
private theorem hPK_o9_11 : pluckerChunk 278 90 90 42 368 1 45 cML_o9 rIL_o9 2107 18 0 77833334 4943615100 = (77833334, 4943615100) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 278 90 90 42 368 1 = (77833334, 4943615100) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 90 + 368 = 40 + 418 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 418 = 40 + 378 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 378 = 40 + 338 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 338 = 40 + 298 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 298 = 40 + 258 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 258 = 40 + 218 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 218 = 40 + 178 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 178 = 40 + 138 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  rw [show 138 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_8]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_9]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_10]
  exact hPK_o9_11
private theorem row_o9_ok : rowCheck cell7.lo cell7.hi 1 (cell7.ones 9) = true := by
  change rowCheck 1181 1480 1 ⟨204, 278, 90, 90, 42, 1, 785⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 265, 282, 298, 313, 327, 340, 352, 363, 373, 382, 390, 397, 403, 408, 412, 415, 417]
private def rIL_h0 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411]
private theorem hMF_h0 : cFastB 39 39 18 160 39 39 = 418 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 418 = 20 := by decide +kernel
private theorem hML_h0 : buildCMid 39 39 18 160 (nmin (121 + 1) 39) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 2 418 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 121 39 39 18 = (42845, 2995179, 1074868) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 89 39 39 18 80 42 0 = 544417 := by decide +kernel
private theorem hTR_h0_1 : triRankChunk 89 39 39 18 42 0 544417 = 1111643 := by decide +kernel
private theorem hTR_h0 : triRankFastB 89 121 39 39 18 = 1111643 := by
  apply triRankFastB_of_chunk
  rw [show 121 + 1 = 80 + 42 by decide, triRankChunk_add, Nat.zero_add, hTR_h0_0]
  exact hTR_h0_1
private theorem hPK_h0_0 : pluckerChunk 121 39 39 18 160 2 20 cML_h0 rIL_h0 418 40 159 0 0 = (603393, 3645150) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 121 39 39 18 160 2 20 cML_h0 rIL_h0 418 40 119 603393 3645150 = (1949734, 31627758) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 121 39 39 18 160 2 20 cML_h0 rIL_h0 418 40 79 1949734 31627758 = (2653134, 71784538) := by decide +kernel
private theorem hPK_h0_3 : pluckerChunk 121 39 39 18 160 2 20 cML_h0 rIL_h0 418 40 39 2653134 71784538 = (2772600, 82463267) := by decide +kernel
private theorem hPK_h0_4 : pluckerChunk 121 39 39 18 160 2 20 cML_h0 rIL_h0 418 39 0 2772600 82463267 = (2772600, 82463267) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 121 39 39 18 160 2 = (2772600, 82463267) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 39 + 160 = 40 + 159 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 159 = 40 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  rw [show 119 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_2]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_3]
  exact hPK_h0_4
private theorem row_h0_ok : rowCheck cell7.lo cell7.hi 2 (cell7.h0) = true := by
  change rowCheck 1181 1480 2 ⟨89, 121, 39, 39, 18, 2, 109⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

theorem window7_ok : windowCheck cell7 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o0_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h0_ok

private def cML_z0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 624, 656, 688, 720, 751, 781, 810, 838, 865, 891, 916, 940, 963, 985, 1006, 1026, 1045, 1063, 1080, 1096, 1111, 1125, 1138, 1150, 1161, 1171, 1180, 1188, 1195, 1201, 1206, 1210, 1213, 1215]
private def rIL_z0 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195]
private theorem hMF_z0 : cFastB 68 68 31 279 68 68 = 1216 := by decide +kernel
private theorem hsB_z0 : Nat.sqrt 1216 = 34 := by decide +kernel
private theorem hML_z0 : buildCMid 68 68 31 279 (nmin (211 + 1) 68) 0 = cML_z0 := by decide +kernel
private theorem hRL_z0 : buildRInf 4 1216 200 1 = rIL_z0 := by decide +kernel
private theorem hPK_z0_0 : pluckerChunk 211 68 68 31 279 4 34 cML_z0 rIL_z0 1216 40 307 0 0 = (1127301, 9027261) := by decide +kernel
private theorem hPK_z0_1 : pluckerChunk 211 68 68 31 279 4 34 cML_z0 rIL_z0 1216 40 267 1127301 9027261 = (7313131, 88107372) := by decide +kernel
private theorem hPK_z0_2 : pluckerChunk 211 68 68 31 279 4 34 cML_z0 rIL_z0 1216 40 227 7313131 88107372 = (14320746, 321355598) := by decide +kernel
private theorem hPK_z0_3 : pluckerChunk 211 68 68 31 279 4 34 cML_z0 rIL_z0 1216 40 187 14320746 321355598 = (19478951, 685076340) := by decide +kernel
private theorem hPK_z0_4 : pluckerChunk 211 68 68 31 279 4 34 cML_z0 rIL_z0 1216 40 147 19478951 685076340 = (22691591, 1037312220) := by decide +kernel
private theorem hPK_z0_5 : pluckerChunk 211 68 68 31 279 4 34 cML_z0 rIL_z0 1216 40 107 22691591 1037312220 = (24005346, 1230276241) := by decide +kernel
private theorem hPK_z0_6 : pluckerChunk 211 68 68 31 279 4 34 cML_z0 rIL_z0 1216 40 67 24005346 1230276241 = (24129022, 1252494279) := by decide +kernel
private theorem hPK_z0_7 : pluckerChunk 211 68 68 31 279 4 34 cML_z0 rIL_z0 1216 40 27 24129022 1252494279 = (24129022, 1252494279) := by decide +kernel
private theorem hPK_z0_8 : pluckerChunk 211 68 68 31 279 4 34 cML_z0 rIL_z0 1216 27 0 24129022 1252494279 = (24129022, 1252494279) := by decide +kernel
private theorem hPK_z0 : pluckerUGFast 211 68 68 31 279 4 = (24129022, 1252494279) := by
  apply pluckerUGFast_of_chunk hMF_z0 hsB_z0 hML_z0 hRL_z0
  rw [show 68 + 279 = 40 + 307 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_0]
  rw [show 307 = 40 + 267 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_1]
  rw [show 267 = 40 + 227 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_2]
  rw [show 227 = 40 + 187 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_3]
  rw [show 187 = 40 + 147 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_4]
  rw [show 147 = 40 + 107 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_5]
  rw [show 107 = 40 + 67 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_6]
  rw [show 67 = 40 + 27 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_7]
  exact hPK_z0_8
private def cML_v0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 624, 656, 688, 720, 751, 781, 810, 838, 865, 891, 916, 940, 963, 985, 1006, 1026, 1045, 1063, 1080, 1096, 1111, 1125, 1138, 1150, 1161, 1171, 1180, 1188, 1195, 1201, 1206, 1210, 1213, 1215]
private def rIL_v0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027, 1083, 1141, 1200]
private theorem hMF_v0 : cFastB 68 68 31 279 68 68 = 1216 := by decide +kernel
private theorem hsB_v0 : Nat.sqrt 1216 = 34 := by decide +kernel
private theorem hML_v0 : buildCMid 68 68 31 279 (nmin (211 + 1) 68) 0 = cML_v0 := by decide +kernel
private theorem hRL_v0 : buildRInf 95 1216 200 1 = rIL_v0 := by decide +kernel
private theorem hTS_v0 : triStatsFast 211 68 68 31 = (216448, 26389936, 9493120) := by decide +kernel
private theorem hTR_v0_0 : triRankChunk 155 68 68 31 80 132 0 = 890687 := by decide +kernel
private theorem hTR_v0_1 : triRankChunk 155 68 68 31 80 52 890687 = 7051271 := by decide +kernel
private theorem hTR_v0_2 : triRankChunk 155 68 68 31 52 0 7051271 = 9719603 := by decide +kernel
private theorem hTR_v0 : triRankFastB 155 211 68 68 31 = 9719603 := by
  apply triRankFastB_of_chunk
  rw [show 211 + 1 = 80 + 132 by decide, triRankChunk_add, Nat.zero_add, hTR_v0_0]
  rw [show 132 = 80 + 52 by decide, triRankChunk_add, Nat.zero_add, hTR_v0_1]
  exact hTR_v0_2
private theorem hPK_v0_0 : pluckerChunk 211 68 68 31 279 95 34 cML_v0 rIL_v0 1216 40 307 0 0 = (585851, 58022753) := by decide +kernel
private theorem hPK_v0_1 : pluckerChunk 211 68 68 31 279 95 34 cML_v0 rIL_v0 1216 40 267 585851 58022753 = (3398892, 353348982) := by decide +kernel
private theorem hPK_v0_2 : pluckerChunk 211 68 68 31 279 95 34 cML_v0 rIL_v0 1216 40 227 3398892 353348982 = (5482668, 631306020) := by decide +kernel
private theorem hPK_v0_3 : pluckerChunk 211 68 68 31 279 95 34 cML_v0 rIL_v0 1216 40 187 5482668 631306020 = (5854548, 694088479) := by decide +kernel
private theorem hPK_v0_4 : pluckerChunk 211 68 68 31 279 95 34 cML_v0 rIL_v0 1216 40 147 5854548 694088479 = (5854548, 694088479) := by decide +kernel
private theorem hPK_v0_5 : pluckerChunk 211 68 68 31 279 95 34 cML_v0 rIL_v0 1216 40 107 5854548 694088479 = (5854548, 694088479) := by decide +kernel
private theorem hPK_v0_6 : pluckerChunk 211 68 68 31 279 95 34 cML_v0 rIL_v0 1216 40 67 5854548 694088479 = (5854548, 694088479) := by decide +kernel
private theorem hPK_v0_7 : pluckerChunk 211 68 68 31 279 95 34 cML_v0 rIL_v0 1216 40 27 5854548 694088479 = (5854548, 694088479) := by decide +kernel
private theorem hPK_v0_8 : pluckerChunk 211 68 68 31 279 95 34 cML_v0 rIL_v0 1216 27 0 5854548 694088479 = (5854548, 694088479) := by decide +kernel
private theorem hPK_v0 : pluckerUGFast 211 68 68 31 279 95 = (5854548, 694088479) := by
  apply pluckerUGFast_of_chunk hMF_v0 hsB_v0 hML_v0 hRL_v0
  rw [show 68 + 279 = 40 + 307 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_0]
  rw [show 307 = 40 + 267 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_1]
  rw [show 267 = 40 + 227 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_2]
  rw [show 227 = 40 + 187 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_3]
  rw [show 187 = 40 + 147 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_4]
  rw [show 147 = 40 + 107 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_5]
  rw [show 107 = 40 + 67 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_6]
  rw [show 67 = 40 + 27 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_7]
  exact hPK_v0_8

theorem proof7stage0 :
    skewCheck cell7.lo cell7.hi 25000 4 ⟨155, 211, 68, 68, 31, 95, 191⟩ = true := by
  change skewCheck 1181 1480 25000 4 ⟨155, 211, 68, 68, 31, 95, 191⟩ = true
  exact skewCheck_of_vals hTS_v0 hTR_v0 hPK_z0 hPK_v0 (by decide +kernel)

private def cML_z1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 663, 697, 731, 765, 799, 832, 864, 895, 925, 954, 982, 1009, 1035, 1060, 1084, 1107, 1129, 1150, 1170, 1189, 1207, 1224, 1240, 1255, 1269, 1282, 1294, 1305, 1315, 1324, 1332, 1339, 1345, 1350, 1354, 1357, 1359]
private def rIL_z1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276, 297, 319, 341, 364, 387, 411, 435, 460, 485, 511, 537, 564, 591, 619, 647, 676, 705, 735, 765, 796, 827, 859, 891, 924, 957, 991, 1025, 1060, 1095, 1131, 1167, 1204, 1241, 1279, 1317, 1356]
private theorem hMF_z1 : cFastB 72 72 33 302 72 72 = 1360 := by decide +kernel
private theorem hsB_z1 : Nat.sqrt 1360 = 36 := by decide +kernel
private theorem hML_z1 : buildCMid 72 72 33 302 (nmin (230 + 1) 72) 0 = cML_z1 := by decide +kernel
private theorem hRL_z1 : buildRInf 10 1360 200 1 = rIL_z1 := by decide +kernel
private theorem hPK_z1_0 : pluckerChunk 230 72 72 33 302 10 36 cML_z1 rIL_z1 1360 40 334 0 0 = (1204651, 16871874) := by decide +kernel
private theorem hPK_z1_1 : pluckerChunk 230 72 72 33 302 10 36 cML_z1 rIL_z1 1360 40 294 1204651 16871874 = (8101284, 144574232) := by decide +kernel
private theorem hPK_z1_2 : pluckerChunk 230 72 72 33 302 10 36 cML_z1 rIL_z1 1360 40 254 8101284 144574232 = (16488369, 482244599) := by decide +kernel
private theorem hPK_z1_3 : pluckerChunk 230 72 72 33 302 10 36 cML_z1 rIL_z1 1360 40 214 16488369 482244599 = (22758969, 975430399) := by decide +kernel
private theorem hPK_z1_4 : pluckerChunk 230 72 72 33 302 10 36 cML_z1 rIL_z1 1360 40 174 22758969 975430399 = (26853569, 1458904199) := by decide +kernel
private theorem hPK_z1_5 : pluckerChunk 230 72 72 33 302 10 36 cML_z1 rIL_z1 1360 40 134 26853569 1458904199 = (28781839, 1760284095) := by decide +kernel
private theorem hPK_z1_6 : pluckerChunk 230 72 72 33 302 10 36 cML_z1 rIL_z1 1360 40 94 28781839 1760284095 = (29074724, 1816121015) := by decide +kernel
private theorem hPK_z1_7 : pluckerChunk 230 72 72 33 302 10 36 cML_z1 rIL_z1 1360 40 54 29074724 1816121015 = (29074724, 1816121015) := by decide +kernel
private theorem hPK_z1_8 : pluckerChunk 230 72 72 33 302 10 36 cML_z1 rIL_z1 1360 40 14 29074724 1816121015 = (29074724, 1816121015) := by decide +kernel
private theorem hPK_z1_9 : pluckerChunk 230 72 72 33 302 10 36 cML_z1 rIL_z1 1360 14 0 29074724 1816121015 = (29074724, 1816121015) := by decide +kernel
private theorem hPK_z1 : pluckerUGFast 230 72 72 33 302 10 = (29074724, 1816121015) := by
  apply pluckerUGFast_of_chunk hMF_z1 hsB_z1 hML_z1 hRL_z1
  rw [show 72 + 302 = 40 + 334 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_0]
  rw [show 334 = 40 + 294 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_1]
  rw [show 294 = 40 + 254 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_2]
  rw [show 254 = 40 + 214 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_3]
  rw [show 214 = 40 + 174 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_4]
  rw [show 174 = 40 + 134 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_5]
  rw [show 134 = 40 + 94 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_6]
  rw [show 94 = 40 + 54 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_7]
  rw [show 54 = 40 + 14 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_8]
  exact hPK_z1_9
private def cML_v1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 663, 697, 731, 765, 799, 832, 864, 895, 925, 954, 982, 1009, 1035, 1060, 1084, 1107, 1129, 1150, 1170, 1189, 1207, 1224, 1240, 1255, 1269, 1282, 1294, 1305, 1315, 1324, 1332, 1339, 1345, 1350, 1354, 1357, 1359]
private def rIL_v1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027, 1083, 1141, 1200, 1261, 1323]
private theorem hMF_v1 : cFastB 72 72 33 302 72 72 = 1360 := by decide +kernel
private theorem hsB_v1 : Nat.sqrt 1360 = 36 := by decide +kernel
private theorem hML_v1 : buildCMid 72 72 33 302 (nmin (230 + 1) 72) 0 = cML_v1 := by decide +kernel
private theorem hRL_v1 : buildRInf 95 1360 200 1 = rIL_v1 := by decide +kernel
private theorem hTS_v1 : triStatsFast 230 72 72 33 = (265200, 35115540, 12334605) := by decide +kernel
private theorem hTR_v1_0 : triRankChunk 169 72 72 33 80 151 0 = 877736 := by decide +kernel
private theorem hTR_v1_1 : triRankChunk 169 72 72 33 80 71 877736 = 7371712 := by decide +kernel
private theorem hTR_v1_2 : triRankChunk 169 72 72 33 71 0 7371712 = 13049470 := by decide +kernel
private theorem hTR_v1 : triRankFastB 169 230 72 72 33 = 13049470 := by
  apply triRankFastB_of_chunk
  rw [show 230 + 1 = 80 + 151 by decide, triRankChunk_add, Nat.zero_add, hTR_v1_0]
  rw [show 151 = 80 + 71 by decide, triRankChunk_add, Nat.zero_add, hTR_v1_1]
  exact hTR_v1_2
private theorem hPK_v1_0 : pluckerChunk 230 72 72 33 302 95 36 cML_v1 rIL_v1 1360 40 334 0 0 = (698901, 69211644) := by decide +kernel
private theorem hPK_v1_1 : pluckerChunk 230 72 72 33 302 95 36 cML_v1 rIL_v1 1360 40 294 698901 69211644 = (4350798, 449137702) := by decide +kernel
private theorem hPK_v1_2 : pluckerChunk 230 72 72 33 302 95 36 cML_v1 rIL_v1 1360 40 254 4350798 449137702 = (7799042, 899217328) := by decide +kernel
private theorem hPK_v1_3 : pluckerChunk 230 72 72 33 302 95 36 cML_v1 rIL_v1 1360 40 214 7799042 899217328 = (9095696, 1118092250) := by decide +kernel
private theorem hPK_v1_4 : pluckerChunk 230 72 72 33 302 95 36 cML_v1 rIL_v1 1360 40 174 9095696 1118092250 = (9147545, 1128699672) := by decide +kernel
private theorem hPK_v1_5 : pluckerChunk 230 72 72 33 302 95 36 cML_v1 rIL_v1 1360 40 134 9147545 1128699672 = (9147545, 1128699672) := by decide +kernel
private theorem hPK_v1_6 : pluckerChunk 230 72 72 33 302 95 36 cML_v1 rIL_v1 1360 40 94 9147545 1128699672 = (9147545, 1128699672) := by decide +kernel
private theorem hPK_v1_7 : pluckerChunk 230 72 72 33 302 95 36 cML_v1 rIL_v1 1360 40 54 9147545 1128699672 = (9147545, 1128699672) := by decide +kernel
private theorem hPK_v1_8 : pluckerChunk 230 72 72 33 302 95 36 cML_v1 rIL_v1 1360 40 14 9147545 1128699672 = (9147545, 1128699672) := by decide +kernel
private theorem hPK_v1_9 : pluckerChunk 230 72 72 33 302 95 36 cML_v1 rIL_v1 1360 14 0 9147545 1128699672 = (9147545, 1128699672) := by decide +kernel
private theorem hPK_v1 : pluckerUGFast 230 72 72 33 302 95 = (9147545, 1128699672) := by
  apply pluckerUGFast_of_chunk hMF_v1 hsB_v1 hML_v1 hRL_v1
  rw [show 72 + 302 = 40 + 334 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_0]
  rw [show 334 = 40 + 294 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_1]
  rw [show 294 = 40 + 254 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_2]
  rw [show 254 = 40 + 214 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_3]
  rw [show 214 = 40 + 174 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_4]
  rw [show 174 = 40 + 134 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_5]
  rw [show 134 = 40 + 94 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_6]
  rw [show 94 = 40 + 54 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_7]
  rw [show 54 = 40 + 14 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_8]
  exact hPK_v1_9

theorem proof7stage1 :
    skewCheck cell7.lo cell7.hi 25000 10 ⟨169, 230, 72, 72, 33, 95, 287⟩ = true := by
  change skewCheck 1181 1480 25000 10 ⟨169, 230, 72, 72, 33, 95, 287⟩ = true
  exact skewCheck_of_vals hTS_v1 hTR_v1 hPK_z1 hPK_v1 (by decide +kernel)

private def cML_z2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 609, 638, 666, 693, 719, 744, 768, 791, 813, 834, 854, 873, 891, 908, 924, 939, 953, 966, 978, 989, 999, 1008, 1016, 1023, 1029, 1034, 1038, 1041, 1043]
private def rIL_z2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 431, 466, 501, 537, 573, 610, 647, 685, 723, 762, 801, 841, 881, 922, 963, 1005]
private theorem hMF_z2 : cFastB 63 63 28 266 63 63 = 1044 := by decide +kernel
private theorem hsB_z2 : Nat.sqrt 1044 = 32 := by decide +kernel
private theorem hML_z2 : buildCMid 63 63 28 266 (nmin (203 + 1) 63) 0 = cML_z2 := by decide +kernel
private theorem hRL_z2 : buildRInf 22 1044 200 1 = rIL_z2 := by decide +kernel
private theorem hPK_z2_0 : pluckerChunk 203 63 63 28 266 22 32 cML_z2 rIL_z2 1044 40 289 0 0 = (972601, 25300665) := by decide +kernel
private theorem hPK_z2_1 : pluckerChunk 203 63 63 28 266 22 32 cML_z2 rIL_z2 1044 40 249 972601 25300665 = (5808563, 186082961) := by decide +kernel
private theorem hPK_z2_2 : pluckerChunk 203 63 63 28 266 22 32 cML_z2 rIL_z2 1044 40 209 5808563 186082961 = (10256883, 475850601) := by decide +kernel
private theorem hPK_z2_3 : pluckerChunk 203 63 63 28 266 22 32 cML_z2 rIL_z2 1044 40 169 10256883 475850601 = (13034803, 766523841) := by decide +kernel
private theorem hPK_z2_4 : pluckerChunk 203 63 63 28 266 22 32 cML_z2 rIL_z2 1044 40 129 13034803 766523841 = (14150468, 925720127) := by decide +kernel
private theorem hPK_z2_5 : pluckerChunk 203 63 63 28 266 22 32 cML_z2 rIL_z2 1044 40 89 14150468 925720127 = (14211213, 936461217) := by decide +kernel
private theorem hPK_z2_6 : pluckerChunk 203 63 63 28 266 22 32 cML_z2 rIL_z2 1044 40 49 14211213 936461217 = (14211213, 936461217) := by decide +kernel
private theorem hPK_z2_7 : pluckerChunk 203 63 63 28 266 22 32 cML_z2 rIL_z2 1044 40 9 14211213 936461217 = (14211213, 936461217) := by decide +kernel
private theorem hPK_z2_8 : pluckerChunk 203 63 63 28 266 22 32 cML_z2 rIL_z2 1044 9 0 14211213 936461217 = (14211213, 936461217) := by decide +kernel
private theorem hPK_z2 : pluckerUGFast 203 63 63 28 266 22 = (14211213, 936461217) := by
  apply pluckerUGFast_of_chunk hMF_z2 hsB_z2 hML_z2 hRL_z2
  rw [show 63 + 266 = 40 + 289 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_0]
  rw [show 289 = 40 + 249 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_1]
  rw [show 249 = 40 + 209 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_2]
  rw [show 209 = 40 + 169 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_3]
  rw [show 169 = 40 + 129 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_4]
  rw [show 129 = 40 + 89 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_5]
  rw [show 89 = 40 + 49 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_6]
  rw [show 49 = 40 + 9 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_7]
  exact hPK_z2_8
private def cML_v2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 609, 638, 666, 693, 719, 744, 768, 791, 813, 834, 854, 873, 891, 908, 924, 939, 953, 966, 978, 989, 999, 1008, 1016, 1023, 1029, 1034, 1038, 1041, 1043]
private def rIL_v2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027]
private theorem hMF_v2 : cFastB 63 63 28 266 63 63 = 1044 := by decide +kernel
private theorem hsB_v2 : Nat.sqrt 1044 = 32 := by decide +kernel
private theorem hML_v2 : buildCMid 63 63 28 266 (nmin (203 + 1) 63) 0 = cML_v2 := by decide +kernel
private theorem hRL_v2 : buildRInf 46 1044 200 1 = rIL_v2 := by decide +kernel
private theorem hTS_v2 : triStatsFast 203 63 63 28 = (180090, 21022680, 7308000) := by decide +kernel
private theorem hTR_v2_0 : triRankChunk 149 63 63 28 80 124 0 = 764371 := by decide +kernel
private theorem hTR_v2_1 : triRankChunk 149 63 63 28 80 44 764371 = 6134816 := by decide +kernel
private theorem hTR_v2_2 : triRankChunk 149 63 63 28 44 0 6134816 = 7819691 := by decide +kernel
private theorem hTR_v2 : triRankFastB 149 203 63 63 28 = 7819691 := by
  apply triRankFastB_of_chunk
  rw [show 203 + 1 = 80 + 124 by decide, triRankChunk_add, Nat.zero_add, hTR_v2_0]
  rw [show 124 = 80 + 44 by decide, triRankChunk_add, Nat.zero_add, hTR_v2_1]
  exact hTR_v2_2
private theorem hPK_v2_0 : pluckerChunk 203 63 63 28 266 46 32 cML_v2 rIL_v2 1044 40 289 0 0 = (829801, 41506953) := by decide +kernel
private theorem hPK_v2_1 : pluckerChunk 203 63 63 28 266 46 32 cML_v2 rIL_v2 1044 40 249 829801 41506953 = (4838158, 271893636) := by decide +kernel
private theorem hPK_v2_2 : pluckerChunk 203 63 63 28 266 46 32 cML_v2 rIL_v2 1044 40 209 4838158 271893636 = (8257038, 578277396) := by decide +kernel
private theorem hPK_v2_3 : pluckerChunk 203 63 63 28 266 46 32 cML_v2 rIL_v2 1044 40 169 8257038 578277396 = (10005523, 803211024) := by decide +kernel
private theorem hPK_v2_4 : pluckerChunk 203 63 63 28 266 46 32 cML_v2 rIL_v2 1044 40 129 10005523 803211024 = (10295509, 850611315) := by decide +kernel
private theorem hPK_v2_5 : pluckerChunk 203 63 63 28 266 46 32 cML_v2 rIL_v2 1044 40 89 10295509 850611315 = (10295509, 850611315) := by decide +kernel
private theorem hPK_v2_6 : pluckerChunk 203 63 63 28 266 46 32 cML_v2 rIL_v2 1044 40 49 10295509 850611315 = (10295509, 850611315) := by decide +kernel
private theorem hPK_v2_7 : pluckerChunk 203 63 63 28 266 46 32 cML_v2 rIL_v2 1044 40 9 10295509 850611315 = (10295509, 850611315) := by decide +kernel
private theorem hPK_v2_8 : pluckerChunk 203 63 63 28 266 46 32 cML_v2 rIL_v2 1044 9 0 10295509 850611315 = (10295509, 850611315) := by decide +kernel
private theorem hPK_v2 : pluckerUGFast 203 63 63 28 266 46 = (10295509, 850611315) := by
  apply pluckerUGFast_of_chunk hMF_v2 hsB_v2 hML_v2 hRL_v2
  rw [show 63 + 266 = 40 + 289 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_0]
  rw [show 289 = 40 + 249 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_1]
  rw [show 249 = 40 + 209 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_2]
  rw [show 209 = 40 + 169 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_3]
  rw [show 169 = 40 + 129 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_4]
  rw [show 129 = 40 + 89 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_5]
  rw [show 89 = 40 + 49 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_6]
  rw [show 49 = 40 + 9 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_7]
  exact hPK_v2_8

theorem proof7stage2 :
    skewCheck cell7.lo cell7.hi 25000 22 ⟨149, 203, 63, 63, 28, 46, 310⟩ = true := by
  change skewCheck 1181 1480 25000 22 ⟨149, 203, 63, 63, 28, 46, 310⟩ = true
  exact skewCheck_of_vals hTS_v2 hTR_v2 hPK_z2 hPK_v2 (by decide +kernel)

private def cML_z3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 601, 627, 652, 676, 699, 721, 742, 762, 781, 799, 816, 832, 847, 861, 874, 886, 897, 907, 916, 924, 931, 937, 942, 946, 949, 951]
private def rIL_z3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 431, 466, 501, 537, 573, 610, 647, 685, 723, 762, 801, 841, 881, 922]
private theorem hMF_z3 : cFastB 60 60 27 252 60 60 = 952 := by decide +kernel
private theorem hsB_z3 : Nat.sqrt 952 = 30 := by decide +kernel
private theorem hML_z3 : buildCMid 60 60 27 252 (nmin (192 + 1) 60) 0 = cML_z3 := by decide +kernel
private theorem hRL_z3 : buildRInf 22 952 200 1 = rIL_z3 := by decide +kernel
private theorem hPK_z3_0 : pluckerChunk 192 60 60 27 252 22 30 cML_z3 rIL_z3 952 40 272 0 0 = (907151, 23600736) := by decide +kernel
private theorem hPK_z3_1 : pluckerChunk 192 60 60 27 252 22 30 cML_z3 rIL_z3 952 40 232 907151 23600736 = (5138670, 168961576) := by decide +kernel
private theorem hPK_z3_2 : pluckerChunk 192 60 60 27 252 22 30 cML_z3 rIL_z3 952 40 192 5138670 168961576 = (8727230, 412201376) := by decide +kernel
private theorem hPK_z3_3 : pluckerChunk 192 60 60 27 252 22 30 cML_z3 rIL_z3 952 40 152 8727230 412201376 = (10792590, 633316376) := by decide +kernel
private theorem hPK_z3_4 : pluckerChunk 192 60 60 27 252 22 30 cML_z3 rIL_z3 952 40 112 10792590 633316376 = (11385249, 718384596) := by decide +kernel
private theorem hPK_z3_5 : pluckerChunk 192 60 60 27 252 22 30 cML_z3 rIL_z3 952 40 72 11385249 718384596 = (11388339, 718941352) := by decide +kernel
private theorem hPK_z3_6 : pluckerChunk 192 60 60 27 252 22 30 cML_z3 rIL_z3 952 40 32 11388339 718941352 = (11388339, 718941352) := by decide +kernel
private theorem hPK_z3_7 : pluckerChunk 192 60 60 27 252 22 30 cML_z3 rIL_z3 952 32 0 11388339 718941352 = (11388339, 718941352) := by decide +kernel
private theorem hPK_z3 : pluckerUGFast 192 60 60 27 252 22 = (11388339, 718941352) := by
  apply pluckerUGFast_of_chunk hMF_z3 hsB_z3 hML_z3 hRL_z3
  rw [show 60 + 252 = 40 + 272 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_0]
  rw [show 272 = 40 + 232 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_1]
  rw [show 232 = 40 + 192 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_2]
  rw [show 192 = 40 + 152 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_3]
  rw [show 152 = 40 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_4]
  rw [show 112 = 40 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_5]
  rw [show 72 = 40 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_6]
  exact hPK_z3_7
private def cML_v3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 601, 627, 652, 676, 699, 721, 742, 762, 781, 799, 816, 832, 847, 861, 874, 886, 897, 907, 916, 924, 931, 937, 942, 946, 949, 951]
private def rIL_v3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919]
private theorem hMF_v3 : cFastB 60 60 27 252 60 60 = 952 := by decide +kernel
private theorem hsB_v3 : Nat.sqrt 952 = 30 := by decide +kernel
private theorem hML_v3 : buildCMid 60 60 27 252 (nmin (192 + 1) 60) 0 = cML_v3 := by decide +kernel
private theorem hRL_v3 : buildRInf 40 952 200 1 = rIL_v3 := by decide +kernel
private theorem hTS_v3 : triStatsFast 192 60 60 27 = (155176, 17147662, 6000806) := by decide +kernel
private theorem hTR_v3_0 : triRankChunk 141 60 60 27 80 113 0 = 749546 := by decide +kernel
private theorem hTR_v3_1 : triRankChunk 141 60 60 27 80 33 749546 = 5613008 := by decide +kernel
private theorem hTR_v3_2 : triRankChunk 141 60 60 27 33 0 5613008 = 6374923 := by decide +kernel
private theorem hTR_v3 : triRankFastB 141 192 60 60 27 = 6374923 := by
  apply triRankFastB_of_chunk
  rw [show 192 + 1 = 80 + 113 by decide, triRankChunk_add, Nat.zero_add, hTR_v3_0]
  rw [show 113 = 80 + 33 by decide, triRankChunk_add, Nat.zero_add, hTR_v3_1]
  exact hTR_v3_2
private theorem hPK_v3_0 : pluckerChunk 192 60 60 27 252 40 30 cML_v3 rIL_v3 952 40 272 0 0 = (800051, 35219952) := by decide +kernel
private theorem hPK_v3_1 : pluckerChunk 192 60 60 27 252 40 30 cML_v3 rIL_v3 952 40 232 800051 35219952 = (4439913, 226483942) := by decide +kernel
private theorem hPK_v3_2 : pluckerChunk 192 60 60 27 252 40 30 cML_v3 rIL_v3 952 40 192 4439913 226483942 = (7324433, 474812462) := by decide +kernel
private theorem hPK_v3_3 : pluckerChunk 192 60 60 27 252 40 30 cML_v3 rIL_v3 952 40 152 7324433 474812462 = (8686009, 644723949) := by decide +kernel
private theorem hPK_v3_4 : pluckerChunk 192 60 60 27 252 40 30 cML_v3 rIL_v3 952 40 112 8686009 644723949 = (8837349, 668742855) := by decide +kernel
private theorem hPK_v3_5 : pluckerChunk 192 60 60 27 252 40 30 cML_v3 rIL_v3 952 40 72 8837349 668742855 = (8837349, 668742855) := by decide +kernel
private theorem hPK_v3_6 : pluckerChunk 192 60 60 27 252 40 30 cML_v3 rIL_v3 952 40 32 8837349 668742855 = (8837349, 668742855) := by decide +kernel
private theorem hPK_v3_7 : pluckerChunk 192 60 60 27 252 40 30 cML_v3 rIL_v3 952 32 0 8837349 668742855 = (8837349, 668742855) := by decide +kernel
private theorem hPK_v3 : pluckerUGFast 192 60 60 27 252 40 = (8837349, 668742855) := by
  apply pluckerUGFast_of_chunk hMF_v3 hsB_v3 hML_v3 hRL_v3
  rw [show 60 + 252 = 40 + 272 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_0]
  rw [show 272 = 40 + 232 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_1]
  rw [show 232 = 40 + 192 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_2]
  rw [show 192 = 40 + 152 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_3]
  rw [show 152 = 40 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_4]
  rw [show 112 = 40 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_5]
  rw [show 72 = 40 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_6]
  exact hPK_v3_7

theorem proof7stage3 :
    skewCheck cell7.lo cell7.hi 25000 22 ⟨141, 192, 60, 60, 27, 40, 319⟩ = true := by
  change skewCheck 1181 1480 25000 22 ⟨141, 192, 60, 60, 27, 40, 319⟩ = true
  exact skewCheck_of_vals hTS_v3 hTR_v3 hPK_z3 hPK_v3 (by decide +kernel)

private def cML_z4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 468, 492, 516, 540, 563, 585, 606, 626, 645, 663, 680, 696, 711, 725, 738, 750, 761, 771, 780, 788, 795, 801, 806, 810, 813, 815]
private def rIL_z4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 468, 504, 541, 578, 616, 654, 693, 732, 772, 812]
private theorem hMF_z4 : cFastB 56 56 23 241 56 56 = 816 := by decide +kernel
private theorem hsB_z4 : Nat.sqrt 816 = 28 := by decide +kernel
private theorem hML_z4 : buildCMid 56 56 23 241 (nmin (185 + 1) 56) 0 = cML_z4 := by decide +kernel
private theorem hRL_z4 : buildRInf 23 816 200 1 = rIL_z4 := by decide +kernel
private theorem hPK_z4_0 : pluckerChunk 185 56 56 23 241 23 28 cML_z4 rIL_z4 816 40 257 0 0 = (859551, 23223975) := by decide +kernel
private theorem hPK_z4_1 : pluckerChunk 185 56 56 23 241 23 28 cML_z4 rIL_z4 816 40 217 859551 23223975 = (4436550, 156493897) := by decide +kernel
private theorem hPK_z4_2 : pluckerChunk 185 56 56 23 241 23 28 cML_z4 rIL_z4 816 40 177 4436550 156493897 = (7184390, 356274777) := by decide +kernel
private theorem hPK_z4_3 : pluckerChunk 185 56 56 23 241 23 28 cML_z4 rIL_z4 816 40 137 7184390 356274777 = (8626630, 517374036) := by decide +kernel
private theorem hPK_z4_4 : pluckerChunk 185 56 56 23 241 23 28 cML_z4 rIL_z4 816 40 97 8626630 517374036 = (8891384, 556076723) := by decide +kernel
private theorem hPK_z4_5 : pluckerChunk 185 56 56 23 241 23 28 cML_z4 rIL_z4 816 40 57 8891384 556076723 = (8891384, 556076723) := by decide +kernel
private theorem hPK_z4_6 : pluckerChunk 185 56 56 23 241 23 28 cML_z4 rIL_z4 816 40 17 8891384 556076723 = (8891384, 556076723) := by decide +kernel
private theorem hPK_z4_7 : pluckerChunk 185 56 56 23 241 23 28 cML_z4 rIL_z4 816 17 0 8891384 556076723 = (8891384, 556076723) := by decide +kernel
private theorem hPK_z4 : pluckerUGFast 185 56 56 23 241 23 = (8891384, 556076723) := by
  apply pluckerUGFast_of_chunk hMF_z4 hsB_z4 hML_z4 hRL_z4
  rw [show 56 + 241 = 40 + 257 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_0]
  rw [show 257 = 40 + 217 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_1]
  rw [show 217 = 40 + 177 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_2]
  rw [show 177 = 40 + 137 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_3]
  rw [show 137 = 40 + 97 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_4]
  rw [show 97 = 40 + 57 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_5]
  rw [show 57 = 40 + 17 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_6]
  exact hPK_z4_7
private def cML_v4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 468, 492, 516, 540, 563, 585, 606, 626, 645, 663, 680, 696, 711, 725, 738, 750, 761, 771, 780, 788, 795, 801, 806, 810, 813, 815]
private def rIL_v4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 720, 765, 811]
private theorem hMF_v4 : cFastB 56 56 23 241 56 56 = 816 := by decide +kernel
private theorem hsB_v4 : Nat.sqrt 816 = 28 := by decide +kernel
private theorem hML_v4 : buildCMid 56 56 23 241 (nmin (185 + 1) 56) 0 = cML_v4 := by decide +kernel
private theorem hRL_v4 : buildRInf 29 816 200 1 = rIL_v4 := by decide +kernel
private theorem hTS_v4 : triStatsFast 185 56 56 23 = (128928, 13672012, 4611616) := by decide +kernel
private theorem hTR_v4_0 : triRankChunk 135 56 56 23 80 106 0 = 631714 := by decide +kernel
private theorem hTR_v4_1 : triRankChunk 135 56 56 23 80 26 631714 = 4679115 := by decide +kernel
private theorem hTR_v4_2 : triRankChunk 135 56 56 23 26 0 4679115 = 5059509 := by decide +kernel
private theorem hTR_v4 : triRankFastB 135 185 56 56 23 = 5059509 := by
  apply triRankFastB_of_chunk
  rw [show 185 + 1 = 80 + 106 by decide, triRankChunk_add, Nat.zero_add, hTR_v4_0]
  rw [show 106 = 80 + 26 by decide, triRankChunk_add, Nat.zero_add, hTR_v4_1]
  exact hTR_v4_2
private theorem hPK_v4_0 : pluckerChunk 185 56 56 23 241 29 28 cML_v4 rIL_v4 816 40 257 0 0 = (823851, 27204147) := by decide +kernel
private theorem hPK_v4_1 : pluckerChunk 185 56 56 23 241 29 28 cML_v4 rIL_v4 816 40 217 823851 27204147 = (4221098, 174473867) := by decide +kernel
private theorem hPK_v4_2 : pluckerChunk 185 56 56 23 241 29 28 cML_v4 rIL_v4 816 40 177 4221098 174473867 = (6766738, 375155467) := by decide +kernel
private theorem hPK_v4_3 : pluckerChunk 185 56 56 23 241 29 28 cML_v4 rIL_v4 816 40 137 6766738 375155467 = (8006794, 520980420) := by decide +kernel
private theorem hPK_v4_4 : pluckerChunk 185 56 56 23 241 29 28 cML_v4 rIL_v4 816 40 97 8006794 520980420 = (8163514, 544695761) := by decide +kernel
private theorem hPK_v4_5 : pluckerChunk 185 56 56 23 241 29 28 cML_v4 rIL_v4 816 40 57 8163514 544695761 = (8163514, 544695761) := by decide +kernel
private theorem hPK_v4_6 : pluckerChunk 185 56 56 23 241 29 28 cML_v4 rIL_v4 816 40 17 8163514 544695761 = (8163514, 544695761) := by decide +kernel
private theorem hPK_v4_7 : pluckerChunk 185 56 56 23 241 29 28 cML_v4 rIL_v4 816 17 0 8163514 544695761 = (8163514, 544695761) := by decide +kernel
private theorem hPK_v4 : pluckerUGFast 185 56 56 23 241 29 = (8163514, 544695761) := by
  apply pluckerUGFast_of_chunk hMF_v4 hsB_v4 hML_v4 hRL_v4
  rw [show 56 + 241 = 40 + 257 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_0]
  rw [show 257 = 40 + 217 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_1]
  rw [show 217 = 40 + 177 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_2]
  rw [show 177 = 40 + 137 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_3]
  rw [show 137 = 40 + 97 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_4]
  rw [show 97 = 40 + 57 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_5]
  rw [show 57 = 40 + 17 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_6]
  exact hPK_v4_7

theorem proof7stage4 :
    skewCheck cell7.lo cell7.hi 25000 23 ⟨135, 185, 56, 56, 23, 29, 312⟩ = true := by
  change skewCheck 1181 1480 25000 23 ⟨135, 185, 56, 56, 23, 29, 312⟩ = true
  exact skewCheck_of_vals hTS_v4 hTR_v4 hPK_z4 hPK_v4 (by decide +kernel)

end Koala7039
