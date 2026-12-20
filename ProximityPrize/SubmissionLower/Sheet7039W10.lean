import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks
def cell10 : WindowCert :=
  { lo := 2601, hi := 2750
    ones := ![
    ⟨199, 271, 88, 88, 41, 3, 105477⟩,
    ⟨199, 271, 88, 88, 41, 3, 105477⟩,
    ⟨199, 271, 88, 88, 41, 3, 105477⟩,
    ⟨199, 271, 88, 88, 41, 3, 105477⟩,
    ⟨199, 271, 88, 88, 41, 3, 105477⟩,
    ⟨199, 271, 88, 88, 41, 3, 105477⟩,
    ⟨260, 354, 114, 114, 53, 7, 151273⟩,
    ⟨274, 373, 121, 121, 56, 8, 114632⟩,
    ⟨288, 392, 127, 127, 59, 9, 218645⟩,
    ⟨275, 374, 122, 122, 57, 5, 2372⟩]
    h0 := ⟨65, 88, 30, 29, 14, 1, 67⟩
    h1 := ⟨65, 88, 30, 29, 14, 1, 67⟩
    mI := 0
    skI := ⟨65, 202, 69, 69, 32, 199, 2⟩
    mT := 0
    skT := ⟨65, 202, 69, 69, 32, 199, 2⟩
    mU := 0
    skU := ⟨65, 202, 69, 69, 32, 199, 2⟩
  }

private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 945, 987, 1029, 1071, 1113, 1155, 1196, 1236, 1275, 1313, 1350, 1386, 1421, 1455, 1488, 1520, 1551, 1581, 1610, 1638, 1665, 1691, 1716, 1740, 1763, 1785, 1806, 1826, 1845, 1863, 1880, 1896, 1911, 1925, 1938, 1950, 1961, 1971, 1980, 1988, 1995, 2001, 2006, 2010, 2013, 2015]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138, 1172, 1207, 1242, 1278, 1314, 1351, 1388, 1426, 1464, 1503, 1542, 1582, 1622, 1663, 1704, 1746, 1788, 1831, 1874, 1918, 1962, 2007]
private theorem hMF_o4 : cFastB 88 88 41 359 88 88 = 2016 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 2016 = 44 := by decide +kernel
private theorem hML_o4 : buildCMid 88 88 41 359 (nmin (271 + 1) 88) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 3 2016 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 271 88 88 41 = (459648, 72053016, 26150460) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 199 88 88 41 80 192 0 = 1141962 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 199 88 88 41 80 112 1141962 = 9415356 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 199 88 88 41 80 32 9415356 = 25361404 := by decide +kernel
private theorem hTR_o4_3 : triRankChunk 199 88 88 41 32 0 25361404 = 26413092 := by decide +kernel
private theorem hTR_o4 : triRankFastB 199 271 88 88 41 = 26413092 := by
  apply triRankFastB_of_chunk
  rw [show 271 + 1 = 80 + 192 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 192 = 80 + 112 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  rw [show 112 = 80 + 32 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_2]
  exact hTR_o4_3
private theorem hPK_o4_0 : pluckerChunk 271 88 88 41 359 3 44 cML_o4 rIL_o4 2016 40 407 0 0 = (1490251, 10430789) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 271 88 88 41 359 3 44 cML_o4 rIL_o4 2016 40 367 1490251 10430789 = (10469391, 108996459) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 271 88 88 41 359 3 44 cML_o4 rIL_o4 2016 40 327 10469391 108996459 = (26970306, 439219929) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 271 88 88 41 359 3 44 cML_o4 rIL_o4 2016 40 287 26970306 439219929 = (41497793, 1124166366) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 271 88 88 41 359 3 44 cML_o4 rIL_o4 2016 40 247 41497793 1124166366 = (52918145, 2096252022) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 271 88 88 41 359 3 44 cML_o4 rIL_o4 2016 40 207 52918145 2096252022 = (61113065, 3117498342) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 271 88 88 41 359 3 44 cML_o4 rIL_o4 2016 40 167 61113065 3117498342 = (66083471, 3930079457) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 271 88 88 41 359 3 44 cML_o4 rIL_o4 2016 40 127 66083471 3930079457 = (68052781, 4325315026) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 271 88 88 41 359 3 44 cML_o4 rIL_o4 2016 40 87 68052781 4325315026 = (68261285, 4374297006) := by decide +kernel
private theorem hPK_o4_9 : pluckerChunk 271 88 88 41 359 3 44 cML_o4 rIL_o4 2016 40 47 68261285 4374297006 = (68261285, 4374297006) := by decide +kernel
private theorem hPK_o4_10 : pluckerChunk 271 88 88 41 359 3 44 cML_o4 rIL_o4 2016 40 7 68261285 4374297006 = (68261285, 4374297006) := by decide +kernel
private theorem hPK_o4_11 : pluckerChunk 271 88 88 41 359 3 44 cML_o4 rIL_o4 2016 7 0 68261285 4374297006 = (68261285, 4374297006) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 271 88 88 41 359 3 = (68261285, 4374297006) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 88 + 359 = 40 + 407 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 407 = 40 + 367 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 367 = 40 + 327 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 327 = 40 + 287 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 287 = 40 + 247 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 247 = 40 + 207 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 207 = 40 + 167 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 167 = 40 + 127 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  rw [show 127 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_8]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_9]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_10]
  exact hPK_o4_11
private theorem row_o4_ok : rowCheck cell10.lo cell10.hi 1 (cell10.ones 4) = true := by
  change rowCheck 2601 2750 1 ⟨199, 271, 88, 88, 41, 3, 105477⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1539, 1593, 1647, 1701, 1755, 1809, 1863, 1917, 1970, 2022, 2073, 2123, 2172, 2220, 2267, 2313, 2358, 2402, 2445, 2487, 2528, 2568, 2607, 2645, 2682, 2718, 2753, 2787, 2820, 2852, 2883, 2913, 2942, 2970, 2997, 3023, 3048, 3072, 3095, 3117, 3138, 3158, 3177, 3195, 3212, 3228, 3243, 3257, 3270, 3282, 3293, 3303, 3312, 3320, 3327, 3333, 3338, 3342, 3345, 3347]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852, 1896, 1941, 1986, 2032, 2078, 2125, 2172, 2220, 2268, 2317, 2366, 2416, 2466, 2517, 2568, 2620, 2672, 2725, 2778, 2832, 2886, 2941, 2996, 3052, 3108, 3165, 3222, 3280, 3338]
private theorem hMF_o6 : cFastB 114 114 53 468 114 114 = 3348 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 3348 = 57 := by decide +kernel
private theorem hML_o6 : buildCMid 114 114 53 468 (nmin (354 + 1) 114) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 7 3348 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 354 114 114 53 = (997704, 204085431, 73604772) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 260 114 114 53 50 305 0 = 358640 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 260 114 114 53 50 255 358640 = 2782143 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 260 114 114 53 50 205 2782143 = 9656454 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 260 114 114 53 50 155 9656454 = 23317724 := by decide +kernel
private theorem hTR_o6_4 : triRankChunk 260 114 114 53 50 105 23317724 = 45138338 := by decide +kernel
private theorem hTR_o6_5 : triRankChunk 260 114 114 53 50 55 45138338 = 68530328 := by decide +kernel
private theorem hTR_o6_6 : triRankChunk 260 114 114 53 50 5 68530328 = 74943697 := by decide +kernel
private theorem hTR_o6_7 : triRankChunk 260 114 114 53 5 0 74943697 = 74952692 := by decide +kernel
private theorem hTR_o6 : triRankFastB 260 354 114 114 53 = 74952692 := by
  apply triRankFastB_of_chunk
  rw [show 354 + 1 = 50 + 305 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 305 = 50 + 255 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 255 = 50 + 205 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  rw [show 205 = 50 + 155 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_3]
  rw [show 155 = 50 + 105 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_4]
  rw [show 105 = 50 + 55 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_5]
  rw [show 55 = 50 + 5 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_6]
  exact hTR_o6_7
private theorem hPK_o6_0 : pluckerChunk 354 114 114 53 468 7 57 cML_o6 rIL_o6 3348 28 554 0 0 = (715130, 7143166) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 354 114 114 53 468 7 57 cML_o6 rIL_o6 3348 28 526 715130 7143166 = (5100665, 62952706) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 354 114 114 53 468 7 57 cML_o6 rIL_o6 3348 28 498 5100665 62952706 = (16106405, 237159393) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 354 114 114 53 468 7 57 cML_o6 rIL_o6 3348 28 470 16106405 237159393 = (36114816, 618858814) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 354 114 114 53 468 7 57 cML_o6 rIL_o6 3348 28 442 36114816 618858814 = (61518499, 1303789399) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 354 114 114 53 468 7 57 cML_o6 rIL_o6 3348 28 414 61518499 1303789399 = (85238700, 2370042406) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 354 114 114 53 468 7 57 cML_o6 rIL_o6 3348 28 386 85238700 2370042406 = (106704682, 3843079586) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 354 114 114 53 468 7 57 cML_o6 rIL_o6 3348 28 358 106704682 3843079586 = (125617524, 5652350694) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 354 114 114 53 468 7 57 cML_o6 rIL_o6 3348 28 330 125617524 5652350694 = (141906608, 7664931138) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 354 114 114 53 468 7 57 cML_o6 rIL_o6 3348 28 302 141906608 7664931138 = (155570860, 9734005054) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 354 114 114 53 468 7 57 cML_o6 rIL_o6 3348 28 274 155570860 9734005054 = (166610280, 11712581850) := by decide +kernel
private theorem hPK_o6_11 : pluckerChunk 354 114 114 53 468 7 57 cML_o6 rIL_o6 3348 28 246 166610280 11712581850 = (175024868, 13453670934) := by decide +kernel
private theorem hPK_o6_12 : pluckerChunk 354 114 114 53 468 7 57 cML_o6 rIL_o6 3348 28 218 175024868 13453670934 = (180819514, 14811503422) := by decide +kernel
private theorem hPK_o6_13 : pluckerChunk 354 114 114 53 468 7 57 cML_o6 rIL_o6 3348 28 190 180819514 14811503422 = (184153586, 15683122120) := by decide +kernel
private theorem hPK_o6_14 : pluckerChunk 354 114 114 53 468 7 57 cML_o6 rIL_o6 3348 28 162 184153586 15683122120 = (185528050, 16080124706) := by decide +kernel
private theorem hPK_o6_15 : pluckerChunk 354 114 114 53 468 7 57 cML_o6 rIL_o6 3348 28 134 185528050 16080124706 = (185755130, 16152075314) := by decide +kernel
private theorem hPK_o6_16 : pluckerChunk 354 114 114 53 468 7 57 cML_o6 rIL_o6 3348 28 106 185755130 16152075314 = (185755140, 16152078839) := by decide +kernel
private theorem hPK_o6_17 : pluckerChunk 354 114 114 53 468 7 57 cML_o6 rIL_o6 3348 28 78 185755140 16152078839 = (185755140, 16152078839) := by decide +kernel
private theorem hPK_o6_18 : pluckerChunk 354 114 114 53 468 7 57 cML_o6 rIL_o6 3348 28 50 185755140 16152078839 = (185755140, 16152078839) := by decide +kernel
private theorem hPK_o6_19 : pluckerChunk 354 114 114 53 468 7 57 cML_o6 rIL_o6 3348 28 22 185755140 16152078839 = (185755140, 16152078839) := by decide +kernel
private theorem hPK_o6_20 : pluckerChunk 354 114 114 53 468 7 57 cML_o6 rIL_o6 3348 22 0 185755140 16152078839 = (185755140, 16152078839) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 354 114 114 53 468 7 = (185755140, 16152078839) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 114 + 468 = 28 + 554 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 554 = 28 + 526 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 526 = 28 + 498 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 498 = 28 + 470 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 470 = 28 + 442 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 442 = 28 + 414 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 414 = 28 + 386 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 386 = 28 + 358 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 358 = 28 + 330 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 330 = 28 + 302 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  rw [show 302 = 28 + 274 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_10]
  rw [show 274 = 28 + 246 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_11]
  rw [show 246 = 28 + 218 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_12]
  rw [show 218 = 28 + 190 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_13]
  rw [show 190 = 28 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_14]
  rw [show 162 = 28 + 134 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_15]
  rw [show 134 = 28 + 106 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_16]
  rw [show 106 = 28 + 78 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_17]
  rw [show 78 = 28 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_18]
  rw [show 50 = 28 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_19]
  exact hPK_o6_20
private theorem row_o6_ok : rowCheck cell10.lo cell10.hi 1 (cell10.ones 6) = true := by
  change rowCheck 2601 2750 1 ⟨260, 354, 114, 114, 53, 7, 151273⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1710, 1767, 1824, 1881, 1938, 1995, 2052, 2109, 2166, 2222, 2277, 2331, 2384, 2436, 2487, 2537, 2586, 2634, 2681, 2727, 2772, 2816, 2859, 2901, 2942, 2982, 3021, 3059, 3096, 3132, 3167, 3201, 3234, 3266, 3297, 3327, 3356, 3384, 3411, 3437, 3462, 3486, 3509, 3531, 3552, 3572, 3591, 3609, 3626, 3642, 3657, 3671, 3684, 3696, 3707, 3717, 3726, 3734, 3741, 3747, 3752, 3756, 3759, 3761]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101, 2148, 2196, 2244, 2293, 2342, 2392, 2442, 2493, 2544, 2596, 2648, 2701, 2754, 2808, 2862, 2917, 2972, 3028, 3084, 3141, 3198, 3256, 3314, 3373, 3432, 3492, 3552, 3613, 3674, 3736]
private theorem hMF_o7 : cFastB 121 121 56 494 121 121 = 3762 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 3762 = 61 := by decide +kernel
private theorem hML_o7 : buildCMid 121 121 56 494 (nmin (373 + 1) 121) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 8 3762 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 373 121 121 56 = (1179387, 254440362, 92318853) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 274 121 121 56 50 324 0 = 399908 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 274 121 121 56 50 274 399908 = 3002833 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 274 121 121 56 50 224 3002833 = 10333883 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 274 121 121 56 50 174 10333883 = 24914581 := by decide +kernel
private theorem hTR_o7_4 : triRankChunk 274 121 121 56 50 124 24914581 = 48524645 := by decide +kernel
private theorem hTR_o7_5 : triRankChunk 274 121 121 56 50 74 48524645 = 78063271 := by decide +kernel
private theorem hTR_o7_6 : triRankChunk 274 121 121 56 50 24 78063271 = 92586021 := by decide +kernel
private theorem hTR_o7_7 : triRankChunk 274 121 121 56 24 0 92586021 = 93253571 := by decide +kernel
private theorem hTR_o7 : triRankFastB 274 373 121 121 56 = 93253571 := by
  apply triRankFastB_of_chunk
  rw [show 373 + 1 = 50 + 324 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 324 = 50 + 274 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 274 = 50 + 224 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  rw [show 224 = 50 + 174 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_3]
  rw [show 174 = 50 + 124 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_4]
  rw [show 124 = 50 + 74 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_5]
  rw [show 74 = 50 + 24 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_6]
  exact hTR_o7_7
private theorem hPK_o7_0 : pluckerChunk 373 121 121 56 494 8 61 cML_o7 rIL_o7 3762 28 587 0 0 = (753560, 8280216) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 373 121 121 56 494 8 61 cML_o7 rIL_o7 3762 28 559 753560 8280216 = (5385677, 71844657) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 373 121 121 56 494 8 61 cML_o7 rIL_o7 3762 28 531 5385677 71844657 = (17043719, 267917960) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 373 121 121 56 494 8 61 cML_o7 rIL_o7 3762 28 503 17043719 267917960 = (38311619, 694372705) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 373 121 121 56 494 8 61 cML_o7 rIL_o7 3762 28 475 38311619 694372705 = (68003963, 1459956272) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 373 121 121 56 494 8 61 cML_o7 rIL_o7 3762 28 447 68003963 1459956272 = (96637653, 2657004087) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 373 121 121 56 494 8 61 cML_o7 rIL_o7 3762 28 419 96637653 2657004087 = (122893701, 4336857552) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 373 121 121 56 494 8 61 cML_o7 rIL_o7 3762 28 391 122893701 4336857552 = (146364448, 6453109199) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 373 121 121 56 494 8 61 cML_o7 rIL_o7 3762 28 363 146364448 6453109199 = (166897072, 8875065113) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 373 121 121 56 494 8 61 cML_o7 rIL_o7 3762 28 335 166897072 8875065113 = (184480288, 11439625139) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 373 121 121 56 494 8 61 cML_o7 rIL_o7 3762 28 307 184480288 11439625139 = (199114096, 13981622429) := by decide +kernel
private theorem hPK_o7_11 : pluckerChunk 373 121 121 56 494 8 61 cML_o7 rIL_o7 3762 28 279 199114096 13981622429 = (210798496, 16335890135) := by decide +kernel
private theorem hPK_o7_12 : pluckerChunk 373 121 121 56 494 8 61 cML_o7 rIL_o7 3762 28 251 210798496 16335890135 = (219533488, 18337261409) := by decide +kernel
private theorem hPK_o7_13 : pluckerChunk 373 121 121 56 494 8 61 cML_o7 rIL_o7 3762 28 223 219533488 18337261409 = (225347442, 19828265120) := by decide +kernel
private theorem hPK_o7_14 : pluckerChunk 373 121 121 56 494 8 61 cML_o7 rIL_o7 3762 28 195 225347442 19828265120 = (228532582, 20731706621) := by decide +kernel
private theorem hPK_o7_15 : pluckerChunk 373 121 121 56 494 8 61 cML_o7 rIL_o7 3762 28 167 228532582 20731706621 = (229725186, 21103236507) := by decide +kernel
private theorem hPK_o7_16 : pluckerChunk 373 121 121 56 494 8 61 cML_o7 rIL_o7 3762 28 139 229725186 21103236507 = (229868722, 21152022247) := by decide +kernel
private theorem hPK_o7_17 : pluckerChunk 373 121 121 56 494 8 61 cML_o7 rIL_o7 3762 28 111 229868722 21152022247 = (229868722, 21152022247) := by decide +kernel
private theorem hPK_o7_18 : pluckerChunk 373 121 121 56 494 8 61 cML_o7 rIL_o7 3762 28 83 229868722 21152022247 = (229868722, 21152022247) := by decide +kernel
private theorem hPK_o7_19 : pluckerChunk 373 121 121 56 494 8 61 cML_o7 rIL_o7 3762 28 55 229868722 21152022247 = (229868722, 21152022247) := by decide +kernel
private theorem hPK_o7_20 : pluckerChunk 373 121 121 56 494 8 61 cML_o7 rIL_o7 3762 28 27 229868722 21152022247 = (229868722, 21152022247) := by decide +kernel
private theorem hPK_o7_21 : pluckerChunk 373 121 121 56 494 8 61 cML_o7 rIL_o7 3762 27 0 229868722 21152022247 = (229868722, 21152022247) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 373 121 121 56 494 8 = (229868722, 21152022247) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 121 + 494 = 28 + 587 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 587 = 28 + 559 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 559 = 28 + 531 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 531 = 28 + 503 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 503 = 28 + 475 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 475 = 28 + 447 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 447 = 28 + 419 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 419 = 28 + 391 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 391 = 28 + 363 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 363 = 28 + 335 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  rw [show 335 = 28 + 307 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_10]
  rw [show 307 = 28 + 279 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_11]
  rw [show 279 = 28 + 251 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_12]
  rw [show 251 = 28 + 223 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_13]
  rw [show 223 = 28 + 195 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_14]
  rw [show 195 = 28 + 167 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_15]
  rw [show 167 = 28 + 139 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_16]
  rw [show 139 = 28 + 111 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_17]
  rw [show 111 = 28 + 83 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_18]
  rw [show 83 = 28 + 55 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_19]
  rw [show 55 = 28 + 27 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_20]
  exact hPK_o7_21
private theorem row_o7_ok : rowCheck cell10.lo cell10.hi 1 (cell10.ones 7) = true := by
  change rowCheck 2601 2750 1 ⟨274, 373, 121, 121, 56, 8, 114632⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1890, 1950, 2010, 2070, 2130, 2190, 2250, 2310, 2370, 2429, 2487, 2544, 2600, 2655, 2709, 2762, 2814, 2865, 2915, 2964, 3012, 3059, 3105, 3150, 3194, 3237, 3279, 3320, 3360, 3399, 3437, 3474, 3510, 3545, 3579, 3612, 3644, 3675, 3705, 3734, 3762, 3789, 3815, 3840, 3864, 3887, 3909, 3930, 3950, 3969, 3987, 4004, 4020, 4035, 4049, 4062, 4074, 4085, 4095, 4104, 4112, 4119, 4125, 4130, 4134, 4137, 4139]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306, 327, 349, 371, 394, 417, 441, 465, 490, 515, 541, 567, 594, 621, 649, 677, 706, 735, 765, 795, 826, 857, 889, 921, 954, 987, 1021, 1055, 1090, 1125, 1161, 1197, 1234, 1271, 1309, 1347, 1386, 1425, 1465, 1505, 1546, 1587, 1629, 1671, 1714, 1757, 1801, 1845, 1890, 1935, 1981, 2027, 2074, 2121, 2169, 2217, 2266, 2315, 2365, 2415, 2466, 2517, 2569, 2621, 2674, 2727, 2781, 2835, 2890, 2945, 3001, 3057, 3114, 3171, 3229, 3287, 3346, 3405, 3465, 3525, 3586, 3647, 3709, 3771, 3834, 3897, 3961, 4025, 4090]
private theorem hMF_o8 : cFastB 127 127 59 519 127 127 = 4140 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 4140 = 64 := by decide +kernel
private theorem hML_o8 : buildCMid 127 127 59 519 (nmin (392 + 1) 127) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 9 4140 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 392 127 127 59 = (1364130, 309238680, 112121530) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 288 127 127 59 50 343 0 = 421952 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 288 127 127 59 50 293 421952 = 3134352 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 288 127 127 59 50 243 3134352 = 10779877 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 288 127 127 59 50 193 10779877 = 26027379 := by decide +kernel
private theorem hTR_o8_4 : triRankChunk 288 127 127 59 50 143 26027379 = 50988270 := by decide +kernel
private theorem hTR_o8_5 : triRankChunk 288 127 127 59 50 93 50988270 = 84948375 := by decide +kernel
private theorem hTR_o8_6 : triRankChunk 288 127 127 59 50 43 84948375 = 109761795 := by decide +kernel
private theorem hTR_o8_7 : triRankChunk 288 127 127 59 43 0 109761795 = 113401530 := by decide +kernel
private theorem hTR_o8 : triRankFastB 288 392 127 127 59 = 113401530 := by
  apply triRankFastB_of_chunk
  rw [show 392 + 1 = 50 + 343 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 343 = 50 + 293 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 293 = 50 + 243 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  rw [show 243 = 50 + 193 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_3]
  rw [show 193 = 50 + 143 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_4]
  rw [show 143 = 50 + 93 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_5]
  rw [show 93 = 50 + 43 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_6]
  exact hTR_o8_7
private theorem hPK_o8_0 : pluckerChunk 392 127 127 59 519 9 64 cML_o8 rIL_o8 4140 28 618 0 0 = (791990, 9494126) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 392 127 127 59 519 9 64 cML_o8 rIL_o8 4140 28 590 791990 9494126 = (5670689, 81306632) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 392 127 127 59 519 9 64 cML_o8 rIL_o8 4140 28 562 5670689 81306632 = (17981033, 300551155) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 392 127 127 59 519 9 64 cML_o8 rIL_o8 4140 28 534 17981033 300551155 = (40504523, 774269814) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 392 127 127 59 519 9 64 cML_o8 rIL_o8 4140 28 506 40504523 774269814 = (73829231, 1623618566) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 392 127 127 59 519 9 64 cML_o8 rIL_o8 4140 28 478 73829231 1623618566 = (107464647, 2955435679) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 392 127 127 59 519 9 64 cML_o8 rIL_o8 4140 28 450 107464647 2955435679 = (138624351, 4842388652) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 392 127 127 59 519 9 64 cML_o8 rIL_o8 4140 28 422 138624351 4842388652 = (166813887, 7263390109) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 392 127 127 59 519 9 64 cML_o8 rIL_o8 4140 28 394 166813887 7263390109 = (191795592, 10097046921) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 392 127 127 59 519 9 64 cML_o8 rIL_o8 4140 28 366 191795592 10097046921 = (213531572, 13169316121) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 392 127 127 59 519 9 64 cML_o8 rIL_o8 4140 28 338 213531572 13169316121 = (232021792, 16298441001) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 392 127 127 59 519 9 64 cML_o8 rIL_o8 4140 28 310 232021792 16298441001 = (247266252, 19302659001) := by decide +kernel
private theorem hPK_o8_12 : pluckerChunk 392 127 127 59 519 9 64 cML_o8 rIL_o8 4140 28 282 247266252 19302659001 = (259264952, 22000207561) := by decide +kernel
private theorem hPK_o8_13 : pluckerChunk 392 127 127 59 519 9 64 cML_o8 rIL_o8 4140 28 254 259264952 22000207561 = (268018302, 24209434000) := by decide +kernel
private theorem hPK_o8_14 : pluckerChunk 392 127 127 59 519 9 64 cML_o8 rIL_o8 4140 28 226 268018302 24209434000 = (273618456, 25775634520) := by decide +kernel
private theorem hPK_o8_15 : pluckerChunk 392 127 127 59 519 9 64 cML_o8 rIL_o8 4140 28 198 273618456 25775634520 = (276507146, 26662584798) := by decide +kernel
private theorem hPK_o8_16 : pluckerChunk 392 127 127 59 519 9 64 cML_o8 rIL_o8 4140 28 170 276507146 26662584798 = (277452692, 26979819477) := by decide +kernel
private theorem hPK_o8_17 : pluckerChunk 392 127 127 59 519 9 64 cML_o8 rIL_o8 4140 28 142 277452692 26979819477 = (277522067, 27005102596) := by decide +kernel
private theorem hPK_o8_18 : pluckerChunk 392 127 127 59 519 9 64 cML_o8 rIL_o8 4140 28 114 277522067 27005102596 = (277522067, 27005102596) := by decide +kernel
private theorem hPK_o8_19 : pluckerChunk 392 127 127 59 519 9 64 cML_o8 rIL_o8 4140 28 86 277522067 27005102596 = (277522067, 27005102596) := by decide +kernel
private theorem hPK_o8_20 : pluckerChunk 392 127 127 59 519 9 64 cML_o8 rIL_o8 4140 28 58 277522067 27005102596 = (277522067, 27005102596) := by decide +kernel
private theorem hPK_o8_21 : pluckerChunk 392 127 127 59 519 9 64 cML_o8 rIL_o8 4140 28 30 277522067 27005102596 = (277522067, 27005102596) := by decide +kernel
private theorem hPK_o8_22 : pluckerChunk 392 127 127 59 519 9 64 cML_o8 rIL_o8 4140 28 2 277522067 27005102596 = (277522067, 27005102596) := by decide +kernel
private theorem hPK_o8_23 : pluckerChunk 392 127 127 59 519 9 64 cML_o8 rIL_o8 4140 2 0 277522067 27005102596 = (277522067, 27005102596) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 392 127 127 59 519 9 = (277522067, 27005102596) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 127 + 519 = 28 + 618 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 618 = 28 + 590 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 590 = 28 + 562 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 562 = 28 + 534 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 534 = 28 + 506 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 506 = 28 + 478 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 478 = 28 + 450 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 450 = 28 + 422 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 422 = 28 + 394 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 394 = 28 + 366 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 366 = 28 + 338 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  rw [show 338 = 28 + 310 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_11]
  rw [show 310 = 28 + 282 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_12]
  rw [show 282 = 28 + 254 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_13]
  rw [show 254 = 28 + 226 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_14]
  rw [show 226 = 28 + 198 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_15]
  rw [show 198 = 28 + 170 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_16]
  rw [show 170 = 28 + 142 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_17]
  rw [show 142 = 28 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_18]
  rw [show 114 = 28 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_19]
  rw [show 86 = 28 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_20]
  rw [show 58 = 28 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_21]
  rw [show 30 = 28 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_22]
  exact hPK_o8_23
private theorem row_o8_ok : rowCheck cell10.lo cell10.hi 1 (cell10.ones 8) = true := by
  change rowCheck 2601 2750 1 ⟨288, 392, 127, 127, 59, 9, 218645⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1769, 1827, 1885, 1943, 2001, 2059, 2117, 2175, 2232, 2288, 2343, 2397, 2450, 2502, 2553, 2603, 2652, 2700, 2747, 2793, 2838, 2882, 2925, 2967, 3008, 3048, 3087, 3125, 3162, 3198, 3233, 3267, 3300, 3332, 3363, 3393, 3422, 3450, 3477, 3503, 3528, 3552, 3575, 3597, 3618, 3638, 3657, 3675, 3692, 3708, 3723, 3737, 3750, 3762, 3773, 3783, 3792, 3800, 3807, 3813, 3818, 3822, 3825, 3827]
private def rIL_o9 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437, 1476, 1515, 1555, 1595, 1636, 1677, 1719, 1761, 1804, 1847, 1891, 1935, 1980, 2025, 2071, 2117, 2164, 2211, 2259, 2307, 2356, 2405, 2455, 2505, 2556, 2607, 2659, 2711, 2764, 2817, 2871, 2925, 2980, 3035, 3091, 3147, 3204, 3261, 3319, 3377, 3436, 3495, 3555, 3615, 3676, 3737, 3799]
private theorem hMF_o9 : cFastB 122 122 57 496 122 122 = 3828 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 3828 = 61 := by decide +kernel
private theorem hML_o9 : buildCMid 122 122 57 496 (nmin (374 + 1) 122) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 5 3828 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 374 122 122 57 = (1201992, 260202239, 94908416) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 275 122 122 57 50 325 0 = 421644 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 275 122 122 57 50 275 421644 = 3104608 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 275 122 122 57 50 225 3104608 = 10598405 := by decide +kernel
private theorem hTR_o9_3 : triRankChunk 275 122 122 57 50 175 10598405 = 25449181 := by decide +kernel
private theorem hTR_o9_4 : triRankChunk 275 122 122 57 50 125 25449181 = 49474067 := by decide +kernel
private theorem hTR_o9_5 : triRankChunk 275 122 122 57 50 75 49474067 = 79591843 := by decide +kernel
private theorem hTR_o9_6 : triRankChunk 275 122 122 57 50 25 79591843 = 94664403 := by decide +kernel
private theorem hTR_o9_7 : triRankChunk 275 122 122 57 25 0 94664403 = 95416128 := by decide +kernel
private theorem hTR_o9 : triRankFastB 275 374 122 122 57 = 95416128 := by
  apply triRankFastB_of_chunk
  rw [show 374 + 1 = 50 + 325 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 325 = 50 + 275 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  rw [show 275 = 50 + 225 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_2]
  rw [show 225 = 50 + 175 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_3]
  rw [show 175 = 50 + 125 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_4]
  rw [show 125 = 50 + 75 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_5]
  rw [show 75 = 50 + 25 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_6]
  exact hTR_o9_7
private theorem hPK_o9_0 : pluckerChunk 374 122 122 57 496 5 61 cML_o9 rIL_o9 3828 28 590 0 0 = (762100, 6087676) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 374 122 122 57 496 5 61 cML_o9 rIL_o9 3828 28 562 762100 6087676 = (5449013, 56340126) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 374 122 122 57 496 5 61 cML_o9 rIL_o9 3828 28 534 5449013 56340126 = (17252011, 219417963) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 374 122 122 57 496 5 61 cML_o9 rIL_o9 3828 28 506 17252011 219417963 = (38798931, 586729820) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 374 122 122 57 496 5 61 cML_o9 rIL_o9 3828 28 478 38798931 586729820 = (69287325, 1263921136) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 374 122 122 57 496 5 61 cML_o9 rIL_o9 3828 28 450 69287325 1263921136 = (99061275, 2348149108) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 374 122 122 57 496 5 61 cML_o9 rIL_o9 3828 28 422 99061275 2348149108 = (126607631, 3911673179) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 374 122 122 57 496 5 61 cML_o9 rIL_o9 3828 28 394 126607631 3911673179 = (151422231, 5944417976) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 374 122 122 57 496 5 61 cML_o9 rIL_o9 3828 28 366 151422231 5944417976 = (173271653, 8335421318) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 374 122 122 57 496 5 61 cML_o9 rIL_o9 3828 28 338 173271653 8335421318 = (192119993, 10923591126) := by decide +kernel
private theorem hPK_o9_10 : pluckerChunk 374 122 122 57 496 5 61 cML_o9 rIL_o9 3828 28 310 192119993 10923591126 = (207967181, 13540873990) := by decide +kernel
private theorem hPK_o9_11 : pluckerChunk 374 122 122 57 496 5 61 cML_o9 rIL_o9 3828 28 282 207967181 13540873990 = (220813217, 16019205398) := by decide +kernel
private theorem hPK_o9_12 : pluckerChunk 374 122 122 57 496 5 61 cML_o9 rIL_o9 3828 28 254 220813217 16019205398 = (230658101, 18190520838) := by decide +kernel
private theorem hPK_o9_13 : pluckerChunk 374 122 122 57 496 5 61 cML_o9 rIL_o9 3828 28 226 230658101 18190520838 = (237515447, 19890347892) := by decide +kernel
private theorem hPK_o9_14 : pluckerChunk 374 122 122 57 496 5 61 cML_o9 rIL_o9 3828 28 198 237515447 19890347892 = (241588873, 21010308743) := by decide +kernel
private theorem hPK_o9_15 : pluckerChunk 374 122 122 57 496 5 61 cML_o9 rIL_o9 3828 28 170 241588873 21010308743 = (243404771, 21559384334) := by decide +kernel
private theorem hPK_o9_16 : pluckerChunk 374 122 122 57 496 5 61 cML_o9 rIL_o9 3828 28 142 243404771 21559384334 = (243797317, 21689287667) := by decide +kernel
private theorem hPK_o9_17 : pluckerChunk 374 122 122 57 496 5 61 cML_o9 rIL_o9 3828 28 114 243797317 21689287667 = (243800072, 21690285655) := by decide +kernel
private theorem hPK_o9_18 : pluckerChunk 374 122 122 57 496 5 61 cML_o9 rIL_o9 3828 28 86 243800072 21690285655 = (243800072, 21690285655) := by decide +kernel
private theorem hPK_o9_19 : pluckerChunk 374 122 122 57 496 5 61 cML_o9 rIL_o9 3828 28 58 243800072 21690285655 = (243800072, 21690285655) := by decide +kernel
private theorem hPK_o9_20 : pluckerChunk 374 122 122 57 496 5 61 cML_o9 rIL_o9 3828 28 30 243800072 21690285655 = (243800072, 21690285655) := by decide +kernel
private theorem hPK_o9_21 : pluckerChunk 374 122 122 57 496 5 61 cML_o9 rIL_o9 3828 28 2 243800072 21690285655 = (243800072, 21690285655) := by decide +kernel
private theorem hPK_o9_22 : pluckerChunk 374 122 122 57 496 5 61 cML_o9 rIL_o9 3828 2 0 243800072 21690285655 = (243800072, 21690285655) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 374 122 122 57 496 5 = (243800072, 21690285655) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 122 + 496 = 28 + 590 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 590 = 28 + 562 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 562 = 28 + 534 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 534 = 28 + 506 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 506 = 28 + 478 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 478 = 28 + 450 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 450 = 28 + 422 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 422 = 28 + 394 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  rw [show 394 = 28 + 366 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_8]
  rw [show 366 = 28 + 338 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_9]
  rw [show 338 = 28 + 310 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_10]
  rw [show 310 = 28 + 282 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_11]
  rw [show 282 = 28 + 254 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_12]
  rw [show 254 = 28 + 226 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_13]
  rw [show 226 = 28 + 198 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_14]
  rw [show 198 = 28 + 170 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_15]
  rw [show 170 = 28 + 142 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_16]
  rw [show 142 = 28 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_17]
  rw [show 114 = 28 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_18]
  rw [show 86 = 28 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_19]
  rw [show 58 = 28 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_20]
  rw [show 30 = 28 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_21]
  exact hPK_o9_22
private theorem row_o9_ok : rowCheck cell10.lo cell10.hi 1 (cell10.ones 9) = true := by
  change rowCheck 2601 2750 1 ⟨275, 374, 122, 122, 57, 5, 2372⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 164, 177, 189, 200, 210, 219, 227, 234, 240, 245, 249, 252]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253]
private theorem hMF_h0 : cFastB 30 29 14 118 29 30 = 254 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 254 = 15 := by decide +kernel
private theorem hML_h0 : buildCMid 30 29 14 118 (nmin (88 + 1) 29) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 254 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 88 30 29 14 = (18811, 962884, 361050) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 65 30 29 14 80 9 0 = 346982 := by decide +kernel
private theorem hTR_h0_1 : triRankChunk 65 30 29 14 9 0 346982 = 356717 := by decide +kernel
private theorem hTR_h0 : triRankFastB 65 88 30 29 14 = 356717 := by
  apply triRankFastB_of_chunk
  rw [show 88 + 1 = 80 + 9 by decide, triRankChunk_add, Nat.zero_add, hTR_h0_0]
  exact hTR_h0_1
private theorem hPK_h0_0 : pluckerChunk 88 30 29 14 118 1 15 cML_h0 rIL_h0 254 40 108 0 0 = (361801, 2074925) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 88 30 29 14 118 1 15 cML_h0 rIL_h0 254 40 68 361801 2074925 = (822993, 13966499) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 88 30 29 14 118 1 15 cML_h0 rIL_h0 254 40 28 822993 13966499 = (913035, 19175362) := by decide +kernel
private theorem hPK_h0_3 : pluckerChunk 88 30 29 14 118 1 15 cML_h0 rIL_h0 254 28 0 913035 19175362 = (913035, 19175362) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 88 30 29 14 118 1 = (913035, 19175362) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 30 + 118 = 40 + 108 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 108 = 40 + 68 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  rw [show 68 = 40 + 28 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_2]
  exact hPK_h0_3
private theorem row_h0_ok : rowCheck cell10.lo cell10.hi 2 (cell10.h0) = true := by
  change rowCheck 2601 2750 2 ⟨65, 88, 30, 29, 14, 1, 67⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

theorem window10_ok : windowCheck cell10 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h0_ok

private def cML_z0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 608, 635, 661, 686, 710, 733, 755, 776, 796, 815, 833, 850, 866, 881, 895, 908, 920, 931, 941, 950, 958, 965, 971, 976, 980, 983, 985]
private def rIL_z0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306, 327, 349, 371, 394, 417, 441, 465, 490, 515, 541, 567, 594, 621, 649, 677, 706, 735, 765, 795, 826, 857, 889, 921, 954]
private theorem hMF_z0 : cFastB 61 61 28 251 61 61 = 986 := by decide +kernel
private theorem hsB_z0 : Nat.sqrt 986 = 31 := by decide +kernel
private theorem hML_z0 : buildCMid 61 61 28 251 (nmin (190 + 1) 61) 0 = cML_z0 := by decide +kernel
private theorem hRL_z0 : buildRInf 9 986 200 1 = rIL_z0 := by decide +kernel
private theorem hPK_z0_0 : pluckerChunk 190 61 61 28 251 9 31 cML_z0 rIL_z0 986 40 272 0 0 = (972601, 12656852) := by decide +kernel
private theorem hPK_z0_1 : pluckerChunk 190 61 61 28 251 9 31 cML_z0 rIL_z0 986 40 232 972601 12656852 = (5700615, 106180006) := by decide +kernel
private theorem hPK_z0_2 : pluckerChunk 190 61 61 28 251 9 31 cML_z0 rIL_z0 986 40 192 5700615 106180006 = (10057668, 319441725) := by decide +kernel
private theorem hPK_z0_3 : pluckerChunk 190 61 61 28 251 9 31 cML_z0 rIL_z0 986 40 152 10057668 319441725 = (12841828, 564839105) := by decide +kernel
private theorem hPK_z0_4 : pluckerChunk 190 61 61 28 251 9 31 cML_z0 rIL_z0 986 40 112 12841828 564839105 = (14056203, 717799086) := by decide +kernel
private theorem hPK_z0_5 : pluckerChunk 190 61 61 28 251 9 31 cML_z0 rIL_z0 986 40 72 14056203 717799086 = (14177037, 736992289) := by decide +kernel
private theorem hPK_z0_6 : pluckerChunk 190 61 61 28 251 9 31 cML_z0 rIL_z0 986 40 32 14177037 736992289 = (14177037, 736992289) := by decide +kernel
private theorem hPK_z0_7 : pluckerChunk 190 61 61 28 251 9 31 cML_z0 rIL_z0 986 32 0 14177037 736992289 = (14177037, 736992289) := by decide +kernel
private theorem hPK_z0 : pluckerUGFast 190 61 61 28 251 9 = (14177037, 736992289) := by
  apply pluckerUGFast_of_chunk hMF_z0 hsB_z0 hML_z0 hRL_z0
  rw [show 61 + 251 = 40 + 272 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_0]
  rw [show 272 = 40 + 232 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_1]
  rw [show 232 = 40 + 192 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_2]
  rw [show 192 = 40 + 152 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_3]
  rw [show 152 = 40 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_4]
  rw [show 112 = 40 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_5]
  rw [show 72 = 40 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_6]
  exact hPK_z0_7
private def cML_v0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 608, 635, 661, 686, 710, 733, 755, 776, 796, 815, 833, 850, 866, 881, 895, 908, 920, 931, 941, 950, 958, 965, 971, 976, 980, 983, 985]
private def rIL_v0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972]
private theorem hMF_v0 : cFastB 61 61 28 251 61 61 = 986 := by decide +kernel
private theorem hsB_v0 : Nat.sqrt 986 = 31 := by decide +kernel
private theorem hML_v0 : buildCMid 61 61 28 251 (nmin (190 + 1) 61) 0 = cML_v0 := by decide +kernel
private theorem hRL_v0 : buildRInf 43 986 200 1 = rIL_v0 := by decide +kernel
private theorem hTS_v0 : triStatsFast 190 61 61 28 = (158253, 17365432, 6226706) := by decide +kernel
private theorem hTR_v0_0 : triRankChunk 140 61 61 28 80 111 0 = 818212 := by decide +kernel
private theorem hTR_v0_1 : triRankChunk 140 61 61 28 80 31 818212 = 5813189 := by decide +kernel
private theorem hTR_v0_2 : triRankChunk 140 61 61 28 31 0 5813189 = 6453828 := by decide +kernel
private theorem hTR_v0 : triRankFastB 140 190 61 61 28 = 6453828 := by
  apply triRankFastB_of_chunk
  rw [show 190 + 1 = 80 + 111 by decide, triRankChunk_add, Nat.zero_add, hTR_v0_0]
  rw [show 111 = 80 + 31 by decide, triRankChunk_add, Nat.zero_add, hTR_v0_1]
  exact hTR_v0_2
private theorem hPK_v0_0 : pluckerChunk 190 61 61 28 251 43 31 cML_v0 rIL_v0 986 40 272 0 0 = (770301, 36222660) := by decide +kernel
private theorem hPK_v0_1 : pluckerChunk 190 61 61 28 251 43 31 cML_v0 rIL_v0 986 40 232 770301 36222660 = (4322701, 232118729) := by decide +kernel
private theorem hPK_v0_2 : pluckerChunk 190 61 61 28 251 43 31 cML_v0 rIL_v0 986 40 192 4322701 232118729 = (7129581, 479438829) := by decide +kernel
private theorem hPK_v0_3 : pluckerChunk 190 61 61 28 251 43 31 cML_v0 rIL_v0 986 40 152 7129581 479438829 = (8360646, 635236780) := by decide +kernel
private theorem hPK_v0_4 : pluckerChunk 190 61 61 28 251 43 31 cML_v0 rIL_v0 986 40 112 8360646 635236780 = (8456316, 650587342) := by decide +kernel
private theorem hPK_v0_5 : pluckerChunk 190 61 61 28 251 43 31 cML_v0 rIL_v0 986 40 72 8456316 650587342 = (8456316, 650587342) := by decide +kernel
private theorem hPK_v0_6 : pluckerChunk 190 61 61 28 251 43 31 cML_v0 rIL_v0 986 40 32 8456316 650587342 = (8456316, 650587342) := by decide +kernel
private theorem hPK_v0_7 : pluckerChunk 190 61 61 28 251 43 31 cML_v0 rIL_v0 986 32 0 8456316 650587342 = (8456316, 650587342) := by decide +kernel
private theorem hPK_v0 : pluckerUGFast 190 61 61 28 251 43 = (8456316, 650587342) := by
  apply pluckerUGFast_of_chunk hMF_v0 hsB_v0 hML_v0 hRL_v0
  rw [show 61 + 251 = 40 + 272 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_0]
  rw [show 272 = 40 + 232 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_1]
  rw [show 232 = 40 + 192 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_2]
  rw [show 192 = 40 + 152 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_3]
  rw [show 152 = 40 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_4]
  rw [show 112 = 40 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_5]
  rw [show 72 = 40 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_6]
  exact hPK_v0_7

theorem proof10stage0 :
    skewCheck cell10.lo cell10.hi 25000 9 ⟨140, 190, 61, 61, 28, 43, 131⟩ = true := by
  change skewCheck 2601 2750 25000 9 ⟨140, 190, 61, 61, 28, 43, 131⟩ = true
  exact skewCheck_of_vals hTS_v0 hTR_v0 hPK_z0 hPK_v0 (by decide +kernel)

private def cML_z1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 512, 537, 561, 584, 606, 627, 647, 666, 684, 701, 717, 732, 746, 759, 771, 782, 792, 801, 809, 816, 822, 827, 831, 834, 836]
private def rIL_z1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442, 468, 495, 522, 550, 578, 607, 636, 666, 696, 727, 758, 790, 822]
private theorem hMF_z1 : cFastB 56 56 26 234 56 56 = 837 := by decide +kernel
private theorem hsB_z1 : Nat.sqrt 837 = 28 := by decide +kernel
private theorem hML_z1 : buildCMid 56 56 26 234 (nmin (178 + 1) 56) 0 = cML_z1 := by decide +kernel
private theorem hRL_z1 : buildRInf 12 837 200 1 = rIL_z1 := by decide +kernel
private theorem hPK_z1_0 : pluckerChunk 178 56 56 26 234 12 28 cML_z1 rIL_z1 837 40 250 0 0 = (883351, 14149070) := by decide +kernel
private theorem hPK_z1_1 : pluckerChunk 178 56 56 26 234 12 28 cML_z1 rIL_z1 837 40 210 883351 14149070 = (4688267, 109403581) := by decide +kernel
private theorem hPK_z1_2 : pluckerChunk 178 56 56 26 234 12 28 cML_z1 rIL_z1 837 40 170 4688267 109403581 = (7735632, 288375158) := by decide +kernel
private theorem hPK_z1_3 : pluckerChunk 178 56 56 26 234 12 28 cML_z1 rIL_z1 837 40 130 7735632 288375158 = (9443812, 455348678) := by decide +kernel
private theorem hPK_z1_4 : pluckerChunk 178 56 56 26 234 12 28 cML_z1 rIL_z1 837 40 90 9443812 455348678 = (9887458, 514472526) := by decide +kernel
private theorem hPK_z1_5 : pluckerChunk 178 56 56 26 234 12 28 cML_z1 rIL_z1 837 40 50 9887458 514472526 = (9888882, 514712648) := by decide +kernel
private theorem hPK_z1_6 : pluckerChunk 178 56 56 26 234 12 28 cML_z1 rIL_z1 837 40 10 9888882 514712648 = (9888882, 514712648) := by decide +kernel
private theorem hPK_z1_7 : pluckerChunk 178 56 56 26 234 12 28 cML_z1 rIL_z1 837 10 0 9888882 514712648 = (9888882, 514712648) := by decide +kernel
private theorem hPK_z1 : pluckerUGFast 178 56 56 26 234 12 = (9888882, 514712648) := by
  apply pluckerUGFast_of_chunk hMF_z1 hsB_z1 hML_z1 hRL_z1
  rw [show 56 + 234 = 40 + 250 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_0]
  rw [show 250 = 40 + 210 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_1]
  rw [show 210 = 40 + 170 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_2]
  rw [show 170 = 40 + 130 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_3]
  rw [show 130 = 40 + 90 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_4]
  rw [show 90 = 40 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_5]
  rw [show 50 = 40 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_6]
  exact hPK_z1_7
private def cML_v1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 512, 537, 561, 584, 606, 627, 647, 666, 684, 701, 717, 732, 746, 759, 771, 782, 792, 801, 809, 816, 822, 827, 831, 834, 836]
private def rIL_v1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817]
private theorem hMF_v1 : cFastB 56 56 26 234 56 56 = 837 := by decide +kernel
private theorem hsB_v1 : Nat.sqrt 837 = 28 := by decide +kernel
private theorem hML_v1 : buildCMid 56 56 26 234 (nmin (178 + 1) 56) 0 = cML_v1 := by decide +kernel
private theorem hRL_v1 : buildRInf 32 837 200 1 = rIL_v1 := by decide +kernel
private theorem hTS_v1 : triStatsFast 178 56 56 26 = (126387, 12958992, 4569453) := by decide +kernel
private theorem hTR_v1_0 : triRankChunk 131 56 56 26 80 99 0 = 728769 := by decide +kernel
private theorem hTR_v1_1 : triRankChunk 131 56 56 26 80 19 728769 = 4678213 := by decide +kernel
private theorem hTR_v1_2 : triRankChunk 131 56 56 26 19 0 4678213 = 4834488 := by decide +kernel
private theorem hTR_v1 : triRankFastB 131 178 56 56 26 = 4834488 := by
  apply triRankFastB_of_chunk
  rw [show 178 + 1 = 80 + 99 by decide, triRankChunk_add, Nat.zero_add, hTR_v1_0]
  rw [show 99 = 80 + 19 by decide, triRankChunk_add, Nat.zero_add, hTR_v1_1]
  exact hTR_v1_2
private theorem hPK_v1_0 : pluckerChunk 178 56 56 26 234 32 28 cML_v1 rIL_v1 837 40 250 0 0 = (764351, 27535310) := by decide +kernel
private theorem hPK_v1_1 : pluckerChunk 178 56 56 26 234 32 28 cML_v1 rIL_v1 837 40 210 764351 27535310 = (3932240, 173715126) := by decide +kernel
private theorem hPK_v1_2 : pluckerChunk 178 56 56 26 234 32 28 cML_v1 rIL_v1 837 40 170 3932240 173715126 = (6217860, 359658086) := by decide +kernel
private theorem hPK_v1_3 : pluckerChunk 178 56 56 26 234 32 28 cML_v1 rIL_v1 837 40 130 6217860 359658086 = (7166681, 472972509) := by decide +kernel
private theorem hPK_v1_4 : pluckerChunk 178 56 56 26 234 32 28 cML_v1 rIL_v1 837 40 90 7166681 472972509 = (7218811, 480939584) := by decide +kernel
private theorem hPK_v1_5 : pluckerChunk 178 56 56 26 234 32 28 cML_v1 rIL_v1 837 40 50 7218811 480939584 = (7218811, 480939584) := by decide +kernel
private theorem hPK_v1_6 : pluckerChunk 178 56 56 26 234 32 28 cML_v1 rIL_v1 837 40 10 7218811 480939584 = (7218811, 480939584) := by decide +kernel
private theorem hPK_v1_7 : pluckerChunk 178 56 56 26 234 32 28 cML_v1 rIL_v1 837 10 0 7218811 480939584 = (7218811, 480939584) := by decide +kernel
private theorem hPK_v1 : pluckerUGFast 178 56 56 26 234 32 = (7218811, 480939584) := by
  apply pluckerUGFast_of_chunk hMF_v1 hsB_v1 hML_v1 hRL_v1
  rw [show 56 + 234 = 40 + 250 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_0]
  rw [show 250 = 40 + 210 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_1]
  rw [show 210 = 40 + 170 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_2]
  rw [show 170 = 40 + 130 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_3]
  rw [show 130 = 40 + 90 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_4]
  rw [show 90 = 40 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_5]
  rw [show 50 = 40 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_6]
  exact hPK_v1_7

theorem proof10stage1 :
    skewCheck cell10.lo cell10.hi 25000 12 ⟨131, 178, 56, 56, 26, 32, 131⟩ = true := by
  change skewCheck 2601 2750 25000 12 ⟨131, 178, 56, 56, 26, 32, 131⟩ = true
  exact skewCheck_of_vals hTS_v1 hTR_v1 hPK_z1 hPK_v1 (by decide +kernel)

private def cML_z2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 474, 497, 519, 540, 560, 579, 597, 614, 630, 645, 659, 672, 684, 695, 705, 714, 722, 729, 735, 740, 744, 747, 749]
private def rIL_z2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526, 555, 585, 615, 646, 677, 709, 741]
private theorem hMF_z2 : cFastB 53 53 24 220 53 53 = 750 := by decide +kernel
private theorem hsB_z2 : Nat.sqrt 750 = 27 := by decide +kernel
private theorem hML_z2 : buildCMid 53 53 24 220 (nmin (167 + 1) 53) 0 = cML_z2 := by decide +kernel
private theorem hRL_z2 : buildRInf 14 750 200 1 = rIL_z2 := by decide +kernel
private theorem hPK_z2_0 : pluckerChunk 167 53 53 24 220 14 27 cML_z2 rIL_z2 750 40 233 0 0 = (806001, 14525565) := by decide +kernel
private theorem hPK_z2_1 : pluckerChunk 167 53 53 24 220 14 27 cML_z2 rIL_z2 750 40 193 806001 14525565 = (3948649, 104860941) := by decide +kernel
private theorem hPK_z2_2 : pluckerChunk 167 53 53 24 220 14 27 cML_z2 rIL_z2 750 40 153 3948649 104860941 = (6218129, 251035561) := by decide +kernel
private theorem hPK_z2_3 : pluckerChunk 167 53 53 24 220 14 27 cML_z2 rIL_z2 750 40 113 6218129 251035561 = (7287759, 360985479) := by decide +kernel
private theorem hPK_z2_4 : pluckerChunk 167 53 53 24 220 14 27 cML_z2 rIL_z2 750 40 73 7287759 360985479 = (7408728, 377407327) := by decide +kernel
private theorem hPK_z2_5 : pluckerChunk 167 53 53 24 220 14 27 cML_z2 rIL_z2 750 40 33 7408728 377407327 = (7408728, 377407327) := by decide +kernel
private theorem hPK_z2_6 : pluckerChunk 167 53 53 24 220 14 27 cML_z2 rIL_z2 750 33 0 7408728 377407327 = (7408728, 377407327) := by decide +kernel
private theorem hPK_z2 : pluckerUGFast 167 53 53 24 220 14 = (7408728, 377407327) := by
  apply pluckerUGFast_of_chunk hMF_z2 hsB_z2 hML_z2 hRL_z2
  rw [show 53 + 220 = 40 + 233 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_0]
  rw [show 233 = 40 + 193 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_1]
  rw [show 193 = 40 + 153 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_2]
  rw [show 153 = 40 + 113 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_3]
  rw [show 113 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_4]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_5]
  exact hPK_z2_6
private def cML_v2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 474, 497, 519, 540, 560, 579, 597, 614, 630, 645, 659, 672, 684, 695, 705, 714, 722, 729, 735, 740, 744, 747, 749]
private def rIL_v2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 546, 585, 625, 665, 706, 747]
private theorem hMF_v2 : cFastB 53 53 24 220 53 53 = 750 := by decide +kernel
private theorem hsB_v2 : Nat.sqrt 750 = 27 := by decide +kernel
private theorem hML_v2 : buildCMid 53 53 24 220 (nmin (167 + 1) 53) 0 = cML_v2 := by decide +kernel
private theorem hRL_v2 : buildRInf 25 750 200 1 = rIL_v2 := by decide +kernel
private theorem hTS_v2 : triStatsFast 167 53 53 24 = (106125, 10220000, 3622725) := by decide +kernel
private theorem hTR_v2_0 : triRankChunk 123 53 53 24 80 88 0 = 706242 := by decide +kernel
private theorem hTR_v2_1 : triRankChunk 123 53 53 24 80 8 706242 = 3797461 := by decide +kernel
private theorem hTR_v2_2 : triRankChunk 123 53 53 24 8 0 3797461 = 3811591 := by decide +kernel
private theorem hTR_v2 : triRankFastB 123 167 53 53 24 = 3811591 := by
  apply triRankFastB_of_chunk
  rw [show 167 + 1 = 80 + 88 by decide, triRankChunk_add, Nat.zero_add, hTR_v2_0]
  rw [show 88 = 80 + 8 by decide, triRankChunk_add, Nat.zero_add, hTR_v2_1]
  exact hTR_v2_2
private theorem hPK_v2_0 : pluckerChunk 167 53 53 24 220 25 27 cML_v2 rIL_v2 750 40 233 0 0 = (740551, 21495297) := by decide +kernel
private theorem hPK_v2_1 : pluckerChunk 167 53 53 24 220 25 27 cML_v2 rIL_v2 750 40 193 740551 21495297 = (3553900, 135411468) := by decide +kernel
private theorem hPK_v2_2 : pluckerChunk 167 53 53 24 220 25 27 cML_v2 rIL_v2 750 40 153 3553900 135411468 = (5447780, 280890848) := by decide +kernel
private theorem hPK_v2_3 : pluckerChunk 167 53 53 24 220 25 27 cML_v2 rIL_v2 750 40 113 5447780 280890848 = (6148221, 360912414) := by decide +kernel
private theorem hPK_v2_4 : pluckerChunk 167 53 53 24 220 25 27 cML_v2 rIL_v2 750 40 73 6148221 360912414 = (6166484, 363613996) := by decide +kernel
private theorem hPK_v2_5 : pluckerChunk 167 53 53 24 220 25 27 cML_v2 rIL_v2 750 40 33 6166484 363613996 = (6166484, 363613996) := by decide +kernel
private theorem hPK_v2_6 : pluckerChunk 167 53 53 24 220 25 27 cML_v2 rIL_v2 750 33 0 6166484 363613996 = (6166484, 363613996) := by decide +kernel
private theorem hPK_v2 : pluckerUGFast 167 53 53 24 220 25 = (6166484, 363613996) := by
  apply pluckerUGFast_of_chunk hMF_v2 hsB_v2 hML_v2 hRL_v2
  rw [show 53 + 220 = 40 + 233 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_0]
  rw [show 233 = 40 + 193 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_1]
  rw [show 193 = 40 + 153 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_2]
  rw [show 153 = 40 + 113 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_3]
  rw [show 113 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_4]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_5]
  exact hPK_v2_6

theorem proof10stage2 :
    skewCheck cell10.lo cell10.hi 25000 14 ⟨123, 167, 53, 53, 24, 25, 129⟩ = true := by
  change skewCheck 2601 2750 25000 14 ⟨123, 167, 53, 53, 24, 25, 129⟩ = true
  exact skewCheck_of_vals hTS_v2 hTR_v2 hPK_z2 hPK_v2 (by decide +kernel)

private def cML_z3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 449, 472, 494, 515, 535, 554, 572, 589, 605, 620, 634, 647, 659, 670, 680, 689, 697, 704, 710, 715, 719, 722, 724]
private def rIL_z3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441, 471, 502, 533, 565, 597, 630, 663, 697]
private theorem hMF_z3 : cFastB 52 52 24 218 52 52 = 725 := by decide +kernel
private theorem hsB_z3 : Nat.sqrt 725 = 26 := by decide +kernel
private theorem hML_z3 : buildCMid 52 52 24 218 (nmin (166 + 1) 52) 0 = cML_z3 := by decide +kernel
private theorem hRL_z3 : buildRInf 17 725 200 1 = rIL_z3 := by decide +kernel
private theorem hPK_z3_0 : pluckerChunk 166 52 52 24 218 17 26 cML_z3 rIL_z3 725 40 230 0 0 = (782201, 16444412) := by decide +kernel
private theorem hPK_z3_1 : pluckerChunk 166 52 52 24 218 17 26 cML_z3 rIL_z3 725 40 190 782201 16444412 = (3724786, 112345516) := by decide +kernel
private theorem hPK_z3_2 : pluckerChunk 166 52 52 24 218 17 26 cML_z3 rIL_z3 725 40 150 3724786 112345516 = (5768446, 253441156) := by decide +kernel
private theorem hPK_z3_3 : pluckerChunk 166 52 52 24 218 17 26 cML_z3 rIL_z3 725 40 110 5768446 253441156 = (6653021, 348177833) := by decide +kernel
private theorem hPK_z3_4 : pluckerChunk 166 52 52 24 218 17 26 cML_z3 rIL_z3 725 40 70 6653021 348177833 = (6715409, 356898558) := by decide +kernel
private theorem hPK_z3_5 : pluckerChunk 166 52 52 24 218 17 26 cML_z3 rIL_z3 725 40 30 6715409 356898558 = (6715409, 356898558) := by decide +kernel
private theorem hPK_z3_6 : pluckerChunk 166 52 52 24 218 17 26 cML_z3 rIL_z3 725 30 0 6715409 356898558 = (6715409, 356898558) := by decide +kernel
private theorem hPK_z3 : pluckerUGFast 166 52 52 24 218 17 = (6715409, 356898558) := by
  apply pluckerUGFast_of_chunk hMF_z3 hsB_z3 hML_z3 hRL_z3
  rw [show 52 + 218 = 40 + 230 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_0]
  rw [show 230 = 40 + 190 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_1]
  rw [show 190 = 40 + 150 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_2]
  rw [show 150 = 40 + 110 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_3]
  rw [show 110 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_4]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_5]
  exact hPK_z3_6
private def cML_v3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 449, 472, 494, 515, 535, 554, 572, 589, 605, 620, 634, 647, 659, 670, 680, 689, 697, 704, 710, 715, 719, 722, 724]
private def rIL_v3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 396, 429, 463, 497, 532, 567, 603, 639, 676, 713]
private theorem hMF_v3 : cFastB 52 52 24 218 52 52 = 725 := by decide +kernel
private theorem hsB_v3 : Nat.sqrt 725 = 26 := by decide +kernel
private theorem hML_v3 : buildCMid 52 52 24 218 (nmin (166 + 1) 52) 0 = cML_v3 := by decide +kernel
private theorem hRL_v3 : buildRInf 21 725 200 1 = rIL_v3 := by decide +kernel
private theorem hTS_v3 : triStatsFast 166 52 52 24 = (102225, 9769375, 3429500) := by decide +kernel
private theorem hTR_v3_0 : triRankChunk 122 52 52 24 80 87 0 = 674849 := by decide +kernel
private theorem hTR_v3_1 : triRankChunk 122 52 52 24 80 7 674849 = 3629650 := by decide +kernel
private theorem hTR_v3_2 : triRankChunk 122 52 52 24 7 0 3629650 = 3639520 := by decide +kernel
private theorem hTR_v3 : triRankFastB 122 166 52 52 24 = 3639520 := by
  apply triRankFastB_of_chunk
  rw [show 166 + 1 = 80 + 87 by decide, triRankChunk_add, Nat.zero_add, hTR_v3_0]
  rw [show 87 = 80 + 7 by decide, triRankChunk_add, Nat.zero_add, hTR_v3_1]
  exact hTR_v3_2
private theorem hPK_v3_0 : pluckerChunk 166 52 52 24 218 21 26 cML_v3 rIL_v3 725 40 230 0 0 = (758401, 18978860) := by decide +kernel
private theorem hPK_v3_1 : pluckerChunk 166 52 52 24 218 21 26 cML_v3 rIL_v3 725 40 190 758401 18978860 = (3584167, 123139809) := by decide +kernel
private theorem hPK_v3_2 : pluckerChunk 166 52 52 24 218 21 26 cML_v3 rIL_v3 725 40 150 3584167 123139809 = (5497107, 263742289) := by decide +kernel
private theorem hPK_v3_3 : pluckerChunk 166 52 52 24 218 21 26 cML_v3 rIL_v3 725 40 110 5497107 263742289 = (6253211, 347811672) := by decide +kernel
private theorem hPK_v3_4 : pluckerChunk 166 52 52 24 218 21 26 cML_v3 rIL_v3 725 40 70 6253211 347811672 = (6283825, 352226813) := by decide +kernel
private theorem hPK_v3_5 : pluckerChunk 166 52 52 24 218 21 26 cML_v3 rIL_v3 725 40 30 6283825 352226813 = (6283825, 352226813) := by decide +kernel
private theorem hPK_v3_6 : pluckerChunk 166 52 52 24 218 21 26 cML_v3 rIL_v3 725 30 0 6283825 352226813 = (6283825, 352226813) := by decide +kernel
private theorem hPK_v3 : pluckerUGFast 166 52 52 24 218 21 = (6283825, 352226813) := by
  apply pluckerUGFast_of_chunk hMF_v3 hsB_v3 hML_v3 hRL_v3
  rw [show 52 + 218 = 40 + 230 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_0]
  rw [show 230 = 40 + 190 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_1]
  rw [show 190 = 40 + 150 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_2]
  rw [show 150 = 40 + 110 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_3]
  rw [show 110 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_4]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_5]
  exact hPK_v3_6

theorem proof10stage3 :
    skewCheck cell10.lo cell10.hi 25000 17 ⟨122, 166, 52, 52, 24, 21, 131⟩ = true := by
  change skewCheck 2601 2750 25000 17 ⟨122, 166, 52, 52, 24, 21, 131⟩ = true
  exact skewCheck_of_vals hTS_v3 hTR_v3 hPK_z3 hPK_v3 (by decide +kernel)

private def cML_z4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 419, 441, 462, 482, 501, 519, 536, 552, 567, 581, 594, 606, 617, 627, 636, 644, 651, 657, 662, 666, 669, 671]
private def rIL_z4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511, 543, 576, 609, 643]
private theorem hMF_z4 : cFastB 50 50 23 208 50 50 = 672 := by decide +kernel
private theorem hsB_z4 : Nat.sqrt 672 = 25 := by decide +kernel
private theorem hML_z4 : buildCMid 50 50 23 208 (nmin (158 + 1) 50) 0 = cML_z4 := by decide +kernel
private theorem hRL_z4 : buildRInf 18 672 200 1 = rIL_z4 := by decide +kernel
private theorem hPK_z4_0 : pluckerChunk 158 50 50 23 208 18 25 cML_z4 rIL_z4 672 40 218 0 0 = (728651, 16049962) := by decide +kernel
private theorem hPK_z4_1 : pluckerChunk 158 50 50 23 208 18 25 cML_z4 rIL_z4 672 40 178 728651 16049962 = (3263221, 104041431) := by decide +kernel
private theorem hPK_z4_2 : pluckerChunk 158 50 50 23 208 18 25 cML_z4 rIL_z4 672 40 138 3263221 104041431 = (4887061, 220711711) := by decide +kernel
private theorem hPK_z4_3 : pluckerChunk 158 50 50 23 208 18 25 cML_z4 rIL_z4 672 40 98 4887061 220711711 = (5445701, 281443893) := by decide +kernel
private theorem hPK_z4_4 : pluckerChunk 158 50 50 23 208 18 25 cML_z4 rIL_z4 672 40 58 5445701 281443893 = (5454800, 282738543) := by decide +kernel
private theorem hPK_z4_5 : pluckerChunk 158 50 50 23 208 18 25 cML_z4 rIL_z4 672 40 18 5454800 282738543 = (5454800, 282738543) := by decide +kernel
private theorem hPK_z4_6 : pluckerChunk 158 50 50 23 208 18 25 cML_z4 rIL_z4 672 18 0 5454800 282738543 = (5454800, 282738543) := by decide +kernel
private theorem hPK_z4 : pluckerUGFast 158 50 50 23 208 18 = (5454800, 282738543) := by
  apply pluckerUGFast_of_chunk hMF_z4 hsB_z4 hML_z4 hRL_z4
  rw [show 50 + 208 = 40 + 218 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_0]
  rw [show 218 = 40 + 178 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_1]
  rw [show 178 = 40 + 138 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_2]
  rw [show 138 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_3]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_4]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_5]
  exact hPK_z4_6
private def cML_v4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 419, 441, 462, 482, 501, 519, 536, 552, 567, 581, 594, 606, 617, 627, 636, 644, 651, 657, 662, 666, 669, 671]
private def rIL_v4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511, 543, 576, 609, 643]
private theorem hMF_v4 : cFastB 50 50 23 208 50 50 = 672 := by decide +kernel
private theorem hsB_v4 : Nat.sqrt 672 = 25 := by decide +kernel
private theorem hML_v4 : buildCMid 50 50 23 208 (nmin (158 + 1) 50) 0 = cML_v4 := by decide +kernel
private theorem hRL_v4 : buildRInf 18 672 200 1 = rIL_v4 := by decide +kernel
private theorem hTS_v4 : triStatsFast 158 50 50 23 = (90048, 8201368, 2902504) := by decide +kernel
private theorem hTR_v4_0 : triRankChunk 116 50 50 23 80 79 0 = 660612 := by decide +kernel
private theorem hTR_v4_1 : triRankChunk 116 50 50 23 79 0 660612 = 3039807 := by decide +kernel
private theorem hTR_v4 : triRankFastB 116 158 50 50 23 = 3039807 := by
  apply triRankFastB_of_chunk
  rw [show 158 + 1 = 80 + 79 by decide, triRankChunk_add, Nat.zero_add, hTR_v4_0]
  exact hTR_v4_1
private theorem hPK_v4_0 : pluckerChunk 158 50 50 23 208 18 25 cML_v4 rIL_v4 672 40 218 0 0 = (728651, 16049962) := by decide +kernel
private theorem hPK_v4_1 : pluckerChunk 158 50 50 23 208 18 25 cML_v4 rIL_v4 672 40 178 728651 16049962 = (3263221, 104041431) := by decide +kernel
private theorem hPK_v4_2 : pluckerChunk 158 50 50 23 208 18 25 cML_v4 rIL_v4 672 40 138 3263221 104041431 = (4887061, 220711711) := by decide +kernel
private theorem hPK_v4_3 : pluckerChunk 158 50 50 23 208 18 25 cML_v4 rIL_v4 672 40 98 4887061 220711711 = (5445701, 281443893) := by decide +kernel
private theorem hPK_v4_4 : pluckerChunk 158 50 50 23 208 18 25 cML_v4 rIL_v4 672 40 58 5445701 281443893 = (5454800, 282738543) := by decide +kernel
private theorem hPK_v4_5 : pluckerChunk 158 50 50 23 208 18 25 cML_v4 rIL_v4 672 40 18 5454800 282738543 = (5454800, 282738543) := by decide +kernel
private theorem hPK_v4_6 : pluckerChunk 158 50 50 23 208 18 25 cML_v4 rIL_v4 672 18 0 5454800 282738543 = (5454800, 282738543) := by decide +kernel
private theorem hPK_v4 : pluckerUGFast 158 50 50 23 208 18 = (5454800, 282738543) := by
  apply pluckerUGFast_of_chunk hMF_v4 hsB_v4 hML_v4 hRL_v4
  rw [show 50 + 208 = 40 + 218 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_0]
  rw [show 218 = 40 + 178 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_1]
  rw [show 178 = 40 + 138 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_2]
  rw [show 138 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_3]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_4]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_5]
  exact hPK_v4_6

theorem proof10stage4 :
    skewCheck cell10.lo cell10.hi 25000 18 ⟨116, 158, 50, 50, 23, 18, 131⟩ = true := by
  change skewCheck 2601 2750 25000 18 ⟨116, 158, 50, 50, 23, 18, 131⟩ = true
  exact skewCheck_of_vals hTS_v4 hTR_v4 hPK_z4 hPK_v4 (by decide +kernel)

private def cML_z5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 390, 410, 430, 450, 470, 489, 507, 524, 540, 555, 569, 582, 594, 605, 615, 624, 632, 639, 645, 650, 654, 657, 659]
private def rIL_z5 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454, 486, 519, 552, 586, 620, 655]
private theorem hMF_z5 : cFastB 51 51 19 216 51 51 = 660 := by decide +kernel
private theorem hsB_z5 : Nat.sqrt 660 = 25 := by decide +kernel
private theorem hML_z5 : buildCMid 51 51 19 216 (nmin (165 + 1) 51) 0 = cML_z5 := by decide +kernel
private theorem hRL_z5 : buildRInf 19 660 200 1 = rIL_z5 := by decide +kernel
private theorem hPK_z5_0 : pluckerChunk 165 51 51 19 216 19 25 cML_z5 rIL_z5 660 40 227 0 0 = (764351, 17598747) := by decide +kernel
private theorem hPK_z5_1 : pluckerChunk 165 51 51 19 216 19 25 cML_z5 rIL_z5 660 40 187 764351 17598747 = (3391332, 111589937) := by decide +kernel
private theorem hPK_z5_2 : pluckerChunk 165 51 51 19 216 19 25 cML_z5 rIL_z5 660 40 147 3391332 111589937 = (5136132, 238823137) := by decide +kernel
private theorem hPK_z5_3 : pluckerChunk 165 51 51 19 216 19 25 cML_z5 rIL_z5 660 40 107 5136132 238823137 = (5827333, 315323365) := by decide +kernel
private theorem hPK_z5_4 : pluckerChunk 165 51 51 19 216 19 25 cML_z5 rIL_z5 660 40 67 5827333 315323365 = (5854907, 319289362) := by decide +kernel
private theorem hPK_z5_5 : pluckerChunk 165 51 51 19 216 19 25 cML_z5 rIL_z5 660 40 27 5854907 319289362 = (5854907, 319289362) := by decide +kernel
private theorem hPK_z5_6 : pluckerChunk 165 51 51 19 216 19 25 cML_z5 rIL_z5 660 27 0 5854907 319289362 = (5854907, 319289362) := by decide +kernel
private theorem hPK_z5 : pluckerUGFast 165 51 51 19 216 19 = (5854907, 319289362) := by
  apply pluckerUGFast_of_chunk hMF_z5 hsB_z5 hML_z5 hRL_z5
  rw [show 51 + 216 = 40 + 227 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_0]
  rw [show 227 = 40 + 187 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_1]
  rw [show 187 = 40 + 147 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_2]
  rw [show 147 = 40 + 107 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_3]
  rw [show 107 = 40 + 67 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_4]
  rw [show 67 = 40 + 27 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_5]
  exact hPK_z5_6
private def cML_v5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 390, 410, 430, 450, 470, 489, 507, 524, 540, 555, 569, 582, 594, 605, 615, 624, 632, 639, 645, 650, 654, 657, 659]
private def rIL_v5 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510, 540, 570, 601, 632]
private theorem hMF_v5 : cFastB 51 51 19 216 51 51 = 660 := by decide +kernel
private theorem hsB_v5 : Nat.sqrt 660 = 25 := by decide +kernel
private theorem hML_v5 : buildCMid 51 51 19 216 (nmin (165 + 1) 51) 0 = cML_v5 := by decide +kernel
private theorem hRL_v5 : buildRInf 15 660 200 1 = rIL_v5 := by decide +kernel
private theorem hTS_v5 : triStatsFast 165 51 51 19 = (92730, 8791640, 2976900) := by decide +kernel
private theorem hTR_v5_0 : triRankChunk 121 51 51 19 80 86 0 = 608619 := by decide +kernel
private theorem hTR_v5_1 : triRankChunk 121 51 51 19 80 6 608619 = 3269618 := by decide +kernel
private theorem hTR_v5_2 : triRankChunk 121 51 51 19 6 0 3269618 = 3276184 := by decide +kernel
private theorem hTR_v5 : triRankFastB 121 165 51 51 19 = 3276184 := by
  apply triRankFastB_of_chunk
  rw [show 165 + 1 = 80 + 86 by decide, triRankChunk_add, Nat.zero_add, hTR_v5_0]
  rw [show 86 = 80 + 6 by decide, triRankChunk_add, Nat.zero_add, hTR_v5_1]
  exact hTR_v5_2
private theorem hPK_v5_0 : pluckerChunk 165 51 51 19 216 15 25 cML_v5 rIL_v5 660 40 227 0 0 = (788151, 14992899) := by decide +kernel
private theorem hPK_v5_1 : pluckerChunk 165 51 51 19 216 15 25 cML_v5 rIL_v5 660 40 187 788151 14992899 = (3525277, 101034694) := by decide +kernel
private theorem hPK_v5_2 : pluckerChunk 165 51 51 19 216 15 25 cML_v5 rIL_v5 660 40 147 3525277 101034694 = (5392557, 228603694) := by decide +kernel
private theorem hPK_v5_3 : pluckerChunk 165 51 51 19 216 15 25 cML_v5 rIL_v5 660 40 107 5392557 228603694 = (6204462, 315019776) := by decide +kernel
private theorem hPK_v5_4 : pluckerChunk 165 51 51 19 216 15 25 cML_v5 rIL_v5 660 40 67 6204462 315019776 = (6262397, 323085771) := by decide +kernel
private theorem hPK_v5_5 : pluckerChunk 165 51 51 19 216 15 25 cML_v5 rIL_v5 660 40 27 6262397 323085771 = (6262397, 323085771) := by decide +kernel
private theorem hPK_v5_6 : pluckerChunk 165 51 51 19 216 15 25 cML_v5 rIL_v5 660 27 0 6262397 323085771 = (6262397, 323085771) := by decide +kernel
private theorem hPK_v5 : pluckerUGFast 165 51 51 19 216 15 = (6262397, 323085771) := by
  apply pluckerUGFast_of_chunk hMF_v5 hsB_v5 hML_v5 hRL_v5
  rw [show 51 + 216 = 40 + 227 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_0]
  rw [show 227 = 40 + 187 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_1]
  rw [show 187 = 40 + 147 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_2]
  rw [show 147 = 40 + 107 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_3]
  rw [show 107 = 40 + 67 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_4]
  rw [show 67 = 40 + 27 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_5]
  exact hPK_v5_6

theorem proof10stage5 :
    skewCheck cell10.lo cell10.hi 25000 19 ⟨121, 165, 51, 51, 19, 15, 127⟩ = true := by
  change skewCheck 2601 2750 25000 19 ⟨121, 165, 51, 51, 19, 15, 127⟩ = true
  exact skewCheck_of_vals hTS_v5 hTR_v5 hPK_z5 hPK_v5 (by decide +kernel)

private def cML_z6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 315, 333, 351, 369, 386, 402, 417, 431, 444, 456, 467, 477, 486, 494, 501, 507, 512, 516, 519, 521]
private def rIL_z6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441, 471, 502]
private theorem hMF_z6 : cFastB 45 45 17 192 45 45 = 522 := by decide +kernel
private theorem hsB_z6 : Nat.sqrt 522 = 22 := by decide +kernel
private theorem hML_z6 : buildCMid 45 45 17 192 (nmin (147 + 1) 45) 0 = cML_z6 := by decide +kernel
private theorem hRL_z6 : buildRInf 17 522 200 1 = rIL_z6 := by decide +kernel
private theorem hPK_z6_0 : pluckerChunk 147 45 45 17 192 17 22 cML_z6 rIL_z6 522 40 197 0 0 = (667628, 14054797) := by decide +kernel
private theorem hPK_z6_1 : pluckerChunk 147 45 45 17 192 17 22 cML_z6 rIL_z6 522 40 157 667628 14054797 = (2470484, 80926211) := by decide +kernel
private theorem hPK_z6_2 : pluckerChunk 147 45 45 17 192 17 22 cML_z6 rIL_z6 522 40 117 2470484 80926211 = (3469644, 156292311) := by decide +kernel
private theorem hPK_z6_3 : pluckerChunk 147 45 45 17 192 17 22 cML_z6 rIL_z6 522 40 77 3469644 156292311 = (3683163, 179700048) := by decide +kernel
private theorem hPK_z6_4 : pluckerChunk 147 45 45 17 192 17 22 cML_z6 rIL_z6 522 40 37 3683163 179700048 = (3683163, 179700048) := by decide +kernel
private theorem hPK_z6_5 : pluckerChunk 147 45 45 17 192 17 22 cML_z6 rIL_z6 522 37 0 3683163 179700048 = (3683163, 179700048) := by decide +kernel
private theorem hPK_z6 : pluckerUGFast 147 45 45 17 192 17 = (3683163, 179700048) := by
  apply pluckerUGFast_of_chunk hMF_z6 hsB_z6 hML_z6 hRL_z6
  rw [show 45 + 192 = 40 + 197 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_0]
  rw [show 197 = 40 + 157 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_1]
  rw [show 157 = 40 + 117 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_2]
  rw [show 117 = 40 + 77 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_3]
  rw [show 77 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_4]
  exact hPK_z6_5
private def cML_v6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 315, 333, 351, 369, 386, 402, 417, 431, 444, 456, 467, 477, 486, 494, 501, 507, 512, 516, 519, 521]
private def rIL_v6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352, 377, 403, 429, 456, 483, 511]
private theorem hMF_v6 : cFastB 45 45 17 192 45 45 = 522 := by decide +kernel
private theorem hsB_v6 : Nat.sqrt 522 = 22 := by decide +kernel
private theorem hML_v6 : buildCMid 45 45 17 192 (nmin (147 + 1) 45) 0 = cML_v6 := by decide +kernel
private theorem hRL_v6 : buildRInf 13 522 200 1 = rIL_v6 := by decide +kernel
private theorem hTS_v6 : triStatsFast 147 45 45 17 = (65511, 5526762, 1858641) := by decide +kernel
private theorem hTR_v6_0 : triRankChunk 108 45 45 17 80 68 0 = 548541 := by decide +kernel
private theorem hTR_v6_1 : triRankChunk 108 45 45 17 68 0 548541 = 2076108 := by decide +kernel
private theorem hTR_v6 : triRankFastB 108 147 45 45 17 = 2076108 := by
  apply triRankFastB_of_chunk
  rw [show 147 + 1 = 80 + 68 by decide, triRankChunk_add, Nat.zero_add, hTR_v6_0]
  exact hTR_v6_1
private theorem hPK_v6_0 : pluckerChunk 147 45 45 17 192 13 22 cML_v6 rIL_v6 522 40 197 0 0 = (691376, 11787837) := by decide +kernel
private theorem hPK_v6_1 : pluckerChunk 147 45 45 17 192 13 22 cML_v6 rIL_v6 522 40 157 691376 11787837 = (2586772, 73713634) := by decide +kernel
private theorem hPK_v6_2 : pluckerChunk 147 45 45 17 192 13 22 cML_v6 rIL_v6 522 40 117 2586772 73713634 = (3683052, 151439374) := by decide +kernel
private theorem hPK_v6_3 : pluckerChunk 147 45 45 17 192 13 22 cML_v6 rIL_v6 522 40 77 3683052 151439374 = (3971692, 182062609) := by decide +kernel
private theorem hPK_v6_4 : pluckerChunk 147 45 45 17 192 13 22 cML_v6 rIL_v6 522 40 37 3971692 182062609 = (3971869, 182087756) := by decide +kernel
private theorem hPK_v6_5 : pluckerChunk 147 45 45 17 192 13 22 cML_v6 rIL_v6 522 37 0 3971869 182087756 = (3971869, 182087756) := by decide +kernel
private theorem hPK_v6 : pluckerUGFast 147 45 45 17 192 13 = (3971869, 182087756) := by
  apply pluckerUGFast_of_chunk hMF_v6 hsB_v6 hML_v6 hRL_v6
  rw [show 45 + 192 = 40 + 197 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_0]
  rw [show 197 = 40 + 157 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_1]
  rw [show 157 = 40 + 117 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_2]
  rw [show 117 = 40 + 77 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_3]
  rw [show 77 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_4]
  exact hPK_v6_5

theorem proof10stage6 :
    skewCheck cell10.lo cell10.hi 25000 17 ⟨108, 147, 45, 45, 17, 13, 125⟩ = true := by
  change skewCheck 2601 2750 25000 17 ⟨108, 147, 45, 45, 17, 13, 125⟩ = true
  exact skewCheck_of_vals hTS_v6 hTR_v6 hPK_z6 hPK_v6 (by decide +kernel)

private def cML_z7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 280, 296, 312, 327, 341, 354, 366, 377, 387, 396, 404, 411, 417, 422, 426, 429, 431]
private def rIL_z7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424]
private theorem hMF_z7 : cFastB 41 41 15 176 41 41 = 432 := by decide +kernel
private theorem hsB_z7 : Nat.sqrt 432 = 20 := by decide +kernel
private theorem hML_z7 : buildCMid 41 41 15 176 (nmin (135 + 1) 41) 0 = cML_z7 := by decide +kernel
private theorem hRL_z7 : buildRInf 15 432 200 1 = rIL_z7 := by decide +kernel
private theorem hPK_z7_0 : pluckerChunk 135 41 41 15 176 15 20 cML_z7 rIL_z7 432 40 177 0 0 = (602171, 11523947) := by decide +kernel
private theorem hPK_z7_1 : pluckerChunk 135 41 41 15 176 15 20 cML_z7 rIL_z7 432 40 137 602171 11523947 = (1918249, 61344726) := by decide +kernel
private theorem hPK_z7_2 : pluckerChunk 135 41 41 15 176 15 20 cML_z7 rIL_z7 432 40 97 1918249 61344726 = (2545209, 109105505) := by decide +kernel
private theorem hPK_z7_3 : pluckerChunk 135 41 41 15 176 15 20 cML_z7 rIL_z7 432 40 57 2545209 109105505 = (2610143, 116130482) := by decide +kernel
private theorem hPK_z7_4 : pluckerChunk 135 41 41 15 176 15 20 cML_z7 rIL_z7 432 40 17 2610143 116130482 = (2610143, 116130482) := by decide +kernel
private theorem hPK_z7_5 : pluckerChunk 135 41 41 15 176 15 20 cML_z7 rIL_z7 432 17 0 2610143 116130482 = (2610143, 116130482) := by decide +kernel
private theorem hPK_z7 : pluckerUGFast 135 41 41 15 176 15 = (2610143, 116130482) := by
  apply pluckerUGFast_of_chunk hMF_z7 hsB_z7 hML_z7 hRL_z7
  rw [show 41 + 176 = 40 + 177 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_0]
  rw [show 177 = 40 + 137 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_1]
  rw [show 137 = 40 + 97 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_2]
  rw [show 97 = 40 + 57 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_3]
  rw [show 57 = 40 + 17 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_4]
  exact hPK_z7_5
private def cML_v7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 280, 296, 312, 327, 341, 354, 366, 377, 387, 396, 404, 411, 417, 422, 426, 429, 431]
private def rIL_v7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416]
private theorem hMF_v7 : cFastB 41 41 15 176 41 41 = 432 := by decide +kernel
private theorem hsB_v7 : Nat.sqrt 432 = 20 := by decide +kernel
private theorem hML_v7 : buildCMid 41 41 15 176 (nmin (135 + 1) 41) 0 = cML_v7 := by decide +kernel
private theorem hRL_v7 : buildRInf 12 432 200 1 = rIL_v7 := by decide +kernel
private theorem hTS_v7 : triStatsFast 135 41 41 15 = (49896, 3861720, 1283160) := by decide +kernel
private theorem hTR_v7_0 : triRankChunk 99 41 41 15 80 56 0 = 492347 := by decide +kernel
private theorem hTR_v7_1 : triRankChunk 99 41 41 15 56 0 492347 = 1449371 := by decide +kernel
private theorem hTR_v7 : triRankFastB 99 135 41 41 15 = 1449371 := by
  apply triRankFastB_of_chunk
  rw [show 135 + 1 = 80 + 56 by decide, triRankChunk_add, Nat.zero_add, hTR_v7_0]
  exact hTR_v7_1
private theorem hPK_v7_0 : pluckerChunk 135 41 41 15 176 12 20 cML_v7 rIL_v7 432 40 177 0 0 = (619811, 10000961) := by decide +kernel
private theorem hPK_v7_1 : pluckerChunk 135 41 41 15 176 12 20 cML_v7 rIL_v7 432 40 137 619811 10000961 = (1995031, 57434528) := by decide +kernel
private theorem hPK_v7_2 : pluckerChunk 135 41 41 15 176 12 20 cML_v7 rIL_v7 432 40 97 1995031 57434528 = (2682431, 107532568) := by decide +kernel
private theorem hPK_v7_3 : pluckerChunk 135 41 41 15 176 12 20 cML_v7 rIL_v7 432 40 57 2682431 107532568 = (2775776, 117361422) := by decide +kernel
private theorem hPK_v7_4 : pluckerChunk 135 41 41 15 176 12 20 cML_v7 rIL_v7 432 40 17 2775776 117361422 = (2775776, 117361422) := by decide +kernel
private theorem hPK_v7_5 : pluckerChunk 135 41 41 15 176 12 20 cML_v7 rIL_v7 432 17 0 2775776 117361422 = (2775776, 117361422) := by decide +kernel
private theorem hPK_v7 : pluckerUGFast 135 41 41 15 176 12 = (2775776, 117361422) := by
  apply pluckerUGFast_of_chunk hMF_v7 hsB_v7 hML_v7 hRL_v7
  rw [show 41 + 176 = 40 + 177 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_0]
  rw [show 177 = 40 + 137 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_1]
  rw [show 137 = 40 + 97 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_2]
  rw [show 97 = 40 + 57 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_3]
  rw [show 57 = 40 + 17 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_4]
  exact hPK_v7_5

theorem proof10stage7 :
    skewCheck cell10.lo cell10.hi 25000 15 ⟨99, 135, 41, 41, 15, 12, 129⟩ = true := by
  change skewCheck 2601 2750 25000 15 ⟨99, 135, 41, 41, 15, 12, 129⟩ = true
  exact skewCheck_of_vals hTS_v7 hTR_v7 hPK_z7 hPK_v7 (by decide +kernel)

private def cML_z8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 272, 288, 303, 317, 330, 342, 353, 363, 372, 380, 387, 393, 398, 402, 405, 407]
private def rIL_z8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404]
private theorem hMF_z8 : cFastB 39 39 16 166 39 39 = 408 := by decide +kernel
private theorem hsB_z8 : Nat.sqrt 408 = 20 := by decide +kernel
private theorem hML_z8 : buildCMid 39 39 16 166 (nmin (127 + 1) 39) 0 = cML_z8 := by decide +kernel
private theorem hRL_z8 : buildRInf 16 408 200 1 = rIL_z8 := by decide +kernel
private theorem hPK_z8_0 : pluckerChunk 127 39 39 16 166 16 20 cML_z8 rIL_z8 408 40 165 0 0 = (552768, 11107490) := by decide +kernel
private theorem hPK_z8_1 : pluckerChunk 127 39 39 16 166 16 20 cML_z8 rIL_z8 408 40 125 552768 11107490 = (1641138, 54761579) := by decide +kernel
private theorem hPK_z8_2 : pluckerChunk 127 39 39 16 166 16 20 cML_z8 rIL_z8 408 40 85 1641138 54761579 = (2077148, 88582292) := by decide +kernel
private theorem hPK_z8_3 : pluckerChunk 127 39 39 16 166 16 20 cML_z8 rIL_z8 408 40 45 2077148 88582292 = (2092398, 90245327) := by decide +kernel
private theorem hPK_z8_4 : pluckerChunk 127 39 39 16 166 16 20 cML_z8 rIL_z8 408 40 5 2092398 90245327 = (2092398, 90245327) := by decide +kernel
private theorem hPK_z8_5 : pluckerChunk 127 39 39 16 166 16 20 cML_z8 rIL_z8 408 5 0 2092398 90245327 = (2092398, 90245327) := by decide +kernel
private theorem hPK_z8 : pluckerUGFast 127 39 39 16 166 16 = (2092398, 90245327) := by
  apply pluckerUGFast_of_chunk hMF_z8 hsB_z8 hML_z8 hRL_z8
  rw [show 39 + 166 = 40 + 165 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_0]
  rw [show 165 = 40 + 125 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_1]
  rw [show 125 = 40 + 85 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_2]
  rw [show 85 = 40 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_3]
  rw [show 45 = 40 + 5 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_4]
  exact hPK_z8_5
private def cML_v8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 272, 288, 303, 317, 330, 342, 353, 363, 372, 380, 387, 393, 398, 402, 405, 407]
private def rIL_v8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308, 331, 354, 378, 402]
private theorem hMF_v8 : cFastB 39 39 16 166 39 39 = 408 := by decide +kernel
private theorem hsB_v8 : Nat.sqrt 408 = 20 := by decide +kernel
private theorem hML_v8 : buildCMid 39 39 16 166 (nmin (127 + 1) 39) 0 = cML_v8 := by decide +kernel
private theorem hRL_v8 : buildRInf 11 408 200 1 = rIL_v8 := by decide +kernel
private theorem hTS_v8 : triStatsFast 127 39 39 16 = (44268, 3227960, 1099492) := by decide +kernel
private theorem hTR_v8_0 : triRankChunk 93 39 39 16 80 48 0 = 493591 := by decide +kernel
private theorem hTR_v8_1 : triRankChunk 93 39 39 16 48 0 493591 = 1203035 := by decide +kernel
private theorem hTR_v8 : triRankFastB 93 127 39 39 16 = 1203035 := by
  apply triRankFastB_of_chunk
  rw [show 127 + 1 = 80 + 48 by decide, triRankChunk_add, Nat.zero_add, hTR_v8_0]
  exact hTR_v8_1
private theorem hPK_v8_0 : pluckerChunk 127 39 39 16 166 11 20 cML_v8 rIL_v8 408 40 165 0 0 = (582348, 8788050) := by decide +kernel
private theorem hPK_v8_1 : pluckerChunk 127 39 39 16 166 11 20 cML_v8 rIL_v8 408 40 125 582348 8788050 = (1763803, 49574488) := by decide +kernel
private theorem hPK_v8_2 : pluckerChunk 127 39 39 16 166 11 20 cML_v8 rIL_v8 408 40 85 1763803 49574488 = (2293659, 87942052) := by decide +kernel
private theorem hPK_v8_3 : pluckerChunk 127 39 39 16 166 11 20 cML_v8 rIL_v8 408 40 45 2293659 87942052 = (2333540, 92078634) := by decide +kernel
private theorem hPK_v8_4 : pluckerChunk 127 39 39 16 166 11 20 cML_v8 rIL_v8 408 40 5 2333540 92078634 = (2333540, 92078634) := by decide +kernel
private theorem hPK_v8_5 : pluckerChunk 127 39 39 16 166 11 20 cML_v8 rIL_v8 408 5 0 2333540 92078634 = (2333540, 92078634) := by decide +kernel
private theorem hPK_v8 : pluckerUGFast 127 39 39 16 166 11 = (2333540, 92078634) := by
  apply pluckerUGFast_of_chunk hMF_v8 hsB_v8 hML_v8 hRL_v8
  rw [show 39 + 166 = 40 + 165 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_0]
  rw [show 165 = 40 + 125 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_1]
  rw [show 125 = 40 + 85 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_2]
  rw [show 85 = 40 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_3]
  rw [show 45 = 40 + 5 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_4]
  exact hPK_v8_5

theorem proof10stage8 :
    skewCheck cell10.lo cell10.hi 25000 16 ⟨93, 127, 39, 39, 16, 11, 131⟩ = true := by
  change skewCheck 2601 2750 25000 16 ⟨93, 127, 39, 39, 16, 11, 131⟩ = true
  exact skewCheck_of_vals hTS_v8 hTR_v8 hPK_z8 hPK_v8 (by decide +kernel)


end Koala7039
