import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks
def cell13 : WindowCert :=
  { lo := 2601, hi := 2750
    ones := ![
    ⟨220, 299, 97, 97, 45, 4, 75302⟩,
    ⟨220, 299, 97, 97, 45, 4, 75302⟩,
    ⟨220, 299, 97, 97, 45, 4, 75302⟩,
    ⟨220, 299, 97, 97, 45, 4, 75302⟩,
    ⟨220, 299, 97, 97, 45, 4, 75302⟩,
    ⟨220, 299, 97, 97, 45, 4, 75302⟩,
    ⟨266, 362, 117, 117, 54, 7, 120690⟩,
    ⟨280, 381, 124, 124, 57, 8, 186250⟩,
    ⟨296, 402, 130, 130, 60, 9, 238498⟩,
    ⟨286, 389, 126, 126, 58, 5, 2382⟩]
    h0 := ⟨65, 88, 30, 29, 13, 1, 68⟩
    h1 := ⟨65, 88, 30, 29, 13, 1, 68⟩
    mI := 0
    skI := ⟨65, 187, 59, 59, 27, 168, 2⟩
    mT := 0
    skT := ⟨65, 187, 59, 59, 27, 168, 2⟩
    mU := 0
    skU := ⟨65, 187, 59, 59, 27, 168, 2⟩
  }

private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1127, 1173, 1219, 1265, 1311, 1357, 1403, 1448, 1492, 1535, 1577, 1618, 1658, 1697, 1735, 1772, 1808, 1843, 1877, 1910, 1942, 1973, 2003, 2032, 2060, 2087, 2113, 2138, 2162, 2185, 2207, 2228, 2248, 2267, 2285, 2302, 2318, 2333, 2347, 2360, 2372, 2383, 2393, 2402, 2410, 2417, 2423, 2428, 2432, 2435, 2437]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266, 1302, 1339, 1376, 1414, 1452, 1491, 1530, 1570, 1610, 1651, 1692, 1734, 1776, 1819, 1862, 1906, 1950, 1995, 2040, 2086, 2132, 2179, 2226, 2274, 2322, 2371, 2420]
private theorem hMF_o4 : cFastB 97 97 45 396 97 97 = 2438 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 2438 = 49 := by decide +kernel
private theorem hML_o4 : buildCMid 97 97 45 396 (nmin (299 + 1) 97) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 2438 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 299 97 97 45 = (613157, 106035934, 38455885) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 220 97 97 45 80 220 0 = 1264875 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 220 97 97 45 80 140 1264875 = 10382379 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 220 97 97 45 80 60 10382379 = 32506306 := by decide +kernel
private theorem hTR_o4_3 : triRankChunk 220 97 97 45 60 0 32506306 = 39047541 := by decide +kernel
private theorem hTR_o4 : triRankFastB 220 299 97 97 45 = 39047541 := by
  apply triRankFastB_of_chunk
  rw [show 299 + 1 = 80 + 220 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 220 = 80 + 140 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  rw [show 140 = 80 + 60 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_2]
  exact hTR_o4_3
private theorem hPK_o4_0 : pluckerChunk 299 97 97 45 396 4 49 cML_o4 rIL_o4 2438 40 453 0 0 = (1650901, 13201893) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 299 97 97 45 396 4 49 cML_o4 rIL_o4 2438 40 413 1650901 13201893 = (11687091, 133224753) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 299 97 97 45 396 4 49 cML_o4 rIL_o4 2438 40 373 11687091 133224753 = (32936505, 532436217) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 299 97 97 45 396 4 49 cML_o4 rIL_o4 2438 40 333 32936505 532436217 = (53362745, 1383400015) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 299 97 97 45 396 4 49 cML_o4 rIL_o4 2438 40 293 53362745 1383400015 = (70222405, 2691327928) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 299 97 97 45 396 4 49 cML_o4 rIL_o4 2438 40 253 70222405 2691327928 = (83189365, 4210377188) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 299 97 97 45 396 4 49 cML_o4 rIL_o4 2438 40 213 83189365 4210377188 = (92255525, 5629700048) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 299 97 97 45 396 4 49 cML_o4 rIL_o4 2438 40 173 92255525 5629700048 = (97437984, 6640953111) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 299 97 97 45 396 4 49 cML_o4 rIL_o4 2438 40 133 97437984 6640953111 = (99243264, 7060195888) := by decide +kernel
private theorem hPK_o4_9 : pluckerChunk 299 97 97 45 396 4 49 cML_o4 rIL_o4 2438 40 93 99243264 7060195888 = (99369650, 7093966544) := by decide +kernel
private theorem hPK_o4_10 : pluckerChunk 299 97 97 45 396 4 49 cML_o4 rIL_o4 2438 40 53 99369650 7093966544 = (99369650, 7093966544) := by decide +kernel
private theorem hPK_o4_11 : pluckerChunk 299 97 97 45 396 4 49 cML_o4 rIL_o4 2438 40 13 99369650 7093966544 = (99369650, 7093966544) := by decide +kernel
private theorem hPK_o4_12 : pluckerChunk 299 97 97 45 396 4 49 cML_o4 rIL_o4 2438 13 0 99369650 7093966544 = (99369650, 7093966544) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 299 97 97 45 396 4 = (99369650, 7093966544) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 97 + 396 = 40 + 453 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 453 = 40 + 413 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 413 = 40 + 373 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 373 = 40 + 333 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 333 = 40 + 293 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 293 = 40 + 253 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 253 = 40 + 213 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 213 = 40 + 173 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  rw [show 173 = 40 + 133 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_8]
  rw [show 133 = 40 + 93 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_9]
  rw [show 93 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_10]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_11]
  exact hPK_o4_12
private theorem row_o4_ok : rowCheck cell13.lo cell13.hi 1 (cell13.ones 4) = true := by
  change rowCheck 2601 2750 1 ⟨220, 299, 97, 97, 45, 4, 75302⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1595, 1650, 1705, 1760, 1815, 1870, 1925, 1980, 2035, 2089, 2142, 2194, 2245, 2295, 2344, 2392, 2439, 2485, 2530, 2574, 2617, 2659, 2700, 2740, 2779, 2817, 2854, 2890, 2925, 2959, 2992, 3024, 3055, 3085, 3114, 3142, 3169, 3195, 3220, 3244, 3267, 3289, 3310, 3330, 3349, 3367, 3384, 3400, 3415, 3429, 3442, 3454, 3465, 3475, 3484, 3492, 3499, 3505, 3510, 3514, 3517, 3519]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852, 1896, 1941, 1986, 2032, 2078, 2125, 2172, 2220, 2268, 2317, 2366, 2416, 2466, 2517, 2568, 2620, 2672, 2725, 2778, 2832, 2886, 2941, 2996, 3052, 3108, 3165, 3222, 3280, 3338, 3397, 3456, 3516]
private theorem hMF_o6 : cFastB 117 117 54 479 117 117 = 3520 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 3520 = 59 := by decide +kernel
private theorem hML_o6 : buildCMid 117 117 54 479 (nmin (362 + 1) 117) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 7 3520 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 362 117 117 54 = (1071840, 224310240, 81113340) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 266 117 117 54 50 313 0 = 378776 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 266 117 117 54 50 263 378776 = 2885987 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 266 117 117 54 50 213 2885987 = 9966731 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 266 117 117 54 50 163 9966731 = 24037086 := by decide +kernel
private theorem hTR_o6_4 : triRankChunk 266 117 117 54 50 113 24037086 = 46650821 := by decide +kernel
private theorem hTR_o6_5 : triRankChunk 266 117 117 54 50 63 46650821 = 72809996 := by decide +kernel
private theorem hTR_o6_6 : triRankChunk 266 117 117 54 50 13 72809996 = 82256131 := by decide +kernel
private theorem hTR_o6_7 : triRankChunk 266 117 117 54 13 0 82256131 = 82373066 := by decide +kernel
private theorem hTR_o6 : triRankFastB 266 362 117 117 54 = 82373066 := by
  apply triRankFastB_of_chunk
  rw [show 362 + 1 = 50 + 313 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 313 = 50 + 263 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 263 = 50 + 213 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  rw [show 213 = 50 + 163 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_3]
  rw [show 163 = 50 + 113 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_4]
  rw [show 113 = 50 + 63 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_5]
  rw [show 63 = 50 + 13 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_6]
  exact hTR_o6_7
private theorem hPK_o6_0 : pluckerChunk 362 117 117 54 479 7 59 cML_o6 rIL_o6 3520 28 568 0 0 = (732210, 7313606) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 362 117 117 54 479 7 59 cML_o6 rIL_o6 3520 28 540 732210 7313606 = (5227337, 64511050) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 362 117 117 54 479 7 59 cML_o6 rIL_o6 3520 28 512 5227337 64511050 = (16522989, 243254881) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 362 117 117 54 479 7 59 cML_o6 rIL_o6 3520 28 484 16522989 243254881 = (37092416, 635393986) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 362 117 117 54 479 7 59 cML_o6 rIL_o6 3520 28 456 37092416 635393986 = (64388971, 1341762984) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 362 117 117 54 479 7 59 cML_o6 rIL_o6 3520 28 428 64388971 1341762984 = (90182415, 2447097977) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 362 117 117 54 479 7 59 cML_o6 rIL_o6 3520 28 400 90182415 2447097977 = (113685734, 3991119609) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 362 117 117 54 479 7 59 cML_o6 rIL_o6 3520 28 372 113685734 3991119609 = (134542574, 5916537240) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 362 117 117 54 479 7 59 cML_o6 rIL_o6 3520 28 344 134542574 5916537240 = (152644070, 8091838760) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 362 117 117 54 479 7 59 cML_o6 rIL_o6 3520 28 316 152644070 8091838760 = (167985886, 10363230456) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 362 117 117 54 479 7 59 cML_o6 rIL_o6 3520 28 288 167985886 10363230456 = (180568022, 12576170248) := by decide +kernel
private theorem hPK_o6_11 : pluckerChunk 362 117 117 54 479 7 59 cML_o6 rIL_o6 3520 28 260 180568022 12576170248 = (190390478, 14576116056) := by decide +kernel
private theorem hPK_o6_12 : pluckerChunk 362 117 117 54 479 7 59 cML_o6 rIL_o6 3520 28 232 190390478 14576116056 = (197453664, 16208627070) := by decide +kernel
private theorem hPK_o6_13 : pluckerChunk 362 117 117 54 479 7 59 cML_o6 rIL_o6 3520 28 204 197453664 16208627070 = (201842020, 17342189348) := by decide +kernel
private theorem hPK_o6_14 : pluckerChunk 362 117 117 54 479 7 59 cML_o6 rIL_o6 3520 28 176 201842020 17342189348 = (203960304, 17947059053) := by decide +kernel
private theorem hPK_o6_15 : pluckerChunk 362 117 117 54 479 7 59 cML_o6 rIL_o6 3520 28 148 203960304 17947059053 = (204532932, 18126725201) := by decide +kernel
private theorem hPK_o6_16 : pluckerChunk 362 117 117 54 479 7 59 cML_o6 rIL_o6 3520 28 120 204532932 18126725201 = (204549984, 18132572464) := by decide +kernel
private theorem hPK_o6_17 : pluckerChunk 362 117 117 54 479 7 59 cML_o6 rIL_o6 3520 28 92 204549984 18132572464 = (204549984, 18132572464) := by decide +kernel
private theorem hPK_o6_18 : pluckerChunk 362 117 117 54 479 7 59 cML_o6 rIL_o6 3520 28 64 204549984 18132572464 = (204549984, 18132572464) := by decide +kernel
private theorem hPK_o6_19 : pluckerChunk 362 117 117 54 479 7 59 cML_o6 rIL_o6 3520 28 36 204549984 18132572464 = (204549984, 18132572464) := by decide +kernel
private theorem hPK_o6_20 : pluckerChunk 362 117 117 54 479 7 59 cML_o6 rIL_o6 3520 28 8 204549984 18132572464 = (204549984, 18132572464) := by decide +kernel
private theorem hPK_o6_21 : pluckerChunk 362 117 117 54 479 7 59 cML_o6 rIL_o6 3520 8 0 204549984 18132572464 = (204549984, 18132572464) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 362 117 117 54 479 7 = (204549984, 18132572464) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 117 + 479 = 28 + 568 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 568 = 28 + 540 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 540 = 28 + 512 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 512 = 28 + 484 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 484 = 28 + 456 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 456 = 28 + 428 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 428 = 28 + 400 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 400 = 28 + 372 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 372 = 28 + 344 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 344 = 28 + 316 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  rw [show 316 = 28 + 288 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_10]
  rw [show 288 = 28 + 260 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_11]
  rw [show 260 = 28 + 232 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_12]
  rw [show 232 = 28 + 204 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_13]
  rw [show 204 = 28 + 176 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_14]
  rw [show 176 = 28 + 148 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_15]
  rw [show 148 = 28 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_16]
  rw [show 120 = 28 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_17]
  rw [show 92 = 28 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_18]
  rw [show 64 = 28 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_19]
  rw [show 36 = 28 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_20]
  exact hPK_o6_21
private theorem row_o6_ok : rowCheck cell13.lo cell13.hi 1 (cell13.ones 6) = true := by
  change rowCheck 2601 2750 1 ⟨266, 362, 117, 117, 54, 7, 120690⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1769, 1827, 1885, 1943, 2001, 2059, 2117, 2175, 2233, 2291, 2348, 2404, 2459, 2513, 2566, 2618, 2669, 2719, 2768, 2816, 2863, 2909, 2954, 2998, 3041, 3083, 3124, 3164, 3203, 3241, 3278, 3314, 3349, 3383, 3416, 3448, 3479, 3509, 3538, 3566, 3593, 3619, 3644, 3668, 3691, 3713, 3734, 3754, 3773, 3791, 3808, 3824, 3839, 3853, 3866, 3878, 3889, 3899, 3908, 3916, 3923, 3929, 3934, 3938, 3941, 3943]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101, 2148, 2196, 2244, 2293, 2342, 2392, 2442, 2493, 2544, 2596, 2648, 2701, 2754, 2808, 2862, 2917, 2972, 3028, 3084, 3141, 3198, 3256, 3314, 3373, 3432, 3492, 3552, 3613, 3674, 3736, 3798, 3861, 3924]
private theorem hMF_o7 : cFastB 124 124 57 505 124 124 = 3944 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 3944 = 62 := by decide +kernel
private theorem hML_o7 : buildCMid 124 124 57 505 (nmin (381 + 1) 124) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 8 3944 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 381 124 124 57 = (1262080, 278238354, 101190628) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 280 124 124 57 50 332 0 = 421644 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 280 124 124 57 50 282 421644 = 3110944 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 280 124 124 57 50 232 3110944 = 10651494 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 280 124 124 57 50 182 10651494 = 25636834 := by decide +kernel
private theorem hTR_o7_4 : triRankChunk 280 124 124 57 50 132 25636834 = 49998909 := by decide +kernel
private theorem hTR_o7_5 : triRankChunk 280 124 124 57 50 82 49998909 = 81726548 := by decide +kernel
private theorem hTR_o7_6 : triRankChunk 280 124 124 57 50 32 81726548 = 100435563 := by decide +kernel
private theorem hTR_o7_7 : triRankChunk 280 124 124 57 32 0 100435563 = 101971955 := by decide +kernel
private theorem hTR_o7 : triRankFastB 280 381 124 124 57 = 101971955 := by
  apply triRankFastB_of_chunk
  rw [show 381 + 1 = 50 + 332 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 332 = 50 + 282 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 282 = 50 + 232 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  rw [show 232 = 50 + 182 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_3]
  rw [show 182 = 50 + 132 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_4]
  rw [show 132 = 50 + 82 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_5]
  rw [show 82 = 50 + 32 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_6]
  exact hTR_o7_7
private theorem hPK_o7_0 : pluckerChunk 381 124 124 57 505 8 62 cML_o7 rIL_o7 3944 28 601 0 0 = (770640, 8467736) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 381 124 124 57 505 8 62 cML_o7 rIL_o7 3944 28 573 770640 8467736 = (5512349, 73529673) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 381 124 124 57 505 8 62 cML_o7 rIL_o7 3944 28 545 5512349 73529673 = (17460303, 274430032) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 381 124 124 57 505 8 62 cML_o7 rIL_o7 3944 28 517 17460303 274430032 = (39286243, 711880521) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 381 124 124 57 505 8 62 cML_o7 rIL_o7 3944 28 489 39286243 711880521 = (70709208, 1499419900) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 381 124 124 57 505 8 62 cML_o7 rIL_o7 3944 28 461 70709208 1499419900 = (101657436, 2736115356) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 381 124 124 57 505 8 62 cML_o7 rIL_o7 3944 28 433 101657436 2736115356 = (130205628, 4485758351) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 381 124 124 57 505 8 62 cML_o7 rIL_o7 3944 28 405 130205628 4485758351 = (155890716, 6718424978) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 381 124 124 57 505 8 62 cML_o7 rIL_o7 3944 28 377 155890716 6718424978 = (178508779, 9309960767) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 381 124 124 57 505 8 62 cML_o7 rIL_o7 3944 28 349 178508779 9309960767 = (198034747, 12092058575) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 381 124 124 57 505 8 62 cML_o7 rIL_o7 3944 28 321 198034747 12092058575 = (214468619, 14891561183) := by decide +kernel
private theorem hPK_o7_11 : pluckerChunk 381 124 124 57 505 8 62 cML_o7 rIL_o7 3944 28 293 214468619 14891561183 = (227810395, 17535311215) := by decide +kernel
private theorem hPK_o7_12 : pluckerChunk 381 124 124 57 505 8 62 cML_o7 rIL_o7 3944 28 265 227810395 17535311215 = (238060075, 19850151295) := by decide +kernel
private theorem hPK_o7_13 : pluckerChunk 381 124 124 57 505 8 62 cML_o7 rIL_o7 3944 28 237 238060075 19850151295 = (245225309, 21664979895) := by decide +kernel
private theorem hPK_o7_14 : pluckerChunk 381 124 124 57 505 8 62 cML_o7 rIL_o7 3944 28 209 245225309 21664979895 = (249496737, 22863021557) := by decide +kernel
private theorem hPK_o7_15 : pluckerChunk 381 124 124 57 505 8 62 cML_o7 rIL_o7 3944 28 181 249496737 22863021557 = (251419693, 23455373205) := by decide +kernel
private theorem hPK_o7_16 : pluckerChunk 381 124 124 57 505 8 62 cML_o7 rIL_o7 3944 28 153 251419693 23455373205 = (251850305, 23600393016) := by decide +kernel
private theorem hPK_o7_17 : pluckerChunk 381 124 124 57 505 8 62 cML_o7 rIL_o7 3944 28 125 251850305 23600393016 = (251854369, 23601888213) := by decide +kernel
private theorem hPK_o7_18 : pluckerChunk 381 124 124 57 505 8 62 cML_o7 rIL_o7 3944 28 97 251854369 23601888213 = (251854369, 23601888213) := by decide +kernel
private theorem hPK_o7_19 : pluckerChunk 381 124 124 57 505 8 62 cML_o7 rIL_o7 3944 28 69 251854369 23601888213 = (251854369, 23601888213) := by decide +kernel
private theorem hPK_o7_20 : pluckerChunk 381 124 124 57 505 8 62 cML_o7 rIL_o7 3944 28 41 251854369 23601888213 = (251854369, 23601888213) := by decide +kernel
private theorem hPK_o7_21 : pluckerChunk 381 124 124 57 505 8 62 cML_o7 rIL_o7 3944 28 13 251854369 23601888213 = (251854369, 23601888213) := by decide +kernel
private theorem hPK_o7_22 : pluckerChunk 381 124 124 57 505 8 62 cML_o7 rIL_o7 3944 13 0 251854369 23601888213 = (251854369, 23601888213) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 381 124 124 57 505 8 = (251854369, 23601888213) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 124 + 505 = 28 + 601 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 601 = 28 + 573 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 573 = 28 + 545 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 545 = 28 + 517 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 517 = 28 + 489 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 489 = 28 + 461 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 461 = 28 + 433 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 433 = 28 + 405 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 405 = 28 + 377 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 377 = 28 + 349 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  rw [show 349 = 28 + 321 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_10]
  rw [show 321 = 28 + 293 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_11]
  rw [show 293 = 28 + 265 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_12]
  rw [show 265 = 28 + 237 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_13]
  rw [show 237 = 28 + 209 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_14]
  rw [show 209 = 28 + 181 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_15]
  rw [show 181 = 28 + 153 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_16]
  rw [show 153 = 28 + 125 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_17]
  rw [show 125 = 28 + 97 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_18]
  rw [show 97 = 28 + 69 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_19]
  rw [show 69 = 28 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_20]
  rw [show 41 = 28 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_21]
  exact hPK_o7_22
private theorem row_o7_ok : rowCheck cell13.lo cell13.hi 1 (cell13.ones 7) = true := by
  change rowCheck 2601 2750 1 ⟨280, 381, 124, 124, 57, 8, 186250⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1952, 2013, 2074, 2135, 2196, 2257, 2318, 2379, 2440, 2501, 2561, 2620, 2678, 2735, 2791, 2846, 2900, 2953, 3005, 3056, 3106, 3155, 3203, 3250, 3296, 3341, 3385, 3428, 3470, 3511, 3551, 3590, 3628, 3665, 3701, 3736, 3770, 3803, 3835, 3866, 3896, 3925, 3953, 3980, 4006, 4031, 4055, 4078, 4100, 4121, 4141, 4160, 4178, 4195, 4211, 4226, 4240, 4253, 4265, 4276, 4286, 4295, 4303, 4310, 4316, 4321, 4325, 4328, 4330]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306, 327, 349, 371, 394, 417, 441, 465, 490, 515, 541, 567, 594, 621, 649, 677, 706, 735, 765, 795, 826, 857, 889, 921, 954, 987, 1021, 1055, 1090, 1125, 1161, 1197, 1234, 1271, 1309, 1347, 1386, 1425, 1465, 1505, 1546, 1587, 1629, 1671, 1714, 1757, 1801, 1845, 1890, 1935, 1981, 2027, 2074, 2121, 2169, 2217, 2266, 2315, 2365, 2415, 2466, 2517, 2569, 2621, 2674, 2727, 2781, 2835, 2890, 2945, 3001, 3057, 3114, 3171, 3229, 3287, 3346, 3405, 3465, 3525, 3586, 3647, 3709, 3771, 3834, 3897, 3961, 4025, 4090, 4155, 4221, 4287]
private theorem hMF_o8 : cFastB 130 130 60 532 130 130 = 4331 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 4331 = 65 := by decide +kernel
private theorem hML_o8 : buildCMid 130 130 60 532 (nmin (402 + 1) 130) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 9 4331 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 402 130 130 60 = (1463878, 340234698, 123123620) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 296 130 130 60 50 353 0 = 444513 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 296 130 130 60 50 303 444513 = 3244586 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 296 130 130 60 50 253 3244586 = 11100911 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 296 130 130 60 50 203 11100911 = 26749576 := by decide +kernel
private theorem hTR_o8_4 : triRankChunk 296 130 130 60 50 153 26749576 = 52441132 := by decide +kernel
private theorem hTR_o8_5 : triRankChunk 296 130 130 60 50 103 52441132 = 88248336 := by decide +kernel
private theorem hTR_o8_6 : triRankChunk 296 130 130 60 50 53 88248336 = 118741052 := by decide +kernel
private theorem hTR_o8_7 : triRankChunk 296 130 130 60 50 3 118741052 = 125480502 := by decide +kernel
private theorem hTR_o8_8 : triRankChunk 296 130 130 60 3 0 125480502 = 125483447 := by decide +kernel
private theorem hTR_o8 : triRankFastB 296 402 130 130 60 = 125483447 := by
  apply triRankFastB_of_chunk
  rw [show 402 + 1 = 50 + 353 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 353 = 50 + 303 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 303 = 50 + 253 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  rw [show 253 = 50 + 203 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_3]
  rw [show 203 = 50 + 153 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_4]
  rw [show 153 = 50 + 103 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_5]
  rw [show 103 = 50 + 53 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_6]
  rw [show 53 = 50 + 3 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_7]
  exact hTR_o8_8
private theorem hPK_o8_0 : pluckerChunk 402 130 130 60 532 9 65 cML_o8 rIL_o8 4331 28 634 0 0 = (813340, 9749876) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 402 130 130 60 532 9 65 cML_o8 rIL_o8 4331 28 606 813340 9749876 = (5829029, 83571242) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 402 130 130 60 532 9 65 cML_o8 rIL_o8 4331 28 578 5829029 83571242 = (18501763, 309211975) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 402 130 130 60 532 9 65 cML_o8 rIL_o8 4331 28 550 18501763 309211975 = (41722803, 797372864) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 402 130 130 60 532 9 65 cML_o8 rIL_o8 4331 28 522 41722803 797372864 = (76791861, 1674668760) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 402 130 130 60 532 9 65 cML_o8 rIL_o8 4331 28 494 76791861 1674668760 = (113219922, 3056205494) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 402 130 130 60 532 9 65 cML_o8 rIL_o8 4331 28 466 113219922 3056205494 = (147158375, 5026754902) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 402 130 130 60 532 9 65 cML_o8 rIL_o8 4331 28 438 147158375 5026754902 = (178061084, 7584721794) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 402 130 130 60 532 9 65 cML_o8 rIL_o8 4331 28 410 178061084 7584721794 = (205635803, 10619724632) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 402 130 130 60 532 9 65 cML_o8 rIL_o8 4331 28 382 205635803 10619724632 = (229815721, 13956070442) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 402 130 130 60 532 9 65 cML_o8 rIL_o8 4331 28 354 229815721 13956070442 = (250600135, 17403737196) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 402 130 130 60 532 9 65 cML_o8 rIL_o8 4331 28 326 250600135 17403737196 = (267989045, 20772576670) := by decide +kernel
private theorem hPK_o8_12 : pluckerChunk 402 130 130 60 532 9 65 cML_o8 rIL_o8 4331 28 298 267989045 20772576670 = (281982451, 23872440640) := by decide +kernel
private theorem hPK_o8_13 : pluckerChunk 402 130 130 60 532 9 65 cML_o8 rIL_o8 4331 28 270 281982451 23872440640 = (292580353, 26513180882) := by decide +kernel
private theorem hPK_o8_14 : pluckerChunk 402 130 130 60 532 9 65 cML_o8 rIL_o8 4331 28 242 292580353 26513180882 = (299812090, 28513198060) := by decide +kernel
private theorem hPK_o8_15 : pluckerChunk 402 130 130 60 532 9 65 cML_o8 rIL_o8 4331 28 214 299812090 28513198060 = (303983194, 29780502054) := by decide +kernel
private theorem hPK_o8_16 : pluckerChunk 402 130 130 60 532 9 65 cML_o8 rIL_o8 4331 28 186 303983194 29780502054 = (305751730, 30367215365) := by decide +kernel
private theorem hPK_o8_17 : pluckerChunk 402 130 130 60 532 9 65 cML_o8 rIL_o8 4331 28 158 305751730 30367215365 = (306083586, 30486962872) := by decide +kernel
private theorem hPK_o8_18 : pluckerChunk 402 130 130 60 532 9 65 cML_o8 rIL_o8 4331 28 130 306083586 30486962872 = (306084114, 30487171205) := by decide +kernel
private theorem hPK_o8_19 : pluckerChunk 402 130 130 60 532 9 65 cML_o8 rIL_o8 4331 28 102 306084114 30487171205 = (306084114, 30487171205) := by decide +kernel
private theorem hPK_o8_20 : pluckerChunk 402 130 130 60 532 9 65 cML_o8 rIL_o8 4331 28 74 306084114 30487171205 = (306084114, 30487171205) := by decide +kernel
private theorem hPK_o8_21 : pluckerChunk 402 130 130 60 532 9 65 cML_o8 rIL_o8 4331 28 46 306084114 30487171205 = (306084114, 30487171205) := by decide +kernel
private theorem hPK_o8_22 : pluckerChunk 402 130 130 60 532 9 65 cML_o8 rIL_o8 4331 28 18 306084114 30487171205 = (306084114, 30487171205) := by decide +kernel
private theorem hPK_o8_23 : pluckerChunk 402 130 130 60 532 9 65 cML_o8 rIL_o8 4331 18 0 306084114 30487171205 = (306084114, 30487171205) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 402 130 130 60 532 9 = (306084114, 30487171205) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 130 + 532 = 28 + 634 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 634 = 28 + 606 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 606 = 28 + 578 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 578 = 28 + 550 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 550 = 28 + 522 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 522 = 28 + 494 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 494 = 28 + 466 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 466 = 28 + 438 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 438 = 28 + 410 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 410 = 28 + 382 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 382 = 28 + 354 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  rw [show 354 = 28 + 326 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_11]
  rw [show 326 = 28 + 298 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_12]
  rw [show 298 = 28 + 270 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_13]
  rw [show 270 = 28 + 242 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_14]
  rw [show 242 = 28 + 214 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_15]
  rw [show 214 = 28 + 186 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_16]
  rw [show 186 = 28 + 158 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_17]
  rw [show 158 = 28 + 130 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_18]
  rw [show 130 = 28 + 102 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_19]
  rw [show 102 = 28 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_20]
  rw [show 74 = 28 + 46 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_21]
  rw [show 46 = 28 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_22]
  exact hPK_o8_23
private theorem row_o8_ok : rowCheck cell13.lo cell13.hi 1 (cell13.ones 8) = true := by
  change rowCheck 2601 2750 1 ⟨296, 402, 130, 130, 60, 9, 238498⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1829, 1888, 1947, 2006, 2065, 2124, 2183, 2242, 2301, 2360, 2418, 2475, 2531, 2586, 2640, 2693, 2745, 2796, 2846, 2895, 2943, 2990, 3036, 3081, 3125, 3168, 3210, 3251, 3291, 3330, 3368, 3405, 3441, 3476, 3510, 3543, 3575, 3606, 3636, 3665, 3693, 3720, 3746, 3771, 3795, 3818, 3840, 3861, 3881, 3900, 3918, 3935, 3951, 3966, 3980, 3993, 4005, 4016, 4026, 4035, 4043, 4050, 4056, 4061, 4065, 4068, 4070]
private def rIL_o9 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437, 1476, 1515, 1555, 1595, 1636, 1677, 1719, 1761, 1804, 1847, 1891, 1935, 1980, 2025, 2071, 2117, 2164, 2211, 2259, 2307, 2356, 2405, 2455, 2505, 2556, 2607, 2659, 2711, 2764, 2817, 2871, 2925, 2980, 3035, 3091, 3147, 3204, 3261, 3319, 3377, 3436, 3495, 3555, 3615, 3676, 3737, 3799, 3861, 3924, 3987, 4051]
private theorem hMF_o9 : cFastB 126 126 58 515 126 126 = 4071 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 4071 = 63 := by decide +kernel
private theorem hML_o9 : buildCMid 126 126 58 515 (nmin (389 + 1) 126) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 5 4071 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 389 126 126 58 = (1331217, 299457332, 108486604) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 286 126 126 58 50 340 0 = 421812 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 286 126 126 58 50 290 421812 = 3124264 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 286 126 126 58 50 240 3124264 = 10728800 := by decide +kernel
private theorem hTR_o9_3 : triRankChunk 286 126 126 58 50 190 10728800 = 25878571 := by decide +kernel
private theorem hTR_o9_4 : triRankChunk 286 126 126 58 50 140 25878571 = 50623481 := by decide +kernel
private theorem hTR_o9_5 : triRankChunk 286 126 126 58 50 90 50623481 = 83952665 := by decide +kernel
private theorem hTR_o9_6 : triRankChunk 286 126 126 58 50 40 83952665 = 107065096 := by decide +kernel
private theorem hTR_o9_7 : triRankChunk 286 126 126 58 40 0 107065096 = 110012586 := by decide +kernel
private theorem hTR_o9 : triRankFastB 286 389 126 126 58 = 110012586 := by
  apply triRankFastB_of_chunk
  rw [show 389 + 1 = 50 + 340 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 340 = 50 + 290 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  rw [show 290 = 50 + 240 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_2]
  rw [show 240 = 50 + 190 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_3]
  rw [show 190 = 50 + 140 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_4]
  rw [show 140 = 50 + 90 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_5]
  rw [show 90 = 50 + 40 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_6]
  exact hTR_o9_7
private theorem hPK_o9_0 : pluckerChunk 389 126 126 58 515 5 63 cML_o9 rIL_o9 4071 28 613 0 0 = (794125, 6343201) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 389 126 126 58 515 5 63 cML_o9 rIL_o9 4071 28 585 794125 6343201 = (5686523, 58787001) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 389 126 126 58 515 5 63 cML_o9 rIL_o9 4071 28 557 5686523 58787001 = (18033106, 229284813) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 389 126 126 58 515 5 63 cML_o9 rIL_o9 4071 28 529 18033106 229284813 = (40626351, 614074715) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 389 126 126 58 515 5 63 cML_o9 rIL_o9 4071 28 501 40626351 614074715 = (73800637, 1326191217) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 389 126 126 58 515 5 63 cML_o9 rIL_o9 4071 28 473 73800637 1326191217 = (107192810, 2472949096) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 389 126 126 58 515 5 63 cML_o9 rIL_o9 4071 28 445 107192810 2472949096 = (138347280, 4141261655) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 389 126 126 58 515 5 63 cML_o9 rIL_o9 4071 28 417 138347280 4141261655 = (166697896, 6346527247) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 389 126 126 58 515 5 63 cML_o9 rIL_o9 4071 28 389 166697896 6346527247 = (191932230, 8994650602) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 389 126 126 58 515 5 63 cML_o9 rIL_o9 4071 28 361 191932230 8994650602 = (213976364, 11922680350) := by decide +kernel
private theorem hPK_o9_10 : pluckerChunk 389 126 126 58 515 5 63 cML_o9 rIL_o9 4071 28 333 213976364 11922680350 = (232828834, 14952140882) := by decide +kernel
private theorem hPK_o9_11 : pluckerChunk 389 126 126 58 515 5 63 cML_o9 rIL_o9 4071 28 305 232828834 14952140882 = (248489640, 17904299014) := by decide +kernel
private theorem hPK_o9_12 : pluckerChunk 389 126 126 58 515 5 63 cML_o9 rIL_o9 4071 28 277 248489640 17904299014 = (260958782, 20600421562) := by decide +kernel
private theorem hPK_o9_13 : pluckerChunk 389 126 126 58 515 5 63 cML_o9 rIL_o9 4071 28 249 260958782 20600421562 = (270236515, 22861841642) := by decide +kernel
private theorem hPK_o9_14 : pluckerChunk 389 126 126 58 515 5 63 cML_o9 rIL_o9 4071 28 221 270236515 22861841642 = (276391090, 24529380796) := by decide +kernel
private theorem hPK_o9_15 : pluckerChunk 389 126 126 58 515 5 63 cML_o9 rIL_o9 4071 28 193 276391090 24529380796 = (279777165, 25538700570) := by decide +kernel
private theorem hPK_o9_16 : pluckerChunk 389 126 126 58 515 5 63 cML_o9 rIL_o9 4071 28 165 279777165 25538700570 = (281064276, 25958369672) := by decide +kernel
private theorem hPK_o9_17 : pluckerChunk 389 126 126 58 515 5 63 cML_o9 rIL_o9 4071 28 137 281064276 25958369672 = (281229090, 26016822036) := by decide +kernel
private theorem hPK_o9_18 : pluckerChunk 389 126 126 58 515 5 63 cML_o9 rIL_o9 4071 28 109 281229090 26016822036 = (281229090, 26016822036) := by decide +kernel
private theorem hPK_o9_19 : pluckerChunk 389 126 126 58 515 5 63 cML_o9 rIL_o9 4071 28 81 281229090 26016822036 = (281229090, 26016822036) := by decide +kernel
private theorem hPK_o9_20 : pluckerChunk 389 126 126 58 515 5 63 cML_o9 rIL_o9 4071 28 53 281229090 26016822036 = (281229090, 26016822036) := by decide +kernel
private theorem hPK_o9_21 : pluckerChunk 389 126 126 58 515 5 63 cML_o9 rIL_o9 4071 28 25 281229090 26016822036 = (281229090, 26016822036) := by decide +kernel
private theorem hPK_o9_22 : pluckerChunk 389 126 126 58 515 5 63 cML_o9 rIL_o9 4071 25 0 281229090 26016822036 = (281229090, 26016822036) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 389 126 126 58 515 5 = (281229090, 26016822036) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 126 + 515 = 28 + 613 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 613 = 28 + 585 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 585 = 28 + 557 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 557 = 28 + 529 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 529 = 28 + 501 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 501 = 28 + 473 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 473 = 28 + 445 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 445 = 28 + 417 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  rw [show 417 = 28 + 389 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_8]
  rw [show 389 = 28 + 361 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_9]
  rw [show 361 = 28 + 333 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_10]
  rw [show 333 = 28 + 305 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_11]
  rw [show 305 = 28 + 277 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_12]
  rw [show 277 = 28 + 249 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_13]
  rw [show 249 = 28 + 221 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_14]
  rw [show 221 = 28 + 193 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_15]
  rw [show 193 = 28 + 165 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_16]
  rw [show 165 = 28 + 137 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_17]
  rw [show 137 = 28 + 109 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_18]
  rw [show 109 = 28 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_19]
  rw [show 81 = 28 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_20]
  rw [show 53 = 28 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_21]
  exact hPK_o9_22
private theorem row_o9_ok : rowCheck cell13.lo cell13.hi 1 (cell13.ones 9) = true := by
  change rowCheck 2601 2750 1 ⟨286, 389, 126, 126, 58, 5, 2382⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 174, 186, 197, 207, 216, 224, 231, 237, 242, 246, 249]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237]
private theorem hMF_h0 : cFastB 30 29 13 118 29 30 = 251 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 251 = 15 := by decide +kernel
private theorem hML_h0 : buildCMid 30 29 13 118 (nmin (88 + 1) 29) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 251 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 88 30 29 13 = (18589, 951452, 354614) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 65 30 29 13 80 9 0 = 342834 := by decide +kernel
private theorem hTR_h0_1 : triRankChunk 65 30 29 13 9 0 342834 = 352569 := by decide +kernel
private theorem hTR_h0 : triRankFastB 65 88 30 29 13 = 352569 := by
  apply triRankFastB_of_chunk
  rw [show 88 + 1 = 80 + 9 by decide, triRankChunk_add, Nat.zero_add, hTR_h0_0]
  exact hTR_h0_1
private theorem hPK_h0_0 : pluckerChunk 88 30 29 13 118 1 15 cML_h0 rIL_h0 251 40 108 0 0 = (359358, 2073931) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 88 30 29 13 118 1 15 cML_h0 rIL_h0 251 40 68 359358 2073931 = (813877, 13851445) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 88 30 29 13 118 1 15 cML_h0 rIL_h0 251 40 28 813877 13851445 = (901993, 18958819) := by decide +kernel
private theorem hPK_h0_3 : pluckerChunk 88 30 29 13 118 1 15 cML_h0 rIL_h0 251 28 0 901993 18958819 = (901993, 18958819) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 88 30 29 13 118 1 = (901993, 18958819) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 30 + 118 = 40 + 108 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 108 = 40 + 68 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  rw [show 68 = 40 + 28 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_2]
  exact hPK_h0_3
private theorem row_h0_ok : rowCheck cell13.lo cell13.hi 2 (cell13.h0) = true := by
  change rowCheck 2601 2750 2 ⟨65, 88, 30, 29, 13, 1, 68⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

theorem window13_ok : windowCheck cell13 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h0_ok

private def cML_z0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 573, 599, 624, 648, 671, 693, 714, 734, 753, 771, 788, 804, 819, 833, 846, 858, 869, 879, 888, 896, 903, 909, 914, 918, 921, 923]
private def rIL_z0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916]
private theorem hMF_z0 : cFastB 59 59 27 246 59 59 = 924 := by decide +kernel
private theorem hsB_z0 : Nat.sqrt 924 = 30 := by decide +kernel
private theorem hML_z0 : buildCMid 59 59 27 246 (nmin (187 + 1) 59) 0 = cML_z0 := by decide +kernel
private theorem hRL_z0 : buildRInf 8 924 200 1 = rIL_z0 := by decide +kernel
private theorem hPK_z0_0 : pluckerChunk 187 59 59 27 246 8 30 cML_z0 rIL_z0 924 40 265 0 0 = (960701, 11541773) := by decide +kernel
private theorem hPK_z0_1 : pluckerChunk 187 59 59 27 246 8 30 cML_z0 rIL_z0 924 40 225 960701 11541773 = (5454308, 98080801) := by decide +kernel
private theorem hPK_z0_2 : pluckerChunk 187 59 59 27 246 8 30 cML_z0 rIL_z0 924 40 185 5454308 98080801 = (9449743, 294863493) := by decide +kernel
private theorem hPK_z0_3 : pluckerChunk 187 59 59 27 246 8 30 cML_z0 rIL_z0 924 40 145 9449743 294863493 = (11970143, 517739533) := by decide +kernel
private theorem hPK_z0_4 : pluckerChunk 187 59 59 27 246 8 30 cML_z0 rIL_z0 924 40 105 11970143 517739533 = (13023297, 650415769) := by decide +kernel
private theorem hPK_z0_5 : pluckerChunk 187 59 59 27 246 8 30 cML_z0 rIL_z0 924 40 65 13023297 650415769 = (13110241, 664191903) := by decide +kernel
private theorem hPK_z0_6 : pluckerChunk 187 59 59 27 246 8 30 cML_z0 rIL_z0 924 40 25 13110241 664191903 = (13110241, 664191903) := by decide +kernel
private theorem hPK_z0_7 : pluckerChunk 187 59 59 27 246 8 30 cML_z0 rIL_z0 924 25 0 13110241 664191903 = (13110241, 664191903) := by decide +kernel
private theorem hPK_z0 : pluckerUGFast 187 59 59 27 246 8 = (13110241, 664191903) := by
  apply pluckerUGFast_of_chunk hMF_z0 hsB_z0 hML_z0 hRL_z0
  rw [show 59 + 246 = 40 + 265 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_0]
  rw [show 265 = 40 + 225 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_1]
  rw [show 225 = 40 + 185 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_2]
  rw [show 185 = 40 + 145 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_3]
  rw [show 145 = 40 + 105 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_4]
  rw [show 105 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_5]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_6]
  exact hPK_z0_7
private def cML_v0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 573, 599, 624, 648, 671, 693, 714, 734, 753, 771, 788, 804, 819, 833, 846, 858, 869, 879, 888, 896, 903, 909, 914, 918, 921, 923]
private def rIL_v0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919]
private theorem hMF_v0 : cFastB 59 59 27 246 59 59 = 924 := by decide +kernel
private theorem hsB_v0 : Nat.sqrt 924 = 30 := by decide +kernel
private theorem hML_v0 : buildCMid 59 59 27 246 (nmin (187 + 1) 59) 0 = cML_v0 := by decide +kernel
private theorem hRL_v0 : buildRInf 44 924 200 1 = rIL_v0 := by decide +kernel
private theorem hTS_v0 : triStatsFast 187 59 59 27 = (146454, 15781612, 5574296) := by decide +kernel
private theorem hTR_v0_0 : triRankChunk 137 59 59 27 80 108 0 = 745757 := by decide +kernel
private theorem hTR_v0_1 : triRankChunk 137 59 59 27 80 28 745757 = 5344082 := by decide +kernel
private theorem hTR_v0_2 : triRankChunk 137 59 59 27 28 0 5344082 = 5818087 := by decide +kernel
private theorem hTR_v0 : triRankFastB 137 187 59 59 27 = 5818087 := by
  apply triRankFastB_of_chunk
  rw [show 187 + 1 = 80 + 108 by decide, triRankChunk_add, Nat.zero_add, hTR_v0_0]
  rw [show 108 = 80 + 28 by decide, triRankChunk_add, Nat.zero_add, hTR_v0_1]
  exact hTR_v0_2
private theorem hPK_v0_0 : pluckerChunk 187 59 59 27 246 44 30 cML_v0 rIL_v0 924 40 265 0 0 = (746501, 35851205) := by decide +kernel
private theorem hPK_v0_1 : pluckerChunk 187 59 59 27 246 44 30 cML_v0 rIL_v0 924 40 225 746501 35851205 = (4033364, 222876952) := by decide +kernel
private theorem hPK_v0_2 : pluckerChunk 187 59 59 27 246 44 30 cML_v0 rIL_v0 924 40 185 4033364 222876952 = (6487244, 445582392) := by decide +kernel
private theorem hPK_v0_3 : pluckerChunk 187 59 59 27 246 44 30 cML_v0 rIL_v0 924 40 145 6487244 445582392 = (7467944, 571858769) := by decide +kernel
private theorem hPK_v0_4 : pluckerChunk 187 59 59 27 246 44 30 cML_v0 rIL_v0 924 40 105 7467944 571858769 = (7513151, 579213460) := by decide +kernel
private theorem hPK_v0_5 : pluckerChunk 187 59 59 27 246 44 30 cML_v0 rIL_v0 924 40 65 7513151 579213460 = (7513151, 579213460) := by decide +kernel
private theorem hPK_v0_6 : pluckerChunk 187 59 59 27 246 44 30 cML_v0 rIL_v0 924 40 25 7513151 579213460 = (7513151, 579213460) := by decide +kernel
private theorem hPK_v0_7 : pluckerChunk 187 59 59 27 246 44 30 cML_v0 rIL_v0 924 25 0 7513151 579213460 = (7513151, 579213460) := by decide +kernel
private theorem hPK_v0 : pluckerUGFast 187 59 59 27 246 44 = (7513151, 579213460) := by
  apply pluckerUGFast_of_chunk hMF_v0 hsB_v0 hML_v0 hRL_v0
  rw [show 59 + 246 = 40 + 265 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_0]
  rw [show 265 = 40 + 225 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_1]
  rw [show 225 = 40 + 185 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_2]
  rw [show 185 = 40 + 145 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_3]
  rw [show 145 = 40 + 105 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_4]
  rw [show 105 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_5]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_6]
  exact hPK_v0_7

theorem proof13stage0 :
    skewCheck cell13.lo cell13.hi 25000 8 ⟨137, 187, 59, 59, 27, 44, 133⟩ = true := by
  change skewCheck 2601 2750 25000 8 ⟨137, 187, 59, 59, 27, 44, 133⟩ = true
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
private theorem hRL_v1 : buildRInf 33 896 200 1 = rIL_v1 := by decide +kernel
private theorem hTS_v1 : triStatsFast 182 58 58 27 = (137984, 14489888, 5166756) := by decide +kernel
private theorem hTR_v1_0 : triRankChunk 134 58 58 27 80 103 0 = 770563 := by decide +kernel
private theorem hTR_v1_1 : triRankChunk 134 58 58 27 80 23 770563 = 5118651 := by decide +kernel
private theorem hTR_v1_2 : triRankChunk 134 58 58 27 23 0 5118651 = 5388901 := by decide +kernel
private theorem hTR_v1 : triRankFastB 134 182 58 58 27 = 5388901 := by
  apply triRankFastB_of_chunk
  rw [show 182 + 1 = 80 + 103 by decide, triRankChunk_add, Nat.zero_add, hTR_v1_0]
  rw [show 103 = 80 + 23 by decide, triRankChunk_add, Nat.zero_add, hTR_v1_1]
  exact hTR_v1_2
private theorem hPK_v1_0 : pluckerChunk 182 58 58 27 240 33 29 cML_v1 rIL_v1 896 40 258 0 0 = (782201, 28959628) := by decide +kernel
private theorem hPK_v1_1 : pluckerChunk 182 58 58 27 240 33 29 cML_v1 rIL_v1 896 40 218 782201 28959628 = (4193046, 186894474) := by decide +kernel
private theorem hPK_v1_2 : pluckerChunk 182 58 58 27 240 33 29 cML_v1 rIL_v1 896 40 178 4193046 186894474 = (6774966, 395232194) := by decide +kernel
private theorem hPK_v1_3 : pluckerChunk 182 58 58 27 240 33 29 cML_v1 rIL_v1 896 40 138 6774966 395232194 = (7924201, 532119186) := by decide +kernel
private theorem hPK_v1_4 : pluckerChunk 182 58 58 27 240 33 29 cML_v1 rIL_v1 896 40 98 7924201 532119186 = (8017939, 546428408) := by decide +kernel
private theorem hPK_v1_5 : pluckerChunk 182 58 58 27 240 33 29 cML_v1 rIL_v1 896 40 58 8017939 546428408 = (8017939, 546428408) := by decide +kernel
private theorem hPK_v1_6 : pluckerChunk 182 58 58 27 240 33 29 cML_v1 rIL_v1 896 40 18 8017939 546428408 = (8017939, 546428408) := by decide +kernel
private theorem hPK_v1_7 : pluckerChunk 182 58 58 27 240 33 29 cML_v1 rIL_v1 896 18 0 8017939 546428408 = (8017939, 546428408) := by decide +kernel
private theorem hPK_v1 : pluckerUGFast 182 58 58 27 240 33 = (8017939, 546428408) := by
  apply pluckerUGFast_of_chunk hMF_v1 hsB_v1 hML_v1 hRL_v1
  rw [show 58 + 240 = 40 + 258 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_0]
  rw [show 258 = 40 + 218 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_1]
  rw [show 218 = 40 + 178 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_2]
  rw [show 178 = 40 + 138 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_3]
  rw [show 138 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_4]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_5]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_6]
  exact hPK_v1_7

theorem proof13stage1 :
    skewCheck cell13.lo cell13.hi 25000 12 ⟨134, 182, 58, 58, 27, 33, 133⟩ = true := by
  change skewCheck 2601 2750 25000 12 ⟨134, 182, 58, 58, 27, 33, 133⟩ = true
  exact skewCheck_of_vals hTS_v1 hTR_v1 hPK_z1 hPK_v1 (by decide +kernel)

private def cML_z2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 480, 504, 527, 549, 570, 590, 609, 627, 644, 660, 675, 689, 702, 714, 725, 735, 744, 752, 759, 765, 770, 774, 777, 779]
private def rIL_z2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526, 555, 585, 615, 646, 677, 709, 741, 774]
private theorem hMF_z2 : cFastB 54 54 25 224 54 54 = 780 := by decide +kernel
private theorem hsB_z2 : Nat.sqrt 780 = 27 := by decide +kernel
private theorem hML_z2 : buildCMid 54 54 25 224 (nmin (170 + 1) 54) 0 = cML_z2 := by decide +kernel
private theorem hRL_z2 : buildRInf 14 780 200 1 = rIL_z2 := by decide +kernel
private theorem hPK_z2_0 : pluckerChunk 170 54 54 25 224 14 27 cML_z2 rIL_z2 780 40 238 0 0 = (823851, 14846382) := by decide +kernel
private theorem hPK_z2_1 : pluckerChunk 170 54 54 25 224 14 27 cML_z2 rIL_z2 780 40 198 823851 14846382 = (4147125, 108679065) := by decide +kernel
private theorem hPK_z2_2 : pluckerChunk 170 54 54 25 224 14 27 cML_z2 rIL_z2 780 40 158 4147125 108679065 = (6617845, 265403545) := by decide +kernel
private theorem hPK_z2_3 : pluckerChunk 170 54 54 25 224 14 27 cML_z2 rIL_z2 780 40 118 6617845 265403545 = (7840581, 390155163) := by decide +kernel
private theorem hPK_z2_4 : pluckerChunk 170 54 54 25 224 14 27 cML_z2 rIL_z2 780 40 78 7840581 390155163 = (8016308, 413958871) := by decide +kernel
private theorem hPK_z2_5 : pluckerChunk 170 54 54 25 224 14 27 cML_z2 rIL_z2 780 40 38 8016308 413958871 = (8016308, 413958871) := by decide +kernel
private theorem hPK_z2_6 : pluckerChunk 170 54 54 25 224 14 27 cML_z2 rIL_z2 780 38 0 8016308 413958871 = (8016308, 413958871) := by decide +kernel
private theorem hPK_z2 : pluckerUGFast 170 54 54 25 224 14 = (8016308, 413958871) := by
  apply pluckerUGFast_of_chunk hMF_z2 hsB_z2 hML_z2 hRL_z2
  rw [show 54 + 224 = 40 + 238 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_0]
  rw [show 238 = 40 + 198 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_1]
  rw [show 198 = 40 + 158 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_2]
  rw [show 158 = 40 + 118 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_3]
  rw [show 118 = 40 + 78 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_4]
  rw [show 78 = 40 + 38 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_5]
  exact hPK_z2_6
private def cML_v2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 480, 504, 527, 549, 570, 590, 609, 627, 644, 660, 675, 689, 702, 714, 725, 735, 744, 752, 759, 765, 770, 774, 777, 779]
private def rIL_v2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 587, 628, 669, 711, 753]
private theorem hMF_v2 : cFastB 54 54 25 224 54 54 = 780 := by decide +kernel
private theorem hsB_v2 : Nat.sqrt 780 = 27 := by decide +kernel
private theorem hML_v2 : buildCMid 54 54 25 224 (nmin (170 + 1) 54) 0 = cML_v2 := by decide +kernel
private theorem hRL_v2 : buildRInf 26 780 200 1 = rIL_v2 := by decide +kernel
private theorem hTS_v2 : triStatsFast 170 54 54 25 = (112320, 11012365, 3913130) := by decide +kernel
private theorem hTR_v2_0 : triRankChunk 125 54 54 25 80 91 0 = 715360 := by decide +kernel
private theorem hTR_v2_1 : triRankChunk 125 54 54 25 80 11 715360 = 4055516 := by decide +kernel
private theorem hTR_v2_2 : triRankChunk 125 54 54 25 11 0 4055516 = 4089121 := by decide +kernel
private theorem hTR_v2 : triRankFastB 125 170 54 54 25 = 4089121 := by
  apply triRankFastB_of_chunk
  rw [show 170 + 1 = 80 + 91 by decide, triRankChunk_add, Nat.zero_add, hTR_v2_0]
  rw [show 91 = 80 + 11 by decide, triRankChunk_add, Nat.zero_add, hTR_v2_1]
  exact hTR_v2_2
private theorem hPK_v2_0 : pluckerChunk 170 54 54 25 224 26 27 cML_v2 rIL_v2 780 40 238 0 0 = (752451, 22592526) := by decide +kernel
private theorem hPK_v2_1 : pluckerChunk 170 54 54 25 224 26 27 cML_v2 rIL_v2 780 40 198 752451 22592526 = (3707613, 143793562) := by decide +kernel
private theorem hPK_v2_2 : pluckerChunk 170 54 54 25 224 26 27 cML_v2 rIL_v2 780 40 158 3707613 143793562 = (5752453, 301203402) := by decide +kernel
private theorem hPK_v2_3 : pluckerChunk 170 54 54 25 224 26 27 cML_v2 rIL_v2 780 40 118 5752453 301203402 = (6553389, 393084597) := by decide +kernel
private theorem hPK_v2_4 : pluckerChunk 170 54 54 25 224 26 27 cML_v2 rIL_v2 780 40 78 6553389 393084597 = (6584090, 397632091) := by decide +kernel
private theorem hPK_v2_5 : pluckerChunk 170 54 54 25 224 26 27 cML_v2 rIL_v2 780 40 38 6584090 397632091 = (6584090, 397632091) := by decide +kernel
private theorem hPK_v2_6 : pluckerChunk 170 54 54 25 224 26 27 cML_v2 rIL_v2 780 38 0 6584090 397632091 = (6584090, 397632091) := by decide +kernel
private theorem hPK_v2 : pluckerUGFast 170 54 54 25 224 26 = (6584090, 397632091) := by
  apply pluckerUGFast_of_chunk hMF_v2 hsB_v2 hML_v2 hRL_v2
  rw [show 54 + 224 = 40 + 238 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_0]
  rw [show 238 = 40 + 198 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_1]
  rw [show 198 = 40 + 158 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_2]
  rw [show 158 = 40 + 118 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_3]
  rw [show 118 = 40 + 78 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_4]
  rw [show 78 = 40 + 38 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_5]
  exact hPK_v2_6

theorem proof13stage2 :
    skewCheck cell13.lo cell13.hi 25000 14 ⟨125, 170, 54, 54, 25, 26, 133⟩ = true := by
  change skewCheck 2601 2750 25000 14 ⟨125, 170, 54, 54, 25, 26, 133⟩ = true
  exact skewCheck_of_vals hTS_v2 hTR_v2 hPK_z2 hPK_v2 (by decide +kernel)

private def cML_z3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 532, 556, 579, 601, 622, 642, 661, 679, 696, 712, 727, 741, 754, 766, 777, 787, 796, 804, 811, 817, 822, 826, 829, 831]
private def rIL_z3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511, 543, 576, 609, 643, 677, 712, 747, 783, 819]
private theorem hMF_z3 : cFastB 56 56 25 233 56 56 = 832 := by decide +kernel
private theorem hsB_z3 : Nat.sqrt 832 = 28 := by decide +kernel
private theorem hML_z3 : buildCMid 56 56 25 233 (nmin (177 + 1) 56) 0 = cML_z3 := by decide +kernel
private theorem hRL_z3 : buildRInf 18 832 200 1 = rIL_z3 := by decide +kernel
private theorem hPK_z3_0 : pluckerChunk 177 56 56 25 233 18 28 cML_z3 rIL_z3 832 40 249 0 0 = (841701, 18534003) := by decide +kernel
private theorem hPK_z3_1 : pluckerChunk 177 56 56 25 233 18 28 cML_z3 rIL_z3 832 40 209 841701 18534003 = (4396380, 131552827) := by decide +kernel
private theorem hPK_z3_2 : pluckerChunk 177 56 56 25 233 18 28 cML_z3 rIL_z3 832 40 169 4396380 131552827 = (7127020, 313756587) := by decide +kernel
private theorem hPK_z3_3 : pluckerChunk 177 56 56 25 233 18 28 cML_z3 rIL_z3 832 40 129 7127020 313756587 = (8526460, 461483421) := by decide +kernel
private theorem hPK_z3_4 : pluckerChunk 177 56 56 25 233 18 28 cML_z3 rIL_z3 832 40 89 8526460 461483421 = (8760070, 494107352) := by decide +kernel
private theorem hPK_z3_5 : pluckerChunk 177 56 56 25 233 18 28 cML_z3 rIL_z3 832 40 49 8760070 494107352 = (8760070, 494107352) := by decide +kernel
private theorem hPK_z3_6 : pluckerChunk 177 56 56 25 233 18 28 cML_z3 rIL_z3 832 40 9 8760070 494107352 = (8760070, 494107352) := by decide +kernel
private theorem hPK_z3_7 : pluckerChunk 177 56 56 25 233 18 28 cML_z3 rIL_z3 832 9 0 8760070 494107352 = (8760070, 494107352) := by decide +kernel
private theorem hPK_z3 : pluckerUGFast 177 56 56 25 233 18 = (8760070, 494107352) := by
  apply pluckerUGFast_of_chunk hMF_z3 hsB_z3 hML_z3 hRL_z3
  rw [show 56 + 233 = 40 + 249 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_0]
  rw [show 249 = 40 + 209 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_1]
  rw [show 209 = 40 + 169 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_2]
  rw [show 169 = 40 + 129 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_3]
  rw [show 129 = 40 + 89 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_4]
  rw [show 89 = 40 + 49 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_5]
  rw [show 49 = 40 + 9 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_6]
  exact hPK_z3_7
private def cML_v3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 532, 556, 579, 601, 622, 642, 661, 679, 696, 712, 727, 741, 754, 766, 777, 787, 796, 804, 811, 817, 822, 826, 829, 831]
private def rIL_v3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 431, 466, 501, 537, 573, 610, 647, 685, 723, 762, 801]
private theorem hMF_v3 : cFastB 56 56 25 233 56 56 = 832 := by decide +kernel
private theorem hsB_v3 : Nat.sqrt 832 = 28 := by decide +kernel
private theorem hML_v3 : buildCMid 56 56 25 233 (nmin (177 + 1) 56) 0 = cML_v3 := by decide +kernel
private theorem hRL_v3 : buildRInf 22 832 200 1 = rIL_v3 := by decide +kernel
private theorem hTS_v3 : triStatsFast 177 56 56 25 = (124800, 12733136, 4497922) := by decide +kernel
private theorem hTR_v3_0 : triRankChunk 130 56 56 25 80 98 0 = 724354 := by decide +kernel
private theorem hTR_v3_1 : triRankChunk 130 56 56 25 80 18 724354 = 4586567 := by decide +kernel
private theorem hTR_v3_2 : triRankChunk 130 56 56 25 18 0 4586567 = 4720232 := by decide +kernel
private theorem hTR_v3 : triRankFastB 130 177 56 56 25 = 4720232 := by
  apply triRankFastB_of_chunk
  rw [show 177 + 1 = 80 + 98 by decide, triRankChunk_add, Nat.zero_add, hTR_v3_0]
  rw [show 98 = 80 + 18 by decide, triRankChunk_add, Nat.zero_add, hTR_v3_1]
  exact hTR_v3_2
private theorem hPK_v3_0 : pluckerChunk 177 56 56 25 233 22 28 cML_v3 rIL_v3 832 40 249 0 0 = (817901, 21282651) := by decide +kernel
private theorem hPK_v3_1 : pluckerChunk 177 56 56 25 233 22 28 cML_v3 rIL_v3 832 40 209 817901 21282651 = (4244906, 144806997) := by decide +kernel
private theorem hPK_v3_2 : pluckerChunk 177 56 56 25 233 22 28 cML_v3 rIL_v3 832 40 169 4244906 144806997 = (6824186, 328601877) := by decide +kernel
private theorem hPK_v3_3 : pluckerChunk 177 56 56 25 233 22 28 cML_v3 rIL_v3 832 40 129 6824186 328601877 = (8072305, 465814361) := by decide +kernel
private theorem hPK_v3_4 : pluckerChunk 177 56 56 25 233 22 28 cML_v3 rIL_v3 832 40 89 8072305 465814361 = (8227514, 488090434) := by decide +kernel
private theorem hPK_v3_5 : pluckerChunk 177 56 56 25 233 22 28 cML_v3 rIL_v3 832 40 49 8227514 488090434 = (8227514, 488090434) := by decide +kernel
private theorem hPK_v3_6 : pluckerChunk 177 56 56 25 233 22 28 cML_v3 rIL_v3 832 40 9 8227514 488090434 = (8227514, 488090434) := by decide +kernel
private theorem hPK_v3_7 : pluckerChunk 177 56 56 25 233 22 28 cML_v3 rIL_v3 832 9 0 8227514 488090434 = (8227514, 488090434) := by decide +kernel
private theorem hPK_v3 : pluckerUGFast 177 56 56 25 233 22 = (8227514, 488090434) := by
  apply pluckerUGFast_of_chunk hMF_v3 hsB_v3 hML_v3 hRL_v3
  rw [show 56 + 233 = 40 + 249 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_0]
  rw [show 249 = 40 + 209 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_1]
  rw [show 209 = 40 + 169 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_2]
  rw [show 169 = 40 + 129 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_3]
  rw [show 129 = 40 + 89 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_4]
  rw [show 89 = 40 + 49 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_5]
  rw [show 49 = 40 + 9 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_6]
  exact hPK_v3_7

theorem proof13stage3 :
    skewCheck cell13.lo cell13.hi 25000 18 ⟨130, 177, 56, 56, 25, 22, 133⟩ = true := by
  change skewCheck 2601 2750 25000 18 ⟨130, 177, 56, 56, 25, 22, 133⟩ = true
  exact skewCheck_of_vals hTS_v3 hTR_v3 hPK_z3 hPK_v3 (by decide +kernel)

private def cML_z4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 429, 451, 473, 495, 516, 536, 555, 573, 590, 606, 621, 635, 648, 660, 671, 681, 690, 698, 705, 711, 716, 720, 723, 725]
private def rIL_z4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 396, 429, 463, 497, 532, 567, 603, 639, 676, 713]
private theorem hMF_z4 : cFastB 53 53 21 228 53 53 = 726 := by decide +kernel
private theorem hsB_z4 : Nat.sqrt 726 = 26 := by decide +kernel
private theorem hML_z4 : buildCMid 53 53 21 228 (nmin (175 + 1) 53) 0 = cML_z4 := by decide +kernel
private theorem hRL_z4 : buildRInf 21 726 200 1 = rIL_z4 := by decide +kernel
private theorem hPK_z4_0 : pluckerChunk 175 53 53 21 228 21 26 cML_z4 rIL_z4 726 40 241 0 0 = (811951, 20316161) := by decide +kernel
private theorem hPK_z4_1 : pluckerChunk 175 53 53 21 228 21 26 cML_z4 rIL_z4 726 40 201 811951 20316161 = (3872620, 132583301) := by decide +kernel
private theorem hPK_z4_2 : pluckerChunk 175 53 53 21 228 21 26 cML_z4 rIL_z4 726 40 161 3872620 132583301 = (6050020, 292033881) := by decide +kernel
private theorem hPK_z4_3 : pluckerChunk 175 53 53 21 228 21 26 cML_z4 rIL_z4 726 40 121 6050020 292033881 = (7065901, 405561193) := by decide +kernel
private theorem hPK_z4_4 : pluckerChunk 175 53 53 21 228 21 26 cML_z4 rIL_z4 726 40 81 7065901 405561193 = (7168223, 420392163) := by decide +kernel
private theorem hPK_z4_5 : pluckerChunk 175 53 53 21 228 21 26 cML_z4 rIL_z4 726 40 41 7168223 420392163 = (7168223, 420392163) := by decide +kernel
private theorem hPK_z4_6 : pluckerChunk 175 53 53 21 228 21 26 cML_z4 rIL_z4 726 40 1 7168223 420392163 = (7168223, 420392163) := by decide +kernel
private theorem hPK_z4_7 : pluckerChunk 175 53 53 21 228 21 26 cML_z4 rIL_z4 726 1 0 7168223 420392163 = (7168223, 420392163) := by decide +kernel
private theorem hPK_z4 : pluckerUGFast 175 53 53 21 228 21 = (7168223, 420392163) := by
  apply pluckerUGFast_of_chunk hMF_z4 hsB_z4 hML_z4 hRL_z4
  rw [show 53 + 228 = 40 + 241 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_0]
  rw [show 241 = 40 + 201 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_1]
  rw [show 201 = 40 + 161 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_2]
  rw [show 161 = 40 + 121 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_3]
  rw [show 121 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_4]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_5]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_6]
  exact hPK_z4_7
private def cML_v4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 429, 451, 473, 495, 516, 536, 555, 573, 590, 606, 621, 635, 648, 660, 671, 681, 690, 698, 705, 711, 716, 720, 723, 725]
private def rIL_v4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553, 584, 616, 648, 681, 714]
private theorem hMF_v4 : cFastB 53 53 21 228 53 53 = 726 := by decide +kernel
private theorem hsB_v4 : Nat.sqrt 726 = 26 := by decide +kernel
private theorem hML_v4 : buildCMid 53 53 21 228 (nmin (175 + 1) 53) 0 = cML_v4 := by decide +kernel
private theorem hRL_v4 : buildRInf 16 726 200 1 = rIL_v4 := by decide +kernel
private theorem hTS_v4 : triStatsFast 175 53 53 21 = (108537, 10887580, 3656059) := by decide +kernel
private theorem hTR_v4_0 : triRankChunk 128 53 53 21 80 96 0 = 608828 := by decide +kernel
private theorem hTR_v4_1 : triRankChunk 128 53 53 21 80 16 608828 = 3957830 := by decide +kernel
private theorem hTR_v4_2 : triRankChunk 128 53 53 21 16 0 3957830 = 4053098 := by decide +kernel
private theorem hTR_v4 : triRankFastB 128 175 53 53 21 = 4053098 := by
  apply triRankFastB_of_chunk
  rw [show 175 + 1 = 80 + 96 by decide, triRankChunk_add, Nat.zero_add, hTR_v4_0]
  rw [show 96 = 80 + 16 by decide, triRankChunk_add, Nat.zero_add, hTR_v4_1]
  exact hTR_v4_2
private theorem hPK_v4_0 : pluckerChunk 175 53 53 21 228 16 26 cML_v4 rIL_v4 726 40 241 0 0 = (841701, 16850601) := by decide +kernel
private theorem hPK_v4_1 : pluckerChunk 175 53 53 21 228 16 26 cML_v4 rIL_v4 726 40 201 841701 16850601 = (4048568, 117286344) := by decide +kernel
private theorem hPK_v4_2 : pluckerChunk 175 53 53 21 228 16 26 cML_v4 rIL_v4 726 40 161 4048568 117286344 = (6391848, 275562604) := by decide +kernel
private theorem hPK_v4_3 : pluckerChunk 175 53 53 21 228 16 26 cML_v4 rIL_v4 726 40 121 6391848 275562604 = (7573528, 401177938) := by decide +kernel
private theorem hPK_v4_4 : pluckerChunk 175 53 53 21 228 16 26 cML_v4 rIL_v4 726 40 81 7573528 401177938 = (7753592, 426385969) := by decide +kernel
private theorem hPK_v4_5 : pluckerChunk 175 53 53 21 228 16 26 cML_v4 rIL_v4 726 40 41 7753592 426385969 = (7753592, 426385969) := by decide +kernel
private theorem hPK_v4_6 : pluckerChunk 175 53 53 21 228 16 26 cML_v4 rIL_v4 726 40 1 7753592 426385969 = (7753592, 426385969) := by decide +kernel
private theorem hPK_v4_7 : pluckerChunk 175 53 53 21 228 16 26 cML_v4 rIL_v4 726 1 0 7753592 426385969 = (7753592, 426385969) := by decide +kernel
private theorem hPK_v4 : pluckerUGFast 175 53 53 21 228 16 = (7753592, 426385969) := by
  apply pluckerUGFast_of_chunk hMF_v4 hsB_v4 hML_v4 hRL_v4
  rw [show 53 + 228 = 40 + 241 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_0]
  rw [show 241 = 40 + 201 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_1]
  rw [show 201 = 40 + 161 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_2]
  rw [show 161 = 40 + 121 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_3]
  rw [show 121 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_4]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_5]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_6]
  exact hPK_v4_7

theorem proof13stage4 :
    skewCheck cell13.lo cell13.hi 25000 21 ⟨128, 175, 53, 53, 21, 16, 132⟩ = true := by
  change skewCheck 2601 2750 25000 21 ⟨128, 175, 53, 53, 21, 16, 132⟩ = true
  exact skewCheck_of_vals hTS_v4 hTR_v4 hPK_z4 hPK_v4 (by decide +kernel)

private def cML_z5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 315, 333, 351, 369, 387, 405, 422, 438, 453, 467, 480, 492, 503, 513, 522, 530, 537, 543, 548, 552, 555, 557]
private def rIL_z5 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441, 471, 502, 533]
private theorem hMF_z5 : cFastB 47 47 17 201 47 47 = 558 := by decide +kernel
private theorem hsB_z5 : Nat.sqrt 558 = 23 := by decide +kernel
private theorem hML_z5 : buildCMid 47 47 17 201 (nmin (154 + 1) 47) 0 = cML_z5 := by decide +kernel
private theorem hRL_z5 : buildRInf 17 558 200 1 = rIL_z5 := by decide +kernel
private theorem hPK_z5_0 : pluckerChunk 154 47 47 17 201 17 23 cML_z5 rIL_z5 558 40 208 0 0 = (709187, 14927249) := by decide +kernel
private theorem hPK_z5_1 : pluckerChunk 154 47 47 17 201 17 23 cML_z5 rIL_z5 558 40 168 709187 14927249 = (2778806, 89479625) := by decide +kernel
private theorem hPK_z5_2 : pluckerChunk 154 47 47 17 201 17 23 cML_z5 rIL_z5 558 40 128 2778806 89479625 = (4018006, 181334045) := by decide +kernel
private theorem hPK_z5_3 : pluckerChunk 154 47 47 17 201 17 23 cML_z5 rIL_z5 558 40 88 4018006 181334045 = (4381861, 221401552) := by decide +kernel
private theorem hPK_z5_4 : pluckerChunk 154 47 47 17 201 17 23 cML_z5 rIL_z5 558 40 48 4381861 221401552 = (4382852, 221545806) := by decide +kernel
private theorem hPK_z5_5 : pluckerChunk 154 47 47 17 201 17 23 cML_z5 rIL_z5 558 40 8 4382852 221545806 = (4382852, 221545806) := by decide +kernel
private theorem hPK_z5_6 : pluckerChunk 154 47 47 17 201 17 23 cML_z5 rIL_z5 558 8 0 4382852 221545806 = (4382852, 221545806) := by decide +kernel
private theorem hPK_z5 : pluckerUGFast 154 47 47 17 201 17 = (4382852, 221545806) := by
  apply pluckerUGFast_of_chunk hMF_z5 hsB_z5 hML_z5 hRL_z5
  rw [show 47 + 201 = 40 + 208 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_0]
  rw [show 208 = 40 + 168 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_1]
  rw [show 168 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_2]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_3]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_4]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_5]
  exact hPK_z5_6
private def cML_v5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 315, 333, 351, 369, 387, 405, 422, 438, 453, 467, 480, 492, 503, 513, 522, 530, 537, 543, 548, 552, 555, 557]
private def rIL_v5 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526, 555]
private theorem hMF_v5 : cFastB 47 47 17 201 47 47 = 558 := by decide +kernel
private theorem hsB_v5 : Nat.sqrt 558 = 23 := by decide +kernel
private theorem hML_v5 : buildCMid 47 47 17 201 (nmin (154 + 1) 47) 0 = cML_v5 := by decide +kernel
private theorem hRL_v5 : buildRInf 14 558 200 1 = rIL_v5 := by decide +kernel
private theorem hTS_v5 : triStatsFast 154 47 47 17 = (73377, 6482379, 2160981) := by decide +kernel
private theorem hTR_v5_0 : triRankChunk 113 47 47 17 80 75 0 = 553917 := by decide +kernel
private theorem hTR_v5_1 : triRankChunk 113 47 47 17 75 0 553917 = 2430258 := by decide +kernel
private theorem hTR_v5 : triRankFastB 113 154 47 47 17 = 2430258 := by
  apply triRankFastB_of_chunk
  rw [show 154 + 1 = 80 + 75 by decide, triRankChunk_add, Nat.zero_add, hTR_v5_0]
  exact hTR_v5_1
private theorem hPK_v5_0 : pluckerChunk 154 47 47 17 201 14 23 cML_v5 rIL_v5 558 40 208 0 0 = (726998, 13120163) := by decide +kernel
private theorem hPK_v5_1 : pluckerChunk 154 47 47 17 201 14 23 cML_v5 rIL_v5 558 40 168 726998 13120163 = (2869526, 83238880) := by decide +kernel
private theorem hPK_v5_2 : pluckerChunk 154 47 47 17 201 14 23 cML_v5 rIL_v5 558 40 128 2869526 83238880 = (4186486, 176349660) := by decide +kernel
private theorem hPK_v5_3 : pluckerChunk 154 47 47 17 201 14 23 cML_v5 rIL_v5 558 40 88 4186486 176349660 = (4620611, 222926640) := by decide +kernel
private theorem hPK_v5_4 : pluckerChunk 154 47 47 17 201 14 23 cML_v5 rIL_v5 558 40 48 4620611 222926640 = (4625431, 223605637) := by decide +kernel
private theorem hPK_v5_5 : pluckerChunk 154 47 47 17 201 14 23 cML_v5 rIL_v5 558 40 8 4625431 223605637 = (4625431, 223605637) := by decide +kernel
private theorem hPK_v5_6 : pluckerChunk 154 47 47 17 201 14 23 cML_v5 rIL_v5 558 8 0 4625431 223605637 = (4625431, 223605637) := by decide +kernel
private theorem hPK_v5 : pluckerUGFast 154 47 47 17 201 14 = (4625431, 223605637) := by
  apply pluckerUGFast_of_chunk hMF_v5 hsB_v5 hML_v5 hRL_v5
  rw [show 47 + 201 = 40 + 208 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_0]
  rw [show 208 = 40 + 168 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_1]
  rw [show 168 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_2]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_3]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_4]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_5]
  exact hPK_v5_6

theorem proof13stage5 :
    skewCheck cell13.lo cell13.hi 25000 17 ⟨113, 154, 47, 47, 17, 14, 132⟩ = true := by
  change skewCheck 2601 2750 25000 17 ⟨113, 154, 47, 47, 17, 14, 132⟩ = true
  exact skewCheck_of_vals hTS_v5 hTR_v5 hPK_z5 hPK_v5 (by decide +kernel)

private def cML_z6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 315, 333, 350, 366, 381, 395, 408, 420, 431, 441, 450, 458, 465, 471, 476, 480, 483, 485]
private def rIL_z6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441, 471]
private theorem hMF_z6 : cFastB 43 43 17 185 43 43 = 486 := by decide +kernel
private theorem hsB_z6 : Nat.sqrt 486 = 22 := by decide +kernel
private theorem hML_z6 : buildCMid 43 43 17 185 (nmin (142 + 1) 43) 0 = cML_z6 := by decide +kernel
private theorem hRL_z6 : buildRInf 17 486 200 1 = rIL_z6 := by decide +kernel
private theorem hPK_z6_0 : pluckerChunk 142 43 43 17 185 17 22 cML_z6 rIL_z6 486 40 188 0 0 = (637943, 13431617) := by decide +kernel
private theorem hPK_z6_1 : pluckerChunk 142 43 43 17 185 17 22 cML_z6 rIL_z6 486 40 148 637943 13431617 = (2223277, 74132959) := by decide +kernel
private theorem hPK_z6_2 : pluckerChunk 142 43 43 17 185 17 22 cML_z6 rIL_z6 486 40 108 2223277 74132959 = (3043077, 137047859) := by decide +kernel
private theorem hPK_z6_3 : pluckerChunk 142 43 43 17 185 17 22 cML_z6 rIL_z6 486 40 68 3043077 137047859 = (3171930, 151180739) := by decide +kernel
private theorem hPK_z6_4 : pluckerChunk 142 43 43 17 185 17 22 cML_z6 rIL_z6 486 40 28 3171930 151180739 = (3171930, 151180739) := by decide +kernel
private theorem hPK_z6_5 : pluckerChunk 142 43 43 17 185 17 22 cML_z6 rIL_z6 486 28 0 3171930 151180739 = (3171930, 151180739) := by decide +kernel
private theorem hPK_z6 : pluckerUGFast 142 43 43 17 185 17 = (3171930, 151180739) := by
  apply pluckerUGFast_of_chunk hMF_z6 hsB_z6 hML_z6 hRL_z6
  rw [show 43 + 185 = 40 + 188 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_0]
  rw [show 188 = 40 + 148 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_1]
  rw [show 148 = 40 + 108 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_2]
  rw [show 108 = 40 + 68 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_3]
  rw [show 68 = 40 + 28 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_4]
  exact hPK_z6_5
private def cML_v6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 315, 333, 350, 366, 381, 395, 408, 420, 431, 441, 450, 458, 465, 471, 476, 480, 483, 485]
private def rIL_v6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352, 377, 403, 429, 456, 483]
private theorem hMF_v6 : cFastB 43 43 17 185 43 43 = 486 := by decide +kernel
private theorem hsB_v6 : Nat.sqrt 486 = 22 := by decide +kernel
private theorem hML_v6 : buildCMid 43 43 17 185 (nmin (142 + 1) 43) 0 = cML_v6 := by decide +kernel
private theorem hRL_v6 : buildRInf 13 486 200 1 = rIL_v6 := by decide +kernel
private theorem hTS_v6 : triStatsFast 142 43 43 17 = (59049, 4805973, 1611171) := by decide +kernel
private theorem hTR_v6_0 : triRankChunk 104 43 43 17 80 63 0 = 520997 := by decide +kernel
private theorem hTR_v6_1 : triRankChunk 104 43 43 17 63 0 520997 = 1797801 := by decide +kernel
private theorem hTR_v6 : triRankFastB 104 142 43 43 17 = 1797801 := by
  apply triRankFastB_of_chunk
  rw [show 142 + 1 = 80 + 63 by decide, triRankChunk_add, Nat.zero_add, hTR_v6_0]
  exact hTR_v6_1
private theorem hPK_v6_0 : pluckerChunk 142 43 43 17 185 13 22 cML_v6 rIL_v6 486 40 188 0 0 = (661691, 11283397) := by decide +kernel
private theorem hPK_v6_1 : pluckerChunk 142 43 43 17 185 13 22 cML_v6 rIL_v6 486 40 148 661691 11283397 = (2333287, 67949765) := by decide +kernel
private theorem hPK_v6_2 : pluckerChunk 142 43 43 17 185 13 22 cML_v6 rIL_v6 486 40 108 2333287 67949765 = (3241927, 133694865) := by decide +kernel
private theorem hPK_v6_3 : pluckerChunk 142 43 43 17 185 13 22 cML_v6 rIL_v6 486 40 68 3241927 133694865 = (3426708, 153306407) := by decide +kernel
private theorem hPK_v6_4 : pluckerChunk 142 43 43 17 185 13 22 cML_v6 rIL_v6 486 40 28 3426708 153306407 = (3426708, 153306407) := by decide +kernel
private theorem hPK_v6_5 : pluckerChunk 142 43 43 17 185 13 22 cML_v6 rIL_v6 486 28 0 3426708 153306407 = (3426708, 153306407) := by decide +kernel
private theorem hPK_v6 : pluckerUGFast 142 43 43 17 185 13 = (3426708, 153306407) := by
  apply pluckerUGFast_of_chunk hMF_v6 hsB_v6 hML_v6 hRL_v6
  rw [show 43 + 185 = 40 + 188 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_0]
  rw [show 188 = 40 + 148 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_1]
  rw [show 148 = 40 + 108 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_2]
  rw [show 108 = 40 + 68 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_3]
  rw [show 68 = 40 + 28 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_4]
  exact hPK_v6_5

theorem proof13stage6 :
    skewCheck cell13.lo cell13.hi 25000 17 ⟨104, 142, 43, 43, 17, 13, 133⟩ = true := by
  change skewCheck 2601 2750 25000 17 ⟨104, 142, 43, 43, 17, 13, 133⟩ = true
  exact skewCheck_of_vals hTS_v6 hTR_v6 hPK_z6 hPK_v6 (by decide +kernel)

private def cML_z7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 314, 330, 345, 359, 372, 384, 395, 405, 414, 422, 429, 435, 440, 444, 447, 449]
private def rIL_z7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441]
private theorem hMF_z7 : cFastB 41 41 17 178 41 41 = 450 := by decide +kernel
private theorem hsB_z7 : Nat.sqrt 450 = 21 := by decide +kernel
private theorem hML_z7 : buildCMid 41 41 17 178 (nmin (137 + 1) 41) 0 = cML_z7 := by decide +kernel
private theorem hRL_z7 : buildRInf 17 450 200 1 = rIL_z7 := by decide +kernel
private theorem hPK_z7_0 : pluckerChunk 137 41 41 17 178 17 21 cML_z7 rIL_z7 450 40 179 0 0 = (608258, 12808437) := by decide +kernel
private theorem hPK_z7_1 : pluckerChunk 137 41 41 17 178 17 21 cML_z7 rIL_z7 450 40 139 608258 12808437 = (1982808, 67271831) := by decide +kernel
private theorem hPK_z7_2 : pluckerChunk 137 41 41 17 178 17 21 cML_z7 rIL_z7 450 40 99 1982808 67271831 = (2639288, 118456070) := by decide +kernel
private theorem hPK_z7_3 : pluckerChunk 137 41 41 17 178 17 21 cML_z7 rIL_z7 450 40 59 2639288 118456070 = (2708251, 126034748) := by decide +kernel
private theorem hPK_z7_4 : pluckerChunk 137 41 41 17 178 17 21 cML_z7 rIL_z7 450 40 19 2708251 126034748 = (2708251, 126034748) := by decide +kernel
private theorem hPK_z7_5 : pluckerChunk 137 41 41 17 178 17 21 cML_z7 rIL_z7 450 19 0 2708251 126034748 = (2708251, 126034748) := by decide +kernel
private theorem hPK_z7 : pluckerUGFast 137 41 41 17 178 17 = (2708251, 126034748) := by
  apply pluckerUGFast_of_chunk hMF_z7 hsB_z7 hML_z7 hRL_z7
  rw [show 41 + 178 = 40 + 179 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_0]
  rw [show 179 = 40 + 139 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_1]
  rw [show 139 = 40 + 99 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_2]
  rw [show 99 = 40 + 59 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_3]
  rw [show 59 = 40 + 19 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_4]
  exact hPK_z7_5
private def cML_v7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 314, 330, 345, 359, 372, 384, 395, 405, 414, 422, 429, 435, 440, 444, 447, 449]
private def rIL_v7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442]
private theorem hMF_v7 : cFastB 41 41 17 178 41 41 = 450 := by decide +kernel
private theorem hsB_v7 : Nat.sqrt 450 = 21 := by decide +kernel
private theorem hML_v7 : buildCMid 41 41 17 178 (nmin (137 + 1) 41) 0 = cML_v7 := by decide +kernel
private theorem hRL_v7 : buildRInf 12 450 200 1 = rIL_v7 := by decide +kernel
private theorem hTS_v7 : triStatsFast 137 41 41 17 = (52875, 4146150, 1384005) := by decide +kernel
private theorem hTR_v7_0 : triRankChunk 100 41 41 17 80 58 0 = 492869 := by decide +kernel
private theorem hTR_v7_1 : triRankChunk 100 41 41 17 58 0 492869 = 1544219 := by decide +kernel
private theorem hTR_v7 : triRankFastB 100 137 41 41 17 = 1544219 := by
  apply triRankFastB_of_chunk
  rw [show 137 + 1 = 80 + 58 by decide, triRankChunk_add, Nat.zero_add, hTR_v7_0]
  exact hTR_v7_1
private theorem hPK_v7_0 : pluckerChunk 137 41 41 17 178 12 21 cML_v7 rIL_v7 450 40 179 0 0 = (637943, 10241902) := by decide +kernel
private theorem hPK_v7_1 : pluckerChunk 137 41 41 17 178 12 21 cML_v7 rIL_v7 450 40 139 637943 10241902 = (2113464, 60565222) := by decide +kernel
private theorem hPK_v7_2 : pluckerChunk 137 41 41 17 178 12 21 cML_v7 rIL_v7 450 40 99 2113464 60565222 = (2872824, 115674202) := by decide +kernel
private theorem hPK_v7_3 : pluckerChunk 137 41 41 17 178 12 21 cML_v7 rIL_v7 450 40 59 2872824 115674202 = (2993307, 128359599) := by decide +kernel
private theorem hPK_v7_4 : pluckerChunk 137 41 41 17 178 12 21 cML_v7 rIL_v7 450 40 19 2993307 128359599 = (2993307, 128359599) := by decide +kernel
private theorem hPK_v7_5 : pluckerChunk 137 41 41 17 178 12 21 cML_v7 rIL_v7 450 19 0 2993307 128359599 = (2993307, 128359599) := by decide +kernel
private theorem hPK_v7 : pluckerUGFast 137 41 41 17 178 12 = (2993307, 128359599) := by
  apply pluckerUGFast_of_chunk hMF_v7 hsB_v7 hML_v7 hRL_v7
  rw [show 41 + 178 = 40 + 179 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_0]
  rw [show 179 = 40 + 139 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_1]
  rw [show 139 = 40 + 99 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_2]
  rw [show 99 = 40 + 59 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_3]
  rw [show 59 = 40 + 19 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_4]
  exact hPK_v7_5

theorem proof13stage7 :
    skewCheck cell13.lo cell13.hi 25000 17 ⟨100, 137, 41, 41, 17, 12, 133⟩ = true := by
  change skewCheck 2601 2750 25000 17 ⟨100, 137, 41, 41, 17, 12, 133⟩ = true
  exact skewCheck_of_vals hTS_v7 hTR_v7 hPK_z7 hPK_v7 (by decide +kernel)

end Koala7039
