import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

theorem shapeStats366_118_117_51 : triStatsFast 366 118 117 51 = (1088839, 230291578, 82624618) := by decide +kernel

private theorem shapeRank269_366_118_117_51_0 : triRankChunk 269 118 117 51 70 297 0 = 983247 := by decide +kernel
private theorem shapeRank269_366_118_117_51_1 : triRankChunk 269 118 117 51 70 227 983247 = 7990436 := by decide +kernel
private theorem shapeRank269_366_118_117_51_2 : triRankChunk 269 118 117 51 70 157 7990436 = 27663748 := by decide +kernel
private theorem shapeRank269_366_118_117_51_3 : triRankChunk 269 118 117 51 70 87 27663748 = 63215767 := by decide +kernel
private theorem shapeRank269_366_118_117_51_4 : triRankChunk 269 118 117 51 70 17 63215767 = 84453242 := by decide +kernel
private theorem shapeRank269_366_118_117_51_5 : triRankChunk 269 118 117 51 17 0 84453242 = 84702275 := by decide +kernel
theorem shapeRank269_366_118_117_51 : triRankFastB 269 366 118 117 51 = 84702275 := by
  apply triRankFastB_of_chunk
  rw [show 366 + 1 = 70 + 297 by decide, triRankChunk_add, Nat.zero_add, shapeRank269_366_118_117_51_0]
  rw [show 297 = 70 + 227 by decide, triRankChunk_add, Nat.zero_add, shapeRank269_366_118_117_51_1]
  rw [show 227 = 70 + 157 by decide, triRankChunk_add, Nat.zero_add, shapeRank269_366_118_117_51_2]
  rw [show 157 = 70 + 87 by decide, triRankChunk_add, Nat.zero_add, shapeRank269_366_118_117_51_3]
  rw [show 87 = 70 + 17 by decide, triRankChunk_add, Nat.zero_add, shapeRank269_366_118_117_51_4]
  exact shapeRank269_366_118_117_51_5

private def cML_shapeUG366_118_117_51_12 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1430, 1482, 1534, 1586, 1638, 1690, 1742, 1794, 1846, 1898, 1950, 2002, 2054, 2106, 2158, 2210, 2261, 2311, 2360, 2408, 2455, 2501, 2546, 2590, 2633, 2675, 2716, 2756, 2795, 2833, 2870, 2906, 2941, 2975, 3008, 3040, 3071, 3101, 3130, 3158, 3185, 3211, 3236, 3260, 3283, 3305, 3326, 3346, 3365, 3383, 3400, 3416, 3431, 3445, 3458, 3470, 3481, 3491, 3500, 3508, 3515, 3521, 3526, 3530, 3533]
private def rIL_shapeUG366_118_117_51_12 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442, 468, 495, 522, 550, 578, 607, 636, 666, 696, 727, 758, 790, 822, 855, 888, 922, 956, 991, 1026, 1062, 1098, 1135, 1172, 1210, 1248, 1287, 1326, 1366, 1406, 1447, 1488, 1530, 1572, 1615, 1658, 1702, 1746, 1791, 1836, 1882, 1928, 1975, 2022, 2070, 2118, 2167, 2216, 2266, 2316, 2367, 2418, 2470, 2522, 2575, 2628, 2682, 2736, 2791, 2846, 2902, 2958, 3015, 3072, 3130, 3188, 3247, 3306, 3366, 3426, 3487]
private theorem cMF_shapeUG366_118_117_51_12 : cFastB 118 117 51 484 117 118 = 3535 := by decide +kernel
private theorem root_shapeUG366_118_117_51_12 : Nat.sqrt 3535 = 59 := by decide +kernel
private theorem cm_shapeUG366_118_117_51_12 : buildCMid 118 117 51 484 (nmin (366 + 1) 117) 0 = cML_shapeUG366_118_117_51_12 := by decide +kernel
private theorem rl_shapeUG366_118_117_51_12 : buildRInf 12 3535 200 1 = rIL_shapeUG366_118_117_51_12 := by decide +kernel
private theorem shapeUG366_118_117_51_12_0 : pluckerChunk 366 118 117 51 484 12 59 cML_shapeUG366_118_117_51_12 rIL_shapeUG366_118_117_51_12 3535 26 576 0 0 = (592823, 8786791) := by decide +kernel
private theorem shapeUG366_118_117_51_12_1 : pluckerChunk 366 118 117 51 484 12 59 cML_shapeUG366_118_117_51_12 rIL_shapeUG366_118_117_51_12 3535 26 550 592823 8786791 = (4220811, 71767221) := by decide +kernel
private theorem shapeUG366_118_117_51_12_2 : pluckerChunk 366 118 117 51 484 12 59 cML_shapeUG366_118_117_51_12 rIL_shapeUG366_118_117_51_12 3535 26 524 4220811 71767221 = (13355589, 256561443) := by decide +kernel
private theorem shapeUG366_118_117_51_12_3 : pluckerChunk 366 118 117 51 484 12 59 cML_shapeUG366_118_117_51_12 rIL_shapeUG366_118_117_51_12 3535 26 498 13355589 256561443 = (30049887, 644253531) := by decide +kernel
private theorem shapeUG366_118_117_51_12_4 : pluckerChunk 366 118 117 51 484 12 59 cML_shapeUG366_118_117_51_12 rIL_shapeUG366_118_117_51_12 3535 26 472 30049887 644253531 = (54478967, 1323192744) := by decide +kernel
private theorem shapeUG366_118_117_51_12_5 : pluckerChunk 366 118 117 51 484 12 59 cML_shapeUG366_118_117_51_12 rIL_shapeUG366_118_117_51_12 3535 26 446 54478967 1323192744 = (78903753, 2361859091) := by decide +kernel
private theorem shapeUG366_118_117_51_12_6 : pluckerChunk 366 118 117 51 484 12 59 cML_shapeUG366_118_117_51_12 rIL_shapeUG366_118_117_51_12 3535 26 420 78903753 2361859091 = (101369816, 3788703477) := by decide +kernel
private theorem shapeUG366_118_117_51_12_7 : pluckerChunk 366 118 117 51 484 12 59 cML_shapeUG366_118_117_51_12 rIL_shapeUG366_118_117_51_12 3535 26 394 101369816 3788703477 = (121573345, 5565050922) := by decide +kernel
private theorem shapeUG366_118_117_51_12_8 : pluckerChunk 366 118 117 51 484 12 59 cML_shapeUG366_118_117_51_12 rIL_shapeUG366_118_117_51_12 3535 26 368 121573345 5565050922 = (139394694, 7592831560) := by decide +kernel
private theorem shapeUG366_118_117_51_12_9 : pluckerChunk 366 118 117 51 484 12 59 cML_shapeUG366_118_117_51_12 rIL_shapeUG366_118_117_51_12 3535 26 342 139394694 7592831560 = (154826383, 9749136022) := by decide +kernel
private theorem shapeUG366_118_117_51_12_10 : pluckerChunk 366 118 117 51 484 12 59 cML_shapeUG366_118_117_51_12 rIL_shapeUG366_118_117_51_12 3535 26 316 154826383 9749136022 = (167868412, 11909701988) := by decide +kernel
private theorem shapeUG366_118_117_51_12_11 : pluckerChunk 366 118 117 51 484 12 59 cML_shapeUG366_118_117_51_12 rIL_shapeUG366_118_117_51_12 3535 26 290 167868412 11909701988 = (178520781, 13950267138) := by decide +kernel
private theorem shapeUG366_118_117_51_12_12 : pluckerChunk 366 118 117 51 484 12 59 cML_shapeUG366_118_117_51_12 rIL_shapeUG366_118_117_51_12 3535 26 264 178520781 13950267138 = (186783490, 15746569152) := by decide +kernel
private theorem shapeUG366_118_117_51_12_13 : pluckerChunk 366 118 117 51 484 12 59 cML_shapeUG366_118_117_51_12 rIL_shapeUG366_118_117_51_12 3535 26 238 186783490 15746569152 = (192657164, 17174505957) := by decide +kernel
private theorem shapeUG366_118_117_51_12_14 : pluckerChunk 366 118 117 51 484 12 59 cML_shapeUG366_118_117_51_12 rIL_shapeUG366_118_117_51_12 3535 26 212 192657164 17174505957 = (196232254, 18135032132) := by decide +kernel
private theorem shapeUG366_118_117_51_12_15 : pluckerChunk 366 118 117 51 484 12 59 cML_shapeUG366_118_117_51_12 rIL_shapeUG366_118_117_51_12 3535 26 186 196232254 18135032132 = (197907278, 18628401312) := by decide +kernel
private theorem shapeUG366_118_117_51_12_16 : pluckerChunk 366 118 117 51 484 12 59 cML_shapeUG366_118_117_51_12 rIL_shapeUG366_118_117_51_12 3535 26 160 197907278 18628401312 = (198332547, 18765128616) := by decide +kernel
private theorem shapeUG366_118_117_51_12_17 : pluckerChunk 366 118 117 51 484 12 59 cML_shapeUG366_118_117_51_12 rIL_shapeUG366_118_117_51_12 3535 26 134 198332547 18765128616 = (198341897, 18768398174) := by decide +kernel
private theorem shapeUG366_118_117_51_12_18 : pluckerChunk 366 118 117 51 484 12 59 cML_shapeUG366_118_117_51_12 rIL_shapeUG366_118_117_51_12 3535 26 108 198341897 18768398174 = (198341897, 18768398174) := by decide +kernel
private theorem shapeUG366_118_117_51_12_19 : pluckerChunk 366 118 117 51 484 12 59 cML_shapeUG366_118_117_51_12 rIL_shapeUG366_118_117_51_12 3535 26 82 198341897 18768398174 = (198341897, 18768398174) := by decide +kernel
private theorem shapeUG366_118_117_51_12_20 : pluckerChunk 366 118 117 51 484 12 59 cML_shapeUG366_118_117_51_12 rIL_shapeUG366_118_117_51_12 3535 26 56 198341897 18768398174 = (198341897, 18768398174) := by decide +kernel
private theorem shapeUG366_118_117_51_12_21 : pluckerChunk 366 118 117 51 484 12 59 cML_shapeUG366_118_117_51_12 rIL_shapeUG366_118_117_51_12 3535 26 30 198341897 18768398174 = (198341897, 18768398174) := by decide +kernel
private theorem shapeUG366_118_117_51_12_22 : pluckerChunk 366 118 117 51 484 12 59 cML_shapeUG366_118_117_51_12 rIL_shapeUG366_118_117_51_12 3535 26 4 198341897 18768398174 = (198341897, 18768398174) := by decide +kernel
private theorem shapeUG366_118_117_51_12_23 : pluckerChunk 366 118 117 51 484 12 59 cML_shapeUG366_118_117_51_12 rIL_shapeUG366_118_117_51_12 3535 4 0 198341897 18768398174 = (198341897, 18768398174) := by decide +kernel
theorem shapeUG366_118_117_51_12 : pluckerUGFast 366 118 117 51 484 12 = (198341897, 18768398174) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG366_118_117_51_12 root_shapeUG366_118_117_51_12 cm_shapeUG366_118_117_51_12 rl_shapeUG366_118_117_51_12
  rw [show 118 + 484 = 26 + 576 by decide, pluckerChunk_add, Nat.zero_add, shapeUG366_118_117_51_12_0]
  rw [show 576 = 26 + 550 by decide, pluckerChunk_add, Nat.zero_add, shapeUG366_118_117_51_12_1]
  rw [show 550 = 26 + 524 by decide, pluckerChunk_add, Nat.zero_add, shapeUG366_118_117_51_12_2]
  rw [show 524 = 26 + 498 by decide, pluckerChunk_add, Nat.zero_add, shapeUG366_118_117_51_12_3]
  rw [show 498 = 26 + 472 by decide, pluckerChunk_add, Nat.zero_add, shapeUG366_118_117_51_12_4]
  rw [show 472 = 26 + 446 by decide, pluckerChunk_add, Nat.zero_add, shapeUG366_118_117_51_12_5]
  rw [show 446 = 26 + 420 by decide, pluckerChunk_add, Nat.zero_add, shapeUG366_118_117_51_12_6]
  rw [show 420 = 26 + 394 by decide, pluckerChunk_add, Nat.zero_add, shapeUG366_118_117_51_12_7]
  rw [show 394 = 26 + 368 by decide, pluckerChunk_add, Nat.zero_add, shapeUG366_118_117_51_12_8]
  rw [show 368 = 26 + 342 by decide, pluckerChunk_add, Nat.zero_add, shapeUG366_118_117_51_12_9]
  rw [show 342 = 26 + 316 by decide, pluckerChunk_add, Nat.zero_add, shapeUG366_118_117_51_12_10]
  rw [show 316 = 26 + 290 by decide, pluckerChunk_add, Nat.zero_add, shapeUG366_118_117_51_12_11]
  rw [show 290 = 26 + 264 by decide, pluckerChunk_add, Nat.zero_add, shapeUG366_118_117_51_12_12]
  rw [show 264 = 26 + 238 by decide, pluckerChunk_add, Nat.zero_add, shapeUG366_118_117_51_12_13]
  rw [show 238 = 26 + 212 by decide, pluckerChunk_add, Nat.zero_add, shapeUG366_118_117_51_12_14]
  rw [show 212 = 26 + 186 by decide, pluckerChunk_add, Nat.zero_add, shapeUG366_118_117_51_12_15]
  rw [show 186 = 26 + 160 by decide, pluckerChunk_add, Nat.zero_add, shapeUG366_118_117_51_12_16]
  rw [show 160 = 26 + 134 by decide, pluckerChunk_add, Nat.zero_add, shapeUG366_118_117_51_12_17]
  rw [show 134 = 26 + 108 by decide, pluckerChunk_add, Nat.zero_add, shapeUG366_118_117_51_12_18]
  rw [show 108 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, shapeUG366_118_117_51_12_19]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, shapeUG366_118_117_51_12_20]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, shapeUG366_118_117_51_12_21]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, shapeUG366_118_117_51_12_22]
  exact shapeUG366_118_117_51_12_23

end Koala7000.MiddleBanks
