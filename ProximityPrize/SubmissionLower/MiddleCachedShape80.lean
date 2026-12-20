import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

theorem shapeStats416_135_135_64 : triStatsFast 416 135 135 64 = (1635660, 393586440, 143086320) := by decide +kernel

private theorem shapeRank306_416_135_135_64_0 : triRankChunk 306 135 135 64 70 347 0 = 1186275 := by decide +kernel
private theorem shapeRank306_416_135_135_64_1 : triRankChunk 306 135 135 64 70 277 1186275 = 9356364 := by decide +kernel
private theorem shapeRank306_416_135_135_64_2 : triRankChunk 306 135 135 64 70 207 9356364 = 32276855 := by decide +kernel
private theorem shapeRank306_416_135_135_64_3 : triRankChunk 306 135 135 64 70 137 32276855 = 76366394 := by decide +kernel
private theorem shapeRank306_416_135_135_64_4 : triRankChunk 306 135 135 64 70 67 76366394 = 131197014 := by decide +kernel
private theorem shapeRank306_416_135_135_64_5 : triRankChunk 306 135 135 64 67 0 131197014 = 144635114 := by decide +kernel
theorem shapeRank306_416_135_135_64 : triRankFastB 306 416 135 135 64 = 144635114 := by
  apply triRankFastB_of_chunk
  rw [show 416 + 1 = 70 + 347 by decide, triRankChunk_add, Nat.zero_add, shapeRank306_416_135_135_64_0]
  rw [show 347 = 70 + 277 by decide, triRankChunk_add, Nat.zero_add, shapeRank306_416_135_135_64_1]
  rw [show 277 = 70 + 207 by decide, triRankChunk_add, Nat.zero_add, shapeRank306_416_135_135_64_2]
  rw [show 207 = 70 + 137 by decide, triRankChunk_add, Nat.zero_add, shapeRank306_416_135_135_64_3]
  rw [show 137 = 70 + 67 by decide, triRankChunk_add, Nat.zero_add, shapeRank306_416_135_135_64_4]
  exact shapeRank306_416_135_135_64_5

private def cML_shapeUG416_135_135_64_12 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2080, 2145, 2210, 2275, 2340, 2405, 2470, 2535, 2600, 2664, 2727, 2789, 2850, 2910, 2969, 3027, 3084, 3140, 3195, 3249, 3302, 3354, 3405, 3455, 3504, 3552, 3599, 3645, 3690, 3734, 3777, 3819, 3860, 3900, 3939, 3977, 4014, 4050, 4085, 4119, 4152, 4184, 4215, 4245, 4274, 4302, 4329, 4355, 4380, 4404, 4427, 4449, 4470, 4490, 4509, 4527, 4544, 4560, 4575, 4589, 4602, 4614, 4625, 4635, 4644, 4652, 4659, 4665, 4670, 4674, 4677, 4679]
private def rIL_shapeUG416_135_135_64_12 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442, 468, 495, 522, 550, 578, 607, 636, 666, 696, 727, 758, 790, 822, 855, 888, 922, 956, 991, 1026, 1062, 1098, 1135, 1172, 1210, 1248, 1287, 1326, 1366, 1406, 1447, 1488, 1530, 1572, 1615, 1658, 1702, 1746, 1791, 1836, 1882, 1928, 1975, 2022, 2070, 2118, 2167, 2216, 2266, 2316, 2367, 2418, 2470, 2522, 2575, 2628, 2682, 2736, 2791, 2846, 2902, 2958, 3015, 3072, 3130, 3188, 3247, 3306, 3366, 3426, 3487, 3548, 3610, 3672, 3735, 3798, 3862, 3926, 3991, 4056, 4122, 4188, 4255, 4322, 4390, 4458, 4527, 4596, 4666]
private theorem cMF_shapeUG416_135_135_64_12 : cFastB 135 135 64 551 135 135 = 4680 := by decide +kernel
private theorem root_shapeUG416_135_135_64_12 : Nat.sqrt 4680 = 68 := by decide +kernel
private theorem cm_shapeUG416_135_135_64_12 : buildCMid 135 135 64 551 (nmin (416 + 1) 135) 0 = cML_shapeUG416_135_135_64_12 := by decide +kernel
private theorem rl_shapeUG416_135_135_64_12 : buildRInf 12 4680 200 1 = rIL_shapeUG416_135_135_64_12 := by decide +kernel
private theorem shapeUG416_135_135_64_12_0 : pluckerChunk 416 135 135 64 551 12 68 cML_shapeUG416_135_135_64_12 rIL_shapeUG416_135_135_64_12 4680 26 660 0 0 = (679273, 10067441) := by decide +kernel
private theorem shapeUG416_135_135_64_12_1 : pluckerChunk 416 135 135 64 551 12 68 cML_shapeUG416_135_135_64_12 rIL_shapeUG416_135_135_64_12 4680 26 634 679273 10067441 = (4858461, 82587921) := by decide +kernel
private theorem shapeUG416_135_135_64_12_2 : pluckerChunk 416 135 135 64 551 12 68 cML_shapeUG416_135_135_64_12 rIL_shapeUG416_135_135_64_12 4680 26 608 4858461 82587921 = (15448589, 296605993) := by decide +kernel
private theorem shapeUG416_135_135_64_12_3 : pluckerChunk 416 135 135 64 551 12 68 cML_shapeUG416_135_135_64_12 rIL_shapeUG416_135_135_64_12 4680 26 582 15448589 296605993 = (34941787, 748438281) := by decide +kernel
private theorem shapeUG416_135_135_64_12_4 : pluckerChunk 416 135 135 64 551 12 68 cML_shapeUG416_135_135_64_12 rIL_shapeUG416_135_135_64_12 4680 26 556 34941787 748438281 = (65411291, 1547602605) := by decide +kernel
private theorem shapeUG416_135_135_64_12_5 : pluckerChunk 416 135 135 64 551 12 68 cML_shapeUG416_135_135_64_12 rIL_shapeUG416_135_135_64_12 4680 26 530 65411291 1547602605 = (103732941, 2804745313) := by decide +kernel
private theorem shapeUG416_135_135_64_12_6 : pluckerChunk 416 135 135 64 551 12 68 cML_shapeUG416_135_135_64_12 rIL_shapeUG416_135_135_64_12 4680 26 504 103732941 2804745313 = (140296058, 4604526975) := by decide +kernel
private theorem shapeUG416_135_135_64_12_7 : pluckerChunk 416 135 135 64 551 12 68 cML_shapeUG416_135_135_64_12 rIL_shapeUG416_135_135_64_12 4680 26 478 140296058 4604526975 = (174267014, 6989410421) := by decide +kernel
private theorem shapeUG416_135_135_64_12_8 : pluckerChunk 416 135 135 64 551 12 68 cML_shapeUG416_135_135_64_12 rIL_shapeUG416_135_135_64_12 4680 26 452 174267014 6989410421 = (205281402, 9913261977) := by decide +kernel
private theorem shapeUG416_135_135_64_12_9 : pluckerChunk 416 135 135 64 551 12 68 cML_shapeUG416_135_135_64_12 rIL_shapeUG416_135_135_64_12 4680 26 426 205281402 9913261977 = (233158509, 13257742972) := by decide +kernel
private theorem shapeUG416_135_135_64_12_10 : pluckerChunk 416 135 135 64 551 12 68 cML_shapeUG416_135_135_64_12 rIL_shapeUG416_135_135_64_12 4680 26 400 233158509 13257742972 = (257871951, 16863869834) := by decide +kernel
private theorem shapeUG416_135_135_64_12_11 : pluckerChunk 416 135 135 64 551 12 68 cML_shapeUG416_135_135_64_12 rIL_shapeUG416_135_135_64_12 4680 26 374 257871951 16863869834 = (279421713, 20567133840) := by decide +kernel
private theorem shapeUG416_135_135_64_12_12 : pluckerChunk 416 135 135 64 551 12 68 cML_shapeUG416_135_135_64_12 rIL_shapeUG416_135_135_64_12 4680 26 348 279421713 20567133840 = (297807795, 24203023630) := by decide +kernel
private theorem shapeUG416_135_135_64_12_13 : pluckerChunk 416 135 135 64 551 12 68 cML_shapeUG416_135_135_64_12 rIL_shapeUG416_135_135_64_12 4680 26 322 297807795 24203023630 = (313030197, 27607027844) := by decide +kernel
private theorem shapeUG416_135_135_64_12_14 : pluckerChunk 416 135 135 64 551 12 68 cML_shapeUG416_135_135_64_12 rIL_shapeUG416_135_135_64_12 4680 26 296 313030197 27607027844 = (325088919, 30614635122) := by decide +kernel
private theorem shapeUG416_135_135_64_12_15 : pluckerChunk 416 135 135 64 551 12 68 cML_shapeUG416_135_135_64_12 rIL_shapeUG416_135_135_64_12 4680 26 270 325088919 30614635122 = (333985257, 33061708396) := by decide +kernel
private theorem shapeUG416_135_135_64_12_16 : pluckerChunk 416 135 135 64 551 12 68 cML_shapeUG416_135_135_64_12 rIL_shapeUG416_135_135_64_12 4680 26 244 333985257 33061708396 = (339828094, 34817758704) := by decide +kernel
private theorem shapeUG416_135_135_64_12_17 : pluckerChunk 416 135 135 64 551 12 68 cML_shapeUG416_135_135_64_12 rIL_shapeUG416_135_135_64_12 4680 26 218 339828094 34817758704 = (343038756, 35865134828) := by decide +kernel
private theorem shapeUG416_135_135_64_12_18 : pluckerChunk 416 135 135 64 551 12 68 cML_shapeUG416_135_135_64_12 rIL_shapeUG416_135_135_64_12 4680 26 192 343038756 35865134828 = (344285131, 36305125827) := by decide +kernel
private theorem shapeUG416_135_135_64_12_19 : pluckerChunk 416 135 135 64 551 12 68 cML_shapeUG416_135_135_64_12 rIL_shapeUG416_135_135_64_12 4680 26 166 344285131 36305125827 = (344463595, 36373090418) := by decide +kernel
private theorem shapeUG416_135_135_64_12_20 : pluckerChunk 416 135 135 64 551 12 68 cML_shapeUG416_135_135_64_12 rIL_shapeUG416_135_135_64_12 4680 26 140 344463595 36373090418 = (344463595, 36373090418) := by decide +kernel
private theorem shapeUG416_135_135_64_12_21 : pluckerChunk 416 135 135 64 551 12 68 cML_shapeUG416_135_135_64_12 rIL_shapeUG416_135_135_64_12 4680 26 114 344463595 36373090418 = (344463595, 36373090418) := by decide +kernel
private theorem shapeUG416_135_135_64_12_22 : pluckerChunk 416 135 135 64 551 12 68 cML_shapeUG416_135_135_64_12 rIL_shapeUG416_135_135_64_12 4680 26 88 344463595 36373090418 = (344463595, 36373090418) := by decide +kernel
private theorem shapeUG416_135_135_64_12_23 : pluckerChunk 416 135 135 64 551 12 68 cML_shapeUG416_135_135_64_12 rIL_shapeUG416_135_135_64_12 4680 26 62 344463595 36373090418 = (344463595, 36373090418) := by decide +kernel
private theorem shapeUG416_135_135_64_12_24 : pluckerChunk 416 135 135 64 551 12 68 cML_shapeUG416_135_135_64_12 rIL_shapeUG416_135_135_64_12 4680 26 36 344463595 36373090418 = (344463595, 36373090418) := by decide +kernel
private theorem shapeUG416_135_135_64_12_25 : pluckerChunk 416 135 135 64 551 12 68 cML_shapeUG416_135_135_64_12 rIL_shapeUG416_135_135_64_12 4680 26 10 344463595 36373090418 = (344463595, 36373090418) := by decide +kernel
private theorem shapeUG416_135_135_64_12_26 : pluckerChunk 416 135 135 64 551 12 68 cML_shapeUG416_135_135_64_12 rIL_shapeUG416_135_135_64_12 4680 10 0 344463595 36373090418 = (344463595, 36373090418) := by decide +kernel
theorem shapeUG416_135_135_64_12 : pluckerUGFast 416 135 135 64 551 12 = (344463595, 36373090418) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG416_135_135_64_12 root_shapeUG416_135_135_64_12 cm_shapeUG416_135_135_64_12 rl_shapeUG416_135_135_64_12
  rw [show 135 + 551 = 26 + 660 by decide, pluckerChunk_add, Nat.zero_add, shapeUG416_135_135_64_12_0]
  rw [show 660 = 26 + 634 by decide, pluckerChunk_add, Nat.zero_add, shapeUG416_135_135_64_12_1]
  rw [show 634 = 26 + 608 by decide, pluckerChunk_add, Nat.zero_add, shapeUG416_135_135_64_12_2]
  rw [show 608 = 26 + 582 by decide, pluckerChunk_add, Nat.zero_add, shapeUG416_135_135_64_12_3]
  rw [show 582 = 26 + 556 by decide, pluckerChunk_add, Nat.zero_add, shapeUG416_135_135_64_12_4]
  rw [show 556 = 26 + 530 by decide, pluckerChunk_add, Nat.zero_add, shapeUG416_135_135_64_12_5]
  rw [show 530 = 26 + 504 by decide, pluckerChunk_add, Nat.zero_add, shapeUG416_135_135_64_12_6]
  rw [show 504 = 26 + 478 by decide, pluckerChunk_add, Nat.zero_add, shapeUG416_135_135_64_12_7]
  rw [show 478 = 26 + 452 by decide, pluckerChunk_add, Nat.zero_add, shapeUG416_135_135_64_12_8]
  rw [show 452 = 26 + 426 by decide, pluckerChunk_add, Nat.zero_add, shapeUG416_135_135_64_12_9]
  rw [show 426 = 26 + 400 by decide, pluckerChunk_add, Nat.zero_add, shapeUG416_135_135_64_12_10]
  rw [show 400 = 26 + 374 by decide, pluckerChunk_add, Nat.zero_add, shapeUG416_135_135_64_12_11]
  rw [show 374 = 26 + 348 by decide, pluckerChunk_add, Nat.zero_add, shapeUG416_135_135_64_12_12]
  rw [show 348 = 26 + 322 by decide, pluckerChunk_add, Nat.zero_add, shapeUG416_135_135_64_12_13]
  rw [show 322 = 26 + 296 by decide, pluckerChunk_add, Nat.zero_add, shapeUG416_135_135_64_12_14]
  rw [show 296 = 26 + 270 by decide, pluckerChunk_add, Nat.zero_add, shapeUG416_135_135_64_12_15]
  rw [show 270 = 26 + 244 by decide, pluckerChunk_add, Nat.zero_add, shapeUG416_135_135_64_12_16]
  rw [show 244 = 26 + 218 by decide, pluckerChunk_add, Nat.zero_add, shapeUG416_135_135_64_12_17]
  rw [show 218 = 26 + 192 by decide, pluckerChunk_add, Nat.zero_add, shapeUG416_135_135_64_12_18]
  rw [show 192 = 26 + 166 by decide, pluckerChunk_add, Nat.zero_add, shapeUG416_135_135_64_12_19]
  rw [show 166 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, shapeUG416_135_135_64_12_20]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, shapeUG416_135_135_64_12_21]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, shapeUG416_135_135_64_12_22]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, shapeUG416_135_135_64_12_23]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, shapeUG416_135_135_64_12_24]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, shapeUG416_135_135_64_12_25]
  exact shapeUG416_135_135_64_12_26

end Koala7000.MiddleBanks
