import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

theorem shapeStats361_116_116_57 : triStatsFast 361 116 116 57 = (1057920, 220624750, 79608364) := by decide +kernel

private theorem shapeRank265_361_116_116_57_0 : triRankChunk 265 116 116 57 70 292 0 = 954198 := by decide +kernel
private theorem shapeRank265_361_116_116_57_1 : triRankChunk 265 116 116 57 70 222 954198 = 7908379 := by decide +kernel
private theorem shapeRank265_361_116_116_57_2 : triRankChunk 265 116 116 57 70 152 7908379 = 27457489 := by decide +kernel
private theorem shapeRank265_361_116_116_57_3 : triRankChunk 265 116 116 57 70 82 27457489 = 62384378 := by decide +kernel
private theorem shapeRank265_361_116_116_57_4 : triRankChunk 265 116 116 57 70 12 62384378 = 80876286 := by decide +kernel
private theorem shapeRank265_361_116_116_57_5 : triRankChunk 265 116 116 57 12 0 80876286 = 80969743 := by decide +kernel
theorem shapeRank265_361_116_116_57 : triRankFastB 265 361 116 116 57 = 80969743 := by
  apply triRankFastB_of_chunk
  rw [show 361 + 1 = 70 + 292 by decide, triRankChunk_add, Nat.zero_add, shapeRank265_361_116_116_57_0]
  rw [show 292 = 70 + 222 by decide, triRankChunk_add, Nat.zero_add, shapeRank265_361_116_116_57_1]
  rw [show 222 = 70 + 152 by decide, triRankChunk_add, Nat.zero_add, shapeRank265_361_116_116_57_2]
  rw [show 152 = 70 + 82 by decide, triRankChunk_add, Nat.zero_add, shapeRank265_361_116_116_57_3]
  rw [show 82 = 70 + 12 by decide, triRankChunk_add, Nat.zero_add, shapeRank265_361_116_116_57_4]
  exact shapeRank265_361_116_116_57_5

private def cML_shapeUG361_116_116_57_4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1769, 1827, 1884, 1940, 1995, 2049, 2102, 2154, 2205, 2255, 2304, 2352, 2399, 2445, 2490, 2534, 2577, 2619, 2660, 2700, 2739, 2777, 2814, 2850, 2885, 2919, 2952, 2984, 3015, 3045, 3074, 3102, 3129, 3155, 3180, 3204, 3227, 3249, 3270, 3290, 3309, 3327, 3344, 3360, 3375, 3389, 3402, 3414, 3425, 3435, 3444, 3452, 3459, 3465, 3470, 3474, 3477, 3479]
private def rIL_shapeUG361_116_116_57_4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266, 1302, 1339, 1376, 1414, 1452, 1491, 1530, 1570, 1610, 1651, 1692, 1734, 1776, 1819, 1862, 1906, 1950, 1995, 2040, 2086, 2132, 2179, 2226, 2274, 2322, 2371, 2420, 2470, 2520, 2571, 2622, 2674, 2726, 2779, 2832, 2886, 2940, 2995, 3050, 3106, 3162, 3219, 3276, 3334, 3392, 3451]
private theorem cMF_shapeUG361_116_116_57_4 : cFastB 116 116 57 477 116 116 = 3480 := by decide +kernel
private theorem root_shapeUG361_116_116_57_4 : Nat.sqrt 3480 = 58 := by decide +kernel
private theorem cm_shapeUG361_116_116_57_4 : buildCMid 116 116 57 477 (nmin (361 + 1) 116) 0 = cML_shapeUG361_116_116_57_4 := by decide +kernel
private theorem rl_shapeUG361_116_116_57_4 : buildRInf 4 3480 200 1 = rIL_shapeUG361_116_116_57_4 := by decide +kernel
private theorem shapeUG361_116_116_57_4_0 : pluckerChunk 361 116 116 57 477 4 58 cML_shapeUG361_116_116_57_4 rIL_shapeUG361_116_116_57_4 3480 26 567 0 0 = (598010, 4079550) := by decide +kernel
private theorem shapeUG361_116_116_57_4_1 : pluckerChunk 361 116 116 57 477 4 58 cML_shapeUG361_116_116_57_4 rIL_shapeUG361_116_116_57_4 3480 26 541 598010 4079550 = (4259070, 38343903) := by decide +kernel
private theorem shapeUG361_116_116_57_4_2 : pluckerChunk 361 116 116 57 477 4 58 cML_shapeUG361_116_116_57_4 rIL_shapeUG361_116_116_57_4 3480 26 515 4259070 38343903 = (13481169, 151114764) := by decide +kernel
private theorem shapeUG361_116_116_57_4_3 : pluckerChunk 361 116 116 57 477 4 58 cML_shapeUG361_116_116_57_4 rIL_shapeUG361_116_116_57_4 3480 26 489 13481169 151114764 = (30343401, 407757408) := by decide +kernel
private theorem shapeUG361_116_116_57_4_4 : pluckerChunk 361 116 116 57 477 4 58 cML_shapeUG361_116_116_57_4 rIL_shapeUG361_116_116_57_4 3480 26 463 30343401 407757408 = (54991397, 885484547) := by decide +kernel
private theorem shapeUG361_116_116_57_4_5 : pluckerChunk 361 116 116 57 477 4 58 cML_shapeUG361_116_116_57_4 rIL_shapeUG361_116_116_57_4 3480 26 437 54991397 885484547 = (79687929, 1658321985) := by decide +kernel
private theorem shapeUG361_116_116_57_4_6 : pluckerChunk 361 116 116 57 477 4 58 cML_shapeUG361_116_116_57_4 rIL_shapeUG361_116_116_57_4 3480 26 411 79687929 1658321985 = (102745685, 2788263984) := by decide +kernel
private theorem shapeUG361_116_116_57_4_7 : pluckerChunk 361 116 116 57 477 4 58 cML_shapeUG361_116_116_57_4 rIL_shapeUG361_116_116_57_4 3480 26 385 102745685 2788263984 = (123737032, 4289320565) := by decide +kernel
private theorem shapeUG361_116_116_57_4_8 : pluckerChunk 361 116 116 57 477 4 58 cML_shapeUG361_116_116_57_4 rIL_shapeUG361_116_116_57_4 3480 26 359 123737032 4289320565 = (142430438, 6097648463) := by decide +kernel
private theorem shapeUG361_116_116_57_4_9 : pluckerChunk 361 116 116 57 477 4 58 cML_shapeUG361_116_116_57_4 rIL_shapeUG361_116_116_57_4 3480 26 333 142430438 6097648463 = (158772478, 8101588453) := by decide +kernel
private theorem shapeUG361_116_116_57_4_10 : pluckerChunk 361 116 116 57 477 4 58 cML_shapeUG361_116_116_57_4 rIL_shapeUG361_116_116_57_4 3480 26 307 158772478 8101588453 = (172762038, 10178996123) := by decide +kernel
private theorem shapeUG361_116_116_57_4_11 : pluckerChunk 361 116 116 57 477 4 58 cML_shapeUG361_116_116_57_4 rIL_shapeUG361_116_116_57_4 3480 26 281 172762038 10178996123 = (184399118, 12207542513) := by decide +kernel
private theorem shapeUG361_116_116_57_4_12 : pluckerChunk 361 116 116 57 477 4 58 cML_shapeUG361_116_116_57_4 rIL_shapeUG361_116_116_57_4 3480 26 255 184399118 12207542513 = (193683718, 14064898663) := by decide +kernel
private theorem shapeUG361_116_116_57_4_13 : pluckerChunk 361 116 116 57 477 4 58 cML_shapeUG361_116_116_57_4 rIL_shapeUG361_116_116_57_4 3480 26 229 193683718 14064898663 = (200615987, 15628771373) := by decide +kernel
private theorem shapeUG361_116_116_57_4_14 : pluckerChunk 361 116 116 57 477 4 58 cML_shapeUG361_116_116_57_4 rIL_shapeUG361_116_116_57_4 3480 26 203 200615987 15628771373 = (205242193, 16789115983) := by decide +kernel
private theorem shapeUG361_116_116_57_4_15 : pluckerChunk 361 116 116 57 477 4 58 cML_shapeUG361_116_116_57_4 rIL_shapeUG361_116_116_57_4 3480 26 177 205242193 16789115983 = (207812683, 17498428982) := by decide +kernel
private theorem shapeUG361_116_116_57_4_16 : pluckerChunk 361 116 116 57 477 4 58 cML_shapeUG361_116_116_57_4 rIL_shapeUG361_116_116_57_4 3480 26 151 207812683 17498428982 = (208810797, 17799645361) := by decide +kernel
private theorem shapeUG361_116_116_57_4_17 : pluckerChunk 361 116 116 57 477 4 58 cML_shapeUG361_116_116_57_4 rIL_shapeUG361_116_116_57_4 3480 26 125 208810797 17799645361 = (208948333, 17844799126) := by decide +kernel
private theorem shapeUG361_116_116_57_4_18 : pluckerChunk 361 116 116 57 477 4 58 cML_shapeUG361_116_116_57_4 rIL_shapeUG361_116_116_57_4 3480 26 99 208948333 17844799126 = (208948333, 17844799126) := by decide +kernel
private theorem shapeUG361_116_116_57_4_19 : pluckerChunk 361 116 116 57 477 4 58 cML_shapeUG361_116_116_57_4 rIL_shapeUG361_116_116_57_4 3480 26 73 208948333 17844799126 = (208948333, 17844799126) := by decide +kernel
private theorem shapeUG361_116_116_57_4_20 : pluckerChunk 361 116 116 57 477 4 58 cML_shapeUG361_116_116_57_4 rIL_shapeUG361_116_116_57_4 3480 26 47 208948333 17844799126 = (208948333, 17844799126) := by decide +kernel
private theorem shapeUG361_116_116_57_4_21 : pluckerChunk 361 116 116 57 477 4 58 cML_shapeUG361_116_116_57_4 rIL_shapeUG361_116_116_57_4 3480 26 21 208948333 17844799126 = (208948333, 17844799126) := by decide +kernel
private theorem shapeUG361_116_116_57_4_22 : pluckerChunk 361 116 116 57 477 4 58 cML_shapeUG361_116_116_57_4 rIL_shapeUG361_116_116_57_4 3480 21 0 208948333 17844799126 = (208948333, 17844799126) := by decide +kernel
theorem shapeUG361_116_116_57_4 : pluckerUGFast 361 116 116 57 477 4 = (208948333, 17844799126) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG361_116_116_57_4 root_shapeUG361_116_116_57_4 cm_shapeUG361_116_116_57_4 rl_shapeUG361_116_116_57_4
  rw [show 116 + 477 = 26 + 567 by decide, pluckerChunk_add, Nat.zero_add, shapeUG361_116_116_57_4_0]
  rw [show 567 = 26 + 541 by decide, pluckerChunk_add, Nat.zero_add, shapeUG361_116_116_57_4_1]
  rw [show 541 = 26 + 515 by decide, pluckerChunk_add, Nat.zero_add, shapeUG361_116_116_57_4_2]
  rw [show 515 = 26 + 489 by decide, pluckerChunk_add, Nat.zero_add, shapeUG361_116_116_57_4_3]
  rw [show 489 = 26 + 463 by decide, pluckerChunk_add, Nat.zero_add, shapeUG361_116_116_57_4_4]
  rw [show 463 = 26 + 437 by decide, pluckerChunk_add, Nat.zero_add, shapeUG361_116_116_57_4_5]
  rw [show 437 = 26 + 411 by decide, pluckerChunk_add, Nat.zero_add, shapeUG361_116_116_57_4_6]
  rw [show 411 = 26 + 385 by decide, pluckerChunk_add, Nat.zero_add, shapeUG361_116_116_57_4_7]
  rw [show 385 = 26 + 359 by decide, pluckerChunk_add, Nat.zero_add, shapeUG361_116_116_57_4_8]
  rw [show 359 = 26 + 333 by decide, pluckerChunk_add, Nat.zero_add, shapeUG361_116_116_57_4_9]
  rw [show 333 = 26 + 307 by decide, pluckerChunk_add, Nat.zero_add, shapeUG361_116_116_57_4_10]
  rw [show 307 = 26 + 281 by decide, pluckerChunk_add, Nat.zero_add, shapeUG361_116_116_57_4_11]
  rw [show 281 = 26 + 255 by decide, pluckerChunk_add, Nat.zero_add, shapeUG361_116_116_57_4_12]
  rw [show 255 = 26 + 229 by decide, pluckerChunk_add, Nat.zero_add, shapeUG361_116_116_57_4_13]
  rw [show 229 = 26 + 203 by decide, pluckerChunk_add, Nat.zero_add, shapeUG361_116_116_57_4_14]
  rw [show 203 = 26 + 177 by decide, pluckerChunk_add, Nat.zero_add, shapeUG361_116_116_57_4_15]
  rw [show 177 = 26 + 151 by decide, pluckerChunk_add, Nat.zero_add, shapeUG361_116_116_57_4_16]
  rw [show 151 = 26 + 125 by decide, pluckerChunk_add, Nat.zero_add, shapeUG361_116_116_57_4_17]
  rw [show 125 = 26 + 99 by decide, pluckerChunk_add, Nat.zero_add, shapeUG361_116_116_57_4_18]
  rw [show 99 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, shapeUG361_116_116_57_4_19]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, shapeUG361_116_116_57_4_20]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, shapeUG361_116_116_57_4_21]
  exact shapeUG361_116_116_57_4_22

end Koala7000.MiddleBanks
