import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

theorem shapeStats362_117_117_54 : triStatsFast 362 117 117 54 = (1071840, 224310240, 81113340) := by decide +kernel

private theorem shapeRank266_362_117_117_54_0 : triRankChunk 266 117 117 54 70 293 0 = 991502 := by decide +kernel
private theorem shapeRank266_362_117_117_54_1 : triRankChunk 266 117 117 54 70 223 991502 = 8065706 := by decide +kernel
private theorem shapeRank266_362_117_117_54_2 : triRankChunk 266 117 117 54 70 153 8065706 = 27857056 := by decide +kernel
private theorem shapeRank266_362_117_117_54_3 : triRankChunk 266 117 117 54 70 83 27857056 = 63199751 := by decide +kernel
private theorem shapeRank266_362_117_117_54_4 : triRankChunk 266 117 117 54 70 13 63199751 = 82256131 := by decide +kernel
private theorem shapeRank266_362_117_117_54_5 : triRankChunk 266 117 117 54 13 0 82256131 = 82373066 := by decide +kernel
theorem shapeRank266_362_117_117_54 : triRankFastB 266 362 117 117 54 = 82373066 := by
  apply triRankFastB_of_chunk
  rw [show 362 + 1 = 70 + 293 by decide, triRankChunk_add, Nat.zero_add, shapeRank266_362_117_117_54_0]
  rw [show 293 = 70 + 223 by decide, triRankChunk_add, Nat.zero_add, shapeRank266_362_117_117_54_1]
  rw [show 223 = 70 + 153 by decide, triRankChunk_add, Nat.zero_add, shapeRank266_362_117_117_54_2]
  rw [show 153 = 70 + 83 by decide, triRankChunk_add, Nat.zero_add, shapeRank266_362_117_117_54_3]
  rw [show 83 = 70 + 13 by decide, triRankChunk_add, Nat.zero_add, shapeRank266_362_117_117_54_4]
  exact shapeRank266_362_117_117_54_5

private def cML_shapeUG362_117_117_54_10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1595, 1650, 1705, 1760, 1815, 1870, 1925, 1980, 2035, 2089, 2142, 2194, 2245, 2295, 2344, 2392, 2439, 2485, 2530, 2574, 2617, 2659, 2700, 2740, 2779, 2817, 2854, 2890, 2925, 2959, 2992, 3024, 3055, 3085, 3114, 3142, 3169, 3195, 3220, 3244, 3267, 3289, 3310, 3330, 3349, 3367, 3384, 3400, 3415, 3429, 3442, 3454, 3465, 3475, 3484, 3492, 3499, 3505, 3510, 3514, 3517, 3519]
private def rIL_shapeUG362_117_117_54_10 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276, 297, 319, 341, 364, 387, 411, 435, 460, 485, 511, 537, 564, 591, 619, 647, 676, 705, 735, 765, 796, 827, 859, 891, 924, 957, 991, 1025, 1060, 1095, 1131, 1167, 1204, 1241, 1279, 1317, 1356, 1395, 1435, 1475, 1516, 1557, 1599, 1641, 1684, 1727, 1771, 1815, 1860, 1905, 1951, 1997, 2044, 2091, 2139, 2187, 2236, 2285, 2335, 2385, 2436, 2487, 2539, 2591, 2644, 2697, 2751, 2805, 2860, 2915, 2971, 3027, 3084, 3141, 3199, 3257, 3316, 3375, 3435, 3495]
private theorem cMF_shapeUG362_117_117_54_10 : cFastB 117 117 54 479 117 117 = 3520 := by decide +kernel
private theorem root_shapeUG362_117_117_54_10 : Nat.sqrt 3520 = 59 := by decide +kernel
private theorem cm_shapeUG362_117_117_54_10 : buildCMid 117 117 54 479 (nmin (362 + 1) 117) 0 = cML_shapeUG362_117_117_54_10 := by decide +kernel
private theorem rl_shapeUG362_117_117_54_10 : buildRInf 10 3520 200 1 = rIL_shapeUG362_117_117_54_10 := by decide +kernel
private theorem shapeUG362_117_117_54_10_0 : pluckerChunk 362 117 117 54 479 10 59 cML_shapeUG362_117_117_54_10 rIL_shapeUG362_117_117_54_10 3520 26 570 0 0 = (589365, 7556835) := by decide +kernel
private theorem shapeUG362_117_117_54_10_1 : pluckerChunk 362 117 117 54 479 10 59 cML_shapeUG362_117_117_54_10 rIL_shapeUG362_117_117_54_10 3520 26 544 589365 7556835 = (4195305, 62943783) := by decide +kernel
private theorem shapeUG362_117_117_54_10_2 : pluckerChunk 362 117 117 54 479 10 59 cML_shapeUG362_117_117_54_10 rIL_shapeUG362_117_117_54_10 3520 26 518 4195305 62943783 = (13271869, 228415923) := by decide +kernel
private theorem shapeUG362_117_117_54_10_3 : pluckerChunk 362 117 117 54 479 10 59 cML_shapeUG362_117_117_54_10 rIL_shapeUG362_117_117_54_10 3520 26 492 13271869 228415923 = (29854211, 580377719) := by decide +kernel
private theorem shapeUG362_117_117_54_10_4 : pluckerChunk 362 117 117 54 479 10 59 cML_shapeUG362_117_117_54_10 rIL_shapeUG362_117_117_54_10 3520 26 466 29854211 580377719 = (54159171, 1203526622) := by decide +kernel
private theorem shapeUG362_117_117_54_10_5 : pluckerChunk 362 117 117 54 479 10 59 cML_shapeUG362_117_117_54_10 rIL_shapeUG362_117_117_54_10 3520 26 440 54159171 1203526622 = (78403055, 2168658783) := by decide +kernel
private theorem shapeUG362_117_117_54_10_6 : pluckerChunk 362 117 117 54 479 10 59 cML_shapeUG362_117_117_54_10 rIL_shapeUG362_117_117_54_10 3520 26 414 78403055 2168658783 = (100743602, 3514907164) := by decide +kernel
private theorem shapeUG362_117_117_54_10_7 : pluckerChunk 362 117 117 54 479 10 59 cML_shapeUG362_117_117_54_10 rIL_shapeUG362_117_117_54_10 3520 26 388 100743602 3514907164 = (120857053, 5211617716) := by decide +kernel
private theorem shapeUG362_117_117_54_10_8 : pluckerChunk 362 117 117 54 479 10 59 cML_shapeUG362_117_117_54_10 rIL_shapeUG362_117_117_54_10 3520 26 362 120857053 5211617716 = (138604393, 7166059296) := by decide +kernel
private theorem shapeUG362_117_117_54_10_9 : pluckerChunk 362 117 117 54 479 10 59 cML_shapeUG362_117_117_54_10 rIL_shapeUG362_117_117_54_10 3520 26 336 138604393 7166059296 = (153972213, 9256931196) := by decide +kernel
private theorem shapeUG362_117_117_54_10_10 : pluckerChunk 362 117 117 54 479 10 59 cML_shapeUG362_117_117_54_10 rIL_shapeUG362_117_117_54_10 3520 26 310 153972213 9256931196 = (166960513, 11360498376) := by decide +kernel
private theorem shapeUG362_117_117_54_10_11 : pluckerChunk 362 117 117 54 479 10 59 cML_shapeUG362_117_117_54_10 rIL_shapeUG362_117_117_54_10 3520 26 284 166960513 11360498376 = (177569293, 13353025796) := by decide +kernel
private theorem shapeUG362_117_117_54_10_12 : pluckerChunk 362 117 117 54 479 10 59 cML_shapeUG362_117_117_54_10 rIL_shapeUG362_117_117_54_10 3520 26 258 177569293 13353025796 = (185798553, 15110778416) := by decide +kernel
private theorem shapeUG362_117_117_54_10_13 : pluckerChunk 362 117 117 54 479 10 59 cML_shapeUG362_117_117_54_10 rIL_shapeUG362_117_117_54_10 3520 26 232 185798553 15110778416 = (191649589, 16510349911) := by decide +kernel
private theorem shapeUG362_117_117_54_10_14 : pluckerChunk 362 117 117 54 479 10 59 cML_shapeUG362_117_117_54_10 rIL_shapeUG362_117_117_54_10 3520 26 206 191649589 16510349911 = (195225083, 17456383637) := by decide +kernel
private theorem shapeUG362_117_117_54_10_15 : pluckerChunk 362 117 117 54 479 10 59 cML_shapeUG362_117_117_54_10 rIL_shapeUG362_117_117_54_10 3520 26 180 195225083 17456383637 = (196916734, 17947343632) := by decide +kernel
private theorem shapeUG362_117_117_54_10_16 : pluckerChunk 362 117 117 54 479 10 59 cML_shapeUG362_117_117_54_10 rIL_shapeUG362_117_117_54_10 3520 26 154 196916734 17947343632 = (197357278, 18086999143) := by decide +kernel
private theorem shapeUG362_117_117_54_10_17 : pluckerChunk 362 117 117 54 479 10 59 cML_shapeUG362_117_117_54_10 rIL_shapeUG362_117_117_54_10 3520 26 128 197357278 18086999143 = (197368423, 18090843343) := by decide +kernel
private theorem shapeUG362_117_117_54_10_18 : pluckerChunk 362 117 117 54 479 10 59 cML_shapeUG362_117_117_54_10 rIL_shapeUG362_117_117_54_10 3520 26 102 197368423 18090843343 = (197368423, 18090843343) := by decide +kernel
private theorem shapeUG362_117_117_54_10_19 : pluckerChunk 362 117 117 54 479 10 59 cML_shapeUG362_117_117_54_10 rIL_shapeUG362_117_117_54_10 3520 26 76 197368423 18090843343 = (197368423, 18090843343) := by decide +kernel
private theorem shapeUG362_117_117_54_10_20 : pluckerChunk 362 117 117 54 479 10 59 cML_shapeUG362_117_117_54_10 rIL_shapeUG362_117_117_54_10 3520 26 50 197368423 18090843343 = (197368423, 18090843343) := by decide +kernel
private theorem shapeUG362_117_117_54_10_21 : pluckerChunk 362 117 117 54 479 10 59 cML_shapeUG362_117_117_54_10 rIL_shapeUG362_117_117_54_10 3520 26 24 197368423 18090843343 = (197368423, 18090843343) := by decide +kernel
private theorem shapeUG362_117_117_54_10_22 : pluckerChunk 362 117 117 54 479 10 59 cML_shapeUG362_117_117_54_10 rIL_shapeUG362_117_117_54_10 3520 24 0 197368423 18090843343 = (197368423, 18090843343) := by decide +kernel
theorem shapeUG362_117_117_54_10 : pluckerUGFast 362 117 117 54 479 10 = (197368423, 18090843343) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG362_117_117_54_10 root_shapeUG362_117_117_54_10 cm_shapeUG362_117_117_54_10 rl_shapeUG362_117_117_54_10
  rw [show 117 + 479 = 26 + 570 by decide, pluckerChunk_add, Nat.zero_add, shapeUG362_117_117_54_10_0]
  rw [show 570 = 26 + 544 by decide, pluckerChunk_add, Nat.zero_add, shapeUG362_117_117_54_10_1]
  rw [show 544 = 26 + 518 by decide, pluckerChunk_add, Nat.zero_add, shapeUG362_117_117_54_10_2]
  rw [show 518 = 26 + 492 by decide, pluckerChunk_add, Nat.zero_add, shapeUG362_117_117_54_10_3]
  rw [show 492 = 26 + 466 by decide, pluckerChunk_add, Nat.zero_add, shapeUG362_117_117_54_10_4]
  rw [show 466 = 26 + 440 by decide, pluckerChunk_add, Nat.zero_add, shapeUG362_117_117_54_10_5]
  rw [show 440 = 26 + 414 by decide, pluckerChunk_add, Nat.zero_add, shapeUG362_117_117_54_10_6]
  rw [show 414 = 26 + 388 by decide, pluckerChunk_add, Nat.zero_add, shapeUG362_117_117_54_10_7]
  rw [show 388 = 26 + 362 by decide, pluckerChunk_add, Nat.zero_add, shapeUG362_117_117_54_10_8]
  rw [show 362 = 26 + 336 by decide, pluckerChunk_add, Nat.zero_add, shapeUG362_117_117_54_10_9]
  rw [show 336 = 26 + 310 by decide, pluckerChunk_add, Nat.zero_add, shapeUG362_117_117_54_10_10]
  rw [show 310 = 26 + 284 by decide, pluckerChunk_add, Nat.zero_add, shapeUG362_117_117_54_10_11]
  rw [show 284 = 26 + 258 by decide, pluckerChunk_add, Nat.zero_add, shapeUG362_117_117_54_10_12]
  rw [show 258 = 26 + 232 by decide, pluckerChunk_add, Nat.zero_add, shapeUG362_117_117_54_10_13]
  rw [show 232 = 26 + 206 by decide, pluckerChunk_add, Nat.zero_add, shapeUG362_117_117_54_10_14]
  rw [show 206 = 26 + 180 by decide, pluckerChunk_add, Nat.zero_add, shapeUG362_117_117_54_10_15]
  rw [show 180 = 26 + 154 by decide, pluckerChunk_add, Nat.zero_add, shapeUG362_117_117_54_10_16]
  rw [show 154 = 26 + 128 by decide, pluckerChunk_add, Nat.zero_add, shapeUG362_117_117_54_10_17]
  rw [show 128 = 26 + 102 by decide, pluckerChunk_add, Nat.zero_add, shapeUG362_117_117_54_10_18]
  rw [show 102 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, shapeUG362_117_117_54_10_19]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, shapeUG362_117_117_54_10_20]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, shapeUG362_117_117_54_10_21]
  exact shapeUG362_117_117_54_10_22

end Koala7000.MiddleBanks
