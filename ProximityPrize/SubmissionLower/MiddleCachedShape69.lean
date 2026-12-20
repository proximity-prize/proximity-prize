import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

theorem shapeStats334_109_108_51 : triStatsFast 334 109 108 51 = (860348, 166326047, 60669506) := by decide +kernel

private theorem shapeRank246_334_109_108_51_0 : triRankChunk 246 109 108 51 70 265 0 = 981573 := by decide +kernel
private theorem shapeRank246_334_109_108_51_1 : triRankChunk 246 109 108 51 70 195 981573 = 7821287 := by decide +kernel
private theorem shapeRank246_334_109_108_51_2 : triRankChunk 246 109 108 51 70 125 7821287 = 26565685 := by decide +kernel
private theorem shapeRank246_334_109_108_51_3 : triRankChunk 246 109 108 51 70 55 26565685 = 55247086 := by decide +kernel
private theorem shapeRank246_334_109_108_51_4 : triRankChunk 246 109 108 51 55 0 55247086 = 61258091 := by decide +kernel
theorem shapeRank246_334_109_108_51 : triRankFastB 246 334 109 108 51 = 61258091 := by
  apply triRankFastB_of_chunk
  rw [show 334 + 1 = 70 + 265 by decide, triRankChunk_add, Nat.zero_add, shapeRank246_334_109_108_51_0]
  rw [show 265 = 70 + 195 by decide, triRankChunk_add, Nat.zero_add, shapeRank246_334_109_108_51_1]
  rw [show 195 = 70 + 125 by decide, triRankChunk_add, Nat.zero_add, shapeRank246_334_109_108_51_2]
  rw [show 125 = 70 + 55 by decide, triRankChunk_add, Nat.zero_add, shapeRank246_334_109_108_51_3]
  exact shapeRank246_334_109_108_51_4

private def cML_shapeUG334_109_108_51_4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1430, 1482, 1534, 1586, 1638, 1690, 1742, 1793, 1843, 1892, 1940, 1987, 2033, 2078, 2122, 2165, 2207, 2248, 2288, 2327, 2365, 2402, 2438, 2473, 2507, 2540, 2572, 2603, 2633, 2662, 2690, 2717, 2743, 2768, 2792, 2815, 2837, 2858, 2878, 2897, 2915, 2932, 2948, 2963, 2977, 2990, 3002, 3013, 3023, 3032, 3040, 3047, 3053, 3058, 3062, 3065]
private def rIL_shapeUG334_109_108_51_4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266, 1302, 1339, 1376, 1414, 1452, 1491, 1530, 1570, 1610, 1651, 1692, 1734, 1776, 1819, 1862, 1906, 1950, 1995, 2040, 2086, 2132, 2179, 2226, 2274, 2322, 2371, 2420, 2470, 2520, 2571, 2622, 2674, 2726, 2779, 2832, 2886, 2940, 2995, 3050]
private theorem cMF_shapeUG334_109_108_51_4 : cFastB 109 108 51 443 108 109 = 3067 := by decide +kernel
private theorem root_shapeUG334_109_108_51_4 : Nat.sqrt 3067 = 55 := by decide +kernel
private theorem cm_shapeUG334_109_108_51_4 : buildCMid 109 108 51 443 (nmin (334 + 1) 108) 0 = cML_shapeUG334_109_108_51_4 := by decide +kernel
private theorem rl_shapeUG334_109_108_51_4 : buildRInf 4 3067 200 1 = rIL_shapeUG334_109_108_51_4 := by decide +kernel
private theorem shapeUG334_109_108_51_4_0 : pluckerChunk 334 109 108 51 443 4 55 cML_shapeUG334_109_108_51_4 rIL_shapeUG334_109_108_51_4 3067 26 526 0 0 = (551327, 3761463) := by decide +kernel
private theorem shapeUG334_109_108_51_4_1 : pluckerChunk 334 109 108 51 443 4 55 cML_shapeUG334_109_108_51_4 rIL_shapeUG334_109_108_51_4 3067 26 500 551327 3761463 = (3914739, 35255373) := by decide +kernel
private theorem shapeUG334_109_108_51_4_2 : pluckerChunk 334 109 108 51 443 4 55 cML_shapeUG334_109_108_51_4 rIL_shapeUG334_109_108_51_4 3067 26 474 3914739 35255373 = (12350949, 138532467) := by decide +kernel
private theorem shapeUG334_109_108_51_4_3 : pluckerChunk 334 109 108 51 443 4 55 cML_shapeUG334_109_108_51_4 rIL_shapeUG334_109_108_51_4 3067 26 448 12350949 138532467 = (27701775, 372630651) := by decide +kernel
private theorem shapeUG334_109_108_51_4_4 : pluckerChunk 334 109 108 51 443 4 55 cML_shapeUG334_109_108_51_4 rIL_shapeUG334_109_108_51_4 3067 26 422 27701775 372630651 = (48245895, 804783324) := by decide +kernel
private theorem shapeUG334_109_108_51_4_5 : pluckerChunk 334 109 108 51 443 4 55 cML_shapeUG334_109_108_51_4 rIL_shapeUG334_109_108_51_4 3067 26 396 48245895 804783324 = (67805831, 1495708228) := by decide +kernel
private theorem shapeUG334_109_108_51_4_6 : pluckerChunk 334 109 108 51 443 4 55 cML_shapeUG334_109_108_51_4 rIL_shapeUG334_109_108_51_4 3067 26 370 67805831 1495708228 = (85751767, 2485444430) := by decide +kernel
private theorem shapeUG334_109_108_51_4_7 : pluckerChunk 334 109 108 51 443 4 55 cML_shapeUG334_109_108_51_4 rIL_shapeUG334_109_108_51_4 3067 26 344 85751767 2485444430 = (101757966, 3753172904) := by decide +kernel
private theorem shapeUG334_109_108_51_4_8 : pluckerChunk 334 109 108 51 443 4 55 cML_shapeUG334_109_108_51_4 rIL_shapeUG334_109_108_51_4 3067 26 318 101757966 3753172904 = (115701519, 5216510559) := by decide +kernel
private theorem shapeUG334_109_108_51_4_9 : pluckerChunk 334 109 108 51 443 4 55 cML_shapeUG334_109_108_51_4 rIL_shapeUG334_109_108_51_4 3067 26 292 115701519 5216510559 = (127571780, 6769412130) := by decide +kernel
private theorem shapeUG334_109_108_51_4_10 : pluckerChunk 334 109 108 51 443 4 55 cML_shapeUG334_109_108_51_4 rIL_shapeUG334_109_108_51_4 3067 26 266 127571780 6769412130 = (137368749, 8304066433) := by decide +kernel
private theorem shapeUG334_109_108_51_4_11 : pluckerChunk 334 109 108 51 443 4 55 cML_shapeUG334_109_108_51_4 rIL_shapeUG334_109_108_51_4 3067 26 240 137368749 8304066433 = (145092426, 9712662284) := by decide +kernel
private theorem shapeUG334_109_108_51_4_12 : pluckerChunk 334 109 108 51 443 4 55 cML_shapeUG334_109_108_51_4 rIL_shapeUG334_109_108_51_4 3067 26 214 145092426 9712662284 = (150743062, 10887444472) := by decide +kernel
private theorem shapeUG334_109_108_51_4_13 : pluckerChunk 334 109 108 51 443 4 55 cML_shapeUG334_109_108_51_4 rIL_shapeUG334_109_108_51_4 3067 26 188 150743062 10887444472 = (154371960, 11733304232) := by decide +kernel
private theorem shapeUG334_109_108_51_4_14 : pluckerChunk 334 109 108 51 443 4 55 cML_shapeUG334_109_108_51_4 rIL_shapeUG334_109_108_51_4 3067 26 162 154371960 11733304232 = (156238695, 12215329319) := by decide +kernel
private theorem shapeUG334_109_108_51_4_15 : pluckerChunk 334 109 108 51 443 4 55 cML_shapeUG334_109_108_51_4 rIL_shapeUG334_109_108_51_4 3067 26 136 156238695 12215329319 = (156835395, 12384890117) := by decide +kernel
private theorem shapeUG334_109_108_51_4_16 : pluckerChunk 334 109 108 51 443 4 55 cML_shapeUG334_109_108_51_4 rIL_shapeUG334_109_108_51_4 3067 26 110 156835395 12384890117 = (156874071, 12396897885) := by decide +kernel
private theorem shapeUG334_109_108_51_4_17 : pluckerChunk 334 109 108 51 443 4 55 cML_shapeUG334_109_108_51_4 rIL_shapeUG334_109_108_51_4 3067 26 84 156874071 12396897885 = (156874071, 12396897885) := by decide +kernel
private theorem shapeUG334_109_108_51_4_18 : pluckerChunk 334 109 108 51 443 4 55 cML_shapeUG334_109_108_51_4 rIL_shapeUG334_109_108_51_4 3067 26 58 156874071 12396897885 = (156874071, 12396897885) := by decide +kernel
private theorem shapeUG334_109_108_51_4_19 : pluckerChunk 334 109 108 51 443 4 55 cML_shapeUG334_109_108_51_4 rIL_shapeUG334_109_108_51_4 3067 26 32 156874071 12396897885 = (156874071, 12396897885) := by decide +kernel
private theorem shapeUG334_109_108_51_4_20 : pluckerChunk 334 109 108 51 443 4 55 cML_shapeUG334_109_108_51_4 rIL_shapeUG334_109_108_51_4 3067 26 6 156874071 12396897885 = (156874071, 12396897885) := by decide +kernel
private theorem shapeUG334_109_108_51_4_21 : pluckerChunk 334 109 108 51 443 4 55 cML_shapeUG334_109_108_51_4 rIL_shapeUG334_109_108_51_4 3067 6 0 156874071 12396897885 = (156874071, 12396897885) := by decide +kernel
theorem shapeUG334_109_108_51_4 : pluckerUGFast 334 109 108 51 443 4 = (156874071, 12396897885) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG334_109_108_51_4 root_shapeUG334_109_108_51_4 cm_shapeUG334_109_108_51_4 rl_shapeUG334_109_108_51_4
  rw [show 109 + 443 = 26 + 526 by decide, pluckerChunk_add, Nat.zero_add, shapeUG334_109_108_51_4_0]
  rw [show 526 = 26 + 500 by decide, pluckerChunk_add, Nat.zero_add, shapeUG334_109_108_51_4_1]
  rw [show 500 = 26 + 474 by decide, pluckerChunk_add, Nat.zero_add, shapeUG334_109_108_51_4_2]
  rw [show 474 = 26 + 448 by decide, pluckerChunk_add, Nat.zero_add, shapeUG334_109_108_51_4_3]
  rw [show 448 = 26 + 422 by decide, pluckerChunk_add, Nat.zero_add, shapeUG334_109_108_51_4_4]
  rw [show 422 = 26 + 396 by decide, pluckerChunk_add, Nat.zero_add, shapeUG334_109_108_51_4_5]
  rw [show 396 = 26 + 370 by decide, pluckerChunk_add, Nat.zero_add, shapeUG334_109_108_51_4_6]
  rw [show 370 = 26 + 344 by decide, pluckerChunk_add, Nat.zero_add, shapeUG334_109_108_51_4_7]
  rw [show 344 = 26 + 318 by decide, pluckerChunk_add, Nat.zero_add, shapeUG334_109_108_51_4_8]
  rw [show 318 = 26 + 292 by decide, pluckerChunk_add, Nat.zero_add, shapeUG334_109_108_51_4_9]
  rw [show 292 = 26 + 266 by decide, pluckerChunk_add, Nat.zero_add, shapeUG334_109_108_51_4_10]
  rw [show 266 = 26 + 240 by decide, pluckerChunk_add, Nat.zero_add, shapeUG334_109_108_51_4_11]
  rw [show 240 = 26 + 214 by decide, pluckerChunk_add, Nat.zero_add, shapeUG334_109_108_51_4_12]
  rw [show 214 = 26 + 188 by decide, pluckerChunk_add, Nat.zero_add, shapeUG334_109_108_51_4_13]
  rw [show 188 = 26 + 162 by decide, pluckerChunk_add, Nat.zero_add, shapeUG334_109_108_51_4_14]
  rw [show 162 = 26 + 136 by decide, pluckerChunk_add, Nat.zero_add, shapeUG334_109_108_51_4_15]
  rw [show 136 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, shapeUG334_109_108_51_4_16]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, shapeUG334_109_108_51_4_17]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, shapeUG334_109_108_51_4_18]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, shapeUG334_109_108_51_4_19]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, shapeUG334_109_108_51_4_20]
  exact shapeUG334_109_108_51_4_21

end Koala7000.MiddleBanks
