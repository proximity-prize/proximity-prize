import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

theorem shapeStats346_113_113_53 : triStatsFast 346 113 113 53 = (956907, 191666880, 69980706) := by decide +kernel

private theorem shapeRank254_346_113_113_53_0 : triRankChunk 254 113 113 53 70 277 0 = 988479 := by decide +kernel
private theorem shapeRank254_346_113_113_53_1 : triRankChunk 254 113 113 53 70 207 988479 = 7959145 := by decide +kernel
private theorem shapeRank254_346_113_113_53_2 : triRankChunk 254 113 113 53 70 137 7959145 = 27269573 := by decide +kernel
private theorem shapeRank254_346_113_113_53_3 : triRankChunk 254 113 113 53 70 67 27269573 = 59393251 := by decide +kernel
private theorem shapeRank254_346_113_113_53_4 : triRankChunk 254 113 113 53 67 0 59393251 = 70010321 := by decide +kernel
theorem shapeRank254_346_113_113_53 : triRankFastB 254 346 113 113 53 = 70010321 := by
  apply triRankFastB_of_chunk
  rw [show 346 + 1 = 70 + 277 by decide, triRankChunk_add, Nat.zero_add, shapeRank254_346_113_113_53_0]
  rw [show 277 = 70 + 207 by decide, triRankChunk_add, Nat.zero_add, shapeRank254_346_113_113_53_1]
  rw [show 207 = 70 + 137 by decide, triRankChunk_add, Nat.zero_add, shapeRank254_346_113_113_53_2]
  rw [show 137 = 70 + 67 by decide, triRankChunk_add, Nat.zero_add, shapeRank254_346_113_113_53_3]
  exact shapeRank254_346_113_113_53_4

private def cML_shapeUG346_113_113_53_4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1539, 1593, 1647, 1701, 1755, 1809, 1863, 1916, 1968, 2019, 2069, 2118, 2166, 2213, 2259, 2304, 2348, 2391, 2433, 2474, 2514, 2553, 2591, 2628, 2664, 2699, 2733, 2766, 2798, 2829, 2859, 2888, 2916, 2943, 2969, 2994, 3018, 3041, 3063, 3084, 3104, 3123, 3141, 3158, 3174, 3189, 3203, 3216, 3228, 3239, 3249, 3258, 3266, 3273, 3279, 3284, 3288, 3291, 3293]
private def rIL_shapeUG346_113_113_53_4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266, 1302, 1339, 1376, 1414, 1452, 1491, 1530, 1570, 1610, 1651, 1692, 1734, 1776, 1819, 1862, 1906, 1950, 1995, 2040, 2086, 2132, 2179, 2226, 2274, 2322, 2371, 2420, 2470, 2520, 2571, 2622, 2674, 2726, 2779, 2832, 2886, 2940, 2995, 3050, 3106, 3162, 3219, 3276]
private theorem cMF_shapeUG346_113_113_53_4 : cFastB 113 113 53 459 113 113 = 3294 := by decide +kernel
private theorem root_shapeUG346_113_113_53_4 : Nat.sqrt 3294 = 57 := by decide +kernel
private theorem cm_shapeUG346_113_113_53_4 : buildCMid 113 113 53 459 (nmin (346 + 1) 113) 0 = cML_shapeUG346_113_113_53_4 := by decide +kernel
private theorem rl_shapeUG346_113_113_53_4 : buildRInf 4 3294 200 1 = rIL_shapeUG346_113_113_53_4 := by decide +kernel
private theorem shapeUG346_113_113_53_4_0 : pluckerChunk 346 113 113 53 459 4 57 cML_shapeUG346_113_113_53_4 rIL_shapeUG346_113_113_53_4 3294 26 546 0 0 = (572075, 3902835) := by decide +kernel
private theorem shapeUG346_113_113_53_4_1 : pluckerChunk 346 113 113 53 459 4 57 cML_shapeUG346_113_113_53_4 rIL_shapeUG346_113_113_53_4 3294 26 520 572075 3902835 = (4067775, 36628053) := by decide +kernel
private theorem shapeUG346_113_113_53_4_2 : pluckerChunk 346 113 113 53 459 4 57 cML_shapeUG346_113_113_53_4 rIL_shapeUG346_113_113_53_4 3294 26 494 4067775 36628053 = (12853269, 144124599) := by decide +kernel
private theorem shapeUG346_113_113_53_4_3 : pluckerChunk 346 113 113 53 459 4 57 cML_shapeUG346_113_113_53_4 rIL_shapeUG346_113_113_53_4 3294 26 468 12853269 144124599 = (28875831, 388242543) := by decide +kernel
private theorem shapeUG346_113_113_53_4_4 : pluckerChunk 346 113 113 53 459 4 57 cML_shapeUG346_113_113_53_4 rIL_shapeUG346_113_113_53_4 3294 26 442 28875831 388242543 = (51487365, 840919960) := by decide +kernel
private theorem shapeUG346_113_113_53_4_5 : pluckerChunk 346 113 113 53 459 4 57 cML_shapeUG346_113_113_53_4 rIL_shapeUG346_113_113_53_4 3294 26 416 51487365 840919960 = (73557593, 1569094503) := by decide +kernel
private theorem shapeUG346_113_113_53_4_6 : pluckerChunk 346 113 113 53 459 4 57 cML_shapeUG346_113_113_53_4 rIL_shapeUG346_113_113_53_4 3294 26 390 73557593 1569094503 = (93998264, 2623984536) := by decide +kernel
private theorem shapeUG346_113_113_53_4_7 : pluckerChunk 346 113 113 53 459 4 57 cML_shapeUG346_113_113_53_4 rIL_shapeUG346_113_113_53_4 3294 26 364 93998264 2623984536 = (112425162, 4002378209) := by decide +kernel
private theorem shapeUG346_113_113_53_4_8 : pluckerChunk 346 113 113 53 459 4 57 cML_shapeUG346_113_113_53_4 rIL_shapeUG346_113_113_53_4 3294 26 338 112425162 4002378209 = (128655332, 5630341782) := by decide +kernel
private theorem shapeUG346_113_113_53_4_9 : pluckerChunk 346 113 113 53 459 4 57 cML_shapeUG346_113_113_53_4 rIL_shapeUG346_113_113_53_4 3294 26 312 128655332 5630341782 = (142658880, 7397498017) := by decide +kernel
private theorem shapeUG346_113_113_53_4_10 : pluckerChunk 346 113 113 53 459 4 57 cML_shapeUG346_113_113_53_4 rIL_shapeUG346_113_113_53_4 3294 26 286 142658880 7397498017 = (154435684, 9188074272) := by decide +kernel
private theorem shapeUG346_113_113_53_4_11 : pluckerChunk 346 113 113 53 459 4 57 cML_shapeUG346_113_113_53_4 rIL_shapeUG346_113_113_53_4 3294 26 260 154435684 9188074272 = (163985744, 10886279859) := by decide +kernel
private theorem shapeUG346_113_113_53_4_12 : pluckerChunk 346 113 113 53 459 4 57 cML_shapeUG346_113_113_53_4 rIL_shapeUG346_113_113_53_4 3294 26 234 163985744 10886279859 = (171309060, 12376324090) := by decide +kernel
private theorem shapeUG346_113_113_53_4_13 : pluckerChunk 346 113 113 53 459 4 57 cML_shapeUG346_113_113_53_4 rIL_shapeUG346_113_113_53_4 3294 26 208 171309060 12376324090 = (176416397, 13545041650) := by decide +kernel
private theorem shapeUG346_113_113_53_4_14 : pluckerChunk 346 113 113 53 459 4 57 cML_shapeUG346_113_113_53_4 rIL_shapeUG346_113_113_53_4 3294 26 182 176416397 13545041650 = (179458241, 14317476899) := by decide +kernel
private theorem shapeUG346_113_113_53_4_15 : pluckerChunk 346 113 113 53 459 4 57 cML_shapeUG346_113_113_53_4 rIL_shapeUG346_113_113_53_4 3294 26 156 179458241 14317476899 = (180821070, 14698216168) := by decide +kernel
private theorem shapeUG346_113_113_53_4_16 : pluckerChunk 346 113 113 53 459 4 57 cML_shapeUG346_113_113_53_4 rIL_shapeUG346_113_113_53_4 3294 26 130 180821070 14698216168 = (181120044, 14789662664) := by decide +kernel
private theorem shapeUG346_113_113_53_4_17 : pluckerChunk 346 113 113 53 459 4 57 cML_shapeUG346_113_113_53_4 rIL_shapeUG346_113_113_53_4 3294 26 104 181120044 14789662664 = (181122406, 14790453452) := by decide +kernel
private theorem shapeUG346_113_113_53_4_18 : pluckerChunk 346 113 113 53 459 4 57 cML_shapeUG346_113_113_53_4 rIL_shapeUG346_113_113_53_4 3294 26 78 181122406 14790453452 = (181122406, 14790453452) := by decide +kernel
private theorem shapeUG346_113_113_53_4_19 : pluckerChunk 346 113 113 53 459 4 57 cML_shapeUG346_113_113_53_4 rIL_shapeUG346_113_113_53_4 3294 26 52 181122406 14790453452 = (181122406, 14790453452) := by decide +kernel
private theorem shapeUG346_113_113_53_4_20 : pluckerChunk 346 113 113 53 459 4 57 cML_shapeUG346_113_113_53_4 rIL_shapeUG346_113_113_53_4 3294 26 26 181122406 14790453452 = (181122406, 14790453452) := by decide +kernel
private theorem shapeUG346_113_113_53_4_21 : pluckerChunk 346 113 113 53 459 4 57 cML_shapeUG346_113_113_53_4 rIL_shapeUG346_113_113_53_4 3294 26 0 181122406 14790453452 = (181122406, 14790453452) := by decide +kernel
theorem shapeUG346_113_113_53_4 : pluckerUGFast 346 113 113 53 459 4 = (181122406, 14790453452) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG346_113_113_53_4 root_shapeUG346_113_113_53_4 cm_shapeUG346_113_113_53_4 rl_shapeUG346_113_113_53_4
  rw [show 113 + 459 = 26 + 546 by decide, pluckerChunk_add, Nat.zero_add, shapeUG346_113_113_53_4_0]
  rw [show 546 = 26 + 520 by decide, pluckerChunk_add, Nat.zero_add, shapeUG346_113_113_53_4_1]
  rw [show 520 = 26 + 494 by decide, pluckerChunk_add, Nat.zero_add, shapeUG346_113_113_53_4_2]
  rw [show 494 = 26 + 468 by decide, pluckerChunk_add, Nat.zero_add, shapeUG346_113_113_53_4_3]
  rw [show 468 = 26 + 442 by decide, pluckerChunk_add, Nat.zero_add, shapeUG346_113_113_53_4_4]
  rw [show 442 = 26 + 416 by decide, pluckerChunk_add, Nat.zero_add, shapeUG346_113_113_53_4_5]
  rw [show 416 = 26 + 390 by decide, pluckerChunk_add, Nat.zero_add, shapeUG346_113_113_53_4_6]
  rw [show 390 = 26 + 364 by decide, pluckerChunk_add, Nat.zero_add, shapeUG346_113_113_53_4_7]
  rw [show 364 = 26 + 338 by decide, pluckerChunk_add, Nat.zero_add, shapeUG346_113_113_53_4_8]
  rw [show 338 = 26 + 312 by decide, pluckerChunk_add, Nat.zero_add, shapeUG346_113_113_53_4_9]
  rw [show 312 = 26 + 286 by decide, pluckerChunk_add, Nat.zero_add, shapeUG346_113_113_53_4_10]
  rw [show 286 = 26 + 260 by decide, pluckerChunk_add, Nat.zero_add, shapeUG346_113_113_53_4_11]
  rw [show 260 = 26 + 234 by decide, pluckerChunk_add, Nat.zero_add, shapeUG346_113_113_53_4_12]
  rw [show 234 = 26 + 208 by decide, pluckerChunk_add, Nat.zero_add, shapeUG346_113_113_53_4_13]
  rw [show 208 = 26 + 182 by decide, pluckerChunk_add, Nat.zero_add, shapeUG346_113_113_53_4_14]
  rw [show 182 = 26 + 156 by decide, pluckerChunk_add, Nat.zero_add, shapeUG346_113_113_53_4_15]
  rw [show 156 = 26 + 130 by decide, pluckerChunk_add, Nat.zero_add, shapeUG346_113_113_53_4_16]
  rw [show 130 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, shapeUG346_113_113_53_4_17]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, shapeUG346_113_113_53_4_18]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, shapeUG346_113_113_53_4_19]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, shapeUG346_113_113_53_4_20]
  exact shapeUG346_113_113_53_4_21

end Koala7000.MiddleBanks
