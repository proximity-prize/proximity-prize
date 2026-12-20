import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

theorem shapeStats139_43_43_20 : triStatsFast 139 43 43 20 = (59724, 4771536, 1656186) := by decide +kernel

private theorem shapeRank102_139_43_43_20_0 : triRankChunk 102 43 43 20 70 70 0 = 371798 := by decide +kernel
private theorem shapeRank102_139_43_43_20_1 : triRankChunk 102 43 43 20 70 0 371798 = 1780635 := by decide +kernel
theorem shapeRank102_139_43_43_20 : triRankFastB 102 139 43 43 20 = 1780635 := by
  apply triRankFastB_of_chunk
  rw [show 139 + 1 = 70 + 70 by decide, triRankChunk_add, Nat.zero_add, shapeRank102_139_43_43_20_0]
  exact shapeRank102_139_43_43_20_1

private def cML_shapeUG139_43_43_20_12 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 314, 333, 351, 368, 384, 399, 413, 426, 438, 449, 459, 468, 476, 483, 489, 494, 498, 501, 503]
private def rIL_shapeUG139_43_43_20_12 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442, 468, 495]
private theorem cMF_shapeUG139_43_43_20_12 : cFastB 43 43 20 182 43 43 = 504 := by decide +kernel
private theorem root_shapeUG139_43_43_20_12 : Nat.sqrt 504 = 22 := by decide +kernel
private theorem cm_shapeUG139_43_43_20_12 : buildCMid 43 43 20 182 (nmin (139 + 1) 43) 0 = cML_shapeUG139_43_43_20_12 := by decide +kernel
private theorem rl_shapeUG139_43_43_20_12 : buildRInf 12 504 200 1 = rIL_shapeUG139_43_43_20_12 := by decide +kernel
private theorem shapeUG139_43_43_20_12_0 : pluckerChunk 139 43 43 20 182 12 22 cML_shapeUG139_43_43_20_12 rIL_shapeUG139_43_43_20_12 504 26 199 0 0 = (200340, 2972640) := by decide +kernel
private theorem shapeUG139_43_43_20_12_1 : pluckerChunk 139 43 43 20 182 12 22 cML_shapeUG139_43_43_20_12 rIL_shapeUG139_43_43_20_12 504 26 173 200340 2972640 = (1234657, 22314601) := by decide +kernel
private theorem shapeUG139_43_43_20_12_2 : pluckerChunk 139 43 43 20 182 12 22 cML_shapeUG139_43_43_20_12 rIL_shapeUG139_43_43_20_12 504 26 147 1234657 22314601 = (2287801, 61961227) := by decide +kernel
private theorem shapeUG139_43_43_20_12_3 : pluckerChunk 139 43 43 20 182 12 22 cML_shapeUG139_43_43_20_12 rIL_shapeUG139_43_43_20_12 504 26 121 2287801 61961227 = (3000409, 107135941) := by decide +kernel
private theorem shapeUG139_43_43_20_12_4 : pluckerChunk 139 43 43 20 182 12 22 cML_shapeUG139_43_43_20_12 rIL_shapeUG139_43_43_20_12 504 26 95 3000409 107135941 = (3372318, 140134932) := by decide +kernel
private theorem shapeUG139_43_43_20_12_5 : pluckerChunk 139 43 43 20 182 12 22 cML_shapeUG139_43_43_20_12 rIL_shapeUG139_43_43_20_12 504 26 69 3372318 140134932 = (3444658, 148216813) := by decide +kernel
private theorem shapeUG139_43_43_20_12_6 : pluckerChunk 139 43 43 20 182 12 22 cML_shapeUG139_43_43_20_12 rIL_shapeUG139_43_43_20_12 504 26 43 3444658 148216813 = (3444658, 148216813) := by decide +kernel
private theorem shapeUG139_43_43_20_12_7 : pluckerChunk 139 43 43 20 182 12 22 cML_shapeUG139_43_43_20_12 rIL_shapeUG139_43_43_20_12 504 26 17 3444658 148216813 = (3444658, 148216813) := by decide +kernel
private theorem shapeUG139_43_43_20_12_8 : pluckerChunk 139 43 43 20 182 12 22 cML_shapeUG139_43_43_20_12 rIL_shapeUG139_43_43_20_12 504 17 0 3444658 148216813 = (3444658, 148216813) := by decide +kernel
theorem shapeUG139_43_43_20_12 : pluckerUGFast 139 43 43 20 182 12 = (3444658, 148216813) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG139_43_43_20_12 root_shapeUG139_43_43_20_12 cm_shapeUG139_43_43_20_12 rl_shapeUG139_43_43_20_12
  rw [show 43 + 182 = 26 + 199 by decide, pluckerChunk_add, Nat.zero_add, shapeUG139_43_43_20_12_0]
  rw [show 199 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, shapeUG139_43_43_20_12_1]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, shapeUG139_43_43_20_12_2]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, shapeUG139_43_43_20_12_3]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, shapeUG139_43_43_20_12_4]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, shapeUG139_43_43_20_12_5]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, shapeUG139_43_43_20_12_6]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, shapeUG139_43_43_20_12_7]
  exact shapeUG139_43_43_20_12_8

private def cML_shapeUG139_43_43_20_13 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 314, 333, 351, 368, 384, 399, 413, 426, 438, 449, 459, 468, 476, 483, 489, 494, 498, 501, 503]
private def rIL_shapeUG139_43_43_20_13 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352, 377, 403, 429, 456, 483]
private theorem cMF_shapeUG139_43_43_20_13 : cFastB 43 43 20 182 43 43 = 504 := by decide +kernel
private theorem root_shapeUG139_43_43_20_13 : Nat.sqrt 504 = 22 := by decide +kernel
private theorem cm_shapeUG139_43_43_20_13 : buildCMid 43 43 20 182 (nmin (139 + 1) 43) 0 = cML_shapeUG139_43_43_20_13 := by decide +kernel
private theorem rl_shapeUG139_43_43_20_13 : buildRInf 13 504 200 1 = rIL_shapeUG139_43_43_20_13 := by decide +kernel
private theorem shapeUG139_43_43_20_13_0 : pluckerChunk 139 43 43 20 182 13 22 cML_shapeUG139_43_43_20_13 rIL_shapeUG139_43_43_20_13 504 26 199 0 0 = (198611, 3145638) := by decide +kernel
private theorem shapeUG139_43_43_20_13_1 : pluckerChunk 139 43 43 20 182 13 22 cML_shapeUG139_43_43_20_13 rIL_shapeUG139_43_43_20_13 504 26 173 198611 3145638 = (1222329, 23356995) := by decide +kernel
private theorem shapeUG139_43_43_20_13_2 : pluckerChunk 139 43 43 20 182 13 22 cML_shapeUG139_43_43_20_13 rIL_shapeUG139_43_43_20_13 504 26 147 1222329 23356995 = (2259117, 63690067) := by decide +kernel
private theorem shapeUG139_43_43_20_13_3 : pluckerChunk 139 43 43 20 182 13 22 cML_shapeUG139_43_43_20_13 rIL_shapeUG139_43_43_20_13 504 26 121 2259117 63690067 = (2955267, 108703035) := by decide +kernel
private theorem shapeUG139_43_43_20_13_4 : pluckerChunk 139 43 43 20 182 13 22 cML_shapeUG139_43_43_20_13 rIL_shapeUG139_43_43_20_13 504 26 95 2955267 108703035 = (3310729, 140685477) := by decide +kernel
private theorem shapeUG139_43_43_20_13_5 : pluckerChunk 139 43 43 20 182 13 22 cML_shapeUG139_43_43_20_13 rIL_shapeUG139_43_43_20_13 504 26 69 3310729 140685477 = (3373013, 147711565) := by decide +kernel
private theorem shapeUG139_43_43_20_13_6 : pluckerChunk 139 43 43 20 182 13 22 cML_shapeUG139_43_43_20_13 rIL_shapeUG139_43_43_20_13 504 26 43 3373013 147711565 = (3373013, 147711565) := by decide +kernel
private theorem shapeUG139_43_43_20_13_7 : pluckerChunk 139 43 43 20 182 13 22 cML_shapeUG139_43_43_20_13 rIL_shapeUG139_43_43_20_13 504 26 17 3373013 147711565 = (3373013, 147711565) := by decide +kernel
private theorem shapeUG139_43_43_20_13_8 : pluckerChunk 139 43 43 20 182 13 22 cML_shapeUG139_43_43_20_13 rIL_shapeUG139_43_43_20_13 504 17 0 3373013 147711565 = (3373013, 147711565) := by decide +kernel
theorem shapeUG139_43_43_20_13 : pluckerUGFast 139 43 43 20 182 13 = (3373013, 147711565) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG139_43_43_20_13 root_shapeUG139_43_43_20_13 cm_shapeUG139_43_43_20_13 rl_shapeUG139_43_43_20_13
  rw [show 43 + 182 = 26 + 199 by decide, pluckerChunk_add, Nat.zero_add, shapeUG139_43_43_20_13_0]
  rw [show 199 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, shapeUG139_43_43_20_13_1]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, shapeUG139_43_43_20_13_2]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, shapeUG139_43_43_20_13_3]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, shapeUG139_43_43_20_13_4]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, shapeUG139_43_43_20_13_5]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, shapeUG139_43_43_20_13_6]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, shapeUG139_43_43_20_13_7]
  exact shapeUG139_43_43_20_13_8

private def cML_shapeUG139_43_43_20_14 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 314, 333, 351, 368, 384, 399, 413, 426, 438, 449, 459, 468, 476, 483, 489, 494, 498, 501, 503]
private def rIL_shapeUG139_43_43_20_14 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497]
private theorem cMF_shapeUG139_43_43_20_14 : cFastB 43 43 20 182 43 43 = 504 := by decide +kernel
private theorem root_shapeUG139_43_43_20_14 : Nat.sqrt 504 = 22 := by decide +kernel
private theorem cm_shapeUG139_43_43_20_14 : buildCMid 43 43 20 182 (nmin (139 + 1) 43) 0 = cML_shapeUG139_43_43_20_14 := by decide +kernel
private theorem rl_shapeUG139_43_43_20_14 : buildRInf 14 504 200 1 = rIL_shapeUG139_43_43_20_14 := by decide +kernel
private theorem shapeUG139_43_43_20_14_0 : pluckerChunk 139 43 43 20 182 14 22 cML_shapeUG139_43_43_20_14 rIL_shapeUG139_43_43_20_14 504 26 199 0 0 = (196882, 3315178) := by decide +kernel
private theorem shapeUG139_43_43_20_14_1 : pluckerChunk 139 43 43 20 182 14 22 cML_shapeUG139_43_43_20_14 rIL_shapeUG139_43_43_20_14 504 26 173 196882 3315178 = (1210045, 24370580) := by decide +kernel
private theorem shapeUG139_43_43_20_14_2 : pluckerChunk 139 43 43 20 182 14 22 cML_shapeUG139_43_43_20_14 rIL_shapeUG139_43_43_20_14 504 26 147 1210045 24370580 = (2231034, 65326937) := by decide +kernel
private theorem shapeUG139_43_43_20_14_3 : pluckerChunk 139 43 43 20 182 14 22 cML_shapeUG139_43_43_20_14 rIL_shapeUG139_43_43_20_14 504 26 121 2231034 65326937 = (2911350, 110142435) := by decide +kernel
private theorem shapeUG139_43_43_20_14_4 : pluckerChunk 139 43 43 20 182 14 22 cML_shapeUG139_43_43_20_14 rIL_shapeUG139_43_43_20_14 504 26 95 2911350 110142435 = (3251001, 141105979) := by decide +kernel
private theorem shapeUG139_43_43_20_14_5 : pluckerChunk 139 43 43 20 182 14 22 cML_shapeUG139_43_43_20_14 rIL_shapeUG139_43_43_20_14 504 26 69 3251001 141105979 = (3304435, 147190384) := by decide +kernel
private theorem shapeUG139_43_43_20_14_6 : pluckerChunk 139 43 43 20 182 14 22 cML_shapeUG139_43_43_20_14 rIL_shapeUG139_43_43_20_14 504 26 43 3304435 147190384 = (3304435, 147190384) := by decide +kernel
private theorem shapeUG139_43_43_20_14_7 : pluckerChunk 139 43 43 20 182 14 22 cML_shapeUG139_43_43_20_14 rIL_shapeUG139_43_43_20_14 504 26 17 3304435 147190384 = (3304435, 147190384) := by decide +kernel
private theorem shapeUG139_43_43_20_14_8 : pluckerChunk 139 43 43 20 182 14 22 cML_shapeUG139_43_43_20_14 rIL_shapeUG139_43_43_20_14 504 17 0 3304435 147190384 = (3304435, 147190384) := by decide +kernel
theorem shapeUG139_43_43_20_14 : pluckerUGFast 139 43 43 20 182 14 = (3304435, 147190384) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG139_43_43_20_14 root_shapeUG139_43_43_20_14 cm_shapeUG139_43_43_20_14 rl_shapeUG139_43_43_20_14
  rw [show 43 + 182 = 26 + 199 by decide, pluckerChunk_add, Nat.zero_add, shapeUG139_43_43_20_14_0]
  rw [show 199 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, shapeUG139_43_43_20_14_1]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, shapeUG139_43_43_20_14_2]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, shapeUG139_43_43_20_14_3]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, shapeUG139_43_43_20_14_4]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, shapeUG139_43_43_20_14_5]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, shapeUG139_43_43_20_14_6]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, shapeUG139_43_43_20_14_7]
  exact shapeUG139_43_43_20_14_8

private def cML_shapeUG139_43_43_20_22 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 314, 333, 351, 368, 384, 399, 413, 426, 438, 449, 459, 468, 476, 483, 489, 494, 498, 501, 503]
private def rIL_shapeUG139_43_43_20_22 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 431, 466, 501]
private theorem cMF_shapeUG139_43_43_20_22 : cFastB 43 43 20 182 43 43 = 504 := by decide +kernel
private theorem root_shapeUG139_43_43_20_22 : Nat.sqrt 504 = 22 := by decide +kernel
private theorem cm_shapeUG139_43_43_20_22 : buildCMid 43 43 20 182 (nmin (139 + 1) 43) 0 = cML_shapeUG139_43_43_20_22 := by decide +kernel
private theorem rl_shapeUG139_43_43_20_22 : buildRInf 22 504 200 1 = rIL_shapeUG139_43_43_20_22 := by decide +kernel
private theorem shapeUG139_43_43_20_22_0 : pluckerChunk 139 43 43 20 182 22 22 cML_shapeUG139_43_43_20_22 rIL_shapeUG139_43_43_20_22 504 26 199 0 0 = (183050, 4547010) := by decide +kernel
private theorem shapeUG139_43_43_20_22_1 : pluckerChunk 139 43 43 20 182 22 22 cML_shapeUG139_43_43_20_22 rIL_shapeUG139_43_43_20_22 504 26 173 183050 4547010 = (1113412, 31473371) := by decide +kernel
private theorem shapeUG139_43_43_20_22_2 : pluckerChunk 139 43 43 20 182 22 22 cML_shapeUG139_43_43_20_22 rIL_shapeUG139_43_43_20_22 504 26 147 1113412 31473371 = (2021332, 75725215) := by decide +kernel
private theorem shapeUG139_43_43_20_22_3 : pluckerChunk 139 43 43 20 182 22 22 cML_shapeUG139_43_43_20_22 rIL_shapeUG139_43_43_20_22 504 26 121 2021332 75725215 = (2588548, 117957171) := by decide +kernel
private theorem shapeUG139_43_43_20_22_4 : pluckerChunk 139 43 43 20 182 22 22 cML_shapeUG139_43_43_20_22 rIL_shapeUG139_43_43_20_22 504 26 95 2588548 117957171 = (2816845, 140639162) := by decide +kernel
private theorem shapeUG139_43_43_20_22_5 : pluckerChunk 139 43 43 20 182 22 22 cML_shapeUG139_43_43_20_22 rIL_shapeUG139_43_43_20_22 504 26 69 2816845 140639162 = (2829108, 142135053) := by decide +kernel
private theorem shapeUG139_43_43_20_22_6 : pluckerChunk 139 43 43 20 182 22 22 cML_shapeUG139_43_43_20_22 rIL_shapeUG139_43_43_20_22 504 26 43 2829108 142135053 = (2829108, 142135053) := by decide +kernel
private theorem shapeUG139_43_43_20_22_7 : pluckerChunk 139 43 43 20 182 22 22 cML_shapeUG139_43_43_20_22 rIL_shapeUG139_43_43_20_22 504 26 17 2829108 142135053 = (2829108, 142135053) := by decide +kernel
private theorem shapeUG139_43_43_20_22_8 : pluckerChunk 139 43 43 20 182 22 22 cML_shapeUG139_43_43_20_22 rIL_shapeUG139_43_43_20_22 504 17 0 2829108 142135053 = (2829108, 142135053) := by decide +kernel
theorem shapeUG139_43_43_20_22 : pluckerUGFast 139 43 43 20 182 22 = (2829108, 142135053) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG139_43_43_20_22 root_shapeUG139_43_43_20_22 cm_shapeUG139_43_43_20_22 rl_shapeUG139_43_43_20_22
  rw [show 43 + 182 = 26 + 199 by decide, pluckerChunk_add, Nat.zero_add, shapeUG139_43_43_20_22_0]
  rw [show 199 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, shapeUG139_43_43_20_22_1]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, shapeUG139_43_43_20_22_2]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, shapeUG139_43_43_20_22_3]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, shapeUG139_43_43_20_22_4]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, shapeUG139_43_43_20_22_5]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, shapeUG139_43_43_20_22_6]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, shapeUG139_43_43_20_22_7]
  exact shapeUG139_43_43_20_22_8

private def cML_shapeUG139_43_43_20_23 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 314, 333, 351, 368, 384, 399, 413, 426, 438, 449, 459, 468, 476, 483, 489, 494, 498, 501, 503]
private def rIL_shapeUG139_43_43_20_23 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 468]
private theorem cMF_shapeUG139_43_43_20_23 : cFastB 43 43 20 182 43 43 = 504 := by decide +kernel
private theorem root_shapeUG139_43_43_20_23 : Nat.sqrt 504 = 22 := by decide +kernel
private theorem cm_shapeUG139_43_43_20_23 : buildCMid 43 43 20 182 (nmin (139 + 1) 43) 0 = cML_shapeUG139_43_43_20_23 := by decide +kernel
private theorem rl_shapeUG139_43_43_20_23 : buildRInf 23 504 200 1 = rIL_shapeUG139_43_43_20_23 := by decide +kernel
private theorem shapeUG139_43_43_20_23_0 : pluckerChunk 139 43 43 20 182 23 22 cML_shapeUG139_43_43_20_23 rIL_shapeUG139_43_43_20_23 504 26 199 0 0 = (181321, 4685428) := by decide +kernel
private theorem shapeUG139_43_43_20_23_1 : pluckerChunk 139 43 43 20 182 23 22 cML_shapeUG139_43_43_20_23 rIL_shapeUG139_43_43_20_23 504 26 173 181321 4685428 = (1101494, 32241624) := by decide +kernel
private theorem shapeUG139_43_43_20_23_2 : pluckerChunk 139 43 43 20 182 23 22 cML_shapeUG139_43_43_20_23 rIL_shapeUG139_43_43_20_23 504 26 147 1101494 32241624 = (1996154, 76747488) := by decide +kernel
private theorem shapeUG139_43_43_20_23_3 : pluckerChunk 139 43 43 20 182 23 22 cML_shapeUG139_43_43_20_23 rIL_shapeUG139_43_43_20_23 504 26 121 1996154 76747488 = (2550110, 118543944) := by decide +kernel
private theorem shapeUG139_43_43_20_23_4 : pluckerChunk 139 43 43 20 182 23 22 cML_shapeUG139_43_43_20_23 rIL_shapeUG139_43_43_20_23 504 26 95 2550110 118543944 = (2765763, 140168179) := by decide +kernel
private theorem shapeUG139_43_43_20_23_5 : pluckerChunk 139 43 43 20 182 23 22 cML_shapeUG139_43_43_20_23 rIL_shapeUG139_43_43_20_23 504 26 69 2765763 140168179 = (2775434, 141357918) := by decide +kernel
private theorem shapeUG139_43_43_20_23_6 : pluckerChunk 139 43 43 20 182 23 22 cML_shapeUG139_43_43_20_23 rIL_shapeUG139_43_43_20_23 504 26 43 2775434 141357918 = (2775434, 141357918) := by decide +kernel
private theorem shapeUG139_43_43_20_23_7 : pluckerChunk 139 43 43 20 182 23 22 cML_shapeUG139_43_43_20_23 rIL_shapeUG139_43_43_20_23 504 26 17 2775434 141357918 = (2775434, 141357918) := by decide +kernel
private theorem shapeUG139_43_43_20_23_8 : pluckerChunk 139 43 43 20 182 23 22 cML_shapeUG139_43_43_20_23 rIL_shapeUG139_43_43_20_23 504 17 0 2775434 141357918 = (2775434, 141357918) := by decide +kernel
theorem shapeUG139_43_43_20_23 : pluckerUGFast 139 43 43 20 182 23 = (2775434, 141357918) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG139_43_43_20_23 root_shapeUG139_43_43_20_23 cm_shapeUG139_43_43_20_23 rl_shapeUG139_43_43_20_23
  rw [show 43 + 182 = 26 + 199 by decide, pluckerChunk_add, Nat.zero_add, shapeUG139_43_43_20_23_0]
  rw [show 199 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, shapeUG139_43_43_20_23_1]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, shapeUG139_43_43_20_23_2]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, shapeUG139_43_43_20_23_3]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, shapeUG139_43_43_20_23_4]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, shapeUG139_43_43_20_23_5]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, shapeUG139_43_43_20_23_6]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, shapeUG139_43_43_20_23_7]
  exact shapeUG139_43_43_20_23_8

end Koala7000.MiddleBanks
