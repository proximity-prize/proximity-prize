import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

theorem shapeStats344_112_112_53 : triStatsFast 344 112 112 53 = (936360, 186392610, 67909005) := by decide +kernel

private theorem shapeRank253_344_112_112_53_0 : triRankChunk 253 112 112 53 70 275 0 = 988021 := by decide +kernel
private theorem shapeRank253_344_112_112_53_1 : triRankChunk 253 112 112 53 70 205 988021 = 7934961 := by decide +kernel
private theorem shapeRank253_344_112_112_53_2 : triRankChunk 253 112 112 53 70 135 7934961 = 27127841 := by decide +kernel
private theorem shapeRank253_344_112_112_53_3 : triRankChunk 253 112 112 53 70 65 27127841 = 58689805 := by decide +kernel
private theorem shapeRank253_344_112_112_53_4 : triRankChunk 253 112 112 53 65 0 58689805 = 68448911 := by decide +kernel
theorem shapeRank253_344_112_112_53 : triRankFastB 253 344 112 112 53 = 68448911 := by
  apply triRankFastB_of_chunk
  rw [show 344 + 1 = 70 + 275 by decide, triRankChunk_add, Nat.zero_add, shapeRank253_344_112_112_53_0]
  rw [show 275 = 70 + 205 by decide, triRankChunk_add, Nat.zero_add, shapeRank253_344_112_112_53_1]
  rw [show 205 = 70 + 135 by decide, triRankChunk_add, Nat.zero_add, shapeRank253_344_112_112_53_2]
  rw [show 135 = 70 + 65 by decide, triRankChunk_add, Nat.zero_add, shapeRank253_344_112_112_53_3]
  exact shapeRank253_344_112_112_53_4

private def cML_shapeUG344_112_112_53_4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1539, 1593, 1647, 1701, 1755, 1809, 1862, 1914, 1965, 2015, 2064, 2112, 2159, 2205, 2250, 2294, 2337, 2379, 2420, 2460, 2499, 2537, 2574, 2610, 2645, 2679, 2712, 2744, 2775, 2805, 2834, 2862, 2889, 2915, 2940, 2964, 2987, 3009, 3030, 3050, 3069, 3087, 3104, 3120, 3135, 3149, 3162, 3174, 3185, 3195, 3204, 3212, 3219, 3225, 3230, 3234, 3237, 3239]
private def rIL_shapeUG344_112_112_53_4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266, 1302, 1339, 1376, 1414, 1452, 1491, 1530, 1570, 1610, 1651, 1692, 1734, 1776, 1819, 1862, 1906, 1950, 1995, 2040, 2086, 2132, 2179, 2226, 2274, 2322, 2371, 2420, 2470, 2520, 2571, 2622, 2674, 2726, 2779, 2832, 2886, 2940, 2995, 3050, 3106, 3162, 3219]
private theorem cMF_shapeUG344_112_112_53_4 : cFastB 112 112 53 456 112 112 = 3240 := by decide +kernel
private theorem root_shapeUG344_112_112_53_4 : Nat.sqrt 3240 = 56 := by decide +kernel
private theorem cm_shapeUG344_112_112_53_4 : buildCMid 112 112 53 456 (nmin (344 + 1) 112) 0 = cML_shapeUG344_112_112_53_4 := by decide +kernel
private theorem rl_shapeUG344_112_112_53_4 : buildRInf 4 3240 200 1 = rIL_shapeUG344_112_112_53_4 := by decide +kernel
private theorem shapeUG344_112_112_53_4_0 : pluckerChunk 344 112 112 53 456 4 56 cML_shapeUG344_112_112_53_4 rIL_shapeUG344_112_112_53_4 3240 26 542 0 0 = (568617, 3879273) := by decide +kernel
private theorem shapeUG344_112_112_53_4_1 : pluckerChunk 344 112 112 53 456 4 56 cML_shapeUG344_112_112_53_4 rIL_shapeUG344_112_112_53_4 3240 26 516 568617 3879273 = (4042269, 36399273) := by decide +kernel
private theorem shapeUG344_112_112_53_4_2 : pluckerChunk 344 112 112 53 456 4 56 cML_shapeUG344_112_112_53_4 rIL_shapeUG344_112_112_53_4 3240 26 490 4042269 36399273 = (12769549, 143192577) := by decide +kernel
private theorem shapeUG344_112_112_53_4_3 : pluckerChunk 344 112 112 53 456 4 56 cML_shapeUG344_112_112_53_4 rIL_shapeUG344_112_112_53_4 3240 26 464 12769549 143192577 = (28680155, 385640561) := by decide +kernel
private theorem shapeUG344_112_112_53_4_4 : pluckerChunk 344 112 112 53 456 4 56 cML_shapeUG344_112_112_53_4 rIL_shapeUG344_112_112_53_4 3240 26 438 28680155 385640561 = (50887956, 834853135) := by decide +kernel
private theorem shapeUG344_112_112_53_4_5 : pluckerChunk 344 112 112 53 456 4 56 cML_shapeUG344_112_112_53_4 rIL_shapeUG344_112_112_53_4 3240 26 412 50887956 834853135 = (72423962, 1556625351) := by decide +kernel
private theorem shapeUG344_112_112_53_4_6 : pluckerChunk 344 112 112 53 456 4 56 cML_shapeUG344_112_112_53_4 rIL_shapeUG344_112_112_53_4 3240 26 386 72423962 1556625351 = (92332350, 2600274663) := by decide +kernel
private theorem shapeUG344_112_112_53_4_7 : pluckerChunk 344 112 112 53 456 4 56 cML_shapeUG344_112_112_53_4 rIL_shapeUG344_112_112_53_4 3240 26 360 92332350 2600274663 = (110241873, 3958632810) := by decide +kernel
private theorem shapeUG344_112_112_53_4_8 : pluckerChunk 344 112 112 53 456 4 56 cML_shapeUG344_112_112_53_4 rIL_shapeUG344_112_112_53_4 3240 26 334 110241873 3958632810 = (125985176, 5555331822) := by decide +kernel
private theorem shapeUG344_112_112_53_4_9 : pluckerChunk 344 112 112 53 456 4 56 cML_shapeUG344_112_112_53_4 rIL_shapeUG344_112_112_53_4 3240 26 308 125985176 5555331822 = (139538274, 7280753728) := by decide +kernel
private theorem shapeUG344_112_112_53_4_10 : pluckerChunk 344 112 112 53 456 4 56 cML_shapeUG344_112_112_53_4 rIL_shapeUG344_112_112_53_4 3240 26 282 139538274 7280753728 = (150901132, 9021011130) := by decide +kernel
private theorem shapeUG344_112_112_53_4_11 : pluckerChunk 344 112 112 53 456 4 56 cML_shapeUG344_112_112_53_4 rIL_shapeUG344_112_112_53_4 3240 26 256 150901132 9021011130 = (160073750, 10662211548) := by decide +kernel
private theorem shapeUG344_112_112_53_4_12 : pluckerChunk 344 112 112 53 456 4 56 cML_shapeUG344_112_112_53_4 rIL_shapeUG344_112_112_53_4 3240 26 230 160073750 10662211548 = (167056128, 12090462502) := by decide +kernel
private theorem shapeUG344_112_112_53_4_13 : pluckerChunk 344 112 112 53 456 4 56 cML_shapeUG344_112_112_53_4 rIL_shapeUG344_112_112_53_4 3240 26 204 167056128 12090462502 = (171863017, 13195482504) := by decide +kernel
private theorem shapeUG344_112_112_53_4_14 : pluckerChunk 344 112 112 53 456 4 56 cML_shapeUG344_112_112_53_4 rIL_shapeUG344_112_112_53_4 3240 26 178 171863017 13195482504 = (174662424, 13909256123) := by decide +kernel
private theorem shapeUG344_112_112_53_4_15 : pluckerChunk 344 112 112 53 456 4 56 cML_shapeUG344_112_112_53_4 rIL_shapeUG344_112_112_53_4 3240 26 152 174662424 13909256123 = (175858528, 14244731723) := by decide +kernel
private theorem shapeUG344_112_112_53_4_16 : pluckerChunk 344 112 112 53 456 4 56 cML_shapeUG344_112_112_53_4 rIL_shapeUG344_112_112_53_4 3240 26 126 175858528 14244731723 = (176084065, 14313945545) := by decide +kernel
private theorem shapeUG344_112_112_53_4_17 : pluckerChunk 344 112 112 53 456 4 56 cML_shapeUG344_112_112_53_4 rIL_shapeUG344_112_112_53_4 3240 26 100 176084065 14313945545 = (176084418, 14314064689) := by decide +kernel
private theorem shapeUG344_112_112_53_4_18 : pluckerChunk 344 112 112 53 456 4 56 cML_shapeUG344_112_112_53_4 rIL_shapeUG344_112_112_53_4 3240 26 74 176084418 14314064689 = (176084418, 14314064689) := by decide +kernel
private theorem shapeUG344_112_112_53_4_19 : pluckerChunk 344 112 112 53 456 4 56 cML_shapeUG344_112_112_53_4 rIL_shapeUG344_112_112_53_4 3240 26 48 176084418 14314064689 = (176084418, 14314064689) := by decide +kernel
private theorem shapeUG344_112_112_53_4_20 : pluckerChunk 344 112 112 53 456 4 56 cML_shapeUG344_112_112_53_4 rIL_shapeUG344_112_112_53_4 3240 26 22 176084418 14314064689 = (176084418, 14314064689) := by decide +kernel
private theorem shapeUG344_112_112_53_4_21 : pluckerChunk 344 112 112 53 456 4 56 cML_shapeUG344_112_112_53_4 rIL_shapeUG344_112_112_53_4 3240 22 0 176084418 14314064689 = (176084418, 14314064689) := by decide +kernel
theorem shapeUG344_112_112_53_4 : pluckerUGFast 344 112 112 53 456 4 = (176084418, 14314064689) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG344_112_112_53_4 root_shapeUG344_112_112_53_4 cm_shapeUG344_112_112_53_4 rl_shapeUG344_112_112_53_4
  rw [show 112 + 456 = 26 + 542 by decide, pluckerChunk_add, Nat.zero_add, shapeUG344_112_112_53_4_0]
  rw [show 542 = 26 + 516 by decide, pluckerChunk_add, Nat.zero_add, shapeUG344_112_112_53_4_1]
  rw [show 516 = 26 + 490 by decide, pluckerChunk_add, Nat.zero_add, shapeUG344_112_112_53_4_2]
  rw [show 490 = 26 + 464 by decide, pluckerChunk_add, Nat.zero_add, shapeUG344_112_112_53_4_3]
  rw [show 464 = 26 + 438 by decide, pluckerChunk_add, Nat.zero_add, shapeUG344_112_112_53_4_4]
  rw [show 438 = 26 + 412 by decide, pluckerChunk_add, Nat.zero_add, shapeUG344_112_112_53_4_5]
  rw [show 412 = 26 + 386 by decide, pluckerChunk_add, Nat.zero_add, shapeUG344_112_112_53_4_6]
  rw [show 386 = 26 + 360 by decide, pluckerChunk_add, Nat.zero_add, shapeUG344_112_112_53_4_7]
  rw [show 360 = 26 + 334 by decide, pluckerChunk_add, Nat.zero_add, shapeUG344_112_112_53_4_8]
  rw [show 334 = 26 + 308 by decide, pluckerChunk_add, Nat.zero_add, shapeUG344_112_112_53_4_9]
  rw [show 308 = 26 + 282 by decide, pluckerChunk_add, Nat.zero_add, shapeUG344_112_112_53_4_10]
  rw [show 282 = 26 + 256 by decide, pluckerChunk_add, Nat.zero_add, shapeUG344_112_112_53_4_11]
  rw [show 256 = 26 + 230 by decide, pluckerChunk_add, Nat.zero_add, shapeUG344_112_112_53_4_12]
  rw [show 230 = 26 + 204 by decide, pluckerChunk_add, Nat.zero_add, shapeUG344_112_112_53_4_13]
  rw [show 204 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, shapeUG344_112_112_53_4_14]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, shapeUG344_112_112_53_4_15]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, shapeUG344_112_112_53_4_16]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, shapeUG344_112_112_53_4_17]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, shapeUG344_112_112_53_4_18]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, shapeUG344_112_112_53_4_19]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, shapeUG344_112_112_53_4_20]
  exact shapeUG344_112_112_53_4_21

end Koala7000.MiddleBanks
