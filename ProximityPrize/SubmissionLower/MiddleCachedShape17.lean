import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

theorem shapeStats152_48_48_24 : triStatsFast 152 48 48 24 = (80625, 7062500, 2502100) := by decide +kernel

private theorem shapeRank112_152_48_48_24_0 : triRankChunk 112 48 48 24 70 83 0 = 431855 := by decide +kernel
private theorem shapeRank112_152_48_48_24_1 : triRankChunk 112 48 48 24 70 13 431855 = 2595530 := by decide +kernel
private theorem shapeRank112_152_48_48_24_2 : triRankChunk 112 48 48 24 13 0 2595530 = 2642395 := by decide +kernel
theorem shapeRank112_152_48_48_24 : triRankFastB 112 152 48 48 24 = 2642395 := by
  apply triRankFastB_of_chunk
  rw [show 152 + 1 = 70 + 83 by decide, triRankChunk_add, Nat.zero_add, shapeRank112_152_48_48_24_0]
  rw [show 83 = 70 + 13 by decide, triRankChunk_add, Nat.zero_add, shapeRank112_152_48_48_24_1]
  exact shapeRank112_152_48_48_24_2

private def cML_shapeUG152_48_48_24_13 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 349, 372, 394, 415, 435, 454, 472, 489, 505, 520, 534, 547, 559, 570, 580, 589, 597, 604, 610, 615, 619, 622, 624]
private def rIL_shapeUG152_48_48_24_13 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352, 377, 403, 429, 456, 483, 511, 539, 568, 597]
private theorem cMF_shapeUG152_48_48_24_13 : cFastB 48 48 24 200 48 48 = 625 := by decide +kernel
private theorem root_shapeUG152_48_48_24_13 : Nat.sqrt 625 = 25 := by decide +kernel
private theorem cm_shapeUG152_48_48_24_13 : buildCMid 48 48 24 200 (nmin (152 + 1) 48) 0 = cML_shapeUG152_48_48_24_13 := by decide +kernel
private theorem rl_shapeUG152_48_48_24_13 : buildRInf 13 625 200 1 = rIL_shapeUG152_48_48_24_13 := by decide +kernel
private theorem shapeUG152_48_48_24_13_0 : pluckerChunk 152 48 48 24 200 13 25 cML_shapeUG152_48_48_24_13 rIL_shapeUG152_48_48_24_13 625 26 222 0 0 = (221088, 3501084) := by decide +kernel
private theorem shapeUG152_48_48_24_13_1 : pluckerChunk 152 48 48 24 200 13 25 cML_shapeUG152_48_48_24_13 rIL_shapeUG152_48_48_24_13 625 26 196 221088 3501084 = (1461386, 26670226) := by decide +kernel
private theorem shapeUG152_48_48_24_13_2 : pluckerChunk 152 48 48 24 200 13 25 cML_shapeUG152_48_48_24_13 rIL_shapeUG152_48_48_24_13 625 26 170 1461386 26670226 = (2996634, 79130255) := by decide +kernel
private theorem shapeUG152_48_48_24_13_3 : pluckerChunk 152 48 48 24 200 13 25 cML_shapeUG152_48_48_24_13 rIL_shapeUG152_48_48_24_13 625 26 144 2996634 79130255 = (4111215, 145870669) := by decide +kernel
private theorem shapeUG152_48_48_24_13_4 : pluckerChunk 152 48 48 24 200 13 25 cML_shapeUG152_48_48_24_13 rIL_shapeUG152_48_48_24_13 625 26 118 4111215 145870669 = (4803296, 205081795) := by decide +kernel
private theorem shapeUG152_48_48_24_13_5 : pluckerChunk 152 48 48 24 200 13 25 cML_shapeUG152_48_48_24_13 rIL_shapeUG152_48_48_24_13 625 26 92 4803296 205081795 = (5078092, 235409124) := by decide +kernel
private theorem shapeUG152_48_48_24_13_6 : pluckerChunk 152 48 48 24 200 13 25 cML_shapeUG152_48_48_24_13 rIL_shapeUG152_48_48_24_13 625 26 66 5078092 235409124 = (5096908, 237911725) := by decide +kernel
private theorem shapeUG152_48_48_24_13_7 : pluckerChunk 152 48 48 24 200 13 25 cML_shapeUG152_48_48_24_13 rIL_shapeUG152_48_48_24_13 625 26 40 5096908 237911725 = (5096908, 237911725) := by decide +kernel
private theorem shapeUG152_48_48_24_13_8 : pluckerChunk 152 48 48 24 200 13 25 cML_shapeUG152_48_48_24_13 rIL_shapeUG152_48_48_24_13 625 26 14 5096908 237911725 = (5096908, 237911725) := by decide +kernel
private theorem shapeUG152_48_48_24_13_9 : pluckerChunk 152 48 48 24 200 13 25 cML_shapeUG152_48_48_24_13 rIL_shapeUG152_48_48_24_13 625 14 0 5096908 237911725 = (5096908, 237911725) := by decide +kernel
theorem shapeUG152_48_48_24_13 : pluckerUGFast 152 48 48 24 200 13 = (5096908, 237911725) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG152_48_48_24_13 root_shapeUG152_48_48_24_13 cm_shapeUG152_48_48_24_13 rl_shapeUG152_48_48_24_13
  rw [show 48 + 200 = 26 + 222 by decide, pluckerChunk_add, Nat.zero_add, shapeUG152_48_48_24_13_0]
  rw [show 222 = 26 + 196 by decide, pluckerChunk_add, Nat.zero_add, shapeUG152_48_48_24_13_1]
  rw [show 196 = 26 + 170 by decide, pluckerChunk_add, Nat.zero_add, shapeUG152_48_48_24_13_2]
  rw [show 170 = 26 + 144 by decide, pluckerChunk_add, Nat.zero_add, shapeUG152_48_48_24_13_3]
  rw [show 144 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, shapeUG152_48_48_24_13_4]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, shapeUG152_48_48_24_13_5]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, shapeUG152_48_48_24_13_6]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, shapeUG152_48_48_24_13_7]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, shapeUG152_48_48_24_13_8]
  exact shapeUG152_48_48_24_13_9

private def cML_shapeUG152_48_48_24_26 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 349, 372, 394, 415, 435, 454, 472, 489, 505, 520, 534, 547, 559, 570, 580, 589, 597, 604, 610, 615, 619, 622, 624]
private def rIL_shapeUG152_48_48_24_26 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 587]
private theorem cMF_shapeUG152_48_48_24_26 : cFastB 48 48 24 200 48 48 = 625 := by decide +kernel
private theorem root_shapeUG152_48_48_24_26 : Nat.sqrt 625 = 25 := by decide +kernel
private theorem cm_shapeUG152_48_48_24_26 : buildCMid 48 48 24 200 (nmin (152 + 1) 48) 0 = cML_shapeUG152_48_48_24_26 := by decide +kernel
private theorem rl_shapeUG152_48_48_24_26 : buildRInf 26 625 200 1 = rIL_shapeUG152_48_48_24_26 := by decide +kernel
private theorem shapeUG152_48_48_24_26_0 : pluckerChunk 152 48 48 24 200 26 25 cML_shapeUG152_48_48_24_26 rIL_shapeUG152_48_48_24_26 625 26 222 0 0 = (198611, 5727581) := by decide +kernel
private theorem shapeUG152_48_48_24_26_1 : pluckerChunk 152 48 48 24 200 26 25 cML_shapeUG152_48_48_24_26 rIL_shapeUG152_48_48_24_26 625 26 196 198611 5727581 = (1296826, 40612047) := by decide +kernel
private theorem shapeUG152_48_48_24_26_2 : pluckerChunk 152 48 48 24 200 26 25 cML_shapeUG152_48_48_24_26 rIL_shapeUG152_48_48_24_26 625 26 170 1296826 40612047 = (2600730, 103741643) := by decide +kernel
private theorem shapeUG152_48_48_24_26_3 : pluckerChunk 152 48 48 24 200 26 25 cML_shapeUG152_48_48_24_26 rIL_shapeUG152_48_48_24_26 625 26 144 2600730 103741643 = (3482117, 169186971) := by decide +kernel
private theorem shapeUG152_48_48_24_26_4 : pluckerChunk 152 48 48 24 200 26 25 cML_shapeUG152_48_48_24_26 rIL_shapeUG152_48_48_24_26 625 26 118 3482117 169186971 = (3941020, 214977955) := by decide +kernel
private theorem shapeUG152_48_48_24_26_5 : pluckerChunk 152 48 48 24 200 26 25 cML_shapeUG152_48_48_24_26 rIL_shapeUG152_48_48_24_26 625 26 92 3941020 214977955 = (4028008, 225703470) := by decide +kernel
private theorem shapeUG152_48_48_24_26_6 : pluckerChunk 152 48 48 24 200 26 25 cML_shapeUG152_48_48_24_26 rIL_shapeUG152_48_48_24_26 625 26 66 4028008 225703470 = (4028008, 225703470) := by decide +kernel
private theorem shapeUG152_48_48_24_26_7 : pluckerChunk 152 48 48 24 200 26 25 cML_shapeUG152_48_48_24_26 rIL_shapeUG152_48_48_24_26 625 26 40 4028008 225703470 = (4028008, 225703470) := by decide +kernel
private theorem shapeUG152_48_48_24_26_8 : pluckerChunk 152 48 48 24 200 26 25 cML_shapeUG152_48_48_24_26 rIL_shapeUG152_48_48_24_26 625 26 14 4028008 225703470 = (4028008, 225703470) := by decide +kernel
private theorem shapeUG152_48_48_24_26_9 : pluckerChunk 152 48 48 24 200 26 25 cML_shapeUG152_48_48_24_26 rIL_shapeUG152_48_48_24_26 625 14 0 4028008 225703470 = (4028008, 225703470) := by decide +kernel
theorem shapeUG152_48_48_24_26 : pluckerUGFast 152 48 48 24 200 26 = (4028008, 225703470) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG152_48_48_24_26 root_shapeUG152_48_48_24_26 cm_shapeUG152_48_48_24_26 rl_shapeUG152_48_48_24_26
  rw [show 48 + 200 = 26 + 222 by decide, pluckerChunk_add, Nat.zero_add, shapeUG152_48_48_24_26_0]
  rw [show 222 = 26 + 196 by decide, pluckerChunk_add, Nat.zero_add, shapeUG152_48_48_24_26_1]
  rw [show 196 = 26 + 170 by decide, pluckerChunk_add, Nat.zero_add, shapeUG152_48_48_24_26_2]
  rw [show 170 = 26 + 144 by decide, pluckerChunk_add, Nat.zero_add, shapeUG152_48_48_24_26_3]
  rw [show 144 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, shapeUG152_48_48_24_26_4]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, shapeUG152_48_48_24_26_5]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, shapeUG152_48_48_24_26_6]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, shapeUG152_48_48_24_26_7]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, shapeUG152_48_48_24_26_8]
  exact shapeUG152_48_48_24_26_9

end Koala7000.MiddleBanks
