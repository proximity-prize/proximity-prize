import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

theorem shapeStats169_53_53_22 : triStatsFast 169 53 53 22 = (105616, 10276400, 3575028) := by decide +kernel

private theorem shapeRank124_169_53_53_22_0 : triRankChunk 124 53 53 22 70 100 0 = 440538 := by decide +kernel
private theorem shapeRank124_169_53_53_22_1 : triRankChunk 124 53 53 22 70 30 440538 = 3314333 := by decide +kernel
private theorem shapeRank124_169_53_53_22_2 : triRankChunk 124 53 53 22 30 0 3314333 = 3813387 := by decide +kernel
theorem shapeRank124_169_53_53_22 : triRankFastB 124 169 53 53 22 = 3813387 := by
  apply triRankFastB_of_chunk
  rw [show 169 + 1 = 70 + 100 by decide, triRankChunk_add, Nat.zero_add, shapeRank124_169_53_53_22_0]
  rw [show 100 = 70 + 30 by decide, triRankChunk_add, Nat.zero_add, shapeRank124_169_53_53_22_1]
  exact shapeRank124_169_53_53_22_2

private def cML_shapeUG169_53_53_22_14 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 437, 460, 483, 505, 526, 546, 565, 583, 600, 616, 631, 645, 658, 670, 681, 691, 700, 708, 715, 721, 726, 730, 733, 735]
private def rIL_shapeUG169_53_53_22_14 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526, 555, 585, 615, 646, 677, 709]
private theorem cMF_shapeUG169_53_53_22_14 : cFastB 53 53 22 222 53 53 = 736 := by decide +kernel
private theorem root_shapeUG169_53_53_22_14 : Nat.sqrt 736 = 27 := by decide +kernel
private theorem cm_shapeUG169_53_53_22_14 : buildCMid 53 53 22 222 (nmin (169 + 1) 53) 0 = cML_shapeUG169_53_53_22_14 := by decide +kernel
private theorem rl_shapeUG169_53_53_22_14 : buildRInf 14 736 200 1 = rIL_shapeUG169_53_53_22_14 := by decide +kernel
private theorem shapeUG169_53_53_22_14_0 : pluckerChunk 169 53 53 22 222 14 27 cML_shapeUG169_53_53_22_14 rIL_shapeUG169_53_53_22_14 736 26 249 0 0 = (248752, 4187308) := by decide +kernel
private theorem shapeUG169_53_53_22_14_1 : pluckerChunk 169 53 53 22 222 14 27 cML_shapeUG169_53_53_22_14 rIL_shapeUG169_53_53_22_14 736 26 223 248752 4187308 = (1678271, 32030218) := by decide +kernel
private theorem shapeUG169_53_53_22_14_2 : pluckerChunk 169 53 53 22 222 14 27 cML_shapeUG169_53_53_22_14 rIL_shapeUG169_53_53_22_14 736 26 197 1678271 32030218 = (3818575, 99141796) := by decide +kernel
private theorem shapeUG169_53_53_22_14_3 : pluckerChunk 169 53 53 22 222 14 27 cML_shapeUG169_53_53_22_14 rIL_shapeUG169_53_53_22_14 736 26 171 3818575 99141796 = (5471785, 192980268) := by decide +kernel
private theorem shapeUG169_53_53_22_14_4 : pluckerChunk 169 53 53 22 222 14 27 cML_shapeUG169_53_53_22_14 rIL_shapeUG169_53_53_22_14 736 26 145 5471785 192980268 = (6627459, 288453308) := by decide +kernel
private theorem shapeUG169_53_53_22_14_5 : pluckerChunk 169 53 53 22 222 14 27 cML_shapeUG169_53_53_22_14 rIL_shapeUG169_53_53_22_14 736 26 119 6627459 288453308 = (7285597, 359688988) := by decide +kernel
private theorem shapeUG169_53_53_22_14_6 : pluckerChunk 169 53 53 22 222 14 27 cML_shapeUG169_53_53_22_14 rIL_shapeUG169_53_53_22_14 736 26 93 7285597 359688988 = (7478413, 385295830) := by decide +kernel
private theorem shapeUG169_53_53_22_14_7 : pluckerChunk 169 53 53 22 222 14 27 cML_shapeUG169_53_53_22_14 rIL_shapeUG169_53_53_22_14 736 26 67 7478413 385295830 = (7481993, 385857350) := by decide +kernel
private theorem shapeUG169_53_53_22_14_8 : pluckerChunk 169 53 53 22 222 14 27 cML_shapeUG169_53_53_22_14 rIL_shapeUG169_53_53_22_14 736 26 41 7481993 385857350 = (7481993, 385857350) := by decide +kernel
private theorem shapeUG169_53_53_22_14_9 : pluckerChunk 169 53 53 22 222 14 27 cML_shapeUG169_53_53_22_14 rIL_shapeUG169_53_53_22_14 736 26 15 7481993 385857350 = (7481993, 385857350) := by decide +kernel
private theorem shapeUG169_53_53_22_14_10 : pluckerChunk 169 53 53 22 222 14 27 cML_shapeUG169_53_53_22_14 rIL_shapeUG169_53_53_22_14 736 15 0 7481993 385857350 = (7481993, 385857350) := by decide +kernel
theorem shapeUG169_53_53_22_14 : pluckerUGFast 169 53 53 22 222 14 = (7481993, 385857350) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG169_53_53_22_14 root_shapeUG169_53_53_22_14 cm_shapeUG169_53_53_22_14 rl_shapeUG169_53_53_22_14
  rw [show 53 + 222 = 26 + 249 by decide, pluckerChunk_add, Nat.zero_add, shapeUG169_53_53_22_14_0]
  rw [show 249 = 26 + 223 by decide, pluckerChunk_add, Nat.zero_add, shapeUG169_53_53_22_14_1]
  rw [show 223 = 26 + 197 by decide, pluckerChunk_add, Nat.zero_add, shapeUG169_53_53_22_14_2]
  rw [show 197 = 26 + 171 by decide, pluckerChunk_add, Nat.zero_add, shapeUG169_53_53_22_14_3]
  rw [show 171 = 26 + 145 by decide, pluckerChunk_add, Nat.zero_add, shapeUG169_53_53_22_14_4]
  rw [show 145 = 26 + 119 by decide, pluckerChunk_add, Nat.zero_add, shapeUG169_53_53_22_14_5]
  rw [show 119 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, shapeUG169_53_53_22_14_6]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, shapeUG169_53_53_22_14_7]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, shapeUG169_53_53_22_14_8]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, shapeUG169_53_53_22_14_9]
  exact shapeUG169_53_53_22_14_10

private def cML_shapeUG169_53_53_22_22 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 437, 460, 483, 505, 526, 546, 565, 583, 600, 616, 631, 645, 658, 670, 681, 691, 700, 708, 715, 721, 726, 730, 733, 735]
private def rIL_shapeUG169_53_53_22_22 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 431, 466, 501, 537, 573, 610, 647, 685, 723]
private theorem cMF_shapeUG169_53_53_22_22 : cFastB 53 53 22 222 53 53 = 736 := by decide +kernel
private theorem root_shapeUG169_53_53_22_22 : Nat.sqrt 736 = 27 := by decide +kernel
private theorem cm_shapeUG169_53_53_22_22 : buildCMid 53 53 22 222 (nmin (169 + 1) 53) 0 = cML_shapeUG169_53_53_22_22 := by decide +kernel
private theorem rl_shapeUG169_53_53_22_22 : buildRInf 22 736 200 1 = rIL_shapeUG169_53_53_22_22 := by decide +kernel
private theorem shapeUG169_53_53_22_22_0 : pluckerChunk 169 53 53 22 222 22 27 cML_shapeUG169_53_53_22_22 rIL_shapeUG169_53_53_22_22 736 26 249 0 0 = (234920, 5834100) := by decide +kernel
private theorem shapeUG169_53_53_22_22_1 : pluckerChunk 169 53 53 22 222 22 27 cML_shapeUG169_53_53_22_22 rIL_shapeUG169_53_53_22_22 736 26 223 234920 5834100 = (1576519, 42708954) := by decide +kernel
private theorem shapeUG169_53_53_22_22_2 : pluckerChunk 169 53 53 22 222 22 27 cML_shapeUG169_53_53_22_22 rIL_shapeUG169_53_53_22_22 736 26 197 1576519 42708954 = (3545674, 122065125) := by decide +kernel
private theorem shapeUG169_53_53_22_22_3 : pluckerChunk 169 53 53 22 222 22 27 cML_shapeUG169_53_53_22_22 rIL_shapeUG169_53_53_22_22 736 26 171 3545674 122065125 = (5020316, 219645517) := by decide +kernel
private theorem shapeUG169_53_53_22_22_4 : pluckerChunk 169 53 53 22 222 22 27 cML_shapeUG169_53_53_22_22 rIL_shapeUG169_53_53_22_22 736 26 145 5020316 219645517 = (5997422, 309574941) := by decide +kernel
private theorem shapeUG169_53_53_22_22_5 : pluckerChunk 169 53 53 22 222 22 27 cML_shapeUG169_53_53_22_22 rIL_shapeUG169_53_53_22_22 736 26 119 5997422 309574941 = (6477402, 366027552) := by decide +kernel
private theorem shapeUG169_53_53_22_22_6 : pluckerChunk 169 53 53 22 222 22 27 cML_shapeUG169_53_53_22_22 rIL_shapeUG169_53_53_22_22 736 26 93 6477402 366027552 = (6551697, 376535431) := by decide +kernel
private theorem shapeUG169_53_53_22_22_7 : pluckerChunk 169 53 53 22 222 22 27 cML_shapeUG169_53_53_22_22 rIL_shapeUG169_53_53_22_22 736 26 67 6551697 376535431 = (6551697, 376535431) := by decide +kernel
private theorem shapeUG169_53_53_22_22_8 : pluckerChunk 169 53 53 22 222 22 27 cML_shapeUG169_53_53_22_22 rIL_shapeUG169_53_53_22_22 736 26 41 6551697 376535431 = (6551697, 376535431) := by decide +kernel
private theorem shapeUG169_53_53_22_22_9 : pluckerChunk 169 53 53 22 222 22 27 cML_shapeUG169_53_53_22_22 rIL_shapeUG169_53_53_22_22 736 26 15 6551697 376535431 = (6551697, 376535431) := by decide +kernel
private theorem shapeUG169_53_53_22_22_10 : pluckerChunk 169 53 53 22 222 22 27 cML_shapeUG169_53_53_22_22 rIL_shapeUG169_53_53_22_22 736 15 0 6551697 376535431 = (6551697, 376535431) := by decide +kernel
theorem shapeUG169_53_53_22_22 : pluckerUGFast 169 53 53 22 222 22 = (6551697, 376535431) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG169_53_53_22_22 root_shapeUG169_53_53_22_22 cm_shapeUG169_53_53_22_22 rl_shapeUG169_53_53_22_22
  rw [show 53 + 222 = 26 + 249 by decide, pluckerChunk_add, Nat.zero_add, shapeUG169_53_53_22_22_0]
  rw [show 249 = 26 + 223 by decide, pluckerChunk_add, Nat.zero_add, shapeUG169_53_53_22_22_1]
  rw [show 223 = 26 + 197 by decide, pluckerChunk_add, Nat.zero_add, shapeUG169_53_53_22_22_2]
  rw [show 197 = 26 + 171 by decide, pluckerChunk_add, Nat.zero_add, shapeUG169_53_53_22_22_3]
  rw [show 171 = 26 + 145 by decide, pluckerChunk_add, Nat.zero_add, shapeUG169_53_53_22_22_4]
  rw [show 145 = 26 + 119 by decide, pluckerChunk_add, Nat.zero_add, shapeUG169_53_53_22_22_5]
  rw [show 119 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, shapeUG169_53_53_22_22_6]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, shapeUG169_53_53_22_22_7]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, shapeUG169_53_53_22_22_8]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, shapeUG169_53_53_22_22_9]
  exact shapeUG169_53_53_22_22_10

end Koala7000.MiddleBanks
