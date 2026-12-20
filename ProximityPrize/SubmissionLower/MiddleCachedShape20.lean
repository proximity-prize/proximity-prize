import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

theorem shapeStats168_52_52_20 : triStatsFast 168 52 52 20 = (99099, 9568482, 3259102) := by decide +kernel

private theorem shapeRank123_168_52_52_20_0 : triRankChunk 123 52 52 20 70 99 0 = 408578 := by decide +kernel
private theorem shapeRank123_168_52_52_20_1 : triRankChunk 123 52 52 20 70 29 408578 = 3102138 := by decide +kernel
private theorem shapeRank123_168_52_52_20_2 : triRankChunk 123 52 52 20 29 0 3102138 = 3549018 := by decide +kernel
theorem shapeRank123_168_52_52_20 : triRankFastB 123 168 52 52 20 = 3549018 := by
  apply triRankFastB_of_chunk
  rw [show 168 + 1 = 70 + 99 by decide, triRankChunk_add, Nat.zero_add, shapeRank123_168_52_52_20_0]
  rw [show 99 = 70 + 29 by decide, triRankChunk_add, Nat.zero_add, shapeRank123_168_52_52_20_1]
  exact shapeRank123_168_52_52_20_2

private def cML_shapeUG168_52_52_20_14 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 378, 399, 420, 441, 462, 483, 503, 522, 540, 557, 573, 588, 602, 615, 627, 638, 648, 657, 665, 672, 678, 683, 687, 690, 692]
private def rIL_shapeUG168_52_52_20_14 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526, 555, 585, 615, 646, 677]
private theorem cMF_shapeUG168_52_52_20_14 : cFastB 52 52 20 220 52 52 = 693 := by decide +kernel
private theorem root_shapeUG168_52_52_20_14 : Nat.sqrt 693 = 26 := by decide +kernel
private theorem cm_shapeUG168_52_52_20_14 : buildCMid 52 52 20 220 (nmin (168 + 1) 52) 0 = cML_shapeUG168_52_52_20_14 := by decide +kernel
private theorem rl_shapeUG168_52_52_20_14 : buildRInf 14 693 200 1 = rIL_shapeUG168_52_52_20_14 := by decide +kernel
private theorem shapeUG168_52_52_20_14_0 : pluckerChunk 168 52 52 20 220 14 26 cML_shapeUG168_52_52_20_14 rIL_shapeUG168_52_52_20_14 693 26 246 0 0 = (247023, 4158237) := by decide +kernel
private theorem shapeUG168_52_52_20_14_1 : pluckerChunk 168 52 52 20 220 14 26 cML_shapeUG168_52_52_20_14 rIL_shapeUG168_52_52_20_14 693 26 220 247023 4158237 = (1653125, 31678662) := by decide +kernel
private theorem shapeUG168_52_52_20_14_2 : pluckerChunk 168 52 52 20 220 14 26 cML_shapeUG168_52_52_20_14 rIL_shapeUG168_52_52_20_14 693 26 194 1653125 31678662 = (3640823, 96268552) := by decide +kernel
private theorem shapeUG168_52_52_20_14_3 : pluckerChunk 168 52 52 20 220 14 26 cML_shapeUG168_52_52_20_14 rIL_shapeUG168_52_52_20_14 693 26 168 3640823 96268552 = (5165190, 184787138) := by decide +kernel
private theorem shapeUG168_52_52_20_14_4 : pluckerChunk 168 52 52 20 220 14 26 cML_shapeUG168_52_52_20_14 rIL_shapeUG168_52_52_20_14 693 26 142 5165190 184787138 = (6221089, 273401716) := by decide +kernel
private theorem shapeUG168_52_52_20_14_5 : pluckerChunk 168 52 52 20 220 14 26 cML_shapeUG168_52_52_20_14 rIL_shapeUG168_52_52_20_14 693 26 116 6221089 273401716 = (6808521, 337751947) := by decide +kernel
private theorem shapeUG168_52_52_20_14_6 : pluckerChunk 168 52 52 20 220 14 26 cML_shapeUG168_52_52_20_14 rIL_shapeUG168_52_52_20_14 693 26 90 6808521 337751947 = (6964534, 358655866) := by decide +kernel
private theorem shapeUG168_52_52_20_14_7 : pluckerChunk 168 52 52 20 220 14 26 cML_shapeUG168_52_52_20_14 rIL_shapeUG168_52_52_20_14 693 26 64 6964534 358655866 = (6965944, 358879587) := by decide +kernel
private theorem shapeUG168_52_52_20_14_8 : pluckerChunk 168 52 52 20 220 14 26 cML_shapeUG168_52_52_20_14 rIL_shapeUG168_52_52_20_14 693 26 38 6965944 358879587 = (6965944, 358879587) := by decide +kernel
private theorem shapeUG168_52_52_20_14_9 : pluckerChunk 168 52 52 20 220 14 26 cML_shapeUG168_52_52_20_14 rIL_shapeUG168_52_52_20_14 693 26 12 6965944 358879587 = (6965944, 358879587) := by decide +kernel
private theorem shapeUG168_52_52_20_14_10 : pluckerChunk 168 52 52 20 220 14 26 cML_shapeUG168_52_52_20_14 rIL_shapeUG168_52_52_20_14 693 12 0 6965944 358879587 = (6965944, 358879587) := by decide +kernel
theorem shapeUG168_52_52_20_14 : pluckerUGFast 168 52 52 20 220 14 = (6965944, 358879587) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG168_52_52_20_14 root_shapeUG168_52_52_20_14 cm_shapeUG168_52_52_20_14 rl_shapeUG168_52_52_20_14
  rw [show 52 + 220 = 26 + 246 by decide, pluckerChunk_add, Nat.zero_add, shapeUG168_52_52_20_14_0]
  rw [show 246 = 26 + 220 by decide, pluckerChunk_add, Nat.zero_add, shapeUG168_52_52_20_14_1]
  rw [show 220 = 26 + 194 by decide, pluckerChunk_add, Nat.zero_add, shapeUG168_52_52_20_14_2]
  rw [show 194 = 26 + 168 by decide, pluckerChunk_add, Nat.zero_add, shapeUG168_52_52_20_14_3]
  rw [show 168 = 26 + 142 by decide, pluckerChunk_add, Nat.zero_add, shapeUG168_52_52_20_14_4]
  rw [show 142 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, shapeUG168_52_52_20_14_5]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, shapeUG168_52_52_20_14_6]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, shapeUG168_52_52_20_14_7]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, shapeUG168_52_52_20_14_8]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, shapeUG168_52_52_20_14_9]
  exact shapeUG168_52_52_20_14_10

private def cML_shapeUG168_52_52_20_20 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 378, 399, 420, 441, 462, 483, 503, 522, 540, 557, 573, 588, 602, 615, 627, 638, 648, 657, 665, 672, 678, 683, 687, 690, 692]
private def rIL_shapeUG168_52_52_20_20 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 362, 394, 426, 459, 492, 526, 560, 595, 630, 666]
private theorem cMF_shapeUG168_52_52_20_20 : cFastB 52 52 20 220 52 52 = 693 := by decide +kernel
private theorem root_shapeUG168_52_52_20_20 : Nat.sqrt 693 = 26 := by decide +kernel
private theorem cm_shapeUG168_52_52_20_20 : buildCMid 52 52 20 220 (nmin (168 + 1) 52) 0 = cML_shapeUG168_52_52_20_20 := by decide +kernel
private theorem rl_shapeUG168_52_52_20_20 : buildRInf 20 693 200 1 = rIL_shapeUG168_52_52_20_20 := by decide +kernel
private theorem shapeUG168_52_52_20_20_0 : pluckerChunk 168 52 52 20 220 20 26 cML_shapeUG168_52_52_20_20 rIL_shapeUG168_52_52_20_20 693 26 246 0 0 = (236649, 5403705) := by decide +kernel
private theorem shapeUG168_52_52_20_20_1 : pluckerChunk 168 52 52 20 220 20 26 cML_shapeUG168_52_52_20_20 rIL_shapeUG168_52_52_20_20 693 26 220 236649 5403705 = (1577357, 39697278) := by decide +kernel
private theorem shapeUG168_52_52_20_20_2 : pluckerChunk 168 52 52 20 220 20 26 cML_shapeUG168_52_52_20_20 rIL_shapeUG168_52_52_20_20 693 26 194 1577357 39697278 = (3442457, 112986692) := by decide +kernel
private theorem shapeUG168_52_52_20_20_3 : pluckerChunk 168 52 52 20 220 20 26 cML_shapeUG168_52_52_20_20 rIL_shapeUG168_52_52_20_20 693 26 168 3442457 112986692 = (4839554, 204071192) := by decide +kernel
private theorem shapeUG168_52_52_20_20_4 : pluckerChunk 168 52 52 20 220 20 26 cML_shapeUG168_52_52_20_20 rIL_shapeUG168_52_52_20_20 693 26 142 4839554 204071192 = (5768183, 288633644) := by decide +kernel
private theorem shapeUG168_52_52_20_20_5 : pluckerChunk 168 52 52 20 220 20 26 cML_shapeUG168_52_52_20_20 rIL_shapeUG168_52_52_20_20 693 26 116 5768183 288633644 = (6228600, 342341338) := by decide +kernel
private theorem shapeUG168_52_52_20_20_6 : pluckerChunk 168 52 52 20 220 20 26 cML_shapeUG168_52_52_20_20 rIL_shapeUG168_52_52_20_20 693 26 90 6228600 342341338 = (6302129, 352670352) := by decide +kernel
private theorem shapeUG168_52_52_20_20_7 : pluckerChunk 168 52 52 20 220 20 26 cML_shapeUG168_52_52_20_20 rIL_shapeUG168_52_52_20_20 693 26 64 6302129 352670352 = (6302129, 352670352) := by decide +kernel
private theorem shapeUG168_52_52_20_20_8 : pluckerChunk 168 52 52 20 220 20 26 cML_shapeUG168_52_52_20_20 rIL_shapeUG168_52_52_20_20 693 26 38 6302129 352670352 = (6302129, 352670352) := by decide +kernel
private theorem shapeUG168_52_52_20_20_9 : pluckerChunk 168 52 52 20 220 20 26 cML_shapeUG168_52_52_20_20 rIL_shapeUG168_52_52_20_20 693 26 12 6302129 352670352 = (6302129, 352670352) := by decide +kernel
private theorem shapeUG168_52_52_20_20_10 : pluckerChunk 168 52 52 20 220 20 26 cML_shapeUG168_52_52_20_20 rIL_shapeUG168_52_52_20_20 693 12 0 6302129 352670352 = (6302129, 352670352) := by decide +kernel
theorem shapeUG168_52_52_20_20 : pluckerUGFast 168 52 52 20 220 20 = (6302129, 352670352) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG168_52_52_20_20 root_shapeUG168_52_52_20_20 cm_shapeUG168_52_52_20_20 rl_shapeUG168_52_52_20_20
  rw [show 52 + 220 = 26 + 246 by decide, pluckerChunk_add, Nat.zero_add, shapeUG168_52_52_20_20_0]
  rw [show 246 = 26 + 220 by decide, pluckerChunk_add, Nat.zero_add, shapeUG168_52_52_20_20_1]
  rw [show 220 = 26 + 194 by decide, pluckerChunk_add, Nat.zero_add, shapeUG168_52_52_20_20_2]
  rw [show 194 = 26 + 168 by decide, pluckerChunk_add, Nat.zero_add, shapeUG168_52_52_20_20_3]
  rw [show 168 = 26 + 142 by decide, pluckerChunk_add, Nat.zero_add, shapeUG168_52_52_20_20_4]
  rw [show 142 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, shapeUG168_52_52_20_20_5]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, shapeUG168_52_52_20_20_6]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, shapeUG168_52_52_20_20_7]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, shapeUG168_52_52_20_20_8]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, shapeUG168_52_52_20_20_9]
  exact shapeUG168_52_52_20_20_10

end Koala7000.MiddleBanks
