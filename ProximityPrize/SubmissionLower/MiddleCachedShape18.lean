import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

theorem shapeStats166_52_52_22 : triStatsFast 166 52 52 22 = (100533, 9606962, 3345925) := by decide +kernel

private theorem shapeRank122_166_52_52_22_0 : triRankChunk 122 52 52 22 70 97 0 = 438830 := by decide +kernel
private theorem shapeRank122_166_52_52_22_1 : triRankChunk 122 52 52 22 70 27 438830 = 3207521 := by decide +kernel
private theorem shapeRank122_166_52_52_22_2 : triRankChunk 122 52 52 22 27 0 3207521 = 3580121 := by decide +kernel
theorem shapeRank122_166_52_52_22 : triRankFastB 122 166 52 52 22 = 3580121 := by
  apply triRankFastB_of_chunk
  rw [show 166 + 1 = 70 + 97 by decide, triRankChunk_add, Nat.zero_add, shapeRank122_166_52_52_22_0]
  rw [show 97 = 70 + 27 by decide, triRankChunk_add, Nat.zero_add, shapeRank122_166_52_52_22_1]
  exact shapeRank122_166_52_52_22_2

private def cML_shapeUG166_52_52_22_15 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 437, 460, 482, 503, 523, 542, 560, 577, 593, 608, 622, 635, 647, 658, 668, 677, 685, 692, 698, 703, 707, 710, 712]
private def rIL_shapeUG166_52_52_22_15 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510, 540, 570, 601, 632, 664, 696]
private theorem cMF_shapeUG166_52_52_22_15 : cFastB 52 52 22 218 52 52 = 713 := by decide +kernel
private theorem root_shapeUG166_52_52_22_15 : Nat.sqrt 713 = 26 := by decide +kernel
private theorem cm_shapeUG166_52_52_22_15 : buildCMid 52 52 22 218 (nmin (166 + 1) 52) 0 = cML_shapeUG166_52_52_22_15 := by decide +kernel
private theorem rl_shapeUG166_52_52_22_15 : buildRInf 15 713 200 1 = rIL_shapeUG166_52_52_22_15 := by decide +kernel
private theorem shapeUG166_52_52_22_15_0 : pluckerChunk 166 52 52 22 218 15 26 cML_shapeUG166_52_52_22_15 rIL_shapeUG166_52_52_22_15 713 26 244 0 0 = (241836, 4312860) := by decide +kernel
private theorem shapeUG166_52_52_22_15_1 : pluckerChunk 166 52 52 22 218 15 26 cML_shapeUG166_52_52_22_15 rIL_shapeUG166_52_52_22_15 713 26 218 241836 4312860 = (1627395, 32690905) := by decide +kernel
private theorem shapeUG166_52_52_22_15_2 : pluckerChunk 166 52 52 22 218 15 26 cML_shapeUG166_52_52_22_15 rIL_shapeUG166_52_52_22_15 713 26 192 1627395 32690905 = (3619825, 99044020) := by decide +kernel
private theorem shapeUG166_52_52_22_15_3 : pluckerChunk 166 52 52 22 218 15 26 cML_shapeUG166_52_52_22_15 rIL_shapeUG166_52_52_22_15 713 26 166 3619825 99044020 = (5134338, 188318088) := by decide +kernel
private theorem shapeUG166_52_52_22_15_4 : pluckerChunk 166 52 52 22 218 15 26 cML_shapeUG166_52_52_22_15 rIL_shapeUG166_52_52_22_15 713 26 140 5134338 188318088 = (6166863, 275854836) := by decide +kernel
private theorem shapeUG166_52_52_22_15_5 : pluckerChunk 166 52 52 22 218 15 26 cML_shapeUG166_52_52_22_15 rIL_shapeUG166_52_52_22_15 713 26 114 6166863 275854836 = (6717439, 336594931) := by decide +kernel
private theorem shapeUG166_52_52_22_15_6 : pluckerChunk 166 52 52 22 218 15 26 cML_shapeUG166_52_52_22_15 rIL_shapeUG166_52_52_22_15 713 26 88 6717439 336594931 = (6841289, 353241809) := by decide +kernel
private theorem shapeUG166_52_52_22_15_7 : pluckerChunk 166 52 52 22 218 15 26 cML_shapeUG166_52_52_22_15 rIL_shapeUG166_52_52_22_15 713 26 62 6841289 353241809 = (6841519, 353278737) := by decide +kernel
private theorem shapeUG166_52_52_22_15_8 : pluckerChunk 166 52 52 22 218 15 26 cML_shapeUG166_52_52_22_15 rIL_shapeUG166_52_52_22_15 713 26 36 6841519 353278737 = (6841519, 353278737) := by decide +kernel
private theorem shapeUG166_52_52_22_15_9 : pluckerChunk 166 52 52 22 218 15 26 cML_shapeUG166_52_52_22_15 rIL_shapeUG166_52_52_22_15 713 26 10 6841519 353278737 = (6841519, 353278737) := by decide +kernel
private theorem shapeUG166_52_52_22_15_10 : pluckerChunk 166 52 52 22 218 15 26 cML_shapeUG166_52_52_22_15 rIL_shapeUG166_52_52_22_15 713 10 0 6841519 353278737 = (6841519, 353278737) := by decide +kernel
theorem shapeUG166_52_52_22_15 : pluckerUGFast 166 52 52 22 218 15 = (6841519, 353278737) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG166_52_52_22_15 root_shapeUG166_52_52_22_15 cm_shapeUG166_52_52_22_15 rl_shapeUG166_52_52_22_15
  rw [show 52 + 218 = 26 + 244 by decide, pluckerChunk_add, Nat.zero_add, shapeUG166_52_52_22_15_0]
  rw [show 244 = 26 + 218 by decide, pluckerChunk_add, Nat.zero_add, shapeUG166_52_52_22_15_1]
  rw [show 218 = 26 + 192 by decide, pluckerChunk_add, Nat.zero_add, shapeUG166_52_52_22_15_2]
  rw [show 192 = 26 + 166 by decide, pluckerChunk_add, Nat.zero_add, shapeUG166_52_52_22_15_3]
  rw [show 166 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, shapeUG166_52_52_22_15_4]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, shapeUG166_52_52_22_15_5]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, shapeUG166_52_52_22_15_6]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, shapeUG166_52_52_22_15_7]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, shapeUG166_52_52_22_15_8]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, shapeUG166_52_52_22_15_9]
  exact shapeUG166_52_52_22_15_10

private def cML_shapeUG166_52_52_22_22 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 437, 460, 482, 503, 523, 542, 560, 577, 593, 608, 622, 635, 647, 658, 668, 677, 685, 692, 698, 703, 707, 710, 712]
private def rIL_shapeUG166_52_52_22_22 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 431, 466, 501, 537, 573, 610, 647, 685]
private theorem cMF_shapeUG166_52_52_22_22 : cFastB 52 52 22 218 52 52 = 713 := by decide +kernel
private theorem root_shapeUG166_52_52_22_22 : Nat.sqrt 713 = 26 := by decide +kernel
private theorem cm_shapeUG166_52_52_22_22 : buildCMid 52 52 22 218 (nmin (166 + 1) 52) 0 = cML_shapeUG166_52_52_22_22 := by decide +kernel
private theorem rl_shapeUG166_52_52_22_22 : buildRInf 22 713 200 1 = rIL_shapeUG166_52_52_22_22 := by decide +kernel
private theorem shapeUG166_52_52_22_22_0 : pluckerChunk 166 52 52 22 218 22 26 cML_shapeUG166_52_52_22_22 rIL_shapeUG166_52_52_22_22 713 26 244 0 0 = (229733, 5705391) := by decide +kernel
private theorem shapeUG166_52_52_22_22_1 : pluckerChunk 166 52 52 22 218 22 26 cML_shapeUG166_52_52_22_22 rIL_shapeUG166_52_52_22_22 713 26 218 229733 5705391 = (1538362, 41678667) := by decide +kernel
private theorem shapeUG166_52_52_22_22_2 : pluckerChunk 166 52 52 22 218 22 26 cML_shapeUG166_52_52_22_22 rIL_shapeUG166_52_52_22_22 713 26 192 1538362 41678667 = (3386692, 117595581) := by decide +kernel
private theorem shapeUG166_52_52_22_22_3 : pluckerChunk 166 52 52 22 218 22 26 cML_shapeUG166_52_52_22_22 rIL_shapeUG166_52_52_22_22 713 26 166 3386692 117595581 = (4753057, 209133183) := by decide +kernel
private theorem shapeUG166_52_52_22_22_4 : pluckerChunk 166 52 52 22 218 22 26 cML_shapeUG166_52_52_22_22 rIL_shapeUG166_52_52_22_22 713 26 140 4753057 209133183 = (5637434, 291229769) := by decide +kernel
private theorem shapeUG166_52_52_22_22_5 : pluckerChunk 166 52 52 22 218 22 26 cML_shapeUG166_52_52_22_22 rIL_shapeUG166_52_52_22_22 713 26 114 5637434 291229769 = (6041119, 338975630) := by decide +kernel
private theorem shapeUG166_52_52_22_22_6 : pluckerChunk 166 52 52 22 218 22 26 cML_shapeUG166_52_52_22_22 rIL_shapeUG166_52_52_22_22 713 26 88 6041119 338975630 = (6086579, 345422094) := by decide +kernel
private theorem shapeUG166_52_52_22_22_7 : pluckerChunk 166 52 52 22 218 22 26 cML_shapeUG166_52_52_22_22 rIL_shapeUG166_52_52_22_22 713 26 62 6086579 345422094 = (6086579, 345422094) := by decide +kernel
private theorem shapeUG166_52_52_22_22_8 : pluckerChunk 166 52 52 22 218 22 26 cML_shapeUG166_52_52_22_22 rIL_shapeUG166_52_52_22_22 713 26 36 6086579 345422094 = (6086579, 345422094) := by decide +kernel
private theorem shapeUG166_52_52_22_22_9 : pluckerChunk 166 52 52 22 218 22 26 cML_shapeUG166_52_52_22_22 rIL_shapeUG166_52_52_22_22 713 26 10 6086579 345422094 = (6086579, 345422094) := by decide +kernel
private theorem shapeUG166_52_52_22_22_10 : pluckerChunk 166 52 52 22 218 22 26 cML_shapeUG166_52_52_22_22 rIL_shapeUG166_52_52_22_22 713 10 0 6086579 345422094 = (6086579, 345422094) := by decide +kernel
theorem shapeUG166_52_52_22_22 : pluckerUGFast 166 52 52 22 218 22 = (6086579, 345422094) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG166_52_52_22_22 root_shapeUG166_52_52_22_22 cm_shapeUG166_52_52_22_22 rl_shapeUG166_52_52_22_22
  rw [show 52 + 218 = 26 + 244 by decide, pluckerChunk_add, Nat.zero_add, shapeUG166_52_52_22_22_0]
  rw [show 244 = 26 + 218 by decide, pluckerChunk_add, Nat.zero_add, shapeUG166_52_52_22_22_1]
  rw [show 218 = 26 + 192 by decide, pluckerChunk_add, Nat.zero_add, shapeUG166_52_52_22_22_2]
  rw [show 192 = 26 + 166 by decide, pluckerChunk_add, Nat.zero_add, shapeUG166_52_52_22_22_3]
  rw [show 166 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, shapeUG166_52_52_22_22_4]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, shapeUG166_52_52_22_22_5]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, shapeUG166_52_52_22_22_6]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, shapeUG166_52_52_22_22_7]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, shapeUG166_52_52_22_22_8]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, shapeUG166_52_52_22_22_9]
  exact shapeUG166_52_52_22_22_10

end Koala7000.MiddleBanks
