import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

theorem shapeStats192_60_60_27 : triStatsFast 192 60 60 27 = (155176, 17147662, 6000806) := by decide +kernel

private theorem shapeRank141_192_60_60_27_0 : triRankChunk 141 60 60 27 70 123 0 = 494237 := by decide +kernel
private theorem shapeRank141_192_60_60_27_1 : triRankChunk 141 60 60 27 70 53 494237 = 4101183 := by decide +kernel
private theorem shapeRank141_192_60_60_27_2 : triRankChunk 141 60 60 27 53 0 4101183 = 6374923 := by decide +kernel
theorem shapeRank141_192_60_60_27 : triRankFastB 141 192 60 60 27 = 6374923 := by
  apply triRankFastB_of_chunk
  rw [show 192 + 1 = 70 + 123 by decide, triRankChunk_add, Nat.zero_add, shapeRank141_192_60_60_27_0]
  rw [show 123 = 70 + 53 by decide, triRankChunk_add, Nat.zero_add, shapeRank141_192_60_60_27_1]
  exact shapeRank141_192_60_60_27_2

private def cML_shapeUG192_60_60_27_17 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 601, 627, 652, 676, 699, 721, 742, 762, 781, 799, 816, 832, 847, 861, 874, 886, 897, 907, 916, 924, 931, 937, 942, 946, 949, 951]
private def rIL_shapeUG192_60_60_27_17 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441, 471, 502, 533, 565, 597, 630, 663, 697, 731, 766, 801, 837, 873, 910, 947]
private theorem cMF_shapeUG192_60_60_27_17 : cFastB 60 60 27 252 60 60 = 952 := by decide +kernel
private theorem root_shapeUG192_60_60_27_17 : Nat.sqrt 952 = 30 := by decide +kernel
private theorem cm_shapeUG192_60_60_27_17 : buildCMid 60 60 27 252 (nmin (192 + 1) 60) 0 = cML_shapeUG192_60_60_27_17 := by decide +kernel
private theorem rl_shapeUG192_60_60_27_17 : buildRInf 17 952 200 1 = rIL_shapeUG192_60_60_27_17 := by decide +kernel
private theorem shapeUG192_60_60_27_17_0 : pluckerChunk 192 60 60 27 252 17 30 cML_shapeUG192_60_60_27_17 rIL_shapeUG192_60_60_27_17 952 26 286 0 0 = (283332, 5618724) := by decide +kernel
private theorem shapeUG192_60_60_27_17_1 : pluckerChunk 192 60 60 27 252 17 30 cML_shapeUG192_60_60_27_17 rIL_shapeUG192_60_60_27_17 952 26 260 283332 5618724 = (1938024, 42719235) := by decide +kernel
private theorem shapeUG192_60_60_27_17_2 : pluckerChunk 192 60 60 27 252 17 30 cML_shapeUG192_60_60_27_17 rIL_shapeUG192_60_60_27_17 952 26 234 1938024 42719235 = (5111419, 137848328) := by decide +kernel
private theorem shapeUG192_60_60_27_17_3 : pluckerChunk 192 60 60 27 252 17 30 cML_shapeUG192_60_60_27_17 rIL_shapeUG192_60_60_27_17 952 26 208 5111419 137848328 = (7813778, 282733006) := by decide +kernel
private theorem shapeUG192_60_60_27_17_4 : pluckerChunk 192 60 60 27 252 17 30 cML_shapeUG192_60_60_27_17 rIL_shapeUG192_60_60_27_17 952 26 182 7813778 282733006 = (9872614, 446507838) := by decide +kernel
private theorem shapeUG192_60_60_27_17_5 : pluckerChunk 192 60 60 27 252 17 30 cML_shapeUG192_60_60_27_17 rIL_shapeUG192_60_60_27_17 952 26 156 9872614 446507838 = (11287898, 595710814) := by decide +kernel
private theorem shapeUG192_60_60_27_17_6 : pluckerChunk 192 60 60 27 252 17 30 cML_shapeUG192_60_60_27_17 rIL_shapeUG192_60_60_27_17 952 26 130 11287898 595710814 = (12059780, 696895977) := by decide +kernel
private theorem shapeUG192_60_60_27_17_7 : pluckerChunk 192 60 60 27 252 17 30 cML_shapeUG192_60_60_27_17 rIL_shapeUG192_60_60_27_17 952 26 104 12059780 696895977 = (12259550, 728042951) := by decide +kernel
private theorem shapeUG192_60_60_27_17_8 : pluckerChunk 192 60 60 27 252 17 30 cML_shapeUG192_60_60_27_17 rIL_shapeUG192_60_60_27_17 952 26 78 12259550 728042951 = (12261738, 728439674) := by decide +kernel
private theorem shapeUG192_60_60_27_17_9 : pluckerChunk 192 60 60 27 252 17 30 cML_shapeUG192_60_60_27_17 rIL_shapeUG192_60_60_27_17 952 26 52 12261738 728439674 = (12261738, 728439674) := by decide +kernel
private theorem shapeUG192_60_60_27_17_10 : pluckerChunk 192 60 60 27 252 17 30 cML_shapeUG192_60_60_27_17 rIL_shapeUG192_60_60_27_17 952 26 26 12261738 728439674 = (12261738, 728439674) := by decide +kernel
private theorem shapeUG192_60_60_27_17_11 : pluckerChunk 192 60 60 27 252 17 30 cML_shapeUG192_60_60_27_17 rIL_shapeUG192_60_60_27_17 952 26 0 12261738 728439674 = (12261738, 728439674) := by decide +kernel
theorem shapeUG192_60_60_27_17 : pluckerUGFast 192 60 60 27 252 17 = (12261738, 728439674) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG192_60_60_27_17 root_shapeUG192_60_60_27_17 cm_shapeUG192_60_60_27_17 rl_shapeUG192_60_60_27_17
  rw [show 60 + 252 = 26 + 286 by decide, pluckerChunk_add, Nat.zero_add, shapeUG192_60_60_27_17_0]
  rw [show 286 = 26 + 260 by decide, pluckerChunk_add, Nat.zero_add, shapeUG192_60_60_27_17_1]
  rw [show 260 = 26 + 234 by decide, pluckerChunk_add, Nat.zero_add, shapeUG192_60_60_27_17_2]
  rw [show 234 = 26 + 208 by decide, pluckerChunk_add, Nat.zero_add, shapeUG192_60_60_27_17_3]
  rw [show 208 = 26 + 182 by decide, pluckerChunk_add, Nat.zero_add, shapeUG192_60_60_27_17_4]
  rw [show 182 = 26 + 156 by decide, pluckerChunk_add, Nat.zero_add, shapeUG192_60_60_27_17_5]
  rw [show 156 = 26 + 130 by decide, pluckerChunk_add, Nat.zero_add, shapeUG192_60_60_27_17_6]
  rw [show 130 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, shapeUG192_60_60_27_17_7]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, shapeUG192_60_60_27_17_8]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, shapeUG192_60_60_27_17_9]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, shapeUG192_60_60_27_17_10]
  exact shapeUG192_60_60_27_17_11

private def cML_shapeUG192_60_60_27_47 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 601, 627, 652, 676, 699, 721, 742, 762, 781, 799, 816, 832, 847, 861, 874, 886, 897, 907, 916, 924, 931, 937, 942, 946, 949, 951]
private def rIL_shapeUG192_60_60_27_47 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919]
private theorem cMF_shapeUG192_60_60_27_47 : cFastB 60 60 27 252 60 60 = 952 := by decide +kernel
private theorem root_shapeUG192_60_60_27_47 : Nat.sqrt 952 = 30 := by decide +kernel
private theorem cm_shapeUG192_60_60_27_47 : buildCMid 60 60 27 252 (nmin (192 + 1) 60) 0 = cML_shapeUG192_60_60_27_47 := by decide +kernel
private theorem rl_shapeUG192_60_60_27_47 : buildRInf 47 952 200 1 = rIL_shapeUG192_60_60_27_47 := by decide +kernel
private theorem shapeUG192_60_60_27_47_0 : pluckerChunk 192 60 60 27 252 47 30 cML_shapeUG192_60_60_27_47 rIL_shapeUG192_60_60_27_47 952 26 286 0 0 = (231462, 11534844) := by decide +kernel
private theorem shapeUG192_60_60_27_47_1 : pluckerChunk 192 60 60 27 252 47 30 cML_shapeUG192_60_60_27_47 rIL_shapeUG192_60_60_27_47 952 26 260 231462 11534844 = (1555434, 80976885) := by decide +kernel
private theorem shapeUG192_60_60_27_47_2 : pluckerChunk 192 60 60 27 252 47 30 cML_shapeUG192_60_60_27_47 rIL_shapeUG192_60_60_27_47 952 26 234 1555434 80976885 = (4000217, 229265034) := by decide +kernel
private theorem shapeUG192_60_60_27_47_3 : pluckerChunk 192 60 60 27 252 47 30 cML_shapeUG192_60_60_27_47 rIL_shapeUG192_60_60_27_47 952 26 208 4000217 229265034 = (5924659, 393054868) := by decide +kernel
private theorem shapeUG192_60_60_27_47_4 : pluckerChunk 192 60 60 27 252 47 30 cML_shapeUG192_60_60_27_47 rIL_shapeUG192_60_60_27_47 952 26 182 5924659 393054868 = (7205549, 535284358) := by decide +kernel
private theorem shapeUG192_60_60_27_47_5 : pluckerChunk 192 60 60 27 252 47 30 cML_shapeUG192_60_60_27_47 rIL_shapeUG192_60_60_27_47 952 26 156 7205549 535284358 = (7843802, 622608974) := by decide +kernel
private theorem shapeUG192_60_60_27_47_6 : pluckerChunk 192 60 60 27 252 47 30 cML_shapeUG192_60_60_27_47 rIL_shapeUG192_60_60_27_47 952 26 130 7843802 622608974 = (7953788, 640357757) := by decide +kernel
private theorem shapeUG192_60_60_27_47_7 : pluckerChunk 192 60 60 27 252 47 30 cML_shapeUG192_60_60_27_47 rIL_shapeUG192_60_60_27_47 952 26 104 7953788 640357757 = (7953788, 640357757) := by decide +kernel
private theorem shapeUG192_60_60_27_47_8 : pluckerChunk 192 60 60 27 252 47 30 cML_shapeUG192_60_60_27_47 rIL_shapeUG192_60_60_27_47 952 26 78 7953788 640357757 = (7953788, 640357757) := by decide +kernel
private theorem shapeUG192_60_60_27_47_9 : pluckerChunk 192 60 60 27 252 47 30 cML_shapeUG192_60_60_27_47 rIL_shapeUG192_60_60_27_47 952 26 52 7953788 640357757 = (7953788, 640357757) := by decide +kernel
private theorem shapeUG192_60_60_27_47_10 : pluckerChunk 192 60 60 27 252 47 30 cML_shapeUG192_60_60_27_47 rIL_shapeUG192_60_60_27_47 952 26 26 7953788 640357757 = (7953788, 640357757) := by decide +kernel
private theorem shapeUG192_60_60_27_47_11 : pluckerChunk 192 60 60 27 252 47 30 cML_shapeUG192_60_60_27_47 rIL_shapeUG192_60_60_27_47 952 26 0 7953788 640357757 = (7953788, 640357757) := by decide +kernel
theorem shapeUG192_60_60_27_47 : pluckerUGFast 192 60 60 27 252 47 = (7953788, 640357757) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG192_60_60_27_47 root_shapeUG192_60_60_27_47 cm_shapeUG192_60_60_27_47 rl_shapeUG192_60_60_27_47
  rw [show 60 + 252 = 26 + 286 by decide, pluckerChunk_add, Nat.zero_add, shapeUG192_60_60_27_47_0]
  rw [show 286 = 26 + 260 by decide, pluckerChunk_add, Nat.zero_add, shapeUG192_60_60_27_47_1]
  rw [show 260 = 26 + 234 by decide, pluckerChunk_add, Nat.zero_add, shapeUG192_60_60_27_47_2]
  rw [show 234 = 26 + 208 by decide, pluckerChunk_add, Nat.zero_add, shapeUG192_60_60_27_47_3]
  rw [show 208 = 26 + 182 by decide, pluckerChunk_add, Nat.zero_add, shapeUG192_60_60_27_47_4]
  rw [show 182 = 26 + 156 by decide, pluckerChunk_add, Nat.zero_add, shapeUG192_60_60_27_47_5]
  rw [show 156 = 26 + 130 by decide, pluckerChunk_add, Nat.zero_add, shapeUG192_60_60_27_47_6]
  rw [show 130 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, shapeUG192_60_60_27_47_7]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, shapeUG192_60_60_27_47_8]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, shapeUG192_60_60_27_47_9]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, shapeUG192_60_60_27_47_10]
  exact shapeUG192_60_60_27_47_11

end Koala7000.MiddleBanks
