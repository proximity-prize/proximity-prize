import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

theorem shapeStats167_53_53_23 : triStatsFast 167 53 53 23 = (105276, 10137868, 3579868) := by decide +kernel

private theorem shapeRank123_167_53_53_23_0 : triRankChunk 123 53 53 23 70 98 0 = 465249 := by decide +kernel
private theorem shapeRank123_167_53_53_23_1 : triRankChunk 123 53 53 23 70 28 465249 = 3366291 := by decide +kernel
private theorem shapeRank123_167_53_53_23_2 : triRankChunk 123 53 53 23 28 0 3366291 = 3781521 := by decide +kernel
theorem shapeRank123_167_53_53_23 : triRankFastB 123 167 53 53 23 = 3781521 := by
  apply triRankFastB_of_chunk
  rw [show 167 + 1 = 70 + 98 by decide, triRankChunk_add, Nat.zero_add, shapeRank123_167_53_53_23_0]
  rw [show 98 = 70 + 28 by decide, triRankChunk_add, Nat.zero_add, shapeRank123_167_53_53_23_1]
  exact shapeRank123_167_53_53_23_2

private def cML_shapeUG167_53_53_23_15 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 468, 491, 513, 534, 554, 573, 591, 608, 624, 639, 653, 666, 678, 689, 699, 708, 716, 723, 729, 734, 738, 741, 743]
private def rIL_shapeUG167_53_53_23_15 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510, 540, 570, 601, 632, 664, 696, 729]
private theorem cMF_shapeUG167_53_53_23_15 : cFastB 53 53 23 220 53 53 = 744 := by decide +kernel
private theorem root_shapeUG167_53_53_23_15 : Nat.sqrt 744 = 27 := by decide +kernel
private theorem cm_shapeUG167_53_53_23_15 : buildCMid 53 53 23 220 (nmin (167 + 1) 53) 0 = cML_shapeUG167_53_53_23_15 := by decide +kernel
private theorem rl_shapeUG167_53_53_23_15 : buildRInf 15 744 200 1 = rIL_shapeUG167_53_53_23_15 := by decide +kernel
private theorem shapeUG167_53_53_23_15_0 : pluckerChunk 167 53 53 23 220 15 27 cML_shapeUG167_53_53_23_15 rIL_shapeUG167_53_53_23_15 744 26 247 0 0 = (243565, 4343660) := by decide +kernel
private theorem shapeUG167_53_53_23_15_1 : pluckerChunk 167 53 53 23 220 15 27 cML_shapeUG167_53_53_23_15 rIL_shapeUG167_53_53_23_15 744 26 221 243565 4343660 = (1642948, 32970831) := by decide +kernel
private theorem shapeUG167_53_53_23_15_2 : pluckerChunk 167 53 53 23 220 15 27 cML_shapeUG167_53_53_23_15 rIL_shapeUG167_53_53_23_15 744 26 195 1642948 32970831 = (3747498, 101135177) := by decide +kernel
private theorem shapeUG167_53_53_23_15_3 : pluckerChunk 167 53 53 23 220 15 27 cML_shapeUG167_53_53_23_15 rIL_shapeUG167_53_53_23_15 744 26 169 3747498 101135177 = (5357912, 194373569) := by decide +kernel
private theorem shapeUG167_53_53_23_15_4 : pluckerChunk 167 53 53 23 220 15 27 cML_shapeUG167_53_53_23_15 rIL_shapeUG167_53_53_23_15 744 26 143 5357912 194373569 = (6465382, 287110369) := by decide +kernel
private theorem shapeUG167_53_53_23_15_5 : pluckerChunk 167 53 53 23 220 15 27 cML_shapeUG167_53_53_23_15 rIL_shapeUG167_53_53_23_15 744 26 117 6465382 287110369 = (7069924, 353193995) := by decide +kernel
private theorem shapeUG167_53_53_23_15_6 : pluckerChunk 167 53 53 23 220 15 27 cML_shapeUG167_53_53_23_15 rIL_shapeUG167_53_53_23_15 744 26 91 7069924 353193995 = (7220295, 373285821) := by decide +kernel
private theorem shapeUG167_53_53_23_15_7 : pluckerChunk 167 53 53 23 220 15 27 cML_shapeUG167_53_53_23_15 rIL_shapeUG167_53_53_23_15 744 26 65 7220295 373285821 = (7221169, 373424647) := by decide +kernel
private theorem shapeUG167_53_53_23_15_8 : pluckerChunk 167 53 53 23 220 15 27 cML_shapeUG167_53_53_23_15 rIL_shapeUG167_53_53_23_15 744 26 39 7221169 373424647 = (7221169, 373424647) := by decide +kernel
private theorem shapeUG167_53_53_23_15_9 : pluckerChunk 167 53 53 23 220 15 27 cML_shapeUG167_53_53_23_15 rIL_shapeUG167_53_53_23_15 744 26 13 7221169 373424647 = (7221169, 373424647) := by decide +kernel
private theorem shapeUG167_53_53_23_15_10 : pluckerChunk 167 53 53 23 220 15 27 cML_shapeUG167_53_53_23_15 rIL_shapeUG167_53_53_23_15 744 13 0 7221169 373424647 = (7221169, 373424647) := by decide +kernel
theorem shapeUG167_53_53_23_15 : pluckerUGFast 167 53 53 23 220 15 = (7221169, 373424647) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG167_53_53_23_15 root_shapeUG167_53_53_23_15 cm_shapeUG167_53_53_23_15 rl_shapeUG167_53_53_23_15
  rw [show 53 + 220 = 26 + 247 by decide, pluckerChunk_add, Nat.zero_add, shapeUG167_53_53_23_15_0]
  rw [show 247 = 26 + 221 by decide, pluckerChunk_add, Nat.zero_add, shapeUG167_53_53_23_15_1]
  rw [show 221 = 26 + 195 by decide, pluckerChunk_add, Nat.zero_add, shapeUG167_53_53_23_15_2]
  rw [show 195 = 26 + 169 by decide, pluckerChunk_add, Nat.zero_add, shapeUG167_53_53_23_15_3]
  rw [show 169 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, shapeUG167_53_53_23_15_4]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, shapeUG167_53_53_23_15_5]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, shapeUG167_53_53_23_15_6]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, shapeUG167_53_53_23_15_7]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, shapeUG167_53_53_23_15_8]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, shapeUG167_53_53_23_15_9]
  exact shapeUG167_53_53_23_15_10

private def cML_shapeUG167_53_53_23_23 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 468, 491, 513, 534, 554, 573, 591, 608, 624, 639, 653, 666, 678, 689, 699, 708, 716, 723, 729, 734, 738, 741, 743]
private def rIL_shapeUG167_53_53_23_23 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 468, 504, 541, 578, 616, 654, 693, 732]
private theorem cMF_shapeUG167_53_53_23_23 : cFastB 53 53 23 220 53 53 = 744 := by decide +kernel
private theorem root_shapeUG167_53_53_23_23 : Nat.sqrt 744 = 27 := by decide +kernel
private theorem cm_shapeUG167_53_53_23_23 : buildCMid 53 53 23 220 (nmin (167 + 1) 53) 0 = cML_shapeUG167_53_53_23_23 := by decide +kernel
private theorem rl_shapeUG167_53_53_23_23 : buildRInf 23 744 200 1 = rIL_shapeUG167_53_53_23_23 := by decide +kernel
private theorem shapeUG167_53_53_23_23_0 : pluckerChunk 167 53 53 23 220 23 27 cML_shapeUG167_53_53_23_23 rIL_shapeUG167_53_53_23_23 744 26 247 0 0 = (229733, 5935124) := by decide +kernel
private theorem shapeUG167_53_53_23_23_1 : pluckerChunk 167 53 53 23 220 23 27 cML_shapeUG167_53_53_23_23 rIL_shapeUG167_53_53_23_23 744 26 221 229733 5935124 = (1541028, 43262479) := by decide +kernel
private theorem shapeUG167_53_53_23_23_2 : pluckerChunk 167 53 53 23 220 23 27 cML_shapeUG167_53_53_23_23 rIL_shapeUG167_53_53_23_23 744 26 195 1541028 43262479 = (3474983, 122961494) := by decide +kernel
private theorem shapeUG167_53_53_23_23_3 : pluckerChunk 167 53 53 23 220 23 27 cML_shapeUG167_53_53_23_23 rIL_shapeUG167_53_53_23_23 744 26 169 3474983 122961494 = (4908831, 219160246) := by decide +kernel
private theorem shapeUG167_53_53_23_23_4 : pluckerChunk 167 53 53 23 220 23 27 cML_shapeUG167_53_53_23_23 rIL_shapeUG167_53_53_23_23 744 26 143 4908831 219160246 = (5839735, 305675974) := by decide +kernel
private theorem shapeUG167_53_53_23_23_5 : pluckerChunk 167 53 53 23 220 23 27 cML_shapeUG167_53_53_23_23 rIL_shapeUG167_53_53_23_23 744 26 117 5839735 305675974 = (6268991, 356508738) := by decide +kernel
private theorem shapeUG167_53_53_23_23_6 : pluckerChunk 167 53 53 23 220 23 27 cML_shapeUG167_53_53_23_23 rIL_shapeUG167_53_53_23_23 744 26 91 6268991 356508738 = (6319981, 363751856) := by decide +kernel
private theorem shapeUG167_53_53_23_23_7 : pluckerChunk 167 53 53 23 220 23 27 cML_shapeUG167_53_53_23_23 rIL_shapeUG167_53_53_23_23 744 26 65 6319981 363751856 = (6319981, 363751856) := by decide +kernel
private theorem shapeUG167_53_53_23_23_8 : pluckerChunk 167 53 53 23 220 23 27 cML_shapeUG167_53_53_23_23 rIL_shapeUG167_53_53_23_23 744 26 39 6319981 363751856 = (6319981, 363751856) := by decide +kernel
private theorem shapeUG167_53_53_23_23_9 : pluckerChunk 167 53 53 23 220 23 27 cML_shapeUG167_53_53_23_23 rIL_shapeUG167_53_53_23_23 744 26 13 6319981 363751856 = (6319981, 363751856) := by decide +kernel
private theorem shapeUG167_53_53_23_23_10 : pluckerChunk 167 53 53 23 220 23 27 cML_shapeUG167_53_53_23_23 rIL_shapeUG167_53_53_23_23 744 13 0 6319981 363751856 = (6319981, 363751856) := by decide +kernel
theorem shapeUG167_53_53_23_23 : pluckerUGFast 167 53 53 23 220 23 = (6319981, 363751856) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG167_53_53_23_23 root_shapeUG167_53_53_23_23 cm_shapeUG167_53_53_23_23 rl_shapeUG167_53_53_23_23
  rw [show 53 + 220 = 26 + 247 by decide, pluckerChunk_add, Nat.zero_add, shapeUG167_53_53_23_23_0]
  rw [show 247 = 26 + 221 by decide, pluckerChunk_add, Nat.zero_add, shapeUG167_53_53_23_23_1]
  rw [show 221 = 26 + 195 by decide, pluckerChunk_add, Nat.zero_add, shapeUG167_53_53_23_23_2]
  rw [show 195 = 26 + 169 by decide, pluckerChunk_add, Nat.zero_add, shapeUG167_53_53_23_23_3]
  rw [show 169 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, shapeUG167_53_53_23_23_4]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, shapeUG167_53_53_23_23_5]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, shapeUG167_53_53_23_23_6]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, shapeUG167_53_53_23_23_7]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, shapeUG167_53_53_23_23_8]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, shapeUG167_53_53_23_23_9]
  exact shapeUG167_53_53_23_23_10

end Koala7000.MiddleBanks
