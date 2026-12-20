import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

theorem shapeStats142_44_44_22 : triStatsFast 142 44 44 22 = (64009, 5225462, 1820841) := by decide +kernel

private theorem shapeRank104_142_44_44_22_0 : triRankChunk 104 44 44 22 70 73 0 = 378130 := by decide +kernel
private theorem shapeRank104_142_44_44_22_1 : triRankChunk 104 44 44 22 70 3 378130 = 1938779 := by decide +kernel
private theorem shapeRank104_142_44_44_22_2 : triRankChunk 104 44 44 22 3 0 1938779 = 1939804 := by decide +kernel
theorem shapeRank104_142_44_44_22 : triRankFastB 104 142 44 44 22 = 1939804 := by
  apply triRankFastB_of_chunk
  rw [show 142 + 1 = 70 + 73 by decide, triRankChunk_add, Nat.zero_add, shapeRank104_142_44_44_22_0]
  rw [show 73 = 70 + 3 by decide, triRankChunk_add, Nat.zero_add, shapeRank104_142_44_44_22_1]
  exact shapeRank104_142_44_44_22_2

private def cML_shapeUG142_44_44_22_13 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 298, 319, 339, 358, 376, 393, 409, 424, 438, 451, 463, 474, 484, 493, 501, 508, 514, 519, 523, 526, 528]
private def rIL_shapeUG142_44_44_22_13 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352, 377, 403, 429, 456, 483, 511]
private theorem cMF_shapeUG142_44_44_22_13 : cFastB 44 44 22 186 44 44 = 529 := by decide +kernel
private theorem root_shapeUG142_44_44_22_13 : Nat.sqrt 529 = 23 := by decide +kernel
private theorem cm_shapeUG142_44_44_22_13 : buildCMid 44 44 22 186 (nmin (142 + 1) 44) 0 = cML_shapeUG142_44_44_22_13 := by decide +kernel
private theorem rl_shapeUG142_44_44_22_13 : buildRInf 13 529 200 1 = rIL_shapeUG142_44_44_22_13 := by decide +kernel
private theorem shapeUG142_44_44_22_13_0 : pluckerChunk 142 44 44 22 186 13 23 cML_shapeUG142_44_44_22_13 rIL_shapeUG142_44_44_22_13 529 26 204 0 0 = (203798, 3227664) := by decide +kernel
private theorem shapeUG142_44_44_22_13_1 : pluckerChunk 142 44 44 22 186 13 23 cML_shapeUG142_44_44_22_13 rIL_shapeUG142_44_44_22_13 529 26 178 203798 3227664 = (1279701, 24160661) := by decide +kernel
private theorem shapeUG142_44_44_22_13_2 : pluckerChunk 142 44 44 22 186 13 23 cML_shapeUG142_44_44_22_13 rIL_shapeUG142_44_44_22_13 529 26 152 1279701 24160661 = (2416277, 67248289) := by decide +kernel
private theorem shapeUG142_44_44_22_13_3 : pluckerChunk 142 44 44 22 186 13 23 cML_shapeUG142_44_44_22_13 rIL_shapeUG142_44_44_22_13 529 26 126 2416277 67248289 = (3195432, 116865675) := by decide +kernel
private theorem shapeUG142_44_44_22_13_4 : pluckerChunk 142 44 44 22 186 13 23 cML_shapeUG142_44_44_22_13 rIL_shapeUG142_44_44_22_13 529 26 100 3195432 116865675 = (3616983, 154431312) := by decide +kernel
private theorem shapeUG142_44_44_22_13_5 : pluckerChunk 142 44 44 22 186 13 23 cML_shapeUG142_44_44_22_13 rIL_shapeUG142_44_44_22_13 529 26 74 3616983 154431312 = (3712780, 165211015) := by decide +kernel
private theorem shapeUG142_44_44_22_13_6 : pluckerChunk 142 44 44 22 186 13 23 cML_shapeUG142_44_44_22_13 rIL_shapeUG142_44_44_22_13 529 26 48 3712780 165211015 = (3712862, 165222344) := by decide +kernel
private theorem shapeUG142_44_44_22_13_7 : pluckerChunk 142 44 44 22 186 13 23 cML_shapeUG142_44_44_22_13 rIL_shapeUG142_44_44_22_13 529 26 22 3712862 165222344 = (3712862, 165222344) := by decide +kernel
private theorem shapeUG142_44_44_22_13_8 : pluckerChunk 142 44 44 22 186 13 23 cML_shapeUG142_44_44_22_13 rIL_shapeUG142_44_44_22_13 529 22 0 3712862 165222344 = (3712862, 165222344) := by decide +kernel
theorem shapeUG142_44_44_22_13 : pluckerUGFast 142 44 44 22 186 13 = (3712862, 165222344) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG142_44_44_22_13 root_shapeUG142_44_44_22_13 cm_shapeUG142_44_44_22_13 rl_shapeUG142_44_44_22_13
  rw [show 44 + 186 = 26 + 204 by decide, pluckerChunk_add, Nat.zero_add, shapeUG142_44_44_22_13_0]
  rw [show 204 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, shapeUG142_44_44_22_13_1]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, shapeUG142_44_44_22_13_2]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, shapeUG142_44_44_22_13_3]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, shapeUG142_44_44_22_13_4]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, shapeUG142_44_44_22_13_5]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, shapeUG142_44_44_22_13_6]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, shapeUG142_44_44_22_13_7]
  exact shapeUG142_44_44_22_13_8

private def cML_shapeUG142_44_44_22_22 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 298, 319, 339, 358, 376, 393, 409, 424, 438, 451, 463, 474, 484, 493, 501, 508, 514, 519, 523, 526, 528]
private def rIL_shapeUG142_44_44_22_22 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 431, 466, 501]
private theorem cMF_shapeUG142_44_44_22_22 : cFastB 44 44 22 186 44 44 = 529 := by decide +kernel
private theorem root_shapeUG142_44_44_22_22 : Nat.sqrt 529 = 23 := by decide +kernel
private theorem cm_shapeUG142_44_44_22_22 : buildCMid 44 44 22 186 (nmin (142 + 1) 44) 0 = cML_shapeUG142_44_44_22_22 := by decide +kernel
private theorem rl_shapeUG142_44_44_22_22 : buildRInf 22 529 200 1 = rIL_shapeUG142_44_44_22_22 := by decide +kernel
private theorem shapeUG142_44_44_22_22_0 : pluckerChunk 142 44 44 22 186 22 23 cML_shapeUG142_44_44_22_22 rIL_shapeUG142_44_44_22_22 529 26 204 0 0 = (188237, 4675719) := by decide +kernel
private theorem shapeUG142_44_44_22_22_1 : pluckerChunk 142 44 44 22 186 22 23 cML_shapeUG142_44_44_22_22 rIL_shapeUG142_44_44_22_22 529 26 178 188237 4675719 = (1169139, 32765812) := by decide +kernel
private theorem shapeUG142_44_44_22_22_2 : pluckerChunk 142 44 44 22 186 22 23 cML_shapeUG142_44_44_22_22 rIL_shapeUG142_44_44_22_22 529 26 152 1169139 32765812 = (2169346, 80612130) := by decide +kernel
private theorem shapeUG142_44_44_22_22_3 : pluckerChunk 142 44 44 22 186 22 23 cML_shapeUG142_44_44_22_22 rIL_shapeUG142_44_44_22_22 529 26 126 2169346 80612130 = (2811949, 127901424) := by decide +kernel
private theorem shapeUG142_44_44_22_22_4 : pluckerChunk 142 44 44 22 186 22 23 cML_shapeUG142_44_44_22_22 rIL_shapeUG142_44_44_22_22 529 26 100 2811949 127901424 = (3097573, 156101984) := by decide +kernel
private theorem shapeUG142_44_44_22_22_5 : pluckerChunk 142 44 44 22 186 22 23 cML_shapeUG142_44_44_22_22 rIL_shapeUG142_44_44_22_22 529 26 74 3097573 156101984 = (3123144, 159203850) := by decide +kernel
private theorem shapeUG142_44_44_22_22_6 : pluckerChunk 142 44 44 22 186 22 23 cML_shapeUG142_44_44_22_22 rIL_shapeUG142_44_44_22_22 529 26 48 3123144 159203850 = (3123144, 159203850) := by decide +kernel
private theorem shapeUG142_44_44_22_22_7 : pluckerChunk 142 44 44 22 186 22 23 cML_shapeUG142_44_44_22_22 rIL_shapeUG142_44_44_22_22 529 26 22 3123144 159203850 = (3123144, 159203850) := by decide +kernel
private theorem shapeUG142_44_44_22_22_8 : pluckerChunk 142 44 44 22 186 22 23 cML_shapeUG142_44_44_22_22 rIL_shapeUG142_44_44_22_22 529 22 0 3123144 159203850 = (3123144, 159203850) := by decide +kernel
theorem shapeUG142_44_44_22_22 : pluckerUGFast 142 44 44 22 186 22 = (3123144, 159203850) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG142_44_44_22_22 root_shapeUG142_44_44_22_22 cm_shapeUG142_44_44_22_22 rl_shapeUG142_44_44_22_22
  rw [show 44 + 186 = 26 + 204 by decide, pluckerChunk_add, Nat.zero_add, shapeUG142_44_44_22_22_0]
  rw [show 204 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, shapeUG142_44_44_22_22_1]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, shapeUG142_44_44_22_22_2]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, shapeUG142_44_44_22_22_3]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, shapeUG142_44_44_22_22_4]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, shapeUG142_44_44_22_22_5]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, shapeUG142_44_44_22_22_6]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, shapeUG142_44_44_22_22_7]
  exact shapeUG142_44_44_22_22_8

private def cML_shapeUG142_44_44_22_25 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 298, 319, 339, 358, 376, 393, 409, 424, 438, 451, 463, 474, 484, 493, 501, 508, 514, 519, 523, 526, 528]
private def rIL_shapeUG142_44_44_22_25 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507]
private theorem cMF_shapeUG142_44_44_22_25 : cFastB 44 44 22 186 44 44 = 529 := by decide +kernel
private theorem root_shapeUG142_44_44_22_25 : Nat.sqrt 529 = 23 := by decide +kernel
private theorem cm_shapeUG142_44_44_22_25 : buildCMid 44 44 22 186 (nmin (142 + 1) 44) 0 = cML_shapeUG142_44_44_22_25 := by decide +kernel
private theorem rl_shapeUG142_44_44_22_25 : buildRInf 25 529 200 1 = rIL_shapeUG142_44_44_22_25 := by decide +kernel
private theorem shapeUG142_44_44_22_25_0 : pluckerChunk 142 44 44 22 186 25 23 cML_shapeUG142_44_44_22_25 rIL_shapeUG142_44_44_22_25 529 26 204 0 0 = (183050, 5096160) := by decide +kernel
private theorem shapeUG142_44_44_22_25_1 : pluckerChunk 142 44 44 22 186 25 23 cML_shapeUG142_44_44_22_25 rIL_shapeUG142_44_44_22_25 529 26 178 183050 5096160 = (1132825, 35154471) := by decide +kernel
private theorem shapeUG142_44_44_22_25_2 : pluckerChunk 142 44 44 22 186 25 23 cML_shapeUG142_44_44_22_25 rIL_shapeUG142_44_44_22_25 529 26 152 1132825 35154471 = (2091510, 83892433) := by decide +kernel
private theorem shapeUG142_44_44_22_25_3 : pluckerChunk 142 44 44 22 186 25 23 cML_shapeUG142_44_44_22_25 rIL_shapeUG142_44_44_22_25 529 26 126 2091510 83892433 = (2692591, 129914227) := by decide +kernel
private theorem shapeUG142_44_44_22_25_4 : pluckerChunk 142 44 44 22 186 25 23 cML_shapeUG142_44_44_22_25 rIL_shapeUG142_44_44_22_25 529 26 100 2692591 129914227 = (2937853, 154814201) := by decide +kernel
private theorem shapeUG142_44_44_22_25_5 : pluckerChunk 142 44 44 22 186 25 23 cML_shapeUG142_44_44_22_25 rIL_shapeUG142_44_44_22_25 529 26 74 2937853 154814201 = (2952266, 156604494) := by decide +kernel
private theorem shapeUG142_44_44_22_25_6 : pluckerChunk 142 44 44 22 186 25 23 cML_shapeUG142_44_44_22_25 rIL_shapeUG142_44_44_22_25 529 26 48 2952266 156604494 = (2952266, 156604494) := by decide +kernel
private theorem shapeUG142_44_44_22_25_7 : pluckerChunk 142 44 44 22 186 25 23 cML_shapeUG142_44_44_22_25 rIL_shapeUG142_44_44_22_25 529 26 22 2952266 156604494 = (2952266, 156604494) := by decide +kernel
private theorem shapeUG142_44_44_22_25_8 : pluckerChunk 142 44 44 22 186 25 23 cML_shapeUG142_44_44_22_25 rIL_shapeUG142_44_44_22_25 529 22 0 2952266 156604494 = (2952266, 156604494) := by decide +kernel
theorem shapeUG142_44_44_22_25 : pluckerUGFast 142 44 44 22 186 25 = (2952266, 156604494) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG142_44_44_22_25 root_shapeUG142_44_44_22_25 cm_shapeUG142_44_44_22_25 rl_shapeUG142_44_44_22_25
  rw [show 44 + 186 = 26 + 204 by decide, pluckerChunk_add, Nat.zero_add, shapeUG142_44_44_22_25_0]
  rw [show 204 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, shapeUG142_44_44_22_25_1]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, shapeUG142_44_44_22_25_2]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, shapeUG142_44_44_22_25_3]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, shapeUG142_44_44_22_25_4]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, shapeUG142_44_44_22_25_5]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, shapeUG142_44_44_22_25_6]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, shapeUG142_44_44_22_25_7]
  exact shapeUG142_44_44_22_25_8

end Koala7000.MiddleBanks
