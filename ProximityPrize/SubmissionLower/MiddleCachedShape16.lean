import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

theorem shapeStats149_47_47_22 : triStatsFast 149 47 47 22 = (75647, 6494579, 2293836) := by decide +kernel

private theorem shapeRank110_149_47_47_22_0 : triRankChunk 110 47 47 22 70 80 0 = 425616 := by decide +kernel
private theorem shapeRank110_149_47_47_22_1 : triRankChunk 110 47 47 22 70 10 425616 = 2419458 := by decide +kernel
private theorem shapeRank110_149_47_47_22_2 : triRankChunk 110 47 47 22 10 0 2419458 = 2442173 := by decide +kernel
theorem shapeRank110_149_47_47_22 : triRankFastB 110 149 47 47 22 = 2442173 := by
  apply triRankFastB_of_chunk
  rw [show 149 + 1 = 70 + 80 by decide, triRankChunk_add, Nat.zero_add, shapeRank110_149_47_47_22_0]
  rw [show 80 = 70 + 10 by decide, triRankChunk_add, Nat.zero_add, shapeRank110_149_47_47_22_1]
  exact shapeRank110_149_47_47_22_2

private def cML_shapeUG149_47_47_22_13 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 367, 388, 408, 427, 445, 462, 478, 493, 507, 520, 532, 543, 553, 562, 570, 577, 583, 588, 592, 595, 597]
private def rIL_shapeUG149_47_47_22_13 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352, 377, 403, 429, 456, 483, 511, 539, 568, 597]
private theorem cMF_shapeUG149_47_47_22_13 : cFastB 47 47 22 196 47 47 = 598 := by decide +kernel
private theorem root_shapeUG149_47_47_22_13 : Nat.sqrt 598 = 24 := by decide +kernel
private theorem cm_shapeUG149_47_47_22_13 : buildCMid 47 47 22 196 (nmin (149 + 1) 47) 0 = cML_shapeUG149_47_47_22_13 := by decide +kernel
private theorem rl_shapeUG149_47_47_22_13 : buildRInf 13 598 200 1 = rIL_shapeUG149_47_47_22_13 := by decide +kernel
private theorem shapeUG149_47_47_22_13_0 : pluckerChunk 149 47 47 22 196 13 24 cML_shapeUG149_47_47_22_13 rIL_shapeUG149_47_47_22_13 598 26 217 0 0 = (215901, 3419058) := by decide +kernel
private theorem shapeUG149_47_47_22_13_1 : pluckerChunk 149 47 47 22 196 13 24 cML_shapeUG149_47_47_22_13 rIL_shapeUG149_47_47_22_13 598 26 191 215901 3419058 = (1411042, 25934416) := by decide +kernel
private theorem shapeUG149_47_47_22_13_2 : pluckerChunk 149 47 47 22 196 13 24 cML_shapeUG149_47_47_22_13 rIL_shapeUG149_47_47_22_13 598 26 165 1411042 25934416 = (2825588, 75646356) := by decide +kernel
private theorem shapeUG149_47_47_22_13_3 : pluckerChunk 149 47 47 22 196 13 24 cML_shapeUG149_47_47_22_13 rIL_shapeUG149_47_47_22_13 598 26 139 2825588 75646356 = (3837014, 137230905) := by decide +kernel
private theorem shapeUG149_47_47_22_13_4 : pluckerChunk 149 47 47 22 196 13 24 cML_shapeUG149_47_47_22_13 rIL_shapeUG149_47_47_22_13 598 26 113 3837014 137230905 = (4444192, 189761786) := by decide +kernel
private theorem shapeUG149_47_47_22_13_5 : pluckerChunk 149 47 47 22 196 13 24 cML_shapeUG149_47_47_22_13 rIL_shapeUG149_47_47_22_13 598 26 87 4444192 189761786 = (4657052, 213398764) := by decide +kernel
private theorem shapeUG149_47_47_22_13_6 : pluckerChunk 149 47 47 22 196 13 24 cML_shapeUG149_47_47_22_13 rIL_shapeUG149_47_47_22_13 598 26 61 4657052 213398764 = (4665129, 214480122) := by decide +kernel
private theorem shapeUG149_47_47_22_13_7 : pluckerChunk 149 47 47 22 196 13 24 cML_shapeUG149_47_47_22_13 rIL_shapeUG149_47_47_22_13 598 26 35 4665129 214480122 = (4665129, 214480122) := by decide +kernel
private theorem shapeUG149_47_47_22_13_8 : pluckerChunk 149 47 47 22 196 13 24 cML_shapeUG149_47_47_22_13 rIL_shapeUG149_47_47_22_13 598 26 9 4665129 214480122 = (4665129, 214480122) := by decide +kernel
private theorem shapeUG149_47_47_22_13_9 : pluckerChunk 149 47 47 22 196 13 24 cML_shapeUG149_47_47_22_13 rIL_shapeUG149_47_47_22_13 598 9 0 4665129 214480122 = (4665129, 214480122) := by decide +kernel
theorem shapeUG149_47_47_22_13 : pluckerUGFast 149 47 47 22 196 13 = (4665129, 214480122) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG149_47_47_22_13 root_shapeUG149_47_47_22_13 cm_shapeUG149_47_47_22_13 rl_shapeUG149_47_47_22_13
  rw [show 47 + 196 = 26 + 217 by decide, pluckerChunk_add, Nat.zero_add, shapeUG149_47_47_22_13_0]
  rw [show 217 = 26 + 191 by decide, pluckerChunk_add, Nat.zero_add, shapeUG149_47_47_22_13_1]
  rw [show 191 = 26 + 165 by decide, pluckerChunk_add, Nat.zero_add, shapeUG149_47_47_22_13_2]
  rw [show 165 = 26 + 139 by decide, pluckerChunk_add, Nat.zero_add, shapeUG149_47_47_22_13_3]
  rw [show 139 = 26 + 113 by decide, pluckerChunk_add, Nat.zero_add, shapeUG149_47_47_22_13_4]
  rw [show 113 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, shapeUG149_47_47_22_13_5]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, shapeUG149_47_47_22_13_6]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, shapeUG149_47_47_22_13_7]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, shapeUG149_47_47_22_13_8]
  exact shapeUG149_47_47_22_13_9

private def cML_shapeUG149_47_47_22_25 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 367, 388, 408, 427, 445, 462, 478, 493, 507, 520, 532, 543, 553, 562, 570, 577, 583, 588, 592, 595, 597]
private def rIL_shapeUG149_47_47_22_25 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 546, 585]
private theorem cMF_shapeUG149_47_47_22_25 : cFastB 47 47 22 196 47 47 = 598 := by decide +kernel
private theorem root_shapeUG149_47_47_22_25 : Nat.sqrt 598 = 24 := by decide +kernel
private theorem cm_shapeUG149_47_47_22_25 : buildCMid 47 47 22 196 (nmin (149 + 1) 47) 0 = cML_shapeUG149_47_47_22_25 := by decide +kernel
private theorem rl_shapeUG149_47_47_22_25 : buildRInf 25 598 200 1 = rIL_shapeUG149_47_47_22_25 := by decide +kernel
private theorem shapeUG149_47_47_22_25_0 : pluckerChunk 149 47 47 22 196 25 24 cML_shapeUG149_47_47_22_25 rIL_shapeUG149_47_47_22_25 598 26 217 0 0 = (195153, 5432790) := by decide +kernel
private theorem shapeUG149_47_47_22_25_1 : pluckerChunk 149 47 47 22 196 25 24 cML_shapeUG149_47_47_22_25 rIL_shapeUG149_47_47_22_25 598 26 191 195153 5432790 = (1260098, 38392915) := by decide +kernel
private theorem shapeUG149_47_47_22_25_2 : pluckerChunk 149 47 47 22 196 25 24 cML_shapeUG149_47_47_22_25 rIL_shapeUG149_47_47_22_25 598 26 165 1260098 38392915 = (2470142, 96847230) := by decide +kernel
private theorem shapeUG149_47_47_22_25_3 : pluckerChunk 149 47 47 22 196 25 24 cML_shapeUG149_47_47_22_25 rIL_shapeUG149_47_47_22_25 598 26 139 2470142 96847230 = (3275934, 156576055) := by decide +kernel
private theorem shapeUG149_47_47_22_25_4 : pluckerChunk 149 47 47 22 196 25 24 cML_shapeUG149_47_47_22_25 rIL_shapeUG149_47_47_22_25 598 26 113 3275934 156576055 = (3677559, 196565476) := by decide +kernel
private theorem shapeUG149_47_47_22_25_5 : pluckerChunk 149 47 47 22 196 25 24 cML_shapeUG149_47_47_22_25 rIL_shapeUG149_47_47_22_25 598 26 87 3677559 196565476 = (3739917, 204219002) := by decide +kernel
private theorem shapeUG149_47_47_22_25_6 : pluckerChunk 149 47 47 22 196 25 24 cML_shapeUG149_47_47_22_25 rIL_shapeUG149_47_47_22_25 598 26 61 3739917 204219002 = (3739917, 204219002) := by decide +kernel
private theorem shapeUG149_47_47_22_25_7 : pluckerChunk 149 47 47 22 196 25 24 cML_shapeUG149_47_47_22_25 rIL_shapeUG149_47_47_22_25 598 26 35 3739917 204219002 = (3739917, 204219002) := by decide +kernel
private theorem shapeUG149_47_47_22_25_8 : pluckerChunk 149 47 47 22 196 25 24 cML_shapeUG149_47_47_22_25 rIL_shapeUG149_47_47_22_25 598 26 9 3739917 204219002 = (3739917, 204219002) := by decide +kernel
private theorem shapeUG149_47_47_22_25_9 : pluckerChunk 149 47 47 22 196 25 24 cML_shapeUG149_47_47_22_25 rIL_shapeUG149_47_47_22_25 598 9 0 3739917 204219002 = (3739917, 204219002) := by decide +kernel
theorem shapeUG149_47_47_22_25 : pluckerUGFast 149 47 47 22 196 25 = (3739917, 204219002) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG149_47_47_22_25 root_shapeUG149_47_47_22_25 cm_shapeUG149_47_47_22_25 rl_shapeUG149_47_47_22_25
  rw [show 47 + 196 = 26 + 217 by decide, pluckerChunk_add, Nat.zero_add, shapeUG149_47_47_22_25_0]
  rw [show 217 = 26 + 191 by decide, pluckerChunk_add, Nat.zero_add, shapeUG149_47_47_22_25_1]
  rw [show 191 = 26 + 165 by decide, pluckerChunk_add, Nat.zero_add, shapeUG149_47_47_22_25_2]
  rw [show 165 = 26 + 139 by decide, pluckerChunk_add, Nat.zero_add, shapeUG149_47_47_22_25_3]
  rw [show 139 = 26 + 113 by decide, pluckerChunk_add, Nat.zero_add, shapeUG149_47_47_22_25_4]
  rw [show 113 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, shapeUG149_47_47_22_25_5]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, shapeUG149_47_47_22_25_6]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, shapeUG149_47_47_22_25_7]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, shapeUG149_47_47_22_25_8]
  exact shapeUG149_47_47_22_25_9

end Koala7000.MiddleBanks
