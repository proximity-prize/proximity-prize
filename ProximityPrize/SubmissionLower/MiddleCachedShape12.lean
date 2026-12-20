import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

theorem shapeStats135_41_41_17 : triStatsFast 135 41 41 17 = (51975, 4023300, 1359843) := by decide +kernel

private theorem shapeRank99_135_41_41_17_0 : triRankChunk 99 41 41 17 70 66 0 = 338853 := by decide +kernel
private theorem shapeRank99_135_41_41_17_1 : triRankChunk 99 41 41 17 66 0 338853 = 1508433 := by decide +kernel
theorem shapeRank99_135_41_41_17 : triRankFastB 99 135 41 41 17 = 1508433 := by
  apply triRankFastB_of_chunk
  rw [show 135 + 1 = 70 + 66 by decide, triRankChunk_add, Nat.zero_add, shapeRank99_135_41_41_17_0]
  exact shapeRank99_135_41_41_17_1

private def cML_shapeUG135_41_41_17_17 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 314, 330, 345, 359, 372, 384, 395, 405, 414, 422, 429, 435, 440, 444, 447, 449]
private def rIL_shapeUG135_41_41_17_17 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441]
private theorem cMF_shapeUG135_41_41_17_17 : cFastB 41 41 17 176 41 41 = 450 := by decide +kernel
private theorem root_shapeUG135_41_41_17_17 : Nat.sqrt 450 = 21 := by decide +kernel
private theorem cm_shapeUG135_41_41_17_17 : buildCMid 41 41 17 176 (nmin (135 + 1) 41) 0 = cML_shapeUG135_41_41_17_17 := by decide +kernel
private theorem rl_shapeUG135_41_41_17_17 : buildRInf 17 450 200 1 = rIL_shapeUG135_41_41_17_17 := by decide +kernel
private theorem shapeUG135_41_41_17_17_0 : pluckerChunk 135 41 41 17 176 17 21 cML_shapeUG135_41_41_17_17 rIL_shapeUG135_41_41_17_17 450 26 191 0 0 = (184779, 3666018) := by decide +kernel
private theorem shapeUG135_41_41_17_17_1 : pluckerChunk 135 41 41 17 176 17 21 cML_shapeUG135_41_41_17_17 rIL_shapeUG135_41_41_17_17 450 26 165 184779 3666018 = (1072234, 25521851) := by decide +kernel
private theorem shapeUG135_41_41_17_17_2 : pluckerChunk 135 41 41 17 176 17 21 cML_shapeUG135_41_41_17_17 rIL_shapeUG135_41_41_17_17 450 26 139 1072234 25521851 = (1885046, 62529354) := by decide +kernel
private theorem shapeUG135_41_41_17_17_3 : pluckerChunk 135 41 41 17 176 17 21 cML_shapeUG135_41_41_17_17 rIL_shapeUG135_41_41_17_17 450 26 113 1885046 62529354 = (2393658, 98758781) := by decide +kernel
private theorem shapeUG135_41_41_17_17_4 : pluckerChunk 135 41 41 17 176 17 21 cML_shapeUG135_41_41_17_17 rIL_shapeUG135_41_41_17_17 450 26 87 2393658 98758781 = (2599366, 118523286) := by decide +kernel
private theorem shapeUG135_41_41_17_17_5 : pluckerChunk 135 41 41 17 176 17 21 cML_shapeUG135_41_41_17_17 rIL_shapeUG135_41_41_17_17 450 26 61 2599366 118523286 = (2610489, 119841385) := by decide +kernel
private theorem shapeUG135_41_41_17_17_6 : pluckerChunk 135 41 41 17 176 17 21 cML_shapeUG135_41_41_17_17 rIL_shapeUG135_41_41_17_17 450 26 35 2610489 119841385 = (2610489, 119841385) := by decide +kernel
private theorem shapeUG135_41_41_17_17_7 : pluckerChunk 135 41 41 17 176 17 21 cML_shapeUG135_41_41_17_17 rIL_shapeUG135_41_41_17_17 450 26 9 2610489 119841385 = (2610489, 119841385) := by decide +kernel
private theorem shapeUG135_41_41_17_17_8 : pluckerChunk 135 41 41 17 176 17 21 cML_shapeUG135_41_41_17_17 rIL_shapeUG135_41_41_17_17 450 9 0 2610489 119841385 = (2610489, 119841385) := by decide +kernel
theorem shapeUG135_41_41_17_17 : pluckerUGFast 135 41 41 17 176 17 = (2610489, 119841385) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG135_41_41_17_17 root_shapeUG135_41_41_17_17 cm_shapeUG135_41_41_17_17 rl_shapeUG135_41_41_17_17
  rw [show 41 + 176 = 26 + 191 by decide, pluckerChunk_add, Nat.zero_add, shapeUG135_41_41_17_17_0]
  rw [show 191 = 26 + 165 by decide, pluckerChunk_add, Nat.zero_add, shapeUG135_41_41_17_17_1]
  rw [show 165 = 26 + 139 by decide, pluckerChunk_add, Nat.zero_add, shapeUG135_41_41_17_17_2]
  rw [show 139 = 26 + 113 by decide, pluckerChunk_add, Nat.zero_add, shapeUG135_41_41_17_17_3]
  rw [show 113 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, shapeUG135_41_41_17_17_4]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, shapeUG135_41_41_17_17_5]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, shapeUG135_41_41_17_17_6]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, shapeUG135_41_41_17_17_7]
  exact shapeUG135_41_41_17_17_8

end Koala7000.MiddleBanks
