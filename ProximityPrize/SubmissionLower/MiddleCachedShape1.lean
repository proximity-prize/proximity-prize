import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

theorem shapeStats58_18_18_8 : triStatsFast 58 18 18 8 = (4950, 165000, 56700) := by decide +kernel

private theorem shapeRank43_58_18_18_8_0 : triRankChunk 43 18 18 8 59 0 0 = 63806 := by decide +kernel
theorem shapeRank43_58_18_18_8 : triRankFastB 43 58 18 18 8 = 63806 := by
  apply triRankFastB_of_chunk
  exact shapeRank43_58_18_18_8_0

private def cML_shapeUG58_18_18_8_1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 71, 78, 84, 89, 93, 96, 98]
private def rIL_shapeUG58_18_18_8_1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97]
private theorem cMF_shapeUG58_18_18_8_1 : cFastB 18 18 8 76 18 18 = 99 := by decide +kernel
private theorem root_shapeUG58_18_18_8_1 : Nat.sqrt 99 = 9 := by decide +kernel
private theorem cm_shapeUG58_18_18_8_1 : buildCMid 18 18 8 76 (nmin (58 + 1) 18) 0 = cML_shapeUG58_18_18_8_1 := by decide +kernel
private theorem rl_shapeUG58_18_18_8_1 : buildRInf 1 99 200 1 = rIL_shapeUG58_18_18_8_1 := by decide +kernel
private theorem shapeUG58_18_18_8_1_0 : pluckerChunk 58 18 18 8 76 1 9 cML_shapeUG58_18_18_8_1 rIL_shapeUG58_18_18_8_1 99 26 68 0 0 = (65409, 302429) := by decide +kernel
private theorem shapeUG58_18_18_8_1_1 : pluckerChunk 58 18 18 8 76 1 9 cML_shapeUG58_18_18_8_1 rIL_shapeUG58_18_18_8_1 99 26 42 65409 302429 = (139488, 1728722) := by decide +kernel
private theorem shapeUG58_18_18_8_1_2 : pluckerChunk 58 18 18 8 76 1 9 cML_shapeUG58_18_18_8_1 rIL_shapeUG58_18_18_8_1 99 26 16 139488 1728722 = (152833, 2262950) := by decide +kernel
private theorem shapeUG58_18_18_8_1_3 : pluckerChunk 58 18 18 8 76 1 9 cML_shapeUG58_18_18_8_1 rIL_shapeUG58_18_18_8_1 99 16 0 152833 2262950 = (152833, 2262950) := by decide +kernel
theorem shapeUG58_18_18_8_1 : pluckerUGFast 58 18 18 8 76 1 = (152833, 2262950) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG58_18_18_8_1 root_shapeUG58_18_18_8_1 cm_shapeUG58_18_18_8_1 rl_shapeUG58_18_18_8_1
  rw [show 18 + 76 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, shapeUG58_18_18_8_1_0]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, shapeUG58_18_18_8_1_1]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, shapeUG58_18_18_8_1_2]
  exact shapeUG58_18_18_8_1_3

end Koala7000.MiddleBanks
