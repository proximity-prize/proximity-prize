import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

theorem shapeStats127_38_38_12 : triStatsFast 127 38 38 12 = (38259, 2779803, 890591) := by decide +kernel

private theorem shapeRank93_127_38_38_12_0 : triRankChunk 93 38 38 12 70 58 0 = 280994 := by decide +kernel
private theorem shapeRank93_127_38_38_12_1 : triRankChunk 93 38 38 12 58 0 280994 = 1046997 := by decide +kernel
theorem shapeRank93_127_38_38_12 : triRankFastB 93 127 38 38 12 = 1046997 := by
  apply triRankFastB_of_chunk
  rw [show 127 + 1 = 70 + 58 by decide, triRankChunk_add, Nat.zero_add, shapeRank93_127_38_38_12_0]
  exact shapeRank93_127_38_38_12_1

private def cML_shapeUG127_38_38_12_12 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 195, 208, 221, 234, 247, 260, 273, 285, 296, 306, 315, 323, 330, 336, 341, 345, 348, 350]
private def rIL_shapeUG127_38_38_12_12 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342]
private theorem cMF_shapeUG127_38_38_12_12 : cFastB 38 38 12 165 38 38 = 351 := by decide +kernel
private theorem root_shapeUG127_38_38_12_12 : Nat.sqrt 351 = 18 := by decide +kernel
private theorem cm_shapeUG127_38_38_12_12 : buildCMid 38 38 12 165 (nmin (127 + 1) 38) 0 = cML_shapeUG127_38_38_12_12 := by decide +kernel
private theorem rl_shapeUG127_38_38_12_12 : buildRInf 12 351 200 1 = rIL_shapeUG127_38_38_12_12 := by decide +kernel
private theorem shapeUG127_38_38_12_12_0 : pluckerChunk 127 38 38 12 165 12 18 cML_shapeUG127_38_38_12_12 rIL_shapeUG127_38_38_12_12 351 26 177 0 0 = (179592, 2665284) := by decide +kernel
private theorem shapeUG127_38_38_12_12_1 : pluckerChunk 127 38 38 12 165 12 18 cML_shapeUG127_38_38_12_12 rIL_shapeUG127_38_38_12_12 351 26 151 179592 2665284 = (900489, 17948124) := by decide +kernel
private theorem shapeUG127_38_38_12_12_2 : pluckerChunk 127 38 38 12 165 12 18 cML_shapeUG127_38_38_12_12 rIL_shapeUG127_38_38_12_12 351 26 125 900489 17948124 = (1492574, 43755776) := by decide +kernel
private theorem shapeUG127_38_38_12_12_3 : pluckerChunk 127 38 38 12 165 12 18 cML_shapeUG127_38_38_12_12 rIL_shapeUG127_38_38_12_12 351 26 99 1492574 43755776 = (1847383, 68319588) := by decide +kernel
private theorem shapeUG127_38_38_12_12_4 : pluckerChunk 127 38 38 12 165 12 18 cML_shapeUG127_38_38_12_12 rIL_shapeUG127_38_38_12_12 351 26 73 1847383 68319588 = (1968079, 79616827) := by decide +kernel
private theorem shapeUG127_38_38_12_12_5 : pluckerChunk 127 38 38 12 165 12 18 cML_shapeUG127_38_38_12_12 rIL_shapeUG127_38_38_12_12 351 26 47 1968079 79616827 = (1970339, 79880054) := by decide +kernel
private theorem shapeUG127_38_38_12_12_6 : pluckerChunk 127 38 38 12 165 12 18 cML_shapeUG127_38_38_12_12 rIL_shapeUG127_38_38_12_12 351 26 21 1970339 79880054 = (1970339, 79880054) := by decide +kernel
private theorem shapeUG127_38_38_12_12_7 : pluckerChunk 127 38 38 12 165 12 18 cML_shapeUG127_38_38_12_12 rIL_shapeUG127_38_38_12_12 351 21 0 1970339 79880054 = (1970339, 79880054) := by decide +kernel
theorem shapeUG127_38_38_12_12 : pluckerUGFast 127 38 38 12 165 12 = (1970339, 79880054) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG127_38_38_12_12 root_shapeUG127_38_38_12_12 cm_shapeUG127_38_38_12_12 rl_shapeUG127_38_38_12_12
  rw [show 38 + 165 = 26 + 177 by decide, pluckerChunk_add, Nat.zero_add, shapeUG127_38_38_12_12_0]
  rw [show 177 = 26 + 151 by decide, pluckerChunk_add, Nat.zero_add, shapeUG127_38_38_12_12_1]
  rw [show 151 = 26 + 125 by decide, pluckerChunk_add, Nat.zero_add, shapeUG127_38_38_12_12_2]
  rw [show 125 = 26 + 99 by decide, pluckerChunk_add, Nat.zero_add, shapeUG127_38_38_12_12_3]
  rw [show 99 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, shapeUG127_38_38_12_12_4]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, shapeUG127_38_38_12_12_5]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, shapeUG127_38_38_12_12_6]
  exact shapeUG127_38_38_12_12_7

end Koala7000.MiddleBanks
