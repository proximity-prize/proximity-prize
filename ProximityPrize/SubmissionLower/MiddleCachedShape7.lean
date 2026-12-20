import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

theorem shapeStats117_37_37_17 : triStatsFast 117 37 37 17 = (37611, 2536128, 895047) := by decide +kernel

private theorem shapeRank86_117_37_37_17_0 : triRankChunk 86 37 37 17 70 48 0 = 339756 := by decide +kernel
private theorem shapeRank86_117_37_37_17_1 : triRankChunk 86 37 37 17 48 0 339756 = 945564 := by decide +kernel
theorem shapeRank86_117_37_37_17 : triRankFastB 86 117 37 37 17 = 945564 := by
  apply triRankFastB_of_chunk
  rw [show 117 + 1 = 70 + 48 by decide, triRankChunk_add, Nat.zero_add, shapeRank86_117_37_37_17_0]
  exact shapeRank86_117_37_37_17_1

private def cML_shapeUG117_37_37_17_1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 242, 258, 273, 287, 300, 312, 323, 333, 342, 350, 357, 363, 368, 372, 375, 377]
private def rIL_shapeUG117_37_37_17_1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377]
private theorem cMF_shapeUG117_37_37_17_1 : cFastB 37 37 17 154 37 37 = 378 := by decide +kernel
private theorem root_shapeUG117_37_37_17_1 : Nat.sqrt 378 = 19 := by decide +kernel
private theorem cm_shapeUG117_37_37_17_1 : buildCMid 37 37 17 154 (nmin (117 + 1) 37) 0 = cML_shapeUG117_37_37_17_1 := by decide +kernel
private theorem rl_shapeUG117_37_37_17_1 : buildRInf 1 378 200 1 = rIL_shapeUG117_37_37_17_1 := by decide +kernel
private theorem shapeUG117_37_37_17_1_0 : pluckerChunk 117 37 37 17 154 1 19 cML_shapeUG117_37_37_17_1 rIL_shapeUG117_37_37_17_1 378 26 165 0 0 = (181321, 696366) := by decide +kernel
private theorem shapeUG117_37_37_17_1_1 : pluckerChunk 117 37 37 17 154 1 19 cML_shapeUG117_37_37_17_1 rIL_shapeUG117_37_37_17_1 378 26 139 181321 696366 = (984595, 7129245) := by decide +kernel
private theorem shapeUG117_37_37_17_1_2 : pluckerChunk 117 37 37 17 154 1 19 cML_shapeUG117_37_37_17_1 rIL_shapeUG117_37_37_17_1 378 26 113 984595 7129245 = (1710516, 25188929) := by decide +kernel
private theorem shapeUG117_37_37_17_1_3 : pluckerChunk 117 37 37 17 154 1 19 cML_shapeUG117_37_37_17_1 rIL_shapeUG117_37_37_17_1 378 26 87 1710516 25188929 = (2184444, 48852920) := by decide +kernel
private theorem shapeUG117_37_37_17_1_4 : pluckerChunk 117 37 37 17 154 1 19 cML_shapeUG117_37_37_17_1 rIL_shapeUG117_37_37_17_1 378 26 61 2184444 48852920 = (2404244, 65217611) := by decide +kernel
private theorem shapeUG117_37_37_17_1_5 : pluckerChunk 117 37 37 17 154 1 19 cML_shapeUG117_37_37_17_1 rIL_shapeUG117_37_37_17_1 378 26 35 2404244 65217611 = (2434131, 68075014) := by decide +kernel
private theorem shapeUG117_37_37_17_1_6 : pluckerChunk 117 37 37 17 154 1 19 cML_shapeUG117_37_37_17_1 rIL_shapeUG117_37_37_17_1 378 26 9 2434131 68075014 = (2434131, 68075014) := by decide +kernel
private theorem shapeUG117_37_37_17_1_7 : pluckerChunk 117 37 37 17 154 1 19 cML_shapeUG117_37_37_17_1 rIL_shapeUG117_37_37_17_1 378 9 0 2434131 68075014 = (2434131, 68075014) := by decide +kernel
theorem shapeUG117_37_37_17_1 : pluckerUGFast 117 37 37 17 154 1 = (2434131, 68075014) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG117_37_37_17_1 root_shapeUG117_37_37_17_1 cm_shapeUG117_37_37_17_1 rl_shapeUG117_37_37_17_1
  rw [show 37 + 154 = 26 + 165 by decide, pluckerChunk_add, Nat.zero_add, shapeUG117_37_37_17_1_0]
  rw [show 165 = 26 + 139 by decide, pluckerChunk_add, Nat.zero_add, shapeUG117_37_37_17_1_1]
  rw [show 139 = 26 + 113 by decide, pluckerChunk_add, Nat.zero_add, shapeUG117_37_37_17_1_2]
  rw [show 113 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, shapeUG117_37_37_17_1_3]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, shapeUG117_37_37_17_1_4]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, shapeUG117_37_37_17_1_5]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, shapeUG117_37_37_17_1_6]
  exact shapeUG117_37_37_17_1_7

end Koala7000.MiddleBanks
