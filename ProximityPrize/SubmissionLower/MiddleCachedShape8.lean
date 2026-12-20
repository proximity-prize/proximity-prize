import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

theorem shapeStats119_36_36_14 : triStatsFast 119 36 36 14 = (35190, 2399705, 801010) := by decide +kernel

private theorem shapeRank87_119_36_36_14_0 : triRankChunk 87 36 36 14 70 50 0 = 294445 := by decide +kernel
private theorem shapeRank87_119_36_36_14_1 : triRankChunk 87 36 36 14 50 0 294445 = 895895 := by decide +kernel
theorem shapeRank87_119_36_36_14 : triRankFastB 87 119 36 36 14 = 895895 := by
  apply triRankFastB_of_chunk
  rw [show 119 + 1 = 70 + 50 by decide, triRankChunk_add, Nat.zero_add, shapeRank87_119_36_36_14_0]
  exact shapeRank87_119_36_36_14_1

private def cML_shapeUG119_36_36_14_13 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 240, 254, 267, 279, 290, 300, 309, 317, 324, 330, 335, 339, 342, 344]
private def rIL_shapeUG119_36_36_14_13 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327]
private theorem cMF_shapeUG119_36_36_14_13 : cFastB 36 36 14 155 36 36 = 345 := by decide +kernel
private theorem root_shapeUG119_36_36_14_13 : Nat.sqrt 345 = 18 := by decide +kernel
private theorem cm_shapeUG119_36_36_14_13 : buildCMid 36 36 14 155 (nmin (119 + 1) 36) 0 = cML_shapeUG119_36_36_14_13 := by decide +kernel
private theorem rl_shapeUG119_36_36_14_13 : buildRInf 13 345 200 1 = rIL_shapeUG119_36_36_14_13 := by decide +kernel
private theorem shapeUG119_36_36_14_13_0 : pluckerChunk 119 36 36 14 155 13 18 cML_shapeUG119_36_36_14_13 rIL_shapeUG119_36_36_14_13 345 26 165 0 0 = (164031, 2598798) := by decide +kernel
private theorem shapeUG119_36_36_14_13_1 : pluckerChunk 119 36 36 14 155 13 18 cML_shapeUG119_36_36_14_13 rIL_shapeUG119_36_36_14_13 345 26 139 164031 2598798 = (815634, 17323096) := by decide +kernel
private theorem shapeUG119_36_36_14_13_2 : pluckerChunk 119 36 36 14 155 13 18 cML_shapeUG119_36_36_14_13 rIL_shapeUG119_36_36_14_13 345 26 113 815634 17323096 = (1314275, 40111173) := by decide +kernel
private theorem shapeUG119_36_36_14_13_3 : pluckerChunk 119 36 36 14 155 13 18 cML_shapeUG119_36_36_14_13 rIL_shapeUG119_36_36_14_13 345 26 87 1314275 40111173 = (1579696, 58976422) := by decide +kernel
private theorem shapeUG119_36_36_14_13_4 : pluckerChunk 119 36 36 14 155 13 18 cML_shapeUG119_36_36_14_13 rIL_shapeUG119_36_36_14_13 345 26 61 1579696 58976422 = (1632131, 63888423) := by decide +kernel
private theorem shapeUG119_36_36_14_13_5 : pluckerChunk 119 36 36 14 155 13 18 cML_shapeUG119_36_36_14_13 rIL_shapeUG119_36_36_14_13 345 26 35 1632131 63888423 = (1632131, 63888423) := by decide +kernel
private theorem shapeUG119_36_36_14_13_6 : pluckerChunk 119 36 36 14 155 13 18 cML_shapeUG119_36_36_14_13 rIL_shapeUG119_36_36_14_13 345 26 9 1632131 63888423 = (1632131, 63888423) := by decide +kernel
private theorem shapeUG119_36_36_14_13_7 : pluckerChunk 119 36 36 14 155 13 18 cML_shapeUG119_36_36_14_13 rIL_shapeUG119_36_36_14_13 345 9 0 1632131 63888423 = (1632131, 63888423) := by decide +kernel
theorem shapeUG119_36_36_14_13 : pluckerUGFast 119 36 36 14 155 13 = (1632131, 63888423) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG119_36_36_14_13 root_shapeUG119_36_36_14_13 cm_shapeUG119_36_36_14_13 rl_shapeUG119_36_36_14_13
  rw [show 36 + 155 = 26 + 165 by decide, pluckerChunk_add, Nat.zero_add, shapeUG119_36_36_14_13_0]
  rw [show 165 = 26 + 139 by decide, pluckerChunk_add, Nat.zero_add, shapeUG119_36_36_14_13_1]
  rw [show 139 = 26 + 113 by decide, pluckerChunk_add, Nat.zero_add, shapeUG119_36_36_14_13_2]
  rw [show 113 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, shapeUG119_36_36_14_13_3]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, shapeUG119_36_36_14_13_4]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, shapeUG119_36_36_14_13_5]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, shapeUG119_36_36_14_13_6]
  exact shapeUG119_36_36_14_13_7

private def cML_shapeUG119_36_36_14_14 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 240, 254, 267, 279, 290, 300, 309, 317, 324, 330, 335, 339, 342, 344]
private def rIL_shapeUG119_36_36_14_14 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335]
private theorem cMF_shapeUG119_36_36_14_14 : cFastB 36 36 14 155 36 36 = 345 := by decide +kernel
private theorem root_shapeUG119_36_36_14_14 : Nat.sqrt 345 = 18 := by decide +kernel
private theorem cm_shapeUG119_36_36_14_14 : buildCMid 36 36 14 155 (nmin (119 + 1) 36) 0 = cML_shapeUG119_36_36_14_14 := by decide +kernel
private theorem rl_shapeUG119_36_36_14_14 : buildRInf 14 345 200 1 = rIL_shapeUG119_36_36_14_14 := by decide +kernel
private theorem shapeUG119_36_36_14_14_0 : pluckerChunk 119 36 36 14 155 14 18 cML_shapeUG119_36_36_14_14 rIL_shapeUG119_36_36_14_14 345 26 165 0 0 = (162302, 2733758) := by decide +kernel
private theorem shapeUG119_36_36_14_14_1 : pluckerChunk 119 36 36 14 155 14 18 cML_shapeUG119_36_36_14_14 rIL_shapeUG119_36_36_14_14 345 26 139 162302 2733758 = (805303, 17938986) := by decide +kernel
private theorem shapeUG119_36_36_14_14_2 : pluckerChunk 119 36 36 14 155 14 18 cML_shapeUG119_36_36_14_14 rIL_shapeUG119_36_36_14_14 345 26 113 805303 17938986 = (1294038, 40812161) := by decide +kernel
private theorem shapeUG119_36_36_14_14_3 : pluckerChunk 119 36 36 14 155 14 18 cML_shapeUG119_36_36_14_14 rIL_shapeUG119_36_36_14_14 345 26 87 1294038 40812161 = (1549553, 59247390) := by decide +kernel
private theorem shapeUG119_36_36_14_14_4 : pluckerChunk 119 36 36 14 155 14 18 cML_shapeUG119_36_36_14_14 rIL_shapeUG119_36_36_14_14 345 26 61 1549553 59247390 = (1595693, 63611187) := by decide +kernel
private theorem shapeUG119_36_36_14_14_5 : pluckerChunk 119 36 36 14 155 14 18 cML_shapeUG119_36_36_14_14 rIL_shapeUG119_36_36_14_14 345 26 35 1595693 63611187 = (1595693, 63611187) := by decide +kernel
private theorem shapeUG119_36_36_14_14_6 : pluckerChunk 119 36 36 14 155 14 18 cML_shapeUG119_36_36_14_14 rIL_shapeUG119_36_36_14_14 345 26 9 1595693 63611187 = (1595693, 63611187) := by decide +kernel
private theorem shapeUG119_36_36_14_14_7 : pluckerChunk 119 36 36 14 155 14 18 cML_shapeUG119_36_36_14_14 rIL_shapeUG119_36_36_14_14 345 9 0 1595693 63611187 = (1595693, 63611187) := by decide +kernel
theorem shapeUG119_36_36_14_14 : pluckerUGFast 119 36 36 14 155 14 = (1595693, 63611187) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG119_36_36_14_14 root_shapeUG119_36_36_14_14 cm_shapeUG119_36_36_14_14 rl_shapeUG119_36_36_14_14
  rw [show 36 + 155 = 26 + 165 by decide, pluckerChunk_add, Nat.zero_add, shapeUG119_36_36_14_14_0]
  rw [show 165 = 26 + 139 by decide, pluckerChunk_add, Nat.zero_add, shapeUG119_36_36_14_14_1]
  rw [show 139 = 26 + 113 by decide, pluckerChunk_add, Nat.zero_add, shapeUG119_36_36_14_14_2]
  rw [show 113 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, shapeUG119_36_36_14_14_3]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, shapeUG119_36_36_14_14_4]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, shapeUG119_36_36_14_14_5]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, shapeUG119_36_36_14_14_6]
  exact shapeUG119_36_36_14_14_7

end Koala7000.MiddleBanks
