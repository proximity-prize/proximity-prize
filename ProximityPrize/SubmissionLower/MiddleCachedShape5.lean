import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

theorem shapeStats115_34_34_13 : triStatsFast 115 34 34 13 = (30492, 2003771, 654115) := by decide +kernel

private theorem shapeRank84_115_34_34_13_0 : triRankChunk 84 34 34 13 70 46 0 = 269853 := by decide +kernel
private theorem shapeRank84_115_34_34_13_1 : triRankChunk 84 34 34 13 46 0 269853 = 751950 := by decide +kernel
theorem shapeRank84_115_34_34_13 : triRankFastB 84 115 34 34 13 = 751950 := by
  apply triRankFastB_of_chunk
  rw [show 115 + 1 = 70 + 46 by decide, triRankChunk_add, Nat.zero_add, shapeRank84_115_34_34_13_0]
  exact shapeRank84_115_34_34_13_1

private def cML_shapeUG115_34_34_13_12 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 217, 230, 242, 253, 263, 272, 280, 287, 293, 298, 302, 305, 307]
private def rIL_shapeUG115_34_34_13_12 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295]
private theorem cMF_shapeUG115_34_34_13_12 : cFastB 34 34 13 149 34 34 = 308 := by decide +kernel
private theorem root_shapeUG115_34_34_13_12 : Nat.sqrt 308 = 17 := by decide +kernel
private theorem cm_shapeUG115_34_34_13_12 : buildCMid 34 34 13 149 (nmin (115 + 1) 34) 0 = cML_shapeUG115_34_34_13_12 := by decide +kernel
private theorem rl_shapeUG115_34_34_13_12 : buildRInf 12 308 200 1 = rIL_shapeUG115_34_34_13_12 := by decide +kernel
private theorem shapeUG115_34_34_13_12_0 : pluckerChunk 115 34 34 13 149 12 17 cML_shapeUG115_34_34_13_12 rIL_shapeUG115_34_34_13_12 308 26 157 0 0 = (158844, 2357928) := by decide +kernel
private theorem shapeUG115_34_34_13_12_1 : pluckerChunk 115 34 34 13 149 12 17 cML_shapeUG115_34_34_13_12 rIL_shapeUG115_34_34_13_12 308 26 131 158844 2357928 = (734289, 15328958) := by decide +kernel
private theorem shapeUG115_34_34_13_12_2 : pluckerChunk 115 34 34 13 149 12 17 cML_shapeUG115_34_34_13_12 rIL_shapeUG115_34_34_13_12 308 26 105 734289 15328958 = (1149249, 34577382) := by decide +kernel
private theorem shapeUG115_34_34_13_12_3 : pluckerChunk 115 34 34 13 149 12 17 cML_shapeUG115_34_34_13_12 rIL_shapeUG115_34_34_13_12 308 26 79 1149249 34577382 = (1356001, 49377705) := by decide +kernel
private theorem shapeUG115_34_34_13_12_4 : pluckerChunk 115 34 34 13 149 12 17 cML_shapeUG115_34_34_13_12 rIL_shapeUG115_34_34_13_12 308 26 53 1356001 49377705 = (1385306, 52116634) := by decide +kernel
private theorem shapeUG115_34_34_13_12_5 : pluckerChunk 115 34 34 13 149 12 17 cML_shapeUG115_34_34_13_12 rIL_shapeUG115_34_34_13_12 308 26 27 1385306 52116634 = (1385306, 52116634) := by decide +kernel
private theorem shapeUG115_34_34_13_12_6 : pluckerChunk 115 34 34 13 149 12 17 cML_shapeUG115_34_34_13_12 rIL_shapeUG115_34_34_13_12 308 26 1 1385306 52116634 = (1385306, 52116634) := by decide +kernel
private theorem shapeUG115_34_34_13_12_7 : pluckerChunk 115 34 34 13 149 12 17 cML_shapeUG115_34_34_13_12 rIL_shapeUG115_34_34_13_12 308 1 0 1385306 52116634 = (1385306, 52116634) := by decide +kernel
theorem shapeUG115_34_34_13_12 : pluckerUGFast 115 34 34 13 149 12 = (1385306, 52116634) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG115_34_34_13_12 root_shapeUG115_34_34_13_12 cm_shapeUG115_34_34_13_12 rl_shapeUG115_34_34_13_12
  rw [show 34 + 149 = 26 + 157 by decide, pluckerChunk_add, Nat.zero_add, shapeUG115_34_34_13_12_0]
  rw [show 157 = 26 + 131 by decide, pluckerChunk_add, Nat.zero_add, shapeUG115_34_34_13_12_1]
  rw [show 131 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, shapeUG115_34_34_13_12_2]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, shapeUG115_34_34_13_12_3]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, shapeUG115_34_34_13_12_4]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, shapeUG115_34_34_13_12_5]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, shapeUG115_34_34_13_12_6]
  exact shapeUG115_34_34_13_12_7

private def cML_shapeUG115_34_34_13_13 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 217, 230, 242, 253, 263, 272, 280, 287, 293, 298, 302, 305, 307]
private def rIL_shapeUG115_34_34_13_13 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303]
private theorem cMF_shapeUG115_34_34_13_13 : cFastB 34 34 13 149 34 34 = 308 := by decide +kernel
private theorem root_shapeUG115_34_34_13_13 : Nat.sqrt 308 = 17 := by decide +kernel
private theorem cm_shapeUG115_34_34_13_13 : buildCMid 34 34 13 149 (nmin (115 + 1) 34) 0 = cML_shapeUG115_34_34_13_13 := by decide +kernel
private theorem rl_shapeUG115_34_34_13_13 : buildRInf 13 308 200 1 = rIL_shapeUG115_34_34_13_13 := by decide +kernel
private theorem shapeUG115_34_34_13_13_0 : pluckerChunk 115 34 34 13 149 13 17 cML_shapeUG115_34_34_13_13 rIL_shapeUG115_34_34_13_13 308 26 157 0 0 = (157115, 2489430) := by decide +kernel
private theorem shapeUG115_34_34_13_13_1 : pluckerChunk 115 34 34 13 149 13 17 cML_shapeUG115_34_34_13_13 rIL_shapeUG115_34_34_13_13 308 26 131 157115 2489430 = (724528, 15882424) := by decide +kernel
private theorem shapeUG115_34_34_13_13_2 : pluckerChunk 115 34 34 13 149 13 17 cML_shapeUG115_34_34_13_13 rIL_shapeUG115_34_34_13_13 308 26 105 724528 15882424 = (1130544, 35167144) := by decide +kernel
private theorem shapeUG115_34_34_13_13_3 : pluckerChunk 115 34 34 13 149 13 17 cML_shapeUG115_34_34_13_13 rIL_shapeUG115_34_34_13_13 308 26 79 1130544 35167144 = (1328353, 49538727) := by decide +kernel
private theorem shapeUG115_34_34_13_13_4 : pluckerChunk 115 34 34 13 149 13 17 cML_shapeUG115_34_34_13_13 rIL_shapeUG115_34_34_13_13 308 26 53 1328353 49538727 = (1353263, 51890721) := by decide +kernel
private theorem shapeUG115_34_34_13_13_5 : pluckerChunk 115 34 34 13 149 13 17 cML_shapeUG115_34_34_13_13 rIL_shapeUG115_34_34_13_13 308 26 27 1353263 51890721 = (1353263, 51890721) := by decide +kernel
private theorem shapeUG115_34_34_13_13_6 : pluckerChunk 115 34 34 13 149 13 17 cML_shapeUG115_34_34_13_13 rIL_shapeUG115_34_34_13_13 308 26 1 1353263 51890721 = (1353263, 51890721) := by decide +kernel
private theorem shapeUG115_34_34_13_13_7 : pluckerChunk 115 34 34 13 149 13 17 cML_shapeUG115_34_34_13_13 rIL_shapeUG115_34_34_13_13 308 1 0 1353263 51890721 = (1353263, 51890721) := by decide +kernel
theorem shapeUG115_34_34_13_13 : pluckerUGFast 115 34 34 13 149 13 = (1353263, 51890721) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG115_34_34_13_13 root_shapeUG115_34_34_13_13 cm_shapeUG115_34_34_13_13 rl_shapeUG115_34_34_13_13
  rw [show 34 + 149 = 26 + 157 by decide, pluckerChunk_add, Nat.zero_add, shapeUG115_34_34_13_13_0]
  rw [show 157 = 26 + 131 by decide, pluckerChunk_add, Nat.zero_add, shapeUG115_34_34_13_13_1]
  rw [show 131 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, shapeUG115_34_34_13_13_2]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, shapeUG115_34_34_13_13_3]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, shapeUG115_34_34_13_13_4]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, shapeUG115_34_34_13_13_5]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, shapeUG115_34_34_13_13_6]
  exact shapeUG115_34_34_13_13_7

end Koala7000.MiddleBanks
