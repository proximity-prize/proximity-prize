import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

theorem shapeStats76_24_24_11 : triStatsFast 76 24 24 11 = (10920, 478114, 167778) := by decide +kernel

private theorem shapeRank56_76_24_24_11_0 : triRankChunk 56 24 24 11 70 7 0 = 176102 := by decide +kernel
private theorem shapeRank56_76_24_24_11_1 : triRankChunk 56 24 24 11 7 0 176102 = 180428 := by decide +kernel
theorem shapeRank56_76_24_24_11 : triRankFastB 56 76 24 24 11 = 180428 := by
  apply triRankFastB_of_chunk
  rw [show 76 + 1 = 70 + 7 by decide, triRankChunk_add, Nat.zero_add, shapeRank56_76_24_24_11_0]
  exact shapeRank56_76_24_24_11_1

private def cML_shapeUG76_24_24_11_1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 113, 123, 132, 140, 147, 153, 158, 162, 165, 167]
private def rIL_shapeUG76_24_24_11_1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166]
private theorem cMF_shapeUG76_24_24_11_1 : cFastB 24 24 11 100 24 24 = 168 := by decide +kernel
private theorem root_shapeUG76_24_24_11_1 : Nat.sqrt 168 = 12 := by decide +kernel
private theorem cm_shapeUG76_24_24_11_1 : buildCMid 24 24 11 100 (nmin (76 + 1) 24) 0 = cML_shapeUG76_24_24_11_1 := by decide +kernel
private theorem rl_shapeUG76_24_24_11_1 : buildRInf 1 168 200 1 = rIL_shapeUG76_24_24_11_1 := by decide +kernel
private theorem shapeUG76_24_24_11_1_0 : pluckerChunk 76 24 24 11 100 1 12 cML_shapeUG76_24_24_11_1 rIL_shapeUG76_24_24_11_1 168 26 98 0 0 = (109548, 425862) := by decide +kernel
private theorem shapeUG76_24_24_11_1_1 : pluckerChunk 76 24 24 11 100 1 12 cML_shapeUG76_24_24_11_1 rIL_shapeUG76_24_24_11_1 168 26 72 109548 425862 = (327621, 3521749) := by decide +kernel
private theorem shapeUG76_24_24_11_1_2 : pluckerChunk 76 24 24 11 100 1 12 cML_shapeUG76_24_24_11_1 rIL_shapeUG76_24_24_11_1 168 26 46 327621 3521749 = (435604, 7611450) := by decide +kernel
private theorem shapeUG76_24_24_11_1_3 : pluckerChunk 76 24 24 11 100 1 12 cML_shapeUG76_24_24_11_1 rIL_shapeUG76_24_24_11_1 168 26 20 435604 7611450 = (450014, 8451537) := by decide +kernel
private theorem shapeUG76_24_24_11_1_4 : pluckerChunk 76 24 24 11 100 1 12 cML_shapeUG76_24_24_11_1 rIL_shapeUG76_24_24_11_1 168 20 0 450014 8451537 = (450014, 8451537) := by decide +kernel
theorem shapeUG76_24_24_11_1 : pluckerUGFast 76 24 24 11 100 1 = (450014, 8451537) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG76_24_24_11_1 root_shapeUG76_24_24_11_1 cm_shapeUG76_24_24_11_1 rl_shapeUG76_24_24_11_1
  rw [show 24 + 100 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, shapeUG76_24_24_11_1_0]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, shapeUG76_24_24_11_1_1]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, shapeUG76_24_24_11_1_2]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, shapeUG76_24_24_11_1_3]
  exact shapeUG76_24_24_11_1_4

end Koala7000.MiddleBanks
