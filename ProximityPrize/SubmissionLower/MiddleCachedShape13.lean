import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

theorem shapeStats138_42_42_19 : triStatsFast 138 42 42 19 = (56640, 4483400, 1531620) := by decide +kernel

private theorem shapeRank101_138_42_42_19_0 : triRankChunk 101 42 42 19 70 69 0 = 349728 := by decide +kernel
private theorem shapeRank101_138_42_42_19_1 : triRankChunk 101 42 42 19 69 0 349728 = 1671199 := by decide +kernel
theorem shapeRank101_138_42_42_19 : triRankFastB 101 138 42 42 19 = 1671199 := by
  apply triRankFastB_of_chunk
  rw [show 138 + 1 = 70 + 69 by decide, triRankChunk_add, Nat.zero_add, shapeRank101_138_42_42_19_0]
  exact shapeRank101_138_42_42_19_1

private def cML_shapeUG138_42_42_19_15 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 309, 327, 344, 360, 375, 389, 402, 414, 425, 435, 444, 452, 459, 465, 470, 474, 477, 479]
private def rIL_shapeUG138_42_42_19_15 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452]
private theorem cMF_shapeUG138_42_42_19_15 : cFastB 42 42 19 180 42 42 = 480 := by decide +kernel
private theorem root_shapeUG138_42_42_19_15 : Nat.sqrt 480 = 21 := by decide +kernel
private theorem cm_shapeUG138_42_42_19_15 : buildCMid 42 42 19 180 (nmin (138 + 1) 42) 0 = cML_shapeUG138_42_42_19_15 := by decide +kernel
private theorem rl_shapeUG138_42_42_19_15 : buildRInf 15 480 200 1 = rIL_shapeUG138_42_42_19_15 := by decide +kernel
private theorem shapeUG138_42_42_19_15_0 : pluckerChunk 138 42 42 19 180 15 21 cML_shapeUG138_42_42_19_15 rIL_shapeUG138_42_42_19_15 480 26 196 0 0 = (193424, 3450460) := by decide +kernel
private theorem shapeUG138_42_42_19_15_1 : pluckerChunk 138 42 42 19 180 15 21 cML_shapeUG138_42_42_19_15 rIL_shapeUG138_42_42_19_15 480 26 170 193424 3450460 = (1163338, 24925355) := by decide +kernel
private theorem shapeUG138_42_42_19_15_2 : pluckerChunk 138 42 42 19 180 15 21 cML_shapeUG138_42_42_19_15 rIL_shapeUG138_42_42_19_15 480 26 144 1163338 24925355 = (2102614, 64616123) := by decide +kernel
private theorem shapeUG138_42_42_19_15_3 : pluckerChunk 138 42 42 19 180 15 21 cML_shapeUG138_42_42_19_15 rIL_shapeUG138_42_42_19_15 480 26 118 2102614 64616123 = (2717410, 106424123) := by decide +kernel
private theorem shapeUG138_42_42_19_15_4 : pluckerChunk 138 42 42 19 180 15 21 cML_shapeUG138_42_42_19_15 rIL_shapeUG138_42_42_19_15 480 26 92 2717410 106424123 = (3007876, 133490593) := by decide +kernel
private theorem shapeUG138_42_42_19_15_5 : pluckerChunk 138 42 42 19 180 15 21 cML_shapeUG138_42_42_19_15 rIL_shapeUG138_42_42_19_15 480 26 66 3007876 133490593 = (3042746, 137521114) := by decide +kernel
private theorem shapeUG138_42_42_19_15_6 : pluckerChunk 138 42 42 19 180 15 21 cML_shapeUG138_42_42_19_15 rIL_shapeUG138_42_42_19_15 480 26 40 3042746 137521114 = (3042746, 137521114) := by decide +kernel
private theorem shapeUG138_42_42_19_15_7 : pluckerChunk 138 42 42 19 180 15 21 cML_shapeUG138_42_42_19_15 rIL_shapeUG138_42_42_19_15 480 26 14 3042746 137521114 = (3042746, 137521114) := by decide +kernel
private theorem shapeUG138_42_42_19_15_8 : pluckerChunk 138 42 42 19 180 15 21 cML_shapeUG138_42_42_19_15 rIL_shapeUG138_42_42_19_15 480 14 0 3042746 137521114 = (3042746, 137521114) := by decide +kernel
theorem shapeUG138_42_42_19_15 : pluckerUGFast 138 42 42 19 180 15 = (3042746, 137521114) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG138_42_42_19_15 root_shapeUG138_42_42_19_15 cm_shapeUG138_42_42_19_15 rl_shapeUG138_42_42_19_15
  rw [show 42 + 180 = 26 + 196 by decide, pluckerChunk_add, Nat.zero_add, shapeUG138_42_42_19_15_0]
  rw [show 196 = 26 + 170 by decide, pluckerChunk_add, Nat.zero_add, shapeUG138_42_42_19_15_1]
  rw [show 170 = 26 + 144 by decide, pluckerChunk_add, Nat.zero_add, shapeUG138_42_42_19_15_2]
  rw [show 144 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, shapeUG138_42_42_19_15_3]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, shapeUG138_42_42_19_15_4]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, shapeUG138_42_42_19_15_5]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, shapeUG138_42_42_19_15_6]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, shapeUG138_42_42_19_15_7]
  exact shapeUG138_42_42_19_15_8

private def cML_shapeUG138_42_42_19_20 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 309, 327, 344, 360, 375, 389, 402, 414, 425, 435, 444, 452, 459, 465, 470, 474, 477, 479]
private def rIL_shapeUG138_42_42_19_20 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 362, 394, 426, 459]
private theorem cMF_shapeUG138_42_42_19_20 : cFastB 42 42 19 180 42 42 = 480 := by decide +kernel
private theorem root_shapeUG138_42_42_19_20 : Nat.sqrt 480 = 21 := by decide +kernel
private theorem cm_shapeUG138_42_42_19_20 : buildCMid 42 42 19 180 (nmin (138 + 1) 42) 0 = cML_shapeUG138_42_42_19_20 := by decide +kernel
private theorem rl_shapeUG138_42_42_19_20 : buildRInf 20 480 200 1 = rIL_shapeUG138_42_42_19_20 := by decide +kernel
private theorem shapeUG138_42_42_19_20_0 : pluckerChunk 138 42 42 19 180 20 21 cML_shapeUG138_42_42_19_20 rIL_shapeUG138_42_42_19_20 480 26 196 0 0 = (184779, 4220355) := by decide +kernel
private theorem shapeUG138_42_42_19_20_1 : pluckerChunk 138 42 42 19 180 20 21 cML_shapeUG138_42_42_19_20 rIL_shapeUG138_42_42_19_20 480 26 170 184779 4220355 = (1103926, 29270657) := by decide +kernel
private theorem shapeUG138_42_42_19_20_2 : pluckerChunk 138 42 42 19 180 20 21 cML_shapeUG138_42_42_19_20 rIL_shapeUG138_42_42_19_20 480 26 144 1103926 29270657 = (1976304, 70806463) := by decide +kernel
private theorem shapeUG138_42_42_19_20_3 : pluckerChunk 138 42 42 19 180 20 21 cML_shapeUG138_42_42_19_20 rIL_shapeUG138_42_42_19_20 480 26 118 1976304 70806463 = (2524202, 110980805) := by decide +kernel
private theorem shapeUG138_42_42_19_20_4 : pluckerChunk 138 42 42 19 180 20 21 cML_shapeUG138_42_42_19_20 rIL_shapeUG138_42_42_19_20 480 26 92 2524202 110980805 = (2748916, 133054755) := by decide +kernel
private theorem shapeUG138_42_42_19_20_5 : pluckerChunk 138 42 42 19 180 20 21 cML_shapeUG138_42_42_19_20 rIL_shapeUG138_42_42_19_20 480 26 66 2748916 133054755 = (2762048, 134639836) := by decide +kernel
private theorem shapeUG138_42_42_19_20_6 : pluckerChunk 138 42 42 19 180 20 21 cML_shapeUG138_42_42_19_20 rIL_shapeUG138_42_42_19_20 480 26 40 2762048 134639836 = (2762048, 134639836) := by decide +kernel
private theorem shapeUG138_42_42_19_20_7 : pluckerChunk 138 42 42 19 180 20 21 cML_shapeUG138_42_42_19_20 rIL_shapeUG138_42_42_19_20 480 26 14 2762048 134639836 = (2762048, 134639836) := by decide +kernel
private theorem shapeUG138_42_42_19_20_8 : pluckerChunk 138 42 42 19 180 20 21 cML_shapeUG138_42_42_19_20 rIL_shapeUG138_42_42_19_20 480 14 0 2762048 134639836 = (2762048, 134639836) := by decide +kernel
theorem shapeUG138_42_42_19_20 : pluckerUGFast 138 42 42 19 180 20 = (2762048, 134639836) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG138_42_42_19_20 root_shapeUG138_42_42_19_20 cm_shapeUG138_42_42_19_20 rl_shapeUG138_42_42_19_20
  rw [show 42 + 180 = 26 + 196 by decide, pluckerChunk_add, Nat.zero_add, shapeUG138_42_42_19_20_0]
  rw [show 196 = 26 + 170 by decide, pluckerChunk_add, Nat.zero_add, shapeUG138_42_42_19_20_1]
  rw [show 170 = 26 + 144 by decide, pluckerChunk_add, Nat.zero_add, shapeUG138_42_42_19_20_2]
  rw [show 144 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, shapeUG138_42_42_19_20_3]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, shapeUG138_42_42_19_20_4]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, shapeUG138_42_42_19_20_5]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, shapeUG138_42_42_19_20_6]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, shapeUG138_42_42_19_20_7]
  exact shapeUG138_42_42_19_20_8

end Koala7000.MiddleBanks
