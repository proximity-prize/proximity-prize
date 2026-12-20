import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

theorem shapeStats64_20_20_9 : triStatsFast 64 20 20 9 = (6600, 242990, 84205) := by decide +kernel

private theorem shapeRank47_64_20_20_9_0 : triRankChunk 47 20 20 9 65 0 0 = 91561 := by decide +kernel
theorem shapeRank47_64_20_20_9 : triRankFastB 47 64 20 20 9 = 91561 := by
  apply triRankFastB_of_chunk
  exact shapeRank47_64_20_20_9_0

private def cML_shapeUG64_20_20_9_1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 84, 92, 99, 105, 110, 114, 117, 119]
private def rIL_shapeUG64_20_20_9_1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118]
private theorem cMF_shapeUG64_20_20_9_1 : cFastB 20 20 9 84 20 20 = 120 := by decide +kernel
private theorem root_shapeUG64_20_20_9_1 : Nat.sqrt 120 = 10 := by decide +kernel
private theorem cm_shapeUG64_20_20_9_1 : buildCMid 20 20 9 84 (nmin (64 + 1) 20) 0 = cML_shapeUG64_20_20_9_1 := by decide +kernel
private theorem rl_shapeUG64_20_20_9_1 : buildRInf 1 120 200 1 = rIL_shapeUG64_20_20_9_1 := by decide +kernel
private theorem shapeUG64_20_20_9_1_0 : pluckerChunk 64 20 20 9 84 1 10 cML_shapeUG64_20_20_9_1 rIL_shapeUG64_20_20_9_1 120 26 78 0 0 = (80801, 344484) := by decide +kernel
private theorem shapeUG64_20_20_9_1_1 : pluckerChunk 64 20 20 9 84 1 10 cML_shapeUG64_20_20_9_1 rIL_shapeUG64_20_20_9_1 120 26 52 80801 344484 = (192983, 2311210) := by decide +kernel
private theorem shapeUG64_20_20_9_1_2 : pluckerChunk 64 20 20 9 84 1 10 cML_shapeUG64_20_20_9_1 rIL_shapeUG64_20_20_9_1 120 26 26 192983 2311210 = (226346, 3645995) := by decide +kernel
private theorem shapeUG64_20_20_9_1_3 : pluckerChunk 64 20 20 9 84 1 10 cML_shapeUG64_20_20_9_1 rIL_shapeUG64_20_20_9_1 120 26 0 226346 3645995 = (226472, 3653534) := by decide +kernel
theorem shapeUG64_20_20_9_1 : pluckerUGFast 64 20 20 9 84 1 = (226472, 3653534) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG64_20_20_9_1 root_shapeUG64_20_20_9_1 cm_shapeUG64_20_20_9_1 rl_shapeUG64_20_20_9_1
  rw [show 20 + 84 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, shapeUG64_20_20_9_1_0]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, shapeUG64_20_20_9_1_1]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, shapeUG64_20_20_9_1_2]
  exact shapeUG64_20_20_9_1_3

private def cML_shapeUG64_20_20_9_2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 84, 92, 99, 105, 110, 114, 117, 119]
private def rIL_shapeUG64_20_20_9_2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112]
private theorem cMF_shapeUG64_20_20_9_2 : cFastB 20 20 9 84 20 20 = 120 := by decide +kernel
private theorem root_shapeUG64_20_20_9_2 : Nat.sqrt 120 = 10 := by decide +kernel
private theorem cm_shapeUG64_20_20_9_2 : buildCMid 20 20 9 84 (nmin (64 + 1) 20) 0 = cML_shapeUG64_20_20_9_2 := by decide +kernel
private theorem rl_shapeUG64_20_20_9_2 : buildRInf 2 120 200 1 = rIL_shapeUG64_20_20_9_2 := by decide +kernel
private theorem shapeUG64_20_20_9_2_0 : pluckerChunk 64 20 20 9 84 2 10 cML_shapeUG64_20_20_9_2 rIL_shapeUG64_20_20_9_2 120 26 78 0 0 = (79075, 424462) := by decide +kernel
private theorem shapeUG64_20_20_9_2_1 : pluckerChunk 64 20 20 9 84 2 10 cML_shapeUG64_20_20_9_2 rIL_shapeUG64_20_20_9_2 120 26 52 79075 424462 = (184898, 2484569) := by decide +kernel
private theorem shapeUG64_20_20_9_2_2 : pluckerChunk 64 20 20 9 84 2 10 cML_shapeUG64_20_20_9_2 rIL_shapeUG64_20_20_9_2 120 26 26 184898 2484569 = (212563, 3635117) := by decide +kernel
private theorem shapeUG64_20_20_9_2_3 : pluckerChunk 64 20 20 9 84 2 10 cML_shapeUG64_20_20_9_2 rIL_shapeUG64_20_20_9_2 120 26 0 212563 3635117 = (212571, 3635618) := by decide +kernel
theorem shapeUG64_20_20_9_2 : pluckerUGFast 64 20 20 9 84 2 = (212571, 3635618) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG64_20_20_9_2 root_shapeUG64_20_20_9_2 cm_shapeUG64_20_20_9_2 rl_shapeUG64_20_20_9_2
  rw [show 20 + 84 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, shapeUG64_20_20_9_2_0]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, shapeUG64_20_20_9_2_1]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, shapeUG64_20_20_9_2_2]
  exact shapeUG64_20_20_9_2_3

end Koala7000.MiddleBanks
