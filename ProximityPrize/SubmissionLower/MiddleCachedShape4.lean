import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

theorem shapeStats91_29_29_13 : triStatsFast 91 29 29 13 = (18445, 968184, 342503) := by decide +kernel

private theorem shapeRank67_91_29_29_13_0 : triRankChunk 67 29 29 13 70 22 0 = 266364 := by decide +kernel
private theorem shapeRank67_91_29_29_13_1 : triRankChunk 67 29 29 13 22 0 266364 = 362719 := by decide +kernel
theorem shapeRank67_91_29_29_13 : triRankFastB 67 91 29 29 13 = 362719 := by
  apply triRankFastB_of_chunk
  rw [show 91 + 1 = 70 + 22 by decide, triRankChunk_add, Nat.zero_add, shapeRank67_91_29_29_13_0]
  exact shapeRank67_91_29_29_13_1

private def cML_shapeUG91_29_29_13_1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 160, 172, 183, 193, 202, 210, 217, 223, 228, 232, 235, 237]
private def rIL_shapeUG91_29_29_13_1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237]
private theorem cMF_shapeUG91_29_29_13_1 : cFastB 29 29 13 120 29 29 = 238 := by decide +kernel
private theorem root_shapeUG91_29_29_13_1 : Nat.sqrt 238 = 15 := by decide +kernel
private theorem cm_shapeUG91_29_29_13_1 : buildCMid 29 29 13 120 (nmin (91 + 1) 29) 0 = cML_shapeUG91_29_29_13_1 := by decide +kernel
private theorem rl_shapeUG91_29_29_13_1 : buildRInf 1 238 200 1 = rIL_shapeUG91_29_29_13_1 := by decide +kernel
private theorem shapeUG91_29_29_13_1_0 : pluckerChunk 91 29 29 13 120 1 15 cML_shapeUG91_29_29_13_1 rIL_shapeUG91_29_29_13_1 238 26 123 0 0 = (136367, 524922) := by decide +kernel
private theorem shapeUG91_29_29_13_1_1 : pluckerChunk 91 29 29 13 120 1 15 cML_shapeUG91_29_29_13_1 rIL_shapeUG91_29_29_13_1 238 26 97 136367 524922 = (541136, 4947108) := by decide +kernel
private theorem shapeUG91_29_29_13_1_2 : pluckerChunk 91 29 29 13 120 1 15 cML_shapeUG91_29_29_13_1 rIL_shapeUG91_29_29_13_1 238 26 71 541136 4947108 = (806848, 13752507) := by decide +kernel
private theorem shapeUG91_29_29_13_1_3 : pluckerChunk 91 29 29 13 120 1 15 cML_shapeUG91_29_29_13_1 rIL_shapeUG91_29_29_13_1 238 26 45 806848 13752507 = (913080, 19824176) := by decide +kernel
private theorem shapeUG91_29_29_13_1_4 : pluckerChunk 91 29 29 13 120 1 15 cML_shapeUG91_29_29_13_1 rIL_shapeUG91_29_29_13_1 238 26 19 913080 19824176 = (919429, 20313665) := by decide +kernel
private theorem shapeUG91_29_29_13_1_5 : pluckerChunk 91 29 29 13 120 1 15 cML_shapeUG91_29_29_13_1 rIL_shapeUG91_29_29_13_1 238 19 0 919429 20313665 = (919429, 20313665) := by decide +kernel
theorem shapeUG91_29_29_13_1 : pluckerUGFast 91 29 29 13 120 1 = (919429, 20313665) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG91_29_29_13_1 root_shapeUG91_29_29_13_1 cm_shapeUG91_29_29_13_1 rl_shapeUG91_29_29_13_1
  rw [show 29 + 120 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, shapeUG91_29_29_13_1_0]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, shapeUG91_29_29_13_1_1]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, shapeUG91_29_29_13_1_2]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, shapeUG91_29_29_13_1_3]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, shapeUG91_29_29_13_1_4]
  exact shapeUG91_29_29_13_1_5

end Koala7000.MiddleBanks
