import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

theorem shapeStats116_35_35_13 : triStatsFast 116 35 35 13 = (32039, 2128903, 704263) := by decide +kernel

private theorem shapeRank85_116_35_35_13_0 : triRankChunk 85 35 35 13 70 47 0 = 284673 := by decide +kernel
private theorem shapeRank85_116_35_35_13_1 : triRankChunk 85 35 35 13 47 0 284673 = 800195 := by decide +kernel
theorem shapeRank85_116_35_35_13 : triRankFastB 85 116 35 35 13 = 800195 := by
  apply triRankFastB_of_chunk
  rw [show 116 + 1 = 70 + 47 by decide, triRankChunk_add, Nat.zero_add, shapeRank85_116_35_35_13_0]
  exact shapeRank85_116_35_35_13_1

private def cML_shapeUG116_35_35_13_12 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 217, 231, 244, 256, 267, 277, 286, 294, 301, 307, 312, 316, 319, 321]
private def rIL_shapeUG116_35_35_13_12 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318]
private theorem cMF_shapeUG116_35_35_13_12 : cFastB 35 35 13 151 35 35 = 322 := by decide +kernel
private theorem root_shapeUG116_35_35_13_12 : Nat.sqrt 322 = 17 := by decide +kernel
private theorem cm_shapeUG116_35_35_13_12 : buildCMid 35 35 13 151 (nmin (116 + 1) 35) 0 = cML_shapeUG116_35_35_13_12 := by decide +kernel
private theorem rl_shapeUG116_35_35_13_12 : buildRInf 12 322 200 1 = rIL_shapeUG116_35_35_13_12 := by decide +kernel
private theorem shapeUG116_35_35_13_12_0 : pluckerChunk 116 35 35 13 151 12 17 cML_shapeUG116_35_35_13_12 rIL_shapeUG116_35_35_13_12 322 26 160 0 0 = (160573, 2383541) := by decide +kernel
private theorem shapeUG116_35_35_13_12_1 : pluckerChunk 116 35 35 13 151 12 17 cML_shapeUG116_35_35_13_12 rIL_shapeUG116_35_35_13_12 322 26 134 160573 2383541 = (762954, 15697730) := by decide +kernel
private theorem shapeUG116_35_35_13_12_2 : pluckerChunk 116 35 35 13 151 12 17 cML_shapeUG116_35_35_13_12 rIL_shapeUG116_35_35_13_12 322 26 108 762954 15697730 = (1208048, 35985907) := by decide +kernel
private theorem shapeUG116_35_35_13_12_3 : pluckerChunk 116 35 35 13 151 12 17 cML_shapeUG116_35_35_13_12 rIL_shapeUG116_35_35_13_12 322 26 82 1208048 35985907 = (1435470, 52101130) := by decide +kernel
private theorem shapeUG116_35_35_13_12_4 : pluckerChunk 116 35 35 13 151 12 17 cML_shapeUG116_35_35_13_12 rIL_shapeUG116_35_35_13_12 322 26 56 1435470 52101130 = (1472199, 55518043) := by decide +kernel
private theorem shapeUG116_35_35_13_12_5 : pluckerChunk 116 35 35 13 151 12 17 cML_shapeUG116_35_35_13_12 rIL_shapeUG116_35_35_13_12 322 26 30 1472199 55518043 = (1472199, 55518043) := by decide +kernel
private theorem shapeUG116_35_35_13_12_6 : pluckerChunk 116 35 35 13 151 12 17 cML_shapeUG116_35_35_13_12 rIL_shapeUG116_35_35_13_12 322 26 4 1472199 55518043 = (1472199, 55518043) := by decide +kernel
private theorem shapeUG116_35_35_13_12_7 : pluckerChunk 116 35 35 13 151 12 17 cML_shapeUG116_35_35_13_12 rIL_shapeUG116_35_35_13_12 322 4 0 1472199 55518043 = (1472199, 55518043) := by decide +kernel
theorem shapeUG116_35_35_13_12 : pluckerUGFast 116 35 35 13 151 12 = (1472199, 55518043) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG116_35_35_13_12 root_shapeUG116_35_35_13_12 cm_shapeUG116_35_35_13_12 rl_shapeUG116_35_35_13_12
  rw [show 35 + 151 = 26 + 160 by decide, pluckerChunk_add, Nat.zero_add, shapeUG116_35_35_13_12_0]
  rw [show 160 = 26 + 134 by decide, pluckerChunk_add, Nat.zero_add, shapeUG116_35_35_13_12_1]
  rw [show 134 = 26 + 108 by decide, pluckerChunk_add, Nat.zero_add, shapeUG116_35_35_13_12_2]
  rw [show 108 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, shapeUG116_35_35_13_12_3]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, shapeUG116_35_35_13_12_4]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, shapeUG116_35_35_13_12_5]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, shapeUG116_35_35_13_12_6]
  exact shapeUG116_35_35_13_12_7

private def cML_shapeUG116_35_35_13_13 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 217, 231, 244, 256, 267, 277, 286, 294, 301, 307, 312, 316, 319, 321]
private def rIL_shapeUG116_35_35_13_13 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303]
private theorem cMF_shapeUG116_35_35_13_13 : cFastB 35 35 13 151 35 35 = 322 := by decide +kernel
private theorem root_shapeUG116_35_35_13_13 : Nat.sqrt 322 = 17 := by decide +kernel
private theorem cm_shapeUG116_35_35_13_13 : buildCMid 35 35 13 151 (nmin (116 + 1) 35) 0 = cML_shapeUG116_35_35_13_13 := by decide +kernel
private theorem rl_shapeUG116_35_35_13_13 : buildRInf 13 322 200 1 = rIL_shapeUG116_35_35_13_13 := by decide +kernel
private theorem shapeUG116_35_35_13_13_0 : pluckerChunk 116 35 35 13 151 13 17 cML_shapeUG116_35_35_13_13 rIL_shapeUG116_35_35_13_13 322 26 160 0 0 = (158844, 2516772) := by decide +kernel
private theorem shapeUG116_35_35_13_13_1 : pluckerChunk 116 35 35 13 151 13 17 cML_shapeUG116_35_35_13_13 rIL_shapeUG116_35_35_13_13 322 26 134 158844 2516772 = (752955, 16278448) := by decide +kernel
private theorem shapeUG116_35_35_13_13_2 : pluckerChunk 116 35 35 13 151 13 17 cML_shapeUG116_35_35_13_13 rIL_shapeUG116_35_35_13_13 322 26 108 752955 16278448 = (1188637, 36625827) := by decide +kernel
private theorem shapeUG116_35_35_13_13_3 : pluckerChunk 116 35 35 13 151 13 17 cML_shapeUG116_35_35_13_13 rIL_shapeUG116_35_35_13_13 322 26 82 1188637 36625827 = (1406647, 52310806) := by decide +kernel
private theorem shapeUG116_35_35_13_13_4 : pluckerChunk 116 35 35 13 151 13 17 cML_shapeUG116_35_35_13_13 rIL_shapeUG116_35_35_13_13 322 26 56 1406647 52310806 = (1438256, 55281387) := by decide +kernel
private theorem shapeUG116_35_35_13_13_5 : pluckerChunk 116 35 35 13 151 13 17 cML_shapeUG116_35_35_13_13 rIL_shapeUG116_35_35_13_13 322 26 30 1438256 55281387 = (1438256, 55281387) := by decide +kernel
private theorem shapeUG116_35_35_13_13_6 : pluckerChunk 116 35 35 13 151 13 17 cML_shapeUG116_35_35_13_13 rIL_shapeUG116_35_35_13_13 322 26 4 1438256 55281387 = (1438256, 55281387) := by decide +kernel
private theorem shapeUG116_35_35_13_13_7 : pluckerChunk 116 35 35 13 151 13 17 cML_shapeUG116_35_35_13_13 rIL_shapeUG116_35_35_13_13 322 4 0 1438256 55281387 = (1438256, 55281387) := by decide +kernel
theorem shapeUG116_35_35_13_13 : pluckerUGFast 116 35 35 13 151 13 = (1438256, 55281387) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG116_35_35_13_13 root_shapeUG116_35_35_13_13 cm_shapeUG116_35_35_13_13 rl_shapeUG116_35_35_13_13
  rw [show 35 + 151 = 26 + 160 by decide, pluckerChunk_add, Nat.zero_add, shapeUG116_35_35_13_13_0]
  rw [show 160 = 26 + 134 by decide, pluckerChunk_add, Nat.zero_add, shapeUG116_35_35_13_13_1]
  rw [show 134 = 26 + 108 by decide, pluckerChunk_add, Nat.zero_add, shapeUG116_35_35_13_13_2]
  rw [show 108 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, shapeUG116_35_35_13_13_3]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, shapeUG116_35_35_13_13_4]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, shapeUG116_35_35_13_13_5]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, shapeUG116_35_35_13_13_6]
  exact shapeUG116_35_35_13_13_7

end Koala7000.MiddleBanks
