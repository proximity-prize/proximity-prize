import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part17
import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks
open Koala7000.MiddleBanks

theorem projectionStats108_32_32_13 : triStatsFast 108 32 32 13 = (26040, 1607550, 529725) := by decide +kernel

private theorem projectionRank79_108_32_32_13_0 : triRankChunk 79 32 32 13 70 39 0 = 263231 := by decide +kernel
private theorem projectionRank79_108_32_32_13_1 : triRankChunk 79 32 32 13 39 0 263231 = 605041 := by decide +kernel
theorem projectionRank79_108_32_32_13 : triRankFastB 79 108 32 32 13 = 605041 := by
  apply triRankFastB_of_chunk
  rw [show 108 + 1 = 70 + 39 by decide, triRankChunk_add, Nat.zero_add, projectionRank79_108_32_32_13_0]
  exact projectionRank79_108_32_32_13_1
private def cML_projectionUG108_32_32_13_2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 202, 214, 225, 235, 244, 252, 259, 265, 270, 274, 277, 279]
private def rIL_projectionUG108_32_32_13_2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263]
private theorem cMF_projectionUG108_32_32_13_2 : cFastB 32 32 13 140 32 32 = 280 := by decide +kernel
private theorem root_projectionUG108_32_32_13_2 : Nat.sqrt 280 = 16 := by decide +kernel
private theorem cm_projectionUG108_32_32_13_2 : buildCMid 32 32 13 140 (nmin (108 + 1) 32) 0 = cML_projectionUG108_32_32_13_2 := by decide +kernel
private theorem rl_projectionUG108_32_32_13_2 : buildRInf 2 280 200 1 = rIL_projectionUG108_32_32_13_2 := by decide +kernel
private theorem projectionUG108_32_32_13_2_0 : pluckerChunk 108 32 32 13 140 2 16 cML_projectionUG108_32_32_13_2 rIL_projectionUG108_32_32_13_2 280 26 146 0 0 = (164031, 794457) := by decide +kernel
private theorem projectionUG108_32_32_13_2_1 : pluckerChunk 108 32 32 13 140 2 16 cML_projectionUG108_32_32_13_2 rIL_projectionUG108_32_32_13_2 280 26 120 164031 794457 = (736296, 7209013) := by decide +kernel
private theorem projectionUG108_32_32_13_2_2 : pluckerChunk 108 32 32 13 140 2 16 cML_projectionUG108_32_32_13_2 rIL_projectionUG108_32_32_13_2 280 26 94 736296 7209013 = (1167726, 21337671) := by decide +kernel
private theorem projectionUG108_32_32_13_2_3 : pluckerChunk 108 32 32 13 140 2 16 cML_projectionUG108_32_32_13_2 rIL_projectionUG108_32_32_13_2 280 26 68 1167726 21337671 = (1409942, 35376007) := by decide +kernel
private theorem projectionUG108_32_32_13_2_4 : pluckerChunk 108 32 32 13 140 2 16 cML_projectionUG108_32_32_13_2 rIL_projectionUG108_32_32_13_2 280 26 42 1409942 35376007 = (1474759, 40608429) := by decide +kernel
private theorem projectionUG108_32_32_13_2_5 : pluckerChunk 108 32 32 13 140 2 16 cML_projectionUG108_32_32_13_2 rIL_projectionUG108_32_32_13_2 280 26 16 1474759 40608429 = (1475088, 40642038) := by decide +kernel
private theorem projectionUG108_32_32_13_2_6 : pluckerChunk 108 32 32 13 140 2 16 cML_projectionUG108_32_32_13_2 rIL_projectionUG108_32_32_13_2 280 16 0 1475088 40642038 = (1475088, 40642038) := by decide +kernel
theorem projectionUG108_32_32_13_2 : pluckerUGFast 108 32 32 13 140 2 = (1475088, 40642038) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG108_32_32_13_2 root_projectionUG108_32_32_13_2 cm_projectionUG108_32_32_13_2 rl_projectionUG108_32_32_13_2
  rw [show 32 + 140 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, projectionUG108_32_32_13_2_0]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, projectionUG108_32_32_13_2_1]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, projectionUG108_32_32_13_2_2]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, projectionUG108_32_32_13_2_3]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, projectionUG108_32_32_13_2_4]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, projectionUG108_32_32_13_2_5]
  exact projectionUG108_32_32_13_2_6
private def cML_projectionUG108_32_32_13_4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 202, 214, 225, 235, 244, 252, 259, 265, 270, 274, 277, 279]
private def rIL_projectionUG108_32_32_13_4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276]
private theorem cMF_projectionUG108_32_32_13_4 : cFastB 32 32 13 140 32 32 = 280 := by decide +kernel
private theorem root_projectionUG108_32_32_13_4 : Nat.sqrt 280 = 16 := by decide +kernel
private theorem cm_projectionUG108_32_32_13_4 : buildCMid 32 32 13 140 (nmin (108 + 1) 32) 0 = cML_projectionUG108_32_32_13_4 := by decide +kernel
private theorem rl_projectionUG108_32_32_13_4 : buildRInf 4 280 200 1 = rIL_projectionUG108_32_32_13_4 := by decide +kernel
private theorem projectionUG108_32_32_13_4_0 : pluckerChunk 108 32 32 13 140 4 16 cML_projectionUG108_32_32_13_4 rIL_projectionUG108_32_32_13_4 280 26 146 0 0 = (160573, 1098957) := by decide +kernel
private theorem projectionUG108_32_32_13_4_1 : pluckerChunk 108 32 32 13 140 4 16 cML_projectionUG108_32_32_13_4 rIL_projectionUG108_32_32_13_4 280 26 120 160573 1098957 = (712784, 8827189) := by decide +kernel
private theorem projectionUG108_32_32_13_4_2 : pluckerChunk 108 32 32 13 140 4 16 cML_projectionUG108_32_32_13_4 rIL_projectionUG108_32_32_13_4 280 26 94 712784 8827189 = (1114665, 23622931) := by decide +kernel
private theorem projectionUG108_32_32_13_4_3 : pluckerChunk 108 32 32 13 140 4 16 cML_projectionUG108_32_32_13_4 rIL_projectionUG108_32_32_13_4 280 26 68 1114665 23622931 = (1327267, 36792165) := by decide +kernel
private theorem projectionUG108_32_32_13_4_4 : pluckerChunk 108 32 32 13 140 4 16 cML_projectionUG108_32_32_13_4 rIL_projectionUG108_32_32_13_4 280 26 42 1327267 36792165 = (1370295, 40406094) := by decide +kernel
private theorem projectionUG108_32_32_13_4_5 : pluckerChunk 108 32 32 13 140 4 16 cML_projectionUG108_32_32_13_4 rIL_projectionUG108_32_32_13_4 280 26 16 1370295 40406094 = (1370295, 40406094) := by decide +kernel
private theorem projectionUG108_32_32_13_4_6 : pluckerChunk 108 32 32 13 140 4 16 cML_projectionUG108_32_32_13_4 rIL_projectionUG108_32_32_13_4 280 16 0 1370295 40406094 = (1370295, 40406094) := by decide +kernel
theorem projectionUG108_32_32_13_4 : pluckerUGFast 108 32 32 13 140 4 = (1370295, 40406094) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG108_32_32_13_4 root_projectionUG108_32_32_13_4 cm_projectionUG108_32_32_13_4 rl_projectionUG108_32_32_13_4
  rw [show 32 + 140 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, projectionUG108_32_32_13_4_0]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, projectionUG108_32_32_13_4_1]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, projectionUG108_32_32_13_4_2]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, projectionUG108_32_32_13_4_3]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, projectionUG108_32_32_13_4_4]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, projectionUG108_32_32_13_4_5]
  exact projectionUG108_32_32_13_4_6
private def cML_projectionUG108_32_32_13_5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 202, 214, 225, 235, 244, 252, 259, 265, 270, 274, 277, 279]
private def rIL_projectionUG108_32_32_13_5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279]
private theorem cMF_projectionUG108_32_32_13_5 : cFastB 32 32 13 140 32 32 = 280 := by decide +kernel
private theorem root_projectionUG108_32_32_13_5 : Nat.sqrt 280 = 16 := by decide +kernel
private theorem cm_projectionUG108_32_32_13_5 : buildCMid 32 32 13 140 (nmin (108 + 1) 32) 0 = cML_projectionUG108_32_32_13_5 := by decide +kernel
private theorem rl_projectionUG108_32_32_13_5 : buildRInf 5 280 200 1 = rIL_projectionUG108_32_32_13_5 := by decide +kernel
private theorem projectionUG108_32_32_13_5_0 : pluckerChunk 108 32 32 13 140 5 16 cML_projectionUG108_32_32_13_5 rIL_projectionUG108_32_32_13_5 280 26 146 0 0 = (158844, 1246020) := by decide +kernel
private theorem projectionUG108_32_32_13_5_1 : pluckerChunk 108 32 32 13 140 5 16 cML_projectionUG108_32_32_13_5 rIL_projectionUG108_32_32_13_5 280 26 120 158844 1246020 = (701593, 9557512) := by decide +kernel
private theorem projectionUG108_32_32_13_5_2 : pluckerChunk 108 32 32 13 140 5 16 cML_projectionUG108_32_32_13_5 rIL_projectionUG108_32_32_13_5 280 26 94 701593 9557512 = (1090631, 24571264) := by decide +kernel
private theorem projectionUG108_32_32_13_5_3 : pluckerChunk 108 32 32 13 140 5 16 cML_projectionUG108_32_32_13_5 rIL_projectionUG108_32_32_13_5 280 26 68 1090631 24571264 = (1290389, 37290671) := by decide +kernel
private theorem projectionUG108_32_32_13_5_4 : pluckerChunk 108 32 32 13 140 5 16 cML_projectionUG108_32_32_13_5 rIL_projectionUG108_32_32_13_5 280 26 42 1290389 37290671 = (1325210, 40265365) := by decide +kernel
private theorem projectionUG108_32_32_13_5_5 : pluckerChunk 108 32 32 13 140 5 16 cML_projectionUG108_32_32_13_5 rIL_projectionUG108_32_32_13_5 280 26 16 1325210 40265365 = (1325210, 40265365) := by decide +kernel
private theorem projectionUG108_32_32_13_5_6 : pluckerChunk 108 32 32 13 140 5 16 cML_projectionUG108_32_32_13_5 rIL_projectionUG108_32_32_13_5 280 16 0 1325210 40265365 = (1325210, 40265365) := by decide +kernel
theorem projectionUG108_32_32_13_5 : pluckerUGFast 108 32 32 13 140 5 = (1325210, 40265365) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG108_32_32_13_5 root_projectionUG108_32_32_13_5 cm_projectionUG108_32_32_13_5 rl_projectionUG108_32_32_13_5
  rw [show 32 + 140 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, projectionUG108_32_32_13_5_0]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, projectionUG108_32_32_13_5_1]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, projectionUG108_32_32_13_5_2]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, projectionUG108_32_32_13_5_3]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, projectionUG108_32_32_13_5_4]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, projectionUG108_32_32_13_5_5]
  exact projectionUG108_32_32_13_5_6
private def cML_projectionUG108_32_32_13_8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 202, 214, 225, 235, 244, 252, 259, 265, 270, 274, 277, 279]
private def rIL_projectionUG108_32_32_13_8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272]
private theorem cMF_projectionUG108_32_32_13_8 : cFastB 32 32 13 140 32 32 = 280 := by decide +kernel
private theorem root_projectionUG108_32_32_13_8 : Nat.sqrt 280 = 16 := by decide +kernel
private theorem cm_projectionUG108_32_32_13_8 : buildCMid 32 32 13 140 (nmin (108 + 1) 32) 0 = cML_projectionUG108_32_32_13_8 := by decide +kernel
private theorem rl_projectionUG108_32_32_13_8 : buildRInf 8 280 200 1 = rIL_projectionUG108_32_32_13_8 := by decide +kernel
private theorem projectionUG108_32_32_13_8_0 : pluckerChunk 108 32 32 13 140 8 16 cML_projectionUG108_32_32_13_8 rIL_projectionUG108_32_32_13_8 280 26 146 0 0 = (153657, 1666461) := by decide +kernel
private theorem projectionUG108_32_32_13_8_1 : pluckerChunk 108 32 32 13 140 8 16 cML_projectionUG108_32_32_13_8 rIL_projectionUG108_32_32_13_8 280 26 120 153657 1666461 = (669952, 11486332) := by decide +kernel
private theorem projectionUG108_32_32_13_8_2 : pluckerChunk 108 32 32 13 140 8 16 cML_projectionUG108_32_32_13_8 rIL_projectionUG108_32_32_13_8 280 26 94 669952 11486332 = (1026308, 26843388) := by decide +kernel
private theorem projectionUG108_32_32_13_8_3 : pluckerChunk 108 32 32 13 140 8 16 cML_projectionUG108_32_32_13_8 rIL_projectionUG108_32_32_13_8 280 26 68 1026308 26843388 = (1193400, 38207838) := by decide +kernel
private theorem projectionUG108_32_32_13_8_4 : pluckerChunk 108 32 32 13 140 8 16 cML_projectionUG108_32_32_13_8 rIL_projectionUG108_32_32_13_8 280 26 42 1193400 38207838 = (1211448, 39819034) := by decide +kernel
private theorem projectionUG108_32_32_13_8_5 : pluckerChunk 108 32 32 13 140 8 16 cML_projectionUG108_32_32_13_8 rIL_projectionUG108_32_32_13_8 280 26 16 1211448 39819034 = (1211448, 39819034) := by decide +kernel
private theorem projectionUG108_32_32_13_8_6 : pluckerChunk 108 32 32 13 140 8 16 cML_projectionUG108_32_32_13_8 rIL_projectionUG108_32_32_13_8 280 16 0 1211448 39819034 = (1211448, 39819034) := by decide +kernel
theorem projectionUG108_32_32_13_8 : pluckerUGFast 108 32 32 13 140 8 = (1211448, 39819034) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG108_32_32_13_8 root_projectionUG108_32_32_13_8 cm_projectionUG108_32_32_13_8 rl_projectionUG108_32_32_13_8
  rw [show 32 + 140 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, projectionUG108_32_32_13_8_0]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, projectionUG108_32_32_13_8_1]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, projectionUG108_32_32_13_8_2]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, projectionUG108_32_32_13_8_3]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, projectionUG108_32_32_13_8_4]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, projectionUG108_32_32_13_8_5]
  exact projectionUG108_32_32_13_8_6
private def cML_projectionUG108_32_32_13_10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 202, 214, 225, 235, 244, 252, 259, 265, 270, 274, 277, 279]
private def rIL_projectionUG108_32_32_13_10 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276]
private theorem cMF_projectionUG108_32_32_13_10 : cFastB 32 32 13 140 32 32 = 280 := by decide +kernel
private theorem root_projectionUG108_32_32_13_10 : Nat.sqrt 280 = 16 := by decide +kernel
private theorem cm_projectionUG108_32_32_13_10 : buildCMid 32 32 13 140 (nmin (108 + 1) 32) 0 = cML_projectionUG108_32_32_13_10 := by decide +kernel
private theorem rl_projectionUG108_32_32_13_10 : buildRInf 10 280 200 1 = rIL_projectionUG108_32_32_13_10 := by decide +kernel
private theorem projectionUG108_32_32_13_10_0 : pluckerChunk 108 32 32 13 140 10 16 cML_projectionUG108_32_32_13_10 rIL_projectionUG108_32_32_13_10 280 26 146 0 0 = (150199, 1929465) := by decide +kernel
private theorem projectionUG108_32_32_13_10_1 : pluckerChunk 108 32 32 13 140 10 16 cML_projectionUG108_32_32_13_10 rIL_projectionUG108_32_32_13_10 280 26 120 150199 1929465 = (650246, 12586545) := by decide +kernel
private theorem projectionUG108_32_32_13_10_2 : pluckerChunk 108 32 32 13 140 10 16 cML_projectionUG108_32_32_13_10 rIL_projectionUG108_32_32_13_10 280 26 94 650246 12586545 = (988090, 28003817) := by decide +kernel
private theorem projectionUG108_32_32_13_10_3 : pluckerChunk 108 32 32 13 140 10 16 cML_projectionUG108_32_32_13_10 rIL_projectionUG108_32_32_13_10 280 26 68 988090 28003817 = (1136735, 38470831) := by decide +kernel
private theorem projectionUG108_32_32_13_10_4 : pluckerChunk 108 32 32 13 140 10 16 cML_projectionUG108_32_32_13_10 rIL_projectionUG108_32_32_13_10 280 26 42 1136735 38470831 = (1147924, 39495727) := by decide +kernel
private theorem projectionUG108_32_32_13_10_5 : pluckerChunk 108 32 32 13 140 10 16 cML_projectionUG108_32_32_13_10 rIL_projectionUG108_32_32_13_10 280 26 16 1147924 39495727 = (1147924, 39495727) := by decide +kernel
private theorem projectionUG108_32_32_13_10_6 : pluckerChunk 108 32 32 13 140 10 16 cML_projectionUG108_32_32_13_10 rIL_projectionUG108_32_32_13_10 280 16 0 1147924 39495727 = (1147924, 39495727) := by decide +kernel
theorem projectionUG108_32_32_13_10 : pluckerUGFast 108 32 32 13 140 10 = (1147924, 39495727) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG108_32_32_13_10 root_projectionUG108_32_32_13_10 cm_projectionUG108_32_32_13_10 rl_projectionUG108_32_32_13_10
  rw [show 32 + 140 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, projectionUG108_32_32_13_10_0]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, projectionUG108_32_32_13_10_1]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, projectionUG108_32_32_13_10_2]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, projectionUG108_32_32_13_10_3]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, projectionUG108_32_32_13_10_4]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, projectionUG108_32_32_13_10_5]
  exact projectionUG108_32_32_13_10_6
private def cML_projectionUG108_32_32_13_11 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 202, 214, 225, 235, 244, 252, 259, 265, 270, 274, 277, 279]
private def rIL_projectionUG108_32_32_13_11 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264]
private theorem cMF_projectionUG108_32_32_13_11 : cFastB 32 32 13 140 32 32 = 280 := by decide +kernel
private theorem root_projectionUG108_32_32_13_11 : Nat.sqrt 280 = 16 := by decide +kernel
private theorem cm_projectionUG108_32_32_13_11 : buildCMid 32 32 13 140 (nmin (108 + 1) 32) 0 = cML_projectionUG108_32_32_13_11 := by decide +kernel
private theorem rl_projectionUG108_32_32_13_11 : buildRInf 11 280 200 1 = rIL_projectionUG108_32_32_13_11 := by decide +kernel
private theorem projectionUG108_32_32_13_11_0 : pluckerChunk 108 32 32 13 140 11 16 cML_projectionUG108_32_32_13_11 rIL_projectionUG108_32_32_13_11 280 26 146 0 0 = (148470, 2055780) := by decide +kernel
private theorem projectionUG108_32_32_13_11_1 : pluckerChunk 108 32 32 13 140 11 16 cML_projectionUG108_32_32_13_11 rIL_projectionUG108_32_32_13_11 280 26 120 148470 2055780 = (640752, 13088022) := by decide +kernel
private theorem projectionUG108_32_32_13_11_2 : pluckerChunk 108 32 32 13 140 11 16 cML_projectionUG108_32_32_13_11 rIL_projectionUG108_32_32_13_11 280 26 94 640752 13088022 = (970042, 28498742) := by decide +kernel
private theorem projectionUG108_32_32_13_11_3 : pluckerChunk 108 32 32 13 140 11 16 cML_projectionUG108_32_32_13_11 rIL_projectionUG108_32_32_13_11 280 26 68 970042 28498742 = (1110202, 38519985) := by decide +kernel
private theorem projectionUG108_32_32_13_11_4 : pluckerChunk 108 32 32 13 140 11 16 cML_projectionUG108_32_32_13_11 rIL_projectionUG108_32_32_13_11 280 26 42 1110202 38519985 = (1118867, 39323374) := by decide +kernel
private theorem projectionUG108_32_32_13_11_5 : pluckerChunk 108 32 32 13 140 11 16 cML_projectionUG108_32_32_13_11 rIL_projectionUG108_32_32_13_11 280 26 16 1118867 39323374 = (1118867, 39323374) := by decide +kernel
private theorem projectionUG108_32_32_13_11_6 : pluckerChunk 108 32 32 13 140 11 16 cML_projectionUG108_32_32_13_11 rIL_projectionUG108_32_32_13_11 280 16 0 1118867 39323374 = (1118867, 39323374) := by decide +kernel
theorem projectionUG108_32_32_13_11 : pluckerUGFast 108 32 32 13 140 11 = (1118867, 39323374) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG108_32_32_13_11 root_projectionUG108_32_32_13_11 cm_projectionUG108_32_32_13_11 rl_projectionUG108_32_32_13_11
  rw [show 32 + 140 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, projectionUG108_32_32_13_11_0]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, projectionUG108_32_32_13_11_1]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, projectionUG108_32_32_13_11_2]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, projectionUG108_32_32_13_11_3]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, projectionUG108_32_32_13_11_4]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, projectionUG108_32_32_13_11_5]
  exact projectionUG108_32_32_13_11_6
private def cML_projectionUG108_32_32_13_12 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 202, 214, 225, 235, 244, 252, 259, 265, 270, 274, 277, 279]
private def rIL_projectionUG108_32_32_13_12 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272]
private theorem cMF_projectionUG108_32_32_13_12 : cFastB 32 32 13 140 32 32 = 280 := by decide +kernel
private theorem root_projectionUG108_32_32_13_12 : Nat.sqrt 280 = 16 := by decide +kernel
private theorem cm_projectionUG108_32_32_13_12 : buildCMid 32 32 13 140 (nmin (108 + 1) 32) 0 = cML_projectionUG108_32_32_13_12 := by decide +kernel
private theorem rl_projectionUG108_32_32_13_12 : buildRInf 12 280 200 1 = rIL_projectionUG108_32_32_13_12 := by decide +kernel
private theorem projectionUG108_32_32_13_12_0 : pluckerChunk 108 32 32 13 140 12 16 cML_projectionUG108_32_32_13_12 rIL_projectionUG108_32_32_13_12 280 26 146 0 0 = (146741, 2178637) := by decide +kernel
private theorem projectionUG108_32_32_13_12_1 : pluckerChunk 108 32 32 13 140 12 16 cML_projectionUG108_32_32_13_12 rIL_projectionUG108_32_32_13_12 280 26 120 146741 2178637 = (631437, 13561926) := by decide +kernel
private theorem projectionUG108_32_32_13_12_2 : pluckerChunk 108 32 32 13 140 12 16 cML_projectionUG108_32_32_13_12 rIL_projectionUG108_32_32_13_12 280 26 94 631437 13561926 = (952511, 28946594) := by decide +kernel
private theorem projectionUG108_32_32_13_12_3 : pluckerChunk 108 32 32 13 140 12 16 cML_projectionUG108_32_32_13_12 rIL_projectionUG108_32_32_13_12 280 26 68 952511 28946594 = (1084561, 38523305) := by decide +kernel
private theorem projectionUG108_32_32_13_12_4 : pluckerChunk 108 32 32 13 140 12 16 cML_projectionUG108_32_32_13_12 rIL_projectionUG108_32_32_13_12 280 26 42 1084561 38523305 = (1091167, 39143037) := by decide +kernel
private theorem projectionUG108_32_32_13_12_5 : pluckerChunk 108 32 32 13 140 12 16 cML_projectionUG108_32_32_13_12 rIL_projectionUG108_32_32_13_12 280 26 16 1091167 39143037 = (1091167, 39143037) := by decide +kernel
private theorem projectionUG108_32_32_13_12_6 : pluckerChunk 108 32 32 13 140 12 16 cML_projectionUG108_32_32_13_12 rIL_projectionUG108_32_32_13_12 280 16 0 1091167 39143037 = (1091167, 39143037) := by decide +kernel
theorem projectionUG108_32_32_13_12 : pluckerUGFast 108 32 32 13 140 12 = (1091167, 39143037) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG108_32_32_13_12 root_projectionUG108_32_32_13_12 cm_projectionUG108_32_32_13_12 rl_projectionUG108_32_32_13_12
  rw [show 32 + 140 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, projectionUG108_32_32_13_12_0]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, projectionUG108_32_32_13_12_1]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, projectionUG108_32_32_13_12_2]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, projectionUG108_32_32_13_12_3]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, projectionUG108_32_32_13_12_4]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, projectionUG108_32_32_13_12_5]
  exact projectionUG108_32_32_13_12_6
private def cML_projectionUG108_32_32_13_15 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 202, 214, 225, 235, 244, 252, 259, 265, 270, 274, 277, 279]
private def rIL_projectionUG108_32_32_13_15 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265]
private theorem cMF_projectionUG108_32_32_13_15 : cFastB 32 32 13 140 32 32 = 280 := by decide +kernel
private theorem root_projectionUG108_32_32_13_15 : Nat.sqrt 280 = 16 := by decide +kernel
private theorem cm_projectionUG108_32_32_13_15 : buildCMid 32 32 13 140 (nmin (108 + 1) 32) 0 = cML_projectionUG108_32_32_13_15 := by decide +kernel
private theorem rl_projectionUG108_32_32_13_15 : buildRInf 15 280 200 1 = rIL_projectionUG108_32_32_13_15 := by decide +kernel
private theorem projectionUG108_32_32_13_15_0 : pluckerChunk 108 32 32 13 140 15 16 cML_projectionUG108_32_32_13_15 rIL_projectionUG108_32_32_13_15 280 26 146 0 0 = (141554, 2526460) := by decide +kernel
private theorem projectionUG108_32_32_13_15_1 : pluckerChunk 108 32 32 13 140 15 16 cML_projectionUG108_32_32_13_15 rIL_projectionUG108_32_32_13_15 280 26 120 141554 2526460 = (604348, 14834459) := by decide +kernel
private theorem projectionUG108_32_32_13_15_2 : pluckerChunk 108 32 32 13 140 15 16 cML_projectionUG108_32_32_13_15 rIL_projectionUG108_32_32_13_15 280 26 94 604348 14834459 = (902178, 30040429) := by decide +kernel
private theorem projectionUG108_32_32_13_15_3 : pluckerChunk 108 32 32 13 140 15 16 cML_projectionUG108_32_32_13_15 rIL_projectionUG108_32_32_13_15 280 26 68 902178 30040429 = (1011643, 38285832) := by decide +kernel
private theorem projectionUG108_32_32_13_15_4 : pluckerChunk 108 32 32 13 140 15 16 cML_projectionUG108_32_32_13_15 rIL_projectionUG108_32_32_13_15 280 26 42 1011643 38285832 = (1014188, 38532947) := by decide +kernel
private theorem projectionUG108_32_32_13_15_5 : pluckerChunk 108 32 32 13 140 15 16 cML_projectionUG108_32_32_13_15 rIL_projectionUG108_32_32_13_15 280 26 16 1014188 38532947 = (1014188, 38532947) := by decide +kernel
private theorem projectionUG108_32_32_13_15_6 : pluckerChunk 108 32 32 13 140 15 16 cML_projectionUG108_32_32_13_15 rIL_projectionUG108_32_32_13_15 280 16 0 1014188 38532947 = (1014188, 38532947) := by decide +kernel
theorem projectionUG108_32_32_13_15 : pluckerUGFast 108 32 32 13 140 15 = (1014188, 38532947) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG108_32_32_13_15 root_projectionUG108_32_32_13_15 cm_projectionUG108_32_32_13_15 rl_projectionUG108_32_32_13_15
  rw [show 32 + 140 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, projectionUG108_32_32_13_15_0]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, projectionUG108_32_32_13_15_1]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, projectionUG108_32_32_13_15_2]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, projectionUG108_32_32_13_15_3]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, projectionUG108_32_32_13_15_4]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, projectionUG108_32_32_13_15_5]
  exact projectionUG108_32_32_13_15_6
theorem projectionStats109_32_32_11 : triStatsFast 109 32 32 11 = (24816, 1544114, 492888) := by decide +kernel

private theorem projectionRank80_109_32_32_11_0 : triRankChunk 80 32 32 11 70 40 0 = 248596 := by decide +kernel
private theorem projectionRank80_109_32_32_11_1 : triRankChunk 80 32 32 11 40 0 248596 = 588122 := by decide +kernel
theorem projectionRank80_109_32_32_11 : triRankFastB 80 109 32 32 11 = 588122 := by
  apply triRankFastB_of_chunk
  rw [show 109 + 1 = 70 + 40 by decide, triRankChunk_add, Nat.zero_add, projectionRank80_109_32_32_11_0]
  exact projectionRank80_109_32_32_11_1
private def cML_projectionUG109_32_32_11_5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 162, 174, 186, 198, 209, 219, 228, 236, 243, 249, 254, 258, 261, 263]
private def rIL_projectionUG109_32_32_11_5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261]
private theorem cMF_projectionUG109_32_32_11_5 : cFastB 32 32 11 141 32 32 = 264 := by decide +kernel
private theorem root_projectionUG109_32_32_11_5 : Nat.sqrt 264 = 16 := by decide +kernel
private theorem cm_projectionUG109_32_32_11_5 : buildCMid 32 32 11 141 (nmin (109 + 1) 32) 0 = cML_projectionUG109_32_32_11_5 := by decide +kernel
private theorem rl_projectionUG109_32_32_11_5 : buildRInf 5 264 200 1 = rIL_projectionUG109_32_32_11_5 := by decide +kernel
private theorem projectionUG109_32_32_11_5_0 : pluckerChunk 109 32 32 11 141 5 16 cML_projectionUG109_32_32_11_5 rIL_projectionUG109_32_32_11_5 264 26 147 0 0 = (160285, 1258980) := by decide +kernel
private theorem projectionUG109_32_32_11_5_1 : pluckerChunk 109 32 32 11 141 5 16 cML_projectionUG109_32_32_11_5 rIL_projectionUG109_32_32_11_5 264 26 121 160285 1258980 = (677841, 9412251) := by decide +kernel
private theorem projectionUG109_32_32_11_5_2 : pluckerChunk 109 32 32 11 141 5 16 cML_projectionUG109_32_32_11_5 rIL_projectionUG109_32_32_11_5 264 26 95 677841 9412251 = (1047717, 23912477) := by decide +kernel
private theorem projectionUG109_32_32_11_5_3 : pluckerChunk 109 32 32 11 141 5 16 cML_projectionUG109_32_32_11_5 rIL_projectionUG109_32_32_11_5 264 26 69 1047717 23912477 = (1239129, 36230575) := by decide +kernel
private theorem projectionUG109_32_32_11_5_4 : pluckerChunk 109 32 32 11 141 5 16 cML_projectionUG109_32_32_11_5 rIL_projectionUG109_32_32_11_5 264 26 43 1239129 36230575 = (1273308, 39180239) := by decide +kernel
private theorem projectionUG109_32_32_11_5_5 : pluckerChunk 109 32 32 11 141 5 16 cML_projectionUG109_32_32_11_5 rIL_projectionUG109_32_32_11_5 264 26 17 1273308 39180239 = (1273308, 39180239) := by decide +kernel
private theorem projectionUG109_32_32_11_5_6 : pluckerChunk 109 32 32 11 141 5 16 cML_projectionUG109_32_32_11_5 rIL_projectionUG109_32_32_11_5 264 17 0 1273308 39180239 = (1273308, 39180239) := by decide +kernel
theorem projectionUG109_32_32_11_5 : pluckerUGFast 109 32 32 11 141 5 = (1273308, 39180239) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG109_32_32_11_5 root_projectionUG109_32_32_11_5 cm_projectionUG109_32_32_11_5 rl_projectionUG109_32_32_11_5
  rw [show 32 + 141 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, projectionUG109_32_32_11_5_0]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, projectionUG109_32_32_11_5_1]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, projectionUG109_32_32_11_5_2]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, projectionUG109_32_32_11_5_3]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, projectionUG109_32_32_11_5_4]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, projectionUG109_32_32_11_5_5]
  exact projectionUG109_32_32_11_5_6
private def cML_projectionUG109_32_32_11_7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 162, 174, 186, 198, 209, 219, 228, 236, 243, 249, 254, 258, 261, 263]
private def rIL_projectionUG109_32_32_11_7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258]
private theorem cMF_projectionUG109_32_32_11_7 : cFastB 32 32 11 141 32 32 = 264 := by decide +kernel
private theorem root_projectionUG109_32_32_11_7 : Nat.sqrt 264 = 16 := by decide +kernel
private theorem cm_projectionUG109_32_32_11_7 : buildCMid 32 32 11 141 (nmin (109 + 1) 32) 0 = cML_projectionUG109_32_32_11_7 := by decide +kernel
private theorem rl_projectionUG109_32_32_11_7 : buildRInf 7 264 200 1 = rIL_projectionUG109_32_32_11_7 := by decide +kernel
private theorem projectionUG109_32_32_11_7_0 : pluckerChunk 109 32 32 11 141 7 16 cML_projectionUG109_32_32_11_7 rIL_projectionUG109_32_32_11_7 264 26 147 0 0 = (156833, 1545636) := by decide +kernel
private theorem projectionUG109_32_32_11_7_1 : pluckerChunk 109 32 32 11 141 7 16 cML_projectionUG109_32_32_11_7 rIL_projectionUG109_32_32_11_7 264 26 121 156833 1545636 = (657515, 10682617) := by decide +kernel
private theorem projectionUG109_32_32_11_7_2 : pluckerChunk 109 32 32 11 141 7 16 cML_projectionUG109_32_32_11_7 rIL_projectionUG109_32_32_11_7 264 26 95 657515 10682617 = (1006409, 25431611) := by decide +kernel
private theorem projectionUG109_32_32_11_7_3 : pluckerChunk 109 32 32 11 141 7 16 cML_projectionUG109_32_32_11_7 rIL_projectionUG109_32_32_11_7 264 26 69 1006409 25431611 = (1176840, 36907474) := by decide +kernel
private theorem projectionUG109_32_32_11_7_4 : pluckerChunk 109 32 32 11 141 7 16 cML_projectionUG109_32_32_11_7 rIL_projectionUG109_32_32_11_7 264 26 43 1176840 36907474 = (1199320, 38905953) := by decide +kernel
private theorem projectionUG109_32_32_11_7_5 : pluckerChunk 109 32 32 11 141 7 16 cML_projectionUG109_32_32_11_7 rIL_projectionUG109_32_32_11_7 264 26 17 1199320 38905953 = (1199320, 38905953) := by decide +kernel
private theorem projectionUG109_32_32_11_7_6 : pluckerChunk 109 32 32 11 141 7 16 cML_projectionUG109_32_32_11_7 rIL_projectionUG109_32_32_11_7 264 17 0 1199320 38905953 = (1199320, 38905953) := by decide +kernel
theorem projectionUG109_32_32_11_7 : pluckerUGFast 109 32 32 11 141 7 = (1199320, 38905953) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG109_32_32_11_7 root_projectionUG109_32_32_11_7 cm_projectionUG109_32_32_11_7 rl_projectionUG109_32_32_11_7
  rw [show 32 + 141 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, projectionUG109_32_32_11_7_0]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, projectionUG109_32_32_11_7_1]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, projectionUG109_32_32_11_7_2]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, projectionUG109_32_32_11_7_3]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, projectionUG109_32_32_11_7_4]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, projectionUG109_32_32_11_7_5]
  exact projectionUG109_32_32_11_7_6
private def cML_projectionUG109_32_32_11_8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 162, 174, 186, 198, 209, 219, 228, 236, 243, 249, 254, 258, 261, 263]
private def rIL_projectionUG109_32_32_11_8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253]
private theorem cMF_projectionUG109_32_32_11_8 : cFastB 32 32 11 141 32 32 = 264 := by decide +kernel
private theorem root_projectionUG109_32_32_11_8 : Nat.sqrt 264 = 16 := by decide +kernel
private theorem cm_projectionUG109_32_32_11_8 : buildCMid 32 32 11 141 (nmin (109 + 1) 32) 0 = cML_projectionUG109_32_32_11_8 := by decide +kernel
private theorem rl_projectionUG109_32_32_11_8 : buildRInf 8 264 200 1 = rIL_projectionUG109_32_32_11_8 := by decide +kernel
private theorem projectionUG109_32_32_11_8_0 : pluckerChunk 109 32 32 11 141 8 16 cML_projectionUG109_32_32_11_8 rIL_projectionUG109_32_32_11_8 264 26 147 0 0 = (155107, 1683786) := by decide +kernel
private theorem projectionUG109_32_32_11_8_1 : pluckerChunk 109 32 32 11 141 8 16 cML_projectionUG109_32_32_11_8 rIL_projectionUG109_32_32_11_8 264 26 121 155107 1683786 = (647795, 11260278) := by decide +kernel
private theorem projectionUG109_32_32_11_8_2 : pluckerChunk 109 32 32 11 141 8 16 cML_projectionUG109_32_32_11_8 rIL_projectionUG109_32_32_11_8 264 26 95 647795 11260278 = (987303, 26078198) := by decide +kernel
private theorem projectionUG109_32_32_11_8_3 : pluckerChunk 109 32 32 11 141 8 16 cML_projectionUG109_32_32_11_8 rIL_projectionUG109_32_32_11_8 264 26 69 987303 26078198 = (1148352, 37135148) := by decide +kernel
private theorem projectionUG109_32_32_11_8_4 : pluckerChunk 109 32 32 11 141 8 16 cML_projectionUG109_32_32_11_8 rIL_projectionUG109_32_32_11_8 264 26 43 1148352 37135148 = (1166449, 38765798) := by decide +kernel
private theorem projectionUG109_32_32_11_8_5 : pluckerChunk 109 32 32 11 141 8 16 cML_projectionUG109_32_32_11_8 rIL_projectionUG109_32_32_11_8 264 26 17 1166449 38765798 = (1166449, 38765798) := by decide +kernel
private theorem projectionUG109_32_32_11_8_6 : pluckerChunk 109 32 32 11 141 8 16 cML_projectionUG109_32_32_11_8 rIL_projectionUG109_32_32_11_8 264 17 0 1166449 38765798 = (1166449, 38765798) := by decide +kernel
theorem projectionUG109_32_32_11_8 : pluckerUGFast 109 32 32 11 141 8 = (1166449, 38765798) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG109_32_32_11_8 root_projectionUG109_32_32_11_8 cm_projectionUG109_32_32_11_8 rl_projectionUG109_32_32_11_8
  rw [show 32 + 141 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, projectionUG109_32_32_11_8_0]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, projectionUG109_32_32_11_8_1]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, projectionUG109_32_32_11_8_2]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, projectionUG109_32_32_11_8_3]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, projectionUG109_32_32_11_8_4]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, projectionUG109_32_32_11_8_5]
  exact projectionUG109_32_32_11_8_6
private def cML_projectionUG109_32_32_11_11 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 162, 174, 186, 198, 209, 219, 228, 236, 243, 249, 254, 258, 261, 263]
private def rIL_projectionUG109_32_32_11_11 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243]
private theorem cMF_projectionUG109_32_32_11_11 : cFastB 32 32 11 141 32 32 = 264 := by decide +kernel
private theorem root_projectionUG109_32_32_11_11 : Nat.sqrt 264 = 16 := by decide +kernel
private theorem cm_projectionUG109_32_32_11_11 : buildCMid 32 32 11 141 (nmin (109 + 1) 32) 0 = cML_projectionUG109_32_32_11_11 := by decide +kernel
private theorem rl_projectionUG109_32_32_11_11 : buildRInf 11 264 200 1 = rIL_projectionUG109_32_32_11_11 := by decide +kernel
private theorem projectionUG109_32_32_11_11_0 : pluckerChunk 109 32 32 11 141 11 16 cML_projectionUG109_32_32_11_11 rIL_projectionUG109_32_32_11_11 264 26 147 0 0 = (149929, 2077524) := by decide +kernel
private theorem projectionUG109_32_32_11_11_1 : pluckerChunk 109 32 32 11 141 11 16 cML_projectionUG109_32_32_11_11 rIL_projectionUG109_32_32_11_11 264 26 121 149929 2077524 = (620053, 12798906) := by decide +kernel
private theorem projectionUG109_32_32_11_11_2 : pluckerChunk 109 32 32 11 141 11 16 cML_projectionUG109_32_32_11_11 rIL_projectionUG109_32_32_11_11 264 26 95 620053 12798906 = (934367, 27666616) := by decide +kernel
private theorem projectionUG109_32_32_11_11_3 : pluckerChunk 109 32 32 11 141 11 16 cML_projectionUG109_32_32_11_11 rIL_projectionUG109_32_32_11_11 264 26 69 934367 27666616 = (1070298, 37469163) := by decide +kernel
private theorem projectionUG109_32_32_11_11_4 : pluckerChunk 109 32 32 11 141 11 16 cML_projectionUG109_32_32_11_11 rIL_projectionUG109_32_32_11_11 264 26 43 1070298 37469163 = (1079237, 38305036) := by decide +kernel
private theorem projectionUG109_32_32_11_11_5 : pluckerChunk 109 32 32 11 141 11 16 cML_projectionUG109_32_32_11_11 rIL_projectionUG109_32_32_11_11 264 26 17 1079237 38305036 = (1079237, 38305036) := by decide +kernel
private theorem projectionUG109_32_32_11_11_6 : pluckerChunk 109 32 32 11 141 11 16 cML_projectionUG109_32_32_11_11 rIL_projectionUG109_32_32_11_11 264 17 0 1079237 38305036 = (1079237, 38305036) := by decide +kernel
theorem projectionUG109_32_32_11_11 : pluckerUGFast 109 32 32 11 141 11 = (1079237, 38305036) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG109_32_32_11_11 root_projectionUG109_32_32_11_11 cm_projectionUG109_32_32_11_11 rl_projectionUG109_32_32_11_11
  rw [show 32 + 141 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, projectionUG109_32_32_11_11_0]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, projectionUG109_32_32_11_11_1]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, projectionUG109_32_32_11_11_2]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, projectionUG109_32_32_11_11_3]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, projectionUG109_32_32_11_11_4]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, projectionUG109_32_32_11_11_5]
  exact projectionUG109_32_32_11_11_6
theorem projectionStats109_36_36_15 : triStatsFast 109 36 36 15 = (32384, 2045560, 741584) := by decide +kernel

private theorem projectionRank80_109_36_36_15_0 : triRankChunk 80 36 36 15 70 40 0 = 341390 := by decide +kernel
private theorem projectionRank80_109_36_36_15_1 : triRankChunk 80 36 36 15 40 0 341390 = 751030 := by decide +kernel
theorem projectionRank80_109_36_36_15 : triRankFastB 80 109 36 36 15 = 751030 := by
  apply triRankFastB_of_chunk
  rw [show 109 + 1 = 70 + 40 by decide, triRankChunk_add, Nat.zero_add, projectionRank80_109_36_36_15_0]
  exact projectionRank80_109_36_36_15_1
private def cML_projectionUG109_36_36_15_0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 247, 261, 274, 286, 297, 307, 316, 324, 331, 337, 342, 346, 349, 351]
private def rIL_projectionUG109_36_36_15_0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342]
private theorem cMF_projectionUG109_36_36_15_0 : cFastB 36 36 15 145 36 36 = 352 := by decide +kernel
private theorem root_projectionUG109_36_36_15_0 : Nat.sqrt 352 = 18 := by decide +kernel
private theorem cm_projectionUG109_36_36_15_0 : buildCMid 36 36 15 145 (nmin (109 + 1) 36) 0 = cML_projectionUG109_36_36_15_0 := by decide +kernel
private theorem rl_projectionUG109_36_36_15_0 : buildRInf 0 352 200 1 = rIL_projectionUG109_36_36_15_0 := by decide +kernel
private theorem projectionUG109_36_36_15_0_0 : pluckerChunk 109 36 36 15 145 0 18 cML_projectionUG109_36_36_15_0 rIL_projectionUG109_36_36_15_0 352 26 155 0 0 = (169218, 480990) := by decide +kernel
private theorem projectionUG109_36_36_15_0_1 : pluckerChunk 109 36 36 15 145 0 18 cML_projectionUG109_36_36_15_0 rIL_projectionUG109_36_36_15_0 352 26 129 169218 480990 = (879018, 5508267) := by decide +kernel
private theorem projectionUG109_36_36_15_0_2 : pluckerChunk 109 36 36 15 145 0 18 cML_projectionUG109_36_36_15_0 rIL_projectionUG109_36_36_15_0 352 26 103 879018 5508267 = (1497688, 20106740) := by decide +kernel
private theorem projectionUG109_36_36_15_0_3 : pluckerChunk 109 36 36 15 145 0 18 cML_projectionUG109_36_36_15_0 rIL_projectionUG109_36_36_15_0 352 26 77 1497688 20106740 = (1882358, 38735870) := by decide +kernel
private theorem projectionUG109_36_36_15_0_4 : pluckerChunk 109 36 36 15 145 0 18 cML_projectionUG109_36_36_15_0 rIL_projectionUG109_36_36_15_0 352 26 51 1882358 38735870 = (2033916, 49711214) := by decide +kernel
private theorem projectionUG109_36_36_15_0_5 : pluckerChunk 109 36 36 15 145 0 18 cML_projectionUG109_36_36_15_0 rIL_projectionUG109_36_36_15_0 352 26 25 2033916 49711214 = (2044412, 50686985) := by decide +kernel
private theorem projectionUG109_36_36_15_0_6 : pluckerChunk 109 36 36 15 145 0 18 cML_projectionUG109_36_36_15_0 rIL_projectionUG109_36_36_15_0 352 25 0 2044412 50686985 = (2044412, 50686985) := by decide +kernel
theorem projectionUG109_36_36_15_0 : pluckerUGFast 109 36 36 15 145 0 = (2044412, 50686985) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG109_36_36_15_0 root_projectionUG109_36_36_15_0 cm_projectionUG109_36_36_15_0 rl_projectionUG109_36_36_15_0
  rw [show 36 + 145 = 26 + 155 by decide, pluckerChunk_add, Nat.zero_add, projectionUG109_36_36_15_0_0]
  rw [show 155 = 26 + 129 by decide, pluckerChunk_add, Nat.zero_add, projectionUG109_36_36_15_0_1]
  rw [show 129 = 26 + 103 by decide, pluckerChunk_add, Nat.zero_add, projectionUG109_36_36_15_0_2]
  rw [show 103 = 26 + 77 by decide, pluckerChunk_add, Nat.zero_add, projectionUG109_36_36_15_0_3]
  rw [show 77 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, projectionUG109_36_36_15_0_4]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, projectionUG109_36_36_15_0_5]
  exact projectionUG109_36_36_15_0_6
private def cML_projectionUG109_36_36_15_12 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 247, 261, 274, 286, 297, 307, 316, 324, 331, 337, 342, 346, 349, 351]
private def rIL_projectionUG109_36_36_15_12 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342]
private theorem cMF_projectionUG109_36_36_15_12 : cFastB 36 36 15 145 36 36 = 352 := by decide +kernel
private theorem root_projectionUG109_36_36_15_12 : Nat.sqrt 352 = 18 := by decide +kernel
private theorem cm_projectionUG109_36_36_15_12 : buildCMid 36 36 15 145 (nmin (109 + 1) 36) 0 = cML_projectionUG109_36_36_15_12 := by decide +kernel
private theorem rl_projectionUG109_36_36_15_12 : buildRInf 12 352 200 1 = rIL_projectionUG109_36_36_15_12 := by decide +kernel
private theorem projectionUG109_36_36_15_12_0 : pluckerChunk 109 36 36 15 145 12 18 cML_projectionUG109_36_36_15_12 rIL_projectionUG109_36_36_15_12 352 26 155 0 0 = (148470, 2204250) := by decide +kernel
private theorem projectionUG109_36_36_15_12_1 : pluckerChunk 109 36 36 15 145 12 18 cML_projectionUG109_36_36_15_12 rIL_projectionUG109_36_36_15_12 352 26 129 148470 2204250 = (737654, 14803766) := by decide +kernel
private theorem projectionUG109_36_36_15_12_2 : pluckerChunk 109 36 36 15 145 12 18 cML_projectionUG109_36_36_15_12 rIL_projectionUG109_36_36_15_12 352 26 103 737654 14803766 = (1166914, 33784416) := by decide +kernel
private theorem projectionUG109_36_36_15_12_3 : pluckerChunk 109 36 36 15 145 12 18 cML_projectionUG109_36_36_15_12 rIL_projectionUG109_36_36_15_12 352 26 77 1166914 33784416 = (1358372, 47019554) := by decide +kernel
private theorem projectionUG109_36_36_15_12_4 : pluckerChunk 109 36 36 15 145 12 18 cML_projectionUG109_36_36_15_12 rIL_projectionUG109_36_36_15_12 352 26 51 1358372 47019554 = (1374673, 48499489) := by decide +kernel
private theorem projectionUG109_36_36_15_12_5 : pluckerChunk 109 36 36 15 145 12 18 cML_projectionUG109_36_36_15_12 rIL_projectionUG109_36_36_15_12 352 26 25 1374673 48499489 = (1374673, 48499489) := by decide +kernel
private theorem projectionUG109_36_36_15_12_6 : pluckerChunk 109 36 36 15 145 12 18 cML_projectionUG109_36_36_15_12 rIL_projectionUG109_36_36_15_12 352 25 0 1374673 48499489 = (1374673, 48499489) := by decide +kernel
theorem projectionUG109_36_36_15_12 : pluckerUGFast 109 36 36 15 145 12 = (1374673, 48499489) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG109_36_36_15_12 root_projectionUG109_36_36_15_12 cm_projectionUG109_36_36_15_12 rl_projectionUG109_36_36_15_12
  rw [show 36 + 145 = 26 + 155 by decide, pluckerChunk_add, Nat.zero_add, projectionUG109_36_36_15_12_0]
  rw [show 155 = 26 + 129 by decide, pluckerChunk_add, Nat.zero_add, projectionUG109_36_36_15_12_1]
  rw [show 129 = 26 + 103 by decide, pluckerChunk_add, Nat.zero_add, projectionUG109_36_36_15_12_2]
  rw [show 103 = 26 + 77 by decide, pluckerChunk_add, Nat.zero_add, projectionUG109_36_36_15_12_3]
  rw [show 77 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, projectionUG109_36_36_15_12_4]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, projectionUG109_36_36_15_12_5]
  exact projectionUG109_36_36_15_12_6
theorem projectionStats112_33_33_14 : triStatsFast 112 33 33 14 = (28950, 1852250, 610710) := by decide +kernel

private theorem projectionRank82_112_33_33_14_0 : triRankChunk 82 33 33 14 70 43 0 = 272146 := by decide +kernel
private theorem projectionRank82_112_33_33_14_1 : triRankChunk 82 33 33 14 43 0 272146 = 699296 := by decide +kernel
theorem projectionRank82_112_33_33_14 : triRankFastB 82 112 33 33 14 = 699296 := by
  apply triRankFastB_of_chunk
  rw [show 112 + 1 = 70 + 43 by decide, triRankChunk_add, Nat.zero_add, projectionRank82_112_33_33_14_0]
  exact projectionRank82_112_33_33_14_1
private def cML_projectionUG112_33_33_14_1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 209, 222, 234, 245, 255, 264, 272, 279, 285, 290, 294, 297, 299]
private def rIL_projectionUG112_33_33_14_1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286]
private theorem cMF_projectionUG112_33_33_14_1 : cFastB 33 33 14 145 33 33 = 300 := by decide +kernel
private theorem root_projectionUG112_33_33_14_1 : Nat.sqrt 300 = 17 := by decide +kernel
private theorem cm_projectionUG112_33_33_14_1 : buildCMid 33 33 14 145 (nmin (112 + 1) 33) 0 = cML_projectionUG112_33_33_14_1 := by decide +kernel
private theorem rl_projectionUG112_33_33_14_1 : buildRInf 1 300 200 1 = rIL_projectionUG112_33_33_14_1 := by decide +kernel
private theorem projectionUG112_33_33_14_1_0 : pluckerChunk 112 33 33 14 145 1 17 cML_projectionUG112_33_33_14_1 rIL_projectionUG112_33_33_14_1 300 26 152 0 0 = (172676, 663396) := by decide +kernel
private theorem projectionUG112_33_33_14_1_1 : pluckerChunk 112 33 33 14 145 1 17 cML_projectionUG112_33_33_14_1 rIL_projectionUG112_33_33_14_1 300 26 126 172676 663396 = (818720, 6663111) := by decide +kernel
private theorem projectionUG112_33_33_14_1_2 : pluckerChunk 112 33 33 14 145 1 17 cML_projectionUG112_33_33_14_1 rIL_projectionUG112_33_33_14_1 300 26 100 818720 6663111 = (1336393, 21790463) := by decide +kernel
private theorem projectionUG112_33_33_14_1_3 : pluckerChunk 112 33 33 14 145 1 17 cML_projectionUG112_33_33_14_1 rIL_projectionUG112_33_33_14_1 300 26 74 1336393 21790463 = (1651747, 38987253) := by decide +kernel
private theorem projectionUG112_33_33_14_1_4 : pluckerChunk 112 33 33 14 145 1 17 cML_projectionUG112_33_33_14_1 rIL_projectionUG112_33_33_14_1 300 26 48 1651747 38987253 = (1768570, 48136309) := by decide +kernel
private theorem projectionUG112_33_33_14_1_5 : pluckerChunk 112 33 33 14 145 1 17 cML_projectionUG112_33_33_14_1 rIL_projectionUG112_33_33_14_1 300 26 22 1768570 48136309 = (1774104, 48682007) := by decide +kernel
private theorem projectionUG112_33_33_14_1_6 : pluckerChunk 112 33 33 14 145 1 17 cML_projectionUG112_33_33_14_1 rIL_projectionUG112_33_33_14_1 300 22 0 1774104 48682007 = (1774104, 48682007) := by decide +kernel
theorem projectionUG112_33_33_14_1 : pluckerUGFast 112 33 33 14 145 1 = (1774104, 48682007) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG112_33_33_14_1 root_projectionUG112_33_33_14_1 cm_projectionUG112_33_33_14_1 rl_projectionUG112_33_33_14_1
  rw [show 33 + 145 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, projectionUG112_33_33_14_1_0]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, projectionUG112_33_33_14_1_1]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, projectionUG112_33_33_14_1_2]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, projectionUG112_33_33_14_1_3]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, projectionUG112_33_33_14_1_4]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, projectionUG112_33_33_14_1_5]
  exact projectionUG112_33_33_14_1_6
private def cML_projectionUG112_33_33_14_27 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 209, 222, 234, 245, 255, 264, 272, 279, 285, 290, 294, 297, 299]
private def rIL_projectionUG112_33_33_14_27 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271]
private theorem cMF_projectionUG112_33_33_14_27 : cFastB 33 33 14 145 33 33 = 300 := by decide +kernel
private theorem root_projectionUG112_33_33_14_27 : Nat.sqrt 300 = 17 := by decide +kernel
private theorem cm_projectionUG112_33_33_14_27 : buildCMid 33 33 14 145 (nmin (112 + 1) 33) 0 = cML_projectionUG112_33_33_14_27 := by decide +kernel
private theorem rl_projectionUG112_33_33_14_27 : buildRInf 27 300 200 1 = rIL_projectionUG112_33_33_14_27 := by decide +kernel
private theorem projectionUG112_33_33_14_27_0 : pluckerChunk 112 33 33 14 145 27 17 cML_projectionUG112_33_33_14_27 rIL_projectionUG112_33_33_14_27 300 26 152 0 0 = (127722, 3812724) := by decide +kernel
private theorem projectionUG112_33_33_14_27_1 : pluckerChunk 112 33 33 14 145 27 17 cML_projectionUG112_33_33_14_27 rIL_projectionUG112_33_33_14_27 300 26 126 127722 3812724 = (559163, 20196421) := by decide +kernel
private theorem projectionUG112_33_33_14_27_2 : pluckerChunk 112 33 33 14 145 27 17 cML_projectionUG112_33_33_14_27 rIL_projectionUG112_33_33_14_27 300 26 100 559163 20196421 = (819033, 36291981) := by decide +kernel
private theorem projectionUG112_33_33_14_27_3 : pluckerChunk 112 33 33 14 145 27 17 cML_projectionUG112_33_33_14_27 rIL_projectionUG112_33_33_14_27 300 26 74 819033 36291981 = (884248, 41830995) := by decide +kernel
private theorem projectionUG112_33_33_14_27_4 : pluckerChunk 112 33 33 14 145 27 17 cML_projectionUG112_33_33_14_27 rIL_projectionUG112_33_33_14_27 300 26 48 884248 41830995 = (884248, 41830995) := by decide +kernel
private theorem projectionUG112_33_33_14_27_5 : pluckerChunk 112 33 33 14 145 27 17 cML_projectionUG112_33_33_14_27 rIL_projectionUG112_33_33_14_27 300 26 22 884248 41830995 = (884248, 41830995) := by decide +kernel
private theorem projectionUG112_33_33_14_27_6 : pluckerChunk 112 33 33 14 145 27 17 cML_projectionUG112_33_33_14_27 rIL_projectionUG112_33_33_14_27 300 22 0 884248 41830995 = (884248, 41830995) := by decide +kernel
theorem projectionUG112_33_33_14_27 : pluckerUGFast 112 33 33 14 145 27 = (884248, 41830995) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG112_33_33_14_27 root_projectionUG112_33_33_14_27 cm_projectionUG112_33_33_14_27 rl_projectionUG112_33_33_14_27
  rw [show 33 + 145 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, projectionUG112_33_33_14_27_0]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, projectionUG112_33_33_14_27_1]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, projectionUG112_33_33_14_27_2]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, projectionUG112_33_33_14_27_3]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, projectionUG112_33_33_14_27_4]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, projectionUG112_33_33_14_27_5]
  exact projectionUG112_33_33_14_27_6

end Koala7000.MiddleBanks
