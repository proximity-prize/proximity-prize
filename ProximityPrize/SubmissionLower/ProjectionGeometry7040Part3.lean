import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part29
import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks
open Koala7000.MiddleBanks

theorem projectionStats50_15_15_6 : triStatsFast 50 15 15 6 = (3045, 87115, 28679) := by decide +kernel

private theorem projectionRank37_50_15_15_6_0 : triRankChunk 37 15 15 6 51 0 0 = 33998 := by decide +kernel
theorem projectionRank37_50_15_15_6 : triRankFastB 37 50 15 15 6 = 33998 := by
  apply triRankFastB_of_chunk
  exact projectionRank37_50_15_15_6_0
private def cML_projectionUG50_15_15_6_0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 55, 60, 64, 67, 69]
private def rIL_projectionUG50_15_15_6_0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64]
private theorem cMF_projectionUG50_15_15_6_0 : cFastB 15 15 6 65 15 15 = 70 := by decide +kernel
private theorem root_projectionUG50_15_15_6_0 : Nat.sqrt 70 = 8 := by decide +kernel
private theorem cm_projectionUG50_15_15_6_0 : buildCMid 15 15 6 65 (nmin (50 + 1) 15) 0 = cML_projectionUG50_15_15_6_0 := by decide +kernel
private theorem rl_projectionUG50_15_15_6_0 : buildRInf 0 70 200 1 = rIL_projectionUG50_15_15_6_0 := by decide +kernel
private theorem projectionUG50_15_15_6_0_0 : pluckerChunk 50 15 15 6 65 0 8 cML_projectionUG50_15_15_6_0 rIL_projectionUG50_15_15_6_0 70 26 54 0 0 = (45648, 186779) := by decide +kernel
private theorem projectionUG50_15_15_6_0_1 : pluckerChunk 50 15 15 6 65 0 8 cML_projectionUG50_15_15_6_0 rIL_projectionUG50_15_15_6_0 70 26 28 45648 186779 = (84196, 942066) := by decide +kernel
private theorem projectionUG50_15_15_6_0_2 : pluckerChunk 50 15 15 6 65 0 8 cML_projectionUG50_15_15_6_0 rIL_projectionUG50_15_15_6_0 70 26 2 84196 942066 = (87073, 1053461) := by decide +kernel
private theorem projectionUG50_15_15_6_0_3 : pluckerChunk 50 15 15 6 65 0 8 cML_projectionUG50_15_15_6_0 rIL_projectionUG50_15_15_6_0 70 2 0 87073 1053461 = (87073, 1053461) := by decide +kernel
theorem projectionUG50_15_15_6_0 : pluckerUGFast 50 15 15 6 65 0 = (87073, 1053461) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG50_15_15_6_0 root_projectionUG50_15_15_6_0 cm_projectionUG50_15_15_6_0 rl_projectionUG50_15_15_6_0
  rw [show 15 + 65 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, projectionUG50_15_15_6_0_0]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, projectionUG50_15_15_6_0_1]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, projectionUG50_15_15_6_0_2]
  exact projectionUG50_15_15_6_0_3
private def cML_projectionUG50_15_15_6_1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 55, 60, 64, 67, 69]
private def rIL_projectionUG50_15_15_6_1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69]
private theorem cMF_projectionUG50_15_15_6_1 : cFastB 15 15 6 65 15 15 = 70 := by decide +kernel
private theorem root_projectionUG50_15_15_6_1 : Nat.sqrt 70 = 8 := by decide +kernel
private theorem cm_projectionUG50_15_15_6_1 : buildCMid 15 15 6 65 (nmin (50 + 1) 15) 0 = cML_projectionUG50_15_15_6_1 := by decide +kernel
private theorem rl_projectionUG50_15_15_6_1 : buildRInf 1 70 200 1 = rIL_projectionUG50_15_15_6_1 := by decide +kernel
private theorem projectionUG50_15_15_6_1_0 : pluckerChunk 50 15 15 6 65 1 8 cML_projectionUG50_15_15_6_1 rIL_projectionUG50_15_15_6_1 70 26 54 0 0 = (43996, 240481) := by decide +kernel
private theorem projectionUG50_15_15_6_1_1 : pluckerChunk 50 15 15 6 65 1 8 cML_projectionUG50_15_15_6_1 rIL_projectionUG50_15_15_6_1 70 26 28 43996 240481 = (78216, 982435) := by decide +kernel
private theorem projectionUG50_15_15_6_1_2 : pluckerChunk 50 15 15 6 65 1 8 cML_projectionUG50_15_15_6_1 rIL_projectionUG50_15_15_6_1 70 26 2 78216 982435 = (79842, 1048454) := by decide +kernel
private theorem projectionUG50_15_15_6_1_3 : pluckerChunk 50 15 15 6 65 1 8 cML_projectionUG50_15_15_6_1 rIL_projectionUG50_15_15_6_1 70 2 0 79842 1048454 = (79842, 1048454) := by decide +kernel
theorem projectionUG50_15_15_6_1 : pluckerUGFast 50 15 15 6 65 1 = (79842, 1048454) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG50_15_15_6_1 root_projectionUG50_15_15_6_1 cm_projectionUG50_15_15_6_1 rl_projectionUG50_15_15_6_1
  rw [show 15 + 65 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, projectionUG50_15_15_6_1_0]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, projectionUG50_15_15_6_1_1]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, projectionUG50_15_15_6_1_2]
  exact projectionUG50_15_15_6_1_3
theorem projectionStats52_15_15_5 : triStatsFast 52 15 15 5 = (3003, 88913, 27585) := by decide +kernel

private theorem projectionRank38_52_15_15_5_0 : triRankChunk 38 15 15 5 53 0 0 = 34116 := by decide +kernel
theorem projectionRank38_52_15_15_5 : triRankFastB 38 52 15 15 5 = 34116 := by
  apply triRankFastB_of_chunk
  exact projectionRank38_52_15_15_5_0
private def cML_projectionUG52_15_15_5_0 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 51, 56, 60, 63, 65]
private def rIL_projectionUG52_15_15_5_0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64]
private theorem cMF_projectionUG52_15_15_5_0 : cFastB 15 15 5 67 15 15 = 66 := by decide +kernel
private theorem root_projectionUG52_15_15_5_0 : Nat.sqrt 66 = 8 := by decide +kernel
private theorem cm_projectionUG52_15_15_5_0 : buildCMid 15 15 5 67 (nmin (52 + 1) 15) 0 = cML_projectionUG52_15_15_5_0 := by decide +kernel
private theorem rl_projectionUG52_15_15_5_0 : buildRInf 0 66 200 1 = rIL_projectionUG52_15_15_5_0 := by decide +kernel
private theorem projectionUG52_15_15_5_0_0 : pluckerChunk 52 15 15 5 67 0 8 cML_projectionUG52_15_15_5_0 rIL_projectionUG52_15_15_5_0 66 26 56 0 0 = (45707, 193583) := by decide +kernel
private theorem projectionUG52_15_15_5_0_1 : pluckerChunk 52 15 15 5 67 0 8 cML_projectionUG52_15_15_5_0 rIL_projectionUG52_15_15_5_0 66 26 30 45707 193583 = (84931, 983916) := by decide +kernel
private theorem projectionUG52_15_15_5_0_2 : pluckerChunk 52 15 15 5 67 0 8 cML_projectionUG52_15_15_5_0 rIL_projectionUG52_15_15_5_0 66 26 4 84931 983916 = (88615, 1129891) := by decide +kernel
private theorem projectionUG52_15_15_5_0_3 : pluckerChunk 52 15 15 5 67 0 8 cML_projectionUG52_15_15_5_0 rIL_projectionUG52_15_15_5_0 66 4 0 88615 1129891 = (88615, 1129891) := by decide +kernel
theorem projectionUG52_15_15_5_0 : pluckerUGFast 52 15 15 5 67 0 = (88615, 1129891) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG52_15_15_5_0 root_projectionUG52_15_15_5_0 cm_projectionUG52_15_15_5_0 rl_projectionUG52_15_15_5_0
  rw [show 15 + 67 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, projectionUG52_15_15_5_0_0]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, projectionUG52_15_15_5_0_1]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, projectionUG52_15_15_5_0_2]
  exact projectionUG52_15_15_5_0_3
private def cML_projectionUG52_15_15_5_1 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 51, 56, 60, 63, 65]
private def rIL_projectionUG52_15_15_5_1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61]
private theorem cMF_projectionUG52_15_15_5_1 : cFastB 15 15 5 67 15 15 = 66 := by decide +kernel
private theorem root_projectionUG52_15_15_5_1 : Nat.sqrt 66 = 8 := by decide +kernel
private theorem cm_projectionUG52_15_15_5_1 : buildCMid 15 15 5 67 (nmin (52 + 1) 15) 0 = cML_projectionUG52_15_15_5_1 := by decide +kernel
private theorem rl_projectionUG52_15_15_5_1 : buildRInf 1 66 200 1 = rIL_projectionUG52_15_15_5_1 := by decide +kernel
private theorem projectionUG52_15_15_5_1_0 : pluckerChunk 52 15 15 5 67 1 8 cML_projectionUG52_15_15_5_1 rIL_projectionUG52_15_15_5_1 66 26 56 0 0 = (44121, 247920) := by decide +kernel
private theorem projectionUG52_15_15_5_1_1 : pluckerChunk 52 15 15 5 67 1 8 cML_projectionUG52_15_15_5_1 rIL_projectionUG52_15_15_5_1 66 26 30 44121 247920 = (79299, 1031053) := by decide +kernel
private theorem projectionUG52_15_15_5_1_2 : pluckerChunk 52 15 15 5 67 1 8 cML_projectionUG52_15_15_5_1 rIL_projectionUG52_15_15_5_1 66 26 4 79299 1031053 = (81557, 1124599) := by decide +kernel
private theorem projectionUG52_15_15_5_1_3 : pluckerChunk 52 15 15 5 67 1 8 cML_projectionUG52_15_15_5_1 rIL_projectionUG52_15_15_5_1 66 4 0 81557 1124599 = (81557, 1124599) := by decide +kernel
theorem projectionUG52_15_15_5_1 : pluckerUGFast 52 15 15 5 67 1 = (81557, 1124599) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG52_15_15_5_1 root_projectionUG52_15_15_5_1 cm_projectionUG52_15_15_5_1 rl_projectionUG52_15_15_5_1
  rw [show 15 + 67 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, projectionUG52_15_15_5_1_0]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, projectionUG52_15_15_5_1_1]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, projectionUG52_15_15_5_1_2]
  exact projectionUG52_15_15_5_1_3
theorem projectionStats52_15_15_6 : triStatsFast 52 15 15 6 = (3185, 94325, 30037) := by decide +kernel

private theorem projectionRank38_52_15_15_6_0 : triRankChunk 38 15 15 6 53 0 0 = 36134 := by decide +kernel
theorem projectionRank38_52_15_15_6 : triRankFastB 38 52 15 15 6 = 36134 := by
  apply triRankFastB_of_chunk
  exact projectionRank38_52_15_15_6_0
private def cML_projectionUG52_15_15_6_0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 55, 60, 64, 67, 69]
private def rIL_projectionUG52_15_15_6_0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64]
private theorem cMF_projectionUG52_15_15_6_0 : cFastB 15 15 6 67 15 15 = 70 := by decide +kernel
private theorem root_projectionUG52_15_15_6_0 : Nat.sqrt 70 = 8 := by decide +kernel
private theorem cm_projectionUG52_15_15_6_0 : buildCMid 15 15 6 67 (nmin (52 + 1) 15) 0 = cML_projectionUG52_15_15_6_0 := by decide +kernel
private theorem rl_projectionUG52_15_15_6_0 : buildRInf 0 70 200 1 = rIL_projectionUG52_15_15_6_0 := by decide +kernel
private theorem projectionUG52_15_15_6_0_0 : pluckerChunk 52 15 15 6 67 0 8 cML_projectionUG52_15_15_6_0 rIL_projectionUG52_15_15_6_0 70 26 56 0 0 = (47930, 196465) := by decide +kernel
private theorem projectionUG52_15_15_6_0_1 : pluckerChunk 52 15 15 6 67 0 8 cML_projectionUG52_15_15_6_0 rIL_projectionUG52_15_15_6_0 70 26 30 47930 196465 = (90117, 1032963) := by decide +kernel
private theorem projectionUG52_15_15_6_0_2 : pluckerChunk 52 15 15 6 67 0 8 cML_projectionUG52_15_15_6_0 rIL_projectionUG52_15_15_6_0 70 26 4 90117 1032963 = (94281, 1196578) := by decide +kernel
private theorem projectionUG52_15_15_6_0_3 : pluckerChunk 52 15 15 6 67 0 8 cML_projectionUG52_15_15_6_0 rIL_projectionUG52_15_15_6_0 70 4 0 94281 1196578 = (94281, 1196578) := by decide +kernel
theorem projectionUG52_15_15_6_0 : pluckerUGFast 52 15 15 6 67 0 = (94281, 1196578) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG52_15_15_6_0 root_projectionUG52_15_15_6_0 cm_projectionUG52_15_15_6_0 rl_projectionUG52_15_15_6_0
  rw [show 15 + 67 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, projectionUG52_15_15_6_0_0]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, projectionUG52_15_15_6_0_1]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, projectionUG52_15_15_6_0_2]
  exact projectionUG52_15_15_6_0_3
private def cML_projectionUG52_15_15_6_1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 55, 60, 64, 67, 69]
private def rIL_projectionUG52_15_15_6_1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69]
private theorem cMF_projectionUG52_15_15_6_1 : cFastB 15 15 6 67 15 15 = 70 := by decide +kernel
private theorem root_projectionUG52_15_15_6_1 : Nat.sqrt 70 = 8 := by decide +kernel
private theorem cm_projectionUG52_15_15_6_1 : buildCMid 15 15 6 67 (nmin (52 + 1) 15) 0 = cML_projectionUG52_15_15_6_1 := by decide +kernel
private theorem rl_projectionUG52_15_15_6_1 : buildRInf 1 70 200 1 = rIL_projectionUG52_15_15_6_1 := by decide +kernel
private theorem projectionUG52_15_15_6_1_0 : pluckerChunk 52 15 15 6 67 1 8 cML_projectionUG52_15_15_6_1 rIL_projectionUG52_15_15_6_1 70 26 56 0 0 = (46278, 253471) := by decide +kernel
private theorem projectionUG52_15_15_6_1_1 : pluckerChunk 52 15 15 6 67 1 8 cML_projectionUG52_15_15_6_1 rIL_projectionUG52_15_15_6_1 70 26 30 46278 253471 = (84133, 1085146) := by decide +kernel
private theorem projectionUG52_15_15_6_1_2 : pluckerChunk 52 15 15 6 67 1 8 cML_projectionUG52_15_15_6_1 rIL_projectionUG52_15_15_6_1 70 26 4 84133 1085146 = (86716, 1191345) := by decide +kernel
private theorem projectionUG52_15_15_6_1_3 : pluckerChunk 52 15 15 6 67 1 8 cML_projectionUG52_15_15_6_1 rIL_projectionUG52_15_15_6_1 70 4 0 86716 1191345 = (86716, 1191345) := by decide +kernel
theorem projectionUG52_15_15_6_1 : pluckerUGFast 52 15 15 6 67 1 = (86716, 1191345) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG52_15_15_6_1 root_projectionUG52_15_15_6_1 cm_projectionUG52_15_15_6_1 rl_projectionUG52_15_15_6_1
  rw [show 15 + 67 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, projectionUG52_15_15_6_1_0]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, projectionUG52_15_15_6_1_1]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, projectionUG52_15_15_6_1_2]
  exact projectionUG52_15_15_6_1_3
theorem projectionStats54_16_16_6 : triStatsFast 54 16 16 6 = (3619, 111650, 36099) := by decide +kernel

private theorem projectionRank40_54_16_16_6_0 : triRankChunk 40 16 16 6 55 0 0 = 43770 := by decide +kernel
theorem projectionRank40_54_16_16_6 : triRankFastB 40 54 16 16 6 = 43770 := by
  apply triRankFastB_of_chunk
  exact projectionRank40_54_16_16_6_0
private def cML_projectionUG54_16_16_6_0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 62, 67, 71, 74, 76]
private def rIL_projectionUG54_16_16_6_0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72]
private theorem cMF_projectionUG54_16_16_6_0 : cFastB 16 16 6 70 16 16 = 77 := by decide +kernel
private theorem root_projectionUG54_16_16_6_0 : Nat.sqrt 77 = 8 := by decide +kernel
private theorem cm_projectionUG54_16_16_6_0 : buildCMid 16 16 6 70 (nmin (54 + 1) 16) 0 = cML_projectionUG54_16_16_6_0 := by decide +kernel
private theorem rl_projectionUG54_16_16_6_0 : buildRInf 0 77 200 1 = rIL_projectionUG54_16_16_6_0 := by decide +kernel
private theorem projectionUG54_16_16_6_0_0 : pluckerChunk 54 16 16 6 70 0 8 cML_projectionUG54_16_16_6_0 rIL_projectionUG54_16_16_6_0 77 26 60 0 0 = (53151, 207311) := by decide +kernel
private theorem projectionUG54_16_16_6_0_1 : pluckerChunk 54 16 16 6 70 0 8 cML_projectionUG54_16_16_6_0 rIL_projectionUG54_16_16_6_0 77 26 34 53151 207311 = (104624, 1188517) := by decide +kernel
private theorem projectionUG54_16_16_6_0_2 : pluckerChunk 54 16 16 6 70 0 8 cML_projectionUG54_16_16_6_0 rIL_projectionUG54_16_16_6_0 77 26 8 104624 1188517 = (111515, 1457833) := by decide +kernel
private theorem projectionUG54_16_16_6_0_3 : pluckerChunk 54 16 16 6 70 0 8 cML_projectionUG54_16_16_6_0 rIL_projectionUG54_16_16_6_0 77 8 0 111515 1457833 = (111515, 1457833) := by decide +kernel
theorem projectionUG54_16_16_6_0 : pluckerUGFast 54 16 16 6 70 0 = (111515, 1457833) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG54_16_16_6_0 root_projectionUG54_16_16_6_0 cm_projectionUG54_16_16_6_0 rl_projectionUG54_16_16_6_0
  rw [show 16 + 70 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, projectionUG54_16_16_6_0_0]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, projectionUG54_16_16_6_0_1]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, projectionUG54_16_16_6_0_2]
  exact projectionUG54_16_16_6_0_3
private def cML_projectionUG54_16_16_6_1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 62, 67, 71, 74, 76]
private def rIL_projectionUG54_16_16_6_1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69]
private theorem cMF_projectionUG54_16_16_6_1 : cFastB 16 16 6 70 16 16 = 77 := by decide +kernel
private theorem root_projectionUG54_16_16_6_1 : Nat.sqrt 77 = 8 := by decide +kernel
private theorem cm_projectionUG54_16_16_6_1 : buildCMid 16 16 6 70 (nmin (54 + 1) 16) 0 = cML_projectionUG54_16_16_6_1 := by decide +kernel
private theorem rl_projectionUG54_16_16_6_1 : buildRInf 1 77 200 1 = rIL_projectionUG54_16_16_6_1 := by decide +kernel
private theorem projectionUG54_16_16_6_1_0 : pluckerChunk 54 16 16 6 70 1 8 cML_projectionUG54_16_16_6_1 rIL_projectionUG54_16_16_6_1 77 26 60 0 0 = (51484, 268892) := by decide +kernel
private theorem projectionUG54_16_16_6_1_1 : pluckerChunk 54 16 16 6 70 1 8 cML_projectionUG54_16_16_6_1 rIL_projectionUG54_16_16_6_1 77 26 34 51484 268892 = (98162, 1261116) := by decide +kernel
private theorem projectionUG54_16_16_6_1_2 : pluckerChunk 54 16 16 6 70 1 8 cML_projectionUG54_16_16_6_1 rIL_projectionUG54_16_16_6_1 77 26 8 98162 1261116 = (102817, 1451437) := by decide +kernel
private theorem projectionUG54_16_16_6_1_3 : pluckerChunk 54 16 16 6 70 1 8 cML_projectionUG54_16_16_6_1 rIL_projectionUG54_16_16_6_1 77 8 0 102817 1451437 = (102817, 1451437) := by decide +kernel
theorem projectionUG54_16_16_6_1 : pluckerUGFast 54 16 16 6 70 1 = (102817, 1451437) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG54_16_16_6_1 root_projectionUG54_16_16_6_1 cm_projectionUG54_16_16_6_1 rl_projectionUG54_16_16_6_1
  rw [show 16 + 70 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, projectionUG54_16_16_6_1_0]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, projectionUG54_16_16_6_1_1]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, projectionUG54_16_16_6_1_2]
  exact projectionUG54_16_16_6_1_3
private def cML_projectionUG54_16_16_6_2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 62, 67, 71, 74, 76]
private def rIL_projectionUG54_16_16_6_2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72]
private theorem cMF_projectionUG54_16_16_6_2 : cFastB 16 16 6 70 16 16 = 77 := by decide +kernel
private theorem root_projectionUG54_16_16_6_2 : Nat.sqrt 77 = 8 := by decide +kernel
private theorem cm_projectionUG54_16_16_6_2 : buildCMid 16 16 6 70 (nmin (54 + 1) 16) 0 = cML_projectionUG54_16_16_6_2 := by decide +kernel
private theorem rl_projectionUG54_16_16_6_2 : buildRInf 2 77 200 1 = rIL_projectionUG54_16_16_6_2 := by decide +kernel
private theorem projectionUG54_16_16_6_2_0 : pluckerChunk 54 16 16 6 70 2 8 cML_projectionUG54_16_16_6_2 rIL_projectionUG54_16_16_6_2 77 26 60 0 0 = (49906, 323344) := by decide +kernel
private theorem projectionUG54_16_16_6_2_1 : pluckerChunk 54 16 16 6 70 2 8 cML_projectionUG54_16_16_6_2 rIL_projectionUG54_16_16_6_2 77 26 34 49906 323344 = (92663, 1308822) := by decide +kernel
private theorem projectionUG54_16_16_6_2_2 : pluckerChunk 54 16 16 6 70 2 8 cML_projectionUG54_16_16_6_2 rIL_projectionUG54_16_16_6_2 77 26 8 92663 1308822 = (95812, 1442401) := by decide +kernel
private theorem projectionUG54_16_16_6_2_3 : pluckerChunk 54 16 16 6 70 2 8 cML_projectionUG54_16_16_6_2 rIL_projectionUG54_16_16_6_2 77 8 0 95812 1442401 = (95812, 1442401) := by decide +kernel
theorem projectionUG54_16_16_6_2 : pluckerUGFast 54 16 16 6 70 2 = (95812, 1442401) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG54_16_16_6_2 root_projectionUG54_16_16_6_2 cm_projectionUG54_16_16_6_2 rl_projectionUG54_16_16_6_2
  rw [show 16 + 70 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, projectionUG54_16_16_6_2_0]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, projectionUG54_16_16_6_2_1]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, projectionUG54_16_16_6_2_2]
  exact projectionUG54_16_16_6_2_3
private def cML_projectionUG54_16_16_6_3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 62, 67, 71, 74, 76]
private def rIL_projectionUG54_16_16_6_3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72]
private theorem cMF_projectionUG54_16_16_6_3 : cFastB 16 16 6 70 16 16 = 77 := by decide +kernel
private theorem root_projectionUG54_16_16_6_3 : Nat.sqrt 77 = 8 := by decide +kernel
private theorem cm_projectionUG54_16_16_6_3 : buildCMid 16 16 6 70 (nmin (54 + 1) 16) 0 = cML_projectionUG54_16_16_6_3 := by decide +kernel
private theorem rl_projectionUG54_16_16_6_3 : buildRInf 3 77 200 1 = rIL_projectionUG54_16_16_6_3 := by decide +kernel
private theorem projectionUG54_16_16_6_3_0 : pluckerChunk 54 16 16 6 70 3 8 cML_projectionUG54_16_16_6_3 rIL_projectionUG54_16_16_6_3 77 26 60 0 0 = (48412, 371491) := by decide +kernel
private theorem projectionUG54_16_16_6_3_1 : pluckerChunk 54 16 16 6 70 3 8 cML_projectionUG54_16_16_6_3 rIL_projectionUG54_16_16_6_3 77 26 34 48412 371491 = (87867, 1339497) := by decide +kernel
private theorem projectionUG54_16_16_6_3_2 : pluckerChunk 54 16 16 6 70 3 8 cML_projectionUG54_16_16_6_3 rIL_projectionUG54_16_16_6_3 77 26 8 87867 1339497 = (89976, 1431849) := by decide +kernel
private theorem projectionUG54_16_16_6_3_3 : pluckerChunk 54 16 16 6 70 3 8 cML_projectionUG54_16_16_6_3 rIL_projectionUG54_16_16_6_3 77 8 0 89976 1431849 = (89976, 1431849) := by decide +kernel
theorem projectionUG54_16_16_6_3 : pluckerUGFast 54 16 16 6 70 3 = (89976, 1431849) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG54_16_16_6_3 root_projectionUG54_16_16_6_3 cm_projectionUG54_16_16_6_3 rl_projectionUG54_16_16_6_3
  rw [show 16 + 70 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, projectionUG54_16_16_6_3_0]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, projectionUG54_16_16_6_3_1]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, projectionUG54_16_16_6_3_2]
  exact projectionUG54_16_16_6_3_3
private def cML_projectionUG54_16_16_6_4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 62, 67, 71, 74, 76]
private def rIL_projectionUG54_16_16_6_4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70]
private theorem cMF_projectionUG54_16_16_6_4 : cFastB 16 16 6 70 16 16 = 77 := by decide +kernel
private theorem root_projectionUG54_16_16_6_4 : Nat.sqrt 77 = 8 := by decide +kernel
private theorem cm_projectionUG54_16_16_6_4 : buildCMid 16 16 6 70 (nmin (54 + 1) 16) 0 = cML_projectionUG54_16_16_6_4 := by decide +kernel
private theorem rl_projectionUG54_16_16_6_4 : buildRInf 4 77 200 1 = rIL_projectionUG54_16_16_6_4 := by decide +kernel
private theorem projectionUG54_16_16_6_4_0 : pluckerChunk 54 16 16 6 70 4 8 cML_projectionUG54_16_16_6_4 rIL_projectionUG54_16_16_6_4 77 26 60 0 0 = (46990, 414260) := by decide +kernel
private theorem projectionUG54_16_16_6_4_1 : pluckerChunk 54 16 16 6 70 4 8 cML_projectionUG54_16_16_6_4 rIL_projectionUG54_16_16_6_4 77 26 34 46990 414260 = (83586, 1358200) := by decide +kernel
private theorem projectionUG54_16_16_6_4_2 : pluckerChunk 54 16 16 6 70 4 8 cML_projectionUG54_16_16_6_4 rIL_projectionUG54_16_16_6_4 77 26 8 83586 1358200 = (84970, 1420515) := by decide +kernel
private theorem projectionUG54_16_16_6_4_3 : pluckerChunk 54 16 16 6 70 4 8 cML_projectionUG54_16_16_6_4 rIL_projectionUG54_16_16_6_4 77 8 0 84970 1420515 = (84970, 1420515) := by decide +kernel
theorem projectionUG54_16_16_6_4 : pluckerUGFast 54 16 16 6 70 4 = (84970, 1420515) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG54_16_16_6_4 root_projectionUG54_16_16_6_4 cm_projectionUG54_16_16_6_4 rl_projectionUG54_16_16_6_4
  rw [show 16 + 70 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, projectionUG54_16_16_6_4_0]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, projectionUG54_16_16_6_4_1]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, projectionUG54_16_16_6_4_2]
  exact projectionUG54_16_16_6_4_3
private def cML_projectionUG54_16_16_6_5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 62, 67, 71, 74, 76]
private def rIL_projectionUG54_16_16_6_5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76]
private theorem cMF_projectionUG54_16_16_6_5 : cFastB 16 16 6 70 16 16 = 77 := by decide +kernel
private theorem root_projectionUG54_16_16_6_5 : Nat.sqrt 77 = 8 := by decide +kernel
private theorem cm_projectionUG54_16_16_6_5 : buildCMid 16 16 6 70 (nmin (54 + 1) 16) 0 = cML_projectionUG54_16_16_6_5 := by decide +kernel
private theorem rl_projectionUG54_16_16_6_5 : buildRInf 5 77 200 1 = rIL_projectionUG54_16_16_6_5 := by decide +kernel
private theorem projectionUG54_16_16_6_5_0 : pluckerChunk 54 16 16 6 70 5 8 cML_projectionUG54_16_16_6_5 rIL_projectionUG54_16_16_6_5 77 26 60 0 0 = (45629, 452420) := by decide +kernel
private theorem projectionUG54_16_16_6_5_1 : pluckerChunk 54 16 16 6 70 5 8 cML_projectionUG54_16_16_6_5 rIL_projectionUG54_16_16_6_5 77 26 34 45629 452420 = (79681, 1367788) := by decide +kernel
private theorem projectionUG54_16_16_6_5_2 : pluckerChunk 54 16 16 6 70 5 8 cML_projectionUG54_16_16_6_5 rIL_projectionUG54_16_16_6_5 77 26 8 79681 1367788 = (80560, 1408399) := by decide +kernel
private theorem projectionUG54_16_16_6_5_3 : pluckerChunk 54 16 16 6 70 5 8 cML_projectionUG54_16_16_6_5 rIL_projectionUG54_16_16_6_5 77 8 0 80560 1408399 = (80560, 1408399) := by decide +kernel
theorem projectionUG54_16_16_6_5 : pluckerUGFast 54 16 16 6 70 5 = (80560, 1408399) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG54_16_16_6_5 root_projectionUG54_16_16_6_5 cm_projectionUG54_16_16_6_5 rl_projectionUG54_16_16_6_5
  rw [show 16 + 70 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, projectionUG54_16_16_6_5_0]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, projectionUG54_16_16_6_5_1]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, projectionUG54_16_16_6_5_2]
  exact projectionUG54_16_16_6_5_3

end Koala7000.MiddleBanks
