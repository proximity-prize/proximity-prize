import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part31
import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks
open Koala7000.MiddleBanks

theorem projectionStats54_17_17_7 : triStatsFast 54 17 17 7 = (4092, 127204, 43856) := by decide +kernel

private theorem projectionRank40_54_17_17_7_0 : triRankChunk 40 17 17 7 55 0 0 = 48984 := by decide +kernel
theorem projectionRank40_54_17_17_7 : triRankFastB 40 54 17 17 7 = 48984 := by
  apply triRankFastB_of_chunk
  exact projectionRank40_54_17_17_7_0
private def cML_projectionUG54_17_17_7_0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_projectionUG54_17_17_7_0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81]
private theorem cMF_projectionUG54_17_17_7_0 : cFastB 17 17 7 71 17 17 = 88 := by decide +kernel
private theorem root_projectionUG54_17_17_7_0 : Nat.sqrt 88 = 9 := by decide +kernel
private theorem cm_projectionUG54_17_17_7_0 : buildCMid 17 17 7 71 (nmin (54 + 1) 17) 0 = cML_projectionUG54_17_17_7_0 := by decide +kernel
private theorem rl_projectionUG54_17_17_7_0 : buildRInf 0 88 200 1 = rIL_projectionUG54_17_17_7_0 := by decide +kernel
private theorem projectionUG54_17_17_7_0_0 : pluckerChunk 54 17 17 7 71 0 9 cML_projectionUG54_17_17_7_0 rIL_projectionUG54_17_17_7_0 88 26 62 0 0 = (57674, 209427) := by decide +kernel
private theorem projectionUG54_17_17_7_0_1 : pluckerChunk 54 17 17 7 71 0 9 cML_projectionUG54_17_17_7_0 rIL_projectionUG54_17_17_7_0 88 26 36 57674 209427 = (118254, 1292002) := by decide +kernel
private theorem projectionUG54_17_17_7_0_2 : pluckerChunk 54 17 17 7 71 0 9 cML_projectionUG54_17_17_7_0 rIL_projectionUG54_17_17_7_0 88 26 10 118254 1292002 = (127159, 1630804) := by decide +kernel
private theorem projectionUG54_17_17_7_0_3 : pluckerChunk 54 17 17 7 71 0 9 cML_projectionUG54_17_17_7_0 rIL_projectionUG54_17_17_7_0 88 10 0 127159 1630804 = (127159, 1630804) := by decide +kernel
theorem projectionUG54_17_17_7_0 : pluckerUGFast 54 17 17 7 71 0 = (127159, 1630804) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG54_17_17_7_0 root_projectionUG54_17_17_7_0 cm_projectionUG54_17_17_7_0 rl_projectionUG54_17_17_7_0
  rw [show 17 + 71 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, projectionUG54_17_17_7_0_0]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, projectionUG54_17_17_7_0_1]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, projectionUG54_17_17_7_0_2]
  exact projectionUG54_17_17_7_0_3
theorem projectionStats55_15_15_5 : triStatsFast 55 15 15 5 = (3201, 99605, 29460) := by decide +kernel

private theorem projectionRank40_55_15_15_5_0 : triRankChunk 40 15 15 5 56 0 0 = 38340 := by decide +kernel
theorem projectionRank40_55_15_15_5 : triRankFastB 40 55 15 15 5 = 38340 := by
  apply triRankFastB_of_chunk
  exact projectionRank40_55_15_15_5_0
private def cML_projectionUG55_15_15_5_0 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 51, 56, 60, 63, 65]
private def rIL_projectionUG55_15_15_5_0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64]
private theorem cMF_projectionUG55_15_15_5_0 : cFastB 15 15 5 70 15 15 = 66 := by decide +kernel
private theorem root_projectionUG55_15_15_5_0 : Nat.sqrt 66 = 8 := by decide +kernel
private theorem cm_projectionUG55_15_15_5_0 : buildCMid 15 15 5 70 (nmin (55 + 1) 15) 0 = cML_projectionUG55_15_15_5_0 := by decide +kernel
private theorem rl_projectionUG55_15_15_5_0 : buildRInf 0 66 200 1 = rIL_projectionUG55_15_15_5_0 := by decide +kernel
private theorem projectionUG55_15_15_5_0_0 : pluckerChunk 55 15 15 5 70 0 8 cML_projectionUG55_15_15_5_0 rIL_projectionUG55_15_15_5_0 66 26 59 0 0 = (48980, 207941) := by decide +kernel
private theorem projectionUG55_15_15_5_0_1 : pluckerChunk 55 15 15 5 70 0 8 cML_projectionUG55_15_15_5_0 rIL_projectionUG55_15_15_5_0 66 26 33 48980 207941 = (93352, 1114836) := by decide +kernel
private theorem projectionUG55_15_15_5_0_2 : pluckerChunk 55 15 15 5 70 0 8 cML_projectionUG55_15_15_5_0 rIL_projectionUG55_15_15_5_0 66 26 7 93352 1114836 = (99286, 1355110) := by decide +kernel
private theorem projectionUG55_15_15_5_0_3 : pluckerChunk 55 15 15 5 70 0 8 cML_projectionUG55_15_15_5_0 rIL_projectionUG55_15_15_5_0 66 7 0 99286 1355110 = (99286, 1355110) := by decide +kernel
theorem projectionUG55_15_15_5_0 : pluckerUGFast 55 15 15 5 70 0 = (99286, 1355110) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG55_15_15_5_0 root_projectionUG55_15_15_5_0 cm_projectionUG55_15_15_5_0 rl_projectionUG55_15_15_5_0
  rw [show 15 + 70 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, projectionUG55_15_15_5_0_0]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, projectionUG55_15_15_5_0_1]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, projectionUG55_15_15_5_0_2]
  exact projectionUG55_15_15_5_0_3
private def cML_projectionUG55_15_15_5_1 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 51, 56, 60, 63, 65]
private def rIL_projectionUG55_15_15_5_1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61]
private theorem cMF_projectionUG55_15_15_5_1 : cFastB 15 15 5 70 15 15 = 66 := by decide +kernel
private theorem root_projectionUG55_15_15_5_1 : Nat.sqrt 66 = 8 := by decide +kernel
private theorem cm_projectionUG55_15_15_5_1 : buildCMid 15 15 5 70 (nmin (55 + 1) 15) 0 = cML_projectionUG55_15_15_5_1 := by decide +kernel
private theorem rl_projectionUG55_15_15_5_1 : buildRInf 1 66 200 1 = rIL_projectionUG55_15_15_5_1 := by decide +kernel
private theorem projectionUG55_15_15_5_1_0 : pluckerChunk 55 15 15 5 70 1 8 cML_projectionUG55_15_15_5_1 rIL_projectionUG55_15_15_5_1 66 26 59 0 0 = (47394, 267036) := by decide +kernel
private theorem projectionUG55_15_15_5_1_1 : pluckerChunk 55 15 15 5 70 1 8 cML_projectionUG55_15_15_5_1 rIL_projectionUG55_15_15_5_1 66 26 33 47394 267036 = (87720, 1178869) := by decide +kernel
private theorem projectionUG55_15_15_5_1_2 : pluckerChunk 55 15 15 5 70 1 8 cML_projectionUG55_15_15_5_1 rIL_projectionUG55_15_15_5_1 66 26 7 87720 1178869 = (91760, 1349470) := by decide +kernel
private theorem projectionUG55_15_15_5_1_3 : pluckerChunk 55 15 15 5 70 1 8 cML_projectionUG55_15_15_5_1 rIL_projectionUG55_15_15_5_1 66 7 0 91760 1349470 = (91760, 1349470) := by decide +kernel
theorem projectionUG55_15_15_5_1 : pluckerUGFast 55 15 15 5 70 1 = (91760, 1349470) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG55_15_15_5_1 root_projectionUG55_15_15_5_1 cm_projectionUG55_15_15_5_1 rl_projectionUG55_15_15_5_1
  rw [show 15 + 70 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, projectionUG55_15_15_5_1_0]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, projectionUG55_15_15_5_1_1]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, projectionUG55_15_15_5_1_2]
  exact projectionUG55_15_15_5_1_3
private def cML_projectionUG55_15_15_5_2 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 51, 56, 60, 63, 65]
private def rIL_projectionUG55_15_15_5_2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63]
private theorem cMF_projectionUG55_15_15_5_2 : cFastB 15 15 5 70 15 15 = 66 := by decide +kernel
private theorem root_projectionUG55_15_15_5_2 : Nat.sqrt 66 = 8 := by decide +kernel
private theorem cm_projectionUG55_15_15_5_2 : buildCMid 15 15 5 70 (nmin (55 + 1) 15) 0 = cML_projectionUG55_15_15_5_2 := by decide +kernel
private theorem rl_projectionUG55_15_15_5_2 : buildRInf 2 66 200 1 = rIL_projectionUG55_15_15_5_2 := by decide +kernel
private theorem projectionUG55_15_15_5_2_0 : pluckerChunk 55 15 15 5 70 2 8 cML_projectionUG55_15_15_5_2 rIL_projectionUG55_15_15_5_2 66 26 59 0 0 = (45927, 317995) := by decide +kernel
private theorem projectionUG55_15_15_5_2_1 : pluckerChunk 55 15 15 5 70 2 8 cML_projectionUG55_15_15_5_2 rIL_projectionUG55_15_15_5_2 66 26 33 45927 317995 = (82977, 1220676) := by decide +kernel
private theorem projectionUG55_15_15_5_2_2 : pluckerChunk 55 15 15 5 70 2 8 cML_projectionUG55_15_15_5_2 rIL_projectionUG55_15_15_5_2 66 26 7 82977 1220676 = (85737, 1341339) := by decide +kernel
private theorem projectionUG55_15_15_5_2_3 : pluckerChunk 55 15 15 5 70 2 8 cML_projectionUG55_15_15_5_2 rIL_projectionUG55_15_15_5_2 66 7 0 85737 1341339 = (85737, 1341339) := by decide +kernel
theorem projectionUG55_15_15_5_2 : pluckerUGFast 55 15 15 5 70 2 = (85737, 1341339) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG55_15_15_5_2 root_projectionUG55_15_15_5_2 cm_projectionUG55_15_15_5_2 rl_projectionUG55_15_15_5_2
  rw [show 15 + 70 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, projectionUG55_15_15_5_2_0]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, projectionUG55_15_15_5_2_1]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, projectionUG55_15_15_5_2_2]
  exact projectionUG55_15_15_5_2_3
private def cML_projectionUG55_15_15_5_5 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 51, 56, 60, 63, 65]
private def rIL_projectionUG55_15_15_5_5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65]
private theorem cMF_projectionUG55_15_15_5_5 : cFastB 15 15 5 70 15 15 = 66 := by decide +kernel
private theorem root_projectionUG55_15_15_5_5 : Nat.sqrt 66 = 8 := by decide +kernel
private theorem cm_projectionUG55_15_15_5_5 : buildCMid 15 15 5 70 (nmin (55 + 1) 15) 0 = cML_projectionUG55_15_15_5_5 := by decide +kernel
private theorem rl_projectionUG55_15_15_5_5 : buildRInf 5 66 200 1 = rIL_projectionUG55_15_15_5_5 := by decide +kernel
private theorem projectionUG55_15_15_5_5_0 : pluckerChunk 55 15 15 5 70 5 8 cML_projectionUG55_15_15_5_5 rIL_projectionUG55_15_15_5_5 66 26 59 0 0 = (42062, 436047) := by decide +kernel
private theorem projectionUG55_15_15_5_5_1 : pluckerChunk 55 15 15 5 70 5 8 cML_projectionUG55_15_15_5_5 rIL_projectionUG55_15_15_5_5 66 26 33 42062 436047 = (71937, 1274234) := by decide +kernel
private theorem projectionUG55_15_15_5_5_2 : pluckerChunk 55 15 15 5 70 5 8 cML_projectionUG55_15_15_5_5 rIL_projectionUG55_15_15_5_5 66 26 7 71937 1274234 = (72762, 1313263) := by decide +kernel
private theorem projectionUG55_15_15_5_5_3 : pluckerChunk 55 15 15 5 70 5 8 cML_projectionUG55_15_15_5_5 rIL_projectionUG55_15_15_5_5 66 7 0 72762 1313263 = (72762, 1313263) := by decide +kernel
theorem projectionUG55_15_15_5_5 : pluckerUGFast 55 15 15 5 70 5 = (72762, 1313263) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG55_15_15_5_5 root_projectionUG55_15_15_5_5 cm_projectionUG55_15_15_5_5 rl_projectionUG55_15_15_5_5
  rw [show 15 + 70 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, projectionUG55_15_15_5_5_0]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, projectionUG55_15_15_5_5_1]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, projectionUG55_15_15_5_5_2]
  exact projectionUG55_15_15_5_5_3
private def cML_projectionUG55_15_15_5_6 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 51, 56, 60, 63, 65]
private def rIL_projectionUG55_15_15_5_6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58]
private theorem cMF_projectionUG55_15_15_5_6 : cFastB 15 15 5 70 15 15 = 66 := by decide +kernel
private theorem root_projectionUG55_15_15_5_6 : Nat.sqrt 66 = 8 := by decide +kernel
private theorem cm_projectionUG55_15_15_5_6 : buildCMid 15 15 5 70 (nmin (55 + 1) 15) 0 = cML_projectionUG55_15_15_5_6 := by decide +kernel
private theorem rl_projectionUG55_15_15_5_6 : buildRInf 6 66 200 1 = rIL_projectionUG55_15_15_5_6 := by decide +kernel
private theorem projectionUG55_15_15_5_6_0 : pluckerChunk 55 15 15 5 70 6 8 cML_projectionUG55_15_15_5_6 rIL_projectionUG55_15_15_5_6 66 26 59 0 0 = (40908, 466676) := by decide +kernel
private theorem projectionUG55_15_15_5_6_1 : pluckerChunk 55 15 15 5 70 6 8 cML_projectionUG55_15_15_5_6 rIL_projectionUG55_15_15_5_6 66 26 33 40908 466676 = (68889, 1277391) := by decide +kernel
private theorem projectionUG55_15_15_5_6_2 : pluckerChunk 55 15 15 5 70 6 8 cML_projectionUG55_15_15_5_6 rIL_projectionUG55_15_15_5_6 66 26 7 68889 1277391 = (69413, 1302718) := by decide +kernel
private theorem projectionUG55_15_15_5_6_3 : pluckerChunk 55 15 15 5 70 6 8 cML_projectionUG55_15_15_5_6 rIL_projectionUG55_15_15_5_6 66 7 0 69413 1302718 = (69413, 1302718) := by decide +kernel
theorem projectionUG55_15_15_5_6 : pluckerUGFast 55 15 15 5 70 6 = (69413, 1302718) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG55_15_15_5_6 root_projectionUG55_15_15_5_6 cm_projectionUG55_15_15_5_6 rl_projectionUG55_15_15_5_6
  rw [show 15 + 70 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, projectionUG55_15_15_5_6_0]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, projectionUG55_15_15_5_6_1]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, projectionUG55_15_15_5_6_2]
  exact projectionUG55_15_15_5_6_3
theorem projectionStats56_16_16_5 : triStatsFast 56 16 16 5 = (3528, 112362, 34261) := by decide +kernel

private theorem projectionRank41_56_16_16_5_0 : triRankChunk 41 16 16 5 57 0 0 = 43377 := by decide +kernel
theorem projectionRank41_56_16_16_5 : triRankFastB 41 56 16 16 5 = 43377 := by
  apply triRankFastB_of_chunk
  exact projectionRank41_56_16_16_5_0
private def cML_projectionUG56_16_16_5_0 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 51, 57, 62, 66, 69, 71]
private def rIL_projectionUG56_16_16_5_0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64]
private theorem cMF_projectionUG56_16_16_5_0 : cFastB 16 16 5 72 16 16 = 72 := by decide +kernel
private theorem root_projectionUG56_16_16_5_0 : Nat.sqrt 72 = 8 := by decide +kernel
private theorem cm_projectionUG56_16_16_5_0 : buildCMid 16 16 5 72 (nmin (56 + 1) 16) 0 = cML_projectionUG56_16_16_5_0 := by decide +kernel
private theorem rl_projectionUG56_16_16_5_0 : buildRInf 0 72 200 1 = rIL_projectionUG56_16_16_5_0 := by decide +kernel
private theorem projectionUG56_16_16_5_0_0 : pluckerChunk 56 16 16 5 72 0 8 cML_projectionUG56_16_16_5_0 rIL_projectionUG56_16_16_5_0 72 26 62 0 0 = (52680, 213831) := by decide +kernel
private theorem projectionUG56_16_16_5_0_1 : pluckerChunk 56 16 16 5 72 0 8 cML_projectionUG56_16_16_5_0 rIL_projectionUG56_16_16_5_0 72 26 36 52680 213831 = (103817, 1217155) := by decide +kernel
private theorem projectionUG56_16_16_5_0_2 : pluckerChunk 56 16 16 5 72 0 8 cML_projectionUG56_16_16_5_0 rIL_projectionUG56_16_16_5_0 72 26 10 103817 1217155 = (111773, 1535836) := by decide +kernel
private theorem projectionUG56_16_16_5_0_3 : pluckerChunk 56 16 16 5 72 0 8 cML_projectionUG56_16_16_5_0 rIL_projectionUG56_16_16_5_0 72 10 0 111773 1535836 = (111773, 1535836) := by decide +kernel
theorem projectionUG56_16_16_5_0 : pluckerUGFast 56 16 16 5 72 0 = (111773, 1535836) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG56_16_16_5_0 root_projectionUG56_16_16_5_0 cm_projectionUG56_16_16_5_0 rl_projectionUG56_16_16_5_0
  rw [show 16 + 72 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, projectionUG56_16_16_5_0_0]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, projectionUG56_16_16_5_0_1]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, projectionUG56_16_16_5_0_2]
  exact projectionUG56_16_16_5_0_3
private def cML_projectionUG56_16_16_5_1 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 51, 57, 62, 66, 69, 71]
private def rIL_projectionUG56_16_16_5_1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69]
private theorem cMF_projectionUG56_16_16_5_1 : cFastB 16 16 5 72 16 16 = 72 := by decide +kernel
private theorem root_projectionUG56_16_16_5_1 : Nat.sqrt 72 = 8 := by decide +kernel
private theorem cm_projectionUG56_16_16_5_1 : buildCMid 16 16 5 72 (nmin (56 + 1) 16) 0 = cML_projectionUG56_16_16_5_1 := by decide +kernel
private theorem rl_projectionUG56_16_16_5_1 : buildRInf 1 72 200 1 = rIL_projectionUG56_16_16_5_1 := by decide +kernel
private theorem projectionUG56_16_16_5_1_0 : pluckerChunk 56 16 16 5 72 1 8 cML_projectionUG56_16_16_5_1 rIL_projectionUG56_16_16_5_1 72 26 62 0 0 = (51084, 275547) := by decide +kernel
private theorem projectionUG56_16_16_5_1_1 : pluckerChunk 56 16 16 5 72 1 8 cML_projectionUG56_16_16_5_1 rIL_projectionUG56_16_16_5_1 72 26 36 51084 275547 = (97801, 1294483) := by decide +kernel
private theorem projectionUG56_16_16_5_1_2 : pluckerChunk 56 16 16 5 72 1 8 cML_projectionUG56_16_16_5_1 rIL_projectionUG56_16_16_5_1 72 26 10 97801 1294483 = (103434, 1529882) := by decide +kernel
private theorem projectionUG56_16_16_5_1_3 : pluckerChunk 56 16 16 5 72 1 8 cML_projectionUG56_16_16_5_1 rIL_projectionUG56_16_16_5_1 72 10 0 103434 1529882 = (103434, 1529882) := by decide +kernel
theorem projectionUG56_16_16_5_1 : pluckerUGFast 56 16 16 5 72 1 = (103434, 1529882) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG56_16_16_5_1 root_projectionUG56_16_16_5_1 cm_projectionUG56_16_16_5_1 rl_projectionUG56_16_16_5_1
  rw [show 16 + 72 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, projectionUG56_16_16_5_1_0]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, projectionUG56_16_16_5_1_1]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, projectionUG56_16_16_5_1_2]
  exact projectionUG56_16_16_5_1_3
private def cML_projectionUG56_16_16_5_2 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 51, 57, 62, 66, 69, 71]
private def rIL_projectionUG56_16_16_5_2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63]
private theorem cMF_projectionUG56_16_16_5_2 : cFastB 16 16 5 72 16 16 = 72 := by decide +kernel
private theorem root_projectionUG56_16_16_5_2 : Nat.sqrt 72 = 8 := by decide +kernel
private theorem cm_projectionUG56_16_16_5_2 : buildCMid 16 16 5 72 (nmin (56 + 1) 16) 0 = cML_projectionUG56_16_16_5_2 := by decide +kernel
private theorem rl_projectionUG56_16_16_5_2 : buildRInf 2 72 200 1 = rIL_projectionUG56_16_16_5_2 := by decide +kernel
private theorem projectionUG56_16_16_5_2_0 : pluckerChunk 56 16 16 5 72 2 8 cML_projectionUG56_16_16_5_2 rIL_projectionUG56_16_16_5_2 72 26 62 0 0 = (49590, 329580) := by decide +kernel
private theorem projectionUG56_16_16_5_2_1 : pluckerChunk 56 16 16 5 72 2 8 cML_projectionUG56_16_16_5_2 rIL_projectionUG56_16_16_5_2 72 26 36 49590 329580 = (92646, 1347012) := by decide +kernel
private theorem projectionUG56_16_16_5_2_2 : pluckerChunk 56 16 16 5 72 2 8 cML_projectionUG56_16_16_5_2 rIL_projectionUG56_16_16_5_2 72 26 10 92646 1347012 = (96636, 1519795) := by decide +kernel
private theorem projectionUG56_16_16_5_2_3 : pluckerChunk 56 16 16 5 72 2 8 cML_projectionUG56_16_16_5_2 rIL_projectionUG56_16_16_5_2 72 10 0 96636 1519795 = (96636, 1519795) := by decide +kernel
theorem projectionUG56_16_16_5_2 : pluckerUGFast 56 16 16 5 72 2 = (96636, 1519795) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG56_16_16_5_2 root_projectionUG56_16_16_5_2 cm_projectionUG56_16_16_5_2 rl_projectionUG56_16_16_5_2
  rw [show 16 + 72 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, projectionUG56_16_16_5_2_0]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, projectionUG56_16_16_5_2_1]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, projectionUG56_16_16_5_2_2]
  exact projectionUG56_16_16_5_2_3
theorem projectionStats56_17_17_8 : triStatsFast 56 17 17 8 = (4365, 140100, 47400) := by decide +kernel

private theorem projectionRank41_56_17_17_8_0 : triRankChunk 41 17 17 8 57 0 0 = 53009 := by decide +kernel
theorem projectionRank41_56_17_17_8 : triRankFastB 41 56 17 17 8 = 53009 := by
  apply triRankFastB_of_chunk
  exact projectionRank41_56_17_17_8_0
private def cML_projectionUG56_17_17_8_0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 62, 69, 75, 80, 84, 87, 89]
private def rIL_projectionUG56_17_17_8_0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81]
private theorem cMF_projectionUG56_17_17_8_0 : cFastB 17 17 8 73 17 17 = 90 := by decide +kernel
private theorem root_projectionUG56_17_17_8_0 : Nat.sqrt 90 = 9 := by decide +kernel
private theorem cm_projectionUG56_17_17_8_0 : buildCMid 17 17 8 73 (nmin (56 + 1) 17) 0 = cML_projectionUG56_17_17_8_0 := by decide +kernel
private theorem rl_projectionUG56_17_17_8_0 : buildRInf 0 90 200 1 = rIL_projectionUG56_17_17_8_0 := by decide +kernel
private theorem projectionUG56_17_17_8_0_0 : pluckerChunk 56 17 17 8 73 0 9 cML_projectionUG56_17_17_8_0 rIL_projectionUG56_17_17_8_0 90 26 64 0 0 = (61225, 219503) := by decide +kernel
private theorem projectionUG56_17_17_8_0_1 : pluckerChunk 56 17 17 8 73 0 9 cML_projectionUG56_17_17_8_0 rIL_projectionUG56_17_17_8_0 90 26 38 61225 219503 = (128175, 1416832) := by decide +kernel
private theorem projectionUG56_17_17_8_0_2 : pluckerChunk 56 17 17 8 73 0 9 cML_projectionUG56_17_17_8_0 rIL_projectionUG56_17_17_8_0 90 26 12 128175 1416832 = (140100, 1876333) := by decide +kernel
private theorem projectionUG56_17_17_8_0_3 : pluckerChunk 56 17 17 8 73 0 9 cML_projectionUG56_17_17_8_0 rIL_projectionUG56_17_17_8_0 90 12 0 140100 1876333 = (140100, 1876333) := by decide +kernel
theorem projectionUG56_17_17_8_0 : pluckerUGFast 56 17 17 8 73 0 = (140100, 1876333) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG56_17_17_8_0 root_projectionUG56_17_17_8_0 cm_projectionUG56_17_17_8_0 rl_projectionUG56_17_17_8_0
  rw [show 17 + 73 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, projectionUG56_17_17_8_0_0]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, projectionUG56_17_17_8_0_1]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, projectionUG56_17_17_8_0_2]
  exact projectionUG56_17_17_8_0_3
private def cML_projectionUG56_17_17_8_1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 62, 69, 75, 80, 84, 87, 89]
private def rIL_projectionUG56_17_17_8_1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87]
private theorem cMF_projectionUG56_17_17_8_1 : cFastB 17 17 8 73 17 17 = 90 := by decide +kernel
private theorem root_projectionUG56_17_17_8_1 : Nat.sqrt 90 = 9 := by decide +kernel
private theorem cm_projectionUG56_17_17_8_1 : buildCMid 17 17 8 73 (nmin (56 + 1) 17) 0 = cML_projectionUG56_17_17_8_1 := by decide +kernel
private theorem rl_projectionUG56_17_17_8_1 : buildRInf 1 90 200 1 = rIL_projectionUG56_17_17_8_1 := by decide +kernel
private theorem projectionUG56_17_17_8_1_0 : pluckerChunk 56 17 17 8 73 1 9 cML_projectionUG56_17_17_8_1 rIL_projectionUG56_17_17_8_1 90 26 64 0 0 = (59500, 287771) := by decide +kernel
private theorem projectionUG56_17_17_8_1_1 : pluckerChunk 56 17 17 8 73 1 9 cML_projectionUG56_17_17_8_1 rIL_projectionUG56_17_17_8_1 90 26 38 59500 287771 = (120843, 1521065) := by decide +kernel
private theorem projectionUG56_17_17_8_1_2 : pluckerChunk 56 17 17 8 73 1 9 cML_projectionUG56_17_17_8_1 rIL_projectionUG56_17_17_8_1 90 26 12 120843 1521065 = (129503, 1869911) := by decide +kernel
private theorem projectionUG56_17_17_8_1_3 : pluckerChunk 56 17 17 8 73 1 9 cML_projectionUG56_17_17_8_1 rIL_projectionUG56_17_17_8_1 90 12 0 129503 1869911 = (129503, 1869911) := by decide +kernel
theorem projectionUG56_17_17_8_1 : pluckerUGFast 56 17 17 8 73 1 = (129503, 1869911) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG56_17_17_8_1 root_projectionUG56_17_17_8_1 cm_projectionUG56_17_17_8_1 rl_projectionUG56_17_17_8_1
  rw [show 17 + 73 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, projectionUG56_17_17_8_1_0]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, projectionUG56_17_17_8_1_1]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, projectionUG56_17_17_8_1_2]
  exact projectionUG56_17_17_8_1_3

end Koala7000.MiddleBanks
