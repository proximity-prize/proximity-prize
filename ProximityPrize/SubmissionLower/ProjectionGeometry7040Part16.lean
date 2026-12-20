import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part15
import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks
open Koala7000.MiddleBanks

theorem projectionStats96_28_28_11 : triStatsFast 96 28 28 11 = (17928, 981846, 317470) := by decide +kernel

private theorem projectionRank70_96_28_28_11_0 : triRankChunk 70 28 28 11 70 27 0 = 224500 := by decide +kernel
private theorem projectionRank70_96_28_28_11_1 : triRankChunk 70 28 28 11 27 0 224500 = 369137 := by decide +kernel
theorem projectionRank70_96_28_28_11 : triRankFastB 70 96 28 28 11 = 369137 := by
  apply triRankFastB_of_chunk
  rw [show 96 + 1 = 70 + 27 by decide, triRankChunk_add, Nat.zero_add, projectionRank70_96_28_28_11_0]
  exact projectionRank70_96_28_28_11_1
private def cML_projectionUG96_28_28_11_0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 161, 171, 180, 188, 195, 201, 206, 210, 213, 215]
private def rIL_projectionUG96_28_28_11_0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210]
private theorem cMF_projectionUG96_28_28_11_0 : cFastB 28 28 11 124 28 28 = 216 := by decide +kernel
private theorem root_projectionUG96_28_28_11_0 : Nat.sqrt 216 = 14 := by decide +kernel
private theorem cm_projectionUG96_28_28_11_0 : buildCMid 28 28 11 124 (nmin (96 + 1) 28) 0 = cML_projectionUG96_28_28_11_0 := by decide +kernel
private theorem rl_projectionUG96_28_28_11_0 : buildRInf 0 216 200 1 = rIL_projectionUG96_28_28_11_0 := by decide +kernel
private theorem projectionUG96_28_28_11_0_0 : pluckerChunk 96 28 28 11 124 0 14 cML_projectionUG96_28_28_11_0 rIL_projectionUG96_28_28_11_0 216 26 126 0 0 = (146487, 417727) := by decide +kernel
private theorem projectionUG96_28_28_11_0_1 : pluckerChunk 96 28 28 11 124 0 14 cML_projectionUG96_28_28_11_0 rIL_projectionUG96_28_28_11_0 216 26 100 146487 417727 = (552233, 4491284) := by decide +kernel
private theorem projectionUG96_28_28_11_0_2 : pluckerChunk 96 28 28 11 124 0 14 cML_projectionUG96_28_28_11_0 rIL_projectionUG96_28_28_11_0 216 26 74 552233 4491284 = (830864, 13452235) := by decide +kernel
private theorem projectionUG96_28_28_11_0_3 : pluckerChunk 96 28 28 11 124 0 14 cML_projectionUG96_28_28_11_0 rIL_projectionUG96_28_28_11_0 216 26 48 830864 13452235 = (963620, 20995635) := by decide +kernel
private theorem projectionUG96_28_28_11_0_4 : pluckerChunk 96 28 28 11 124 0 14 cML_projectionUG96_28_28_11_0 rIL_projectionUG96_28_28_11_0 216 26 22 963620 20995635 = (980815, 22327156) := by decide +kernel
private theorem projectionUG96_28_28_11_0_5 : pluckerChunk 96 28 28 11 124 0 14 cML_projectionUG96_28_28_11_0 rIL_projectionUG96_28_28_11_0 216 22 0 980815 22327156 = (980815, 22327156) := by decide +kernel
theorem projectionUG96_28_28_11_0 : pluckerUGFast 96 28 28 11 124 0 = (980815, 22327156) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG96_28_28_11_0 root_projectionUG96_28_28_11_0 cm_projectionUG96_28_28_11_0 rl_projectionUG96_28_28_11_0
  rw [show 28 + 124 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, projectionUG96_28_28_11_0_0]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, projectionUG96_28_28_11_0_1]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, projectionUG96_28_28_11_0_2]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, projectionUG96_28_28_11_0_3]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, projectionUG96_28_28_11_0_4]
  exact projectionUG96_28_28_11_0_5
private def cML_projectionUG96_28_28_11_2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 161, 171, 180, 188, 195, 201, 206, 210, 213, 215]
private def rIL_projectionUG96_28_28_11_2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201]
private theorem cMF_projectionUG96_28_28_11_2 : cFastB 28 28 11 124 28 28 = 216 := by decide +kernel
private theorem root_projectionUG96_28_28_11_2 : Nat.sqrt 216 = 14 := by decide +kernel
private theorem cm_projectionUG96_28_28_11_2 : buildCMid 28 28 11 124 (nmin (96 + 1) 28) 0 = cML_projectionUG96_28_28_11_2 := by decide +kernel
private theorem rl_projectionUG96_28_28_11_2 : buildRInf 2 216 200 1 = rIL_projectionUG96_28_28_11_2 := by decide +kernel
private theorem projectionUG96_28_28_11_2_0 : pluckerChunk 96 28 28 11 124 2 14 cML_projectionUG96_28_28_11_2 rIL_projectionUG96_28_28_11_2 216 26 126 0 0 = (143029, 694536) := by decide +kernel
private theorem projectionUG96_28_28_11_2_1 : pluckerChunk 96 28 28 11 124 2 14 cML_projectionUG96_28_28_11_2 rIL_projectionUG96_28_28_11_2 216 26 100 143029 694536 = (528909, 5879235) := by decide +kernel
private theorem projectionUG96_28_28_11_2_2 : pluckerChunk 96 28 28 11 124 2 14 cML_projectionUG96_28_28_11_2 rIL_projectionUG96_28_28_11_2 216 26 74 528909 5879235 = (779783, 15172831) := by decide +kernel
private theorem projectionUG96_28_28_11_2_3 : pluckerChunk 96 28 28 11 124 2 14 cML_projectionUG96_28_28_11_2 rIL_projectionUG96_28_28_11_2 216 26 48 779783 15172831 = (885140, 21634092) := by decide +kernel
private theorem projectionUG96_28_28_11_2_4 : pluckerChunk 96 28 28 11 124 2 14 cML_projectionUG96_28_28_11_2 rIL_projectionUG96_28_28_11_2 216 26 22 885140 21634092 = (892504, 22233999) := by decide +kernel
private theorem projectionUG96_28_28_11_2_5 : pluckerChunk 96 28 28 11 124 2 14 cML_projectionUG96_28_28_11_2 rIL_projectionUG96_28_28_11_2 216 22 0 892504 22233999 = (892504, 22233999) := by decide +kernel
theorem projectionUG96_28_28_11_2 : pluckerUGFast 96 28 28 11 124 2 = (892504, 22233999) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG96_28_28_11_2 root_projectionUG96_28_28_11_2 cm_projectionUG96_28_28_11_2 rl_projectionUG96_28_28_11_2
  rw [show 28 + 124 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, projectionUG96_28_28_11_2_0]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, projectionUG96_28_28_11_2_1]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, projectionUG96_28_28_11_2_2]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, projectionUG96_28_28_11_2_3]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, projectionUG96_28_28_11_2_4]
  exact projectionUG96_28_28_11_2_5
private def cML_projectionUG96_28_28_11_13 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 161, 171, 180, 188, 195, 201, 206, 210, 213, 215]
private def rIL_projectionUG96_28_28_11_13 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211]
private theorem cMF_projectionUG96_28_28_11_13 : cFastB 28 28 11 124 28 28 = 216 := by decide +kernel
private theorem root_projectionUG96_28_28_11_13 : Nat.sqrt 216 = 14 := by decide +kernel
private theorem cm_projectionUG96_28_28_11_13 : buildCMid 28 28 11 124 (nmin (96 + 1) 28) 0 = cML_projectionUG96_28_28_11_13 := by decide +kernel
private theorem rl_projectionUG96_28_28_11_13 : buildRInf 13 216 200 1 = rIL_projectionUG96_28_28_11_13 := by decide +kernel
private theorem projectionUG96_28_28_11_13_0 : pluckerChunk 96 28 28 11 124 13 14 cML_projectionUG96_28_28_11_13 rIL_projectionUG96_28_28_11_13 216 26 126 0 0 = (124039, 1967687) := by decide +kernel
private theorem projectionUG96_28_28_11_13_1 : pluckerChunk 96 28 28 11 124 13 14 cML_projectionUG96_28_28_11_13 rIL_projectionUG96_28_28_11_13 216 26 100 124039 1967687 = (432226, 10300189) := by decide +kernel
private theorem projectionUG96_28_28_11_13_2 : pluckerChunk 96 28 28 11 124 13 14 cML_projectionUG96_28_28_11_13 rIL_projectionUG96_28_28_11_13 216 26 74 432226 10300189 = (596988, 18888145) := by decide +kernel
private theorem projectionUG96_28_28_11_13_3 : pluckerChunk 96 28 28 11 124 13 14 cML_projectionUG96_28_28_11_13 rIL_projectionUG96_28_28_11_13 216 26 48 596988 18888145 = (627569, 21149034) := by decide +kernel
private theorem projectionUG96_28_28_11_13_4 : pluckerChunk 96 28 28 11 124 13 14 cML_projectionUG96_28_28_11_13 rIL_projectionUG96_28_28_11_13 216 26 22 627569 21149034 = (627569, 21149034) := by decide +kernel
private theorem projectionUG96_28_28_11_13_5 : pluckerChunk 96 28 28 11 124 13 14 cML_projectionUG96_28_28_11_13 rIL_projectionUG96_28_28_11_13 216 22 0 627569 21149034 = (627569, 21149034) := by decide +kernel
theorem projectionUG96_28_28_11_13 : pluckerUGFast 96 28 28 11 124 13 = (627569, 21149034) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG96_28_28_11_13 root_projectionUG96_28_28_11_13 cm_projectionUG96_28_28_11_13 rl_projectionUG96_28_28_11_13
  rw [show 28 + 124 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, projectionUG96_28_28_11_13_0]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, projectionUG96_28_28_11_13_1]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, projectionUG96_28_28_11_13_2]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, projectionUG96_28_28_11_13_3]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, projectionUG96_28_28_11_13_4]
  exact projectionUG96_28_28_11_13_5
private def cML_projectionUG96_28_28_11_19 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 161, 171, 180, 188, 195, 201, 206, 210, 213, 215]
private def rIL_projectionUG96_28_28_11_19 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192]
private theorem cMF_projectionUG96_28_28_11_19 : cFastB 28 28 11 124 28 28 = 216 := by decide +kernel
private theorem root_projectionUG96_28_28_11_19 : Nat.sqrt 216 = 14 := by decide +kernel
private theorem cm_projectionUG96_28_28_11_19 : buildCMid 28 28 11 124 (nmin (96 + 1) 28) 0 = cML_projectionUG96_28_28_11_19 := by decide +kernel
private theorem rl_projectionUG96_28_28_11_19 : buildRInf 19 216 200 1 = rIL_projectionUG96_28_28_11_19 := by decide +kernel
private theorem projectionUG96_28_28_11_19_0 : pluckerChunk 96 28 28 11 124 19 14 cML_projectionUG96_28_28_11_19 rIL_projectionUG96_28_28_11_19 216 26 126 0 0 = (113683, 2485907) := by decide +kernel
private theorem projectionUG96_28_28_11_19_1 : pluckerChunk 96 28 28 11 124 19 14 cML_projectionUG96_28_28_11_19 rIL_projectionUG96_28_28_11_19 216 26 100 113683 2485907 = (388185, 11538697) := by decide +kernel
private theorem projectionUG96_28_28_11_19_2 : pluckerChunk 96 28 28 11 124 19 14 cML_projectionUG96_28_28_11_19 rIL_projectionUG96_28_28_11_19 216 26 74 388185 11538697 = (519017, 19097448) := by decide +kernel
private theorem projectionUG96_28_28_11_19_3 : pluckerChunk 96 28 28 11 124 19 14 cML_projectionUG96_28_28_11_19 rIL_projectionUG96_28_28_11_19 216 26 48 519017 19097448 = (532173, 20133206) := by decide +kernel
private theorem projectionUG96_28_28_11_19_4 : pluckerChunk 96 28 28 11 124 19 14 cML_projectionUG96_28_28_11_19 rIL_projectionUG96_28_28_11_19 216 26 22 532173 20133206 = (532173, 20133206) := by decide +kernel
private theorem projectionUG96_28_28_11_19_5 : pluckerChunk 96 28 28 11 124 19 14 cML_projectionUG96_28_28_11_19 rIL_projectionUG96_28_28_11_19 216 22 0 532173 20133206 = (532173, 20133206) := by decide +kernel
theorem projectionUG96_28_28_11_19 : pluckerUGFast 96 28 28 11 124 19 = (532173, 20133206) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG96_28_28_11_19 root_projectionUG96_28_28_11_19 cm_projectionUG96_28_28_11_19 rl_projectionUG96_28_28_11_19
  rw [show 28 + 124 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, projectionUG96_28_28_11_19_0]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, projectionUG96_28_28_11_19_1]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, projectionUG96_28_28_11_19_2]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, projectionUG96_28_28_11_19_3]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, projectionUG96_28_28_11_19_4]
  exact projectionUG96_28_28_11_19_5
theorem projectionStats98_31_31_14 : triStatsFast 98 31 31 14 = (22545, 1273275, 448195) := by decide +kernel

private theorem projectionRank72_98_31_31_14_0 : triRankChunk 72 31 31 14 70 29 0 = 285723 := by decide +kernel
private theorem projectionRank72_98_31_31_14_1 : triRankChunk 72 31 31 14 29 0 285723 = 475209 := by decide +kernel
theorem projectionRank72_98_31_31_14 : triRankFastB 72 98 31 31 14 = 475209 := by
  apply triRankFastB_of_chunk
  rw [show 98 + 1 = 70 + 29 by decide, triRankChunk_add, Nat.zero_add, projectionRank72_98_31_31_14_0]
  exact projectionRank72_98_31_31_14_1
private def cML_projectionUG98_31_31_14_0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 179, 192, 204, 215, 225, 234, 242, 249, 255, 260, 264, 267, 269]
private def rIL_projectionUG98_31_31_14_0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256]
private theorem cMF_projectionUG98_31_31_14_0 : cFastB 31 31 14 129 31 31 = 270 := by decide +kernel
private theorem root_projectionUG98_31_31_14_0 : Nat.sqrt 270 = 16 := by decide +kernel
private theorem cm_projectionUG98_31_31_14_0 : buildCMid 31 31 14 129 (nmin (98 + 1) 31) 0 = cML_projectionUG98_31_31_14_0 := by decide +kernel
private theorem rl_projectionUG98_31_31_14_0 : buildRInf 0 270 200 1 = rIL_projectionUG98_31_31_14_0 := by decide +kernel
private theorem projectionUG98_31_31_14_0_0 : pluckerChunk 98 31 31 14 129 0 16 cML_projectionUG98_31_31_14_0 rIL_projectionUG98_31_31_14_0 270 26 134 0 0 = (150199, 427475) := by decide +kernel
private theorem projectionUG98_31_31_14_0_1 : pluckerChunk 98 31 31 14 129 0 16 cML_projectionUG98_31_31_14_0 rIL_projectionUG98_31_31_14_0 270 26 108 150199 427475 = (660830, 4740319) := by decide +kernel
private theorem projectionUG98_31_31_14_0_2 : pluckerChunk 98 31 31 14 129 0 16 cML_projectionUG98_31_31_14_0 rIL_projectionUG98_31_31_14_0 270 26 82 660830 4740319 = (1039069, 15506957) := by decide +kernel
private theorem projectionUG98_31_31_14_0_3 : pluckerChunk 98 31 31 14 129 0 16 cML_projectionUG98_31_31_14_0 rIL_projectionUG98_31_31_14_0 270 26 56 1039069 15506957 = (1235129, 25958867) := by decide +kernel
private theorem projectionUG98_31_31_14_0_4 : pluckerChunk 98 31 31 14 129 0 16 cML_projectionUG98_31_31_14_0 rIL_projectionUG98_31_31_14_0 270 26 30 1235129 25958867 = (1273193, 28809185) := by decide +kernel
private theorem projectionUG98_31_31_14_0_5 : pluckerChunk 98 31 31 14 129 0 16 cML_projectionUG98_31_31_14_0 rIL_projectionUG98_31_31_14_0 270 26 4 1273193 28809185 = (1273193, 28809185) := by decide +kernel
private theorem projectionUG98_31_31_14_0_6 : pluckerChunk 98 31 31 14 129 0 16 cML_projectionUG98_31_31_14_0 rIL_projectionUG98_31_31_14_0 270 4 0 1273193 28809185 = (1273193, 28809185) := by decide +kernel
theorem projectionUG98_31_31_14_0 : pluckerUGFast 98 31 31 14 129 0 = (1273193, 28809185) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG98_31_31_14_0 root_projectionUG98_31_31_14_0 cm_projectionUG98_31_31_14_0 rl_projectionUG98_31_31_14_0
  rw [show 31 + 129 = 26 + 134 by decide, pluckerChunk_add, Nat.zero_add, projectionUG98_31_31_14_0_0]
  rw [show 134 = 26 + 108 by decide, pluckerChunk_add, Nat.zero_add, projectionUG98_31_31_14_0_1]
  rw [show 108 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, projectionUG98_31_31_14_0_2]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, projectionUG98_31_31_14_0_3]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, projectionUG98_31_31_14_0_4]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, projectionUG98_31_31_14_0_5]
  exact projectionUG98_31_31_14_0_6
private def cML_projectionUG98_31_31_14_7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 179, 192, 204, 215, 225, 234, 242, 249, 255, 260, 264, 267, 269]
private def rIL_projectionUG98_31_31_14_7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258]
private theorem cMF_projectionUG98_31_31_14_7 : cFastB 31 31 14 129 31 31 = 270 := by decide +kernel
private theorem root_projectionUG98_31_31_14_7 : Nat.sqrt 270 = 16 := by decide +kernel
private theorem cm_projectionUG98_31_31_14_7 : buildCMid 31 31 14 129 (nmin (98 + 1) 31) 0 = cML_projectionUG98_31_31_14_7 := by decide +kernel
private theorem rl_projectionUG98_31_31_14_7 : buildRInf 7 270 200 1 = rIL_projectionUG98_31_31_14_7 := by decide +kernel
private theorem projectionUG98_31_31_14_7_0 : pluckerChunk 98 31 31 14 129 7 16 cML_projectionUG98_31_31_14_7 rIL_projectionUG98_31_31_14_7 270 26 134 0 0 = (138096, 1360092) := by decide +kernel
private theorem projectionUG98_31_31_14_7_1 : pluckerChunk 98 31 31 14 129 7 16 cML_projectionUG98_31_31_14_7 rIL_projectionUG98_31_31_14_7 270 26 108 138096 1360092 = (580082, 9402194) := by decide +kernel
private theorem projectionUG98_31_31_14_7_2 : pluckerChunk 98 31 31 14 129 7 16 cML_projectionUG98_31_31_14_7 rIL_projectionUG98_31_31_14_7 270 26 82 580082 9402194 = (861038, 21271753) := by decide +kernel
private theorem projectionUG98_31_31_14_7_3 : pluckerChunk 98 31 31 14 129 7 16 cML_projectionUG98_31_31_14_7 rIL_projectionUG98_31_31_14_7 270 26 56 861038 21271753 = (961224, 27901843) := by decide +kernel
private theorem projectionUG98_31_31_14_7_4 : pluckerChunk 98 31 31 14 129 7 16 cML_projectionUG98_31_31_14_7 rIL_projectionUG98_31_31_14_7 270 26 30 961224 27901843 = (963844, 28130134) := by decide +kernel
private theorem projectionUG98_31_31_14_7_5 : pluckerChunk 98 31 31 14 129 7 16 cML_projectionUG98_31_31_14_7 rIL_projectionUG98_31_31_14_7 270 26 4 963844 28130134 = (963844, 28130134) := by decide +kernel
private theorem projectionUG98_31_31_14_7_6 : pluckerChunk 98 31 31 14 129 7 16 cML_projectionUG98_31_31_14_7 rIL_projectionUG98_31_31_14_7 270 4 0 963844 28130134 = (963844, 28130134) := by decide +kernel
theorem projectionUG98_31_31_14_7 : pluckerUGFast 98 31 31 14 129 7 = (963844, 28130134) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG98_31_31_14_7 root_projectionUG98_31_31_14_7 cm_projectionUG98_31_31_14_7 rl_projectionUG98_31_31_14_7
  rw [show 31 + 129 = 26 + 134 by decide, pluckerChunk_add, Nat.zero_add, projectionUG98_31_31_14_7_0]
  rw [show 134 = 26 + 108 by decide, pluckerChunk_add, Nat.zero_add, projectionUG98_31_31_14_7_1]
  rw [show 108 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, projectionUG98_31_31_14_7_2]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, projectionUG98_31_31_14_7_3]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, projectionUG98_31_31_14_7_4]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, projectionUG98_31_31_14_7_5]
  exact projectionUG98_31_31_14_7_6
private def cML_projectionUG98_31_31_14_15 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 179, 192, 204, 215, 225, 234, 242, 249, 255, 260, 264, 267, 269]
private def rIL_projectionUG98_31_31_14_15 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265]
private theorem cMF_projectionUG98_31_31_14_15 : cFastB 31 31 14 129 31 31 = 270 := by decide +kernel
private theorem root_projectionUG98_31_31_14_15 : Nat.sqrt 270 = 16 := by decide +kernel
private theorem cm_projectionUG98_31_31_14_15 : buildCMid 31 31 14 129 (nmin (98 + 1) 31) 0 = cML_projectionUG98_31_31_14_15 := by decide +kernel
private theorem rl_projectionUG98_31_31_14_15 : buildRInf 15 270 200 1 = rIL_projectionUG98_31_31_14_15 := by decide +kernel
private theorem projectionUG98_31_31_14_15_0 : pluckerChunk 98 31 31 14 129 15 16 cML_projectionUG98_31_31_14_15 rIL_projectionUG98_31_31_14_15 270 26 134 0 0 = (124264, 2218460) := by decide +kernel
private theorem projectionUG98_31_31_14_15_1 : pluckerChunk 98 31 31 14 129 15 16 cML_projectionUG98_31_31_14_15 rIL_projectionUG98_31_31_14_15 270 26 108 124264 2218460 = (505827, 12502211) := by decide +kernel
private theorem projectionUG98_31_31_14_15_2 : pluckerChunk 98 31 31 14 129 15 16 cML_projectionUG98_31_31_14_15 rIL_projectionUG98_31_31_14_15 270 26 82 505827 12502211 = (721107, 23568786) := by decide +kernel
private theorem projectionUG98_31_31_14_15_3 : pluckerChunk 98 31 31 14 129 15 16 cML_projectionUG98_31_31_14_15 rIL_projectionUG98_31_31_14_15 270 26 56 721107 23568786 = (765967, 26874095) := by decide +kernel
private theorem projectionUG98_31_31_14_15_4 : pluckerChunk 98 31 31 14 129 15 16 cML_projectionUG98_31_31_14_15 rIL_projectionUG98_31_31_14_15 270 26 30 765967 26874095 = (765967, 26874095) := by decide +kernel
private theorem projectionUG98_31_31_14_15_5 : pluckerChunk 98 31 31 14 129 15 16 cML_projectionUG98_31_31_14_15 rIL_projectionUG98_31_31_14_15 270 26 4 765967 26874095 = (765967, 26874095) := by decide +kernel
private theorem projectionUG98_31_31_14_15_6 : pluckerChunk 98 31 31 14 129 15 16 cML_projectionUG98_31_31_14_15 rIL_projectionUG98_31_31_14_15 270 4 0 765967 26874095 = (765967, 26874095) := by decide +kernel
theorem projectionUG98_31_31_14_15 : pluckerUGFast 98 31 31 14 129 15 = (765967, 26874095) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG98_31_31_14_15 root_projectionUG98_31_31_14_15 cm_projectionUG98_31_31_14_15 rl_projectionUG98_31_31_14_15
  rw [show 31 + 129 = 26 + 134 by decide, pluckerChunk_add, Nat.zero_add, projectionUG98_31_31_14_15_0]
  rw [show 134 = 26 + 108 by decide, pluckerChunk_add, Nat.zero_add, projectionUG98_31_31_14_15_1]
  rw [show 108 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, projectionUG98_31_31_14_15_2]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, projectionUG98_31_31_14_15_3]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, projectionUG98_31_31_14_15_4]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, projectionUG98_31_31_14_15_5]
  exact projectionUG98_31_31_14_15_6
theorem projectionStats99_29_29_10 : triStatsFast 99 29 29 10 = (18810, 1062710, 338470) := by decide +kernel

private theorem projectionRank72_99_29_29_10_0 : triRankChunk 72 29 29 10 70 30 0 = 220879 := by decide +kernel
private theorem projectionRank72_99_29_29_10_1 : triRankChunk 72 29 29 10 30 0 220879 = 396989 := by decide +kernel
theorem projectionRank72_99_29_29_10 : triRankFastB 72 99 29 29 10 = 396989 := by
  apply triRankFastB_of_chunk
  rw [show 99 + 1 = 70 + 30 by decide, triRankChunk_add, Nat.zero_add, projectionRank72_99_29_29_10_0]
  exact projectionRank72_99_29_29_10_1
private def cML_projectionUG99_29_29_10_2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 143, 154, 165, 175, 184, 192, 199, 205, 210, 214, 217, 219]
private def rIL_projectionUG99_29_29_10_2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216]
private theorem cMF_projectionUG99_29_29_10_2 : cFastB 29 29 10 128 29 29 = 220 := by decide +kernel
private theorem root_projectionUG99_29_29_10_2 : Nat.sqrt 220 = 14 := by decide +kernel
private theorem cm_projectionUG99_29_29_10_2 : buildCMid 29 29 10 128 (nmin (99 + 1) 29) 0 = cML_projectionUG99_29_29_10_2 := by decide +kernel
private theorem rl_projectionUG99_29_29_10_2 : buildRInf 2 220 200 1 = rIL_projectionUG99_29_29_10_2 := by decide +kernel
private theorem projectionUG99_29_29_10_2_0 : pluckerChunk 99 29 29 10 128 2 14 cML_projectionUG99_29_29_10_2 rIL_projectionUG99_29_29_10_2 220 26 131 0 0 = (147327, 719355) := by decide +kernel
private theorem projectionUG99_29_29_10_2_1 : pluckerChunk 99 29 29 10 128 2 14 cML_projectionUG99_29_29_10_2 rIL_projectionUG99_29_29_10_2 220 26 105 147327 719355 = (554595, 6093533) := by decide +kernel
private theorem projectionUG99_29_29_10_2_2 : pluckerChunk 99 29 29 10 128 2 14 cML_projectionUG99_29_29_10_2 rIL_projectionUG99_29_29_10_2 220 26 79 554595 6093533 = (828297, 16080237) := by decide +kernel
private theorem projectionUG99_29_29_10_2_3 : pluckerChunk 99 29 29 10 128 2 14 cML_projectionUG99_29_29_10_2 rIL_projectionUG99_29_29_10_2 220 26 53 828297 16080237 = (953414, 23727434) := by decide +kernel
private theorem projectionUG99_29_29_10_2_4 : pluckerChunk 99 29 29 10 128 2 14 cML_projectionUG99_29_29_10_2 rIL_projectionUG99_29_29_10_2 220 26 27 953414 23727434 = (966473, 24795518) := by decide +kernel
private theorem projectionUG99_29_29_10_2_5 : pluckerChunk 99 29 29 10 128 2 14 cML_projectionUG99_29_29_10_2 rIL_projectionUG99_29_29_10_2 220 26 1 966473 24795518 = (966473, 24795518) := by decide +kernel
private theorem projectionUG99_29_29_10_2_6 : pluckerChunk 99 29 29 10 128 2 14 cML_projectionUG99_29_29_10_2 rIL_projectionUG99_29_29_10_2 220 1 0 966473 24795518 = (966473, 24795518) := by decide +kernel
theorem projectionUG99_29_29_10_2 : pluckerUGFast 99 29 29 10 128 2 = (966473, 24795518) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG99_29_29_10_2 root_projectionUG99_29_29_10_2 cm_projectionUG99_29_29_10_2 rl_projectionUG99_29_29_10_2
  rw [show 29 + 128 = 26 + 131 by decide, pluckerChunk_add, Nat.zero_add, projectionUG99_29_29_10_2_0]
  rw [show 131 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, projectionUG99_29_29_10_2_1]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, projectionUG99_29_29_10_2_2]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, projectionUG99_29_29_10_2_3]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, projectionUG99_29_29_10_2_4]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, projectionUG99_29_29_10_2_5]
  exact projectionUG99_29_29_10_2_6
private def cML_projectionUG99_29_29_10_10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 143, 154, 165, 175, 184, 192, 199, 205, 210, 214, 217, 219]
private def rIL_projectionUG99_29_29_10_10 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215]
private theorem cMF_projectionUG99_29_29_10_10 : cFastB 29 29 10 128 29 29 = 220 := by decide +kernel
private theorem root_projectionUG99_29_29_10_10 : Nat.sqrt 220 = 14 := by decide +kernel
private theorem cm_projectionUG99_29_29_10_10 : buildCMid 29 29 10 128 (nmin (99 + 1) 29) 0 = cML_projectionUG99_29_29_10_10 := by decide +kernel
private theorem rl_projectionUG99_29_29_10_10 : buildRInf 10 220 200 1 = rIL_projectionUG99_29_29_10_10 := by decide +kernel
private theorem projectionUG99_29_29_10_10_0 : pluckerChunk 99 29 29 10 128 10 14 cML_projectionUG99_29_29_10_10 rIL_projectionUG99_29_29_10_10 220 26 131 0 0 = (133587, 1722363) := by decide +kernel
private theorem projectionUG99_29_29_10_10_1 : pluckerChunk 99 29 29 10 128 10 14 cML_projectionUG99_29_29_10_10 rIL_projectionUG99_29_29_10_10 220 26 105 133587 1722363 = (480932, 9893381) := by decide +kernel
private theorem projectionUG99_29_29_10_10_2 : pluckerChunk 99 29 29 10 128 10 14 cML_projectionUG99_29_29_10_10 rIL_projectionUG99_29_29_10_10 220 26 79 480932 9893381 = (685032, 19808741) := by decide +kernel
private theorem projectionUG99_29_29_10_10_3 : pluckerChunk 99 29 29 10 128 10 14 cML_projectionUG99_29_29_10_10 rIL_projectionUG99_29_29_10_10 220 26 53 685032 19808741 = (743561, 24014037) := by decide +kernel
private theorem projectionUG99_29_29_10_10_4 : pluckerChunk 99 29 29 10 128 10 14 cML_projectionUG99_29_29_10_10 rIL_projectionUG99_29_29_10_10 220 26 27 743561 24014037 = (743667, 24024100) := by decide +kernel
private theorem projectionUG99_29_29_10_10_5 : pluckerChunk 99 29 29 10 128 10 14 cML_projectionUG99_29_29_10_10 rIL_projectionUG99_29_29_10_10 220 26 1 743667 24024100 = (743667, 24024100) := by decide +kernel
private theorem projectionUG99_29_29_10_10_6 : pluckerChunk 99 29 29 10 128 10 14 cML_projectionUG99_29_29_10_10 rIL_projectionUG99_29_29_10_10 220 1 0 743667 24024100 = (743667, 24024100) := by decide +kernel
theorem projectionUG99_29_29_10_10 : pluckerUGFast 99 29 29 10 128 10 = (743667, 24024100) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG99_29_29_10_10 root_projectionUG99_29_29_10_10 cm_projectionUG99_29_29_10_10 rl_projectionUG99_29_29_10_10
  rw [show 29 + 128 = 26 + 131 by decide, pluckerChunk_add, Nat.zero_add, projectionUG99_29_29_10_10_0]
  rw [show 131 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, projectionUG99_29_29_10_10_1]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, projectionUG99_29_29_10_10_2]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, projectionUG99_29_29_10_10_3]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, projectionUG99_29_29_10_10_4]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, projectionUG99_29_29_10_10_5]
  exact projectionUG99_29_29_10_10_6
theorem projectionStats100_29_29_10 : triStatsFast 100 29 29 10 = (19030, 1084710, 342540) := by decide +kernel

private theorem projectionRank73_100_29_29_10_0 : triRankChunk 73 29 29 10 70 31 0 = 220879 := by decide +kernel
private theorem projectionRank73_100_29_29_10_1 : triRankChunk 73 29 29 10 31 0 220879 = 409859 := by decide +kernel
theorem projectionRank73_100_29_29_10 : triRankFastB 73 100 29 29 10 = 409859 := by
  apply triRankFastB_of_chunk
  rw [show 100 + 1 = 70 + 31 by decide, triRankChunk_add, Nat.zero_add, projectionRank73_100_29_29_10_0]
  exact projectionRank73_100_29_29_10_1
private def cML_projectionUG100_29_29_10_2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 143, 154, 165, 175, 184, 192, 199, 205, 210, 214, 217, 219]
private def rIL_projectionUG100_29_29_10_2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216]
private theorem cMF_projectionUG100_29_29_10_2 : cFastB 29 29 10 129 29 29 = 220 := by decide +kernel
private theorem root_projectionUG100_29_29_10_2 : Nat.sqrt 220 = 14 := by decide +kernel
private theorem cm_projectionUG100_29_29_10_2 : buildCMid 29 29 10 129 (nmin (100 + 1) 29) 0 = cML_projectionUG100_29_29_10_2 := by decide +kernel
private theorem rl_projectionUG100_29_29_10_2 : buildRInf 2 220 200 1 = rIL_projectionUG100_29_29_10_2 := by decide +kernel
private theorem projectionUG100_29_29_10_2_0 : pluckerChunk 100 29 29 10 129 2 14 cML_projectionUG100_29_29_10_2 rIL_projectionUG100_29_29_10_2 220 26 132 0 0 = (149043, 727678) := by decide +kernel
private theorem projectionUG100_29_29_10_2_1 : pluckerChunk 100 29 29 10 129 2 14 cML_projectionUG100_29_29_10_2 rIL_projectionUG100_29_29_10_2 220 26 106 149043 727678 = (561965, 6178588) := by decide +kernel
private theorem projectionUG100_29_29_10_2_2 : pluckerChunk 100 29 29 10 129 2 14 cML_projectionUG100_29_29_10_2 rIL_projectionUG100_29_29_10_2 220 26 80 561965 6178588 = (841387, 16380650) := by decide +kernel
private theorem projectionUG100_29_29_10_2_3 : pluckerChunk 100 29 29 10 129 2 14 cML_projectionUG100_29_29_10_2 rIL_projectionUG100_29_29_10_2 220 26 54 841387 16380650 = (972165, 24387452) := by decide +kernel
private theorem projectionUG100_29_29_10_2_4 : pluckerChunk 100 29 29 10 129 2 14 cML_projectionUG100_29_29_10_2 rIL_projectionUG100_29_29_10_2 220 26 28 972165 24387452 = (987340, 25632038) := by decide +kernel
private theorem projectionUG100_29_29_10_2_5 : pluckerChunk 100 29 29 10 129 2 14 cML_projectionUG100_29_29_10_2 rIL_projectionUG100_29_29_10_2 220 26 2 987340 25632038 = (987340, 25632038) := by decide +kernel
private theorem projectionUG100_29_29_10_2_6 : pluckerChunk 100 29 29 10 129 2 14 cML_projectionUG100_29_29_10_2 rIL_projectionUG100_29_29_10_2 220 2 0 987340 25632038 = (987340, 25632038) := by decide +kernel
theorem projectionUG100_29_29_10_2 : pluckerUGFast 100 29 29 10 129 2 = (987340, 25632038) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG100_29_29_10_2 root_projectionUG100_29_29_10_2 cm_projectionUG100_29_29_10_2 rl_projectionUG100_29_29_10_2
  rw [show 29 + 129 = 26 + 132 by decide, pluckerChunk_add, Nat.zero_add, projectionUG100_29_29_10_2_0]
  rw [show 132 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, projectionUG100_29_29_10_2_1]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, projectionUG100_29_29_10_2_2]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, projectionUG100_29_29_10_2_3]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, projectionUG100_29_29_10_2_4]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, projectionUG100_29_29_10_2_5]
  exact projectionUG100_29_29_10_2_6
private def cML_projectionUG100_29_29_10_3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 143, 154, 165, 175, 184, 192, 199, 205, 210, 214, 217, 219]
private def rIL_projectionUG100_29_29_10_3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207]
private theorem cMF_projectionUG100_29_29_10_3 : cFastB 29 29 10 129 29 29 = 220 := by decide +kernel
private theorem root_projectionUG100_29_29_10_3 : Nat.sqrt 220 = 14 := by decide +kernel
private theorem cm_projectionUG100_29_29_10_3 : buildCMid 29 29 10 129 (nmin (100 + 1) 29) 0 = cML_projectionUG100_29_29_10_3 := by decide +kernel
private theorem rl_projectionUG100_29_29_10_3 : buildRInf 3 220 200 1 = rIL_projectionUG100_29_29_10_3 := by decide +kernel
private theorem projectionUG100_29_29_10_3_0 : pluckerChunk 100 29 29 10 129 3 14 cML_projectionUG100_29_29_10_3 rIL_projectionUG100_29_29_10_3 220 26 132 0 0 = (147317, 867499) := by decide +kernel
private theorem projectionUG100_29_29_10_3_1 : pluckerChunk 100 29 29 10 129 3 14 cML_projectionUG100_29_29_10_3 rIL_projectionUG100_29_29_10_3 220 26 106 147317 867499 = (551284, 6816557) := by decide +kernel
private theorem projectionUG100_29_29_10_3_2 : pluckerChunk 100 29 29 10 129 3 14 cML_projectionUG100_29_29_10_3 rIL_projectionUG100_29_29_10_3 220 26 80 551284 6816557 = (818928, 17138817) := by decide +kernel
private theorem projectionUG100_29_29_10_3_3 : pluckerChunk 100 29 29 10 129 3 14 cML_projectionUG100_29_29_10_3 rIL_projectionUG100_29_29_10_3 220 26 54 818928 17138817 = (937997, 24658768) := by decide +kernel
private theorem projectionUG100_29_29_10_3_4 : pluckerChunk 100 29 29 10 129 3 14 cML_projectionUG100_29_29_10_3 rIL_projectionUG100_29_29_10_3 220 26 28 937997 24658768 = (948621, 25548859) := by decide +kernel
private theorem projectionUG100_29_29_10_3_5 : pluckerChunk 100 29 29 10 129 3 14 cML_projectionUG100_29_29_10_3 rIL_projectionUG100_29_29_10_3 220 26 2 948621 25548859 = (948621, 25548859) := by decide +kernel
private theorem projectionUG100_29_29_10_3_6 : pluckerChunk 100 29 29 10 129 3 14 cML_projectionUG100_29_29_10_3 rIL_projectionUG100_29_29_10_3 220 2 0 948621 25548859 = (948621, 25548859) := by decide +kernel
theorem projectionUG100_29_29_10_3 : pluckerUGFast 100 29 29 10 129 3 = (948621, 25548859) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG100_29_29_10_3 root_projectionUG100_29_29_10_3 cm_projectionUG100_29_29_10_3 rl_projectionUG100_29_29_10_3
  rw [show 29 + 129 = 26 + 132 by decide, pluckerChunk_add, Nat.zero_add, projectionUG100_29_29_10_3_0]
  rw [show 132 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, projectionUG100_29_29_10_3_1]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, projectionUG100_29_29_10_3_2]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, projectionUG100_29_29_10_3_3]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, projectionUG100_29_29_10_3_4]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, projectionUG100_29_29_10_3_5]
  exact projectionUG100_29_29_10_3_6
private def cML_projectionUG100_29_29_10_6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 143, 154, 165, 175, 184, 192, 199, 205, 210, 214, 217, 219]
private def rIL_projectionUG100_29_29_10_6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209]
private theorem cMF_projectionUG100_29_29_10_6 : cFastB 29 29 10 129 29 29 = 220 := by decide +kernel
private theorem root_projectionUG100_29_29_10_6 : Nat.sqrt 220 = 14 := by decide +kernel
private theorem cm_projectionUG100_29_29_10_6 : buildCMid 29 29 10 129 (nmin (100 + 1) 29) 0 = cML_projectionUG100_29_29_10_6 := by decide +kernel
private theorem rl_projectionUG100_29_29_10_6 : buildRInf 6 220 200 1 = rIL_projectionUG100_29_29_10_6 := by decide +kernel
private theorem projectionUG100_29_29_10_6_0 : pluckerChunk 100 29 29 10 129 6 14 cML_projectionUG100_29_29_10_6 rIL_projectionUG100_29_29_10_6 220 26 132 0 0 = (142167, 1264010) := by decide +kernel
private theorem projectionUG100_29_29_10_6_1 : pluckerChunk 100 29 29 10 129 6 14 cML_projectionUG100_29_29_10_6 rIL_projectionUG100_29_29_10_6 220 26 106 142167 1264010 = (522168, 8423456) := by decide +kernel
private theorem projectionUG100_29_29_10_6_2 : pluckerChunk 100 29 29 10 129 6 14 cML_projectionUG100_29_29_10_6 rIL_projectionUG100_29_29_10_6 220 26 80 522168 8423456 = (761108, 18836196) := by decide +kernel
private theorem projectionUG100_29_29_10_6_3 : pluckerChunk 100 29 29 10 129 6 14 cML_projectionUG100_29_29_10_6 rIL_projectionUG100_29_29_10_6 220 26 54 761108 18836196 = (851948, 24991893) := by decide +kernel
private theorem projectionUG100_29_29_10_6_4 : pluckerChunk 100 29 29 10 129 6 14 cML_projectionUG100_29_29_10_6 rIL_projectionUG100_29_29_10_6 220 26 28 851948 24991893 = (855063, 25267896) := by decide +kernel
private theorem projectionUG100_29_29_10_6_5 : pluckerChunk 100 29 29 10 129 6 14 cML_projectionUG100_29_29_10_6 rIL_projectionUG100_29_29_10_6 220 26 2 855063 25267896 = (855063, 25267896) := by decide +kernel
private theorem projectionUG100_29_29_10_6_6 : pluckerChunk 100 29 29 10 129 6 14 cML_projectionUG100_29_29_10_6 rIL_projectionUG100_29_29_10_6 220 2 0 855063 25267896 = (855063, 25267896) := by decide +kernel
theorem projectionUG100_29_29_10_6 : pluckerUGFast 100 29 29 10 129 6 = (855063, 25267896) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG100_29_29_10_6 root_projectionUG100_29_29_10_6 cm_projectionUG100_29_29_10_6 rl_projectionUG100_29_29_10_6
  rw [show 29 + 129 = 26 + 132 by decide, pluckerChunk_add, Nat.zero_add, projectionUG100_29_29_10_6_0]
  rw [show 132 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, projectionUG100_29_29_10_6_1]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, projectionUG100_29_29_10_6_2]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, projectionUG100_29_29_10_6_3]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, projectionUG100_29_29_10_6_4]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, projectionUG100_29_29_10_6_5]
  exact projectionUG100_29_29_10_6_6
private def cML_projectionUG100_29_29_10_8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 143, 154, 165, 175, 184, 192, 199, 205, 210, 214, 217, 219]
private def rIL_projectionUG100_29_29_10_8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216]
private theorem cMF_projectionUG100_29_29_10_8 : cFastB 29 29 10 129 29 29 = 220 := by decide +kernel
private theorem root_projectionUG100_29_29_10_8 : Nat.sqrt 220 = 14 := by decide +kernel
private theorem cm_projectionUG100_29_29_10_8 : buildCMid 29 29 10 129 (nmin (100 + 1) 29) 0 = cML_projectionUG100_29_29_10_8 := by decide +kernel
private theorem rl_projectionUG100_29_29_10_8 : buildRInf 8 220 200 1 = rIL_projectionUG100_29_29_10_8 := by decide +kernel
private theorem projectionUG100_29_29_10_8_0 : pluckerChunk 100 29 29 10 129 8 14 cML_projectionUG100_29_29_10_8 rIL_projectionUG100_29_29_10_8 220 26 132 0 0 = (138735, 1511082) := by decide +kernel
private theorem projectionUG100_29_29_10_8_1 : pluckerChunk 100 29 29 10 129 8 14 cML_projectionUG100_29_29_10_8 rIL_projectionUG100_29_29_10_8 220 26 106 138735 1511082 = (504669, 9298295) := by decide +kernel
private theorem projectionUG100_29_29_10_8_2 : pluckerChunk 100 29 29 10 129 8 14 cML_projectionUG100_29_29_10_8 rIL_projectionUG100_29_29_10_8 220 26 80 504669 9298295 = (728139, 19637455) := by decide +kernel
private theorem projectionUG100_29_29_10_8_3 : pluckerChunk 100 29 29 10 129 8 14 cML_projectionUG100_29_29_10_8 rIL_projectionUG100_29_29_10_8 220 26 54 728139 19637455 = (804180, 24969930) := by decide +kernel
private theorem projectionUG100_29_29_10_8_4 : pluckerChunk 100 29 29 10 129 8 14 cML_projectionUG100_29_29_10_8 rIL_projectionUG100_29_29_10_8 220 26 28 804180 24969930 = (805254, 25068331) := by decide +kernel
private theorem projectionUG100_29_29_10_8_5 : pluckerChunk 100 29 29 10 129 8 14 cML_projectionUG100_29_29_10_8 rIL_projectionUG100_29_29_10_8 220 26 2 805254 25068331 = (805254, 25068331) := by decide +kernel
private theorem projectionUG100_29_29_10_8_6 : pluckerChunk 100 29 29 10 129 8 14 cML_projectionUG100_29_29_10_8 rIL_projectionUG100_29_29_10_8 220 2 0 805254 25068331 = (805254, 25068331) := by decide +kernel
theorem projectionUG100_29_29_10_8 : pluckerUGFast 100 29 29 10 129 8 = (805254, 25068331) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG100_29_29_10_8 root_projectionUG100_29_29_10_8 cm_projectionUG100_29_29_10_8 rl_projectionUG100_29_29_10_8
  rw [show 29 + 129 = 26 + 132 by decide, pluckerChunk_add, Nat.zero_add, projectionUG100_29_29_10_8_0]
  rw [show 132 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, projectionUG100_29_29_10_8_1]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, projectionUG100_29_29_10_8_2]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, projectionUG100_29_29_10_8_3]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, projectionUG100_29_29_10_8_4]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, projectionUG100_29_29_10_8_5]
  exact projectionUG100_29_29_10_8_6
private def cML_projectionUG100_29_29_10_9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 143, 154, 165, 175, 184, 192, 199, 205, 210, 214, 217, 219]
private def rIL_projectionUG100_29_29_10_9 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207]
private theorem cMF_projectionUG100_29_29_10_9 : cFastB 29 29 10 129 29 29 = 220 := by decide +kernel
private theorem root_projectionUG100_29_29_10_9 : Nat.sqrt 220 = 14 := by decide +kernel
private theorem cm_projectionUG100_29_29_10_9 : buildCMid 29 29 10 129 (nmin (100 + 1) 29) 0 = cML_projectionUG100_29_29_10_9 := by decide +kernel
private theorem rl_projectionUG100_29_29_10_9 : buildRInf 9 220 200 1 = rIL_projectionUG100_29_29_10_9 := by decide +kernel
private theorem projectionUG100_29_29_10_9_0 : pluckerChunk 100 29 29 10 129 9 14 cML_projectionUG100_29_29_10_9 rIL_projectionUG100_29_29_10_9 220 26 132 0 0 = (137019, 1629470) := by decide +kernel
private theorem projectionUG100_29_29_10_9_1 : pluckerChunk 100 29 29 10 129 9 14 cML_projectionUG100_29_29_10_9 rIL_projectionUG100_29_29_10_9 220 26 106 137019 1629470 = (496375, 9688243) := by decide +kernel
private theorem projectionUG100_29_29_10_9_2 : pluckerChunk 100 29 29 10 129 9 14 cML_projectionUG100_29_29_10_9 rIL_projectionUG100_29_29_10_9 220 26 80 496375 9688243 = (712851, 19964847) := by decide +kernel
private theorem projectionUG100_29_29_10_9_3 : pluckerChunk 100 29 29 10 129 9 14 cML_projectionUG100_29_29_10_9 rIL_projectionUG100_29_29_10_9 220 26 54 712851 19964847 = (782387, 24911898) := by decide +kernel
private theorem projectionUG100_29_29_10_9_4 : pluckerChunk 100 29 29 10 129 9 14 cML_projectionUG100_29_29_10_9 rIL_projectionUG100_29_29_10_9 220 26 28 782387 24911898 = (782938, 24963207) := by decide +kernel
private theorem projectionUG100_29_29_10_9_5 : pluckerChunk 100 29 29 10 129 9 14 cML_projectionUG100_29_29_10_9 rIL_projectionUG100_29_29_10_9 220 26 2 782938 24963207 = (782938, 24963207) := by decide +kernel
private theorem projectionUG100_29_29_10_9_6 : pluckerChunk 100 29 29 10 129 9 14 cML_projectionUG100_29_29_10_9 rIL_projectionUG100_29_29_10_9 220 2 0 782938 24963207 = (782938, 24963207) := by decide +kernel
theorem projectionUG100_29_29_10_9 : pluckerUGFast 100 29 29 10 129 9 = (782938, 24963207) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG100_29_29_10_9 root_projectionUG100_29_29_10_9 cm_projectionUG100_29_29_10_9 rl_projectionUG100_29_29_10_9
  rw [show 29 + 129 = 26 + 132 by decide, pluckerChunk_add, Nat.zero_add, projectionUG100_29_29_10_9_0]
  rw [show 132 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, projectionUG100_29_29_10_9_1]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, projectionUG100_29_29_10_9_2]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, projectionUG100_29_29_10_9_3]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, projectionUG100_29_29_10_9_4]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, projectionUG100_29_29_10_9_5]
  exact projectionUG100_29_29_10_9_6
private def cML_projectionUG100_29_29_10_10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 143, 154, 165, 175, 184, 192, 199, 205, 210, 214, 217, 219]
private def rIL_projectionUG100_29_29_10_10 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215]
private theorem cMF_projectionUG100_29_29_10_10 : cFastB 29 29 10 129 29 29 = 220 := by decide +kernel
private theorem root_projectionUG100_29_29_10_10 : Nat.sqrt 220 = 14 := by decide +kernel
private theorem cm_projectionUG100_29_29_10_10 : buildCMid 29 29 10 129 (nmin (100 + 1) 29) 0 = cML_projectionUG100_29_29_10_10 := by decide +kernel
private theorem rl_projectionUG100_29_29_10_10 : buildRInf 10 220 200 1 = rIL_projectionUG100_29_29_10_10 := by decide +kernel
private theorem projectionUG100_29_29_10_10_0 : pluckerChunk 100 29 29 10 129 10 14 cML_projectionUG100_29_29_10_10 rIL_projectionUG100_29_29_10_10 220 26 132 0 0 = (135303, 1744426) := by decide +kernel
private theorem projectionUG100_29_29_10_10_1 : pluckerChunk 100 29 29 10 129 10 14 cML_projectionUG100_29_29_10_10 rIL_projectionUG100_29_29_10_10 220 26 106 135303 1744426 = (488302, 10052099) := by decide +kernel
private theorem projectionUG100_29_29_10_10_2 : pluckerChunk 100 29 29 10 129 10 14 cML_projectionUG100_29_29_10_10 rIL_projectionUG100_29_29_10_10 220 26 80 488302 10052099 = (698122, 20252419) := by decide +kernel
private theorem projectionUG100_29_29_10_10_3 : pluckerChunk 100 29 29 10 129 10 14 cML_projectionUG100_29_29_10_10 rIL_projectionUG100_29_29_10_10 220 26 54 698122 20252419 = (761618, 24829369) := by decide +kernel
private theorem projectionUG100_29_29_10_10_4 : pluckerChunk 100 29 29 10 129 10 14 cML_projectionUG100_29_29_10_10 rIL_projectionUG100_29_29_10_10 220 26 28 761618 24829369 = (761857, 24851998) := by decide +kernel
private theorem projectionUG100_29_29_10_10_5 : pluckerChunk 100 29 29 10 129 10 14 cML_projectionUG100_29_29_10_10 rIL_projectionUG100_29_29_10_10 220 26 2 761857 24851998 = (761857, 24851998) := by decide +kernel
private theorem projectionUG100_29_29_10_10_6 : pluckerChunk 100 29 29 10 129 10 14 cML_projectionUG100_29_29_10_10 rIL_projectionUG100_29_29_10_10 220 2 0 761857 24851998 = (761857, 24851998) := by decide +kernel
theorem projectionUG100_29_29_10_10 : pluckerUGFast 100 29 29 10 129 10 = (761857, 24851998) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG100_29_29_10_10 root_projectionUG100_29_29_10_10 cm_projectionUG100_29_29_10_10 rl_projectionUG100_29_29_10_10
  rw [show 29 + 129 = 26 + 132 by decide, pluckerChunk_add, Nat.zero_add, projectionUG100_29_29_10_10_0]
  rw [show 132 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, projectionUG100_29_29_10_10_1]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, projectionUG100_29_29_10_10_2]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, projectionUG100_29_29_10_10_3]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, projectionUG100_29_29_10_10_4]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, projectionUG100_29_29_10_10_5]
  exact projectionUG100_29_29_10_10_6
private def cML_projectionUG100_29_29_10_12 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 143, 154, 165, 175, 184, 192, 199, 205, 210, 214, 217, 219]
private def rIL_projectionUG100_29_29_10_12 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207]
private theorem cMF_projectionUG100_29_29_10_12 : cFastB 29 29 10 129 29 29 = 220 := by decide +kernel
private theorem root_projectionUG100_29_29_10_12 : Nat.sqrt 220 = 14 := by decide +kernel
private theorem cm_projectionUG100_29_29_10_12 : buildCMid 29 29 10 129 (nmin (100 + 1) 29) 0 = cML_projectionUG100_29_29_10_12 := by decide +kernel
private theorem rl_projectionUG100_29_29_10_12 : buildRInf 12 220 200 1 = rIL_projectionUG100_29_29_10_12 := by decide +kernel
private theorem projectionUG100_29_29_10_12_0 : pluckerChunk 100 29 29 10 129 12 14 cML_projectionUG100_29_29_10_12 rIL_projectionUG100_29_29_10_12 220 26 132 0 0 = (131871, 1964042) := by decide +kernel
private theorem projectionUG100_29_29_10_12_1 : pluckerChunk 100 29 29 10 129 12 14 cML_projectionUG100_29_29_10_12 rIL_projectionUG100_29_29_10_12 220 26 106 131871 1964042 = (472739, 10708876) := by decide +kernel
private theorem projectionUG100_29_29_10_12_2 : pluckerChunk 100 29 29 10 129 12 14 cML_projectionUG100_29_29_10_12 rIL_projectionUG100_29_29_10_12 220 26 80 472739 10708876 = (670053, 20721944) := by decide +kernel
private theorem projectionUG100_29_29_10_12_3 : pluckerChunk 100 29 29 10 129 12 14 cML_projectionUG100_29_29_10_12 rIL_projectionUG100_29_29_10_12 220 26 54 670053 20721944 = (722738, 24608519) := by decide +kernel
private theorem projectionUG100_29_29_10_12_4 : pluckerChunk 100 29 29 10 129 12 14 cML_projectionUG100_29_29_10_12 rIL_projectionUG100_29_29_10_12 220 26 28 722738 24608519 = (722751, 24609795) := by decide +kernel
private theorem projectionUG100_29_29_10_12_5 : pluckerChunk 100 29 29 10 129 12 14 cML_projectionUG100_29_29_10_12 rIL_projectionUG100_29_29_10_12 220 26 2 722751 24609795 = (722751, 24609795) := by decide +kernel
private theorem projectionUG100_29_29_10_12_6 : pluckerChunk 100 29 29 10 129 12 14 cML_projectionUG100_29_29_10_12 rIL_projectionUG100_29_29_10_12 220 2 0 722751 24609795 = (722751, 24609795) := by decide +kernel
theorem projectionUG100_29_29_10_12 : pluckerUGFast 100 29 29 10 129 12 = (722751, 24609795) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG100_29_29_10_12 root_projectionUG100_29_29_10_12 cm_projectionUG100_29_29_10_12 rl_projectionUG100_29_29_10_12
  rw [show 29 + 129 = 26 + 132 by decide, pluckerChunk_add, Nat.zero_add, projectionUG100_29_29_10_12_0]
  rw [show 132 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, projectionUG100_29_29_10_12_1]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, projectionUG100_29_29_10_12_2]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, projectionUG100_29_29_10_12_3]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, projectionUG100_29_29_10_12_4]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, projectionUG100_29_29_10_12_5]
  exact projectionUG100_29_29_10_12_6
private def cML_projectionUG100_29_29_10_14 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 143, 154, 165, 175, 184, 192, 199, 205, 210, 214, 217, 219]
private def rIL_projectionUG100_29_29_10_14 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214]
private theorem cMF_projectionUG100_29_29_10_14 : cFastB 29 29 10 129 29 29 = 220 := by decide +kernel
private theorem root_projectionUG100_29_29_10_14 : Nat.sqrt 220 = 14 := by decide +kernel
private theorem cm_projectionUG100_29_29_10_14 : buildCMid 29 29 10 129 (nmin (100 + 1) 29) 0 = cML_projectionUG100_29_29_10_14 := by decide +kernel
private theorem rl_projectionUG100_29_29_10_14 : buildRInf 14 220 200 1 = rIL_projectionUG100_29_29_10_14 := by decide +kernel
private theorem projectionUG100_29_29_10_14_0 : pluckerChunk 100 29 29 10 129 14 14 cML_projectionUG100_29_29_10_14 rIL_projectionUG100_29_29_10_14 220 26 132 0 0 = (128439, 2169930) := by decide +kernel
private theorem projectionUG100_29_29_10_14_1 : pluckerChunk 100 29 29 10 129 14 14 cML_projectionUG100_29_29_10_14 rIL_projectionUG100_29_29_10_14 220 26 106 128439 2169930 = (457661, 11286544) := by decide +kernel
private theorem projectionUG100_29_29_10_14_2 : pluckerChunk 100 29 29 10 129 14 14 cML_projectionUG100_29_29_10_14 rIL_projectionUG100_29_29_10_14 220 26 80 457661 11286544 = (643119, 21069408) := by decide +kernel
private theorem projectionUG100_29_29_10_14_3 : pluckerChunk 100 29 29 10 129 14 14 cML_projectionUG100_29_29_10_14 rIL_projectionUG100_29_29_10_14 220 26 54 643119 21069408 = (686413, 24330185) := by decide +kernel
private theorem projectionUG100_29_29_10_14_4 : pluckerChunk 100 29 29 10 129 14 14 cML_projectionUG100_29_29_10_14 rIL_projectionUG100_29_29_10_14 220 26 28 686413 24330185 = (686413, 24330185) := by decide +kernel
private theorem projectionUG100_29_29_10_14_5 : pluckerChunk 100 29 29 10 129 14 14 cML_projectionUG100_29_29_10_14 rIL_projectionUG100_29_29_10_14 220 26 2 686413 24330185 = (686413, 24330185) := by decide +kernel
private theorem projectionUG100_29_29_10_14_6 : pluckerChunk 100 29 29 10 129 14 14 cML_projectionUG100_29_29_10_14 rIL_projectionUG100_29_29_10_14 220 2 0 686413 24330185 = (686413, 24330185) := by decide +kernel
theorem projectionUG100_29_29_10_14 : pluckerUGFast 100 29 29 10 129 14 = (686413, 24330185) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG100_29_29_10_14 root_projectionUG100_29_29_10_14 cm_projectionUG100_29_29_10_14 rl_projectionUG100_29_29_10_14
  rw [show 29 + 129 = 26 + 132 by decide, pluckerChunk_add, Nat.zero_add, projectionUG100_29_29_10_14_0]
  rw [show 132 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, projectionUG100_29_29_10_14_1]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, projectionUG100_29_29_10_14_2]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, projectionUG100_29_29_10_14_3]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, projectionUG100_29_29_10_14_4]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, projectionUG100_29_29_10_14_5]
  exact projectionUG100_29_29_10_14_6

end Koala7000.MiddleBanks
