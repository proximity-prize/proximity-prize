import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part14
import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks
open Koala7000.MiddleBanks

theorem projectionStats92_26_26_9 : triStatsFast 92 26 26 9 = (14400, 752835, 232470) := by decide +kernel

private theorem projectionRank67_92_26_26_9_0 : triRankChunk 67 26 26 9 70 23 0 = 192570 := by decide +kernel
private theorem projectionRank67_92_26_26_9_1 : triRankChunk 67 26 26 9 23 0 192570 = 285270 := by decide +kernel
theorem projectionRank67_92_26_26_9 : triRankFastB 67 92 26 26 9 = 285270 := by
  apply triRankFastB_of_chunk
  rw [show 92 + 1 = 70 + 23 by decide, triRankChunk_add, Nat.zero_add, projectionRank67_92_26_26_9_0]
  exact projectionRank67_92_26_26_9_1
private def cML_projectionUG92_26_26_9_2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 125, 135, 144, 152, 159, 165, 170, 174, 177, 179]
private def rIL_projectionUG92_26_26_9_2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173]
private theorem cMF_projectionUG92_26_26_9_2 : cFastB 26 26 9 118 26 26 = 180 := by decide +kernel
private theorem root_projectionUG92_26_26_9_2 : Nat.sqrt 180 = 13 := by decide +kernel
private theorem cm_projectionUG92_26_26_9_2 : buildCMid 26 26 9 118 (nmin (92 + 1) 26) 0 = cML_projectionUG92_26_26_9_2 := by decide +kernel
private theorem rl_projectionUG92_26_26_9_2 : buildRInf 2 180 200 1 = rIL_projectionUG92_26_26_9_2 := by decide +kernel
private theorem projectionUG92_26_26_9_2_0 : pluckerChunk 92 26 26 9 118 2 13 cML_projectionUG92_26_26_9_2 rIL_projectionUG92_26_26_9_2 180 26 118 0 0 = (133610, 660554) := by decide +kernel
private theorem projectionUG92_26_26_9_2_1 : pluckerChunk 92 26 26 9 118 2 13 cML_projectionUG92_26_26_9_2 rIL_projectionUG92_26_26_9_2 180 26 92 133610 660554 = (434071, 5225761) := by decide +kernel
private theorem projectionUG92_26_26_9_2_2 : pluckerChunk 92 26 26 9 118 2 13 cML_projectionUG92_26_26_9_2 rIL_projectionUG92_26_26_9_2 180 26 66 434071 5225761 = (616877, 12449939) := by decide +kernel
private theorem projectionUG92_26_26_9_2_3 : pluckerChunk 92 26 26 9 118 2 13 cML_projectionUG92_26_26_9_2 rIL_projectionUG92_26_26_9_2 180 26 40 616877 12449939 = (679689, 16412467) := by decide +kernel
private theorem projectionUG92_26_26_9_2_4 : pluckerChunk 92 26 26 9 118 2 13 cML_projectionUG92_26_26_9_2 rIL_projectionUG92_26_26_9_2 180 26 14 679689 16412467 = (680987, 16520490) := by decide +kernel
private theorem projectionUG92_26_26_9_2_5 : pluckerChunk 92 26 26 9 118 2 13 cML_projectionUG92_26_26_9_2 rIL_projectionUG92_26_26_9_2 180 14 0 680987 16520490 = (680987, 16520490) := by decide +kernel
theorem projectionUG92_26_26_9_2 : pluckerUGFast 92 26 26 9 118 2 = (680987, 16520490) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG92_26_26_9_2 root_projectionUG92_26_26_9_2 cm_projectionUG92_26_26_9_2 rl_projectionUG92_26_26_9_2
  rw [show 26 + 118 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, projectionUG92_26_26_9_2_0]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, projectionUG92_26_26_9_2_1]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, projectionUG92_26_26_9_2_2]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, projectionUG92_26_26_9_2_3]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, projectionUG92_26_26_9_2_4]
  exact projectionUG92_26_26_9_2_5
private def cML_projectionUG92_26_26_9_3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 125, 135, 144, 152, 159, 165, 170, 174, 177, 179]
private def rIL_projectionUG92_26_26_9_3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178]
private theorem cMF_projectionUG92_26_26_9_3 : cFastB 26 26 9 118 26 26 = 180 := by decide +kernel
private theorem root_projectionUG92_26_26_9_3 : Nat.sqrt 180 = 13 := by decide +kernel
private theorem cm_projectionUG92_26_26_9_3 : buildCMid 26 26 9 118 (nmin (92 + 1) 26) 0 = cML_projectionUG92_26_26_9_3 := by decide +kernel
private theorem rl_projectionUG92_26_26_9_3 : buildRInf 3 180 200 1 = rIL_projectionUG92_26_26_9_3 := by decide +kernel
private theorem projectionUG92_26_26_9_3_0 : pluckerChunk 92 26 26 9 118 3 13 cML_projectionUG92_26_26_9_3 rIL_projectionUG92_26_26_9_3 180 26 118 0 0 = (131898, 785396) := by decide +kernel
private theorem projectionUG92_26_26_9_3_1 : pluckerChunk 92 26 26 9 118 3 13 cML_projectionUG92_26_26_9_3 rIL_projectionUG92_26_26_9_3 180 26 92 131898 785396 = (424454, 5706117) := by decide +kernel
private theorem projectionUG92_26_26_9_3_2 : pluckerChunk 92 26 26 9 118 3 13 cML_projectionUG92_26_26_9_3 rIL_projectionUG92_26_26_9_3 180 26 66 424454 5706117 = (597952, 12903697) := by decide +kernel
private theorem projectionUG92_26_26_9_3_3 : pluckerChunk 92 26 26 9 118 3 13 cML_projectionUG92_26_26_9_3 rIL_projectionUG92_26_26_9_3 180 26 40 597952 12903697 = (652219, 16417399) := by decide +kernel
private theorem projectionUG92_26_26_9_3_4 : pluckerChunk 92 26 26 9 118 3 13 cML_projectionUG92_26_26_9_3 rIL_projectionUG92_26_26_9_3 180 26 14 652219 16417399 = (652727, 16460773) := by decide +kernel
private theorem projectionUG92_26_26_9_3_5 : pluckerChunk 92 26 26 9 118 3 13 cML_projectionUG92_26_26_9_3 rIL_projectionUG92_26_26_9_3 180 14 0 652727 16460773 = (652727, 16460773) := by decide +kernel
theorem projectionUG92_26_26_9_3 : pluckerUGFast 92 26 26 9 118 3 = (652727, 16460773) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG92_26_26_9_3 root_projectionUG92_26_26_9_3 cm_projectionUG92_26_26_9_3 rl_projectionUG92_26_26_9_3
  rw [show 26 + 118 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, projectionUG92_26_26_9_3_0]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, projectionUG92_26_26_9_3_1]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, projectionUG92_26_26_9_3_2]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, projectionUG92_26_26_9_3_3]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, projectionUG92_26_26_9_3_4]
  exact projectionUG92_26_26_9_3_5
private def cML_projectionUG92_26_26_9_4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 125, 135, 144, 152, 159, 165, 170, 174, 177, 179]
private def rIL_projectionUG92_26_26_9_4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166]
private theorem cMF_projectionUG92_26_26_9_4 : cFastB 26 26 9 118 26 26 = 180 := by decide +kernel
private theorem root_projectionUG92_26_26_9_4 : Nat.sqrt 180 = 13 := by decide +kernel
private theorem cm_projectionUG92_26_26_9_4 : buildCMid 26 26 9 118 (nmin (92 + 1) 26) 0 = cML_projectionUG92_26_26_9_4 := by decide +kernel
private theorem rl_projectionUG92_26_26_9_4 : buildRInf 4 180 200 1 = rIL_projectionUG92_26_26_9_4 := by decide +kernel
private theorem projectionUG92_26_26_9_4_0 : pluckerChunk 92 26 26 9 118 4 13 cML_projectionUG92_26_26_9_4 rIL_projectionUG92_26_26_9_4 180 26 118 0 0 = (130200, 905780) := by decide +kernel
private theorem projectionUG92_26_26_9_4_1 : pluckerChunk 92 26 26 9 118 4 13 cML_projectionUG92_26_26_9_4 rIL_projectionUG92_26_26_9_4 180 26 92 130200 905780 = (415452, 6134799) := by decide +kernel
private theorem projectionUG92_26_26_9_4_2 : pluckerChunk 92 26 26 9 118 4 13 cML_projectionUG92_26_26_9_4 rIL_projectionUG92_26_26_9_4 180 26 66 415452 6134799 = (580682, 13278169) := by decide +kernel
private theorem projectionUG92_26_26_9_4_3 : pluckerChunk 92 26 26 9 118 4 13 cML_projectionUG92_26_26_9_4 rIL_projectionUG92_26_26_9_4 180 26 40 580682 13278169 = (627613, 16384122) := by decide +kernel
private theorem projectionUG92_26_26_9_4_4 : pluckerChunk 92 26 26 9 118 4 13 cML_projectionUG92_26_26_9_4 rIL_projectionUG92_26_26_9_4 180 26 14 627613 16384122 = (627752, 16396301) := by decide +kernel
private theorem projectionUG92_26_26_9_4_5 : pluckerChunk 92 26 26 9 118 4 13 cML_projectionUG92_26_26_9_4 rIL_projectionUG92_26_26_9_4 180 14 0 627752 16396301 = (627752, 16396301) := by decide +kernel
theorem projectionUG92_26_26_9_4 : pluckerUGFast 92 26 26 9 118 4 = (627752, 16396301) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG92_26_26_9_4 root_projectionUG92_26_26_9_4 cm_projectionUG92_26_26_9_4 rl_projectionUG92_26_26_9_4
  rw [show 26 + 118 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, projectionUG92_26_26_9_4_0]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, projectionUG92_26_26_9_4_1]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, projectionUG92_26_26_9_4_2]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, projectionUG92_26_26_9_4_3]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, projectionUG92_26_26_9_4_4]
  exact projectionUG92_26_26_9_4_5
private def cML_projectionUG92_26_26_9_6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 125, 135, 144, 152, 159, 165, 170, 174, 177, 179]
private def rIL_projectionUG92_26_26_9_6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177]
private theorem cMF_projectionUG92_26_26_9_6 : cFastB 26 26 9 118 26 26 = 180 := by decide +kernel
private theorem root_projectionUG92_26_26_9_6 : Nat.sqrt 180 = 13 := by decide +kernel
private theorem cm_projectionUG92_26_26_9_6 : buildCMid 26 26 9 118 (nmin (92 + 1) 26) 0 = cML_projectionUG92_26_26_9_6 := by decide +kernel
private theorem rl_projectionUG92_26_26_9_6 : buildRInf 6 180 200 1 = rIL_projectionUG92_26_26_9_6 := by decide +kernel
private theorem projectionUG92_26_26_9_6_0 : pluckerChunk 92 26 26 9 118 6 13 cML_projectionUG92_26_26_9_6 rIL_projectionUG92_26_26_9_6 180 26 118 0 0 = (126810, 1135940) := by decide +kernel
private theorem projectionUG92_26_26_9_6_1 : pluckerChunk 92 26 26 9 118 6 13 cML_projectionUG92_26_26_9_6 rIL_projectionUG92_26_26_9_6 180 26 92 126810 1135940 = (398979, 6867895) := by decide +kernel
private theorem projectionUG92_26_26_9_6_2 : pluckerChunk 92 26 26 9 118 6 13 cML_projectionUG92_26_26_9_6 rIL_projectionUG92_26_26_9_6 180 26 66 398979 6867895 = (550091, 13849077) := by decide +kernel
private theorem projectionUG92_26_26_9_6_3 : pluckerChunk 92 26 26 9 118 6 13 cML_projectionUG92_26_26_9_6 rIL_projectionUG92_26_26_9_6 180 26 40 550091 13849077 = (585369, 16265664) := by decide +kernel
private theorem projectionUG92_26_26_9_6_4 : pluckerChunk 92 26 26 9 118 6 13 cML_projectionUG92_26_26_9_6 rIL_projectionUG92_26_26_9_6 180 26 14 585369 16265664 = (585369, 16265664) := by decide +kernel
private theorem projectionUG92_26_26_9_6_5 : pluckerChunk 92 26 26 9 118 6 13 cML_projectionUG92_26_26_9_6 rIL_projectionUG92_26_26_9_6 180 14 0 585369 16265664 = (585369, 16265664) := by decide +kernel
theorem projectionUG92_26_26_9_6 : pluckerUGFast 92 26 26 9 118 6 = (585369, 16265664) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG92_26_26_9_6 root_projectionUG92_26_26_9_6 cm_projectionUG92_26_26_9_6 rl_projectionUG92_26_26_9_6
  rw [show 26 + 118 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, projectionUG92_26_26_9_6_0]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, projectionUG92_26_26_9_6_1]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, projectionUG92_26_26_9_6_2]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, projectionUG92_26_26_9_6_3]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, projectionUG92_26_26_9_6_4]
  exact projectionUG92_26_26_9_6_5
private def cML_projectionUG92_26_26_9_8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 125, 135, 144, 152, 159, 165, 170, 174, 177, 179]
private def rIL_projectionUG92_26_26_9_8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164]
private theorem cMF_projectionUG92_26_26_9_8 : cFastB 26 26 9 118 26 26 = 180 := by decide +kernel
private theorem root_projectionUG92_26_26_9_8 : Nat.sqrt 180 = 13 := by decide +kernel
private theorem cm_projectionUG92_26_26_9_8 : buildCMid 26 26 9 118 (nmin (92 + 1) 26) 0 = cML_projectionUG92_26_26_9_8 := by decide +kernel
private theorem rl_projectionUG92_26_26_9_8 : buildRInf 8 180 200 1 = rIL_projectionUG92_26_26_9_8 := by decide +kernel
private theorem projectionUG92_26_26_9_8_0 : pluckerChunk 92 26 26 9 118 8 13 cML_projectionUG92_26_26_9_8 rIL_projectionUG92_26_26_9_8 180 26 118 0 0 = (123420, 1352540) := by decide +kernel
private theorem projectionUG92_26_26_9_8_1 : pluckerChunk 92 26 26 9 118 8 13 cML_projectionUG92_26_26_9_8 rIL_projectionUG92_26_26_9_8 180 26 92 123420 1352540 = (384017, 7474301) := by decide +kernel
private theorem projectionUG92_26_26_9_8_2 : pluckerChunk 92 26 26 9 118 8 13 cML_projectionUG92_26_26_9_8 rIL_projectionUG92_26_26_9_8 180 26 66 384017 7474301 = (523117, 14247951) := by decide +kernel
private theorem projectionUG92_26_26_9_8_3 : pluckerChunk 92 26 26 9 118 8 13 cML_projectionUG92_26_26_9_8 rIL_projectionUG92_26_26_9_8 180 26 40 523117 14247951 = (549747, 16124268) := by decide +kernel
private theorem projectionUG92_26_26_9_8_4 : pluckerChunk 92 26 26 9 118 8 13 cML_projectionUG92_26_26_9_8 rIL_projectionUG92_26_26_9_8 180 26 14 549747 16124268 = (549747, 16124268) := by decide +kernel
private theorem projectionUG92_26_26_9_8_5 : pluckerChunk 92 26 26 9 118 8 13 cML_projectionUG92_26_26_9_8 rIL_projectionUG92_26_26_9_8 180 14 0 549747 16124268 = (549747, 16124268) := by decide +kernel
theorem projectionUG92_26_26_9_8 : pluckerUGFast 92 26 26 9 118 8 = (549747, 16124268) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG92_26_26_9_8 root_projectionUG92_26_26_9_8 cm_projectionUG92_26_26_9_8 rl_projectionUG92_26_26_9_8
  rw [show 26 + 118 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, projectionUG92_26_26_9_8_0]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, projectionUG92_26_26_9_8_1]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, projectionUG92_26_26_9_8_2]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, projectionUG92_26_26_9_8_3]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, projectionUG92_26_26_9_8_4]
  exact projectionUG92_26_26_9_8_5
private def cML_projectionUG92_26_26_9_9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 125, 135, 144, 152, 159, 165, 170, 174, 177, 179]
private def rIL_projectionUG92_26_26_9_9 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171]
private theorem cMF_projectionUG92_26_26_9_9 : cFastB 26 26 9 118 26 26 = 180 := by decide +kernel
private theorem root_projectionUG92_26_26_9_9 : Nat.sqrt 180 = 13 := by decide +kernel
private theorem cm_projectionUG92_26_26_9_9 : buildCMid 26 26 9 118 (nmin (92 + 1) 26) 0 = cML_projectionUG92_26_26_9_9 := by decide +kernel
private theorem rl_projectionUG92_26_26_9_9 : buildRInf 9 180 200 1 = rIL_projectionUG92_26_26_9_9 := by decide +kernel
private theorem projectionUG92_26_26_9_9_0 : pluckerChunk 92 26 26 9 118 9 13 cML_projectionUG92_26_26_9_9 rIL_projectionUG92_26_26_9_9 180 26 118 0 0 = (121725, 1455755) := by decide +kernel
private theorem projectionUG92_26_26_9_9_1 : pluckerChunk 92 26 26 9 118 9 13 cML_projectionUG92_26_26_9_9 rIL_projectionUG92_26_26_9_9 180 26 92 121725 1455755 = (376998, 7738980) := by decide +kernel
private theorem projectionUG92_26_26_9_9_2 : pluckerChunk 92 26 26 9 118 9 13 cML_projectionUG92_26_26_9_9 rIL_projectionUG92_26_26_9_9 180 26 66 376998 7738980 = (510690, 14397918) := by decide +kernel
private theorem projectionUG92_26_26_9_9_3 : pluckerChunk 92 26 26 9 118 9 13 cML_projectionUG92_26_26_9_9 rIL_projectionUG92_26_26_9_9 180 26 40 510690 14397918 = (533868, 16051702) := by decide +kernel
private theorem projectionUG92_26_26_9_9_4 : pluckerChunk 92 26 26 9 118 9 13 cML_projectionUG92_26_26_9_9 rIL_projectionUG92_26_26_9_9 180 26 14 533868 16051702 = (533868, 16051702) := by decide +kernel
private theorem projectionUG92_26_26_9_9_5 : pluckerChunk 92 26 26 9 118 9 13 cML_projectionUG92_26_26_9_9 rIL_projectionUG92_26_26_9_9 180 14 0 533868 16051702 = (533868, 16051702) := by decide +kernel
theorem projectionUG92_26_26_9_9 : pluckerUGFast 92 26 26 9 118 9 = (533868, 16051702) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG92_26_26_9_9 root_projectionUG92_26_26_9_9 cm_projectionUG92_26_26_9_9 rl_projectionUG92_26_26_9_9
  rw [show 26 + 118 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, projectionUG92_26_26_9_9_0]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, projectionUG92_26_26_9_9_1]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, projectionUG92_26_26_9_9_2]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, projectionUG92_26_26_9_9_3]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, projectionUG92_26_26_9_9_4]
  exact projectionUG92_26_26_9_9_5
private def cML_projectionUG92_26_26_9_10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 125, 135, 144, 152, 159, 165, 170, 174, 177, 179]
private def rIL_projectionUG92_26_26_9_10 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177]
private theorem cMF_projectionUG92_26_26_9_10 : cFastB 26 26 9 118 26 26 = 180 := by decide +kernel
private theorem root_projectionUG92_26_26_9_10 : Nat.sqrt 180 = 13 := by decide +kernel
private theorem cm_projectionUG92_26_26_9_10 : buildCMid 26 26 9 118 (nmin (92 + 1) 26) 0 = cML_projectionUG92_26_26_9_10 := by decide +kernel
private theorem rl_projectionUG92_26_26_9_10 : buildRInf 10 180 200 1 = rIL_projectionUG92_26_26_9_10 := by decide +kernel
private theorem projectionUG92_26_26_9_10_0 : pluckerChunk 92 26 26 9 118 10 13 cML_projectionUG92_26_26_9_10 rIL_projectionUG92_26_26_9_10 180 26 118 0 0 = (120030, 1555580) := by decide +kernel
private theorem projectionUG92_26_26_9_10_1 : pluckerChunk 92 26 26 9 118 10 13 cML_projectionUG92_26_26_9_10 rIL_projectionUG92_26_26_9_10 180 26 92 120030 1555580 = (370133, 7984113) := by decide +kernel
private theorem projectionUG92_26_26_9_10_2 : pluckerChunk 92 26 26 9 118 10 13 cML_projectionUG92_26_26_9_10 rIL_projectionUG92_26_26_9_10 180 26 66 370133 7984113 = (498599, 14519837) := by decide +kernel
private theorem projectionUG92_26_26_9_10_3 : pluckerChunk 92 26 26 9 118 10 13 cML_projectionUG92_26_26_9_10 rIL_projectionUG92_26_26_9_10 180 26 40 498599 14519837 = (518680, 15970117) := by decide +kernel
private theorem projectionUG92_26_26_9_10_4 : pluckerChunk 92 26 26 9 118 10 13 cML_projectionUG92_26_26_9_10 rIL_projectionUG92_26_26_9_10 180 26 14 518680 15970117 = (518680, 15970117) := by decide +kernel
private theorem projectionUG92_26_26_9_10_5 : pluckerChunk 92 26 26 9 118 10 13 cML_projectionUG92_26_26_9_10 rIL_projectionUG92_26_26_9_10 180 14 0 518680 15970117 = (518680, 15970117) := by decide +kernel
theorem projectionUG92_26_26_9_10 : pluckerUGFast 92 26 26 9 118 10 = (518680, 15970117) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG92_26_26_9_10 root_projectionUG92_26_26_9_10 cm_projectionUG92_26_26_9_10 rl_projectionUG92_26_26_9_10
  rw [show 26 + 118 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, projectionUG92_26_26_9_10_0]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, projectionUG92_26_26_9_10_1]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, projectionUG92_26_26_9_10_2]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, projectionUG92_26_26_9_10_3]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, projectionUG92_26_26_9_10_4]
  exact projectionUG92_26_26_9_10_5
private def cML_projectionUG92_26_26_9_11 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 125, 135, 144, 152, 159, 165, 170, 174, 177, 179]
private def rIL_projectionUG92_26_26_9_11 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163]
private theorem cMF_projectionUG92_26_26_9_11 : cFastB 26 26 9 118 26 26 = 180 := by decide +kernel
private theorem root_projectionUG92_26_26_9_11 : Nat.sqrt 180 = 13 := by decide +kernel
private theorem cm_projectionUG92_26_26_9_11 : buildCMid 26 26 9 118 (nmin (92 + 1) 26) 0 = cML_projectionUG92_26_26_9_11 := by decide +kernel
private theorem rl_projectionUG92_26_26_9_11 : buildRInf 11 180 200 1 = rIL_projectionUG92_26_26_9_11 := by decide +kernel
private theorem projectionUG92_26_26_9_11_0 : pluckerChunk 92 26 26 9 118 11 13 cML_projectionUG92_26_26_9_11 rIL_projectionUG92_26_26_9_11 180 26 118 0 0 = (118335, 1652015) := by decide +kernel
private theorem projectionUG92_26_26_9_11_1 : pluckerChunk 92 26 26 9 118 11 13 cML_projectionUG92_26_26_9_11 rIL_projectionUG92_26_26_9_11 180 26 92 118335 1652015 = (363452, 8209637) := by decide +kernel
private theorem projectionUG92_26_26_9_11_2 : pluckerChunk 92 26 26 9 118 11 13 cML_projectionUG92_26_26_9_11 rIL_projectionUG92_26_26_9_11 180 26 66 363452 8209637 = (486900, 14615257) := by decide +kernel
private theorem projectionUG92_26_26_9_11_3 : pluckerChunk 92 26 26 9 118 11 13 cML_projectionUG92_26_26_9_11 rIL_projectionUG92_26_26_9_11 180 26 40 486900 14615257 = (504243, 15882417) := by decide +kernel
private theorem projectionUG92_26_26_9_11_4 : pluckerChunk 92 26 26 9 118 11 13 cML_projectionUG92_26_26_9_11 rIL_projectionUG92_26_26_9_11 180 26 14 504243 15882417 = (504243, 15882417) := by decide +kernel
private theorem projectionUG92_26_26_9_11_5 : pluckerChunk 92 26 26 9 118 11 13 cML_projectionUG92_26_26_9_11 rIL_projectionUG92_26_26_9_11 180 14 0 504243 15882417 = (504243, 15882417) := by decide +kernel
theorem projectionUG92_26_26_9_11 : pluckerUGFast 92 26 26 9 118 11 = (504243, 15882417) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG92_26_26_9_11 root_projectionUG92_26_26_9_11 cm_projectionUG92_26_26_9_11 rl_projectionUG92_26_26_9_11
  rw [show 26 + 118 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, projectionUG92_26_26_9_11_0]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, projectionUG92_26_26_9_11_1]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, projectionUG92_26_26_9_11_2]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, projectionUG92_26_26_9_11_3]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, projectionUG92_26_26_9_11_4]
  exact projectionUG92_26_26_9_11_5
theorem projectionStats92_28_28_11 : triStatsFast 92 28 28 11 = (17064, 900198, 301766) := by decide +kernel

private theorem projectionRank67_92_28_28_11_0 : triRankChunk 67 28 28 11 70 23 0 = 232539 := by decide +kernel
private theorem projectionRank67_92_28_28_11_1 : triRankChunk 67 28 28 11 23 0 232539 = 333494 := by decide +kernel
theorem projectionRank67_92_28_28_11 : triRankFastB 67 92 28 28 11 = 333494 := by
  apply triRankFastB_of_chunk
  rw [show 92 + 1 = 70 + 23 by decide, triRankChunk_add, Nat.zero_add, projectionRank67_92_28_28_11_0]
  exact projectionRank67_92_28_28_11_1
private def cML_projectionUG92_28_28_11_0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 161, 171, 180, 188, 195, 201, 206, 210, 213, 215]
private def rIL_projectionUG92_28_28_11_0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210]
private theorem cMF_projectionUG92_28_28_11_0 : cFastB 28 28 11 120 28 28 = 216 := by decide +kernel
private theorem root_projectionUG92_28_28_11_0 : Nat.sqrt 216 = 14 := by decide +kernel
private theorem cm_projectionUG92_28_28_11_0 : buildCMid 28 28 11 120 (nmin (92 + 1) 28) 0 = cML_projectionUG92_28_28_11_0 := by decide +kernel
private theorem rl_projectionUG92_28_28_11_0 : buildRInf 0 216 200 1 = rIL_projectionUG92_28_28_11_0 := by decide +kernel
private theorem projectionUG92_28_28_11_0_0 : pluckerChunk 92 28 28 11 120 0 14 cML_projectionUG92_28_28_11_0 rIL_projectionUG92_28_28_11_0 216 26 122 0 0 = (139583, 398267) := by decide +kernel
private theorem projectionUG92_28_28_11_0_1 : pluckerChunk 92 28 28 11 120 0 14 cML_projectionUG92_28_28_11_0 rIL_projectionUG92_28_28_11_0 216 26 96 139583 398267 = (523009, 4241072) := by decide +kernel
private theorem projectionUG92_28_28_11_0_2 : pluckerChunk 92 28 28 11 120 0 14 cML_projectionUG92_28_28_11_0 rIL_projectionUG92_28_28_11_0 216 26 70 523009 4241072 = (779176, 12452035) := by decide +kernel
private theorem projectionUG92_28_28_11_0_3 : pluckerChunk 92 28 28 11 120 0 14 cML_projectionUG92_28_28_11_0 rIL_projectionUG92_28_28_11_0 216 26 44 779176 12452035 = (889919, 18693653) := by decide +kernel
private theorem projectionUG92_28_28_11_0_4 : pluckerChunk 92 28 28 11 120 0 14 cML_projectionUG92_28_28_11_0 rIL_projectionUG92_28_28_11_0 216 26 18 889919 18693653 = (899219, 19404780) := by decide +kernel
private theorem projectionUG92_28_28_11_0_5 : pluckerChunk 92 28 28 11 120 0 14 cML_projectionUG92_28_28_11_0 rIL_projectionUG92_28_28_11_0 216 18 0 899219 19404780 = (899219, 19404780) := by decide +kernel
theorem projectionUG92_28_28_11_0 : pluckerUGFast 92 28 28 11 120 0 = (899219, 19404780) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG92_28_28_11_0 root_projectionUG92_28_28_11_0 cm_projectionUG92_28_28_11_0 rl_projectionUG92_28_28_11_0
  rw [show 28 + 120 = 26 + 122 by decide, pluckerChunk_add, Nat.zero_add, projectionUG92_28_28_11_0_0]
  rw [show 122 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, projectionUG92_28_28_11_0_1]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, projectionUG92_28_28_11_0_2]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, projectionUG92_28_28_11_0_3]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, projectionUG92_28_28_11_0_4]
  exact projectionUG92_28_28_11_0_5
private def cML_projectionUG92_28_28_11_13 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 161, 171, 180, 188, 195, 201, 206, 210, 213, 215]
private def rIL_projectionUG92_28_28_11_13 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211]
private theorem cMF_projectionUG92_28_28_11_13 : cFastB 28 28 11 120 28 28 = 216 := by decide +kernel
private theorem root_projectionUG92_28_28_11_13 : Nat.sqrt 216 = 14 := by decide +kernel
private theorem cm_projectionUG92_28_28_11_13 : buildCMid 28 28 11 120 (nmin (92 + 1) 28) 0 = cML_projectionUG92_28_28_11_13 := by decide +kernel
private theorem rl_projectionUG92_28_28_11_13 : buildRInf 13 216 200 1 = rIL_projectionUG92_28_28_11_13 := by decide +kernel
private theorem projectionUG92_28_28_11_13_0 : pluckerChunk 92 28 28 11 120 13 14 cML_projectionUG92_28_28_11_13 rIL_projectionUG92_28_28_11_13 216 26 122 0 0 = (117135, 1858435) := by decide +kernel
private theorem projectionUG92_28_28_11_13_1 : pluckerChunk 92 28 28 11 120 13 14 cML_projectionUG92_28_28_11_13 rIL_projectionUG92_28_28_11_13 216 26 96 117135 1858435 = (403002, 9569949) := by decide +kernel
private theorem projectionUG92_28_28_11_13_2 : pluckerChunk 92 28 28 11 120 13 14 cML_projectionUG92_28_28_11_13 rIL_projectionUG92_28_28_11_13 216 26 70 403002 9569949 = (545300, 16952440) := by decide +kernel
private theorem projectionUG92_28_28_11_13_3 : pluckerChunk 92 28 28 11 120 13 14 cML_projectionUG92_28_28_11_13 rIL_projectionUG92_28_28_11_13 216 26 44 545300 16952440 = (563493, 18281454) := by decide +kernel
private theorem projectionUG92_28_28_11_13_4 : pluckerChunk 92 28 28 11 120 13 14 cML_projectionUG92_28_28_11_13 rIL_projectionUG92_28_28_11_13 216 26 18 563493 18281454 = (563493, 18281454) := by decide +kernel
private theorem projectionUG92_28_28_11_13_5 : pluckerChunk 92 28 28 11 120 13 14 cML_projectionUG92_28_28_11_13 rIL_projectionUG92_28_28_11_13 216 18 0 563493 18281454 = (563493, 18281454) := by decide +kernel
theorem projectionUG92_28_28_11_13 : pluckerUGFast 92 28 28 11 120 13 = (563493, 18281454) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG92_28_28_11_13 root_projectionUG92_28_28_11_13 cm_projectionUG92_28_28_11_13 rl_projectionUG92_28_28_11_13
  rw [show 28 + 120 = 26 + 122 by decide, pluckerChunk_add, Nat.zero_add, projectionUG92_28_28_11_13_0]
  rw [show 122 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, projectionUG92_28_28_11_13_1]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, projectionUG92_28_28_11_13_2]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, projectionUG92_28_28_11_13_3]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, projectionUG92_28_28_11_13_4]
  exact projectionUG92_28_28_11_13_5
theorem projectionStats94_30_30_13 : triStatsFast 94 30 30 13 = (20160, 1093281, 386162) := by decide +kernel

private theorem projectionRank69_94_30_30_13_0 : triRankChunk 69 30 30 13 70 25 0 = 274715 := by decide +kernel
private theorem projectionRank69_94_30_30_13_1 : triRankChunk 69 30 30 13 25 0 274715 = 406399 := by decide +kernel
theorem projectionRank69_94_30_30_13 : triRankFastB 69 94 30 30 13 = 406399 := by
  apply triRankFastB_of_chunk
  rw [show 94 + 1 = 70 + 25 by decide, triRankChunk_add, Nat.zero_add, projectionRank69_94_30_30_13_0]
  exact projectionRank69_94_30_30_13_1
private def cML_projectionUG94_30_30_13_0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 174, 186, 197, 207, 216, 224, 231, 237, 242, 246, 249, 251]
private def rIL_projectionUG94_30_30_13_0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240]
private theorem cMF_projectionUG94_30_30_13_0 : cFastB 30 30 13 124 30 30 = 252 := by decide +kernel
private theorem root_projectionUG94_30_30_13_0 : Nat.sqrt 252 = 15 := by decide +kernel
private theorem cm_projectionUG94_30_30_13_0 : buildCMid 30 30 13 124 (nmin (94 + 1) 30) 0 = cML_projectionUG94_30_30_13_0 := by decide +kernel
private theorem rl_projectionUG94_30_30_13_0 : buildRInf 0 252 200 1 = rIL_projectionUG94_30_30_13_0 := by decide +kernel
private theorem projectionUG94_30_30_13_0_0 : pluckerChunk 94 30 30 13 124 0 15 cML_projectionUG94_30_30_13_0 rIL_projectionUG94_30_30_13_0 252 26 128 0 0 = (143283, 408015) := by decide +kernel
private theorem projectionUG94_30_30_13_0_1 : pluckerChunk 94 30 30 13 124 0 15 cML_projectionUG94_30_30_13_0 rIL_projectionUG94_30_30_13_0 252 26 102 143283 408015 = (598961, 4458475) := by decide +kernel
private theorem projectionUG94_30_30_13_0_2 : pluckerChunk 94 30 30 13 124 0 15 cML_projectionUG94_30_30_13_0 rIL_projectionUG94_30_30_13_0 252 26 76 598961 4458475 = (921075, 13984475) := by decide +kernel
private theorem projectionUG94_30_30_13_0_3 : pluckerChunk 94 30 30 13 124 0 15 cML_projectionUG94_30_30_13_0 rIL_projectionUG94_30_30_13_0 252 26 50 921075 13984475 = (1073262, 22224111) := by decide +kernel
private theorem projectionUG94_30_30_13_0_4 : pluckerChunk 94 30 30 13 124 0 15 cML_projectionUG94_30_30_13_0 rIL_projectionUG94_30_30_13_0 252 26 24 1073262 22224111 = (1093047, 23704220) := by decide +kernel
private theorem projectionUG94_30_30_13_0_5 : pluckerChunk 94 30 30 13 124 0 15 cML_projectionUG94_30_30_13_0 rIL_projectionUG94_30_30_13_0 252 24 0 1093047 23704220 = (1093047, 23704220) := by decide +kernel
theorem projectionUG94_30_30_13_0 : pluckerUGFast 94 30 30 13 124 0 = (1093047, 23704220) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG94_30_30_13_0 root_projectionUG94_30_30_13_0 cm_projectionUG94_30_30_13_0 rl_projectionUG94_30_30_13_0
  rw [show 30 + 124 = 26 + 128 by decide, pluckerChunk_add, Nat.zero_add, projectionUG94_30_30_13_0_0]
  rw [show 128 = 26 + 102 by decide, pluckerChunk_add, Nat.zero_add, projectionUG94_30_30_13_0_1]
  rw [show 102 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, projectionUG94_30_30_13_0_2]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, projectionUG94_30_30_13_0_3]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, projectionUG94_30_30_13_0_4]
  exact projectionUG94_30_30_13_0_5
private def cML_projectionUG94_30_30_13_4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 174, 186, 197, 207, 216, 224, 231, 237, 242, 246, 249, 251]
private def rIL_projectionUG94_30_30_13_4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242]
private theorem cMF_projectionUG94_30_30_13_4 : cFastB 30 30 13 124 30 30 = 252 := by decide +kernel
private theorem root_projectionUG94_30_30_13_4 : Nat.sqrt 252 = 15 := by decide +kernel
private theorem cm_projectionUG94_30_30_13_4 : buildCMid 30 30 13 124 (nmin (94 + 1) 30) 0 = cML_projectionUG94_30_30_13_4 := by decide +kernel
private theorem rl_projectionUG94_30_30_13_4 : buildRInf 4 252 200 1 = rIL_projectionUG94_30_30_13_4 := by decide +kernel
private theorem projectionUG94_30_30_13_4_0 : pluckerChunk 94 30 30 13 124 4 15 cML_projectionUG94_30_30_13_4 rIL_projectionUG94_30_30_13_4 252 26 128 0 0 = (136367, 934023) := by decide +kernel
private theorem projectionUG94_30_30_13_4_1 : pluckerChunk 94 30 30 13 124 4 15 cML_projectionUG94_30_30_13_4 rIL_projectionUG94_30_30_13_4 252 26 102 136367 934023 = (551568, 7133065) := by decide +kernel
private theorem projectionUG94_30_30_13_4_2 : pluckerChunk 94 30 30 13 124 4 15 cML_projectionUG94_30_30_13_4 rIL_projectionUG94_30_30_13_4 252 26 76 551568 7133065 = (814844, 17258557) := by decide +kernel
private theorem projectionUG94_30_30_13_4_3 : pluckerChunk 94 30 30 13 124 4 15 cML_projectionUG94_30_30_13_4 rIL_projectionUG94_30_30_13_4 252 26 50 814844 17258557 = (909839, 23174510) := by decide +kernel
private theorem projectionUG94_30_30_13_4_4 : pluckerChunk 94 30 30 13 124 4 15 cML_projectionUG94_30_30_13_4 rIL_projectionUG94_30_30_13_4 252 26 24 909839 23174510 = (912899, 23427511) := by decide +kernel
private theorem projectionUG94_30_30_13_4_5 : pluckerChunk 94 30 30 13 124 4 15 cML_projectionUG94_30_30_13_4 rIL_projectionUG94_30_30_13_4 252 24 0 912899 23427511 = (912899, 23427511) := by decide +kernel
theorem projectionUG94_30_30_13_4 : pluckerUGFast 94 30 30 13 124 4 = (912899, 23427511) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG94_30_30_13_4 root_projectionUG94_30_30_13_4 cm_projectionUG94_30_30_13_4 rl_projectionUG94_30_30_13_4
  rw [show 30 + 124 = 26 + 128 by decide, pluckerChunk_add, Nat.zero_add, projectionUG94_30_30_13_4_0]
  rw [show 128 = 26 + 102 by decide, pluckerChunk_add, Nat.zero_add, projectionUG94_30_30_13_4_1]
  rw [show 102 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, projectionUG94_30_30_13_4_2]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, projectionUG94_30_30_13_4_3]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, projectionUG94_30_30_13_4_4]
  exact projectionUG94_30_30_13_4_5
private def cML_projectionUG94_30_30_13_10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 174, 186, 197, 207, 216, 224, 231, 237, 242, 246, 249, 251]
private def rIL_projectionUG94_30_30_13_10 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235]
private theorem cMF_projectionUG94_30_30_13_10 : cFastB 30 30 13 124 30 30 = 252 := by decide +kernel
private theorem root_projectionUG94_30_30_13_10 : Nat.sqrt 252 = 15 := by decide +kernel
private theorem cm_projectionUG94_30_30_13_10 : buildCMid 30 30 13 124 (nmin (94 + 1) 30) 0 = cML_projectionUG94_30_30_13_10 := by decide +kernel
private theorem rl_projectionUG94_30_30_13_10 : buildRInf 10 252 200 1 = rIL_projectionUG94_30_30_13_10 := by decide +kernel
private theorem projectionUG94_30_30_13_10_0 : pluckerChunk 94 30 30 13 124 10 15 cML_projectionUG94_30_30_13_10 rIL_projectionUG94_30_30_13_10 252 26 128 0 0 = (125993, 1619295) := by decide +kernel
private theorem projectionUG94_30_30_13_10_1 : pluckerChunk 94 30 30 13 124 10 15 cML_projectionUG94_30_30_13_10 rIL_projectionUG94_30_30_13_10 252 26 102 125993 1619295 = (492577, 9801226) := by decide +kernel
private theorem projectionUG94_30_30_13_10_2 : pluckerChunk 94 30 30 13 124 10 15 cML_projectionUG94_30_30_13_10 rIL_projectionUG94_30_30_13_10 252 26 76 492577 9801226 = (699719, 19522730) := by decide +kernel
private theorem projectionUG94_30_30_13_10_3 : pluckerChunk 94 30 30 13 124 10 15 cML_projectionUG94_30_30_13_10 rIL_projectionUG94_30_30_13_10 252 26 50 699719 19522730 = (746179, 22743710) := by decide +kernel
private theorem projectionUG94_30_30_13_10_4 : pluckerChunk 94 30 30 13 124 10 15 cML_projectionUG94_30_30_13_10 rIL_projectionUG94_30_30_13_10 252 26 24 746179 22743710 = (746179, 22743710) := by decide +kernel
private theorem projectionUG94_30_30_13_10_5 : pluckerChunk 94 30 30 13 124 10 15 cML_projectionUG94_30_30_13_10 rIL_projectionUG94_30_30_13_10 252 24 0 746179 22743710 = (746179, 22743710) := by decide +kernel
theorem projectionUG94_30_30_13_10 : pluckerUGFast 94 30 30 13 124 10 = (746179, 22743710) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG94_30_30_13_10 root_projectionUG94_30_30_13_10 cm_projectionUG94_30_30_13_10 rl_projectionUG94_30_30_13_10
  rw [show 30 + 124 = 26 + 128 by decide, pluckerChunk_add, Nat.zero_add, projectionUG94_30_30_13_10_0]
  rw [show 128 = 26 + 102 by decide, pluckerChunk_add, Nat.zero_add, projectionUG94_30_30_13_10_1]
  rw [show 102 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, projectionUG94_30_30_13_10_2]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, projectionUG94_30_30_13_10_3]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, projectionUG94_30_30_13_10_4]
  exact projectionUG94_30_30_13_10_5
theorem projectionStats95_29_29_12 : triStatsFast 95 29 29 12 = (19071, 1039350, 351715) := by decide +kernel

private theorem projectionRank70_95_29_29_12_0 : triRankChunk 70 29 29 12 70 26 0 = 254550 := by decide +kernel
private theorem projectionRank70_95_29_29_12_1 : triRankChunk 70 29 29 12 26 0 254550 = 394995 := by decide +kernel
theorem projectionRank70_95_29_29_12 : triRankFastB 70 95 29 29 12 = 394995 := by
  apply triRankFastB_of_chunk
  rw [show 95 + 1 = 70 + 26 by decide, triRankChunk_add, Nat.zero_add, projectionRank70_95_29_29_12_0]
  exact projectionRank70_95_29_29_12_1
private def cML_projectionUG95_29_29_12_0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_projectionUG95_29_29_12_0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225]
private theorem cMF_projectionUG95_29_29_12_0 : cFastB 29 29 12 124 29 29 = 234 := by decide +kernel
private theorem root_projectionUG95_29_29_12_0 : Nat.sqrt 234 = 15 := by decide +kernel
private theorem cm_projectionUG95_29_29_12_0 : buildCMid 29 29 12 124 (nmin (95 + 1) 29) 0 = cML_projectionUG95_29_29_12_0 := by decide +kernel
private theorem rl_projectionUG95_29_29_12_0 : buildRInf 0 234 200 1 = rIL_projectionUG95_29_29_12_0 := by decide +kernel
private theorem projectionUG95_29_29_12_0_0 : pluckerChunk 95 29 29 12 124 0 15 cML_projectionUG95_29_29_12_0 rIL_projectionUG95_29_29_12_0 234 26 127 0 0 = (145012, 412880) := by decide +kernel
private theorem projectionUG95_29_29_12_0_1 : pluckerChunk 95 29 29 12 124 0 15 cML_projectionUG95_29_29_12_0 rIL_projectionUG95_29_29_12_0 234 26 101 145012 412880 = (577014, 4482520) := by decide +kernel
private theorem projectionUG95_29_29_12_0_2 : pluckerChunk 95 29 29 12 124 0 15 cML_projectionUG95_29_29_12_0 rIL_projectionUG95_29_29_12_0 234 26 75 577014 4482520 = (877606, 13754339) := by decide +kernel
private theorem projectionUG95_29_29_12_0_3 : pluckerChunk 95 29 29 12 124 0 15 cML_projectionUG95_29_29_12_0 rIL_projectionUG95_29_29_12_0 234 26 49 877606 13754339 = (1020260, 21666473) := by decide +kernel
private theorem projectionUG95_29_29_12_0_4 : pluckerChunk 95 29 29 12 124 0 15 cML_projectionUG95_29_29_12_0 rIL_projectionUG95_29_29_12_0 234 26 23 1020260 21666473 = (1038800, 23077583) := by decide +kernel
private theorem projectionUG95_29_29_12_0_5 : pluckerChunk 95 29 29 12 124 0 15 cML_projectionUG95_29_29_12_0 rIL_projectionUG95_29_29_12_0 234 23 0 1038800 23077583 = (1038800, 23077583) := by decide +kernel
theorem projectionUG95_29_29_12_0 : pluckerUGFast 95 29 29 12 124 0 = (1038800, 23077583) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG95_29_29_12_0 root_projectionUG95_29_29_12_0 cm_projectionUG95_29_29_12_0 rl_projectionUG95_29_29_12_0
  rw [show 29 + 124 = 26 + 127 by decide, pluckerChunk_add, Nat.zero_add, projectionUG95_29_29_12_0_0]
  rw [show 127 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, projectionUG95_29_29_12_0_1]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, projectionUG95_29_29_12_0_2]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, projectionUG95_29_29_12_0_3]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, projectionUG95_29_29_12_0_4]
  exact projectionUG95_29_29_12_0_5
private def cML_projectionUG95_29_29_12_2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_projectionUG95_29_29_12_2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231]
private theorem cMF_projectionUG95_29_29_12_2 : cFastB 29 29 12 124 29 29 = 234 := by decide +kernel
private theorem root_projectionUG95_29_29_12_2 : Nat.sqrt 234 = 15 := by decide +kernel
private theorem cm_projectionUG95_29_29_12_2 : buildCMid 29 29 12 124 (nmin (95 + 1) 29) 0 = cML_projectionUG95_29_29_12_2 := by decide +kernel
private theorem rl_projectionUG95_29_29_12_2 : buildRInf 2 234 200 1 = rIL_projectionUG95_29_29_12_2 := by decide +kernel
private theorem projectionUG95_29_29_12_2_0 : pluckerChunk 95 29 29 12 124 2 15 cML_projectionUG95_29_29_12_2 rIL_projectionUG95_29_29_12_2 234 26 127 0 0 = (141554, 686258) := by decide +kernel
private theorem projectionUG95_29_29_12_2_1 : pluckerChunk 95 29 29 12 124 2 15 cML_projectionUG95_29_29_12_2 rIL_projectionUG95_29_29_12_2 234 26 101 141554 686258 = (552994, 5904744) := by decide +kernel
private theorem projectionUG95_29_29_12_2_2 : pluckerChunk 95 29 29 12 124 2 15 cML_projectionUG95_29_29_12_2 rIL_projectionUG95_29_29_12_2 234 26 75 552994 5904744 = (823368, 15569815) := by decide +kernel
private theorem projectionUG95_29_29_12_2_3 : pluckerChunk 95 29 29 12 124 2 15 cML_projectionUG95_29_29_12_2 rIL_projectionUG95_29_29_12_2 234 26 49 823368 15569815 = (936263, 22342342) := by decide +kernel
private theorem projectionUG95_29_29_12_2_4 : pluckerChunk 95 29 29 12 124 2 15 cML_projectionUG95_29_29_12_2 rIL_projectionUG95_29_29_12_2 234 26 23 936263 22342342 = (944239, 22981698) := by decide +kernel
private theorem projectionUG95_29_29_12_2_5 : pluckerChunk 95 29 29 12 124 2 15 cML_projectionUG95_29_29_12_2 rIL_projectionUG95_29_29_12_2 234 23 0 944239 22981698 = (944239, 22981698) := by decide +kernel
theorem projectionUG95_29_29_12_2 : pluckerUGFast 95 29 29 12 124 2 = (944239, 22981698) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG95_29_29_12_2 root_projectionUG95_29_29_12_2 cm_projectionUG95_29_29_12_2 rl_projectionUG95_29_29_12_2
  rw [show 29 + 124 = 26 + 127 by decide, pluckerChunk_add, Nat.zero_add, projectionUG95_29_29_12_2_0]
  rw [show 127 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, projectionUG95_29_29_12_2_1]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, projectionUG95_29_29_12_2_2]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, projectionUG95_29_29_12_2_3]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, projectionUG95_29_29_12_2_4]
  exact projectionUG95_29_29_12_2_5
private def cML_projectionUG95_29_29_12_3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_projectionUG95_29_29_12_3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222]
private theorem cMF_projectionUG95_29_29_12_3 : cFastB 29 29 12 124 29 29 = 234 := by decide +kernel
private theorem root_projectionUG95_29_29_12_3 : Nat.sqrt 234 = 15 := by decide +kernel
private theorem cm_projectionUG95_29_29_12_3 : buildCMid 29 29 12 124 (nmin (95 + 1) 29) 0 = cML_projectionUG95_29_29_12_3 := by decide +kernel
private theorem rl_projectionUG95_29_29_12_3 : buildRInf 3 234 200 1 = rIL_projectionUG95_29_29_12_3 := by decide +kernel
private theorem projectionUG95_29_29_12_3_0 : pluckerChunk 95 29 29 12 124 3 15 cML_projectionUG95_29_29_12_3 rIL_projectionUG95_29_29_12_3 234 26 127 0 0 = (139825, 817760) := by decide +kernel
private theorem projectionUG95_29_29_12_3_1 : pluckerChunk 95 29 29 12 124 3 15 cML_projectionUG95_29_29_12_3 rIL_projectionUG95_29_29_12_3 234 26 101 139825 817760 = (541723, 6528353) := by decide +kernel
private theorem projectionUG95_29_29_12_3_2 : pluckerChunk 95 29 29 12 124 3 15 cML_projectionUG95_29_29_12_3 rIL_projectionUG95_29_29_12_3 234 26 75 541723 6528353 = (799461, 16274128) := by decide +kernel
private theorem projectionUG95_29_29_12_3_3 : pluckerChunk 95 29 29 12 124 3 15 cML_projectionUG95_29_29_12_3 rIL_projectionUG95_29_29_12_3 234 26 49 799461 16274128 = (900101, 22500205) := by decide +kernel
private theorem projectionUG95_29_29_12_3_4 : pluckerChunk 95 29 29 12 124 3 15 cML_projectionUG95_29_29_12_3 rIL_projectionUG95_29_29_12_3 234 26 23 900101 22500205 = (905032, 22904770) := by decide +kernel
private theorem projectionUG95_29_29_12_3_5 : pluckerChunk 95 29 29 12 124 3 15 cML_projectionUG95_29_29_12_3 rIL_projectionUG95_29_29_12_3 234 23 0 905032 22904770 = (905032, 22904770) := by decide +kernel
theorem projectionUG95_29_29_12_3 : pluckerUGFast 95 29 29 12 124 3 = (905032, 22904770) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG95_29_29_12_3 root_projectionUG95_29_29_12_3 cm_projectionUG95_29_29_12_3 rl_projectionUG95_29_29_12_3
  rw [show 29 + 124 = 26 + 127 by decide, pluckerChunk_add, Nat.zero_add, projectionUG95_29_29_12_3_0]
  rw [show 127 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, projectionUG95_29_29_12_3_1]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, projectionUG95_29_29_12_3_2]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, projectionUG95_29_29_12_3_3]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, projectionUG95_29_29_12_3_4]
  exact projectionUG95_29_29_12_3_5
private def cML_projectionUG95_29_29_12_4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_projectionUG95_29_29_12_4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226]
private theorem cMF_projectionUG95_29_29_12_4 : cFastB 29 29 12 124 29 29 = 234 := by decide +kernel
private theorem root_projectionUG95_29_29_12_4 : Nat.sqrt 234 = 15 := by decide +kernel
private theorem cm_projectionUG95_29_29_12_4 : buildCMid 29 29 12 124 (nmin (95 + 1) 29) 0 = cML_projectionUG95_29_29_12_4 := by decide +kernel
private theorem rl_projectionUG95_29_29_12_4 : buildRInf 4 234 200 1 = rIL_projectionUG95_29_29_12_4 := by decide +kernel
private theorem projectionUG95_29_29_12_4_0 : pluckerChunk 95 29 29 12 124 4 15 cML_projectionUG95_29_29_12_4 rIL_projectionUG95_29_29_12_4 234 26 127 0 0 = (138096, 945804) := by decide +kernel
private theorem projectionUG95_29_29_12_4_1 : pluckerChunk 95 29 29 12 124 4 15 cML_projectionUG95_29_29_12_4 rIL_projectionUG95_29_29_12_4 234 26 101 138096 945804 = (530981, 7096410) := by decide +kernel
private theorem projectionUG95_29_29_12_4_2 : pluckerChunk 95 29 29 12 124 4 15 cML_projectionUG95_29_29_12_4 rIL_projectionUG95_29_29_12_4 234 26 75 530981 7096410 = (777383, 16870629) := by decide +kernel
private theorem projectionUG95_29_29_12_4_3 : pluckerChunk 95 29 29 12 124 4 15 cML_projectionUG95_29_29_12_4 rIL_projectionUG95_29_29_12_4 234 26 49 777383 16870629 = (867176, 22574604) := by decide +kernel
private theorem projectionUG95_29_29_12_4_4 : pluckerChunk 95 29 29 12 124 4 15 cML_projectionUG95_29_29_12_4 rIL_projectionUG95_29_29_12_4 234 26 23 867176 22574604 = (870056, 22816192) := by decide +kernel
private theorem projectionUG95_29_29_12_4_5 : pluckerChunk 95 29 29 12 124 4 15 cML_projectionUG95_29_29_12_4 rIL_projectionUG95_29_29_12_4 234 23 0 870056 22816192 = (870056, 22816192) := by decide +kernel
theorem projectionUG95_29_29_12_4 : pluckerUGFast 95 29 29 12 124 4 = (870056, 22816192) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG95_29_29_12_4 root_projectionUG95_29_29_12_4 cm_projectionUG95_29_29_12_4 rl_projectionUG95_29_29_12_4
  rw [show 29 + 124 = 26 + 127 by decide, pluckerChunk_add, Nat.zero_add, projectionUG95_29_29_12_4_0]
  rw [show 127 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, projectionUG95_29_29_12_4_1]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, projectionUG95_29_29_12_4_2]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, projectionUG95_29_29_12_4_3]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, projectionUG95_29_29_12_4_4]
  exact projectionUG95_29_29_12_4_5
private def cML_projectionUG95_29_29_12_6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_projectionUG95_29_29_12_6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226]
private theorem cMF_projectionUG95_29_29_12_6 : cFastB 29 29 12 124 29 29 = 234 := by decide +kernel
private theorem root_projectionUG95_29_29_12_6 : Nat.sqrt 234 = 15 := by decide +kernel
private theorem cm_projectionUG95_29_29_12_6 : buildCMid 29 29 12 124 (nmin (95 + 1) 29) 0 = cML_projectionUG95_29_29_12_6 := by decide +kernel
private theorem rl_projectionUG95_29_29_12_6 : buildRInf 6 234 200 1 = rIL_projectionUG95_29_29_12_6 := by decide +kernel
private theorem projectionUG95_29_29_12_6_0 : pluckerChunk 95 29 29 12 124 6 15 cML_projectionUG95_29_29_12_6 rIL_projectionUG95_29_29_12_6 234 26 127 0 0 = (134638, 1191518) := by decide +kernel
private theorem projectionUG95_29_29_12_6_1 : pluckerChunk 95 29 29 12 124 6 15 cML_projectionUG95_29_29_12_6 rIL_projectionUG95_29_29_12_6 234 26 101 134638 1191518 = (510893, 8091854) := by decide +kernel
private theorem projectionUG95_29_29_12_6_2 : pluckerChunk 95 29 29 12 124 6 15 cML_projectionUG95_29_29_12_6 rIL_projectionUG95_29_29_12_6 234 26 75 510893 8091854 = (737639, 17814983) := by decide +kernel
private theorem projectionUG95_29_29_12_6_3 : pluckerChunk 95 29 29 12 124 6 15 cML_projectionUG95_29_29_12_6 rIL_projectionUG95_29_29_12_6 234 26 49 737639 17814983 = (809155, 22557457) := by decide +kernel
private theorem projectionUG95_29_29_12_6_4 : pluckerChunk 95 29 29 12 124 6 15 cML_projectionUG95_29_29_12_6 rIL_projectionUG95_29_29_12_6 234 26 23 809155 22557457 = (809894, 22622138) := by decide +kernel
private theorem projectionUG95_29_29_12_6_5 : pluckerChunk 95 29 29 12 124 6 15 cML_projectionUG95_29_29_12_6 rIL_projectionUG95_29_29_12_6 234 23 0 809894 22622138 = (809894, 22622138) := by decide +kernel
theorem projectionUG95_29_29_12_6 : pluckerUGFast 95 29 29 12 124 6 = (809894, 22622138) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG95_29_29_12_6 root_projectionUG95_29_29_12_6 cm_projectionUG95_29_29_12_6 rl_projectionUG95_29_29_12_6
  rw [show 29 + 124 = 26 + 127 by decide, pluckerChunk_add, Nat.zero_add, projectionUG95_29_29_12_6_0]
  rw [show 127 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, projectionUG95_29_29_12_6_1]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, projectionUG95_29_29_12_6_2]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, projectionUG95_29_29_12_6_3]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, projectionUG95_29_29_12_6_4]
  exact projectionUG95_29_29_12_6_5
private def cML_projectionUG95_29_29_12_7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_projectionUG95_29_29_12_7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222]
private theorem cMF_projectionUG95_29_29_12_7 : cFastB 29 29 12 124 29 29 = 234 := by decide +kernel
private theorem root_projectionUG95_29_29_12_7 : Nat.sqrt 234 = 15 := by decide +kernel
private theorem cm_projectionUG95_29_29_12_7 : buildCMid 29 29 12 124 (nmin (95 + 1) 29) 0 = cML_projectionUG95_29_29_12_7 := by decide +kernel
private theorem rl_projectionUG95_29_29_12_7 : buildRInf 7 234 200 1 = rIL_projectionUG95_29_29_12_7 := by decide +kernel
private theorem projectionUG95_29_29_12_7_0 : pluckerChunk 95 29 29 12 124 7 15 cML_projectionUG95_29_29_12_7 rIL_projectionUG95_29_29_12_7 234 26 127 0 0 = (132909, 1309188) := by decide +kernel
private theorem projectionUG95_29_29_12_7_1 : pluckerChunk 95 29 29 12 124 7 15 cML_projectionUG95_29_29_12_7 rIL_projectionUG95_29_29_12_7 234 26 101 132909 1309188 = (501450, 8529865) := by decide +kernel
private theorem projectionUG95_29_29_12_7_2 : pluckerChunk 95 29 29 12 124 7 15 cML_projectionUG95_29_29_12_7 rIL_projectionUG95_29_29_12_7 234 26 75 501450 8529865 = (719538, 18189216) := by decide +kernel
private theorem projectionUG95_29_29_12_7_3 : pluckerChunk 95 29 29 12 124 7 15 cML_projectionUG95_29_29_12_7 rIL_projectionUG95_29_29_12_7 234 26 49 719538 18189216 = (783328, 22494241) := by decide +kernel
private theorem projectionUG95_29_29_12_7_4 : pluckerChunk 95 29 29 12 124 7 15 cML_projectionUG95_29_29_12_7 rIL_projectionUG95_29_29_12_7 234 26 23 783328 22494241 = (783617, 22520074) := by decide +kernel
private theorem projectionUG95_29_29_12_7_5 : pluckerChunk 95 29 29 12 124 7 15 cML_projectionUG95_29_29_12_7 rIL_projectionUG95_29_29_12_7 234 23 0 783617 22520074 = (783617, 22520074) := by decide +kernel
theorem projectionUG95_29_29_12_7 : pluckerUGFast 95 29 29 12 124 7 = (783617, 22520074) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG95_29_29_12_7 root_projectionUG95_29_29_12_7 cm_projectionUG95_29_29_12_7 rl_projectionUG95_29_29_12_7
  rw [show 29 + 124 = 26 + 127 by decide, pluckerChunk_add, Nat.zero_add, projectionUG95_29_29_12_7_0]
  rw [show 127 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, projectionUG95_29_29_12_7_1]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, projectionUG95_29_29_12_7_2]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, projectionUG95_29_29_12_7_3]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, projectionUG95_29_29_12_7_4]
  exact projectionUG95_29_29_12_7_5
private def cML_projectionUG95_29_29_12_8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_projectionUG95_29_29_12_8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216]
private theorem cMF_projectionUG95_29_29_12_8 : cFastB 29 29 12 124 29 29 = 234 := by decide +kernel
private theorem root_projectionUG95_29_29_12_8 : Nat.sqrt 234 = 15 := by decide +kernel
private theorem cm_projectionUG95_29_29_12_8 : buildCMid 29 29 12 124 (nmin (95 + 1) 29) 0 = cML_projectionUG95_29_29_12_8 := by decide +kernel
private theorem rl_projectionUG95_29_29_12_8 : buildRInf 8 234 200 1 = rIL_projectionUG95_29_29_12_8 := by decide +kernel
private theorem projectionUG95_29_29_12_8_0 : pluckerChunk 95 29 29 12 124 8 15 cML_projectionUG95_29_29_12_8 rIL_projectionUG95_29_29_12_8 234 26 127 0 0 = (131180, 1423400) := by decide +kernel
private theorem projectionUG95_29_29_12_8_1 : pluckerChunk 95 29 29 12 124 8 15 cML_projectionUG95_29_29_12_8 rIL_projectionUG95_29_29_12_8 234 26 101 131180 1423400 = (492322, 8934379) := by decide +kernel
private theorem projectionUG95_29_29_12_8_2 : pluckerChunk 95 29 29 12 124 8 15 cML_projectionUG95_29_29_12_8 rIL_projectionUG95_29_29_12_8 234 26 75 492322 8934379 = (702298, 18510400) := by decide +kernel
private theorem projectionUG95_29_29_12_8_3 : pluckerChunk 95 29 29 12 124 8 15 cML_projectionUG95_29_29_12_8 rIL_projectionUG95_29_29_12_8 234 26 49 702298 18510400 = (759100, 22404269) := by decide +kernel
private theorem projectionUG95_29_29_12_8_4 : pluckerChunk 95 29 29 12 124 8 15 cML_projectionUG95_29_29_12_8 rIL_projectionUG95_29_29_12_8 234 26 23 759100 22404269 = (759172, 22410852) := by decide +kernel
private theorem projectionUG95_29_29_12_8_5 : pluckerChunk 95 29 29 12 124 8 15 cML_projectionUG95_29_29_12_8 rIL_projectionUG95_29_29_12_8 234 23 0 759172 22410852 = (759172, 22410852) := by decide +kernel
theorem projectionUG95_29_29_12_8 : pluckerUGFast 95 29 29 12 124 8 = (759172, 22410852) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG95_29_29_12_8 root_projectionUG95_29_29_12_8 cm_projectionUG95_29_29_12_8 rl_projectionUG95_29_29_12_8
  rw [show 29 + 124 = 26 + 127 by decide, pluckerChunk_add, Nat.zero_add, projectionUG95_29_29_12_8_0]
  rw [show 127 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, projectionUG95_29_29_12_8_1]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, projectionUG95_29_29_12_8_2]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, projectionUG95_29_29_12_8_3]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, projectionUG95_29_29_12_8_4]
  exact projectionUG95_29_29_12_8_5
private def cML_projectionUG95_29_29_12_9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_projectionUG95_29_29_12_9 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226]
private theorem cMF_projectionUG95_29_29_12_9 : cFastB 29 29 12 124 29 29 = 234 := by decide +kernel
private theorem root_projectionUG95_29_29_12_9 : Nat.sqrt 234 = 15 := by decide +kernel
private theorem cm_projectionUG95_29_29_12_9 : buildCMid 29 29 12 124 (nmin (95 + 1) 29) 0 = cML_projectionUG95_29_29_12_9 := by decide +kernel
private theorem rl_projectionUG95_29_29_12_9 : buildRInf 9 234 200 1 = rIL_projectionUG95_29_29_12_9 := by decide +kernel
private theorem projectionUG95_29_29_12_9_0 : pluckerChunk 95 29 29 12 124 9 15 cML_projectionUG95_29_29_12_9 rIL_projectionUG95_29_29_12_9 234 26 127 0 0 = (129451, 1534154) := by decide +kernel
private theorem projectionUG95_29_29_12_9_1 : pluckerChunk 95 29 29 12 124 9 15 cML_projectionUG95_29_29_12_9 rIL_projectionUG95_29_29_12_9 234 26 101 129451 1534154 = (483545, 9306820) := by decide +kernel
private theorem projectionUG95_29_29_12_9_2 : pluckerChunk 95 29 29 12 124 9 15 cML_projectionUG95_29_29_12_9 rIL_projectionUG95_29_29_12_9 234 26 75 483545 9306820 = (686007, 18785133) := by decide +kernel
private theorem projectionUG95_29_29_12_9_3 : pluckerChunk 95 29 29 12 124 9 15 cML_projectionUG95_29_29_12_9 rIL_projectionUG95_29_29_12_9 234 26 49 686007 18785133 = (736636, 22304046) := by decide +kernel
private theorem projectionUG95_29_29_12_9_4 : pluckerChunk 95 29 29 12 124 9 15 cML_projectionUG95_29_29_12_9 rIL_projectionUG95_29_29_12_9 234 26 23 736636 22304046 = (736644, 22304795) := by decide +kernel
private theorem projectionUG95_29_29_12_9_5 : pluckerChunk 95 29 29 12 124 9 15 cML_projectionUG95_29_29_12_9 rIL_projectionUG95_29_29_12_9 234 23 0 736644 22304795 = (736644, 22304795) := by decide +kernel
theorem projectionUG95_29_29_12_9 : pluckerUGFast 95 29 29 12 124 9 = (736644, 22304795) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG95_29_29_12_9 root_projectionUG95_29_29_12_9 cm_projectionUG95_29_29_12_9 rl_projectionUG95_29_29_12_9
  rw [show 29 + 124 = 26 + 127 by decide, pluckerChunk_add, Nat.zero_add, projectionUG95_29_29_12_9_0]
  rw [show 127 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, projectionUG95_29_29_12_9_1]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, projectionUG95_29_29_12_9_2]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, projectionUG95_29_29_12_9_3]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, projectionUG95_29_29_12_9_4]
  exact projectionUG95_29_29_12_9_5
private def cML_projectionUG95_29_29_12_10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_projectionUG95_29_29_12_10 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215]
private theorem cMF_projectionUG95_29_29_12_10 : cFastB 29 29 12 124 29 29 = 234 := by decide +kernel
private theorem root_projectionUG95_29_29_12_10 : Nat.sqrt 234 = 15 := by decide +kernel
private theorem cm_projectionUG95_29_29_12_10 : buildCMid 29 29 12 124 (nmin (95 + 1) 29) 0 = cML_projectionUG95_29_29_12_10 := by decide +kernel
private theorem rl_projectionUG95_29_29_12_10 : buildRInf 10 234 200 1 = rIL_projectionUG95_29_29_12_10 := by decide +kernel
private theorem projectionUG95_29_29_12_10_0 : pluckerChunk 95 29 29 12 124 10 15 cML_projectionUG95_29_29_12_10 rIL_projectionUG95_29_29_12_10 234 26 127 0 0 = (127722, 1641450) := by decide +kernel
private theorem projectionUG95_29_29_12_10_1 : pluckerChunk 95 29 29 12 124 10 15 cML_projectionUG95_29_29_12_10 rIL_projectionUG95_29_29_12_10 234 26 101 127722 1641450 = (474974, 9653254) := by decide +kernel
private theorem projectionUG95_29_29_12_10_2 : pluckerChunk 95 29 29 12 124 10 15 cML_projectionUG95_29_29_12_10 rIL_projectionUG95_29_29_12_10 234 26 75 474974 9653254 = (670208, 19020001) := by decide +kernel
private theorem projectionUG95_29_29_12_10_3 : pluckerChunk 95 29 29 12 124 10 15 cML_projectionUG95_29_29_12_10 rIL_projectionUG95_29_29_12_10 234 26 49 670208 19020001 = (715193, 22187303) := by decide +kernel
private theorem projectionUG95_29_29_12_10_4 : pluckerChunk 95 29 29 12 124 10 15 cML_projectionUG95_29_29_12_10 rIL_projectionUG95_29_29_12_10 234 26 23 715193 22187303 = (715193, 22187303) := by decide +kernel
private theorem projectionUG95_29_29_12_10_5 : pluckerChunk 95 29 29 12 124 10 15 cML_projectionUG95_29_29_12_10 rIL_projectionUG95_29_29_12_10 234 23 0 715193 22187303 = (715193, 22187303) := by decide +kernel
theorem projectionUG95_29_29_12_10 : pluckerUGFast 95 29 29 12 124 10 = (715193, 22187303) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG95_29_29_12_10 root_projectionUG95_29_29_12_10 cm_projectionUG95_29_29_12_10 rl_projectionUG95_29_29_12_10
  rw [show 29 + 124 = 26 + 127 by decide, pluckerChunk_add, Nat.zero_add, projectionUG95_29_29_12_10_0]
  rw [show 127 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, projectionUG95_29_29_12_10_1]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, projectionUG95_29_29_12_10_2]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, projectionUG95_29_29_12_10_3]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, projectionUG95_29_29_12_10_4]
  exact projectionUG95_29_29_12_10_5
private def cML_projectionUG95_29_29_12_12 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_projectionUG95_29_29_12_12 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228]
private theorem cMF_projectionUG95_29_29_12_12 : cFastB 29 29 12 124 29 29 = 234 := by decide +kernel
private theorem root_projectionUG95_29_29_12_12 : Nat.sqrt 234 = 15 := by decide +kernel
private theorem cm_projectionUG95_29_29_12_12 : buildCMid 29 29 12 124 (nmin (95 + 1) 29) 0 = cML_projectionUG95_29_29_12_12 := by decide +kernel
private theorem rl_projectionUG95_29_29_12_12 : buildRInf 12 234 200 1 = rIL_projectionUG95_29_29_12_12 := by decide +kernel
private theorem projectionUG95_29_29_12_12_0 : pluckerChunk 95 29 29 12 124 12 15 cML_projectionUG95_29_29_12_12 rIL_projectionUG95_29_29_12_12 234 26 127 0 0 = (124264, 1845668) := by decide +kernel
private theorem projectionUG95_29_29_12_12_1 : pluckerChunk 95 29 29 12 124 12 15 cML_projectionUG95_29_29_12_12 rIL_projectionUG95_29_29_12_12 234 26 101 124264 1845668 = (458517, 10270631) := by decide +kernel
private theorem projectionUG95_29_29_12_12_2 : pluckerChunk 95 29 29 12 124 12 15 cML_projectionUG95_29_29_12_12 rIL_projectionUG95_29_29_12_12 234 26 75 458517 10270631 = (640309, 19380082) := by decide +kernel
private theorem projectionUG95_29_29_12_12_3 : pluckerChunk 95 29 29 12 124 12 15 cML_projectionUG95_29_29_12_12 rIL_projectionUG95_29_29_12_12 234 26 49 640309 19380082 = (675792, 21937984) := by decide +kernel
private theorem projectionUG95_29_29_12_12_4 : pluckerChunk 95 29 29 12 124 12 15 cML_projectionUG95_29_29_12_12 rIL_projectionUG95_29_29_12_12 234 26 23 675792 21937984 = (675792, 21937984) := by decide +kernel
private theorem projectionUG95_29_29_12_12_5 : pluckerChunk 95 29 29 12 124 12 15 cML_projectionUG95_29_29_12_12 rIL_projectionUG95_29_29_12_12 234 23 0 675792 21937984 = (675792, 21937984) := by decide +kernel
theorem projectionUG95_29_29_12_12 : pluckerUGFast 95 29 29 12 124 12 = (675792, 21937984) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG95_29_29_12_12 root_projectionUG95_29_29_12_12 cm_projectionUG95_29_29_12_12 rl_projectionUG95_29_29_12_12
  rw [show 29 + 124 = 26 + 127 by decide, pluckerChunk_add, Nat.zero_add, projectionUG95_29_29_12_12_0]
  rw [show 127 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, projectionUG95_29_29_12_12_1]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, projectionUG95_29_29_12_12_2]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, projectionUG95_29_29_12_12_3]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, projectionUG95_29_29_12_12_4]
  exact projectionUG95_29_29_12_12_5

end Koala7000.MiddleBanks
