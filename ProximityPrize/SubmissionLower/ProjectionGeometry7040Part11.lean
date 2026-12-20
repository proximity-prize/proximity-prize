import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part10
import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks
open Koala7000.MiddleBanks

theorem projectionStats74_22_22_9 : triStatsFast 74 22 22 9 = (8960, 379085, 124890) := by decide +kernel

private theorem projectionRank54_74_22_22_9_0 : triRankChunk 54 22 22 9 70 5 0 = 140714 := by decide +kernel
private theorem projectionRank54_74_22_22_9_1 : triRankChunk 54 22 22 9 5 0 140714 = 142499 := by decide +kernel
theorem projectionRank54_74_22_22_9 : triRankFastB 54 74 22 22 9 = 142499 := by
  apply triRankFastB_of_chunk
  rw [show 74 + 1 = 70 + 5 by decide, triRankChunk_add, Nat.zero_add, projectionRank54_74_22_22_9_0]
  exact projectionRank54_74_22_22_9_1
private def cML_projectionUG74_22_22_9_1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 104, 112, 119, 125, 130, 134, 137, 139]
private def rIL_projectionUG74_22_22_9_1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129]
private theorem cMF_projectionUG74_22_22_9_1 : cFastB 22 22 9 96 22 22 = 140 := by decide +kernel
private theorem root_projectionUG74_22_22_9_1 : Nat.sqrt 140 = 11 := by decide +kernel
private theorem cm_projectionUG74_22_22_9_1 : buildCMid 22 22 9 96 (nmin (74 + 1) 22) 0 = cML_projectionUG74_22_22_9_1 := by decide +kernel
private theorem rl_projectionUG74_22_22_9_1 : buildRInf 1 140 200 1 = rIL_projectionUG74_22_22_9_1 := by decide +kernel
private theorem projectionUG74_22_22_9_1_0 : pluckerChunk 74 22 22 9 96 1 11 cML_projectionUG74_22_22_9_1 rIL_projectionUG74_22_22_9_1 140 26 92 0 0 = (101476, 411722) := by decide +kernel
private theorem projectionUG74_22_22_9_1_1 : pluckerChunk 74 22 22 9 96 1 11 cML_projectionUG74_22_22_9_1 rIL_projectionUG74_22_22_9_1 140 26 66 101476 411722 = (272033, 3155261) := by decide +kernel
private theorem projectionUG74_22_22_9_1_2 : pluckerChunk 74 22 22 9 96 1 11 cML_projectionUG74_22_22_9_1 rIL_projectionUG74_22_22_9_1 140 26 40 272033 3155261 = (349417, 6251809) := by decide +kernel
private theorem projectionUG74_22_22_9_1_3 : pluckerChunk 74 22 22 9 96 1 11 cML_projectionUG74_22_22_9_1 rIL_projectionUG74_22_22_9_1 140 26 14 349417 6251809 = (356113, 6652160) := by decide +kernel
private theorem projectionUG74_22_22_9_1_4 : pluckerChunk 74 22 22 9 96 1 11 cML_projectionUG74_22_22_9_1 rIL_projectionUG74_22_22_9_1 140 14 0 356113 6652160 = (356113, 6652160) := by decide +kernel
theorem projectionUG74_22_22_9_1 : pluckerUGFast 74 22 22 9 96 1 = (356113, 6652160) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG74_22_22_9_1 root_projectionUG74_22_22_9_1 cm_projectionUG74_22_22_9_1 rl_projectionUG74_22_22_9_1
  rw [show 22 + 96 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, projectionUG74_22_22_9_1_0]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, projectionUG74_22_22_9_1_1]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, projectionUG74_22_22_9_1_2]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, projectionUG74_22_22_9_1_3]
  exact projectionUG74_22_22_9_1_4
private def cML_projectionUG74_22_22_9_7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 104, 112, 119, 125, 130, 134, 137, 139]
private def rIL_projectionUG74_22_22_9_7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126]
private theorem cMF_projectionUG74_22_22_9_7 : cFastB 22 22 9 96 22 22 = 140 := by decide +kernel
private theorem root_projectionUG74_22_22_9_7 : Nat.sqrt 140 = 11 := by decide +kernel
private theorem cm_projectionUG74_22_22_9_7 : buildCMid 22 22 9 96 (nmin (74 + 1) 22) 0 = cML_projectionUG74_22_22_9_7 := by decide +kernel
private theorem rl_projectionUG74_22_22_9_7 : buildRInf 7 140 200 1 = rIL_projectionUG74_22_22_9_7 := by decide +kernel
private theorem projectionUG74_22_22_9_7_0 : pluckerChunk 74 22 22 9 96 7 11 cML_projectionUG74_22_22_9_7 rIL_projectionUG74_22_22_9_7 140 26 92 0 0 = (91297, 937266) := by decide +kernel
private theorem projectionUG74_22_22_9_7_1 : pluckerChunk 74 22 22 9 96 7 11 cML_projectionUG74_22_22_9_7 rIL_projectionUG74_22_22_9_7 140 26 66 91297 937266 = (227610, 4373077) := by decide +kernel
private theorem projectionUG74_22_22_9_7_2 : pluckerChunk 74 22 22 9 96 7 11 cML_projectionUG74_22_22_9_7 rIL_projectionUG74_22_22_9_7 140 26 40 227610 4373077 = (270198, 6435286) := by decide +kernel
private theorem projectionUG74_22_22_9_7_3 : pluckerChunk 74 22 22 9 96 7 11 cML_projectionUG74_22_22_9_7 rIL_projectionUG74_22_22_9_7 140 26 14 270198 6435286 = (270338, 6445031) := by decide +kernel
private theorem projectionUG74_22_22_9_7_4 : pluckerChunk 74 22 22 9 96 7 11 cML_projectionUG74_22_22_9_7 rIL_projectionUG74_22_22_9_7 140 14 0 270338 6445031 = (270338, 6445031) := by decide +kernel
theorem projectionUG74_22_22_9_7 : pluckerUGFast 74 22 22 9 96 7 = (270338, 6445031) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG74_22_22_9_7 root_projectionUG74_22_22_9_7 cm_projectionUG74_22_22_9_7 rl_projectionUG74_22_22_9_7
  rw [show 22 + 96 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, projectionUG74_22_22_9_7_0]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, projectionUG74_22_22_9_7_1]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, projectionUG74_22_22_9_7_2]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, projectionUG74_22_22_9_7_3]
  exact projectionUG74_22_22_9_7_4
theorem projectionStats75_21_21_7 : triStatsFast 75 21 21 7 = (7860, 334580, 101668) := by decide +kernel

private theorem projectionRank55_75_21_21_7_0 : triRankChunk 55 21 21 7 70 6 0 = 126714 := by decide +kernel
private theorem projectionRank55_75_21_21_7_1 : triRankChunk 55 21 21 7 6 0 126714 = 129584 := by decide +kernel
theorem projectionRank55_75_21_21_7 : triRankFastB 55 75 21 21 7 = 129584 := by
  apply triRankFastB_of_chunk
  rw [show 75 + 1 = 70 + 6 by decide, triRankChunk_add, Nat.zero_add, projectionRank55_75_21_21_7_0]
  exact projectionRank55_75_21_21_7_1
private def cML_projectionUG75_21_21_7_2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 84, 92, 99, 105, 110, 114, 117, 119]
private def rIL_projectionUG75_21_21_7_2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112]
private theorem cMF_projectionUG75_21_21_7_2 : cFastB 21 21 7 96 21 21 = 120 := by decide +kernel
private theorem root_projectionUG75_21_21_7_2 : Nat.sqrt 120 = 10 := by decide +kernel
private theorem cm_projectionUG75_21_21_7_2 : buildCMid 21 21 7 96 (nmin (75 + 1) 21) 0 = cML_projectionUG75_21_21_7_2 := by decide +kernel
private theorem rl_projectionUG75_21_21_7_2 : buildRInf 2 120 200 1 = rIL_projectionUG75_21_21_7_2 := by decide +kernel
private theorem projectionUG75_21_21_7_2_0 : pluckerChunk 75 21 21 7 96 2 10 cML_projectionUG75_21_21_7_2 rIL_projectionUG75_21_21_7_2 120 26 91 0 0 = (94446, 511403) := by decide +kernel
private theorem projectionUG75_21_21_7_2_1 : pluckerChunk 75 21 21 7 96 2 10 cML_projectionUG75_21_21_7_2 rIL_projectionUG75_21_21_7_2 120 26 65 94446 511403 = (234466, 3237023) := by decide +kernel
private theorem projectionUG75_21_21_7_2_2 : pluckerChunk 75 21 21 7 96 2 10 cML_projectionUG75_21_21_7_2 rIL_projectionUG75_21_21_7_2 120 26 39 234466 3237023 = (293758, 5824374) := by decide +kernel
private theorem projectionUG75_21_21_7_2_3 : pluckerChunk 75 21 21 7 96 2 10 cML_projectionUG75_21_21_7_2 rIL_projectionUG75_21_21_7_2 120 26 13 293758 5824374 = (297108, 6036492) := by decide +kernel
private theorem projectionUG75_21_21_7_2_4 : pluckerChunk 75 21 21 7 96 2 10 cML_projectionUG75_21_21_7_2 rIL_projectionUG75_21_21_7_2 120 13 0 297108 6036492 = (297108, 6036492) := by decide +kernel
theorem projectionUG75_21_21_7_2 : pluckerUGFast 75 21 21 7 96 2 = (297108, 6036492) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG75_21_21_7_2 root_projectionUG75_21_21_7_2 cm_projectionUG75_21_21_7_2 rl_projectionUG75_21_21_7_2
  rw [show 21 + 96 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, projectionUG75_21_21_7_2_0]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, projectionUG75_21_21_7_2_1]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, projectionUG75_21_21_7_2_2]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, projectionUG75_21_21_7_2_3]
  exact projectionUG75_21_21_7_2_4
private def cML_projectionUG75_21_21_7_3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 84, 92, 99, 105, 110, 114, 117, 119]
private def rIL_projectionUG75_21_21_7_3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114]
private theorem cMF_projectionUG75_21_21_7_3 : cFastB 21 21 7 96 21 21 = 120 := by decide +kernel
private theorem root_projectionUG75_21_21_7_3 : Nat.sqrt 120 = 10 := by decide +kernel
private theorem cm_projectionUG75_21_21_7_3 : buildCMid 21 21 7 96 (nmin (75 + 1) 21) 0 = cML_projectionUG75_21_21_7_3 := by decide +kernel
private theorem rl_projectionUG75_21_21_7_3 : buildRInf 3 120 200 1 = rIL_projectionUG75_21_21_7_3 := by decide +kernel
private theorem projectionUG75_21_21_7_3_0 : pluckerChunk 75 21 21 7 96 3 10 cML_projectionUG75_21_21_7_3 rIL_projectionUG75_21_21_7_3 120 26 91 0 0 = (92816, 601267) := by decide +kernel
private theorem projectionUG75_21_21_7_3_1 : pluckerChunk 75 21 21 7 96 3 10 cML_projectionUG75_21_21_7_3 rIL_projectionUG75_21_21_7_3 120 26 65 92816 601267 = (227341, 3450274) := by decide +kernel
private theorem projectionUG75_21_21_7_3_2 : pluckerChunk 75 21 21 7 96 3 10 cML_projectionUG75_21_21_7_3 rIL_projectionUG75_21_21_7_3 120 26 39 227341 3450274 = (280981, 5877578) := by decide +kernel
private theorem projectionUG75_21_21_7_3_3 : pluckerChunk 75 21 21 7 96 3 10 cML_projectionUG75_21_21_7_3 rIL_projectionUG75_21_21_7_3 120 26 13 280981 5877578 = (282996, 6008513) := by decide +kernel
private theorem projectionUG75_21_21_7_3_4 : pluckerChunk 75 21 21 7 96 3 10 cML_projectionUG75_21_21_7_3 rIL_projectionUG75_21_21_7_3 120 13 0 282996 6008513 = (282996, 6008513) := by decide +kernel
theorem projectionUG75_21_21_7_3 : pluckerUGFast 75 21 21 7 96 3 = (282996, 6008513) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG75_21_21_7_3 root_projectionUG75_21_21_7_3 cm_projectionUG75_21_21_7_3 rl_projectionUG75_21_21_7_3
  rw [show 21 + 96 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, projectionUG75_21_21_7_3_0]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, projectionUG75_21_21_7_3_1]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, projectionUG75_21_21_7_3_2]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, projectionUG75_21_21_7_3_3]
  exact projectionUG75_21_21_7_3_4
private def cML_projectionUG75_21_21_7_6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 84, 92, 99, 105, 110, 114, 117, 119]
private def rIL_projectionUG75_21_21_7_6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119]
private theorem cMF_projectionUG75_21_21_7_6 : cFastB 21 21 7 96 21 21 = 120 := by decide +kernel
private theorem root_projectionUG75_21_21_7_6 : Nat.sqrt 120 = 10 := by decide +kernel
private theorem cm_projectionUG75_21_21_7_6 : buildCMid 21 21 7 96 (nmin (75 + 1) 21) 0 = cML_projectionUG75_21_21_7_6 := by decide +kernel
private theorem rl_projectionUG75_21_21_7_6 : buildRInf 6 120 200 1 = rIL_projectionUG75_21_21_7_6 := by decide +kernel
private theorem projectionUG75_21_21_7_6_0 : pluckerChunk 75 21 21 7 96 6 10 cML_projectionUG75_21_21_7_6 rIL_projectionUG75_21_21_7_6 120 26 91 0 0 = (88022, 845841) := by decide +kernel
private theorem projectionUG75_21_21_7_6_1 : pluckerChunk 75 21 21 7 96 6 10 cML_projectionUG75_21_21_7_6 rIL_projectionUG75_21_21_7_6 120 26 65 88022 845841 = (209205, 3920152) := by decide +kernel
private theorem projectionUG75_21_21_7_6_2 : pluckerChunk 75 21 21 7 96 6 10 cML_projectionUG75_21_21_7_6 rIL_projectionUG75_21_21_7_6 120 26 39 209205 3920152 = (249680, 5898499) := by decide +kernel
private theorem projectionUG75_21_21_7_6_3 : pluckerChunk 75 21 21 7 96 6 10 cML_projectionUG75_21_21_7_6 rIL_projectionUG75_21_21_7_6 120 26 13 249680 5898499 = (249951, 5917354) := by decide +kernel
private theorem projectionUG75_21_21_7_6_4 : pluckerChunk 75 21 21 7 96 6 10 cML_projectionUG75_21_21_7_6 rIL_projectionUG75_21_21_7_6 120 13 0 249951 5917354 = (249951, 5917354) := by decide +kernel
theorem projectionUG75_21_21_7_6 : pluckerUGFast 75 21 21 7 96 6 = (249951, 5917354) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG75_21_21_7_6 root_projectionUG75_21_21_7_6 cm_projectionUG75_21_21_7_6 rl_projectionUG75_21_21_7_6
  rw [show 21 + 96 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, projectionUG75_21_21_7_6_0]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, projectionUG75_21_21_7_6_1]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, projectionUG75_21_21_7_6_2]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, projectionUG75_21_21_7_6_3]
  exact projectionUG75_21_21_7_6_4
private def cML_projectionUG75_21_21_7_7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 84, 92, 99, 105, 110, 114, 117, 119]
private def rIL_projectionUG75_21_21_7_7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112]
private theorem cMF_projectionUG75_21_21_7_7 : cFastB 21 21 7 96 21 21 = 120 := by decide +kernel
private theorem root_projectionUG75_21_21_7_7 : Nat.sqrt 120 = 10 := by decide +kernel
private theorem cm_projectionUG75_21_21_7_7 : buildCMid 21 21 7 96 (nmin (75 + 1) 21) 0 = cML_projectionUG75_21_21_7_7 := by decide +kernel
private theorem rl_projectionUG75_21_21_7_7 : buildRInf 7 120 200 1 = rIL_projectionUG75_21_21_7_7 := by decide +kernel
private theorem projectionUG75_21_21_7_7_0 : pluckerChunk 75 21 21 7 96 7 10 cML_projectionUG75_21_21_7_7 rIL_projectionUG75_21_21_7_7 120 26 91 0 0 = (86448, 919724) := by decide +kernel
private theorem projectionUG75_21_21_7_7_1 : pluckerChunk 75 21 21 7 96 7 10 cML_projectionUG75_21_21_7_7 rIL_projectionUG75_21_21_7_7 120 26 65 86448 919724 = (203942, 4035928) := by decide +kernel
private theorem projectionUG75_21_21_7_7_2 : pluckerChunk 75 21 21 7 96 7 10 cML_projectionUG75_21_21_7_7 rIL_projectionUG75_21_21_7_7 120 26 39 203942 4035928 = (240940, 5878018) := by decide +kernel
private theorem projectionUG75_21_21_7_7_3 : pluckerChunk 75 21 21 7 96 7 10 cML_projectionUG75_21_21_7_7 rIL_projectionUG75_21_21_7_7 120 26 13 240940 5878018 = (241043, 5885337) := by decide +kernel
private theorem projectionUG75_21_21_7_7_4 : pluckerChunk 75 21 21 7 96 7 10 cML_projectionUG75_21_21_7_7 rIL_projectionUG75_21_21_7_7 120 13 0 241043 5885337 = (241043, 5885337) := by decide +kernel
theorem projectionUG75_21_21_7_7 : pluckerUGFast 75 21 21 7 96 7 = (241043, 5885337) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG75_21_21_7_7 root_projectionUG75_21_21_7_7 cm_projectionUG75_21_21_7_7 rl_projectionUG75_21_21_7_7
  rw [show 21 + 96 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, projectionUG75_21_21_7_7_0]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, projectionUG75_21_21_7_7_1]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, projectionUG75_21_21_7_7_2]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, projectionUG75_21_21_7_7_3]
  exact projectionUG75_21_21_7_7_4
theorem projectionStats75_22_22_8 : triStatsFast 75 22 22 8 = (8775, 375615, 120405) := by decide +kernel

private theorem projectionRank55_75_22_22_8_0 : triRankChunk 55 22 22 8 70 6 0 = 140589 := by decide +kernel
private theorem projectionRank55_75_22_22_8_1 : triRankChunk 55 22 22 8 6 0 140589 = 143459 := by decide +kernel
theorem projectionRank55_75_22_22_8 : triRankFastB 55 75 22 22 8 = 143459 := by
  apply triRankFastB_of_chunk
  rw [show 75 + 1 = 70 + 6 by decide, triRankChunk_add, Nat.zero_add, projectionRank55_75_22_22_8_0]
  exact projectionRank55_75_22_22_8_1
private def cML_projectionUG75_22_22_8_2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 107, 114, 120, 125, 129, 132, 134]
private def rIL_projectionUG75_22_22_8_2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123]
private theorem cMF_projectionUG75_22_22_8_2 : cFastB 22 22 8 97 22 22 = 135 := by decide +kernel
private theorem root_projectionUG75_22_22_8_2 : Nat.sqrt 135 = 11 := by decide +kernel
private theorem cm_projectionUG75_22_22_8_2 : buildCMid 22 22 8 97 (nmin (75 + 1) 22) 0 = cML_projectionUG75_22_22_8_2 := by decide +kernel
private theorem rl_projectionUG75_22_22_8_2 : buildRInf 2 135 200 1 = rIL_projectionUG75_22_22_8_2 := by decide +kernel
private theorem projectionUG75_22_22_8_2_0 : pluckerChunk 75 22 22 8 97 2 11 cML_projectionUG75_22_22_8_2 rIL_projectionUG75_22_22_8_2 135 26 93 0 0 = (99443, 516356) := by decide +kernel
private theorem projectionUG75_22_22_8_2_1 : pluckerChunk 75 22 22 8 97 2 11 cML_projectionUG75_22_22_8_2 rIL_projectionUG75_22_22_8_2 135 26 67 99443 516356 = (259501, 3443362) := by decide +kernel
private theorem projectionUG75_22_22_8_2_2 : pluckerChunk 75 22 22 8 97 2 11 cML_projectionUG75_22_22_8_2 rIL_projectionUG75_22_22_8_2 135 26 41 259501 3443362 = (329050, 6392073) := by decide +kernel
private theorem projectionUG75_22_22_8_2_3 : pluckerChunk 75 22 22 8 97 2 11 cML_projectionUG75_22_22_8_2 rIL_projectionUG75_22_22_8_2 135 26 15 329050 6392073 = (333726, 6682702) := by decide +kernel
private theorem projectionUG75_22_22_8_2_4 : pluckerChunk 75 22 22 8 97 2 11 cML_projectionUG75_22_22_8_2 rIL_projectionUG75_22_22_8_2 135 15 0 333726 6682702 = (333726, 6682702) := by decide +kernel
theorem projectionUG75_22_22_8_2 : pluckerUGFast 75 22 22 8 97 2 = (333726, 6682702) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG75_22_22_8_2 root_projectionUG75_22_22_8_2 cm_projectionUG75_22_22_8_2 rl_projectionUG75_22_22_8_2
  rw [show 22 + 97 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, projectionUG75_22_22_8_2_0]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, projectionUG75_22_22_8_2_1]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, projectionUG75_22_22_8_2_2]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, projectionUG75_22_22_8_2_3]
  exact projectionUG75_22_22_8_2_4
private def cML_projectionUG75_22_22_8_4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 107, 114, 120, 125, 129, 132, 134]
private def rIL_projectionUG75_22_22_8_4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126]
private theorem cMF_projectionUG75_22_22_8_4 : cFastB 22 22 8 97 22 22 = 135 := by decide +kernel
private theorem root_projectionUG75_22_22_8_4 : Nat.sqrt 135 = 11 := by decide +kernel
private theorem cm_projectionUG75_22_22_8_4 : buildCMid 22 22 8 97 (nmin (75 + 1) 22) 0 = cML_projectionUG75_22_22_8_4 := by decide +kernel
private theorem rl_projectionUG75_22_22_8_4 : buildRInf 4 135 200 1 = rIL_projectionUG75_22_22_8_4 := by decide +kernel
private theorem projectionUG75_22_22_8_4_0 : pluckerChunk 75 22 22 8 97 4 11 cML_projectionUG75_22_22_8_4 rIL_projectionUG75_22_22_8_4 135 26 93 0 0 = (96098, 698640) := by decide +kernel
private theorem projectionUG75_22_22_8_4_1 : pluckerChunk 75 22 22 8 97 4 11 cML_projectionUG75_22_22_8_4 rIL_projectionUG75_22_22_8_4 135 26 67 96098 698640 = (244377, 3892748) := by decide +kernel
private theorem projectionUG75_22_22_8_4_2 : pluckerChunk 75 22 22 8 97 4 11 cML_projectionUG75_22_22_8_4 rIL_projectionUG75_22_22_8_4 135 26 41 244377 3892748 = (301713, 6502512) := by decide +kernel
private theorem projectionUG75_22_22_8_4_3 : pluckerChunk 75 22 22 8 97 4 11 cML_projectionUG75_22_22_8_4 rIL_projectionUG75_22_22_8_4 135 26 15 301713 6502512 = (303478, 6617912) := by decide +kernel
private theorem projectionUG75_22_22_8_4_4 : pluckerChunk 75 22 22 8 97 4 11 cML_projectionUG75_22_22_8_4 rIL_projectionUG75_22_22_8_4 135 15 0 303478 6617912 = (303478, 6617912) := by decide +kernel
theorem projectionUG75_22_22_8_4 : pluckerUGFast 75 22 22 8 97 4 = (303478, 6617912) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG75_22_22_8_4 root_projectionUG75_22_22_8_4 cm_projectionUG75_22_22_8_4 rl_projectionUG75_22_22_8_4
  rw [show 22 + 97 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, projectionUG75_22_22_8_4_0]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, projectionUG75_22_22_8_4_1]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, projectionUG75_22_22_8_4_2]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, projectionUG75_22_22_8_4_3]
  exact projectionUG75_22_22_8_4_4
private def cML_projectionUG75_22_22_8_6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 107, 114, 120, 125, 129, 132, 134]
private def rIL_projectionUG75_22_22_8_6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133]
private theorem cMF_projectionUG75_22_22_8_6 : cFastB 22 22 8 97 22 22 = 135 := by decide +kernel
private theorem root_projectionUG75_22_22_8_6 : Nat.sqrt 135 = 11 := by decide +kernel
private theorem cm_projectionUG75_22_22_8_6 : buildCMid 22 22 8 97 (nmin (75 + 1) 22) 0 = cML_projectionUG75_22_22_8_6 := by decide +kernel
private theorem rl_projectionUG75_22_22_8_6 : buildRInf 6 135 200 1 = rIL_projectionUG75_22_22_8_6 := by decide +kernel
private theorem projectionUG75_22_22_8_6_0 : pluckerChunk 75 22 22 8 97 6 11 cML_projectionUG75_22_22_8_6 rIL_projectionUG75_22_22_8_6 135 26 93 0 0 = (92794, 865180) := by decide +kernel
private theorem projectionUG75_22_22_8_6_1 : pluckerChunk 75 22 22 8 97 6 11 cML_projectionUG75_22_22_8_6 rIL_projectionUG75_22_22_8_6 135 26 67 92794 865180 = (231365, 4225401) := by decide +kernel
private theorem projectionUG75_22_22_8_6_2 : pluckerChunk 75 22 22 8 97 6 11 cML_projectionUG75_22_22_8_6 rIL_projectionUG75_22_22_8_6 135 26 41 231365 4225401 = (279107, 6511465) := by decide +kernel
private theorem projectionUG75_22_22_8_6_3 : pluckerChunk 75 22 22 8 97 6 11 cML_projectionUG75_22_22_8_6 rIL_projectionUG75_22_22_8_6 135 26 15 279107 6511465 = (279615, 6546203) := by decide +kernel
private theorem projectionUG75_22_22_8_6_4 : pluckerChunk 75 22 22 8 97 6 11 cML_projectionUG75_22_22_8_6 rIL_projectionUG75_22_22_8_6 135 15 0 279615 6546203 = (279615, 6546203) := by decide +kernel
theorem projectionUG75_22_22_8_6 : pluckerUGFast 75 22 22 8 97 6 = (279615, 6546203) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG75_22_22_8_6 root_projectionUG75_22_22_8_6 cm_projectionUG75_22_22_8_6 rl_projectionUG75_22_22_8_6
  rw [show 22 + 97 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, projectionUG75_22_22_8_6_0]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, projectionUG75_22_22_8_6_1]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, projectionUG75_22_22_8_6_2]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, projectionUG75_22_22_8_6_3]
  exact projectionUG75_22_22_8_6_4
private def cML_projectionUG75_22_22_8_7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 107, 114, 120, 125, 129, 132, 134]
private def rIL_projectionUG75_22_22_8_7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126]
private theorem cMF_projectionUG75_22_22_8_7 : cFastB 22 22 8 97 22 22 = 135 := by decide +kernel
private theorem root_projectionUG75_22_22_8_7 : Nat.sqrt 135 = 11 := by decide +kernel
private theorem cm_projectionUG75_22_22_8_7 : buildCMid 22 22 8 97 (nmin (75 + 1) 22) 0 = cML_projectionUG75_22_22_8_7 := by decide +kernel
private theorem rl_projectionUG75_22_22_8_7 : buildRInf 7 135 200 1 = rIL_projectionUG75_22_22_8_7 := by decide +kernel
private theorem projectionUG75_22_22_8_7_0 : pluckerChunk 75 22 22 8 97 7 11 cML_projectionUG75_22_22_8_7 rIL_projectionUG75_22_22_8_7 135 26 93 0 0 = (91151, 943003) := by decide +kernel
private theorem projectionUG75_22_22_8_7_1 : pluckerChunk 75 22 22 8 97 7 11 cML_projectionUG75_22_22_8_7 rIL_projectionUG75_22_22_8_7 135 26 67 91151 943003 = (225449, 4359111) := by decide +kernel
private theorem projectionUG75_22_22_8_7_2 : pluckerChunk 75 22 22 8 97 7 11 cML_projectionUG75_22_22_8_7 rIL_projectionUG75_22_22_8_7 135 26 41 225449 4359111 = (269116, 6492228) := by decide +kernel
private theorem projectionUG75_22_22_8_7_3 : pluckerChunk 75 22 22 8 97 7 11 cML_projectionUG75_22_22_8_7 rIL_projectionUG75_22_22_8_7 135 26 15 269116 6492228 = (269345, 6508226) := by decide +kernel
private theorem projectionUG75_22_22_8_7_4 : pluckerChunk 75 22 22 8 97 7 11 cML_projectionUG75_22_22_8_7 rIL_projectionUG75_22_22_8_7 135 15 0 269345 6508226 = (269345, 6508226) := by decide +kernel
theorem projectionUG75_22_22_8_7 : pluckerUGFast 75 22 22 8 97 7 = (269345, 6508226) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG75_22_22_8_7 root_projectionUG75_22_22_8_7 cm_projectionUG75_22_22_8_7 rl_projectionUG75_22_22_8_7
  rw [show 22 + 97 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, projectionUG75_22_22_8_7_0]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, projectionUG75_22_22_8_7_1]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, projectionUG75_22_22_8_7_2]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, projectionUG75_22_22_8_7_3]
  exact projectionUG75_22_22_8_7_4
theorem projectionStats75_23_23_10 : triStatsFast 75 23 23 10 = (9933, 427581, 145662) := by decide +kernel

private theorem projectionRank55_75_23_23_10_0 : triRankChunk 55 23 23 10 70 6 0 = 158155 := by decide +kernel
private theorem projectionRank55_75_23_23_10_1 : triRankChunk 55 23 23 10 6 0 158155 = 161025 := by decide +kernel
theorem projectionRank55_75_23_23_10 : triRankFastB 55 75 23 23 10 = 161025 := by
  apply triRankFastB_of_chunk
  rw [show 75 + 1 = 70 + 6 by decide, triRankChunk_add, Nat.zero_add, projectionRank55_75_23_23_10_0]
  exact projectionRank55_75_23_23_10_1
private def cML_projectionUG75_23_23_10_0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 109, 118, 126, 133, 139, 144, 148, 151, 153]
private def rIL_projectionUG75_23_23_10_0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144]
private theorem cMF_projectionUG75_23_23_10_0 : cFastB 23 23 10 98 23 23 = 154 := by decide +kernel
private theorem root_projectionUG75_23_23_10_0 : Nat.sqrt 154 = 12 := by decide +kernel
private theorem cm_projectionUG75_23_23_10_0 : buildCMid 23 23 10 98 (nmin (75 + 1) 23) 0 = cML_projectionUG75_23_23_10_0 := by decide +kernel
private theorem rl_projectionUG75_23_23_10_0 : buildRInf 0 154 200 1 = rIL_projectionUG75_23_23_10_0 := by decide +kernel
private theorem projectionUG75_23_23_10_0_0 : pluckerChunk 75 23 23 10 98 0 12 cML_projectionUG75_23_23_10_0 rIL_projectionUG75_23_23_10_0 154 26 95 0 0 = (107731, 315280) := by decide +kernel
private theorem projectionUG75_23_23_10_0_1 : pluckerChunk 75 23 23 10 98 0 12 cML_projectionUG75_23_23_10_0 rIL_projectionUG75_23_23_10_0 154 26 69 107731 315280 = (310392, 2960116) := by decide +kernel
private theorem projectionUG75_23_23_10_0_2 : pluckerChunk 75 23 23 10 98 0 12 cML_projectionUG75_23_23_10_0 rIL_projectionUG75_23_23_10_0 154 26 43 310392 2960116 = (412758, 6704337) := by decide +kernel
private theorem projectionUG75_23_23_10_0_3 : pluckerChunk 75 23 23 10 98 0 12 cML_projectionUG75_23_23_10_0 rIL_projectionUG75_23_23_10_0 154 26 17 412758 6704337 = (427518, 7546789) := by decide +kernel
private theorem projectionUG75_23_23_10_0_4 : pluckerChunk 75 23 23 10 98 0 12 cML_projectionUG75_23_23_10_0 rIL_projectionUG75_23_23_10_0 154 17 0 427518 7546789 = (427518, 7546789) := by decide +kernel
theorem projectionUG75_23_23_10_0 : pluckerUGFast 75 23 23 10 98 0 = (427518, 7546789) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG75_23_23_10_0 root_projectionUG75_23_23_10_0 cm_projectionUG75_23_23_10_0 rl_projectionUG75_23_23_10_0
  rw [show 23 + 98 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, projectionUG75_23_23_10_0_0]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, projectionUG75_23_23_10_0_1]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, projectionUG75_23_23_10_0_2]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, projectionUG75_23_23_10_0_3]
  exact projectionUG75_23_23_10_0_4
private def cML_projectionUG75_23_23_10_1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 109, 118, 126, 133, 139, 144, 148, 151, 153]
private def rIL_projectionUG75_23_23_10_1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153]
private theorem cMF_projectionUG75_23_23_10_1 : cFastB 23 23 10 98 23 23 = 154 := by decide +kernel
private theorem root_projectionUG75_23_23_10_1 : Nat.sqrt 154 = 12 := by decide +kernel
private theorem cm_projectionUG75_23_23_10_1 : buildCMid 23 23 10 98 (nmin (75 + 1) 23) 0 = cML_projectionUG75_23_23_10_1 := by decide +kernel
private theorem rl_projectionUG75_23_23_10_1 : buildRInf 1 154 200 1 = rIL_projectionUG75_23_23_10_1 := by decide +kernel
private theorem projectionUG75_23_23_10_1_0 : pluckerChunk 75 23 23 10 98 1 12 cML_projectionUG75_23_23_10_1 rIL_projectionUG75_23_23_10_1 154 26 95 0 0 = (106002, 418906) := by decide +kernel
private theorem projectionUG75_23_23_10_1_1 : pluckerChunk 75 23 23 10 98 1 12 cML_projectionUG75_23_23_10_1 rIL_projectionUG75_23_23_10_1 154 26 69 106002 418906 = (299904, 3347602) := by decide +kernel
private theorem projectionUG75_23_23_10_1_2 : pluckerChunk 75 23 23 10 98 1 12 cML_projectionUG75_23_23_10_1 rIL_projectionUG75_23_23_10_1 154 26 43 299904 3347602 = (392011, 6934709) := by decide +kernel
private theorem projectionUG75_23_23_10_1_3 : pluckerChunk 75 23 23 10 98 1 12 cML_projectionUG75_23_23_10_1 rIL_projectionUG75_23_23_10_1 154 26 17 392011 6934709 = (402094, 7529752) := by decide +kernel
private theorem projectionUG75_23_23_10_1_4 : pluckerChunk 75 23 23 10 98 1 12 cML_projectionUG75_23_23_10_1 rIL_projectionUG75_23_23_10_1 154 17 0 402094 7529752 = (402094, 7529752) := by decide +kernel
theorem projectionUG75_23_23_10_1 : pluckerUGFast 75 23 23 10 98 1 = (402094, 7529752) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG75_23_23_10_1 root_projectionUG75_23_23_10_1 cm_projectionUG75_23_23_10_1 rl_projectionUG75_23_23_10_1
  rw [show 23 + 98 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, projectionUG75_23_23_10_1_0]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, projectionUG75_23_23_10_1_1]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, projectionUG75_23_23_10_1_2]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, projectionUG75_23_23_10_1_3]
  exact projectionUG75_23_23_10_1_4
private def cML_projectionUG75_23_23_10_3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 109, 118, 126, 133, 139, 144, 148, 151, 153]
private def rIL_projectionUG75_23_23_10_3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151]
private theorem cMF_projectionUG75_23_23_10_3 : cFastB 23 23 10 98 23 23 = 154 := by decide +kernel
private theorem root_projectionUG75_23_23_10_3 : Nat.sqrt 154 = 12 := by decide +kernel
private theorem cm_projectionUG75_23_23_10_3 : buildCMid 23 23 10 98 (nmin (75 + 1) 23) 0 = cML_projectionUG75_23_23_10_3 := by decide +kernel
private theorem rl_projectionUG75_23_23_10_3 : buildRInf 3 154 200 1 = rIL_projectionUG75_23_23_10_3 := by decide +kernel
private theorem projectionUG75_23_23_10_3_0 : pluckerChunk 75 23 23 10 98 3 12 cML_projectionUG75_23_23_10_3 rIL_projectionUG75_23_23_10_3 154 26 95 0 0 = (102547, 615472) := by decide +kernel
private theorem projectionUG75_23_23_10_3_1 : pluckerChunk 75 23 23 10 98 3 12 cML_projectionUG75_23_23_10_3 rIL_projectionUG75_23_23_10_3 154 26 69 102547 615472 = (281429, 3958668) := by decide +kernel
private theorem projectionUG75_23_23_10_3_2 : pluckerChunk 75 23 23 10 98 3 12 cML_projectionUG75_23_23_10_3 rIL_projectionUG75_23_23_10_3 154 26 43 281429 3958668 = (357065, 7189355) := by decide +kernel
private theorem projectionUG75_23_23_10_3_3 : pluckerChunk 75 23 23 10 98 3 12 cML_projectionUG75_23_23_10_3 rIL_projectionUG75_23_23_10_3 154 26 17 357065 7189355 = (361489, 7465671) := by decide +kernel
private theorem projectionUG75_23_23_10_3_4 : pluckerChunk 75 23 23 10 98 3 12 cML_projectionUG75_23_23_10_3 rIL_projectionUG75_23_23_10_3 154 17 0 361489 7465671 = (361489, 7465671) := by decide +kernel
theorem projectionUG75_23_23_10_3 : pluckerUGFast 75 23 23 10 98 3 = (361489, 7465671) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG75_23_23_10_3 root_projectionUG75_23_23_10_3 cm_projectionUG75_23_23_10_3 rl_projectionUG75_23_23_10_3
  rw [show 23 + 98 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, projectionUG75_23_23_10_3_0]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, projectionUG75_23_23_10_3_1]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, projectionUG75_23_23_10_3_2]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, projectionUG75_23_23_10_3_3]
  exact projectionUG75_23_23_10_3_4
private def cML_projectionUG75_23_23_10_4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 109, 118, 126, 133, 139, 144, 148, 151, 153]
private def rIL_projectionUG75_23_23_10_4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152]
private theorem cMF_projectionUG75_23_23_10_4 : cFastB 23 23 10 98 23 23 = 154 := by decide +kernel
private theorem root_projectionUG75_23_23_10_4 : Nat.sqrt 154 = 12 := by decide +kernel
private theorem cm_projectionUG75_23_23_10_4 : buildCMid 23 23 10 98 (nmin (75 + 1) 23) 0 = cML_projectionUG75_23_23_10_4 := by decide +kernel
private theorem rl_projectionUG75_23_23_10_4 : buildRInf 4 154 200 1 = rIL_projectionUG75_23_23_10_4 := by decide +kernel
private theorem projectionUG75_23_23_10_4_0 : pluckerChunk 75 23 23 10 98 4 12 cML_projectionUG75_23_23_10_4 rIL_projectionUG75_23_23_10_4 154 26 95 0 0 = (100829, 707967) := by decide +kernel
private theorem projectionUG75_23_23_10_4_1 : pluckerChunk 75 23 23 10 98 4 12 cML_projectionUG75_23_23_10_4 rIL_projectionUG75_23_23_10_4 154 26 69 100829 707967 = (273265, 4199203) := by decide +kernel
private theorem projectionUG75_23_23_10_4_2 : pluckerChunk 75 23 23 10 98 4 12 cML_projectionUG75_23_23_10_4 rIL_projectionUG75_23_23_10_4 154 26 43 273265 4199203 = (342158, 7246498) := by decide +kernel
private theorem projectionUG75_23_23_10_4_3 : pluckerChunk 75 23 23 10 98 4 12 cML_projectionUG75_23_23_10_4 rIL_projectionUG75_23_23_10_4 154 26 17 342158 7246498 = (344950, 7425262) := by decide +kernel
private theorem projectionUG75_23_23_10_4_4 : pluckerChunk 75 23 23 10 98 4 12 cML_projectionUG75_23_23_10_4 rIL_projectionUG75_23_23_10_4 154 17 0 344950 7425262 = (344950, 7425262) := by decide +kernel
theorem projectionUG75_23_23_10_4 : pluckerUGFast 75 23 23 10 98 4 = (344950, 7425262) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG75_23_23_10_4 root_projectionUG75_23_23_10_4 cm_projectionUG75_23_23_10_4 rl_projectionUG75_23_23_10_4
  rw [show 23 + 98 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, projectionUG75_23_23_10_4_0]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, projectionUG75_23_23_10_4_1]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, projectionUG75_23_23_10_4_2]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, projectionUG75_23_23_10_4_3]
  exact projectionUG75_23_23_10_4_4
private def cML_projectionUG75_23_23_10_5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 109, 118, 126, 133, 139, 144, 148, 151, 153]
private def rIL_projectionUG75_23_23_10_5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151]
private theorem cMF_projectionUG75_23_23_10_5 : cFastB 23 23 10 98 23 23 = 154 := by decide +kernel
private theorem root_projectionUG75_23_23_10_5 : Nat.sqrt 154 = 12 := by decide +kernel
private theorem cm_projectionUG75_23_23_10_5 : buildCMid 23 23 10 98 (nmin (75 + 1) 23) 0 = cML_projectionUG75_23_23_10_5 := by decide +kernel
private theorem rl_projectionUG75_23_23_10_5 : buildRInf 5 154 200 1 = rIL_projectionUG75_23_23_10_5 := by decide +kernel
private theorem projectionUG75_23_23_10_5_0 : pluckerChunk 75 23 23 10 98 5 12 cML_projectionUG75_23_23_10_5 rIL_projectionUG75_23_23_10_5 154 26 95 0 0 = (99115, 796782) := by decide +kernel
private theorem projectionUG75_23_23_10_5_1 : pluckerChunk 75 23 23 10 98 5 12 cML_projectionUG75_23_23_10_5 rIL_projectionUG75_23_23_10_5 154 26 69 99115 796782 = (265674, 4406640) := by decide +kernel
private theorem projectionUG75_23_23_10_5_2 : pluckerChunk 75 23 23 10 98 5 12 cML_projectionUG75_23_23_10_5 rIL_projectionUG75_23_23_10_5 154 26 43 265674 4406640 = (328589, 7272623) := by decide +kernel
private theorem projectionUG75_23_23_10_5_3 : pluckerChunk 75 23 23 10 98 5 12 cML_projectionUG75_23_23_10_5 rIL_projectionUG75_23_23_10_5 154 26 17 328589 7272623 = (330274, 7383022) := by decide +kernel
private theorem projectionUG75_23_23_10_5_4 : pluckerChunk 75 23 23 10 98 5 12 cML_projectionUG75_23_23_10_5 rIL_projectionUG75_23_23_10_5 154 17 0 330274 7383022 = (330274, 7383022) := by decide +kernel
theorem projectionUG75_23_23_10_5 : pluckerUGFast 75 23 23 10 98 5 = (330274, 7383022) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG75_23_23_10_5 root_projectionUG75_23_23_10_5 cm_projectionUG75_23_23_10_5 rl_projectionUG75_23_23_10_5
  rw [show 23 + 98 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, projectionUG75_23_23_10_5_0]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, projectionUG75_23_23_10_5_1]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, projectionUG75_23_23_10_5_2]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, projectionUG75_23_23_10_5_3]
  exact projectionUG75_23_23_10_5_4
private def cML_projectionUG75_23_23_10_8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 109, 118, 126, 133, 139, 144, 148, 151, 153]
private def rIL_projectionUG75_23_23_10_8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148]
private theorem cMF_projectionUG75_23_23_10_8 : cFastB 23 23 10 98 23 23 = 154 := by decide +kernel
private theorem root_projectionUG75_23_23_10_8 : Nat.sqrt 154 = 12 := by decide +kernel
private theorem cm_projectionUG75_23_23_10_8 : buildCMid 23 23 10 98 (nmin (75 + 1) 23) 0 = cML_projectionUG75_23_23_10_8 := by decide +kernel
private theorem rl_projectionUG75_23_23_10_8 : buildRInf 8 154 200 1 = rIL_projectionUG75_23_23_10_8 := by decide +kernel
private theorem projectionUG75_23_23_10_8_0 : pluckerChunk 75 23 23 10 98 8 12 cML_projectionUG75_23_23_10_8 rIL_projectionUG75_23_23_10_8 154 26 95 0 0 = (93997, 1041322) := by decide +kernel
private theorem projectionUG75_23_23_10_8_1 : pluckerChunk 75 23 23 10 98 8 12 cML_projectionUG75_23_23_10_8 rIL_projectionUG75_23_23_10_8 154 26 69 93997 1041322 = (245384, 4882282) := by decide +kernel
private theorem projectionUG75_23_23_10_8_2 : pluckerChunk 75 23 23 10 98 8 12 cML_projectionUG75_23_23_10_8 rIL_projectionUG75_23_23_10_8 154 26 43 245384 4882282 = (293592, 7229981) := by decide +kernel
private theorem projectionUG75_23_23_10_8_3 : pluckerChunk 75 23 23 10 98 8 12 cML_projectionUG75_23_23_10_8 rIL_projectionUG75_23_23_10_8 154 26 17 293592 7229981 = (293808, 7245085) := by decide +kernel
private theorem projectionUG75_23_23_10_8_4 : pluckerChunk 75 23 23 10 98 8 12 cML_projectionUG75_23_23_10_8 rIL_projectionUG75_23_23_10_8 154 17 0 293808 7245085 = (293808, 7245085) := by decide +kernel
theorem projectionUG75_23_23_10_8 : pluckerUGFast 75 23 23 10 98 8 = (293808, 7245085) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG75_23_23_10_8 root_projectionUG75_23_23_10_8 cm_projectionUG75_23_23_10_8 rl_projectionUG75_23_23_10_8
  rw [show 23 + 98 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, projectionUG75_23_23_10_8_0]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, projectionUG75_23_23_10_8_1]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, projectionUG75_23_23_10_8_2]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, projectionUG75_23_23_10_8_3]
  exact projectionUG75_23_23_10_8_4

end Koala7000.MiddleBanks
