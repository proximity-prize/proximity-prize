import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part7
import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks
open Koala7000.MiddleBanks

theorem projectionStats66_18_18_6 : triStatsFast 66 18 18 6 = (5278, 197106, 58450) := by decide +kernel

private theorem projectionRank48_66_18_18_6_0 : triRankChunk 48 18 18 6 67 0 0 = 75607 := by decide +kernel
theorem projectionRank48_66_18_18_6 : triRankFastB 48 66 18 18 6 = 75607 := by
  apply triRankFastB_of_chunk
  exact projectionRank48_66_18_18_6_0
private def cML_projectionUG66_18_18_6_0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 70, 76, 81, 85, 88, 90]
private def rIL_projectionUG66_18_18_6_0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90]
private theorem cMF_projectionUG66_18_18_6_0 : cFastB 18 18 6 84 18 18 = 91 := by decide +kernel
private theorem root_projectionUG66_18_18_6_0 : Nat.sqrt 91 = 9 := by decide +kernel
private theorem cm_projectionUG66_18_18_6_0 : buildCMid 18 18 6 84 (nmin (66 + 1) 18) 0 = cML_projectionUG66_18_18_6_0 := by decide +kernel
private theorem rl_projectionUG66_18_18_6_0 : buildRInf 0 91 200 1 = rIL_projectionUG66_18_18_6_0 := by decide +kernel
private theorem projectionUG66_18_18_6_0_0 : pluckerChunk 66 18 18 6 84 0 9 cML_projectionUG66_18_18_6_0 rIL_projectionUG66_18_18_6_0 91 26 76 0 0 = (73934, 267128) := by decide +kernel
private theorem projectionUG66_18_18_6_0_1 : pluckerChunk 66 18 18 6 84 0 9 cML_projectionUG66_18_18_6_0 rIL_projectionUG66_18_18_6_0 91 26 50 73934 267128 = (165347, 1907748) := by decide +kernel
private theorem projectionUG66_18_18_6_0_2 : pluckerChunk 66 18 18 6 84 0 9 cML_projectionUG66_18_18_6_0 rIL_projectionUG66_18_18_6_0 91 26 24 165347 1907748 = (196075, 3169272) := by decide +kernel
private theorem projectionUG66_18_18_6_0_3 : pluckerChunk 66 18 18 6 84 0 9 cML_projectionUG66_18_18_6_0 rIL_projectionUG66_18_18_6_0 91 24 0 196075 3169272 = (196400, 3188881) := by decide +kernel
theorem projectionUG66_18_18_6_0 : pluckerUGFast 66 18 18 6 84 0 = (196400, 3188881) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG66_18_18_6_0 root_projectionUG66_18_18_6_0 cm_projectionUG66_18_18_6_0 rl_projectionUG66_18_18_6_0
  rw [show 18 + 84 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, projectionUG66_18_18_6_0_0]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, projectionUG66_18_18_6_0_1]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, projectionUG66_18_18_6_0_2]
  exact projectionUG66_18_18_6_0_3
private def cML_projectionUG66_18_18_6_2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 70, 76, 81, 85, 88, 90]
private def rIL_projectionUG66_18_18_6_2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81]
private theorem cMF_projectionUG66_18_18_6_2 : cFastB 18 18 6 84 18 18 = 91 := by decide +kernel
private theorem root_projectionUG66_18_18_6_2 : Nat.sqrt 91 = 9 := by decide +kernel
private theorem cm_projectionUG66_18_18_6_2 : buildCMid 18 18 6 84 (nmin (66 + 1) 18) 0 = cML_projectionUG66_18_18_6_2 := by decide +kernel
private theorem rl_projectionUG66_18_18_6_2 : buildRInf 2 91 200 1 = rIL_projectionUG66_18_18_6_2 := by decide +kernel
private theorem projectionUG66_18_18_6_2_0 : pluckerChunk 66 18 18 6 84 2 9 cML_projectionUG66_18_18_6_2 rIL_projectionUG66_18_18_6_2 91 26 76 0 0 = (70657, 425940) := by decide +kernel
private theorem projectionUG66_18_18_6_2_1 : pluckerChunk 66 18 18 6 84 2 9 cML_projectionUG66_18_18_6_2 rIL_projectionUG66_18_18_6_2 91 26 50 70657 425940 = (151697, 2221367) := by decide +kernel
private theorem projectionUG66_18_18_6_2_2 : pluckerChunk 66 18 18 6 84 2 9 cML_projectionUG66_18_18_6_2 rIL_projectionUG66_18_18_6_2 91 26 24 151697 2221367 = (172922, 3163994) := by decide +kernel
private theorem projectionUG66_18_18_6_2_3 : pluckerChunk 66 18 18 6 84 2 9 cML_projectionUG66_18_18_6_2 rIL_projectionUG66_18_18_6_2 91 24 0 172922 3163994 = (172922, 3163994) := by decide +kernel
theorem projectionUG66_18_18_6_2 : pluckerUGFast 66 18 18 6 84 2 = (172922, 3163994) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG66_18_18_6_2 root_projectionUG66_18_18_6_2 cm_projectionUG66_18_18_6_2 rl_projectionUG66_18_18_6_2
  rw [show 18 + 84 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, projectionUG66_18_18_6_2_0]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, projectionUG66_18_18_6_2_1]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, projectionUG66_18_18_6_2_2]
  exact projectionUG66_18_18_6_2_3
private def cML_projectionUG66_18_18_6_6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 70, 76, 81, 85, 88, 90]
private def rIL_projectionUG66_18_18_6_6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81]
private theorem cMF_projectionUG66_18_18_6_6 : cFastB 18 18 6 84 18 18 = 91 := by decide +kernel
private theorem root_projectionUG66_18_18_6_6 : Nat.sqrt 91 = 9 := by decide +kernel
private theorem cm_projectionUG66_18_18_6_6 : buildCMid 18 18 6 84 (nmin (66 + 1) 18) 0 = cML_projectionUG66_18_18_6_6 := by decide +kernel
private theorem rl_projectionUG66_18_18_6_6 : buildRInf 6 91 200 1 = rIL_projectionUG66_18_18_6_6 := by decide +kernel
private theorem projectionUG66_18_18_6_6_0 : pluckerChunk 66 18 18 6 84 6 9 cML_projectionUG66_18_18_6_6 rIL_projectionUG66_18_18_6_6 91 26 76 0 0 = (64712, 675408) := by decide +kernel
private theorem projectionUG66_18_18_6_6_1 : pluckerChunk 66 18 18 6 84 6 9 cML_projectionUG66_18_18_6_6 rIL_projectionUG66_18_18_6_6 91 26 50 64712 675408 = (132221, 2543391) := by decide +kernel
private theorem projectionUG66_18_18_6_6_2 : pluckerChunk 66 18 18 6 84 6 9 cML_projectionUG66_18_18_6_6 rIL_projectionUG66_18_18_6_6 91 26 24 132221 2543391 = (143552, 3093699) := by decide +kernel
private theorem projectionUG66_18_18_6_6_3 : pluckerChunk 66 18 18 6 84 6 9 cML_projectionUG66_18_18_6_6 rIL_projectionUG66_18_18_6_6 91 24 0 143552 3093699 = (143552, 3093699) := by decide +kernel
theorem projectionUG66_18_18_6_6 : pluckerUGFast 66 18 18 6 84 6 = (143552, 3093699) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG66_18_18_6_6 root_projectionUG66_18_18_6_6 cm_projectionUG66_18_18_6_6 rl_projectionUG66_18_18_6_6
  rw [show 18 + 84 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, projectionUG66_18_18_6_6_0]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, projectionUG66_18_18_6_6_1]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, projectionUG66_18_18_6_6_2]
  exact projectionUG66_18_18_6_6_3
theorem projectionStats66_18_18_7 : triStatsFast 66 18 18 7 = (5568, 207976, 63080) := by decide +kernel

private theorem projectionRank48_66_18_18_7_0 : triRankChunk 48 18 18 7 67 0 0 = 79672 := by decide +kernel
theorem projectionRank48_66_18_18_7 : triRankFastB 48 66 18 18 7 = 79672 := by
  apply triRankFastB_of_chunk
  exact projectionRank48_66_18_18_7_0
private def cML_projectionUG66_18_18_7_0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 75, 81, 86, 90, 93, 95]
private def rIL_projectionUG66_18_18_7_0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90]
private theorem cMF_projectionUG66_18_18_7_0 : cFastB 18 18 7 84 18 18 = 96 := by decide +kernel
private theorem root_projectionUG66_18_18_7_0 : Nat.sqrt 96 = 9 := by decide +kernel
private theorem cm_projectionUG66_18_18_7_0 : buildCMid 18 18 7 84 (nmin (66 + 1) 18) 0 = cML_projectionUG66_18_18_7_0 := by decide +kernel
private theorem rl_projectionUG66_18_18_7_0 : buildRInf 0 96 200 1 = rIL_projectionUG66_18_18_7_0 := by decide +kernel
private theorem projectionUG66_18_18_7_0_0 : pluckerChunk 66 18 18 7 84 0 9 cML_projectionUG66_18_18_7_0 rIL_projectionUG66_18_18_7_0 96 26 76 0 0 = (76826, 268561) := by decide +kernel
private theorem projectionUG66_18_18_7_0_1 : pluckerChunk 66 18 18 7 84 0 9 cML_projectionUG66_18_18_7_0 rIL_projectionUG66_18_18_7_0 96 26 50 76826 268561 = (174115, 1980556) := by decide +kernel
private theorem projectionUG66_18_18_7_0_2 : pluckerChunk 66 18 18 7 84 0 9 cML_projectionUG66_18_18_7_0 rIL_projectionUG66_18_18_7_0 96 26 24 174115 1980556 = (207378, 3335220) := by decide +kernel
private theorem projectionUG66_18_18_7_0_3 : pluckerChunk 66 18 18 7 84 0 9 cML_projectionUG66_18_18_7_0 rIL_projectionUG66_18_18_7_0 96 24 0 207378 3335220 = (207808, 3360942) := by decide +kernel
theorem projectionUG66_18_18_7_0 : pluckerUGFast 66 18 18 7 84 0 = (207808, 3360942) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG66_18_18_7_0 root_projectionUG66_18_18_7_0 cm_projectionUG66_18_18_7_0 rl_projectionUG66_18_18_7_0
  rw [show 18 + 84 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, projectionUG66_18_18_7_0_0]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, projectionUG66_18_18_7_0_1]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, projectionUG66_18_18_7_0_2]
  exact projectionUG66_18_18_7_0_3
private def cML_projectionUG66_18_18_7_6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 75, 81, 86, 90, 93, 95]
private def rIL_projectionUG66_18_18_7_6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93]
private theorem cMF_projectionUG66_18_18_7_6 : cFastB 18 18 7 84 18 18 = 96 := by decide +kernel
private theorem root_projectionUG66_18_18_7_6 : Nat.sqrt 96 = 9 := by decide +kernel
private theorem cm_projectionUG66_18_18_7_6 : buildCMid 18 18 7 84 (nmin (66 + 1) 18) 0 = cML_projectionUG66_18_18_7_6 := by decide +kernel
private theorem rl_projectionUG66_18_18_7_6 : buildRInf 6 96 200 1 = rIL_projectionUG66_18_18_7_6 := by decide +kernel
private theorem projectionUG66_18_18_7_6_0 : pluckerChunk 66 18 18 7 84 6 9 cML_projectionUG66_18_18_7_6 rIL_projectionUG66_18_18_7_6 96 26 76 0 0 = (67249, 694453) := by decide +kernel
private theorem projectionUG66_18_18_7_6_1 : pluckerChunk 66 18 18 7 84 6 9 cML_projectionUG66_18_18_7_6 rIL_projectionUG66_18_18_7_6 96 26 50 67249 694453 = (139061, 2663459) := by decide +kernel
private theorem projectionUG66_18_18_7_6_2 : pluckerChunk 66 18 18 7 84 6 9 cML_projectionUG66_18_18_7_6 rIL_projectionUG66_18_18_7_6 96 26 24 139061 2663459 = (151402, 3259907) := by decide +kernel
private theorem projectionUG66_18_18_7_6_3 : pluckerChunk 66 18 18 7 84 6 9 cML_projectionUG66_18_18_7_6 rIL_projectionUG66_18_18_7_6 96 24 0 151402 3259907 = (151402, 3259907) := by decide +kernel
theorem projectionUG66_18_18_7_6 : pluckerUGFast 66 18 18 7 84 6 = (151402, 3259907) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG66_18_18_7_6 root_projectionUG66_18_18_7_6 cm_projectionUG66_18_18_7_6 rl_projectionUG66_18_18_7_6
  rw [show 18 + 84 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, projectionUG66_18_18_7_6_0]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, projectionUG66_18_18_7_6_1]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, projectionUG66_18_18_7_6_2]
  exact projectionUG66_18_18_7_6_3
private def cML_projectionUG66_18_18_7_7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 75, 81, 86, 90, 93, 95]
private def rIL_projectionUG66_18_18_7_7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85]
private theorem cMF_projectionUG66_18_18_7_7 : cFastB 18 18 7 84 18 18 = 96 := by decide +kernel
private theorem root_projectionUG66_18_18_7_7 : Nat.sqrt 96 = 9 := by decide +kernel
private theorem cm_projectionUG66_18_18_7_7 : buildCMid 18 18 7 84 (nmin (66 + 1) 18) 0 = cML_projectionUG66_18_18_7_7 := by decide +kernel
private theorem rl_projectionUG66_18_18_7_7 : buildRInf 7 96 200 1 = rIL_projectionUG66_18_18_7_7 := by decide +kernel
private theorem projectionUG66_18_18_7_7_0 : pluckerChunk 66 18 18 7 84 7 9 cML_projectionUG66_18_18_7_7 rIL_projectionUG66_18_18_7_7 96 26 76 0 0 = (65797, 748194) := by decide +kernel
private theorem projectionUG66_18_18_7_7_1 : pluckerChunk 66 18 18 7 84 7 9 cML_projectionUG66_18_18_7_7 rIL_projectionUG66_18_18_7_7 96 26 50 65797 748194 = (134775, 2713716) := by decide +kernel
private theorem projectionUG66_18_18_7_7_2 : pluckerChunk 66 18 18 7 84 7 9 cML_projectionUG66_18_18_7_7 rIL_projectionUG66_18_18_7_7 96 26 24 134775 2713716 = (145423, 3237217) := by decide +kernel
private theorem projectionUG66_18_18_7_7_3 : pluckerChunk 66 18 18 7 84 7 9 cML_projectionUG66_18_18_7_7 rIL_projectionUG66_18_18_7_7 96 24 0 145423 3237217 = (145423, 3237217) := by decide +kernel
theorem projectionUG66_18_18_7_7 : pluckerUGFast 66 18 18 7 84 7 = (145423, 3237217) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG66_18_18_7_7 root_projectionUG66_18_18_7_7 cm_projectionUG66_18_18_7_7 rl_projectionUG66_18_18_7_7
  rw [show 18 + 84 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, projectionUG66_18_18_7_7_0]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, projectionUG66_18_18_7_7_1]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, projectionUG66_18_18_7_7_2]
  exact projectionUG66_18_18_7_7_3
private def cML_projectionUG66_18_18_7_9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 75, 81, 86, 90, 93, 95]
private def rIL_projectionUG66_18_18_7_9 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90]
private theorem cMF_projectionUG66_18_18_7_9 : cFastB 18 18 7 84 18 18 = 96 := by decide +kernel
private theorem root_projectionUG66_18_18_7_9 : Nat.sqrt 96 = 9 := by decide +kernel
private theorem cm_projectionUG66_18_18_7_9 : buildCMid 18 18 7 84 (nmin (66 + 1) 18) 0 = cML_projectionUG66_18_18_7_9 := by decide +kernel
private theorem rl_projectionUG66_18_18_7_9 : buildRInf 9 96 200 1 = rIL_projectionUG66_18_18_7_9 := by decide +kernel
private theorem projectionUG66_18_18_7_9_0 : pluckerChunk 66 18 18 7 84 9 9 cML_projectionUG66_18_18_7_9 rIL_projectionUG66_18_18_7_9 96 26 76 0 0 = (62979, 844164) := by decide +kernel
private theorem projectionUG66_18_18_7_9_1 : pluckerChunk 66 18 18 7 84 9 9 cML_projectionUG66_18_18_7_9 rIL_projectionUG66_18_18_7_9 96 26 50 62979 844164 = (126731, 2785246) := by decide +kernel
private theorem projectionUG66_18_18_7_9_2 : pluckerChunk 66 18 18 7 84 9 9 cML_projectionUG66_18_18_7_9 rIL_projectionUG66_18_18_7_9 96 26 24 126731 2785246 = (134622, 3185385) := by decide +kernel
private theorem projectionUG66_18_18_7_9_3 : pluckerChunk 66 18 18 7 84 9 9 cML_projectionUG66_18_18_7_9 rIL_projectionUG66_18_18_7_9 96 24 0 134622 3185385 = (134622, 3185385) := by decide +kernel
theorem projectionUG66_18_18_7_9 : pluckerUGFast 66 18 18 7 84 9 = (134622, 3185385) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG66_18_18_7_9 root_projectionUG66_18_18_7_9 cm_projectionUG66_18_18_7_9 rl_projectionUG66_18_18_7_9
  rw [show 18 + 84 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, projectionUG66_18_18_7_9_0]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, projectionUG66_18_18_7_9_1]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, projectionUG66_18_18_7_9_2]
  exact projectionUG66_18_18_7_9_3
theorem projectionStats67_20_20_8 : triStatsFast 67 20 20 8 = (6786, 260052, 85626) := by decide +kernel

private theorem projectionRank49_67_20_20_8_0 : triRankChunk 49 20 20 8 68 0 0 = 98324 := by decide +kernel
theorem projectionRank49_67_20_20_8 : triRankFastB 49 67 20 20 8 = 98324 := by
  apply triRankFastB_of_chunk
  exact projectionRank49_67_20_20_8_0
private def cML_projectionUG67_20_20_8_0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 89, 96, 102, 107, 111, 114, 116]
private def rIL_projectionUG67_20_20_8_0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110]
private theorem cMF_projectionUG67_20_20_8_0 : cFastB 20 20 8 87 20 20 = 117 := by decide +kernel
private theorem root_projectionUG67_20_20_8_0 : Nat.sqrt 117 = 10 := by decide +kernel
private theorem cm_projectionUG67_20_20_8_0 : buildCMid 20 20 8 87 (nmin (67 + 1) 20) 0 = cML_projectionUG67_20_20_8_0 := by decide +kernel
private theorem rl_projectionUG67_20_20_8_0 : buildRInf 0 117 200 1 = rIL_projectionUG67_20_20_8_0 := by decide +kernel
private theorem projectionUG67_20_20_8_0_0 : pluckerChunk 67 20 20 8 87 0 10 cML_projectionUG67_20_20_8_0 rIL_projectionUG67_20_20_8_0 117 26 81 0 0 = (85945, 275064) := by decide +kernel
private theorem projectionUG67_20_20_8_0_1 : pluckerChunk 67 20 20 8 87 0 10 cML_projectionUG67_20_20_8_0 rIL_projectionUG67_20_20_8_0 117 26 55 85945 275064 = (211034, 2229660) := by decide +kernel
private theorem projectionUG67_20_20_8_0_2 : pluckerChunk 67 20 20 8 87 0 10 cML_projectionUG67_20_20_8_0 rIL_projectionUG67_20_20_8_0 117 26 29 211034 2229660 = (258449, 4073015) := by decide +kernel
private theorem projectionUG67_20_20_8_0_3 : pluckerChunk 67 20 20 8 87 0 10 cML_projectionUG67_20_20_8_0 rIL_projectionUG67_20_20_8_0 117 26 3 258449 4073015 = (259884, 4156234) := by decide +kernel
private theorem projectionUG67_20_20_8_0_4 : pluckerChunk 67 20 20 8 87 0 10 cML_projectionUG67_20_20_8_0 rIL_projectionUG67_20_20_8_0 117 3 0 259884 4156234 = (259884, 4156234) := by decide +kernel
theorem projectionUG67_20_20_8_0 : pluckerUGFast 67 20 20 8 87 0 = (259884, 4156234) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG67_20_20_8_0 root_projectionUG67_20_20_8_0 cm_projectionUG67_20_20_8_0 rl_projectionUG67_20_20_8_0
  rw [show 20 + 87 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, projectionUG67_20_20_8_0_0]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, projectionUG67_20_20_8_0_1]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, projectionUG67_20_20_8_0_2]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, projectionUG67_20_20_8_0_3]
  exact projectionUG67_20_20_8_0_4
private def cML_projectionUG67_20_20_8_1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 89, 96, 102, 107, 111, 114, 116]
private def rIL_projectionUG67_20_20_8_1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107]
private theorem cMF_projectionUG67_20_20_8_1 : cFastB 20 20 8 87 20 20 = 117 := by decide +kernel
private theorem root_projectionUG67_20_20_8_1 : Nat.sqrt 117 = 10 := by decide +kernel
private theorem cm_projectionUG67_20_20_8_1 : buildCMid 20 20 8 87 (nmin (67 + 1) 20) 0 = cML_projectionUG67_20_20_8_1 := by decide +kernel
private theorem rl_projectionUG67_20_20_8_1 : buildRInf 1 117 200 1 = rIL_projectionUG67_20_20_8_1 := by decide +kernel
private theorem projectionUG67_20_20_8_1_0 : pluckerChunk 67 20 20 8 87 1 10 cML_projectionUG67_20_20_8_1 rIL_projectionUG67_20_20_8_1 117 26 81 0 0 = (84219, 363817) := by decide +kernel
private theorem projectionUG67_20_20_8_1_1 : pluckerChunk 67 20 20 8 87 1 10 cML_projectionUG67_20_20_8_1 rIL_projectionUG67_20_20_8_1 117 26 55 84219 363817 = (202187, 2467308) := by decide +kernel
private theorem projectionUG67_20_20_8_1_2 : pluckerChunk 67 20 20 8 87 1 10 cML_projectionUG67_20_20_8_1 rIL_projectionUG67_20_20_8_1 117 26 29 202187 2467308 = (242339, 4110270) := by decide +kernel
private theorem projectionUG67_20_20_8_1_3 : pluckerChunk 67 20 20 8 87 1 10 cML_projectionUG67_20_20_8_1 rIL_projectionUG67_20_20_8_1 117 26 3 242339 4110270 = (242888, 4143363) := by decide +kernel
private theorem projectionUG67_20_20_8_1_4 : pluckerChunk 67 20 20 8 87 1 10 cML_projectionUG67_20_20_8_1 rIL_projectionUG67_20_20_8_1 117 3 0 242888 4143363 = (242888, 4143363) := by decide +kernel
theorem projectionUG67_20_20_8_1 : pluckerUGFast 67 20 20 8 87 1 = (242888, 4143363) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG67_20_20_8_1 root_projectionUG67_20_20_8_1 cm_projectionUG67_20_20_8_1 rl_projectionUG67_20_20_8_1
  rw [show 20 + 87 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, projectionUG67_20_20_8_1_0]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, projectionUG67_20_20_8_1_1]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, projectionUG67_20_20_8_1_2]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, projectionUG67_20_20_8_1_3]
  exact projectionUG67_20_20_8_1_4
private def cML_projectionUG67_20_20_8_4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 89, 96, 102, 107, 111, 114, 116]
private def rIL_projectionUG67_20_20_8_4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114]
private theorem cMF_projectionUG67_20_20_8_4 : cFastB 20 20 8 87 20 20 = 117 := by decide +kernel
private theorem root_projectionUG67_20_20_8_4 : Nat.sqrt 117 = 10 := by decide +kernel
private theorem cm_projectionUG67_20_20_8_4 : buildCMid 20 20 8 87 (nmin (67 + 1) 20) 0 = cML_projectionUG67_20_20_8_4 := by decide +kernel
private theorem rl_projectionUG67_20_20_8_4 : buildRInf 4 117 200 1 = rIL_projectionUG67_20_20_8_4 := by decide +kernel
private theorem projectionUG67_20_20_8_4_0 : pluckerChunk 67 20 20 8 87 4 10 cML_projectionUG67_20_20_8_4 rIL_projectionUG67_20_20_8_4 117 26 81 0 0 = (79178, 601410) := by decide +kernel
private theorem projectionUG67_20_20_8_4_1 : pluckerChunk 67 20 20 8 87 4 10 cML_projectionUG67_20_20_8_4 rIL_projectionUG67_20_20_8_4 117 26 55 79178 601410 = (180800, 2939247) := by decide +kernel
private theorem projectionUG67_20_20_8_4_2 : pluckerChunk 67 20 20 8 87 4 10 cML_projectionUG67_20_20_8_4 rIL_projectionUG67_20_20_8_4 117 26 29 180800 2939247 = (206024, 4077469) := by decide +kernel
private theorem projectionUG67_20_20_8_4_3 : pluckerChunk 67 20 20 8 87 4 10 cML_projectionUG67_20_20_8_4 rIL_projectionUG67_20_20_8_4 117 26 3 206024 4077469 = (206024, 4077469) := by decide +kernel
private theorem projectionUG67_20_20_8_4_4 : pluckerChunk 67 20 20 8 87 4 10 cML_projectionUG67_20_20_8_4 rIL_projectionUG67_20_20_8_4 117 3 0 206024 4077469 = (206024, 4077469) := by decide +kernel
theorem projectionUG67_20_20_8_4 : pluckerUGFast 67 20 20 8 87 4 = (206024, 4077469) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG67_20_20_8_4 root_projectionUG67_20_20_8_4 cm_projectionUG67_20_20_8_4 rl_projectionUG67_20_20_8_4
  rw [show 20 + 87 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, projectionUG67_20_20_8_4_0]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, projectionUG67_20_20_8_4_1]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, projectionUG67_20_20_8_4_2]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, projectionUG67_20_20_8_4_3]
  exact projectionUG67_20_20_8_4_4
private def cML_projectionUG67_20_20_8_5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 89, 96, 102, 107, 111, 114, 116]
private def rIL_projectionUG67_20_20_8_5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111]
private theorem cMF_projectionUG67_20_20_8_5 : cFastB 20 20 8 87 20 20 = 117 := by decide +kernel
private theorem root_projectionUG67_20_20_8_5 : Nat.sqrt 117 = 10 := by decide +kernel
private theorem cm_projectionUG67_20_20_8_5 : buildCMid 20 20 8 87 (nmin (67 + 1) 20) 0 = cML_projectionUG67_20_20_8_5 := by decide +kernel
private theorem rl_projectionUG67_20_20_8_5 : buildRInf 5 117 200 1 = rIL_projectionUG67_20_20_8_5 := by decide +kernel
private theorem projectionUG67_20_20_8_5_0 : pluckerChunk 67 20 20 8 87 5 10 cML_projectionUG67_20_20_8_5 rIL_projectionUG67_20_20_8_5 117 26 81 0 0 = (77545, 671479) := by decide +kernel
private theorem projectionUG67_20_20_8_5_1 : pluckerChunk 67 20 20 8 87 5 10 cML_projectionUG67_20_20_8_5 rIL_projectionUG67_20_20_8_5 117 26 55 77545 671479 = (174897, 3043077) := by decide +kernel
private theorem projectionUG67_20_20_8_5_2 : pluckerChunk 67 20 20 8 87 5 10 cML_projectionUG67_20_20_8_5 rIL_projectionUG67_20_20_8_5 117 26 29 174897 3043077 = (196756, 4051697) := by decide +kernel
private theorem projectionUG67_20_20_8_5_3 : pluckerChunk 67 20 20 8 87 5 10 cML_projectionUG67_20_20_8_5 rIL_projectionUG67_20_20_8_5 117 26 3 196756 4051697 = (196756, 4051697) := by decide +kernel
private theorem projectionUG67_20_20_8_5_4 : pluckerChunk 67 20 20 8 87 5 10 cML_projectionUG67_20_20_8_5 rIL_projectionUG67_20_20_8_5 117 3 0 196756 4051697 = (196756, 4051697) := by decide +kernel
theorem projectionUG67_20_20_8_5 : pluckerUGFast 67 20 20 8 87 5 = (196756, 4051697) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG67_20_20_8_5 root_projectionUG67_20_20_8_5 cm_projectionUG67_20_20_8_5 rl_projectionUG67_20_20_8_5
  rw [show 20 + 87 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, projectionUG67_20_20_8_5_0]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, projectionUG67_20_20_8_5_1]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, projectionUG67_20_20_8_5_2]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, projectionUG67_20_20_8_5_3]
  exact projectionUG67_20_20_8_5_4
theorem projectionStats67_21_21_9 : triStatsFast 67 21 21 9 = (7475, 288210, 99745) := by decide +kernel

private theorem projectionRank49_67_21_21_9_0 : triRankChunk 49 21 21 9 68 0 0 = 107396 := by decide +kernel
theorem projectionRank49_67_21_21_9 : triRankFastB 49 67 21 21 9 = 107396 := by
  apply triRankFastB_of_chunk
  exact projectionRank49_67_21_21_9_0
private def cML_projectionUG67_21_21_9_0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 94, 102, 109, 115, 120, 124, 127, 129]
private def rIL_projectionUG67_21_21_9_0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121]
private theorem cMF_projectionUG67_21_21_9_0 : cFastB 21 21 9 88 21 21 = 130 := by decide +kernel
private theorem root_projectionUG67_21_21_9_0 : Nat.sqrt 130 = 11 := by decide +kernel
private theorem cm_projectionUG67_21_21_9_0 : buildCMid 21 21 9 88 (nmin (67 + 1) 21) 0 = cML_projectionUG67_21_21_9_0 := by decide +kernel
private theorem rl_projectionUG67_21_21_9_0 : buildRInf 0 130 200 1 = rIL_projectionUG67_21_21_9_0 := by decide +kernel
private theorem projectionUG67_21_21_9_0_0 : pluckerChunk 67 21 21 9 88 0 11 cML_projectionUG67_21_21_9_0 rIL_projectionUG67_21_21_9_0 130 26 83 0 0 = (89740, 275684) := by decide +kernel
private theorem projectionUG67_21_21_9_0_1 : pluckerChunk 67 21 21 9 88 0 11 cML_projectionUG67_21_21_9_0 rIL_projectionUG67_21_21_9_0 130 26 57 89740 275684 = (230790, 2333980) := by decide +kernel
private theorem projectionUG67_21_21_9_0_2 : pluckerChunk 67 21 21 9 88 0 11 cML_projectionUG67_21_21_9_0 rIL_projectionUG67_21_21_9_0 130 26 31 230790 2333980 = (286044, 4418325) := by decide +kernel
private theorem projectionUG67_21_21_9_0_3 : pluckerChunk 67 21 21 9 88 0 11 cML_projectionUG67_21_21_9_0 rIL_projectionUG67_21_21_9_0 130 26 5 286044 4418325 = (288154, 4538393) := by decide +kernel
private theorem projectionUG67_21_21_9_0_4 : pluckerChunk 67 21 21 9 88 0 11 cML_projectionUG67_21_21_9_0 rIL_projectionUG67_21_21_9_0 130 5 0 288154 4538393 = (288154, 4538393) := by decide +kernel
theorem projectionUG67_21_21_9_0 : pluckerUGFast 67 21 21 9 88 0 = (288154, 4538393) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG67_21_21_9_0 root_projectionUG67_21_21_9_0 cm_projectionUG67_21_21_9_0 rl_projectionUG67_21_21_9_0
  rw [show 21 + 88 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, projectionUG67_21_21_9_0_0]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, projectionUG67_21_21_9_0_1]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, projectionUG67_21_21_9_0_2]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, projectionUG67_21_21_9_0_3]
  exact projectionUG67_21_21_9_0_4
private def cML_projectionUG67_21_21_9_1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 94, 102, 109, 115, 120, 124, 127, 129]
private def rIL_projectionUG67_21_21_9_1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129]
private theorem cMF_projectionUG67_21_21_9_1 : cFastB 21 21 9 88 21 21 = 130 := by decide +kernel
private theorem root_projectionUG67_21_21_9_1 : Nat.sqrt 130 = 11 := by decide +kernel
private theorem cm_projectionUG67_21_21_9_1 : buildCMid 21 21 9 88 (nmin (67 + 1) 21) 0 = cML_projectionUG67_21_21_9_1 := by decide +kernel
private theorem rl_projectionUG67_21_21_9_1 : buildRInf 1 130 200 1 = rIL_projectionUG67_21_21_9_1 := by decide +kernel
private theorem projectionUG67_21_21_9_1_0 : pluckerChunk 67 21 21 9 88 1 11 cML_projectionUG67_21_21_9_1 rIL_projectionUG67_21_21_9_1 130 26 83 0 0 = (88011, 365002) := by decide +kernel
private theorem projectionUG67_21_21_9_1_1 : pluckerChunk 67 21 21 9 88 1 11 cML_projectionUG67_21_21_9_1 rIL_projectionUG67_21_21_9_1 130 26 57 88011 365002 = (221290, 2596472) := by decide +kernel
private theorem projectionUG67_21_21_9_1_2 : pluckerChunk 67 21 21 9 88 1 11 cML_projectionUG67_21_21_9_1 rIL_projectionUG67_21_21_9_1 130 26 31 221290 2596472 = (268371, 4471147) := by decide +kernel
private theorem projectionUG67_21_21_9_1_3 : pluckerChunk 67 21 21 9 88 1 11 cML_projectionUG67_21_21_9_1 rIL_projectionUG67_21_21_9_1 130 26 5 268371 4471147 = (269285, 4525208) := by decide +kernel
private theorem projectionUG67_21_21_9_1_4 : pluckerChunk 67 21 21 9 88 1 11 cML_projectionUG67_21_21_9_1 rIL_projectionUG67_21_21_9_1 130 5 0 269285 4525208 = (269285, 4525208) := by decide +kernel
theorem projectionUG67_21_21_9_1 : pluckerUGFast 67 21 21 9 88 1 = (269285, 4525208) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG67_21_21_9_1 root_projectionUG67_21_21_9_1 cm_projectionUG67_21_21_9_1 rl_projectionUG67_21_21_9_1
  rw [show 21 + 88 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, projectionUG67_21_21_9_1_0]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, projectionUG67_21_21_9_1_1]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, projectionUG67_21_21_9_1_2]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, projectionUG67_21_21_9_1_3]
  exact projectionUG67_21_21_9_1_4
private def cML_projectionUG67_21_21_9_2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 94, 102, 109, 115, 120, 124, 127, 129]
private def rIL_projectionUG67_21_21_9_2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123]
private theorem cMF_projectionUG67_21_21_9_2 : cFastB 21 21 9 88 21 21 = 130 := by decide +kernel
private theorem root_projectionUG67_21_21_9_2 : Nat.sqrt 130 = 11 := by decide +kernel
private theorem cm_projectionUG67_21_21_9_2 : buildCMid 21 21 9 88 (nmin (67 + 1) 21) 0 = cML_projectionUG67_21_21_9_2 := by decide +kernel
private theorem rl_projectionUG67_21_21_9_2 : buildRInf 2 130 200 1 = rIL_projectionUG67_21_21_9_2 := by decide +kernel
private theorem projectionUG67_21_21_9_2_0 : pluckerChunk 67 21 21 9 88 2 11 cML_projectionUG67_21_21_9_2 rIL_projectionUG67_21_21_9_2 130 26 83 0 0 = (86285, 450560) := by decide +kernel
private theorem projectionUG67_21_21_9_2_1 : pluckerChunk 67 21 21 9 88 2 11 cML_projectionUG67_21_21_9_2 rIL_projectionUG67_21_21_9_2 130 26 57 86285 450560 = (212734, 2810467) := by decide +kernel
private theorem projectionUG67_21_21_9_2_2 : pluckerChunk 67 21 21 9 88 2 11 cML_projectionUG67_21_21_9_2 rIL_projectionUG67_21_21_9_2 130 26 31 212734 2810467 = (253050, 4485292) := by decide +kernel
private theorem projectionUG67_21_21_9_2_3 : pluckerChunk 67 21 21 9 88 2 11 cML_projectionUG67_21_21_9_2 rIL_projectionUG67_21_21_9_2 130 26 5 253050 4485292 = (253371, 4504974) := by decide +kernel
private theorem projectionUG67_21_21_9_2_4 : pluckerChunk 67 21 21 9 88 2 11 cML_projectionUG67_21_21_9_2 rIL_projectionUG67_21_21_9_2 130 5 0 253371 4504974 = (253371, 4504974) := by decide +kernel
theorem projectionUG67_21_21_9_2 : pluckerUGFast 67 21 21 9 88 2 = (253371, 4504974) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG67_21_21_9_2 root_projectionUG67_21_21_9_2 cm_projectionUG67_21_21_9_2 rl_projectionUG67_21_21_9_2
  rw [show 21 + 88 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, projectionUG67_21_21_9_2_0]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, projectionUG67_21_21_9_2_1]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, projectionUG67_21_21_9_2_2]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, projectionUG67_21_21_9_2_3]
  exact projectionUG67_21_21_9_2_4

end Koala7000.MiddleBanks
