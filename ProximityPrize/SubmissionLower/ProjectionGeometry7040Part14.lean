import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part13
import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks
open Koala7000.MiddleBanks

theorem projectionStats86_25_25_9 : triStatsFast 86 25 25 9 = (12665, 621010, 197530) := by decide +kernel

private theorem projectionRank63_86_25_25_9_0 : triRankChunk 63 25 25 9 70 17 0 = 191404 := by decide +kernel
private theorem projectionRank63_86_25_25_9_1 : triRankChunk 63 25 25 9 17 0 191404 = 236749 := by decide +kernel
theorem projectionRank63_86_25_25_9 : triRankFastB 63 86 25 25 9 = 236749 := by
  apply triRankFastB_of_chunk
  rw [show 86 + 1 = 70 + 17 by decide, triRankChunk_add, Nat.zero_add, projectionRank63_86_25_25_9_0]
  exact projectionRank63_86_25_25_9_1
private def cML_projectionUG86_25_25_9_1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 125, 134, 142, 149, 155, 160, 164, 167, 169]
private def rIL_projectionUG86_25_25_9_1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166]
private theorem cMF_projectionUG86_25_25_9_1 : cFastB 25 25 9 111 25 25 = 170 := by decide +kernel
private theorem root_projectionUG86_25_25_9_1 : Nat.sqrt 170 = 13 := by decide +kernel
private theorem cm_projectionUG86_25_25_9_1 : buildCMid 25 25 9 111 (nmin (86 + 1) 25) 0 = cML_projectionUG86_25_25_9_1 := by decide +kernel
private theorem rl_projectionUG86_25_25_9_1 : buildRInf 1 170 200 1 = rIL_projectionUG86_25_25_9_1 := by decide +kernel
private theorem projectionUG86_25_25_9_1_0 : pluckerChunk 86 25 25 9 111 1 13 cML_projectionUG86_25_25_9_1 rIL_projectionUG86_25_25_9_1 170 26 110 0 0 = (125166, 491616) := by decide +kernel
private theorem projectionUG86_25_25_9_1_1 : pluckerChunk 86 25 25 9 111 1 13 cML_projectionUG86_25_25_9_1 rIL_projectionUG86_25_25_9_1 170 26 84 125166 491616 = (389557, 4201876) := by decide +kernel
private theorem projectionUG86_25_25_9_1_2 : pluckerChunk 86 25 25 9 111 1 13 cML_projectionUG86_25_25_9_1 rIL_projectionUG86_25_25_9_1 170 26 58 389557 4201876 = (543477, 10053891) := by decide +kernel
private theorem projectionUG86_25_25_9_1_3 : pluckerChunk 86 25 25 9 111 1 13 cML_projectionUG86_25_25_9_1 rIL_projectionUG86_25_25_9_1 170 26 32 543477 10053891 = (586746, 12682164) := by decide +kernel
private theorem projectionUG86_25_25_9_1_4 : pluckerChunk 86 25 25 9 111 1 13 cML_projectionUG86_25_25_9_1 rIL_projectionUG86_25_25_9_1 170 26 6 586746 12682164 = (586912, 12695677) := by decide +kernel
private theorem projectionUG86_25_25_9_1_5 : pluckerChunk 86 25 25 9 111 1 13 cML_projectionUG86_25_25_9_1 rIL_projectionUG86_25_25_9_1 170 6 0 586912 12695677 = (586912, 12695677) := by decide +kernel
theorem projectionUG86_25_25_9_1 : pluckerUGFast 86 25 25 9 111 1 = (586912, 12695677) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG86_25_25_9_1 root_projectionUG86_25_25_9_1 cm_projectionUG86_25_25_9_1 rl_projectionUG86_25_25_9_1
  rw [show 25 + 111 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, projectionUG86_25_25_9_1_0]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, projectionUG86_25_25_9_1_1]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, projectionUG86_25_25_9_1_2]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, projectionUG86_25_25_9_1_3]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, projectionUG86_25_25_9_1_4]
  exact projectionUG86_25_25_9_1_5
private def cML_projectionUG86_25_25_9_2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 125, 134, 142, 149, 155, 160, 164, 167, 169]
private def rIL_projectionUG86_25_25_9_2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160]
private theorem cMF_projectionUG86_25_25_9_2 : cFastB 25 25 9 111 25 25 = 170 := by decide +kernel
private theorem root_projectionUG86_25_25_9_2 : Nat.sqrt 170 = 13 := by decide +kernel
private theorem cm_projectionUG86_25_25_9_2 : buildCMid 25 25 9 111 (nmin (86 + 1) 25) 0 = cML_projectionUG86_25_25_9_2 := by decide +kernel
private theorem rl_projectionUG86_25_25_9_2 : buildRInf 2 170 200 1 = rIL_projectionUG86_25_25_9_2 := by decide +kernel
private theorem projectionUG86_25_25_9_2_0 : pluckerChunk 86 25 25 9 111 2 13 cML_projectionUG86_25_25_9_2 rIL_projectionUG86_25_25_9_2 170 26 110 0 0 = (123440, 610634) := by decide +kernel
private theorem projectionUG86_25_25_9_2_1 : pluckerChunk 86 25 25 9 111 2 13 cML_projectionUG86_25_25_9_2 rIL_projectionUG86_25_25_9_2 170 26 84 123440 610634 = (379500, 4664879) := by decide +kernel
private theorem projectionUG86_25_25_9_2_2 : pluckerChunk 86 25 25 9 111 2 13 cML_projectionUG86_25_25_9_2 rIL_projectionUG86_25_25_9_2 170 26 58 379500 4664879 = (523514, 10454702) := by decide +kernel
private theorem projectionUG86_25_25_9_2_3 : pluckerChunk 86 25 25 9 111 2 13 cML_projectionUG86_25_25_9_2 rIL_projectionUG86_25_25_9_2 170 26 32 523514 10454702 = (558732, 12654250) := by decide +kernel
private theorem projectionUG86_25_25_9_2_4 : pluckerChunk 86 25 25 9 111 2 13 cML_projectionUG86_25_25_9_2 rIL_projectionUG86_25_25_9_2 170 26 6 558732 12654250 = (558742, 12655095) := by decide +kernel
private theorem projectionUG86_25_25_9_2_5 : pluckerChunk 86 25 25 9 111 2 13 cML_projectionUG86_25_25_9_2 rIL_projectionUG86_25_25_9_2 170 6 0 558742 12655095 = (558742, 12655095) := by decide +kernel
theorem projectionUG86_25_25_9_2 : pluckerUGFast 86 25 25 9 111 2 = (558742, 12655095) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG86_25_25_9_2 root_projectionUG86_25_25_9_2 cm_projectionUG86_25_25_9_2 rl_projectionUG86_25_25_9_2
  rw [show 25 + 111 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, projectionUG86_25_25_9_2_0]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, projectionUG86_25_25_9_2_1]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, projectionUG86_25_25_9_2_2]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, projectionUG86_25_25_9_2_3]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, projectionUG86_25_25_9_2_4]
  exact projectionUG86_25_25_9_2_5
private def cML_projectionUG86_25_25_9_3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 125, 134, 142, 149, 155, 160, 164, 167, 169]
private def rIL_projectionUG86_25_25_9_3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164]
private theorem cMF_projectionUG86_25_25_9_3 : cFastB 25 25 9 111 25 25 = 170 := by decide +kernel
private theorem root_projectionUG86_25_25_9_3 : Nat.sqrt 170 = 13 := by decide +kernel
private theorem cm_projectionUG86_25_25_9_3 : buildCMid 25 25 9 111 (nmin (86 + 1) 25) 0 = cML_projectionUG86_25_25_9_3 := by decide +kernel
private theorem rl_projectionUG86_25_25_9_3 : buildRInf 3 170 200 1 = rIL_projectionUG86_25_25_9_3 := by decide +kernel
private theorem projectionUG86_25_25_9_3_0 : pluckerChunk 86 25 25 9 111 3 13 cML_projectionUG86_25_25_9_3 rIL_projectionUG86_25_25_9_3 170 26 110 0 0 = (121728, 725204) := by decide +kernel
private theorem projectionUG86_25_25_9_3_1 : pluckerChunk 86 25 25 9 111 3 13 cML_projectionUG86_25_25_9_3 rIL_projectionUG86_25_25_9_3 170 26 84 121728 725204 = (370191, 5069892) := by decide +kernel
private theorem projectionUG86_25_25_9_3_2 : pluckerChunk 86 25 25 9 111 3 13 cML_projectionUG86_25_25_9_3 rIL_projectionUG86_25_25_9_3 170 26 58 370191 5069892 = (505547, 10770223) := by decide +kernel
private theorem projectionUG86_25_25_9_3_3 : pluckerChunk 86 25 25 9 111 3 13 cML_projectionUG86_25_25_9_3 rIL_projectionUG86_25_25_9_3 170 26 32 505547 10770223 = (534262, 12606105) := by decide +kernel
private theorem projectionUG86_25_25_9_3_4 : pluckerChunk 86 25 25 9 111 3 13 cML_projectionUG86_25_25_9_3 rIL_projectionUG86_25_25_9_3 170 26 6 534262 12606105 = (534262, 12606105) := by decide +kernel
private theorem projectionUG86_25_25_9_3_5 : pluckerChunk 86 25 25 9 111 3 13 cML_projectionUG86_25_25_9_3 rIL_projectionUG86_25_25_9_3 170 6 0 534262 12606105 = (534262, 12606105) := by decide +kernel
theorem projectionUG86_25_25_9_3 : pluckerUGFast 86 25 25 9 111 3 = (534262, 12606105) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG86_25_25_9_3 root_projectionUG86_25_25_9_3 cm_projectionUG86_25_25_9_3 rl_projectionUG86_25_25_9_3
  rw [show 25 + 111 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, projectionUG86_25_25_9_3_0]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, projectionUG86_25_25_9_3_1]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, projectionUG86_25_25_9_3_2]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, projectionUG86_25_25_9_3_3]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, projectionUG86_25_25_9_3_4]
  exact projectionUG86_25_25_9_3_5
private def cML_projectionUG86_25_25_9_4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 125, 134, 142, 149, 155, 160, 164, 167, 169]
private def rIL_projectionUG86_25_25_9_4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166]
private theorem cMF_projectionUG86_25_25_9_4 : cFastB 25 25 9 111 25 25 = 170 := by decide +kernel
private theorem root_projectionUG86_25_25_9_4 : Nat.sqrt 170 = 13 := by decide +kernel
private theorem cm_projectionUG86_25_25_9_4 : buildCMid 25 25 9 111 (nmin (86 + 1) 25) 0 = cML_projectionUG86_25_25_9_4 := by decide +kernel
private theorem rl_projectionUG86_25_25_9_4 : buildRInf 4 170 200 1 = rIL_projectionUG86_25_25_9_4 := by decide +kernel
private theorem projectionUG86_25_25_9_4_0 : pluckerChunk 86 25 25 9 111 4 13 cML_projectionUG86_25_25_9_4 rIL_projectionUG86_25_25_9_4 170 26 110 0 0 = (120030, 835400) := by decide +kernel
private theorem projectionUG86_25_25_9_4_1 : pluckerChunk 86 25 25 9 111 4 13 cML_projectionUG86_25_25_9_4 rIL_projectionUG86_25_25_9_4 170 26 84 120030 835400 = (361512, 5427470) := by decide +kernel
private theorem projectionUG86_25_25_9_4_2 : pluckerChunk 86 25 25 9 111 4 13 cML_projectionUG86_25_25_9_4 rIL_projectionUG86_25_25_9_4 170 26 58 361512 5427470 = (489172, 11020395) := by decide +kernel
private theorem projectionUG86_25_25_9_4_3 : pluckerChunk 86 25 25 9 111 4 13 cML_projectionUG86_25_25_9_4 rIL_projectionUG86_25_25_9_4 170 26 32 489172 11020395 = (512632, 12551870) := by decide +kernel
private theorem projectionUG86_25_25_9_4_4 : pluckerChunk 86 25 25 9 111 4 13 cML_projectionUG86_25_25_9_4 rIL_projectionUG86_25_25_9_4 170 26 6 512632 12551870 = (512632, 12551870) := by decide +kernel
private theorem projectionUG86_25_25_9_4_5 : pluckerChunk 86 25 25 9 111 4 13 cML_projectionUG86_25_25_9_4 rIL_projectionUG86_25_25_9_4 170 6 0 512632 12551870 = (512632, 12551870) := by decide +kernel
theorem projectionUG86_25_25_9_4 : pluckerUGFast 86 25 25 9 111 4 = (512632, 12551870) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG86_25_25_9_4 root_projectionUG86_25_25_9_4 cm_projectionUG86_25_25_9_4 rl_projectionUG86_25_25_9_4
  rw [show 25 + 111 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, projectionUG86_25_25_9_4_0]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, projectionUG86_25_25_9_4_1]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, projectionUG86_25_25_9_4_2]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, projectionUG86_25_25_9_4_3]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, projectionUG86_25_25_9_4_4]
  exact projectionUG86_25_25_9_4_5
private def cML_projectionUG86_25_25_9_5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 125, 134, 142, 149, 155, 160, 164, 167, 169]
private def rIL_projectionUG86_25_25_9_5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165]
private theorem cMF_projectionUG86_25_25_9_5 : cFastB 25 25 9 111 25 25 = 170 := by decide +kernel
private theorem root_projectionUG86_25_25_9_5 : Nat.sqrt 170 = 13 := by decide +kernel
private theorem cm_projectionUG86_25_25_9_5 : buildCMid 25 25 9 111 (nmin (86 + 1) 25) 0 = cML_projectionUG86_25_25_9_5 := by decide +kernel
private theorem rl_projectionUG86_25_25_9_5 : buildRInf 5 170 200 1 = rIL_projectionUG86_25_25_9_5 := by decide +kernel
private theorem projectionUG86_25_25_9_5_0 : pluckerChunk 86 25 25 9 111 5 13 cML_projectionUG86_25_25_9_5 rIL_projectionUG86_25_25_9_5 170 26 110 0 0 = (118335, 942005) := by decide +kernel
private theorem projectionUG86_25_25_9_5_1 : pluckerChunk 86 25 25 9 111 5 13 cML_projectionUG86_25_25_9_5 rIL_projectionUG86_25_25_9_5 170 26 84 118335 942005 = (353380, 5745035) := by decide +kernel
private theorem projectionUG86_25_25_9_5_2 : pluckerChunk 86 25 25 9 111 5 13 cML_projectionUG86_25_25_9_5 rIL_projectionUG86_25_25_9_5 170 26 58 353380 5745035 = (474150, 11218100) := by decide +kernel
private theorem projectionUG86_25_25_9_5_3 : pluckerChunk 86 25 25 9 111 5 13 cML_projectionUG86_25_25_9_5 rIL_projectionUG86_25_25_9_5 170 26 32 474150 11218100 = (493360, 12495679) := by decide +kernel
private theorem projectionUG86_25_25_9_5_4 : pluckerChunk 86 25 25 9 111 5 13 cML_projectionUG86_25_25_9_5 rIL_projectionUG86_25_25_9_5 170 26 6 493360 12495679 = (493360, 12495679) := by decide +kernel
private theorem projectionUG86_25_25_9_5_5 : pluckerChunk 86 25 25 9 111 5 13 cML_projectionUG86_25_25_9_5 rIL_projectionUG86_25_25_9_5 170 6 0 493360 12495679 = (493360, 12495679) := by decide +kernel
theorem projectionUG86_25_25_9_5 : pluckerUGFast 86 25 25 9 111 5 = (493360, 12495679) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG86_25_25_9_5 root_projectionUG86_25_25_9_5 cm_projectionUG86_25_25_9_5 rl_projectionUG86_25_25_9_5
  rw [show 25 + 111 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, projectionUG86_25_25_9_5_0]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, projectionUG86_25_25_9_5_1]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, projectionUG86_25_25_9_5_2]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, projectionUG86_25_25_9_5_3]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, projectionUG86_25_25_9_5_4]
  exact projectionUG86_25_25_9_5_5
private def cML_projectionUG86_25_25_9_6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 125, 134, 142, 149, 155, 160, 164, 167, 169]
private def rIL_projectionUG86_25_25_9_6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162]
private theorem cMF_projectionUG86_25_25_9_6 : cFastB 25 25 9 111 25 25 = 170 := by decide +kernel
private theorem root_projectionUG86_25_25_9_6 : Nat.sqrt 170 = 13 := by decide +kernel
private theorem cm_projectionUG86_25_25_9_6 : buildCMid 25 25 9 111 (nmin (86 + 1) 25) 0 = cML_projectionUG86_25_25_9_6 := by decide +kernel
private theorem rl_projectionUG86_25_25_9_6 : buildRInf 6 170 200 1 = rIL_projectionUG86_25_25_9_6 := by decide +kernel
private theorem projectionUG86_25_25_9_6_0 : pluckerChunk 86 25 25 9 111 6 13 cML_projectionUG86_25_25_9_6 rIL_projectionUG86_25_25_9_6 170 26 110 0 0 = (116640, 1045220) := by decide +kernel
private theorem projectionUG86_25_25_9_6_1 : pluckerChunk 86 25 25 9 111 6 13 cML_projectionUG86_25_25_9_6 rIL_projectionUG86_25_25_9_6 170 26 84 116640 1045220 = (345704, 6029565) := by decide +kernel
private theorem projectionUG86_25_25_9_6_2 : pluckerChunk 86 25 25 9 111 6 13 cML_projectionUG86_25_25_9_6 rIL_projectionUG86_25_25_9_6 170 26 58 345704 6029565 = (460208, 11374918) := by decide +kernel
private theorem projectionUG86_25_25_9_6_3 : pluckerChunk 86 25 25 9 111 6 13 cML_projectionUG86_25_25_9_6 rIL_projectionUG86_25_25_9_6 170 26 32 460208 11374918 = (475934, 12438695) := by decide +kernel
private theorem projectionUG86_25_25_9_6_4 : pluckerChunk 86 25 25 9 111 6 13 cML_projectionUG86_25_25_9_6 rIL_projectionUG86_25_25_9_6 170 26 6 475934 12438695 = (475934, 12438695) := by decide +kernel
private theorem projectionUG86_25_25_9_6_5 : pluckerChunk 86 25 25 9 111 6 13 cML_projectionUG86_25_25_9_6 rIL_projectionUG86_25_25_9_6 170 6 0 475934 12438695 = (475934, 12438695) := by decide +kernel
theorem projectionUG86_25_25_9_6 : pluckerUGFast 86 25 25 9 111 6 = (475934, 12438695) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG86_25_25_9_6 root_projectionUG86_25_25_9_6 cm_projectionUG86_25_25_9_6 rl_projectionUG86_25_25_9_6
  rw [show 25 + 111 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, projectionUG86_25_25_9_6_0]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, projectionUG86_25_25_9_6_1]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, projectionUG86_25_25_9_6_2]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, projectionUG86_25_25_9_6_3]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, projectionUG86_25_25_9_6_4]
  exact projectionUG86_25_25_9_6_5
private def cML_projectionUG86_25_25_9_8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 125, 134, 142, 149, 155, 160, 164, 167, 169]
private def rIL_projectionUG86_25_25_9_8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164]
private theorem cMF_projectionUG86_25_25_9_8 : cFastB 25 25 9 111 25 25 = 170 := by decide +kernel
private theorem root_projectionUG86_25_25_9_8 : Nat.sqrt 170 = 13 := by decide +kernel
private theorem cm_projectionUG86_25_25_9_8 : buildCMid 25 25 9 111 (nmin (86 + 1) 25) 0 = cML_projectionUG86_25_25_9_8 := by decide +kernel
private theorem rl_projectionUG86_25_25_9_8 : buildRInf 8 170 200 1 = rIL_projectionUG86_25_25_9_8 := by decide +kernel
private theorem projectionUG86_25_25_9_8_0 : pluckerChunk 86 25 25 9 111 8 13 cML_projectionUG86_25_25_9_8 rIL_projectionUG86_25_25_9_8 170 26 110 0 0 = (113250, 1241480) := by decide +kernel
private theorem projectionUG86_25_25_9_8_1 : pluckerChunk 86 25 25 9 111 8 13 cML_projectionUG86_25_25_9_8 rIL_projectionUG86_25_25_9_8 170 26 84 113250 1241480 = (331427, 6516788) := by decide +kernel
private theorem projectionUG86_25_25_9_8_2 : pluckerChunk 86 25 25 9 111 8 13 cML_projectionUG86_25_25_9_8 rIL_projectionUG86_25_25_9_8 170 26 58 331427 6516788 = (434777, 11587892) := by decide +kernel
private theorem projectionUG86_25_25_9_8_3 : pluckerChunk 86 25 25 9 111 8 13 cML_projectionUG86_25_25_9_8 rIL_projectionUG86_25_25_9_8 170 26 32 434777 11587892 = (445227, 12316572) := by decide +kernel
private theorem projectionUG86_25_25_9_8_4 : pluckerChunk 86 25 25 9 111 8 13 cML_projectionUG86_25_25_9_8 rIL_projectionUG86_25_25_9_8 170 26 6 445227 12316572 = (445227, 12316572) := by decide +kernel
private theorem projectionUG86_25_25_9_8_5 : pluckerChunk 86 25 25 9 111 8 13 cML_projectionUG86_25_25_9_8 rIL_projectionUG86_25_25_9_8 170 6 0 445227 12316572 = (445227, 12316572) := by decide +kernel
theorem projectionUG86_25_25_9_8 : pluckerUGFast 86 25 25 9 111 8 = (445227, 12316572) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG86_25_25_9_8 root_projectionUG86_25_25_9_8 cm_projectionUG86_25_25_9_8 rl_projectionUG86_25_25_9_8
  rw [show 25 + 111 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, projectionUG86_25_25_9_8_0]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, projectionUG86_25_25_9_8_1]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, projectionUG86_25_25_9_8_2]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, projectionUG86_25_25_9_8_3]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, projectionUG86_25_25_9_8_4]
  exact projectionUG86_25_25_9_8_5
private def cML_projectionUG86_25_25_9_9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 125, 134, 142, 149, 155, 160, 164, 167, 169]
private def rIL_projectionUG86_25_25_9_9 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154]
private theorem cMF_projectionUG86_25_25_9_9 : cFastB 25 25 9 111 25 25 = 170 := by decide +kernel
private theorem root_projectionUG86_25_25_9_9 : Nat.sqrt 170 = 13 := by decide +kernel
private theorem cm_projectionUG86_25_25_9_9 : buildCMid 25 25 9 111 (nmin (86 + 1) 25) 0 = cML_projectionUG86_25_25_9_9 := by decide +kernel
private theorem rl_projectionUG86_25_25_9_9 : buildRInf 9 170 200 1 = rIL_projectionUG86_25_25_9_9 := by decide +kernel
private theorem projectionUG86_25_25_9_9_0 : pluckerChunk 86 25 25 9 111 9 13 cML_projectionUG86_25_25_9_9 rIL_projectionUG86_25_25_9_9 170 26 110 0 0 = (111555, 1334525) := by decide +kernel
private theorem projectionUG86_25_25_9_9_1 : pluckerChunk 86 25 25 9 111 9 13 cML_projectionUG86_25_25_9_9 rIL_projectionUG86_25_25_9_9 170 26 84 111555 1334525 = (324672, 6727631) := by decide +kernel
private theorem projectionUG86_25_25_9_9_2 : pluckerChunk 86 25 25 9 111 9 13 cML_projectionUG86_25_25_9_9 rIL_projectionUG86_25_25_9_9 170 26 58 324672 6727631 = (422900, 11653416) := by decide +kernel
private theorem projectionUG86_25_25_9_9_3 : pluckerChunk 86 25 25 9 111 9 13 cML_projectionUG86_25_25_9_9 rIL_projectionUG86_25_25_9_9 170 26 32 422900 11653416 = (431321, 12248949) := by decide +kernel
private theorem projectionUG86_25_25_9_9_4 : pluckerChunk 86 25 25 9 111 9 13 cML_projectionUG86_25_25_9_9 rIL_projectionUG86_25_25_9_9 170 26 6 431321 12248949 = (431321, 12248949) := by decide +kernel
private theorem projectionUG86_25_25_9_9_5 : pluckerChunk 86 25 25 9 111 9 13 cML_projectionUG86_25_25_9_9 rIL_projectionUG86_25_25_9_9 170 6 0 431321 12248949 = (431321, 12248949) := by decide +kernel
theorem projectionUG86_25_25_9_9 : pluckerUGFast 86 25 25 9 111 9 = (431321, 12248949) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG86_25_25_9_9 root_projectionUG86_25_25_9_9 cm_projectionUG86_25_25_9_9 rl_projectionUG86_25_25_9_9
  rw [show 25 + 111 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, projectionUG86_25_25_9_9_0]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, projectionUG86_25_25_9_9_1]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, projectionUG86_25_25_9_9_2]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, projectionUG86_25_25_9_9_3]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, projectionUG86_25_25_9_9_4]
  exact projectionUG86_25_25_9_9_5
theorem projectionStats88_26_26_10 : triStatsFast 88 26 26 10 = (14212, 714527, 232738) := by decide +kernel

private theorem projectionRank64_88_26_26_10_0 : triRankChunk 64 26 26 10 70 19 0 = 205136 := by decide +kernel
private theorem projectionRank64_88_26_26_10_1 : triRankChunk 64 26 26 10 19 0 205136 = 266386 := by decide +kernel
theorem projectionRank64_88_26_26_10 : triRankFastB 64 88 26 26 10 = 266386 := by
  apply triRankFastB_of_chunk
  rw [show 88 + 1 = 70 + 19 by decide, triRankChunk_add, Nat.zero_add, projectionRank64_88_26_26_10_0]
  exact projectionRank64_88_26_26_10_1
private def cML_projectionUG88_26_26_10_2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 142, 151, 159, 166, 172, 177, 181, 184, 186]
private def rIL_projectionUG88_26_26_10_2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173]
private theorem cMF_projectionUG88_26_26_10_2 : cFastB 26 26 10 114 26 26 = 187 := by decide +kernel
private theorem root_projectionUG88_26_26_10_2 : Nat.sqrt 187 = 13 := by decide +kernel
private theorem cm_projectionUG88_26_26_10_2 : buildCMid 26 26 10 114 (nmin (88 + 1) 26) 0 = cML_projectionUG88_26_26_10_2 := by decide +kernel
private theorem rl_projectionUG88_26_26_10_2 : buildRInf 2 187 200 1 = rIL_projectionUG88_26_26_10_2 := by decide +kernel
private theorem projectionUG88_26_26_10_2_0 : pluckerChunk 88 26 26 10 114 2 13 cML_projectionUG88_26_26_10_2 rIL_projectionUG88_26_26_10_2 187 26 114 0 0 = (128451, 627802) := by decide +kernel
private theorem projectionUG88_26_26_10_2_1 : pluckerChunk 88 26 26 10 114 2 13 cML_projectionUG88_26_26_10_2 rIL_projectionUG88_26_26_10_2 187 26 88 128451 627802 = (422536, 4997733) := by decide +kernel
private theorem projectionUG88_26_26_10_2_2 : pluckerChunk 88 26 26 10 114 2 13 cML_projectionUG88_26_26_10_2 rIL_projectionUG88_26_26_10_2 187 26 62 422536 4997733 = (594539, 11709516) := by decide +kernel
private theorem projectionUG88_26_26_10_2_3 : pluckerChunk 88 26 26 10 114 2 13 cML_projectionUG88_26_26_10_2 rIL_projectionUG88_26_26_10_2 187 26 36 594539 11709516 = (644311, 14790433) := by decide +kernel
private theorem projectionUG88_26_26_10_2_4 : pluckerChunk 88 26 26 10 114 2 13 cML_projectionUG88_26_26_10_2 rIL_projectionUG88_26_26_10_2 187 26 10 644311 14790433 = (644580, 14812644) := by decide +kernel
private theorem projectionUG88_26_26_10_2_5 : pluckerChunk 88 26 26 10 114 2 13 cML_projectionUG88_26_26_10_2 rIL_projectionUG88_26_26_10_2 187 10 0 644580 14812644 = (644580, 14812644) := by decide +kernel
theorem projectionUG88_26_26_10_2 : pluckerUGFast 88 26 26 10 114 2 = (644580, 14812644) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG88_26_26_10_2 root_projectionUG88_26_26_10_2 cm_projectionUG88_26_26_10_2 rl_projectionUG88_26_26_10_2
  rw [show 26 + 114 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, projectionUG88_26_26_10_2_0]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, projectionUG88_26_26_10_2_1]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, projectionUG88_26_26_10_2_2]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, projectionUG88_26_26_10_2_3]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, projectionUG88_26_26_10_2_4]
  exact projectionUG88_26_26_10_2_5
private def cML_projectionUG88_26_26_10_3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 142, 151, 159, 166, 172, 177, 181, 184, 186]
private def rIL_projectionUG88_26_26_10_3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178]
private theorem cMF_projectionUG88_26_26_10_3 : cFastB 26 26 10 114 26 26 = 187 := by decide +kernel
private theorem root_projectionUG88_26_26_10_3 : Nat.sqrt 187 = 13 := by decide +kernel
private theorem cm_projectionUG88_26_26_10_3 : buildCMid 26 26 10 114 (nmin (88 + 1) 26) 0 = cML_projectionUG88_26_26_10_3 := by decide +kernel
private theorem rl_projectionUG88_26_26_10_3 : buildRInf 3 187 200 1 = rIL_projectionUG88_26_26_10_3 := by decide +kernel
private theorem projectionUG88_26_26_10_3_0 : pluckerChunk 88 26 26 10 114 3 13 cML_projectionUG88_26_26_10_3 rIL_projectionUG88_26_26_10_3 187 26 114 0 0 = (126725, 746911) := by decide +kernel
private theorem projectionUG88_26_26_10_3_1 : pluckerChunk 88 26 26 10 114 3 13 cML_projectionUG88_26_26_10_3 rIL_projectionUG88_26_26_10_3 187 26 88 126725 746911 = (412584, 5458727) := by decide +kernel
private theorem projectionUG88_26_26_10_3_2 : pluckerChunk 88 26 26 10 114 3 13 cML_projectionUG88_26_26_10_3 rIL_projectionUG88_26_26_10_3 187 26 62 412584 5458727 = (574915, 12109956) := by decide +kernel
private theorem projectionUG88_26_26_10_3_3 : pluckerChunk 88 26 26 10 114 3 13 cML_projectionUG88_26_26_10_3 rIL_projectionUG88_26_26_10_3 187 26 36 574915 12109956 = (616599, 14755213) := by decide +kernel
private theorem projectionUG88_26_26_10_3_4 : pluckerChunk 88 26 26 10 114 3 13 cML_projectionUG88_26_26_10_3 rIL_projectionUG88_26_26_10_3 187 26 10 616599 14755213 = (616640, 14758706) := by decide +kernel
private theorem projectionUG88_26_26_10_3_5 : pluckerChunk 88 26 26 10 114 3 13 cML_projectionUG88_26_26_10_3 rIL_projectionUG88_26_26_10_3 187 10 0 616640 14758706 = (616640, 14758706) := by decide +kernel
theorem projectionUG88_26_26_10_3 : pluckerUGFast 88 26 26 10 114 3 = (616640, 14758706) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG88_26_26_10_3 root_projectionUG88_26_26_10_3 cm_projectionUG88_26_26_10_3 rl_projectionUG88_26_26_10_3
  rw [show 26 + 114 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, projectionUG88_26_26_10_3_0]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, projectionUG88_26_26_10_3_1]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, projectionUG88_26_26_10_3_2]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, projectionUG88_26_26_10_3_3]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, projectionUG88_26_26_10_3_4]
  exact projectionUG88_26_26_10_3_5
private def cML_projectionUG88_26_26_10_5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 142, 151, 159, 166, 172, 177, 181, 184, 186]
private def rIL_projectionUG88_26_26_10_5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180]
private theorem cMF_projectionUG88_26_26_10_5 : cFastB 26 26 10 114 26 26 = 187 := by decide +kernel
private theorem root_projectionUG88_26_26_10_5 : Nat.sqrt 187 = 13 := by decide +kernel
private theorem cm_projectionUG88_26_26_10_5 : buildCMid 26 26 10 114 (nmin (88 + 1) 26) 0 = cML_projectionUG88_26_26_10_5 := by decide +kernel
private theorem rl_projectionUG88_26_26_10_5 : buildRInf 5 187 200 1 = rIL_projectionUG88_26_26_10_5 := by decide +kernel
private theorem projectionUG88_26_26_10_5_0 : pluckerChunk 88 26 26 10 114 5 13 cML_projectionUG88_26_26_10_5 rIL_projectionUG88_26_26_10_5 187 26 114 0 0 = (123291, 973530) := by decide +kernel
private theorem projectionUG88_26_26_10_5_1 : pluckerChunk 88 26 26 10 114 5 13 cML_projectionUG88_26_26_10_5 rIL_projectionUG88_26_26_10_5 187 26 88 123291 973530 = (394463, 6235725) := by decide +kernel
private theorem projectionUG88_26_26_10_5_2 : pluckerChunk 88 26 26 10 114 5 13 cML_projectionUG88_26_26_10_5 rIL_projectionUG88_26_26_10_5 187 26 62 394463 6235725 = (540388, 12696660) := by decide +kernel
private theorem projectionUG88_26_26_10_5_3 : pluckerChunk 88 26 26 10 114 5 13 cML_projectionUG88_26_26_10_5 rIL_projectionUG88_26_26_10_5 187 26 36 540388 12696660 = (569668, 14630275) := by decide +kernel
private theorem projectionUG88_26_26_10_5_4 : pluckerChunk 88 26 26 10 114 5 13 cML_projectionUG88_26_26_10_5 rIL_projectionUG88_26_26_10_5 187 26 10 569668 14630275 = (569668, 14630275) := by decide +kernel
private theorem projectionUG88_26_26_10_5_5 : pluckerChunk 88 26 26 10 114 5 13 cML_projectionUG88_26_26_10_5 rIL_projectionUG88_26_26_10_5 187 10 0 569668 14630275 = (569668, 14630275) := by decide +kernel
theorem projectionUG88_26_26_10_5 : pluckerUGFast 88 26 26 10 114 5 = (569668, 14630275) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG88_26_26_10_5 root_projectionUG88_26_26_10_5 cm_projectionUG88_26_26_10_5 rl_projectionUG88_26_26_10_5
  rw [show 26 + 114 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, projectionUG88_26_26_10_5_0]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, projectionUG88_26_26_10_5_1]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, projectionUG88_26_26_10_5_2]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, projectionUG88_26_26_10_5_3]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, projectionUG88_26_26_10_5_4]
  exact projectionUG88_26_26_10_5_5
private def cML_projectionUG88_26_26_10_6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 142, 151, 159, 166, 172, 177, 181, 184, 186]
private def rIL_projectionUG88_26_26_10_6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177]
private theorem cMF_projectionUG88_26_26_10_6 : cFastB 26 26 10 114 26 26 = 187 := by decide +kernel
private theorem root_projectionUG88_26_26_10_6 : Nat.sqrt 187 = 13 := by decide +kernel
private theorem cm_projectionUG88_26_26_10_6 : buildCMid 26 26 10 114 (nmin (88 + 1) 26) 0 = cML_projectionUG88_26_26_10_6 := by decide +kernel
private theorem rl_projectionUG88_26_26_10_6 : buildRInf 6 187 200 1 = rIL_projectionUG88_26_26_10_6 := by decide +kernel
private theorem projectionUG88_26_26_10_6_0 : pluckerChunk 88 26 26 10 114 6 13 cML_projectionUG88_26_26_10_6 rIL_projectionUG88_26_26_10_6 187 26 114 0 0 = (121575, 1081622) := by decide +kernel
private theorem projectionUG88_26_26_10_6_1 : pluckerChunk 88 26 26 10 114 6 13 cML_projectionUG88_26_26_10_6 rIL_projectionUG88_26_26_10_6 187 26 88 121575 1081622 = (386136, 6566699) := by decide +kernel
private theorem projectionUG88_26_26_10_6_2 : pluckerChunk 88 26 26 10 114 6 13 cML_projectionUG88_26_26_10_6 rIL_projectionUG88_26_26_10_6 187 26 62 386136 6566699 = (524989, 12911336) := by decide +kernel
private theorem projectionUG88_26_26_10_6_3 : pluckerChunk 88 26 26 10 114 6 13 cML_projectionUG88_26_26_10_6 rIL_projectionUG88_26_26_10_6 187 26 36 524989 12911336 = (549590, 14563952) := by decide +kernel
private theorem projectionUG88_26_26_10_6_4 : pluckerChunk 88 26 26 10 114 6 13 cML_projectionUG88_26_26_10_6 rIL_projectionUG88_26_26_10_6 187 26 10 549590 14563952 = (549590, 14563952) := by decide +kernel
private theorem projectionUG88_26_26_10_6_5 : pluckerChunk 88 26 26 10 114 6 13 cML_projectionUG88_26_26_10_6 rIL_projectionUG88_26_26_10_6 187 10 0 549590 14563952 = (549590, 14563952) := by decide +kernel
theorem projectionUG88_26_26_10_6 : pluckerUGFast 88 26 26 10 114 6 = (549590, 14563952) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG88_26_26_10_6 root_projectionUG88_26_26_10_6 cm_projectionUG88_26_26_10_6 rl_projectionUG88_26_26_10_6
  rw [show 26 + 114 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, projectionUG88_26_26_10_6_0]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, projectionUG88_26_26_10_6_1]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, projectionUG88_26_26_10_6_2]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, projectionUG88_26_26_10_6_3]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, projectionUG88_26_26_10_6_4]
  exact projectionUG88_26_26_10_6_5
private def cML_projectionUG88_26_26_10_8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 142, 151, 159, 166, 172, 177, 181, 184, 186]
private def rIL_projectionUG88_26_26_10_8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181]
private theorem cMF_projectionUG88_26_26_10_8 : cFastB 26 26 10 114 26 26 = 187 := by decide +kernel
private theorem root_projectionUG88_26_26_10_8 : Nat.sqrt 187 = 13 := by decide +kernel
private theorem cm_projectionUG88_26_26_10_8 : buildCMid 26 26 10 114 (nmin (88 + 1) 26) 0 = cML_projectionUG88_26_26_10_8 := by decide +kernel
private theorem rl_projectionUG88_26_26_10_8 : buildRInf 8 187 200 1 = rIL_projectionUG88_26_26_10_8 := by decide +kernel
private theorem projectionUG88_26_26_10_8_0 : pluckerChunk 88 26 26 10 114 8 13 cML_projectionUG88_26_26_10_8 rIL_projectionUG88_26_26_10_8 187 26 114 0 0 = (118143, 1287510) := by decide +kernel
private theorem projectionUG88_26_26_10_8_1 : pluckerChunk 88 26 26 10 114 8 13 cML_projectionUG88_26_26_10_8 rIL_projectionUG88_26_26_10_8 187 26 88 118143 1287510 = (370602, 7137332) := by decide +kernel
private theorem projectionUG88_26_26_10_8_2 : pluckerChunk 88 26 26 10 114 8 13 cML_projectionUG88_26_26_10_8 rIL_projectionUG88_26_26_10_8 187 26 62 370602 7137332 = (496871, 13220565) := by decide +kernel
private theorem projectionUG88_26_26_10_8_3 : pluckerChunk 88 26 26 10 114 8 13 cML_projectionUG88_26_26_10_8 rIL_projectionUG88_26_26_10_8 187 26 36 496871 13220565 = (514212, 14421108) := by decide +kernel
private theorem projectionUG88_26_26_10_8_4 : pluckerChunk 88 26 26 10 114 8 13 cML_projectionUG88_26_26_10_8 rIL_projectionUG88_26_26_10_8 187 26 10 514212 14421108 = (514212, 14421108) := by decide +kernel
private theorem projectionUG88_26_26_10_8_5 : pluckerChunk 88 26 26 10 114 8 13 cML_projectionUG88_26_26_10_8 rIL_projectionUG88_26_26_10_8 187 10 0 514212 14421108 = (514212, 14421108) := by decide +kernel
theorem projectionUG88_26_26_10_8 : pluckerUGFast 88 26 26 10 114 8 = (514212, 14421108) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG88_26_26_10_8 root_projectionUG88_26_26_10_8 cm_projectionUG88_26_26_10_8 rl_projectionUG88_26_26_10_8
  rw [show 26 + 114 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, projectionUG88_26_26_10_8_0]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, projectionUG88_26_26_10_8_1]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, projectionUG88_26_26_10_8_2]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, projectionUG88_26_26_10_8_3]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, projectionUG88_26_26_10_8_4]
  exact projectionUG88_26_26_10_8_5
private def cML_projectionUG88_26_26_10_10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 142, 151, 159, 166, 172, 177, 181, 184, 186]
private def rIL_projectionUG88_26_26_10_10 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177]
private theorem cMF_projectionUG88_26_26_10_10 : cFastB 26 26 10 114 26 26 = 187 := by decide +kernel
private theorem root_projectionUG88_26_26_10_10 : Nat.sqrt 187 = 13 := by decide +kernel
private theorem cm_projectionUG88_26_26_10_10 : buildCMid 26 26 10 114 (nmin (88 + 1) 26) 0 = cML_projectionUG88_26_26_10_10 := by decide +kernel
private theorem rl_projectionUG88_26_26_10_10 : buildRInf 10 187 200 1 = rIL_projectionUG88_26_26_10_10 := by decide +kernel
private theorem projectionUG88_26_26_10_10_0 : pluckerChunk 88 26 26 10 114 10 13 cML_projectionUG88_26_26_10_10 rIL_projectionUG88_26_26_10_10 187 26 114 0 0 = (114711, 1479670) := by decide +kernel
private theorem projectionUG88_26_26_10_10_1 : pluckerChunk 88 26 26 10 114 10 13 cML_projectionUG88_26_26_10_10 rIL_projectionUG88_26_26_10_10 187 26 88 114711 1479670 = (356195, 7611219) := by decide +kernel
private theorem projectionUG88_26_26_10_10_2 : pluckerChunk 88 26 26 10 114 10 13 cML_projectionUG88_26_26_10_10 rIL_projectionUG88_26_26_10_10 187 26 62 356195 7611219 = (471310, 13405955) := by decide +kernel
private theorem projectionUG88_26_26_10_10_3 : pluckerChunk 88 26 26 10 114 10 13 cML_projectionUG88_26_26_10_10 rIL_projectionUG88_26_26_10_10 187 26 36 471310 13405955 = (483379, 14264245) := by decide +kernel
private theorem projectionUG88_26_26_10_10_4 : pluckerChunk 88 26 26 10 114 10 13 cML_projectionUG88_26_26_10_10 rIL_projectionUG88_26_26_10_10 187 26 10 483379 14264245 = (483379, 14264245) := by decide +kernel
private theorem projectionUG88_26_26_10_10_5 : pluckerChunk 88 26 26 10 114 10 13 cML_projectionUG88_26_26_10_10 rIL_projectionUG88_26_26_10_10 187 10 0 483379 14264245 = (483379, 14264245) := by decide +kernel
theorem projectionUG88_26_26_10_10 : pluckerUGFast 88 26 26 10 114 10 = (483379, 14264245) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG88_26_26_10_10 root_projectionUG88_26_26_10_10 cm_projectionUG88_26_26_10_10 rl_projectionUG88_26_26_10_10
  rw [show 26 + 114 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, projectionUG88_26_26_10_10_0]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, projectionUG88_26_26_10_10_1]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, projectionUG88_26_26_10_10_2]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, projectionUG88_26_26_10_10_3]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, projectionUG88_26_26_10_10_4]
  exact projectionUG88_26_26_10_10_5
private def cML_projectionUG88_26_26_10_12 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 142, 151, 159, 166, 172, 177, 181, 184, 186]
private def rIL_projectionUG88_26_26_10_12 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186]
private theorem cMF_projectionUG88_26_26_10_12 : cFastB 26 26 10 114 26 26 = 187 := by decide +kernel
private theorem root_projectionUG88_26_26_10_12 : Nat.sqrt 187 = 13 := by decide +kernel
private theorem cm_projectionUG88_26_26_10_12 : buildCMid 26 26 10 114 (nmin (88 + 1) 26) 0 = cML_projectionUG88_26_26_10_12 := by decide +kernel
private theorem rl_projectionUG88_26_26_10_12 : buildRInf 12 187 200 1 = rIL_projectionUG88_26_26_10_12 := by decide +kernel
private theorem projectionUG88_26_26_10_12_0 : pluckerChunk 88 26 26 10 114 12 13 cML_projectionUG88_26_26_10_12 rIL_projectionUG88_26_26_10_12 187 26 114 0 0 = (111279, 1658102) := by decide +kernel
private theorem projectionUG88_26_26_10_12_1 : pluckerChunk 88 26 26 10 114 12 13 cML_projectionUG88_26_26_10_12 rIL_projectionUG88_26_26_10_12 187 26 88 111279 1658102 = (342444, 8009985) := by decide +kernel
private theorem projectionUG88_26_26_10_12_2 : pluckerChunk 88 26 26 10 114 12 13 cML_projectionUG88_26_26_10_12 rIL_projectionUG88_26_26_10_12 187 26 62 342444 8009985 = (447186, 13488413) := by decide +kernel
private theorem projectionUG88_26_26_10_12_3 : pluckerChunk 88 26 26 10 114 12 13 cML_projectionUG88_26_26_10_12 rIL_projectionUG88_26_26_10_12 187 26 36 447186 13488413 = (455315, 14081178) := by decide +kernel
private theorem projectionUG88_26_26_10_12_4 : pluckerChunk 88 26 26 10 114 12 13 cML_projectionUG88_26_26_10_12 rIL_projectionUG88_26_26_10_12 187 26 10 455315 14081178 = (455315, 14081178) := by decide +kernel
private theorem projectionUG88_26_26_10_12_5 : pluckerChunk 88 26 26 10 114 12 13 cML_projectionUG88_26_26_10_12 rIL_projectionUG88_26_26_10_12 187 10 0 455315 14081178 = (455315, 14081178) := by decide +kernel
theorem projectionUG88_26_26_10_12 : pluckerUGFast 88 26 26 10 114 12 = (455315, 14081178) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG88_26_26_10_12 root_projectionUG88_26_26_10_12 cm_projectionUG88_26_26_10_12 rl_projectionUG88_26_26_10_12
  rw [show 26 + 114 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, projectionUG88_26_26_10_12_0]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, projectionUG88_26_26_10_12_1]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, projectionUG88_26_26_10_12_2]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, projectionUG88_26_26_10_12_3]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, projectionUG88_26_26_10_12_4]
  exact projectionUG88_26_26_10_12_5
theorem projectionStats89_26_26_10 : triStatsFast 89 26 26 10 = (14399, 731170, 235884) := by decide +kernel

private theorem projectionRank65_89_26_26_10_0 : triRankChunk 65 26 26 10 70 20 0 = 206340 := by decide +kernel
private theorem projectionRank65_89_26_26_10_1 : triRankChunk 65 26 26 10 20 0 206340 = 276110 := by decide +kernel
theorem projectionRank65_89_26_26_10 : triRankFastB 65 89 26 26 10 = 276110 := by
  apply triRankFastB_of_chunk
  rw [show 89 + 1 = 70 + 20 by decide, triRankChunk_add, Nat.zero_add, projectionRank65_89_26_26_10_0]
  exact projectionRank65_89_26_26_10_1
private def cML_projectionUG89_26_26_10_6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 142, 151, 159, 166, 172, 177, 181, 184, 186]
private def rIL_projectionUG89_26_26_10_6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177]
private theorem cMF_projectionUG89_26_26_10_6 : cFastB 26 26 10 115 26 26 = 187 := by decide +kernel
private theorem root_projectionUG89_26_26_10_6 : Nat.sqrt 187 = 13 := by decide +kernel
private theorem cm_projectionUG89_26_26_10_6 : buildCMid 26 26 10 115 (nmin (89 + 1) 26) 0 = cML_projectionUG89_26_26_10_6 := by decide +kernel
private theorem rl_projectionUG89_26_26_10_6 : buildRInf 6 187 200 1 = rIL_projectionUG89_26_26_10_6 := by decide +kernel
private theorem projectionUG89_26_26_10_6_0 : pluckerChunk 89 26 26 10 115 6 13 cML_projectionUG89_26_26_10_6 rIL_projectionUG89_26_26_10_6 187 26 115 0 0 = (123291, 1096821) := by decide +kernel
private theorem projectionUG89_26_26_10_6_1 : pluckerChunk 89 26 26 10 115 6 13 cML_projectionUG89_26_26_10_6 rIL_projectionUG89_26_26_10_6 187 26 89 123291 1096821 = (392714, 6686849) := by decide +kernel
private theorem projectionUG89_26_26_10_6_2 : pluckerChunk 89 26 26 10 115 6 13 cML_projectionUG89_26_26_10_6 rIL_projectionUG89_26_26_10_6 187 26 63 392714 6686849 = (536429, 13262145) := by decide +kernel
private theorem projectionUG89_26_26_10_6_3 : pluckerChunk 89 26 26 10 115 6 13 cML_projectionUG89_26_26_10_6 rIL_projectionUG89_26_26_10_6 187 26 37 536429 13262145 = (564033, 15123552) := by decide +kernel
private theorem projectionUG89_26_26_10_6_4 : pluckerChunk 89 26 26 10 115 6 13 cML_projectionUG89_26_26_10_6 rIL_projectionUG89_26_26_10_6 187 26 11 564033 15123552 = (564033, 15123552) := by decide +kernel
private theorem projectionUG89_26_26_10_6_5 : pluckerChunk 89 26 26 10 115 6 13 cML_projectionUG89_26_26_10_6 rIL_projectionUG89_26_26_10_6 187 11 0 564033 15123552 = (564033, 15123552) := by decide +kernel
theorem projectionUG89_26_26_10_6 : pluckerUGFast 89 26 26 10 115 6 = (564033, 15123552) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG89_26_26_10_6 root_projectionUG89_26_26_10_6 cm_projectionUG89_26_26_10_6 rl_projectionUG89_26_26_10_6
  rw [show 26 + 115 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, projectionUG89_26_26_10_6_0]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, projectionUG89_26_26_10_6_1]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, projectionUG89_26_26_10_6_2]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, projectionUG89_26_26_10_6_3]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, projectionUG89_26_26_10_6_4]
  exact projectionUG89_26_26_10_6_5
private def cML_projectionUG89_26_26_10_8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 142, 151, 159, 166, 172, 177, 181, 184, 186]
private def rIL_projectionUG89_26_26_10_8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181]
private theorem cMF_projectionUG89_26_26_10_8 : cFastB 26 26 10 115 26 26 = 187 := by decide +kernel
private theorem root_projectionUG89_26_26_10_8 : Nat.sqrt 187 = 13 := by decide +kernel
private theorem cm_projectionUG89_26_26_10_8 : buildCMid 26 26 10 115 (nmin (89 + 1) 26) 0 = cML_projectionUG89_26_26_10_8 := by decide +kernel
private theorem rl_projectionUG89_26_26_10_8 : buildRInf 8 187 200 1 = rIL_projectionUG89_26_26_10_8 := by decide +kernel
private theorem projectionUG89_26_26_10_8_0 : pluckerChunk 89 26 26 10 115 8 13 cML_projectionUG89_26_26_10_8 rIL_projectionUG89_26_26_10_8 187 26 115 0 0 = (119859, 1306141) := by decide +kernel
private theorem projectionUG89_26_26_10_8_1 : pluckerChunk 89 26 26 10 115 8 13 cML_projectionUG89_26_26_10_8 rIL_projectionUG89_26_26_10_8 187 26 89 119859 1306141 = (377180, 7273016) := by decide +kernel
private theorem projectionUG89_26_26_10_8_2 : pluckerChunk 89 26 26 10 115 8 13 cML_projectionUG89_26_26_10_8 rIL_projectionUG89_26_26_10_8 187 26 63 377180 7273016 = (508311, 13599492) := by decide +kernel
private theorem projectionUG89_26_26_10_8_3 : pluckerChunk 89 26 26 10 115 8 13 cML_projectionUG89_26_26_10_8 rIL_projectionUG89_26_26_10_8 187 26 37 508311 13599492 = (528171, 14978928) := by decide +kernel
private theorem projectionUG89_26_26_10_8_4 : pluckerChunk 89 26 26 10 115 8 13 cML_projectionUG89_26_26_10_8 rIL_projectionUG89_26_26_10_8 187 26 11 528171 14978928 = (528171, 14978928) := by decide +kernel
private theorem projectionUG89_26_26_10_8_5 : pluckerChunk 89 26 26 10 115 8 13 cML_projectionUG89_26_26_10_8 rIL_projectionUG89_26_26_10_8 187 11 0 528171 14978928 = (528171, 14978928) := by decide +kernel
theorem projectionUG89_26_26_10_8 : pluckerUGFast 89 26 26 10 115 8 = (528171, 14978928) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG89_26_26_10_8 root_projectionUG89_26_26_10_8 cm_projectionUG89_26_26_10_8 rl_projectionUG89_26_26_10_8
  rw [show 26 + 115 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, projectionUG89_26_26_10_8_0]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, projectionUG89_26_26_10_8_1]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, projectionUG89_26_26_10_8_2]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, projectionUG89_26_26_10_8_3]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, projectionUG89_26_26_10_8_4]
  exact projectionUG89_26_26_10_8_5
theorem projectionStats89_26_26_11 : triStatsFast 89 26 26 11 = (14784, 750800, 245114) := by decide +kernel

private theorem projectionRank65_89_26_26_11_0 : triRankChunk 65 26 26 11 70 20 0 = 211865 := by decide +kernel
private theorem projectionRank65_89_26_26_11_1 : triRankChunk 65 26 26 11 20 0 211865 = 283355 := by decide +kernel
theorem projectionRank65_89_26_26_11 : triRankFastB 65 89 26 26 11 = 283355 := by
  apply triRankFastB_of_chunk
  rw [show 89 + 1 = 70 + 20 by decide, triRankChunk_add, Nat.zero_add, projectionRank65_89_26_26_11_0]
  exact projectionRank65_89_26_26_11_1
private def cML_projectionUG89_26_26_11_2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 137, 147, 156, 164, 171, 177, 182, 186, 189, 191]
private def rIL_projectionUG89_26_26_11_2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187]
private theorem cMF_projectionUG89_26_26_11_2 : cFastB 26 26 11 115 26 26 = 192 := by decide +kernel
private theorem root_projectionUG89_26_26_11_2 : Nat.sqrt 192 = 13 := by decide +kernel
private theorem cm_projectionUG89_26_26_11_2 : buildCMid 26 26 11 115 (nmin (89 + 1) 26) 0 = cML_projectionUG89_26_26_11_2 := by decide +kernel
private theorem rl_projectionUG89_26_26_11_2 : buildRInf 2 192 200 1 = rIL_projectionUG89_26_26_11_2 := by decide +kernel
private theorem projectionUG89_26_26_11_2_0 : pluckerChunk 89 26 26 11 115 2 13 cML_projectionUG89_26_26_11_2 rIL_projectionUG89_26_26_11_2 192 26 115 0 0 = (130947, 636275) := by decide +kernel
private theorem projectionUG89_26_26_11_2_1 : pluckerChunk 89 26 26 11 115 2 13 cML_projectionUG89_26_26_11_2 rIL_projectionUG89_26_26_11_2 192 26 89 130947 636275 = (438934, 5149156) := by decide +kernel
private theorem projectionUG89_26_26_11_2_2 : pluckerChunk 89 26 26 11 115 2 13 cML_projectionUG89_26_26_11_2 rIL_projectionUG89_26_26_11_2 192 26 63 438934 5149156 = (621714, 12242866) := by decide +kernel
private theorem projectionUG89_26_26_11_2_3 : pluckerChunk 89 26 26 11 115 2 13 cML_projectionUG89_26_26_11_2 rIL_projectionUG89_26_26_11_2 192 26 37 621714 12242866 = (678102, 15732598) := by decide +kernel
private theorem projectionUG89_26_26_11_2_4 : pluckerChunk 89 26 26 11 115 2 13 cML_projectionUG89_26_26_11_2 rIL_projectionUG89_26_26_11_2 192 26 11 678102 15732598 = (678673, 15779506) := by decide +kernel
private theorem projectionUG89_26_26_11_2_5 : pluckerChunk 89 26 26 11 115 2 13 cML_projectionUG89_26_26_11_2 rIL_projectionUG89_26_26_11_2 192 11 0 678673 15779506 = (678673, 15779506) := by decide +kernel
theorem projectionUG89_26_26_11_2 : pluckerUGFast 89 26 26 11 115 2 = (678673, 15779506) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG89_26_26_11_2 root_projectionUG89_26_26_11_2 cm_projectionUG89_26_26_11_2 rl_projectionUG89_26_26_11_2
  rw [show 26 + 115 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, projectionUG89_26_26_11_2_0]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, projectionUG89_26_26_11_2_1]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, projectionUG89_26_26_11_2_2]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, projectionUG89_26_26_11_2_3]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, projectionUG89_26_26_11_2_4]
  exact projectionUG89_26_26_11_2_5
private def cML_projectionUG89_26_26_11_8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 137, 147, 156, 164, 171, 177, 182, 186, 189, 191]
private def rIL_projectionUG89_26_26_11_8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181]
private theorem cMF_projectionUG89_26_26_11_8 : cFastB 26 26 11 115 26 26 = 192 := by decide +kernel
private theorem root_projectionUG89_26_26_11_8 : Nat.sqrt 192 = 13 := by decide +kernel
private theorem cm_projectionUG89_26_26_11_8 : buildCMid 26 26 11 115 (nmin (89 + 1) 26) 0 = cML_projectionUG89_26_26_11_8 := by decide +kernel
private theorem rl_projectionUG89_26_26_11_8 : buildRInf 8 192 200 1 = rIL_projectionUG89_26_26_11_8 := by decide +kernel
private theorem projectionUG89_26_26_11_8_0 : pluckerChunk 89 26 26 11 115 8 13 cML_projectionUG89_26_26_11_8 rIL_projectionUG89_26_26_11_8 192 26 115 0 0 = (120587, 1310126) := by decide +kernel
private theorem projectionUG89_26_26_11_8_1 : pluckerChunk 89 26 26 11 115 8 13 cML_projectionUG89_26_26_11_8 rIL_projectionUG89_26_26_11_8 192 26 89 120587 1310126 = (385631, 7408593) := by decide +kernel
private theorem projectionUG89_26_26_11_8_2 : pluckerChunk 89 26 26 11 115 8 13 cML_projectionUG89_26_26_11_8 rIL_projectionUG89_26_26_11_8 192 26 63 385631 7408593 = (521117, 13920059) := by decide +kernel
private theorem projectionUG89_26_26_11_8_3 : pluckerChunk 89 26 26 11 115 8 13 cML_projectionUG89_26_26_11_8 rIL_projectionUG89_26_26_11_8 192 26 37 521117 13920059 = (542027, 15368357) := by decide +kernel
private theorem projectionUG89_26_26_11_8_4 : pluckerChunk 89 26 26 11 115 8 13 cML_projectionUG89_26_26_11_8 rIL_projectionUG89_26_26_11_8 192 26 11 542027 15368357 = (542027, 15368357) := by decide +kernel
private theorem projectionUG89_26_26_11_8_5 : pluckerChunk 89 26 26 11 115 8 13 cML_projectionUG89_26_26_11_8 rIL_projectionUG89_26_26_11_8 192 11 0 542027 15368357 = (542027, 15368357) := by decide +kernel
theorem projectionUG89_26_26_11_8 : pluckerUGFast 89 26 26 11 115 8 = (542027, 15368357) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG89_26_26_11_8 root_projectionUG89_26_26_11_8 cm_projectionUG89_26_26_11_8 rl_projectionUG89_26_26_11_8
  rw [show 26 + 115 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, projectionUG89_26_26_11_8_0]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, projectionUG89_26_26_11_8_1]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, projectionUG89_26_26_11_8_2]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, projectionUG89_26_26_11_8_3]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, projectionUG89_26_26_11_8_4]
  exact projectionUG89_26_26_11_8_5

end Koala7000.MiddleBanks
