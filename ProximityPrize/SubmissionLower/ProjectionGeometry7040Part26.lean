import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part25
import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks
open Koala7000.MiddleBanks

theorem projectionStats168_51_51_23 : triStatsFast 168 51 51 23 = (99876, 9621968, 3283292) := by decide +kernel

private theorem projectionRank123_168_51_51_23_0 : triRankChunk 123 51 51 23 70 99 0 = 402914 := by decide +kernel
private theorem projectionRank123_168_51_51_23_1 : triRankChunk 123 51 51 23 70 29 402914 = 3131211 := by decide +kernel
private theorem projectionRank123_168_51_51_23_2 : triRankChunk 123 51 51 23 29 0 3131211 = 3586341 := by decide +kernel
theorem projectionRank123_168_51_51_23 : triRankFastB 123 168 51 51 23 = 3586341 := by
  apply triRankFastB_of_chunk
  rw [show 168 + 1 = 70 + 99 by decide, triRankChunk_add, Nat.zero_add, projectionRank123_168_51_51_23_0]
  rw [show 99 = 70 + 29 by decide, triRankChunk_add, Nat.zero_add, projectionRank123_168_51_51_23_1]
  exact projectionRank123_168_51_51_23_2
private def cML_projectionUG168_51_51_23_3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 443, 465, 486, 506, 525, 543, 560, 576, 591, 605, 618, 630, 641, 651, 660, 668, 675, 681, 686, 690, 693, 695]
private def rIL_projectionUG168_51_51_23_3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684]
private theorem cMF_projectionUG168_51_51_23_3 : cFastB 51 51 23 219 51 51 = 696 := by decide +kernel
private theorem root_projectionUG168_51_51_23_3 : Nat.sqrt 696 = 26 := by decide +kernel
private theorem cm_projectionUG168_51_51_23_3 : buildCMid 51 51 23 219 (nmin (168 + 1) 51) 0 = cML_projectionUG168_51_51_23_3 := by decide +kernel
private theorem rl_projectionUG168_51_51_23_3 : buildRInf 3 696 200 1 = rIL_projectionUG168_51_51_23_3 := by decide +kernel
private theorem projectionUG168_51_51_23_3_0 : pluckerChunk 168 51 51 23 219 3 26 cML_projectionUG168_51_51_23_3 rIL_projectionUG168_51_51_23_3 696 26 244 0 0 = (266042, 1551556) := by decide +kernel
private theorem projectionUG168_51_51_23_3_1 : pluckerChunk 168 51 51 23 219 3 26 cML_projectionUG168_51_51_23_3 rIL_projectionUG168_51_51_23_3 696 26 218 266042 1551556 = (1808623, 14569944) := by decide +kernel
private theorem projectionUG168_51_51_23_3_2 : pluckerChunk 168 51 51 23 219 3 26 cML_projectionUG168_51_51_23_3 rIL_projectionUG168_51_51_23_3 696 26 192 1808623 14569944 = (4083612, 54784303) := by decide +kernel
private theorem projectionUG168_51_51_23_3_3 : pluckerChunk 168 51 51 23 219 3 26 cML_projectionUG168_51_51_23_3 rIL_projectionUG168_51_51_23_3 696 26 166 4083612 54784303 = (5952916, 128783592) := by decide +kernel
private theorem projectionUG168_51_51_23_3_4 : pluckerChunk 168 51 51 23 219 3 26 cML_projectionUG168_51_51_23_3 rIL_projectionUG168_51_51_23_3 696 26 140 5952916 128783592 = (7353718, 220151960) := by decide +kernel
private theorem projectionUG168_51_51_23_3_5 : pluckerChunk 168 51 51 23 219 3 26 cML_projectionUG168_51_51_23_3 rIL_projectionUG168_51_51_23_3 696 26 114 7353718 220151960 = (8284024, 304612960) := by decide +kernel
private theorem projectionUG168_51_51_23_3_6 : pluckerChunk 168 51 51 23 219 3 26 cML_projectionUG168_51_51_23_3 rIL_projectionUG168_51_51_23_3 696 26 88 8284024 304612960 = (8747689, 358201437) := by decide +kernel
private theorem projectionUG168_51_51_23_3_7 : pluckerChunk 168 51 51 23 219 3 26 cML_projectionUG168_51_51_23_3 rIL_projectionUG168_51_51_23_3 696 26 62 8747689 358201437 = (8845553, 371753638) := by decide +kernel
private theorem projectionUG168_51_51_23_3_8 : pluckerChunk 168 51 51 23 219 3 26 cML_projectionUG168_51_51_23_3 rIL_projectionUG168_51_51_23_3 696 26 36 8845553 371753638 = (8845729, 371782343) := by decide +kernel
private theorem projectionUG168_51_51_23_3_9 : pluckerChunk 168 51 51 23 219 3 26 cML_projectionUG168_51_51_23_3 rIL_projectionUG168_51_51_23_3 696 26 10 8845729 371782343 = (8845729, 371782343) := by decide +kernel
private theorem projectionUG168_51_51_23_3_10 : pluckerChunk 168 51 51 23 219 3 26 cML_projectionUG168_51_51_23_3 rIL_projectionUG168_51_51_23_3 696 10 0 8845729 371782343 = (8845729, 371782343) := by decide +kernel
theorem projectionUG168_51_51_23_3 : pluckerUGFast 168 51 51 23 219 3 = (8845729, 371782343) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG168_51_51_23_3 root_projectionUG168_51_51_23_3 cm_projectionUG168_51_51_23_3 rl_projectionUG168_51_51_23_3
  rw [show 51 + 219 = 26 + 244 by decide, pluckerChunk_add, Nat.zero_add, projectionUG168_51_51_23_3_0]
  rw [show 244 = 26 + 218 by decide, pluckerChunk_add, Nat.zero_add, projectionUG168_51_51_23_3_1]
  rw [show 218 = 26 + 192 by decide, pluckerChunk_add, Nat.zero_add, projectionUG168_51_51_23_3_2]
  rw [show 192 = 26 + 166 by decide, pluckerChunk_add, Nat.zero_add, projectionUG168_51_51_23_3_3]
  rw [show 166 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, projectionUG168_51_51_23_3_4]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, projectionUG168_51_51_23_3_5]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, projectionUG168_51_51_23_3_6]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, projectionUG168_51_51_23_3_7]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, projectionUG168_51_51_23_3_8]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, projectionUG168_51_51_23_3_9]
  exact projectionUG168_51_51_23_3_10
private def cML_projectionUG168_51_51_23_45 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 443, 465, 486, 506, 525, 543, 560, 576, 591, 605, 618, 630, 641, 651, 660, 668, 675, 681, 686, 690, 693, 695]
private def rIL_projectionUG168_51_51_23_45 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675]
private theorem cMF_projectionUG168_51_51_23_45 : cFastB 51 51 23 219 51 51 = 696 := by decide +kernel
private theorem root_projectionUG168_51_51_23_45 : Nat.sqrt 696 = 26 := by decide +kernel
private theorem cm_projectionUG168_51_51_23_45 : buildCMid 51 51 23 219 (nmin (168 + 1) 51) 0 = cML_projectionUG168_51_51_23_45 := by decide +kernel
private theorem rl_projectionUG168_51_51_23_45 : buildRInf 45 696 200 1 = rIL_projectionUG168_51_51_23_45 := by decide +kernel
private theorem projectionUG168_51_51_23_45_0 : pluckerChunk 168 51 51 23 219 45 26 cML_projectionUG168_51_51_23_45 rIL_projectionUG168_51_51_23_45 696 26 244 0 0 = (193424, 9253180) := by decide +kernel
private theorem projectionUG168_51_51_23_45_1 : pluckerChunk 168 51 51 23 219 45 26 cML_projectionUG168_51_51_23_45 rIL_projectionUG168_51_51_23_45 696 26 218 193424 9253180 = (1273488, 63792883) := by decide +kernel
private theorem projectionUG168_51_51_23_45_2 : pluckerChunk 168 51 51 23 219 45 26 cML_projectionUG168_51_51_23_45 rIL_projectionUG168_51_51_23_45 696 26 192 1273488 63792883 = (2690650, 155746959) := by decide +kernel
private theorem projectionUG168_51_51_23_45_3 : pluckerChunk 168 51 51 23 219 45 26 cML_projectionUG168_51_51_23_45 rIL_projectionUG168_51_51_23_45 696 26 166 2690650 155746959 = (3637180, 241643627) := by decide +kernel
private theorem projectionUG168_51_51_23_45_4 : pluckerChunk 168 51 51 23 219 45 26 cML_projectionUG168_51_51_23_45 rIL_projectionUG168_51_51_23_45 696 26 140 3637180 241643627 = (4113364, 297027167) := by decide +kernel
private theorem projectionUG168_51_51_23_45_5 : pluckerChunk 168 51 51 23 219 45 26 cML_projectionUG168_51_51_23_45 rIL_projectionUG168_51_51_23_45 696 26 114 4113364 297027167 = (4192750, 308138033) := by decide +kernel
private theorem projectionUG168_51_51_23_45_6 : pluckerChunk 168 51 51 23 219 45 26 cML_projectionUG168_51_51_23_45 rIL_projectionUG168_51_51_23_45 696 26 88 4192750 308138033 = (4192750, 308138033) := by decide +kernel
private theorem projectionUG168_51_51_23_45_7 : pluckerChunk 168 51 51 23 219 45 26 cML_projectionUG168_51_51_23_45 rIL_projectionUG168_51_51_23_45 696 26 62 4192750 308138033 = (4192750, 308138033) := by decide +kernel
private theorem projectionUG168_51_51_23_45_8 : pluckerChunk 168 51 51 23 219 45 26 cML_projectionUG168_51_51_23_45 rIL_projectionUG168_51_51_23_45 696 26 36 4192750 308138033 = (4192750, 308138033) := by decide +kernel
private theorem projectionUG168_51_51_23_45_9 : pluckerChunk 168 51 51 23 219 45 26 cML_projectionUG168_51_51_23_45 rIL_projectionUG168_51_51_23_45 696 26 10 4192750 308138033 = (4192750, 308138033) := by decide +kernel
private theorem projectionUG168_51_51_23_45_10 : pluckerChunk 168 51 51 23 219 45 26 cML_projectionUG168_51_51_23_45 rIL_projectionUG168_51_51_23_45 696 10 0 4192750 308138033 = (4192750, 308138033) := by decide +kernel
theorem projectionUG168_51_51_23_45 : pluckerUGFast 168 51 51 23 219 45 = (4192750, 308138033) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG168_51_51_23_45 root_projectionUG168_51_51_23_45 cm_projectionUG168_51_51_23_45 rl_projectionUG168_51_51_23_45
  rw [show 51 + 219 = 26 + 244 by decide, pluckerChunk_add, Nat.zero_add, projectionUG168_51_51_23_45_0]
  rw [show 244 = 26 + 218 by decide, pluckerChunk_add, Nat.zero_add, projectionUG168_51_51_23_45_1]
  rw [show 218 = 26 + 192 by decide, pluckerChunk_add, Nat.zero_add, projectionUG168_51_51_23_45_2]
  rw [show 192 = 26 + 166 by decide, pluckerChunk_add, Nat.zero_add, projectionUG168_51_51_23_45_3]
  rw [show 166 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, projectionUG168_51_51_23_45_4]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, projectionUG168_51_51_23_45_5]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, projectionUG168_51_51_23_45_6]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, projectionUG168_51_51_23_45_7]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, projectionUG168_51_51_23_45_8]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, projectionUG168_51_51_23_45_9]
  exact projectionUG168_51_51_23_45_10
private def cML_projectionUG168_51_51_23_46 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 443, 465, 486, 506, 525, 543, 560, 576, 591, 605, 618, 630, 641, 651, 660, 668, 675, 681, 686, 690, 693, 695]
private def rIL_projectionUG168_51_51_23_46 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675]
private theorem cMF_projectionUG168_51_51_23_46 : cFastB 51 51 23 219 51 51 = 696 := by decide +kernel
private theorem root_projectionUG168_51_51_23_46 : Nat.sqrt 696 = 26 := by decide +kernel
private theorem cm_projectionUG168_51_51_23_46 : buildCMid 51 51 23 219 (nmin (168 + 1) 51) 0 = cML_projectionUG168_51_51_23_46 := by decide +kernel
private theorem rl_projectionUG168_51_51_23_46 : buildRInf 46 696 200 1 = rIL_projectionUG168_51_51_23_46 := by decide +kernel
private theorem projectionUG168_51_51_23_46_0 : pluckerChunk 168 51 51 23 219 46 26 cML_projectionUG168_51_51_23_46 rIL_projectionUG168_51_51_23_46 696 26 244 0 0 = (191695, 9362205) := by decide +kernel
private theorem projectionUG168_51_51_23_46_1 : pluckerChunk 168 51 51 23 219 46 26 cML_projectionUG168_51_51_23_46 rIL_projectionUG168_51_51_23_46 696 26 218 191695 9362205 = (1260748, 64416859) := by decide +kernel
private theorem projectionUG168_51_51_23_46_2 : pluckerChunk 168 51 51 23 219 46 26 cML_projectionUG168_51_51_23_46 rIL_projectionUG168_51_51_23_46 696 26 192 1260748 64416859 = (2659814, 156590387) := by decide +kernel
private theorem projectionUG168_51_51_23_46_3 : pluckerChunk 168 51 51 23 219 46 26 cML_projectionUG168_51_51_23_46 rIL_projectionUG168_51_51_23_46 696 26 166 2659814 156590387 = (3588248, 241765243) := by decide +kernel
private theorem projectionUG168_51_51_23_46_4 : pluckerChunk 168 51 51 23 219 46 26 cML_projectionUG168_51_51_23_46 rIL_projectionUG168_51_51_23_46 696 26 140 3588248 241765243 = (4046442, 295498514) := by decide +kernel
private theorem projectionUG168_51_51_23_46_5 : pluckerChunk 168 51 51 23 219 46 26 cML_projectionUG168_51_51_23_46 rIL_projectionUG168_51_51_23_46 696 26 114 4046442 295498514 = (4116809, 305409018) := by decide +kernel
private theorem projectionUG168_51_51_23_46_6 : pluckerChunk 168 51 51 23 219 46 26 cML_projectionUG168_51_51_23_46 rIL_projectionUG168_51_51_23_46 696 26 88 4116809 305409018 = (4116809, 305409018) := by decide +kernel
private theorem projectionUG168_51_51_23_46_7 : pluckerChunk 168 51 51 23 219 46 26 cML_projectionUG168_51_51_23_46 rIL_projectionUG168_51_51_23_46 696 26 62 4116809 305409018 = (4116809, 305409018) := by decide +kernel
private theorem projectionUG168_51_51_23_46_8 : pluckerChunk 168 51 51 23 219 46 26 cML_projectionUG168_51_51_23_46 rIL_projectionUG168_51_51_23_46 696 26 36 4116809 305409018 = (4116809, 305409018) := by decide +kernel
private theorem projectionUG168_51_51_23_46_9 : pluckerChunk 168 51 51 23 219 46 26 cML_projectionUG168_51_51_23_46 rIL_projectionUG168_51_51_23_46 696 26 10 4116809 305409018 = (4116809, 305409018) := by decide +kernel
private theorem projectionUG168_51_51_23_46_10 : pluckerChunk 168 51 51 23 219 46 26 cML_projectionUG168_51_51_23_46 rIL_projectionUG168_51_51_23_46 696 10 0 4116809 305409018 = (4116809, 305409018) := by decide +kernel
theorem projectionUG168_51_51_23_46 : pluckerUGFast 168 51 51 23 219 46 = (4116809, 305409018) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG168_51_51_23_46 root_projectionUG168_51_51_23_46 cm_projectionUG168_51_51_23_46 rl_projectionUG168_51_51_23_46
  rw [show 51 + 219 = 26 + 244 by decide, pluckerChunk_add, Nat.zero_add, projectionUG168_51_51_23_46_0]
  rw [show 244 = 26 + 218 by decide, pluckerChunk_add, Nat.zero_add, projectionUG168_51_51_23_46_1]
  rw [show 218 = 26 + 192 by decide, pluckerChunk_add, Nat.zero_add, projectionUG168_51_51_23_46_2]
  rw [show 192 = 26 + 166 by decide, pluckerChunk_add, Nat.zero_add, projectionUG168_51_51_23_46_3]
  rw [show 166 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, projectionUG168_51_51_23_46_4]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, projectionUG168_51_51_23_46_5]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, projectionUG168_51_51_23_46_6]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, projectionUG168_51_51_23_46_7]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, projectionUG168_51_51_23_46_8]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, projectionUG168_51_51_23_46_9]
  exact projectionUG168_51_51_23_46_10
theorem projectionStats171_52_52_21 : triStatsFast 171 52 52 21 = (102784, 10080048, 3404698) := by decide +kernel

private theorem projectionRank125_171_52_52_21_0 : triRankChunk 125 52 52 21 70 102 0 = 396275 := by decide +kernel
private theorem projectionRank125_171_52_52_21_1 : triRankChunk 125 52 52 21 70 32 396275 = 3155135 := by decide +kernel
private theorem projectionRank125_171_52_52_21_2 : triRankChunk 125 52 52 21 32 0 3155135 = 3742832 := by decide +kernel
theorem projectionRank125_171_52_52_21 : triRankFastB 125 171 52 52 21 = 3742832 := by
  apply triRankFastB_of_chunk
  rw [show 171 + 1 = 70 + 102 by decide, triRankChunk_add, Nat.zero_add, projectionRank125_171_52_52_21_0]
  rw [show 102 = 70 + 32 by decide, triRankChunk_add, Nat.zero_add, projectionRank125_171_52_52_21_1]
  exact projectionRank125_171_52_52_21_2
private def cML_projectionUG171_52_52_21_1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 429, 451, 473, 494, 514, 533, 551, 568, 584, 599, 613, 626, 638, 649, 659, 668, 676, 683, 689, 694, 698, 701, 703]
private def rIL_projectionUG171_52_52_21_1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699]
private theorem cMF_projectionUG171_52_52_21_1 : cFastB 52 52 21 223 52 52 = 704 := by decide +kernel
private theorem root_projectionUG171_52_52_21_1 : Nat.sqrt 704 = 26 := by decide +kernel
private theorem cm_projectionUG171_52_52_21_1 : buildCMid 52 52 21 223 (nmin (171 + 1) 52) 0 = cML_projectionUG171_52_52_21_1 := by decide +kernel
private theorem rl_projectionUG171_52_52_21_1 : buildRInf 1 704 200 1 = rIL_projectionUG171_52_52_21_1 := by decide +kernel
private theorem projectionUG171_52_52_21_1_0 : pluckerChunk 171 52 52 21 223 1 26 cML_projectionUG171_52_52_21_1 rIL_projectionUG171_52_52_21_1 704 26 249 0 0 = (274687, 1052442) := by decide +kernel
private theorem projectionUG171_52_52_21_1_1 : pluckerChunk 171 52 52 21 223 1 26 cML_projectionUG171_52_52_21_1 rIL_projectionUG171_52_52_21_1 704 26 223 274687 1052442 = (1863939, 11328313) := by decide +kernel
private theorem projectionUG171_52_52_21_1_2 : pluckerChunk 171 52 52 21 223 1 26 cML_projectionUG171_52_52_21_1 rIL_projectionUG171_52_52_21_1 704 26 197 1863939 11328313 = (4272595, 46053735) := by decide +kernel
private theorem projectionUG171_52_52_21_1_3 : pluckerChunk 171 52 52 21 223 1 26 cML_projectionUG171_52_52_21_1 rIL_projectionUG171_52_52_21_1 704 26 171 4272595 46053735 = (6308429, 115759717) := by decide +kernel
private theorem projectionUG171_52_52_21_1_4 : pluckerChunk 171 52 52 21 223 1 26 cML_projectionUG171_52_52_21_1 rIL_projectionUG171_52_52_21_1 704 26 145 6308429 115759717 = (7875293, 209112275) := by decide +kernel
private theorem projectionUG171_52_52_21_1_5 : pluckerChunk 171 52 52 21 223 1 26 cML_projectionUG171_52_52_21_1 rIL_projectionUG171_52_52_21_1 704 26 119 7875293 209112275 = (8966253, 302086273) := by decide +kernel
private theorem projectionUG171_52_52_21_1_6 : pluckerChunk 171 52 52 21 223 1 26 cML_projectionUG171_52_52_21_1 rIL_projectionUG171_52_52_21_1 704 26 93 8966253 302086273 = (9582110, 370034772) := by decide +kernel
private theorem projectionUG171_52_52_21_1_7 : pluckerChunk 171 52 52 21 223 1 26 cML_projectionUG171_52_52_21_1 rIL_projectionUG171_52_52_21_1 704 26 67 9582110 370034772 = (9776967, 396164558) := by decide +kernel
private theorem projectionUG171_52_52_21_1_8 : pluckerChunk 171 52 52 21 223 1 26 cML_projectionUG171_52_52_21_1 rIL_projectionUG171_52_52_21_1 704 26 41 9776967 396164558 = (9784498, 397341115) := by decide +kernel
private theorem projectionUG171_52_52_21_1_9 : pluckerChunk 171 52 52 21 223 1 26 cML_projectionUG171_52_52_21_1 rIL_projectionUG171_52_52_21_1 704 26 15 9784498 397341115 = (9784498, 397341115) := by decide +kernel
private theorem projectionUG171_52_52_21_1_10 : pluckerChunk 171 52 52 21 223 1 26 cML_projectionUG171_52_52_21_1 rIL_projectionUG171_52_52_21_1 704 15 0 9784498 397341115 = (9784498, 397341115) := by decide +kernel
theorem projectionUG171_52_52_21_1 : pluckerUGFast 171 52 52 21 223 1 = (9784498, 397341115) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG171_52_52_21_1 root_projectionUG171_52_52_21_1 cm_projectionUG171_52_52_21_1 rl_projectionUG171_52_52_21_1
  rw [show 52 + 223 = 26 + 249 by decide, pluckerChunk_add, Nat.zero_add, projectionUG171_52_52_21_1_0]
  rw [show 249 = 26 + 223 by decide, pluckerChunk_add, Nat.zero_add, projectionUG171_52_52_21_1_1]
  rw [show 223 = 26 + 197 by decide, pluckerChunk_add, Nat.zero_add, projectionUG171_52_52_21_1_2]
  rw [show 197 = 26 + 171 by decide, pluckerChunk_add, Nat.zero_add, projectionUG171_52_52_21_1_3]
  rw [show 171 = 26 + 145 by decide, pluckerChunk_add, Nat.zero_add, projectionUG171_52_52_21_1_4]
  rw [show 145 = 26 + 119 by decide, pluckerChunk_add, Nat.zero_add, projectionUG171_52_52_21_1_5]
  rw [show 119 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, projectionUG171_52_52_21_1_6]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, projectionUG171_52_52_21_1_7]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, projectionUG171_52_52_21_1_8]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, projectionUG171_52_52_21_1_9]
  exact projectionUG171_52_52_21_1_10
private def cML_projectionUG171_52_52_21_2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 429, 451, 473, 494, 514, 533, 551, 568, 584, 599, 613, 626, 638, 649, 659, 668, 676, 683, 689, 694, 698, 701, 703]
private def rIL_projectionUG171_52_52_21_2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693]
private theorem cMF_projectionUG171_52_52_21_2 : cFastB 52 52 21 223 52 52 = 704 := by decide +kernel
private theorem root_projectionUG171_52_52_21_2 : Nat.sqrt 704 = 26 := by decide +kernel
private theorem cm_projectionUG171_52_52_21_2 : buildCMid 52 52 21 223 (nmin (171 + 1) 52) 0 = cML_projectionUG171_52_52_21_2 := by decide +kernel
private theorem rl_projectionUG171_52_52_21_2 : buildRInf 2 704 200 1 = rIL_projectionUG171_52_52_21_2 := by decide +kernel
private theorem projectionUG171_52_52_21_2_0 : pluckerChunk 171 52 52 21 223 2 26 cML_projectionUG171_52_52_21_2 rIL_projectionUG171_52_52_21_2 704 26 249 0 0 = (272958, 1318806) := by decide +kernel
private theorem projectionUG171_52_52_21_2_1 : pluckerChunk 171 52 52 21 223 2 26 cML_projectionUG171_52_52_21_2 rIL_projectionUG171_52_52_21_2 704 26 223 272958 1318806 = (1851186, 13113135) := by decide +kernel
private theorem projectionUG171_52_52_21_2_2 : pluckerChunk 171 52 52 21 223 2 26 cML_projectionUG171_52_52_21_2 rIL_projectionUG171_52_52_21_2 704 26 197 1851186 13113135 = (4231233, 51069778) := by decide +kernel
private theorem projectionUG171_52_52_21_2_3 : pluckerChunk 171 52 52 21 223 2 26 cML_projectionUG171_52_52_21_2 rIL_projectionUG171_52_52_21_2 704 26 171 4231233 51069778 = (6222174, 124087375) := by decide +kernel
private theorem projectionUG171_52_52_21_2_4 : pluckerChunk 171 52 52 21 223 2 26 cML_projectionUG171_52_52_21_2 rIL_projectionUG171_52_52_21_2 704 26 145 6222174 124087375 = (7741692, 218559051) := by decide +kernel
private theorem projectionUG171_52_52_21_2_5 : pluckerChunk 171 52 52 21 223 2 26 cML_projectionUG171_52_52_21_2 rIL_projectionUG171_52_52_21_2 704 26 119 7741692 218559051 = (8785306, 310190175) := by decide +kernel
private theorem projectionUG171_52_52_21_2_6 : pluckerChunk 171 52 52 21 223 2 26 cML_projectionUG171_52_52_21_2 rIL_projectionUG171_52_52_21_2 704 26 93 8785306 310190175 = (9354306, 374398397) := by decide +kernel
private theorem projectionUG171_52_52_21_2_7 : pluckerChunk 171 52 52 21 223 2 26 cML_projectionUG171_52_52_21_2 rIL_projectionUG171_52_52_21_2 704 26 67 9354306 374398397 = (9515597, 396405995) := by decide +kernel
private theorem projectionUG171_52_52_21_2_8 : pluckerChunk 171 52 52 21 223 2 26 cML_projectionUG171_52_52_21_2 rIL_projectionUG171_52_52_21_2 704 26 41 9515597 396405995 = (9519132, 396968099) := by decide +kernel
private theorem projectionUG171_52_52_21_2_9 : pluckerChunk 171 52 52 21 223 2 26 cML_projectionUG171_52_52_21_2 rIL_projectionUG171_52_52_21_2 704 26 15 9519132 396968099 = (9519132, 396968099) := by decide +kernel
private theorem projectionUG171_52_52_21_2_10 : pluckerChunk 171 52 52 21 223 2 26 cML_projectionUG171_52_52_21_2 rIL_projectionUG171_52_52_21_2 704 15 0 9519132 396968099 = (9519132, 396968099) := by decide +kernel
theorem projectionUG171_52_52_21_2 : pluckerUGFast 171 52 52 21 223 2 = (9519132, 396968099) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG171_52_52_21_2 root_projectionUG171_52_52_21_2 cm_projectionUG171_52_52_21_2 rl_projectionUG171_52_52_21_2
  rw [show 52 + 223 = 26 + 249 by decide, pluckerChunk_add, Nat.zero_add, projectionUG171_52_52_21_2_0]
  rw [show 249 = 26 + 223 by decide, pluckerChunk_add, Nat.zero_add, projectionUG171_52_52_21_2_1]
  rw [show 223 = 26 + 197 by decide, pluckerChunk_add, Nat.zero_add, projectionUG171_52_52_21_2_2]
  rw [show 197 = 26 + 171 by decide, pluckerChunk_add, Nat.zero_add, projectionUG171_52_52_21_2_3]
  rw [show 171 = 26 + 145 by decide, pluckerChunk_add, Nat.zero_add, projectionUG171_52_52_21_2_4]
  rw [show 145 = 26 + 119 by decide, pluckerChunk_add, Nat.zero_add, projectionUG171_52_52_21_2_5]
  rw [show 119 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, projectionUG171_52_52_21_2_6]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, projectionUG171_52_52_21_2_7]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, projectionUG171_52_52_21_2_8]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, projectionUG171_52_52_21_2_9]
  exact projectionUG171_52_52_21_2_10
private def cML_projectionUG171_52_52_21_52 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 429, 451, 473, 494, 514, 533, 551, 568, 584, 599, 613, 626, 638, 649, 659, 668, 676, 683, 689, 694, 698, 701, 703]
private def rIL_projectionUG171_52_52_21_52 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675]
private theorem cMF_projectionUG171_52_52_21_52 : cFastB 52 52 21 223 52 52 = 704 := by decide +kernel
private theorem root_projectionUG171_52_52_21_52 : Nat.sqrt 704 = 26 := by decide +kernel
private theorem cm_projectionUG171_52_52_21_52 : buildCMid 52 52 21 223 (nmin (171 + 1) 52) 0 = cML_projectionUG171_52_52_21_52 := by decide +kernel
private theorem rl_projectionUG171_52_52_21_52 : buildRInf 52 704 200 1 = rIL_projectionUG171_52_52_21_52 := by decide +kernel
private theorem projectionUG171_52_52_21_52_0 : pluckerChunk 171 52 52 21 223 52 26 cML_projectionUG171_52_52_21_52 rIL_projectionUG171_52_52_21_52 704 26 249 0 0 = (186508, 10228056) := by decide +kernel
private theorem projectionUG171_52_52_21_52_1 : pluckerChunk 171 52 52 21 223 52 26 cML_projectionUG171_52_52_21_52 rIL_projectionUG171_52_52_21_52 704 26 223 186508 10228056 = (1216726, 69533467) := by decide +kernel
private theorem projectionUG171_52_52_21_52_2 : pluckerChunk 171 52 52 21 223 52 26 cML_projectionUG171_52_52_21_52 rIL_projectionUG171_52_52_21_52 704 26 197 1216726 69533467 = (2579114, 166671780) := by decide +kernel
private theorem projectionUG171_52_52_21_52_3 : pluckerChunk 171 52 52 21 223 52 26 cML_projectionUG171_52_52_21_52 rIL_projectionUG171_52_52_21_52 704 26 171 2579114 166671780 = (3465428, 252796026) := by decide +kernel
private theorem projectionUG171_52_52_21_52_4 : pluckerChunk 171 52 52 21 223 52 26 cML_projectionUG171_52_52_21_52 rIL_projectionUG171_52_52_21_52 704 26 145 3465428 252796026 = (3876753, 303262933) := by decide +kernel
private theorem projectionUG171_52_52_21_52_5 : pluckerChunk 171 52 52 21 223 52 26 cML_projectionUG171_52_52_21_52 rIL_projectionUG171_52_52_21_52 704 26 119 3876753 303262933 = (3925418, 310383337) := by decide +kernel
private theorem projectionUG171_52_52_21_52_6 : pluckerChunk 171 52 52 21 223 52 26 cML_projectionUG171_52_52_21_52 rIL_projectionUG171_52_52_21_52 704 26 93 3925418 310383337 = (3925418, 310383337) := by decide +kernel
private theorem projectionUG171_52_52_21_52_7 : pluckerChunk 171 52 52 21 223 52 26 cML_projectionUG171_52_52_21_52 rIL_projectionUG171_52_52_21_52 704 26 67 3925418 310383337 = (3925418, 310383337) := by decide +kernel
private theorem projectionUG171_52_52_21_52_8 : pluckerChunk 171 52 52 21 223 52 26 cML_projectionUG171_52_52_21_52 rIL_projectionUG171_52_52_21_52 704 26 41 3925418 310383337 = (3925418, 310383337) := by decide +kernel
private theorem projectionUG171_52_52_21_52_9 : pluckerChunk 171 52 52 21 223 52 26 cML_projectionUG171_52_52_21_52 rIL_projectionUG171_52_52_21_52 704 26 15 3925418 310383337 = (3925418, 310383337) := by decide +kernel
private theorem projectionUG171_52_52_21_52_10 : pluckerChunk 171 52 52 21 223 52 26 cML_projectionUG171_52_52_21_52 rIL_projectionUG171_52_52_21_52 704 15 0 3925418 310383337 = (3925418, 310383337) := by decide +kernel
theorem projectionUG171_52_52_21_52 : pluckerUGFast 171 52 52 21 223 52 = (3925418, 310383337) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG171_52_52_21_52 root_projectionUG171_52_52_21_52 cm_projectionUG171_52_52_21_52 rl_projectionUG171_52_52_21_52
  rw [show 52 + 223 = 26 + 249 by decide, pluckerChunk_add, Nat.zero_add, projectionUG171_52_52_21_52_0]
  rw [show 249 = 26 + 223 by decide, pluckerChunk_add, Nat.zero_add, projectionUG171_52_52_21_52_1]
  rw [show 223 = 26 + 197 by decide, pluckerChunk_add, Nat.zero_add, projectionUG171_52_52_21_52_2]
  rw [show 197 = 26 + 171 by decide, pluckerChunk_add, Nat.zero_add, projectionUG171_52_52_21_52_3]
  rw [show 171 = 26 + 145 by decide, pluckerChunk_add, Nat.zero_add, projectionUG171_52_52_21_52_4]
  rw [show 145 = 26 + 119 by decide, pluckerChunk_add, Nat.zero_add, projectionUG171_52_52_21_52_5]
  rw [show 119 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, projectionUG171_52_52_21_52_6]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, projectionUG171_52_52_21_52_7]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, projectionUG171_52_52_21_52_8]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, projectionUG171_52_52_21_52_9]
  exact projectionUG171_52_52_21_52_10
private def cML_projectionUG171_52_52_21_73 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 429, 451, 473, 494, 514, 533, 551, 568, 584, 599, 613, 626, 638, 649, 659, 668, 676, 683, 689, 694, 698, 701, 703]
private def rIL_projectionUG171_52_52_21_73 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675]
private theorem cMF_projectionUG171_52_52_21_73 : cFastB 52 52 21 223 52 52 = 704 := by decide +kernel
private theorem root_projectionUG171_52_52_21_73 : Nat.sqrt 704 = 26 := by decide +kernel
private theorem cm_projectionUG171_52_52_21_73 : buildCMid 52 52 21 223 (nmin (171 + 1) 52) 0 = cML_projectionUG171_52_52_21_73 := by decide +kernel
private theorem rl_projectionUG171_52_52_21_73 : buildRInf 73 704 200 1 = rIL_projectionUG171_52_52_21_73 := by decide +kernel
private theorem projectionUG171_52_52_21_73_0 : pluckerChunk 171 52 52 21 223 73 26 cML_projectionUG171_52_52_21_73 rIL_projectionUG171_52_52_21_73 704 26 249 0 0 = (150199, 11392002) := by decide +kernel
private theorem projectionUG171_52_52_21_73_1 : pluckerChunk 171 52 52 21 223 73 26 cML_projectionUG171_52_52_21_73 rIL_projectionUG171_52_52_21_73 704 26 223 150199 11392002 = (950383, 74301286) := by decide +kernel
private theorem projectionUG171_52_52_21_73_2 : pluckerChunk 171 52 52 21 223 73 26 cML_projectionUG171_52_52_21_73 rIL_projectionUG171_52_52_21_73 704 26 197 950383 74301286 = (1928387, 164467767) := by decide +kernel
private theorem projectionUG171_52_52_21_73_3 : pluckerChunk 171 52 52 21 223 73 26 cML_projectionUG171_52_52_21_73 rIL_projectionUG171_52_52_21_73 704 26 171 1928387 164467767 = (2430398, 223632762) := by decide +kernel
private theorem projectionUG171_52_52_21_73_4 : pluckerChunk 171 52 52 21 223 73 26 cML_projectionUG171_52_52_21_73 rIL_projectionUG171_52_52_21_73 704 26 145 2430398 223632762 = (2521862, 236603498) := by decide +kernel
private theorem projectionUG171_52_52_21_73_5 : pluckerChunk 171 52 52 21 223 73 26 cML_projectionUG171_52_52_21_73 rIL_projectionUG171_52_52_21_73 704 26 119 2521862 236603498 = (2521862, 236603498) := by decide +kernel
private theorem projectionUG171_52_52_21_73_6 : pluckerChunk 171 52 52 21 223 73 26 cML_projectionUG171_52_52_21_73 rIL_projectionUG171_52_52_21_73 704 26 93 2521862 236603498 = (2521862, 236603498) := by decide +kernel
private theorem projectionUG171_52_52_21_73_7 : pluckerChunk 171 52 52 21 223 73 26 cML_projectionUG171_52_52_21_73 rIL_projectionUG171_52_52_21_73 704 26 67 2521862 236603498 = (2521862, 236603498) := by decide +kernel
private theorem projectionUG171_52_52_21_73_8 : pluckerChunk 171 52 52 21 223 73 26 cML_projectionUG171_52_52_21_73 rIL_projectionUG171_52_52_21_73 704 26 41 2521862 236603498 = (2521862, 236603498) := by decide +kernel
private theorem projectionUG171_52_52_21_73_9 : pluckerChunk 171 52 52 21 223 73 26 cML_projectionUG171_52_52_21_73 rIL_projectionUG171_52_52_21_73 704 26 15 2521862 236603498 = (2521862, 236603498) := by decide +kernel
private theorem projectionUG171_52_52_21_73_10 : pluckerChunk 171 52 52 21 223 73 26 cML_projectionUG171_52_52_21_73 rIL_projectionUG171_52_52_21_73 704 15 0 2521862 236603498 = (2521862, 236603498) := by decide +kernel
theorem projectionUG171_52_52_21_73 : pluckerUGFast 171 52 52 21 223 73 = (2521862, 236603498) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG171_52_52_21_73 root_projectionUG171_52_52_21_73 cm_projectionUG171_52_52_21_73 rl_projectionUG171_52_52_21_73
  rw [show 52 + 223 = 26 + 249 by decide, pluckerChunk_add, Nat.zero_add, projectionUG171_52_52_21_73_0]
  rw [show 249 = 26 + 223 by decide, pluckerChunk_add, Nat.zero_add, projectionUG171_52_52_21_73_1]
  rw [show 223 = 26 + 197 by decide, pluckerChunk_add, Nat.zero_add, projectionUG171_52_52_21_73_2]
  rw [show 197 = 26 + 171 by decide, pluckerChunk_add, Nat.zero_add, projectionUG171_52_52_21_73_3]
  rw [show 171 = 26 + 145 by decide, pluckerChunk_add, Nat.zero_add, projectionUG171_52_52_21_73_4]
  rw [show 145 = 26 + 119 by decide, pluckerChunk_add, Nat.zero_add, projectionUG171_52_52_21_73_5]
  rw [show 119 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, projectionUG171_52_52_21_73_6]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, projectionUG171_52_52_21_73_7]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, projectionUG171_52_52_21_73_8]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, projectionUG171_52_52_21_73_9]
  exact projectionUG171_52_52_21_73_10
theorem projectionStats172_53_53_24 : triStatsFast 172 53 53 24 = (109875, 10857500, 3754100) := by decide +kernel

private theorem projectionRank126_172_53_53_24_0 : triRankChunk 126 53 53 24 70 103 0 = 429240 := by decide +kernel
private theorem projectionRank126_172_53_53_24_1 : triRankChunk 126 53 53 24 70 33 429240 = 3378154 := by decide +kernel
private theorem projectionRank126_172_53_53_24_2 : triRankChunk 126 53 53 24 33 0 3378154 = 4033309 := by decide +kernel
theorem projectionRank126_172_53_53_24 : triRankFastB 126 172 53 53 24 = 4033309 := by
  apply triRankFastB_of_chunk
  rw [show 172 + 1 = 70 + 103 by decide, triRankChunk_add, Nat.zero_add, projectionRank126_172_53_53_24_0]
  rw [show 103 = 70 + 33 by decide, triRankChunk_add, Nat.zero_add, projectionRank126_172_53_53_24_1]
  exact projectionRank126_172_53_53_24_2
private def cML_projectionUG172_53_53_24_2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 474, 497, 519, 540, 560, 579, 597, 614, 630, 645, 659, 672, 684, 695, 705, 714, 722, 729, 735, 740, 744, 747, 749]
private def rIL_projectionUG172_53_53_24_2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747]
private theorem cMF_projectionUG172_53_53_24_2 : cFastB 53 53 24 225 53 53 = 750 := by decide +kernel
private theorem root_projectionUG172_53_53_24_2 : Nat.sqrt 750 = 27 := by decide +kernel
private theorem cm_projectionUG172_53_53_24_2 : buildCMid 53 53 24 225 (nmin (172 + 1) 53) 0 = cML_projectionUG172_53_53_24_2 := by decide +kernel
private theorem rl_projectionUG172_53_53_24_2 : buildRInf 2 750 200 1 = rIL_projectionUG172_53_53_24_2 := by decide +kernel
private theorem projectionUG172_53_53_24_2_0 : pluckerChunk 172 53 53 24 225 2 27 cML_projectionUG172_53_53_24_2 rIL_projectionUG172_53_53_24_2 750 26 252 0 0 = (274687, 1327129) := by decide +kernel
private theorem projectionUG172_53_53_24_2_1 : pluckerChunk 172 53 53 24 225 2 27 cML_projectionUG172_53_53_24_2 rIL_projectionUG172_53_53_24_2 750 26 226 274687 1327129 = (1873816, 13204347) := by decide +kernel
private theorem projectionUG172_53_53_24_2_2 : pluckerChunk 172 53 53 24 225 2 27 cML_projectionUG172_53_53_24_2 rIL_projectionUG172_53_53_24_2 750 26 200 1873816 13204347 = (4433973, 51727731) := by decide +kernel
private theorem projectionUG172_53_53_24_2_3 : pluckerChunk 172 53 53 24 225 2 27 cML_projectionUG172_53_53_24_2 rIL_projectionUG172_53_53_24_2 750 26 174 4433973 51727731 = (6594409, 127659180) := by decide +kernel
private theorem projectionUG172_53_53_24_2_4 : pluckerChunk 172 53 53 24 225 2 27 cML_projectionUG172_53_53_24_2 rIL_projectionUG172_53_53_24_2 750 26 148 6594409 127659180 = (8254483, 228136973) := by decide +kernel
private theorem projectionUG172_53_53_24_2_5 : pluckerChunk 172 53 53 24 225 2 27 cML_projectionUG172_53_53_24_2 rIL_projectionUG172_53_53_24_2 750 26 122 8254483 228136973 = (9407557, 327481114) := by decide +kernel
private theorem projectionUG172_53_53_24_2_6 : pluckerChunk 172 53 53 24 225 2 27 cML_projectionUG172_53_53_24_2 rIL_projectionUG172_53_53_24_2 750 26 96 9407557 327481114 = (10054597, 399449193) := by decide +kernel
private theorem projectionUG172_53_53_24_2_7 : pluckerChunk 172 53 53 24 225 2 27 cML_projectionUG172_53_53_24_2 rIL_projectionUG172_53_53_24_2 750 26 70 10054597 399449193 = (10256981, 426755979) := by decide +kernel
private theorem projectionUG172_53_53_24_2_8 : pluckerChunk 172 53 53 24 225 2 27 cML_projectionUG172_53_53_24_2 rIL_projectionUG172_53_53_24_2 750 26 44 10256981 426755979 = (10264642, 427959820) := by decide +kernel
private theorem projectionUG172_53_53_24_2_9 : pluckerChunk 172 53 53 24 225 2 27 cML_projectionUG172_53_53_24_2 rIL_projectionUG172_53_53_24_2 750 26 18 10264642 427959820 = (10264642, 427959820) := by decide +kernel
private theorem projectionUG172_53_53_24_2_10 : pluckerChunk 172 53 53 24 225 2 27 cML_projectionUG172_53_53_24_2 rIL_projectionUG172_53_53_24_2 750 18 0 10264642 427959820 = (10264642, 427959820) := by decide +kernel
theorem projectionUG172_53_53_24_2 : pluckerUGFast 172 53 53 24 225 2 = (10264642, 427959820) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG172_53_53_24_2 root_projectionUG172_53_53_24_2 cm_projectionUG172_53_53_24_2 rl_projectionUG172_53_53_24_2
  rw [show 53 + 225 = 26 + 252 by decide, pluckerChunk_add, Nat.zero_add, projectionUG172_53_53_24_2_0]
  rw [show 252 = 26 + 226 by decide, pluckerChunk_add, Nat.zero_add, projectionUG172_53_53_24_2_1]
  rw [show 226 = 26 + 200 by decide, pluckerChunk_add, Nat.zero_add, projectionUG172_53_53_24_2_2]
  rw [show 200 = 26 + 174 by decide, pluckerChunk_add, Nat.zero_add, projectionUG172_53_53_24_2_3]
  rw [show 174 = 26 + 148 by decide, pluckerChunk_add, Nat.zero_add, projectionUG172_53_53_24_2_4]
  rw [show 148 = 26 + 122 by decide, pluckerChunk_add, Nat.zero_add, projectionUG172_53_53_24_2_5]
  rw [show 122 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, projectionUG172_53_53_24_2_6]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, projectionUG172_53_53_24_2_7]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, projectionUG172_53_53_24_2_8]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, projectionUG172_53_53_24_2_9]
  exact projectionUG172_53_53_24_2_10
private def cML_projectionUG172_53_53_24_4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 474, 497, 519, 540, 560, 579, 597, 614, 630, 645, 659, 672, 684, 695, 705, 714, 722, 729, 735, 740, 744, 747, 749]
private def rIL_projectionUG172_53_53_24_4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726]
private theorem cMF_projectionUG172_53_53_24_4 : cFastB 53 53 24 225 53 53 = 750 := by decide +kernel
private theorem root_projectionUG172_53_53_24_4 : Nat.sqrt 750 = 27 := by decide +kernel
private theorem cm_projectionUG172_53_53_24_4 : buildCMid 53 53 24 225 (nmin (172 + 1) 53) 0 = cML_projectionUG172_53_53_24_4 := by decide +kernel
private theorem rl_projectionUG172_53_53_24_4 : buildRInf 4 750 200 1 = rIL_projectionUG172_53_53_24_4 := by decide +kernel
private theorem projectionUG172_53_53_24_4_0 : pluckerChunk 172 53 53 24 225 4 27 cML_projectionUG172_53_53_24_4 rIL_projectionUG172_53_53_24_4 750 26 252 0 0 = (271229, 1852941) := by decide +kernel
private theorem projectionUG172_53_53_24_4_1 : pluckerChunk 172 53 53 24 225 4 27 cML_projectionUG172_53_53_24_4 rIL_projectionUG172_53_53_24_4 750 26 226 271229 1852941 = (1848310, 16724028) := by decide +kernel
private theorem projectionUG172_53_53_24_4_2 : pluckerChunk 172 53 53 24 225 4 27 cML_projectionUG172_53_53_24_4 rIL_projectionUG172_53_53_24_4 750 26 200 1848310 16724028 = (4350866, 61649295) := by decide +kernel
private theorem projectionUG172_53_53_24_4_3 : pluckerChunk 172 53 53 24 225 4 27 cML_projectionUG172_53_53_24_4 rIL_projectionUG172_53_53_24_4 750 26 174 4350866 61649295 = (6423559, 143819591) := by decide +kernel
private theorem projectionUG172_53_53_24_4_4 : pluckerChunk 172 53 53 24 225 4 27 cML_projectionUG172_53_53_24_4 rIL_projectionUG172_53_53_24_4 750 26 148 6423559 143819591 = (7992061, 246184698) := by decide +kernel
private theorem projectionUG172_53_53_24_4_5 : pluckerChunk 172 53 53 24 225 4 27 cML_projectionUG172_53_53_24_4 rIL_projectionUG172_53_53_24_4 750 26 122 7992061 246184698 = (9053563, 342654409) := by decide +kernel
private theorem projectionUG172_53_53_24_4_6 : pluckerChunk 172 53 53 24 225 4 27 cML_projectionUG172_53_53_24_4 rIL_projectionUG172_53_53_24_4 750 26 96 9053563 342654409 = (9610136, 407134023) := by decide +kernel
private theorem projectionUG172_53_53_24_4_7 : pluckerChunk 172 53 53 24 225 4 27 cML_projectionUG172_53_53_24_4 rIL_projectionUG172_53_53_24_4 750 26 70 9610136 407134023 = (9749522, 426546059) := by decide +kernel
private theorem projectionUG172_53_53_24_4_8 : pluckerChunk 172 53 53 24 225 4 27 cML_projectionUG172_53_53_24_4 rIL_projectionUG172_53_53_24_4 750 26 44 9749522 426546059 = (9750960, 426779976) := by decide +kernel
private theorem projectionUG172_53_53_24_4_9 : pluckerChunk 172 53 53 24 225 4 27 cML_projectionUG172_53_53_24_4 rIL_projectionUG172_53_53_24_4 750 26 18 9750960 426779976 = (9750960, 426779976) := by decide +kernel
private theorem projectionUG172_53_53_24_4_10 : pluckerChunk 172 53 53 24 225 4 27 cML_projectionUG172_53_53_24_4 rIL_projectionUG172_53_53_24_4 750 18 0 9750960 426779976 = (9750960, 426779976) := by decide +kernel
theorem projectionUG172_53_53_24_4 : pluckerUGFast 172 53 53 24 225 4 = (9750960, 426779976) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG172_53_53_24_4 root_projectionUG172_53_53_24_4 cm_projectionUG172_53_53_24_4 rl_projectionUG172_53_53_24_4
  rw [show 53 + 225 = 26 + 252 by decide, pluckerChunk_add, Nat.zero_add, projectionUG172_53_53_24_4_0]
  rw [show 252 = 26 + 226 by decide, pluckerChunk_add, Nat.zero_add, projectionUG172_53_53_24_4_1]
  rw [show 226 = 26 + 200 by decide, pluckerChunk_add, Nat.zero_add, projectionUG172_53_53_24_4_2]
  rw [show 200 = 26 + 174 by decide, pluckerChunk_add, Nat.zero_add, projectionUG172_53_53_24_4_3]
  rw [show 174 = 26 + 148 by decide, pluckerChunk_add, Nat.zero_add, projectionUG172_53_53_24_4_4]
  rw [show 148 = 26 + 122 by decide, pluckerChunk_add, Nat.zero_add, projectionUG172_53_53_24_4_5]
  rw [show 122 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, projectionUG172_53_53_24_4_6]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, projectionUG172_53_53_24_4_7]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, projectionUG172_53_53_24_4_8]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, projectionUG172_53_53_24_4_9]
  exact projectionUG172_53_53_24_4_10
private def cML_projectionUG172_53_53_24_45 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 474, 497, 519, 540, 560, 579, 597, 614, 630, 645, 659, 672, 684, 695, 705, 714, 722, 729, 735, 740, 744, 747, 749]
private def rIL_projectionUG172_53_53_24_45 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721]
private theorem cMF_projectionUG172_53_53_24_45 : cFastB 53 53 24 225 53 53 = 750 := by decide +kernel
private theorem root_projectionUG172_53_53_24_45 : Nat.sqrt 750 = 27 := by decide +kernel
private theorem cm_projectionUG172_53_53_24_45 : buildCMid 53 53 24 225 (nmin (172 + 1) 53) 0 = cML_projectionUG172_53_53_24_45 := by decide +kernel
private theorem rl_projectionUG172_53_53_24_45 : buildRInf 45 750 200 1 = rIL_projectionUG172_53_53_24_45 := by decide +kernel
private theorem projectionUG172_53_53_24_45_0 : pluckerChunk 172 53 53 24 225 45 27 cML_projectionUG172_53_53_24_45 rIL_projectionUG172_53_53_24_45 750 26 252 0 0 = (200340, 9583860) := by decide +kernel
private theorem projectionUG172_53_53_24_45_1 : pluckerChunk 172 53 53 24 225 45 27 cML_projectionUG172_53_53_24_45 rIL_projectionUG172_53_53_24_45 750 26 226 200340 9583860 = (1325549, 66382625) := by decide +kernel
private theorem projectionUG172_53_53_24_45_2 : pluckerChunk 172 53 53 24 225 45 27 cML_projectionUG172_53_53_24_45 rIL_projectionUG172_53_53_24_45 750 26 200 1325549 66382625 = (2943380, 168622764) := by decide +kernel
private theorem projectionUG172_53_53_24_45_3 : pluckerChunk 172 53 53 24 225 45 27 cML_projectionUG172_53_53_24_45 rIL_projectionUG172_53_53_24_45 750 26 174 2943380 168622764 = (4056414, 267748167) := by decide +kernel
private theorem projectionUG172_53_53_24_45_4 : pluckerChunk 172 53 53 24 225 45 27 cML_projectionUG172_53_53_24_45 rIL_projectionUG172_53_53_24_45 750 26 148 4056414 267748167 = (4662453, 337293935) := by decide +kernel
private theorem projectionUG172_53_53_24_45_5 : pluckerChunk 172 53 53 24 225 45 27 cML_projectionUG172_53_53_24_45 rIL_projectionUG172_53_53_24_45 750 26 122 4662453 337293935 = (4805687, 357225383) := by decide +kernel
private theorem projectionUG172_53_53_24_45_6 : pluckerChunk 172 53 53 24 225 45 27 cML_projectionUG172_53_53_24_45 rIL_projectionUG172_53_53_24_45 750 26 96 4805687 357225383 = (4805820, 357247631) := by decide +kernel
private theorem projectionUG172_53_53_24_45_7 : pluckerChunk 172 53 53 24 225 45 27 cML_projectionUG172_53_53_24_45 rIL_projectionUG172_53_53_24_45 750 26 70 4805820 357247631 = (4805820, 357247631) := by decide +kernel
private theorem projectionUG172_53_53_24_45_8 : pluckerChunk 172 53 53 24 225 45 27 cML_projectionUG172_53_53_24_45 rIL_projectionUG172_53_53_24_45 750 26 44 4805820 357247631 = (4805820, 357247631) := by decide +kernel
private theorem projectionUG172_53_53_24_45_9 : pluckerChunk 172 53 53 24 225 45 27 cML_projectionUG172_53_53_24_45 rIL_projectionUG172_53_53_24_45 750 26 18 4805820 357247631 = (4805820, 357247631) := by decide +kernel
private theorem projectionUG172_53_53_24_45_10 : pluckerChunk 172 53 53 24 225 45 27 cML_projectionUG172_53_53_24_45 rIL_projectionUG172_53_53_24_45 750 18 0 4805820 357247631 = (4805820, 357247631) := by decide +kernel
theorem projectionUG172_53_53_24_45 : pluckerUGFast 172 53 53 24 225 45 = (4805820, 357247631) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG172_53_53_24_45 root_projectionUG172_53_53_24_45 cm_projectionUG172_53_53_24_45 rl_projectionUG172_53_53_24_45
  rw [show 53 + 225 = 26 + 252 by decide, pluckerChunk_add, Nat.zero_add, projectionUG172_53_53_24_45_0]
  rw [show 252 = 26 + 226 by decide, pluckerChunk_add, Nat.zero_add, projectionUG172_53_53_24_45_1]
  rw [show 226 = 26 + 200 by decide, pluckerChunk_add, Nat.zero_add, projectionUG172_53_53_24_45_2]
  rw [show 200 = 26 + 174 by decide, pluckerChunk_add, Nat.zero_add, projectionUG172_53_53_24_45_3]
  rw [show 174 = 26 + 148 by decide, pluckerChunk_add, Nat.zero_add, projectionUG172_53_53_24_45_4]
  rw [show 148 = 26 + 122 by decide, pluckerChunk_add, Nat.zero_add, projectionUG172_53_53_24_45_5]
  rw [show 122 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, projectionUG172_53_53_24_45_6]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, projectionUG172_53_53_24_45_7]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, projectionUG172_53_53_24_45_8]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, projectionUG172_53_53_24_45_9]
  exact projectionUG172_53_53_24_45_10
private def cML_projectionUG172_53_53_24_48 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 474, 497, 519, 540, 560, 579, 597, 614, 630, 645, 659, 672, 684, 695, 705, 714, 722, 729, 735, 740, 744, 747, 749]
private def rIL_projectionUG172_53_53_24_48 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721]
private theorem cMF_projectionUG172_53_53_24_48 : cFastB 53 53 24 225 53 53 = 750 := by decide +kernel
private theorem root_projectionUG172_53_53_24_48 : Nat.sqrt 750 = 27 := by decide +kernel
private theorem cm_projectionUG172_53_53_24_48 : buildCMid 53 53 24 225 (nmin (172 + 1) 53) 0 = cML_projectionUG172_53_53_24_48 := by decide +kernel
private theorem rl_projectionUG172_53_53_24_48 : buildRInf 48 750 200 1 = rIL_projectionUG172_53_53_24_48 := by decide +kernel
private theorem projectionUG172_53_53_24_48_0 : pluckerChunk 172 53 53 24 225 48 27 cML_projectionUG172_53_53_24_48 rIL_projectionUG172_53_53_24_48 750 26 252 0 0 = (195153, 9921309) := by decide +kernel
private theorem projectionUG172_53_53_24_48_1 : pluckerChunk 172 53 53 24 225 48 27 cML_projectionUG172_53_53_24_48 rIL_projectionUG172_53_53_24_48 750 26 226 195153 9921309 = (1287299, 68333069) := by decide +kernel
private theorem projectionUG172_53_53_24_48_2 : pluckerChunk 172 53 53 24 225 48 27 cML_projectionUG172_53_53_24_48 rIL_projectionUG172_53_53_24_48 750 26 200 1287299 68333069 = (2846705, 171544569) := by decide +kernel
private theorem projectionUG172_53_53_24_48_3 : pluckerChunk 172 53 53 24 225 48 27 cML_projectionUG172_53_53_24_48 rIL_projectionUG172_53_53_24_48 750 26 174 2846705 171544569 = (3901239, 268602426) := by decide +kernel
private theorem projectionUG172_53_53_24_48_4 : pluckerChunk 172 53 53 24 225 48 27 cML_projectionUG172_53_53_24_48 rIL_projectionUG172_53_53_24_48 750 26 148 3901239 268602426 = (4448854, 333046661) := by decide +kernel
private theorem projectionUG172_53_53_24_48_5 : pluckerChunk 172 53 53 24 225 48 27 cML_projectionUG172_53_53_24_48 rIL_projectionUG172_53_53_24_48 750 26 122 4448854 333046661 = (4554843, 348067523) := by decide +kernel
private theorem projectionUG172_53_53_24_48_6 : pluckerChunk 172 53 53 24 225 48 27 cML_projectionUG172_53_53_24_48 rIL_projectionUG172_53_53_24_48 750 26 96 4554843 348067523 = (4554843, 348067523) := by decide +kernel
private theorem projectionUG172_53_53_24_48_7 : pluckerChunk 172 53 53 24 225 48 27 cML_projectionUG172_53_53_24_48 rIL_projectionUG172_53_53_24_48 750 26 70 4554843 348067523 = (4554843, 348067523) := by decide +kernel
private theorem projectionUG172_53_53_24_48_8 : pluckerChunk 172 53 53 24 225 48 27 cML_projectionUG172_53_53_24_48 rIL_projectionUG172_53_53_24_48 750 26 44 4554843 348067523 = (4554843, 348067523) := by decide +kernel
private theorem projectionUG172_53_53_24_48_9 : pluckerChunk 172 53 53 24 225 48 27 cML_projectionUG172_53_53_24_48 rIL_projectionUG172_53_53_24_48 750 26 18 4554843 348067523 = (4554843, 348067523) := by decide +kernel
private theorem projectionUG172_53_53_24_48_10 : pluckerChunk 172 53 53 24 225 48 27 cML_projectionUG172_53_53_24_48 rIL_projectionUG172_53_53_24_48 750 18 0 4554843 348067523 = (4554843, 348067523) := by decide +kernel
theorem projectionUG172_53_53_24_48 : pluckerUGFast 172 53 53 24 225 48 = (4554843, 348067523) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG172_53_53_24_48 root_projectionUG172_53_53_24_48 cm_projectionUG172_53_53_24_48 rl_projectionUG172_53_53_24_48
  rw [show 53 + 225 = 26 + 252 by decide, pluckerChunk_add, Nat.zero_add, projectionUG172_53_53_24_48_0]
  rw [show 252 = 26 + 226 by decide, pluckerChunk_add, Nat.zero_add, projectionUG172_53_53_24_48_1]
  rw [show 226 = 26 + 200 by decide, pluckerChunk_add, Nat.zero_add, projectionUG172_53_53_24_48_2]
  rw [show 200 = 26 + 174 by decide, pluckerChunk_add, Nat.zero_add, projectionUG172_53_53_24_48_3]
  rw [show 174 = 26 + 148 by decide, pluckerChunk_add, Nat.zero_add, projectionUG172_53_53_24_48_4]
  rw [show 148 = 26 + 122 by decide, pluckerChunk_add, Nat.zero_add, projectionUG172_53_53_24_48_5]
  rw [show 122 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, projectionUG172_53_53_24_48_6]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, projectionUG172_53_53_24_48_7]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, projectionUG172_53_53_24_48_8]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, projectionUG172_53_53_24_48_9]
  exact projectionUG172_53_53_24_48_10
private def cML_projectionUG172_53_53_24_53 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 474, 497, 519, 540, 560, 579, 597, 614, 630, 645, 659, 672, 684, 695, 705, 714, 722, 729, 735, 740, 744, 747, 749]
private def rIL_projectionUG172_53_53_24_53 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721]
private theorem cMF_projectionUG172_53_53_24_53 : cFastB 53 53 24 225 53 53 = 750 := by decide +kernel
private theorem root_projectionUG172_53_53_24_53 : Nat.sqrt 750 = 27 := by decide +kernel
private theorem cm_projectionUG172_53_53_24_53 : buildCMid 53 53 24 225 (nmin (172 + 1) 53) 0 = cML_projectionUG172_53_53_24_53 := by decide +kernel
private theorem rl_projectionUG172_53_53_24_53 : buildRInf 53 750 200 1 = rIL_projectionUG172_53_53_24_53 := by decide +kernel
private theorem projectionUG172_53_53_24_53_0 : pluckerChunk 172 53 53 24 225 53 27 cML_projectionUG172_53_53_24_53 rIL_projectionUG172_53_53_24_53 750 26 252 0 0 = (186508, 10414564) := by decide +kernel
private theorem projectionUG172_53_53_24_53_1 : pluckerChunk 172 53 53 24 225 53 27 cML_projectionUG172_53_53_24_53 rIL_projectionUG172_53_53_24_53 750 26 226 186508 10414564 = (1223549, 71073809) := by decide +kernel
private theorem projectionUG172_53_53_24_53_2 : pluckerChunk 172 53 53 24 225 53 27 cML_projectionUG172_53_53_24_53 rIL_projectionUG172_53_53_24_53 750 26 200 1223549 71073809 = (2685580, 175125244) := by decide +kernel
private theorem projectionUG172_53_53_24_53_3 : pluckerChunk 172 53 53 24 225 53 27 cML_projectionUG172_53_53_24_53 rIL_projectionUG172_53_53_24_53 750 26 174 2685580 175125244 = (3642614, 267957191) := by decide +kernel
private theorem projectionUG172_53_53_24_53_4 : pluckerChunk 172 53 53 24 225 53 27 cML_projectionUG172_53_53_24_53 rIL_projectionUG172_53_53_24_53 750 26 148 3642614 267957191 = (4093563, 323207973) := by decide +kernel
private theorem projectionUG172_53_53_24_53_5 : pluckerChunk 172 53 53 24 225 53 27 cML_projectionUG172_53_53_24_53 rIL_projectionUG172_53_53_24_53 750 26 122 4093563 323207973 = (4151548, 331683483) := by decide +kernel
private theorem projectionUG172_53_53_24_53_6 : pluckerChunk 172 53 53 24 225 53 27 cML_projectionUG172_53_53_24_53 rIL_projectionUG172_53_53_24_53 750 26 96 4151548 331683483 = (4151548, 331683483) := by decide +kernel
private theorem projectionUG172_53_53_24_53_7 : pluckerChunk 172 53 53 24 225 53 27 cML_projectionUG172_53_53_24_53 rIL_projectionUG172_53_53_24_53 750 26 70 4151548 331683483 = (4151548, 331683483) := by decide +kernel
private theorem projectionUG172_53_53_24_53_8 : pluckerChunk 172 53 53 24 225 53 27 cML_projectionUG172_53_53_24_53 rIL_projectionUG172_53_53_24_53 750 26 44 4151548 331683483 = (4151548, 331683483) := by decide +kernel
private theorem projectionUG172_53_53_24_53_9 : pluckerChunk 172 53 53 24 225 53 27 cML_projectionUG172_53_53_24_53 rIL_projectionUG172_53_53_24_53 750 26 18 4151548 331683483 = (4151548, 331683483) := by decide +kernel
private theorem projectionUG172_53_53_24_53_10 : pluckerChunk 172 53 53 24 225 53 27 cML_projectionUG172_53_53_24_53 rIL_projectionUG172_53_53_24_53 750 18 0 4151548 331683483 = (4151548, 331683483) := by decide +kernel
theorem projectionUG172_53_53_24_53 : pluckerUGFast 172 53 53 24 225 53 = (4151548, 331683483) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG172_53_53_24_53 root_projectionUG172_53_53_24_53 cm_projectionUG172_53_53_24_53 rl_projectionUG172_53_53_24_53
  rw [show 53 + 225 = 26 + 252 by decide, pluckerChunk_add, Nat.zero_add, projectionUG172_53_53_24_53_0]
  rw [show 252 = 26 + 226 by decide, pluckerChunk_add, Nat.zero_add, projectionUG172_53_53_24_53_1]
  rw [show 226 = 26 + 200 by decide, pluckerChunk_add, Nat.zero_add, projectionUG172_53_53_24_53_2]
  rw [show 200 = 26 + 174 by decide, pluckerChunk_add, Nat.zero_add, projectionUG172_53_53_24_53_3]
  rw [show 174 = 26 + 148 by decide, pluckerChunk_add, Nat.zero_add, projectionUG172_53_53_24_53_4]
  rw [show 148 = 26 + 122 by decide, pluckerChunk_add, Nat.zero_add, projectionUG172_53_53_24_53_5]
  rw [show 122 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, projectionUG172_53_53_24_53_6]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, projectionUG172_53_53_24_53_7]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, projectionUG172_53_53_24_53_8]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, projectionUG172_53_53_24_53_9]
  exact projectionUG172_53_53_24_53_10
theorem projectionStats176_53_53_19 : triStatsFast 176 53 53 19 = (105350, 10619350, 3497760) := by decide +kernel

private theorem projectionRank129_176_53_53_19_0 : triRankChunk 129 53 53 19 70 107 0 = 384506 := by decide +kernel
private theorem projectionRank129_176_53_53_19_1 : triRankChunk 129 53 53 19 70 37 384506 = 3145149 := by decide +kernel
private theorem projectionRank129_176_53_53_19_2 : triRankChunk 129 53 53 19 37 0 3145149 = 3982961 := by decide +kernel
theorem projectionRank129_176_53_53_19 : triRankFastB 129 176 53 53 19 = 3982961 := by
  apply triRankFastB_of_chunk
  rw [show 176 + 1 = 70 + 107 by decide, triRankChunk_add, Nat.zero_add, projectionRank129_176_53_53_19_0]
  rw [show 107 = 70 + 37 by decide, triRankChunk_add, Nat.zero_add, projectionRank129_176_53_53_19_1]
  exact projectionRank129_176_53_53_19_2
private def cML_projectionUG176_53_53_19_19 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 390, 410, 430, 450, 470, 490, 510, 529, 547, 564, 580, 595, 609, 622, 634, 645, 655, 664, 672, 679, 685, 690, 694, 697, 699]
private def rIL_projectionUG176_53_53_19_19 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454, 486, 519, 552, 586, 620, 655, 690]
private theorem cMF_projectionUG176_53_53_19_19 : cFastB 53 53 19 229 53 53 = 700 := by decide +kernel
private theorem root_projectionUG176_53_53_19_19 : Nat.sqrt 700 = 26 := by decide +kernel
private theorem cm_projectionUG176_53_53_19_19 : buildCMid 53 53 19 229 (nmin (176 + 1) 53) 0 = cML_projectionUG176_53_53_19_19 := by decide +kernel
private theorem rl_projectionUG176_53_53_19_19 : buildRInf 19 700 200 1 = rIL_projectionUG176_53_53_19_19 := by decide +kernel
private theorem projectionUG176_53_53_19_19_0 : pluckerChunk 176 53 53 19 229 19 26 cML_projectionUG176_53_53_19_19 rIL_projectionUG176_53_53_19_19 700 26 256 0 0 = (252210, 5506500) := by decide +kernel
private theorem projectionUG176_53_53_19_19_1 : pluckerChunk 176 53 53 19 229 19 26 cML_projectionUG176_53_53_19_19 rIL_projectionUG176_53_53_19_19 700 26 230 252210 5506500 = (1680145, 40698672) := by decide +kernel
private theorem projectionUG176_53_53_19_19_2 : pluckerChunk 176 53 53 19 229 19 26 cML_projectionUG176_53_53_19_19 rIL_projectionUG176_53_53_19_19 700 26 204 1680145 40698672 = (3728459, 117944805) := by decide +kernel
private theorem projectionUG176_53_53_19_19_3 : pluckerChunk 176 53 53 19 229 19 26 cML_projectionUG176_53_53_19_19 rIL_projectionUG176_53_53_19_19 700 26 178 3728459 117944805 = (5307439, 218268925) := by decide +kernel
private theorem projectionUG176_53_53_19_19_4 : pluckerChunk 176 53 53 19 229 19 26 cML_projectionUG176_53_53_19_19 rIL_projectionUG176_53_53_19_19 700 26 152 5307439 218268925 = (6413219, 317180205) := by decide +kernel
private theorem projectionUG176_53_53_19_19_5 : pluckerChunk 176 53 53 19 229 19 26 cML_projectionUG176_53_53_19_19 rIL_projectionUG176_53_53_19_19 700 26 126 6413219 317180205 = (7045799, 390072189) := by decide +kernel
private theorem projectionUG176_53_53_19_19_6 : pluckerChunk 176 53 53 19 229 19 26 cML_projectionUG176_53_53_19_19 rIL_projectionUG176_53_53_19_19 700 26 100 7045799 390072189 = (7229558, 415823444) := by decide +kernel
private theorem projectionUG176_53_53_19_19_7 : pluckerChunk 176 53 53 19 229 19 26 cML_projectionUG176_53_53_19_19 rIL_projectionUG176_53_53_19_19 700 26 74 7229558 415823444 = (7231774, 416189790) := by decide +kernel
private theorem projectionUG176_53_53_19_19_8 : pluckerChunk 176 53 53 19 229 19 26 cML_projectionUG176_53_53_19_19 rIL_projectionUG176_53_53_19_19 700 26 48 7231774 416189790 = (7231774, 416189790) := by decide +kernel
private theorem projectionUG176_53_53_19_19_9 : pluckerChunk 176 53 53 19 229 19 26 cML_projectionUG176_53_53_19_19 rIL_projectionUG176_53_53_19_19 700 26 22 7231774 416189790 = (7231774, 416189790) := by decide +kernel
private theorem projectionUG176_53_53_19_19_10 : pluckerChunk 176 53 53 19 229 19 26 cML_projectionUG176_53_53_19_19 rIL_projectionUG176_53_53_19_19 700 22 0 7231774 416189790 = (7231774, 416189790) := by decide +kernel
theorem projectionUG176_53_53_19_19 : pluckerUGFast 176 53 53 19 229 19 = (7231774, 416189790) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG176_53_53_19_19 root_projectionUG176_53_53_19_19 cm_projectionUG176_53_53_19_19 rl_projectionUG176_53_53_19_19
  rw [show 53 + 229 = 26 + 256 by decide, pluckerChunk_add, Nat.zero_add, projectionUG176_53_53_19_19_0]
  rw [show 256 = 26 + 230 by decide, pluckerChunk_add, Nat.zero_add, projectionUG176_53_53_19_19_1]
  rw [show 230 = 26 + 204 by decide, pluckerChunk_add, Nat.zero_add, projectionUG176_53_53_19_19_2]
  rw [show 204 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, projectionUG176_53_53_19_19_3]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, projectionUG176_53_53_19_19_4]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, projectionUG176_53_53_19_19_5]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, projectionUG176_53_53_19_19_6]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, projectionUG176_53_53_19_19_7]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, projectionUG176_53_53_19_19_8]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, projectionUG176_53_53_19_19_9]
  exact projectionUG176_53_53_19_19_10
private def cML_projectionUG176_53_53_19_20 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 390, 410, 430, 450, 470, 490, 510, 529, 547, 564, 580, 595, 609, 622, 634, 645, 655, 664, 672, 679, 685, 690, 694, 697, 699]
private def rIL_projectionUG176_53_53_19_20 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 362, 394, 426, 459, 492, 526, 560, 595, 630, 666]
private theorem cMF_projectionUG176_53_53_19_20 : cFastB 53 53 19 229 53 53 = 700 := by decide +kernel
private theorem root_projectionUG176_53_53_19_20 : Nat.sqrt 700 = 26 := by decide +kernel
private theorem cm_projectionUG176_53_53_19_20 : buildCMid 53 53 19 229 (nmin (176 + 1) 53) 0 = cML_projectionUG176_53_53_19_20 := by decide +kernel
private theorem rl_projectionUG176_53_53_19_20 : buildRInf 20 700 200 1 = rIL_projectionUG176_53_53_19_20 := by decide +kernel
private theorem projectionUG176_53_53_19_20_0 : pluckerChunk 176 53 53 19 229 20 26 cML_projectionUG176_53_53_19_20 rIL_projectionUG176_53_53_19_20 700 26 256 0 0 = (250481, 5719265) := by decide +kernel
private theorem projectionUG176_53_53_19_20_1 : pluckerChunk 176 53 53 19 229 20 26 cML_projectionUG176_53_53_19_20 rIL_projectionUG176_53_53_19_20 700 26 230 250481 5719265 = (1667595, 42063302) := by decide +kernel
private theorem projectionUG176_53_53_19_20_2 : pluckerChunk 176 53 53 19 229 20 26 cML_projectionUG176_53_53_19_20 rIL_projectionUG176_53_53_19_20 700 26 204 1667595 42063302 = (3696214, 120764133) := by decide +kernel
private theorem projectionUG176_53_53_19_20_3 : pluckerChunk 176 53 53 19 229 20 26 cML_projectionUG176_53_53_19_20 rIL_projectionUG176_53_53_19_20 700 26 178 3696214 120764133 = (5255018, 221544709) := by decide +kernel
private theorem projectionUG176_53_53_19_20_4 : pluckerChunk 176 53 53 19 229 20 26 cML_projectionUG176_53_53_19_20 rIL_projectionUG176_53_53_19_20 700 26 152 5255018 221544709 = (6340622, 319863293) := by decide +kernel
private theorem projectionUG176_53_53_19_20_5 : pluckerChunk 176 53 53 19 229 20 26 cML_projectionUG176_53_53_19_20 rIL_projectionUG176_53_53_19_20 700 26 126 6340622 319863293 = (6953026, 391113359) := by decide +kernel
private theorem projectionUG176_53_53_19_20_6 : pluckerChunk 176 53 53 19 229 20 26 cML_projectionUG176_53_53_19_20 rIL_projectionUG176_53_53_19_20 700 26 100 6953026 391113359 = (7120756, 414793369) := by decide +kernel
private theorem projectionUG176_53_53_19_20_7 : pluckerChunk 176 53 53 19 229 20 26 cML_projectionUG176_53_53_19_20 rIL_projectionUG176_53_53_19_20 700 26 74 7120756 414793369 = (7121975, 414996876) := by decide +kernel
private theorem projectionUG176_53_53_19_20_8 : pluckerChunk 176 53 53 19 229 20 26 cML_projectionUG176_53_53_19_20 rIL_projectionUG176_53_53_19_20 700 26 48 7121975 414996876 = (7121975, 414996876) := by decide +kernel
private theorem projectionUG176_53_53_19_20_9 : pluckerChunk 176 53 53 19 229 20 26 cML_projectionUG176_53_53_19_20 rIL_projectionUG176_53_53_19_20 700 26 22 7121975 414996876 = (7121975, 414996876) := by decide +kernel
private theorem projectionUG176_53_53_19_20_10 : pluckerChunk 176 53 53 19 229 20 26 cML_projectionUG176_53_53_19_20 rIL_projectionUG176_53_53_19_20 700 22 0 7121975 414996876 = (7121975, 414996876) := by decide +kernel
theorem projectionUG176_53_53_19_20 : pluckerUGFast 176 53 53 19 229 20 = (7121975, 414996876) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG176_53_53_19_20 root_projectionUG176_53_53_19_20 cm_projectionUG176_53_53_19_20 rl_projectionUG176_53_53_19_20
  rw [show 53 + 229 = 26 + 256 by decide, pluckerChunk_add, Nat.zero_add, projectionUG176_53_53_19_20_0]
  rw [show 256 = 26 + 230 by decide, pluckerChunk_add, Nat.zero_add, projectionUG176_53_53_19_20_1]
  rw [show 230 = 26 + 204 by decide, pluckerChunk_add, Nat.zero_add, projectionUG176_53_53_19_20_2]
  rw [show 204 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, projectionUG176_53_53_19_20_3]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, projectionUG176_53_53_19_20_4]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, projectionUG176_53_53_19_20_5]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, projectionUG176_53_53_19_20_6]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, projectionUG176_53_53_19_20_7]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, projectionUG176_53_53_19_20_8]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, projectionUG176_53_53_19_20_9]
  exact projectionUG176_53_53_19_20_10
private def cML_projectionUG176_53_53_19_21 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 390, 410, 430, 450, 470, 490, 510, 529, 547, 564, 580, 595, 609, 622, 634, 645, 655, 664, 672, 679, 685, 690, 694, 697, 699]
private def rIL_projectionUG176_53_53_19_21 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 396, 429, 463, 497, 532, 567, 603, 639, 676]
private theorem cMF_projectionUG176_53_53_19_21 : cFastB 53 53 19 229 53 53 = 700 := by decide +kernel
private theorem root_projectionUG176_53_53_19_21 : Nat.sqrt 700 = 26 := by decide +kernel
private theorem cm_projectionUG176_53_53_19_21 : buildCMid 53 53 19 229 (nmin (176 + 1) 53) 0 = cML_projectionUG176_53_53_19_21 := by decide +kernel
private theorem rl_projectionUG176_53_53_19_21 : buildRInf 21 700 200 1 = rIL_projectionUG176_53_53_19_21 := by decide +kernel
private theorem projectionUG176_53_53_19_21_0 : pluckerChunk 176 53 53 19 229 21 26 cML_projectionUG176_53_53_19_21 rIL_projectionUG176_53_53_19_21 700 26 256 0 0 = (248752, 5928572) := by decide +kernel
private theorem projectionUG176_53_53_19_21_1 : pluckerChunk 176 53 53 19 229 21 26 cML_projectionUG176_53_53_19_21 rIL_projectionUG176_53_53_19_21 700 26 230 248752 5928572 = (1655045, 43402832) := by decide +kernel
private theorem projectionUG176_53_53_19_21_2 : pluckerChunk 176 53 53 19 229 21 26 cML_projectionUG176_53_53_19_21 rIL_projectionUG176_53_53_19_21 700 26 204 1655045 43402832 = (3664329, 123490771) := by decide +kernel
private theorem projectionUG176_53_53_19_21_3 : pluckerChunk 176 53 53 19 229 21 26 cML_projectionUG176_53_53_19_21 rIL_projectionUG176_53_53_19_21 700 26 178 3664329 123490771 = (5203503, 224668835) := by decide +kernel
private theorem projectionUG176_53_53_19_21_4 : pluckerChunk 176 53 53 19 229 21 26 cML_projectionUG176_53_53_19_21 rIL_projectionUG176_53_53_19_21 700 26 152 5203503 224668835 = (6269477, 322364147) := by decide +kernel
private theorem projectionUG176_53_53_19_21_5 : pluckerChunk 176 53 53 19 229 21 26 cML_projectionUG176_53_53_19_21 rIL_projectionUG176_53_53_19_21 700 26 126 6269477 322364147 = (6862251, 391970055) := by decide +kernel
private theorem projectionUG176_53_53_19_21_6 : pluckerChunk 176 53 53 19 229 21 26 cML_projectionUG176_53_53_19_21 rIL_projectionUG176_53_53_19_21 700 26 100 6862251 391970055 = (7015005, 413687170) := by decide +kernel
private theorem projectionUG176_53_53_19_21_7 : pluckerChunk 176 53 53 19 229 21 26 cML_projectionUG176_53_53_19_21 rIL_projectionUG176_53_53_19_21 700 26 74 7015005 413687170 = (7015611, 413789349) := by decide +kernel
private theorem projectionUG176_53_53_19_21_8 : pluckerChunk 176 53 53 19 229 21 26 cML_projectionUG176_53_53_19_21 rIL_projectionUG176_53_53_19_21 700 26 48 7015611 413789349 = (7015611, 413789349) := by decide +kernel
private theorem projectionUG176_53_53_19_21_9 : pluckerChunk 176 53 53 19 229 21 26 cML_projectionUG176_53_53_19_21 rIL_projectionUG176_53_53_19_21 700 26 22 7015611 413789349 = (7015611, 413789349) := by decide +kernel
private theorem projectionUG176_53_53_19_21_10 : pluckerChunk 176 53 53 19 229 21 26 cML_projectionUG176_53_53_19_21 rIL_projectionUG176_53_53_19_21 700 22 0 7015611 413789349 = (7015611, 413789349) := by decide +kernel
theorem projectionUG176_53_53_19_21 : pluckerUGFast 176 53 53 19 229 21 = (7015611, 413789349) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG176_53_53_19_21 root_projectionUG176_53_53_19_21 cm_projectionUG176_53_53_19_21 rl_projectionUG176_53_53_19_21
  rw [show 53 + 229 = 26 + 256 by decide, pluckerChunk_add, Nat.zero_add, projectionUG176_53_53_19_21_0]
  rw [show 256 = 26 + 230 by decide, pluckerChunk_add, Nat.zero_add, projectionUG176_53_53_19_21_1]
  rw [show 230 = 26 + 204 by decide, pluckerChunk_add, Nat.zero_add, projectionUG176_53_53_19_21_2]
  rw [show 204 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, projectionUG176_53_53_19_21_3]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, projectionUG176_53_53_19_21_4]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, projectionUG176_53_53_19_21_5]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, projectionUG176_53_53_19_21_6]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, projectionUG176_53_53_19_21_7]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, projectionUG176_53_53_19_21_8]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, projectionUG176_53_53_19_21_9]
  exact projectionUG176_53_53_19_21_10

end Koala7000.MiddleBanks
