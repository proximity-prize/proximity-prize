import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part24
import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks
open Koala7000.MiddleBanks

theorem projectionStats157_47_47_19 : triStatsFast 157 47 47 19 = (78010, 7010460, 2335560) := by decide +kernel

private theorem projectionRank115_157_47_47_19_0 : triRankChunk 115 47 47 19 70 88 0 = 361333 := by decide +kernel
private theorem projectionRank115_157_47_47_19_1 : triRankChunk 115 47 47 19 70 18 361333 = 2512884 := by decide +kernel
private theorem projectionRank115_157_47_47_19_2 : triRankChunk 115 47 47 19 18 0 2512884 = 2629449 := by decide +kernel
theorem projectionRank115_157_47_47_19 : triRankFastB 115 157 47 47 19 = 2629449 := by
  apply triRankFastB_of_chunk
  rw [show 157 + 1 = 70 + 88 by decide, triRankChunk_add, Nat.zero_add, projectionRank115_157_47_47_19_0]
  rw [show 88 = 70 + 18 by decide, triRankChunk_add, Nat.zero_add, projectionRank115_157_47_47_19_1]
  exact projectionRank115_157_47_47_19_2
private def cML_projectionUG157_47_47_19_1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 390, 409, 427, 444, 460, 475, 489, 502, 514, 525, 535, 544, 552, 559, 565, 570, 574, 577, 579]
private def rIL_projectionUG157_47_47_19_1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573]
private theorem cMF_projectionUG157_47_47_19_1 : cFastB 47 47 19 204 47 47 = 580 := by decide +kernel
private theorem root_projectionUG157_47_47_19_1 : Nat.sqrt 580 = 24 := by decide +kernel
private theorem cm_projectionUG157_47_47_19_1 : buildCMid 47 47 19 204 (nmin (157 + 1) 47) 0 = cML_projectionUG157_47_47_19_1 := by decide +kernel
private theorem rl_projectionUG157_47_47_19_1 : buildRInf 1 580 200 1 = rIL_projectionUG157_47_47_19_1 := by decide +kernel
private theorem projectionUG157_47_47_19_1_0 : pluckerChunk 157 47 47 19 204 1 24 cML_projectionUG157_47_47_19_1 rIL_projectionUG157_47_47_19_1 580 26 225 0 0 = (250481, 960126) := by decide +kernel
private theorem projectionUG157_47_47_19_1_1 : pluckerChunk 157 47 47 19 204 1 24 cML_projectionUG157_47_47_19_1 rIL_projectionUG157_47_47_19_1 580 26 199 250481 960126 = (1644829, 10252575) := by decide +kernel
private theorem projectionUG157_47_47_19_1_2 : pluckerChunk 157 47 47 19 204 1 24 cML_projectionUG157_47_47_19_1 rIL_projectionUG157_47_47_19_1 580 26 173 1644829 10252575 = (3410725, 40694118) := by decide +kernel
private theorem projectionUG157_47_47_19_1_3 : pluckerChunk 157 47 47 19 204 1 24 cML_projectionUG157_47_47_19_1 rIL_projectionUG157_47_47_19_1 580 26 147 3410725 40694118 = (4832814, 96867145) := by decide +kernel
private theorem projectionUG157_47_47_19_1_4 : pluckerChunk 157 47 47 19 204 1 24 cML_projectionUG157_47_47_19_1 rIL_projectionUG157_47_47_19_1 580 26 121 4832814 96867145 = (5863662, 164030527) := by decide +kernel
private theorem projectionUG157_47_47_19_1_5 : pluckerChunk 157 47 47 19 204 1 24 cML_projectionUG157_47_47_19_1 rIL_projectionUG157_47_47_19_1 580 26 95 5863662 164030527 = (6502430, 221869165) := by decide +kernel
private theorem projectionUG157_47_47_19_1_6 : pluckerChunk 157 47 47 19 204 1 24 cML_projectionUG157_47_47_19_1 rIL_projectionUG157_47_47_19_1 580 26 69 6502430 221869165 = (6762729, 251743468) := by decide +kernel
private theorem projectionUG157_47_47_19_1_7 : pluckerChunk 157 47 47 19 204 1 24 cML_projectionUG157_47_47_19_1 rIL_projectionUG157_47_47_19_1 580 26 43 6762729 251743468 = (6788734, 255290075) := by decide +kernel
private theorem projectionUG157_47_47_19_1_8 : pluckerChunk 157 47 47 19 204 1 24 cML_projectionUG157_47_47_19_1 rIL_projectionUG157_47_47_19_1 580 26 17 6788734 255290075 = (6788734, 255290075) := by decide +kernel
private theorem projectionUG157_47_47_19_1_9 : pluckerChunk 157 47 47 19 204 1 24 cML_projectionUG157_47_47_19_1 rIL_projectionUG157_47_47_19_1 580 17 0 6788734 255290075 = (6788734, 255290075) := by decide +kernel
theorem projectionUG157_47_47_19_1 : pluckerUGFast 157 47 47 19 204 1 = (6788734, 255290075) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG157_47_47_19_1 root_projectionUG157_47_47_19_1 cm_projectionUG157_47_47_19_1 rl_projectionUG157_47_47_19_1
  rw [show 47 + 204 = 26 + 225 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_47_47_19_1_0]
  rw [show 225 = 26 + 199 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_47_47_19_1_1]
  rw [show 199 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_47_47_19_1_2]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_47_47_19_1_3]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_47_47_19_1_4]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_47_47_19_1_5]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_47_47_19_1_6]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_47_47_19_1_7]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_47_47_19_1_8]
  exact projectionUG157_47_47_19_1_9
private def cML_projectionUG157_47_47_19_47 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 390, 409, 427, 444, 460, 475, 489, 502, 514, 525, 535, 544, 552, 559, 565, 570, 574, 577, 579]
private def rIL_projectionUG157_47_47_19_47 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547]
private theorem cMF_projectionUG157_47_47_19_47 : cFastB 47 47 19 204 47 47 = 580 := by decide +kernel
private theorem root_projectionUG157_47_47_19_47 : Nat.sqrt 580 = 24 := by decide +kernel
private theorem cm_projectionUG157_47_47_19_47 : buildCMid 47 47 19 204 (nmin (157 + 1) 47) 0 = cML_projectionUG157_47_47_19_47 := by decide +kernel
private theorem rl_projectionUG157_47_47_19_47 : buildRInf 47 580 200 1 = rIL_projectionUG157_47_47_19_47 := by decide +kernel
private theorem projectionUG157_47_47_19_47_0 : pluckerChunk 157 47 47 19 204 47 24 cML_projectionUG157_47_47_19_47 rIL_projectionUG157_47_47_19_47 580 26 225 0 0 = (170947, 8520364) := by decide +kernel
private theorem projectionUG157_47_47_19_47_1 : pluckerChunk 157 47 47 19 204 47 24 cML_projectionUG157_47_47_19_47 rIL_projectionUG157_47_47_19_47 580 26 199 170947 8520364 = (1072528, 56392149) := by decide +kernel
private theorem projectionUG157_47_47_19_47_2 : pluckerChunk 157 47 47 19 204 47 24 cML_projectionUG157_47_47_19_47 rIL_projectionUG157_47_47_19_47 580 26 173 1072528 56392149 = (2030602, 123987495) := by decide +kernel
private theorem projectionUG157_47_47_19_47_3 : pluckerChunk 157 47 47 19 204 47 24 cML_projectionUG157_47_47_19_47 rIL_projectionUG157_47_47_19_47 580 26 147 2030602 123987495 = (2596596, 178473849) := by decide +kernel
private theorem projectionUG157_47_47_19_47_4 : pluckerChunk 157 47 47 19 204 47 24 cML_projectionUG157_47_47_19_47 rIL_projectionUG157_47_47_19_47 580 26 121 2596596 178473849 = (2780510, 200717253) := by decide +kernel
private theorem projectionUG157_47_47_19_47_5 : pluckerChunk 157 47 47 19 204 47 24 cML_projectionUG157_47_47_19_47 rIL_projectionUG157_47_47_19_47 580 26 95 2780510 200717253 = (2783558, 201160023) := by decide +kernel
private theorem projectionUG157_47_47_19_47_6 : pluckerChunk 157 47 47 19 204 47 24 cML_projectionUG157_47_47_19_47 rIL_projectionUG157_47_47_19_47 580 26 69 2783558 201160023 = (2783558, 201160023) := by decide +kernel
private theorem projectionUG157_47_47_19_47_7 : pluckerChunk 157 47 47 19 204 47 24 cML_projectionUG157_47_47_19_47 rIL_projectionUG157_47_47_19_47 580 26 43 2783558 201160023 = (2783558, 201160023) := by decide +kernel
private theorem projectionUG157_47_47_19_47_8 : pluckerChunk 157 47 47 19 204 47 24 cML_projectionUG157_47_47_19_47 rIL_projectionUG157_47_47_19_47 580 26 17 2783558 201160023 = (2783558, 201160023) := by decide +kernel
private theorem projectionUG157_47_47_19_47_9 : pluckerChunk 157 47 47 19 204 47 24 cML_projectionUG157_47_47_19_47 rIL_projectionUG157_47_47_19_47 580 17 0 2783558 201160023 = (2783558, 201160023) := by decide +kernel
theorem projectionUG157_47_47_19_47 : pluckerUGFast 157 47 47 19 204 47 = (2783558, 201160023) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG157_47_47_19_47 root_projectionUG157_47_47_19_47 cm_projectionUG157_47_47_19_47 rl_projectionUG157_47_47_19_47
  rw [show 47 + 204 = 26 + 225 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_47_47_19_47_0]
  rw [show 225 = 26 + 199 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_47_47_19_47_1]
  rw [show 199 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_47_47_19_47_2]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_47_47_19_47_3]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_47_47_19_47_4]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_47_47_19_47_5]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_47_47_19_47_6]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_47_47_19_47_7]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_47_47_19_47_8]
  exact projectionUG157_47_47_19_47_9
private def cML_projectionUG157_47_47_19_66 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 390, 409, 427, 444, 460, 475, 489, 502, 514, 525, 535, 544, 552, 559, 565, 570, 574, 577, 579]
private def rIL_projectionUG157_47_47_19_66 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547]
private theorem cMF_projectionUG157_47_47_19_66 : cFastB 47 47 19 204 47 47 = 580 := by decide +kernel
private theorem root_projectionUG157_47_47_19_66 : Nat.sqrt 580 = 24 := by decide +kernel
private theorem cm_projectionUG157_47_47_19_66 : buildCMid 47 47 19 204 (nmin (157 + 1) 47) 0 = cML_projectionUG157_47_47_19_66 := by decide +kernel
private theorem rl_projectionUG157_47_47_19_66 : buildRInf 66 580 200 1 = rIL_projectionUG157_47_47_19_66 := by decide +kernel
private theorem projectionUG157_47_47_19_66_0 : pluckerChunk 157 47 47 19 204 66 24 cML_projectionUG157_47_47_19_66 rIL_projectionUG157_47_47_19_66 580 26 225 0 0 = (138096, 9507756) := by decide +kernel
private theorem projectionUG157_47_47_19_66_1 : pluckerChunk 157 47 47 19 204 66 24 cML_projectionUG157_47_47_19_66 rIL_projectionUG157_47_47_19_66 580 26 199 138096 9507756 = (837878, 59991623) := by decide +kernel
private theorem projectionUG157_47_47_19_66_2 : pluckerChunk 157 47 47 19 204 66 24 cML_projectionUG157_47_47_19_66 rIL_projectionUG157_47_47_19_66 580 26 173 837878 59991623 = (1509432, 120012961) := by decide +kernel
private theorem projectionUG157_47_47_19_66_3 : pluckerChunk 157 47 47 19 204 66 24 cML_projectionUG157_47_47_19_66 rIL_projectionUG157_47_47_19_66 580 26 147 1509432 120012961 = (1790691, 152235052) := by decide +kernel
private theorem projectionUG157_47_47_19_66_4 : pluckerChunk 157 47 47 19 204 66 24 cML_projectionUG157_47_47_19_66 rIL_projectionUG157_47_47_19_66 580 26 121 1790691 152235052 = (1810207, 154921870) := by decide +kernel
private theorem projectionUG157_47_47_19_66_5 : pluckerChunk 157 47 47 19 204 66 24 cML_projectionUG157_47_47_19_66 rIL_projectionUG157_47_47_19_66 580 26 95 1810207 154921870 = (1810207, 154921870) := by decide +kernel
private theorem projectionUG157_47_47_19_66_6 : pluckerChunk 157 47 47 19 204 66 24 cML_projectionUG157_47_47_19_66 rIL_projectionUG157_47_47_19_66 580 26 69 1810207 154921870 = (1810207, 154921870) := by decide +kernel
private theorem projectionUG157_47_47_19_66_7 : pluckerChunk 157 47 47 19 204 66 24 cML_projectionUG157_47_47_19_66 rIL_projectionUG157_47_47_19_66 580 26 43 1810207 154921870 = (1810207, 154921870) := by decide +kernel
private theorem projectionUG157_47_47_19_66_8 : pluckerChunk 157 47 47 19 204 66 24 cML_projectionUG157_47_47_19_66 rIL_projectionUG157_47_47_19_66 580 26 17 1810207 154921870 = (1810207, 154921870) := by decide +kernel
private theorem projectionUG157_47_47_19_66_9 : pluckerChunk 157 47 47 19 204 66 24 cML_projectionUG157_47_47_19_66 rIL_projectionUG157_47_47_19_66 580 17 0 1810207 154921870 = (1810207, 154921870) := by decide +kernel
theorem projectionUG157_47_47_19_66 : pluckerUGFast 157 47 47 19 204 66 = (1810207, 154921870) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG157_47_47_19_66 root_projectionUG157_47_47_19_66 cm_projectionUG157_47_47_19_66 rl_projectionUG157_47_47_19_66
  rw [show 47 + 204 = 26 + 225 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_47_47_19_66_0]
  rw [show 225 = 26 + 199 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_47_47_19_66_1]
  rw [show 199 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_47_47_19_66_2]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_47_47_19_66_3]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_47_47_19_66_4]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_47_47_19_66_5]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_47_47_19_66_6]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_47_47_19_66_7]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_47_47_19_66_8]
  exact projectionUG157_47_47_19_66_9
theorem projectionStats157_47_47_21 : triStatsFast 157 47 47 21 = (79893, 7180371, 2418218) := by decide +kernel

private theorem projectionRank115_157_47_47_21_0 : triRankChunk 115 47 47 21 70 88 0 = 369810 := by decide +kernel
private theorem projectionRank115_157_47_47_21_1 : triRankChunk 115 47 47 21 70 18 369810 = 2575345 := by decide +kernel
private theorem projectionRank115_157_47_47_21_2 : triRankChunk 115 47 47 21 18 0 2575345 = 2691910 := by decide +kernel
theorem projectionRank115_157_47_47_21 : triRankFastB 115 157 47 47 21 = 2691910 := by
  apply triRankFastB_of_chunk
  rw [show 157 + 1 = 70 + 88 by decide, triRankChunk_add, Nat.zero_add, projectionRank115_157_47_47_21_0]
  rw [show 88 = 70 + 18 by decide, triRankChunk_add, Nat.zero_add, projectionRank115_157_47_47_21_1]
  exact projectionRank115_157_47_47_21_2
private def cML_projectionUG157_47_47_21_2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 384, 404, 423, 441, 458, 474, 489, 503, 516, 528, 539, 549, 558, 566, 573, 579, 584, 588, 591, 593]
private def rIL_projectionUG157_47_47_21_2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591]
private theorem cMF_projectionUG157_47_47_21_2 : cFastB 47 47 21 204 47 47 = 594 := by decide +kernel
private theorem root_projectionUG157_47_47_21_2 : Nat.sqrt 594 = 24 := by decide +kernel
private theorem cm_projectionUG157_47_47_21_2 : buildCMid 47 47 21 204 (nmin (157 + 1) 47) 0 = cML_projectionUG157_47_47_21_2 := by decide +kernel
private theorem rl_projectionUG157_47_47_21_2 : buildRInf 2 594 200 1 = rIL_projectionUG157_47_47_21_2 := by decide +kernel
private theorem projectionUG157_47_47_21_2_0 : pluckerChunk 157 47 47 21 204 2 24 cML_projectionUG157_47_47_21_2 rIL_projectionUG157_47_47_21_2 594 26 225 0 0 = (248752, 1202284) := by decide +kernel
private theorem projectionUG157_47_47_21_2_1 : pluckerChunk 157 47 47 21 204 2 24 cML_projectionUG157_47_47_21_2 rIL_projectionUG157_47_47_21_2 594 26 199 248752 1202284 = (1647334, 11860036) := by decide +kernel
private theorem projectionUG157_47_47_21_2_2 : pluckerChunk 157 47 47 21 204 2 24 cML_projectionUG157_47_47_21_2 rIL_projectionUG157_47_47_21_2 594 26 173 1647334 11860036 = (3432681, 45206993) := by decide +kernel
private theorem projectionUG157_47_47_21_2_3 : pluckerChunk 157 47 47 21 204 2 24 cML_projectionUG157_47_47_21_2 rIL_projectionUG157_47_47_21_2 594 26 147 3432681 45206993 = (4855936, 104445506) := by decide +kernel
private theorem projectionUG157_47_47_21_2_4 : pluckerChunk 157 47 47 21 204 2 24 cML_projectionUG157_47_47_21_2 rIL_projectionUG157_47_47_21_2 594 26 121 4855936 104445506 = (5878074, 173231613) := by decide +kernel
private theorem projectionUG157_47_47_21_2_5 : pluckerChunk 157 47 47 21 204 2 24 cML_projectionUG157_47_47_21_2 rIL_projectionUG157_47_47_21_2 594 26 95 5878074 173231613 = (6498668, 230721084) := by decide +kernel
private theorem projectionUG157_47_47_21_2_6 : pluckerChunk 157 47 47 21 204 2 24 cML_projectionUG157_47_47_21_2 rIL_projectionUG157_47_47_21_2 594 26 69 6498668 230721084 = (6735983, 258409246) := by decide +kernel
private theorem projectionUG157_47_47_21_2_7 : pluckerChunk 157 47 47 21 204 2 24 cML_projectionUG157_47_47_21_2 rIL_projectionUG157_47_47_21_2 594 26 43 6735983 258409246 = (6754682, 260992361) := by decide +kernel
private theorem projectionUG157_47_47_21_2_8 : pluckerChunk 157 47 47 21 204 2 24 cML_projectionUG157_47_47_21_2 rIL_projectionUG157_47_47_21_2 594 26 17 6754682 260992361 = (6754682, 260992361) := by decide +kernel
private theorem projectionUG157_47_47_21_2_9 : pluckerChunk 157 47 47 21 204 2 24 cML_projectionUG157_47_47_21_2 rIL_projectionUG157_47_47_21_2 594 17 0 6754682 260992361 = (6754682, 260992361) := by decide +kernel
theorem projectionUG157_47_47_21_2 : pluckerUGFast 157 47 47 21 204 2 = (6754682, 260992361) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG157_47_47_21_2 root_projectionUG157_47_47_21_2 cm_projectionUG157_47_47_21_2 rl_projectionUG157_47_47_21_2
  rw [show 47 + 204 = 26 + 225 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_47_47_21_2_0]
  rw [show 225 = 26 + 199 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_47_47_21_2_1]
  rw [show 199 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_47_47_21_2_2]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_47_47_21_2_3]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_47_47_21_2_4]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_47_47_21_2_5]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_47_47_21_2_6]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_47_47_21_2_7]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_47_47_21_2_8]
  exact projectionUG157_47_47_21_2_9
private def cML_projectionUG157_47_47_21_7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 384, 404, 423, 441, 458, 474, 489, 503, 516, 528, 539, 549, 558, 566, 573, 579, 584, 588, 591, 593]
private def rIL_projectionUG157_47_47_21_7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592]
private theorem cMF_projectionUG157_47_47_21_7 : cFastB 47 47 21 204 47 47 = 594 := by decide +kernel
private theorem root_projectionUG157_47_47_21_7 : Nat.sqrt 594 = 24 := by decide +kernel
private theorem cm_projectionUG157_47_47_21_7 : buildCMid 47 47 21 204 (nmin (157 + 1) 47) 0 = cML_projectionUG157_47_47_21_7 := by decide +kernel
private theorem rl_projectionUG157_47_47_21_7 : buildRInf 7 594 200 1 = rIL_projectionUG157_47_47_21_7 := by decide +kernel
private theorem projectionUG157_47_47_21_7_0 : pluckerChunk 157 47 47 21 204 7 24 cML_projectionUG157_47_47_21_7 rIL_projectionUG157_47_47_21_7 594 26 225 0 0 = (240107, 2361204) := by decide +kernel
private theorem projectionUG157_47_47_21_7_1 : pluckerChunk 157 47 47 21 204 7 24 cML_projectionUG157_47_47_21_7 rIL_projectionUG157_47_47_21_7 594 26 199 240107 2361204 = (1583620, 19487865) := by decide +kernel
private theorem projectionUG157_47_47_21_7_2 : pluckerChunk 157 47 47 21 204 7 24 cML_projectionUG157_47_47_21_7 rIL_projectionUG157_47_47_21_7 594 26 173 1583620 19487865 = (3239327, 64129967) := by decide +kernel
private theorem projectionUG157_47_47_21_7_3 : pluckerChunk 157 47 47 21 204 7 24 cML_projectionUG157_47_47_21_7 rIL_projectionUG157_47_47_21_7 594 26 147 3239327 64129967 = (4503707, 129898306) := by decide +kernel
private theorem projectionUG157_47_47_21_7_4 : pluckerChunk 157 47 47 21 204 7 24 cML_projectionUG157_47_47_21_7 rIL_projectionUG157_47_47_21_7 594 26 121 4503707 129898306 = (5366543, 196966593) := by decide +kernel
private theorem projectionUG157_47_47_21_7_5 : pluckerChunk 157 47 47 21 204 7 24 cML_projectionUG157_47_47_21_7 rIL_projectionUG157_47_47_21_7 594 26 95 5366543 196966593 = (5827916, 244463846) := by decide +kernel
private theorem projectionUG157_47_47_21_7_6 : pluckerChunk 157 47 47 21 204 7 24 cML_projectionUG157_47_47_21_7 rIL_projectionUG157_47_47_21_7 594 26 69 5827916 244463846 = (5938169, 258390787) := by decide +kernel
private theorem projectionUG157_47_47_21_7_7 : pluckerChunk 157 47 47 21 204 7 24 cML_projectionUG157_47_47_21_7 rIL_projectionUG157_47_47_21_7 594 26 43 5938169 258390787 = (5938708, 258471654) := by decide +kernel
private theorem projectionUG157_47_47_21_7_8 : pluckerChunk 157 47 47 21 204 7 24 cML_projectionUG157_47_47_21_7 rIL_projectionUG157_47_47_21_7 594 26 17 5938708 258471654 = (5938708, 258471654) := by decide +kernel
private theorem projectionUG157_47_47_21_7_9 : pluckerChunk 157 47 47 21 204 7 24 cML_projectionUG157_47_47_21_7 rIL_projectionUG157_47_47_21_7 594 17 0 5938708 258471654 = (5938708, 258471654) := by decide +kernel
theorem projectionUG157_47_47_21_7 : pluckerUGFast 157 47 47 21 204 7 = (5938708, 258471654) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG157_47_47_21_7 root_projectionUG157_47_47_21_7 cm_projectionUG157_47_47_21_7 rl_projectionUG157_47_47_21_7
  rw [show 47 + 204 = 26 + 225 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_47_47_21_7_0]
  rw [show 225 = 26 + 199 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_47_47_21_7_1]
  rw [show 199 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_47_47_21_7_2]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_47_47_21_7_3]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_47_47_21_7_4]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_47_47_21_7_5]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_47_47_21_7_6]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_47_47_21_7_7]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_47_47_21_7_8]
  exact projectionUG157_47_47_21_7_9
private def cML_projectionUG157_47_47_21_14 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 384, 404, 423, 441, 458, 474, 489, 503, 516, 528, 539, 549, 558, 566, 573, 579, 584, 588, 591, 593]
private def rIL_projectionUG157_47_47_21_14 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526, 555, 585]
private theorem cMF_projectionUG157_47_47_21_14 : cFastB 47 47 21 204 47 47 = 594 := by decide +kernel
private theorem root_projectionUG157_47_47_21_14 : Nat.sqrt 594 = 24 := by decide +kernel
private theorem cm_projectionUG157_47_47_21_14 : buildCMid 47 47 21 204 (nmin (157 + 1) 47) 0 = cML_projectionUG157_47_47_21_14 := by decide +kernel
private theorem rl_projectionUG157_47_47_21_14 : buildRInf 14 594 200 1 = rIL_projectionUG157_47_47_21_14 := by decide +kernel
private theorem projectionUG157_47_47_21_14_0 : pluckerChunk 157 47 47 21 204 14 24 cML_projectionUG157_47_47_21_14 rIL_projectionUG157_47_47_21_14 594 26 225 0 0 = (228004, 3838456) := by decide +kernel
private theorem projectionUG157_47_47_21_14_1 : pluckerChunk 157 47 47 21 204 14 24 cML_projectionUG157_47_47_21_14 rIL_projectionUG157_47_47_21_14 594 26 199 228004 3838456 = (1495061, 29015487) := by decide +kernel
private theorem projectionUG157_47_47_21_14_2 : pluckerChunk 157 47 47 21 204 14 24 cML_projectionUG157_47_47_21_14 rIL_projectionUG157_47_47_21_14 594 26 173 1495061 29015487 = (3003478, 84059938) := by decide +kernel
private theorem projectionUG157_47_47_21_14_3 : pluckerChunk 157 47 47 21 204 14 24 cML_projectionUG157_47_47_21_14 rIL_projectionUG157_47_47_21_14 594 26 147 3003478 84059938 = (4111052, 153067643) := by decide +kernel
private theorem projectionUG157_47_47_21_14_4 : pluckerChunk 157 47 47 21 204 14 24 cML_projectionUG157_47_47_21_14 rIL_projectionUG157_47_47_21_14 594 26 121 4111052 153067643 = (4817082, 215221384) := by decide +kernel
private theorem projectionUG157_47_47_21_14_5 : pluckerChunk 157 47 47 21 204 14 24 cML_projectionUG157_47_47_21_14 rIL_projectionUG157_47_47_21_14 594 26 95 4817082 215221384 = (5123353, 249853784) := by decide +kernel
private theorem projectionUG157_47_47_21_14_6 : pluckerChunk 157 47 47 21 204 14 24 cML_projectionUG157_47_47_21_14 rIL_projectionUG157_47_47_21_14 594 26 69 5123353 249853784 = (5151802, 253716524) := by decide +kernel
private theorem projectionUG157_47_47_21_14_7 : pluckerChunk 157 47 47 21 204 14 24 cML_projectionUG157_47_47_21_14 rIL_projectionUG157_47_47_21_14 594 26 43 5151802 253716524 = (5151802, 253716524) := by decide +kernel
private theorem projectionUG157_47_47_21_14_8 : pluckerChunk 157 47 47 21 204 14 24 cML_projectionUG157_47_47_21_14 rIL_projectionUG157_47_47_21_14 594 26 17 5151802 253716524 = (5151802, 253716524) := by decide +kernel
private theorem projectionUG157_47_47_21_14_9 : pluckerChunk 157 47 47 21 204 14 24 cML_projectionUG157_47_47_21_14 rIL_projectionUG157_47_47_21_14 594 17 0 5151802 253716524 = (5151802, 253716524) := by decide +kernel
theorem projectionUG157_47_47_21_14 : pluckerUGFast 157 47 47 21 204 14 = (5151802, 253716524) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG157_47_47_21_14 root_projectionUG157_47_47_21_14 cm_projectionUG157_47_47_21_14 rl_projectionUG157_47_47_21_14
  rw [show 47 + 204 = 26 + 225 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_47_47_21_14_0]
  rw [show 225 = 26 + 199 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_47_47_21_14_1]
  rw [show 199 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_47_47_21_14_2]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_47_47_21_14_3]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_47_47_21_14_4]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_47_47_21_14_5]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_47_47_21_14_6]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_47_47_21_14_7]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_47_47_21_14_8]
  exact projectionUG157_47_47_21_14_9
private def cML_projectionUG157_47_47_21_15 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 384, 404, 423, 441, 458, 474, 489, 503, 516, 528, 539, 549, 558, 566, 573, 579, 584, 588, 591, 593]
private def rIL_projectionUG157_47_47_21_15 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510, 540, 570]
private theorem cMF_projectionUG157_47_47_21_15 : cFastB 47 47 21 204 47 47 = 594 := by decide +kernel
private theorem root_projectionUG157_47_47_21_15 : Nat.sqrt 594 = 24 := by decide +kernel
private theorem cm_projectionUG157_47_47_21_15 : buildCMid 47 47 21 204 (nmin (157 + 1) 47) 0 = cML_projectionUG157_47_47_21_15 := by decide +kernel
private theorem rl_projectionUG157_47_47_21_15 : buildRInf 15 594 200 1 = rIL_projectionUG157_47_47_21_15 := by decide +kernel
private theorem projectionUG157_47_47_21_15_0 : pluckerChunk 157 47 47 21 204 15 24 cML_projectionUG157_47_47_21_15 rIL_projectionUG157_47_47_21_15 594 26 225 0 0 = (226275, 4035660) := by decide +kernel
private theorem projectionUG157_47_47_21_15_1 : pluckerChunk 157 47 47 21 204 15 24 cML_projectionUG157_47_47_21_15 rIL_projectionUG157_47_47_21_15 594 26 199 226275 4035660 = (1482458, 30269743) := by decide +kernel
private theorem projectionUG157_47_47_21_15_2 : pluckerChunk 157 47 47 21 204 15 24 cML_projectionUG157_47_47_21_15 rIL_projectionUG157_47_47_21_15 594 26 173 1482458 30269743 = (2972379, 86429155) := by decide +kernel
private theorem projectionUG157_47_47_21_15_3 : pluckerChunk 157 47 47 21 204 15 24 cML_projectionUG157_47_47_21_15 rIL_projectionUG157_47_47_21_15 594 26 147 2972379 86429155 = (4061155, 155602038) := by decide +kernel
private theorem projectionUG157_47_47_21_15_4 : pluckerChunk 157 47 47 21 204 15 24 cML_projectionUG157_47_47_21_15 rIL_projectionUG157_47_47_21_15 594 26 121 4061155 155602038 = (4748387, 216943461) := by decide +kernel
private theorem projectionUG157_47_47_21_15_5 : pluckerChunk 157 47 47 21 204 15 24 cML_projectionUG157_47_47_21_15 rIL_projectionUG157_47_47_21_15 594 26 95 4748387 216943461 = (5036476, 249861817) := by decide +kernel
private theorem projectionUG157_47_47_21_15_6 : pluckerChunk 157 47 47 21 204 15 24 cML_projectionUG157_47_47_21_15 rIL_projectionUG157_47_47_21_15 594 26 69 5036476 249861817 = (5059104, 252962376) := by decide +kernel
private theorem projectionUG157_47_47_21_15_7 : pluckerChunk 157 47 47 21 204 15 24 cML_projectionUG157_47_47_21_15 rIL_projectionUG157_47_47_21_15 594 26 43 5059104 252962376 = (5059104, 252962376) := by decide +kernel
private theorem projectionUG157_47_47_21_15_8 : pluckerChunk 157 47 47 21 204 15 24 cML_projectionUG157_47_47_21_15 rIL_projectionUG157_47_47_21_15 594 26 17 5059104 252962376 = (5059104, 252962376) := by decide +kernel
private theorem projectionUG157_47_47_21_15_9 : pluckerChunk 157 47 47 21 204 15 24 cML_projectionUG157_47_47_21_15 rIL_projectionUG157_47_47_21_15 594 17 0 5059104 252962376 = (5059104, 252962376) := by decide +kernel
theorem projectionUG157_47_47_21_15 : pluckerUGFast 157 47 47 21 204 15 = (5059104, 252962376) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG157_47_47_21_15 root_projectionUG157_47_47_21_15 cm_projectionUG157_47_47_21_15 rl_projectionUG157_47_47_21_15
  rw [show 47 + 204 = 26 + 225 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_47_47_21_15_0]
  rw [show 225 = 26 + 199 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_47_47_21_15_1]
  rw [show 199 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_47_47_21_15_2]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_47_47_21_15_3]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_47_47_21_15_4]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_47_47_21_15_5]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_47_47_21_15_6]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_47_47_21_15_7]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_47_47_21_15_8]
  exact projectionUG157_47_47_21_15_9
private def cML_projectionUG157_47_47_21_21 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 384, 404, 423, 441, 458, 474, 489, 503, 516, 528, 539, 549, 558, 566, 573, 579, 584, 588, 591, 593]
private def rIL_projectionUG157_47_47_21_21 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 396, 429, 463, 497, 532, 567]
private theorem cMF_projectionUG157_47_47_21_21 : cFastB 47 47 21 204 47 47 = 594 := by decide +kernel
private theorem root_projectionUG157_47_47_21_21 : Nat.sqrt 594 = 24 := by decide +kernel
private theorem cm_projectionUG157_47_47_21_21 : buildCMid 47 47 21 204 (nmin (157 + 1) 47) 0 = cML_projectionUG157_47_47_21_21 := by decide +kernel
private theorem rl_projectionUG157_47_47_21_21 : buildRInf 21 594 200 1 = rIL_projectionUG157_47_47_21_21 := by decide +kernel
private theorem projectionUG157_47_47_21_21_0 : pluckerChunk 157 47 47 21 204 21 24 cML_projectionUG157_47_47_21_21 rIL_projectionUG157_47_47_21_21 594 26 225 0 0 = (215901, 5146266) := by decide +kernel
private theorem projectionUG157_47_47_21_21_1 : pluckerChunk 157 47 47 21 204 21 24 cML_projectionUG157_47_47_21_21 rIL_projectionUG157_47_47_21_21 594 26 199 215901 5146266 = (1407085, 37241117) := by decide +kernel
private theorem projectionUG157_47_47_21_21_2 : pluckerChunk 157 47 47 21 204 21 24 cML_projectionUG157_47_47_21_21 rIL_projectionUG157_47_47_21_21 594 26 173 1407085 37241117 = (2794708, 98757571) := by decide +kernel
private theorem projectionUG157_47_47_21_21_3 : pluckerChunk 157 47 47 21 204 21 24 cML_projectionUG157_47_47_21_21 rIL_projectionUG157_47_47_21_21 594 26 147 2794708 98757571 = (3780784, 167982688) := by decide +kernel
private theorem projectionUG157_47_47_21_21_4 : pluckerChunk 157 47 47 21 204 21 24 cML_projectionUG157_47_47_21_21 rIL_projectionUG157_47_47_21_21 594 26 121 3780784 167982688 = (4365316, 224035945) := by decide +kernel
private theorem projectionUG157_47_47_21_21_5 : pluckerChunk 157 47 47 21 204 21 24 cML_projectionUG157_47_47_21_21 rIL_projectionUG157_47_47_21_21 594 26 95 4365316 224035945 = (4558304, 247294953) := by decide +kernel
private theorem projectionUG157_47_47_21_21_6 : pluckerChunk 157 47 47 21 204 21 24 cML_projectionUG157_47_47_21_21 rIL_projectionUG157_47_47_21_21 594 26 69 4558304 247294953 = (4562170, 247853693) := by decide +kernel
private theorem projectionUG157_47_47_21_21_7 : pluckerChunk 157 47 47 21 204 21 24 cML_projectionUG157_47_47_21_21 rIL_projectionUG157_47_47_21_21 594 26 43 4562170 247853693 = (4562170, 247853693) := by decide +kernel
private theorem projectionUG157_47_47_21_21_8 : pluckerChunk 157 47 47 21 204 21 24 cML_projectionUG157_47_47_21_21 rIL_projectionUG157_47_47_21_21 594 26 17 4562170 247853693 = (4562170, 247853693) := by decide +kernel
private theorem projectionUG157_47_47_21_21_9 : pluckerChunk 157 47 47 21 204 21 24 cML_projectionUG157_47_47_21_21 rIL_projectionUG157_47_47_21_21 594 17 0 4562170 247853693 = (4562170, 247853693) := by decide +kernel
theorem projectionUG157_47_47_21_21 : pluckerUGFast 157 47 47 21 204 21 = (4562170, 247853693) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG157_47_47_21_21 root_projectionUG157_47_47_21_21 cm_projectionUG157_47_47_21_21 rl_projectionUG157_47_47_21_21
  rw [show 47 + 204 = 26 + 225 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_47_47_21_21_0]
  rw [show 225 = 26 + 199 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_47_47_21_21_1]
  rw [show 199 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_47_47_21_21_2]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_47_47_21_21_3]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_47_47_21_21_4]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_47_47_21_21_5]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_47_47_21_21_6]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_47_47_21_21_7]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_47_47_21_21_8]
  exact projectionUG157_47_47_21_21_9
private def cML_projectionUG157_47_47_21_23 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 384, 404, 423, 441, 458, 474, 489, 503, 516, 528, 539, 549, 558, 566, 573, 579, 584, 588, 591, 593]
private def rIL_projectionUG157_47_47_21_23 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 468, 504, 541, 578]
private theorem cMF_projectionUG157_47_47_21_23 : cFastB 47 47 21 204 47 47 = 594 := by decide +kernel
private theorem root_projectionUG157_47_47_21_23 : Nat.sqrt 594 = 24 := by decide +kernel
private theorem cm_projectionUG157_47_47_21_23 : buildCMid 47 47 21 204 (nmin (157 + 1) 47) 0 = cML_projectionUG157_47_47_21_23 := by decide +kernel
private theorem rl_projectionUG157_47_47_21_23 : buildRInf 23 594 200 1 = rIL_projectionUG157_47_47_21_23 := by decide +kernel
private theorem projectionUG157_47_47_21_23_0 : pluckerChunk 157 47 47 21 204 23 24 cML_projectionUG157_47_47_21_23 rIL_projectionUG157_47_47_21_23 594 26 225 0 0 = (212443, 5488804) := by decide +kernel
private theorem projectionUG157_47_47_21_23_1 : pluckerChunk 157 47 47 21 204 23 24 cML_projectionUG157_47_47_21_23 rIL_projectionUG157_47_47_21_23 594 26 199 212443 5488804 = (1382051, 39355587) := by decide +kernel
private theorem projectionUG157_47_47_21_23_2 : pluckerChunk 157 47 47 21 204 23 24 cML_projectionUG157_47_47_21_23 rIL_projectionUG157_47_47_21_23 594 26 173 1382051 39355587 = (2737851, 102251616) := by decide +kernel
private theorem projectionUG157_47_47_21_23_3 : pluckerChunk 157 47 47 21 204 23 24 cML_projectionUG157_47_47_21_23 rIL_projectionUG157_47_47_21_23 594 26 147 2737851 102251616 = (3692103, 171201523) := by decide +kernel
private theorem projectionUG157_47_47_21_23_4 : pluckerChunk 157 47 47 21 204 23 24 cML_projectionUG157_47_47_21_23 rIL_projectionUG157_47_47_21_23 594 26 121 3692103 171201523 = (4244811, 225324722) := by decide +kernel
private theorem projectionUG157_47_47_21_23_5 : pluckerChunk 157 47 47 21 204 23 24 cML_projectionUG157_47_47_21_23 rIL_projectionUG157_47_47_21_23 594 26 95 4244811 225324722 = (4410616, 245611812) := by decide +kernel
private theorem projectionUG157_47_47_21_23_6 : pluckerChunk 157 47 47 21 204 23 24 cML_projectionUG157_47_47_21_23 rIL_projectionUG157_47_47_21_23 594 26 69 4410616 245611812 = (4412236, 245850269) := by decide +kernel
private theorem projectionUG157_47_47_21_23_7 : pluckerChunk 157 47 47 21 204 23 24 cML_projectionUG157_47_47_21_23 rIL_projectionUG157_47_47_21_23 594 26 43 4412236 245850269 = (4412236, 245850269) := by decide +kernel
private theorem projectionUG157_47_47_21_23_8 : pluckerChunk 157 47 47 21 204 23 24 cML_projectionUG157_47_47_21_23 rIL_projectionUG157_47_47_21_23 594 26 17 4412236 245850269 = (4412236, 245850269) := by decide +kernel
private theorem projectionUG157_47_47_21_23_9 : pluckerChunk 157 47 47 21 204 23 24 cML_projectionUG157_47_47_21_23 rIL_projectionUG157_47_47_21_23 594 17 0 4412236 245850269 = (4412236, 245850269) := by decide +kernel
theorem projectionUG157_47_47_21_23 : pluckerUGFast 157 47 47 21 204 23 = (4412236, 245850269) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG157_47_47_21_23 root_projectionUG157_47_47_21_23 cm_projectionUG157_47_47_21_23 rl_projectionUG157_47_47_21_23
  rw [show 47 + 204 = 26 + 225 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_47_47_21_23_0]
  rw [show 225 = 26 + 199 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_47_47_21_23_1]
  rw [show 199 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_47_47_21_23_2]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_47_47_21_23_3]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_47_47_21_23_4]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_47_47_21_23_5]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_47_47_21_23_6]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_47_47_21_23_7]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_47_47_21_23_8]
  exact projectionUG157_47_47_21_23_9
private def cML_projectionUG157_47_47_21_25 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 384, 404, 423, 441, 458, 474, 489, 503, 516, 528, 539, 549, 558, 566, 573, 579, 584, 588, 591, 593]
private def rIL_projectionUG157_47_47_21_25 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 546, 585]
private theorem cMF_projectionUG157_47_47_21_25 : cFastB 47 47 21 204 47 47 = 594 := by decide +kernel
private theorem root_projectionUG157_47_47_21_25 : Nat.sqrt 594 = 24 := by decide +kernel
private theorem cm_projectionUG157_47_47_21_25 : buildCMid 47 47 21 204 (nmin (157 + 1) 47) 0 = cML_projectionUG157_47_47_21_25 := by decide +kernel
private theorem rl_projectionUG157_47_47_21_25 : buildRInf 25 594 200 1 = rIL_projectionUG157_47_47_21_25 := by decide +kernel
private theorem projectionUG157_47_47_21_25_0 : pluckerChunk 157 47 47 21 204 25 24 cML_projectionUG157_47_47_21_25 rIL_projectionUG157_47_47_21_25 594 26 225 0 0 = (208985, 5817510) := by decide +kernel
private theorem projectionUG157_47_47_21_25_1 : pluckerChunk 157 47 47 21 204 25 24 cML_projectionUG157_47_47_21_25 rIL_projectionUG157_47_47_21_25 594 26 199 208985 5817510 = (1357067, 41365847) := by decide +kernel
private theorem projectionUG157_47_47_21_25_2 : pluckerChunk 157 47 47 21 204 25 24 cML_projectionUG157_47_47_21_25 rIL_projectionUG157_47_47_21_25 594 26 173 1357067 41365847 = (2681563, 105487636) := by decide +kernel
private theorem projectionUG157_47_47_21_25_3 : pluckerChunk 157 47 47 21 204 25 24 cML_projectionUG157_47_47_21_25 rIL_projectionUG157_47_47_21_25 594 26 147 2681563 105487636 = (3604511, 174035479) := by decide +kernel
private theorem projectionUG157_47_47_21_25_4 : pluckerChunk 157 47 47 21 204 25 24 cML_projectionUG157_47_47_21_25 rIL_projectionUG157_47_47_21_25 594 26 121 3604511 174035479 = (4125915, 226128800) := by decide +kernel
private theorem projectionUG157_47_47_21_25_5 : pluckerChunk 157 47 47 21 204 25 24 cML_projectionUG157_47_47_21_25 rIL_projectionUG157_47_47_21_25 594 26 95 4125915 226128800 = (4266511, 243577883) := by decide +kernel
private theorem projectionUG157_47_47_21_25_6 : pluckerChunk 157 47 47 21 204 25 24 cML_projectionUG157_47_47_21_25 rIL_projectionUG157_47_47_21_25 594 26 69 4266511 243577883 = (4266990, 243649775) := by decide +kernel
private theorem projectionUG157_47_47_21_25_7 : pluckerChunk 157 47 47 21 204 25 24 cML_projectionUG157_47_47_21_25 rIL_projectionUG157_47_47_21_25 594 26 43 4266990 243649775 = (4266990, 243649775) := by decide +kernel
private theorem projectionUG157_47_47_21_25_8 : pluckerChunk 157 47 47 21 204 25 24 cML_projectionUG157_47_47_21_25 rIL_projectionUG157_47_47_21_25 594 26 17 4266990 243649775 = (4266990, 243649775) := by decide +kernel
private theorem projectionUG157_47_47_21_25_9 : pluckerChunk 157 47 47 21 204 25 24 cML_projectionUG157_47_47_21_25 rIL_projectionUG157_47_47_21_25 594 17 0 4266990 243649775 = (4266990, 243649775) := by decide +kernel
theorem projectionUG157_47_47_21_25 : pluckerUGFast 157 47 47 21 204 25 = (4266990, 243649775) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG157_47_47_21_25 root_projectionUG157_47_47_21_25 cm_projectionUG157_47_47_21_25 rl_projectionUG157_47_47_21_25
  rw [show 47 + 204 = 26 + 225 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_47_47_21_25_0]
  rw [show 225 = 26 + 199 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_47_47_21_25_1]
  rw [show 199 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_47_47_21_25_2]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_47_47_21_25_3]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_47_47_21_25_4]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_47_47_21_25_5]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_47_47_21_25_6]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_47_47_21_25_7]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_47_47_21_25_8]
  exact projectionUG157_47_47_21_25_9
theorem projectionStats157_48_48_19 : triStatsFast 157 48 48 19 = (80400, 7243750, 2450280) := by decide +kernel

private theorem projectionRank115_157_48_48_19_0 : triRankChunk 115 48 48 19 70 88 0 = 379647 := by decide +kernel
private theorem projectionRank115_157_48_48_19_1 : triRankChunk 115 48 48 19 70 18 379647 = 2583846 := by decide +kernel
private theorem projectionRank115_157_48_48_19_2 : triRankChunk 115 48 48 19 18 0 2583846 = 2700411 := by decide +kernel
theorem projectionRank115_157_48_48_19 : triRankFastB 115 157 48 48 19 = 2700411 := by
  apply triRankFastB_of_chunk
  rw [show 157 + 1 = 70 + 88 by decide, triRankChunk_add, Nat.zero_add, projectionRank115_157_48_48_19_0]
  rw [show 88 = 70 + 18 by decide, triRankChunk_add, Nat.zero_add, projectionRank115_157_48_48_19_1]
  exact projectionRank115_157_48_48_19_2
private def cML_projectionUG157_48_48_19_2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 390, 410, 429, 447, 464, 480, 495, 509, 522, 534, 545, 555, 564, 572, 579, 585, 590, 594, 597, 599]
private def rIL_projectionUG157_48_48_19_2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591]
private theorem cMF_projectionUG157_48_48_19_2 : cFastB 48 48 19 205 48 48 = 600 := by decide +kernel
private theorem root_projectionUG157_48_48_19_2 : Nat.sqrt 600 = 24 := by decide +kernel
private theorem cm_projectionUG157_48_48_19_2 : buildCMid 48 48 19 205 (nmin (157 + 1) 48) 0 = cML_projectionUG157_48_48_19_2 := by decide +kernel
private theorem rl_projectionUG157_48_48_19_2 : buildRInf 2 600 200 1 = rIL_projectionUG157_48_48_19_2 := by decide +kernel
private theorem projectionUG157_48_48_19_2_0 : pluckerChunk 157 48 48 19 205 2 24 cML_projectionUG157_48_48_19_2 rIL_projectionUG157_48_48_19_2 600 26 227 0 0 = (248752, 1202284) := by decide +kernel
private theorem projectionUG157_48_48_19_2_1 : pluckerChunk 157 48 48 19 205 2 24 cML_projectionUG157_48_48_19_2 rIL_projectionUG157_48_48_19_2 600 26 201 248752 1202284 = (1641636, 11859264) := by decide +kernel
private theorem projectionUG157_48_48_19_2_2 : pluckerChunk 157 48 48 19 205 2 24 cML_projectionUG157_48_48_19_2 rIL_projectionUG157_48_48_19_2 600 26 175 1641636 11859264 = (3441752, 45065609) := by decide +kernel
private theorem projectionUG157_48_48_19_2_3 : pluckerChunk 157 48 48 19 205 2 24 cML_projectionUG157_48_48_19_2 rIL_projectionUG157_48_48_19_2 600 26 149 3441752 45065609 = (4881659, 104123049) := by decide +kernel
private theorem projectionUG157_48_48_19_2_4 : pluckerChunk 157 48 48 19 205 2 24 cML_projectionUG157_48_48_19_2 rIL_projectionUG157_48_48_19_2 600 26 123 4881659 104123049 = (5916667, 173137241) := by decide +kernel
private theorem projectionUG157_48_48_19_2_5 : pluckerChunk 157 48 48 19 205 2 24 cML_projectionUG157_48_48_19_2 rIL_projectionUG157_48_48_19_2 600 26 97 5916667 173137241 = (6546075, 231075849) := by decide +kernel
private theorem projectionUG157_48_48_19_2_6 : pluckerChunk 157 48 48 19 205 2 24 cML_projectionUG157_48_48_19_2 rIL_projectionUG157_48_48_19_2 600 26 71 6546075 231075849 = (6788148, 259207478) := by decide +kernel
private theorem projectionUG157_48_48_19_2_7 : pluckerChunk 157 48 48 19 205 2 24 cML_projectionUG157_48_48_19_2 rIL_projectionUG157_48_48_19_2 600 26 45 6788148 259207478 = (6807765, 261912405) := by decide +kernel
private theorem projectionUG157_48_48_19_2_8 : pluckerChunk 157 48 48 19 205 2 24 cML_projectionUG157_48_48_19_2 rIL_projectionUG157_48_48_19_2 600 26 19 6807765 261912405 = (6807765, 261912405) := by decide +kernel
private theorem projectionUG157_48_48_19_2_9 : pluckerChunk 157 48 48 19 205 2 24 cML_projectionUG157_48_48_19_2 rIL_projectionUG157_48_48_19_2 600 19 0 6807765 261912405 = (6807765, 261912405) := by decide +kernel
theorem projectionUG157_48_48_19_2 : pluckerUGFast 157 48 48 19 205 2 = (6807765, 261912405) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG157_48_48_19_2 root_projectionUG157_48_48_19_2 cm_projectionUG157_48_48_19_2 rl_projectionUG157_48_48_19_2
  rw [show 48 + 205 = 26 + 227 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_48_48_19_2_0]
  rw [show 227 = 26 + 201 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_48_48_19_2_1]
  rw [show 201 = 26 + 175 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_48_48_19_2_2]
  rw [show 175 = 26 + 149 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_48_48_19_2_3]
  rw [show 149 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_48_48_19_2_4]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_48_48_19_2_5]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_48_48_19_2_6]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_48_48_19_2_7]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_48_48_19_2_8]
  exact projectionUG157_48_48_19_2_9
private def cML_projectionUG157_48_48_19_7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 390, 410, 429, 447, 464, 480, 495, 509, 522, 534, 545, 555, 564, 572, 579, 585, 590, 594, 597, 599]
private def rIL_projectionUG157_48_48_19_7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592]
private theorem cMF_projectionUG157_48_48_19_7 : cFastB 48 48 19 205 48 48 = 600 := by decide +kernel
private theorem root_projectionUG157_48_48_19_7 : Nat.sqrt 600 = 24 := by decide +kernel
private theorem cm_projectionUG157_48_48_19_7 : buildCMid 48 48 19 205 (nmin (157 + 1) 48) 0 = cML_projectionUG157_48_48_19_7 := by decide +kernel
private theorem rl_projectionUG157_48_48_19_7 : buildRInf 7 600 200 1 = rIL_projectionUG157_48_48_19_7 := by decide +kernel
private theorem projectionUG157_48_48_19_7_0 : pluckerChunk 157 48 48 19 205 7 24 cML_projectionUG157_48_48_19_7 rIL_projectionUG157_48_48_19_7 600 26 227 0 0 = (240107, 2361204) := by decide +kernel
private theorem projectionUG157_48_48_19_7_1 : pluckerChunk 157 48 48 19 205 7 24 cML_projectionUG157_48_48_19_7 rIL_projectionUG157_48_48_19_7 600 26 201 240107 2361204 = (1578180, 19454745) := by decide +kernel
private theorem projectionUG157_48_48_19_7_2 : pluckerChunk 157 48 48 19 205 7 24 cML_projectionUG157_48_48_19_7 rIL_projectionUG157_48_48_19_7 600 26 175 1578180 19454745 = (3250676, 63793672) := by decide +kernel
private theorem projectionUG157_48_48_19_7_3 : pluckerChunk 157 48 48 19 205 7 24 cML_projectionUG157_48_48_19_7 rIL_projectionUG157_48_48_19_7 600 26 149 3250676 63793672 = (4530110, 129565456) := by decide +kernel
private theorem projectionUG157_48_48_19_7_4 : pluckerChunk 157 48 48 19 205 7 24 cML_projectionUG157_48_48_19_7 rIL_projectionUG157_48_48_19_7 600 26 123 4530110 129565456 = (5403944, 196971808) := by decide +kernel
private theorem projectionUG157_48_48_19_7_5 : pluckerChunk 157 48 48 19 205 7 24 cML_projectionUG157_48_48_19_7 rIL_projectionUG157_48_48_19_7 600 26 97 5403944 196971808 = (5872259, 244930753) := by decide +kernel
private theorem projectionUG157_48_48_19_7_6 : pluckerChunk 157 48 48 19 205 7 24 cML_projectionUG157_48_48_19_7 rIL_projectionUG157_48_48_19_7 600 26 71 5872259 244930753 = (5985398, 259182964) := by decide +kernel
private theorem projectionUG157_48_48_19_7_7 : pluckerChunk 157 48 48 19 205 7 24 cML_projectionUG157_48_48_19_7 rIL_projectionUG157_48_48_19_7 600 26 45 5985398 259182964 = (5986027, 259277132) := by decide +kernel
private theorem projectionUG157_48_48_19_7_8 : pluckerChunk 157 48 48 19 205 7 24 cML_projectionUG157_48_48_19_7 rIL_projectionUG157_48_48_19_7 600 26 19 5986027 259277132 = (5986027, 259277132) := by decide +kernel
private theorem projectionUG157_48_48_19_7_9 : pluckerChunk 157 48 48 19 205 7 24 cML_projectionUG157_48_48_19_7 rIL_projectionUG157_48_48_19_7 600 19 0 5986027 259277132 = (5986027, 259277132) := by decide +kernel
theorem projectionUG157_48_48_19_7 : pluckerUGFast 157 48 48 19 205 7 = (5986027, 259277132) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG157_48_48_19_7 root_projectionUG157_48_48_19_7 cm_projectionUG157_48_48_19_7 rl_projectionUG157_48_48_19_7
  rw [show 48 + 205 = 26 + 227 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_48_48_19_7_0]
  rw [show 227 = 26 + 201 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_48_48_19_7_1]
  rw [show 201 = 26 + 175 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_48_48_19_7_2]
  rw [show 175 = 26 + 149 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_48_48_19_7_3]
  rw [show 149 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_48_48_19_7_4]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_48_48_19_7_5]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_48_48_19_7_6]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_48_48_19_7_7]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_48_48_19_7_8]
  exact projectionUG157_48_48_19_7_9
private def cML_projectionUG157_48_48_19_15 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 390, 410, 429, 447, 464, 480, 495, 509, 522, 534, 545, 555, 564, 572, 579, 585, 590, 594, 597, 599]
private def rIL_projectionUG157_48_48_19_15 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510, 540, 570]
private theorem cMF_projectionUG157_48_48_19_15 : cFastB 48 48 19 205 48 48 = 600 := by decide +kernel
private theorem root_projectionUG157_48_48_19_15 : Nat.sqrt 600 = 24 := by decide +kernel
private theorem cm_projectionUG157_48_48_19_15 : buildCMid 48 48 19 205 (nmin (157 + 1) 48) 0 = cML_projectionUG157_48_48_19_15 := by decide +kernel
private theorem rl_projectionUG157_48_48_19_15 : buildRInf 15 600 200 1 = rIL_projectionUG157_48_48_19_15 := by decide +kernel
private theorem projectionUG157_48_48_19_15_0 : pluckerChunk 157 48 48 19 205 15 24 cML_projectionUG157_48_48_19_15 rIL_projectionUG157_48_48_19_15 600 26 227 0 0 = (226275, 4035660) := by decide +kernel
private theorem projectionUG157_48_48_19_15_1 : pluckerChunk 157 48 48 19 205 15 24 cML_projectionUG157_48_48_19_15 rIL_projectionUG157_48_48_19_15 600 26 201 226275 4035660 = (1477870, 30143692) := by decide +kernel
private theorem projectionUG157_48_48_19_15_2 : pluckerChunk 157 48 48 19 205 15 24 cML_projectionUG157_48_48_19_15 rIL_projectionUG157_48_48_19_15 600 26 175 1477870 30143692 = (2984341, 86088096) := by decide +kernel
private theorem projectionUG157_48_48_19_15_3 : pluckerChunk 157 48 48 19 205 15 24 cML_projectionUG157_48_48_19_15 rIL_projectionUG157_48_48_19_15 600 26 149 2984341 86088096 = (4085831, 155450246) := by decide +kernel
private theorem projectionUG157_48_48_19_15_4 : pluckerChunk 157 48 48 19 205 15 24 cML_projectionUG157_48_48_19_15 rIL_projectionUG157_48_48_19_15 600 26 123 4085831 155450246 = (4781721, 217193876) := by decide +kernel
private theorem projectionUG157_48_48_19_15_5 : pluckerChunk 157 48 48 19 205 15 24 cML_projectionUG157_48_48_19_15 rIL_projectionUG157_48_48_19_15 600 26 97 4781721 217193876 = (5074412, 250512037) := by decide +kernel
private theorem projectionUG157_48_48_19_15_6 : pluckerChunk 157 48 48 19 205 15 24 cML_projectionUG157_48_48_19_15 rIL_projectionUG157_48_48_19_15 600 26 71 5074412 250512037 = (5097856, 253719504) := by decide +kernel
private theorem projectionUG157_48_48_19_15_7 : pluckerChunk 157 48 48 19 205 15 24 cML_projectionUG157_48_48_19_15 rIL_projectionUG157_48_48_19_15 600 26 45 5097856 253719504 = (5097856, 253719504) := by decide +kernel
private theorem projectionUG157_48_48_19_15_8 : pluckerChunk 157 48 48 19 205 15 24 cML_projectionUG157_48_48_19_15 rIL_projectionUG157_48_48_19_15 600 26 19 5097856 253719504 = (5097856, 253719504) := by decide +kernel
private theorem projectionUG157_48_48_19_15_9 : pluckerChunk 157 48 48 19 205 15 24 cML_projectionUG157_48_48_19_15 rIL_projectionUG157_48_48_19_15 600 19 0 5097856 253719504 = (5097856, 253719504) := by decide +kernel
theorem projectionUG157_48_48_19_15 : pluckerUGFast 157 48 48 19 205 15 = (5097856, 253719504) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG157_48_48_19_15 root_projectionUG157_48_48_19_15 cm_projectionUG157_48_48_19_15 rl_projectionUG157_48_48_19_15
  rw [show 48 + 205 = 26 + 227 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_48_48_19_15_0]
  rw [show 227 = 26 + 201 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_48_48_19_15_1]
  rw [show 201 = 26 + 175 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_48_48_19_15_2]
  rw [show 175 = 26 + 149 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_48_48_19_15_3]
  rw [show 149 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_48_48_19_15_4]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_48_48_19_15_5]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_48_48_19_15_6]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_48_48_19_15_7]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_48_48_19_15_8]
  exact projectionUG157_48_48_19_15_9
private def cML_projectionUG157_48_48_19_19 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 390, 410, 429, 447, 464, 480, 495, 509, 522, 534, 545, 555, 564, 572, 579, 585, 590, 594, 597, 599]
private def rIL_projectionUG157_48_48_19_19 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454, 486, 519, 552, 586]
private theorem cMF_projectionUG157_48_48_19_19 : cFastB 48 48 19 205 48 48 = 600 := by decide +kernel
private theorem root_projectionUG157_48_48_19_19 : Nat.sqrt 600 = 24 := by decide +kernel
private theorem cm_projectionUG157_48_48_19_19 : buildCMid 48 48 19 205 (nmin (157 + 1) 48) 0 = cML_projectionUG157_48_48_19_19 := by decide +kernel
private theorem rl_projectionUG157_48_48_19_19 : buildRInf 19 600 200 1 = rIL_projectionUG157_48_48_19_19 := by decide +kernel
private theorem projectionUG157_48_48_19_19_0 : pluckerChunk 157 48 48 19 205 19 24 cML_projectionUG157_48_48_19_19 rIL_projectionUG157_48_48_19_19 600 26 227 0 0 = (219359, 4789896) := by decide +kernel
private theorem projectionUG157_48_48_19_19_1 : pluckerChunk 157 48 48 19 205 19 24 cML_projectionUG157_48_48_19_19 rIL_projectionUG157_48_48_19_19 600 26 201 219359 4789896 = (1427889, 34867460) := by decide +kernel
private theorem projectionUG157_48_48_19_19_2 : pluckerChunk 157 48 48 19 205 19 24 cML_projectionUG157_48_48_19_19 rIL_projectionUG157_48_48_19_19 600 26 175 1427889 34867460 = (2864216, 94680735) := by decide +kernel
private theorem projectionUG157_48_48_19_19_3 : pluckerChunk 157 48 48 19 205 19 24 cML_projectionUG157_48_48_19_19 rIL_projectionUG157_48_48_19_19 600 26 149 2864216 94680735 = (3894986, 164285725) := by decide +kernel
private theorem projectionUG157_48_48_19_19_4 : pluckerChunk 157 48 48 19 205 19 24 cML_projectionUG157_48_48_19_19 rIL_projectionUG157_48_48_19_19 600 26 123 3894986 164285725 = (4520156, 222594755) := by decide +kernel
private theorem projectionUG157_48_48_19_19_5 : pluckerChunk 157 48 48 19 205 19 24 cML_projectionUG157_48_48_19_19 rIL_projectionUG157_48_48_19_19 600 26 97 4520156 222594755 = (4746287, 249319376) := by decide +kernel
private theorem projectionUG157_48_48_19_19_6 : pluckerChunk 157 48 48 19 205 19 24 cML_projectionUG157_48_48_19_19 rIL_projectionUG157_48_48_19_19 600 26 71 4746287 249319376 = (4754396, 250469009) := by decide +kernel
private theorem projectionUG157_48_48_19_19_7 : pluckerChunk 157 48 48 19 205 19 24 cML_projectionUG157_48_48_19_19 rIL_projectionUG157_48_48_19_19 600 26 45 4754396 250469009 = (4754396, 250469009) := by decide +kernel
private theorem projectionUG157_48_48_19_19_8 : pluckerChunk 157 48 48 19 205 19 24 cML_projectionUG157_48_48_19_19 rIL_projectionUG157_48_48_19_19 600 26 19 4754396 250469009 = (4754396, 250469009) := by decide +kernel
private theorem projectionUG157_48_48_19_19_9 : pluckerChunk 157 48 48 19 205 19 24 cML_projectionUG157_48_48_19_19 rIL_projectionUG157_48_48_19_19 600 19 0 4754396 250469009 = (4754396, 250469009) := by decide +kernel
theorem projectionUG157_48_48_19_19 : pluckerUGFast 157 48 48 19 205 19 = (4754396, 250469009) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG157_48_48_19_19 root_projectionUG157_48_48_19_19 cm_projectionUG157_48_48_19_19 rl_projectionUG157_48_48_19_19
  rw [show 48 + 205 = 26 + 227 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_48_48_19_19_0]
  rw [show 227 = 26 + 201 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_48_48_19_19_1]
  rw [show 201 = 26 + 175 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_48_48_19_19_2]
  rw [show 175 = 26 + 149 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_48_48_19_19_3]
  rw [show 149 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_48_48_19_19_4]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_48_48_19_19_5]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_48_48_19_19_6]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_48_48_19_19_7]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_48_48_19_19_8]
  exact projectionUG157_48_48_19_19_9
private def cML_projectionUG157_48_48_19_21 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 390, 410, 429, 447, 464, 480, 495, 509, 522, 534, 545, 555, 564, 572, 579, 585, 590, 594, 597, 599]
private def rIL_projectionUG157_48_48_19_21 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 396, 429, 463, 497, 532, 567]
private theorem cMF_projectionUG157_48_48_19_21 : cFastB 48 48 19 205 48 48 = 600 := by decide +kernel
private theorem root_projectionUG157_48_48_19_21 : Nat.sqrt 600 = 24 := by decide +kernel
private theorem cm_projectionUG157_48_48_19_21 : buildCMid 48 48 19 205 (nmin (157 + 1) 48) 0 = cML_projectionUG157_48_48_19_21 := by decide +kernel
private theorem rl_projectionUG157_48_48_19_21 : buildRInf 21 600 200 1 = rIL_projectionUG157_48_48_19_21 := by decide +kernel
private theorem projectionUG157_48_48_19_21_0 : pluckerChunk 157 48 48 19 205 21 24 cML_projectionUG157_48_48_19_21 rIL_projectionUG157_48_48_19_21 600 26 227 0 0 = (215901, 5146266) := by decide +kernel
private theorem projectionUG157_48_48_19_21_1 : pluckerChunk 157 48 48 19 205 21 24 cML_projectionUG157_48_48_19_21 rIL_projectionUG157_48_48_19_21 600 26 201 215901 5146266 = (1402935, 37075864) := by decide +kernel
private theorem projectionUG157_48_48_19_21_2 : pluckerChunk 157 48 48 19 205 21 24 cML_projectionUG157_48_48_19_21 rIL_projectionUG157_48_48_19_21 600 26 175 1402935 37075864 = (2806080, 98495915) := by decide +kernel
private theorem projectionUG157_48_48_19_21_3 : pluckerChunk 157 48 48 19 205 21 24 cML_projectionUG157_48_48_19_21 rIL_projectionUG157_48_48_19_21 600 26 149 2806080 98495915 = (3803622, 167983593) := by decide +kernel
private theorem projectionUG157_48_48_19_21_4 : pluckerChunk 157 48 48 19 205 21 24 cML_projectionUG157_48_48_19_21 rIL_projectionUG157_48_48_19_21 600 26 123 3803622 167983593 = (4395564, 224447455) := by decide +kernel
private theorem projectionUG157_48_48_19_21_5 : pluckerChunk 157 48 48 19 205 21 24 cML_projectionUG157_48_48_19_21 rIL_projectionUG157_48_48_19_21 600 26 97 4395564 224447455 = (4591906, 248039787) := by decide +kernel
private theorem projectionUG157_48_48_19_21_6 : pluckerChunk 157 48 48 19 205 21 24 cML_projectionUG157_48_48_19_21 rIL_projectionUG157_48_48_19_21 600 26 71 4591906 248039787 = (4595988, 248628935) := by decide +kernel
private theorem projectionUG157_48_48_19_21_7 : pluckerChunk 157 48 48 19 205 21 24 cML_projectionUG157_48_48_19_21 rIL_projectionUG157_48_48_19_21 600 26 45 4595988 248628935 = (4595988, 248628935) := by decide +kernel
private theorem projectionUG157_48_48_19_21_8 : pluckerChunk 157 48 48 19 205 21 24 cML_projectionUG157_48_48_19_21 rIL_projectionUG157_48_48_19_21 600 26 19 4595988 248628935 = (4595988, 248628935) := by decide +kernel
private theorem projectionUG157_48_48_19_21_9 : pluckerChunk 157 48 48 19 205 21 24 cML_projectionUG157_48_48_19_21 rIL_projectionUG157_48_48_19_21 600 19 0 4595988 248628935 = (4595988, 248628935) := by decide +kernel
theorem projectionUG157_48_48_19_21 : pluckerUGFast 157 48 48 19 205 21 = (4595988, 248628935) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG157_48_48_19_21 root_projectionUG157_48_48_19_21 cm_projectionUG157_48_48_19_21 rl_projectionUG157_48_48_19_21
  rw [show 48 + 205 = 26 + 227 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_48_48_19_21_0]
  rw [show 227 = 26 + 201 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_48_48_19_21_1]
  rw [show 201 = 26 + 175 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_48_48_19_21_2]
  rw [show 175 = 26 + 149 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_48_48_19_21_3]
  rw [show 149 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_48_48_19_21_4]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_48_48_19_21_5]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_48_48_19_21_6]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_48_48_19_21_7]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, projectionUG157_48_48_19_21_8]
  exact projectionUG157_48_48_19_21_9
theorem projectionStats158_48_48_20 : triStatsFast 158 48 48 20 = (82215, 7449085, 2522450) := by decide +kernel

private theorem projectionRank116_158_48_48_20_0 : triRankChunk 116 48 48 20 70 89 0 = 385059 := by decide +kernel
private theorem projectionRank116_158_48_48_20_1 : triRankChunk 116 48 48 20 70 19 385059 = 2659828 := by decide +kernel
private theorem projectionRank116_158_48_48_20_2 : triRankChunk 116 48 48 20 19 0 2659828 = 2796153 := by decide +kernel
theorem projectionRank116_158_48_48_20 : triRankFastB 116 158 48 48 20 = 2796153 := by
  apply triRankFastB_of_chunk
  rw [show 158 + 1 = 70 + 89 by decide, triRankChunk_add, Nat.zero_add, projectionRank116_158_48_48_20_0]
  rw [show 89 = 70 + 19 by decide, triRankChunk_add, Nat.zero_add, projectionRank116_158_48_48_20_1]
  exact projectionRank116_158_48_48_20_2
private def cML_projectionUG158_48_48_20_4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 378, 399, 419, 438, 456, 473, 489, 504, 518, 531, 543, 554, 564, 573, 581, 588, 594, 599, 603, 606, 608]
private def rIL_projectionUG158_48_48_20_4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595]
private theorem cMF_projectionUG158_48_48_20_4 : cFastB 48 48 20 206 48 48 = 609 := by decide +kernel
private theorem root_projectionUG158_48_48_20_4 : Nat.sqrt 609 = 24 := by decide +kernel
private theorem cm_projectionUG158_48_48_20_4 : buildCMid 48 48 20 206 (nmin (158 + 1) 48) 0 = cML_projectionUG158_48_48_20_4 := by decide +kernel
private theorem rl_projectionUG158_48_48_20_4 : buildRInf 4 609 200 1 = rIL_projectionUG158_48_48_20_4 := by decide +kernel
private theorem projectionUG158_48_48_20_4_0 : pluckerChunk 158 48 48 20 206 4 24 cML_projectionUG158_48_48_20_4 rIL_projectionUG158_48_48_20_4 609 26 228 0 0 = (247023, 1688007) := by decide +kernel
private theorem projectionUG158_48_48_20_4_1 : pluckerChunk 158 48 48 20 206 4 24 cML_projectionUG158_48_48_20_4 rIL_projectionUG158_48_48_20_4 609 26 202 247023 1688007 = (1638341, 15108197) := by decide +kernel
private theorem projectionUG158_48_48_20_4_2 : pluckerChunk 158 48 48 20 206 4 24 cML_projectionUG158_48_48_20_4 rIL_projectionUG158_48_48_20_4 609 26 176 1638341 15108197 = (3430131, 53823366) := by decide +kernel
private theorem projectionUG158_48_48_20_4_3 : pluckerChunk 158 48 48 20 206 4 24 cML_projectionUG158_48_48_20_4 rIL_projectionUG158_48_48_20_4 609 26 150 3430131 53823366 = (4839356, 117708908) := by decide +kernel
private theorem projectionUG158_48_48_20_4_4 : pluckerChunk 158 48 48 20 206 4 24 cML_projectionUG158_48_48_20_4 rIL_projectionUG158_48_48_20_4 609 26 124 4839356 117708908 = (5837015, 188589744) := by decide +kernel
private theorem projectionUG158_48_48_20_4_5 : pluckerChunk 158 48 48 20 206 4 24 cML_projectionUG158_48_48_20_4 rIL_projectionUG158_48_48_20_4 609 26 98 5837015 188589744 = (6422991, 245067835) := by decide +kernel
private theorem projectionUG158_48_48_20_4_6 : pluckerChunk 158 48 48 20 206 4 24 cML_projectionUG158_48_48_20_4 rIL_projectionUG158_48_48_20_4 609 26 72 6422991 245067835 = (6623047, 269146298) := by decide +kernel
private theorem projectionUG158_48_48_20_4_7 : pluckerChunk 158 48 48 20 206 4 24 cML_projectionUG158_48_48_20_4 rIL_projectionUG158_48_48_20_4 609 26 46 6623047 269146298 = (6632840, 270538480) := by decide +kernel
private theorem projectionUG158_48_48_20_4_8 : pluckerChunk 158 48 48 20 206 4 24 cML_projectionUG158_48_48_20_4 rIL_projectionUG158_48_48_20_4 609 26 20 6632840 270538480 = (6632840, 270538480) := by decide +kernel
private theorem projectionUG158_48_48_20_4_9 : pluckerChunk 158 48 48 20 206 4 24 cML_projectionUG158_48_48_20_4 rIL_projectionUG158_48_48_20_4 609 20 0 6632840 270538480 = (6632840, 270538480) := by decide +kernel
theorem projectionUG158_48_48_20_4 : pluckerUGFast 158 48 48 20 206 4 = (6632840, 270538480) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG158_48_48_20_4 root_projectionUG158_48_48_20_4 cm_projectionUG158_48_48_20_4 rl_projectionUG158_48_48_20_4
  rw [show 48 + 206 = 26 + 228 by decide, pluckerChunk_add, Nat.zero_add, projectionUG158_48_48_20_4_0]
  rw [show 228 = 26 + 202 by decide, pluckerChunk_add, Nat.zero_add, projectionUG158_48_48_20_4_1]
  rw [show 202 = 26 + 176 by decide, pluckerChunk_add, Nat.zero_add, projectionUG158_48_48_20_4_2]
  rw [show 176 = 26 + 150 by decide, pluckerChunk_add, Nat.zero_add, projectionUG158_48_48_20_4_3]
  rw [show 150 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, projectionUG158_48_48_20_4_4]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, projectionUG158_48_48_20_4_5]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, projectionUG158_48_48_20_4_6]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, projectionUG158_48_48_20_4_7]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, projectionUG158_48_48_20_4_8]
  exact projectionUG158_48_48_20_4_9
private def cML_projectionUG158_48_48_20_42 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 378, 399, 419, 438, 456, 473, 489, 504, 518, 531, 543, 554, 564, 573, 581, 588, 594, 599, 603, 606, 608]
private def rIL_projectionUG158_48_48_20_42 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588]
private theorem cMF_projectionUG158_48_48_20_42 : cFastB 48 48 20 206 48 48 = 609 := by decide +kernel
private theorem root_projectionUG158_48_48_20_42 : Nat.sqrt 609 = 24 := by decide +kernel
private theorem cm_projectionUG158_48_48_20_42 : buildCMid 48 48 20 206 (nmin (158 + 1) 48) 0 = cML_projectionUG158_48_48_20_42 := by decide +kernel
private theorem rl_projectionUG158_48_48_20_42 : buildRInf 42 609 200 1 = rIL_projectionUG158_48_48_20_42 := by decide +kernel
private theorem projectionUG158_48_48_20_42_0 : pluckerChunk 158 48 48 20 206 42 24 cML_projectionUG158_48_48_20_42 rIL_projectionUG158_48_48_20_42 609 26 228 0 0 = (181321, 8130527) := by decide +kernel
private theorem projectionUG158_48_48_20_42_1 : pluckerChunk 158 48 48 20 206 42 24 cML_projectionUG158_48_48_20_42 rIL_projectionUG158_48_48_20_42 609 26 202 181321 8130527 = (1161245, 55042619) := by decide +kernel
private theorem projectionUG158_48_48_20_42_2 : pluckerChunk 158 48 48 20 206 42 24 cML_projectionUG158_48_48_20_42 rIL_projectionUG158_48_48_20_42 609 26 176 1161245 55042619 = (2269538, 126680759) := by decide +kernel
private theorem projectionUG158_48_48_20_42_3 : pluckerChunk 158 48 48 20 206 42 24 cML_projectionUG158_48_48_20_42 rIL_projectionUG158_48_48_20_42 609 26 150 2269538 126680759 = (2966143, 189668957) := by decide +kernel
private theorem projectionUG158_48_48_20_42_4 : pluckerChunk 158 48 48 20 206 42 24 cML_projectionUG158_48_48_20_42 rIL_projectionUG158_48_48_20_42 609 26 124 2966143 189668957 = (3253465, 222883681) := by decide +kernel
private theorem projectionUG158_48_48_20_42_5 : pluckerChunk 158 48 48 20 206 42 24 cML_projectionUG158_48_48_20_42 rIL_projectionUG158_48_48_20_42 609 26 98 3253465 222883681 = (3272379, 225509290) := by decide +kernel
private theorem projectionUG158_48_48_20_42_6 : pluckerChunk 158 48 48 20 206 42 24 cML_projectionUG158_48_48_20_42 rIL_projectionUG158_48_48_20_42 609 26 72 3272379 225509290 = (3272379, 225509290) := by decide +kernel
private theorem projectionUG158_48_48_20_42_7 : pluckerChunk 158 48 48 20 206 42 24 cML_projectionUG158_48_48_20_42 rIL_projectionUG158_48_48_20_42 609 26 46 3272379 225509290 = (3272379, 225509290) := by decide +kernel
private theorem projectionUG158_48_48_20_42_8 : pluckerChunk 158 48 48 20 206 42 24 cML_projectionUG158_48_48_20_42 rIL_projectionUG158_48_48_20_42 609 26 20 3272379 225509290 = (3272379, 225509290) := by decide +kernel
private theorem projectionUG158_48_48_20_42_9 : pluckerChunk 158 48 48 20 206 42 24 cML_projectionUG158_48_48_20_42 rIL_projectionUG158_48_48_20_42 609 20 0 3272379 225509290 = (3272379, 225509290) := by decide +kernel
theorem projectionUG158_48_48_20_42 : pluckerUGFast 158 48 48 20 206 42 = (3272379, 225509290) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG158_48_48_20_42 root_projectionUG158_48_48_20_42 cm_projectionUG158_48_48_20_42 rl_projectionUG158_48_48_20_42
  rw [show 48 + 206 = 26 + 228 by decide, pluckerChunk_add, Nat.zero_add, projectionUG158_48_48_20_42_0]
  rw [show 228 = 26 + 202 by decide, pluckerChunk_add, Nat.zero_add, projectionUG158_48_48_20_42_1]
  rw [show 202 = 26 + 176 by decide, pluckerChunk_add, Nat.zero_add, projectionUG158_48_48_20_42_2]
  rw [show 176 = 26 + 150 by decide, pluckerChunk_add, Nat.zero_add, projectionUG158_48_48_20_42_3]
  rw [show 150 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, projectionUG158_48_48_20_42_4]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, projectionUG158_48_48_20_42_5]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, projectionUG158_48_48_20_42_6]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, projectionUG158_48_48_20_42_7]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, projectionUG158_48_48_20_42_8]
  exact projectionUG158_48_48_20_42_9

end Koala7000.MiddleBanks
