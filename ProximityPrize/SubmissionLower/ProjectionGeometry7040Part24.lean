import ProximityPrize.SubmissionLower.ProjectionGeometry7040Part23
import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks
open Koala7000.MiddleBanks

theorem projectionStats150_46_46_20 : triStatsFast 150 46 46 20 = (72576, 6250230, 2142700) := by decide +kernel

private theorem projectionRank110_150_46_46_20_0 : triRankChunk 110 46 46 20 70 81 0 = 380796 := by decide +kernel
private theorem projectionRank110_150_46_46_20_1 : triRankChunk 110 46 46 20 70 11 380796 = 2304502 := by decide +kernel
private theorem projectionRank110_150_46_46_20_2 : triRankChunk 110 46 46 20 11 0 2304502 = 2333817 := by decide +kernel
theorem projectionRank110_150_46_46_20 : triRankFastB 110 150 46 46 20 = 2333817 := by
  apply triRankFastB_of_chunk
  rw [show 150 + 1 = 70 + 81 by decide, triRankChunk_add, Nat.zero_add, projectionRank110_150_46_46_20_0]
  rw [show 81 = 70 + 11 by decide, triRankChunk_add, Nat.zero_add, projectionRank110_150_46_46_20_1]
  exact projectionRank110_150_46_46_20_2
private def cML_projectionUG150_46_46_20_3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 377, 396, 414, 431, 447, 462, 476, 489, 501, 512, 522, 531, 539, 546, 552, 557, 561, 564, 566]
private def rIL_projectionUG150_46_46_20_3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558]
private theorem cMF_projectionUG150_46_46_20_3 : cFastB 46 46 20 196 46 46 = 567 := by decide +kernel
private theorem root_projectionUG150_46_46_20_3 : Nat.sqrt 567 = 23 := by decide +kernel
private theorem cm_projectionUG150_46_46_20_3 : buildCMid 46 46 20 196 (nmin (150 + 1) 46) 0 = cML_projectionUG150_46_46_20_3 := by decide +kernel
private theorem rl_projectionUG150_46_46_20_3 : buildRInf 3 567 200 1 = rIL_projectionUG150_46_46_20_3 := by decide +kernel
private theorem projectionUG150_46_46_20_3_0 : pluckerChunk 150 46 46 20 196 3 23 cML_projectionUG150_46_46_20_3 rIL_projectionUG150_46_46_20_3 567 26 216 0 0 = (234920, 1370620) := by decide +kernel
private theorem projectionUG150_46_46_20_3_1 : pluckerChunk 150 46 46 20 196 3 23 cML_projectionUG150_46_46_20_3 rIL_projectionUG150_46_46_20_3 567 26 190 234920 1370620 = (1529615, 12719263) := by decide +kernel
private theorem projectionUG150_46_46_20_3_2 : pluckerChunk 150 46 46 20 196 3 23 cML_projectionUG150_46_46_20_3 rIL_projectionUG150_46_46_20_3 567 26 164 1529615 12719263 = (3098545, 46091530) := by decide +kernel
private theorem projectionUG150_46_46_20_3_3 : pluckerChunk 150 46 46 20 196 3 23 cML_projectionUG150_46_46_20_3 rIL_projectionUG150_46_46_20_3 567 26 138 3098545 46091530 = (4308795, 100717719) := by decide +kernel
private theorem projectionUG150_46_46_20_3_4 : pluckerChunk 150 46 46 20 196 3 23 cML_projectionUG150_46_46_20_3 rIL_projectionUG150_46_46_20_3 567 26 112 4308795 100717719 = (5135816, 159248594) := by decide +kernel
private theorem projectionUG150_46_46_20_3_5 : pluckerChunk 150 46 46 20 196 3 23 cML_projectionUG150_46_46_20_3 rIL_projectionUG150_46_46_20_3 567 26 86 5135816 159248594 = (5579920, 201799092) := by decide +kernel
private theorem projectionUG150_46_46_20_3_6 : pluckerChunk 150 46 46 20 196 3 23 cML_projectionUG150_46_46_20_3 rIL_projectionUG150_46_46_20_3 567 26 60 5579920 201799092 = (5692851, 215232346) := by decide +kernel
private theorem projectionUG150_46_46_20_3_7 : pluckerChunk 150 46 46 20 196 3 23 cML_projectionUG150_46_46_20_3 rIL_projectionUG150_46_46_20_3 567 26 34 5692851 215232346 = (5693856, 215374718) := by decide +kernel
private theorem projectionUG150_46_46_20_3_8 : pluckerChunk 150 46 46 20 196 3 23 cML_projectionUG150_46_46_20_3 rIL_projectionUG150_46_46_20_3 567 26 8 5693856 215374718 = (5693856, 215374718) := by decide +kernel
private theorem projectionUG150_46_46_20_3_9 : pluckerChunk 150 46 46 20 196 3 23 cML_projectionUG150_46_46_20_3 rIL_projectionUG150_46_46_20_3 567 8 0 5693856 215374718 = (5693856, 215374718) := by decide +kernel
theorem projectionUG150_46_46_20_3 : pluckerUGFast 150 46 46 20 196 3 = (5693856, 215374718) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG150_46_46_20_3 root_projectionUG150_46_46_20_3 cm_projectionUG150_46_46_20_3 rl_projectionUG150_46_46_20_3
  rw [show 46 + 196 = 26 + 216 by decide, pluckerChunk_add, Nat.zero_add, projectionUG150_46_46_20_3_0]
  rw [show 216 = 26 + 190 by decide, pluckerChunk_add, Nat.zero_add, projectionUG150_46_46_20_3_1]
  rw [show 190 = 26 + 164 by decide, pluckerChunk_add, Nat.zero_add, projectionUG150_46_46_20_3_2]
  rw [show 164 = 26 + 138 by decide, pluckerChunk_add, Nat.zero_add, projectionUG150_46_46_20_3_3]
  rw [show 138 = 26 + 112 by decide, pluckerChunk_add, Nat.zero_add, projectionUG150_46_46_20_3_4]
  rw [show 112 = 26 + 86 by decide, pluckerChunk_add, Nat.zero_add, projectionUG150_46_46_20_3_5]
  rw [show 86 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, projectionUG150_46_46_20_3_6]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, projectionUG150_46_46_20_3_7]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, projectionUG150_46_46_20_3_8]
  exact projectionUG150_46_46_20_3_9
private def cML_projectionUG150_46_46_20_40 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 377, 396, 414, 431, 447, 462, 476, 489, 501, 512, 522, 531, 539, 546, 552, 557, 561, 564, 566]
private def rIL_projectionUG150_46_46_20_40 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547]
private theorem cMF_projectionUG150_46_46_20_40 : cFastB 46 46 20 196 46 46 = 567 := by decide +kernel
private theorem root_projectionUG150_46_46_20_40 : Nat.sqrt 567 = 23 := by decide +kernel
private theorem cm_projectionUG150_46_46_20_40 : buildCMid 46 46 20 196 (nmin (150 + 1) 46) 0 = cML_projectionUG150_46_46_20_40 := by decide +kernel
private theorem rl_projectionUG150_46_46_20_40 : buildRInf 40 567 200 1 = rIL_projectionUG150_46_46_20_40 := by decide +kernel
private theorem projectionUG150_46_46_20_40_0 : pluckerChunk 150 46 46 20 196 40 23 cML_projectionUG150_46_46_20_40 rIL_projectionUG150_46_46_20_40 567 26 216 0 0 = (170947, 7323735) := by decide +kernel
private theorem projectionUG150_46_46_20_40_1 : pluckerChunk 150 46 46 20 196 40 23 cML_projectionUG150_46_46_20_40 rIL_projectionUG150_46_46_20_40 567 26 190 170947 7323735 = (1069402, 48851484) := by decide +kernel
private theorem projectionUG150_46_46_20_40_2 : pluckerChunk 150 46 46 20 196 40 23 cML_projectionUG150_46_46_20_40 rIL_projectionUG150_46_46_20_40 567 26 164 1069402 48851484 = (2002971, 108804195) := by decide +kernel
private theorem projectionUG150_46_46_20_40_3 : pluckerChunk 150 46 46 20 196 40 23 cML_projectionUG150_46_46_20_40 rIL_projectionUG150_46_46_20_40 567 26 138 2002971 108804195 = (2553248, 158275526) := by decide +kernel
private theorem projectionUG150_46_46_20_40_4 : pluckerChunk 150 46 46 20 196 40 23 cML_projectionUG150_46_46_20_40 rIL_projectionUG150_46_46_20_40 567 26 112 2553248 158275526 = (2730233, 178531486) := by decide +kernel
private theorem projectionUG150_46_46_20_40_5 : pluckerChunk 150 46 46 20 196 40 23 cML_projectionUG150_46_46_20_40 rIL_projectionUG150_46_46_20_40 567 26 86 2730233 178531486 = (2732917, 178903718) := by decide +kernel
private theorem projectionUG150_46_46_20_40_6 : pluckerChunk 150 46 46 20 196 40 23 cML_projectionUG150_46_46_20_40 rIL_projectionUG150_46_46_20_40 567 26 60 2732917 178903718 = (2732917, 178903718) := by decide +kernel
private theorem projectionUG150_46_46_20_40_7 : pluckerChunk 150 46 46 20 196 40 23 cML_projectionUG150_46_46_20_40 rIL_projectionUG150_46_46_20_40 567 26 34 2732917 178903718 = (2732917, 178903718) := by decide +kernel
private theorem projectionUG150_46_46_20_40_8 : pluckerChunk 150 46 46 20 196 40 23 cML_projectionUG150_46_46_20_40 rIL_projectionUG150_46_46_20_40 567 26 8 2732917 178903718 = (2732917, 178903718) := by decide +kernel
private theorem projectionUG150_46_46_20_40_9 : pluckerChunk 150 46 46 20 196 40 23 cML_projectionUG150_46_46_20_40 rIL_projectionUG150_46_46_20_40 567 8 0 2732917 178903718 = (2732917, 178903718) := by decide +kernel
theorem projectionUG150_46_46_20_40 : pluckerUGFast 150 46 46 20 196 40 = (2732917, 178903718) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG150_46_46_20_40 root_projectionUG150_46_46_20_40 cm_projectionUG150_46_46_20_40 rl_projectionUG150_46_46_20_40
  rw [show 46 + 196 = 26 + 216 by decide, pluckerChunk_add, Nat.zero_add, projectionUG150_46_46_20_40_0]
  rw [show 216 = 26 + 190 by decide, pluckerChunk_add, Nat.zero_add, projectionUG150_46_46_20_40_1]
  rw [show 190 = 26 + 164 by decide, pluckerChunk_add, Nat.zero_add, projectionUG150_46_46_20_40_2]
  rw [show 164 = 26 + 138 by decide, pluckerChunk_add, Nat.zero_add, projectionUG150_46_46_20_40_3]
  rw [show 138 = 26 + 112 by decide, pluckerChunk_add, Nat.zero_add, projectionUG150_46_46_20_40_4]
  rw [show 112 = 26 + 86 by decide, pluckerChunk_add, Nat.zero_add, projectionUG150_46_46_20_40_5]
  rw [show 86 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, projectionUG150_46_46_20_40_6]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, projectionUG150_46_46_20_40_7]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, projectionUG150_46_46_20_40_8]
  exact projectionUG150_46_46_20_40_9
theorem projectionStats155_46_46_19 : triStatsFast 155 46 46 19 = (74480, 6601140, 2188550) := by decide +kernel

private theorem projectionRank113_155_46_46_19_0 : triRankChunk 113 46 46 19 70 86 0 = 343515 := by decide +kernel
private theorem projectionRank113_155_46_46_19_1 : triRankChunk 113 46 46 19 70 16 343515 = 2372002 := by decide +kernel
private theorem projectionRank113_155_46_46_19_2 : triRankChunk 113 46 46 19 16 0 2372002 = 2455030 := by decide +kernel
theorem projectionRank113_155_46_46_19 : triRankFastB 113 155 46 46 19 = 2455030 := by
  apply triRankFastB_of_chunk
  rw [show 155 + 1 = 70 + 86 by decide, triRankChunk_add, Nat.zero_add, projectionRank113_155_46_46_19_0]
  rw [show 86 = 70 + 16 by decide, triRankChunk_add, Nat.zero_add, projectionRank113_155_46_46_19_1]
  exact projectionRank113_155_46_46_19_2
private def cML_projectionUG155_46_46_19_2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 389, 407, 424, 440, 455, 469, 482, 494, 505, 515, 524, 532, 539, 545, 550, 554, 557, 559]
private def rIL_projectionUG155_46_46_19_2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543]
private theorem cMF_projectionUG155_46_46_19_2 : cFastB 46 46 19 201 46 46 = 560 := by decide +kernel
private theorem root_projectionUG155_46_46_19_2 : Nat.sqrt 560 = 23 := by decide +kernel
private theorem cm_projectionUG155_46_46_19_2 : buildCMid 46 46 19 201 (nmin (155 + 1) 46) 0 = cML_projectionUG155_46_46_19_2 := by decide +kernel
private theorem rl_projectionUG155_46_46_19_2 : buildRInf 2 560 200 1 = rIL_projectionUG155_46_46_19_2 := by decide +kernel
private theorem projectionUG155_46_46_19_2_0 : pluckerChunk 155 46 46 19 201 2 23 cML_projectionUG155_46_46_19_2 rIL_projectionUG155_46_46_19_2 560 26 221 0 0 = (245294, 1185638) := by decide +kernel
private theorem projectionUG155_46_46_19_2_1 : pluckerChunk 155 46 46 19 201 2 23 cML_projectionUG155_46_46_19_2 rIL_projectionUG155_46_46_19_2 560 26 195 245294 1185638 = (1595526, 11673727) := by decide +kernel
private theorem projectionUG155_46_46_19_2_2 : pluckerChunk 155 46 46 19 201 2 23 cML_projectionUG155_46_46_19_2 rIL_projectionUG155_46_46_19_2 560 26 169 1595526 11673727 = (3242143, 44049915) := by decide +kernel
private theorem projectionUG155_46_46_19_2_3 : pluckerChunk 155 46 46 19 201 2 23 cML_projectionUG155_46_46_19_2 rIL_projectionUG155_46_46_19_2 560 26 143 3242143 44049915 = (4541596, 99962906) := by decide +kernel
private theorem projectionUG155_46_46_19_2_4 : pluckerChunk 155 46 46 19 201 2 23 cML_projectionUG155_46_46_19_2 rIL_projectionUG155_46_46_19_2 560 26 117 4541596 99962906 = (5462672, 163251092) := by decide +kernel
private theorem projectionUG155_46_46_19_2_5 : pluckerChunk 155 46 46 19 201 2 23 cML_projectionUG155_46_46_19_2 rIL_projectionUG155_46_46_19_2 560 26 91 5462672 163251092 = (6005193, 214244735) := by decide +kernel
private theorem projectionUG155_46_46_19_2_6 : pluckerChunk 155 46 46 19 201 2 23 cML_projectionUG155_46_46_19_2 rIL_projectionUG155_46_46_19_2 560 26 65 6005193 214244735 = (6192874, 236359166) := by decide +kernel
private theorem projectionUG155_46_46_19_2_7 : pluckerChunk 155 46 46 19 201 2 23 cML_projectionUG155_46_46_19_2 rIL_projectionUG155_46_46_19_2 560 26 39 6192874 236359166 = (6202373, 237682563) := by decide +kernel
private theorem projectionUG155_46_46_19_2_8 : pluckerChunk 155 46 46 19 201 2 23 cML_projectionUG155_46_46_19_2 rIL_projectionUG155_46_46_19_2 560 26 13 6202373 237682563 = (6202373, 237682563) := by decide +kernel
private theorem projectionUG155_46_46_19_2_9 : pluckerChunk 155 46 46 19 201 2 23 cML_projectionUG155_46_46_19_2 rIL_projectionUG155_46_46_19_2 560 13 0 6202373 237682563 = (6202373, 237682563) := by decide +kernel
theorem projectionUG155_46_46_19_2 : pluckerUGFast 155 46 46 19 201 2 = (6202373, 237682563) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG155_46_46_19_2 root_projectionUG155_46_46_19_2 cm_projectionUG155_46_46_19_2 rl_projectionUG155_46_46_19_2
  rw [show 46 + 201 = 26 + 221 by decide, pluckerChunk_add, Nat.zero_add, projectionUG155_46_46_19_2_0]
  rw [show 221 = 26 + 195 by decide, pluckerChunk_add, Nat.zero_add, projectionUG155_46_46_19_2_1]
  rw [show 195 = 26 + 169 by decide, pluckerChunk_add, Nat.zero_add, projectionUG155_46_46_19_2_2]
  rw [show 169 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, projectionUG155_46_46_19_2_3]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, projectionUG155_46_46_19_2_4]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, projectionUG155_46_46_19_2_5]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, projectionUG155_46_46_19_2_6]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, projectionUG155_46_46_19_2_7]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, projectionUG155_46_46_19_2_8]
  exact projectionUG155_46_46_19_2_9
private def cML_projectionUG155_46_46_19_15 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 389, 407, 424, 440, 455, 469, 482, 494, 505, 515, 524, 532, 539, 545, 550, 554, 557, 559]
private def rIL_projectionUG155_46_46_19_15 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510, 540]
private theorem cMF_projectionUG155_46_46_19_15 : cFastB 46 46 19 201 46 46 = 560 := by decide +kernel
private theorem root_projectionUG155_46_46_19_15 : Nat.sqrt 560 = 23 := by decide +kernel
private theorem cm_projectionUG155_46_46_19_15 : buildCMid 46 46 19 201 (nmin (155 + 1) 46) 0 = cML_projectionUG155_46_46_19_15 := by decide +kernel
private theorem rl_projectionUG155_46_46_19_15 : buildRInf 15 560 200 1 = rIL_projectionUG155_46_46_19_15 := by decide +kernel
private theorem projectionUG155_46_46_19_15_0 : pluckerChunk 155 46 46 19 201 15 23 cML_projectionUG155_46_46_19_15 rIL_projectionUG155_46_46_19_15 560 26 221 0 0 = (222817, 3974060) := by decide +kernel
private theorem projectionUG155_46_46_19_15_1 : pluckerChunk 155 46 46 19 201 15 23 cML_projectionUG155_46_46_19_15 rIL_projectionUG155_46_46_19_15 560 26 195 222817 3974060 = (1432074, 29558169) := by decide +kernel
private theorem projectionUG155_46_46_19_15_2 : pluckerChunk 155 46 46 19 201 15 23 cML_projectionUG155_46_46_19_15 rIL_projectionUG155_46_46_19_15 560 26 169 1432074 29558169 = (2798321, 82603131) := by decide +kernel
private theorem projectionUG155_46_46_19_15_3 : pluckerChunk 155 46 46 19 201 15 23 cML_projectionUG155_46_46_19_15 rIL_projectionUG155_46_46_19_15 560 26 143 2798321 82603131 = (3786191, 146495661) := by decide +kernel
private theorem projectionUG155_46_46_19_15_4 : pluckerChunk 155 46 46 19 201 15 23 cML_projectionUG155_46_46_19_15 rIL_projectionUG155_46_46_19_15 560 26 117 3786191 146495661 = (4395501, 201566391) := by decide +kernel
private theorem projectionUG155_46_46_19_15_5 : pluckerChunk 155 46 46 19 201 15 23 cML_projectionUG155_46_46_19_15 rIL_projectionUG155_46_46_19_15 560 26 91 4395501 201566391 = (4630347, 228626752) := by decide +kernel
private theorem projectionUG155_46_46_19_15_6 : pluckerChunk 155 46 46 19 201 15 23 cML_projectionUG155_46_46_19_15 rIL_projectionUG155_46_46_19_15 560 26 65 4630347 228626752 = (4642506, 230305873) := by decide +kernel
private theorem projectionUG155_46_46_19_15_7 : pluckerChunk 155 46 46 19 201 15 23 cML_projectionUG155_46_46_19_15 rIL_projectionUG155_46_46_19_15 560 26 39 4642506 230305873 = (4642506, 230305873) := by decide +kernel
private theorem projectionUG155_46_46_19_15_8 : pluckerChunk 155 46 46 19 201 15 23 cML_projectionUG155_46_46_19_15 rIL_projectionUG155_46_46_19_15 560 26 13 4642506 230305873 = (4642506, 230305873) := by decide +kernel
private theorem projectionUG155_46_46_19_15_9 : pluckerChunk 155 46 46 19 201 15 23 cML_projectionUG155_46_46_19_15 rIL_projectionUG155_46_46_19_15 560 13 0 4642506 230305873 = (4642506, 230305873) := by decide +kernel
theorem projectionUG155_46_46_19_15 : pluckerUGFast 155 46 46 19 201 15 = (4642506, 230305873) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG155_46_46_19_15 root_projectionUG155_46_46_19_15 cm_projectionUG155_46_46_19_15 rl_projectionUG155_46_46_19_15
  rw [show 46 + 201 = 26 + 221 by decide, pluckerChunk_add, Nat.zero_add, projectionUG155_46_46_19_15_0]
  rw [show 221 = 26 + 195 by decide, pluckerChunk_add, Nat.zero_add, projectionUG155_46_46_19_15_1]
  rw [show 195 = 26 + 169 by decide, pluckerChunk_add, Nat.zero_add, projectionUG155_46_46_19_15_2]
  rw [show 169 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, projectionUG155_46_46_19_15_3]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, projectionUG155_46_46_19_15_4]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, projectionUG155_46_46_19_15_5]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, projectionUG155_46_46_19_15_6]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, projectionUG155_46_46_19_15_7]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, projectionUG155_46_46_19_15_8]
  exact projectionUG155_46_46_19_15_9
private def cML_projectionUG155_46_46_19_31 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 389, 407, 424, 440, 455, 469, 482, 494, 505, 515, 524, 532, 539, 545, 550, 554, 557, 559]
private def rIL_projectionUG155_46_46_19_31 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547]
private theorem cMF_projectionUG155_46_46_19_31 : cFastB 46 46 19 201 46 46 = 560 := by decide +kernel
private theorem root_projectionUG155_46_46_19_31 : Nat.sqrt 560 = 23 := by decide +kernel
private theorem cm_projectionUG155_46_46_19_31 : buildCMid 46 46 19 201 (nmin (155 + 1) 46) 0 = cML_projectionUG155_46_46_19_31 := by decide +kernel
private theorem rl_projectionUG155_46_46_19_31 : buildRInf 31 560 200 1 = rIL_projectionUG155_46_46_19_31 := by decide +kernel
private theorem projectionUG155_46_46_19_31_0 : pluckerChunk 155 46 46 19 201 31 23 cML_projectionUG155_46_46_19_31 rIL_projectionUG155_46_46_19_31 560 26 221 0 0 = (195153, 6603708) := by decide +kernel
private theorem projectionUG155_46_46_19_31_1 : pluckerChunk 155 46 46 19 201 31 23 cML_projectionUG155_46_46_19_31 rIL_projectionUG155_46_46_19_31 560 26 195 195153 6603708 = (1235164, 45350599) := by decide +kernel
private theorem projectionUG155_46_46_19_31_2 : pluckerChunk 155 46 46 19 201 31 23 cML_projectionUG155_46_46_19_31 rIL_projectionUG155_46_46_19_31 560 26 169 1235164 45350599 = (2359378, 107661029) := by decide +kernel
private theorem projectionUG155_46_46_19_31_3 : pluckerChunk 155 46 46 19 201 31 23 cML_projectionUG155_46_46_19_31 rIL_projectionUG155_46_46_19_31 560 26 143 2359378 107661029 = (3105032, 168239547) := by decide +kernel
private theorem projectionUG155_46_46_19_31_4 : pluckerChunk 155 46 46 19 201 31 23 cML_projectionUG155_46_46_19_31 rIL_projectionUG155_46_46_19_31 560 26 117 3105032 168239547 = (3472207, 207408832) := by decide +kernel
private theorem projectionUG155_46_46_19_31_5 : pluckerChunk 155 46 46 19 201 31 23 cML_projectionUG155_46_46_19_31 rIL_projectionUG155_46_46_19_31 560 26 91 3472207 207408832 = (3525480, 214321868) := by decide +kernel
private theorem projectionUG155_46_46_19_31_6 : pluckerChunk 155 46 46 19 201 31 23 cML_projectionUG155_46_46_19_31 rIL_projectionUG155_46_46_19_31 560 26 65 3525480 214321868 = (3525480, 214321868) := by decide +kernel
private theorem projectionUG155_46_46_19_31_7 : pluckerChunk 155 46 46 19 201 31 23 cML_projectionUG155_46_46_19_31 rIL_projectionUG155_46_46_19_31 560 26 39 3525480 214321868 = (3525480, 214321868) := by decide +kernel
private theorem projectionUG155_46_46_19_31_8 : pluckerChunk 155 46 46 19 201 31 23 cML_projectionUG155_46_46_19_31 rIL_projectionUG155_46_46_19_31 560 26 13 3525480 214321868 = (3525480, 214321868) := by decide +kernel
private theorem projectionUG155_46_46_19_31_9 : pluckerChunk 155 46 46 19 201 31 23 cML_projectionUG155_46_46_19_31 rIL_projectionUG155_46_46_19_31 560 13 0 3525480 214321868 = (3525480, 214321868) := by decide +kernel
theorem projectionUG155_46_46_19_31 : pluckerUGFast 155 46 46 19 201 31 = (3525480, 214321868) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG155_46_46_19_31 root_projectionUG155_46_46_19_31 cm_projectionUG155_46_46_19_31 rl_projectionUG155_46_46_19_31
  rw [show 46 + 201 = 26 + 221 by decide, pluckerChunk_add, Nat.zero_add, projectionUG155_46_46_19_31_0]
  rw [show 221 = 26 + 195 by decide, pluckerChunk_add, Nat.zero_add, projectionUG155_46_46_19_31_1]
  rw [show 195 = 26 + 169 by decide, pluckerChunk_add, Nat.zero_add, projectionUG155_46_46_19_31_2]
  rw [show 169 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, projectionUG155_46_46_19_31_3]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, projectionUG155_46_46_19_31_4]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, projectionUG155_46_46_19_31_5]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, projectionUG155_46_46_19_31_6]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, projectionUG155_46_46_19_31_7]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, projectionUG155_46_46_19_31_8]
  exact projectionUG155_46_46_19_31_9
private def cML_projectionUG155_46_46_19_32 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 389, 407, 424, 440, 455, 469, 482, 494, 505, 515, 524, 532, 539, 545, 550, 554, 557, 559]
private def rIL_projectionUG155_46_46_19_32 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547]
private theorem cMF_projectionUG155_46_46_19_32 : cFastB 46 46 19 201 46 46 = 560 := by decide +kernel
private theorem root_projectionUG155_46_46_19_32 : Nat.sqrt 560 = 23 := by decide +kernel
private theorem cm_projectionUG155_46_46_19_32 : buildCMid 46 46 19 201 (nmin (155 + 1) 46) 0 = cML_projectionUG155_46_46_19_32 := by decide +kernel
private theorem rl_projectionUG155_46_46_19_32 : buildRInf 32 560 200 1 = rIL_projectionUG155_46_46_19_32 := by decide +kernel
private theorem projectionUG155_46_46_19_32_0 : pluckerChunk 155 46 46 19 201 32 23 cML_projectionUG155_46_46_19_32 rIL_projectionUG155_46_46_19_32 560 26 221 0 0 = (193424, 6738668) := by decide +kernel
private theorem projectionUG155_46_46_19_32_1 : pluckerChunk 155 46 46 19 201 32 23 cML_projectionUG155_46_46_19_32 rIL_projectionUG155_46_46_19_32 560 26 195 193424 6738668 = (1222914, 46124267) := by decide +kernel
private theorem projectionUG155_46_46_19_32_2 : pluckerChunk 155 46 46 19 201 32 23 cML_projectionUG155_46_46_19_32 rIL_projectionUG155_46_46_19_32 560 26 169 1222914 46124267 = (2332568, 108732085) := by decide +kernel
private theorem projectionUG155_46_46_19_32_3 : pluckerChunk 155 46 46 19 201 32 23 cML_projectionUG155_46_46_19_32 rIL_projectionUG155_46_46_19_32 560 26 143 2332568 108732085 = (3063662, 168850871) := by decide +kernel
private theorem projectionUG155_46_46_19_32_4 : pluckerChunk 155 46 46 19 201 32 23 cML_projectionUG155_46_46_19_32 rIL_projectionUG155_46_46_19_32 560 26 117 3063662 168850871 = (3416346, 206810802) := by decide +kernel
private theorem projectionUG155_46_46_19_32_5 : pluckerChunk 155 46 46 19 201 32 23 cML_projectionUG155_46_46_19_32 rIL_projectionUG155_46_46_19_32 560 26 91 3416346 206810802 = (3462991, 212904956) := by decide +kernel
private theorem projectionUG155_46_46_19_32_6 : pluckerChunk 155 46 46 19 201 32 23 cML_projectionUG155_46_46_19_32 rIL_projectionUG155_46_46_19_32 560 26 65 3462991 212904956 = (3462991, 212904956) := by decide +kernel
private theorem projectionUG155_46_46_19_32_7 : pluckerChunk 155 46 46 19 201 32 23 cML_projectionUG155_46_46_19_32 rIL_projectionUG155_46_46_19_32 560 26 39 3462991 212904956 = (3462991, 212904956) := by decide +kernel
private theorem projectionUG155_46_46_19_32_8 : pluckerChunk 155 46 46 19 201 32 23 cML_projectionUG155_46_46_19_32 rIL_projectionUG155_46_46_19_32 560 26 13 3462991 212904956 = (3462991, 212904956) := by decide +kernel
private theorem projectionUG155_46_46_19_32_9 : pluckerChunk 155 46 46 19 201 32 23 cML_projectionUG155_46_46_19_32 rIL_projectionUG155_46_46_19_32 560 13 0 3462991 212904956 = (3462991, 212904956) := by decide +kernel
theorem projectionUG155_46_46_19_32 : pluckerUGFast 155 46 46 19 201 32 = (3462991, 212904956) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG155_46_46_19_32 root_projectionUG155_46_46_19_32 cm_projectionUG155_46_46_19_32 rl_projectionUG155_46_46_19_32
  rw [show 46 + 201 = 26 + 221 by decide, pluckerChunk_add, Nat.zero_add, projectionUG155_46_46_19_32_0]
  rw [show 221 = 26 + 195 by decide, pluckerChunk_add, Nat.zero_add, projectionUG155_46_46_19_32_1]
  rw [show 195 = 26 + 169 by decide, pluckerChunk_add, Nat.zero_add, projectionUG155_46_46_19_32_2]
  rw [show 169 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, projectionUG155_46_46_19_32_3]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, projectionUG155_46_46_19_32_4]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, projectionUG155_46_46_19_32_5]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, projectionUG155_46_46_19_32_6]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, projectionUG155_46_46_19_32_7]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, projectionUG155_46_46_19_32_8]
  exact projectionUG155_46_46_19_32_9
theorem projectionStats156_47_47_18 : triStatsFast 156 47 47 18 = (76095, 6799625, 2261095) := by decide +kernel

private theorem projectionRank114_156_47_47_18_0 : triRankChunk 114 47 47 18 70 87 0 = 355488 := by decide +kernel
private theorem projectionRank114_156_47_47_18_1 : triRankChunk 114 47 47 18 70 17 355488 = 2434031 := by decide +kernel
private theorem projectionRank114_156_47_47_18_2 : triRankChunk 114 47 47 18 17 0 2434031 = 2532869 := by decide +kernel
theorem projectionRank114_156_47_47_18 : triRankFastB 114 156 47 47 18 = 2532869 := by
  apply triRankFastB_of_chunk
  rw [show 156 + 1 = 70 + 87 by decide, triRankChunk_add, Nat.zero_add, projectionRank114_156_47_47_18_0]
  rw [show 87 = 70 + 17 by decide, triRankChunk_add, Nat.zero_add, projectionRank114_156_47_47_18_1]
  exact projectionRank114_156_47_47_18_2
private def cML_projectionUG156_47_47_18_13 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 323, 342, 361, 380, 399, 417, 434, 450, 465, 479, 492, 504, 515, 525, 534, 542, 549, 555, 560, 564, 567, 569]
private def rIL_projectionUG156_47_47_18_13 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352, 377, 403, 429, 456, 483, 511, 539, 568]
private theorem cMF_projectionUG156_47_47_18_13 : cFastB 47 47 18 203 47 47 = 570 := by decide +kernel
private theorem root_projectionUG156_47_47_18_13 : Nat.sqrt 570 = 23 := by decide +kernel
private theorem cm_projectionUG156_47_47_18_13 : buildCMid 47 47 18 203 (nmin (156 + 1) 47) 0 = cML_projectionUG156_47_47_18_13 := by decide +kernel
private theorem rl_projectionUG156_47_47_18_13 : buildRInf 13 570 200 1 = rIL_projectionUG156_47_47_18_13 := by decide +kernel
private theorem projectionUG156_47_47_18_13_0 : pluckerChunk 156 47 47 18 203 13 23 cML_projectionUG156_47_47_18_13 rIL_projectionUG156_47_47_18_13 570 26 224 0 0 = (228004, 3610452) := by decide +kernel
private theorem projectionUG156_47_47_18_13_1 : pluckerChunk 156 47 47 18 203 13 23 cML_projectionUG156_47_47_18_13 rIL_projectionUG156_47_47_18_13 570 26 198 228004 3610452 = (1469183, 27258415) := by decide +kernel
private theorem projectionUG156_47_47_18_13_2 : pluckerChunk 156 47 47 18 203 13 23 cML_projectionUG156_47_47_18_13 rIL_projectionUG156_47_47_18_13 570 26 172 1469183 27258415 = (2913038, 78892613) := by decide +kernel
private theorem projectionUG156_47_47_18_13_3 : pluckerChunk 156 47 47 18 203 13 23 cML_projectionUG156_47_47_18_13 rIL_projectionUG156_47_47_18_13 570 26 146 2913038 78892613 = (3972486, 144113626) := by decide +kernel
private theorem projectionUG156_47_47_18_13_4 : pluckerChunk 156 47 47 18 203 13 23 cML_projectionUG156_47_47_18_13 rIL_projectionUG156_47_47_18_13 570 26 120 3972486 144113626 = (4646614, 202967395) := by decide +kernel
private theorem projectionUG156_47_47_18_13_5 : pluckerChunk 156 47 47 18 203 13 23 cML_projectionUG156_47_47_18_13 rIL_projectionUG156_47_47_18_13 570 26 94 4646614 202967395 = (4937207, 235627910) := by decide +kernel
private theorem projectionUG156_47_47_18_13_6 : pluckerChunk 156 47 47 18 203 13 23 cML_projectionUG156_47_47_18_13 rIL_projectionUG156_47_47_18_13 570 26 68 4937207 235627910 = (4963490, 239181692) := by decide +kernel
private theorem projectionUG156_47_47_18_13_7 : pluckerChunk 156 47 47 18 203 13 23 cML_projectionUG156_47_47_18_13 rIL_projectionUG156_47_47_18_13 570 26 42 4963490 239181692 = (4963490, 239181692) := by decide +kernel
private theorem projectionUG156_47_47_18_13_8 : pluckerChunk 156 47 47 18 203 13 23 cML_projectionUG156_47_47_18_13 rIL_projectionUG156_47_47_18_13 570 26 16 4963490 239181692 = (4963490, 239181692) := by decide +kernel
private theorem projectionUG156_47_47_18_13_9 : pluckerChunk 156 47 47 18 203 13 23 cML_projectionUG156_47_47_18_13 rIL_projectionUG156_47_47_18_13 570 16 0 4963490 239181692 = (4963490, 239181692) := by decide +kernel
theorem projectionUG156_47_47_18_13 : pluckerUGFast 156 47 47 18 203 13 = (4963490, 239181692) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG156_47_47_18_13 root_projectionUG156_47_47_18_13 cm_projectionUG156_47_47_18_13 rl_projectionUG156_47_47_18_13
  rw [show 47 + 203 = 26 + 224 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_18_13_0]
  rw [show 224 = 26 + 198 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_18_13_1]
  rw [show 198 = 26 + 172 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_18_13_2]
  rw [show 172 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_18_13_3]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_18_13_4]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_18_13_5]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_18_13_6]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_18_13_7]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_18_13_8]
  exact projectionUG156_47_47_18_13_9
private def cML_projectionUG156_47_47_18_16 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 323, 342, 361, 380, 399, 417, 434, 450, 465, 479, 492, 504, 515, 525, 534, 542, 549, 555, 560, 564, 567, 569]
private def rIL_projectionUG156_47_47_18_16 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553]
private theorem cMF_projectionUG156_47_47_18_16 : cFastB 47 47 18 203 47 47 = 570 := by decide +kernel
private theorem root_projectionUG156_47_47_18_16 : Nat.sqrt 570 = 23 := by decide +kernel
private theorem cm_projectionUG156_47_47_18_16 : buildCMid 47 47 18 203 (nmin (156 + 1) 47) 0 = cML_projectionUG156_47_47_18_16 := by decide +kernel
private theorem rl_projectionUG156_47_47_18_16 : buildRInf 16 570 200 1 = rIL_projectionUG156_47_47_18_16 := by decide +kernel
private theorem projectionUG156_47_47_18_16_0 : pluckerChunk 156 47 47 18 203 16 23 cML_projectionUG156_47_47_18_16 rIL_projectionUG156_47_47_18_16 570 26 224 0 0 = (222817, 4196877) := by decide +kernel
private theorem projectionUG156_47_47_18_16_1 : pluckerChunk 156 47 47 18 203 16 23 cML_projectionUG156_47_47_18_16 rIL_projectionUG156_47_47_18_16 570 26 198 222817 4196877 = (1432031, 30909333) := by decide +kernel
private theorem projectionUG156_47_47_18_16_2 : pluckerChunk 156 47 47 18 203 16 23 cML_projectionUG156_47_47_18_16 rIL_projectionUG156_47_47_18_16 570 26 172 1432031 30909333 = (2823082, 85629357) := by decide +kernel
private theorem projectionUG156_47_47_18_16_3 : pluckerChunk 156 47 47 18 203 16 23 cML_projectionUG156_47_47_18_16 rIL_projectionUG156_47_47_18_16 570 26 146 2823082 85629357 = (3828996, 151219440) := by decide +kernel
private theorem projectionUG156_47_47_18_16_4 : pluckerChunk 156 47 47 18 203 16 23 cML_projectionUG156_47_47_18_16 rIL_projectionUG156_47_47_18_16 570 26 120 3828996 151219440 = (4449590, 207658511) := by decide +kernel
private theorem projectionUG156_47_47_18_16_5 : pluckerChunk 156 47 47 18 203 16 23 cML_projectionUG156_47_47_18_16 rIL_projectionUG156_47_47_18_16 570 26 94 4449590 207658511 = (4688960, 235402894) := by decide +kernel
private theorem projectionUG156_47_47_18_16_6 : pluckerChunk 156 47 47 18 203 16 23 cML_projectionUG156_47_47_18_16 rIL_projectionUG156_47_47_18_16 570 26 68 4688960 235402894 = (4701210, 237106142) := by decide +kernel
private theorem projectionUG156_47_47_18_16_7 : pluckerChunk 156 47 47 18 203 16 23 cML_projectionUG156_47_47_18_16 rIL_projectionUG156_47_47_18_16 570 26 42 4701210 237106142 = (4701210, 237106142) := by decide +kernel
private theorem projectionUG156_47_47_18_16_8 : pluckerChunk 156 47 47 18 203 16 23 cML_projectionUG156_47_47_18_16 rIL_projectionUG156_47_47_18_16 570 26 16 4701210 237106142 = (4701210, 237106142) := by decide +kernel
private theorem projectionUG156_47_47_18_16_9 : pluckerChunk 156 47 47 18 203 16 23 cML_projectionUG156_47_47_18_16 rIL_projectionUG156_47_47_18_16 570 16 0 4701210 237106142 = (4701210, 237106142) := by decide +kernel
theorem projectionUG156_47_47_18_16 : pluckerUGFast 156 47 47 18 203 16 = (4701210, 237106142) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG156_47_47_18_16 root_projectionUG156_47_47_18_16 cm_projectionUG156_47_47_18_16 rl_projectionUG156_47_47_18_16
  rw [show 47 + 203 = 26 + 224 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_18_16_0]
  rw [show 224 = 26 + 198 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_18_16_1]
  rw [show 198 = 26 + 172 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_18_16_2]
  rw [show 172 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_18_16_3]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_18_16_4]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_18_16_5]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_18_16_6]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_18_16_7]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_18_16_8]
  exact projectionUG156_47_47_18_16_9
private def cML_projectionUG156_47_47_18_18 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 323, 342, 361, 380, 399, 417, 434, 450, 465, 479, 492, 504, 515, 525, 534, 542, 549, 555, 560, 564, 567, 569]
private def rIL_projectionUG156_47_47_18_18 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511, 543]
private theorem cMF_projectionUG156_47_47_18_18 : cFastB 47 47 18 203 47 47 = 570 := by decide +kernel
private theorem root_projectionUG156_47_47_18_18 : Nat.sqrt 570 = 23 := by decide +kernel
private theorem cm_projectionUG156_47_47_18_18 : buildCMid 47 47 18 203 (nmin (156 + 1) 47) 0 = cML_projectionUG156_47_47_18_18 := by decide +kernel
private theorem rl_projectionUG156_47_47_18_18 : buildRInf 18 570 200 1 = rIL_projectionUG156_47_47_18_18 := by decide +kernel
private theorem projectionUG156_47_47_18_18_0 : pluckerChunk 156 47 47 18 203 18 23 cML_projectionUG156_47_47_18_18 rIL_projectionUG156_47_47_18_18 570 26 224 0 0 = (219359, 4570537) := by decide +kernel
private theorem projectionUG156_47_47_18_18_1 : pluckerChunk 156 47 47 18 203 18 23 cML_projectionUG156_47_47_18_18 rIL_projectionUG156_47_47_18_18 570 26 198 219359 4570537 = (1407331, 33212667) := by decide +kernel
private theorem projectionUG156_47_47_18_18_2 : pluckerChunk 156 47 47 18 203 18 23 cML_projectionUG156_47_47_18_18 rIL_projectionUG156_47_47_18_18 570 26 172 1407331 33212667 = (2765306, 89670505) := by decide +kernel
private theorem projectionUG156_47_47_18_18_3 : pluckerChunk 156 47 47 18 203 18 23 cML_projectionUG156_47_47_18_18 rIL_projectionUG156_47_47_18_18 570 26 146 2765306 89670505 = (3737992, 155283572) := by decide +kernel
private theorem projectionUG156_47_47_18_18_4 : pluckerChunk 156 47 47 18 203 18 23 cML_projectionUG156_47_47_18_18 rIL_projectionUG156_47_47_18_18 570 26 120 3737992 155283572 = (4325358, 210017771) := by decide +kernel
private theorem projectionUG156_47_47_18_18_5 : pluckerChunk 156 47 47 18 203 18 23 cML_projectionUG156_47_47_18_18 rIL_projectionUG156_47_47_18_18 570 26 94 4325358 210017771 = (4533965, 234639367) := by decide +kernel
private theorem projectionUG156_47_47_18_18_6 : pluckerChunk 156 47 47 18 203 18 23 cML_projectionUG156_47_47_18_18 rIL_projectionUG156_47_47_18_18 570 26 68 4533965 234639367 = (4540600, 235578891) := by decide +kernel
private theorem projectionUG156_47_47_18_18_7 : pluckerChunk 156 47 47 18 203 18 23 cML_projectionUG156_47_47_18_18 rIL_projectionUG156_47_47_18_18 570 26 42 4540600 235578891 = (4540600, 235578891) := by decide +kernel
private theorem projectionUG156_47_47_18_18_8 : pluckerChunk 156 47 47 18 203 18 23 cML_projectionUG156_47_47_18_18 rIL_projectionUG156_47_47_18_18 570 26 16 4540600 235578891 = (4540600, 235578891) := by decide +kernel
private theorem projectionUG156_47_47_18_18_9 : pluckerChunk 156 47 47 18 203 18 23 cML_projectionUG156_47_47_18_18 rIL_projectionUG156_47_47_18_18 570 16 0 4540600 235578891 = (4540600, 235578891) := by decide +kernel
theorem projectionUG156_47_47_18_18 : pluckerUGFast 156 47 47 18 203 18 = (4540600, 235578891) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG156_47_47_18_18 root_projectionUG156_47_47_18_18 cm_projectionUG156_47_47_18_18 rl_projectionUG156_47_47_18_18
  rw [show 47 + 203 = 26 + 224 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_18_18_0]
  rw [show 224 = 26 + 198 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_18_18_1]
  rw [show 198 = 26 + 172 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_18_18_2]
  rw [show 172 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_18_18_3]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_18_18_4]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_18_18_5]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_18_18_6]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_18_18_7]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_18_18_8]
  exact projectionUG156_47_47_18_18_9
theorem projectionStats156_47_47_20 : triStatsFast 156 47 47 20 = (78498, 7015232, 2364166) := by decide +kernel

private theorem projectionRank114_156_47_47_20_0 : triRankChunk 114 47 47 20 70 87 0 = 366121 := by decide +kernel
private theorem projectionRank114_156_47_47_20_1 : triRankChunk 114 47 47 20 70 17 366121 = 2512449 := by decide +kernel
private theorem projectionRank114_156_47_47_20_2 : triRankChunk 114 47 47 20 17 0 2512449 = 2611287 := by decide +kernel
theorem projectionRank114_156_47_47_20 : triRankFastB 114 156 47 47 20 = 2611287 := by
  apply triRankFastB_of_chunk
  rw [show 156 + 1 = 70 + 87 by decide, triRankChunk_add, Nat.zero_add, projectionRank114_156_47_47_20_0]
  rw [show 87 = 70 + 17 by decide, triRankChunk_add, Nat.zero_add, projectionRank114_156_47_47_20_1]
  exact projectionRank114_156_47_47_20_2
private def cML_projectionUG156_47_47_20_2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 378, 398, 417, 435, 452, 468, 483, 497, 510, 522, 533, 543, 552, 560, 567, 573, 578, 582, 585, 587]
private def rIL_projectionUG156_47_47_20_2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567]
private theorem cMF_projectionUG156_47_47_20_2 : cFastB 47 47 20 203 47 47 = 588 := by decide +kernel
private theorem root_projectionUG156_47_47_20_2 : Nat.sqrt 588 = 24 := by decide +kernel
private theorem cm_projectionUG156_47_47_20_2 : buildCMid 47 47 20 203 (nmin (156 + 1) 47) 0 = cML_projectionUG156_47_47_20_2 := by decide +kernel
private theorem rl_projectionUG156_47_47_20_2 : buildRInf 2 588 200 1 = rIL_projectionUG156_47_47_20_2 := by decide +kernel
private theorem projectionUG156_47_47_20_2_0 : pluckerChunk 156 47 47 20 203 2 24 cML_projectionUG156_47_47_20_2 rIL_projectionUG156_47_47_20_2 588 26 224 0 0 = (247023, 1193961) := by decide +kernel
private theorem projectionUG156_47_47_20_2_1 : pluckerChunk 156 47 47 20 203 2 24 cML_projectionUG156_47_47_20_2 rIL_projectionUG156_47_47_20_2 588 26 198 247023 1193961 = (1628846, 11769507) := by decide +kernel
private theorem projectionUG156_47_47_20_2_2 : pluckerChunk 156 47 47 20 203 2 24 cML_projectionUG156_47_47_20_2 rIL_projectionUG156_47_47_20_2 588 26 172 1628846 11769507 = (3378619, 44720976) := by decide +kernel
private theorem projectionUG156_47_47_20_2_3 : pluckerChunk 156 47 47 20 203 2 24 cML_projectionUG156_47_47_20_2 rIL_projectionUG156_47_47_20_2 588 26 146 3378619 44720976 = (4769766, 102850460) := by decide +kernel
private theorem projectionUG156_47_47_20_2_4 : pluckerChunk 156 47 47 20 203 2 24 cML_projectionUG156_47_47_20_2 rIL_projectionUG156_47_47_20_2 588 26 120 4769766 102850460 = (5763824, 169907944) := by decide +kernel
private theorem projectionUG156_47_47_20_2_5 : pluckerChunk 156 47 47 20 203 2 24 cML_projectionUG156_47_47_20_2 rIL_projectionUG156_47_47_20_2 588 26 94 5763824 169907944 = (6360395, 225257215) := by decide +kernel
private theorem projectionUG156_47_47_20_2_6 : pluckerChunk 156 47 47 20 203 2 24 cML_projectionUG156_47_47_20_2 rIL_projectionUG156_47_47_20_2 588 26 68 6360395 225257215 = (6580342, 250937954) := by decide +kernel
private theorem projectionUG156_47_47_20_2_7 : pluckerChunk 156 47 47 20 203 2 24 cML_projectionUG156_47_47_20_2 rIL_projectionUG156_47_47_20_2 588 26 42 6580342 250937954 = (6595266, 253001338) := by decide +kernel
private theorem projectionUG156_47_47_20_2_8 : pluckerChunk 156 47 47 20 203 2 24 cML_projectionUG156_47_47_20_2 rIL_projectionUG156_47_47_20_2 588 26 16 6595266 253001338 = (6595266, 253001338) := by decide +kernel
private theorem projectionUG156_47_47_20_2_9 : pluckerChunk 156 47 47 20 203 2 24 cML_projectionUG156_47_47_20_2 rIL_projectionUG156_47_47_20_2 588 16 0 6595266 253001338 = (6595266, 253001338) := by decide +kernel
theorem projectionUG156_47_47_20_2 : pluckerUGFast 156 47 47 20 203 2 = (6595266, 253001338) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG156_47_47_20_2 root_projectionUG156_47_47_20_2 cm_projectionUG156_47_47_20_2 rl_projectionUG156_47_47_20_2
  rw [show 47 + 203 = 26 + 224 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_20_2_0]
  rw [show 224 = 26 + 198 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_20_2_1]
  rw [show 198 = 26 + 172 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_20_2_2]
  rw [show 172 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_20_2_3]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_20_2_4]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_20_2_5]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_20_2_6]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_20_2_7]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_20_2_8]
  exact projectionUG156_47_47_20_2_9
private def cML_projectionUG156_47_47_20_7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 378, 398, 417, 435, 452, 468, 483, 497, 510, 522, 533, 543, 552, 560, 567, 573, 578, 582, 585, 587]
private def rIL_projectionUG156_47_47_20_7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566]
private theorem cMF_projectionUG156_47_47_20_7 : cFastB 47 47 20 203 47 47 = 588 := by decide +kernel
private theorem root_projectionUG156_47_47_20_7 : Nat.sqrt 588 = 24 := by decide +kernel
private theorem cm_projectionUG156_47_47_20_7 : buildCMid 47 47 20 203 (nmin (156 + 1) 47) 0 = cML_projectionUG156_47_47_20_7 := by decide +kernel
private theorem rl_projectionUG156_47_47_20_7 : buildRInf 7 588 200 1 = rIL_projectionUG156_47_47_20_7 := by decide +kernel
private theorem projectionUG156_47_47_20_7_0 : pluckerChunk 156 47 47 20 203 7 24 cML_projectionUG156_47_47_20_7 rIL_projectionUG156_47_47_20_7 588 26 224 0 0 = (238378, 2344236) := by decide +kernel
private theorem projectionUG156_47_47_20_7_1 : pluckerChunk 156 47 47 20 203 7 24 cML_projectionUG156_47_47_20_7 rIL_projectionUG156_47_47_20_7 588 26 198 238378 2344236 = (1565221, 19320358) := by decide +kernel
private theorem projectionUG156_47_47_20_7_2 : pluckerChunk 156 47 47 20 203 7 24 cML_projectionUG156_47_47_20_7 rIL_projectionUG156_47_47_20_7 588 26 172 1565221 19320358 = (3186886, 63267657) := by decide +kernel
private theorem projectionUG156_47_47_20_7_3 : pluckerChunk 156 47 47 20 203 7 24 cML_projectionUG156_47_47_20_7 rIL_projectionUG156_47_47_20_7 588 26 146 3186886 63267657 = (4421028, 127643683) := by decide +kernel
private theorem projectionUG156_47_47_20_7_4 : pluckerChunk 156 47 47 20 203 7 24 cML_projectionUG156_47_47_20_7 rIL_projectionUG156_47_47_20_7 588 26 120 4421028 127643683 = (5257682, 192795757) := by decide +kernel
private theorem projectionUG156_47_47_20_7_5 : pluckerChunk 156 47 47 20 203 7 24 cML_projectionUG156_47_47_20_7 rIL_projectionUG156_47_47_20_7 588 26 94 5257682 192795757 = (5696998, 238071741) := by decide +kernel
private theorem projectionUG156_47_47_20_7_6 : pluckerChunk 156 47 47 20 203 7 24 cML_projectionUG156_47_47_20_7 rIL_projectionUG156_47_47_20_7 588 26 68 5696998 238071741 = (5795096, 250463890) := by decide +kernel
private theorem projectionUG156_47_47_20_7_7 : pluckerChunk 156 47 47 20 203 7 24 cML_projectionUG156_47_47_20_7 rIL_projectionUG156_47_47_20_7 588 26 42 5795096 250463890 = (5795328, 250498830) := by decide +kernel
private theorem projectionUG156_47_47_20_7_8 : pluckerChunk 156 47 47 20 203 7 24 cML_projectionUG156_47_47_20_7 rIL_projectionUG156_47_47_20_7 588 26 16 5795328 250498830 = (5795328, 250498830) := by decide +kernel
private theorem projectionUG156_47_47_20_7_9 : pluckerChunk 156 47 47 20 203 7 24 cML_projectionUG156_47_47_20_7 rIL_projectionUG156_47_47_20_7 588 16 0 5795328 250498830 = (5795328, 250498830) := by decide +kernel
theorem projectionUG156_47_47_20_7 : pluckerUGFast 156 47 47 20 203 7 = (5795328, 250498830) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG156_47_47_20_7 root_projectionUG156_47_47_20_7 cm_projectionUG156_47_47_20_7 rl_projectionUG156_47_47_20_7
  rw [show 47 + 203 = 26 + 224 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_20_7_0]
  rw [show 224 = 26 + 198 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_20_7_1]
  rw [show 198 = 26 + 172 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_20_7_2]
  rw [show 172 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_20_7_3]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_20_7_4]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_20_7_5]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_20_7_6]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_20_7_7]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_20_7_8]
  exact projectionUG156_47_47_20_7_9
private def cML_projectionUG156_47_47_20_15 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 378, 398, 417, 435, 452, 468, 483, 497, 510, 522, 533, 543, 552, 560, 567, 573, 578, 582, 585, 587]
private def rIL_projectionUG156_47_47_20_15 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510, 540, 570]
private theorem cMF_projectionUG156_47_47_20_15 : cFastB 47 47 20 203 47 47 = 588 := by decide +kernel
private theorem root_projectionUG156_47_47_20_15 : Nat.sqrt 588 = 24 := by decide +kernel
private theorem cm_projectionUG156_47_47_20_15 : buildCMid 47 47 20 203 (nmin (156 + 1) 47) 0 = cML_projectionUG156_47_47_20_15 := by decide +kernel
private theorem rl_projectionUG156_47_47_20_15 : buildRInf 15 588 200 1 = rIL_projectionUG156_47_47_20_15 := by decide +kernel
private theorem projectionUG156_47_47_20_15_0 : pluckerChunk 156 47 47 20 203 15 24 cML_projectionUG156_47_47_20_15 rIL_projectionUG156_47_47_20_15 588 26 224 0 0 = (224546, 4004860) := by decide +kernel
private theorem projectionUG156_47_47_20_15_1 : pluckerChunk 156 47 47 20 203 15 24 cML_projectionUG156_47_47_20_15 rIL_projectionUG156_47_47_20_15 588 26 198 224546 4004860 = (1464449, 29954079) := by decide +kernel
private theorem projectionUG156_47_47_20_15_2 : pluckerChunk 156 47 47 20 203 15 24 cML_projectionUG156_47_47_20_15 rIL_projectionUG156_47_47_20_15 588 26 172 1464449 29954079 = (2922312, 85076745) := by decide +kernel
private theorem projectionUG156_47_47_20_15_3 : pluckerChunk 156 47 47 20 203 15 24 cML_projectionUG156_47_47_20_15 rIL_projectionUG156_47_47_20_15 588 26 146 2922312 85076745 = (3983086, 152594741) := by decide +kernel
private theorem projectionUG156_47_47_20_15_4 : pluckerChunk 156 47 47 20 203 15 24 cML_projectionUG156_47_47_20_15 rIL_projectionUG156_47_47_20_15 588 26 120 3983086 152594741 = (4646372, 211873649) := by decide +kernel
private theorem projectionUG156_47_47_20_15_5 : pluckerChunk 156 47 47 20 203 15 24 cML_projectionUG156_47_47_20_15 rIL_projectionUG156_47_47_20_15 588 26 94 4646372 211873649 = (4915334, 242624431) := by decide +kernel
private theorem projectionUG156_47_47_20_15_6 : pluckerChunk 156 47 47 20 203 15 24 cML_projectionUG156_47_47_20_15 rIL_projectionUG156_47_47_20_15 588 26 68 4915334 242624431 = (4933510, 245117465) := by decide +kernel
private theorem projectionUG156_47_47_20_15_7 : pluckerChunk 156 47 47 20 203 15 24 cML_projectionUG156_47_47_20_15 rIL_projectionUG156_47_47_20_15 588 26 42 4933510 245117465 = (4933510, 245117465) := by decide +kernel
private theorem projectionUG156_47_47_20_15_8 : pluckerChunk 156 47 47 20 203 15 24 cML_projectionUG156_47_47_20_15 rIL_projectionUG156_47_47_20_15 588 26 16 4933510 245117465 = (4933510, 245117465) := by decide +kernel
private theorem projectionUG156_47_47_20_15_9 : pluckerChunk 156 47 47 20 203 15 24 cML_projectionUG156_47_47_20_15 rIL_projectionUG156_47_47_20_15 588 16 0 4933510 245117465 = (4933510, 245117465) := by decide +kernel
theorem projectionUG156_47_47_20_15 : pluckerUGFast 156 47 47 20 203 15 = (4933510, 245117465) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG156_47_47_20_15 root_projectionUG156_47_47_20_15 cm_projectionUG156_47_47_20_15 rl_projectionUG156_47_47_20_15
  rw [show 47 + 203 = 26 + 224 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_20_15_0]
  rw [show 224 = 26 + 198 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_20_15_1]
  rw [show 198 = 26 + 172 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_20_15_2]
  rw [show 172 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_20_15_3]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_20_15_4]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_20_15_5]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_20_15_6]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_20_15_7]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_20_15_8]
  exact projectionUG156_47_47_20_15_9
private def cML_projectionUG156_47_47_20_17 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 378, 398, 417, 435, 452, 468, 483, 497, 510, 522, 533, 543, 552, 560, 567, 573, 578, 582, 585, 587]
private def rIL_projectionUG156_47_47_20_17 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441, 471, 502, 533, 565]
private theorem cMF_projectionUG156_47_47_20_17 : cFastB 47 47 20 203 47 47 = 588 := by decide +kernel
private theorem root_projectionUG156_47_47_20_17 : Nat.sqrt 588 = 24 := by decide +kernel
private theorem cm_projectionUG156_47_47_20_17 : buildCMid 47 47 20 203 (nmin (156 + 1) 47) 0 = cML_projectionUG156_47_47_20_17 := by decide +kernel
private theorem rl_projectionUG156_47_47_20_17 : buildRInf 17 588 200 1 = rIL_projectionUG156_47_47_20_17 := by decide +kernel
private theorem projectionUG156_47_47_20_17_0 : pluckerChunk 156 47 47 20 203 17 24 cML_projectionUG156_47_47_20_17 rIL_projectionUG156_47_47_20_17 588 26 224 0 0 = (221088, 4385436) := by decide +kernel
private theorem projectionUG156_47_47_20_17_1 : pluckerChunk 156 47 47 20 203 17 24 cML_projectionUG156_47_47_20_17 rIL_projectionUG156_47_47_20_17 588 26 198 221088 4385436 = (1439380, 32346861) := by decide +kernel
private theorem projectionUG156_47_47_20_17_2 : pluckerChunk 156 47 47 20 203 17 24 cML_projectionUG156_47_47_20_17 rIL_projectionUG156_47_47_20_17 588 26 172 1439380 32346861 = (2862105, 89422814) := by decide +kernel
private theorem projectionUG156_47_47_20_17_3 : pluckerChunk 156 47 47 20 203 17 24 cML_projectionUG156_47_47_20_17 rIL_projectionUG156_47_47_20_17 588 26 146 2862105 89422814 = (3887441, 157077908) := by decide +kernel
private theorem projectionUG156_47_47_20_17_4 : pluckerChunk 156 47 47 20 203 17 24 cML_projectionUG156_47_47_20_17 rIL_projectionUG156_47_47_20_17 588 26 120 3887441 157077908 = (4515289, 214651138) := by decide +kernel
private theorem projectionUG156_47_47_20_17_5 : pluckerChunk 156 47 47 20 203 17 24 cML_projectionUG156_47_47_20_17 rIL_projectionUG156_47_47_20_17 588 26 94 4515289 214651138 = (4750869, 242109008) := by decide +kernel
private theorem projectionUG156_47_47_20_17_6 : pluckerChunk 156 47 47 20 203 17 24 cML_projectionUG156_47_47_20_17 rIL_projectionUG156_47_47_20_17 588 26 68 4750869 242109008 = (4761395, 243579507) := by decide +kernel
private theorem projectionUG156_47_47_20_17_7 : pluckerChunk 156 47 47 20 203 17 24 cML_projectionUG156_47_47_20_17 rIL_projectionUG156_47_47_20_17 588 26 42 4761395 243579507 = (4761395, 243579507) := by decide +kernel
private theorem projectionUG156_47_47_20_17_8 : pluckerChunk 156 47 47 20 203 17 24 cML_projectionUG156_47_47_20_17 rIL_projectionUG156_47_47_20_17 588 26 16 4761395 243579507 = (4761395, 243579507) := by decide +kernel
private theorem projectionUG156_47_47_20_17_9 : pluckerChunk 156 47 47 20 203 17 24 cML_projectionUG156_47_47_20_17 rIL_projectionUG156_47_47_20_17 588 16 0 4761395 243579507 = (4761395, 243579507) := by decide +kernel
theorem projectionUG156_47_47_20_17 : pluckerUGFast 156 47 47 20 203 17 = (4761395, 243579507) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG156_47_47_20_17 root_projectionUG156_47_47_20_17 cm_projectionUG156_47_47_20_17 rl_projectionUG156_47_47_20_17
  rw [show 47 + 203 = 26 + 224 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_20_17_0]
  rw [show 224 = 26 + 198 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_20_17_1]
  rw [show 198 = 26 + 172 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_20_17_2]
  rw [show 172 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_20_17_3]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_20_17_4]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_20_17_5]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_20_17_6]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_20_17_7]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_20_17_8]
  exact projectionUG156_47_47_20_17_9
private def cML_projectionUG156_47_47_20_22 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 378, 398, 417, 435, 452, 468, 483, 497, 510, 522, 533, 543, 552, 560, 567, 573, 578, 582, 585, 587]
private def rIL_projectionUG156_47_47_20_22 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 431, 466, 501, 537, 573]
private theorem cMF_projectionUG156_47_47_20_22 : cFastB 47 47 20 203 47 47 = 588 := by decide +kernel
private theorem root_projectionUG156_47_47_20_22 : Nat.sqrt 588 = 24 := by decide +kernel
private theorem cm_projectionUG156_47_47_20_22 : buildCMid 47 47 20 203 (nmin (156 + 1) 47) 0 = cML_projectionUG156_47_47_20_22 := by decide +kernel
private theorem rl_projectionUG156_47_47_20_22 : buildRInf 22 588 200 1 = rIL_projectionUG156_47_47_20_22 := by decide +kernel
private theorem projectionUG156_47_47_20_22_0 : pluckerChunk 156 47 47 20 203 22 24 cML_projectionUG156_47_47_20_22 rIL_projectionUG156_47_47_20_22 588 26 224 0 0 = (212443, 5276361) := by decide +kernel
private theorem projectionUG156_47_47_20_22_1 : pluckerChunk 156 47 47 20 203 22 24 cML_projectionUG156_47_47_20_22 rIL_projectionUG156_47_47_20_22 588 26 198 212443 5276361 = (1376897, 37871981) := by decide +kernel
private theorem projectionUG156_47_47_20_22_2 : pluckerChunk 156 47 47 20 203 22 24 cML_projectionUG156_47_47_20_22 rIL_projectionUG156_47_47_20_22 588 26 172 1376897 37871981 = (2717877, 98846047) := by decide +kernel
private theorem projectionUG156_47_47_20_22_3 : pluckerChunk 156 47 47 20 203 22 24 cML_projectionUG156_47_47_20_22 rIL_projectionUG156_47_47_20_22 588 26 146 2717877 98846047 = (3661365, 166151831) := by decide +kernel
private theorem projectionUG156_47_47_20_22_4 : pluckerChunk 156 47 47 20 203 22 24 cML_projectionUG156_47_47_20_22 rIL_projectionUG156_47_47_20_22 588 26 120 3661365 166151831 = (4207365, 219119655) := by decide +kernel
private theorem projectionUG156_47_47_20_22_5 : pluckerChunk 156 47 47 20 203 22 24 cML_projectionUG156_47_47_20_22 rIL_projectionUG156_47_47_20_22 588 26 94 4207365 219119655 = (4370518, 238935395) := by decide +kernel
private theorem projectionUG156_47_47_20_22_6 : pluckerChunk 156 47 47 20 203 22 24 cML_projectionUG156_47_47_20_22 rIL_projectionUG156_47_47_20_22 588 26 68 4370518 238935395 = (4372082, 239164209) := by decide +kernel
private theorem projectionUG156_47_47_20_22_7 : pluckerChunk 156 47 47 20 203 22 24 cML_projectionUG156_47_47_20_22 rIL_projectionUG156_47_47_20_22 588 26 42 4372082 239164209 = (4372082, 239164209) := by decide +kernel
private theorem projectionUG156_47_47_20_22_8 : pluckerChunk 156 47 47 20 203 22 24 cML_projectionUG156_47_47_20_22 rIL_projectionUG156_47_47_20_22 588 26 16 4372082 239164209 = (4372082, 239164209) := by decide +kernel
private theorem projectionUG156_47_47_20_22_9 : pluckerChunk 156 47 47 20 203 22 24 cML_projectionUG156_47_47_20_22 rIL_projectionUG156_47_47_20_22 588 16 0 4372082 239164209 = (4372082, 239164209) := by decide +kernel
theorem projectionUG156_47_47_20_22 : pluckerUGFast 156 47 47 20 203 22 = (4372082, 239164209) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG156_47_47_20_22 root_projectionUG156_47_47_20_22 cm_projectionUG156_47_47_20_22 rl_projectionUG156_47_47_20_22
  rw [show 47 + 203 = 26 + 224 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_20_22_0]
  rw [show 224 = 26 + 198 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_20_22_1]
  rw [show 198 = 26 + 172 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_20_22_2]
  rw [show 172 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_20_22_3]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_20_22_4]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_20_22_5]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_20_22_6]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_20_22_7]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_20_22_8]
  exact projectionUG156_47_47_20_22_9
private def cML_projectionUG156_47_47_20_23 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 378, 398, 417, 435, 452, 468, 483, 497, 510, 522, 533, 543, 552, 560, 567, 573, 578, 582, 585, 587]
private def rIL_projectionUG156_47_47_20_23 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 468, 504, 541, 578]
private theorem cMF_projectionUG156_47_47_20_23 : cFastB 47 47 20 203 47 47 = 588 := by decide +kernel
private theorem root_projectionUG156_47_47_20_23 : Nat.sqrt 588 = 24 := by decide +kernel
private theorem cm_projectionUG156_47_47_20_23 : buildCMid 47 47 20 203 (nmin (156 + 1) 47) 0 = cML_projectionUG156_47_47_20_23 := by decide +kernel
private theorem rl_projectionUG156_47_47_20_23 : buildRInf 23 588 200 1 = rIL_projectionUG156_47_47_20_23 := by decide +kernel
private theorem projectionUG156_47_47_20_23_0 : pluckerChunk 156 47 47 20 203 23 24 cML_projectionUG156_47_47_20_23 rIL_projectionUG156_47_47_20_23 588 26 224 0 0 = (210714, 5444172) := by decide +kernel
private theorem projectionUG156_47_47_20_23_1 : pluckerChunk 156 47 47 20 203 23 24 cML_projectionUG156_47_47_20_23 rIL_projectionUG156_47_47_20_23 588 26 198 210714 5444172 = (1364436, 38898937) := by decide +kernel
private theorem projectionUG156_47_47_20_23_2 : pluckerChunk 156 47 47 20 203 23 24 cML_projectionUG156_47_47_20_23 rIL_projectionUG156_47_47_20_23 588 26 172 1364436 38898937 = (2689738, 100517317) := by decide +kernel
private theorem projectionUG156_47_47_20_23_3 : pluckerChunk 156 47 47 20 203 23 24 cML_projectionUG156_47_47_20_23 rIL_projectionUG156_47_47_20_23 588 26 146 2689738 100517317 = (3617548, 167652151) := by decide +kernel
private theorem projectionUG156_47_47_20_23_4 : pluckerChunk 156 47 47 20 203 23 24 cML_projectionUG156_47_47_20_23 rIL_projectionUG156_47_47_20_23 588 26 120 3617548 167652151 = (4147870, 219633768) := by decide +kernel
private theorem projectionUG156_47_47_20_23_5 : pluckerChunk 156 47 47 20 203 23 24 cML_projectionUG156_47_47_20_23 rIL_projectionUG156_47_47_20_23 588 26 94 4147870 219633768 = (4298194, 238026270) := by decide +kernel
private theorem projectionUG156_47_47_20_23_6 : pluckerChunk 156 47 47 20 203 23 24 cML_projectionUG156_47_47_20_23 rIL_projectionUG156_47_47_20_23 588 26 68 4298194 238026270 = (4299080, 238157169) := by decide +kernel
private theorem projectionUG156_47_47_20_23_7 : pluckerChunk 156 47 47 20 203 23 24 cML_projectionUG156_47_47_20_23 rIL_projectionUG156_47_47_20_23 588 26 42 4299080 238157169 = (4299080, 238157169) := by decide +kernel
private theorem projectionUG156_47_47_20_23_8 : pluckerChunk 156 47 47 20 203 23 24 cML_projectionUG156_47_47_20_23 rIL_projectionUG156_47_47_20_23 588 26 16 4299080 238157169 = (4299080, 238157169) := by decide +kernel
private theorem projectionUG156_47_47_20_23_9 : pluckerChunk 156 47 47 20 203 23 24 cML_projectionUG156_47_47_20_23 rIL_projectionUG156_47_47_20_23 588 16 0 4299080 238157169 = (4299080, 238157169) := by decide +kernel
theorem projectionUG156_47_47_20_23 : pluckerUGFast 156 47 47 20 203 23 = (4299080, 238157169) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG156_47_47_20_23 root_projectionUG156_47_47_20_23 cm_projectionUG156_47_47_20_23 rl_projectionUG156_47_47_20_23
  rw [show 47 + 203 = 26 + 224 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_20_23_0]
  rw [show 224 = 26 + 198 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_20_23_1]
  rw [show 198 = 26 + 172 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_20_23_2]
  rw [show 172 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_20_23_3]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_20_23_4]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_20_23_5]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_20_23_6]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_20_23_7]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_20_23_8]
  exact projectionUG156_47_47_20_23_9
private def cML_projectionUG156_47_47_20_24 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 378, 398, 417, 435, 452, 468, 483, 497, 510, 522, 533, 543, 552, 560, 567, 573, 578, 582, 585, 587]
private def rIL_projectionUG156_47_47_20_24 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 506, 544, 582]
private theorem cMF_projectionUG156_47_47_20_24 : cFastB 47 47 20 203 47 47 = 588 := by decide +kernel
private theorem root_projectionUG156_47_47_20_24 : Nat.sqrt 588 = 24 := by decide +kernel
private theorem cm_projectionUG156_47_47_20_24 : buildCMid 47 47 20 203 (nmin (156 + 1) 47) 0 = cML_projectionUG156_47_47_20_24 := by decide +kernel
private theorem rl_projectionUG156_47_47_20_24 : buildRInf 24 588 200 1 = rIL_projectionUG156_47_47_20_24 := by decide +kernel
private theorem projectionUG156_47_47_20_24_0 : pluckerChunk 156 47 47 20 203 24 24 cML_projectionUG156_47_47_20_24 rIL_projectionUG156_47_47_20_24 588 26 224 0 0 = (208985, 5608525) := by decide +kernel
private theorem projectionUG156_47_47_20_24_1 : pluckerChunk 156 47 47 20 203 24 24 cML_projectionUG156_47_47_20_24 rIL_projectionUG156_47_47_20_24 588 26 198 208985 5608525 = (1351985, 39900155) := by decide +kernel
private theorem projectionUG156_47_47_20_24_2 : pluckerChunk 156 47 47 20 203 24 24 cML_projectionUG156_47_47_20_24 rIL_projectionUG156_47_47_20_24 588 26 172 1351985 39900155 = (2661739, 102124863) := by decide +kernel
private theorem projectionUG156_47_47_20_24_3 : pluckerChunk 156 47 47 20 203 24 24 cML_projectionUG156_47_47_20_24 rIL_projectionUG156_47_47_20_24 588 26 146 2661739 102124863 = (3574001, 169057521) := by decide +kernel
private theorem projectionUG156_47_47_20_24_4 : pluckerChunk 156 47 47 20 203 24 24 cML_projectionUG156_47_47_20_24 rIL_projectionUG156_47_47_20_24 588 26 120 3574001 169057521 = (4088775, 220028461) := by decide +kernel
private theorem projectionUG156_47_47_20_24_5 : pluckerChunk 156 47 47 20 203 24 24 cML_projectionUG156_47_47_20_24 rIL_projectionUG156_47_47_20_24 588 26 94 4088775 220028461 = (4226797, 237036721) := by decide +kernel
private theorem projectionUG156_47_47_20_24_6 : pluckerChunk 156 47 47 20 203 24 24 cML_projectionUG156_47_47_20_24 rIL_projectionUG156_47_47_20_24 588 26 68 4226797 237036721 = (4227236, 237102247) := by decide +kernel
private theorem projectionUG156_47_47_20_24_7 : pluckerChunk 156 47 47 20 203 24 24 cML_projectionUG156_47_47_20_24 rIL_projectionUG156_47_47_20_24 588 26 42 4227236 237102247 = (4227236, 237102247) := by decide +kernel
private theorem projectionUG156_47_47_20_24_8 : pluckerChunk 156 47 47 20 203 24 24 cML_projectionUG156_47_47_20_24 rIL_projectionUG156_47_47_20_24 588 26 16 4227236 237102247 = (4227236, 237102247) := by decide +kernel
private theorem projectionUG156_47_47_20_24_9 : pluckerChunk 156 47 47 20 203 24 24 cML_projectionUG156_47_47_20_24 rIL_projectionUG156_47_47_20_24 588 16 0 4227236 237102247 = (4227236, 237102247) := by decide +kernel
theorem projectionUG156_47_47_20_24 : pluckerUGFast 156 47 47 20 203 24 = (4227236, 237102247) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG156_47_47_20_24 root_projectionUG156_47_47_20_24 cm_projectionUG156_47_47_20_24 rl_projectionUG156_47_47_20_24
  rw [show 47 + 203 = 26 + 224 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_20_24_0]
  rw [show 224 = 26 + 198 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_20_24_1]
  rw [show 198 = 26 + 172 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_20_24_2]
  rw [show 172 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_20_24_3]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_20_24_4]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_20_24_5]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_20_24_6]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_20_24_7]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_20_24_8]
  exact projectionUG156_47_47_20_24_9
private def cML_projectionUG156_47_47_20_28 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 378, 398, 417, 435, 452, 468, 483, 497, 510, 522, 533, 543, 552, 560, 567, 573, 578, 582, 585, 587]
private def rIL_projectionUG156_47_47_20_28 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547]
private theorem cMF_projectionUG156_47_47_20_28 : cFastB 47 47 20 203 47 47 = 588 := by decide +kernel
private theorem root_projectionUG156_47_47_20_28 : Nat.sqrt 588 = 24 := by decide +kernel
private theorem cm_projectionUG156_47_47_20_28 : buildCMid 47 47 20 203 (nmin (156 + 1) 47) 0 = cML_projectionUG156_47_47_20_28 := by decide +kernel
private theorem rl_projectionUG156_47_47_20_28 : buildRInf 28 588 200 1 = rIL_projectionUG156_47_47_20_28 := by decide +kernel
private theorem projectionUG156_47_47_20_28_0 : pluckerChunk 156 47 47 20 203 28 24 cML_projectionUG156_47_47_20_28 rIL_projectionUG156_47_47_20_28 588 26 224 0 0 = (202069, 6231357) := by decide +kernel
private theorem projectionUG156_47_47_20_28_1 : pluckerChunk 156 47 47 20 203 28 24 cML_projectionUG156_47_47_20_28 rIL_projectionUG156_47_47_20_28 588 26 198 202069 6231357 = (1302273, 43649173) := by decide +kernel
private theorem projectionUG156_47_47_20_28_2 : pluckerChunk 156 47 47 20 203 28 24 cML_projectionUG156_47_47_20_28 rIL_projectionUG156_47_47_20_28 588 26 172 1302273 43649173 = (2550615, 107953523) := by decide +kernel
private theorem projectionUG156_47_47_20_28_3 : pluckerChunk 156 47 47 20 203 28 24 cML_projectionUG156_47_47_20_28 rIL_projectionUG156_47_47_20_28 588 26 146 2550615 107953523 = (3401465, 173772367) := by decide +kernel
private theorem projectionUG156_47_47_20_28_4 : pluckerChunk 156 47 47 20 203 28 24 cML_projectionUG156_47_47_20_28 rIL_projectionUG156_47_47_20_28 588 26 120 3401465 173772367 = (3854828, 220435940) := by decide +kernel
private theorem projectionUG156_47_47_20_28_5 : pluckerChunk 156 47 47 20 203 28 24 cML_projectionUG156_47_47_20_28 rIL_projectionUG156_47_47_20_28 588 26 94 3854828 220435940 = (3949117, 232371463) := by decide +kernel
private theorem projectionUG156_47_47_20_28_6 : pluckerChunk 156 47 47 20 203 28 24 cML_projectionUG156_47_47_20_28 rIL_projectionUG156_47_47_20_28 588 26 68 3949117 232371463 = (3949117, 232371463) := by decide +kernel
private theorem projectionUG156_47_47_20_28_7 : pluckerChunk 156 47 47 20 203 28 24 cML_projectionUG156_47_47_20_28 rIL_projectionUG156_47_47_20_28 588 26 42 3949117 232371463 = (3949117, 232371463) := by decide +kernel
private theorem projectionUG156_47_47_20_28_8 : pluckerChunk 156 47 47 20 203 28 24 cML_projectionUG156_47_47_20_28 rIL_projectionUG156_47_47_20_28 588 26 16 3949117 232371463 = (3949117, 232371463) := by decide +kernel
private theorem projectionUG156_47_47_20_28_9 : pluckerChunk 156 47 47 20 203 28 24 cML_projectionUG156_47_47_20_28 rIL_projectionUG156_47_47_20_28 588 16 0 3949117 232371463 = (3949117, 232371463) := by decide +kernel
theorem projectionUG156_47_47_20_28 : pluckerUGFast 156 47 47 20 203 28 = (3949117, 232371463) := by
  apply pluckerUGFast_of_chunk cMF_projectionUG156_47_47_20_28 root_projectionUG156_47_47_20_28 cm_projectionUG156_47_47_20_28 rl_projectionUG156_47_47_20_28
  rw [show 47 + 203 = 26 + 224 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_20_28_0]
  rw [show 224 = 26 + 198 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_20_28_1]
  rw [show 198 = 26 + 172 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_20_28_2]
  rw [show 172 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_20_28_3]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_20_28_4]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_20_28_5]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_20_28_6]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_20_28_7]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, projectionUG156_47_47_20_28_8]
  exact projectionUG156_47_47_20_28_9

end Koala7000.MiddleBanks
