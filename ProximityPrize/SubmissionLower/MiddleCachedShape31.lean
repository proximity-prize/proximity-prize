import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

theorem shapeStats204_62_62_23 : triStatsFast 204 62 62 23 = (167040, 19540240, 6525080) := by decide +kernel

private theorem shapeRank149_204_62_62_23_0 : triRankChunk 149 62 62 23 70 135 0 = 434178 := by decide +kernel
private theorem shapeRank149_204_62_62_23_1 : triRankChunk 149 62 62 23 70 65 434178 = 3839374 := by decide +kernel
private theorem shapeRank149_204_62_62_23_2 : triRankChunk 149 62 62 23 65 0 3839374 = 7239294 := by decide +kernel
theorem shapeRank149_204_62_62_23 : triRankFastB 149 204 62 62 23 = 7239294 := by
  apply triRankFastB_of_chunk
  rw [show 204 + 1 = 70 + 135 by decide, triRankChunk_add, Nat.zero_add, shapeRank149_204_62_62_23_0]
  rw [show 135 = 70 + 65 by decide, triRankChunk_add, Nat.zero_add, shapeRank149_204_62_62_23_1]
  exact shapeRank149_204_62_62_23_2

private def cML_shapeUG204_62_62_23_23 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 468, 492, 516, 540, 564, 588, 612, 636, 660, 684, 707, 729, 750, 770, 789, 807, 824, 840, 855, 869, 882, 894, 905, 915, 924, 932, 939, 945, 950, 954, 957, 959]
private def rIL_shapeUG204_62_62_23_23 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 468, 504, 541, 578, 616, 654, 693, 732, 772, 812, 853, 894, 936]
private theorem cMF_shapeUG204_62_62_23_23 : cFastB 62 62 23 266 62 62 = 960 := by decide +kernel
private theorem root_shapeUG204_62_62_23_23 : Nat.sqrt 960 = 30 := by decide +kernel
private theorem cm_shapeUG204_62_62_23_23 : buildCMid 62 62 23 266 (nmin (204 + 1) 62) 0 = cML_shapeUG204_62_62_23_23 := by decide +kernel
private theorem rl_shapeUG204_62_62_23_23 : buildRInf 23 960 200 1 = rIL_shapeUG204_62_62_23_23 := by decide +kernel
private theorem shapeUG204_62_62_23_23_0 : pluckerChunk 204 62 62 23 266 23 30 cML_shapeUG204_62_62_23_23 rIL_shapeUG204_62_62_23_23 960 26 302 0 0 = (293706, 7586508) := by decide +kernel
private theorem shapeUG204_62_62_23_23_1 : pluckerChunk 204 62 62 23 266 23 30 cML_shapeUG204_62_62_23_23 rIL_shapeUG204_62_62_23_23 960 26 276 293706 7586508 = (2012408, 56452683) := by decide +kernel
private theorem shapeUG204_62_62_23_23_2 : pluckerChunk 204 62 62 23 266 23 30 cML_shapeUG204_62_62_23_23 rIL_shapeUG204_62_62_23_23 960 26 250 2012408 56452683 = (5298086, 174852570) := by decide +kernel
private theorem shapeUG204_62_62_23_23_3 : pluckerChunk 204 62 62 23 266 23 30 cML_shapeUG204_62_62_23_23 rIL_shapeUG204_62_62_23_23 960 26 224 5298086 174852570 = (8149480, 345129872) := by decide +kernel
private theorem shapeUG204_62_62_23_23_4 : pluckerChunk 204 62 62 23 266 23 30 cML_shapeUG204_62_62_23_23 rIL_shapeUG204_62_62_23_23 960 26 198 8149480 345129872 = (10351914, 533887662) := by decide +kernel
private theorem shapeUG204_62_62_23_23_5 : pluckerChunk 204 62 62 23 266 23 30 cML_shapeUG204_62_62_23_23 rIL_shapeUG204_62_62_23_23 960 26 172 10351914 533887662 = (11905388, 707380020) := by decide +kernel
private theorem shapeUG204_62_62_23_23_6 : pluckerChunk 204 62 62 23 266 23 30 cML_shapeUG204_62_62_23_23 rIL_shapeUG204_62_62_23_23 960 26 146 11905388 707380020 = (12809902, 831860564) := by decide +kernel
private theorem shapeUG204_62_62_23_23_7 : pluckerChunk 204 62 62 23 266 23 30 cML_shapeUG204_62_62_23_23 rIL_shapeUG204_62_62_23_23 960 26 120 12809902 831860564 = (13098666, 879000049) := by decide +kernel
private theorem shapeUG204_62_62_23_23_8 : pluckerChunk 204 62 62 23 266 23 30 cML_shapeUG204_62_62_23_23 rIL_shapeUG204_62_62_23_23 960 26 94 13098666 879000049 = (13106716, 880518671) := by decide +kernel
private theorem shapeUG204_62_62_23_23_9 : pluckerChunk 204 62 62 23 266 23 30 cML_shapeUG204_62_62_23_23 rIL_shapeUG204_62_62_23_23 960 26 68 13106716 880518671 = (13106716, 880518671) := by decide +kernel
private theorem shapeUG204_62_62_23_23_10 : pluckerChunk 204 62 62 23 266 23 30 cML_shapeUG204_62_62_23_23 rIL_shapeUG204_62_62_23_23 960 26 42 13106716 880518671 = (13106716, 880518671) := by decide +kernel
private theorem shapeUG204_62_62_23_23_11 : pluckerChunk 204 62 62 23 266 23 30 cML_shapeUG204_62_62_23_23 rIL_shapeUG204_62_62_23_23 960 26 16 13106716 880518671 = (13106716, 880518671) := by decide +kernel
private theorem shapeUG204_62_62_23_23_12 : pluckerChunk 204 62 62 23 266 23 30 cML_shapeUG204_62_62_23_23 rIL_shapeUG204_62_62_23_23 960 16 0 13106716 880518671 = (13106716, 880518671) := by decide +kernel
theorem shapeUG204_62_62_23_23 : pluckerUGFast 204 62 62 23 266 23 = (13106716, 880518671) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG204_62_62_23_23 root_shapeUG204_62_62_23_23 cm_shapeUG204_62_62_23_23 rl_shapeUG204_62_62_23_23
  rw [show 62 + 266 = 26 + 302 by decide, pluckerChunk_add, Nat.zero_add, shapeUG204_62_62_23_23_0]
  rw [show 302 = 26 + 276 by decide, pluckerChunk_add, Nat.zero_add, shapeUG204_62_62_23_23_1]
  rw [show 276 = 26 + 250 by decide, pluckerChunk_add, Nat.zero_add, shapeUG204_62_62_23_23_2]
  rw [show 250 = 26 + 224 by decide, pluckerChunk_add, Nat.zero_add, shapeUG204_62_62_23_23_3]
  rw [show 224 = 26 + 198 by decide, pluckerChunk_add, Nat.zero_add, shapeUG204_62_62_23_23_4]
  rw [show 198 = 26 + 172 by decide, pluckerChunk_add, Nat.zero_add, shapeUG204_62_62_23_23_5]
  rw [show 172 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, shapeUG204_62_62_23_23_6]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, shapeUG204_62_62_23_23_7]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, shapeUG204_62_62_23_23_8]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, shapeUG204_62_62_23_23_9]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, shapeUG204_62_62_23_23_10]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, shapeUG204_62_62_23_23_11]
  exact shapeUG204_62_62_23_23_12

private def cML_shapeUG204_62_62_23_34 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 468, 492, 516, 540, 564, 588, 612, 636, 660, 684, 707, 729, 750, 770, 789, 807, 824, 840, 855, 869, 882, 894, 905, 915, 924, 932, 939, 945, 950, 954, 957, 959]
private def rIL_shapeUG204_62_62_23_34 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919]
private theorem cMF_shapeUG204_62_62_23_34 : cFastB 62 62 23 266 62 62 = 960 := by decide +kernel
private theorem root_shapeUG204_62_62_23_34 : Nat.sqrt 960 = 30 := by decide +kernel
private theorem cm_shapeUG204_62_62_23_34 : buildCMid 62 62 23 266 (nmin (204 + 1) 62) 0 = cML_shapeUG204_62_62_23_34 := by decide +kernel
private theorem rl_shapeUG204_62_62_23_34 : buildRInf 34 960 200 1 = rIL_shapeUG204_62_62_23_34 := by decide +kernel
private theorem shapeUG204_62_62_23_34_0 : pluckerChunk 204 62 62 23 266 34 30 cML_shapeUG204_62_62_23_34 rIL_shapeUG204_62_62_23_34 960 26 302 0 0 = (274687, 10117113) := by decide +kernel
private theorem shapeUG204_62_62_23_34_1 : pluckerChunk 204 62 62 23 266 34 30 cML_shapeUG204_62_62_23_34 rIL_shapeUG204_62_62_23_34 960 26 276 274687 10117113 = (1872268, 73126219) := by decide +kernel
private theorem shapeUG204_62_62_23_34_2 : pluckerChunk 204 62 62 23 266 34 30 cML_shapeUG204_62_62_23_34 rIL_shapeUG204_62_62_23_34 960 26 250 1872268 73126219 = (4893361, 215827191) := by decide +kernel
private theorem shapeUG204_62_62_23_34_3 : pluckerChunk 204 62 62 23 266 34 30 cML_shapeUG204_62_62_23_34 rIL_shapeUG204_62_62_23_34 960 26 224 4893361 215827191 = (7460419, 398446303) := by decide +kernel
private theorem shapeUG204_62_62_23_34_4 : pluckerChunk 204 62 62 23 266 34 30 cML_shapeUG204_62_62_23_34 rIL_shapeUG204_62_62_23_34 960 26 198 7460419 398446303 = (9378517, 584760431) := by decide +kernel
private theorem shapeUG204_62_62_23_34_5 : pluckerChunk 204 62 62 23 266 34 30 cML_shapeUG204_62_62_23_34 rIL_shapeUG204_62_62_23_34 960 26 172 9378517 584760431 = (10647655, 741023655) := by decide +kernel
private theorem shapeUG204_62_62_23_34_6 : pluckerChunk 204 62 62 23 266 34 30 cML_shapeUG204_62_62_23_34 rIL_shapeUG204_62_62_23_34 960 26 146 10647655 741023655 = (11269129, 833671303) := by decide +kernel
private theorem shapeUG204_62_62_23_34_7 : pluckerChunk 204 62 62 23 266 34 30 cML_shapeUG204_62_62_23_34 rIL_shapeUG204_62_62_23_34 960 26 120 11269129 833671303 = (11369281, 851098434) := by decide +kernel
private theorem shapeUG204_62_62_23_34_8 : pluckerChunk 204 62 62 23 266 34 30 cML_shapeUG204_62_62_23_34 rIL_shapeUG204_62_62_23_34 960 26 94 11369281 851098434 = (11369281, 851098434) := by decide +kernel
private theorem shapeUG204_62_62_23_34_9 : pluckerChunk 204 62 62 23 266 34 30 cML_shapeUG204_62_62_23_34 rIL_shapeUG204_62_62_23_34 960 26 68 11369281 851098434 = (11369281, 851098434) := by decide +kernel
private theorem shapeUG204_62_62_23_34_10 : pluckerChunk 204 62 62 23 266 34 30 cML_shapeUG204_62_62_23_34 rIL_shapeUG204_62_62_23_34 960 26 42 11369281 851098434 = (11369281, 851098434) := by decide +kernel
private theorem shapeUG204_62_62_23_34_11 : pluckerChunk 204 62 62 23 266 34 30 cML_shapeUG204_62_62_23_34 rIL_shapeUG204_62_62_23_34 960 26 16 11369281 851098434 = (11369281, 851098434) := by decide +kernel
private theorem shapeUG204_62_62_23_34_12 : pluckerChunk 204 62 62 23 266 34 30 cML_shapeUG204_62_62_23_34 rIL_shapeUG204_62_62_23_34 960 16 0 11369281 851098434 = (11369281, 851098434) := by decide +kernel
theorem shapeUG204_62_62_23_34 : pluckerUGFast 204 62 62 23 266 34 = (11369281, 851098434) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG204_62_62_23_34 root_shapeUG204_62_62_23_34 cm_shapeUG204_62_62_23_34 rl_shapeUG204_62_62_23_34
  rw [show 62 + 266 = 26 + 302 by decide, pluckerChunk_add, Nat.zero_add, shapeUG204_62_62_23_34_0]
  rw [show 302 = 26 + 276 by decide, pluckerChunk_add, Nat.zero_add, shapeUG204_62_62_23_34_1]
  rw [show 276 = 26 + 250 by decide, pluckerChunk_add, Nat.zero_add, shapeUG204_62_62_23_34_2]
  rw [show 250 = 26 + 224 by decide, pluckerChunk_add, Nat.zero_add, shapeUG204_62_62_23_34_3]
  rw [show 224 = 26 + 198 by decide, pluckerChunk_add, Nat.zero_add, shapeUG204_62_62_23_34_4]
  rw [show 198 = 26 + 172 by decide, pluckerChunk_add, Nat.zero_add, shapeUG204_62_62_23_34_5]
  rw [show 172 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, shapeUG204_62_62_23_34_6]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, shapeUG204_62_62_23_34_7]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, shapeUG204_62_62_23_34_8]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, shapeUG204_62_62_23_34_9]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, shapeUG204_62_62_23_34_10]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, shapeUG204_62_62_23_34_11]
  exact shapeUG204_62_62_23_34_12

private def cML_shapeUG204_62_62_23_35 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 468, 492, 516, 540, 564, 588, 612, 636, 660, 684, 707, 729, 750, 770, 789, 807, 824, 840, 855, 869, 882, 894, 905, 915, 924, 932, 939, 945, 950, 954, 957, 959]
private def rIL_shapeUG204_62_62_23_35 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919]
private theorem cMF_shapeUG204_62_62_23_35 : cFastB 62 62 23 266 62 62 = 960 := by decide +kernel
private theorem root_shapeUG204_62_62_23_35 : Nat.sqrt 960 = 30 := by decide +kernel
private theorem cm_shapeUG204_62_62_23_35 : buildCMid 62 62 23 266 (nmin (204 + 1) 62) 0 = cML_shapeUG204_62_62_23_35 := by decide +kernel
private theorem rl_shapeUG204_62_62_23_35 : buildRInf 35 960 200 1 = rIL_shapeUG204_62_62_23_35 := by decide +kernel
private theorem shapeUG204_62_62_23_35_0 : pluckerChunk 204 62 62 23 266 35 30 cML_shapeUG204_62_62_23_35 rIL_shapeUG204_62_62_23_35 960 26 302 0 0 = (272958, 10326420) := by decide +kernel
private theorem shapeUG204_62_62_23_35_1 : pluckerChunk 204 62 62 23 266 35 30 cML_shapeUG204_62_62_23_35 rIL_shapeUG204_62_62_23_35 960 26 276 272958 10326420 = (1859528, 74489115) := by decide +kernel
private theorem shapeUG204_62_62_23_35_2 : pluckerChunk 204 62 62 23 266 35 30 cML_shapeUG204_62_62_23_35 rIL_shapeUG204_62_62_23_35 960 26 250 1859528 74489115 = (4856977, 219073869) := by decide +kernel
private theorem shapeUG204_62_62_23_35_3 : pluckerChunk 204 62 62 23 266 35 30 cML_shapeUG204_62_62_23_35 rIL_shapeUG204_62_62_23_35 960 26 224 4856977 219073869 = (7399075, 402459097) := by decide +kernel
private theorem shapeUG204_62_62_23_35_4 : pluckerChunk 204 62 62 23 266 35 30 cML_shapeUG204_62_62_23_35 rIL_shapeUG204_62_62_23_35 960 26 198 7399075 402459097 = (9292213, 588241421) := by decide +kernel
private theorem shapeUG204_62_62_23_35_5 : pluckerChunk 204 62 62 23 266 35 30 cML_shapeUG204_62_62_23_35 rIL_shapeUG204_62_62_23_35 960 26 172 9292213 588241421 = (10536391, 742674921) := by decide +kernel
private theorem shapeUG204_62_62_23_35_6 : pluckerChunk 204 62 62 23 266 35 30 cML_shapeUG204_62_62_23_35 rIL_shapeUG204_62_62_23_35 960 26 146 10536391 742674921 = (11133394, 832267895) := by decide +kernel
private theorem shapeUG204_62_62_23_35_7 : pluckerChunk 204 62 62 23 266 35 30 cML_shapeUG204_62_62_23_35 rIL_shapeUG204_62_62_23_35 960 26 120 11133394 832267895 = (11222164, 847797625) := by decide +kernel
private theorem shapeUG204_62_62_23_35_8 : pluckerChunk 204 62 62 23 266 35 30 cML_shapeUG204_62_62_23_35 rIL_shapeUG204_62_62_23_35 960 26 94 11222164 847797625 = (11222164, 847797625) := by decide +kernel
private theorem shapeUG204_62_62_23_35_9 : pluckerChunk 204 62 62 23 266 35 30 cML_shapeUG204_62_62_23_35 rIL_shapeUG204_62_62_23_35 960 26 68 11222164 847797625 = (11222164, 847797625) := by decide +kernel
private theorem shapeUG204_62_62_23_35_10 : pluckerChunk 204 62 62 23 266 35 30 cML_shapeUG204_62_62_23_35 rIL_shapeUG204_62_62_23_35 960 26 42 11222164 847797625 = (11222164, 847797625) := by decide +kernel
private theorem shapeUG204_62_62_23_35_11 : pluckerChunk 204 62 62 23 266 35 30 cML_shapeUG204_62_62_23_35 rIL_shapeUG204_62_62_23_35 960 26 16 11222164 847797625 = (11222164, 847797625) := by decide +kernel
private theorem shapeUG204_62_62_23_35_12 : pluckerChunk 204 62 62 23 266 35 30 cML_shapeUG204_62_62_23_35 rIL_shapeUG204_62_62_23_35 960 16 0 11222164 847797625 = (11222164, 847797625) := by decide +kernel
theorem shapeUG204_62_62_23_35 : pluckerUGFast 204 62 62 23 266 35 = (11222164, 847797625) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG204_62_62_23_35 root_shapeUG204_62_62_23_35 cm_shapeUG204_62_62_23_35 rl_shapeUG204_62_62_23_35
  rw [show 62 + 266 = 26 + 302 by decide, pluckerChunk_add, Nat.zero_add, shapeUG204_62_62_23_35_0]
  rw [show 302 = 26 + 276 by decide, pluckerChunk_add, Nat.zero_add, shapeUG204_62_62_23_35_1]
  rw [show 276 = 26 + 250 by decide, pluckerChunk_add, Nat.zero_add, shapeUG204_62_62_23_35_2]
  rw [show 250 = 26 + 224 by decide, pluckerChunk_add, Nat.zero_add, shapeUG204_62_62_23_35_3]
  rw [show 224 = 26 + 198 by decide, pluckerChunk_add, Nat.zero_add, shapeUG204_62_62_23_35_4]
  rw [show 198 = 26 + 172 by decide, pluckerChunk_add, Nat.zero_add, shapeUG204_62_62_23_35_5]
  rw [show 172 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, shapeUG204_62_62_23_35_6]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, shapeUG204_62_62_23_35_7]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, shapeUG204_62_62_23_35_8]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, shapeUG204_62_62_23_35_9]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, shapeUG204_62_62_23_35_10]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, shapeUG204_62_62_23_35_11]
  exact shapeUG204_62_62_23_35_12

private def cML_shapeUG204_62_62_23_36 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 468, 492, 516, 540, 564, 588, 612, 636, 660, 684, 707, 729, 750, 770, 789, 807, 824, 840, 855, 869, 882, 894, 905, 915, 924, 932, 939, 945, 950, 954, 957, 959]
private def rIL_shapeUG204_62_62_23_36 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919]
private theorem cMF_shapeUG204_62_62_23_36 : cFastB 62 62 23 266 62 62 = 960 := by decide +kernel
private theorem root_shapeUG204_62_62_23_36 : Nat.sqrt 960 = 30 := by decide +kernel
private theorem cm_shapeUG204_62_62_23_36 : buildCMid 62 62 23 266 (nmin (204 + 1) 62) 0 = cML_shapeUG204_62_62_23_36 := by decide +kernel
private theorem rl_shapeUG204_62_62_23_36 : buildRInf 36 960 200 1 = rIL_shapeUG204_62_62_23_36 := by decide +kernel
private theorem shapeUG204_62_62_23_36_0 : pluckerChunk 204 62 62 23 266 36 30 cML_shapeUG204_62_62_23_36 rIL_shapeUG204_62_62_23_36 960 26 302 0 0 = (271229, 10532269) := by decide +kernel
private theorem shapeUG204_62_62_23_36_1 : pluckerChunk 204 62 62 23 266 36 30 cML_shapeUG204_62_62_23_36 rIL_shapeUG204_62_62_23_36 960 26 276 271229 10532269 = (1846788, 75826531) := by decide +kernel
private theorem shapeUG204_62_62_23_36_2 : pluckerChunk 204 62 62 23 266 36 30 cML_shapeUG204_62_62_23_36 rIL_shapeUG204_62_62_23_36 960 26 250 1846788 75826531 = (4820597, 222247403) := by decide +kernel
private theorem shapeUG204_62_62_23_36_3 : pluckerChunk 204 62 62 23 266 36 30 cML_shapeUG204_62_62_23_36 rIL_shapeUG204_62_62_23_36 960 26 224 4820597 222247403 = (7337735, 406348827) := by decide +kernel
private theorem shapeUG204_62_62_23_36_4 : pluckerChunk 204 62 62 23 266 36 30 cML_shapeUG204_62_62_23_36 rIL_shapeUG204_62_62_23_36 960 26 198 7337735 406348827 = (9205913, 591549427) := by decide +kernel
private theorem shapeUG204_62_62_23_36_5 : pluckerChunk 204 62 62 23 266 36 30 cML_shapeUG204_62_62_23_36 rIL_shapeUG204_62_62_23_36 960 26 172 9205913 591549427 = (10425131, 744103283) := by decide +kernel
private theorem shapeUG204_62_62_23_36_6 : pluckerChunk 204 62 62 23 266 36 30 cML_shapeUG204_62_62_23_36 rIL_shapeUG204_62_62_23_36 960 26 146 10425131 744103283 = (10997790, 830611710) := by decide +kernel
private theorem shapeUG204_62_62_23_36_7 : pluckerChunk 204 62 62 23 266 36 30 cML_shapeUG204_62_62_23_36 rIL_shapeUG204_62_62_23_36 960 26 120 10997790 830611710 = (11076011, 844370206) := by decide +kernel
private theorem shapeUG204_62_62_23_36_8 : pluckerChunk 204 62 62 23 266 36 30 cML_shapeUG204_62_62_23_36 rIL_shapeUG204_62_62_23_36 960 26 94 11076011 844370206 = (11076011, 844370206) := by decide +kernel
private theorem shapeUG204_62_62_23_36_9 : pluckerChunk 204 62 62 23 266 36 30 cML_shapeUG204_62_62_23_36 rIL_shapeUG204_62_62_23_36 960 26 68 11076011 844370206 = (11076011, 844370206) := by decide +kernel
private theorem shapeUG204_62_62_23_36_10 : pluckerChunk 204 62 62 23 266 36 30 cML_shapeUG204_62_62_23_36 rIL_shapeUG204_62_62_23_36 960 26 42 11076011 844370206 = (11076011, 844370206) := by decide +kernel
private theorem shapeUG204_62_62_23_36_11 : pluckerChunk 204 62 62 23 266 36 30 cML_shapeUG204_62_62_23_36 rIL_shapeUG204_62_62_23_36 960 26 16 11076011 844370206 = (11076011, 844370206) := by decide +kernel
private theorem shapeUG204_62_62_23_36_12 : pluckerChunk 204 62 62 23 266 36 30 cML_shapeUG204_62_62_23_36 rIL_shapeUG204_62_62_23_36 960 16 0 11076011 844370206 = (11076011, 844370206) := by decide +kernel
theorem shapeUG204_62_62_23_36 : pluckerUGFast 204 62 62 23 266 36 = (11076011, 844370206) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG204_62_62_23_36 root_shapeUG204_62_62_23_36 cm_shapeUG204_62_62_23_36 rl_shapeUG204_62_62_23_36
  rw [show 62 + 266 = 26 + 302 by decide, pluckerChunk_add, Nat.zero_add, shapeUG204_62_62_23_36_0]
  rw [show 302 = 26 + 276 by decide, pluckerChunk_add, Nat.zero_add, shapeUG204_62_62_23_36_1]
  rw [show 276 = 26 + 250 by decide, pluckerChunk_add, Nat.zero_add, shapeUG204_62_62_23_36_2]
  rw [show 250 = 26 + 224 by decide, pluckerChunk_add, Nat.zero_add, shapeUG204_62_62_23_36_3]
  rw [show 224 = 26 + 198 by decide, pluckerChunk_add, Nat.zero_add, shapeUG204_62_62_23_36_4]
  rw [show 198 = 26 + 172 by decide, pluckerChunk_add, Nat.zero_add, shapeUG204_62_62_23_36_5]
  rw [show 172 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, shapeUG204_62_62_23_36_6]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, shapeUG204_62_62_23_36_7]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, shapeUG204_62_62_23_36_8]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, shapeUG204_62_62_23_36_9]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, shapeUG204_62_62_23_36_10]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, shapeUG204_62_62_23_36_11]
  exact shapeUG204_62_62_23_36_12

end Koala7000.MiddleBanks
