import ProximityPrize.SubmissionLower.Device7039

section BundlePiece0

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

def upper2901ProjectionD8Device1 : Device := ⟨⟨102,140,39,39,16,23,352⟩, 25000000, 16⟩
private theorem upper2901ProjectionD8Device1_count : triStatsFast 140 39 39 16 = (49572, 3938696, 1234744) := by decide +kernel
private theorem upper2901ProjectionD8Device1_rank_0 : triRankChunk 102 39 39 16 70 71 0 = 273595 := by decide +kernel
private theorem upper2901ProjectionD8Device1_rank_1 : triRankChunk 102 39 39 16 70 1 273595 = 1491206 := by decide +kernel
private theorem upper2901ProjectionD8Device1_rank_2 : triRankChunk 102 39 39 16 1 0 1491206 = 1491308 := by decide +kernel
private theorem upper2901ProjectionD8Device1_rank : triRankFastB 102 140 39 39 16 = 1491308 := by
  apply triRankFastB_of_chunk
  rw [show 140 + 1 = 70 + 71 by decide, triRankChunk_add, Nat.zero_add, upper2901ProjectionD8Device1_rank_0]
  rw [show 71 = 70 + 1 by decide, triRankChunk_add, Nat.zero_add, upper2901ProjectionD8Device1_rank_1]
  exact upper2901ProjectionD8Device1_rank_2
private def cML_upper2901ProjectionD8Device1_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 272, 288, 303, 317, 330, 342, 353, 363, 372, 380, 387, 393, 398, 402, 405, 407]
private def rIL_upper2901ProjectionD8Device1_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397]
private theorem cMF_upper2901ProjectionD8Device1_right : cFastB 39 39 16 179 39 39 = 408 := by decide +kernel
private theorem root_upper2901ProjectionD8Device1_right : Nat.sqrt 408 = 20 := by decide +kernel
private theorem cm_upper2901ProjectionD8Device1_right : buildCMid 39 39 16 179 (nmin (140 + 1) 39) 0 = cML_upper2901ProjectionD8Device1_right := by decide +kernel
private theorem rl_upper2901ProjectionD8Device1_right : buildRInf 23 408 200 1 = rIL_upper2901ProjectionD8Device1_right := by decide +kernel
private theorem upper2901ProjectionD8Device1_right_0 : pluckerChunk 140 39 39 16 179 23 20 cML_upper2901ProjectionD8Device1_right rIL_upper2901ProjectionD8Device1_right 408 26 192 0 0 = (183050, 4730060) := by decide +kernel
private theorem upper2901ProjectionD8Device1_right_1 : pluckerChunk 140 39 39 16 179 23 20 cML_upper2901ProjectionD8Device1_right rIL_upper2901ProjectionD8Device1_right 408 26 166 183050 4730060 = (1012014, 30788233) := by decide +kernel
private theorem upper2901ProjectionD8Device1_right_2 : pluckerChunk 140 39 39 16 179 23 20 cML_upper2901ProjectionD8Device1_right rIL_upper2901ProjectionD8Device1_right 408 26 140 1012014 30788233 = (1728522, 69070269) := by decide +kernel
private theorem upper2901ProjectionD8Device1_right_3 : pluckerChunk 140 39 39 16 179 23 20 cML_upper2901ProjectionD8Device1_right rIL_upper2901ProjectionD8Device1_right 408 26 114 1728522 69070269 = (2169222, 103929041) := by decide +kernel
private theorem upper2901ProjectionD8Device1_right_4 : pluckerChunk 140 39 39 16 179 23 20 cML_upper2901ProjectionD8Device1_right rIL_upper2901ProjectionD8Device1_right 408 26 88 2169222 103929041 = (2335899, 121218547) := by decide +kernel
private theorem upper2901ProjectionD8Device1_right_5 : pluckerChunk 140 39 39 16 179 23 20 cML_upper2901ProjectionD8Device1_right rIL_upper2901ProjectionD8Device1_right 408 26 62 2335899 121218547 = (2341584, 121936171) := by decide +kernel
private theorem upper2901ProjectionD8Device1_right_6 : pluckerChunk 140 39 39 16 179 23 20 cML_upper2901ProjectionD8Device1_right rIL_upper2901ProjectionD8Device1_right 408 26 36 2341584 121936171 = (2341584, 121936171) := by decide +kernel
private theorem upper2901ProjectionD8Device1_right_7 : pluckerChunk 140 39 39 16 179 23 20 cML_upper2901ProjectionD8Device1_right rIL_upper2901ProjectionD8Device1_right 408 26 10 2341584 121936171 = (2341584, 121936171) := by decide +kernel
private theorem upper2901ProjectionD8Device1_right_8 : pluckerChunk 140 39 39 16 179 23 20 cML_upper2901ProjectionD8Device1_right rIL_upper2901ProjectionD8Device1_right 408 10 0 2341584 121936171 = (2341584, 121936171) := by decide +kernel
private theorem upper2901ProjectionD8Device1_right : pluckerUGFast 140 39 39 16 179 23 = (2341584, 121936171) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD8Device1_right root_upper2901ProjectionD8Device1_right cm_upper2901ProjectionD8Device1_right rl_upper2901ProjectionD8Device1_right
  rw [show 39 + 179 = 26 + 192 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device1_right_0]
  rw [show 192 = 26 + 166 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device1_right_1]
  rw [show 166 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device1_right_2]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device1_right_3]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device1_right_4]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device1_right_5]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device1_right_6]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device1_right_7]
  exact upper2901ProjectionD8Device1_right_8
private def cML_upper2901ProjectionD8Device1_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 272, 288, 303, 317, 330, 342, 353, 363, 372, 380, 387, 393, 398, 402, 405, 407]
private def rIL_upper2901ProjectionD8Device1_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404]
private theorem cMF_upper2901ProjectionD8Device1_left : cFastB 39 39 16 179 39 39 = 408 := by decide +kernel
private theorem root_upper2901ProjectionD8Device1_left : Nat.sqrt 408 = 20 := by decide +kernel
private theorem cm_upper2901ProjectionD8Device1_left : buildCMid 39 39 16 179 (nmin (140 + 1) 39) 0 = cML_upper2901ProjectionD8Device1_left := by decide +kernel
private theorem rl_upper2901ProjectionD8Device1_left : buildRInf 16 408 200 1 = rIL_upper2901ProjectionD8Device1_left := by decide +kernel
private theorem upper2901ProjectionD8Device1_left_0 : pluckerChunk 140 39 39 16 179 16 20 cML_upper2901ProjectionD8Device1_left rIL_upper2901ProjectionD8Device1_left 408 26 192 0 0 = (195153, 3676413) := by decide +kernel
private theorem upper2901ProjectionD8Device1_left_1 : pluckerChunk 140 39 39 16 179 16 20 cML_upper2901ProjectionD8Device1_left rIL_upper2901ProjectionD8Device1_left 408 26 166 195153 3676413 = (1088358, 25444365) := by decide +kernel
private theorem upper2901ProjectionD8Device1_left_2 : pluckerChunk 140 39 39 16 179 16 20 cML_upper2901ProjectionD8Device1_left rIL_upper2901ProjectionD8Device1_left 408 26 140 1088358 25444365 = (1880682, 62144717) := by decide +kernel
private theorem upper2901ProjectionD8Device1_left_3 : pluckerChunk 140 39 39 16 179 16 20 cML_upper2901ProjectionD8Device1_left rIL_upper2901ProjectionD8Device1_left 408 26 114 1880682 62144717 = (2397198, 99364237) := by decide +kernel
private theorem upper2901ProjectionD8Device1_left_4 : pluckerChunk 140 39 39 16 179 16 20 cML_upper2901ProjectionD8Device1_left rIL_upper2901ProjectionD8Device1_left 408 26 88 2397198 99364237 = (2637987, 122768694) := by decide +kernel
private theorem upper2901ProjectionD8Device1_left_5 : pluckerChunk 140 39 39 16 179 16 20 cML_upper2901ProjectionD8Device1_left rIL_upper2901ProjectionD8Device1_left 408 26 62 2637987 122768694 = (2663592, 125824325) := by decide +kernel
private theorem upper2901ProjectionD8Device1_left_6 : pluckerChunk 140 39 39 16 179 16 20 cML_upper2901ProjectionD8Device1_left rIL_upper2901ProjectionD8Device1_left 408 26 36 2663592 125824325 = (2663592, 125824325) := by decide +kernel
private theorem upper2901ProjectionD8Device1_left_7 : pluckerChunk 140 39 39 16 179 16 20 cML_upper2901ProjectionD8Device1_left rIL_upper2901ProjectionD8Device1_left 408 26 10 2663592 125824325 = (2663592, 125824325) := by decide +kernel
private theorem upper2901ProjectionD8Device1_left_8 : pluckerChunk 140 39 39 16 179 16 20 cML_upper2901ProjectionD8Device1_left rIL_upper2901ProjectionD8Device1_left 408 10 0 2663592 125824325 = (2663592, 125824325) := by decide +kernel
private theorem upper2901ProjectionD8Device1_left : pluckerUGFast 140 39 39 16 179 16 = (2663592, 125824325) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD8Device1_left root_upper2901ProjectionD8Device1_left cm_upper2901ProjectionD8Device1_left rl_upper2901ProjectionD8Device1_left
  rw [show 39 + 179 = 26 + 192 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device1_left_0]
  rw [show 192 = 26 + 166 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device1_left_1]
  rw [show 166 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device1_left_2]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device1_left_3]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device1_left_4]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device1_left_5]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device1_left_6]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device1_left_7]
  exact upper2901ProjectionD8Device1_left_8
theorem upper2901ProjectionD8Device1_ok : proved 2901 3100 upper2901ProjectionD8Device1 := by
  change skewCheck 2901 3100 25000000 16 ⟨102,140,39,39,16,23,352⟩ = true
  exact skewCheck_of_vals upper2901ProjectionD8Device1_count upper2901ProjectionD8Device1_rank upper2901ProjectionD8Device1_left upper2901ProjectionD8Device1_right (by decide +kernel)

def upper2901ProjectionD8Device2 : Device := ⟨⟨89,122,35,35,12,9,127⟩, 8500000, 12⟩
private theorem upper2901ProjectionD8Device2_count : triStatsFast 122 35 35 12 = (32916, 2286232, 715806) := by decide +kernel
private theorem upper2901ProjectionD8Device2_rank_0 : triRankChunk 89 35 35 12 70 53 0 = 252797 := by decide +kernel
private theorem upper2901ProjectionD8Device2_rank_1 : triRankChunk 89 35 35 12 53 0 252797 = 863329 := by decide +kernel
private theorem upper2901ProjectionD8Device2_rank : triRankFastB 89 122 35 35 12 = 863329 := by
  apply triRankFastB_of_chunk
  rw [show 122 + 1 = 70 + 53 by decide, triRankChunk_add, Nat.zero_add, upper2901ProjectionD8Device2_rank_0]
  exact upper2901ProjectionD8Device2_rank_1
private def cML_upper2901ProjectionD8Device2_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 195, 208, 221, 234, 246, 257, 267, 276, 284, 291, 297, 302, 306, 309, 311]
private def rIL_upper2901ProjectionD8Device2_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306]
private theorem cMF_upper2901ProjectionD8Device2_right : cFastB 35 35 12 157 35 35 = 312 := by decide +kernel
private theorem root_upper2901ProjectionD8Device2_right : Nat.sqrt 312 = 17 := by decide +kernel
private theorem cm_upper2901ProjectionD8Device2_right : buildCMid 35 35 12 157 (nmin (122 + 1) 35) 0 = cML_upper2901ProjectionD8Device2_right := by decide +kernel
private theorem rl_upper2901ProjectionD8Device2_right : buildRInf 9 312 200 1 = rIL_upper2901ProjectionD8Device2_right := by decide +kernel
private theorem upper2901ProjectionD8Device2_right_0 : pluckerChunk 122 35 35 12 157 9 17 cML_upper2901ProjectionD8Device2_right rIL_upper2901ProjectionD8Device2_right 312 26 166 0 0 = (176134, 2085656) := by decide +kernel
private theorem upper2901ProjectionD8Device2_right_1 : pluckerChunk 122 35 35 12 157 9 17 cML_upper2901ProjectionD8Device2_right rIL_upper2901ProjectionD8Device2_right 312 26 140 176134 2085656 = (830558, 14539586) := by decide +kernel
private theorem upper2901ProjectionD8Device2_right_2 : pluckerChunk 122 35 35 12 157 9 17 cML_upper2901ProjectionD8Device2_right rIL_upper2901ProjectionD8Device2_right 312 26 114 830558 14539586 = (1338000, 35994812) := by decide +kernel
private theorem upper2901ProjectionD8Device2_right_3 : pluckerChunk 122 35 35 12 157 9 17 cML_upper2901ProjectionD8Device2_right rIL_upper2901ProjectionD8Device2_right 312 26 88 1338000 35994812 = (1634530, 56102094) := by decide +kernel
private theorem upper2901ProjectionD8Device2_right_4 : pluckerChunk 122 35 35 12 157 9 17 cML_upper2901ProjectionD8Device2_right rIL_upper2901ProjectionD8Device2_right 312 26 62 1634530 56102094 = (1725242, 64409275) := by decide +kernel
private theorem upper2901ProjectionD8Device2_right_5 : pluckerChunk 122 35 35 12 157 9 17 cML_upper2901ProjectionD8Device2_right rIL_upper2901ProjectionD8Device2_right 312 26 36 1725242 64409275 = (1726079, 64504824) := by decide +kernel
private theorem upper2901ProjectionD8Device2_right_6 : pluckerChunk 122 35 35 12 157 9 17 cML_upper2901ProjectionD8Device2_right rIL_upper2901ProjectionD8Device2_right 312 26 10 1726079 64504824 = (1726079, 64504824) := by decide +kernel
private theorem upper2901ProjectionD8Device2_right_7 : pluckerChunk 122 35 35 12 157 9 17 cML_upper2901ProjectionD8Device2_right rIL_upper2901ProjectionD8Device2_right 312 10 0 1726079 64504824 = (1726079, 64504824) := by decide +kernel
private theorem upper2901ProjectionD8Device2_right : pluckerUGFast 122 35 35 12 157 9 = (1726079, 64504824) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD8Device2_right root_upper2901ProjectionD8Device2_right cm_upper2901ProjectionD8Device2_right rl_upper2901ProjectionD8Device2_right
  rw [show 35 + 157 = 26 + 166 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device2_right_0]
  rw [show 166 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device2_right_1]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device2_right_2]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device2_right_3]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device2_right_4]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device2_right_5]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device2_right_6]
  exact upper2901ProjectionD8Device2_right_7
private def cML_upper2901ProjectionD8Device2_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 195, 208, 221, 234, 246, 257, 267, 276, 284, 291, 297, 302, 306, 309, 311]
private def rIL_upper2901ProjectionD8Device2_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295]
private theorem cMF_upper2901ProjectionD8Device2_left : cFastB 35 35 12 157 35 35 = 312 := by decide +kernel
private theorem root_upper2901ProjectionD8Device2_left : Nat.sqrt 312 = 17 := by decide +kernel
private theorem cm_upper2901ProjectionD8Device2_left : buildCMid 35 35 12 157 (nmin (122 + 1) 35) 0 = cML_upper2901ProjectionD8Device2_left := by decide +kernel
private theorem rl_upper2901ProjectionD8Device2_left : buildRInf 12 312 200 1 = rIL_upper2901ProjectionD8Device2_left := by decide +kernel
private theorem upper2901ProjectionD8Device2_left_0 : pluckerChunk 122 35 35 12 157 12 17 cML_upper2901ProjectionD8Device2_left rIL_upper2901ProjectionD8Device2_left 312 26 166 0 0 = (170947, 2537219) := by decide +kernel
private theorem upper2901ProjectionD8Device2_left_1 : pluckerChunk 122 35 35 12 157 12 17 cML_upper2901ProjectionD8Device2_left rIL_upper2901ProjectionD8Device2_left 312 26 140 170947 2537219 = (800363, 16587923) := by decide +kernel
private theorem upper2901ProjectionD8Device2_left_2 : pluckerChunk 122 35 35 12 157 12 17 cML_upper2901ProjectionD8Device2_left rIL_upper2901ProjectionD8Device2_left 312 26 114 800363 16587923 = (1278295, 38538033) := by decide +kernel
private theorem upper2901ProjectionD8Device2_left_3 : pluckerChunk 122 35 35 12 157 12 17 cML_upper2901ProjectionD8Device2_left rIL_upper2901ProjectionD8Device2_left 312 26 88 1278295 38538033 = (1545315, 57605679) := by decide +kernel
private theorem upper2901ProjectionD8Device2_left_4 : pluckerChunk 122 35 35 12 157 12 17 cML_upper2901ProjectionD8Device2_left rIL_upper2901ProjectionD8Device2_left 312 26 62 1545315 57605679 = (1611297, 63847003) := by decide +kernel
private theorem upper2901ProjectionD8Device2_left_5 : pluckerChunk 122 35 35 12 157 12 17 cML_upper2901ProjectionD8Device2_left rIL_upper2901ProjectionD8Device2_left 312 26 36 1611297 63847003 = (1611314, 63849041) := by decide +kernel
private theorem upper2901ProjectionD8Device2_left_6 : pluckerChunk 122 35 35 12 157 12 17 cML_upper2901ProjectionD8Device2_left rIL_upper2901ProjectionD8Device2_left 312 26 10 1611314 63849041 = (1611314, 63849041) := by decide +kernel
private theorem upper2901ProjectionD8Device2_left_7 : pluckerChunk 122 35 35 12 157 12 17 cML_upper2901ProjectionD8Device2_left rIL_upper2901ProjectionD8Device2_left 312 10 0 1611314 63849041 = (1611314, 63849041) := by decide +kernel
private theorem upper2901ProjectionD8Device2_left : pluckerUGFast 122 35 35 12 157 12 = (1611314, 63849041) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD8Device2_left root_upper2901ProjectionD8Device2_left cm_upper2901ProjectionD8Device2_left rl_upper2901ProjectionD8Device2_left
  rw [show 35 + 157 = 26 + 166 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device2_left_0]
  rw [show 166 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device2_left_1]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device2_left_2]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device2_left_3]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device2_left_4]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device2_left_5]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device2_left_6]
  exact upper2901ProjectionD8Device2_left_7
theorem upper2901ProjectionD8Device2_ok : proved 2901 3100 upper2901ProjectionD8Device2 := by
  change skewCheck 2901 3100 8500000 12 ⟨89,122,35,35,12,9,127⟩ = true
  exact skewCheck_of_vals upper2901ProjectionD8Device2_count upper2901ProjectionD8Device2_rank upper2901ProjectionD8Device2_left upper2901ProjectionD8Device2_right (by decide +kernel)

def upper2901ProjectionD8Device3 : Device := ⟨⟨64,88,25,25,9,4,117⟩, 8500000, 9⟩
private theorem upper2901ProjectionD8Device3_count : triStatsFast 88 25 25 9 = (13005, 650760, 202980) := by decide +kernel
private theorem upper2901ProjectionD8Device3_rank_0 : triRankChunk 64 25 25 9 70 19 0 = 186445 := by decide +kernel
private theorem upper2901ProjectionD8Device3_rank_1 : triRankChunk 64 25 25 9 19 0 186445 = 245505 := by decide +kernel
private theorem upper2901ProjectionD8Device3_rank : triRankFastB 64 88 25 25 9 = 245505 := by
  apply triRankFastB_of_chunk
  rw [show 88 + 1 = 70 + 19 by decide, triRankChunk_add, Nat.zero_add, upper2901ProjectionD8Device3_rank_0]
  exact upper2901ProjectionD8Device3_rank_1
private def cML_upper2901ProjectionD8Device3_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 125, 134, 142, 149, 155, 160, 164, 167, 169]
private def rIL_upper2901ProjectionD8Device3_right : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166]
private theorem cMF_upper2901ProjectionD8Device3_right : cFastB 25 25 9 113 25 25 = 170 := by decide +kernel
private theorem root_upper2901ProjectionD8Device3_right : Nat.sqrt 170 = 13 := by decide +kernel
private theorem cm_upper2901ProjectionD8Device3_right : buildCMid 25 25 9 113 (nmin (88 + 1) 25) 0 = cML_upper2901ProjectionD8Device3_right := by decide +kernel
private theorem rl_upper2901ProjectionD8Device3_right : buildRInf 4 170 200 1 = rIL_upper2901ProjectionD8Device3_right := by decide +kernel
private theorem upper2901ProjectionD8Device3_right_0 : pluckerChunk 88 25 25 9 113 4 13 cML_upper2901ProjectionD8Device3_right rIL_upper2901ProjectionD8Device3_right 170 26 112 0 0 = (123420, 858860) := by decide +kernel
private theorem upper2901ProjectionD8Device3_right_1 : pluckerChunk 88 25 25 9 113 4 13 cML_upper2901ProjectionD8Device3_right rIL_upper2901ProjectionD8Device3_right 170 26 86 123420 858860 = (373742, 5626546) := by decide +kernel
private theorem upper2901ProjectionD8Device3_right_2 : pluckerChunk 88 25 25 9 113 4 13 cML_upper2901ProjectionD8Device3_right rIL_upper2901ProjectionD8Device3_right 170 26 60 373742 5626546 = (510242, 11622731) := by decide +kernel
private theorem upper2901ProjectionD8Device3_right_3 : pluckerChunk 88 25 25 9 113 4 13 cML_upper2901ProjectionD8Device3_right rIL_upper2901ProjectionD8Device3_right 170 26 34 510242 11622731 = (539442, 13544631) := by decide +kernel
private theorem upper2901ProjectionD8Device3_right_4 : pluckerChunk 88 25 25 9 113 4 13 cML_upper2901ProjectionD8Device3_right rIL_upper2901ProjectionD8Device3_right 170 26 8 539442 13544631 = (539442, 13544631) := by decide +kernel
private theorem upper2901ProjectionD8Device3_right_5 : pluckerChunk 88 25 25 9 113 4 13 cML_upper2901ProjectionD8Device3_right rIL_upper2901ProjectionD8Device3_right 170 8 0 539442 13544631 = (539442, 13544631) := by decide +kernel
private theorem upper2901ProjectionD8Device3_right : pluckerUGFast 88 25 25 9 113 4 = (539442, 13544631) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD8Device3_right root_upper2901ProjectionD8Device3_right cm_upper2901ProjectionD8Device3_right rl_upper2901ProjectionD8Device3_right
  rw [show 25 + 113 = 26 + 112 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device3_right_0]
  rw [show 112 = 26 + 86 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device3_right_1]
  rw [show 86 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device3_right_2]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device3_right_3]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device3_right_4]
  exact upper2901ProjectionD8Device3_right_5
private def cML_upper2901ProjectionD8Device3_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 125, 134, 142, 149, 155, 160, 164, 167, 169]
private def rIL_upper2901ProjectionD8Device3_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154]
private theorem cMF_upper2901ProjectionD8Device3_left : cFastB 25 25 9 113 25 25 = 170 := by decide +kernel
private theorem root_upper2901ProjectionD8Device3_left : Nat.sqrt 170 = 13 := by decide +kernel
private theorem cm_upper2901ProjectionD8Device3_left : buildCMid 25 25 9 113 (nmin (88 + 1) 25) 0 = cML_upper2901ProjectionD8Device3_left := by decide +kernel
private theorem rl_upper2901ProjectionD8Device3_left : buildRInf 9 170 200 1 = rIL_upper2901ProjectionD8Device3_left := by decide +kernel
private theorem upper2901ProjectionD8Device3_left_0 : pluckerChunk 88 25 25 9 113 9 13 cML_upper2901ProjectionD8Device3_left rIL_upper2901ProjectionD8Device3_left 170 26 112 0 0 = (114945, 1374935) := by decide +kernel
private theorem upper2901ProjectionD8Device3_left_1 : pluckerChunk 88 25 25 9 113 9 13 cML_upper2901ProjectionD8Device3_left rIL_upper2901ProjectionD8Device3_left 170 26 86 114945 1374935 = (336902, 7000387) := by decide +kernel
private theorem upper2901ProjectionD8Device3_left_2 : pluckerChunk 88 25 25 9 113 9 13 cML_upper2901ProjectionD8Device3_left rIL_upper2901ProjectionD8Device3_left 170 26 60 336902 7000387 = (443970, 12388302) := by decide +kernel
private theorem upper2901ProjectionD8Device3_left_3 : pluckerChunk 88 25 25 9 113 9 13 cML_upper2901ProjectionD8Device3_left rIL_upper2901ProjectionD8Device3_left 170 26 34 443970 12388302 = (455867, 13233994) := by decide +kernel
private theorem upper2901ProjectionD8Device3_left_4 : pluckerChunk 88 25 25 9 113 9 13 cML_upper2901ProjectionD8Device3_left rIL_upper2901ProjectionD8Device3_left 170 26 8 455867 13233994 = (455867, 13233994) := by decide +kernel
private theorem upper2901ProjectionD8Device3_left_5 : pluckerChunk 88 25 25 9 113 9 13 cML_upper2901ProjectionD8Device3_left rIL_upper2901ProjectionD8Device3_left 170 8 0 455867 13233994 = (455867, 13233994) := by decide +kernel
private theorem upper2901ProjectionD8Device3_left : pluckerUGFast 88 25 25 9 113 9 = (455867, 13233994) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD8Device3_left root_upper2901ProjectionD8Device3_left cm_upper2901ProjectionD8Device3_left rl_upper2901ProjectionD8Device3_left
  rw [show 25 + 113 = 26 + 112 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device3_left_0]
  rw [show 112 = 26 + 86 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device3_left_1]
  rw [show 86 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device3_left_2]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device3_left_3]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device3_left_4]
  exact upper2901ProjectionD8Device3_left_5
theorem upper2901ProjectionD8Device3_ok : proved 2901 3100 upper2901ProjectionD8Device3 := by
  change skewCheck 2901 3100 8500000 9 ⟨64,88,25,25,9,4,117⟩ = true
  exact skewCheck_of_vals upper2901ProjectionD8Device3_count upper2901ProjectionD8Device3_rank upper2901ProjectionD8Device3_left upper2901ProjectionD8Device3_right (by decide +kernel)

def upper2901ProjectionD8Device4 : Device := ⟨⟨51,70,19,19,7,1,104⟩, 8500000, 7⟩
private theorem upper2901ProjectionD8Device4_count : triStatsFast 70 19 19 7 = (6396, 253240, 75980) := by decide +kernel
private theorem upper2901ProjectionD8Device4_rank_0 : triRankChunk 51 19 19 7 70 1 0 = 97425 := by decide +kernel
private theorem upper2901ProjectionD8Device4_rank_1 : triRankChunk 51 19 19 7 1 0 97425 = 97476 := by decide +kernel
private theorem upper2901ProjectionD8Device4_rank : triRankFastB 51 70 19 19 7 = 97476 := by
  apply triRankFastB_of_chunk
  rw [show 70 + 1 = 70 + 1 by decide, triRankChunk_add, Nat.zero_add, upper2901ProjectionD8Device4_rank_0]
  exact upper2901ProjectionD8Device4_rank_1
private def cML_upper2901ProjectionD8Device4_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 83, 89, 94, 98, 101, 103]
private def rIL_upper2901ProjectionD8Device4_right : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97]
private theorem cMF_upper2901ProjectionD8Device4_right : cFastB 19 19 7 89 19 19 = 104 := by decide +kernel
private theorem root_upper2901ProjectionD8Device4_right : Nat.sqrt 104 = 10 := by decide +kernel
private theorem cm_upper2901ProjectionD8Device4_right : buildCMid 19 19 7 89 (nmin (70 + 1) 19) 0 = cML_upper2901ProjectionD8Device4_right := by decide +kernel
private theorem rl_upper2901ProjectionD8Device4_right : buildRInf 1 104 200 1 = rIL_upper2901ProjectionD8Device4_right := by decide +kernel
private theorem upper2901ProjectionD8Device4_right_0 : pluckerChunk 70 19 19 7 89 1 10 cML_upper2901ProjectionD8Device4_right rIL_upper2901ProjectionD8Device4_right 104 26 82 0 0 = (83743, 381177) := by decide +kernel
private theorem upper2901ProjectionD8Device4_right_1 : pluckerChunk 70 19 19 7 89 1 10 cML_upper2901ProjectionD8Device4_right rIL_upper2901ProjectionD8Device4_right 104 26 56 83743 381177 = (194770, 2502304) := by decide +kernel
private theorem upper2901ProjectionD8Device4_right_2 : pluckerChunk 70 19 19 7 89 1 10 cML_upper2901ProjectionD8Device4_right rIL_upper2901ProjectionD8Device4_right 104 26 30 194770 2502304 = (236004, 4263018) := by decide +kernel
private theorem upper2901ProjectionD8Device4_right_3 : pluckerChunk 70 19 19 7 89 1 10 cML_upper2901ProjectionD8Device4_right rIL_upper2901ProjectionD8Device4_right 104 26 4 236004 4263018 = (237016, 4325654) := by decide +kernel
private theorem upper2901ProjectionD8Device4_right_4 : pluckerChunk 70 19 19 7 89 1 10 cML_upper2901ProjectionD8Device4_right rIL_upper2901ProjectionD8Device4_right 104 4 0 237016 4325654 = (237016, 4325654) := by decide +kernel
private theorem upper2901ProjectionD8Device4_right : pluckerUGFast 70 19 19 7 89 1 = (237016, 4325654) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD8Device4_right root_upper2901ProjectionD8Device4_right cm_upper2901ProjectionD8Device4_right rl_upper2901ProjectionD8Device4_right
  rw [show 19 + 89 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device4_right_0]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device4_right_1]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device4_right_2]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device4_right_3]
  exact upper2901ProjectionD8Device4_right_4
private def cML_upper2901ProjectionD8Device4_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 83, 89, 94, 98, 101, 103]
private def rIL_upper2901ProjectionD8Device4_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98]
private theorem cMF_upper2901ProjectionD8Device4_left : cFastB 19 19 7 89 19 19 = 104 := by decide +kernel
private theorem root_upper2901ProjectionD8Device4_left : Nat.sqrt 104 = 10 := by decide +kernel
private theorem cm_upper2901ProjectionD8Device4_left : buildCMid 19 19 7 89 (nmin (70 + 1) 19) 0 = cML_upper2901ProjectionD8Device4_left := by decide +kernel
private theorem rl_upper2901ProjectionD8Device4_left : buildRInf 7 104 200 1 = rIL_upper2901ProjectionD8Device4_left := by decide +kernel
private theorem upper2901ProjectionD8Device4_left_0 : pluckerChunk 70 19 19 7 89 7 10 cML_upper2901ProjectionD8Device4_left rIL_upper2901ProjectionD8Device4_left 104 26 82 0 0 = (74252, 823838) := by decide +kernel
private theorem upper2901ProjectionD8Device4_left_1 : pluckerChunk 70 19 19 7 89 7 10 cML_upper2901ProjectionD8Device4_left rIL_upper2901ProjectionD8Device4_left 104 26 56 74252 823838 = (160754, 3238484) := by decide +kernel
private theorem upper2901ProjectionD8Device4_left_2 : pluckerChunk 70 19 19 7 89 7 10 cML_upper2901ProjectionD8Device4_left rIL_upper2901ProjectionD8Device4_left 104 26 30 160754 3238484 = (179952, 4191747) := by decide +kernel
private theorem upper2901ProjectionD8Device4_left_3 : pluckerChunk 70 19 19 7 89 7 10 cML_upper2901ProjectionD8Device4_left rIL_upper2901ProjectionD8Device4_left 104 26 4 179952 4191747 = (179952, 4191747) := by decide +kernel
private theorem upper2901ProjectionD8Device4_left_4 : pluckerChunk 70 19 19 7 89 7 10 cML_upper2901ProjectionD8Device4_left rIL_upper2901ProjectionD8Device4_left 104 4 0 179952 4191747 = (179952, 4191747) := by decide +kernel
private theorem upper2901ProjectionD8Device4_left : pluckerUGFast 70 19 19 7 89 7 = (179952, 4191747) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD8Device4_left root_upper2901ProjectionD8Device4_left cm_upper2901ProjectionD8Device4_left rl_upper2901ProjectionD8Device4_left
  rw [show 19 + 89 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device4_left_0]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device4_left_1]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device4_left_2]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device4_left_3]
  exact upper2901ProjectionD8Device4_left_4
theorem upper2901ProjectionD8Device4_ok : proved 2901 3100 upper2901ProjectionD8Device4 := by
  change skewCheck 2901 3100 8500000 7 ⟨51,70,19,19,7,1,104⟩ = true
  exact skewCheck_of_vals upper2901ProjectionD8Device4_count upper2901ProjectionD8Device4_rank upper2901ProjectionD8Device4_left upper2901ProjectionD8Device4_right (by decide +kernel)

def upper2901ProjectionD8Device5 : Device := ⟨⟨73,100,31,31,13,11,82⟩, 199, 1⟩
private theorem upper2901ProjectionD8Device5_count : triStatsFast 100 31 31 13 = (22743, 1307257, 449141) := by decide +kernel
private theorem upper2901ProjectionD8Device5_rank_0 : triRankChunk 73 31 31 13 70 31 0 = 270253 := by decide +kernel
private theorem upper2901ProjectionD8Device5_rank_1 : triRankChunk 73 31 31 13 31 0 270253 = 483585 := by decide +kernel
private theorem upper2901ProjectionD8Device5_rank : triRankFastB 73 100 31 31 13 = 483585 := by
  apply triRankFastB_of_chunk
  rw [show 100 + 1 = 70 + 31 by decide, triRankChunk_add, Nat.zero_add, upper2901ProjectionD8Device5_rank_0]
  exact upper2901ProjectionD8Device5_rank_1
private def cML_upper2901ProjectionD8Device5_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 188, 200, 211, 221, 230, 238, 245, 251, 256, 260, 263, 265]
private def rIL_upper2901ProjectionD8Device5_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264]
private theorem cMF_upper2901ProjectionD8Device5_right : cFastB 31 31 13 131 31 31 = 266 := by decide +kernel
private theorem root_upper2901ProjectionD8Device5_right : Nat.sqrt 266 = 16 := by decide +kernel
private theorem cm_upper2901ProjectionD8Device5_right : buildCMid 31 31 13 131 (nmin (100 + 1) 31) 0 = cML_upper2901ProjectionD8Device5_right := by decide +kernel
private theorem rl_upper2901ProjectionD8Device5_right : buildRInf 11 266 200 1 = rIL_upper2901ProjectionD8Device5_right := by decide +kernel
private theorem upper2901ProjectionD8Device5_right_0 : pluckerChunk 100 31 31 13 131 11 16 cML_upper2901ProjectionD8Device5_right rIL_upper2901ProjectionD8Device5_right 266 26 136 0 0 = (134638, 1864708) := by decide +kernel
private theorem upper2901ProjectionD8Device5_right_1 : pluckerChunk 100 31 31 13 131 11 16 cML_upper2901ProjectionD8Device5_right rIL_upper2901ProjectionD8Device5_right 266 26 110 134638 1864708 = (552255, 11426842) := by decide +kernel
private theorem upper2901ProjectionD8Device5_right_2 : pluckerChunk 100 31 31 13 131 11 16 cML_upper2901ProjectionD8Device5_right rIL_upper2901ProjectionD8Device5_right 266 26 84 552255 11426842 = (807107, 23517349) := by decide +kernel
private theorem upper2901ProjectionD8Device5_right_3 : pluckerChunk 100 31 31 13 131 11 16 cML_upper2901ProjectionD8Device5_right rIL_upper2901ProjectionD8Device5_right 266 26 58 807107 23517349 = (885302, 29067803) := by decide +kernel
private theorem upper2901ProjectionD8Device5_right_4 : pluckerChunk 100 31 31 13 131 11 16 cML_upper2901ProjectionD8Device5_right rIL_upper2901ProjectionD8Device5_right 266 26 32 885302 29067803 = (885748, 29109503) := by decide +kernel
private theorem upper2901ProjectionD8Device5_right_5 : pluckerChunk 100 31 31 13 131 11 16 cML_upper2901ProjectionD8Device5_right rIL_upper2901ProjectionD8Device5_right 266 26 6 885748 29109503 = (885748, 29109503) := by decide +kernel
private theorem upper2901ProjectionD8Device5_right_6 : pluckerChunk 100 31 31 13 131 11 16 cML_upper2901ProjectionD8Device5_right rIL_upper2901ProjectionD8Device5_right 266 6 0 885748 29109503 = (885748, 29109503) := by decide +kernel
private theorem upper2901ProjectionD8Device5_right : pluckerUGFast 100 31 31 13 131 11 = (885748, 29109503) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD8Device5_right root_upper2901ProjectionD8Device5_right cm_upper2901ProjectionD8Device5_right rl_upper2901ProjectionD8Device5_right
  rw [show 31 + 131 = 26 + 136 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device5_right_0]
  rw [show 136 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device5_right_1]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device5_right_2]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device5_right_3]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device5_right_4]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device5_right_5]
  exact upper2901ProjectionD8Device5_right_6
private def cML_upper2901ProjectionD8Device5_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 188, 200, 211, 221, 230, 238, 245, 251, 256, 260, 263, 265]
private def rIL_upper2901ProjectionD8Device5_left : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253]
private theorem cMF_upper2901ProjectionD8Device5_left : cFastB 31 31 13 131 31 31 = 266 := by decide +kernel
private theorem root_upper2901ProjectionD8Device5_left : Nat.sqrt 266 = 16 := by decide +kernel
private theorem cm_upper2901ProjectionD8Device5_left : buildCMid 31 31 13 131 (nmin (100 + 1) 31) 0 = cML_upper2901ProjectionD8Device5_left := by decide +kernel
private theorem rl_upper2901ProjectionD8Device5_left : buildRInf 1 266 200 1 = rIL_upper2901ProjectionD8Device5_left := by decide +kernel
private theorem upper2901ProjectionD8Device5_left_0 : pluckerChunk 100 31 31 13 131 1 16 cML_upper2901ProjectionD8Device5_left rIL_upper2901ProjectionD8Device5_left 266 26 136 0 0 = (151928, 584268) := by decide +kernel
private theorem upper2901ProjectionD8Device5_left_1 : pluckerChunk 100 31 31 13 131 1 16 cML_upper2901ProjectionD8Device5_left rIL_upper2901ProjectionD8Device5_left 266 26 110 151928 584268 = (657779, 5688208) := by decide +kernel
private theorem upper2901ProjectionD8Device5_left_2 : pluckerChunk 100 31 31 13 131 1 16 cML_upper2901ProjectionD8Device5_left rIL_upper2901ProjectionD8Device5_left 266 26 84 657779 5688208 = (1024930, 17168485) := by decide +kernel
private theorem upper2901ProjectionD8Device5_left_3 : pluckerChunk 100 31 31 13 131 1 16 cML_upper2901ProjectionD8Device5_left rIL_upper2901ProjectionD8Device5_left 266 26 58 1024930 17168485 = (1212398, 27693502) := by decide +kernel
private theorem upper2901ProjectionD8Device5_left_4 : pluckerChunk 100 31 31 13 131 1 16 cML_upper2901ProjectionD8Device5_left rIL_upper2901ProjectionD8Device5_left 266 26 32 1212398 27693502 = (1246234, 30319254) := by decide +kernel
private theorem upper2901ProjectionD8Device5_left_5 : pluckerChunk 100 31 31 13 131 1 16 cML_upper2901ProjectionD8Device5_left rIL_upper2901ProjectionD8Device5_left 266 26 6 1246234 30319254 = (1246234, 30319254) := by decide +kernel
private theorem upper2901ProjectionD8Device5_left_6 : pluckerChunk 100 31 31 13 131 1 16 cML_upper2901ProjectionD8Device5_left rIL_upper2901ProjectionD8Device5_left 266 6 0 1246234 30319254 = (1246234, 30319254) := by decide +kernel
private theorem upper2901ProjectionD8Device5_left : pluckerUGFast 100 31 31 13 131 1 = (1246234, 30319254) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD8Device5_left root_upper2901ProjectionD8Device5_left cm_upper2901ProjectionD8Device5_left rl_upper2901ProjectionD8Device5_left
  rw [show 31 + 131 = 26 + 136 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device5_left_0]
  rw [show 136 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device5_left_1]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device5_left_2]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device5_left_3]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device5_left_4]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device5_left_5]
  exact upper2901ProjectionD8Device5_left_6
theorem upper2901ProjectionD8Device5_ok : proved 2901 3100 upper2901ProjectionD8Device5 := by
  change skewCheck 2901 3100 199 1 ⟨73,100,31,31,13,11,82⟩ = true
  exact skewCheck_of_vals upper2901ProjectionD8Device5_count upper2901ProjectionD8Device5_rank upper2901ProjectionD8Device5_left upper2901ProjectionD8Device5_right (by decide +kernel)

def upper2901ProjectionD8Device6 : Device := ⟨⟨47,64,19,19,8,2,58⟩, 199, 1⟩
private theorem upper2901ProjectionD8Device6_count : triStatsFast 64 19 19 8 = (5994, 219276, 72252) := by decide +kernel
private theorem upper2901ProjectionD8Device6_rank_0 : triRankChunk 47 19 19 8 65 0 0 = 83879 := by decide +kernel
private theorem upper2901ProjectionD8Device6_rank : triRankFastB 47 64 19 19 8 = 83879 := by
  apply triRankFastB_of_chunk
  exact upper2901ProjectionD8Device6_rank_0
private def cML_upper2901ProjectionD8Device6_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 80, 87, 93, 98, 102, 105, 107]
private def rIL_upper2901ProjectionD8Device6_right : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101]
private theorem cMF_upper2901ProjectionD8Device6_right : cFastB 19 19 8 83 19 19 = 108 := by decide +kernel
private theorem root_upper2901ProjectionD8Device6_right : Nat.sqrt 108 = 10 := by decide +kernel
private theorem cm_upper2901ProjectionD8Device6_right : buildCMid 19 19 8 83 (nmin (64 + 1) 19) 0 = cML_upper2901ProjectionD8Device6_right := by decide +kernel
private theorem rl_upper2901ProjectionD8Device6_right : buildRInf 2 108 200 1 = rIL_upper2901ProjectionD8Device6_right := by decide +kernel
private theorem upper2901ProjectionD8Device6_right_0 : pluckerChunk 64 19 19 8 83 2 10 cML_upper2901ProjectionD8Device6_right rIL_upper2901ProjectionD8Device6_right 108 26 76 0 0 = (75291, 421759) := by decide +kernel
private theorem upper2901ProjectionD8Device6_right_1 : pluckerChunk 64 19 19 8 83 2 10 cML_upper2901ProjectionD8Device6_right rIL_upper2901ProjectionD8Device6_right 108 26 50 75291 421759 = (168717, 2343129) := by decide +kernel
private theorem upper2901ProjectionD8Device6_right_2 : pluckerChunk 64 19 19 8 83 2 10 cML_upper2901ProjectionD8Device6_right rIL_upper2901ProjectionD8Device6_right 108 26 24 168717 2343129 = (191962, 3331926) := by decide +kernel
private theorem upper2901ProjectionD8Device6_right_3 : pluckerChunk 64 19 19 8 83 2 10 cML_upper2901ProjectionD8Device6_right rIL_upper2901ProjectionD8Device6_right 108 24 0 191962 3331926 = (191962, 3331926) := by decide +kernel
private theorem upper2901ProjectionD8Device6_right : pluckerUGFast 64 19 19 8 83 2 = (191962, 3331926) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD8Device6_right root_upper2901ProjectionD8Device6_right cm_upper2901ProjectionD8Device6_right rl_upper2901ProjectionD8Device6_right
  rw [show 19 + 83 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device6_right_0]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device6_right_1]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device6_right_2]
  exact upper2901ProjectionD8Device6_right_3
private def cML_upper2901ProjectionD8Device6_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 80, 87, 93, 98, 102, 105, 107]
private def rIL_upper2901ProjectionD8Device6_left : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107]
private theorem cMF_upper2901ProjectionD8Device6_left : cFastB 19 19 8 83 19 19 = 108 := by decide +kernel
private theorem root_upper2901ProjectionD8Device6_left : Nat.sqrt 108 = 10 := by decide +kernel
private theorem cm_upper2901ProjectionD8Device6_left : buildCMid 19 19 8 83 (nmin (64 + 1) 19) 0 = cML_upper2901ProjectionD8Device6_left := by decide +kernel
private theorem rl_upper2901ProjectionD8Device6_left : buildRInf 1 108 200 1 = rIL_upper2901ProjectionD8Device6_left := by decide +kernel
private theorem upper2901ProjectionD8Device6_left_0 : pluckerChunk 64 19 19 8 83 1 10 cML_upper2901ProjectionD8Device6_left rIL_upper2901ProjectionD8Device6_left 108 26 76 0 0 = (77001, 343131) := by decide +kernel
private theorem upper2901ProjectionD8Device6_left_1 : pluckerChunk 64 19 19 8 83 1 10 cML_upper2901ProjectionD8Device6_left rIL_upper2901ProjectionD8Device6_left 108 26 50 77001 343131 = (176127, 2189443) := by decide +kernel
private theorem upper2901ProjectionD8Device6_left_2 : pluckerChunk 64 19 19 8 83 1 10 cML_upper2901ProjectionD8Device6_left rIL_upper2901ProjectionD8Device6_left 108 26 24 176127 2189443 = (204290, 3344705) := by decide +kernel
private theorem upper2901ProjectionD8Device6_left_3 : pluckerChunk 64 19 19 8 83 1 10 cML_upper2901ProjectionD8Device6_left rIL_upper2901ProjectionD8Device6_left 108 24 0 204290 3344705 = (204336, 3347517) := by decide +kernel
private theorem upper2901ProjectionD8Device6_left : pluckerUGFast 64 19 19 8 83 1 = (204336, 3347517) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD8Device6_left root_upper2901ProjectionD8Device6_left cm_upper2901ProjectionD8Device6_left rl_upper2901ProjectionD8Device6_left
  rw [show 19 + 83 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device6_left_0]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device6_left_1]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device6_left_2]
  exact upper2901ProjectionD8Device6_left_3
theorem upper2901ProjectionD8Device6_ok : proved 2901 3100 upper2901ProjectionD8Device6 := by
  change skewCheck 2901 3100 199 1 ⟨47,64,19,19,8,2,58⟩ = true
  exact skewCheck_of_vals upper2901ProjectionD8Device6_count upper2901ProjectionD8Device6_rank upper2901ProjectionD8Device6_left upper2901ProjectionD8Device6_right (by decide +kernel)


end Koala7039.Projection

end BundlePiece0

section BundlePiece1

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

def upper2901ProjectionD8Device7 : Device := ⟨⟨36,49,14,14,5,0,65⟩, 99, 0⟩
private theorem upper2901ProjectionD8Device7_count : triStatsFast 49 14 14 5 = (2580, 71905, 22335) := by decide +kernel
private theorem upper2901ProjectionD8Device7_rank_0 : triRankChunk 36 14 14 5 50 0 0 = 28020 := by decide +kernel
private theorem upper2901ProjectionD8Device7_rank : triRankFastB 36 49 14 14 5 = 28020 := by
  apply triRankFastB_of_chunk
  exact upper2901ProjectionD8Device7_rank_0
private def cML_upper2901ProjectionD8Device7_right : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 50, 54, 57, 59]
private def rIL_upper2901ProjectionD8Device7_right : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56]
private theorem cMF_upper2901ProjectionD8Device7_right : cFastB 14 14 5 63 14 14 = 60 := by decide +kernel
private theorem root_upper2901ProjectionD8Device7_right : Nat.sqrt 60 = 7 := by decide +kernel
private theorem cm_upper2901ProjectionD8Device7_right : buildCMid 14 14 5 63 (nmin (49 + 1) 14) 0 = cML_upper2901ProjectionD8Device7_right := by decide +kernel
private theorem rl_upper2901ProjectionD8Device7_right : buildRInf 0 60 200 1 = rIL_upper2901ProjectionD8Device7_right := by decide +kernel
private theorem upper2901ProjectionD8Device7_right_0 : pluckerChunk 49 14 14 5 63 0 7 cML_upper2901ProjectionD8Device7_right rIL_upper2901ProjectionD8Device7_right 60 26 51 0 0 = (39963, 177812) := by decide +kernel
private theorem upper2901ProjectionD8Device7_right_1 : pluckerChunk 49 14 14 5 63 0 7 cML_upper2901ProjectionD8Device7_right rIL_upper2901ProjectionD8Device7_right 60 26 25 39963 177812 = (70178, 802479) := by decide +kernel
private theorem upper2901ProjectionD8Device7_right_2 : pluckerChunk 49 14 14 5 63 0 7 cML_upper2901ProjectionD8Device7_right rIL_upper2901ProjectionD8Device7_right 60 25 0 70178 802479 = (71782, 865907) := by decide +kernel
private theorem upper2901ProjectionD8Device7_right : pluckerUGFast 49 14 14 5 63 0 = (71782, 865907) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD8Device7_right root_upper2901ProjectionD8Device7_right cm_upper2901ProjectionD8Device7_right rl_upper2901ProjectionD8Device7_right
  rw [show 14 + 63 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device7_right_0]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device7_right_1]
  exact upper2901ProjectionD8Device7_right_2
private def cML_upper2901ProjectionD8Device7_left : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 50, 54, 57, 59]
private def rIL_upper2901ProjectionD8Device7_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56]
private theorem cMF_upper2901ProjectionD8Device7_left : cFastB 14 14 5 63 14 14 = 60 := by decide +kernel
private theorem root_upper2901ProjectionD8Device7_left : Nat.sqrt 60 = 7 := by decide +kernel
private theorem cm_upper2901ProjectionD8Device7_left : buildCMid 14 14 5 63 (nmin (49 + 1) 14) 0 = cML_upper2901ProjectionD8Device7_left := by decide +kernel
private theorem rl_upper2901ProjectionD8Device7_left : buildRInf 0 60 200 1 = rIL_upper2901ProjectionD8Device7_left := by decide +kernel
private theorem upper2901ProjectionD8Device7_left_0 : pluckerChunk 49 14 14 5 63 0 7 cML_upper2901ProjectionD8Device7_left rIL_upper2901ProjectionD8Device7_left 60 26 51 0 0 = (39963, 177812) := by decide +kernel
private theorem upper2901ProjectionD8Device7_left_1 : pluckerChunk 49 14 14 5 63 0 7 cML_upper2901ProjectionD8Device7_left rIL_upper2901ProjectionD8Device7_left 60 26 25 39963 177812 = (70178, 802479) := by decide +kernel
private theorem upper2901ProjectionD8Device7_left_2 : pluckerChunk 49 14 14 5 63 0 7 cML_upper2901ProjectionD8Device7_left rIL_upper2901ProjectionD8Device7_left 60 25 0 70178 802479 = (71782, 865907) := by decide +kernel
private theorem upper2901ProjectionD8Device7_left : pluckerUGFast 49 14 14 5 63 0 = (71782, 865907) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD8Device7_left root_upper2901ProjectionD8Device7_left cm_upper2901ProjectionD8Device7_left rl_upper2901ProjectionD8Device7_left
  rw [show 14 + 63 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device7_left_0]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device7_left_1]
  exact upper2901ProjectionD8Device7_left_2
theorem upper2901ProjectionD8Device7_ok : proved 2901 3100 upper2901ProjectionD8Device7 := by
  change skewCheck 2901 3100 99 0 ⟨36,49,14,14,5,0,65⟩ = true
  exact skewCheck_of_vals upper2901ProjectionD8Device7_count upper2901ProjectionD8Device7_rank upper2901ProjectionD8Device7_left upper2901ProjectionD8Device7_right (by decide +kernel)

def upper2901ProjectionD8Device8 : Device := ⟨⟨81,111,32,32,14,32,237⟩, 459, 1⟩
private theorem upper2901ProjectionD8Device8_count : triStatsFast 111 32 32 14 = (27360, 1730425, 561650) := by decide +kernel
private theorem upper2901ProjectionD8Device8_rank_0 : triRankChunk 81 32 32 14 70 42 0 = 256479 := by decide +kernel
private theorem upper2901ProjectionD8Device8_rank_1 : triRankChunk 81 32 32 14 42 0 256479 = 652439 := by decide +kernel
private theorem upper2901ProjectionD8Device8_rank : triRankFastB 81 111 32 32 14 = 652439 := by
  apply triRankFastB_of_chunk
  rw [show 111 + 1 = 70 + 42 by decide, triRankChunk_add, Nat.zero_add, upper2901ProjectionD8Device8_rank_0]
  exact upper2901ProjectionD8Device8_rank_1
private def cML_upper2901ProjectionD8Device8_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 194, 207, 219, 230, 240, 249, 257, 264, 270, 275, 279, 282, 284]
private def rIL_upper2901ProjectionD8Device8_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271]
private theorem cMF_upper2901ProjectionD8Device8_right : cFastB 32 32 14 143 32 32 = 285 := by decide +kernel
private theorem root_upper2901ProjectionD8Device8_right : Nat.sqrt 285 = 16 := by decide +kernel
private theorem cm_upper2901ProjectionD8Device8_right : buildCMid 32 32 14 143 (nmin (111 + 1) 32) 0 = cML_upper2901ProjectionD8Device8_right := by decide +kernel
private theorem rl_upper2901ProjectionD8Device8_right : buildRInf 32 285 200 1 = rIL_upper2901ProjectionD8Device8_right := by decide +kernel
private theorem upper2901ProjectionD8Device8_right_0 : pluckerChunk 111 32 32 14 143 32 16 cML_upper2901ProjectionD8Device8_right rIL_upper2901ProjectionD8Device8_right 285 26 149 0 0 = (117348, 4090176) := by decide +kernel
private theorem upper2901ProjectionD8Device8_right_1 : pluckerChunk 111 32 32 14 143 32 16 cML_upper2901ProjectionD8Device8_right rIL_upper2901ProjectionD8Device8_right 285 26 123 117348 4090176 = (488499, 20197129) := by decide +kernel
private theorem upper2901ProjectionD8Device8_right_2 : pluckerChunk 111 32 32 14 143 32 16 cML_upper2901ProjectionD8Device8_right rIL_upper2901ProjectionD8Device8_right 285 26 97 488499 20197129 = (688504, 33682873) := by decide +kernel
private theorem upper2901ProjectionD8Device8_right_3 : pluckerChunk 111 32 32 14 143 32 16 cML_upper2901ProjectionD8Device8_right rIL_upper2901ProjectionD8Device8_right 285 26 71 688504 33682873 = (719399, 36438115) := by decide +kernel
private theorem upper2901ProjectionD8Device8_right_4 : pluckerChunk 111 32 32 14 143 32 16 cML_upper2901ProjectionD8Device8_right rIL_upper2901ProjectionD8Device8_right 285 26 45 719399 36438115 = (719399, 36438115) := by decide +kernel
private theorem upper2901ProjectionD8Device8_right_5 : pluckerChunk 111 32 32 14 143 32 16 cML_upper2901ProjectionD8Device8_right rIL_upper2901ProjectionD8Device8_right 285 26 19 719399 36438115 = (719399, 36438115) := by decide +kernel
private theorem upper2901ProjectionD8Device8_right_6 : pluckerChunk 111 32 32 14 143 32 16 cML_upper2901ProjectionD8Device8_right rIL_upper2901ProjectionD8Device8_right 285 19 0 719399 36438115 = (719399, 36438115) := by decide +kernel
private theorem upper2901ProjectionD8Device8_right : pluckerUGFast 111 32 32 14 143 32 = (719399, 36438115) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD8Device8_right root_upper2901ProjectionD8Device8_right cm_upper2901ProjectionD8Device8_right rl_upper2901ProjectionD8Device8_right
  rw [show 32 + 143 = 26 + 149 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device8_right_0]
  rw [show 149 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device8_right_1]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device8_right_2]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device8_right_3]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device8_right_4]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device8_right_5]
  exact upper2901ProjectionD8Device8_right_6
private def cML_upper2901ProjectionD8Device8_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 194, 207, 219, 230, 240, 249, 257, 264, 270, 275, 279, 282, 284]
private def rIL_upper2901ProjectionD8Device8_left : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269]
private theorem cMF_upper2901ProjectionD8Device8_left : cFastB 32 32 14 143 32 32 = 285 := by decide +kernel
private theorem root_upper2901ProjectionD8Device8_left : Nat.sqrt 285 = 16 := by decide +kernel
private theorem cm_upper2901ProjectionD8Device8_left : buildCMid 32 32 14 143 (nmin (111 + 1) 32) 0 = cML_upper2901ProjectionD8Device8_left := by decide +kernel
private theorem rl_upper2901ProjectionD8Device8_left : buildRInf 1 285 200 1 = rIL_upper2901ProjectionD8Device8_left := by decide +kernel
private theorem upper2901ProjectionD8Device8_left_0 : pluckerChunk 111 32 32 14 143 1 16 cML_upper2901ProjectionD8Device8_left rIL_upper2901ProjectionD8Device8_left 285 26 149 0 0 = (170947, 656802) := by decide +kernel
private theorem upper2901ProjectionD8Device8_left_1 : pluckerChunk 111 32 32 14 143 1 16 cML_upper2901ProjectionD8Device8_left rIL_upper2901ProjectionD8Device8_left 285 26 123 170947 656802 = (785120, 6566644) := by decide +kernel
private theorem upper2901ProjectionD8Device8_left_2 : pluckerChunk 111 32 32 14 143 1 16 cML_upper2901ProjectionD8Device8_left rIL_upper2901ProjectionD8Device8_left 285 26 97 785120 6566644 = (1265428, 21090031) := by decide +kernel
private theorem upper2901ProjectionD8Device8_left_3 : pluckerChunk 111 32 32 14 143 1 16 cML_upper2901ProjectionD8Device8_left rIL_upper2901ProjectionD8Device8_left 285 26 71 1265428 21090031 = (1553313, 37082046) := by decide +kernel
private theorem upper2901ProjectionD8Device8_left_4 : pluckerChunk 111 32 32 14 143 1 16 cML_upper2901ProjectionD8Device8_left rIL_upper2901ProjectionD8Device8_left 285 26 45 1553313 37082046 = (1653693, 45022727) := by decide +kernel
private theorem upper2901ProjectionD8Device8_left_5 : pluckerChunk 111 32 32 14 143 1 16 cML_upper2901ProjectionD8Device8_left rIL_upper2901ProjectionD8Device8_left 285 26 19 1653693 45022727 = (1657083, 45359511) := by decide +kernel
private theorem upper2901ProjectionD8Device8_left_6 : pluckerChunk 111 32 32 14 143 1 16 cML_upper2901ProjectionD8Device8_left rIL_upper2901ProjectionD8Device8_left 285 19 0 1657083 45359511 = (1657083, 45359511) := by decide +kernel
private theorem upper2901ProjectionD8Device8_left : pluckerUGFast 111 32 32 14 143 1 = (1657083, 45359511) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD8Device8_left root_upper2901ProjectionD8Device8_left cm_upper2901ProjectionD8Device8_left rl_upper2901ProjectionD8Device8_left
  rw [show 32 + 143 = 26 + 149 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device8_left_0]
  rw [show 149 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device8_left_1]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device8_left_2]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device8_left_3]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device8_left_4]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device8_left_5]
  exact upper2901ProjectionD8Device8_left_6
theorem upper2901ProjectionD8Device8_ok : proved 2901 3100 upper2901ProjectionD8Device8 := by
  change skewCheck 2901 3100 459 1 ⟨81,111,32,32,14,32,237⟩ = true
  exact skewCheck_of_vals upper2901ProjectionD8Device8_count upper2901ProjectionD8Device8_rank upper2901ProjectionD8Device8_left upper2901ProjectionD8Device8_right (by decide +kernel)

def upper2901ProjectionD8Device9 : Device := ⟨⟨94,128,40,40,17,20,92⟩, 201, 0⟩
private theorem upper2901ProjectionD8Device9_count : triStatsFast 128 40 40 17 = (47088, 3468348, 1204059) := by decide +kernel
private theorem upper2901ProjectionD8Device9_rank_0 : triRankChunk 94 40 40 17 70 59 0 = 351291 := by decide +kernel
private theorem upper2901ProjectionD8Device9_rank_1 : triRankChunk 94 40 40 17 59 0 351291 = 1294116 := by decide +kernel
private theorem upper2901ProjectionD8Device9_rank : triRankFastB 94 128 40 40 17 = 1294116 := by
  apply triRankFastB_of_chunk
  rw [show 128 + 1 = 70 + 59 by decide, triRankChunk_add, Nat.zero_add, upper2901ProjectionD8Device9_rank_0]
  exact upper2901ProjectionD8Device9_rank_1
private def cML_upper2901ProjectionD8Device9_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 296, 312, 327, 341, 354, 366, 377, 387, 396, 404, 411, 417, 422, 426, 429, 431]
private def rIL_upper2901ProjectionD8Device9_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 362, 394, 426]
private theorem cMF_upper2901ProjectionD8Device9_right : cFastB 40 40 17 168 40 40 = 432 := by decide +kernel
private theorem root_upper2901ProjectionD8Device9_right : Nat.sqrt 432 = 20 := by decide +kernel
private theorem cm_upper2901ProjectionD8Device9_right : buildCMid 40 40 17 168 (nmin (128 + 1) 40) 0 = cML_upper2901ProjectionD8Device9_right := by decide +kernel
private theorem rl_upper2901ProjectionD8Device9_right : buildRInf 20 432 200 1 = rIL_upper2901ProjectionD8Device9_right := by decide +kernel
private theorem upper2901ProjectionD8Device9_right_0 : pluckerChunk 128 40 40 17 168 20 20 cML_upper2901ProjectionD8Device9_right rIL_upper2901ProjectionD8Device9_right 432 26 182 0 0 = (167489, 3825905) := by decide +kernel
private theorem upper2901ProjectionD8Device9_right_1 : pluckerChunk 128 40 40 17 168 20 20 cML_upper2901ProjectionD8Device9_right rIL_upper2901ProjectionD8Device9_right 432 26 156 167489 3825905 = (941510, 25497997) := by decide +kernel
private theorem upper2901ProjectionD8Device9_right_2 : pluckerChunk 128 40 40 17 168 20 20 cML_upper2901ProjectionD8Device9_right rIL_upper2901ProjectionD8Device9_right 432 26 130 941510 25497997 = (1604302, 58236703) := by decide +kernel
private theorem upper2901ProjectionD8Device9_right_3 : pluckerChunk 128 40 40 17 168 20 20 cML_upper2901ProjectionD8Device9_right rIL_upper2901ProjectionD8Device9_right 432 26 104 1604302 58236703 = (1975062, 86016273) := by decide +kernel
private theorem upper2901ProjectionD8Device9_right_4 : pluckerChunk 128 40 40 17 168 20 20 cML_upper2901ProjectionD8Device9_right rIL_upper2901ProjectionD8Device9_right 432 26 78 1975062 86016273 = (2068431, 95207868) := by decide +kernel
private theorem upper2901ProjectionD8Device9_right_5 : pluckerChunk 128 40 40 17 168 20 20 cML_upper2901ProjectionD8Device9_right rIL_upper2901ProjectionD8Device9_right 432 26 52 2068431 95207868 = (2068481, 95214105) := by decide +kernel
private theorem upper2901ProjectionD8Device9_right_6 : pluckerChunk 128 40 40 17 168 20 20 cML_upper2901ProjectionD8Device9_right rIL_upper2901ProjectionD8Device9_right 432 26 26 2068481 95214105 = (2068481, 95214105) := by decide +kernel
private theorem upper2901ProjectionD8Device9_right_7 : pluckerChunk 128 40 40 17 168 20 20 cML_upper2901ProjectionD8Device9_right rIL_upper2901ProjectionD8Device9_right 432 26 0 2068481 95214105 = (2068481, 95214105) := by decide +kernel
private theorem upper2901ProjectionD8Device9_right : pluckerUGFast 128 40 40 17 168 20 = (2068481, 95214105) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD8Device9_right root_upper2901ProjectionD8Device9_right cm_upper2901ProjectionD8Device9_right rl_upper2901ProjectionD8Device9_right
  rw [show 40 + 168 = 26 + 182 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device9_right_0]
  rw [show 182 = 26 + 156 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device9_right_1]
  rw [show 156 = 26 + 130 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device9_right_2]
  rw [show 130 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device9_right_3]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device9_right_4]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device9_right_5]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device9_right_6]
  exact upper2901ProjectionD8Device9_right_7
private def cML_upper2901ProjectionD8Device9_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 296, 312, 327, 341, 354, 366, 377, 387, 396, 404, 411, 417, 422, 426, 429, 431]
private def rIL_upper2901ProjectionD8Device9_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342, 361, 380, 400, 420]
private theorem cMF_upper2901ProjectionD8Device9_left : cFastB 40 40 17 168 40 40 = 432 := by decide +kernel
private theorem root_upper2901ProjectionD8Device9_left : Nat.sqrt 432 = 20 := by decide +kernel
private theorem cm_upper2901ProjectionD8Device9_left : buildCMid 40 40 17 168 (nmin (128 + 1) 40) 0 = cML_upper2901ProjectionD8Device9_left := by decide +kernel
private theorem rl_upper2901ProjectionD8Device9_left : buildRInf 0 432 200 1 = rIL_upper2901ProjectionD8Device9_left := by decide +kernel
private theorem upper2901ProjectionD8Device9_left_0 : pluckerChunk 128 40 40 17 168 0 20 cML_upper2901ProjectionD8Device9_left rIL_upper2901ProjectionD8Device9_left 432 26 182 0 0 = (202069, 573425) := by decide +kernel
private theorem upper2901ProjectionD8Device9_left_1 : pluckerChunk 128 40 40 17 168 0 20 cML_upper2901ProjectionD8Device9_left rIL_upper2901ProjectionD8Device9_left 432 26 156 202069 573425 = (1181139, 6751577) := by decide +kernel
private theorem upper2901ProjectionD8Device9_left_2 : pluckerChunk 128 40 40 17 168 0 20 cML_upper2901ProjectionD8Device9_left rIL_upper2901ProjectionD8Device9_left 432 26 130 1181139 6751577 = (2174710, 26688879) := by decide +kernel
private theorem upper2901ProjectionD8Device9_left_3 : pluckerChunk 128 40 40 17 168 0 20 cML_upper2901ProjectionD8Device9_left rIL_upper2901ProjectionD8Device9_left 432 26 104 2174710 26688879 = (2890489, 58343052) := by decide +kernel
private theorem upper2901ProjectionD8Device9_left_4 : pluckerChunk 128 40 40 17 168 0 20 cML_upper2901ProjectionD8Device9_left rIL_upper2901ProjectionD8Device9_left 432 26 78 2890489 58343052 = (3314238, 87793492) := by decide +kernel
private theorem upper2901ProjectionD8Device9_left_5 : pluckerChunk 128 40 40 17 168 0 20 cML_upper2901ProjectionD8Device9_left rIL_upper2901ProjectionD8Device9_left 432 26 52 3314238 87793492 = (3460618, 101424482) := by decide +kernel
private theorem upper2901ProjectionD8Device9_left_6 : pluckerChunk 128 40 40 17 168 0 20 cML_upper2901ProjectionD8Device9_left rIL_upper2901ProjectionD8Device9_left 432 26 26 3460618 101424482 = (3466979, 102149761) := by decide +kernel
private theorem upper2901ProjectionD8Device9_left_7 : pluckerChunk 128 40 40 17 168 0 20 cML_upper2901ProjectionD8Device9_left rIL_upper2901ProjectionD8Device9_left 432 26 0 3466979 102149761 = (3466979, 102149761) := by decide +kernel
private theorem upper2901ProjectionD8Device9_left : pluckerUGFast 128 40 40 17 168 0 = (3466979, 102149761) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD8Device9_left root_upper2901ProjectionD8Device9_left cm_upper2901ProjectionD8Device9_left rl_upper2901ProjectionD8Device9_left
  rw [show 40 + 168 = 26 + 182 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device9_left_0]
  rw [show 182 = 26 + 156 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device9_left_1]
  rw [show 156 = 26 + 130 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device9_left_2]
  rw [show 130 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device9_left_3]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device9_left_4]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device9_left_5]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device9_left_6]
  exact upper2901ProjectionD8Device9_left_7
theorem upper2901ProjectionD8Device9_ok : proved 2901 3100 upper2901ProjectionD8Device9 := by
  change skewCheck 2901 3100 201 0 ⟨94,128,40,40,17,20,92⟩ = true
  exact skewCheck_of_vals upper2901ProjectionD8Device9_count upper2901ProjectionD8Device9_rank upper2901ProjectionD8Device9_left upper2901ProjectionD8Device9_right (by decide +kernel)

def upper2901ProjectionD8Device10 : Device := ⟨⟨69,94,29,29,12,10,65⟩, 229, 0⟩
private theorem upper2901ProjectionD8Device10_count : triStatsFast 94 29 29 12 = (18837, 1017120, 347282) := by decide +kernel
private theorem upper2901ProjectionD8Device10_rank_0 : triRankChunk 69 29 29 12 70 25 0 = 254120 := by decide +kernel
private theorem upper2901ProjectionD8Device10_rank_1 : triRankChunk 69 29 29 12 25 0 254120 = 382008 := by decide +kernel
private theorem upper2901ProjectionD8Device10_rank : triRankFastB 69 94 29 29 12 = 382008 := by
  apply triRankFastB_of_chunk
  rw [show 94 + 1 = 70 + 25 by decide, triRankChunk_add, Nat.zero_add, upper2901ProjectionD8Device10_rank_0]
  exact upper2901ProjectionD8Device10_rank_1
private def cML_upper2901ProjectionD8Device10_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_upper2901ProjectionD8Device10_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215]
private theorem cMF_upper2901ProjectionD8Device10_right : cFastB 29 29 12 123 29 29 = 234 := by decide +kernel
private theorem root_upper2901ProjectionD8Device10_right : Nat.sqrt 234 = 15 := by decide +kernel
private theorem cm_upper2901ProjectionD8Device10_right : buildCMid 29 29 12 123 (nmin (94 + 1) 29) 0 = cML_upper2901ProjectionD8Device10_right := by decide +kernel
private theorem rl_upper2901ProjectionD8Device10_right : buildRInf 10 234 200 1 = rIL_upper2901ProjectionD8Device10_right := by decide +kernel
private theorem upper2901ProjectionD8Device10_right_0 : pluckerChunk 94 29 29 12 123 10 15 cML_upper2901ProjectionD8Device10_right rIL_upper2901ProjectionD8Device10_right 234 26 126 0 0 = (125993, 1619295) := by decide +kernel
private theorem upper2901ProjectionD8Device10_right_1 : pluckerChunk 94 29 29 12 123 10 15 cML_upper2901ProjectionD8Device10_right rIL_upper2901ProjectionD8Device10_right 234 26 100 125993 1619295 = (467239, 9488251) := by decide +kernel
private theorem upper2901ProjectionD8Device10_right_2 : pluckerChunk 94 29 29 12 123 10 15 cML_upper2901ProjectionD8Device10_right rIL_upper2901ProjectionD8Device10_right 234 26 74 467239 9488251 = (656389, 18554386) := by decide +kernel
private theorem upper2901ProjectionD8Device10_right_3 : pluckerChunk 94 29 29 12 123 10 15 cML_upper2901ProjectionD8Device10_right rIL_upper2901ProjectionD8Device10_right 234 26 48 656389 18554386 = (697024, 21404993) := by decide +kernel
private theorem upper2901ProjectionD8Device10_right_4 : pluckerChunk 94 29 29 12 123 10 15 cML_upper2901ProjectionD8Device10_right rIL_upper2901ProjectionD8Device10_right 234 26 22 697024 21404993 = (697024, 21404993) := by decide +kernel
private theorem upper2901ProjectionD8Device10_right_5 : pluckerChunk 94 29 29 12 123 10 15 cML_upper2901ProjectionD8Device10_right rIL_upper2901ProjectionD8Device10_right 234 22 0 697024 21404993 = (697024, 21404993) := by decide +kernel
private theorem upper2901ProjectionD8Device10_right : pluckerUGFast 94 29 29 12 123 10 = (697024, 21404993) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD8Device10_right root_upper2901ProjectionD8Device10_right cm_upper2901ProjectionD8Device10_right rl_upper2901ProjectionD8Device10_right
  rw [show 29 + 123 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device10_right_0]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device10_right_1]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device10_right_2]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device10_right_3]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device10_right_4]
  exact upper2901ProjectionD8Device10_right_5
private def cML_upper2901ProjectionD8Device10_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_upper2901ProjectionD8Device10_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225]
private theorem cMF_upper2901ProjectionD8Device10_left : cFastB 29 29 12 123 29 29 = 234 := by decide +kernel
private theorem root_upper2901ProjectionD8Device10_left : Nat.sqrt 234 = 15 := by decide +kernel
private theorem cm_upper2901ProjectionD8Device10_left : buildCMid 29 29 12 123 (nmin (94 + 1) 29) 0 = cML_upper2901ProjectionD8Device10_left := by decide +kernel
private theorem rl_upper2901ProjectionD8Device10_left : buildRInf 0 234 200 1 = rIL_upper2901ProjectionD8Device10_left := by decide +kernel
private theorem upper2901ProjectionD8Device10_left_0 : pluckerChunk 94 29 29 12 123 0 15 cML_upper2901ProjectionD8Device10_left rIL_upper2901ProjectionD8Device10_left 234 26 126 0 0 = (143283, 408015) := by decide +kernel
private theorem upper2901ProjectionD8Device10_left_1 : pluckerChunk 94 29 29 12 123 0 15 cML_upper2901ProjectionD8Device10_left rIL_upper2901ProjectionD8Device10_left 234 26 100 143283 408015 = (569279, 4419557) := by decide +kernel
private theorem upper2901ProjectionD8Device10_left_2 : pluckerChunk 94 29 29 12 123 0 15 cML_upper2901ProjectionD8Device10_left rIL_upper2901ProjectionD8Device10_left 234 26 74 569279 4419557 = (863787, 13496122) := by decide +kernel
private theorem upper2901ProjectionD8Device10_left_3 : pluckerChunk 94 29 29 12 123 0 15 cML_upper2901ProjectionD8Device10_left rIL_upper2901ProjectionD8Device10_left 234 26 48 863787 13496122 = (1000452, 21061574) := by decide +kernel
private theorem upper2901ProjectionD8Device10_left_4 : pluckerChunk 94 29 29 12 123 0 15 cML_upper2901ProjectionD8Device10_left rIL_upper2901ProjectionD8Device10_left 234 26 22 1000452 21061574 = (1016577, 22284796) := by decide +kernel
private theorem upper2901ProjectionD8Device10_left_5 : pluckerChunk 94 29 29 12 123 0 15 cML_upper2901ProjectionD8Device10_left rIL_upper2901ProjectionD8Device10_left 234 22 0 1016577 22284796 = (1016577, 22284796) := by decide +kernel
private theorem upper2901ProjectionD8Device10_left : pluckerUGFast 94 29 29 12 123 0 = (1016577, 22284796) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD8Device10_left root_upper2901ProjectionD8Device10_left cm_upper2901ProjectionD8Device10_left rl_upper2901ProjectionD8Device10_left
  rw [show 29 + 123 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device10_left_0]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device10_left_1]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device10_left_2]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device10_left_3]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device10_left_4]
  exact upper2901ProjectionD8Device10_left_5
theorem upper2901ProjectionD8Device10_ok : proved 2901 3100 upper2901ProjectionD8Device10 := by
  change skewCheck 2901 3100 229 0 ⟨69,94,29,29,12,10,65⟩ = true
  exact skewCheck_of_vals upper2901ProjectionD8Device10_count upper2901ProjectionD8Device10_rank upper2901ProjectionD8Device10_left upper2901ProjectionD8Device10_right (by decide +kernel)

def upper2901ProjectionD8Device11 : Device := ⟨⟨49,67,20,20,8,4,57⟩, 229, 0⟩
private theorem upper2901ProjectionD8Device11_count : triStatsFast 67 20 20 8 = (6786, 260052, 85626) := by decide +kernel
private theorem upper2901ProjectionD8Device11_rank_0 : triRankChunk 49 20 20 8 68 0 0 = 98324 := by decide +kernel
private theorem upper2901ProjectionD8Device11_rank : triRankFastB 49 67 20 20 8 = 98324 := by
  apply triRankFastB_of_chunk
  exact upper2901ProjectionD8Device11_rank_0
private def cML_upper2901ProjectionD8Device11_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 89, 96, 102, 107, 111, 114, 116]
private def rIL_upper2901ProjectionD8Device11_right : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114]
private theorem cMF_upper2901ProjectionD8Device11_right : cFastB 20 20 8 87 20 20 = 117 := by decide +kernel
private theorem root_upper2901ProjectionD8Device11_right : Nat.sqrt 117 = 10 := by decide +kernel
private theorem cm_upper2901ProjectionD8Device11_right : buildCMid 20 20 8 87 (nmin (67 + 1) 20) 0 = cML_upper2901ProjectionD8Device11_right := by decide +kernel
private theorem rl_upper2901ProjectionD8Device11_right : buildRInf 4 117 200 1 = rIL_upper2901ProjectionD8Device11_right := by decide +kernel
private theorem upper2901ProjectionD8Device11_right_0 : pluckerChunk 67 20 20 8 87 4 10 cML_upper2901ProjectionD8Device11_right rIL_upper2901ProjectionD8Device11_right 117 26 81 0 0 = (79178, 601410) := by decide +kernel
private theorem upper2901ProjectionD8Device11_right_1 : pluckerChunk 67 20 20 8 87 4 10 cML_upper2901ProjectionD8Device11_right rIL_upper2901ProjectionD8Device11_right 117 26 55 79178 601410 = (180800, 2939247) := by decide +kernel
private theorem upper2901ProjectionD8Device11_right_2 : pluckerChunk 67 20 20 8 87 4 10 cML_upper2901ProjectionD8Device11_right rIL_upper2901ProjectionD8Device11_right 117 26 29 180800 2939247 = (206024, 4077469) := by decide +kernel
private theorem upper2901ProjectionD8Device11_right_3 : pluckerChunk 67 20 20 8 87 4 10 cML_upper2901ProjectionD8Device11_right rIL_upper2901ProjectionD8Device11_right 117 26 3 206024 4077469 = (206024, 4077469) := by decide +kernel
private theorem upper2901ProjectionD8Device11_right_4 : pluckerChunk 67 20 20 8 87 4 10 cML_upper2901ProjectionD8Device11_right rIL_upper2901ProjectionD8Device11_right 117 3 0 206024 4077469 = (206024, 4077469) := by decide +kernel
private theorem upper2901ProjectionD8Device11_right : pluckerUGFast 67 20 20 8 87 4 = (206024, 4077469) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD8Device11_right root_upper2901ProjectionD8Device11_right cm_upper2901ProjectionD8Device11_right rl_upper2901ProjectionD8Device11_right
  rw [show 20 + 87 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device11_right_0]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device11_right_1]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device11_right_2]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device11_right_3]
  exact upper2901ProjectionD8Device11_right_4
private def cML_upper2901ProjectionD8Device11_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 89, 96, 102, 107, 111, 114, 116]
private def rIL_upper2901ProjectionD8Device11_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110]
private theorem cMF_upper2901ProjectionD8Device11_left : cFastB 20 20 8 87 20 20 = 117 := by decide +kernel
private theorem root_upper2901ProjectionD8Device11_left : Nat.sqrt 117 = 10 := by decide +kernel
private theorem cm_upper2901ProjectionD8Device11_left : buildCMid 20 20 8 87 (nmin (67 + 1) 20) 0 = cML_upper2901ProjectionD8Device11_left := by decide +kernel
private theorem rl_upper2901ProjectionD8Device11_left : buildRInf 0 117 200 1 = rIL_upper2901ProjectionD8Device11_left := by decide +kernel
private theorem upper2901ProjectionD8Device11_left_0 : pluckerChunk 67 20 20 8 87 0 10 cML_upper2901ProjectionD8Device11_left rIL_upper2901ProjectionD8Device11_left 117 26 81 0 0 = (85945, 275064) := by decide +kernel
private theorem upper2901ProjectionD8Device11_left_1 : pluckerChunk 67 20 20 8 87 0 10 cML_upper2901ProjectionD8Device11_left rIL_upper2901ProjectionD8Device11_left 117 26 55 85945 275064 = (211034, 2229660) := by decide +kernel
private theorem upper2901ProjectionD8Device11_left_2 : pluckerChunk 67 20 20 8 87 0 10 cML_upper2901ProjectionD8Device11_left rIL_upper2901ProjectionD8Device11_left 117 26 29 211034 2229660 = (258449, 4073015) := by decide +kernel
private theorem upper2901ProjectionD8Device11_left_3 : pluckerChunk 67 20 20 8 87 0 10 cML_upper2901ProjectionD8Device11_left rIL_upper2901ProjectionD8Device11_left 117 26 3 258449 4073015 = (259884, 4156234) := by decide +kernel
private theorem upper2901ProjectionD8Device11_left_4 : pluckerChunk 67 20 20 8 87 0 10 cML_upper2901ProjectionD8Device11_left rIL_upper2901ProjectionD8Device11_left 117 3 0 259884 4156234 = (259884, 4156234) := by decide +kernel
private theorem upper2901ProjectionD8Device11_left : pluckerUGFast 67 20 20 8 87 0 = (259884, 4156234) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD8Device11_left root_upper2901ProjectionD8Device11_left cm_upper2901ProjectionD8Device11_left rl_upper2901ProjectionD8Device11_left
  rw [show 20 + 87 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device11_left_0]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device11_left_1]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device11_left_2]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device11_left_3]
  exact upper2901ProjectionD8Device11_left_4
theorem upper2901ProjectionD8Device11_ok : proved 2901 3100 upper2901ProjectionD8Device11 := by
  change skewCheck 2901 3100 229 0 ⟨49,67,20,20,8,4,57⟩ = true
  exact skewCheck_of_vals upper2901ProjectionD8Device11_count upper2901ProjectionD8Device11_rank upper2901ProjectionD8Device11_left upper2901ProjectionD8Device11_right (by decide +kernel)

def upper2901ProjectionD8Device12 : Device := ⟨⟨38,52,15,15,6,1,52⟩, 229, 0⟩
private theorem upper2901ProjectionD8Device12_count : triStatsFast 52 15 15 6 = (3185, 94325, 30037) := by decide +kernel
private theorem upper2901ProjectionD8Device12_rank_0 : triRankChunk 38 15 15 6 53 0 0 = 36134 := by decide +kernel
private theorem upper2901ProjectionD8Device12_rank : triRankFastB 38 52 15 15 6 = 36134 := by
  apply triRankFastB_of_chunk
  exact upper2901ProjectionD8Device12_rank_0
private def cML_upper2901ProjectionD8Device12_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 55, 60, 64, 67, 69]
private def rIL_upper2901ProjectionD8Device12_right : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69]
private theorem cMF_upper2901ProjectionD8Device12_right : cFastB 15 15 6 67 15 15 = 70 := by decide +kernel
private theorem root_upper2901ProjectionD8Device12_right : Nat.sqrt 70 = 8 := by decide +kernel
private theorem cm_upper2901ProjectionD8Device12_right : buildCMid 15 15 6 67 (nmin (52 + 1) 15) 0 = cML_upper2901ProjectionD8Device12_right := by decide +kernel
private theorem rl_upper2901ProjectionD8Device12_right : buildRInf 1 70 200 1 = rIL_upper2901ProjectionD8Device12_right := by decide +kernel
private theorem upper2901ProjectionD8Device12_right_0 : pluckerChunk 52 15 15 6 67 1 8 cML_upper2901ProjectionD8Device12_right rIL_upper2901ProjectionD8Device12_right 70 26 56 0 0 = (46278, 253471) := by decide +kernel
private theorem upper2901ProjectionD8Device12_right_1 : pluckerChunk 52 15 15 6 67 1 8 cML_upper2901ProjectionD8Device12_right rIL_upper2901ProjectionD8Device12_right 70 26 30 46278 253471 = (84133, 1085146) := by decide +kernel
private theorem upper2901ProjectionD8Device12_right_2 : pluckerChunk 52 15 15 6 67 1 8 cML_upper2901ProjectionD8Device12_right rIL_upper2901ProjectionD8Device12_right 70 26 4 84133 1085146 = (86716, 1191345) := by decide +kernel
private theorem upper2901ProjectionD8Device12_right_3 : pluckerChunk 52 15 15 6 67 1 8 cML_upper2901ProjectionD8Device12_right rIL_upper2901ProjectionD8Device12_right 70 4 0 86716 1191345 = (86716, 1191345) := by decide +kernel
private theorem upper2901ProjectionD8Device12_right : pluckerUGFast 52 15 15 6 67 1 = (86716, 1191345) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD8Device12_right root_upper2901ProjectionD8Device12_right cm_upper2901ProjectionD8Device12_right rl_upper2901ProjectionD8Device12_right
  rw [show 15 + 67 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device12_right_0]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device12_right_1]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device12_right_2]
  exact upper2901ProjectionD8Device12_right_3
private def cML_upper2901ProjectionD8Device12_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 55, 60, 64, 67, 69]
private def rIL_upper2901ProjectionD8Device12_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64]
private theorem cMF_upper2901ProjectionD8Device12_left : cFastB 15 15 6 67 15 15 = 70 := by decide +kernel
private theorem root_upper2901ProjectionD8Device12_left : Nat.sqrt 70 = 8 := by decide +kernel
private theorem cm_upper2901ProjectionD8Device12_left : buildCMid 15 15 6 67 (nmin (52 + 1) 15) 0 = cML_upper2901ProjectionD8Device12_left := by decide +kernel
private theorem rl_upper2901ProjectionD8Device12_left : buildRInf 0 70 200 1 = rIL_upper2901ProjectionD8Device12_left := by decide +kernel
private theorem upper2901ProjectionD8Device12_left_0 : pluckerChunk 52 15 15 6 67 0 8 cML_upper2901ProjectionD8Device12_left rIL_upper2901ProjectionD8Device12_left 70 26 56 0 0 = (47930, 196465) := by decide +kernel
private theorem upper2901ProjectionD8Device12_left_1 : pluckerChunk 52 15 15 6 67 0 8 cML_upper2901ProjectionD8Device12_left rIL_upper2901ProjectionD8Device12_left 70 26 30 47930 196465 = (90117, 1032963) := by decide +kernel
private theorem upper2901ProjectionD8Device12_left_2 : pluckerChunk 52 15 15 6 67 0 8 cML_upper2901ProjectionD8Device12_left rIL_upper2901ProjectionD8Device12_left 70 26 4 90117 1032963 = (94281, 1196578) := by decide +kernel
private theorem upper2901ProjectionD8Device12_left_3 : pluckerChunk 52 15 15 6 67 0 8 cML_upper2901ProjectionD8Device12_left rIL_upper2901ProjectionD8Device12_left 70 4 0 94281 1196578 = (94281, 1196578) := by decide +kernel
private theorem upper2901ProjectionD8Device12_left : pluckerUGFast 52 15 15 6 67 0 = (94281, 1196578) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD8Device12_left root_upper2901ProjectionD8Device12_left cm_upper2901ProjectionD8Device12_left rl_upper2901ProjectionD8Device12_left
  rw [show 15 + 67 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device12_left_0]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device12_left_1]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device12_left_2]
  exact upper2901ProjectionD8Device12_left_3
theorem upper2901ProjectionD8Device12_ok : proved 2901 3100 upper2901ProjectionD8Device12 := by
  change skewCheck 2901 3100 229 0 ⟨38,52,15,15,6,1,52⟩ = true
  exact skewCheck_of_vals upper2901ProjectionD8Device12_count upper2901ProjectionD8Device12_rank upper2901ProjectionD8Device12_left upper2901ProjectionD8Device12_right (by decide +kernel)


end Koala7039.Projection

end BundlePiece1

section BundlePiece2

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

def upper2901ProjectionD8Device13 : Device := ⟨⟨36,49,14,14,5,0,47⟩, 229, 0⟩
private theorem upper2901ProjectionD8Device13_count : triStatsFast 49 14 14 5 = (2580, 71905, 22335) := by decide +kernel
private theorem upper2901ProjectionD8Device13_rank_0 : triRankChunk 36 14 14 5 50 0 0 = 28020 := by decide +kernel
private theorem upper2901ProjectionD8Device13_rank : triRankFastB 36 49 14 14 5 = 28020 := by
  apply triRankFastB_of_chunk
  exact upper2901ProjectionD8Device13_rank_0
private def cML_upper2901ProjectionD8Device13_right : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 50, 54, 57, 59]
private def rIL_upper2901ProjectionD8Device13_right : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56]
private theorem cMF_upper2901ProjectionD8Device13_right : cFastB 14 14 5 63 14 14 = 60 := by decide +kernel
private theorem root_upper2901ProjectionD8Device13_right : Nat.sqrt 60 = 7 := by decide +kernel
private theorem cm_upper2901ProjectionD8Device13_right : buildCMid 14 14 5 63 (nmin (49 + 1) 14) 0 = cML_upper2901ProjectionD8Device13_right := by decide +kernel
private theorem rl_upper2901ProjectionD8Device13_right : buildRInf 0 60 200 1 = rIL_upper2901ProjectionD8Device13_right := by decide +kernel
private theorem upper2901ProjectionD8Device13_right_0 : pluckerChunk 49 14 14 5 63 0 7 cML_upper2901ProjectionD8Device13_right rIL_upper2901ProjectionD8Device13_right 60 26 51 0 0 = (39963, 177812) := by decide +kernel
private theorem upper2901ProjectionD8Device13_right_1 : pluckerChunk 49 14 14 5 63 0 7 cML_upper2901ProjectionD8Device13_right rIL_upper2901ProjectionD8Device13_right 60 26 25 39963 177812 = (70178, 802479) := by decide +kernel
private theorem upper2901ProjectionD8Device13_right_2 : pluckerChunk 49 14 14 5 63 0 7 cML_upper2901ProjectionD8Device13_right rIL_upper2901ProjectionD8Device13_right 60 25 0 70178 802479 = (71782, 865907) := by decide +kernel
private theorem upper2901ProjectionD8Device13_right : pluckerUGFast 49 14 14 5 63 0 = (71782, 865907) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD8Device13_right root_upper2901ProjectionD8Device13_right cm_upper2901ProjectionD8Device13_right rl_upper2901ProjectionD8Device13_right
  rw [show 14 + 63 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device13_right_0]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device13_right_1]
  exact upper2901ProjectionD8Device13_right_2
private def cML_upper2901ProjectionD8Device13_left : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 50, 54, 57, 59]
private def rIL_upper2901ProjectionD8Device13_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56]
private theorem cMF_upper2901ProjectionD8Device13_left : cFastB 14 14 5 63 14 14 = 60 := by decide +kernel
private theorem root_upper2901ProjectionD8Device13_left : Nat.sqrt 60 = 7 := by decide +kernel
private theorem cm_upper2901ProjectionD8Device13_left : buildCMid 14 14 5 63 (nmin (49 + 1) 14) 0 = cML_upper2901ProjectionD8Device13_left := by decide +kernel
private theorem rl_upper2901ProjectionD8Device13_left : buildRInf 0 60 200 1 = rIL_upper2901ProjectionD8Device13_left := by decide +kernel
private theorem upper2901ProjectionD8Device13_left_0 : pluckerChunk 49 14 14 5 63 0 7 cML_upper2901ProjectionD8Device13_left rIL_upper2901ProjectionD8Device13_left 60 26 51 0 0 = (39963, 177812) := by decide +kernel
private theorem upper2901ProjectionD8Device13_left_1 : pluckerChunk 49 14 14 5 63 0 7 cML_upper2901ProjectionD8Device13_left rIL_upper2901ProjectionD8Device13_left 60 26 25 39963 177812 = (70178, 802479) := by decide +kernel
private theorem upper2901ProjectionD8Device13_left_2 : pluckerChunk 49 14 14 5 63 0 7 cML_upper2901ProjectionD8Device13_left rIL_upper2901ProjectionD8Device13_left 60 25 0 70178 802479 = (71782, 865907) := by decide +kernel
private theorem upper2901ProjectionD8Device13_left : pluckerUGFast 49 14 14 5 63 0 = (71782, 865907) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD8Device13_left root_upper2901ProjectionD8Device13_left cm_upper2901ProjectionD8Device13_left rl_upper2901ProjectionD8Device13_left
  rw [show 14 + 63 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device13_left_0]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device13_left_1]
  exact upper2901ProjectionD8Device13_left_2
theorem upper2901ProjectionD8Device13_ok : proved 2901 3100 upper2901ProjectionD8Device13 := by
  change skewCheck 2901 3100 229 0 ⟨36,49,14,14,5,0,47⟩ = true
  exact skewCheck_of_vals upper2901ProjectionD8Device13_count upper2901ProjectionD8Device13_rank upper2901ProjectionD8Device13_left upper2901ProjectionD8Device13_right (by decide +kernel)

def upper2901ProjectionD8Device14 : Device := ⟨⟨32,44,12,12,4,0,80⟩, 229, 0⟩
private theorem upper2901ProjectionD8Device14_count : triStatsFast 44 12 12 4 = (1755, 43680, 12870) := by decide +kernel
private theorem upper2901ProjectionD8Device14_rank_0 : triRankChunk 32 12 12 4 45 0 0 = 16900 := by decide +kernel
private theorem upper2901ProjectionD8Device14_rank : triRankFastB 32 44 12 12 4 = 16900 := by
  apply triRankFastB_of_chunk
  exact upper2901ProjectionD8Device14_rank_0
private def cML_upper2901ProjectionD8Device14_right : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 35, 39, 42, 44]
private def rIL_upper2901ProjectionD8Device14_right : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42]
private theorem cMF_upper2901ProjectionD8Device14_right : cFastB 12 12 4 56 12 12 = 45 := by decide +kernel
private theorem root_upper2901ProjectionD8Device14_right : Nat.sqrt 45 = 6 := by decide +kernel
private theorem cm_upper2901ProjectionD8Device14_right : buildCMid 12 12 4 56 (nmin (44 + 1) 12) 0 = cML_upper2901ProjectionD8Device14_right := by decide +kernel
private theorem rl_upper2901ProjectionD8Device14_right : buildRInf 0 45 200 1 = rIL_upper2901ProjectionD8Device14_right := by decide +kernel
private theorem upper2901ProjectionD8Device14_right_0 : pluckerChunk 44 12 12 4 56 0 6 cML_upper2901ProjectionD8Device14_right rIL_upper2901ProjectionD8Device14_right 45 26 42 0 0 = (28153, 144652) := by decide +kernel
private theorem upper2901ProjectionD8Device14_right_1 : pluckerChunk 44 12 12 4 56 0 6 cML_upper2901ProjectionD8Device14_right rIL_upper2901ProjectionD8Device14_right 45 26 16 28153 144652 = (43480, 478158) := by decide +kernel
private theorem upper2901ProjectionD8Device14_right_2 : pluckerChunk 44 12 12 4 56 0 6 cML_upper2901ProjectionD8Device14_right rIL_upper2901ProjectionD8Device14_right 45 16 0 43480 478158 = (43569, 481753) := by decide +kernel
private theorem upper2901ProjectionD8Device14_right : pluckerUGFast 44 12 12 4 56 0 = (43569, 481753) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD8Device14_right root_upper2901ProjectionD8Device14_right cm_upper2901ProjectionD8Device14_right rl_upper2901ProjectionD8Device14_right
  rw [show 12 + 56 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device14_right_0]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device14_right_1]
  exact upper2901ProjectionD8Device14_right_2
private def cML_upper2901ProjectionD8Device14_left : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 35, 39, 42, 44]
private def rIL_upper2901ProjectionD8Device14_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42]
private theorem cMF_upper2901ProjectionD8Device14_left : cFastB 12 12 4 56 12 12 = 45 := by decide +kernel
private theorem root_upper2901ProjectionD8Device14_left : Nat.sqrt 45 = 6 := by decide +kernel
private theorem cm_upper2901ProjectionD8Device14_left : buildCMid 12 12 4 56 (nmin (44 + 1) 12) 0 = cML_upper2901ProjectionD8Device14_left := by decide +kernel
private theorem rl_upper2901ProjectionD8Device14_left : buildRInf 0 45 200 1 = rIL_upper2901ProjectionD8Device14_left := by decide +kernel
private theorem upper2901ProjectionD8Device14_left_0 : pluckerChunk 44 12 12 4 56 0 6 cML_upper2901ProjectionD8Device14_left rIL_upper2901ProjectionD8Device14_left 45 26 42 0 0 = (28153, 144652) := by decide +kernel
private theorem upper2901ProjectionD8Device14_left_1 : pluckerChunk 44 12 12 4 56 0 6 cML_upper2901ProjectionD8Device14_left rIL_upper2901ProjectionD8Device14_left 45 26 16 28153 144652 = (43480, 478158) := by decide +kernel
private theorem upper2901ProjectionD8Device14_left_2 : pluckerChunk 44 12 12 4 56 0 6 cML_upper2901ProjectionD8Device14_left rIL_upper2901ProjectionD8Device14_left 45 16 0 43480 478158 = (43569, 481753) := by decide +kernel
private theorem upper2901ProjectionD8Device14_left : pluckerUGFast 44 12 12 4 56 0 = (43569, 481753) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD8Device14_left root_upper2901ProjectionD8Device14_left cm_upper2901ProjectionD8Device14_left rl_upper2901ProjectionD8Device14_left
  rw [show 12 + 56 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device14_left_0]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device14_left_1]
  exact upper2901ProjectionD8Device14_left_2
theorem upper2901ProjectionD8Device14_ok : proved 2901 3100 upper2901ProjectionD8Device14 := by
  change skewCheck 2901 3100 229 0 ⟨32,44,12,12,4,0,80⟩ = true
  exact skewCheck_of_vals upper2901ProjectionD8Device14_count upper2901ProjectionD8Device14_rank upper2901ProjectionD8Device14_left upper2901ProjectionD8Device14_right (by decide +kernel)

def upper2901ProjectionD8Device15 : Device := ⟨⟨28,38,11,11,4,0,176⟩, 229, 0⟩
private theorem upper2901ProjectionD8Device15_count : triStatsFast 38 11 11 4 = (1340, 29000, 9090) := by decide +kernel
private theorem upper2901ProjectionD8Device15_rank_0 : triRankChunk 28 11 11 4 39 0 0 = 11410 := by decide +kernel
private theorem upper2901ProjectionD8Device15_rank : triRankFastB 28 38 11 11 4 = 11410 := by
  apply triRankFastB_of_chunk
  exact upper2901ProjectionD8Device15_rank_0
private def cML_upper2901ProjectionD8Device15_right : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 34, 37, 39]
private def rIL_upper2901ProjectionD8Device15_right : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36]
private theorem cMF_upper2901ProjectionD8Device15_right : cFastB 11 11 4 49 11 11 = 40 := by decide +kernel
private theorem root_upper2901ProjectionD8Device15_right : Nat.sqrt 40 = 6 := by decide +kernel
private theorem cm_upper2901ProjectionD8Device15_right : buildCMid 11 11 4 49 (nmin (38 + 1) 11) 0 = cML_upper2901ProjectionD8Device15_right := by decide +kernel
private theorem rl_upper2901ProjectionD8Device15_right : buildRInf 0 40 200 1 = rIL_upper2901ProjectionD8Device15_right := by decide +kernel
private theorem upper2901ProjectionD8Device15_right_0 : pluckerChunk 38 11 11 4 49 0 6 cML_upper2901ProjectionD8Device15_right rIL_upper2901ProjectionD8Device15_right 40 26 34 0 0 = (21211, 113725) := by decide +kernel
private theorem upper2901ProjectionD8Device15_right_1 : pluckerChunk 38 11 11 4 49 0 6 cML_upper2901ProjectionD8Device15_right rIL_upper2901ProjectionD8Device15_right 40 26 8 21211 113725 = (28968, 274452) := by decide +kernel
private theorem upper2901ProjectionD8Device15_right_2 : pluckerChunk 38 11 11 4 49 0 6 cML_upper2901ProjectionD8Device15_right rIL_upper2901ProjectionD8Device15_right 40 8 0 28968 274452 = (28968, 274452) := by decide +kernel
private theorem upper2901ProjectionD8Device15_right : pluckerUGFast 38 11 11 4 49 0 = (28968, 274452) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD8Device15_right root_upper2901ProjectionD8Device15_right cm_upper2901ProjectionD8Device15_right rl_upper2901ProjectionD8Device15_right
  rw [show 11 + 49 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device15_right_0]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device15_right_1]
  exact upper2901ProjectionD8Device15_right_2
private def cML_upper2901ProjectionD8Device15_left : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 34, 37, 39]
private def rIL_upper2901ProjectionD8Device15_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36]
private theorem cMF_upper2901ProjectionD8Device15_left : cFastB 11 11 4 49 11 11 = 40 := by decide +kernel
private theorem root_upper2901ProjectionD8Device15_left : Nat.sqrt 40 = 6 := by decide +kernel
private theorem cm_upper2901ProjectionD8Device15_left : buildCMid 11 11 4 49 (nmin (38 + 1) 11) 0 = cML_upper2901ProjectionD8Device15_left := by decide +kernel
private theorem rl_upper2901ProjectionD8Device15_left : buildRInf 0 40 200 1 = rIL_upper2901ProjectionD8Device15_left := by decide +kernel
private theorem upper2901ProjectionD8Device15_left_0 : pluckerChunk 38 11 11 4 49 0 6 cML_upper2901ProjectionD8Device15_left rIL_upper2901ProjectionD8Device15_left 40 26 34 0 0 = (21211, 113725) := by decide +kernel
private theorem upper2901ProjectionD8Device15_left_1 : pluckerChunk 38 11 11 4 49 0 6 cML_upper2901ProjectionD8Device15_left rIL_upper2901ProjectionD8Device15_left 40 26 8 21211 113725 = (28968, 274452) := by decide +kernel
private theorem upper2901ProjectionD8Device15_left_2 : pluckerChunk 38 11 11 4 49 0 6 cML_upper2901ProjectionD8Device15_left rIL_upper2901ProjectionD8Device15_left 40 8 0 28968 274452 = (28968, 274452) := by decide +kernel
private theorem upper2901ProjectionD8Device15_left : pluckerUGFast 38 11 11 4 49 0 = (28968, 274452) := by
  apply pluckerUGFast_of_chunk cMF_upper2901ProjectionD8Device15_left root_upper2901ProjectionD8Device15_left cm_upper2901ProjectionD8Device15_left rl_upper2901ProjectionD8Device15_left
  rw [show 11 + 49 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device15_left_0]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, upper2901ProjectionD8Device15_left_1]
  exact upper2901ProjectionD8Device15_left_2
theorem upper2901ProjectionD8Device15_ok : proved 2901 3100 upper2901ProjectionD8Device15 := by
  change skewCheck 2901 3100 229 0 ⟨28,38,11,11,4,0,176⟩ = true
  exact skewCheck_of_vals upper2901ProjectionD8Device15_count upper2901ProjectionD8Device15_rank upper2901ProjectionD8Device15_left upper2901ProjectionD8Device15_right (by decide +kernel)


end Koala7039.Projection

end BundlePiece2
