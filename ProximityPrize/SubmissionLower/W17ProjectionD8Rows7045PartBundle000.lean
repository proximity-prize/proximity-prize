import ProximityPrize.SubmissionLower.Device7039

section BundlePiece0

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

def w17ProjectionD8Device1 : Device := ⟨⟨102,140,39,39,16,23,397⟩, 25000000, 16⟩
private theorem w17ProjectionD8Device1_count : triStatsFast 140 39 39 16 = (49572, 3938696, 1234744) := by decide +kernel
private theorem w17ProjectionD8Device1_rank_0 : triRankChunk 102 39 39 16 70 71 0 = 273595 := by decide +kernel
private theorem w17ProjectionD8Device1_rank_1 : triRankChunk 102 39 39 16 70 1 273595 = 1491206 := by decide +kernel
private theorem w17ProjectionD8Device1_rank_2 : triRankChunk 102 39 39 16 1 0 1491206 = 1491308 := by decide +kernel
private theorem w17ProjectionD8Device1_rank : triRankFastB 102 140 39 39 16 = 1491308 := by
  apply triRankFastB_of_chunk
  rw [show 140 + 1 = 70 + 71 by decide, triRankChunk_add, Nat.zero_add, w17ProjectionD8Device1_rank_0]
  rw [show 71 = 70 + 1 by decide, triRankChunk_add, Nat.zero_add, w17ProjectionD8Device1_rank_1]
  exact w17ProjectionD8Device1_rank_2
private def cML_w17ProjectionD8Device1_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 272, 288, 303, 317, 330, 342, 353, 363, 372, 380, 387, 393, 398, 402, 405, 407]
private def rIL_w17ProjectionD8Device1_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397]
private theorem cMF_w17ProjectionD8Device1_right : cFastB 39 39 16 179 39 39 = 408 := by decide +kernel
private theorem root_w17ProjectionD8Device1_right : Nat.sqrt 408 = 20 := by decide +kernel
private theorem cm_w17ProjectionD8Device1_right : buildCMid 39 39 16 179 (nmin (140 + 1) 39) 0 = cML_w17ProjectionD8Device1_right := by decide +kernel
private theorem rl_w17ProjectionD8Device1_right : buildRInf 23 408 200 1 = rIL_w17ProjectionD8Device1_right := by decide +kernel
private theorem w17ProjectionD8Device1_right_0 : pluckerChunk 140 39 39 16 179 23 20 cML_w17ProjectionD8Device1_right rIL_w17ProjectionD8Device1_right 408 26 192 0 0 = (183050, 4730060) := by decide +kernel
private theorem w17ProjectionD8Device1_right_1 : pluckerChunk 140 39 39 16 179 23 20 cML_w17ProjectionD8Device1_right rIL_w17ProjectionD8Device1_right 408 26 166 183050 4730060 = (1012014, 30788233) := by decide +kernel
private theorem w17ProjectionD8Device1_right_2 : pluckerChunk 140 39 39 16 179 23 20 cML_w17ProjectionD8Device1_right rIL_w17ProjectionD8Device1_right 408 26 140 1012014 30788233 = (1728522, 69070269) := by decide +kernel
private theorem w17ProjectionD8Device1_right_3 : pluckerChunk 140 39 39 16 179 23 20 cML_w17ProjectionD8Device1_right rIL_w17ProjectionD8Device1_right 408 26 114 1728522 69070269 = (2169222, 103929041) := by decide +kernel
private theorem w17ProjectionD8Device1_right_4 : pluckerChunk 140 39 39 16 179 23 20 cML_w17ProjectionD8Device1_right rIL_w17ProjectionD8Device1_right 408 26 88 2169222 103929041 = (2335899, 121218547) := by decide +kernel
private theorem w17ProjectionD8Device1_right_5 : pluckerChunk 140 39 39 16 179 23 20 cML_w17ProjectionD8Device1_right rIL_w17ProjectionD8Device1_right 408 26 62 2335899 121218547 = (2341584, 121936171) := by decide +kernel
private theorem w17ProjectionD8Device1_right_6 : pluckerChunk 140 39 39 16 179 23 20 cML_w17ProjectionD8Device1_right rIL_w17ProjectionD8Device1_right 408 26 36 2341584 121936171 = (2341584, 121936171) := by decide +kernel
private theorem w17ProjectionD8Device1_right_7 : pluckerChunk 140 39 39 16 179 23 20 cML_w17ProjectionD8Device1_right rIL_w17ProjectionD8Device1_right 408 26 10 2341584 121936171 = (2341584, 121936171) := by decide +kernel
private theorem w17ProjectionD8Device1_right_8 : pluckerChunk 140 39 39 16 179 23 20 cML_w17ProjectionD8Device1_right rIL_w17ProjectionD8Device1_right 408 10 0 2341584 121936171 = (2341584, 121936171) := by decide +kernel
private theorem w17ProjectionD8Device1_right : pluckerUGFast 140 39 39 16 179 23 = (2341584, 121936171) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD8Device1_right root_w17ProjectionD8Device1_right cm_w17ProjectionD8Device1_right rl_w17ProjectionD8Device1_right
  rw [show 39 + 179 = 26 + 192 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD8Device1_right_0]
  rw [show 192 = 26 + 166 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD8Device1_right_1]
  rw [show 166 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD8Device1_right_2]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD8Device1_right_3]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD8Device1_right_4]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD8Device1_right_5]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD8Device1_right_6]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD8Device1_right_7]
  exact w17ProjectionD8Device1_right_8
private def cML_w17ProjectionD8Device1_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 272, 288, 303, 317, 330, 342, 353, 363, 372, 380, 387, 393, 398, 402, 405, 407]
private def rIL_w17ProjectionD8Device1_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404]
private theorem cMF_w17ProjectionD8Device1_left : cFastB 39 39 16 179 39 39 = 408 := by decide +kernel
private theorem root_w17ProjectionD8Device1_left : Nat.sqrt 408 = 20 := by decide +kernel
private theorem cm_w17ProjectionD8Device1_left : buildCMid 39 39 16 179 (nmin (140 + 1) 39) 0 = cML_w17ProjectionD8Device1_left := by decide +kernel
private theorem rl_w17ProjectionD8Device1_left : buildRInf 16 408 200 1 = rIL_w17ProjectionD8Device1_left := by decide +kernel
private theorem w17ProjectionD8Device1_left_0 : pluckerChunk 140 39 39 16 179 16 20 cML_w17ProjectionD8Device1_left rIL_w17ProjectionD8Device1_left 408 26 192 0 0 = (195153, 3676413) := by decide +kernel
private theorem w17ProjectionD8Device1_left_1 : pluckerChunk 140 39 39 16 179 16 20 cML_w17ProjectionD8Device1_left rIL_w17ProjectionD8Device1_left 408 26 166 195153 3676413 = (1088358, 25444365) := by decide +kernel
private theorem w17ProjectionD8Device1_left_2 : pluckerChunk 140 39 39 16 179 16 20 cML_w17ProjectionD8Device1_left rIL_w17ProjectionD8Device1_left 408 26 140 1088358 25444365 = (1880682, 62144717) := by decide +kernel
private theorem w17ProjectionD8Device1_left_3 : pluckerChunk 140 39 39 16 179 16 20 cML_w17ProjectionD8Device1_left rIL_w17ProjectionD8Device1_left 408 26 114 1880682 62144717 = (2397198, 99364237) := by decide +kernel
private theorem w17ProjectionD8Device1_left_4 : pluckerChunk 140 39 39 16 179 16 20 cML_w17ProjectionD8Device1_left rIL_w17ProjectionD8Device1_left 408 26 88 2397198 99364237 = (2637987, 122768694) := by decide +kernel
private theorem w17ProjectionD8Device1_left_5 : pluckerChunk 140 39 39 16 179 16 20 cML_w17ProjectionD8Device1_left rIL_w17ProjectionD8Device1_left 408 26 62 2637987 122768694 = (2663592, 125824325) := by decide +kernel
private theorem w17ProjectionD8Device1_left_6 : pluckerChunk 140 39 39 16 179 16 20 cML_w17ProjectionD8Device1_left rIL_w17ProjectionD8Device1_left 408 26 36 2663592 125824325 = (2663592, 125824325) := by decide +kernel
private theorem w17ProjectionD8Device1_left_7 : pluckerChunk 140 39 39 16 179 16 20 cML_w17ProjectionD8Device1_left rIL_w17ProjectionD8Device1_left 408 26 10 2663592 125824325 = (2663592, 125824325) := by decide +kernel
private theorem w17ProjectionD8Device1_left_8 : pluckerChunk 140 39 39 16 179 16 20 cML_w17ProjectionD8Device1_left rIL_w17ProjectionD8Device1_left 408 10 0 2663592 125824325 = (2663592, 125824325) := by decide +kernel
private theorem w17ProjectionD8Device1_left : pluckerUGFast 140 39 39 16 179 16 = (2663592, 125824325) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD8Device1_left root_w17ProjectionD8Device1_left cm_w17ProjectionD8Device1_left rl_w17ProjectionD8Device1_left
  rw [show 39 + 179 = 26 + 192 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD8Device1_left_0]
  rw [show 192 = 26 + 166 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD8Device1_left_1]
  rw [show 166 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD8Device1_left_2]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD8Device1_left_3]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD8Device1_left_4]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD8Device1_left_5]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD8Device1_left_6]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD8Device1_left_7]
  exact w17ProjectionD8Device1_left_8
theorem w17ProjectionD8Device1_ok : proved 2751 2900 w17ProjectionD8Device1 := by
  change skewCheck 2751 2900 25000000 16 ⟨102,140,39,39,16,23,397⟩ = true
  exact skewCheck_of_vals w17ProjectionD8Device1_count w17ProjectionD8Device1_rank w17ProjectionD8Device1_left w17ProjectionD8Device1_right (by decide +kernel)

def w17ProjectionD8Device2 : Device := ⟨⟨89,122,35,35,12,8,124⟩, 8500000, 12⟩
private theorem w17ProjectionD8Device2_count : triStatsFast 122 35 35 12 = (32916, 2286232, 715806) := by decide +kernel
private theorem w17ProjectionD8Device2_rank_0 : triRankChunk 89 35 35 12 70 53 0 = 252797 := by decide +kernel
private theorem w17ProjectionD8Device2_rank_1 : triRankChunk 89 35 35 12 53 0 252797 = 863329 := by decide +kernel
private theorem w17ProjectionD8Device2_rank : triRankFastB 89 122 35 35 12 = 863329 := by
  apply triRankFastB_of_chunk
  rw [show 122 + 1 = 70 + 53 by decide, triRankChunk_add, Nat.zero_add, w17ProjectionD8Device2_rank_0]
  exact w17ProjectionD8Device2_rank_1
private def cML_w17ProjectionD8Device2_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 195, 208, 221, 234, 246, 257, 267, 276, 284, 291, 297, 302, 306, 309, 311]
private def rIL_w17ProjectionD8Device2_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292]
private theorem cMF_w17ProjectionD8Device2_right : cFastB 35 35 12 157 35 35 = 312 := by decide +kernel
private theorem root_w17ProjectionD8Device2_right : Nat.sqrt 312 = 17 := by decide +kernel
private theorem cm_w17ProjectionD8Device2_right : buildCMid 35 35 12 157 (nmin (122 + 1) 35) 0 = cML_w17ProjectionD8Device2_right := by decide +kernel
private theorem rl_w17ProjectionD8Device2_right : buildRInf 8 312 200 1 = rIL_w17ProjectionD8Device2_right := by decide +kernel
private theorem w17ProjectionD8Device2_right_0 : pluckerChunk 122 35 35 12 157 8 17 cML_w17ProjectionD8Device2_right rIL_w17ProjectionD8Device2_right 312 26 166 0 0 = (177863, 1928219) := by decide +kernel
private theorem w17ProjectionD8Device2_right_1 : pluckerChunk 122 35 35 12 157 8 17 cML_w17ProjectionD8Device2_right rIL_w17ProjectionD8Device2_right 312 26 140 177863 1928219 = (840991, 13790619) := by decide +kernel
private theorem w17ProjectionD8Device2_right_2 : pluckerChunk 122 35 35 12 157 8 17 cML_w17ProjectionD8Device2_right rIL_w17ProjectionD8Device2_right 312 26 114 840991 13790619 = (1359275, 35008595) := by decide +kernel
private theorem w17ProjectionD8Device2_right_3 : pluckerChunk 122 35 35 12 157 8 17 cML_w17ProjectionD8Device2_right rIL_w17ProjectionD8Device2_right 312 26 88 1359275 35008595 = (1666647, 55442411) := by decide +kernel
private theorem w17ProjectionD8Device2_right_4 : pluckerChunk 122 35 35 12 157 8 17 cML_w17ProjectionD8Device2_right rIL_w17ProjectionD8Device2_right 312 26 62 1666647 55442411 = (1767077, 64522861) := by decide +kernel
private theorem w17ProjectionD8Device2_right_5 : pluckerChunk 122 35 35 12 157 8 17 cML_w17ProjectionD8Device2_right rIL_w17ProjectionD8Device2_right 312 26 36 1767077 64522861 = (1768711, 64706634) := by decide +kernel
private theorem w17ProjectionD8Device2_right_6 : pluckerChunk 122 35 35 12 157 8 17 cML_w17ProjectionD8Device2_right rIL_w17ProjectionD8Device2_right 312 26 10 1768711 64706634 = (1768711, 64706634) := by decide +kernel
private theorem w17ProjectionD8Device2_right_7 : pluckerChunk 122 35 35 12 157 8 17 cML_w17ProjectionD8Device2_right rIL_w17ProjectionD8Device2_right 312 10 0 1768711 64706634 = (1768711, 64706634) := by decide +kernel
private theorem w17ProjectionD8Device2_right : pluckerUGFast 122 35 35 12 157 8 = (1768711, 64706634) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD8Device2_right root_w17ProjectionD8Device2_right cm_w17ProjectionD8Device2_right rl_w17ProjectionD8Device2_right
  rw [show 35 + 157 = 26 + 166 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD8Device2_right_0]
  rw [show 166 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD8Device2_right_1]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD8Device2_right_2]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD8Device2_right_3]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD8Device2_right_4]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD8Device2_right_5]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD8Device2_right_6]
  exact w17ProjectionD8Device2_right_7
private def cML_w17ProjectionD8Device2_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 195, 208, 221, 234, 246, 257, 267, 276, 284, 291, 297, 302, 306, 309, 311]
private def rIL_w17ProjectionD8Device2_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295]
private theorem cMF_w17ProjectionD8Device2_left : cFastB 35 35 12 157 35 35 = 312 := by decide +kernel
private theorem root_w17ProjectionD8Device2_left : Nat.sqrt 312 = 17 := by decide +kernel
private theorem cm_w17ProjectionD8Device2_left : buildCMid 35 35 12 157 (nmin (122 + 1) 35) 0 = cML_w17ProjectionD8Device2_left := by decide +kernel
private theorem rl_w17ProjectionD8Device2_left : buildRInf 12 312 200 1 = rIL_w17ProjectionD8Device2_left := by decide +kernel
private theorem w17ProjectionD8Device2_left_0 : pluckerChunk 122 35 35 12 157 12 17 cML_w17ProjectionD8Device2_left rIL_w17ProjectionD8Device2_left 312 26 166 0 0 = (170947, 2537219) := by decide +kernel
private theorem w17ProjectionD8Device2_left_1 : pluckerChunk 122 35 35 12 157 12 17 cML_w17ProjectionD8Device2_left rIL_w17ProjectionD8Device2_left 312 26 140 170947 2537219 = (800363, 16587923) := by decide +kernel
private theorem w17ProjectionD8Device2_left_2 : pluckerChunk 122 35 35 12 157 12 17 cML_w17ProjectionD8Device2_left rIL_w17ProjectionD8Device2_left 312 26 114 800363 16587923 = (1278295, 38538033) := by decide +kernel
private theorem w17ProjectionD8Device2_left_3 : pluckerChunk 122 35 35 12 157 12 17 cML_w17ProjectionD8Device2_left rIL_w17ProjectionD8Device2_left 312 26 88 1278295 38538033 = (1545315, 57605679) := by decide +kernel
private theorem w17ProjectionD8Device2_left_4 : pluckerChunk 122 35 35 12 157 12 17 cML_w17ProjectionD8Device2_left rIL_w17ProjectionD8Device2_left 312 26 62 1545315 57605679 = (1611297, 63847003) := by decide +kernel
private theorem w17ProjectionD8Device2_left_5 : pluckerChunk 122 35 35 12 157 12 17 cML_w17ProjectionD8Device2_left rIL_w17ProjectionD8Device2_left 312 26 36 1611297 63847003 = (1611314, 63849041) := by decide +kernel
private theorem w17ProjectionD8Device2_left_6 : pluckerChunk 122 35 35 12 157 12 17 cML_w17ProjectionD8Device2_left rIL_w17ProjectionD8Device2_left 312 26 10 1611314 63849041 = (1611314, 63849041) := by decide +kernel
private theorem w17ProjectionD8Device2_left_7 : pluckerChunk 122 35 35 12 157 12 17 cML_w17ProjectionD8Device2_left rIL_w17ProjectionD8Device2_left 312 10 0 1611314 63849041 = (1611314, 63849041) := by decide +kernel
private theorem w17ProjectionD8Device2_left : pluckerUGFast 122 35 35 12 157 12 = (1611314, 63849041) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD8Device2_left root_w17ProjectionD8Device2_left cm_w17ProjectionD8Device2_left rl_w17ProjectionD8Device2_left
  rw [show 35 + 157 = 26 + 166 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD8Device2_left_0]
  rw [show 166 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD8Device2_left_1]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD8Device2_left_2]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD8Device2_left_3]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD8Device2_left_4]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD8Device2_left_5]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD8Device2_left_6]
  exact w17ProjectionD8Device2_left_7
theorem w17ProjectionD8Device2_ok : proved 2751 2900 w17ProjectionD8Device2 := by
  change skewCheck 2751 2900 8500000 12 ⟨89,122,35,35,12,8,124⟩ = true
  exact skewCheck_of_vals w17ProjectionD8Device2_count w17ProjectionD8Device2_rank w17ProjectionD8Device2_left w17ProjectionD8Device2_right (by decide +kernel)

def w17ProjectionD8Device3 : Device := ⟨⟨64,88,25,25,9,2,91⟩, 8500000, 9⟩
private theorem w17ProjectionD8Device3_count : triStatsFast 88 25 25 9 = (13005, 650760, 202980) := by decide +kernel
private theorem w17ProjectionD8Device3_rank_0 : triRankChunk 64 25 25 9 70 19 0 = 186445 := by decide +kernel
private theorem w17ProjectionD8Device3_rank_1 : triRankChunk 64 25 25 9 19 0 186445 = 245505 := by decide +kernel
private theorem w17ProjectionD8Device3_rank : triRankFastB 64 88 25 25 9 = 245505 := by
  apply triRankFastB_of_chunk
  rw [show 88 + 1 = 70 + 19 by decide, triRankChunk_add, Nat.zero_add, w17ProjectionD8Device3_rank_0]
  exact w17ProjectionD8Device3_rank_1
private def cML_w17ProjectionD8Device3_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 125, 134, 142, 149, 155, 160, 164, 167, 169]
private def rIL_w17ProjectionD8Device3_right : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160]
private theorem cMF_w17ProjectionD8Device3_right : cFastB 25 25 9 113 25 25 = 170 := by decide +kernel
private theorem root_w17ProjectionD8Device3_right : Nat.sqrt 170 = 13 := by decide +kernel
private theorem cm_w17ProjectionD8Device3_right : buildCMid 25 25 9 113 (nmin (88 + 1) 25) 0 = cML_w17ProjectionD8Device3_right := by decide +kernel
private theorem rl_w17ProjectionD8Device3_right : buildRInf 2 170 200 1 = rIL_w17ProjectionD8Device3_right := by decide +kernel
private theorem w17ProjectionD8Device3_right_0 : pluckerChunk 88 25 25 9 113 2 13 cML_w17ProjectionD8Device3_right rIL_w17ProjectionD8Device3_right 170 26 112 0 0 = (126830, 627274) := by decide +kernel
private theorem w17ProjectionD8Device3_right_1 : pluckerChunk 88 25 25 9 113 2 13 cML_w17ProjectionD8Device3_right rIL_w17ProjectionD8Device3_right 170 26 86 126830 627274 = (391730, 4827979) := by decide +kernel
private theorem w17ProjectionD8Device3_right_2 : pluckerChunk 88 25 25 9 113 2 13 cML_w17ProjectionD8Device3_right rIL_w17ProjectionD8Device3_right 170 26 60 391730 4827979 = (544584, 10988354) := by decide +kernel
private theorem w17ProjectionD8Device3_right_3 : pluckerChunk 88 25 25 9 113 2 13 cML_w17ProjectionD8Device3_right rIL_w17ProjectionD8Device3_right 170 26 34 544584 10988354 = (586699, 13641241) := by decide +kernel
private theorem w17ProjectionD8Device3_right_4 : pluckerChunk 88 25 25 9 113 2 13 cML_w17ProjectionD8Device3_right rIL_w17ProjectionD8Device3_right 170 26 8 586699 13641241 = (586810, 13650562) := by decide +kernel
private theorem w17ProjectionD8Device3_right_5 : pluckerChunk 88 25 25 9 113 2 13 cML_w17ProjectionD8Device3_right rIL_w17ProjectionD8Device3_right 170 8 0 586810 13650562 = (586810, 13650562) := by decide +kernel
private theorem w17ProjectionD8Device3_right : pluckerUGFast 88 25 25 9 113 2 = (586810, 13650562) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD8Device3_right root_w17ProjectionD8Device3_right cm_w17ProjectionD8Device3_right rl_w17ProjectionD8Device3_right
  rw [show 25 + 113 = 26 + 112 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD8Device3_right_0]
  rw [show 112 = 26 + 86 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD8Device3_right_1]
  rw [show 86 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD8Device3_right_2]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD8Device3_right_3]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD8Device3_right_4]
  exact w17ProjectionD8Device3_right_5
private def cML_w17ProjectionD8Device3_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 125, 134, 142, 149, 155, 160, 164, 167, 169]
private def rIL_w17ProjectionD8Device3_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154]
private theorem cMF_w17ProjectionD8Device3_left : cFastB 25 25 9 113 25 25 = 170 := by decide +kernel
private theorem root_w17ProjectionD8Device3_left : Nat.sqrt 170 = 13 := by decide +kernel
private theorem cm_w17ProjectionD8Device3_left : buildCMid 25 25 9 113 (nmin (88 + 1) 25) 0 = cML_w17ProjectionD8Device3_left := by decide +kernel
private theorem rl_w17ProjectionD8Device3_left : buildRInf 9 170 200 1 = rIL_w17ProjectionD8Device3_left := by decide +kernel
private theorem w17ProjectionD8Device3_left_0 : pluckerChunk 88 25 25 9 113 9 13 cML_w17ProjectionD8Device3_left rIL_w17ProjectionD8Device3_left 170 26 112 0 0 = (114945, 1374935) := by decide +kernel
private theorem w17ProjectionD8Device3_left_1 : pluckerChunk 88 25 25 9 113 9 13 cML_w17ProjectionD8Device3_left rIL_w17ProjectionD8Device3_left 170 26 86 114945 1374935 = (336902, 7000387) := by decide +kernel
private theorem w17ProjectionD8Device3_left_2 : pluckerChunk 88 25 25 9 113 9 13 cML_w17ProjectionD8Device3_left rIL_w17ProjectionD8Device3_left 170 26 60 336902 7000387 = (443970, 12388302) := by decide +kernel
private theorem w17ProjectionD8Device3_left_3 : pluckerChunk 88 25 25 9 113 9 13 cML_w17ProjectionD8Device3_left rIL_w17ProjectionD8Device3_left 170 26 34 443970 12388302 = (455867, 13233994) := by decide +kernel
private theorem w17ProjectionD8Device3_left_4 : pluckerChunk 88 25 25 9 113 9 13 cML_w17ProjectionD8Device3_left rIL_w17ProjectionD8Device3_left 170 26 8 455867 13233994 = (455867, 13233994) := by decide +kernel
private theorem w17ProjectionD8Device3_left_5 : pluckerChunk 88 25 25 9 113 9 13 cML_w17ProjectionD8Device3_left rIL_w17ProjectionD8Device3_left 170 8 0 455867 13233994 = (455867, 13233994) := by decide +kernel
private theorem w17ProjectionD8Device3_left : pluckerUGFast 88 25 25 9 113 9 = (455867, 13233994) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD8Device3_left root_w17ProjectionD8Device3_left cm_w17ProjectionD8Device3_left rl_w17ProjectionD8Device3_left
  rw [show 25 + 113 = 26 + 112 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD8Device3_left_0]
  rw [show 112 = 26 + 86 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD8Device3_left_1]
  rw [show 86 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD8Device3_left_2]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD8Device3_left_3]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD8Device3_left_4]
  exact w17ProjectionD8Device3_left_5
theorem w17ProjectionD8Device3_ok : proved 2751 2900 w17ProjectionD8Device3 := by
  change skewCheck 2751 2900 8500000 9 ⟨64,88,25,25,9,2,91⟩ = true
  exact skewCheck_of_vals w17ProjectionD8Device3_count w17ProjectionD8Device3_rank w17ProjectionD8Device3_left w17ProjectionD8Device3_right (by decide +kernel)

def w17ProjectionD8Device4 : Device := ⟨⟨52,71,22,22,9,4,73⟩, 199, 1⟩
private theorem w17ProjectionD8Device4_count : triStatsFast 71 22 22 9 = (8540, 348425, 118875) := by decide +kernel
private theorem w17ProjectionD8Device4_rank_0 : triRankChunk 52 22 22 9 70 2 0 = 130391 := by decide +kernel
private theorem w17ProjectionD8Device4_rank_1 : triRankChunk 52 22 22 9 2 0 130391 = 130596 := by decide +kernel
private theorem w17ProjectionD8Device4_rank : triRankFastB 52 71 22 22 9 = 130596 := by
  apply triRankFastB_of_chunk
  rw [show 71 + 1 = 70 + 2 by decide, triRankChunk_add, Nat.zero_add, w17ProjectionD8Device4_rank_0]
  exact w17ProjectionD8Device4_rank_1
private def cML_w17ProjectionD8Device4_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 104, 112, 119, 125, 130, 134, 137, 139]
private def rIL_w17ProjectionD8Device4_right : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139]
private theorem cMF_w17ProjectionD8Device4_right : cFastB 22 22 9 93 22 22 = 140 := by decide +kernel
private theorem root_w17ProjectionD8Device4_right : Nat.sqrt 140 = 11 := by decide +kernel
private theorem cm_w17ProjectionD8Device4_right : buildCMid 22 22 9 93 (nmin (71 + 1) 22) 0 = cML_w17ProjectionD8Device4_right := by decide +kernel
private theorem rl_w17ProjectionD8Device4_right : buildRInf 4 140 200 1 = rIL_w17ProjectionD8Device4_right := by decide +kernel
private theorem w17ProjectionD8Device4_right_0 : pluckerChunk 71 22 22 9 93 4 11 cML_w17ProjectionD8Device4_right rIL_w17ProjectionD8Device4_right 140 26 89 0 0 = (91436, 657277) := by decide +kernel
private theorem w17ProjectionD8Device4_right_1 : pluckerChunk 71 22 22 9 93 4 11 cML_w17ProjectionD8Device4_right rIL_w17ProjectionD8Device4_right 140 26 63 91436 657277 = (231465, 3623168) := by decide +kernel
private theorem w17ProjectionD8Device4_right_2 : pluckerChunk 71 22 22 9 93 4 11 cML_w17ProjectionD8Device4_right rIL_w17ProjectionD8Device4_right 140 26 37 231465 3623168 = (277888, 5688185) := by decide +kernel
private theorem w17ProjectionD8Device4_right_3 : pluckerChunk 71 22 22 9 93 4 11 cML_w17ProjectionD8Device4_right rIL_w17ProjectionD8Device4_right 140 26 11 277888 5688185 = (278340, 5717399) := by decide +kernel
private theorem w17ProjectionD8Device4_right_4 : pluckerChunk 71 22 22 9 93 4 11 cML_w17ProjectionD8Device4_right rIL_w17ProjectionD8Device4_right 140 11 0 278340 5717399 = (278340, 5717399) := by decide +kernel
private theorem w17ProjectionD8Device4_right : pluckerUGFast 71 22 22 9 93 4 = (278340, 5717399) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD8Device4_right root_w17ProjectionD8Device4_right cm_w17ProjectionD8Device4_right rl_w17ProjectionD8Device4_right
  rw [show 22 + 93 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD8Device4_right_0]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD8Device4_right_1]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD8Device4_right_2]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD8Device4_right_3]
  exact w17ProjectionD8Device4_right_4
private def cML_w17ProjectionD8Device4_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 104, 112, 119, 125, 130, 134, 137, 139]
private def rIL_w17ProjectionD8Device4_left : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129]
private theorem cMF_w17ProjectionD8Device4_left : cFastB 22 22 9 93 22 22 = 140 := by decide +kernel
private theorem root_w17ProjectionD8Device4_left : Nat.sqrt 140 = 11 := by decide +kernel
private theorem cm_w17ProjectionD8Device4_left : buildCMid 22 22 9 93 (nmin (71 + 1) 22) 0 = cML_w17ProjectionD8Device4_left := by decide +kernel
private theorem rl_w17ProjectionD8Device4_left : buildRInf 1 140 200 1 = rIL_w17ProjectionD8Device4_left := by decide +kernel
private theorem w17ProjectionD8Device4_left_0 : pluckerChunk 71 22 22 9 93 1 11 cML_w17ProjectionD8Device4_left rIL_w17ProjectionD8Device4_left 140 26 89 0 0 = (96571, 391940) := by decide +kernel
private theorem w17ProjectionD8Device4_left_1 : pluckerChunk 71 22 22 9 93 1 11 cML_w17ProjectionD8Device4_left rIL_w17ProjectionD8Device4_left 140 26 63 96571 391940 = (256208, 2948270) := by decide +kernel
private theorem w17ProjectionD8Device4_left_2 : pluckerChunk 71 22 22 9 93 1 11 cML_w17ProjectionD8Device4_left rIL_w17ProjectionD8Device4_left 140 26 37 256208 2948270 = (322824, 5586379) := by decide +kernel
private theorem w17ProjectionD8Device4_left_3 : pluckerChunk 71 22 22 9 93 1 11 cML_w17ProjectionD8Device4_left rIL_w17ProjectionD8Device4_left 140 26 11 322824 5586379 = (326533, 5805474) := by decide +kernel
private theorem w17ProjectionD8Device4_left_4 : pluckerChunk 71 22 22 9 93 1 11 cML_w17ProjectionD8Device4_left rIL_w17ProjectionD8Device4_left 140 11 0 326533 5805474 = (326533, 5805474) := by decide +kernel
private theorem w17ProjectionD8Device4_left : pluckerUGFast 71 22 22 9 93 1 = (326533, 5805474) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD8Device4_left root_w17ProjectionD8Device4_left cm_w17ProjectionD8Device4_left rl_w17ProjectionD8Device4_left
  rw [show 22 + 93 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD8Device4_left_0]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD8Device4_left_1]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD8Device4_left_2]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD8Device4_left_3]
  exact w17ProjectionD8Device4_left_4
theorem w17ProjectionD8Device4_ok : proved 2751 2900 w17ProjectionD8Device4 := by
  change skewCheck 2751 2900 199 1 ⟨52,71,22,22,9,4,73⟩ = true
  exact skewCheck_of_vals w17ProjectionD8Device4_count w17ProjectionD8Device4_rank w17ProjectionD8Device4_left w17ProjectionD8Device4_right (by decide +kernel)

def w17ProjectionD8Device5 : Device := ⟨⟨36,49,15,15,6,0,62⟩, 99, 0⟩
private theorem w17ProjectionD8Device5_count : triStatsFast 49 15 15 6 = (2975, 83615, 28000) := by decide +kernel
private theorem w17ProjectionD8Device5_rank_0 : triRankChunk 36 15 15 6 50 0 0 = 31933 := by decide +kernel
private theorem w17ProjectionD8Device5_rank : triRankFastB 36 49 15 15 6 = 31933 := by
  apply triRankFastB_of_chunk
  exact w17ProjectionD8Device5_rank_0
private def cML_w17ProjectionD8Device5_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 55, 60, 64, 67, 69]
private def rIL_w17ProjectionD8Device5_right : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64]
private theorem cMF_w17ProjectionD8Device5_right : cFastB 15 15 6 64 15 15 = 70 := by decide +kernel
private theorem root_w17ProjectionD8Device5_right : Nat.sqrt 70 = 8 := by decide +kernel
private theorem cm_w17ProjectionD8Device5_right : buildCMid 15 15 6 64 (nmin (49 + 1) 15) 0 = cML_w17ProjectionD8Device5_right := by decide +kernel
private theorem rl_w17ProjectionD8Device5_right : buildRInf 0 70 200 1 = rIL_w17ProjectionD8Device5_right := by decide +kernel
private theorem w17ProjectionD8Device5_right_0 : pluckerChunk 49 15 15 6 64 0 8 cML_w17ProjectionD8Device5_right rIL_w17ProjectionD8Device5_right 70 26 53 0 0 = (44507, 181936) := by decide +kernel
private theorem w17ProjectionD8Device5_right_1 : pluckerChunk 49 15 15 6 64 0 8 cML_w17ProjectionD8Device5_right rIL_w17ProjectionD8Device5_right 70 26 27 44507 181936 = (81238, 896705) := by decide +kernel
private theorem w17ProjectionD8Device5_right_2 : pluckerChunk 49 15 15 6 64 0 8 cML_w17ProjectionD8Device5_right rIL_w17ProjectionD8Device5_right 70 26 1 81238 896705 = (83574, 986505) := by decide +kernel
private theorem w17ProjectionD8Device5_right_3 : pluckerChunk 49 15 15 6 64 0 8 cML_w17ProjectionD8Device5_right rIL_w17ProjectionD8Device5_right 70 1 0 83574 986505 = (83574, 986505) := by decide +kernel
private theorem w17ProjectionD8Device5_right : pluckerUGFast 49 15 15 6 64 0 = (83574, 986505) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD8Device5_right root_w17ProjectionD8Device5_right cm_w17ProjectionD8Device5_right rl_w17ProjectionD8Device5_right
  rw [show 15 + 64 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD8Device5_right_0]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD8Device5_right_1]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD8Device5_right_2]
  exact w17ProjectionD8Device5_right_3
private def cML_w17ProjectionD8Device5_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 55, 60, 64, 67, 69]
private def rIL_w17ProjectionD8Device5_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64]
private theorem cMF_w17ProjectionD8Device5_left : cFastB 15 15 6 64 15 15 = 70 := by decide +kernel
private theorem root_w17ProjectionD8Device5_left : Nat.sqrt 70 = 8 := by decide +kernel
private theorem cm_w17ProjectionD8Device5_left : buildCMid 15 15 6 64 (nmin (49 + 1) 15) 0 = cML_w17ProjectionD8Device5_left := by decide +kernel
private theorem rl_w17ProjectionD8Device5_left : buildRInf 0 70 200 1 = rIL_w17ProjectionD8Device5_left := by decide +kernel
private theorem w17ProjectionD8Device5_left_0 : pluckerChunk 49 15 15 6 64 0 8 cML_w17ProjectionD8Device5_left rIL_w17ProjectionD8Device5_left 70 26 53 0 0 = (44507, 181936) := by decide +kernel
private theorem w17ProjectionD8Device5_left_1 : pluckerChunk 49 15 15 6 64 0 8 cML_w17ProjectionD8Device5_left rIL_w17ProjectionD8Device5_left 70 26 27 44507 181936 = (81238, 896705) := by decide +kernel
private theorem w17ProjectionD8Device5_left_2 : pluckerChunk 49 15 15 6 64 0 8 cML_w17ProjectionD8Device5_left rIL_w17ProjectionD8Device5_left 70 26 1 81238 896705 = (83574, 986505) := by decide +kernel
private theorem w17ProjectionD8Device5_left_3 : pluckerChunk 49 15 15 6 64 0 8 cML_w17ProjectionD8Device5_left rIL_w17ProjectionD8Device5_left 70 1 0 83574 986505 = (83574, 986505) := by decide +kernel
private theorem w17ProjectionD8Device5_left : pluckerUGFast 49 15 15 6 64 0 = (83574, 986505) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD8Device5_left root_w17ProjectionD8Device5_left cm_w17ProjectionD8Device5_left rl_w17ProjectionD8Device5_left
  rw [show 15 + 64 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD8Device5_left_0]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD8Device5_left_1]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD8Device5_left_2]
  exact w17ProjectionD8Device5_left_3
theorem w17ProjectionD8Device5_ok : proved 2751 2900 w17ProjectionD8Device5 := by
  change skewCheck 2751 2900 99 0 ⟨36,49,15,15,6,0,62⟩ = true
  exact skewCheck_of_vals w17ProjectionD8Device5_count w17ProjectionD8Device5_rank w17ProjectionD8Device5_left w17ProjectionD8Device5_right (by decide +kernel)

def w17ProjectionD8Device6 : Device := ⟨⟨81,111,32,32,14,32,276⟩, 459, 1⟩
private theorem w17ProjectionD8Device6_count : triStatsFast 111 32 32 14 = (27360, 1730425, 561650) := by decide +kernel
private theorem w17ProjectionD8Device6_rank_0 : triRankChunk 81 32 32 14 70 42 0 = 256479 := by decide +kernel
private theorem w17ProjectionD8Device6_rank_1 : triRankChunk 81 32 32 14 42 0 256479 = 652439 := by decide +kernel
private theorem w17ProjectionD8Device6_rank : triRankFastB 81 111 32 32 14 = 652439 := by
  apply triRankFastB_of_chunk
  rw [show 111 + 1 = 70 + 42 by decide, triRankChunk_add, Nat.zero_add, w17ProjectionD8Device6_rank_0]
  exact w17ProjectionD8Device6_rank_1
private def cML_w17ProjectionD8Device6_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 194, 207, 219, 230, 240, 249, 257, 264, 270, 275, 279, 282, 284]
private def rIL_w17ProjectionD8Device6_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271]
private theorem cMF_w17ProjectionD8Device6_right : cFastB 32 32 14 143 32 32 = 285 := by decide +kernel
private theorem root_w17ProjectionD8Device6_right : Nat.sqrt 285 = 16 := by decide +kernel
private theorem cm_w17ProjectionD8Device6_right : buildCMid 32 32 14 143 (nmin (111 + 1) 32) 0 = cML_w17ProjectionD8Device6_right := by decide +kernel
private theorem rl_w17ProjectionD8Device6_right : buildRInf 32 285 200 1 = rIL_w17ProjectionD8Device6_right := by decide +kernel
private theorem w17ProjectionD8Device6_right_0 : pluckerChunk 111 32 32 14 143 32 16 cML_w17ProjectionD8Device6_right rIL_w17ProjectionD8Device6_right 285 26 149 0 0 = (117348, 4090176) := by decide +kernel
private theorem w17ProjectionD8Device6_right_1 : pluckerChunk 111 32 32 14 143 32 16 cML_w17ProjectionD8Device6_right rIL_w17ProjectionD8Device6_right 285 26 123 117348 4090176 = (488499, 20197129) := by decide +kernel
private theorem w17ProjectionD8Device6_right_2 : pluckerChunk 111 32 32 14 143 32 16 cML_w17ProjectionD8Device6_right rIL_w17ProjectionD8Device6_right 285 26 97 488499 20197129 = (688504, 33682873) := by decide +kernel
private theorem w17ProjectionD8Device6_right_3 : pluckerChunk 111 32 32 14 143 32 16 cML_w17ProjectionD8Device6_right rIL_w17ProjectionD8Device6_right 285 26 71 688504 33682873 = (719399, 36438115) := by decide +kernel
private theorem w17ProjectionD8Device6_right_4 : pluckerChunk 111 32 32 14 143 32 16 cML_w17ProjectionD8Device6_right rIL_w17ProjectionD8Device6_right 285 26 45 719399 36438115 = (719399, 36438115) := by decide +kernel
private theorem w17ProjectionD8Device6_right_5 : pluckerChunk 111 32 32 14 143 32 16 cML_w17ProjectionD8Device6_right rIL_w17ProjectionD8Device6_right 285 26 19 719399 36438115 = (719399, 36438115) := by decide +kernel
private theorem w17ProjectionD8Device6_right_6 : pluckerChunk 111 32 32 14 143 32 16 cML_w17ProjectionD8Device6_right rIL_w17ProjectionD8Device6_right 285 19 0 719399 36438115 = (719399, 36438115) := by decide +kernel
private theorem w17ProjectionD8Device6_right : pluckerUGFast 111 32 32 14 143 32 = (719399, 36438115) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD8Device6_right root_w17ProjectionD8Device6_right cm_w17ProjectionD8Device6_right rl_w17ProjectionD8Device6_right
  rw [show 32 + 143 = 26 + 149 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD8Device6_right_0]
  rw [show 149 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD8Device6_right_1]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD8Device6_right_2]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD8Device6_right_3]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD8Device6_right_4]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD8Device6_right_5]
  exact w17ProjectionD8Device6_right_6
private def cML_w17ProjectionD8Device6_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 194, 207, 219, 230, 240, 249, 257, 264, 270, 275, 279, 282, 284]
private def rIL_w17ProjectionD8Device6_left : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269]
private theorem cMF_w17ProjectionD8Device6_left : cFastB 32 32 14 143 32 32 = 285 := by decide +kernel
private theorem root_w17ProjectionD8Device6_left : Nat.sqrt 285 = 16 := by decide +kernel
private theorem cm_w17ProjectionD8Device6_left : buildCMid 32 32 14 143 (nmin (111 + 1) 32) 0 = cML_w17ProjectionD8Device6_left := by decide +kernel
private theorem rl_w17ProjectionD8Device6_left : buildRInf 1 285 200 1 = rIL_w17ProjectionD8Device6_left := by decide +kernel
private theorem w17ProjectionD8Device6_left_0 : pluckerChunk 111 32 32 14 143 1 16 cML_w17ProjectionD8Device6_left rIL_w17ProjectionD8Device6_left 285 26 149 0 0 = (170947, 656802) := by decide +kernel
private theorem w17ProjectionD8Device6_left_1 : pluckerChunk 111 32 32 14 143 1 16 cML_w17ProjectionD8Device6_left rIL_w17ProjectionD8Device6_left 285 26 123 170947 656802 = (785120, 6566644) := by decide +kernel
private theorem w17ProjectionD8Device6_left_2 : pluckerChunk 111 32 32 14 143 1 16 cML_w17ProjectionD8Device6_left rIL_w17ProjectionD8Device6_left 285 26 97 785120 6566644 = (1265428, 21090031) := by decide +kernel
private theorem w17ProjectionD8Device6_left_3 : pluckerChunk 111 32 32 14 143 1 16 cML_w17ProjectionD8Device6_left rIL_w17ProjectionD8Device6_left 285 26 71 1265428 21090031 = (1553313, 37082046) := by decide +kernel
private theorem w17ProjectionD8Device6_left_4 : pluckerChunk 111 32 32 14 143 1 16 cML_w17ProjectionD8Device6_left rIL_w17ProjectionD8Device6_left 285 26 45 1553313 37082046 = (1653693, 45022727) := by decide +kernel
private theorem w17ProjectionD8Device6_left_5 : pluckerChunk 111 32 32 14 143 1 16 cML_w17ProjectionD8Device6_left rIL_w17ProjectionD8Device6_left 285 26 19 1653693 45022727 = (1657083, 45359511) := by decide +kernel
private theorem w17ProjectionD8Device6_left_6 : pluckerChunk 111 32 32 14 143 1 16 cML_w17ProjectionD8Device6_left rIL_w17ProjectionD8Device6_left 285 19 0 1657083 45359511 = (1657083, 45359511) := by decide +kernel
private theorem w17ProjectionD8Device6_left : pluckerUGFast 111 32 32 14 143 1 = (1657083, 45359511) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD8Device6_left root_w17ProjectionD8Device6_left cm_w17ProjectionD8Device6_left rl_w17ProjectionD8Device6_left
  rw [show 32 + 143 = 26 + 149 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD8Device6_left_0]
  rw [show 149 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD8Device6_left_1]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD8Device6_left_2]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD8Device6_left_3]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD8Device6_left_4]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD8Device6_left_5]
  exact w17ProjectionD8Device6_left_6
theorem w17ProjectionD8Device6_ok : proved 2751 2900 w17ProjectionD8Device6 := by
  change skewCheck 2751 2900 459 1 ⟨81,111,32,32,14,32,276⟩ = true
  exact skewCheck_of_vals w17ProjectionD8Device6_count w17ProjectionD8Device6_rank w17ProjectionD8Device6_left w17ProjectionD8Device6_right (by decide +kernel)

def w17ProjectionD8Device7 : Device := ⟨⟨57,78,23,23,9,6,66⟩, 229, 0⟩
private theorem w17ProjectionD8Device7_count : triStatsFast 78 23 23 9 = (10125, 451075, 146825) := by decide +kernel
private theorem w17ProjectionD8Device7_rank_0 : triRankChunk 57 23 23 9 70 9 0 = 162009 := by decide +kernel
private theorem w17ProjectionD8Device7_rank_1 : triRankChunk 57 23 23 9 9 0 162009 = 170424 := by decide +kernel
private theorem w17ProjectionD8Device7_rank : triRankFastB 57 78 23 23 9 = 170424 := by
  apply triRankFastB_of_chunk
  rw [show 78 + 1 = 70 + 9 by decide, triRankChunk_add, Nat.zero_add, w17ProjectionD8Device7_rank_0]
  exact w17ProjectionD8Device7_rank_1
private def cML_w17ProjectionD8Device7_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 114, 122, 129, 135, 140, 144, 147, 149]
private def rIL_w17ProjectionD8Device7_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147]
private theorem cMF_w17ProjectionD8Device7_right : cFastB 23 23 9 101 23 23 = 150 := by decide +kernel
private theorem root_w17ProjectionD8Device7_right : Nat.sqrt 150 = 12 := by decide +kernel
private theorem cm_w17ProjectionD8Device7_right : buildCMid 23 23 9 101 (nmin (78 + 1) 23) 0 = cML_w17ProjectionD8Device7_right := by decide +kernel
private theorem rl_w17ProjectionD8Device7_right : buildRInf 6 150 200 1 = rIL_w17ProjectionD8Device7_right := by decide +kernel
private theorem w17ProjectionD8Device7_right_0 : pluckerChunk 78 23 23 9 101 6 12 cML_w17ProjectionD8Device7_right rIL_w17ProjectionD8Device7_right 150 26 98 0 0 = (101310, 922367) := by decide +kernel
private theorem w17ProjectionD8Device7_right_1 : pluckerChunk 78 23 23 9 101 6 12 cML_w17ProjectionD8Device7_right rIL_w17ProjectionD8Device7_right 150 26 72 101310 922367 = (269344, 4829299) := by decide +kernel
private theorem w17ProjectionD8Device7_right_2 : pluckerChunk 78 23 23 9 101 6 12 cML_w17ProjectionD8Device7_right rIL_w17ProjectionD8Device7_right 150 26 46 269344 4829299 = (336141, 7998390) := by decide +kernel
private theorem w17ProjectionD8Device7_right_3 : pluckerChunk 78 23 23 9 101 6 12 cML_w17ProjectionD8Device7_right rIL_w17ProjectionD8Device7_right 150 26 20 336141 7998390 = (338486, 8156742) := by decide +kernel
private theorem w17ProjectionD8Device7_right_4 : pluckerChunk 78 23 23 9 101 6 12 cML_w17ProjectionD8Device7_right rIL_w17ProjectionD8Device7_right 150 20 0 338486 8156742 = (338486, 8156742) := by decide +kernel
private theorem w17ProjectionD8Device7_right : pluckerUGFast 78 23 23 9 101 6 = (338486, 8156742) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD8Device7_right root_w17ProjectionD8Device7_right cm_w17ProjectionD8Device7_right rl_w17ProjectionD8Device7_right
  rw [show 23 + 101 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD8Device7_right_0]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD8Device7_right_1]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD8Device7_right_2]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD8Device7_right_3]
  exact w17ProjectionD8Device7_right_4
private def cML_w17ProjectionD8Device7_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 114, 122, 129, 135, 140, 144, 147, 149]
private def rIL_w17ProjectionD8Device7_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144]
private theorem cMF_w17ProjectionD8Device7_left : cFastB 23 23 9 101 23 23 = 150 := by decide +kernel
private theorem root_w17ProjectionD8Device7_left : Nat.sqrt 150 = 12 := by decide +kernel
private theorem cm_w17ProjectionD8Device7_left : buildCMid 23 23 9 101 (nmin (78 + 1) 23) 0 = cML_w17ProjectionD8Device7_left := by decide +kernel
private theorem rl_w17ProjectionD8Device7_left : buildRInf 0 150 200 1 = rIL_w17ProjectionD8Device7_left := by decide +kernel
private theorem w17ProjectionD8Device7_left_0 : pluckerChunk 78 23 23 9 101 0 12 cML_w17ProjectionD8Device7_left rIL_w17ProjectionD8Device7_left 150 26 98 0 0 = (111560, 329754) := by decide +kernel
private theorem w17ProjectionD8Device7_left_1 : pluckerChunk 78 23 23 9 101 0 12 cML_w17ProjectionD8Device7_left rIL_w17ProjectionD8Device7_left 150 26 72 111560 329754 = (319887, 3100754) := by decide +kernel
private theorem w17ProjectionD8Device7_left_2 : pluckerChunk 78 23 23 9 101 0 12 cML_w17ProjectionD8Device7_left rIL_w17ProjectionD8Device7_left 150 26 46 319887 3100754 = (430465, 7197249) := by decide +kernel
private theorem w17ProjectionD8Device7_left_3 : pluckerChunk 78 23 23 9 101 0 12 cML_w17ProjectionD8Device7_left rIL_w17ProjectionD8Device7_left 150 26 20 430465 7197249 = (450623, 8369412) := by decide +kernel
private theorem w17ProjectionD8Device7_left_4 : pluckerChunk 78 23 23 9 101 0 12 cML_w17ProjectionD8Device7_left rIL_w17ProjectionD8Device7_left 150 20 0 450623 8369412 = (450623, 8369412) := by decide +kernel
private theorem w17ProjectionD8Device7_left : pluckerUGFast 78 23 23 9 101 0 = (450623, 8369412) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD8Device7_left root_w17ProjectionD8Device7_left cm_w17ProjectionD8Device7_left rl_w17ProjectionD8Device7_left
  rw [show 23 + 101 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD8Device7_left_0]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD8Device7_left_1]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD8Device7_left_2]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD8Device7_left_3]
  exact w17ProjectionD8Device7_left_4
theorem w17ProjectionD8Device7_ok : proved 2751 2900 w17ProjectionD8Device7 := by
  change skewCheck 2751 2900 229 0 ⟨57,78,23,23,9,6,66⟩ = true
  exact skewCheck_of_vals w17ProjectionD8Device7_count w17ProjectionD8Device7_rank w17ProjectionD8Device7_left w17ProjectionD8Device7_right (by decide +kernel)


end Koala7039.Projection

end BundlePiece0

section BundlePiece1

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

def w17ProjectionD8Device8 : Device := ⟨⟨38,52,15,15,6,1,61⟩, 229, 0⟩
private theorem w17ProjectionD8Device8_count : triStatsFast 52 15 15 6 = (3185, 94325, 30037) := by decide +kernel
private theorem w17ProjectionD8Device8_rank_0 : triRankChunk 38 15 15 6 53 0 0 = 36134 := by decide +kernel
private theorem w17ProjectionD8Device8_rank : triRankFastB 38 52 15 15 6 = 36134 := by
  apply triRankFastB_of_chunk
  exact w17ProjectionD8Device8_rank_0
private def cML_w17ProjectionD8Device8_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 55, 60, 64, 67, 69]
private def rIL_w17ProjectionD8Device8_right : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69]
private theorem cMF_w17ProjectionD8Device8_right : cFastB 15 15 6 67 15 15 = 70 := by decide +kernel
private theorem root_w17ProjectionD8Device8_right : Nat.sqrt 70 = 8 := by decide +kernel
private theorem cm_w17ProjectionD8Device8_right : buildCMid 15 15 6 67 (nmin (52 + 1) 15) 0 = cML_w17ProjectionD8Device8_right := by decide +kernel
private theorem rl_w17ProjectionD8Device8_right : buildRInf 1 70 200 1 = rIL_w17ProjectionD8Device8_right := by decide +kernel
private theorem w17ProjectionD8Device8_right_0 : pluckerChunk 52 15 15 6 67 1 8 cML_w17ProjectionD8Device8_right rIL_w17ProjectionD8Device8_right 70 26 56 0 0 = (46278, 253471) := by decide +kernel
private theorem w17ProjectionD8Device8_right_1 : pluckerChunk 52 15 15 6 67 1 8 cML_w17ProjectionD8Device8_right rIL_w17ProjectionD8Device8_right 70 26 30 46278 253471 = (84133, 1085146) := by decide +kernel
private theorem w17ProjectionD8Device8_right_2 : pluckerChunk 52 15 15 6 67 1 8 cML_w17ProjectionD8Device8_right rIL_w17ProjectionD8Device8_right 70 26 4 84133 1085146 = (86716, 1191345) := by decide +kernel
private theorem w17ProjectionD8Device8_right_3 : pluckerChunk 52 15 15 6 67 1 8 cML_w17ProjectionD8Device8_right rIL_w17ProjectionD8Device8_right 70 4 0 86716 1191345 = (86716, 1191345) := by decide +kernel
private theorem w17ProjectionD8Device8_right : pluckerUGFast 52 15 15 6 67 1 = (86716, 1191345) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD8Device8_right root_w17ProjectionD8Device8_right cm_w17ProjectionD8Device8_right rl_w17ProjectionD8Device8_right
  rw [show 15 + 67 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD8Device8_right_0]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD8Device8_right_1]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD8Device8_right_2]
  exact w17ProjectionD8Device8_right_3
private def cML_w17ProjectionD8Device8_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 55, 60, 64, 67, 69]
private def rIL_w17ProjectionD8Device8_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64]
private theorem cMF_w17ProjectionD8Device8_left : cFastB 15 15 6 67 15 15 = 70 := by decide +kernel
private theorem root_w17ProjectionD8Device8_left : Nat.sqrt 70 = 8 := by decide +kernel
private theorem cm_w17ProjectionD8Device8_left : buildCMid 15 15 6 67 (nmin (52 + 1) 15) 0 = cML_w17ProjectionD8Device8_left := by decide +kernel
private theorem rl_w17ProjectionD8Device8_left : buildRInf 0 70 200 1 = rIL_w17ProjectionD8Device8_left := by decide +kernel
private theorem w17ProjectionD8Device8_left_0 : pluckerChunk 52 15 15 6 67 0 8 cML_w17ProjectionD8Device8_left rIL_w17ProjectionD8Device8_left 70 26 56 0 0 = (47930, 196465) := by decide +kernel
private theorem w17ProjectionD8Device8_left_1 : pluckerChunk 52 15 15 6 67 0 8 cML_w17ProjectionD8Device8_left rIL_w17ProjectionD8Device8_left 70 26 30 47930 196465 = (90117, 1032963) := by decide +kernel
private theorem w17ProjectionD8Device8_left_2 : pluckerChunk 52 15 15 6 67 0 8 cML_w17ProjectionD8Device8_left rIL_w17ProjectionD8Device8_left 70 26 4 90117 1032963 = (94281, 1196578) := by decide +kernel
private theorem w17ProjectionD8Device8_left_3 : pluckerChunk 52 15 15 6 67 0 8 cML_w17ProjectionD8Device8_left rIL_w17ProjectionD8Device8_left 70 4 0 94281 1196578 = (94281, 1196578) := by decide +kernel
private theorem w17ProjectionD8Device8_left : pluckerUGFast 52 15 15 6 67 0 = (94281, 1196578) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD8Device8_left root_w17ProjectionD8Device8_left cm_w17ProjectionD8Device8_left rl_w17ProjectionD8Device8_left
  rw [show 15 + 67 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD8Device8_left_0]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD8Device8_left_1]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD8Device8_left_2]
  exact w17ProjectionD8Device8_left_3
theorem w17ProjectionD8Device8_ok : proved 2751 2900 w17ProjectionD8Device8 := by
  change skewCheck 2751 2900 229 0 ⟨38,52,15,15,6,1,61⟩ = true
  exact skewCheck_of_vals w17ProjectionD8Device8_count w17ProjectionD8Device8_rank w17ProjectionD8Device8_left w17ProjectionD8Device8_right (by decide +kernel)

def w17ProjectionD8Device9 : Device := ⟨⟨32,44,12,12,4,0,118⟩, 229, 0⟩
private theorem w17ProjectionD8Device9_count : triStatsFast 44 12 12 4 = (1755, 43680, 12870) := by decide +kernel
private theorem w17ProjectionD8Device9_rank_0 : triRankChunk 32 12 12 4 45 0 0 = 16900 := by decide +kernel
private theorem w17ProjectionD8Device9_rank : triRankFastB 32 44 12 12 4 = 16900 := by
  apply triRankFastB_of_chunk
  exact w17ProjectionD8Device9_rank_0
private def cML_w17ProjectionD8Device9_right : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 35, 39, 42, 44]
private def rIL_w17ProjectionD8Device9_right : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42]
private theorem cMF_w17ProjectionD8Device9_right : cFastB 12 12 4 56 12 12 = 45 := by decide +kernel
private theorem root_w17ProjectionD8Device9_right : Nat.sqrt 45 = 6 := by decide +kernel
private theorem cm_w17ProjectionD8Device9_right : buildCMid 12 12 4 56 (nmin (44 + 1) 12) 0 = cML_w17ProjectionD8Device9_right := by decide +kernel
private theorem rl_w17ProjectionD8Device9_right : buildRInf 0 45 200 1 = rIL_w17ProjectionD8Device9_right := by decide +kernel
private theorem w17ProjectionD8Device9_right_0 : pluckerChunk 44 12 12 4 56 0 6 cML_w17ProjectionD8Device9_right rIL_w17ProjectionD8Device9_right 45 26 42 0 0 = (28153, 144652) := by decide +kernel
private theorem w17ProjectionD8Device9_right_1 : pluckerChunk 44 12 12 4 56 0 6 cML_w17ProjectionD8Device9_right rIL_w17ProjectionD8Device9_right 45 26 16 28153 144652 = (43480, 478158) := by decide +kernel
private theorem w17ProjectionD8Device9_right_2 : pluckerChunk 44 12 12 4 56 0 6 cML_w17ProjectionD8Device9_right rIL_w17ProjectionD8Device9_right 45 16 0 43480 478158 = (43569, 481753) := by decide +kernel
private theorem w17ProjectionD8Device9_right : pluckerUGFast 44 12 12 4 56 0 = (43569, 481753) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD8Device9_right root_w17ProjectionD8Device9_right cm_w17ProjectionD8Device9_right rl_w17ProjectionD8Device9_right
  rw [show 12 + 56 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD8Device9_right_0]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD8Device9_right_1]
  exact w17ProjectionD8Device9_right_2
private def cML_w17ProjectionD8Device9_left : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 35, 39, 42, 44]
private def rIL_w17ProjectionD8Device9_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42]
private theorem cMF_w17ProjectionD8Device9_left : cFastB 12 12 4 56 12 12 = 45 := by decide +kernel
private theorem root_w17ProjectionD8Device9_left : Nat.sqrt 45 = 6 := by decide +kernel
private theorem cm_w17ProjectionD8Device9_left : buildCMid 12 12 4 56 (nmin (44 + 1) 12) 0 = cML_w17ProjectionD8Device9_left := by decide +kernel
private theorem rl_w17ProjectionD8Device9_left : buildRInf 0 45 200 1 = rIL_w17ProjectionD8Device9_left := by decide +kernel
private theorem w17ProjectionD8Device9_left_0 : pluckerChunk 44 12 12 4 56 0 6 cML_w17ProjectionD8Device9_left rIL_w17ProjectionD8Device9_left 45 26 42 0 0 = (28153, 144652) := by decide +kernel
private theorem w17ProjectionD8Device9_left_1 : pluckerChunk 44 12 12 4 56 0 6 cML_w17ProjectionD8Device9_left rIL_w17ProjectionD8Device9_left 45 26 16 28153 144652 = (43480, 478158) := by decide +kernel
private theorem w17ProjectionD8Device9_left_2 : pluckerChunk 44 12 12 4 56 0 6 cML_w17ProjectionD8Device9_left rIL_w17ProjectionD8Device9_left 45 16 0 43480 478158 = (43569, 481753) := by decide +kernel
private theorem w17ProjectionD8Device9_left : pluckerUGFast 44 12 12 4 56 0 = (43569, 481753) := by
  apply pluckerUGFast_of_chunk cMF_w17ProjectionD8Device9_left root_w17ProjectionD8Device9_left cm_w17ProjectionD8Device9_left rl_w17ProjectionD8Device9_left
  rw [show 12 + 56 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD8Device9_left_0]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, w17ProjectionD8Device9_left_1]
  exact w17ProjectionD8Device9_left_2
theorem w17ProjectionD8Device9_ok : proved 2751 2900 w17ProjectionD8Device9 := by
  change skewCheck 2751 2900 229 0 ⟨32,44,12,12,4,0,118⟩ = true
  exact skewCheck_of_vals w17ProjectionD8Device9_count w17ProjectionD8Device9_rank w17ProjectionD8Device9_left w17ProjectionD8Device9_right (by decide +kernel)


end Koala7039.Projection

end BundlePiece1
