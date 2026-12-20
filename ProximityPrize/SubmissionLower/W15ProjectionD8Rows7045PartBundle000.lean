import ProximityPrize.SubmissionLower.Device7039

section BundlePiece0

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

def w15ProjectionD8Device1 : Device := ⟨⟨108,148,42,42,18,24,473⟩, 25000000, 18⟩
private theorem w15ProjectionD8Device1_count : triStatsFast 148 42 42 18 = (60800, 5118125, 1639130) := by decide +kernel
private theorem w15ProjectionD8Device1_rank_0 : triRankChunk 108 42 42 18 70 79 0 = 301599 := by decide +kernel
private theorem w15ProjectionD8Device1_rank_1 : triRankChunk 108 42 42 18 70 9 301599 = 1916514 := by decide +kernel
private theorem w15ProjectionD8Device1_rank_2 : triRankChunk 108 42 42 18 9 0 1916514 = 1933344 := by decide +kernel
private theorem w15ProjectionD8Device1_rank : triRankFastB 108 148 42 42 18 = 1933344 := by
  apply triRankFastB_of_chunk
  rw [show 148 + 1 = 70 + 79 by decide, triRankChunk_add, Nat.zero_add, w15ProjectionD8Device1_rank_0]
  rw [show 79 = 70 + 9 by decide, triRankChunk_add, Nat.zero_add, w15ProjectionD8Device1_rank_1]
  exact w15ProjectionD8Device1_rank_2
private def cML_w15ProjectionD8Device1_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 322, 339, 355, 370, 384, 397, 409, 420, 430, 439, 447, 454, 460, 465, 469, 472, 474]
private def rIL_w15ProjectionD8Device1_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469]
private theorem cMF_w15ProjectionD8Device1_right : cFastB 42 42 18 190 42 42 = 475 := by decide +kernel
private theorem root_w15ProjectionD8Device1_right : Nat.sqrt 475 = 21 := by decide +kernel
private theorem cm_w15ProjectionD8Device1_right : buildCMid 42 42 18 190 (nmin (148 + 1) 42) 0 = cML_w15ProjectionD8Device1_right := by decide +kernel
private theorem rl_w15ProjectionD8Device1_right : buildRInf 24 475 200 1 = rIL_w15ProjectionD8Device1_right := by decide +kernel
private theorem w15ProjectionD8Device1_right_0 : pluckerChunk 148 42 42 18 190 24 21 cML_w15ProjectionD8Device1_right rIL_w15ProjectionD8Device1_right 475 26 206 0 0 = (195153, 5237637) := by decide +kernel
private theorem w15ProjectionD8Device1_right_1 : pluckerChunk 148 42 42 18 190 24 21 cML_w15ProjectionD8Device1_right rIL_w15ProjectionD8Device1_right 475 26 180 195153 5237637 = (1167399, 35684443) := by decide +kernel
private theorem w15ProjectionD8Device1_right_2 : pluckerChunk 148 42 42 18 190 24 21 cML_w15ProjectionD8Device1_right rIL_w15ProjectionD8Device1_right 475 26 154 1167399 35684443 = (2103152, 84151758) := by decide +kernel
private theorem w15ProjectionD8Device1_right_3 : pluckerChunk 148 42 42 18 190 24 21 cML_w15ProjectionD8Device1_right rIL_w15ProjectionD8Device1_right 475 26 128 2103152 84151758 = (2717805, 131828829) := by decide +kernel
private theorem w15ProjectionD8Device1_right_4 : pluckerChunk 148 42 42 18 190 24 21 cML_w15ProjectionD8Device1_right rIL_w15ProjectionD8Device1_right 475 26 102 2717805 131828829 = (3011439, 162026582) := by decide +kernel
private theorem w15ProjectionD8Device1_right_5 : pluckerChunk 148 42 42 18 190 24 21 cML_w15ProjectionD8Device1_right rIL_w15ProjectionD8Device1_right 475 26 76 3011439 162026582 = (3047229, 166513004) := by decide +kernel
private theorem w15ProjectionD8Device1_right_6 : pluckerChunk 148 42 42 18 190 24 21 cML_w15ProjectionD8Device1_right rIL_w15ProjectionD8Device1_right 475 26 50 3047229 166513004 = (3047229, 166513004) := by decide +kernel
private theorem w15ProjectionD8Device1_right_7 : pluckerChunk 148 42 42 18 190 24 21 cML_w15ProjectionD8Device1_right rIL_w15ProjectionD8Device1_right 475 26 24 3047229 166513004 = (3047229, 166513004) := by decide +kernel
private theorem w15ProjectionD8Device1_right_8 : pluckerChunk 148 42 42 18 190 24 21 cML_w15ProjectionD8Device1_right rIL_w15ProjectionD8Device1_right 475 24 0 3047229 166513004 = (3047229, 166513004) := by decide +kernel
private theorem w15ProjectionD8Device1_right : pluckerUGFast 148 42 42 18 190 24 = (3047229, 166513004) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD8Device1_right root_w15ProjectionD8Device1_right cm_w15ProjectionD8Device1_right rl_w15ProjectionD8Device1_right
  rw [show 42 + 190 = 26 + 206 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD8Device1_right_0]
  rw [show 206 = 26 + 180 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD8Device1_right_1]
  rw [show 180 = 26 + 154 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD8Device1_right_2]
  rw [show 154 = 26 + 128 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD8Device1_right_3]
  rw [show 128 = 26 + 102 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD8Device1_right_4]
  rw [show 102 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD8Device1_right_5]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD8Device1_right_6]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD8Device1_right_7]
  exact w15ProjectionD8Device1_right_8
private def cML_w15ProjectionD8Device1_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 322, 339, 355, 370, 384, 397, 409, 420, 430, 439, 447, 454, 460, 465, 469, 472, 474]
private def rIL_w15ProjectionD8Device1_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448]
private theorem cMF_w15ProjectionD8Device1_left : cFastB 42 42 18 190 42 42 = 475 := by decide +kernel
private theorem root_w15ProjectionD8Device1_left : Nat.sqrt 475 = 21 := by decide +kernel
private theorem cm_w15ProjectionD8Device1_left : buildCMid 42 42 18 190 (nmin (148 + 1) 42) 0 = cML_w15ProjectionD8Device1_left := by decide +kernel
private theorem rl_w15ProjectionD8Device1_left : buildRInf 18 475 200 1 = rIL_w15ProjectionD8Device1_left := by decide +kernel
private theorem w15ProjectionD8Device1_left_0 : pluckerChunk 148 42 42 18 190 18 21 cML_w15ProjectionD8Device1_left rIL_w15ProjectionD8Device1_left 475 26 206 0 0 = (205527, 4282641) := by decide +kernel
private theorem w15ProjectionD8Device1_left_1 : pluckerChunk 148 42 42 18 190 18 21 cML_w15ProjectionD8Device1_left rIL_w15ProjectionD8Device1_left 475 26 180 205527 4282641 = (1237394, 30358171) := by decide +kernel
private theorem w15ProjectionD8Device1_left_2 : pluckerChunk 148 42 42 18 190 18 21 cML_w15ProjectionD8Device1_left rIL_w15ProjectionD8Device1_left 475 26 154 1237394 30358171 = (2248703, 76574406) := by decide +kernel
private theorem w15ProjectionD8Device1_left_3 : pluckerChunk 148 42 42 18 190 18 21 cML_w15ProjectionD8Device1_left rIL_w15ProjectionD8Device1_left 475 26 128 2248703 76574406 = (2938912, 125929309) := by decide +kernel
private theorem w15ProjectionD8Device1_left_4 : pluckerChunk 148 42 42 18 190 18 21 cML_w15ProjectionD8Device1_left rIL_w15ProjectionD8Device1_left 475 26 102 2938912 125929309 = (3308021, 161725659) := by decide +kernel
private theorem w15ProjectionD8Device1_left_5 : pluckerChunk 148 42 42 18 190 18 21 cML_w15ProjectionD8Device1_left rIL_w15ProjectionD8Device1_left 475 26 76 3308021 161725659 = (3384465, 170911580) := by decide +kernel
private theorem w15ProjectionD8Device1_left_6 : pluckerChunk 148 42 42 18 190 18 21 cML_w15ProjectionD8Device1_left rIL_w15ProjectionD8Device1_left 475 26 50 3384465 170911580 = (3384465, 170911580) := by decide +kernel
private theorem w15ProjectionD8Device1_left_7 : pluckerChunk 148 42 42 18 190 18 21 cML_w15ProjectionD8Device1_left rIL_w15ProjectionD8Device1_left 475 26 24 3384465 170911580 = (3384465, 170911580) := by decide +kernel
private theorem w15ProjectionD8Device1_left_8 : pluckerChunk 148 42 42 18 190 18 21 cML_w15ProjectionD8Device1_left rIL_w15ProjectionD8Device1_left 475 24 0 3384465 170911580 = (3384465, 170911580) := by decide +kernel
private theorem w15ProjectionD8Device1_left : pluckerUGFast 148 42 42 18 190 18 = (3384465, 170911580) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD8Device1_left root_w15ProjectionD8Device1_left cm_w15ProjectionD8Device1_left rl_w15ProjectionD8Device1_left
  rw [show 42 + 190 = 26 + 206 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD8Device1_left_0]
  rw [show 206 = 26 + 180 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD8Device1_left_1]
  rw [show 180 = 26 + 154 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD8Device1_left_2]
  rw [show 154 = 26 + 128 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD8Device1_left_3]
  rw [show 128 = 26 + 102 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD8Device1_left_4]
  rw [show 102 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD8Device1_left_5]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD8Device1_left_6]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD8Device1_left_7]
  exact w15ProjectionD8Device1_left_8
theorem w15ProjectionD8Device1_ok : proved 2341 2600 w15ProjectionD8Device1 := by
  change skewCheck 2341 2600 25000000 18 ⟨108,148,42,42,18,24,473⟩ = true
  exact skewCheck_of_vals w15ProjectionD8Device1_count w15ProjectionD8Device1_rank w15ProjectionD8Device1_left w15ProjectionD8Device1_right (by decide +kernel)

def w15ProjectionD8Device2 : Device := ⟨⟨78,107,31,31,11,5,134⟩, 8500000, 11⟩
private theorem w15ProjectionD8Device2_count : triStatsFast 107 31 31 11 = (23310, 1421616, 450812) := by decide +kernel
private theorem w15ProjectionD8Device2_rank_0 : triRankChunk 78 31 31 11 70 38 0 = 235415 := by decide +kernel
private theorem w15ProjectionD8Device2_rank_1 : triRankChunk 78 31 31 11 38 0 235415 = 534959 := by decide +kernel
private theorem w15ProjectionD8Device2_rank : triRankFastB 78 107 31 31 11 = 534959 := by
  apply triRankFastB_of_chunk
  rw [show 107 + 1 = 70 + 38 by decide, triRankChunk_add, Nat.zero_add, w15ProjectionD8Device2_rank_0]
  exact w15ProjectionD8Device2_rank_1
private def cML_w15ProjectionD8Device2_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 162, 174, 186, 197, 207, 216, 224, 231, 237, 242, 246, 249, 251]
private def rIL_w15ProjectionD8Device2_right : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244]
private theorem cMF_w15ProjectionD8Device2_right : cFastB 31 31 11 138 31 31 = 252 := by decide +kernel
private theorem root_w15ProjectionD8Device2_right : Nat.sqrt 252 = 15 := by decide +kernel
private theorem cm_w15ProjectionD8Device2_right : buildCMid 31 31 11 138 (nmin (107 + 1) 31) 0 = cML_w15ProjectionD8Device2_right := by decide +kernel
private theorem rl_w15ProjectionD8Device2_right : buildRInf 5 252 200 1 = rIL_w15ProjectionD8Device2_right := by decide +kernel
private theorem w15ProjectionD8Device2_right_0 : pluckerChunk 107 31 31 11 138 5 15 cML_w15ProjectionD8Device2_right rIL_w15ProjectionD8Device2_right 252 26 143 0 0 = (156833, 1231970) := by decide +kernel
private theorem w15ProjectionD8Device2_right_1 : pluckerChunk 107 31 31 11 138 5 15 cML_w15ProjectionD8Device2_right rIL_w15ProjectionD8Device2_right 252 26 117 156833 1231970 = (642081, 9102891) := by decide +kernel
private theorem w15ProjectionD8Device2_right_2 : pluckerChunk 107 31 31 11 138 5 15 cML_w15ProjectionD8Device2_right rIL_w15ProjectionD8Device2_right 252 26 91 642081 9102891 = (979275, 22613583) := by decide +kernel
private theorem w15ProjectionD8Device2_right_3 : pluckerChunk 107 31 31 11 138 5 15 cML_w15ProjectionD8Device2_right rIL_w15ProjectionD8Device2_right 252 26 65 979275 22613583 = (1146118, 33471725) := by decide +kernel
private theorem w15ProjectionD8Device2_right_4 : pluckerChunk 107 31 31 11 138 5 15 cML_w15ProjectionD8Device2_right rIL_w15ProjectionD8Device2_right 252 26 39 1146118 33471725 = (1170126, 35549196) := by decide +kernel
private theorem w15ProjectionD8Device2_right_5 : pluckerChunk 107 31 31 11 138 5 15 cML_w15ProjectionD8Device2_right rIL_w15ProjectionD8Device2_right 252 26 13 1170126 35549196 = (1170126, 35549196) := by decide +kernel
private theorem w15ProjectionD8Device2_right_6 : pluckerChunk 107 31 31 11 138 5 15 cML_w15ProjectionD8Device2_right rIL_w15ProjectionD8Device2_right 252 13 0 1170126 35549196 = (1170126, 35549196) := by decide +kernel
private theorem w15ProjectionD8Device2_right : pluckerUGFast 107 31 31 11 138 5 = (1170126, 35549196) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD8Device2_right root_w15ProjectionD8Device2_right cm_w15ProjectionD8Device2_right rl_w15ProjectionD8Device2_right
  rw [show 31 + 138 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD8Device2_right_0]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD8Device2_right_1]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD8Device2_right_2]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD8Device2_right_3]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD8Device2_right_4]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD8Device2_right_5]
  exact w15ProjectionD8Device2_right_6
private def cML_w15ProjectionD8Device2_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 162, 174, 186, 197, 207, 216, 224, 231, 237, 242, 246, 249, 251]
private def rIL_w15ProjectionD8Device2_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243]
private theorem cMF_w15ProjectionD8Device2_left : cFastB 31 31 11 138 31 31 = 252 := by decide +kernel
private theorem root_w15ProjectionD8Device2_left : Nat.sqrt 252 = 15 := by decide +kernel
private theorem cm_w15ProjectionD8Device2_left : buildCMid 31 31 11 138 (nmin (107 + 1) 31) 0 = cML_w15ProjectionD8Device2_left := by decide +kernel
private theorem rl_w15ProjectionD8Device2_left : buildRInf 11 252 200 1 = rIL_w15ProjectionD8Device2_left := by decide +kernel
private theorem w15ProjectionD8Device2_left_0 : pluckerChunk 107 31 31 11 138 11 15 cML_w15ProjectionD8Device2_left rIL_w15ProjectionD8Device2_left 252 26 143 0 0 = (146477, 2029802) := by decide +kernel
private theorem w15ProjectionD8Device2_left_1 : pluckerChunk 107 31 31 11 138 11 15 cML_w15ProjectionD8Device2_left rIL_w15ProjectionD8Device2_left 252 26 117 146477 2029802 = (585821, 12266695) := by decide +kernel
private theorem w15ProjectionD8Device2_left_2 : pluckerChunk 107 31 31 11 138 11 15 cML_w15ProjectionD8Device2_left rIL_w15ProjectionD8Device2_left 252 26 91 585821 12266695 = (870651, 25951353) := by decide +kernel
private theorem w15ProjectionD8Device2_left_3 : pluckerChunk 107 31 31 11 138 11 15 cML_w15ProjectionD8Device2_left rIL_w15ProjectionD8Device2_left 252 26 65 870651 25951353 = (985385, 34280888) := by decide +kernel
private theorem w15ProjectionD8Device2_left_4 : pluckerChunk 107 31 31 11 138 11 15 cML_w15ProjectionD8Device2_left rIL_w15ProjectionD8Device2_left 252 26 39 985385 34280888 = (990299, 34742495) := by decide +kernel
private theorem w15ProjectionD8Device2_left_5 : pluckerChunk 107 31 31 11 138 11 15 cML_w15ProjectionD8Device2_left rIL_w15ProjectionD8Device2_left 252 26 13 990299 34742495 = (990299, 34742495) := by decide +kernel
private theorem w15ProjectionD8Device2_left_6 : pluckerChunk 107 31 31 11 138 11 15 cML_w15ProjectionD8Device2_left rIL_w15ProjectionD8Device2_left 252 13 0 990299 34742495 = (990299, 34742495) := by decide +kernel
private theorem w15ProjectionD8Device2_left : pluckerUGFast 107 31 31 11 138 11 = (990299, 34742495) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD8Device2_left root_w15ProjectionD8Device2_left cm_w15ProjectionD8Device2_left rl_w15ProjectionD8Device2_left
  rw [show 31 + 138 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD8Device2_left_0]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD8Device2_left_1]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD8Device2_left_2]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD8Device2_left_3]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD8Device2_left_4]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD8Device2_left_5]
  exact w15ProjectionD8Device2_left_6
theorem w15ProjectionD8Device2_ok : proved 2341 2600 w15ProjectionD8Device2 := by
  change skewCheck 2341 2600 8500000 11 ⟨78,107,31,31,11,5,134⟩ = true
  exact skewCheck_of_vals w15ProjectionD8Device2_count w15ProjectionD8Device2_rank w15ProjectionD8Device2_left w15ProjectionD8Device2_right (by decide +kernel)

def w15ProjectionD8Device3 : Device := ⟨⟨64,88,25,25,9,1,100⟩, 8500000, 9⟩
private theorem w15ProjectionD8Device3_count : triStatsFast 88 25 25 9 = (13005, 650760, 202980) := by decide +kernel
private theorem w15ProjectionD8Device3_rank_0 : triRankChunk 64 25 25 9 70 19 0 = 186445 := by decide +kernel
private theorem w15ProjectionD8Device3_rank_1 : triRankChunk 64 25 25 9 19 0 186445 = 245505 := by decide +kernel
private theorem w15ProjectionD8Device3_rank : triRankFastB 64 88 25 25 9 = 245505 := by
  apply triRankFastB_of_chunk
  rw [show 88 + 1 = 70 + 19 by decide, triRankChunk_add, Nat.zero_add, w15ProjectionD8Device3_rank_0]
  exact w15ProjectionD8Device3_rank_1
private def cML_w15ProjectionD8Device3_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 125, 134, 142, 149, 155, 160, 164, 167, 169]
private def rIL_w15ProjectionD8Device3_right : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166]
private theorem cMF_w15ProjectionD8Device3_right : cFastB 25 25 9 113 25 25 = 170 := by decide +kernel
private theorem root_w15ProjectionD8Device3_right : Nat.sqrt 170 = 13 := by decide +kernel
private theorem cm_w15ProjectionD8Device3_right : buildCMid 25 25 9 113 (nmin (88 + 1) 25) 0 = cML_w15ProjectionD8Device3_right := by decide +kernel
private theorem rl_w15ProjectionD8Device3_right : buildRInf 1 170 200 1 = rIL_w15ProjectionD8Device3_right := by decide +kernel
private theorem w15ProjectionD8Device3_right_0 : pluckerChunk 88 25 25 9 113 1 13 cML_w15ProjectionD8Device3_right rIL_w15ProjectionD8Device3_right 170 26 112 0 0 = (128556, 504804) := by decide +kernel
private theorem w15ProjectionD8Device3_right_1 : pluckerChunk 88 25 25 9 113 1 13 cML_w15ProjectionD8Device3_right rIL_w15ProjectionD8Device3_right 170 26 86 128556 504804 = (401787, 4344862) := by decide +kernel
private theorem w15ProjectionD8Device3_right_2 : pluckerChunk 88 25 25 9 113 1 13 cML_w15ProjectionD8Device3_right rIL_w15ProjectionD8Device3_right 170 26 60 401787 4344862 = (564547, 10547617) := by decide +kernel
private theorem w15ProjectionD8Device3_right_3 : pluckerChunk 88 25 25 9 113 1 13 cML_w15ProjectionD8Device3_right rIL_w15ProjectionD8Device3_right 170 26 34 564547 10547617 = (615227, 13650319) := by decide +kernel
private theorem w15ProjectionD8Device3_right_4 : pluckerChunk 88 25 25 9 113 1 13 cML_w15ProjectionD8Device3_right rIL_w15ProjectionD8Device3_right 170 26 8 615227 13650319 = (615742, 13692228) := by decide +kernel
private theorem w15ProjectionD8Device3_right_5 : pluckerChunk 88 25 25 9 113 1 13 cML_w15ProjectionD8Device3_right rIL_w15ProjectionD8Device3_right 170 8 0 615742 13692228 = (615742, 13692228) := by decide +kernel
private theorem w15ProjectionD8Device3_right : pluckerUGFast 88 25 25 9 113 1 = (615742, 13692228) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD8Device3_right root_w15ProjectionD8Device3_right cm_w15ProjectionD8Device3_right rl_w15ProjectionD8Device3_right
  rw [show 25 + 113 = 26 + 112 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD8Device3_right_0]
  rw [show 112 = 26 + 86 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD8Device3_right_1]
  rw [show 86 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD8Device3_right_2]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD8Device3_right_3]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD8Device3_right_4]
  exact w15ProjectionD8Device3_right_5
private def cML_w15ProjectionD8Device3_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 125, 134, 142, 149, 155, 160, 164, 167, 169]
private def rIL_w15ProjectionD8Device3_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154]
private theorem cMF_w15ProjectionD8Device3_left : cFastB 25 25 9 113 25 25 = 170 := by decide +kernel
private theorem root_w15ProjectionD8Device3_left : Nat.sqrt 170 = 13 := by decide +kernel
private theorem cm_w15ProjectionD8Device3_left : buildCMid 25 25 9 113 (nmin (88 + 1) 25) 0 = cML_w15ProjectionD8Device3_left := by decide +kernel
private theorem rl_w15ProjectionD8Device3_left : buildRInf 9 170 200 1 = rIL_w15ProjectionD8Device3_left := by decide +kernel
private theorem w15ProjectionD8Device3_left_0 : pluckerChunk 88 25 25 9 113 9 13 cML_w15ProjectionD8Device3_left rIL_w15ProjectionD8Device3_left 170 26 112 0 0 = (114945, 1374935) := by decide +kernel
private theorem w15ProjectionD8Device3_left_1 : pluckerChunk 88 25 25 9 113 9 13 cML_w15ProjectionD8Device3_left rIL_w15ProjectionD8Device3_left 170 26 86 114945 1374935 = (336902, 7000387) := by decide +kernel
private theorem w15ProjectionD8Device3_left_2 : pluckerChunk 88 25 25 9 113 9 13 cML_w15ProjectionD8Device3_left rIL_w15ProjectionD8Device3_left 170 26 60 336902 7000387 = (443970, 12388302) := by decide +kernel
private theorem w15ProjectionD8Device3_left_3 : pluckerChunk 88 25 25 9 113 9 13 cML_w15ProjectionD8Device3_left rIL_w15ProjectionD8Device3_left 170 26 34 443970 12388302 = (455867, 13233994) := by decide +kernel
private theorem w15ProjectionD8Device3_left_4 : pluckerChunk 88 25 25 9 113 9 13 cML_w15ProjectionD8Device3_left rIL_w15ProjectionD8Device3_left 170 26 8 455867 13233994 = (455867, 13233994) := by decide +kernel
private theorem w15ProjectionD8Device3_left_5 : pluckerChunk 88 25 25 9 113 9 13 cML_w15ProjectionD8Device3_left rIL_w15ProjectionD8Device3_left 170 8 0 455867 13233994 = (455867, 13233994) := by decide +kernel
private theorem w15ProjectionD8Device3_left : pluckerUGFast 88 25 25 9 113 9 = (455867, 13233994) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD8Device3_left root_w15ProjectionD8Device3_left cm_w15ProjectionD8Device3_left rl_w15ProjectionD8Device3_left
  rw [show 25 + 113 = 26 + 112 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD8Device3_left_0]
  rw [show 112 = 26 + 86 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD8Device3_left_1]
  rw [show 86 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD8Device3_left_2]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD8Device3_left_3]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD8Device3_left_4]
  exact w15ProjectionD8Device3_left_5
theorem w15ProjectionD8Device3_ok : proved 2341 2600 w15ProjectionD8Device3 := by
  change skewCheck 2341 2600 8500000 9 ⟨64,88,25,25,9,1,100⟩ = true
  exact skewCheck_of_vals w15ProjectionD8Device3_count w15ProjectionD8Device3_rank w15ProjectionD8Device3_left w15ProjectionD8Device3_right (by decide +kernel)

def w15ProjectionD8Device4 : Device := ⟨⟨73,100,31,31,13,3,56⟩, 199, 1⟩
private theorem w15ProjectionD8Device4_count : triStatsFast 100 31 31 13 = (22743, 1307257, 449141) := by decide +kernel
private theorem w15ProjectionD8Device4_rank_0 : triRankChunk 73 31 31 13 70 31 0 = 270253 := by decide +kernel
private theorem w15ProjectionD8Device4_rank_1 : triRankChunk 73 31 31 13 31 0 270253 = 483585 := by decide +kernel
private theorem w15ProjectionD8Device4_rank : triRankFastB 73 100 31 31 13 = 483585 := by
  apply triRankFastB_of_chunk
  rw [show 100 + 1 = 70 + 31 by decide, triRankChunk_add, Nat.zero_add, w15ProjectionD8Device4_rank_0]
  exact w15ProjectionD8Device4_rank_1
private def cML_w15ProjectionD8Device4_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 188, 200, 211, 221, 230, 238, 245, 251, 256, 260, 263, 265]
private def rIL_w15ProjectionD8Device4_right : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254]
private theorem cMF_w15ProjectionD8Device4_right : cFastB 31 31 13 131 31 31 = 266 := by decide +kernel
private theorem root_w15ProjectionD8Device4_right : Nat.sqrt 266 = 16 := by decide +kernel
private theorem cm_w15ProjectionD8Device4_right : buildCMid 31 31 13 131 (nmin (100 + 1) 31) 0 = cML_w15ProjectionD8Device4_right := by decide +kernel
private theorem rl_w15ProjectionD8Device4_right : buildRInf 3 266 200 1 = rIL_w15ProjectionD8Device4_right := by decide +kernel
private theorem w15ProjectionD8Device4_right_0 : pluckerChunk 100 31 31 13 131 3 16 cML_w15ProjectionD8Device4_right rIL_w15ProjectionD8Device4_right 266 26 136 0 0 = (148470, 868020) := by decide +kernel
private theorem w15ProjectionD8Device4_right_1 : pluckerChunk 100 31 31 13 131 3 16 cML_w15ProjectionD8Device4_right rIL_w15ProjectionD8Device4_right 266 26 110 148470 868020 = (633725, 7198886) := by decide +kernel
private theorem w15ProjectionD8Device4_right_2 : pluckerChunk 100 31 31 13 131 3 16 cML_w15ProjectionD8Device4_right rIL_w15ProjectionD8Device4_right 266 26 84 633725 7198886 = (969930, 19208267) := by decide +kernel
private theorem w15ProjectionD8Device4_right_3 : pluckerChunk 100 31 31 13 131 3 16 cML_w15ProjectionD8Device4_right rIL_w15ProjectionD8Device4_right 266 26 58 969930 19208267 = (1126465, 28661724) := by decide +kernel
private theorem w15ProjectionD8Device4_right_4 : pluckerChunk 100 31 31 13 131 3 16 cML_w15ProjectionD8Device4_right rIL_w15ProjectionD8Device4_right 266 26 32 1126465 28661724 = (1144825, 30152914) := by decide +kernel
private theorem w15ProjectionD8Device4_right_5 : pluckerChunk 100 31 31 13 131 3 16 cML_w15ProjectionD8Device4_right rIL_w15ProjectionD8Device4_right 266 26 6 1144825 30152914 = (1144825, 30152914) := by decide +kernel
private theorem w15ProjectionD8Device4_right_6 : pluckerChunk 100 31 31 13 131 3 16 cML_w15ProjectionD8Device4_right rIL_w15ProjectionD8Device4_right 266 6 0 1144825 30152914 = (1144825, 30152914) := by decide +kernel
private theorem w15ProjectionD8Device4_right : pluckerUGFast 100 31 31 13 131 3 = (1144825, 30152914) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD8Device4_right root_w15ProjectionD8Device4_right cm_w15ProjectionD8Device4_right rl_w15ProjectionD8Device4_right
  rw [show 31 + 131 = 26 + 136 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD8Device4_right_0]
  rw [show 136 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD8Device4_right_1]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD8Device4_right_2]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD8Device4_right_3]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD8Device4_right_4]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD8Device4_right_5]
  exact w15ProjectionD8Device4_right_6
private def cML_w15ProjectionD8Device4_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 188, 200, 211, 221, 230, 238, 245, 251, 256, 260, 263, 265]
private def rIL_w15ProjectionD8Device4_left : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253]
private theorem cMF_w15ProjectionD8Device4_left : cFastB 31 31 13 131 31 31 = 266 := by decide +kernel
private theorem root_w15ProjectionD8Device4_left : Nat.sqrt 266 = 16 := by decide +kernel
private theorem cm_w15ProjectionD8Device4_left : buildCMid 31 31 13 131 (nmin (100 + 1) 31) 0 = cML_w15ProjectionD8Device4_left := by decide +kernel
private theorem rl_w15ProjectionD8Device4_left : buildRInf 1 266 200 1 = rIL_w15ProjectionD8Device4_left := by decide +kernel
private theorem w15ProjectionD8Device4_left_0 : pluckerChunk 100 31 31 13 131 1 16 cML_w15ProjectionD8Device4_left rIL_w15ProjectionD8Device4_left 266 26 136 0 0 = (151928, 584268) := by decide +kernel
private theorem w15ProjectionD8Device4_left_1 : pluckerChunk 100 31 31 13 131 1 16 cML_w15ProjectionD8Device4_left rIL_w15ProjectionD8Device4_left 266 26 110 151928 584268 = (657779, 5688208) := by decide +kernel
private theorem w15ProjectionD8Device4_left_2 : pluckerChunk 100 31 31 13 131 1 16 cML_w15ProjectionD8Device4_left rIL_w15ProjectionD8Device4_left 266 26 84 657779 5688208 = (1024930, 17168485) := by decide +kernel
private theorem w15ProjectionD8Device4_left_3 : pluckerChunk 100 31 31 13 131 1 16 cML_w15ProjectionD8Device4_left rIL_w15ProjectionD8Device4_left 266 26 58 1024930 17168485 = (1212398, 27693502) := by decide +kernel
private theorem w15ProjectionD8Device4_left_4 : pluckerChunk 100 31 31 13 131 1 16 cML_w15ProjectionD8Device4_left rIL_w15ProjectionD8Device4_left 266 26 32 1212398 27693502 = (1246234, 30319254) := by decide +kernel
private theorem w15ProjectionD8Device4_left_5 : pluckerChunk 100 31 31 13 131 1 16 cML_w15ProjectionD8Device4_left rIL_w15ProjectionD8Device4_left 266 26 6 1246234 30319254 = (1246234, 30319254) := by decide +kernel
private theorem w15ProjectionD8Device4_left_6 : pluckerChunk 100 31 31 13 131 1 16 cML_w15ProjectionD8Device4_left rIL_w15ProjectionD8Device4_left 266 6 0 1246234 30319254 = (1246234, 30319254) := by decide +kernel
private theorem w15ProjectionD8Device4_left : pluckerUGFast 100 31 31 13 131 1 = (1246234, 30319254) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD8Device4_left root_w15ProjectionD8Device4_left cm_w15ProjectionD8Device4_left rl_w15ProjectionD8Device4_left
  rw [show 31 + 131 = 26 + 136 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD8Device4_left_0]
  rw [show 136 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD8Device4_left_1]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD8Device4_left_2]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD8Device4_left_3]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD8Device4_left_4]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD8Device4_left_5]
  exact w15ProjectionD8Device4_left_6
theorem w15ProjectionD8Device4_ok : proved 2341 2600 w15ProjectionD8Device4 := by
  change skewCheck 2341 2600 199 1 ⟨73,100,31,31,13,3,56⟩ = true
  exact skewCheck_of_vals w15ProjectionD8Device4_count w15ProjectionD8Device4_rank w15ProjectionD8Device4_left w15ProjectionD8Device4_right (by decide +kernel)

def w15ProjectionD8Device5 : Device := ⟨⟨41,56,17,17,7,1,134⟩, 99, 0⟩
private theorem w15ProjectionD8Device5_count : triStatsFast 56 17 17 7 = (4268, 136972, 45800) := by decide +kernel
private theorem w15ProjectionD8Device5_rank_0 : triRankChunk 41 17 17 7 57 0 0 = 51847 := by decide +kernel
private theorem w15ProjectionD8Device5_rank : triRankFastB 41 56 17 17 7 = 51847 := by
  apply triRankFastB_of_chunk
  exact w15ProjectionD8Device5_rank_0
private def cML_w15ProjectionD8Device5_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_w15ProjectionD8Device5_right : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87]
private theorem cMF_w15ProjectionD8Device5_right : cFastB 17 17 7 73 17 17 = 88 := by decide +kernel
private theorem root_w15ProjectionD8Device5_right : Nat.sqrt 88 = 9 := by decide +kernel
private theorem cm_w15ProjectionD8Device5_right : buildCMid 17 17 7 73 (nmin (56 + 1) 17) 0 = cML_w15ProjectionD8Device5_right := by decide +kernel
private theorem rl_w15ProjectionD8Device5_right : buildRInf 1 88 200 1 = rIL_w15ProjectionD8Device5_right := by decide +kernel
private theorem w15ProjectionD8Device5_right_0 : pluckerChunk 56 17 17 7 73 1 9 cML_w15ProjectionD8Device5_right rIL_w15ProjectionD8Device5_right 88 26 64 0 0 = (58596, 286682) := by decide +kernel
private theorem w15ProjectionD8Device5_right_1 : pluckerChunk 56 17 17 7 73 1 9 cML_w15ProjectionD8Device5_right rIL_w15ProjectionD8Device5_right 88 26 38 58596 286682 = (118256, 1494686) := by decide +kernel
private theorem w15ProjectionD8Device5_right_2 : pluckerChunk 56 17 17 7 73 1 9 cML_w15ProjectionD8Device5_right rIL_w15ProjectionD8Device5_right 88 26 12 118256 1494686 = (126536, 1829400) := by decide +kernel
private theorem w15ProjectionD8Device5_right_3 : pluckerChunk 56 17 17 7 73 1 9 cML_w15ProjectionD8Device5_right rIL_w15ProjectionD8Device5_right 88 12 0 126536 1829400 = (126536, 1829400) := by decide +kernel
private theorem w15ProjectionD8Device5_right : pluckerUGFast 56 17 17 7 73 1 = (126536, 1829400) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD8Device5_right root_w15ProjectionD8Device5_right cm_w15ProjectionD8Device5_right rl_w15ProjectionD8Device5_right
  rw [show 17 + 73 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD8Device5_right_0]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD8Device5_right_1]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD8Device5_right_2]
  exact w15ProjectionD8Device5_right_3
private def cML_w15ProjectionD8Device5_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_w15ProjectionD8Device5_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81]
private theorem cMF_w15ProjectionD8Device5_left : cFastB 17 17 7 73 17 17 = 88 := by decide +kernel
private theorem root_w15ProjectionD8Device5_left : Nat.sqrt 88 = 9 := by decide +kernel
private theorem cm_w15ProjectionD8Device5_left : buildCMid 17 17 7 73 (nmin (56 + 1) 17) 0 = cML_w15ProjectionD8Device5_left := by decide +kernel
private theorem rl_w15ProjectionD8Device5_left : buildRInf 0 88 200 1 = rIL_w15ProjectionD8Device5_left := by decide +kernel
private theorem w15ProjectionD8Device5_left_0 : pluckerChunk 56 17 17 7 73 0 9 cML_w15ProjectionD8Device5_left rIL_w15ProjectionD8Device5_left 88 26 64 0 0 = (60306, 219151) := by decide +kernel
private theorem w15ProjectionD8Device5_left_1 : pluckerChunk 56 17 17 7 73 0 9 cML_w15ProjectionD8Device5_left rIL_w15ProjectionD8Device5_left 88 26 38 60306 219151 = (125462, 1393350) := by decide +kernel
private theorem w15ProjectionD8Device5_left_2 : pluckerChunk 56 17 17 7 73 0 9 cML_w15ProjectionD8Device5_left rIL_w15ProjectionD8Device5_left 88 26 12 125462 1393350 = (136925, 1836410) := by decide +kernel
private theorem w15ProjectionD8Device5_left_3 : pluckerChunk 56 17 17 7 73 0 9 cML_w15ProjectionD8Device5_left rIL_w15ProjectionD8Device5_left 88 12 0 136925 1836410 = (136925, 1836410) := by decide +kernel
private theorem w15ProjectionD8Device5_left : pluckerUGFast 56 17 17 7 73 0 = (136925, 1836410) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD8Device5_left root_w15ProjectionD8Device5_left cm_w15ProjectionD8Device5_left rl_w15ProjectionD8Device5_left
  rw [show 17 + 73 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD8Device5_left_0]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD8Device5_left_1]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD8Device5_left_2]
  exact w15ProjectionD8Device5_left_3
theorem w15ProjectionD8Device5_ok : proved 2341 2600 w15ProjectionD8Device5 := by
  change skewCheck 2341 2600 99 0 ⟨41,56,17,17,7,1,134⟩ = true
  exact skewCheck_of_vals w15ProjectionD8Device5_count w15ProjectionD8Device5_rank w15ProjectionD8Device5_left w15ProjectionD8Device5_right (by decide +kernel)

def w15ProjectionD8Device6 : Device := ⟨⟨81,111,32,32,14,32,619⟩, 459, 1⟩
private theorem w15ProjectionD8Device6_count : triStatsFast 111 32 32 14 = (27360, 1730425, 561650) := by decide +kernel
private theorem w15ProjectionD8Device6_rank_0 : triRankChunk 81 32 32 14 70 42 0 = 256479 := by decide +kernel
private theorem w15ProjectionD8Device6_rank_1 : triRankChunk 81 32 32 14 42 0 256479 = 652439 := by decide +kernel
private theorem w15ProjectionD8Device6_rank : triRankFastB 81 111 32 32 14 = 652439 := by
  apply triRankFastB_of_chunk
  rw [show 111 + 1 = 70 + 42 by decide, triRankChunk_add, Nat.zero_add, w15ProjectionD8Device6_rank_0]
  exact w15ProjectionD8Device6_rank_1
private def cML_w15ProjectionD8Device6_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 194, 207, 219, 230, 240, 249, 257, 264, 270, 275, 279, 282, 284]
private def rIL_w15ProjectionD8Device6_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271]
private theorem cMF_w15ProjectionD8Device6_right : cFastB 32 32 14 143 32 32 = 285 := by decide +kernel
private theorem root_w15ProjectionD8Device6_right : Nat.sqrt 285 = 16 := by decide +kernel
private theorem cm_w15ProjectionD8Device6_right : buildCMid 32 32 14 143 (nmin (111 + 1) 32) 0 = cML_w15ProjectionD8Device6_right := by decide +kernel
private theorem rl_w15ProjectionD8Device6_right : buildRInf 32 285 200 1 = rIL_w15ProjectionD8Device6_right := by decide +kernel
private theorem w15ProjectionD8Device6_right_0 : pluckerChunk 111 32 32 14 143 32 16 cML_w15ProjectionD8Device6_right rIL_w15ProjectionD8Device6_right 285 26 149 0 0 = (117348, 4090176) := by decide +kernel
private theorem w15ProjectionD8Device6_right_1 : pluckerChunk 111 32 32 14 143 32 16 cML_w15ProjectionD8Device6_right rIL_w15ProjectionD8Device6_right 285 26 123 117348 4090176 = (488499, 20197129) := by decide +kernel
private theorem w15ProjectionD8Device6_right_2 : pluckerChunk 111 32 32 14 143 32 16 cML_w15ProjectionD8Device6_right rIL_w15ProjectionD8Device6_right 285 26 97 488499 20197129 = (688504, 33682873) := by decide +kernel
private theorem w15ProjectionD8Device6_right_3 : pluckerChunk 111 32 32 14 143 32 16 cML_w15ProjectionD8Device6_right rIL_w15ProjectionD8Device6_right 285 26 71 688504 33682873 = (719399, 36438115) := by decide +kernel
private theorem w15ProjectionD8Device6_right_4 : pluckerChunk 111 32 32 14 143 32 16 cML_w15ProjectionD8Device6_right rIL_w15ProjectionD8Device6_right 285 26 45 719399 36438115 = (719399, 36438115) := by decide +kernel
private theorem w15ProjectionD8Device6_right_5 : pluckerChunk 111 32 32 14 143 32 16 cML_w15ProjectionD8Device6_right rIL_w15ProjectionD8Device6_right 285 26 19 719399 36438115 = (719399, 36438115) := by decide +kernel
private theorem w15ProjectionD8Device6_right_6 : pluckerChunk 111 32 32 14 143 32 16 cML_w15ProjectionD8Device6_right rIL_w15ProjectionD8Device6_right 285 19 0 719399 36438115 = (719399, 36438115) := by decide +kernel
private theorem w15ProjectionD8Device6_right : pluckerUGFast 111 32 32 14 143 32 = (719399, 36438115) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD8Device6_right root_w15ProjectionD8Device6_right cm_w15ProjectionD8Device6_right rl_w15ProjectionD8Device6_right
  rw [show 32 + 143 = 26 + 149 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD8Device6_right_0]
  rw [show 149 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD8Device6_right_1]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD8Device6_right_2]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD8Device6_right_3]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD8Device6_right_4]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD8Device6_right_5]
  exact w15ProjectionD8Device6_right_6
private def cML_w15ProjectionD8Device6_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 194, 207, 219, 230, 240, 249, 257, 264, 270, 275, 279, 282, 284]
private def rIL_w15ProjectionD8Device6_left : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269]
private theorem cMF_w15ProjectionD8Device6_left : cFastB 32 32 14 143 32 32 = 285 := by decide +kernel
private theorem root_w15ProjectionD8Device6_left : Nat.sqrt 285 = 16 := by decide +kernel
private theorem cm_w15ProjectionD8Device6_left : buildCMid 32 32 14 143 (nmin (111 + 1) 32) 0 = cML_w15ProjectionD8Device6_left := by decide +kernel
private theorem rl_w15ProjectionD8Device6_left : buildRInf 1 285 200 1 = rIL_w15ProjectionD8Device6_left := by decide +kernel
private theorem w15ProjectionD8Device6_left_0 : pluckerChunk 111 32 32 14 143 1 16 cML_w15ProjectionD8Device6_left rIL_w15ProjectionD8Device6_left 285 26 149 0 0 = (170947, 656802) := by decide +kernel
private theorem w15ProjectionD8Device6_left_1 : pluckerChunk 111 32 32 14 143 1 16 cML_w15ProjectionD8Device6_left rIL_w15ProjectionD8Device6_left 285 26 123 170947 656802 = (785120, 6566644) := by decide +kernel
private theorem w15ProjectionD8Device6_left_2 : pluckerChunk 111 32 32 14 143 1 16 cML_w15ProjectionD8Device6_left rIL_w15ProjectionD8Device6_left 285 26 97 785120 6566644 = (1265428, 21090031) := by decide +kernel
private theorem w15ProjectionD8Device6_left_3 : pluckerChunk 111 32 32 14 143 1 16 cML_w15ProjectionD8Device6_left rIL_w15ProjectionD8Device6_left 285 26 71 1265428 21090031 = (1553313, 37082046) := by decide +kernel
private theorem w15ProjectionD8Device6_left_4 : pluckerChunk 111 32 32 14 143 1 16 cML_w15ProjectionD8Device6_left rIL_w15ProjectionD8Device6_left 285 26 45 1553313 37082046 = (1653693, 45022727) := by decide +kernel
private theorem w15ProjectionD8Device6_left_5 : pluckerChunk 111 32 32 14 143 1 16 cML_w15ProjectionD8Device6_left rIL_w15ProjectionD8Device6_left 285 26 19 1653693 45022727 = (1657083, 45359511) := by decide +kernel
private theorem w15ProjectionD8Device6_left_6 : pluckerChunk 111 32 32 14 143 1 16 cML_w15ProjectionD8Device6_left rIL_w15ProjectionD8Device6_left 285 19 0 1657083 45359511 = (1657083, 45359511) := by decide +kernel
private theorem w15ProjectionD8Device6_left : pluckerUGFast 111 32 32 14 143 1 = (1657083, 45359511) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD8Device6_left root_w15ProjectionD8Device6_left cm_w15ProjectionD8Device6_left rl_w15ProjectionD8Device6_left
  rw [show 32 + 143 = 26 + 149 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD8Device6_left_0]
  rw [show 149 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD8Device6_left_1]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD8Device6_left_2]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD8Device6_left_3]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD8Device6_left_4]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD8Device6_left_5]
  exact w15ProjectionD8Device6_left_6
theorem w15ProjectionD8Device6_ok : proved 2341 2600 w15ProjectionD8Device6 := by
  change skewCheck 2341 2600 459 1 ⟨81,111,32,32,14,32,619⟩ = true
  exact skewCheck_of_vals w15ProjectionD8Device6_count w15ProjectionD8Device6_rank w15ProjectionD8Device6_left w15ProjectionD8Device6_right (by decide +kernel)


end Koala7039.Projection

end BundlePiece0

section BundlePiece1

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

def w15ProjectionD8Device7 : Device := ⟨⟨69,94,29,29,12,9,76⟩, 229, 0⟩
private theorem w15ProjectionD8Device7_count : triStatsFast 94 29 29 12 = (18837, 1017120, 347282) := by decide +kernel
private theorem w15ProjectionD8Device7_rank_0 : triRankChunk 69 29 29 12 70 25 0 = 254120 := by decide +kernel
private theorem w15ProjectionD8Device7_rank_1 : triRankChunk 69 29 29 12 25 0 254120 = 382008 := by decide +kernel
private theorem w15ProjectionD8Device7_rank : triRankFastB 69 94 29 29 12 = 382008 := by
  apply triRankFastB_of_chunk
  rw [show 94 + 1 = 70 + 25 by decide, triRankChunk_add, Nat.zero_add, w15ProjectionD8Device7_rank_0]
  exact w15ProjectionD8Device7_rank_1
private def cML_w15ProjectionD8Device7_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_w15ProjectionD8Device7_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226]
private theorem cMF_w15ProjectionD8Device7_right : cFastB 29 29 12 123 29 29 = 234 := by decide +kernel
private theorem root_w15ProjectionD8Device7_right : Nat.sqrt 234 = 15 := by decide +kernel
private theorem cm_w15ProjectionD8Device7_right : buildCMid 29 29 12 123 (nmin (94 + 1) 29) 0 = cML_w15ProjectionD8Device7_right := by decide +kernel
private theorem rl_w15ProjectionD8Device7_right : buildRInf 9 234 200 1 = rIL_w15ProjectionD8Device7_right := by decide +kernel
private theorem w15ProjectionD8Device7_right_0 : pluckerChunk 94 29 29 12 123 9 15 cML_w15ProjectionD8Device7_right rIL_w15ProjectionD8Device7_right 234 26 126 0 0 = (127722, 1513728) := by decide +kernel
private theorem w15ProjectionD8Device7_right_1 : pluckerChunk 94 29 29 12 123 9 15 cML_w15ProjectionD8Device7_right rIL_w15ProjectionD8Device7_right 234 26 100 127722 1513728 = (475810, 9150388) := by decide +kernel
private theorem w15ProjectionD8Device7_right_2 : pluckerChunk 94 29 29 12 123 9 15 cML_w15ProjectionD8Device7_right rIL_w15ProjectionD8Device7_right 234 26 74 475810 9150388 = (672188, 18335317) := by decide +kernel
private theorem w15ProjectionD8Device7_right_3 : pluckerChunk 94 29 29 12 123 9 15 cML_w15ProjectionD8Device7_right rIL_w15ProjectionD8Device7_right 234 26 48 672188 18335317 = (718197, 21521113) := by decide +kernel
private theorem w15ProjectionD8Device7_right_4 : pluckerChunk 94 29 29 12 123 9 15 cML_w15ProjectionD8Device7_right rIL_w15ProjectionD8Device7_right 234 26 22 718197 21521113 = (718197, 21521113) := by decide +kernel
private theorem w15ProjectionD8Device7_right_5 : pluckerChunk 94 29 29 12 123 9 15 cML_w15ProjectionD8Device7_right rIL_w15ProjectionD8Device7_right 234 22 0 718197 21521113 = (718197, 21521113) := by decide +kernel
private theorem w15ProjectionD8Device7_right : pluckerUGFast 94 29 29 12 123 9 = (718197, 21521113) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD8Device7_right root_w15ProjectionD8Device7_right cm_w15ProjectionD8Device7_right rl_w15ProjectionD8Device7_right
  rw [show 29 + 123 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD8Device7_right_0]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD8Device7_right_1]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD8Device7_right_2]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD8Device7_right_3]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD8Device7_right_4]
  exact w15ProjectionD8Device7_right_5
private def cML_w15ProjectionD8Device7_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_w15ProjectionD8Device7_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225]
private theorem cMF_w15ProjectionD8Device7_left : cFastB 29 29 12 123 29 29 = 234 := by decide +kernel
private theorem root_w15ProjectionD8Device7_left : Nat.sqrt 234 = 15 := by decide +kernel
private theorem cm_w15ProjectionD8Device7_left : buildCMid 29 29 12 123 (nmin (94 + 1) 29) 0 = cML_w15ProjectionD8Device7_left := by decide +kernel
private theorem rl_w15ProjectionD8Device7_left : buildRInf 0 234 200 1 = rIL_w15ProjectionD8Device7_left := by decide +kernel
private theorem w15ProjectionD8Device7_left_0 : pluckerChunk 94 29 29 12 123 0 15 cML_w15ProjectionD8Device7_left rIL_w15ProjectionD8Device7_left 234 26 126 0 0 = (143283, 408015) := by decide +kernel
private theorem w15ProjectionD8Device7_left_1 : pluckerChunk 94 29 29 12 123 0 15 cML_w15ProjectionD8Device7_left rIL_w15ProjectionD8Device7_left 234 26 100 143283 408015 = (569279, 4419557) := by decide +kernel
private theorem w15ProjectionD8Device7_left_2 : pluckerChunk 94 29 29 12 123 0 15 cML_w15ProjectionD8Device7_left rIL_w15ProjectionD8Device7_left 234 26 74 569279 4419557 = (863787, 13496122) := by decide +kernel
private theorem w15ProjectionD8Device7_left_3 : pluckerChunk 94 29 29 12 123 0 15 cML_w15ProjectionD8Device7_left rIL_w15ProjectionD8Device7_left 234 26 48 863787 13496122 = (1000452, 21061574) := by decide +kernel
private theorem w15ProjectionD8Device7_left_4 : pluckerChunk 94 29 29 12 123 0 15 cML_w15ProjectionD8Device7_left rIL_w15ProjectionD8Device7_left 234 26 22 1000452 21061574 = (1016577, 22284796) := by decide +kernel
private theorem w15ProjectionD8Device7_left_5 : pluckerChunk 94 29 29 12 123 0 15 cML_w15ProjectionD8Device7_left rIL_w15ProjectionD8Device7_left 234 22 0 1016577 22284796 = (1016577, 22284796) := by decide +kernel
private theorem w15ProjectionD8Device7_left : pluckerUGFast 94 29 29 12 123 0 = (1016577, 22284796) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD8Device7_left root_w15ProjectionD8Device7_left cm_w15ProjectionD8Device7_left rl_w15ProjectionD8Device7_left
  rw [show 29 + 123 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD8Device7_left_0]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD8Device7_left_1]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD8Device7_left_2]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD8Device7_left_3]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD8Device7_left_4]
  exact w15ProjectionD8Device7_left_5
theorem w15ProjectionD8Device7_ok : proved 2341 2600 w15ProjectionD8Device7 := by
  change skewCheck 2341 2600 229 0 ⟨69,94,29,29,12,9,76⟩ = true
  exact skewCheck_of_vals w15ProjectionD8Device7_count w15ProjectionD8Device7_rank w15ProjectionD8Device7_left w15ProjectionD8Device7_right (by decide +kernel)

def w15ProjectionD8Device8 : Device := ⟨⟨44,60,18,18,7,2,88⟩, 229, 0⟩
private theorem w15ProjectionD8Device8_count : triStatsFast 60 18 18 7 = (4992, 171400, 56384) := by decide +kernel
private theorem w15ProjectionD8Device8_rank_0 : triRankChunk 44 18 18 7 61 0 0 = 65271 := by decide +kernel
private theorem w15ProjectionD8Device8_rank : triRankFastB 44 60 18 18 7 = 65271 := by
  apply triRankFastB_of_chunk
  exact w15ProjectionD8Device8_rank_0
private def cML_w15ProjectionD8Device8_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 75, 81, 86, 90, 93, 95]
private def rIL_w15ProjectionD8Device8_right : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91]
private theorem cMF_w15ProjectionD8Device8_right : cFastB 18 18 7 78 18 18 = 96 := by decide +kernel
private theorem root_w15ProjectionD8Device8_right : Nat.sqrt 96 = 9 := by decide +kernel
private theorem cm_w15ProjectionD8Device8_right : buildCMid 18 18 7 78 (nmin (60 + 1) 18) 0 = cML_w15ProjectionD8Device8_right := by decide +kernel
private theorem rl_w15ProjectionD8Device8_right : buildRInf 2 96 200 1 = rIL_w15ProjectionD8Device8_right := by decide +kernel
private theorem w15ProjectionD8Device8_right_0 : pluckerChunk 60 18 18 7 78 2 9 cML_w15ProjectionD8Device8_right rIL_w15ProjectionD8Device8_right 96 26 70 0 0 = (65167, 383609) := by decide +kernel
private theorem w15ProjectionD8Device8_right_1 : pluckerChunk 60 18 18 7 78 2 9 cML_w15ProjectionD8Device8_right rIL_w15ProjectionD8Device8_right 96 26 44 65167 383609 = (136482, 1916218) := by decide +kernel
private theorem w15ProjectionD8Device8_right_2 : pluckerChunk 60 18 18 7 78 2 9 cML_w15ProjectionD8Device8_right rIL_w15ProjectionD8Device8_right 96 26 18 136482 1916218 = (148893, 2441401) := by decide +kernel
private theorem w15ProjectionD8Device8_right_3 : pluckerChunk 60 18 18 7 78 2 9 cML_w15ProjectionD8Device8_right rIL_w15ProjectionD8Device8_right 96 18 0 148893 2441401 = (148893, 2441401) := by decide +kernel
private theorem w15ProjectionD8Device8_right : pluckerUGFast 60 18 18 7 78 2 = (148893, 2441401) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD8Device8_right root_w15ProjectionD8Device8_right cm_w15ProjectionD8Device8_right rl_w15ProjectionD8Device8_right
  rw [show 18 + 78 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD8Device8_right_0]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD8Device8_right_1]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD8Device8_right_2]
  exact w15ProjectionD8Device8_right_3
private def cML_w15ProjectionD8Device8_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 75, 81, 86, 90, 93, 95]
private def rIL_w15ProjectionD8Device8_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90]
private theorem cMF_w15ProjectionD8Device8_left : cFastB 18 18 7 78 18 18 = 96 := by decide +kernel
private theorem root_w15ProjectionD8Device8_left : Nat.sqrt 96 = 9 := by decide +kernel
private theorem cm_w15ProjectionD8Device8_left : buildCMid 18 18 7 78 (nmin (60 + 1) 18) 0 = cML_w15ProjectionD8Device8_left := by decide +kernel
private theorem rl_w15ProjectionD8Device8_left : buildRInf 0 96 200 1 = rIL_w15ProjectionD8Device8_left := by decide +kernel
private theorem w15ProjectionD8Device8_left_0 : pluckerChunk 60 18 18 7 78 0 9 cML_w15ProjectionD8Device8_left rIL_w15ProjectionD8Device8_left 96 26 70 0 0 = (68546, 239389) := by decide +kernel
private theorem w15ProjectionD8Device8_left_1 : pluckerChunk 60 18 18 7 78 0 9 cML_w15ProjectionD8Device8_left rIL_w15ProjectionD8Device8_left 96 26 44 68546 239389 = (150859, 1666510) := by decide +kernel
private theorem w15ProjectionD8Device8_left_2 : pluckerChunk 60 18 18 7 78 0 9 cML_w15ProjectionD8Device8_left rIL_w15ProjectionD8Device8_left 96 26 18 150859 1666510 = (171250, 2463168) := by decide +kernel
private theorem w15ProjectionD8Device8_left_3 : pluckerChunk 60 18 18 7 78 0 9 cML_w15ProjectionD8Device8_left rIL_w15ProjectionD8Device8_left 96 18 0 171250 2463168 = (171250, 2463168) := by decide +kernel
private theorem w15ProjectionD8Device8_left : pluckerUGFast 60 18 18 7 78 0 = (171250, 2463168) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD8Device8_left root_w15ProjectionD8Device8_left cm_w15ProjectionD8Device8_left rl_w15ProjectionD8Device8_left
  rw [show 18 + 78 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD8Device8_left_0]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD8Device8_left_1]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD8Device8_left_2]
  exact w15ProjectionD8Device8_left_3
theorem w15ProjectionD8Device8_ok : proved 2341 2600 w15ProjectionD8Device8 := by
  change skewCheck 2341 2600 229 0 ⟨44,60,18,18,7,2,88⟩ = true
  exact skewCheck_of_vals w15ProjectionD8Device8_count w15ProjectionD8Device8_rank w15ProjectionD8Device8_left w15ProjectionD8Device8_right (by decide +kernel)

def w15ProjectionD8Device9 : Device := ⟨⟨36,49,14,14,5,0,137⟩, 229, 0⟩
private theorem w15ProjectionD8Device9_count : triStatsFast 49 14 14 5 = (2580, 71905, 22335) := by decide +kernel
private theorem w15ProjectionD8Device9_rank_0 : triRankChunk 36 14 14 5 50 0 0 = 28020 := by decide +kernel
private theorem w15ProjectionD8Device9_rank : triRankFastB 36 49 14 14 5 = 28020 := by
  apply triRankFastB_of_chunk
  exact w15ProjectionD8Device9_rank_0
private def cML_w15ProjectionD8Device9_right : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 50, 54, 57, 59]
private def rIL_w15ProjectionD8Device9_right : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56]
private theorem cMF_w15ProjectionD8Device9_right : cFastB 14 14 5 63 14 14 = 60 := by decide +kernel
private theorem root_w15ProjectionD8Device9_right : Nat.sqrt 60 = 7 := by decide +kernel
private theorem cm_w15ProjectionD8Device9_right : buildCMid 14 14 5 63 (nmin (49 + 1) 14) 0 = cML_w15ProjectionD8Device9_right := by decide +kernel
private theorem rl_w15ProjectionD8Device9_right : buildRInf 0 60 200 1 = rIL_w15ProjectionD8Device9_right := by decide +kernel
private theorem w15ProjectionD8Device9_right_0 : pluckerChunk 49 14 14 5 63 0 7 cML_w15ProjectionD8Device9_right rIL_w15ProjectionD8Device9_right 60 26 51 0 0 = (39963, 177812) := by decide +kernel
private theorem w15ProjectionD8Device9_right_1 : pluckerChunk 49 14 14 5 63 0 7 cML_w15ProjectionD8Device9_right rIL_w15ProjectionD8Device9_right 60 26 25 39963 177812 = (70178, 802479) := by decide +kernel
private theorem w15ProjectionD8Device9_right_2 : pluckerChunk 49 14 14 5 63 0 7 cML_w15ProjectionD8Device9_right rIL_w15ProjectionD8Device9_right 60 25 0 70178 802479 = (71782, 865907) := by decide +kernel
private theorem w15ProjectionD8Device9_right : pluckerUGFast 49 14 14 5 63 0 = (71782, 865907) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD8Device9_right root_w15ProjectionD8Device9_right cm_w15ProjectionD8Device9_right rl_w15ProjectionD8Device9_right
  rw [show 14 + 63 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD8Device9_right_0]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD8Device9_right_1]
  exact w15ProjectionD8Device9_right_2
private def cML_w15ProjectionD8Device9_left : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 50, 54, 57, 59]
private def rIL_w15ProjectionD8Device9_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56]
private theorem cMF_w15ProjectionD8Device9_left : cFastB 14 14 5 63 14 14 = 60 := by decide +kernel
private theorem root_w15ProjectionD8Device9_left : Nat.sqrt 60 = 7 := by decide +kernel
private theorem cm_w15ProjectionD8Device9_left : buildCMid 14 14 5 63 (nmin (49 + 1) 14) 0 = cML_w15ProjectionD8Device9_left := by decide +kernel
private theorem rl_w15ProjectionD8Device9_left : buildRInf 0 60 200 1 = rIL_w15ProjectionD8Device9_left := by decide +kernel
private theorem w15ProjectionD8Device9_left_0 : pluckerChunk 49 14 14 5 63 0 7 cML_w15ProjectionD8Device9_left rIL_w15ProjectionD8Device9_left 60 26 51 0 0 = (39963, 177812) := by decide +kernel
private theorem w15ProjectionD8Device9_left_1 : pluckerChunk 49 14 14 5 63 0 7 cML_w15ProjectionD8Device9_left rIL_w15ProjectionD8Device9_left 60 26 25 39963 177812 = (70178, 802479) := by decide +kernel
private theorem w15ProjectionD8Device9_left_2 : pluckerChunk 49 14 14 5 63 0 7 cML_w15ProjectionD8Device9_left rIL_w15ProjectionD8Device9_left 60 25 0 70178 802479 = (71782, 865907) := by decide +kernel
private theorem w15ProjectionD8Device9_left : pluckerUGFast 49 14 14 5 63 0 = (71782, 865907) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD8Device9_left root_w15ProjectionD8Device9_left cm_w15ProjectionD8Device9_left rl_w15ProjectionD8Device9_left
  rw [show 14 + 63 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD8Device9_left_0]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD8Device9_left_1]
  exact w15ProjectionD8Device9_left_2
theorem w15ProjectionD8Device9_ok : proved 2341 2600 w15ProjectionD8Device9 := by
  change skewCheck 2341 2600 229 0 ⟨36,49,14,14,5,0,137⟩ = true
  exact skewCheck_of_vals w15ProjectionD8Device9_count w15ProjectionD8Device9_rank w15ProjectionD8Device9_left w15ProjectionD8Device9_right (by decide +kernel)


end Koala7039.Projection

end BundlePiece1
