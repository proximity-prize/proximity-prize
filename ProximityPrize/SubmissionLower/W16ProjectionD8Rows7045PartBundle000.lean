import ProximityPrize.SubmissionLower.Device7039

section BundlePiece0

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

def w16ProjectionD8Device1 : Device := ⟨⟨125,171,50,50,21,29,294⟩, 25000000, 21⟩
private theorem w16ProjectionD8Device1_count : triStatsFast 171 50 50 21 = (97020, 9469955, 3107863) := by decide +kernel
private theorem w16ProjectionD8Device1_rank_0 : triRankChunk 125 50 50 21 70 102 0 = 358745 := by decide +kernel
private theorem w16ProjectionD8Device1_rank_1 : triRankChunk 125 50 50 21 70 32 358745 = 2969344 := by decide +kernel
private theorem w16ProjectionD8Device1_rank_2 : triRankChunk 125 50 50 21 32 0 2969344 = 3556664 := by decide +kernel
private theorem w16ProjectionD8Device1_rank : triRankFastB 125 171 50 50 21 = 3556664 := by
  apply triRankFastB_of_chunk
  rw [show 171 + 1 = 70 + 102 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD8Device1_rank_0]
  rw [show 102 = 70 + 32 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD8Device1_rank_1]
  exact w16ProjectionD8Device1_rank_2
private def cML_w16ProjectionD8Device1_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 429, 450, 470, 489, 507, 524, 540, 555, 569, 582, 594, 605, 615, 624, 632, 639, 645, 650, 654, 657, 659]
private def rIL_w16ProjectionD8Device1_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631]
private theorem cMF_w16ProjectionD8Device1_right : cFastB 50 50 21 221 50 50 = 660 := by decide +kernel
private theorem root_w16ProjectionD8Device1_right : Nat.sqrt 660 = 25 := by decide +kernel
private theorem cm_w16ProjectionD8Device1_right : buildCMid 50 50 21 221 (nmin (171 + 1) 50) 0 = cML_w16ProjectionD8Device1_right := by decide +kernel
private theorem rl_w16ProjectionD8Device1_right : buildRInf 29 660 200 1 = rIL_w16ProjectionD8Device1_right := by decide +kernel
private theorem w16ProjectionD8Device1_right_0 : pluckerChunk 171 50 50 21 221 29 25 cML_w16ProjectionD8Device1_right rIL_w16ProjectionD8Device1_right 660 26 245 0 0 = (226275, 7203510) := by decide +kernel
private theorem w16ProjectionD8Device1_right_1 : pluckerChunk 171 50 50 21 221 29 25 cML_w16ProjectionD8Device1_right rIL_w16ProjectionD8Device1_right 660 26 219 226275 7203510 = (1505747, 51442919) := by decide +kernel
private theorem w16ProjectionD8Device1_right_2 : pluckerChunk 171 50 50 21 221 29 25 cML_w16ProjectionD8Device1_right rIL_w16ProjectionD8Device1_right 660 26 193 1505747 51442919 = (3166410, 134448106) := by decide +kernel
private theorem w16ProjectionD8Device1_right_3 : pluckerChunk 171 50 50 21 221 29 25 cML_w16ProjectionD8Device1_right rIL_w16ProjectionD8Device1_right 660 26 167 3166410 134448106 = (4380870, 226623306) := by decide +kernel
private theorem w16ProjectionD8Device1_right_4 : pluckerChunk 171 50 50 21 221 29 25 cML_w16ProjectionD8Device1_right rIL_w16ProjectionD8Device1_right 660 26 141 4380870 226623306 = (5149170, 304764746) := by decide +kernel
private theorem w16ProjectionD8Device1_right_5 : pluckerChunk 171 50 50 21 221 29 25 cML_w16ProjectionD8Device1_right rIL_w16ProjectionD8Device1_right 660 26 115 5149170 304764746 = (5473711, 345981593) := by decide +kernel
private theorem w16ProjectionD8Device1_right_6 : pluckerChunk 171 50 50 21 221 29 25 cML_w16ProjectionD8Device1_right rIL_w16ProjectionD8Device1_right 660 26 89 5473711 345981593 = (5498415, 349696653) := by decide +kernel
private theorem w16ProjectionD8Device1_right_7 : pluckerChunk 171 50 50 21 221 29 25 cML_w16ProjectionD8Device1_right rIL_w16ProjectionD8Device1_right 660 26 63 5498415 349696653 = (5498415, 349696653) := by decide +kernel
private theorem w16ProjectionD8Device1_right_8 : pluckerChunk 171 50 50 21 221 29 25 cML_w16ProjectionD8Device1_right rIL_w16ProjectionD8Device1_right 660 26 37 5498415 349696653 = (5498415, 349696653) := by decide +kernel
private theorem w16ProjectionD8Device1_right_9 : pluckerChunk 171 50 50 21 221 29 25 cML_w16ProjectionD8Device1_right rIL_w16ProjectionD8Device1_right 660 26 11 5498415 349696653 = (5498415, 349696653) := by decide +kernel
private theorem w16ProjectionD8Device1_right_10 : pluckerChunk 171 50 50 21 221 29 25 cML_w16ProjectionD8Device1_right rIL_w16ProjectionD8Device1_right 660 11 0 5498415 349696653 = (5498415, 349696653) := by decide +kernel
private theorem w16ProjectionD8Device1_right : pluckerUGFast 171 50 50 21 221 29 = (5498415, 349696653) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device1_right root_w16ProjectionD8Device1_right cm_w16ProjectionD8Device1_right rl_w16ProjectionD8Device1_right
  rw [show 50 + 221 = 26 + 245 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device1_right_0]
  rw [show 245 = 26 + 219 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device1_right_1]
  rw [show 219 = 26 + 193 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device1_right_2]
  rw [show 193 = 26 + 167 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device1_right_3]
  rw [show 167 = 26 + 141 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device1_right_4]
  rw [show 141 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device1_right_5]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device1_right_6]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device1_right_7]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device1_right_8]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device1_right_9]
  exact w16ProjectionD8Device1_right_10
private def cML_w16ProjectionD8Device1_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 429, 450, 470, 489, 507, 524, 540, 555, 569, 582, 594, 605, 615, 624, 632, 639, 645, 650, 654, 657, 659]
private def rIL_w16ProjectionD8Device1_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 396, 429, 463, 497, 532, 567, 603, 639]
private theorem cMF_w16ProjectionD8Device1_left : cFastB 50 50 21 221 50 50 = 660 := by decide +kernel
private theorem root_w16ProjectionD8Device1_left : Nat.sqrt 660 = 25 := by decide +kernel
private theorem cm_w16ProjectionD8Device1_left : buildCMid 50 50 21 221 (nmin (171 + 1) 50) 0 = cML_w16ProjectionD8Device1_left := by decide +kernel
private theorem rl_w16ProjectionD8Device1_left : buildRInf 21 660 200 1 = rIL_w16ProjectionD8Device1_left := by decide +kernel
private theorem w16ProjectionD8Device1_left_0 : pluckerChunk 171 50 50 21 221 21 25 cML_w16ProjectionD8Device1_left rIL_w16ProjectionD8Device1_left 660 26 245 0 0 = (240107, 5722702) := by decide +kernel
private theorem w16ProjectionD8Device1_left_1 : pluckerChunk 171 50 50 21 221 21 25 cML_w16ProjectionD8Device1_left rIL_w16ProjectionD8Device1_left 660 26 219 240107 5722702 = (1607079, 42033755) := by decide +kernel
private theorem w16ProjectionD8Device1_left_2 : pluckerChunk 171 50 50 21 221 21 25 cML_w16ProjectionD8Device1_left rIL_w16ProjectionD8Device1_left 660 26 193 1607079 42033755 = (3407683, 117362958) := by decide +kernel
private theorem w16ProjectionD8Device1_left_3 : pluckerChunk 171 50 50 21 221 21 25 cML_w16ProjectionD8Device1_left rIL_w16ProjectionD8Device1_left 660 26 167 3407683 117362958 = (4762153, 209136848) := by decide +kernel
private theorem w16ProjectionD8Device1_left_4 : pluckerChunk 171 50 50 21 221 21 25 cML_w16ProjectionD8Device1_left rIL_w16ProjectionD8Device1_left 660 26 141 4762153 209136848 = (5670463, 294157498) := by decide +kernel
private theorem w16ProjectionD8Device1_left_5 : pluckerChunk 171 50 50 21 221 21 25 cML_w16ProjectionD8Device1_left rIL_w16ProjectionD8Device1_left 660 26 115 5670463 294157498 = (6132694, 349233359) := by decide +kernel
private theorem w16ProjectionD8Device1_left_6 : pluckerChunk 171 50 50 21 221 21 25 cML_w16ProjectionD8Device1_left rIL_w16ProjectionD8Device1_left 660 26 89 6132694 349233359 = (6213628, 360791378) := by decide +kernel
private theorem w16ProjectionD8Device1_left_7 : pluckerChunk 171 50 50 21 221 21 25 cML_w16ProjectionD8Device1_left rIL_w16ProjectionD8Device1_left 660 26 63 6213628 360791378 = (6213628, 360791378) := by decide +kernel
private theorem w16ProjectionD8Device1_left_8 : pluckerChunk 171 50 50 21 221 21 25 cML_w16ProjectionD8Device1_left rIL_w16ProjectionD8Device1_left 660 26 37 6213628 360791378 = (6213628, 360791378) := by decide +kernel
private theorem w16ProjectionD8Device1_left_9 : pluckerChunk 171 50 50 21 221 21 25 cML_w16ProjectionD8Device1_left rIL_w16ProjectionD8Device1_left 660 26 11 6213628 360791378 = (6213628, 360791378) := by decide +kernel
private theorem w16ProjectionD8Device1_left_10 : pluckerChunk 171 50 50 21 221 21 25 cML_w16ProjectionD8Device1_left rIL_w16ProjectionD8Device1_left 660 11 0 6213628 360791378 = (6213628, 360791378) := by decide +kernel
private theorem w16ProjectionD8Device1_left : pluckerUGFast 171 50 50 21 221 21 = (6213628, 360791378) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device1_left root_w16ProjectionD8Device1_left cm_w16ProjectionD8Device1_left rl_w16ProjectionD8Device1_left
  rw [show 50 + 221 = 26 + 245 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device1_left_0]
  rw [show 245 = 26 + 219 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device1_left_1]
  rw [show 219 = 26 + 193 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device1_left_2]
  rw [show 193 = 26 + 167 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device1_left_3]
  rw [show 167 = 26 + 141 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device1_left_4]
  rw [show 141 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device1_left_5]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device1_left_6]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device1_left_7]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device1_left_8]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device1_left_9]
  exact w16ProjectionD8Device1_left_10
theorem w16ProjectionD8Device1_ok : proved 2601 2750 w16ProjectionD8Device1 := by
  change skewCheck 2601 2750 25000000 21 ⟨125,171,50,50,21,29,294⟩ = true
  exact skewCheck_of_vals w16ProjectionD8Device1_count w16ProjectionD8Device1_rank w16ProjectionD8Device1_left w16ProjectionD8Device1_right (by decide +kernel)

def w16ProjectionD8Device2 : Device := ⟨⟨108,148,42,42,18,24,371⟩, 25000000, 18⟩
private theorem w16ProjectionD8Device2_count : triStatsFast 148 42 42 18 = (60800, 5118125, 1639130) := by decide +kernel
private theorem w16ProjectionD8Device2_rank_0 : triRankChunk 108 42 42 18 70 79 0 = 301599 := by decide +kernel
private theorem w16ProjectionD8Device2_rank_1 : triRankChunk 108 42 42 18 70 9 301599 = 1916514 := by decide +kernel
private theorem w16ProjectionD8Device2_rank_2 : triRankChunk 108 42 42 18 9 0 1916514 = 1933344 := by decide +kernel
private theorem w16ProjectionD8Device2_rank : triRankFastB 108 148 42 42 18 = 1933344 := by
  apply triRankFastB_of_chunk
  rw [show 148 + 1 = 70 + 79 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD8Device2_rank_0]
  rw [show 79 = 70 + 9 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD8Device2_rank_1]
  exact w16ProjectionD8Device2_rank_2
private def cML_w16ProjectionD8Device2_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 322, 339, 355, 370, 384, 397, 409, 420, 430, 439, 447, 454, 460, 465, 469, 472, 474]
private def rIL_w16ProjectionD8Device2_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469]
private theorem cMF_w16ProjectionD8Device2_right : cFastB 42 42 18 190 42 42 = 475 := by decide +kernel
private theorem root_w16ProjectionD8Device2_right : Nat.sqrt 475 = 21 := by decide +kernel
private theorem cm_w16ProjectionD8Device2_right : buildCMid 42 42 18 190 (nmin (148 + 1) 42) 0 = cML_w16ProjectionD8Device2_right := by decide +kernel
private theorem rl_w16ProjectionD8Device2_right : buildRInf 24 475 200 1 = rIL_w16ProjectionD8Device2_right := by decide +kernel
private theorem w16ProjectionD8Device2_right_0 : pluckerChunk 148 42 42 18 190 24 21 cML_w16ProjectionD8Device2_right rIL_w16ProjectionD8Device2_right 475 26 206 0 0 = (195153, 5237637) := by decide +kernel
private theorem w16ProjectionD8Device2_right_1 : pluckerChunk 148 42 42 18 190 24 21 cML_w16ProjectionD8Device2_right rIL_w16ProjectionD8Device2_right 475 26 180 195153 5237637 = (1167399, 35684443) := by decide +kernel
private theorem w16ProjectionD8Device2_right_2 : pluckerChunk 148 42 42 18 190 24 21 cML_w16ProjectionD8Device2_right rIL_w16ProjectionD8Device2_right 475 26 154 1167399 35684443 = (2103152, 84151758) := by decide +kernel
private theorem w16ProjectionD8Device2_right_3 : pluckerChunk 148 42 42 18 190 24 21 cML_w16ProjectionD8Device2_right rIL_w16ProjectionD8Device2_right 475 26 128 2103152 84151758 = (2717805, 131828829) := by decide +kernel
private theorem w16ProjectionD8Device2_right_4 : pluckerChunk 148 42 42 18 190 24 21 cML_w16ProjectionD8Device2_right rIL_w16ProjectionD8Device2_right 475 26 102 2717805 131828829 = (3011439, 162026582) := by decide +kernel
private theorem w16ProjectionD8Device2_right_5 : pluckerChunk 148 42 42 18 190 24 21 cML_w16ProjectionD8Device2_right rIL_w16ProjectionD8Device2_right 475 26 76 3011439 162026582 = (3047229, 166513004) := by decide +kernel
private theorem w16ProjectionD8Device2_right_6 : pluckerChunk 148 42 42 18 190 24 21 cML_w16ProjectionD8Device2_right rIL_w16ProjectionD8Device2_right 475 26 50 3047229 166513004 = (3047229, 166513004) := by decide +kernel
private theorem w16ProjectionD8Device2_right_7 : pluckerChunk 148 42 42 18 190 24 21 cML_w16ProjectionD8Device2_right rIL_w16ProjectionD8Device2_right 475 26 24 3047229 166513004 = (3047229, 166513004) := by decide +kernel
private theorem w16ProjectionD8Device2_right_8 : pluckerChunk 148 42 42 18 190 24 21 cML_w16ProjectionD8Device2_right rIL_w16ProjectionD8Device2_right 475 24 0 3047229 166513004 = (3047229, 166513004) := by decide +kernel
private theorem w16ProjectionD8Device2_right : pluckerUGFast 148 42 42 18 190 24 = (3047229, 166513004) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device2_right root_w16ProjectionD8Device2_right cm_w16ProjectionD8Device2_right rl_w16ProjectionD8Device2_right
  rw [show 42 + 190 = 26 + 206 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device2_right_0]
  rw [show 206 = 26 + 180 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device2_right_1]
  rw [show 180 = 26 + 154 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device2_right_2]
  rw [show 154 = 26 + 128 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device2_right_3]
  rw [show 128 = 26 + 102 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device2_right_4]
  rw [show 102 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device2_right_5]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device2_right_6]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device2_right_7]
  exact w16ProjectionD8Device2_right_8
private def cML_w16ProjectionD8Device2_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 322, 339, 355, 370, 384, 397, 409, 420, 430, 439, 447, 454, 460, 465, 469, 472, 474]
private def rIL_w16ProjectionD8Device2_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448]
private theorem cMF_w16ProjectionD8Device2_left : cFastB 42 42 18 190 42 42 = 475 := by decide +kernel
private theorem root_w16ProjectionD8Device2_left : Nat.sqrt 475 = 21 := by decide +kernel
private theorem cm_w16ProjectionD8Device2_left : buildCMid 42 42 18 190 (nmin (148 + 1) 42) 0 = cML_w16ProjectionD8Device2_left := by decide +kernel
private theorem rl_w16ProjectionD8Device2_left : buildRInf 18 475 200 1 = rIL_w16ProjectionD8Device2_left := by decide +kernel
private theorem w16ProjectionD8Device2_left_0 : pluckerChunk 148 42 42 18 190 18 21 cML_w16ProjectionD8Device2_left rIL_w16ProjectionD8Device2_left 475 26 206 0 0 = (205527, 4282641) := by decide +kernel
private theorem w16ProjectionD8Device2_left_1 : pluckerChunk 148 42 42 18 190 18 21 cML_w16ProjectionD8Device2_left rIL_w16ProjectionD8Device2_left 475 26 180 205527 4282641 = (1237394, 30358171) := by decide +kernel
private theorem w16ProjectionD8Device2_left_2 : pluckerChunk 148 42 42 18 190 18 21 cML_w16ProjectionD8Device2_left rIL_w16ProjectionD8Device2_left 475 26 154 1237394 30358171 = (2248703, 76574406) := by decide +kernel
private theorem w16ProjectionD8Device2_left_3 : pluckerChunk 148 42 42 18 190 18 21 cML_w16ProjectionD8Device2_left rIL_w16ProjectionD8Device2_left 475 26 128 2248703 76574406 = (2938912, 125929309) := by decide +kernel
private theorem w16ProjectionD8Device2_left_4 : pluckerChunk 148 42 42 18 190 18 21 cML_w16ProjectionD8Device2_left rIL_w16ProjectionD8Device2_left 475 26 102 2938912 125929309 = (3308021, 161725659) := by decide +kernel
private theorem w16ProjectionD8Device2_left_5 : pluckerChunk 148 42 42 18 190 18 21 cML_w16ProjectionD8Device2_left rIL_w16ProjectionD8Device2_left 475 26 76 3308021 161725659 = (3384465, 170911580) := by decide +kernel
private theorem w16ProjectionD8Device2_left_6 : pluckerChunk 148 42 42 18 190 18 21 cML_w16ProjectionD8Device2_left rIL_w16ProjectionD8Device2_left 475 26 50 3384465 170911580 = (3384465, 170911580) := by decide +kernel
private theorem w16ProjectionD8Device2_left_7 : pluckerChunk 148 42 42 18 190 18 21 cML_w16ProjectionD8Device2_left rIL_w16ProjectionD8Device2_left 475 26 24 3384465 170911580 = (3384465, 170911580) := by decide +kernel
private theorem w16ProjectionD8Device2_left_8 : pluckerChunk 148 42 42 18 190 18 21 cML_w16ProjectionD8Device2_left rIL_w16ProjectionD8Device2_left 475 24 0 3384465 170911580 = (3384465, 170911580) := by decide +kernel
private theorem w16ProjectionD8Device2_left : pluckerUGFast 148 42 42 18 190 18 = (3384465, 170911580) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device2_left root_w16ProjectionD8Device2_left cm_w16ProjectionD8Device2_left rl_w16ProjectionD8Device2_left
  rw [show 42 + 190 = 26 + 206 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device2_left_0]
  rw [show 206 = 26 + 180 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device2_left_1]
  rw [show 180 = 26 + 154 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device2_left_2]
  rw [show 154 = 26 + 128 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device2_left_3]
  rw [show 128 = 26 + 102 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device2_left_4]
  rw [show 102 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device2_left_5]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device2_left_6]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device2_left_7]
  exact w16ProjectionD8Device2_left_8
theorem w16ProjectionD8Device2_ok : proved 2601 2750 w16ProjectionD8Device2 := by
  change skewCheck 2601 2750 25000000 18 ⟨108,148,42,42,18,24,371⟩ = true
  exact skewCheck_of_vals w16ProjectionD8Device2_count w16ProjectionD8Device2_rank w16ProjectionD8Device2_left w16ProjectionD8Device2_right (by decide +kernel)

def w16ProjectionD8Device3 : Device := ⟨⟨125,171,50,50,21,24,219⟩, 25000000, 21⟩
private theorem w16ProjectionD8Device3_count : triStatsFast 171 50 50 21 = (97020, 9469955, 3107863) := by decide +kernel
private theorem w16ProjectionD8Device3_rank_0 : triRankChunk 125 50 50 21 70 102 0 = 358745 := by decide +kernel
private theorem w16ProjectionD8Device3_rank_1 : triRankChunk 125 50 50 21 70 32 358745 = 2969344 := by decide +kernel
private theorem w16ProjectionD8Device3_rank_2 : triRankChunk 125 50 50 21 32 0 2969344 = 3556664 := by decide +kernel
private theorem w16ProjectionD8Device3_rank : triRankFastB 125 171 50 50 21 = 3556664 := by
  apply triRankFastB_of_chunk
  rw [show 171 + 1 = 70 + 102 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD8Device3_rank_0]
  rw [show 102 = 70 + 32 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD8Device3_rank_1]
  exact w16ProjectionD8Device3_rank_2
private def cML_w16ProjectionD8Device3_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 429, 450, 470, 489, 507, 524, 540, 555, 569, 582, 594, 605, 615, 624, 632, 639, 645, 650, 654, 657, 659]
private def rIL_w16ProjectionD8Device3_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 506, 544, 582, 621]
private theorem cMF_w16ProjectionD8Device3_right : cFastB 50 50 21 221 50 50 = 660 := by decide +kernel
private theorem root_w16ProjectionD8Device3_right : Nat.sqrt 660 = 25 := by decide +kernel
private theorem cm_w16ProjectionD8Device3_right : buildCMid 50 50 21 221 (nmin (171 + 1) 50) 0 = cML_w16ProjectionD8Device3_right := by decide +kernel
private theorem rl_w16ProjectionD8Device3_right : buildRInf 24 660 200 1 = rIL_w16ProjectionD8Device3_right := by decide +kernel
private theorem w16ProjectionD8Device3_right_0 : pluckerChunk 171 50 50 21 221 24 25 cML_w16ProjectionD8Device3_right rIL_w16ProjectionD8Device3_right 660 26 245 0 0 = (234920, 6303940) := by decide +kernel
private theorem w16ProjectionD8Device3_right_1 : pluckerChunk 171 50 50 21 221 24 25 cML_w16ProjectionD8Device3_right rIL_w16ProjectionD8Device3_right 660 26 219 234920 6303940 = (1569072, 45752944) := by decide +kernel
private theorem w16ProjectionD8Device3_right_2 : pluckerChunk 171 50 50 21 221 24 25 cML_w16ProjectionD8Device3_right rIL_w16ProjectionD8Device3_right 660 26 193 1569072 45752944 = (3316093, 124297811) := by decide +kernel
private theorem w16ProjectionD8Device3_right_3 : pluckerChunk 171 50 50 21 221 24 25 cML_w16ProjectionD8Device3_right rIL_w16ProjectionD8Device3_right 660 26 167 3316093 124297811 = (4616873, 216505121) := by decide +kernel
private theorem w16ProjectionD8Device3_right_4 : pluckerChunk 171 50 50 21 221 24 25 cML_w16ProjectionD8Device3_right rIL_w16ProjectionD8Device3_right 660 26 141 4616873 216505121 = (5471493, 299167311) := by decide +kernel
private theorem w16ProjectionD8Device3_right_5 : pluckerChunk 171 50 50 21 221 24 25 cML_w16ProjectionD8Device3_right rIL_w16ProjectionD8Device3_right 660 26 115 5471493 299167311 = (5880363, 349133139) := by decide +kernel
private theorem w16ProjectionD8Device3_right_6 : pluckerChunk 171 50 50 21 221 24 25 cML_w16ProjectionD8Device3_right rIL_w16ProjectionD8Device3_right 660 26 89 5880363 349133139 = (5934743, 357051962) := by decide +kernel
private theorem w16ProjectionD8Device3_right_7 : pluckerChunk 171 50 50 21 221 24 25 cML_w16ProjectionD8Device3_right rIL_w16ProjectionD8Device3_right 660 26 63 5934743 357051962 = (5934743, 357051962) := by decide +kernel
private theorem w16ProjectionD8Device3_right_8 : pluckerChunk 171 50 50 21 221 24 25 cML_w16ProjectionD8Device3_right rIL_w16ProjectionD8Device3_right 660 26 37 5934743 357051962 = (5934743, 357051962) := by decide +kernel
private theorem w16ProjectionD8Device3_right_9 : pluckerChunk 171 50 50 21 221 24 25 cML_w16ProjectionD8Device3_right rIL_w16ProjectionD8Device3_right 660 26 11 5934743 357051962 = (5934743, 357051962) := by decide +kernel
private theorem w16ProjectionD8Device3_right_10 : pluckerChunk 171 50 50 21 221 24 25 cML_w16ProjectionD8Device3_right rIL_w16ProjectionD8Device3_right 660 11 0 5934743 357051962 = (5934743, 357051962) := by decide +kernel
private theorem w16ProjectionD8Device3_right : pluckerUGFast 171 50 50 21 221 24 = (5934743, 357051962) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device3_right root_w16ProjectionD8Device3_right cm_w16ProjectionD8Device3_right rl_w16ProjectionD8Device3_right
  rw [show 50 + 221 = 26 + 245 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device3_right_0]
  rw [show 245 = 26 + 219 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device3_right_1]
  rw [show 219 = 26 + 193 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device3_right_2]
  rw [show 193 = 26 + 167 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device3_right_3]
  rw [show 167 = 26 + 141 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device3_right_4]
  rw [show 141 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device3_right_5]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device3_right_6]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device3_right_7]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device3_right_8]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device3_right_9]
  exact w16ProjectionD8Device3_right_10
private def cML_w16ProjectionD8Device3_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 429, 450, 470, 489, 507, 524, 540, 555, 569, 582, 594, 605, 615, 624, 632, 639, 645, 650, 654, 657, 659]
private def rIL_w16ProjectionD8Device3_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 396, 429, 463, 497, 532, 567, 603, 639]
private theorem cMF_w16ProjectionD8Device3_left : cFastB 50 50 21 221 50 50 = 660 := by decide +kernel
private theorem root_w16ProjectionD8Device3_left : Nat.sqrt 660 = 25 := by decide +kernel
private theorem cm_w16ProjectionD8Device3_left : buildCMid 50 50 21 221 (nmin (171 + 1) 50) 0 = cML_w16ProjectionD8Device3_left := by decide +kernel
private theorem rl_w16ProjectionD8Device3_left : buildRInf 21 660 200 1 = rIL_w16ProjectionD8Device3_left := by decide +kernel
private theorem w16ProjectionD8Device3_left_0 : pluckerChunk 171 50 50 21 221 21 25 cML_w16ProjectionD8Device3_left rIL_w16ProjectionD8Device3_left 660 26 245 0 0 = (240107, 5722702) := by decide +kernel
private theorem w16ProjectionD8Device3_left_1 : pluckerChunk 171 50 50 21 221 21 25 cML_w16ProjectionD8Device3_left rIL_w16ProjectionD8Device3_left 660 26 219 240107 5722702 = (1607079, 42033755) := by decide +kernel
private theorem w16ProjectionD8Device3_left_2 : pluckerChunk 171 50 50 21 221 21 25 cML_w16ProjectionD8Device3_left rIL_w16ProjectionD8Device3_left 660 26 193 1607079 42033755 = (3407683, 117362958) := by decide +kernel
private theorem w16ProjectionD8Device3_left_3 : pluckerChunk 171 50 50 21 221 21 25 cML_w16ProjectionD8Device3_left rIL_w16ProjectionD8Device3_left 660 26 167 3407683 117362958 = (4762153, 209136848) := by decide +kernel
private theorem w16ProjectionD8Device3_left_4 : pluckerChunk 171 50 50 21 221 21 25 cML_w16ProjectionD8Device3_left rIL_w16ProjectionD8Device3_left 660 26 141 4762153 209136848 = (5670463, 294157498) := by decide +kernel
private theorem w16ProjectionD8Device3_left_5 : pluckerChunk 171 50 50 21 221 21 25 cML_w16ProjectionD8Device3_left rIL_w16ProjectionD8Device3_left 660 26 115 5670463 294157498 = (6132694, 349233359) := by decide +kernel
private theorem w16ProjectionD8Device3_left_6 : pluckerChunk 171 50 50 21 221 21 25 cML_w16ProjectionD8Device3_left rIL_w16ProjectionD8Device3_left 660 26 89 6132694 349233359 = (6213628, 360791378) := by decide +kernel
private theorem w16ProjectionD8Device3_left_7 : pluckerChunk 171 50 50 21 221 21 25 cML_w16ProjectionD8Device3_left rIL_w16ProjectionD8Device3_left 660 26 63 6213628 360791378 = (6213628, 360791378) := by decide +kernel
private theorem w16ProjectionD8Device3_left_8 : pluckerChunk 171 50 50 21 221 21 25 cML_w16ProjectionD8Device3_left rIL_w16ProjectionD8Device3_left 660 26 37 6213628 360791378 = (6213628, 360791378) := by decide +kernel
private theorem w16ProjectionD8Device3_left_9 : pluckerChunk 171 50 50 21 221 21 25 cML_w16ProjectionD8Device3_left rIL_w16ProjectionD8Device3_left 660 26 11 6213628 360791378 = (6213628, 360791378) := by decide +kernel
private theorem w16ProjectionD8Device3_left_10 : pluckerChunk 171 50 50 21 221 21 25 cML_w16ProjectionD8Device3_left rIL_w16ProjectionD8Device3_left 660 11 0 6213628 360791378 = (6213628, 360791378) := by decide +kernel
private theorem w16ProjectionD8Device3_left : pluckerUGFast 171 50 50 21 221 21 = (6213628, 360791378) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device3_left root_w16ProjectionD8Device3_left cm_w16ProjectionD8Device3_left rl_w16ProjectionD8Device3_left
  rw [show 50 + 221 = 26 + 245 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device3_left_0]
  rw [show 245 = 26 + 219 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device3_left_1]
  rw [show 219 = 26 + 193 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device3_left_2]
  rw [show 193 = 26 + 167 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device3_left_3]
  rw [show 167 = 26 + 141 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device3_left_4]
  rw [show 141 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device3_left_5]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device3_left_6]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device3_left_7]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device3_left_8]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device3_left_9]
  exact w16ProjectionD8Device3_left_10
theorem w16ProjectionD8Device3_ok : proved 2601 2750 w16ProjectionD8Device3 := by
  change skewCheck 2601 2750 25000000 21 ⟨125,171,50,50,21,24,219⟩ = true
  exact skewCheck_of_vals w16ProjectionD8Device3_count w16ProjectionD8Device3_rank w16ProjectionD8Device3_left w16ProjectionD8Device3_right (by decide +kernel)

def w16ProjectionD8Device4 : Device := ⟨⟨108,148,42,42,18,19,234⟩, 25000000, 18⟩
private theorem w16ProjectionD8Device4_count : triStatsFast 148 42 42 18 = (60800, 5118125, 1639130) := by decide +kernel
private theorem w16ProjectionD8Device4_rank_0 : triRankChunk 108 42 42 18 70 79 0 = 301599 := by decide +kernel
private theorem w16ProjectionD8Device4_rank_1 : triRankChunk 108 42 42 18 70 9 301599 = 1916514 := by decide +kernel
private theorem w16ProjectionD8Device4_rank_2 : triRankChunk 108 42 42 18 9 0 1916514 = 1933344 := by decide +kernel
private theorem w16ProjectionD8Device4_rank : triRankFastB 108 148 42 42 18 = 1933344 := by
  apply triRankFastB_of_chunk
  rw [show 148 + 1 = 70 + 79 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD8Device4_rank_0]
  rw [show 79 = 70 + 9 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD8Device4_rank_1]
  exact w16ProjectionD8Device4_rank_2
private def cML_w16ProjectionD8Device4_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 322, 339, 355, 370, 384, 397, 409, 420, 430, 439, 447, 454, 460, 465, 469, 472, 474]
private def rIL_w16ProjectionD8Device4_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454]
private theorem cMF_w16ProjectionD8Device4_right : cFastB 42 42 18 190 42 42 = 475 := by decide +kernel
private theorem root_w16ProjectionD8Device4_right : Nat.sqrt 475 = 21 := by decide +kernel
private theorem cm_w16ProjectionD8Device4_right : buildCMid 42 42 18 190 (nmin (148 + 1) 42) 0 = cML_w16ProjectionD8Device4_right := by decide +kernel
private theorem rl_w16ProjectionD8Device4_right : buildRInf 19 475 200 1 = rIL_w16ProjectionD8Device4_right := by decide +kernel
private theorem w16ProjectionD8Device4_right_0 : pluckerChunk 148 42 42 18 190 19 21 cML_w16ProjectionD8Device4_right rIL_w16ProjectionD8Device4_right 475 26 206 0 0 = (203798, 4450452) := by decide +kernel
private theorem w16ProjectionD8Device4_right_1 : pluckerChunk 148 42 42 18 190 19 21 cML_w16ProjectionD8Device4_right rIL_w16ProjectionD8Device4_right 475 26 180 203798 4450452 = (1225642, 31310927) := by decide +kernel
private theorem w16ProjectionD8Device4_right_2 : pluckerChunk 148 42 42 18 190 19 21 cML_w16ProjectionD8Device4_right rIL_w16ProjectionD8Device4_right 475 26 154 1225642 31310927 = (2224055, 77978652) := by decide +kernel
private theorem w16ProjectionD8Device4_right_3 : pluckerChunk 148 42 42 18 190 19 21 cML_w16ProjectionD8Device4_right rIL_w16ProjectionD8Device4_right 475 26 128 2224055 77978652 = (2901368, 127114453) := by decide +kernel
private theorem w16ProjectionD8Device4_right_4 : pluckerChunk 148 42 42 18 190 19 21 cML_w16ProjectionD8Device4_right rIL_w16ProjectionD8Device4_right 475 26 102 2901368 127114453 = (3257581, 162021074) := by decide +kernel
private theorem w16ProjectionD8Device4_right_5 : pluckerChunk 148 42 42 18 190 19 21 cML_w16ProjectionD8Device4_right rIL_w16ProjectionD8Device4_right 475 26 76 3257581 162021074 = (3325772, 170274029) := by decide +kernel
private theorem w16ProjectionD8Device4_right_6 : pluckerChunk 148 42 42 18 190 19 21 cML_w16ProjectionD8Device4_right rIL_w16ProjectionD8Device4_right 475 26 50 3325772 170274029 = (3325772, 170274029) := by decide +kernel
private theorem w16ProjectionD8Device4_right_7 : pluckerChunk 148 42 42 18 190 19 21 cML_w16ProjectionD8Device4_right rIL_w16ProjectionD8Device4_right 475 26 24 3325772 170274029 = (3325772, 170274029) := by decide +kernel
private theorem w16ProjectionD8Device4_right_8 : pluckerChunk 148 42 42 18 190 19 21 cML_w16ProjectionD8Device4_right rIL_w16ProjectionD8Device4_right 475 24 0 3325772 170274029 = (3325772, 170274029) := by decide +kernel
private theorem w16ProjectionD8Device4_right : pluckerUGFast 148 42 42 18 190 19 = (3325772, 170274029) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device4_right root_w16ProjectionD8Device4_right cm_w16ProjectionD8Device4_right rl_w16ProjectionD8Device4_right
  rw [show 42 + 190 = 26 + 206 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device4_right_0]
  rw [show 206 = 26 + 180 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device4_right_1]
  rw [show 180 = 26 + 154 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device4_right_2]
  rw [show 154 = 26 + 128 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device4_right_3]
  rw [show 128 = 26 + 102 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device4_right_4]
  rw [show 102 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device4_right_5]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device4_right_6]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device4_right_7]
  exact w16ProjectionD8Device4_right_8
private def cML_w16ProjectionD8Device4_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 322, 339, 355, 370, 384, 397, 409, 420, 430, 439, 447, 454, 460, 465, 469, 472, 474]
private def rIL_w16ProjectionD8Device4_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448]
private theorem cMF_w16ProjectionD8Device4_left : cFastB 42 42 18 190 42 42 = 475 := by decide +kernel
private theorem root_w16ProjectionD8Device4_left : Nat.sqrt 475 = 21 := by decide +kernel
private theorem cm_w16ProjectionD8Device4_left : buildCMid 42 42 18 190 (nmin (148 + 1) 42) 0 = cML_w16ProjectionD8Device4_left := by decide +kernel
private theorem rl_w16ProjectionD8Device4_left : buildRInf 18 475 200 1 = rIL_w16ProjectionD8Device4_left := by decide +kernel
private theorem w16ProjectionD8Device4_left_0 : pluckerChunk 148 42 42 18 190 18 21 cML_w16ProjectionD8Device4_left rIL_w16ProjectionD8Device4_left 475 26 206 0 0 = (205527, 4282641) := by decide +kernel
private theorem w16ProjectionD8Device4_left_1 : pluckerChunk 148 42 42 18 190 18 21 cML_w16ProjectionD8Device4_left rIL_w16ProjectionD8Device4_left 475 26 180 205527 4282641 = (1237394, 30358171) := by decide +kernel
private theorem w16ProjectionD8Device4_left_2 : pluckerChunk 148 42 42 18 190 18 21 cML_w16ProjectionD8Device4_left rIL_w16ProjectionD8Device4_left 475 26 154 1237394 30358171 = (2248703, 76574406) := by decide +kernel
private theorem w16ProjectionD8Device4_left_3 : pluckerChunk 148 42 42 18 190 18 21 cML_w16ProjectionD8Device4_left rIL_w16ProjectionD8Device4_left 475 26 128 2248703 76574406 = (2938912, 125929309) := by decide +kernel
private theorem w16ProjectionD8Device4_left_4 : pluckerChunk 148 42 42 18 190 18 21 cML_w16ProjectionD8Device4_left rIL_w16ProjectionD8Device4_left 475 26 102 2938912 125929309 = (3308021, 161725659) := by decide +kernel
private theorem w16ProjectionD8Device4_left_5 : pluckerChunk 148 42 42 18 190 18 21 cML_w16ProjectionD8Device4_left rIL_w16ProjectionD8Device4_left 475 26 76 3308021 161725659 = (3384465, 170911580) := by decide +kernel
private theorem w16ProjectionD8Device4_left_6 : pluckerChunk 148 42 42 18 190 18 21 cML_w16ProjectionD8Device4_left rIL_w16ProjectionD8Device4_left 475 26 50 3384465 170911580 = (3384465, 170911580) := by decide +kernel
private theorem w16ProjectionD8Device4_left_7 : pluckerChunk 148 42 42 18 190 18 21 cML_w16ProjectionD8Device4_left rIL_w16ProjectionD8Device4_left 475 26 24 3384465 170911580 = (3384465, 170911580) := by decide +kernel
private theorem w16ProjectionD8Device4_left_8 : pluckerChunk 148 42 42 18 190 18 21 cML_w16ProjectionD8Device4_left rIL_w16ProjectionD8Device4_left 475 24 0 3384465 170911580 = (3384465, 170911580) := by decide +kernel
private theorem w16ProjectionD8Device4_left : pluckerUGFast 148 42 42 18 190 18 = (3384465, 170911580) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device4_left root_w16ProjectionD8Device4_left cm_w16ProjectionD8Device4_left rl_w16ProjectionD8Device4_left
  rw [show 42 + 190 = 26 + 206 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device4_left_0]
  rw [show 206 = 26 + 180 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device4_left_1]
  rw [show 180 = 26 + 154 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device4_left_2]
  rw [show 154 = 26 + 128 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device4_left_3]
  rw [show 128 = 26 + 102 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device4_left_4]
  rw [show 102 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device4_left_5]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device4_left_6]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device4_left_7]
  exact w16ProjectionD8Device4_left_8
theorem w16ProjectionD8Device4_ok : proved 2601 2750 w16ProjectionD8Device4 := by
  change skewCheck 2601 2750 25000000 18 ⟨108,148,42,42,18,19,234⟩ = true
  exact skewCheck_of_vals w16ProjectionD8Device4_count w16ProjectionD8Device4_rank w16ProjectionD8Device4_left w16ProjectionD8Device4_right (by decide +kernel)

def w16ProjectionD8Device5 : Device := ⟨⟨91,125,37,37,14,10,142⟩, 8500000, 14⟩
private theorem w16ProjectionD8Device5_count : triStatsFast 125 37 37 14 = (38700, 2764740, 902680) := by decide +kernel
private theorem w16ProjectionD8Device5_rank_0 : triRankChunk 91 37 37 14 70 56 0 = 283975 := by decide +kernel
private theorem w16ProjectionD8Device5_rank_1 : triRankChunk 91 37 37 14 56 0 283975 = 1028336 := by decide +kernel
private theorem w16ProjectionD8Device5_rank : triRankFastB 91 125 37 37 14 = 1028336 := by
  apply triRankFastB_of_chunk
  rw [show 125 + 1 = 70 + 56 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD8Device5_rank_0]
  exact w16ProjectionD8Device5_rank_1
private def cML_w16ProjectionD8Device5_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 240, 255, 269, 282, 294, 305, 315, 324, 332, 339, 345, 350, 354, 357, 359]
private def rIL_w16ProjectionD8Device5_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276, 297, 319, 341]
private theorem cMF_w16ProjectionD8Device5_right : cFastB 37 37 14 162 37 37 = 360 := by decide +kernel
private theorem root_w16ProjectionD8Device5_right : Nat.sqrt 360 = 18 := by decide +kernel
private theorem cm_w16ProjectionD8Device5_right : buildCMid 37 37 14 162 (nmin (125 + 1) 37) 0 = cML_w16ProjectionD8Device5_right := by decide +kernel
private theorem rl_w16ProjectionD8Device5_right : buildRInf 10 360 200 1 = rIL_w16ProjectionD8Device5_right := by decide +kernel
private theorem w16ProjectionD8Device5_right_0 : pluckerChunk 125 37 37 14 162 10 18 cML_w16ProjectionD8Device5_right rIL_w16ProjectionD8Device5_right 360 26 173 0 0 = (179592, 2306100) := by decide +kernel
private theorem w16ProjectionD8Device5_right_1 : pluckerChunk 125 37 37 14 162 10 18 cML_w16ProjectionD8Device5_right rIL_w16ProjectionD8Device5_right 360 26 147 179592 2306100 = (927590, 16495144) := by decide +kernel
private theorem w16ProjectionD8Device5_right_2 : pluckerChunk 125 37 37 14 162 10 18 cML_w16ProjectionD8Device5_right rIL_w16ProjectionD8Device5_right 360 26 121 927590 16495144 = (1541112, 41847614) := by decide +kernel
private theorem w16ProjectionD8Device5_right_3 : pluckerChunk 125 37 37 14 162 10 18 cML_w16ProjectionD8Device5_right rIL_w16ProjectionD8Device5_right 360 26 95 1541112 41847614 = (1911274, 66614668) := by decide +kernel
private theorem w16ProjectionD8Device5_right_4 : pluckerChunk 125 37 37 14 162 10 18 cML_w16ProjectionD8Device5_right rIL_w16ProjectionD8Device5_right 360 26 69 1911274 66614668 = (2041225, 78457489) := by decide +kernel
private theorem w16ProjectionD8Device5_right_5 : pluckerChunk 125 37 37 14 162 10 18 cML_w16ProjectionD8Device5_right rIL_w16ProjectionD8Device5_right 360 26 43 2041225 78457489 = (2044640, 78844055) := by decide +kernel
private theorem w16ProjectionD8Device5_right_6 : pluckerChunk 125 37 37 14 162 10 18 cML_w16ProjectionD8Device5_right rIL_w16ProjectionD8Device5_right 360 26 17 2044640 78844055 = (2044640, 78844055) := by decide +kernel
private theorem w16ProjectionD8Device5_right_7 : pluckerChunk 125 37 37 14 162 10 18 cML_w16ProjectionD8Device5_right rIL_w16ProjectionD8Device5_right 360 17 0 2044640 78844055 = (2044640, 78844055) := by decide +kernel
private theorem w16ProjectionD8Device5_right : pluckerUGFast 125 37 37 14 162 10 = (2044640, 78844055) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device5_right root_w16ProjectionD8Device5_right cm_w16ProjectionD8Device5_right rl_w16ProjectionD8Device5_right
  rw [show 37 + 162 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device5_right_0]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device5_right_1]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device5_right_2]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device5_right_3]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device5_right_4]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device5_right_5]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device5_right_6]
  exact w16ProjectionD8Device5_right_7
private def cML_w16ProjectionD8Device5_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 240, 255, 269, 282, 294, 305, 315, 324, 332, 339, 345, 350, 354, 357, 359]
private def rIL_w16ProjectionD8Device5_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335]
private theorem cMF_w16ProjectionD8Device5_left : cFastB 37 37 14 162 37 37 = 360 := by decide +kernel
private theorem root_w16ProjectionD8Device5_left : Nat.sqrt 360 = 18 := by decide +kernel
private theorem cm_w16ProjectionD8Device5_left : buildCMid 37 37 14 162 (nmin (125 + 1) 37) 0 = cML_w16ProjectionD8Device5_left := by decide +kernel
private theorem rl_w16ProjectionD8Device5_left : buildRInf 14 360 200 1 = rIL_w16ProjectionD8Device5_left := by decide +kernel
private theorem w16ProjectionD8Device5_left_0 : pluckerChunk 125 37 37 14 162 14 18 cML_w16ProjectionD8Device5_left rIL_w16ProjectionD8Device5_left 360 26 173 0 0 = (172676, 2908184) := by decide +kernel
private theorem w16ProjectionD8Device5_left_1 : pluckerChunk 125 37 37 14 162 14 18 cML_w16ProjectionD8Device5_left rIL_w16ProjectionD8Device5_left 360 26 147 172676 2908184 = (884494, 19467366) := by decide +kernel
private theorem w16ProjectionD8Device5_left_2 : pluckerChunk 125 37 37 14 162 14 18 cML_w16ProjectionD8Device5_left rIL_w16ProjectionD8Device5_left 360 26 121 884494 19467366 = (1453764, 45688366) := by decide +kernel
private theorem w16ProjectionD8Device5_left_3 : pluckerChunk 125 37 37 14 162 14 18 cML_w16ProjectionD8Device5_left rIL_w16ProjectionD8Device5_left 360 26 95 1453764 45688366 = (1779674, 69022846) := by decide +kernel
private theorem w16ProjectionD8Device5_left_4 : pluckerChunk 125 37 37 14 162 14 18 cML_w16ProjectionD8Device5_left rIL_w16ProjectionD8Device5_left 360 26 69 1779674 69022846 = (1870354, 77658105) := by decide +kernel
private theorem w16ProjectionD8Device5_left_5 : pluckerChunk 125 37 37 14 162 14 18 cML_w16ProjectionD8Device5_left rIL_w16ProjectionD8Device5_left 360 26 43 1870354 77658105 = (1870604, 77687971) := by decide +kernel
private theorem w16ProjectionD8Device5_left_6 : pluckerChunk 125 37 37 14 162 14 18 cML_w16ProjectionD8Device5_left rIL_w16ProjectionD8Device5_left 360 26 17 1870604 77687971 = (1870604, 77687971) := by decide +kernel
private theorem w16ProjectionD8Device5_left_7 : pluckerChunk 125 37 37 14 162 14 18 cML_w16ProjectionD8Device5_left rIL_w16ProjectionD8Device5_left 360 17 0 1870604 77687971 = (1870604, 77687971) := by decide +kernel
private theorem w16ProjectionD8Device5_left : pluckerUGFast 125 37 37 14 162 14 = (1870604, 77687971) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device5_left root_w16ProjectionD8Device5_left cm_w16ProjectionD8Device5_left rl_w16ProjectionD8Device5_left
  rw [show 37 + 162 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device5_left_0]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device5_left_1]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device5_left_2]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device5_left_3]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device5_left_4]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device5_left_5]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device5_left_6]
  exact w16ProjectionD8Device5_left_7
theorem w16ProjectionD8Device5_ok : proved 2601 2750 w16ProjectionD8Device5 := by
  change skewCheck 2601 2750 8500000 14 ⟨91,125,37,37,14,10,142⟩ = true
  exact skewCheck_of_vals w16ProjectionD8Device5_count w16ProjectionD8Device5_rank w16ProjectionD8Device5_left w16ProjectionD8Device5_right (by decide +kernel)

def w16ProjectionD8Device6 : Device := ⟨⟨91,125,37,37,14,8,121⟩, 8500000, 14⟩
private theorem w16ProjectionD8Device6_count : triStatsFast 125 37 37 14 = (38700, 2764740, 902680) := by decide +kernel
private theorem w16ProjectionD8Device6_rank_0 : triRankChunk 91 37 37 14 70 56 0 = 283975 := by decide +kernel
private theorem w16ProjectionD8Device6_rank_1 : triRankChunk 91 37 37 14 56 0 283975 = 1028336 := by decide +kernel
private theorem w16ProjectionD8Device6_rank : triRankFastB 91 125 37 37 14 = 1028336 := by
  apply triRankFastB_of_chunk
  rw [show 125 + 1 = 70 + 56 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD8Device6_rank_0]
  exact w16ProjectionD8Device6_rank_1
private def cML_w16ProjectionD8Device6_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 240, 255, 269, 282, 294, 305, 315, 324, 332, 339, 345, 350, 354, 357, 359]
private def rIL_w16ProjectionD8Device6_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354]
private theorem cMF_w16ProjectionD8Device6_right : cFastB 37 37 14 162 37 37 = 360 := by decide +kernel
private theorem root_w16ProjectionD8Device6_right : Nat.sqrt 360 = 18 := by decide +kernel
private theorem cm_w16ProjectionD8Device6_right : buildCMid 37 37 14 162 (nmin (125 + 1) 37) 0 = cML_w16ProjectionD8Device6_right := by decide +kernel
private theorem rl_w16ProjectionD8Device6_right : buildRInf 8 360 200 1 = rIL_w16ProjectionD8Device6_right := by decide +kernel
private theorem w16ProjectionD8Device6_right_0 : pluckerChunk 125 37 37 14 162 8 18 cML_w16ProjectionD8Device6_right rIL_w16ProjectionD8Device6_right 360 26 173 0 0 = (183050, 1984310) := by decide +kernel
private theorem w16ProjectionD8Device6_right_1 : pluckerChunk 125 37 37 14 162 8 18 cML_w16ProjectionD8Device6_right rIL_w16ProjectionD8Device6_right 360 26 147 183050 1984310 = (949982, 14815737) := by decide +kernel
private theorem w16ProjectionD8Device6_right_2 : pluckerChunk 125 37 37 14 162 8 18 cML_w16ProjectionD8Device6_right rIL_w16ProjectionD8Device6_right 360 26 121 949982 14815737 = (1588927, 39470814) := by decide +kernel
private theorem w16ProjectionD8Device6_right_3 : pluckerChunk 125 37 37 14 162 8 18 cML_w16ProjectionD8Device6_right rIL_w16ProjectionD8Device6_right 360 26 95 1588927 39470814 = (1984517, 64862414) := by decide +kernel
private theorem w16ProjectionD8Device6_right_4 : pluckerChunk 125 37 37 14 162 8 18 cML_w16ProjectionD8Device6_right rIL_w16ProjectionD8Device6_right 360 26 69 1984517 64862414 = (2138517, 78511270) := by decide +kernel
private theorem w16ProjectionD8Device6_right_5 : pluckerChunk 125 37 37 14 162 8 18 cML_w16ProjectionD8Device6_right rIL_w16ProjectionD8Device6_right 360 26 43 2138517 78511270 = (2146287, 79367451) := by decide +kernel
private theorem w16ProjectionD8Device6_right_6 : pluckerChunk 125 37 37 14 162 8 18 cML_w16ProjectionD8Device6_right rIL_w16ProjectionD8Device6_right 360 26 17 2146287 79367451 = (2146287, 79367451) := by decide +kernel
private theorem w16ProjectionD8Device6_right_7 : pluckerChunk 125 37 37 14 162 8 18 cML_w16ProjectionD8Device6_right rIL_w16ProjectionD8Device6_right 360 17 0 2146287 79367451 = (2146287, 79367451) := by decide +kernel
private theorem w16ProjectionD8Device6_right : pluckerUGFast 125 37 37 14 162 8 = (2146287, 79367451) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device6_right root_w16ProjectionD8Device6_right cm_w16ProjectionD8Device6_right rl_w16ProjectionD8Device6_right
  rw [show 37 + 162 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device6_right_0]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device6_right_1]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device6_right_2]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device6_right_3]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device6_right_4]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device6_right_5]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device6_right_6]
  exact w16ProjectionD8Device6_right_7
private def cML_w16ProjectionD8Device6_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 240, 255, 269, 282, 294, 305, 315, 324, 332, 339, 345, 350, 354, 357, 359]
private def rIL_w16ProjectionD8Device6_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335]
private theorem cMF_w16ProjectionD8Device6_left : cFastB 37 37 14 162 37 37 = 360 := by decide +kernel
private theorem root_w16ProjectionD8Device6_left : Nat.sqrt 360 = 18 := by decide +kernel
private theorem cm_w16ProjectionD8Device6_left : buildCMid 37 37 14 162 (nmin (125 + 1) 37) 0 = cML_w16ProjectionD8Device6_left := by decide +kernel
private theorem rl_w16ProjectionD8Device6_left : buildRInf 14 360 200 1 = rIL_w16ProjectionD8Device6_left := by decide +kernel
private theorem w16ProjectionD8Device6_left_0 : pluckerChunk 125 37 37 14 162 14 18 cML_w16ProjectionD8Device6_left rIL_w16ProjectionD8Device6_left 360 26 173 0 0 = (172676, 2908184) := by decide +kernel
private theorem w16ProjectionD8Device6_left_1 : pluckerChunk 125 37 37 14 162 14 18 cML_w16ProjectionD8Device6_left rIL_w16ProjectionD8Device6_left 360 26 147 172676 2908184 = (884494, 19467366) := by decide +kernel
private theorem w16ProjectionD8Device6_left_2 : pluckerChunk 125 37 37 14 162 14 18 cML_w16ProjectionD8Device6_left rIL_w16ProjectionD8Device6_left 360 26 121 884494 19467366 = (1453764, 45688366) := by decide +kernel
private theorem w16ProjectionD8Device6_left_3 : pluckerChunk 125 37 37 14 162 14 18 cML_w16ProjectionD8Device6_left rIL_w16ProjectionD8Device6_left 360 26 95 1453764 45688366 = (1779674, 69022846) := by decide +kernel
private theorem w16ProjectionD8Device6_left_4 : pluckerChunk 125 37 37 14 162 14 18 cML_w16ProjectionD8Device6_left rIL_w16ProjectionD8Device6_left 360 26 69 1779674 69022846 = (1870354, 77658105) := by decide +kernel
private theorem w16ProjectionD8Device6_left_5 : pluckerChunk 125 37 37 14 162 14 18 cML_w16ProjectionD8Device6_left rIL_w16ProjectionD8Device6_left 360 26 43 1870354 77658105 = (1870604, 77687971) := by decide +kernel
private theorem w16ProjectionD8Device6_left_6 : pluckerChunk 125 37 37 14 162 14 18 cML_w16ProjectionD8Device6_left rIL_w16ProjectionD8Device6_left 360 26 17 1870604 77687971 = (1870604, 77687971) := by decide +kernel
private theorem w16ProjectionD8Device6_left_7 : pluckerChunk 125 37 37 14 162 14 18 cML_w16ProjectionD8Device6_left rIL_w16ProjectionD8Device6_left 360 17 0 1870604 77687971 = (1870604, 77687971) := by decide +kernel
private theorem w16ProjectionD8Device6_left : pluckerUGFast 125 37 37 14 162 14 = (1870604, 77687971) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device6_left root_w16ProjectionD8Device6_left cm_w16ProjectionD8Device6_left rl_w16ProjectionD8Device6_left
  rw [show 37 + 162 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device6_left_0]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device6_left_1]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device6_left_2]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device6_left_3]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device6_left_4]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device6_left_5]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device6_left_6]
  exact w16ProjectionD8Device6_left_7
theorem w16ProjectionD8Device6_ok : proved 2601 2750 w16ProjectionD8Device6 := by
  change skewCheck 2601 2750 8500000 14 ⟨91,125,37,37,14,8,121⟩ = true
  exact skewCheck_of_vals w16ProjectionD8Device6_count w16ProjectionD8Device6_rank w16ProjectionD8Device6_left w16ProjectionD8Device6_right (by decide +kernel)

def w16ProjectionD8Device7 : Device := ⟨⟨89,122,35,35,12,8,133⟩, 8500000, 12⟩
private theorem w16ProjectionD8Device7_count : triStatsFast 122 35 35 12 = (32916, 2286232, 715806) := by decide +kernel
private theorem w16ProjectionD8Device7_rank_0 : triRankChunk 89 35 35 12 70 53 0 = 252797 := by decide +kernel
private theorem w16ProjectionD8Device7_rank_1 : triRankChunk 89 35 35 12 53 0 252797 = 863329 := by decide +kernel
private theorem w16ProjectionD8Device7_rank : triRankFastB 89 122 35 35 12 = 863329 := by
  apply triRankFastB_of_chunk
  rw [show 122 + 1 = 70 + 53 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD8Device7_rank_0]
  exact w16ProjectionD8Device7_rank_1
private def cML_w16ProjectionD8Device7_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 195, 208, 221, 234, 246, 257, 267, 276, 284, 291, 297, 302, 306, 309, 311]
private def rIL_w16ProjectionD8Device7_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292]
private theorem cMF_w16ProjectionD8Device7_right : cFastB 35 35 12 157 35 35 = 312 := by decide +kernel
private theorem root_w16ProjectionD8Device7_right : Nat.sqrt 312 = 17 := by decide +kernel
private theorem cm_w16ProjectionD8Device7_right : buildCMid 35 35 12 157 (nmin (122 + 1) 35) 0 = cML_w16ProjectionD8Device7_right := by decide +kernel
private theorem rl_w16ProjectionD8Device7_right : buildRInf 8 312 200 1 = rIL_w16ProjectionD8Device7_right := by decide +kernel
private theorem w16ProjectionD8Device7_right_0 : pluckerChunk 122 35 35 12 157 8 17 cML_w16ProjectionD8Device7_right rIL_w16ProjectionD8Device7_right 312 26 166 0 0 = (177863, 1928219) := by decide +kernel
private theorem w16ProjectionD8Device7_right_1 : pluckerChunk 122 35 35 12 157 8 17 cML_w16ProjectionD8Device7_right rIL_w16ProjectionD8Device7_right 312 26 140 177863 1928219 = (840991, 13790619) := by decide +kernel
private theorem w16ProjectionD8Device7_right_2 : pluckerChunk 122 35 35 12 157 8 17 cML_w16ProjectionD8Device7_right rIL_w16ProjectionD8Device7_right 312 26 114 840991 13790619 = (1359275, 35008595) := by decide +kernel
private theorem w16ProjectionD8Device7_right_3 : pluckerChunk 122 35 35 12 157 8 17 cML_w16ProjectionD8Device7_right rIL_w16ProjectionD8Device7_right 312 26 88 1359275 35008595 = (1666647, 55442411) := by decide +kernel
private theorem w16ProjectionD8Device7_right_4 : pluckerChunk 122 35 35 12 157 8 17 cML_w16ProjectionD8Device7_right rIL_w16ProjectionD8Device7_right 312 26 62 1666647 55442411 = (1767077, 64522861) := by decide +kernel
private theorem w16ProjectionD8Device7_right_5 : pluckerChunk 122 35 35 12 157 8 17 cML_w16ProjectionD8Device7_right rIL_w16ProjectionD8Device7_right 312 26 36 1767077 64522861 = (1768711, 64706634) := by decide +kernel
private theorem w16ProjectionD8Device7_right_6 : pluckerChunk 122 35 35 12 157 8 17 cML_w16ProjectionD8Device7_right rIL_w16ProjectionD8Device7_right 312 26 10 1768711 64706634 = (1768711, 64706634) := by decide +kernel
private theorem w16ProjectionD8Device7_right_7 : pluckerChunk 122 35 35 12 157 8 17 cML_w16ProjectionD8Device7_right rIL_w16ProjectionD8Device7_right 312 10 0 1768711 64706634 = (1768711, 64706634) := by decide +kernel
private theorem w16ProjectionD8Device7_right : pluckerUGFast 122 35 35 12 157 8 = (1768711, 64706634) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device7_right root_w16ProjectionD8Device7_right cm_w16ProjectionD8Device7_right rl_w16ProjectionD8Device7_right
  rw [show 35 + 157 = 26 + 166 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device7_right_0]
  rw [show 166 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device7_right_1]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device7_right_2]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device7_right_3]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device7_right_4]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device7_right_5]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device7_right_6]
  exact w16ProjectionD8Device7_right_7
private def cML_w16ProjectionD8Device7_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 195, 208, 221, 234, 246, 257, 267, 276, 284, 291, 297, 302, 306, 309, 311]
private def rIL_w16ProjectionD8Device7_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295]
private theorem cMF_w16ProjectionD8Device7_left : cFastB 35 35 12 157 35 35 = 312 := by decide +kernel
private theorem root_w16ProjectionD8Device7_left : Nat.sqrt 312 = 17 := by decide +kernel
private theorem cm_w16ProjectionD8Device7_left : buildCMid 35 35 12 157 (nmin (122 + 1) 35) 0 = cML_w16ProjectionD8Device7_left := by decide +kernel
private theorem rl_w16ProjectionD8Device7_left : buildRInf 12 312 200 1 = rIL_w16ProjectionD8Device7_left := by decide +kernel
private theorem w16ProjectionD8Device7_left_0 : pluckerChunk 122 35 35 12 157 12 17 cML_w16ProjectionD8Device7_left rIL_w16ProjectionD8Device7_left 312 26 166 0 0 = (170947, 2537219) := by decide +kernel
private theorem w16ProjectionD8Device7_left_1 : pluckerChunk 122 35 35 12 157 12 17 cML_w16ProjectionD8Device7_left rIL_w16ProjectionD8Device7_left 312 26 140 170947 2537219 = (800363, 16587923) := by decide +kernel
private theorem w16ProjectionD8Device7_left_2 : pluckerChunk 122 35 35 12 157 12 17 cML_w16ProjectionD8Device7_left rIL_w16ProjectionD8Device7_left 312 26 114 800363 16587923 = (1278295, 38538033) := by decide +kernel
private theorem w16ProjectionD8Device7_left_3 : pluckerChunk 122 35 35 12 157 12 17 cML_w16ProjectionD8Device7_left rIL_w16ProjectionD8Device7_left 312 26 88 1278295 38538033 = (1545315, 57605679) := by decide +kernel
private theorem w16ProjectionD8Device7_left_4 : pluckerChunk 122 35 35 12 157 12 17 cML_w16ProjectionD8Device7_left rIL_w16ProjectionD8Device7_left 312 26 62 1545315 57605679 = (1611297, 63847003) := by decide +kernel
private theorem w16ProjectionD8Device7_left_5 : pluckerChunk 122 35 35 12 157 12 17 cML_w16ProjectionD8Device7_left rIL_w16ProjectionD8Device7_left 312 26 36 1611297 63847003 = (1611314, 63849041) := by decide +kernel
private theorem w16ProjectionD8Device7_left_6 : pluckerChunk 122 35 35 12 157 12 17 cML_w16ProjectionD8Device7_left rIL_w16ProjectionD8Device7_left 312 26 10 1611314 63849041 = (1611314, 63849041) := by decide +kernel
private theorem w16ProjectionD8Device7_left_7 : pluckerChunk 122 35 35 12 157 12 17 cML_w16ProjectionD8Device7_left rIL_w16ProjectionD8Device7_left 312 10 0 1611314 63849041 = (1611314, 63849041) := by decide +kernel
private theorem w16ProjectionD8Device7_left : pluckerUGFast 122 35 35 12 157 12 = (1611314, 63849041) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device7_left root_w16ProjectionD8Device7_left cm_w16ProjectionD8Device7_left rl_w16ProjectionD8Device7_left
  rw [show 35 + 157 = 26 + 166 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device7_left_0]
  rw [show 166 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device7_left_1]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device7_left_2]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device7_left_3]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device7_left_4]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device7_left_5]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device7_left_6]
  exact w16ProjectionD8Device7_left_7
theorem w16ProjectionD8Device7_ok : proved 2601 2750 w16ProjectionD8Device7 := by
  change skewCheck 2601 2750 8500000 12 ⟨89,122,35,35,12,8,133⟩ = true
  exact skewCheck_of_vals w16ProjectionD8Device7_count w16ProjectionD8Device7_rank w16ProjectionD8Device7_left w16ProjectionD8Device7_right (by decide +kernel)


end Koala7039.Projection

end BundlePiece0

section BundlePiece1

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

def w16ProjectionD8Device8 : Device := ⟨⟨89,122,35,35,12,7,122⟩, 8500000, 12⟩
private theorem w16ProjectionD8Device8_count : triStatsFast 122 35 35 12 = (32916, 2286232, 715806) := by decide +kernel
private theorem w16ProjectionD8Device8_rank_0 : triRankChunk 89 35 35 12 70 53 0 = 252797 := by decide +kernel
private theorem w16ProjectionD8Device8_rank_1 : triRankChunk 89 35 35 12 53 0 252797 = 863329 := by decide +kernel
private theorem w16ProjectionD8Device8_rank : triRankFastB 89 122 35 35 12 = 863329 := by
  apply triRankFastB_of_chunk
  rw [show 122 + 1 = 70 + 53 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD8Device8_rank_0]
  exact w16ProjectionD8Device8_rank_1
private def cML_w16ProjectionD8Device8_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 195, 208, 221, 234, 246, 257, 267, 276, 284, 291, 297, 302, 306, 309, 311]
private def rIL_w16ProjectionD8Device8_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296]
private theorem cMF_w16ProjectionD8Device8_right : cFastB 35 35 12 157 35 35 = 312 := by decide +kernel
private theorem root_w16ProjectionD8Device8_right : Nat.sqrt 312 = 17 := by decide +kernel
private theorem cm_w16ProjectionD8Device8_right : buildCMid 35 35 12 157 (nmin (122 + 1) 35) 0 = cML_w16ProjectionD8Device8_right := by decide +kernel
private theorem rl_w16ProjectionD8Device8_right : buildRInf 7 312 200 1 = rIL_w16ProjectionD8Device8_right := by decide +kernel
private theorem w16ProjectionD8Device8_right_0 : pluckerChunk 122 35 35 12 157 7 17 cML_w16ProjectionD8Device8_right rIL_w16ProjectionD8Device8_right 312 26 166 0 0 = (179592, 1767324) := by decide +kernel
private theorem w16ProjectionD8Device8_right_1 : pluckerChunk 122 35 35 12 157 7 17 cML_w16ProjectionD8Device8_right rIL_w16ProjectionD8Device8_right 312 26 140 179592 1767324 = (851636, 13004620) := by decide +kernel
private theorem w16ProjectionD8Device8_right_2 : pluckerChunk 122 35 35 12 157 7 17 cML_w16ProjectionD8Device8_right rIL_w16ProjectionD8Device8_right 312 26 114 851636 13004620 = (1381568, 33932072) := by decide +kernel
private theorem w16ProjectionD8Device8_right_3 : pluckerChunk 122 35 35 12 157 7 17 cML_w16ProjectionD8Device8_right rIL_w16ProjectionD8Device8_right 312 26 88 1381568 33932072 = (1700588, 54681060) := by decide +kernel
private theorem w16ProjectionD8Device8_right_4 : pluckerChunk 122 35 35 12 157 7 17 cML_w16ProjectionD8Device8_right rIL_w16ProjectionD8Device8_right 312 26 62 1700588 54681060 = (1811734, 64587056) := by decide +kernel
private theorem w16ProjectionD8Device8_right_5 : pluckerChunk 122 35 35 12 157 7 17 cML_w16ProjectionD8Device8_right rIL_w16ProjectionD8Device8_right 312 26 36 1811734 64587056 = (1814654, 64910491) := by decide +kernel
private theorem w16ProjectionD8Device8_right_6 : pluckerChunk 122 35 35 12 157 7 17 cML_w16ProjectionD8Device8_right rIL_w16ProjectionD8Device8_right 312 26 10 1814654 64910491 = (1814654, 64910491) := by decide +kernel
private theorem w16ProjectionD8Device8_right_7 : pluckerChunk 122 35 35 12 157 7 17 cML_w16ProjectionD8Device8_right rIL_w16ProjectionD8Device8_right 312 10 0 1814654 64910491 = (1814654, 64910491) := by decide +kernel
private theorem w16ProjectionD8Device8_right : pluckerUGFast 122 35 35 12 157 7 = (1814654, 64910491) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device8_right root_w16ProjectionD8Device8_right cm_w16ProjectionD8Device8_right rl_w16ProjectionD8Device8_right
  rw [show 35 + 157 = 26 + 166 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device8_right_0]
  rw [show 166 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device8_right_1]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device8_right_2]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device8_right_3]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device8_right_4]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device8_right_5]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device8_right_6]
  exact w16ProjectionD8Device8_right_7
private def cML_w16ProjectionD8Device8_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 195, 208, 221, 234, 246, 257, 267, 276, 284, 291, 297, 302, 306, 309, 311]
private def rIL_w16ProjectionD8Device8_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295]
private theorem cMF_w16ProjectionD8Device8_left : cFastB 35 35 12 157 35 35 = 312 := by decide +kernel
private theorem root_w16ProjectionD8Device8_left : Nat.sqrt 312 = 17 := by decide +kernel
private theorem cm_w16ProjectionD8Device8_left : buildCMid 35 35 12 157 (nmin (122 + 1) 35) 0 = cML_w16ProjectionD8Device8_left := by decide +kernel
private theorem rl_w16ProjectionD8Device8_left : buildRInf 12 312 200 1 = rIL_w16ProjectionD8Device8_left := by decide +kernel
private theorem w16ProjectionD8Device8_left_0 : pluckerChunk 122 35 35 12 157 12 17 cML_w16ProjectionD8Device8_left rIL_w16ProjectionD8Device8_left 312 26 166 0 0 = (170947, 2537219) := by decide +kernel
private theorem w16ProjectionD8Device8_left_1 : pluckerChunk 122 35 35 12 157 12 17 cML_w16ProjectionD8Device8_left rIL_w16ProjectionD8Device8_left 312 26 140 170947 2537219 = (800363, 16587923) := by decide +kernel
private theorem w16ProjectionD8Device8_left_2 : pluckerChunk 122 35 35 12 157 12 17 cML_w16ProjectionD8Device8_left rIL_w16ProjectionD8Device8_left 312 26 114 800363 16587923 = (1278295, 38538033) := by decide +kernel
private theorem w16ProjectionD8Device8_left_3 : pluckerChunk 122 35 35 12 157 12 17 cML_w16ProjectionD8Device8_left rIL_w16ProjectionD8Device8_left 312 26 88 1278295 38538033 = (1545315, 57605679) := by decide +kernel
private theorem w16ProjectionD8Device8_left_4 : pluckerChunk 122 35 35 12 157 12 17 cML_w16ProjectionD8Device8_left rIL_w16ProjectionD8Device8_left 312 26 62 1545315 57605679 = (1611297, 63847003) := by decide +kernel
private theorem w16ProjectionD8Device8_left_5 : pluckerChunk 122 35 35 12 157 12 17 cML_w16ProjectionD8Device8_left rIL_w16ProjectionD8Device8_left 312 26 36 1611297 63847003 = (1611314, 63849041) := by decide +kernel
private theorem w16ProjectionD8Device8_left_6 : pluckerChunk 122 35 35 12 157 12 17 cML_w16ProjectionD8Device8_left rIL_w16ProjectionD8Device8_left 312 26 10 1611314 63849041 = (1611314, 63849041) := by decide +kernel
private theorem w16ProjectionD8Device8_left_7 : pluckerChunk 122 35 35 12 157 12 17 cML_w16ProjectionD8Device8_left rIL_w16ProjectionD8Device8_left 312 10 0 1611314 63849041 = (1611314, 63849041) := by decide +kernel
private theorem w16ProjectionD8Device8_left : pluckerUGFast 122 35 35 12 157 12 = (1611314, 63849041) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device8_left root_w16ProjectionD8Device8_left cm_w16ProjectionD8Device8_left rl_w16ProjectionD8Device8_left
  rw [show 35 + 157 = 26 + 166 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device8_left_0]
  rw [show 166 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device8_left_1]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device8_left_2]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device8_left_3]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device8_left_4]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device8_left_5]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device8_left_6]
  exact w16ProjectionD8Device8_left_7
theorem w16ProjectionD8Device8_ok : proved 2601 2750 w16ProjectionD8Device8 := by
  change skewCheck 2601 2750 8500000 12 ⟨89,122,35,35,12,7,122⟩ = true
  exact skewCheck_of_vals w16ProjectionD8Device8_count w16ProjectionD8Device8_rank w16ProjectionD8Device8_left w16ProjectionD8Device8_right (by decide +kernel)

def w16ProjectionD8Device9 : Device := ⟨⟨89,122,35,35,12,6,112⟩, 8500000, 12⟩
private theorem w16ProjectionD8Device9_count : triStatsFast 122 35 35 12 = (32916, 2286232, 715806) := by decide +kernel
private theorem w16ProjectionD8Device9_rank_0 : triRankChunk 89 35 35 12 70 53 0 = 252797 := by decide +kernel
private theorem w16ProjectionD8Device9_rank_1 : triRankChunk 89 35 35 12 53 0 252797 = 863329 := by decide +kernel
private theorem w16ProjectionD8Device9_rank : triRankFastB 89 122 35 35 12 = 863329 := by
  apply triRankFastB_of_chunk
  rw [show 122 + 1 = 70 + 53 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD8Device9_rank_0]
  exact w16ProjectionD8Device9_rank_1
private def cML_w16ProjectionD8Device9_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 195, 208, 221, 234, 246, 257, 267, 276, 284, 291, 297, 302, 306, 309, 311]
private def rIL_w16ProjectionD8Device9_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298]
private theorem cMF_w16ProjectionD8Device9_right : cFastB 35 35 12 157 35 35 = 312 := by decide +kernel
private theorem root_w16ProjectionD8Device9_right : Nat.sqrt 312 = 17 := by decide +kernel
private theorem cm_w16ProjectionD8Device9_right : buildCMid 35 35 12 157 (nmin (122 + 1) 35) 0 = cML_w16ProjectionD8Device9_right := by decide +kernel
private theorem rl_w16ProjectionD8Device9_right : buildRInf 6 312 200 1 = rIL_w16ProjectionD8Device9_right := by decide +kernel
private theorem w16ProjectionD8Device9_right_0 : pluckerChunk 122 35 35 12 157 6 17 cML_w16ProjectionD8Device9_right rIL_w16ProjectionD8Device9_right 312 26 166 0 0 = (181321, 1602971) := by decide +kernel
private theorem w16ProjectionD8Device9_right_1 : pluckerChunk 122 35 35 12 157 6 17 cML_w16ProjectionD8Device9_right rIL_w16ProjectionD8Device9_right 312 26 140 181321 1602971 = (862478, 12181279) := by decide +kernel
private theorem w16ProjectionD8Device9_right_2 : pluckerChunk 122 35 35 12 157 6 17 cML_w16ProjectionD8Device9_right rIL_w16ProjectionD8Device9_right 312 26 114 862478 12181279 = (1404863, 32761173) := by decide +kernel
private theorem w16ProjectionD8Device9_right_3 : pluckerChunk 122 35 35 12 157 6 17 cML_w16ProjectionD8Device9_right rIL_w16ProjectionD8Device9_right 312 26 88 1404863 32761173 = (1736337, 53810149) := by decide +kernel
private theorem w16ProjectionD8Device9_right_4 : pluckerChunk 122 35 35 12 157 6 17 cML_w16ProjectionD8Device9_right rIL_w16ProjectionD8Device9_right 312 26 62 1736337 53810149 = (1859174, 64585823) := by decide +kernel
private theorem w16ProjectionD8Device9_right_5 : pluckerChunk 122 35 35 12 157 6 17 cML_w16ProjectionD8Device9_right rIL_w16ProjectionD8Device9_right 312 26 36 1859174 64585823 = (1863983, 65110368) := by decide +kernel
private theorem w16ProjectionD8Device9_right_6 : pluckerChunk 122 35 35 12 157 6 17 cML_w16ProjectionD8Device9_right rIL_w16ProjectionD8Device9_right 312 26 10 1863983 65110368 = (1863983, 65110368) := by decide +kernel
private theorem w16ProjectionD8Device9_right_7 : pluckerChunk 122 35 35 12 157 6 17 cML_w16ProjectionD8Device9_right rIL_w16ProjectionD8Device9_right 312 10 0 1863983 65110368 = (1863983, 65110368) := by decide +kernel
private theorem w16ProjectionD8Device9_right : pluckerUGFast 122 35 35 12 157 6 = (1863983, 65110368) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device9_right root_w16ProjectionD8Device9_right cm_w16ProjectionD8Device9_right rl_w16ProjectionD8Device9_right
  rw [show 35 + 157 = 26 + 166 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device9_right_0]
  rw [show 166 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device9_right_1]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device9_right_2]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device9_right_3]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device9_right_4]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device9_right_5]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device9_right_6]
  exact w16ProjectionD8Device9_right_7
private def cML_w16ProjectionD8Device9_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 195, 208, 221, 234, 246, 257, 267, 276, 284, 291, 297, 302, 306, 309, 311]
private def rIL_w16ProjectionD8Device9_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295]
private theorem cMF_w16ProjectionD8Device9_left : cFastB 35 35 12 157 35 35 = 312 := by decide +kernel
private theorem root_w16ProjectionD8Device9_left : Nat.sqrt 312 = 17 := by decide +kernel
private theorem cm_w16ProjectionD8Device9_left : buildCMid 35 35 12 157 (nmin (122 + 1) 35) 0 = cML_w16ProjectionD8Device9_left := by decide +kernel
private theorem rl_w16ProjectionD8Device9_left : buildRInf 12 312 200 1 = rIL_w16ProjectionD8Device9_left := by decide +kernel
private theorem w16ProjectionD8Device9_left_0 : pluckerChunk 122 35 35 12 157 12 17 cML_w16ProjectionD8Device9_left rIL_w16ProjectionD8Device9_left 312 26 166 0 0 = (170947, 2537219) := by decide +kernel
private theorem w16ProjectionD8Device9_left_1 : pluckerChunk 122 35 35 12 157 12 17 cML_w16ProjectionD8Device9_left rIL_w16ProjectionD8Device9_left 312 26 140 170947 2537219 = (800363, 16587923) := by decide +kernel
private theorem w16ProjectionD8Device9_left_2 : pluckerChunk 122 35 35 12 157 12 17 cML_w16ProjectionD8Device9_left rIL_w16ProjectionD8Device9_left 312 26 114 800363 16587923 = (1278295, 38538033) := by decide +kernel
private theorem w16ProjectionD8Device9_left_3 : pluckerChunk 122 35 35 12 157 12 17 cML_w16ProjectionD8Device9_left rIL_w16ProjectionD8Device9_left 312 26 88 1278295 38538033 = (1545315, 57605679) := by decide +kernel
private theorem w16ProjectionD8Device9_left_4 : pluckerChunk 122 35 35 12 157 12 17 cML_w16ProjectionD8Device9_left rIL_w16ProjectionD8Device9_left 312 26 62 1545315 57605679 = (1611297, 63847003) := by decide +kernel
private theorem w16ProjectionD8Device9_left_5 : pluckerChunk 122 35 35 12 157 12 17 cML_w16ProjectionD8Device9_left rIL_w16ProjectionD8Device9_left 312 26 36 1611297 63847003 = (1611314, 63849041) := by decide +kernel
private theorem w16ProjectionD8Device9_left_6 : pluckerChunk 122 35 35 12 157 12 17 cML_w16ProjectionD8Device9_left rIL_w16ProjectionD8Device9_left 312 26 10 1611314 63849041 = (1611314, 63849041) := by decide +kernel
private theorem w16ProjectionD8Device9_left_7 : pluckerChunk 122 35 35 12 157 12 17 cML_w16ProjectionD8Device9_left rIL_w16ProjectionD8Device9_left 312 10 0 1611314 63849041 = (1611314, 63849041) := by decide +kernel
private theorem w16ProjectionD8Device9_left : pluckerUGFast 122 35 35 12 157 12 = (1611314, 63849041) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device9_left root_w16ProjectionD8Device9_left cm_w16ProjectionD8Device9_left rl_w16ProjectionD8Device9_left
  rw [show 35 + 157 = 26 + 166 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device9_left_0]
  rw [show 166 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device9_left_1]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device9_left_2]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device9_left_3]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device9_left_4]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device9_left_5]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device9_left_6]
  exact w16ProjectionD8Device9_left_7
theorem w16ProjectionD8Device9_ok : proved 2601 2750 w16ProjectionD8Device9 := by
  change skewCheck 2601 2750 8500000 12 ⟨89,122,35,35,12,6,112⟩ = true
  exact skewCheck_of_vals w16ProjectionD8Device9_count w16ProjectionD8Device9_rank w16ProjectionD8Device9_left w16ProjectionD8Device9_right (by decide +kernel)

def w16ProjectionD8Device10 : Device := ⟨⟨78,107,31,31,11,6,128⟩, 8500000, 11⟩
private theorem w16ProjectionD8Device10_count : triStatsFast 107 31 31 11 = (23310, 1421616, 450812) := by decide +kernel
private theorem w16ProjectionD8Device10_rank_0 : triRankChunk 78 31 31 11 70 38 0 = 235415 := by decide +kernel
private theorem w16ProjectionD8Device10_rank_1 : triRankChunk 78 31 31 11 38 0 235415 = 534959 := by decide +kernel
private theorem w16ProjectionD8Device10_rank : triRankFastB 78 107 31 31 11 = 534959 := by
  apply triRankFastB_of_chunk
  rw [show 107 + 1 = 70 + 38 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD8Device10_rank_0]
  exact w16ProjectionD8Device10_rank_1
private def cML_w16ProjectionD8Device10_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 162, 174, 186, 197, 207, 216, 224, 231, 237, 242, 246, 249, 251]
private def rIL_w16ProjectionD8Device10_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243]
private theorem cMF_w16ProjectionD8Device10_right : cFastB 31 31 11 138 31 31 = 252 := by decide +kernel
private theorem root_w16ProjectionD8Device10_right : Nat.sqrt 252 = 15 := by decide +kernel
private theorem cm_w16ProjectionD8Device10_right : buildCMid 31 31 11 138 (nmin (107 + 1) 31) 0 = cML_w16ProjectionD8Device10_right := by decide +kernel
private theorem rl_w16ProjectionD8Device10_right : buildRInf 6 252 200 1 = rIL_w16ProjectionD8Device10_right := by decide +kernel
private theorem w16ProjectionD8Device10_right_0 : pluckerChunk 107 31 31 11 138 6 15 cML_w16ProjectionD8Device10_right rIL_w16ProjectionD8Device10_right 252 26 143 0 0 = (155107, 1373572) := by decide +kernel
private theorem w16ProjectionD8Device10_right_1 : pluckerChunk 107 31 31 11 138 6 15 cML_w16ProjectionD8Device10_right rIL_w16ProjectionD8Device10_right 252 26 117 155107 1373572 = (631968, 9721053) := by decide +kernel
private theorem w16ProjectionD8Device10_right_2 : pluckerChunk 107 31 31 11 138 6 15 cML_w16ProjectionD8Device10_right rIL_w16ProjectionD8Device10_right 252 26 91 631968 9721053 = (958866, 23335251) := by decide +kernel
private theorem w16ProjectionD8Device10_right_3 : pluckerChunk 107 31 31 11 138 6 15 cML_w16ProjectionD8Device10_right rIL_w16ProjectionD8Device10_right 252 26 65 958866 23335251 = (1115417, 33761787) := by decide +kernel
private theorem w16ProjectionD8Device10_right_4 : pluckerChunk 107 31 31 11 138 6 15 cML_w16ProjectionD8Device10_right rIL_w16ProjectionD8Device10_right 252 26 39 1115417 33761787 = (1134342, 35425103) := by decide +kernel
private theorem w16ProjectionD8Device10_right_5 : pluckerChunk 107 31 31 11 138 6 15 cML_w16ProjectionD8Device10_right rIL_w16ProjectionD8Device10_right 252 26 13 1134342 35425103 = (1134342, 35425103) := by decide +kernel
private theorem w16ProjectionD8Device10_right_6 : pluckerChunk 107 31 31 11 138 6 15 cML_w16ProjectionD8Device10_right rIL_w16ProjectionD8Device10_right 252 13 0 1134342 35425103 = (1134342, 35425103) := by decide +kernel
private theorem w16ProjectionD8Device10_right : pluckerUGFast 107 31 31 11 138 6 = (1134342, 35425103) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device10_right root_w16ProjectionD8Device10_right cm_w16ProjectionD8Device10_right rl_w16ProjectionD8Device10_right
  rw [show 31 + 138 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device10_right_0]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device10_right_1]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device10_right_2]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device10_right_3]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device10_right_4]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device10_right_5]
  exact w16ProjectionD8Device10_right_6
private def cML_w16ProjectionD8Device10_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 162, 174, 186, 197, 207, 216, 224, 231, 237, 242, 246, 249, 251]
private def rIL_w16ProjectionD8Device10_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243]
private theorem cMF_w16ProjectionD8Device10_left : cFastB 31 31 11 138 31 31 = 252 := by decide +kernel
private theorem root_w16ProjectionD8Device10_left : Nat.sqrt 252 = 15 := by decide +kernel
private theorem cm_w16ProjectionD8Device10_left : buildCMid 31 31 11 138 (nmin (107 + 1) 31) 0 = cML_w16ProjectionD8Device10_left := by decide +kernel
private theorem rl_w16ProjectionD8Device10_left : buildRInf 11 252 200 1 = rIL_w16ProjectionD8Device10_left := by decide +kernel
private theorem w16ProjectionD8Device10_left_0 : pluckerChunk 107 31 31 11 138 11 15 cML_w16ProjectionD8Device10_left rIL_w16ProjectionD8Device10_left 252 26 143 0 0 = (146477, 2029802) := by decide +kernel
private theorem w16ProjectionD8Device10_left_1 : pluckerChunk 107 31 31 11 138 11 15 cML_w16ProjectionD8Device10_left rIL_w16ProjectionD8Device10_left 252 26 117 146477 2029802 = (585821, 12266695) := by decide +kernel
private theorem w16ProjectionD8Device10_left_2 : pluckerChunk 107 31 31 11 138 11 15 cML_w16ProjectionD8Device10_left rIL_w16ProjectionD8Device10_left 252 26 91 585821 12266695 = (870651, 25951353) := by decide +kernel
private theorem w16ProjectionD8Device10_left_3 : pluckerChunk 107 31 31 11 138 11 15 cML_w16ProjectionD8Device10_left rIL_w16ProjectionD8Device10_left 252 26 65 870651 25951353 = (985385, 34280888) := by decide +kernel
private theorem w16ProjectionD8Device10_left_4 : pluckerChunk 107 31 31 11 138 11 15 cML_w16ProjectionD8Device10_left rIL_w16ProjectionD8Device10_left 252 26 39 985385 34280888 = (990299, 34742495) := by decide +kernel
private theorem w16ProjectionD8Device10_left_5 : pluckerChunk 107 31 31 11 138 11 15 cML_w16ProjectionD8Device10_left rIL_w16ProjectionD8Device10_left 252 26 13 990299 34742495 = (990299, 34742495) := by decide +kernel
private theorem w16ProjectionD8Device10_left_6 : pluckerChunk 107 31 31 11 138 11 15 cML_w16ProjectionD8Device10_left rIL_w16ProjectionD8Device10_left 252 13 0 990299 34742495 = (990299, 34742495) := by decide +kernel
private theorem w16ProjectionD8Device10_left : pluckerUGFast 107 31 31 11 138 11 = (990299, 34742495) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device10_left root_w16ProjectionD8Device10_left cm_w16ProjectionD8Device10_left rl_w16ProjectionD8Device10_left
  rw [show 31 + 138 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device10_left_0]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device10_left_1]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device10_left_2]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device10_left_3]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device10_left_4]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device10_left_5]
  exact w16ProjectionD8Device10_left_6
theorem w16ProjectionD8Device10_ok : proved 2601 2750 w16ProjectionD8Device10 := by
  change skewCheck 2601 2750 8500000 11 ⟨78,107,31,31,11,6,128⟩ = true
  exact skewCheck_of_vals w16ProjectionD8Device10_count w16ProjectionD8Device10_rank w16ProjectionD8Device10_left w16ProjectionD8Device10_right (by decide +kernel)

def w16ProjectionD8Device11 : Device := ⟨⟨78,107,31,31,11,5,114⟩, 8500000, 11⟩
private theorem w16ProjectionD8Device11_count : triStatsFast 107 31 31 11 = (23310, 1421616, 450812) := by decide +kernel
private theorem w16ProjectionD8Device11_rank_0 : triRankChunk 78 31 31 11 70 38 0 = 235415 := by decide +kernel
private theorem w16ProjectionD8Device11_rank_1 : triRankChunk 78 31 31 11 38 0 235415 = 534959 := by decide +kernel
private theorem w16ProjectionD8Device11_rank : triRankFastB 78 107 31 31 11 = 534959 := by
  apply triRankFastB_of_chunk
  rw [show 107 + 1 = 70 + 38 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD8Device11_rank_0]
  exact w16ProjectionD8Device11_rank_1
private def cML_w16ProjectionD8Device11_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 162, 174, 186, 197, 207, 216, 224, 231, 237, 242, 246, 249, 251]
private def rIL_w16ProjectionD8Device11_right : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244]
private theorem cMF_w16ProjectionD8Device11_right : cFastB 31 31 11 138 31 31 = 252 := by decide +kernel
private theorem root_w16ProjectionD8Device11_right : Nat.sqrt 252 = 15 := by decide +kernel
private theorem cm_w16ProjectionD8Device11_right : buildCMid 31 31 11 138 (nmin (107 + 1) 31) 0 = cML_w16ProjectionD8Device11_right := by decide +kernel
private theorem rl_w16ProjectionD8Device11_right : buildRInf 5 252 200 1 = rIL_w16ProjectionD8Device11_right := by decide +kernel
private theorem w16ProjectionD8Device11_right_0 : pluckerChunk 107 31 31 11 138 5 15 cML_w16ProjectionD8Device11_right rIL_w16ProjectionD8Device11_right 252 26 143 0 0 = (156833, 1231970) := by decide +kernel
private theorem w16ProjectionD8Device11_right_1 : pluckerChunk 107 31 31 11 138 5 15 cML_w16ProjectionD8Device11_right rIL_w16ProjectionD8Device11_right 252 26 117 156833 1231970 = (642081, 9102891) := by decide +kernel
private theorem w16ProjectionD8Device11_right_2 : pluckerChunk 107 31 31 11 138 5 15 cML_w16ProjectionD8Device11_right rIL_w16ProjectionD8Device11_right 252 26 91 642081 9102891 = (979275, 22613583) := by decide +kernel
private theorem w16ProjectionD8Device11_right_3 : pluckerChunk 107 31 31 11 138 5 15 cML_w16ProjectionD8Device11_right rIL_w16ProjectionD8Device11_right 252 26 65 979275 22613583 = (1146118, 33471725) := by decide +kernel
private theorem w16ProjectionD8Device11_right_4 : pluckerChunk 107 31 31 11 138 5 15 cML_w16ProjectionD8Device11_right rIL_w16ProjectionD8Device11_right 252 26 39 1146118 33471725 = (1170126, 35549196) := by decide +kernel
private theorem w16ProjectionD8Device11_right_5 : pluckerChunk 107 31 31 11 138 5 15 cML_w16ProjectionD8Device11_right rIL_w16ProjectionD8Device11_right 252 26 13 1170126 35549196 = (1170126, 35549196) := by decide +kernel
private theorem w16ProjectionD8Device11_right_6 : pluckerChunk 107 31 31 11 138 5 15 cML_w16ProjectionD8Device11_right rIL_w16ProjectionD8Device11_right 252 13 0 1170126 35549196 = (1170126, 35549196) := by decide +kernel
private theorem w16ProjectionD8Device11_right : pluckerUGFast 107 31 31 11 138 5 = (1170126, 35549196) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device11_right root_w16ProjectionD8Device11_right cm_w16ProjectionD8Device11_right rl_w16ProjectionD8Device11_right
  rw [show 31 + 138 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device11_right_0]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device11_right_1]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device11_right_2]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device11_right_3]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device11_right_4]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device11_right_5]
  exact w16ProjectionD8Device11_right_6
private def cML_w16ProjectionD8Device11_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 162, 174, 186, 197, 207, 216, 224, 231, 237, 242, 246, 249, 251]
private def rIL_w16ProjectionD8Device11_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243]
private theorem cMF_w16ProjectionD8Device11_left : cFastB 31 31 11 138 31 31 = 252 := by decide +kernel
private theorem root_w16ProjectionD8Device11_left : Nat.sqrt 252 = 15 := by decide +kernel
private theorem cm_w16ProjectionD8Device11_left : buildCMid 31 31 11 138 (nmin (107 + 1) 31) 0 = cML_w16ProjectionD8Device11_left := by decide +kernel
private theorem rl_w16ProjectionD8Device11_left : buildRInf 11 252 200 1 = rIL_w16ProjectionD8Device11_left := by decide +kernel
private theorem w16ProjectionD8Device11_left_0 : pluckerChunk 107 31 31 11 138 11 15 cML_w16ProjectionD8Device11_left rIL_w16ProjectionD8Device11_left 252 26 143 0 0 = (146477, 2029802) := by decide +kernel
private theorem w16ProjectionD8Device11_left_1 : pluckerChunk 107 31 31 11 138 11 15 cML_w16ProjectionD8Device11_left rIL_w16ProjectionD8Device11_left 252 26 117 146477 2029802 = (585821, 12266695) := by decide +kernel
private theorem w16ProjectionD8Device11_left_2 : pluckerChunk 107 31 31 11 138 11 15 cML_w16ProjectionD8Device11_left rIL_w16ProjectionD8Device11_left 252 26 91 585821 12266695 = (870651, 25951353) := by decide +kernel
private theorem w16ProjectionD8Device11_left_3 : pluckerChunk 107 31 31 11 138 11 15 cML_w16ProjectionD8Device11_left rIL_w16ProjectionD8Device11_left 252 26 65 870651 25951353 = (985385, 34280888) := by decide +kernel
private theorem w16ProjectionD8Device11_left_4 : pluckerChunk 107 31 31 11 138 11 15 cML_w16ProjectionD8Device11_left rIL_w16ProjectionD8Device11_left 252 26 39 985385 34280888 = (990299, 34742495) := by decide +kernel
private theorem w16ProjectionD8Device11_left_5 : pluckerChunk 107 31 31 11 138 11 15 cML_w16ProjectionD8Device11_left rIL_w16ProjectionD8Device11_left 252 26 13 990299 34742495 = (990299, 34742495) := by decide +kernel
private theorem w16ProjectionD8Device11_left_6 : pluckerChunk 107 31 31 11 138 11 15 cML_w16ProjectionD8Device11_left rIL_w16ProjectionD8Device11_left 252 13 0 990299 34742495 = (990299, 34742495) := by decide +kernel
private theorem w16ProjectionD8Device11_left : pluckerUGFast 107 31 31 11 138 11 = (990299, 34742495) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device11_left root_w16ProjectionD8Device11_left cm_w16ProjectionD8Device11_left rl_w16ProjectionD8Device11_left
  rw [show 31 + 138 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device11_left_0]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device11_left_1]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device11_left_2]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device11_left_3]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device11_left_4]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device11_left_5]
  exact w16ProjectionD8Device11_left_6
theorem w16ProjectionD8Device11_ok : proved 2601 2750 w16ProjectionD8Device11 := by
  change skewCheck 2601 2750 8500000 11 ⟨78,107,31,31,11,5,114⟩ = true
  exact skewCheck_of_vals w16ProjectionD8Device11_count w16ProjectionD8Device11_rank w16ProjectionD8Device11_left w16ProjectionD8Device11_right (by decide +kernel)

def w16ProjectionD8Device12 : Device := ⟨⟨78,107,31,31,11,4,101⟩, 8500000, 11⟩
private theorem w16ProjectionD8Device12_count : triStatsFast 107 31 31 11 = (23310, 1421616, 450812) := by decide +kernel
private theorem w16ProjectionD8Device12_rank_0 : triRankChunk 78 31 31 11 70 38 0 = 235415 := by decide +kernel
private theorem w16ProjectionD8Device12_rank_1 : triRankChunk 78 31 31 11 38 0 235415 = 534959 := by decide +kernel
private theorem w16ProjectionD8Device12_rank : triRankFastB 78 107 31 31 11 = 534959 := by
  apply triRankFastB_of_chunk
  rw [show 107 + 1 = 70 + 38 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD8Device12_rank_0]
  exact w16ProjectionD8Device12_rank_1
private def cML_w16ProjectionD8Device12_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 162, 174, 186, 197, 207, 216, 224, 231, 237, 242, 246, 249, 251]
private def rIL_w16ProjectionD8Device12_right : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242]
private theorem cMF_w16ProjectionD8Device12_right : cFastB 31 31 11 138 31 31 = 252 := by decide +kernel
private theorem root_w16ProjectionD8Device12_right : Nat.sqrt 252 = 15 := by decide +kernel
private theorem cm_w16ProjectionD8Device12_right : buildCMid 31 31 11 138 (nmin (107 + 1) 31) 0 = cML_w16ProjectionD8Device12_right := by decide +kernel
private theorem rl_w16ProjectionD8Device12_right : buildRInf 4 252 200 1 = rIL_w16ProjectionD8Device12_right := by decide +kernel
private theorem w16ProjectionD8Device12_right_0 : pluckerChunk 107 31 31 11 138 4 15 cML_w16ProjectionD8Device12_right rIL_w16ProjectionD8Device12_right 252 26 143 0 0 = (158559, 1086916) := by decide +kernel
private theorem w16ProjectionD8Device12_right_1 : pluckerChunk 107 31 31 11 138 4 15 cML_w16ProjectionD8Device12_right rIL_w16ProjectionD8Device12_right 252 26 117 158559 1086916 = (652558, 8440111) := by decide +kernel
private theorem w16ProjectionD8Device12_right_2 : pluckerChunk 107 31 31 11 138 4 15 cML_w16ProjectionD8Device12_right rIL_w16ProjectionD8Device12_right 252 26 91 652558 8440111 = (1001010, 21800835) := by decide +kernel
private theorem w16ProjectionD8Device12_right_3 : pluckerChunk 107 31 31 11 138 4 15 cML_w16ProjectionD8Device12_right rIL_w16ProjectionD8Device12_right 252 26 65 1001010 21800835 = (1179110, 33094351) := by decide +kernel
private theorem w16ProjectionD8Device12_right_4 : pluckerChunk 107 31 31 11 138 4 15 cML_w16ProjectionD8Device12_right rIL_w16ProjectionD8Device12_right 252 26 39 1179110 33094351 = (1209409, 35672704) := by decide +kernel
private theorem w16ProjectionD8Device12_right_5 : pluckerChunk 107 31 31 11 138 4 15 cML_w16ProjectionD8Device12_right rIL_w16ProjectionD8Device12_right 252 26 13 1209409 35672704 = (1209409, 35672704) := by decide +kernel
private theorem w16ProjectionD8Device12_right_6 : pluckerChunk 107 31 31 11 138 4 15 cML_w16ProjectionD8Device12_right rIL_w16ProjectionD8Device12_right 252 13 0 1209409 35672704 = (1209409, 35672704) := by decide +kernel
private theorem w16ProjectionD8Device12_right : pluckerUGFast 107 31 31 11 138 4 = (1209409, 35672704) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device12_right root_w16ProjectionD8Device12_right cm_w16ProjectionD8Device12_right rl_w16ProjectionD8Device12_right
  rw [show 31 + 138 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device12_right_0]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device12_right_1]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device12_right_2]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device12_right_3]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device12_right_4]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device12_right_5]
  exact w16ProjectionD8Device12_right_6
private def cML_w16ProjectionD8Device12_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 162, 174, 186, 197, 207, 216, 224, 231, 237, 242, 246, 249, 251]
private def rIL_w16ProjectionD8Device12_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243]
private theorem cMF_w16ProjectionD8Device12_left : cFastB 31 31 11 138 31 31 = 252 := by decide +kernel
private theorem root_w16ProjectionD8Device12_left : Nat.sqrt 252 = 15 := by decide +kernel
private theorem cm_w16ProjectionD8Device12_left : buildCMid 31 31 11 138 (nmin (107 + 1) 31) 0 = cML_w16ProjectionD8Device12_left := by decide +kernel
private theorem rl_w16ProjectionD8Device12_left : buildRInf 11 252 200 1 = rIL_w16ProjectionD8Device12_left := by decide +kernel
private theorem w16ProjectionD8Device12_left_0 : pluckerChunk 107 31 31 11 138 11 15 cML_w16ProjectionD8Device12_left rIL_w16ProjectionD8Device12_left 252 26 143 0 0 = (146477, 2029802) := by decide +kernel
private theorem w16ProjectionD8Device12_left_1 : pluckerChunk 107 31 31 11 138 11 15 cML_w16ProjectionD8Device12_left rIL_w16ProjectionD8Device12_left 252 26 117 146477 2029802 = (585821, 12266695) := by decide +kernel
private theorem w16ProjectionD8Device12_left_2 : pluckerChunk 107 31 31 11 138 11 15 cML_w16ProjectionD8Device12_left rIL_w16ProjectionD8Device12_left 252 26 91 585821 12266695 = (870651, 25951353) := by decide +kernel
private theorem w16ProjectionD8Device12_left_3 : pluckerChunk 107 31 31 11 138 11 15 cML_w16ProjectionD8Device12_left rIL_w16ProjectionD8Device12_left 252 26 65 870651 25951353 = (985385, 34280888) := by decide +kernel
private theorem w16ProjectionD8Device12_left_4 : pluckerChunk 107 31 31 11 138 11 15 cML_w16ProjectionD8Device12_left rIL_w16ProjectionD8Device12_left 252 26 39 985385 34280888 = (990299, 34742495) := by decide +kernel
private theorem w16ProjectionD8Device12_left_5 : pluckerChunk 107 31 31 11 138 11 15 cML_w16ProjectionD8Device12_left rIL_w16ProjectionD8Device12_left 252 26 13 990299 34742495 = (990299, 34742495) := by decide +kernel
private theorem w16ProjectionD8Device12_left_6 : pluckerChunk 107 31 31 11 138 11 15 cML_w16ProjectionD8Device12_left rIL_w16ProjectionD8Device12_left 252 13 0 990299 34742495 = (990299, 34742495) := by decide +kernel
private theorem w16ProjectionD8Device12_left : pluckerUGFast 107 31 31 11 138 11 = (990299, 34742495) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device12_left root_w16ProjectionD8Device12_left cm_w16ProjectionD8Device12_left rl_w16ProjectionD8Device12_left
  rw [show 31 + 138 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device12_left_0]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device12_left_1]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device12_left_2]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device12_left_3]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device12_left_4]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device12_left_5]
  exact w16ProjectionD8Device12_left_6
theorem w16ProjectionD8Device12_ok : proved 2601 2750 w16ProjectionD8Device12 := by
  change skewCheck 2601 2750 8500000 11 ⟨78,107,31,31,11,4,101⟩ = true
  exact skewCheck_of_vals w16ProjectionD8Device12_count w16ProjectionD8Device12_rank w16ProjectionD8Device12_left w16ProjectionD8Device12_right (by decide +kernel)

def w16ProjectionD8Device13 : Device := ⟨⟨72,98,29,29,10,4,114⟩, 8500000, 10⟩
private theorem w16ProjectionD8Device13_count : triStatsFast 98 29 29 10 = (18590, 1040930, 334400) := by decide +kernel
private theorem w16ProjectionD8Device13_rank_0 : triRankChunk 72 29 29 10 70 29 0 = 230336 := by decide +kernel
private theorem w16ProjectionD8Device13_rank_1 : triRankChunk 72 29 29 10 29 0 230336 = 396986 := by decide +kernel
private theorem w16ProjectionD8Device13_rank : triRankFastB 72 98 29 29 10 = 396986 := by
  apply triRankFastB_of_chunk
  rw [show 98 + 1 = 70 + 29 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD8Device13_rank_0]
  exact w16ProjectionD8Device13_rank_1
private def cML_w16ProjectionD8Device13_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 143, 154, 165, 175, 184, 192, 199, 205, 210, 214, 217, 219]
private def rIL_w16ProjectionD8Device13_right : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210]
private theorem cMF_w16ProjectionD8Device13_right : cFastB 29 29 10 127 29 29 = 220 := by decide +kernel
private theorem root_w16ProjectionD8Device13_right : Nat.sqrt 220 = 14 := by decide +kernel
private theorem cm_w16ProjectionD8Device13_right : buildCMid 29 29 10 127 (nmin (98 + 1) 29) 0 = cML_w16ProjectionD8Device13_right := by decide +kernel
private theorem rl_w16ProjectionD8Device13_right : buildRInf 4 220 200 1 = rIL_w16ProjectionD8Device13_right := by decide +kernel
private theorem w16ProjectionD8Device13_right_0 : pluckerChunk 98 29 29 10 127 4 14 cML_w16ProjectionD8Device13_right rIL_w16ProjectionD8Device13_right 220 26 130 0 0 = (142167, 979676) := by decide +kernel
private theorem w16ProjectionD8Device13_right_1 : pluckerChunk 98 29 29 10 127 4 14 cML_w16ProjectionD8Device13_right rIL_w16ProjectionD8Device13_right 220 26 104 142167 979676 = (526393, 7186720) := by decide +kernel
private theorem w16ProjectionD8Device13_right_2 : pluckerChunk 98 29 29 10 127 4 14 cML_w16ProjectionD8Device13_right rIL_w16ProjectionD8Device13_right 220 26 78 526393 7186720 = (772093, 17100780) := by decide +kernel
private theorem w16ProjectionD8Device13_right_3 : pluckerChunk 98 29 29 10 127 4 14 cML_w16ProjectionD8Device13_right rIL_w16ProjectionD8Device13_right 220 26 52 772093 17100780 = (869663, 23403468) := by decide +kernel
private theorem w16ProjectionD8Device13_right_4 : pluckerChunk 98 29 29 10 127 4 14 cML_w16ProjectionD8Device13_right rIL_w16ProjectionD8Device13_right 220 26 26 869663 23403468 = (874438, 23809942) := by decide +kernel
private theorem w16ProjectionD8Device13_right_5 : pluckerChunk 98 29 29 10 127 4 14 cML_w16ProjectionD8Device13_right rIL_w16ProjectionD8Device13_right 220 26 0 874438 23809942 = (874438, 23809942) := by decide +kernel
private theorem w16ProjectionD8Device13_right : pluckerUGFast 98 29 29 10 127 4 = (874438, 23809942) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device13_right root_w16ProjectionD8Device13_right cm_w16ProjectionD8Device13_right rl_w16ProjectionD8Device13_right
  rw [show 29 + 127 = 26 + 130 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device13_right_0]
  rw [show 130 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device13_right_1]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device13_right_2]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device13_right_3]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device13_right_4]
  exact w16ProjectionD8Device13_right_5
private def cML_w16ProjectionD8Device13_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 143, 154, 165, 175, 184, 192, 199, 205, 210, 214, 217, 219]
private def rIL_w16ProjectionD8Device13_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215]
private theorem cMF_w16ProjectionD8Device13_left : cFastB 29 29 10 127 29 29 = 220 := by decide +kernel
private theorem root_w16ProjectionD8Device13_left : Nat.sqrt 220 = 14 := by decide +kernel
private theorem cm_w16ProjectionD8Device13_left : buildCMid 29 29 10 127 (nmin (98 + 1) 29) 0 = cML_w16ProjectionD8Device13_left := by decide +kernel
private theorem rl_w16ProjectionD8Device13_left : buildRInf 10 220 200 1 = rIL_w16ProjectionD8Device13_left := by decide +kernel
private theorem w16ProjectionD8Device13_left_0 : pluckerChunk 98 29 29 10 127 10 14 cML_w16ProjectionD8Device13_left rIL_w16ProjectionD8Device13_left 220 26 130 0 0 = (131871, 1700300) := by decide +kernel
private theorem w16ProjectionD8Device13_left_1 : pluckerChunk 98 29 29 10 127 10 14 cML_w16ProjectionD8Device13_left rIL_w16ProjectionD8Device13_left 220 26 104 131871 1700300 = (473562, 9734663) := by decide +kernel
private theorem w16ProjectionD8Device13_left_2 : pluckerChunk 98 29 29 10 127 10 14 cML_w16ProjectionD8Device13_left rIL_w16ProjectionD8Device13_left 220 26 78 473562 9734663 = (671942, 19365063) := by decide +kernel
private theorem w16ProjectionD8Device13_left_3 : pluckerChunk 98 29 29 10 127 10 14 cML_w16ProjectionD8Device13_left rIL_w16ProjectionD8Device13_left 220 26 52 671942 19365063 = (725663, 23211771) := by decide +kernel
private theorem w16ProjectionD8Device13_left_4 : pluckerChunk 98 29 29 10 127 10 14 cML_w16ProjectionD8Device13_left rIL_w16ProjectionD8Device13_left 220 26 26 725663 23211771 = (725697, 23215012) := by decide +kernel
private theorem w16ProjectionD8Device13_left_5 : pluckerChunk 98 29 29 10 127 10 14 cML_w16ProjectionD8Device13_left rIL_w16ProjectionD8Device13_left 220 26 0 725697 23215012 = (725697, 23215012) := by decide +kernel
private theorem w16ProjectionD8Device13_left : pluckerUGFast 98 29 29 10 127 10 = (725697, 23215012) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device13_left root_w16ProjectionD8Device13_left cm_w16ProjectionD8Device13_left rl_w16ProjectionD8Device13_left
  rw [show 29 + 127 = 26 + 130 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device13_left_0]
  rw [show 130 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device13_left_1]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device13_left_2]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device13_left_3]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device13_left_4]
  exact w16ProjectionD8Device13_left_5
theorem w16ProjectionD8Device13_ok : proved 2601 2750 w16ProjectionD8Device13 := by
  change skewCheck 2601 2750 8500000 10 ⟨72,98,29,29,10,4,114⟩ = true
  exact skewCheck_of_vals w16ProjectionD8Device13_count w16ProjectionD8Device13_rank w16ProjectionD8Device13_left w16ProjectionD8Device13_right (by decide +kernel)

def w16ProjectionD8Device14 : Device := ⟨⟨72,98,29,29,10,3,98⟩, 8500000, 10⟩
private theorem w16ProjectionD8Device14_count : triStatsFast 98 29 29 10 = (18590, 1040930, 334400) := by decide +kernel
private theorem w16ProjectionD8Device14_rank_0 : triRankChunk 72 29 29 10 70 29 0 = 230336 := by decide +kernel
private theorem w16ProjectionD8Device14_rank_1 : triRankChunk 72 29 29 10 29 0 230336 = 396986 := by decide +kernel
private theorem w16ProjectionD8Device14_rank : triRankFastB 72 98 29 29 10 = 396986 := by
  apply triRankFastB_of_chunk
  rw [show 98 + 1 = 70 + 29 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD8Device14_rank_0]
  exact w16ProjectionD8Device14_rank_1
private def cML_w16ProjectionD8Device14_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 143, 154, 165, 175, 184, 192, 199, 205, 210, 214, 217, 219]
private def rIL_w16ProjectionD8Device14_right : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207]
private theorem cMF_w16ProjectionD8Device14_right : cFastB 29 29 10 127 29 29 = 220 := by decide +kernel
private theorem root_w16ProjectionD8Device14_right : Nat.sqrt 220 = 14 := by decide +kernel
private theorem cm_w16ProjectionD8Device14_right : buildCMid 29 29 10 127 (nmin (98 + 1) 29) 0 = cML_w16ProjectionD8Device14_right := by decide +kernel
private theorem rl_w16ProjectionD8Device14_right : buildRInf 3 220 200 1 = rIL_w16ProjectionD8Device14_right := by decide +kernel
private theorem w16ProjectionD8Device14_right_0 : pluckerChunk 98 29 29 10 127 3 14 cML_w16ProjectionD8Device14_right rIL_w16ProjectionD8Device14_right 220 26 130 0 0 = (143885, 847401) := by decide +kernel
private theorem w16ProjectionD8Device14_right_1 : pluckerChunk 98 29 29 10 127 3 14 cML_w16ProjectionD8Device14_right rIL_w16ProjectionD8Device14_right 220 26 104 143885 847401 = (536544, 6625085) := by decide +kernel
private theorem w16ProjectionD8Device14_right_2 : pluckerChunk 98 29 29 10 127 3 14 cML_w16ProjectionD8Device14_right rIL_w16ProjectionD8Device14_right 220 26 78 536544 6625085 = (792748, 16493073) := by decide +kernel
private theorem w16ProjectionD8Device14_right_3 : pluckerChunk 98 29 29 10 127 3 14 cML_w16ProjectionD8Device14_right rIL_w16ProjectionD8Device14_right 220 26 52 792748 16493073 = (900607, 23278942) := by decide +kernel
private theorem w16ProjectionD8Device14_right_4 : pluckerChunk 98 29 29 10 127 3 14 cML_w16ProjectionD8Device14_right rIL_w16ProjectionD8Device14_right 220 26 26 900607 23278942 = (908013, 23896541) := by decide +kernel
private theorem w16ProjectionD8Device14_right_5 : pluckerChunk 98 29 29 10 127 3 14 cML_w16ProjectionD8Device14_right rIL_w16ProjectionD8Device14_right 220 26 0 908013 23896541 = (908013, 23896541) := by decide +kernel
private theorem w16ProjectionD8Device14_right : pluckerUGFast 98 29 29 10 127 3 = (908013, 23896541) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device14_right root_w16ProjectionD8Device14_right cm_w16ProjectionD8Device14_right rl_w16ProjectionD8Device14_right
  rw [show 29 + 127 = 26 + 130 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device14_right_0]
  rw [show 130 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device14_right_1]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device14_right_2]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device14_right_3]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device14_right_4]
  exact w16ProjectionD8Device14_right_5
private def cML_w16ProjectionD8Device14_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 143, 154, 165, 175, 184, 192, 199, 205, 210, 214, 217, 219]
private def rIL_w16ProjectionD8Device14_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215]
private theorem cMF_w16ProjectionD8Device14_left : cFastB 29 29 10 127 29 29 = 220 := by decide +kernel
private theorem root_w16ProjectionD8Device14_left : Nat.sqrt 220 = 14 := by decide +kernel
private theorem cm_w16ProjectionD8Device14_left : buildCMid 29 29 10 127 (nmin (98 + 1) 29) 0 = cML_w16ProjectionD8Device14_left := by decide +kernel
private theorem rl_w16ProjectionD8Device14_left : buildRInf 10 220 200 1 = rIL_w16ProjectionD8Device14_left := by decide +kernel
private theorem w16ProjectionD8Device14_left_0 : pluckerChunk 98 29 29 10 127 10 14 cML_w16ProjectionD8Device14_left rIL_w16ProjectionD8Device14_left 220 26 130 0 0 = (131871, 1700300) := by decide +kernel
private theorem w16ProjectionD8Device14_left_1 : pluckerChunk 98 29 29 10 127 10 14 cML_w16ProjectionD8Device14_left rIL_w16ProjectionD8Device14_left 220 26 104 131871 1700300 = (473562, 9734663) := by decide +kernel
private theorem w16ProjectionD8Device14_left_2 : pluckerChunk 98 29 29 10 127 10 14 cML_w16ProjectionD8Device14_left rIL_w16ProjectionD8Device14_left 220 26 78 473562 9734663 = (671942, 19365063) := by decide +kernel
private theorem w16ProjectionD8Device14_left_3 : pluckerChunk 98 29 29 10 127 10 14 cML_w16ProjectionD8Device14_left rIL_w16ProjectionD8Device14_left 220 26 52 671942 19365063 = (725663, 23211771) := by decide +kernel
private theorem w16ProjectionD8Device14_left_4 : pluckerChunk 98 29 29 10 127 10 14 cML_w16ProjectionD8Device14_left rIL_w16ProjectionD8Device14_left 220 26 26 725663 23211771 = (725697, 23215012) := by decide +kernel
private theorem w16ProjectionD8Device14_left_5 : pluckerChunk 98 29 29 10 127 10 14 cML_w16ProjectionD8Device14_left rIL_w16ProjectionD8Device14_left 220 26 0 725697 23215012 = (725697, 23215012) := by decide +kernel
private theorem w16ProjectionD8Device14_left : pluckerUGFast 98 29 29 10 127 10 = (725697, 23215012) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device14_left root_w16ProjectionD8Device14_left cm_w16ProjectionD8Device14_left rl_w16ProjectionD8Device14_left
  rw [show 29 + 127 = 26 + 130 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device14_left_0]
  rw [show 130 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device14_left_1]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device14_left_2]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device14_left_3]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device14_left_4]
  exact w16ProjectionD8Device14_left_5
theorem w16ProjectionD8Device14_ok : proved 2601 2750 w16ProjectionD8Device14 := by
  change skewCheck 2601 2750 8500000 10 ⟨72,98,29,29,10,3,98⟩ = true
  exact skewCheck_of_vals w16ProjectionD8Device14_count w16ProjectionD8Device14_rank w16ProjectionD8Device14_left w16ProjectionD8Device14_right (by decide +kernel)


end Koala7039.Projection

end BundlePiece1

section BundlePiece2

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

def w16ProjectionD8Device15 : Device := ⟨⟨66,90,26,26,10,4,136⟩, 8500000, 10⟩
private theorem w16ProjectionD8Device15_count : triStatsFast 90 26 26 10 = (14586, 748000, 239030) := by decide +kernel
private theorem w16ProjectionD8Device15_rank_0 : triRankChunk 66 26 26 10 70 21 0 = 207250 := by decide +kernel
private theorem w16ProjectionD8Device15_rank_1 : triRankChunk 66 26 26 10 21 0 207250 = 286021 := by decide +kernel
private theorem w16ProjectionD8Device15_rank : triRankFastB 66 90 26 26 10 = 286021 := by
  apply triRankFastB_of_chunk
  rw [show 90 + 1 = 70 + 21 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD8Device15_rank_0]
  exact w16ProjectionD8Device15_rank_1
private def cML_w16ProjectionD8Device15_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 142, 151, 159, 166, 172, 177, 181, 184, 186]
private def rIL_w16ProjectionD8Device15_right : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180]
private theorem cMF_w16ProjectionD8Device15_right : cFastB 26 26 10 116 26 26 = 187 := by decide +kernel
private theorem root_w16ProjectionD8Device15_right : Nat.sqrt 187 = 13 := by decide +kernel
private theorem cm_w16ProjectionD8Device15_right : buildCMid 26 26 10 116 (nmin (90 + 1) 26) 0 = cML_w16ProjectionD8Device15_right := by decide +kernel
private theorem rl_w16ProjectionD8Device15_right : buildRInf 4 187 200 1 = rIL_w16ProjectionD8Device15_right := by decide +kernel
private theorem w16ProjectionD8Device15_right_0 : pluckerChunk 90 26 26 10 116 4 13 cML_w16ProjectionD8Device15_right rIL_w16ProjectionD8Device15_right 187 26 116 0 0 = (128439, 885540) := by decide +kernel
private theorem w16ProjectionD8Device15_right_1 : pluckerChunk 90 26 26 10 116 4 13 cML_w16ProjectionD8Device15_right rIL_w16ProjectionD8Device15_right 187 26 90 128439 885540 = (416412, 6074776) := by decide +kernel
private theorem w16ProjectionD8Device15_right_2 : pluckerChunk 90 26 26 10 116 4 13 cML_w16ProjectionD8Device15_right rIL_w16ProjectionD8Device15_right 187 26 64 416412 6074776 = (579835, 13071623) := by decide +kernel
private theorem w16ProjectionD8Device15_right_3 : pluckerChunk 90 26 26 10 116 4 13 cML_w16ProjectionD8Device15_right rIL_w16ProjectionD8Device15_right 187 26 38 579835 13071623 = (622042, 15830470) := by decide +kernel
private theorem w16ProjectionD8Device15_right_4 : pluckerChunk 90 26 26 10 116 4 13 cML_w16ProjectionD8Device15_right rIL_w16ProjectionD8Device15_right 187 26 12 622042 15830470 = (622077, 15833527) := by decide +kernel
private theorem w16ProjectionD8Device15_right_5 : pluckerChunk 90 26 26 10 116 4 13 cML_w16ProjectionD8Device15_right rIL_w16ProjectionD8Device15_right 187 12 0 622077 15833527 = (622077, 15833527) := by decide +kernel
private theorem w16ProjectionD8Device15_right : pluckerUGFast 90 26 26 10 116 4 = (622077, 15833527) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device15_right root_w16ProjectionD8Device15_right cm_w16ProjectionD8Device15_right rl_w16ProjectionD8Device15_right
  rw [show 26 + 116 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device15_right_0]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device15_right_1]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device15_right_2]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device15_right_3]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device15_right_4]
  exact w16ProjectionD8Device15_right_5
private def cML_w16ProjectionD8Device15_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 142, 151, 159, 166, 172, 177, 181, 184, 186]
private def rIL_w16ProjectionD8Device15_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177]
private theorem cMF_w16ProjectionD8Device15_left : cFastB 26 26 10 116 26 26 = 187 := by decide +kernel
private theorem root_w16ProjectionD8Device15_left : Nat.sqrt 187 = 13 := by decide +kernel
private theorem cm_w16ProjectionD8Device15_left : buildCMid 26 26 10 116 (nmin (90 + 1) 26) 0 = cML_w16ProjectionD8Device15_left := by decide +kernel
private theorem rl_w16ProjectionD8Device15_left : buildRInf 10 187 200 1 = rIL_w16ProjectionD8Device15_left := by decide +kernel
private theorem w16ProjectionD8Device15_left_0 : pluckerChunk 90 26 26 10 116 10 13 cML_w16ProjectionD8Device15_left rIL_w16ProjectionD8Device15_left 187 26 116 0 0 = (118143, 1523796) := by decide +kernel
private theorem w16ProjectionD8Device15_left_1 : pluckerChunk 90 26 26 10 116 10 13 cML_w16ProjectionD8Device15_left rIL_w16ProjectionD8Device15_left 187 26 90 118143 1523796 = (369351, 7911401) := by decide +kernel
private theorem w16ProjectionD8Device15_left_2 : pluckerChunk 90 26 26 10 116 10 13 cML_w16ProjectionD8Device15_left rIL_w16ProjectionD8Device15_left 187 26 64 369351 7911401 = (494190, 14214932) := by decide +kernel
private theorem w16ProjectionD8Device15_left_3 : pluckerChunk 90 26 26 10 116 10 13 cML_w16ProjectionD8Device15_left rIL_w16ProjectionD8Device15_left 187 26 38 494190 14214932 = (510626, 15390362) := by decide +kernel
private theorem w16ProjectionD8Device15_left_4 : pluckerChunk 90 26 26 10 116 10 13 cML_w16ProjectionD8Device15_left rIL_w16ProjectionD8Device15_left 187 26 12 510626 15390362 = (510626, 15390362) := by decide +kernel
private theorem w16ProjectionD8Device15_left_5 : pluckerChunk 90 26 26 10 116 10 13 cML_w16ProjectionD8Device15_left rIL_w16ProjectionD8Device15_left 187 12 0 510626 15390362 = (510626, 15390362) := by decide +kernel
private theorem w16ProjectionD8Device15_left : pluckerUGFast 90 26 26 10 116 10 = (510626, 15390362) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device15_left root_w16ProjectionD8Device15_left cm_w16ProjectionD8Device15_left rl_w16ProjectionD8Device15_left
  rw [show 26 + 116 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device15_left_0]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device15_left_1]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device15_left_2]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device15_left_3]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device15_left_4]
  exact w16ProjectionD8Device15_left_5
theorem w16ProjectionD8Device15_ok : proved 2601 2750 w16ProjectionD8Device15 := by
  change skewCheck 2601 2750 8500000 10 ⟨66,90,26,26,10,4,136⟩ = true
  exact skewCheck_of_vals w16ProjectionD8Device15_count w16ProjectionD8Device15_rank w16ProjectionD8Device15_left w16ProjectionD8Device15_right (by decide +kernel)

def w16ProjectionD8Device16 : Device := ⟨⟨66,90,26,26,10,3,112⟩, 8500000, 10⟩
private theorem w16ProjectionD8Device16_count : triStatsFast 90 26 26 10 = (14586, 748000, 239030) := by decide +kernel
private theorem w16ProjectionD8Device16_rank_0 : triRankChunk 66 26 26 10 70 21 0 = 207250 := by decide +kernel
private theorem w16ProjectionD8Device16_rank_1 : triRankChunk 66 26 26 10 21 0 207250 = 286021 := by decide +kernel
private theorem w16ProjectionD8Device16_rank : triRankFastB 66 90 26 26 10 = 286021 := by
  apply triRankFastB_of_chunk
  rw [show 90 + 1 = 70 + 21 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD8Device16_rank_0]
  exact w16ProjectionD8Device16_rank_1
private def cML_w16ProjectionD8Device16_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 142, 151, 159, 166, 172, 177, 181, 184, 186]
private def rIL_w16ProjectionD8Device16_right : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178]
private theorem cMF_w16ProjectionD8Device16_right : cFastB 26 26 10 116 26 26 = 187 := by decide +kernel
private theorem root_w16ProjectionD8Device16_right : Nat.sqrt 187 = 13 := by decide +kernel
private theorem cm_w16ProjectionD8Device16_right : buildCMid 26 26 10 116 (nmin (90 + 1) 26) 0 = cML_w16ProjectionD8Device16_right := by decide +kernel
private theorem rl_w16ProjectionD8Device16_right : buildRInf 3 187 200 1 = rIL_w16ProjectionD8Device16_right := by decide +kernel
private theorem w16ProjectionD8Device16_right_0 : pluckerChunk 90 26 26 10 116 3 13 cML_w16ProjectionD8Device16_right rIL_w16ProjectionD8Device16_right 187 26 116 0 0 = (130157, 767009) := by decide +kernel
private theorem w16ProjectionD8Device16_right_1 : pluckerChunk 90 26 26 10 116 3 13 cML_w16ProjectionD8Device16_right rIL_w16ProjectionD8Device16_right 187 26 90 130157 767009 = (425740, 5646131) := by decide +kernel
private theorem w16ProjectionD8Device16_right_2 : pluckerChunk 90 26 26 10 116 3 13 cML_w16ProjectionD8Device16_right rIL_w16ProjectionD8Device16_right 187 26 64 425740 5646131 = (597795, 12711722) := by decide +kernel
private theorem w16ProjectionD8Device16_right_3 : pluckerChunk 90 26 26 10 116 3 13 cML_w16ProjectionD8Device16_right rIL_w16ProjectionD8Device16_right 187 26 38 597795 12711722 = (647293, 15878057) := by decide +kernel
private theorem w16ProjectionD8Device16_right_4 : pluckerChunk 90 26 26 10 116 3 13 cML_w16ProjectionD8Device16_right rIL_w16ProjectionD8Device16_right 187 26 12 647293 15878057 = (647519, 15897241) := by decide +kernel
private theorem w16ProjectionD8Device16_right_5 : pluckerChunk 90 26 26 10 116 3 13 cML_w16ProjectionD8Device16_right rIL_w16ProjectionD8Device16_right 187 12 0 647519 15897241 = (647519, 15897241) := by decide +kernel
private theorem w16ProjectionD8Device16_right : pluckerUGFast 90 26 26 10 116 3 = (647519, 15897241) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device16_right root_w16ProjectionD8Device16_right cm_w16ProjectionD8Device16_right rl_w16ProjectionD8Device16_right
  rw [show 26 + 116 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device16_right_0]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device16_right_1]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device16_right_2]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device16_right_3]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device16_right_4]
  exact w16ProjectionD8Device16_right_5
private def cML_w16ProjectionD8Device16_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 142, 151, 159, 166, 172, 177, 181, 184, 186]
private def rIL_w16ProjectionD8Device16_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177]
private theorem cMF_w16ProjectionD8Device16_left : cFastB 26 26 10 116 26 26 = 187 := by decide +kernel
private theorem root_w16ProjectionD8Device16_left : Nat.sqrt 187 = 13 := by decide +kernel
private theorem cm_w16ProjectionD8Device16_left : buildCMid 26 26 10 116 (nmin (90 + 1) 26) 0 = cML_w16ProjectionD8Device16_left := by decide +kernel
private theorem rl_w16ProjectionD8Device16_left : buildRInf 10 187 200 1 = rIL_w16ProjectionD8Device16_left := by decide +kernel
private theorem w16ProjectionD8Device16_left_0 : pluckerChunk 90 26 26 10 116 10 13 cML_w16ProjectionD8Device16_left rIL_w16ProjectionD8Device16_left 187 26 116 0 0 = (118143, 1523796) := by decide +kernel
private theorem w16ProjectionD8Device16_left_1 : pluckerChunk 90 26 26 10 116 10 13 cML_w16ProjectionD8Device16_left rIL_w16ProjectionD8Device16_left 187 26 90 118143 1523796 = (369351, 7911401) := by decide +kernel
private theorem w16ProjectionD8Device16_left_2 : pluckerChunk 90 26 26 10 116 10 13 cML_w16ProjectionD8Device16_left rIL_w16ProjectionD8Device16_left 187 26 64 369351 7911401 = (494190, 14214932) := by decide +kernel
private theorem w16ProjectionD8Device16_left_3 : pluckerChunk 90 26 26 10 116 10 13 cML_w16ProjectionD8Device16_left rIL_w16ProjectionD8Device16_left 187 26 38 494190 14214932 = (510626, 15390362) := by decide +kernel
private theorem w16ProjectionD8Device16_left_4 : pluckerChunk 90 26 26 10 116 10 13 cML_w16ProjectionD8Device16_left rIL_w16ProjectionD8Device16_left 187 26 12 510626 15390362 = (510626, 15390362) := by decide +kernel
private theorem w16ProjectionD8Device16_left_5 : pluckerChunk 90 26 26 10 116 10 13 cML_w16ProjectionD8Device16_left rIL_w16ProjectionD8Device16_left 187 12 0 510626 15390362 = (510626, 15390362) := by decide +kernel
private theorem w16ProjectionD8Device16_left : pluckerUGFast 90 26 26 10 116 10 = (510626, 15390362) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device16_left root_w16ProjectionD8Device16_left cm_w16ProjectionD8Device16_left rl_w16ProjectionD8Device16_left
  rw [show 26 + 116 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device16_left_0]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device16_left_1]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device16_left_2]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device16_left_3]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device16_left_4]
  exact w16ProjectionD8Device16_left_5
theorem w16ProjectionD8Device16_ok : proved 2601 2750 w16ProjectionD8Device16 := by
  change skewCheck 2601 2750 8500000 10 ⟨66,90,26,26,10,3,112⟩ = true
  exact skewCheck_of_vals w16ProjectionD8Device16_count w16ProjectionD8Device16_rank w16ProjectionD8Device16_left w16ProjectionD8Device16_right (by decide +kernel)

def w16ProjectionD8Device17 : Device := ⟨⟨64,88,25,25,9,3,122⟩, 8500000, 9⟩
private theorem w16ProjectionD8Device17_count : triStatsFast 88 25 25 9 = (13005, 650760, 202980) := by decide +kernel
private theorem w16ProjectionD8Device17_rank_0 : triRankChunk 64 25 25 9 70 19 0 = 186445 := by decide +kernel
private theorem w16ProjectionD8Device17_rank_1 : triRankChunk 64 25 25 9 19 0 186445 = 245505 := by decide +kernel
private theorem w16ProjectionD8Device17_rank : triRankFastB 64 88 25 25 9 = 245505 := by
  apply triRankFastB_of_chunk
  rw [show 88 + 1 = 70 + 19 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD8Device17_rank_0]
  exact w16ProjectionD8Device17_rank_1
private def cML_w16ProjectionD8Device17_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 125, 134, 142, 149, 155, 160, 164, 167, 169]
private def rIL_w16ProjectionD8Device17_right : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164]
private theorem cMF_w16ProjectionD8Device17_right : cFastB 25 25 9 113 25 25 = 170 := by decide +kernel
private theorem root_w16ProjectionD8Device17_right : Nat.sqrt 170 = 13 := by decide +kernel
private theorem cm_w16ProjectionD8Device17_right : buildCMid 25 25 9 113 (nmin (88 + 1) 25) 0 = cML_w16ProjectionD8Device17_right := by decide +kernel
private theorem rl_w16ProjectionD8Device17_right : buildRInf 3 170 200 1 = rIL_w16ProjectionD8Device17_right := by decide +kernel
private theorem w16ProjectionD8Device17_right_0 : pluckerChunk 88 25 25 9 113 3 13 cML_w16ProjectionD8Device17_right rIL_w16ProjectionD8Device17_right 170 26 112 0 0 = (125118, 745268) := by decide +kernel
private theorem w16ProjectionD8Device17_right_1 : pluckerChunk 88 25 25 9 113 3 13 cML_w16ProjectionD8Device17_right rIL_w16ProjectionD8Device17_right 170 26 86 125118 745268 = (382421, 5251610) := by decide +kernel
private theorem w16ProjectionD8Device17_right_2 : pluckerChunk 88 25 25 9 113 3 13 cML_w16ProjectionD8Device17_right rIL_w16ProjectionD8Device17_right 170 26 60 382421 5251610 = (526617, 11339809) := by decide +kernel
private theorem w16ProjectionD8Device17_right_3 : pluckerChunk 88 25 25 9 113 3 13 cML_w16ProjectionD8Device17_right rIL_w16ProjectionD8Device17_right 170 26 34 526617 11339809 = (561658, 13599759) := by decide +kernel
private theorem w16ProjectionD8Device17_right_4 : pluckerChunk 88 25 25 9 113 3 13 cML_w16ProjectionD8Device17_right rIL_w16ProjectionD8Device17_right 170 26 8 561658 13599759 = (561664, 13600280) := by decide +kernel
private theorem w16ProjectionD8Device17_right_5 : pluckerChunk 88 25 25 9 113 3 13 cML_w16ProjectionD8Device17_right rIL_w16ProjectionD8Device17_right 170 8 0 561664 13600280 = (561664, 13600280) := by decide +kernel
private theorem w16ProjectionD8Device17_right : pluckerUGFast 88 25 25 9 113 3 = (561664, 13600280) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device17_right root_w16ProjectionD8Device17_right cm_w16ProjectionD8Device17_right rl_w16ProjectionD8Device17_right
  rw [show 25 + 113 = 26 + 112 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device17_right_0]
  rw [show 112 = 26 + 86 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device17_right_1]
  rw [show 86 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device17_right_2]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device17_right_3]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device17_right_4]
  exact w16ProjectionD8Device17_right_5
private def cML_w16ProjectionD8Device17_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 125, 134, 142, 149, 155, 160, 164, 167, 169]
private def rIL_w16ProjectionD8Device17_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154]
private theorem cMF_w16ProjectionD8Device17_left : cFastB 25 25 9 113 25 25 = 170 := by decide +kernel
private theorem root_w16ProjectionD8Device17_left : Nat.sqrt 170 = 13 := by decide +kernel
private theorem cm_w16ProjectionD8Device17_left : buildCMid 25 25 9 113 (nmin (88 + 1) 25) 0 = cML_w16ProjectionD8Device17_left := by decide +kernel
private theorem rl_w16ProjectionD8Device17_left : buildRInf 9 170 200 1 = rIL_w16ProjectionD8Device17_left := by decide +kernel
private theorem w16ProjectionD8Device17_left_0 : pluckerChunk 88 25 25 9 113 9 13 cML_w16ProjectionD8Device17_left rIL_w16ProjectionD8Device17_left 170 26 112 0 0 = (114945, 1374935) := by decide +kernel
private theorem w16ProjectionD8Device17_left_1 : pluckerChunk 88 25 25 9 113 9 13 cML_w16ProjectionD8Device17_left rIL_w16ProjectionD8Device17_left 170 26 86 114945 1374935 = (336902, 7000387) := by decide +kernel
private theorem w16ProjectionD8Device17_left_2 : pluckerChunk 88 25 25 9 113 9 13 cML_w16ProjectionD8Device17_left rIL_w16ProjectionD8Device17_left 170 26 60 336902 7000387 = (443970, 12388302) := by decide +kernel
private theorem w16ProjectionD8Device17_left_3 : pluckerChunk 88 25 25 9 113 9 13 cML_w16ProjectionD8Device17_left rIL_w16ProjectionD8Device17_left 170 26 34 443970 12388302 = (455867, 13233994) := by decide +kernel
private theorem w16ProjectionD8Device17_left_4 : pluckerChunk 88 25 25 9 113 9 13 cML_w16ProjectionD8Device17_left rIL_w16ProjectionD8Device17_left 170 26 8 455867 13233994 = (455867, 13233994) := by decide +kernel
private theorem w16ProjectionD8Device17_left_5 : pluckerChunk 88 25 25 9 113 9 13 cML_w16ProjectionD8Device17_left rIL_w16ProjectionD8Device17_left 170 8 0 455867 13233994 = (455867, 13233994) := by decide +kernel
private theorem w16ProjectionD8Device17_left : pluckerUGFast 88 25 25 9 113 9 = (455867, 13233994) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device17_left root_w16ProjectionD8Device17_left cm_w16ProjectionD8Device17_left rl_w16ProjectionD8Device17_left
  rw [show 25 + 113 = 26 + 112 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device17_left_0]
  rw [show 112 = 26 + 86 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device17_left_1]
  rw [show 86 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device17_left_2]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device17_left_3]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device17_left_4]
  exact w16ProjectionD8Device17_left_5
theorem w16ProjectionD8Device17_ok : proved 2601 2750 w16ProjectionD8Device17 := by
  change skewCheck 2601 2750 8500000 9 ⟨64,88,25,25,9,3,122⟩ = true
  exact skewCheck_of_vals w16ProjectionD8Device17_count w16ProjectionD8Device17_rank w16ProjectionD8Device17_left w16ProjectionD8Device17_right (by decide +kernel)

def w16ProjectionD8Device18 : Device := ⟨⟨64,88,25,25,9,2,100⟩, 8500000, 9⟩
private theorem w16ProjectionD8Device18_count : triStatsFast 88 25 25 9 = (13005, 650760, 202980) := by decide +kernel
private theorem w16ProjectionD8Device18_rank_0 : triRankChunk 64 25 25 9 70 19 0 = 186445 := by decide +kernel
private theorem w16ProjectionD8Device18_rank_1 : triRankChunk 64 25 25 9 19 0 186445 = 245505 := by decide +kernel
private theorem w16ProjectionD8Device18_rank : triRankFastB 64 88 25 25 9 = 245505 := by
  apply triRankFastB_of_chunk
  rw [show 88 + 1 = 70 + 19 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD8Device18_rank_0]
  exact w16ProjectionD8Device18_rank_1
private def cML_w16ProjectionD8Device18_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 125, 134, 142, 149, 155, 160, 164, 167, 169]
private def rIL_w16ProjectionD8Device18_right : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160]
private theorem cMF_w16ProjectionD8Device18_right : cFastB 25 25 9 113 25 25 = 170 := by decide +kernel
private theorem root_w16ProjectionD8Device18_right : Nat.sqrt 170 = 13 := by decide +kernel
private theorem cm_w16ProjectionD8Device18_right : buildCMid 25 25 9 113 (nmin (88 + 1) 25) 0 = cML_w16ProjectionD8Device18_right := by decide +kernel
private theorem rl_w16ProjectionD8Device18_right : buildRInf 2 170 200 1 = rIL_w16ProjectionD8Device18_right := by decide +kernel
private theorem w16ProjectionD8Device18_right_0 : pluckerChunk 88 25 25 9 113 2 13 cML_w16ProjectionD8Device18_right rIL_w16ProjectionD8Device18_right 170 26 112 0 0 = (126830, 627274) := by decide +kernel
private theorem w16ProjectionD8Device18_right_1 : pluckerChunk 88 25 25 9 113 2 13 cML_w16ProjectionD8Device18_right rIL_w16ProjectionD8Device18_right 170 26 86 126830 627274 = (391730, 4827979) := by decide +kernel
private theorem w16ProjectionD8Device18_right_2 : pluckerChunk 88 25 25 9 113 2 13 cML_w16ProjectionD8Device18_right rIL_w16ProjectionD8Device18_right 170 26 60 391730 4827979 = (544584, 10988354) := by decide +kernel
private theorem w16ProjectionD8Device18_right_3 : pluckerChunk 88 25 25 9 113 2 13 cML_w16ProjectionD8Device18_right rIL_w16ProjectionD8Device18_right 170 26 34 544584 10988354 = (586699, 13641241) := by decide +kernel
private theorem w16ProjectionD8Device18_right_4 : pluckerChunk 88 25 25 9 113 2 13 cML_w16ProjectionD8Device18_right rIL_w16ProjectionD8Device18_right 170 26 8 586699 13641241 = (586810, 13650562) := by decide +kernel
private theorem w16ProjectionD8Device18_right_5 : pluckerChunk 88 25 25 9 113 2 13 cML_w16ProjectionD8Device18_right rIL_w16ProjectionD8Device18_right 170 8 0 586810 13650562 = (586810, 13650562) := by decide +kernel
private theorem w16ProjectionD8Device18_right : pluckerUGFast 88 25 25 9 113 2 = (586810, 13650562) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device18_right root_w16ProjectionD8Device18_right cm_w16ProjectionD8Device18_right rl_w16ProjectionD8Device18_right
  rw [show 25 + 113 = 26 + 112 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device18_right_0]
  rw [show 112 = 26 + 86 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device18_right_1]
  rw [show 86 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device18_right_2]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device18_right_3]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device18_right_4]
  exact w16ProjectionD8Device18_right_5
private def cML_w16ProjectionD8Device18_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 125, 134, 142, 149, 155, 160, 164, 167, 169]
private def rIL_w16ProjectionD8Device18_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154]
private theorem cMF_w16ProjectionD8Device18_left : cFastB 25 25 9 113 25 25 = 170 := by decide +kernel
private theorem root_w16ProjectionD8Device18_left : Nat.sqrt 170 = 13 := by decide +kernel
private theorem cm_w16ProjectionD8Device18_left : buildCMid 25 25 9 113 (nmin (88 + 1) 25) 0 = cML_w16ProjectionD8Device18_left := by decide +kernel
private theorem rl_w16ProjectionD8Device18_left : buildRInf 9 170 200 1 = rIL_w16ProjectionD8Device18_left := by decide +kernel
private theorem w16ProjectionD8Device18_left_0 : pluckerChunk 88 25 25 9 113 9 13 cML_w16ProjectionD8Device18_left rIL_w16ProjectionD8Device18_left 170 26 112 0 0 = (114945, 1374935) := by decide +kernel
private theorem w16ProjectionD8Device18_left_1 : pluckerChunk 88 25 25 9 113 9 13 cML_w16ProjectionD8Device18_left rIL_w16ProjectionD8Device18_left 170 26 86 114945 1374935 = (336902, 7000387) := by decide +kernel
private theorem w16ProjectionD8Device18_left_2 : pluckerChunk 88 25 25 9 113 9 13 cML_w16ProjectionD8Device18_left rIL_w16ProjectionD8Device18_left 170 26 60 336902 7000387 = (443970, 12388302) := by decide +kernel
private theorem w16ProjectionD8Device18_left_3 : pluckerChunk 88 25 25 9 113 9 13 cML_w16ProjectionD8Device18_left rIL_w16ProjectionD8Device18_left 170 26 34 443970 12388302 = (455867, 13233994) := by decide +kernel
private theorem w16ProjectionD8Device18_left_4 : pluckerChunk 88 25 25 9 113 9 13 cML_w16ProjectionD8Device18_left rIL_w16ProjectionD8Device18_left 170 26 8 455867 13233994 = (455867, 13233994) := by decide +kernel
private theorem w16ProjectionD8Device18_left_5 : pluckerChunk 88 25 25 9 113 9 13 cML_w16ProjectionD8Device18_left rIL_w16ProjectionD8Device18_left 170 8 0 455867 13233994 = (455867, 13233994) := by decide +kernel
private theorem w16ProjectionD8Device18_left : pluckerUGFast 88 25 25 9 113 9 = (455867, 13233994) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device18_left root_w16ProjectionD8Device18_left cm_w16ProjectionD8Device18_left rl_w16ProjectionD8Device18_left
  rw [show 25 + 113 = 26 + 112 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device18_left_0]
  rw [show 112 = 26 + 86 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device18_left_1]
  rw [show 86 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device18_left_2]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device18_left_3]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device18_left_4]
  exact w16ProjectionD8Device18_left_5
theorem w16ProjectionD8Device18_ok : proved 2601 2750 w16ProjectionD8Device18 := by
  change skewCheck 2601 2750 8500000 9 ⟨64,88,25,25,9,2,100⟩ = true
  exact skewCheck_of_vals w16ProjectionD8Device18_count w16ProjectionD8Device18_rank w16ProjectionD8Device18_left w16ProjectionD8Device18_right (by decide +kernel)

def w16ProjectionD8Device19 : Device := ⟨⟨64,88,25,25,9,1,83⟩, 8500000, 9⟩
private theorem w16ProjectionD8Device19_count : triStatsFast 88 25 25 9 = (13005, 650760, 202980) := by decide +kernel
private theorem w16ProjectionD8Device19_rank_0 : triRankChunk 64 25 25 9 70 19 0 = 186445 := by decide +kernel
private theorem w16ProjectionD8Device19_rank_1 : triRankChunk 64 25 25 9 19 0 186445 = 245505 := by decide +kernel
private theorem w16ProjectionD8Device19_rank : triRankFastB 64 88 25 25 9 = 245505 := by
  apply triRankFastB_of_chunk
  rw [show 88 + 1 = 70 + 19 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD8Device19_rank_0]
  exact w16ProjectionD8Device19_rank_1
private def cML_w16ProjectionD8Device19_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 125, 134, 142, 149, 155, 160, 164, 167, 169]
private def rIL_w16ProjectionD8Device19_right : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166]
private theorem cMF_w16ProjectionD8Device19_right : cFastB 25 25 9 113 25 25 = 170 := by decide +kernel
private theorem root_w16ProjectionD8Device19_right : Nat.sqrt 170 = 13 := by decide +kernel
private theorem cm_w16ProjectionD8Device19_right : buildCMid 25 25 9 113 (nmin (88 + 1) 25) 0 = cML_w16ProjectionD8Device19_right := by decide +kernel
private theorem rl_w16ProjectionD8Device19_right : buildRInf 1 170 200 1 = rIL_w16ProjectionD8Device19_right := by decide +kernel
private theorem w16ProjectionD8Device19_right_0 : pluckerChunk 88 25 25 9 113 1 13 cML_w16ProjectionD8Device19_right rIL_w16ProjectionD8Device19_right 170 26 112 0 0 = (128556, 504804) := by decide +kernel
private theorem w16ProjectionD8Device19_right_1 : pluckerChunk 88 25 25 9 113 1 13 cML_w16ProjectionD8Device19_right rIL_w16ProjectionD8Device19_right 170 26 86 128556 504804 = (401787, 4344862) := by decide +kernel
private theorem w16ProjectionD8Device19_right_2 : pluckerChunk 88 25 25 9 113 1 13 cML_w16ProjectionD8Device19_right rIL_w16ProjectionD8Device19_right 170 26 60 401787 4344862 = (564547, 10547617) := by decide +kernel
private theorem w16ProjectionD8Device19_right_3 : pluckerChunk 88 25 25 9 113 1 13 cML_w16ProjectionD8Device19_right rIL_w16ProjectionD8Device19_right 170 26 34 564547 10547617 = (615227, 13650319) := by decide +kernel
private theorem w16ProjectionD8Device19_right_4 : pluckerChunk 88 25 25 9 113 1 13 cML_w16ProjectionD8Device19_right rIL_w16ProjectionD8Device19_right 170 26 8 615227 13650319 = (615742, 13692228) := by decide +kernel
private theorem w16ProjectionD8Device19_right_5 : pluckerChunk 88 25 25 9 113 1 13 cML_w16ProjectionD8Device19_right rIL_w16ProjectionD8Device19_right 170 8 0 615742 13692228 = (615742, 13692228) := by decide +kernel
private theorem w16ProjectionD8Device19_right : pluckerUGFast 88 25 25 9 113 1 = (615742, 13692228) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device19_right root_w16ProjectionD8Device19_right cm_w16ProjectionD8Device19_right rl_w16ProjectionD8Device19_right
  rw [show 25 + 113 = 26 + 112 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device19_right_0]
  rw [show 112 = 26 + 86 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device19_right_1]
  rw [show 86 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device19_right_2]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device19_right_3]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device19_right_4]
  exact w16ProjectionD8Device19_right_5
private def cML_w16ProjectionD8Device19_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 125, 134, 142, 149, 155, 160, 164, 167, 169]
private def rIL_w16ProjectionD8Device19_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154]
private theorem cMF_w16ProjectionD8Device19_left : cFastB 25 25 9 113 25 25 = 170 := by decide +kernel
private theorem root_w16ProjectionD8Device19_left : Nat.sqrt 170 = 13 := by decide +kernel
private theorem cm_w16ProjectionD8Device19_left : buildCMid 25 25 9 113 (nmin (88 + 1) 25) 0 = cML_w16ProjectionD8Device19_left := by decide +kernel
private theorem rl_w16ProjectionD8Device19_left : buildRInf 9 170 200 1 = rIL_w16ProjectionD8Device19_left := by decide +kernel
private theorem w16ProjectionD8Device19_left_0 : pluckerChunk 88 25 25 9 113 9 13 cML_w16ProjectionD8Device19_left rIL_w16ProjectionD8Device19_left 170 26 112 0 0 = (114945, 1374935) := by decide +kernel
private theorem w16ProjectionD8Device19_left_1 : pluckerChunk 88 25 25 9 113 9 13 cML_w16ProjectionD8Device19_left rIL_w16ProjectionD8Device19_left 170 26 86 114945 1374935 = (336902, 7000387) := by decide +kernel
private theorem w16ProjectionD8Device19_left_2 : pluckerChunk 88 25 25 9 113 9 13 cML_w16ProjectionD8Device19_left rIL_w16ProjectionD8Device19_left 170 26 60 336902 7000387 = (443970, 12388302) := by decide +kernel
private theorem w16ProjectionD8Device19_left_3 : pluckerChunk 88 25 25 9 113 9 13 cML_w16ProjectionD8Device19_left rIL_w16ProjectionD8Device19_left 170 26 34 443970 12388302 = (455867, 13233994) := by decide +kernel
private theorem w16ProjectionD8Device19_left_4 : pluckerChunk 88 25 25 9 113 9 13 cML_w16ProjectionD8Device19_left rIL_w16ProjectionD8Device19_left 170 26 8 455867 13233994 = (455867, 13233994) := by decide +kernel
private theorem w16ProjectionD8Device19_left_5 : pluckerChunk 88 25 25 9 113 9 13 cML_w16ProjectionD8Device19_left rIL_w16ProjectionD8Device19_left 170 8 0 455867 13233994 = (455867, 13233994) := by decide +kernel
private theorem w16ProjectionD8Device19_left : pluckerUGFast 88 25 25 9 113 9 = (455867, 13233994) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device19_left root_w16ProjectionD8Device19_left cm_w16ProjectionD8Device19_left rl_w16ProjectionD8Device19_left
  rw [show 25 + 113 = 26 + 112 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device19_left_0]
  rw [show 112 = 26 + 86 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device19_left_1]
  rw [show 86 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device19_left_2]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device19_left_3]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device19_left_4]
  exact w16ProjectionD8Device19_left_5
theorem w16ProjectionD8Device19_ok : proved 2601 2750 w16ProjectionD8Device19 := by
  change skewCheck 2601 2750 8500000 9 ⟨64,88,25,25,9,1,83⟩ = true
  exact skewCheck_of_vals w16ProjectionD8Device19_count w16ProjectionD8Device19_rank w16ProjectionD8Device19_left w16ProjectionD8Device19_right (by decide +kernel)

def w16ProjectionD8Device20 : Device := ⟨⟨57,78,22,22,8,2,135⟩, 8500000, 8⟩
private theorem w16ProjectionD8Device20_count : triStatsFast 78 22 22 8 = (9180, 406800, 126120) := by decide +kernel
private theorem w16ProjectionD8Device20_rank_0 : triRankChunk 57 22 22 8 70 9 0 = 147330 := by decide +kernel
private theorem w16ProjectionD8Device20_rank_1 : triRankChunk 57 22 22 8 9 0 147330 = 155745 := by decide +kernel
private theorem w16ProjectionD8Device20_rank : triRankFastB 57 78 22 22 8 = 155745 := by
  apply triRankFastB_of_chunk
  rw [show 78 + 1 = 70 + 9 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD8Device20_rank_0]
  exact w16ProjectionD8Device20_rank_1
private def cML_w16ProjectionD8Device20_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 107, 114, 120, 125, 129, 132, 134]
private def rIL_w16ProjectionD8Device20_right : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123]
private theorem cMF_w16ProjectionD8Device20_right : cFastB 22 22 8 100 22 22 = 135 := by decide +kernel
private theorem root_w16ProjectionD8Device20_right : Nat.sqrt 135 = 11 := by decide +kernel
private theorem cm_w16ProjectionD8Device20_right : buildCMid 22 22 8 100 (nmin (78 + 1) 22) 0 = cML_w16ProjectionD8Device20_right := by decide +kernel
private theorem rl_w16ProjectionD8Device20_right : buildRInf 2 135 200 1 = rIL_w16ProjectionD8Device20_right := by decide +kernel
private theorem w16ProjectionD8Device20_right_0 : pluckerChunk 78 22 22 8 100 2 11 cML_w16ProjectionD8Device20_right rIL_w16ProjectionD8Device20_right 135 26 96 0 0 = (104258, 541262) := by decide +kernel
private theorem w16ProjectionD8Device20_right_1 : pluckerChunk 78 22 22 8 100 2 11 cML_w16ProjectionD8Device20_right rIL_w16ProjectionD8Device20_right 135 26 70 104258 541262 = (274846, 3672544) := by decide +kernel
private theorem w16ProjectionD8Device20_right_2 : pluckerChunk 78 22 22 8 100 2 11 cML_w16ProjectionD8Device20_right rIL_w16ProjectionD8Device20_right 135 26 44 274846 3672544 = (354888, 7095047) := by decide +kernel
private theorem w16ProjectionD8Device20_right_3 : pluckerChunk 78 22 22 8 100 2 11 cML_w16ProjectionD8Device20_right rIL_w16ProjectionD8Device20_right 135 26 18 354888 7095047 = (362964, 7602700) := by decide +kernel
private theorem w16ProjectionD8Device20_right_4 : pluckerChunk 78 22 22 8 100 2 11 cML_w16ProjectionD8Device20_right rIL_w16ProjectionD8Device20_right 135 18 0 362964 7602700 = (362964, 7602700) := by decide +kernel
private theorem w16ProjectionD8Device20_right : pluckerUGFast 78 22 22 8 100 2 = (362964, 7602700) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device20_right root_w16ProjectionD8Device20_right cm_w16ProjectionD8Device20_right rl_w16ProjectionD8Device20_right
  rw [show 22 + 100 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device20_right_0]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device20_right_1]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device20_right_2]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device20_right_3]
  exact w16ProjectionD8Device20_right_4
private def cML_w16ProjectionD8Device20_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 107, 114, 120, 125, 129, 132, 134]
private def rIL_w16ProjectionD8Device20_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132]
private theorem cMF_w16ProjectionD8Device20_left : cFastB 22 22 8 100 22 22 = 135 := by decide +kernel
private theorem root_w16ProjectionD8Device20_left : Nat.sqrt 135 = 11 := by decide +kernel
private theorem cm_w16ProjectionD8Device20_left : buildCMid 22 22 8 100 (nmin (78 + 1) 22) 0 = cML_w16ProjectionD8Device20_left := by decide +kernel
private theorem rl_w16ProjectionD8Device20_left : buildRInf 8 135 200 1 = rIL_w16ProjectionD8Device20_left := by decide +kernel
private theorem w16ProjectionD8Device20_left_0 : pluckerChunk 78 22 22 8 100 8 11 cML_w16ProjectionD8Device20_left rIL_w16ProjectionD8Device20_left 135 26 96 0 0 = (94329, 1071935) := by decide +kernel
private theorem w16ProjectionD8Device20_left_1 : pluckerChunk 78 22 22 8 100 8 11 cML_w16ProjectionD8Device20_left rIL_w16ProjectionD8Device20_left 135 26 70 94329 1071935 = (235105, 4825272) := by decide +kernel
private theorem w16ProjectionD8Device20_left_2 : pluckerChunk 78 22 22 8 100 8 11 cML_w16ProjectionD8Device20_left rIL_w16ProjectionD8Device20_left 135 26 44 235105 4825272 = (284878, 7336351) := by decide +kernel
private theorem w16ProjectionD8Device20_left_3 : pluckerChunk 78 22 22 8 100 8 11 cML_w16ProjectionD8Device20_left rIL_w16ProjectionD8Device20_left 135 26 18 284878 7336351 = (285455, 7377372) := by decide +kernel
private theorem w16ProjectionD8Device20_left_4 : pluckerChunk 78 22 22 8 100 8 11 cML_w16ProjectionD8Device20_left rIL_w16ProjectionD8Device20_left 135 18 0 285455 7377372 = (285455, 7377372) := by decide +kernel
private theorem w16ProjectionD8Device20_left : pluckerUGFast 78 22 22 8 100 8 = (285455, 7377372) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device20_left root_w16ProjectionD8Device20_left cm_w16ProjectionD8Device20_left rl_w16ProjectionD8Device20_left
  rw [show 22 + 100 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device20_left_0]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device20_left_1]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device20_left_2]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device20_left_3]
  exact w16ProjectionD8Device20_left_4
theorem w16ProjectionD8Device20_ok : proved 2601 2750 w16ProjectionD8Device20 := by
  change skewCheck 2601 2750 8500000 8 ⟨57,78,22,22,8,2,135⟩ = true
  exact skewCheck_of_vals w16ProjectionD8Device20_count w16ProjectionD8Device20_rank w16ProjectionD8Device20_left w16ProjectionD8Device20_right (by decide +kernel)

def w16ProjectionD8Device21 : Device := ⟨⟨57,78,22,22,8,1,100⟩, 8500000, 8⟩
private theorem w16ProjectionD8Device21_count : triStatsFast 78 22 22 8 = (9180, 406800, 126120) := by decide +kernel
private theorem w16ProjectionD8Device21_rank_0 : triRankChunk 57 22 22 8 70 9 0 = 147330 := by decide +kernel
private theorem w16ProjectionD8Device21_rank_1 : triRankChunk 57 22 22 8 9 0 147330 = 155745 := by decide +kernel
private theorem w16ProjectionD8Device21_rank : triRankFastB 57 78 22 22 8 = 155745 := by
  apply triRankFastB_of_chunk
  rw [show 78 + 1 = 70 + 9 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD8Device21_rank_0]
  exact w16ProjectionD8Device21_rank_1
private def cML_w16ProjectionD8Device21_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 107, 114, 120, 125, 129, 132, 134]
private def rIL_w16ProjectionD8Device21_right : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129]
private theorem cMF_w16ProjectionD8Device21_right : cFastB 22 22 8 100 22 22 = 135 := by decide +kernel
private theorem root_w16ProjectionD8Device21_right : Nat.sqrt 135 = 11 := by decide +kernel
private theorem cm_w16ProjectionD8Device21_right : buildCMid 22 22 8 100 (nmin (78 + 1) 22) 0 = cML_w16ProjectionD8Device21_right := by decide +kernel
private theorem rl_w16ProjectionD8Device21_right : buildRInf 1 135 200 1 = rIL_w16ProjectionD8Device21_right := by decide +kernel
private theorem w16ProjectionD8Device21_right_0 : pluckerChunk 78 22 22 8 100 1 11 cML_w16ProjectionD8Device21_right rIL_w16ProjectionD8Device21_right 135 26 96 0 0 = (105969, 437560) := by decide +kernel
private theorem w16ProjectionD8Device21_right_1 : pluckerChunk 78 22 22 8 100 1 11 cML_w16ProjectionD8Device21_right rIL_w16ProjectionD8Device21_right 135 26 70 105969 437560 = (283565, 3356764) := by decide +kernel
private theorem w16ProjectionD8Device21_right_2 : pluckerChunk 78 22 22 8 100 1 11 cML_w16ProjectionD8Device21_right rIL_w16ProjectionD8Device21_right 135 26 44 283565 3356764 = (371250, 6927409) := by decide +kernel
private theorem w16ProjectionD8Device21_right_3 : pluckerChunk 78 22 22 8 100 1 11 cML_w16ProjectionD8Device21_right rIL_w16ProjectionD8Device21_right 135 26 18 371250 6927409 = (382770, 7631603) := by decide +kernel
private theorem w16ProjectionD8Device21_right_4 : pluckerChunk 78 22 22 8 100 1 11 cML_w16ProjectionD8Device21_right rIL_w16ProjectionD8Device21_right 135 18 0 382770 7631603 = (382770, 7631603) := by decide +kernel
private theorem w16ProjectionD8Device21_right : pluckerUGFast 78 22 22 8 100 1 = (382770, 7631603) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device21_right root_w16ProjectionD8Device21_right cm_w16ProjectionD8Device21_right rl_w16ProjectionD8Device21_right
  rw [show 22 + 100 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device21_right_0]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device21_right_1]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device21_right_2]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device21_right_3]
  exact w16ProjectionD8Device21_right_4
private def cML_w16ProjectionD8Device21_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 107, 114, 120, 125, 129, 132, 134]
private def rIL_w16ProjectionD8Device21_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132]
private theorem cMF_w16ProjectionD8Device21_left : cFastB 22 22 8 100 22 22 = 135 := by decide +kernel
private theorem root_w16ProjectionD8Device21_left : Nat.sqrt 135 = 11 := by decide +kernel
private theorem cm_w16ProjectionD8Device21_left : buildCMid 22 22 8 100 (nmin (78 + 1) 22) 0 = cML_w16ProjectionD8Device21_left := by decide +kernel
private theorem rl_w16ProjectionD8Device21_left : buildRInf 8 135 200 1 = rIL_w16ProjectionD8Device21_left := by decide +kernel
private theorem w16ProjectionD8Device21_left_0 : pluckerChunk 78 22 22 8 100 8 11 cML_w16ProjectionD8Device21_left rIL_w16ProjectionD8Device21_left 135 26 96 0 0 = (94329, 1071935) := by decide +kernel
private theorem w16ProjectionD8Device21_left_1 : pluckerChunk 78 22 22 8 100 8 11 cML_w16ProjectionD8Device21_left rIL_w16ProjectionD8Device21_left 135 26 70 94329 1071935 = (235105, 4825272) := by decide +kernel
private theorem w16ProjectionD8Device21_left_2 : pluckerChunk 78 22 22 8 100 8 11 cML_w16ProjectionD8Device21_left rIL_w16ProjectionD8Device21_left 135 26 44 235105 4825272 = (284878, 7336351) := by decide +kernel
private theorem w16ProjectionD8Device21_left_3 : pluckerChunk 78 22 22 8 100 8 11 cML_w16ProjectionD8Device21_left rIL_w16ProjectionD8Device21_left 135 26 18 284878 7336351 = (285455, 7377372) := by decide +kernel
private theorem w16ProjectionD8Device21_left_4 : pluckerChunk 78 22 22 8 100 8 11 cML_w16ProjectionD8Device21_left rIL_w16ProjectionD8Device21_left 135 18 0 285455 7377372 = (285455, 7377372) := by decide +kernel
private theorem w16ProjectionD8Device21_left : pluckerUGFast 78 22 22 8 100 8 = (285455, 7377372) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device21_left root_w16ProjectionD8Device21_left cm_w16ProjectionD8Device21_left rl_w16ProjectionD8Device21_left
  rw [show 22 + 100 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device21_left_0]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device21_left_1]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device21_left_2]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device21_left_3]
  exact w16ProjectionD8Device21_left_4
theorem w16ProjectionD8Device21_ok : proved 2601 2750 w16ProjectionD8Device21 := by
  change skewCheck 2601 2750 8500000 8 ⟨57,78,22,22,8,1,100⟩ = true
  exact skewCheck_of_vals w16ProjectionD8Device21_count w16ProjectionD8Device21_rank w16ProjectionD8Device21_left w16ProjectionD8Device21_right (by decide +kernel)


end Koala7039.Projection

end BundlePiece2

section BundlePiece3

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

def w16ProjectionD8Device22 : Device := ⟨⟨56,77,22,22,7,2,159⟩, 8500000, 7⟩
private theorem w16ProjectionD8Device22_count : triStatsFast 77 22 22 7 = (8576, 375648, 115332) := by decide +kernel
private theorem w16ProjectionD8Device22_rank_0 : triRankChunk 56 22 22 7 70 8 0 = 135878 := by decide +kernel
private theorem w16ProjectionD8Device22_rank_1 : triRankChunk 56 22 22 7 8 0 135878 = 141968 := by decide +kernel
private theorem w16ProjectionD8Device22_rank : triRankFastB 56 77 22 22 7 = 141968 := by
  apply triRankFastB_of_chunk
  rw [show 77 + 1 = 70 + 8 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD8Device22_rank_0]
  exact w16ProjectionD8Device22_rank_1
private def cML_w16ProjectionD8Device22_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 84, 92, 100, 107, 113, 118, 122, 125, 127]
private def rIL_w16ProjectionD8Device22_right : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123]
private theorem cMF_w16ProjectionD8Device22_right : cFastB 22 22 7 99 22 22 = 128 := by decide +kernel
private theorem root_w16ProjectionD8Device22_right : Nat.sqrt 128 = 11 := by decide +kernel
private theorem cm_w16ProjectionD8Device22_right : buildCMid 22 22 7 99 (nmin (77 + 1) 22) 0 = cML_w16ProjectionD8Device22_right := by decide +kernel
private theorem rl_w16ProjectionD8Device22_right : buildRInf 2 128 200 1 = rIL_w16ProjectionD8Device22_right := by decide +kernel
private theorem w16ProjectionD8Device22_right_0 : pluckerChunk 77 22 22 7 99 2 11 cML_w16ProjectionD8Device22_right rIL_w16ProjectionD8Device22_right 128 26 95 0 0 = (99398, 528666) := by decide +kernel
private theorem w16ProjectionD8Device22_right_1 : pluckerChunk 77 22 22 7 99 2 11 cML_w16ProjectionD8Device22_right rIL_w16ProjectionD8Device22_right 128 26 69 99398 528666 = (256647, 3468545) := by decide +kernel
private theorem w16ProjectionD8Device22_right_2 : pluckerChunk 77 22 22 7 99 2 11 cML_w16ProjectionD8Device22_right rIL_w16ProjectionD8Device22_right 128 26 43 256647 3468545 = (327996, 6538784) := by decide +kernel
private theorem w16ProjectionD8Device22_right_3 : pluckerChunk 77 22 22 7 99 2 11 cML_w16ProjectionD8Device22_right rIL_w16ProjectionD8Device22_right 128 26 17 327996 6538784 = (333972, 6915631) := by decide +kernel
private theorem w16ProjectionD8Device22_right_4 : pluckerChunk 77 22 22 7 99 2 11 cML_w16ProjectionD8Device22_right rIL_w16ProjectionD8Device22_right 128 17 0 333972 6915631 = (333972, 6915631) := by decide +kernel
private theorem w16ProjectionD8Device22_right : pluckerUGFast 77 22 22 7 99 2 = (333972, 6915631) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device22_right root_w16ProjectionD8Device22_right cm_w16ProjectionD8Device22_right rl_w16ProjectionD8Device22_right
  rw [show 22 + 99 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device22_right_0]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device22_right_1]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device22_right_2]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device22_right_3]
  exact w16ProjectionD8Device22_right_4
private def cML_w16ProjectionD8Device22_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 84, 92, 100, 107, 113, 118, 122, 125, 127]
private def rIL_w16ProjectionD8Device22_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126]
private theorem cMF_w16ProjectionD8Device22_left : cFastB 22 22 7 99 22 22 = 128 := by decide +kernel
private theorem root_w16ProjectionD8Device22_left : Nat.sqrt 128 = 11 := by decide +kernel
private theorem cm_w16ProjectionD8Device22_left : buildCMid 22 22 7 99 (nmin (77 + 1) 22) 0 = cML_w16ProjectionD8Device22_left := by decide +kernel
private theorem rl_w16ProjectionD8Device22_left : buildRInf 7 128 200 1 = rIL_w16ProjectionD8Device22_left := by decide +kernel
private theorem w16ProjectionD8Device22_left_0 : pluckerChunk 77 22 22 7 99 7 11 cML_w16ProjectionD8Device22_left rIL_w16ProjectionD8Device22_left 128 26 95 0 0 = (91366, 956354) := by decide +kernel
private theorem w16ProjectionD8Device22_left_1 : pluckerChunk 77 22 22 7 99 7 11 cML_w16ProjectionD8Device22_left rIL_w16ProjectionD8Device22_left 128 26 69 91366 956354 = (224404, 4389225) := by decide +kernel
private theorem w16ProjectionD8Device22_left_2 : pluckerChunk 77 22 22 7 99 7 11 cML_w16ProjectionD8Device22_left rIL_w16ProjectionD8Device22_left 128 26 43 224404 4389225 = (271174, 6708517) := by decide +kernel
private theorem w16ProjectionD8Device22_left_3 : pluckerChunk 77 22 22 7 99 7 11 cML_w16ProjectionD8Device22_left rIL_w16ProjectionD8Device22_left 128 26 17 271174 6708517 = (271695, 6745155) := by decide +kernel
private theorem w16ProjectionD8Device22_left_4 : pluckerChunk 77 22 22 7 99 7 11 cML_w16ProjectionD8Device22_left rIL_w16ProjectionD8Device22_left 128 17 0 271695 6745155 = (271695, 6745155) := by decide +kernel
private theorem w16ProjectionD8Device22_left : pluckerUGFast 77 22 22 7 99 7 = (271695, 6745155) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device22_left root_w16ProjectionD8Device22_left cm_w16ProjectionD8Device22_left rl_w16ProjectionD8Device22_left
  rw [show 22 + 99 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device22_left_0]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device22_left_1]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device22_left_2]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device22_left_3]
  exact w16ProjectionD8Device22_left_4
theorem w16ProjectionD8Device22_ok : proved 2601 2750 w16ProjectionD8Device22 := by
  change skewCheck 2601 2750 8500000 7 ⟨56,77,22,22,7,2,159⟩ = true
  exact skewCheck_of_vals w16ProjectionD8Device22_count w16ProjectionD8Device22_rank w16ProjectionD8Device22_left w16ProjectionD8Device22_right (by decide +kernel)

def w16ProjectionD8Device23 : Device := ⟨⟨54,74,21,21,8,2,164⟩, 8500000, 8⟩
private theorem w16ProjectionD8Device23_count : triStatsFast 74 21 21 8 = (8127, 341922, 107214) := by decide +kernel
private theorem w16ProjectionD8Device23_rank_0 : triRankChunk 54 21 21 8 70 5 0 = 128526 := by decide +kernel
private theorem w16ProjectionD8Device23_rank_1 : triRankChunk 54 21 21 8 5 0 128526 = 130311 := by decide +kernel
private theorem w16ProjectionD8Device23_rank : triRankFastB 54 74 21 21 8 = 130311 := by
  apply triRankFastB_of_chunk
  rw [show 74 + 1 = 70 + 5 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD8Device23_rank_0]
  exact w16ProjectionD8Device23_rank_1
private def cML_w16ProjectionD8Device23_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_w16ProjectionD8Device23_right : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123]
private theorem cMF_w16ProjectionD8Device23_right : cFastB 21 21 8 95 21 21 = 126 := by decide +kernel
private theorem root_w16ProjectionD8Device23_right : Nat.sqrt 126 = 11 := by decide +kernel
private theorem cm_w16ProjectionD8Device23_right : buildCMid 21 21 8 95 (nmin (74 + 1) 21) 0 = cML_w16ProjectionD8Device23_right := by decide +kernel
private theorem rl_w16ProjectionD8Device23_right : buildRInf 2 126 200 1 = rIL_w16ProjectionD8Device23_right := by decide +kernel
private theorem w16ProjectionD8Device23_right_0 : pluckerChunk 74 21 21 8 95 2 11 cML_w16ProjectionD8Device23_right rIL_w16ProjectionD8Device23_right 126 26 90 0 0 = (95786, 507264) := by decide +kernel
private theorem w16ProjectionD8Device23_right_1 : pluckerChunk 74 21 21 8 95 2 11 cML_w16ProjectionD8Device23_right rIL_w16ProjectionD8Device23_right 126 26 64 95786 507264 = (240578, 3274056) := by decide +kernel
private theorem w16ProjectionD8Device23_right_2 : pluckerChunk 74 21 21 8 95 2 11 cML_w16ProjectionD8Device23_right rIL_w16ProjectionD8Device23_right 126 26 38 240578 3274056 = (300688, 5867291) := by decide +kernel
private theorem w16ProjectionD8Device23_right_3 : pluckerChunk 74 21 21 8 95 2 11 cML_w16ProjectionD8Device23_right rIL_w16ProjectionD8Device23_right 126 26 12 300688 5867291 = (303773, 6060593) := by decide +kernel
private theorem w16ProjectionD8Device23_right_4 : pluckerChunk 74 21 21 8 95 2 11 cML_w16ProjectionD8Device23_right rIL_w16ProjectionD8Device23_right 126 12 0 303773 6060593 = (303773, 6060593) := by decide +kernel
private theorem w16ProjectionD8Device23_right : pluckerUGFast 74 21 21 8 95 2 = (303773, 6060593) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device23_right root_w16ProjectionD8Device23_right cm_w16ProjectionD8Device23_right rl_w16ProjectionD8Device23_right
  rw [show 21 + 95 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device23_right_0]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device23_right_1]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device23_right_2]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device23_right_3]
  exact w16ProjectionD8Device23_right_4
private def cML_w16ProjectionD8Device23_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_w16ProjectionD8Device23_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117]
private theorem cMF_w16ProjectionD8Device23_left : cFastB 21 21 8 95 21 21 = 126 := by decide +kernel
private theorem root_w16ProjectionD8Device23_left : Nat.sqrt 126 = 11 := by decide +kernel
private theorem cm_w16ProjectionD8Device23_left : buildCMid 21 21 8 95 (nmin (74 + 1) 21) 0 = cML_w16ProjectionD8Device23_left := by decide +kernel
private theorem rl_w16ProjectionD8Device23_left : buildRInf 8 126 200 1 = rIL_w16ProjectionD8Device23_left := by decide +kernel
private theorem w16ProjectionD8Device23_left_0 : pluckerChunk 74 21 21 8 95 8 11 cML_w16ProjectionD8Device23_left rIL_w16ProjectionD8Device23_left 126 26 90 0 0 = (85930, 992621) := by decide +kernel
private theorem w16ProjectionD8Device23_left_1 : pluckerChunk 74 21 21 8 95 8 11 cML_w16ProjectionD8Device23_left rIL_w16ProjectionD8Device23_left 126 26 64 85930 992621 = (203112, 4195132) := by decide +kernel
private theorem w16ProjectionD8Device23_left_2 : pluckerChunk 74 21 21 8 95 8 11 cML_w16ProjectionD8Device23_left rIL_w16ProjectionD8Device23_left 126 26 38 203112 4195132 = (236409, 5864108) := by decide +kernel
private theorem w16ProjectionD8Device23_left_3 : pluckerChunk 74 21 21 8 95 8 11 cML_w16ProjectionD8Device23_left rIL_w16ProjectionD8Device23_left 126 26 12 236409 5864108 = (236418, 5864761) := by decide +kernel
private theorem w16ProjectionD8Device23_left_4 : pluckerChunk 74 21 21 8 95 8 11 cML_w16ProjectionD8Device23_left rIL_w16ProjectionD8Device23_left 126 12 0 236418 5864761 = (236418, 5864761) := by decide +kernel
private theorem w16ProjectionD8Device23_left : pluckerUGFast 74 21 21 8 95 8 = (236418, 5864761) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device23_left root_w16ProjectionD8Device23_left cm_w16ProjectionD8Device23_left rl_w16ProjectionD8Device23_left
  rw [show 21 + 95 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device23_left_0]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device23_left_1]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device23_left_2]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device23_left_3]
  exact w16ProjectionD8Device23_left_4
theorem w16ProjectionD8Device23_ok : proved 2601 2750 w16ProjectionD8Device23 := by
  change skewCheck 2601 2750 8500000 8 ⟨54,74,21,21,8,2,164⟩ = true
  exact skewCheck_of_vals w16ProjectionD8Device23_count w16ProjectionD8Device23_rank w16ProjectionD8Device23_left w16ProjectionD8Device23_right (by decide +kernel)

def w16ProjectionD8Device24 : Device := ⟨⟨54,74,21,21,8,1,112⟩, 8500000, 8⟩
private theorem w16ProjectionD8Device24_count : triStatsFast 74 21 21 8 = (8127, 341922, 107214) := by decide +kernel
private theorem w16ProjectionD8Device24_rank_0 : triRankChunk 54 21 21 8 70 5 0 = 128526 := by decide +kernel
private theorem w16ProjectionD8Device24_rank_1 : triRankChunk 54 21 21 8 5 0 128526 = 130311 := by decide +kernel
private theorem w16ProjectionD8Device24_rank : triRankFastB 54 74 21 21 8 = 130311 := by
  apply triRankFastB_of_chunk
  rw [show 74 + 1 = 70 + 5 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD8Device24_rank_0]
  exact w16ProjectionD8Device24_rank_1
private def cML_w16ProjectionD8Device24_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_w16ProjectionD8Device24_right : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118]
private theorem cMF_w16ProjectionD8Device24_right : cFastB 21 21 8 95 21 21 = 126 := by decide +kernel
private theorem root_w16ProjectionD8Device24_right : Nat.sqrt 126 = 11 := by decide +kernel
private theorem cm_w16ProjectionD8Device24_right : buildCMid 21 21 8 95 (nmin (74 + 1) 21) 0 = cML_w16ProjectionD8Device24_right := by decide +kernel
private theorem rl_w16ProjectionD8Device24_right : buildRInf 1 126 200 1 = rIL_w16ProjectionD8Device24_right := by decide +kernel
private theorem w16ProjectionD8Device24_right_0 : pluckerChunk 74 21 21 8 95 1 11 cML_w16ProjectionD8Device24_right rIL_w16ProjectionD8Device24_right 126 26 90 0 0 = (97497, 410652) := by decide +kernel
private theorem w16ProjectionD8Device24_right_1 : pluckerChunk 74 21 21 8 95 1 11 cML_w16ProjectionD8Device24_right rIL_w16ProjectionD8Device24_right 126 26 64 97497 410652 = (248890, 3010094) := by decide +kernel
private theorem w16ProjectionD8Device24_right_2 : pluckerChunk 74 21 21 8 95 1 11 cML_w16ProjectionD8Device24_right rIL_w16ProjectionD8Device24_right 126 26 38 248890 3010094 = (315978, 5775865) := by decide +kernel
private theorem w16ProjectionD8Device24_right_3 : pluckerChunk 74 21 21 8 95 1 11 cML_w16ProjectionD8Device24_right rIL_w16ProjectionD8Device24_right 126 26 12 315978 5775865 = (321039, 6083835) := by decide +kernel
private theorem w16ProjectionD8Device24_right_4 : pluckerChunk 74 21 21 8 95 1 11 cML_w16ProjectionD8Device24_right rIL_w16ProjectionD8Device24_right 126 12 0 321039 6083835 = (321039, 6083835) := by decide +kernel
private theorem w16ProjectionD8Device24_right : pluckerUGFast 74 21 21 8 95 1 = (321039, 6083835) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device24_right root_w16ProjectionD8Device24_right cm_w16ProjectionD8Device24_right rl_w16ProjectionD8Device24_right
  rw [show 21 + 95 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device24_right_0]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device24_right_1]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device24_right_2]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device24_right_3]
  exact w16ProjectionD8Device24_right_4
private def cML_w16ProjectionD8Device24_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_w16ProjectionD8Device24_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117]
private theorem cMF_w16ProjectionD8Device24_left : cFastB 21 21 8 95 21 21 = 126 := by decide +kernel
private theorem root_w16ProjectionD8Device24_left : Nat.sqrt 126 = 11 := by decide +kernel
private theorem cm_w16ProjectionD8Device24_left : buildCMid 21 21 8 95 (nmin (74 + 1) 21) 0 = cML_w16ProjectionD8Device24_left := by decide +kernel
private theorem rl_w16ProjectionD8Device24_left : buildRInf 8 126 200 1 = rIL_w16ProjectionD8Device24_left := by decide +kernel
private theorem w16ProjectionD8Device24_left_0 : pluckerChunk 74 21 21 8 95 8 11 cML_w16ProjectionD8Device24_left rIL_w16ProjectionD8Device24_left 126 26 90 0 0 = (85930, 992621) := by decide +kernel
private theorem w16ProjectionD8Device24_left_1 : pluckerChunk 74 21 21 8 95 8 11 cML_w16ProjectionD8Device24_left rIL_w16ProjectionD8Device24_left 126 26 64 85930 992621 = (203112, 4195132) := by decide +kernel
private theorem w16ProjectionD8Device24_left_2 : pluckerChunk 74 21 21 8 95 8 11 cML_w16ProjectionD8Device24_left rIL_w16ProjectionD8Device24_left 126 26 38 203112 4195132 = (236409, 5864108) := by decide +kernel
private theorem w16ProjectionD8Device24_left_3 : pluckerChunk 74 21 21 8 95 8 11 cML_w16ProjectionD8Device24_left rIL_w16ProjectionD8Device24_left 126 26 12 236409 5864108 = (236418, 5864761) := by decide +kernel
private theorem w16ProjectionD8Device24_left_4 : pluckerChunk 74 21 21 8 95 8 11 cML_w16ProjectionD8Device24_left rIL_w16ProjectionD8Device24_left 126 12 0 236418 5864761 = (236418, 5864761) := by decide +kernel
private theorem w16ProjectionD8Device24_left : pluckerUGFast 74 21 21 8 95 8 = (236418, 5864761) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device24_left root_w16ProjectionD8Device24_left cm_w16ProjectionD8Device24_left rl_w16ProjectionD8Device24_left
  rw [show 21 + 95 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device24_left_0]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device24_left_1]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device24_left_2]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device24_left_3]
  exact w16ProjectionD8Device24_left_4
theorem w16ProjectionD8Device24_ok : proved 2601 2750 w16ProjectionD8Device24 := by
  change skewCheck 2601 2750 8500000 8 ⟨54,74,21,21,8,1,112⟩ = true
  exact skewCheck_of_vals w16ProjectionD8Device24_count w16ProjectionD8Device24_rank w16ProjectionD8Device24_left w16ProjectionD8Device24_right (by decide +kernel)

def w16ProjectionD8Device25 : Device := ⟨⟨51,70,19,19,7,1,159⟩, 8500000, 7⟩
private theorem w16ProjectionD8Device25_count : triStatsFast 70 19 19 7 = (6396, 253240, 75980) := by decide +kernel
private theorem w16ProjectionD8Device25_rank_0 : triRankChunk 51 19 19 7 70 1 0 = 97425 := by decide +kernel
private theorem w16ProjectionD8Device25_rank_1 : triRankChunk 51 19 19 7 1 0 97425 = 97476 := by decide +kernel
private theorem w16ProjectionD8Device25_rank : triRankFastB 51 70 19 19 7 = 97476 := by
  apply triRankFastB_of_chunk
  rw [show 70 + 1 = 70 + 1 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD8Device25_rank_0]
  exact w16ProjectionD8Device25_rank_1
private def cML_w16ProjectionD8Device25_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 83, 89, 94, 98, 101, 103]
private def rIL_w16ProjectionD8Device25_right : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97]
private theorem cMF_w16ProjectionD8Device25_right : cFastB 19 19 7 89 19 19 = 104 := by decide +kernel
private theorem root_w16ProjectionD8Device25_right : Nat.sqrt 104 = 10 := by decide +kernel
private theorem cm_w16ProjectionD8Device25_right : buildCMid 19 19 7 89 (nmin (70 + 1) 19) 0 = cML_w16ProjectionD8Device25_right := by decide +kernel
private theorem rl_w16ProjectionD8Device25_right : buildRInf 1 104 200 1 = rIL_w16ProjectionD8Device25_right := by decide +kernel
private theorem w16ProjectionD8Device25_right_0 : pluckerChunk 70 19 19 7 89 1 10 cML_w16ProjectionD8Device25_right rIL_w16ProjectionD8Device25_right 104 26 82 0 0 = (83743, 381177) := by decide +kernel
private theorem w16ProjectionD8Device25_right_1 : pluckerChunk 70 19 19 7 89 1 10 cML_w16ProjectionD8Device25_right rIL_w16ProjectionD8Device25_right 104 26 56 83743 381177 = (194770, 2502304) := by decide +kernel
private theorem w16ProjectionD8Device25_right_2 : pluckerChunk 70 19 19 7 89 1 10 cML_w16ProjectionD8Device25_right rIL_w16ProjectionD8Device25_right 104 26 30 194770 2502304 = (236004, 4263018) := by decide +kernel
private theorem w16ProjectionD8Device25_right_3 : pluckerChunk 70 19 19 7 89 1 10 cML_w16ProjectionD8Device25_right rIL_w16ProjectionD8Device25_right 104 26 4 236004 4263018 = (237016, 4325654) := by decide +kernel
private theorem w16ProjectionD8Device25_right_4 : pluckerChunk 70 19 19 7 89 1 10 cML_w16ProjectionD8Device25_right rIL_w16ProjectionD8Device25_right 104 4 0 237016 4325654 = (237016, 4325654) := by decide +kernel
private theorem w16ProjectionD8Device25_right : pluckerUGFast 70 19 19 7 89 1 = (237016, 4325654) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device25_right root_w16ProjectionD8Device25_right cm_w16ProjectionD8Device25_right rl_w16ProjectionD8Device25_right
  rw [show 19 + 89 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device25_right_0]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device25_right_1]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device25_right_2]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device25_right_3]
  exact w16ProjectionD8Device25_right_4
private def cML_w16ProjectionD8Device25_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 83, 89, 94, 98, 101, 103]
private def rIL_w16ProjectionD8Device25_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98]
private theorem cMF_w16ProjectionD8Device25_left : cFastB 19 19 7 89 19 19 = 104 := by decide +kernel
private theorem root_w16ProjectionD8Device25_left : Nat.sqrt 104 = 10 := by decide +kernel
private theorem cm_w16ProjectionD8Device25_left : buildCMid 19 19 7 89 (nmin (70 + 1) 19) 0 = cML_w16ProjectionD8Device25_left := by decide +kernel
private theorem rl_w16ProjectionD8Device25_left : buildRInf 7 104 200 1 = rIL_w16ProjectionD8Device25_left := by decide +kernel
private theorem w16ProjectionD8Device25_left_0 : pluckerChunk 70 19 19 7 89 7 10 cML_w16ProjectionD8Device25_left rIL_w16ProjectionD8Device25_left 104 26 82 0 0 = (74252, 823838) := by decide +kernel
private theorem w16ProjectionD8Device25_left_1 : pluckerChunk 70 19 19 7 89 7 10 cML_w16ProjectionD8Device25_left rIL_w16ProjectionD8Device25_left 104 26 56 74252 823838 = (160754, 3238484) := by decide +kernel
private theorem w16ProjectionD8Device25_left_2 : pluckerChunk 70 19 19 7 89 7 10 cML_w16ProjectionD8Device25_left rIL_w16ProjectionD8Device25_left 104 26 30 160754 3238484 = (179952, 4191747) := by decide +kernel
private theorem w16ProjectionD8Device25_left_3 : pluckerChunk 70 19 19 7 89 7 10 cML_w16ProjectionD8Device25_left rIL_w16ProjectionD8Device25_left 104 26 4 179952 4191747 = (179952, 4191747) := by decide +kernel
private theorem w16ProjectionD8Device25_left_4 : pluckerChunk 70 19 19 7 89 7 10 cML_w16ProjectionD8Device25_left rIL_w16ProjectionD8Device25_left 104 4 0 179952 4191747 = (179952, 4191747) := by decide +kernel
private theorem w16ProjectionD8Device25_left : pluckerUGFast 70 19 19 7 89 7 = (179952, 4191747) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device25_left root_w16ProjectionD8Device25_left cm_w16ProjectionD8Device25_left rl_w16ProjectionD8Device25_left
  rw [show 19 + 89 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device25_left_0]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device25_left_1]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device25_left_2]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device25_left_3]
  exact w16ProjectionD8Device25_left_4
theorem w16ProjectionD8Device25_ok : proved 2601 2750 w16ProjectionD8Device25 := by
  change skewCheck 2601 2750 8500000 7 ⟨51,70,19,19,7,1,159⟩ = true
  exact skewCheck_of_vals w16ProjectionD8Device25_count w16ProjectionD8Device25_rank w16ProjectionD8Device25_left w16ProjectionD8Device25_right (by decide +kernel)

def w16ProjectionD8Device26 : Device := ⟨⟨73,100,31,31,13,9,79⟩, 199, 1⟩
private theorem w16ProjectionD8Device26_count : triStatsFast 100 31 31 13 = (22743, 1307257, 449141) := by decide +kernel
private theorem w16ProjectionD8Device26_rank_0 : triRankChunk 73 31 31 13 70 31 0 = 270253 := by decide +kernel
private theorem w16ProjectionD8Device26_rank_1 : triRankChunk 73 31 31 13 31 0 270253 = 483585 := by decide +kernel
private theorem w16ProjectionD8Device26_rank : triRankFastB 73 100 31 31 13 = 483585 := by
  apply triRankFastB_of_chunk
  rw [show 100 + 1 = 70 + 31 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD8Device26_rank_0]
  exact w16ProjectionD8Device26_rank_1
private def cML_w16ProjectionD8Device26_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 188, 200, 211, 221, 230, 238, 245, 251, 256, 260, 263, 265]
private def rIL_w16ProjectionD8Device26_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265]
private theorem cMF_w16ProjectionD8Device26_right : cFastB 31 31 13 131 31 31 = 266 := by decide +kernel
private theorem root_w16ProjectionD8Device26_right : Nat.sqrt 266 = 16 := by decide +kernel
private theorem cm_w16ProjectionD8Device26_right : buildCMid 31 31 13 131 (nmin (100 + 1) 31) 0 = cML_w16ProjectionD8Device26_right := by decide +kernel
private theorem rl_w16ProjectionD8Device26_right : buildRInf 9 266 200 1 = rIL_w16ProjectionD8Device26_right := by decide +kernel
private theorem w16ProjectionD8Device26_right_0 : pluckerChunk 100 31 31 13 131 9 16 cML_w16ProjectionD8Device26_right rIL_w16ProjectionD8Device26_right 266 26 136 0 0 = (138096, 1636284) := by decide +kernel
private theorem w16ProjectionD8Device26_right_1 : pluckerChunk 100 31 31 13 131 9 16 cML_w16ProjectionD8Device26_right rIL_w16ProjectionD8Device26_right 266 26 110 138096 1636284 = (570847, 10582290) := by decide +kernel
private theorem w16ProjectionD8Device26_right_2 : pluckerChunk 100 31 31 13 131 9 16 cML_w16ProjectionD8Device26_right rIL_w16ProjectionD8Device26_right 266 26 84 570847 10582290 = (842157, 22816785) := by decide +kernel
private theorem w16ProjectionD8Device26_right_3 : pluckerChunk 100 31 31 13 131 9 16 cML_w16ProjectionD8Device26_right rIL_w16ProjectionD8Device26_right 266 26 58 842157 22816785 = (935431, 29252028) := by decide +kernel
private theorem w16ProjectionD8Device26_right_4 : pluckerChunk 100 31 31 13 131 9 16 cML_w16ProjectionD8Device26_right rIL_w16ProjectionD8Device26_right 266 26 32 935431 29252028 = (937067, 29400047) := by decide +kernel
private theorem w16ProjectionD8Device26_right_5 : pluckerChunk 100 31 31 13 131 9 16 cML_w16ProjectionD8Device26_right rIL_w16ProjectionD8Device26_right 266 26 6 937067 29400047 = (937067, 29400047) := by decide +kernel
private theorem w16ProjectionD8Device26_right_6 : pluckerChunk 100 31 31 13 131 9 16 cML_w16ProjectionD8Device26_right rIL_w16ProjectionD8Device26_right 266 6 0 937067 29400047 = (937067, 29400047) := by decide +kernel
private theorem w16ProjectionD8Device26_right : pluckerUGFast 100 31 31 13 131 9 = (937067, 29400047) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device26_right root_w16ProjectionD8Device26_right cm_w16ProjectionD8Device26_right rl_w16ProjectionD8Device26_right
  rw [show 31 + 131 = 26 + 136 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device26_right_0]
  rw [show 136 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device26_right_1]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device26_right_2]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device26_right_3]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device26_right_4]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device26_right_5]
  exact w16ProjectionD8Device26_right_6
private def cML_w16ProjectionD8Device26_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 188, 200, 211, 221, 230, 238, 245, 251, 256, 260, 263, 265]
private def rIL_w16ProjectionD8Device26_left : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253]
private theorem cMF_w16ProjectionD8Device26_left : cFastB 31 31 13 131 31 31 = 266 := by decide +kernel
private theorem root_w16ProjectionD8Device26_left : Nat.sqrt 266 = 16 := by decide +kernel
private theorem cm_w16ProjectionD8Device26_left : buildCMid 31 31 13 131 (nmin (100 + 1) 31) 0 = cML_w16ProjectionD8Device26_left := by decide +kernel
private theorem rl_w16ProjectionD8Device26_left : buildRInf 1 266 200 1 = rIL_w16ProjectionD8Device26_left := by decide +kernel
private theorem w16ProjectionD8Device26_left_0 : pluckerChunk 100 31 31 13 131 1 16 cML_w16ProjectionD8Device26_left rIL_w16ProjectionD8Device26_left 266 26 136 0 0 = (151928, 584268) := by decide +kernel
private theorem w16ProjectionD8Device26_left_1 : pluckerChunk 100 31 31 13 131 1 16 cML_w16ProjectionD8Device26_left rIL_w16ProjectionD8Device26_left 266 26 110 151928 584268 = (657779, 5688208) := by decide +kernel
private theorem w16ProjectionD8Device26_left_2 : pluckerChunk 100 31 31 13 131 1 16 cML_w16ProjectionD8Device26_left rIL_w16ProjectionD8Device26_left 266 26 84 657779 5688208 = (1024930, 17168485) := by decide +kernel
private theorem w16ProjectionD8Device26_left_3 : pluckerChunk 100 31 31 13 131 1 16 cML_w16ProjectionD8Device26_left rIL_w16ProjectionD8Device26_left 266 26 58 1024930 17168485 = (1212398, 27693502) := by decide +kernel
private theorem w16ProjectionD8Device26_left_4 : pluckerChunk 100 31 31 13 131 1 16 cML_w16ProjectionD8Device26_left rIL_w16ProjectionD8Device26_left 266 26 32 1212398 27693502 = (1246234, 30319254) := by decide +kernel
private theorem w16ProjectionD8Device26_left_5 : pluckerChunk 100 31 31 13 131 1 16 cML_w16ProjectionD8Device26_left rIL_w16ProjectionD8Device26_left 266 26 6 1246234 30319254 = (1246234, 30319254) := by decide +kernel
private theorem w16ProjectionD8Device26_left_6 : pluckerChunk 100 31 31 13 131 1 16 cML_w16ProjectionD8Device26_left rIL_w16ProjectionD8Device26_left 266 6 0 1246234 30319254 = (1246234, 30319254) := by decide +kernel
private theorem w16ProjectionD8Device26_left : pluckerUGFast 100 31 31 13 131 1 = (1246234, 30319254) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device26_left root_w16ProjectionD8Device26_left cm_w16ProjectionD8Device26_left rl_w16ProjectionD8Device26_left
  rw [show 31 + 131 = 26 + 136 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device26_left_0]
  rw [show 136 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device26_left_1]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device26_left_2]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device26_left_3]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device26_left_4]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device26_left_5]
  exact w16ProjectionD8Device26_left_6
theorem w16ProjectionD8Device26_ok : proved 2601 2750 w16ProjectionD8Device26 := by
  change skewCheck 2601 2750 199 1 ⟨73,100,31,31,13,9,79⟩ = true
  exact skewCheck_of_vals w16ProjectionD8Device26_count w16ProjectionD8Device26_rank w16ProjectionD8Device26_left w16ProjectionD8Device26_right (by decide +kernel)

def w16ProjectionD8Device27 : Device := ⟨⟨73,100,31,31,13,7,69⟩, 199, 1⟩
private theorem w16ProjectionD8Device27_count : triStatsFast 100 31 31 13 = (22743, 1307257, 449141) := by decide +kernel
private theorem w16ProjectionD8Device27_rank_0 : triRankChunk 73 31 31 13 70 31 0 = 270253 := by decide +kernel
private theorem w16ProjectionD8Device27_rank_1 : triRankChunk 73 31 31 13 31 0 270253 = 483585 := by decide +kernel
private theorem w16ProjectionD8Device27_rank : triRankFastB 73 100 31 31 13 = 483585 := by
  apply triRankFastB_of_chunk
  rw [show 100 + 1 = 70 + 31 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD8Device27_rank_0]
  exact w16ProjectionD8Device27_rank_1
private def cML_w16ProjectionD8Device27_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 188, 200, 211, 221, 230, 238, 245, 251, 256, 260, 263, 265]
private def rIL_w16ProjectionD8Device27_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258]
private theorem cMF_w16ProjectionD8Device27_right : cFastB 31 31 13 131 31 31 = 266 := by decide +kernel
private theorem root_w16ProjectionD8Device27_right : Nat.sqrt 266 = 16 := by decide +kernel
private theorem cm_w16ProjectionD8Device27_right : buildCMid 31 31 13 131 (nmin (100 + 1) 31) 0 = cML_w16ProjectionD8Device27_right := by decide +kernel
private theorem rl_w16ProjectionD8Device27_right : buildRInf 7 266 200 1 = rIL_w16ProjectionD8Device27_right := by decide +kernel
private theorem w16ProjectionD8Device27_right_0 : pluckerChunk 100 31 31 13 131 7 16 cML_w16ProjectionD8Device27_right rIL_w16ProjectionD8Device27_right 266 26 136 0 0 = (141554, 1394028) := by decide +kernel
private theorem w16ProjectionD8Device27_right_1 : pluckerChunk 100 31 31 13 131 7 16 cML_w16ProjectionD8Device27_right rIL_w16ProjectionD8Device27_right 266 26 110 141554 1394028 = (590470, 9613245) := by decide +kernel
private theorem w16ProjectionD8Device27_right_2 : pluckerChunk 100 31 31 13 131 7 16 cML_w16ProjectionD8Device27_right rIL_w16ProjectionD8Device27_right 266 26 84 590470 9613245 = (880214, 21911154) := by decide +kernel
private theorem w16ProjectionD8Device27_right_3 : pluckerChunk 100 31 31 13 131 7 16 cML_w16ProjectionD8Device27_right rIL_w16ProjectionD8Device27_right 266 26 58 880214 21911154 = (991052, 29297429) := by decide +kernel
private theorem w16ProjectionD8Device27_right_4 : pluckerChunk 100 31 31 13 131 7 16 cML_w16ProjectionD8Device27_right rIL_w16ProjectionD8Device27_right 266 26 32 991052 29297429 = (995340, 29672670) := by decide +kernel
private theorem w16ProjectionD8Device27_right_5 : pluckerChunk 100 31 31 13 131 7 16 cML_w16ProjectionD8Device27_right rIL_w16ProjectionD8Device27_right 266 26 6 995340 29672670 = (995340, 29672670) := by decide +kernel
private theorem w16ProjectionD8Device27_right_6 : pluckerChunk 100 31 31 13 131 7 16 cML_w16ProjectionD8Device27_right rIL_w16ProjectionD8Device27_right 266 6 0 995340 29672670 = (995340, 29672670) := by decide +kernel
private theorem w16ProjectionD8Device27_right : pluckerUGFast 100 31 31 13 131 7 = (995340, 29672670) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device27_right root_w16ProjectionD8Device27_right cm_w16ProjectionD8Device27_right rl_w16ProjectionD8Device27_right
  rw [show 31 + 131 = 26 + 136 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device27_right_0]
  rw [show 136 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device27_right_1]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device27_right_2]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device27_right_3]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device27_right_4]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device27_right_5]
  exact w16ProjectionD8Device27_right_6
private def cML_w16ProjectionD8Device27_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 188, 200, 211, 221, 230, 238, 245, 251, 256, 260, 263, 265]
private def rIL_w16ProjectionD8Device27_left : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253]
private theorem cMF_w16ProjectionD8Device27_left : cFastB 31 31 13 131 31 31 = 266 := by decide +kernel
private theorem root_w16ProjectionD8Device27_left : Nat.sqrt 266 = 16 := by decide +kernel
private theorem cm_w16ProjectionD8Device27_left : buildCMid 31 31 13 131 (nmin (100 + 1) 31) 0 = cML_w16ProjectionD8Device27_left := by decide +kernel
private theorem rl_w16ProjectionD8Device27_left : buildRInf 1 266 200 1 = rIL_w16ProjectionD8Device27_left := by decide +kernel
private theorem w16ProjectionD8Device27_left_0 : pluckerChunk 100 31 31 13 131 1 16 cML_w16ProjectionD8Device27_left rIL_w16ProjectionD8Device27_left 266 26 136 0 0 = (151928, 584268) := by decide +kernel
private theorem w16ProjectionD8Device27_left_1 : pluckerChunk 100 31 31 13 131 1 16 cML_w16ProjectionD8Device27_left rIL_w16ProjectionD8Device27_left 266 26 110 151928 584268 = (657779, 5688208) := by decide +kernel
private theorem w16ProjectionD8Device27_left_2 : pluckerChunk 100 31 31 13 131 1 16 cML_w16ProjectionD8Device27_left rIL_w16ProjectionD8Device27_left 266 26 84 657779 5688208 = (1024930, 17168485) := by decide +kernel
private theorem w16ProjectionD8Device27_left_3 : pluckerChunk 100 31 31 13 131 1 16 cML_w16ProjectionD8Device27_left rIL_w16ProjectionD8Device27_left 266 26 58 1024930 17168485 = (1212398, 27693502) := by decide +kernel
private theorem w16ProjectionD8Device27_left_4 : pluckerChunk 100 31 31 13 131 1 16 cML_w16ProjectionD8Device27_left rIL_w16ProjectionD8Device27_left 266 26 32 1212398 27693502 = (1246234, 30319254) := by decide +kernel
private theorem w16ProjectionD8Device27_left_5 : pluckerChunk 100 31 31 13 131 1 16 cML_w16ProjectionD8Device27_left rIL_w16ProjectionD8Device27_left 266 26 6 1246234 30319254 = (1246234, 30319254) := by decide +kernel
private theorem w16ProjectionD8Device27_left_6 : pluckerChunk 100 31 31 13 131 1 16 cML_w16ProjectionD8Device27_left rIL_w16ProjectionD8Device27_left 266 6 0 1246234 30319254 = (1246234, 30319254) := by decide +kernel
private theorem w16ProjectionD8Device27_left : pluckerUGFast 100 31 31 13 131 1 = (1246234, 30319254) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device27_left root_w16ProjectionD8Device27_left cm_w16ProjectionD8Device27_left rl_w16ProjectionD8Device27_left
  rw [show 31 + 131 = 26 + 136 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device27_left_0]
  rw [show 136 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device27_left_1]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device27_left_2]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device27_left_3]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device27_left_4]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device27_left_5]
  exact w16ProjectionD8Device27_left_6
theorem w16ProjectionD8Device27_ok : proved 2601 2750 w16ProjectionD8Device27 := by
  change skewCheck 2601 2750 199 1 ⟨73,100,31,31,13,7,69⟩ = true
  exact skewCheck_of_vals w16ProjectionD8Device27_count w16ProjectionD8Device27_rank w16ProjectionD8Device27_left w16ProjectionD8Device27_right (by decide +kernel)

def w16ProjectionD8Device28 : Device := ⟨⟨73,100,31,31,13,6,64⟩, 199, 1⟩
private theorem w16ProjectionD8Device28_count : triStatsFast 100 31 31 13 = (22743, 1307257, 449141) := by decide +kernel
private theorem w16ProjectionD8Device28_rank_0 : triRankChunk 73 31 31 13 70 31 0 = 270253 := by decide +kernel
private theorem w16ProjectionD8Device28_rank_1 : triRankChunk 73 31 31 13 31 0 270253 = 483585 := by decide +kernel
private theorem w16ProjectionD8Device28_rank : triRankFastB 73 100 31 31 13 = 483585 := by
  apply triRankFastB_of_chunk
  rw [show 100 + 1 = 70 + 31 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD8Device28_rank_0]
  exact w16ProjectionD8Device28_rank_1
private def cML_w16ProjectionD8Device28_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 188, 200, 211, 221, 230, 238, 245, 251, 256, 260, 263, 265]
private def rIL_w16ProjectionD8Device28_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261]
private theorem cMF_w16ProjectionD8Device28_right : cFastB 31 31 13 131 31 31 = 266 := by decide +kernel
private theorem root_w16ProjectionD8Device28_right : Nat.sqrt 266 = 16 := by decide +kernel
private theorem cm_w16ProjectionD8Device28_right : buildCMid 31 31 13 131 (nmin (100 + 1) 31) 0 = cML_w16ProjectionD8Device28_right := by decide +kernel
private theorem rl_w16ProjectionD8Device28_right : buildRInf 6 266 200 1 = rIL_w16ProjectionD8Device28_right := by decide +kernel
private theorem w16ProjectionD8Device28_right_0 : pluckerChunk 100 31 31 13 131 6 16 cML_w16ProjectionD8Device28_right rIL_w16ProjectionD8Device28_right 266 26 136 0 0 = (143283, 1267713) := by decide +kernel
private theorem w16ProjectionD8Device28_right_1 : pluckerChunk 100 31 31 13 131 6 16 cML_w16ProjectionD8Device28_right rIL_w16ProjectionD8Device28_right 266 26 110 143283 1267713 = (600732, 9074894) := by decide +kernel
private theorem w16ProjectionD8Device28_right_2 : pluckerChunk 100 31 31 13 131 6 16 cML_w16ProjectionD8Device28_right rIL_w16ProjectionD8Device28_right 266 26 84 600732 9074894 = (900642, 21363625) := by decide +kernel
private theorem w16ProjectionD8Device28_right_3 : pluckerChunk 100 31 31 13 131 6 16 cML_w16ProjectionD8Device28_right rIL_w16ProjectionD8Device28_right 266 26 58 900642 21363625 = (1021356, 29246410) := by decide +kernel
private theorem w16ProjectionD8Device28_right_4 : pluckerChunk 100 31 31 13 131 6 16 cML_w16ProjectionD8Device28_right rIL_w16ProjectionD8Device28_right 266 26 32 1021356 29246410 = (1027782, 29799156) := by decide +kernel
private theorem w16ProjectionD8Device28_right_5 : pluckerChunk 100 31 31 13 131 6 16 cML_w16ProjectionD8Device28_right rIL_w16ProjectionD8Device28_right 266 26 6 1027782 29799156 = (1027782, 29799156) := by decide +kernel
private theorem w16ProjectionD8Device28_right_6 : pluckerChunk 100 31 31 13 131 6 16 cML_w16ProjectionD8Device28_right rIL_w16ProjectionD8Device28_right 266 6 0 1027782 29799156 = (1027782, 29799156) := by decide +kernel
private theorem w16ProjectionD8Device28_right : pluckerUGFast 100 31 31 13 131 6 = (1027782, 29799156) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device28_right root_w16ProjectionD8Device28_right cm_w16ProjectionD8Device28_right rl_w16ProjectionD8Device28_right
  rw [show 31 + 131 = 26 + 136 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device28_right_0]
  rw [show 136 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device28_right_1]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device28_right_2]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device28_right_3]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device28_right_4]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device28_right_5]
  exact w16ProjectionD8Device28_right_6
private def cML_w16ProjectionD8Device28_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 188, 200, 211, 221, 230, 238, 245, 251, 256, 260, 263, 265]
private def rIL_w16ProjectionD8Device28_left : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253]
private theorem cMF_w16ProjectionD8Device28_left : cFastB 31 31 13 131 31 31 = 266 := by decide +kernel
private theorem root_w16ProjectionD8Device28_left : Nat.sqrt 266 = 16 := by decide +kernel
private theorem cm_w16ProjectionD8Device28_left : buildCMid 31 31 13 131 (nmin (100 + 1) 31) 0 = cML_w16ProjectionD8Device28_left := by decide +kernel
private theorem rl_w16ProjectionD8Device28_left : buildRInf 1 266 200 1 = rIL_w16ProjectionD8Device28_left := by decide +kernel
private theorem w16ProjectionD8Device28_left_0 : pluckerChunk 100 31 31 13 131 1 16 cML_w16ProjectionD8Device28_left rIL_w16ProjectionD8Device28_left 266 26 136 0 0 = (151928, 584268) := by decide +kernel
private theorem w16ProjectionD8Device28_left_1 : pluckerChunk 100 31 31 13 131 1 16 cML_w16ProjectionD8Device28_left rIL_w16ProjectionD8Device28_left 266 26 110 151928 584268 = (657779, 5688208) := by decide +kernel
private theorem w16ProjectionD8Device28_left_2 : pluckerChunk 100 31 31 13 131 1 16 cML_w16ProjectionD8Device28_left rIL_w16ProjectionD8Device28_left 266 26 84 657779 5688208 = (1024930, 17168485) := by decide +kernel
private theorem w16ProjectionD8Device28_left_3 : pluckerChunk 100 31 31 13 131 1 16 cML_w16ProjectionD8Device28_left rIL_w16ProjectionD8Device28_left 266 26 58 1024930 17168485 = (1212398, 27693502) := by decide +kernel
private theorem w16ProjectionD8Device28_left_4 : pluckerChunk 100 31 31 13 131 1 16 cML_w16ProjectionD8Device28_left rIL_w16ProjectionD8Device28_left 266 26 32 1212398 27693502 = (1246234, 30319254) := by decide +kernel
private theorem w16ProjectionD8Device28_left_5 : pluckerChunk 100 31 31 13 131 1 16 cML_w16ProjectionD8Device28_left rIL_w16ProjectionD8Device28_left 266 26 6 1246234 30319254 = (1246234, 30319254) := by decide +kernel
private theorem w16ProjectionD8Device28_left_6 : pluckerChunk 100 31 31 13 131 1 16 cML_w16ProjectionD8Device28_left rIL_w16ProjectionD8Device28_left 266 6 0 1246234 30319254 = (1246234, 30319254) := by decide +kernel
private theorem w16ProjectionD8Device28_left : pluckerUGFast 100 31 31 13 131 1 = (1246234, 30319254) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device28_left root_w16ProjectionD8Device28_left cm_w16ProjectionD8Device28_left rl_w16ProjectionD8Device28_left
  rw [show 31 + 131 = 26 + 136 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device28_left_0]
  rw [show 136 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device28_left_1]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device28_left_2]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device28_left_3]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device28_left_4]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device28_left_5]
  exact w16ProjectionD8Device28_left_6
theorem w16ProjectionD8Device28_ok : proved 2601 2750 w16ProjectionD8Device28 := by
  change skewCheck 2601 2750 199 1 ⟨73,100,31,31,13,6,64⟩ = true
  exact skewCheck_of_vals w16ProjectionD8Device28_count w16ProjectionD8Device28_rank w16ProjectionD8Device28_left w16ProjectionD8Device28_right (by decide +kernel)


end Koala7039.Projection

end BundlePiece3

section BundlePiece4

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

def w16ProjectionD8Device29 : Device := ⟨⟨73,100,31,31,13,5,60⟩, 199, 1⟩
private theorem w16ProjectionD8Device29_count : triStatsFast 100 31 31 13 = (22743, 1307257, 449141) := by decide +kernel
private theorem w16ProjectionD8Device29_rank_0 : triRankChunk 73 31 31 13 70 31 0 = 270253 := by decide +kernel
private theorem w16ProjectionD8Device29_rank_1 : triRankChunk 73 31 31 13 31 0 270253 = 483585 := by decide +kernel
private theorem w16ProjectionD8Device29_rank : triRankFastB 73 100 31 31 13 = 483585 := by
  apply triRankFastB_of_chunk
  rw [show 100 + 1 = 70 + 31 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD8Device29_rank_0]
  exact w16ProjectionD8Device29_rank_1
private def cML_w16ProjectionD8Device29_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 188, 200, 211, 221, 230, 238, 245, 251, 256, 260, 263, 265]
private def rIL_w16ProjectionD8Device29_right : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261]
private theorem cMF_w16ProjectionD8Device29_right : cFastB 31 31 13 131 31 31 = 266 := by decide +kernel
private theorem root_w16ProjectionD8Device29_right : Nat.sqrt 266 = 16 := by decide +kernel
private theorem cm_w16ProjectionD8Device29_right : buildCMid 31 31 13 131 (nmin (100 + 1) 31) 0 = cML_w16ProjectionD8Device29_right := by decide +kernel
private theorem rl_w16ProjectionD8Device29_right : buildRInf 5 266 200 1 = rIL_w16ProjectionD8Device29_right := by decide +kernel
private theorem w16ProjectionD8Device29_right_0 : pluckerChunk 100 31 31 13 131 5 16 cML_w16ProjectionD8Device29_right rIL_w16ProjectionD8Device29_right 266 26 136 0 0 = (145012, 1137940) := by decide +kernel
private theorem w16ProjectionD8Device29_right_1 : pluckerChunk 100 31 31 13 131 5 16 cML_w16ProjectionD8Device29_right rIL_w16ProjectionD8Device29_right 266 26 110 145012 1137940 = (611345, 8496002) := by decide +kernel
private theorem w16ProjectionD8Device29_right_2 : pluckerChunk 100 31 31 13 131 5 16 cML_w16ProjectionD8Device29_right rIL_w16ProjectionD8Device29_right 266 26 84 611345 8496002 = (922279, 20741105) := by decide +kernel
private theorem w16ProjectionD8Device29_right_3 : pluckerChunk 100 31 31 13 131 5 16 cML_w16ProjectionD8Device29_right rIL_w16ProjectionD8Device29_right 266 26 58 922279 20741105 = (1053802, 29136405) := by decide +kernel
private theorem w16ProjectionD8Device29_right_4 : pluckerChunk 100 31 31 13 131 5 16 cML_w16ProjectionD8Device29_right rIL_w16ProjectionD8Device29_right 266 26 32 1053802 29136405 = (1063138, 29925063) := by decide +kernel
private theorem w16ProjectionD8Device29_right_5 : pluckerChunk 100 31 31 13 131 5 16 cML_w16ProjectionD8Device29_right rIL_w16ProjectionD8Device29_right 266 26 6 1063138 29925063 = (1063138, 29925063) := by decide +kernel
private theorem w16ProjectionD8Device29_right_6 : pluckerChunk 100 31 31 13 131 5 16 cML_w16ProjectionD8Device29_right rIL_w16ProjectionD8Device29_right 266 6 0 1063138 29925063 = (1063138, 29925063) := by decide +kernel
private theorem w16ProjectionD8Device29_right : pluckerUGFast 100 31 31 13 131 5 = (1063138, 29925063) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device29_right root_w16ProjectionD8Device29_right cm_w16ProjectionD8Device29_right rl_w16ProjectionD8Device29_right
  rw [show 31 + 131 = 26 + 136 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device29_right_0]
  rw [show 136 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device29_right_1]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device29_right_2]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device29_right_3]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device29_right_4]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device29_right_5]
  exact w16ProjectionD8Device29_right_6
private def cML_w16ProjectionD8Device29_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 188, 200, 211, 221, 230, 238, 245, 251, 256, 260, 263, 265]
private def rIL_w16ProjectionD8Device29_left : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253]
private theorem cMF_w16ProjectionD8Device29_left : cFastB 31 31 13 131 31 31 = 266 := by decide +kernel
private theorem root_w16ProjectionD8Device29_left : Nat.sqrt 266 = 16 := by decide +kernel
private theorem cm_w16ProjectionD8Device29_left : buildCMid 31 31 13 131 (nmin (100 + 1) 31) 0 = cML_w16ProjectionD8Device29_left := by decide +kernel
private theorem rl_w16ProjectionD8Device29_left : buildRInf 1 266 200 1 = rIL_w16ProjectionD8Device29_left := by decide +kernel
private theorem w16ProjectionD8Device29_left_0 : pluckerChunk 100 31 31 13 131 1 16 cML_w16ProjectionD8Device29_left rIL_w16ProjectionD8Device29_left 266 26 136 0 0 = (151928, 584268) := by decide +kernel
private theorem w16ProjectionD8Device29_left_1 : pluckerChunk 100 31 31 13 131 1 16 cML_w16ProjectionD8Device29_left rIL_w16ProjectionD8Device29_left 266 26 110 151928 584268 = (657779, 5688208) := by decide +kernel
private theorem w16ProjectionD8Device29_left_2 : pluckerChunk 100 31 31 13 131 1 16 cML_w16ProjectionD8Device29_left rIL_w16ProjectionD8Device29_left 266 26 84 657779 5688208 = (1024930, 17168485) := by decide +kernel
private theorem w16ProjectionD8Device29_left_3 : pluckerChunk 100 31 31 13 131 1 16 cML_w16ProjectionD8Device29_left rIL_w16ProjectionD8Device29_left 266 26 58 1024930 17168485 = (1212398, 27693502) := by decide +kernel
private theorem w16ProjectionD8Device29_left_4 : pluckerChunk 100 31 31 13 131 1 16 cML_w16ProjectionD8Device29_left rIL_w16ProjectionD8Device29_left 266 26 32 1212398 27693502 = (1246234, 30319254) := by decide +kernel
private theorem w16ProjectionD8Device29_left_5 : pluckerChunk 100 31 31 13 131 1 16 cML_w16ProjectionD8Device29_left rIL_w16ProjectionD8Device29_left 266 26 6 1246234 30319254 = (1246234, 30319254) := by decide +kernel
private theorem w16ProjectionD8Device29_left_6 : pluckerChunk 100 31 31 13 131 1 16 cML_w16ProjectionD8Device29_left rIL_w16ProjectionD8Device29_left 266 6 0 1246234 30319254 = (1246234, 30319254) := by decide +kernel
private theorem w16ProjectionD8Device29_left : pluckerUGFast 100 31 31 13 131 1 = (1246234, 30319254) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device29_left root_w16ProjectionD8Device29_left cm_w16ProjectionD8Device29_left rl_w16ProjectionD8Device29_left
  rw [show 31 + 131 = 26 + 136 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device29_left_0]
  rw [show 136 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device29_left_1]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device29_left_2]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device29_left_3]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device29_left_4]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device29_left_5]
  exact w16ProjectionD8Device29_left_6
theorem w16ProjectionD8Device29_ok : proved 2601 2750 w16ProjectionD8Device29 := by
  change skewCheck 2601 2750 199 1 ⟨73,100,31,31,13,5,60⟩ = true
  exact skewCheck_of_vals w16ProjectionD8Device29_count w16ProjectionD8Device29_rank w16ProjectionD8Device29_left w16ProjectionD8Device29_right (by decide +kernel)

def w16ProjectionD8Device30 : Device := ⟨⟨73,100,31,31,13,4,56⟩, 199, 1⟩
private theorem w16ProjectionD8Device30_count : triStatsFast 100 31 31 13 = (22743, 1307257, 449141) := by decide +kernel
private theorem w16ProjectionD8Device30_rank_0 : triRankChunk 73 31 31 13 70 31 0 = 270253 := by decide +kernel
private theorem w16ProjectionD8Device30_rank_1 : triRankChunk 73 31 31 13 31 0 270253 = 483585 := by decide +kernel
private theorem w16ProjectionD8Device30_rank : triRankFastB 73 100 31 31 13 = 483585 := by
  apply triRankFastB_of_chunk
  rw [show 100 + 1 = 70 + 31 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD8Device30_rank_0]
  exact w16ProjectionD8Device30_rank_1
private def cML_w16ProjectionD8Device30_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 188, 200, 211, 221, 230, 238, 245, 251, 256, 260, 263, 265]
private def rIL_w16ProjectionD8Device30_right : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259]
private theorem cMF_w16ProjectionD8Device30_right : cFastB 31 31 13 131 31 31 = 266 := by decide +kernel
private theorem root_w16ProjectionD8Device30_right : Nat.sqrt 266 = 16 := by decide +kernel
private theorem cm_w16ProjectionD8Device30_right : buildCMid 31 31 13 131 (nmin (100 + 1) 31) 0 = cML_w16ProjectionD8Device30_right := by decide +kernel
private theorem rl_w16ProjectionD8Device30_right : buildRInf 4 266 200 1 = rIL_w16ProjectionD8Device30_right := by decide +kernel
private theorem w16ProjectionD8Device30_right_0 : pluckerChunk 100 31 31 13 131 4 16 cML_w16ProjectionD8Device30_right rIL_w16ProjectionD8Device30_right 266 26 136 0 0 = (146741, 1004709) := by decide +kernel
private theorem w16ProjectionD8Device30_right_1 : pluckerChunk 100 31 31 13 131 4 16 cML_w16ProjectionD8Device30_right rIL_w16ProjectionD8Device30_right 266 26 110 146741 1004709 = (622331, 7872265) := by decide +kernel
private theorem w16ProjectionD8Device30_right_2 : pluckerChunk 100 31 31 13 131 4 16 cML_w16ProjectionD8Device30_right rIL_w16ProjectionD8Device30_right 266 26 84 622331 7872265 = (945303, 20027694) := by decide +kernel
private theorem w16ProjectionD8Device30_right_3 : pluckerChunk 100 31 31 13 131 4 16 cML_w16ProjectionD8Device30_right rIL_w16ProjectionD8Device30_right 266 26 58 945303 20027694 = (1088710, 28947299) := by decide +kernel
private theorem w16ProjectionD8Device30_right_4 : pluckerChunk 100 31 31 13 131 4 16 cML_w16ProjectionD8Device30_right rIL_w16ProjectionD8Device30_right 266 26 32 1088710 28947299 = (1101937, 30043547) := by decide +kernel
private theorem w16ProjectionD8Device30_right_5 : pluckerChunk 100 31 31 13 131 4 16 cML_w16ProjectionD8Device30_right rIL_w16ProjectionD8Device30_right 266 26 6 1101937 30043547 = (1101937, 30043547) := by decide +kernel
private theorem w16ProjectionD8Device30_right_6 : pluckerChunk 100 31 31 13 131 4 16 cML_w16ProjectionD8Device30_right rIL_w16ProjectionD8Device30_right 266 6 0 1101937 30043547 = (1101937, 30043547) := by decide +kernel
private theorem w16ProjectionD8Device30_right : pluckerUGFast 100 31 31 13 131 4 = (1101937, 30043547) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device30_right root_w16ProjectionD8Device30_right cm_w16ProjectionD8Device30_right rl_w16ProjectionD8Device30_right
  rw [show 31 + 131 = 26 + 136 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device30_right_0]
  rw [show 136 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device30_right_1]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device30_right_2]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device30_right_3]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device30_right_4]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device30_right_5]
  exact w16ProjectionD8Device30_right_6
private def cML_w16ProjectionD8Device30_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 188, 200, 211, 221, 230, 238, 245, 251, 256, 260, 263, 265]
private def rIL_w16ProjectionD8Device30_left : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253]
private theorem cMF_w16ProjectionD8Device30_left : cFastB 31 31 13 131 31 31 = 266 := by decide +kernel
private theorem root_w16ProjectionD8Device30_left : Nat.sqrt 266 = 16 := by decide +kernel
private theorem cm_w16ProjectionD8Device30_left : buildCMid 31 31 13 131 (nmin (100 + 1) 31) 0 = cML_w16ProjectionD8Device30_left := by decide +kernel
private theorem rl_w16ProjectionD8Device30_left : buildRInf 1 266 200 1 = rIL_w16ProjectionD8Device30_left := by decide +kernel
private theorem w16ProjectionD8Device30_left_0 : pluckerChunk 100 31 31 13 131 1 16 cML_w16ProjectionD8Device30_left rIL_w16ProjectionD8Device30_left 266 26 136 0 0 = (151928, 584268) := by decide +kernel
private theorem w16ProjectionD8Device30_left_1 : pluckerChunk 100 31 31 13 131 1 16 cML_w16ProjectionD8Device30_left rIL_w16ProjectionD8Device30_left 266 26 110 151928 584268 = (657779, 5688208) := by decide +kernel
private theorem w16ProjectionD8Device30_left_2 : pluckerChunk 100 31 31 13 131 1 16 cML_w16ProjectionD8Device30_left rIL_w16ProjectionD8Device30_left 266 26 84 657779 5688208 = (1024930, 17168485) := by decide +kernel
private theorem w16ProjectionD8Device30_left_3 : pluckerChunk 100 31 31 13 131 1 16 cML_w16ProjectionD8Device30_left rIL_w16ProjectionD8Device30_left 266 26 58 1024930 17168485 = (1212398, 27693502) := by decide +kernel
private theorem w16ProjectionD8Device30_left_4 : pluckerChunk 100 31 31 13 131 1 16 cML_w16ProjectionD8Device30_left rIL_w16ProjectionD8Device30_left 266 26 32 1212398 27693502 = (1246234, 30319254) := by decide +kernel
private theorem w16ProjectionD8Device30_left_5 : pluckerChunk 100 31 31 13 131 1 16 cML_w16ProjectionD8Device30_left rIL_w16ProjectionD8Device30_left 266 26 6 1246234 30319254 = (1246234, 30319254) := by decide +kernel
private theorem w16ProjectionD8Device30_left_6 : pluckerChunk 100 31 31 13 131 1 16 cML_w16ProjectionD8Device30_left rIL_w16ProjectionD8Device30_left 266 6 0 1246234 30319254 = (1246234, 30319254) := by decide +kernel
private theorem w16ProjectionD8Device30_left : pluckerUGFast 100 31 31 13 131 1 = (1246234, 30319254) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device30_left root_w16ProjectionD8Device30_left cm_w16ProjectionD8Device30_left rl_w16ProjectionD8Device30_left
  rw [show 31 + 131 = 26 + 136 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device30_left_0]
  rw [show 136 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device30_left_1]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device30_left_2]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device30_left_3]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device30_left_4]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device30_left_5]
  exact w16ProjectionD8Device30_left_6
theorem w16ProjectionD8Device30_ok : proved 2601 2750 w16ProjectionD8Device30 := by
  change skewCheck 2601 2750 199 1 ⟨73,100,31,31,13,4,56⟩ = true
  exact skewCheck_of_vals w16ProjectionD8Device30_count w16ProjectionD8Device30_rank w16ProjectionD8Device30_left w16ProjectionD8Device30_right (by decide +kernel)

def w16ProjectionD8Device31 : Device := ⟨⟨73,100,31,31,13,3,52⟩, 199, 1⟩
private theorem w16ProjectionD8Device31_count : triStatsFast 100 31 31 13 = (22743, 1307257, 449141) := by decide +kernel
private theorem w16ProjectionD8Device31_rank_0 : triRankChunk 73 31 31 13 70 31 0 = 270253 := by decide +kernel
private theorem w16ProjectionD8Device31_rank_1 : triRankChunk 73 31 31 13 31 0 270253 = 483585 := by decide +kernel
private theorem w16ProjectionD8Device31_rank : triRankFastB 73 100 31 31 13 = 483585 := by
  apply triRankFastB_of_chunk
  rw [show 100 + 1 = 70 + 31 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD8Device31_rank_0]
  exact w16ProjectionD8Device31_rank_1
private def cML_w16ProjectionD8Device31_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 188, 200, 211, 221, 230, 238, 245, 251, 256, 260, 263, 265]
private def rIL_w16ProjectionD8Device31_right : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254]
private theorem cMF_w16ProjectionD8Device31_right : cFastB 31 31 13 131 31 31 = 266 := by decide +kernel
private theorem root_w16ProjectionD8Device31_right : Nat.sqrt 266 = 16 := by decide +kernel
private theorem cm_w16ProjectionD8Device31_right : buildCMid 31 31 13 131 (nmin (100 + 1) 31) 0 = cML_w16ProjectionD8Device31_right := by decide +kernel
private theorem rl_w16ProjectionD8Device31_right : buildRInf 3 266 200 1 = rIL_w16ProjectionD8Device31_right := by decide +kernel
private theorem w16ProjectionD8Device31_right_0 : pluckerChunk 100 31 31 13 131 3 16 cML_w16ProjectionD8Device31_right rIL_w16ProjectionD8Device31_right 266 26 136 0 0 = (148470, 868020) := by decide +kernel
private theorem w16ProjectionD8Device31_right_1 : pluckerChunk 100 31 31 13 131 3 16 cML_w16ProjectionD8Device31_right rIL_w16ProjectionD8Device31_right 266 26 110 148470 868020 = (633725, 7198886) := by decide +kernel
private theorem w16ProjectionD8Device31_right_2 : pluckerChunk 100 31 31 13 131 3 16 cML_w16ProjectionD8Device31_right rIL_w16ProjectionD8Device31_right 266 26 84 633725 7198886 = (969930, 19208267) := by decide +kernel
private theorem w16ProjectionD8Device31_right_3 : pluckerChunk 100 31 31 13 131 3 16 cML_w16ProjectionD8Device31_right rIL_w16ProjectionD8Device31_right 266 26 58 969930 19208267 = (1126465, 28661724) := by decide +kernel
private theorem w16ProjectionD8Device31_right_4 : pluckerChunk 100 31 31 13 131 3 16 cML_w16ProjectionD8Device31_right rIL_w16ProjectionD8Device31_right 266 26 32 1126465 28661724 = (1144825, 30152914) := by decide +kernel
private theorem w16ProjectionD8Device31_right_5 : pluckerChunk 100 31 31 13 131 3 16 cML_w16ProjectionD8Device31_right rIL_w16ProjectionD8Device31_right 266 26 6 1144825 30152914 = (1144825, 30152914) := by decide +kernel
private theorem w16ProjectionD8Device31_right_6 : pluckerChunk 100 31 31 13 131 3 16 cML_w16ProjectionD8Device31_right rIL_w16ProjectionD8Device31_right 266 6 0 1144825 30152914 = (1144825, 30152914) := by decide +kernel
private theorem w16ProjectionD8Device31_right : pluckerUGFast 100 31 31 13 131 3 = (1144825, 30152914) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device31_right root_w16ProjectionD8Device31_right cm_w16ProjectionD8Device31_right rl_w16ProjectionD8Device31_right
  rw [show 31 + 131 = 26 + 136 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device31_right_0]
  rw [show 136 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device31_right_1]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device31_right_2]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device31_right_3]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device31_right_4]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device31_right_5]
  exact w16ProjectionD8Device31_right_6
private def cML_w16ProjectionD8Device31_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 188, 200, 211, 221, 230, 238, 245, 251, 256, 260, 263, 265]
private def rIL_w16ProjectionD8Device31_left : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253]
private theorem cMF_w16ProjectionD8Device31_left : cFastB 31 31 13 131 31 31 = 266 := by decide +kernel
private theorem root_w16ProjectionD8Device31_left : Nat.sqrt 266 = 16 := by decide +kernel
private theorem cm_w16ProjectionD8Device31_left : buildCMid 31 31 13 131 (nmin (100 + 1) 31) 0 = cML_w16ProjectionD8Device31_left := by decide +kernel
private theorem rl_w16ProjectionD8Device31_left : buildRInf 1 266 200 1 = rIL_w16ProjectionD8Device31_left := by decide +kernel
private theorem w16ProjectionD8Device31_left_0 : pluckerChunk 100 31 31 13 131 1 16 cML_w16ProjectionD8Device31_left rIL_w16ProjectionD8Device31_left 266 26 136 0 0 = (151928, 584268) := by decide +kernel
private theorem w16ProjectionD8Device31_left_1 : pluckerChunk 100 31 31 13 131 1 16 cML_w16ProjectionD8Device31_left rIL_w16ProjectionD8Device31_left 266 26 110 151928 584268 = (657779, 5688208) := by decide +kernel
private theorem w16ProjectionD8Device31_left_2 : pluckerChunk 100 31 31 13 131 1 16 cML_w16ProjectionD8Device31_left rIL_w16ProjectionD8Device31_left 266 26 84 657779 5688208 = (1024930, 17168485) := by decide +kernel
private theorem w16ProjectionD8Device31_left_3 : pluckerChunk 100 31 31 13 131 1 16 cML_w16ProjectionD8Device31_left rIL_w16ProjectionD8Device31_left 266 26 58 1024930 17168485 = (1212398, 27693502) := by decide +kernel
private theorem w16ProjectionD8Device31_left_4 : pluckerChunk 100 31 31 13 131 1 16 cML_w16ProjectionD8Device31_left rIL_w16ProjectionD8Device31_left 266 26 32 1212398 27693502 = (1246234, 30319254) := by decide +kernel
private theorem w16ProjectionD8Device31_left_5 : pluckerChunk 100 31 31 13 131 1 16 cML_w16ProjectionD8Device31_left rIL_w16ProjectionD8Device31_left 266 26 6 1246234 30319254 = (1246234, 30319254) := by decide +kernel
private theorem w16ProjectionD8Device31_left_6 : pluckerChunk 100 31 31 13 131 1 16 cML_w16ProjectionD8Device31_left rIL_w16ProjectionD8Device31_left 266 6 0 1246234 30319254 = (1246234, 30319254) := by decide +kernel
private theorem w16ProjectionD8Device31_left : pluckerUGFast 100 31 31 13 131 1 = (1246234, 30319254) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device31_left root_w16ProjectionD8Device31_left cm_w16ProjectionD8Device31_left rl_w16ProjectionD8Device31_left
  rw [show 31 + 131 = 26 + 136 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device31_left_0]
  rw [show 136 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device31_left_1]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device31_left_2]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device31_left_3]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device31_left_4]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device31_left_5]
  exact w16ProjectionD8Device31_left_6
theorem w16ProjectionD8Device31_ok : proved 2601 2750 w16ProjectionD8Device31 := by
  change skewCheck 2601 2750 199 1 ⟨73,100,31,31,13,3,52⟩ = true
  exact skewCheck_of_vals w16ProjectionD8Device31_count w16ProjectionD8Device31_rank w16ProjectionD8Device31_left w16ProjectionD8Device31_right (by decide +kernel)

def w16ProjectionD8Device32 : Device := ⟨⟨52,71,22,22,9,4,82⟩, 199, 1⟩
private theorem w16ProjectionD8Device32_count : triStatsFast 71 22 22 9 = (8540, 348425, 118875) := by decide +kernel
private theorem w16ProjectionD8Device32_rank_0 : triRankChunk 52 22 22 9 70 2 0 = 130391 := by decide +kernel
private theorem w16ProjectionD8Device32_rank_1 : triRankChunk 52 22 22 9 2 0 130391 = 130596 := by decide +kernel
private theorem w16ProjectionD8Device32_rank : triRankFastB 52 71 22 22 9 = 130596 := by
  apply triRankFastB_of_chunk
  rw [show 71 + 1 = 70 + 2 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD8Device32_rank_0]
  exact w16ProjectionD8Device32_rank_1
private def cML_w16ProjectionD8Device32_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 104, 112, 119, 125, 130, 134, 137, 139]
private def rIL_w16ProjectionD8Device32_right : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139]
private theorem cMF_w16ProjectionD8Device32_right : cFastB 22 22 9 93 22 22 = 140 := by decide +kernel
private theorem root_w16ProjectionD8Device32_right : Nat.sqrt 140 = 11 := by decide +kernel
private theorem cm_w16ProjectionD8Device32_right : buildCMid 22 22 9 93 (nmin (71 + 1) 22) 0 = cML_w16ProjectionD8Device32_right := by decide +kernel
private theorem rl_w16ProjectionD8Device32_right : buildRInf 4 140 200 1 = rIL_w16ProjectionD8Device32_right := by decide +kernel
private theorem w16ProjectionD8Device32_right_0 : pluckerChunk 71 22 22 9 93 4 11 cML_w16ProjectionD8Device32_right rIL_w16ProjectionD8Device32_right 140 26 89 0 0 = (91436, 657277) := by decide +kernel
private theorem w16ProjectionD8Device32_right_1 : pluckerChunk 71 22 22 9 93 4 11 cML_w16ProjectionD8Device32_right rIL_w16ProjectionD8Device32_right 140 26 63 91436 657277 = (231465, 3623168) := by decide +kernel
private theorem w16ProjectionD8Device32_right_2 : pluckerChunk 71 22 22 9 93 4 11 cML_w16ProjectionD8Device32_right rIL_w16ProjectionD8Device32_right 140 26 37 231465 3623168 = (277888, 5688185) := by decide +kernel
private theorem w16ProjectionD8Device32_right_3 : pluckerChunk 71 22 22 9 93 4 11 cML_w16ProjectionD8Device32_right rIL_w16ProjectionD8Device32_right 140 26 11 277888 5688185 = (278340, 5717399) := by decide +kernel
private theorem w16ProjectionD8Device32_right_4 : pluckerChunk 71 22 22 9 93 4 11 cML_w16ProjectionD8Device32_right rIL_w16ProjectionD8Device32_right 140 11 0 278340 5717399 = (278340, 5717399) := by decide +kernel
private theorem w16ProjectionD8Device32_right : pluckerUGFast 71 22 22 9 93 4 = (278340, 5717399) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device32_right root_w16ProjectionD8Device32_right cm_w16ProjectionD8Device32_right rl_w16ProjectionD8Device32_right
  rw [show 22 + 93 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device32_right_0]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device32_right_1]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device32_right_2]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device32_right_3]
  exact w16ProjectionD8Device32_right_4
private def cML_w16ProjectionD8Device32_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 104, 112, 119, 125, 130, 134, 137, 139]
private def rIL_w16ProjectionD8Device32_left : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129]
private theorem cMF_w16ProjectionD8Device32_left : cFastB 22 22 9 93 22 22 = 140 := by decide +kernel
private theorem root_w16ProjectionD8Device32_left : Nat.sqrt 140 = 11 := by decide +kernel
private theorem cm_w16ProjectionD8Device32_left : buildCMid 22 22 9 93 (nmin (71 + 1) 22) 0 = cML_w16ProjectionD8Device32_left := by decide +kernel
private theorem rl_w16ProjectionD8Device32_left : buildRInf 1 140 200 1 = rIL_w16ProjectionD8Device32_left := by decide +kernel
private theorem w16ProjectionD8Device32_left_0 : pluckerChunk 71 22 22 9 93 1 11 cML_w16ProjectionD8Device32_left rIL_w16ProjectionD8Device32_left 140 26 89 0 0 = (96571, 391940) := by decide +kernel
private theorem w16ProjectionD8Device32_left_1 : pluckerChunk 71 22 22 9 93 1 11 cML_w16ProjectionD8Device32_left rIL_w16ProjectionD8Device32_left 140 26 63 96571 391940 = (256208, 2948270) := by decide +kernel
private theorem w16ProjectionD8Device32_left_2 : pluckerChunk 71 22 22 9 93 1 11 cML_w16ProjectionD8Device32_left rIL_w16ProjectionD8Device32_left 140 26 37 256208 2948270 = (322824, 5586379) := by decide +kernel
private theorem w16ProjectionD8Device32_left_3 : pluckerChunk 71 22 22 9 93 1 11 cML_w16ProjectionD8Device32_left rIL_w16ProjectionD8Device32_left 140 26 11 322824 5586379 = (326533, 5805474) := by decide +kernel
private theorem w16ProjectionD8Device32_left_4 : pluckerChunk 71 22 22 9 93 1 11 cML_w16ProjectionD8Device32_left rIL_w16ProjectionD8Device32_left 140 11 0 326533 5805474 = (326533, 5805474) := by decide +kernel
private theorem w16ProjectionD8Device32_left : pluckerUGFast 71 22 22 9 93 1 = (326533, 5805474) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device32_left root_w16ProjectionD8Device32_left cm_w16ProjectionD8Device32_left rl_w16ProjectionD8Device32_left
  rw [show 22 + 93 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device32_left_0]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device32_left_1]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device32_left_2]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device32_left_3]
  exact w16ProjectionD8Device32_left_4
theorem w16ProjectionD8Device32_ok : proved 2601 2750 w16ProjectionD8Device32 := by
  change skewCheck 2601 2750 199 1 ⟨52,71,22,22,9,4,82⟩ = true
  exact skewCheck_of_vals w16ProjectionD8Device32_count w16ProjectionD8Device32_rank w16ProjectionD8Device32_left w16ProjectionD8Device32_right (by decide +kernel)

def w16ProjectionD8Device33 : Device := ⟨⟨52,71,22,22,9,3,69⟩, 199, 1⟩
private theorem w16ProjectionD8Device33_count : triStatsFast 71 22 22 9 = (8540, 348425, 118875) := by decide +kernel
private theorem w16ProjectionD8Device33_rank_0 : triRankChunk 52 22 22 9 70 2 0 = 130391 := by decide +kernel
private theorem w16ProjectionD8Device33_rank_1 : triRankChunk 52 22 22 9 2 0 130391 = 130596 := by decide +kernel
private theorem w16ProjectionD8Device33_rank : triRankFastB 52 71 22 22 9 = 130596 := by
  apply triRankFastB_of_chunk
  rw [show 71 + 1 = 70 + 2 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD8Device33_rank_0]
  exact w16ProjectionD8Device33_rank_1
private def cML_w16ProjectionD8Device33_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 104, 112, 119, 125, 130, 134, 137, 139]
private def rIL_w16ProjectionD8Device33_right : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138]
private theorem cMF_w16ProjectionD8Device33_right : cFastB 22 22 9 93 22 22 = 140 := by decide +kernel
private theorem root_w16ProjectionD8Device33_right : Nat.sqrt 140 = 11 := by decide +kernel
private theorem cm_w16ProjectionD8Device33_right : buildCMid 22 22 9 93 (nmin (71 + 1) 22) 0 = cML_w16ProjectionD8Device33_right := by decide +kernel
private theorem rl_w16ProjectionD8Device33_right : buildRInf 3 140 200 1 = rIL_w16ProjectionD8Device33_right := by decide +kernel
private theorem w16ProjectionD8Device33_right_0 : pluckerChunk 71 22 22 9 93 3 11 cML_w16ProjectionD8Device33_right rIL_w16ProjectionD8Device33_right 140 26 89 0 0 = (93133, 573112) := by decide +kernel
private theorem w16ProjectionD8Device33_right_1 : pluckerChunk 71 22 22 9 93 3 11 cML_w16ProjectionD8Device33_right rIL_w16ProjectionD8Device33_right 140 26 63 93133 573112 = (239000, 3436127) := by decide +kernel
private theorem w16ProjectionD8Device33_right_2 : pluckerChunk 71 22 22 9 93 3 11 cML_w16ProjectionD8Device33_right rIL_w16ProjectionD8Device33_right 140 26 37 239000 3436127 = (291191, 5685680) := by decide +kernel
private theorem w16ProjectionD8Device33_right_3 : pluckerChunk 71 22 22 9 93 3 11 cML_w16ProjectionD8Device33_right rIL_w16ProjectionD8Device33_right 140 26 11 291191 5685680 = (292225, 5750631) := by decide +kernel
private theorem w16ProjectionD8Device33_right_4 : pluckerChunk 71 22 22 9 93 3 11 cML_w16ProjectionD8Device33_right rIL_w16ProjectionD8Device33_right 140 11 0 292225 5750631 = (292225, 5750631) := by decide +kernel
private theorem w16ProjectionD8Device33_right : pluckerUGFast 71 22 22 9 93 3 = (292225, 5750631) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device33_right root_w16ProjectionD8Device33_right cm_w16ProjectionD8Device33_right rl_w16ProjectionD8Device33_right
  rw [show 22 + 93 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device33_right_0]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device33_right_1]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device33_right_2]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device33_right_3]
  exact w16ProjectionD8Device33_right_4
private def cML_w16ProjectionD8Device33_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 104, 112, 119, 125, 130, 134, 137, 139]
private def rIL_w16ProjectionD8Device33_left : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129]
private theorem cMF_w16ProjectionD8Device33_left : cFastB 22 22 9 93 22 22 = 140 := by decide +kernel
private theorem root_w16ProjectionD8Device33_left : Nat.sqrt 140 = 11 := by decide +kernel
private theorem cm_w16ProjectionD8Device33_left : buildCMid 22 22 9 93 (nmin (71 + 1) 22) 0 = cML_w16ProjectionD8Device33_left := by decide +kernel
private theorem rl_w16ProjectionD8Device33_left : buildRInf 1 140 200 1 = rIL_w16ProjectionD8Device33_left := by decide +kernel
private theorem w16ProjectionD8Device33_left_0 : pluckerChunk 71 22 22 9 93 1 11 cML_w16ProjectionD8Device33_left rIL_w16ProjectionD8Device33_left 140 26 89 0 0 = (96571, 391940) := by decide +kernel
private theorem w16ProjectionD8Device33_left_1 : pluckerChunk 71 22 22 9 93 1 11 cML_w16ProjectionD8Device33_left rIL_w16ProjectionD8Device33_left 140 26 63 96571 391940 = (256208, 2948270) := by decide +kernel
private theorem w16ProjectionD8Device33_left_2 : pluckerChunk 71 22 22 9 93 1 11 cML_w16ProjectionD8Device33_left rIL_w16ProjectionD8Device33_left 140 26 37 256208 2948270 = (322824, 5586379) := by decide +kernel
private theorem w16ProjectionD8Device33_left_3 : pluckerChunk 71 22 22 9 93 1 11 cML_w16ProjectionD8Device33_left rIL_w16ProjectionD8Device33_left 140 26 11 322824 5586379 = (326533, 5805474) := by decide +kernel
private theorem w16ProjectionD8Device33_left_4 : pluckerChunk 71 22 22 9 93 1 11 cML_w16ProjectionD8Device33_left rIL_w16ProjectionD8Device33_left 140 11 0 326533 5805474 = (326533, 5805474) := by decide +kernel
private theorem w16ProjectionD8Device33_left : pluckerUGFast 71 22 22 9 93 1 = (326533, 5805474) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device33_left root_w16ProjectionD8Device33_left cm_w16ProjectionD8Device33_left rl_w16ProjectionD8Device33_left
  rw [show 22 + 93 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device33_left_0]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device33_left_1]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device33_left_2]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device33_left_3]
  exact w16ProjectionD8Device33_left_4
theorem w16ProjectionD8Device33_ok : proved 2601 2750 w16ProjectionD8Device33 := by
  change skewCheck 2601 2750 199 1 ⟨52,71,22,22,9,3,69⟩ = true
  exact skewCheck_of_vals w16ProjectionD8Device33_count w16ProjectionD8Device33_rank w16ProjectionD8Device33_left w16ProjectionD8Device33_right (by decide +kernel)

def w16ProjectionD8Device34 : Device := ⟨⟨52,71,21,21,8,4,94⟩, 199, 1⟩
private theorem w16ProjectionD8Device34_count : triStatsFast 71 21 21 8 = (7749, 314328, 102093) := by decide +kernel
private theorem w16ProjectionD8Device34_rank_0 : triRankChunk 52 21 21 8 70 2 0 = 119269 := by decide +kernel
private theorem w16ProjectionD8Device34_rank_1 : triRankChunk 52 21 21 8 2 0 119269 = 119474 := by decide +kernel
private theorem w16ProjectionD8Device34_rank : triRankFastB 52 71 21 21 8 = 119474 := by
  apply triRankFastB_of_chunk
  rw [show 71 + 1 = 70 + 2 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD8Device34_rank_0]
  exact w16ProjectionD8Device34_rank_1
private def cML_w16ProjectionD8Device34_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_w16ProjectionD8Device34_right : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114]
private theorem cMF_w16ProjectionD8Device34_right : cFastB 21 21 8 92 21 21 = 126 := by decide +kernel
private theorem root_w16ProjectionD8Device34_right : Nat.sqrt 126 = 11 := by decide +kernel
private theorem cm_w16ProjectionD8Device34_right : buildCMid 21 21 8 92 (nmin (71 + 1) 21) 0 = cML_w16ProjectionD8Device34_right := by decide +kernel
private theorem rl_w16ProjectionD8Device34_right : buildRInf 4 126 200 1 = rIL_w16ProjectionD8Device34_right := by decide +kernel
private theorem w16ProjectionD8Device34_right_0 : pluckerChunk 71 21 21 8 92 4 11 cML_w16ProjectionD8Device34_right rIL_w16ProjectionD8Device34_right 126 26 87 0 0 = (87738, 650401) := by decide +kernel
private theorem w16ProjectionD8Device34_right_1 : pluckerChunk 71 21 21 8 92 4 11 cML_w16ProjectionD8Device34_right rIL_w16ProjectionD8Device34_right 126 26 61 87738 650401 = (211666, 3412402) := by decide +kernel
private theorem w16ProjectionD8Device34_right_2 : pluckerChunk 71 21 21 8 92 4 11 cML_w16ProjectionD8Device34_right rIL_w16ProjectionD8Device34_right 126 26 35 211666 3412402 = (251329, 5216691) := by decide +kernel
private theorem w16ProjectionD8Device34_right_3 : pluckerChunk 71 21 21 8 92 4 11 cML_w16ProjectionD8Device34_right rIL_w16ProjectionD8Device34_right 126 26 9 251329 5216691 = (251565, 5232228) := by decide +kernel
private theorem w16ProjectionD8Device34_right_4 : pluckerChunk 71 21 21 8 92 4 11 cML_w16ProjectionD8Device34_right rIL_w16ProjectionD8Device34_right 126 9 0 251565 5232228 = (251565, 5232228) := by decide +kernel
private theorem w16ProjectionD8Device34_right : pluckerUGFast 71 21 21 8 92 4 = (251565, 5232228) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device34_right root_w16ProjectionD8Device34_right cm_w16ProjectionD8Device34_right rl_w16ProjectionD8Device34_right
  rw [show 21 + 92 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device34_right_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device34_right_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device34_right_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device34_right_3]
  exact w16ProjectionD8Device34_right_4
private def cML_w16ProjectionD8Device34_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_w16ProjectionD8Device34_left : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118]
private theorem cMF_w16ProjectionD8Device34_left : cFastB 21 21 8 92 21 21 = 126 := by decide +kernel
private theorem root_w16ProjectionD8Device34_left : Nat.sqrt 126 = 11 := by decide +kernel
private theorem cm_w16ProjectionD8Device34_left : buildCMid 21 21 8 92 (nmin (71 + 1) 21) 0 = cML_w16ProjectionD8Device34_left := by decide +kernel
private theorem rl_w16ProjectionD8Device34_left : buildRInf 1 126 200 1 = rIL_w16ProjectionD8Device34_left := by decide +kernel
private theorem w16ProjectionD8Device34_left_0 : pluckerChunk 71 21 21 8 92 1 11 cML_w16ProjectionD8Device34_left rIL_w16ProjectionD8Device34_left 126 26 87 0 0 = (92790, 390879) := by decide +kernel
private theorem w16ProjectionD8Device34_left_1 : pluckerChunk 71 21 21 8 92 1 11 cML_w16ProjectionD8Device34_left rIL_w16ProjectionD8Device34_left 126 26 61 92790 390879 = (234355, 2810594) := by decide +kernel
private theorem w16ProjectionD8Device34_left_2 : pluckerChunk 71 21 21 8 92 1 11 cML_w16ProjectionD8Device34_left rIL_w16ProjectionD8Device34_left 126 26 35 234355 2810594 = (291767, 5152165) := by decide +kernel
private theorem w16ProjectionD8Device34_left_3 : pluckerChunk 71 21 21 8 92 1 11 cML_w16ProjectionD8Device34_left rIL_w16ProjectionD8Device34_left 126 26 9 291767 5152165 = (294420, 5311785) := by decide +kernel
private theorem w16ProjectionD8Device34_left_4 : pluckerChunk 71 21 21 8 92 1 11 cML_w16ProjectionD8Device34_left rIL_w16ProjectionD8Device34_left 126 9 0 294420 5311785 = (294420, 5311785) := by decide +kernel
private theorem w16ProjectionD8Device34_left : pluckerUGFast 71 21 21 8 92 1 = (294420, 5311785) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device34_left root_w16ProjectionD8Device34_left cm_w16ProjectionD8Device34_left rl_w16ProjectionD8Device34_left
  rw [show 21 + 92 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device34_left_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device34_left_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device34_left_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device34_left_3]
  exact w16ProjectionD8Device34_left_4
theorem w16ProjectionD8Device34_ok : proved 2601 2750 w16ProjectionD8Device34 := by
  change skewCheck 2601 2750 199 1 ⟨52,71,21,21,8,4,94⟩ = true
  exact skewCheck_of_vals w16ProjectionD8Device34_count w16ProjectionD8Device34_rank w16ProjectionD8Device34_left w16ProjectionD8Device34_right (by decide +kernel)

def w16ProjectionD8Device35 : Device := ⟨⟨51,70,21,21,8,3,79⟩, 199, 1⟩
private theorem w16ProjectionD8Device35_count : triStatsFast 70 21 21 8 = (7623, 305382, 100386) := by decide +kernel
private theorem w16ProjectionD8Device35_rank_0 : triRankChunk 51 21 21 8 70 1 0 = 114194 := by decide +kernel
private theorem w16ProjectionD8Device35_rank_1 : triRankChunk 51 21 21 8 1 0 114194 = 114245 := by decide +kernel
private theorem w16ProjectionD8Device35_rank : triRankFastB 51 70 21 21 8 = 114245 := by
  apply triRankFastB_of_chunk
  rw [show 70 + 1 = 70 + 1 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD8Device35_rank_0]
  exact w16ProjectionD8Device35_rank_1
private def cML_w16ProjectionD8Device35_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_w16ProjectionD8Device35_right : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114]
private theorem cMF_w16ProjectionD8Device35_right : cFastB 21 21 8 91 21 21 = 126 := by decide +kernel
private theorem root_w16ProjectionD8Device35_right : Nat.sqrt 126 = 11 := by decide +kernel
private theorem cm_w16ProjectionD8Device35_right : buildCMid 21 21 8 91 (nmin (70 + 1) 21) 0 = cML_w16ProjectionD8Device35_right := by decide +kernel
private theorem rl_w16ProjectionD8Device35_right : buildRInf 3 126 200 1 = rIL_w16ProjectionD8Device35_right := by decide +kernel
private theorem w16ProjectionD8Device35_right_0 : pluckerChunk 70 21 21 8 91 3 11 cML_w16ProjectionD8Device35_right rIL_w16ProjectionD8Device35_right 126 26 86 0 0 = (87830, 558614) := by decide +kernel
private theorem w16ProjectionD8Device35_right_1 : pluckerChunk 70 21 21 8 91 3 11 cML_w16ProjectionD8Device35_right rIL_w16ProjectionD8Device35_right 126 26 60 87830 558614 = (213675, 3164796) := by decide +kernel
private theorem w16ProjectionD8Device35_right_2 : pluckerChunk 70 21 21 8 91 3 11 cML_w16ProjectionD8Device35_right rIL_w16ProjectionD8Device35_right 126 26 34 213675 3164796 = (255310, 4994927) := by decide +kernel
private theorem w16ProjectionD8Device35_right_3 : pluckerChunk 70 21 21 8 91 3 11 cML_w16ProjectionD8Device35_right rIL_w16ProjectionD8Device35_right 126 26 8 255310 4994927 = (255706, 5020240) := by decide +kernel
private theorem w16ProjectionD8Device35_right_4 : pluckerChunk 70 21 21 8 91 3 11 cML_w16ProjectionD8Device35_right rIL_w16ProjectionD8Device35_right 126 8 0 255706 5020240 = (255706, 5020240) := by decide +kernel
private theorem w16ProjectionD8Device35_right : pluckerUGFast 70 21 21 8 91 3 = (255706, 5020240) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device35_right root_w16ProjectionD8Device35_right cm_w16ProjectionD8Device35_right rl_w16ProjectionD8Device35_right
  rw [show 21 + 91 = 26 + 86 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device35_right_0]
  rw [show 86 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device35_right_1]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device35_right_2]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device35_right_3]
  exact w16ProjectionD8Device35_right_4
private def cML_w16ProjectionD8Device35_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_w16ProjectionD8Device35_left : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118]
private theorem cMF_w16ProjectionD8Device35_left : cFastB 21 21 8 91 21 21 = 126 := by decide +kernel
private theorem root_w16ProjectionD8Device35_left : Nat.sqrt 126 = 11 := by decide +kernel
private theorem cm_w16ProjectionD8Device35_left : buildCMid 21 21 8 91 (nmin (70 + 1) 21) 0 = cML_w16ProjectionD8Device35_left := by decide +kernel
private theorem rl_w16ProjectionD8Device35_left : buildRInf 1 126 200 1 = rIL_w16ProjectionD8Device35_left := by decide +kernel
private theorem w16ProjectionD8Device35_left_0 : pluckerChunk 70 21 21 8 91 1 11 cML_w16ProjectionD8Device35_left rIL_w16ProjectionD8Device35_left 126 26 86 0 0 = (91221, 384288) := by decide +kernel
private theorem w16ProjectionD8Device35_left_1 : pluckerChunk 70 21 21 8 91 1 11 cML_w16ProjectionD8Device35_left rIL_w16ProjectionD8Device35_left 126 26 60 91221 384288 = (229510, 2744094) := by decide +kernel
private theorem w16ProjectionD8Device35_left_2 : pluckerChunk 70 21 21 8 91 1 11 cML_w16ProjectionD8Device35_left rIL_w16ProjectionD8Device35_left 126 26 34 229510 2744094 = (283744, 4946877) := by decide +kernel
private theorem w16ProjectionD8Device35_left_3 : pluckerChunk 70 21 21 8 91 1 11 cML_w16ProjectionD8Device35_left rIL_w16ProjectionD8Device35_left 126 26 8 283744 4946877 = (285799, 5070101) := by decide +kernel
private theorem w16ProjectionD8Device35_left_4 : pluckerChunk 70 21 21 8 91 1 11 cML_w16ProjectionD8Device35_left rIL_w16ProjectionD8Device35_left 126 8 0 285799 5070101 = (285799, 5070101) := by decide +kernel
private theorem w16ProjectionD8Device35_left : pluckerUGFast 70 21 21 8 91 1 = (285799, 5070101) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device35_left root_w16ProjectionD8Device35_left cm_w16ProjectionD8Device35_left rl_w16ProjectionD8Device35_left
  rw [show 21 + 91 = 26 + 86 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device35_left_0]
  rw [show 86 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device35_left_1]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device35_left_2]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device35_left_3]
  exact w16ProjectionD8Device35_left_4
theorem w16ProjectionD8Device35_ok : proved 2601 2750 w16ProjectionD8Device35 := by
  change skewCheck 2601 2750 199 1 ⟨51,70,21,21,8,3,79⟩ = true
  exact skewCheck_of_vals w16ProjectionD8Device35_count w16ProjectionD8Device35_rank w16ProjectionD8Device35_left w16ProjectionD8Device35_right (by decide +kernel)


end Koala7039.Projection

end BundlePiece4

section BundlePiece5

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

def w16ProjectionD8Device36 : Device := ⟨⟨51,70,20,20,8,4,104⟩, 199, 1⟩
private theorem w16ProjectionD8Device36_count : triStatsFast 70 20 20 8 = (7137, 284271, 90180) := by decide +kernel
private theorem w16ProjectionD8Device36_rank_0 : triRankChunk 51 20 20 8 70 1 0 = 107751 := by decide +kernel
private theorem w16ProjectionD8Device36_rank_1 : triRankChunk 51 20 20 8 1 0 107751 = 107802 := by decide +kernel
private theorem w16ProjectionD8Device36_rank : triRankFastB 51 70 20 20 8 = 107802 := by
  apply triRankFastB_of_chunk
  rw [show 70 + 1 = 70 + 1 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD8Device36_rank_0]
  exact w16ProjectionD8Device36_rank_1
private def cML_w16ProjectionD8Device36_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 89, 96, 102, 107, 111, 114, 116]
private def rIL_w16ProjectionD8Device36_right : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114]
private theorem cMF_w16ProjectionD8Device36_right : cFastB 20 20 8 90 20 20 = 117 := by decide +kernel
private theorem root_w16ProjectionD8Device36_right : Nat.sqrt 117 = 10 := by decide +kernel
private theorem cm_w16ProjectionD8Device36_right : buildCMid 20 20 8 90 (nmin (70 + 1) 20) 0 = cML_w16ProjectionD8Device36_right := by decide +kernel
private theorem rl_w16ProjectionD8Device36_right : buildRInf 4 117 200 1 = rIL_w16ProjectionD8Device36_right := by decide +kernel
private theorem w16ProjectionD8Device36_right_0 : pluckerChunk 70 20 20 8 90 4 10 cML_w16ProjectionD8Device36_right rIL_w16ProjectionD8Device36_right 117 26 84 0 0 = (83750, 636306) := by decide +kernel
private theorem w16ProjectionD8Device36_right_1 : pluckerChunk 70 20 20 8 90 4 10 cML_w16ProjectionD8Device36_right rIL_w16ProjectionD8Device36_right 117 26 58 83750 636306 = (194498, 3198585) := by decide +kernel
private theorem w16ProjectionD8Device36_right_2 : pluckerChunk 70 20 20 8 90 4 10 cML_w16ProjectionD8Device36_right rIL_w16ProjectionD8Device36_right 117 26 32 194498 3198585 = (227349, 4709593) := by decide +kernel
private theorem w16ProjectionD8Device36_right_3 : pluckerChunk 70 20 20 8 90 4 10 cML_w16ProjectionD8Device36_right rIL_w16ProjectionD8Device36_right 117 26 6 227349 4709593 = (227414, 4713928) := by decide +kernel
private theorem w16ProjectionD8Device36_right_4 : pluckerChunk 70 20 20 8 90 4 10 cML_w16ProjectionD8Device36_right rIL_w16ProjectionD8Device36_right 117 6 0 227414 4713928 = (227414, 4713928) := by decide +kernel
private theorem w16ProjectionD8Device36_right : pluckerUGFast 70 20 20 8 90 4 = (227414, 4713928) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device36_right root_w16ProjectionD8Device36_right cm_w16ProjectionD8Device36_right rl_w16ProjectionD8Device36_right
  rw [show 20 + 90 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device36_right_0]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device36_right_1]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device36_right_2]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device36_right_3]
  exact w16ProjectionD8Device36_right_4
private def cML_w16ProjectionD8Device36_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 89, 96, 102, 107, 111, 114, 116]
private def rIL_w16ProjectionD8Device36_left : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107]
private theorem cMF_w16ProjectionD8Device36_left : cFastB 20 20 8 90 20 20 = 117 := by decide +kernel
private theorem root_w16ProjectionD8Device36_left : Nat.sqrt 117 = 10 := by decide +kernel
private theorem cm_w16ProjectionD8Device36_left : buildCMid 20 20 8 90 (nmin (70 + 1) 20) 0 = cML_w16ProjectionD8Device36_left := by decide +kernel
private theorem rl_w16ProjectionD8Device36_left : buildRInf 1 117 200 1 = rIL_w16ProjectionD8Device36_left := by decide +kernel
private theorem w16ProjectionD8Device36_left_0 : pluckerChunk 70 20 20 8 90 1 10 cML_w16ProjectionD8Device36_left rIL_w16ProjectionD8Device36_left 117 26 84 0 0 = (88791, 383590) := by decide +kernel
private theorem w16ProjectionD8Device36_left_1 : pluckerChunk 70 20 20 8 90 1 10 cML_w16ProjectionD8Device36_left rIL_w16ProjectionD8Device36_left 117 26 58 88791 383590 = (215885, 2662485) := by decide +kernel
private theorem w16ProjectionD8Device36_left_2 : pluckerChunk 70 20 20 8 90 1 10 cML_w16ProjectionD8Device36_left rIL_w16ProjectionD8Device36_left 117 26 32 215885 2662485 = (264646, 4687751) := by decide +kernel
private theorem w16ProjectionD8Device36_left_3 : pluckerChunk 70 20 20 8 90 1 10 cML_w16ProjectionD8Device36_left rIL_w16ProjectionD8Device36_left 117 26 6 264646 4687751 = (266216, 4783122) := by decide +kernel
private theorem w16ProjectionD8Device36_left_4 : pluckerChunk 70 20 20 8 90 1 10 cML_w16ProjectionD8Device36_left rIL_w16ProjectionD8Device36_left 117 6 0 266216 4783122 = (266216, 4783122) := by decide +kernel
private theorem w16ProjectionD8Device36_left : pluckerUGFast 70 20 20 8 90 1 = (266216, 4783122) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device36_left root_w16ProjectionD8Device36_left cm_w16ProjectionD8Device36_left rl_w16ProjectionD8Device36_left
  rw [show 20 + 90 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device36_left_0]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device36_left_1]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device36_left_2]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device36_left_3]
  exact w16ProjectionD8Device36_left_4
theorem w16ProjectionD8Device36_ok : proved 2601 2750 w16ProjectionD8Device36 := by
  change skewCheck 2601 2750 199 1 ⟨51,70,20,20,8,4,104⟩ = true
  exact skewCheck_of_vals w16ProjectionD8Device36_count w16ProjectionD8Device36_rank w16ProjectionD8Device36_left w16ProjectionD8Device36_right (by decide +kernel)

def w16ProjectionD8Device37 : Device := ⟨⟨51,70,20,20,8,3,84⟩, 199, 1⟩
private theorem w16ProjectionD8Device37_count : triStatsFast 70 20 20 8 = (7137, 284271, 90180) := by decide +kernel
private theorem w16ProjectionD8Device37_rank_0 : triRankChunk 51 20 20 8 70 1 0 = 107751 := by decide +kernel
private theorem w16ProjectionD8Device37_rank_1 : triRankChunk 51 20 20 8 1 0 107751 = 107802 := by decide +kernel
private theorem w16ProjectionD8Device37_rank : triRankFastB 51 70 20 20 8 = 107802 := by
  apply triRankFastB_of_chunk
  rw [show 70 + 1 = 70 + 1 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD8Device37_rank_0]
  exact w16ProjectionD8Device37_rank_1
private def cML_w16ProjectionD8Device37_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 89, 96, 102, 107, 111, 114, 116]
private def rIL_w16ProjectionD8Device37_right : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114]
private theorem cMF_w16ProjectionD8Device37_right : cFastB 20 20 8 90 20 20 = 117 := by decide +kernel
private theorem root_w16ProjectionD8Device37_right : Nat.sqrt 117 = 10 := by decide +kernel
private theorem cm_w16ProjectionD8Device37_right : buildCMid 20 20 8 90 (nmin (70 + 1) 20) 0 = cML_w16ProjectionD8Device37_right := by decide +kernel
private theorem rl_w16ProjectionD8Device37_right : buildRInf 3 117 200 1 = rIL_w16ProjectionD8Device37_right := by decide +kernel
private theorem w16ProjectionD8Device37_right_0 : pluckerChunk 70 20 20 8 90 3 10 cML_w16ProjectionD8Device37_right rIL_w16ProjectionD8Device37_right 117 26 84 0 0 = (85402, 557050) := by decide +kernel
private theorem w16ProjectionD8Device37_right_1 : pluckerChunk 70 20 20 8 90 3 10 cML_w16ProjectionD8Device37_right rIL_w16ProjectionD8Device37_right 117 26 58 85402 557050 = (200929, 3052802) := by decide +kernel
private theorem w16ProjectionD8Device37_right_2 : pluckerChunk 70 20 20 8 90 3 10 cML_w16ProjectionD8Device37_right rIL_w16ProjectionD8Device37_right 117 26 32 200929 3052802 = (238235, 4722665) := by decide +kernel
private theorem w16ProjectionD8Device37_right_3 : pluckerChunk 70 20 20 8 90 3 10 cML_w16ProjectionD8Device37_right rIL_w16ProjectionD8Device37_right 117 26 6 238235 4722665 = (238496, 4739551) := by decide +kernel
private theorem w16ProjectionD8Device37_right_4 : pluckerChunk 70 20 20 8 90 3 10 cML_w16ProjectionD8Device37_right rIL_w16ProjectionD8Device37_right 117 6 0 238496 4739551 = (238496, 4739551) := by decide +kernel
private theorem w16ProjectionD8Device37_right : pluckerUGFast 70 20 20 8 90 3 = (238496, 4739551) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device37_right root_w16ProjectionD8Device37_right cm_w16ProjectionD8Device37_right rl_w16ProjectionD8Device37_right
  rw [show 20 + 90 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device37_right_0]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device37_right_1]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device37_right_2]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device37_right_3]
  exact w16ProjectionD8Device37_right_4
private def cML_w16ProjectionD8Device37_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 89, 96, 102, 107, 111, 114, 116]
private def rIL_w16ProjectionD8Device37_left : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107]
private theorem cMF_w16ProjectionD8Device37_left : cFastB 20 20 8 90 20 20 = 117 := by decide +kernel
private theorem root_w16ProjectionD8Device37_left : Nat.sqrt 117 = 10 := by decide +kernel
private theorem cm_w16ProjectionD8Device37_left : buildCMid 20 20 8 90 (nmin (70 + 1) 20) 0 = cML_w16ProjectionD8Device37_left := by decide +kernel
private theorem rl_w16ProjectionD8Device37_left : buildRInf 1 117 200 1 = rIL_w16ProjectionD8Device37_left := by decide +kernel
private theorem w16ProjectionD8Device37_left_0 : pluckerChunk 70 20 20 8 90 1 10 cML_w16ProjectionD8Device37_left rIL_w16ProjectionD8Device37_left 117 26 84 0 0 = (88791, 383590) := by decide +kernel
private theorem w16ProjectionD8Device37_left_1 : pluckerChunk 70 20 20 8 90 1 10 cML_w16ProjectionD8Device37_left rIL_w16ProjectionD8Device37_left 117 26 58 88791 383590 = (215885, 2662485) := by decide +kernel
private theorem w16ProjectionD8Device37_left_2 : pluckerChunk 70 20 20 8 90 1 10 cML_w16ProjectionD8Device37_left rIL_w16ProjectionD8Device37_left 117 26 32 215885 2662485 = (264646, 4687751) := by decide +kernel
private theorem w16ProjectionD8Device37_left_3 : pluckerChunk 70 20 20 8 90 1 10 cML_w16ProjectionD8Device37_left rIL_w16ProjectionD8Device37_left 117 26 6 264646 4687751 = (266216, 4783122) := by decide +kernel
private theorem w16ProjectionD8Device37_left_4 : pluckerChunk 70 20 20 8 90 1 10 cML_w16ProjectionD8Device37_left rIL_w16ProjectionD8Device37_left 117 6 0 266216 4783122 = (266216, 4783122) := by decide +kernel
private theorem w16ProjectionD8Device37_left : pluckerUGFast 70 20 20 8 90 1 = (266216, 4783122) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device37_left root_w16ProjectionD8Device37_left cm_w16ProjectionD8Device37_left rl_w16ProjectionD8Device37_left
  rw [show 20 + 90 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device37_left_0]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device37_left_1]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device37_left_2]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device37_left_3]
  exact w16ProjectionD8Device37_left_4
theorem w16ProjectionD8Device37_ok : proved 2601 2750 w16ProjectionD8Device37 := by
  change skewCheck 2601 2750 199 1 ⟨51,70,20,20,8,3,84⟩ = true
  exact skewCheck_of_vals w16ProjectionD8Device37_count w16ProjectionD8Device37_rank w16ProjectionD8Device37_left w16ProjectionD8Device37_right (by decide +kernel)

def w16ProjectionD8Device38 : Device := ⟨⟨51,70,20,20,8,2,69⟩, 199, 1⟩
private theorem w16ProjectionD8Device38_count : triStatsFast 70 20 20 8 = (7137, 284271, 90180) := by decide +kernel
private theorem w16ProjectionD8Device38_rank_0 : triRankChunk 51 20 20 8 70 1 0 = 107751 := by decide +kernel
private theorem w16ProjectionD8Device38_rank_1 : triRankChunk 51 20 20 8 1 0 107751 = 107802 := by decide +kernel
private theorem w16ProjectionD8Device38_rank : triRankFastB 51 70 20 20 8 = 107802 := by
  apply triRankFastB_of_chunk
  rw [show 70 + 1 = 70 + 1 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD8Device38_rank_0]
  exact w16ProjectionD8Device38_rank_1
private def cML_w16ProjectionD8Device38_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 89, 96, 102, 107, 111, 114, 116]
private def rIL_w16ProjectionD8Device38_right : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112]
private theorem cMF_w16ProjectionD8Device38_right : cFastB 20 20 8 90 20 20 = 117 := by decide +kernel
private theorem root_w16ProjectionD8Device38_right : Nat.sqrt 117 = 10 := by decide +kernel
private theorem cm_w16ProjectionD8Device38_right : buildCMid 20 20 8 90 (nmin (70 + 1) 20) 0 = cML_w16ProjectionD8Device38_right := by decide +kernel
private theorem rl_w16ProjectionD8Device38_right : buildRInf 2 117 200 1 = rIL_w16ProjectionD8Device38_right := by decide +kernel
private theorem w16ProjectionD8Device38_right_0 : pluckerChunk 70 20 20 8 90 2 10 cML_w16ProjectionD8Device38_right rIL_w16ProjectionD8Device38_right 117 26 84 0 0 = (87080, 472988) := by decide +kernel
private theorem w16ProjectionD8Device38_right_1 : pluckerChunk 70 20 20 8 90 2 10 cML_w16ProjectionD8Device38_right rIL_w16ProjectionD8Device38_right 117 26 58 87080 472988 = (208010, 2877208) := by decide +kernel
private theorem w16ProjectionD8Device38_right_2 : pluckerChunk 70 20 20 8 90 2 10 cML_w16ProjectionD8Device38_right rIL_w16ProjectionD8Device38_right 117 26 32 208010 2877208 = (250564, 4719518) := by decide +kernel
private theorem w16ProjectionD8Device38_right_3 : pluckerChunk 70 20 20 8 90 2 10 cML_w16ProjectionD8Device38_right rIL_w16ProjectionD8Device38_right 117 26 6 250564 4719518 = (251274, 4764054) := by decide +kernel
private theorem w16ProjectionD8Device38_right_4 : pluckerChunk 70 20 20 8 90 2 10 cML_w16ProjectionD8Device38_right rIL_w16ProjectionD8Device38_right 117 6 0 251274 4764054 = (251274, 4764054) := by decide +kernel
private theorem w16ProjectionD8Device38_right : pluckerUGFast 70 20 20 8 90 2 = (251274, 4764054) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device38_right root_w16ProjectionD8Device38_right cm_w16ProjectionD8Device38_right rl_w16ProjectionD8Device38_right
  rw [show 20 + 90 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device38_right_0]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device38_right_1]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device38_right_2]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device38_right_3]
  exact w16ProjectionD8Device38_right_4
private def cML_w16ProjectionD8Device38_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 89, 96, 102, 107, 111, 114, 116]
private def rIL_w16ProjectionD8Device38_left : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107]
private theorem cMF_w16ProjectionD8Device38_left : cFastB 20 20 8 90 20 20 = 117 := by decide +kernel
private theorem root_w16ProjectionD8Device38_left : Nat.sqrt 117 = 10 := by decide +kernel
private theorem cm_w16ProjectionD8Device38_left : buildCMid 20 20 8 90 (nmin (70 + 1) 20) 0 = cML_w16ProjectionD8Device38_left := by decide +kernel
private theorem rl_w16ProjectionD8Device38_left : buildRInf 1 117 200 1 = rIL_w16ProjectionD8Device38_left := by decide +kernel
private theorem w16ProjectionD8Device38_left_0 : pluckerChunk 70 20 20 8 90 1 10 cML_w16ProjectionD8Device38_left rIL_w16ProjectionD8Device38_left 117 26 84 0 0 = (88791, 383590) := by decide +kernel
private theorem w16ProjectionD8Device38_left_1 : pluckerChunk 70 20 20 8 90 1 10 cML_w16ProjectionD8Device38_left rIL_w16ProjectionD8Device38_left 117 26 58 88791 383590 = (215885, 2662485) := by decide +kernel
private theorem w16ProjectionD8Device38_left_2 : pluckerChunk 70 20 20 8 90 1 10 cML_w16ProjectionD8Device38_left rIL_w16ProjectionD8Device38_left 117 26 32 215885 2662485 = (264646, 4687751) := by decide +kernel
private theorem w16ProjectionD8Device38_left_3 : pluckerChunk 70 20 20 8 90 1 10 cML_w16ProjectionD8Device38_left rIL_w16ProjectionD8Device38_left 117 26 6 264646 4687751 = (266216, 4783122) := by decide +kernel
private theorem w16ProjectionD8Device38_left_4 : pluckerChunk 70 20 20 8 90 1 10 cML_w16ProjectionD8Device38_left rIL_w16ProjectionD8Device38_left 117 6 0 266216 4783122 = (266216, 4783122) := by decide +kernel
private theorem w16ProjectionD8Device38_left : pluckerUGFast 70 20 20 8 90 1 = (266216, 4783122) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device38_left root_w16ProjectionD8Device38_left cm_w16ProjectionD8Device38_left rl_w16ProjectionD8Device38_left
  rw [show 20 + 90 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device38_left_0]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device38_left_1]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device38_left_2]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device38_left_3]
  exact w16ProjectionD8Device38_left_4
theorem w16ProjectionD8Device38_ok : proved 2601 2750 w16ProjectionD8Device38 := by
  change skewCheck 2601 2750 199 1 ⟨51,70,20,20,8,2,69⟩ = true
  exact skewCheck_of_vals w16ProjectionD8Device38_count w16ProjectionD8Device38_rank w16ProjectionD8Device38_left w16ProjectionD8Device38_right (by decide +kernel)

def w16ProjectionD8Device39 : Device := ⟨⟨47,64,19,19,8,2,74⟩, 199, 1⟩
private theorem w16ProjectionD8Device39_count : triStatsFast 64 19 19 8 = (5994, 219276, 72252) := by decide +kernel
private theorem w16ProjectionD8Device39_rank_0 : triRankChunk 47 19 19 8 65 0 0 = 83879 := by decide +kernel
private theorem w16ProjectionD8Device39_rank : triRankFastB 47 64 19 19 8 = 83879 := by
  apply triRankFastB_of_chunk
  exact w16ProjectionD8Device39_rank_0
private def cML_w16ProjectionD8Device39_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 80, 87, 93, 98, 102, 105, 107]
private def rIL_w16ProjectionD8Device39_right : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101]
private theorem cMF_w16ProjectionD8Device39_right : cFastB 19 19 8 83 19 19 = 108 := by decide +kernel
private theorem root_w16ProjectionD8Device39_right : Nat.sqrt 108 = 10 := by decide +kernel
private theorem cm_w16ProjectionD8Device39_right : buildCMid 19 19 8 83 (nmin (64 + 1) 19) 0 = cML_w16ProjectionD8Device39_right := by decide +kernel
private theorem rl_w16ProjectionD8Device39_right : buildRInf 2 108 200 1 = rIL_w16ProjectionD8Device39_right := by decide +kernel
private theorem w16ProjectionD8Device39_right_0 : pluckerChunk 64 19 19 8 83 2 10 cML_w16ProjectionD8Device39_right rIL_w16ProjectionD8Device39_right 108 26 76 0 0 = (75291, 421759) := by decide +kernel
private theorem w16ProjectionD8Device39_right_1 : pluckerChunk 64 19 19 8 83 2 10 cML_w16ProjectionD8Device39_right rIL_w16ProjectionD8Device39_right 108 26 50 75291 421759 = (168717, 2343129) := by decide +kernel
private theorem w16ProjectionD8Device39_right_2 : pluckerChunk 64 19 19 8 83 2 10 cML_w16ProjectionD8Device39_right rIL_w16ProjectionD8Device39_right 108 26 24 168717 2343129 = (191962, 3331926) := by decide +kernel
private theorem w16ProjectionD8Device39_right_3 : pluckerChunk 64 19 19 8 83 2 10 cML_w16ProjectionD8Device39_right rIL_w16ProjectionD8Device39_right 108 24 0 191962 3331926 = (191962, 3331926) := by decide +kernel
private theorem w16ProjectionD8Device39_right : pluckerUGFast 64 19 19 8 83 2 = (191962, 3331926) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device39_right root_w16ProjectionD8Device39_right cm_w16ProjectionD8Device39_right rl_w16ProjectionD8Device39_right
  rw [show 19 + 83 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device39_right_0]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device39_right_1]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device39_right_2]
  exact w16ProjectionD8Device39_right_3
private def cML_w16ProjectionD8Device39_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 80, 87, 93, 98, 102, 105, 107]
private def rIL_w16ProjectionD8Device39_left : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107]
private theorem cMF_w16ProjectionD8Device39_left : cFastB 19 19 8 83 19 19 = 108 := by decide +kernel
private theorem root_w16ProjectionD8Device39_left : Nat.sqrt 108 = 10 := by decide +kernel
private theorem cm_w16ProjectionD8Device39_left : buildCMid 19 19 8 83 (nmin (64 + 1) 19) 0 = cML_w16ProjectionD8Device39_left := by decide +kernel
private theorem rl_w16ProjectionD8Device39_left : buildRInf 1 108 200 1 = rIL_w16ProjectionD8Device39_left := by decide +kernel
private theorem w16ProjectionD8Device39_left_0 : pluckerChunk 64 19 19 8 83 1 10 cML_w16ProjectionD8Device39_left rIL_w16ProjectionD8Device39_left 108 26 76 0 0 = (77001, 343131) := by decide +kernel
private theorem w16ProjectionD8Device39_left_1 : pluckerChunk 64 19 19 8 83 1 10 cML_w16ProjectionD8Device39_left rIL_w16ProjectionD8Device39_left 108 26 50 77001 343131 = (176127, 2189443) := by decide +kernel
private theorem w16ProjectionD8Device39_left_2 : pluckerChunk 64 19 19 8 83 1 10 cML_w16ProjectionD8Device39_left rIL_w16ProjectionD8Device39_left 108 26 24 176127 2189443 = (204290, 3344705) := by decide +kernel
private theorem w16ProjectionD8Device39_left_3 : pluckerChunk 64 19 19 8 83 1 10 cML_w16ProjectionD8Device39_left rIL_w16ProjectionD8Device39_left 108 24 0 204290 3344705 = (204336, 3347517) := by decide +kernel
private theorem w16ProjectionD8Device39_left : pluckerUGFast 64 19 19 8 83 1 = (204336, 3347517) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device39_left root_w16ProjectionD8Device39_left cm_w16ProjectionD8Device39_left rl_w16ProjectionD8Device39_left
  rw [show 19 + 83 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device39_left_0]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device39_left_1]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device39_left_2]
  exact w16ProjectionD8Device39_left_3
theorem w16ProjectionD8Device39_ok : proved 2601 2750 w16ProjectionD8Device39 := by
  change skewCheck 2601 2750 199 1 ⟨47,64,19,19,8,2,74⟩ = true
  exact skewCheck_of_vals w16ProjectionD8Device39_count w16ProjectionD8Device39_rank w16ProjectionD8Device39_left w16ProjectionD8Device39_right (by decide +kernel)

def w16ProjectionD8Device40 : Device := ⟨⟨47,64,19,19,8,1,58⟩, 199, 1⟩
private theorem w16ProjectionD8Device40_count : triStatsFast 64 19 19 8 = (5994, 219276, 72252) := by decide +kernel
private theorem w16ProjectionD8Device40_rank_0 : triRankChunk 47 19 19 8 65 0 0 = 83879 := by decide +kernel
private theorem w16ProjectionD8Device40_rank : triRankFastB 47 64 19 19 8 = 83879 := by
  apply triRankFastB_of_chunk
  exact w16ProjectionD8Device40_rank_0
private def cML_w16ProjectionD8Device40_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 80, 87, 93, 98, 102, 105, 107]
private def rIL_w16ProjectionD8Device40_right : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107]
private theorem cMF_w16ProjectionD8Device40_right : cFastB 19 19 8 83 19 19 = 108 := by decide +kernel
private theorem root_w16ProjectionD8Device40_right : Nat.sqrt 108 = 10 := by decide +kernel
private theorem cm_w16ProjectionD8Device40_right : buildCMid 19 19 8 83 (nmin (64 + 1) 19) 0 = cML_w16ProjectionD8Device40_right := by decide +kernel
private theorem rl_w16ProjectionD8Device40_right : buildRInf 1 108 200 1 = rIL_w16ProjectionD8Device40_right := by decide +kernel
private theorem w16ProjectionD8Device40_right_0 : pluckerChunk 64 19 19 8 83 1 10 cML_w16ProjectionD8Device40_right rIL_w16ProjectionD8Device40_right 108 26 76 0 0 = (77001, 343131) := by decide +kernel
private theorem w16ProjectionD8Device40_right_1 : pluckerChunk 64 19 19 8 83 1 10 cML_w16ProjectionD8Device40_right rIL_w16ProjectionD8Device40_right 108 26 50 77001 343131 = (176127, 2189443) := by decide +kernel
private theorem w16ProjectionD8Device40_right_2 : pluckerChunk 64 19 19 8 83 1 10 cML_w16ProjectionD8Device40_right rIL_w16ProjectionD8Device40_right 108 26 24 176127 2189443 = (204290, 3344705) := by decide +kernel
private theorem w16ProjectionD8Device40_right_3 : pluckerChunk 64 19 19 8 83 1 10 cML_w16ProjectionD8Device40_right rIL_w16ProjectionD8Device40_right 108 24 0 204290 3344705 = (204336, 3347517) := by decide +kernel
private theorem w16ProjectionD8Device40_right : pluckerUGFast 64 19 19 8 83 1 = (204336, 3347517) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device40_right root_w16ProjectionD8Device40_right cm_w16ProjectionD8Device40_right rl_w16ProjectionD8Device40_right
  rw [show 19 + 83 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device40_right_0]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device40_right_1]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device40_right_2]
  exact w16ProjectionD8Device40_right_3
private def cML_w16ProjectionD8Device40_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 80, 87, 93, 98, 102, 105, 107]
private def rIL_w16ProjectionD8Device40_left : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107]
private theorem cMF_w16ProjectionD8Device40_left : cFastB 19 19 8 83 19 19 = 108 := by decide +kernel
private theorem root_w16ProjectionD8Device40_left : Nat.sqrt 108 = 10 := by decide +kernel
private theorem cm_w16ProjectionD8Device40_left : buildCMid 19 19 8 83 (nmin (64 + 1) 19) 0 = cML_w16ProjectionD8Device40_left := by decide +kernel
private theorem rl_w16ProjectionD8Device40_left : buildRInf 1 108 200 1 = rIL_w16ProjectionD8Device40_left := by decide +kernel
private theorem w16ProjectionD8Device40_left_0 : pluckerChunk 64 19 19 8 83 1 10 cML_w16ProjectionD8Device40_left rIL_w16ProjectionD8Device40_left 108 26 76 0 0 = (77001, 343131) := by decide +kernel
private theorem w16ProjectionD8Device40_left_1 : pluckerChunk 64 19 19 8 83 1 10 cML_w16ProjectionD8Device40_left rIL_w16ProjectionD8Device40_left 108 26 50 77001 343131 = (176127, 2189443) := by decide +kernel
private theorem w16ProjectionD8Device40_left_2 : pluckerChunk 64 19 19 8 83 1 10 cML_w16ProjectionD8Device40_left rIL_w16ProjectionD8Device40_left 108 26 24 176127 2189443 = (204290, 3344705) := by decide +kernel
private theorem w16ProjectionD8Device40_left_3 : pluckerChunk 64 19 19 8 83 1 10 cML_w16ProjectionD8Device40_left rIL_w16ProjectionD8Device40_left 108 24 0 204290 3344705 = (204336, 3347517) := by decide +kernel
private theorem w16ProjectionD8Device40_left : pluckerUGFast 64 19 19 8 83 1 = (204336, 3347517) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device40_left root_w16ProjectionD8Device40_left cm_w16ProjectionD8Device40_left rl_w16ProjectionD8Device40_left
  rw [show 19 + 83 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device40_left_0]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device40_left_1]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device40_left_2]
  exact w16ProjectionD8Device40_left_3
theorem w16ProjectionD8Device40_ok : proved 2601 2750 w16ProjectionD8Device40 := by
  change skewCheck 2601 2750 199 1 ⟨47,64,19,19,8,1,58⟩ = true
  exact skewCheck_of_vals w16ProjectionD8Device40_count w16ProjectionD8Device40_rank w16ProjectionD8Device40_left w16ProjectionD8Device40_right (by decide +kernel)

def w16ProjectionD8Device41 : Device := ⟨⟨41,56,17,17,7,1,79⟩, 99, 0⟩
private theorem w16ProjectionD8Device41_count : triStatsFast 56 17 17 7 = (4268, 136972, 45800) := by decide +kernel
private theorem w16ProjectionD8Device41_rank_0 : triRankChunk 41 17 17 7 57 0 0 = 51847 := by decide +kernel
private theorem w16ProjectionD8Device41_rank : triRankFastB 41 56 17 17 7 = 51847 := by
  apply triRankFastB_of_chunk
  exact w16ProjectionD8Device41_rank_0
private def cML_w16ProjectionD8Device41_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_w16ProjectionD8Device41_right : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87]
private theorem cMF_w16ProjectionD8Device41_right : cFastB 17 17 7 73 17 17 = 88 := by decide +kernel
private theorem root_w16ProjectionD8Device41_right : Nat.sqrt 88 = 9 := by decide +kernel
private theorem cm_w16ProjectionD8Device41_right : buildCMid 17 17 7 73 (nmin (56 + 1) 17) 0 = cML_w16ProjectionD8Device41_right := by decide +kernel
private theorem rl_w16ProjectionD8Device41_right : buildRInf 1 88 200 1 = rIL_w16ProjectionD8Device41_right := by decide +kernel
private theorem w16ProjectionD8Device41_right_0 : pluckerChunk 56 17 17 7 73 1 9 cML_w16ProjectionD8Device41_right rIL_w16ProjectionD8Device41_right 88 26 64 0 0 = (58596, 286682) := by decide +kernel
private theorem w16ProjectionD8Device41_right_1 : pluckerChunk 56 17 17 7 73 1 9 cML_w16ProjectionD8Device41_right rIL_w16ProjectionD8Device41_right 88 26 38 58596 286682 = (118256, 1494686) := by decide +kernel
private theorem w16ProjectionD8Device41_right_2 : pluckerChunk 56 17 17 7 73 1 9 cML_w16ProjectionD8Device41_right rIL_w16ProjectionD8Device41_right 88 26 12 118256 1494686 = (126536, 1829400) := by decide +kernel
private theorem w16ProjectionD8Device41_right_3 : pluckerChunk 56 17 17 7 73 1 9 cML_w16ProjectionD8Device41_right rIL_w16ProjectionD8Device41_right 88 12 0 126536 1829400 = (126536, 1829400) := by decide +kernel
private theorem w16ProjectionD8Device41_right : pluckerUGFast 56 17 17 7 73 1 = (126536, 1829400) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device41_right root_w16ProjectionD8Device41_right cm_w16ProjectionD8Device41_right rl_w16ProjectionD8Device41_right
  rw [show 17 + 73 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device41_right_0]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device41_right_1]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device41_right_2]
  exact w16ProjectionD8Device41_right_3
private def cML_w16ProjectionD8Device41_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_w16ProjectionD8Device41_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81]
private theorem cMF_w16ProjectionD8Device41_left : cFastB 17 17 7 73 17 17 = 88 := by decide +kernel
private theorem root_w16ProjectionD8Device41_left : Nat.sqrt 88 = 9 := by decide +kernel
private theorem cm_w16ProjectionD8Device41_left : buildCMid 17 17 7 73 (nmin (56 + 1) 17) 0 = cML_w16ProjectionD8Device41_left := by decide +kernel
private theorem rl_w16ProjectionD8Device41_left : buildRInf 0 88 200 1 = rIL_w16ProjectionD8Device41_left := by decide +kernel
private theorem w16ProjectionD8Device41_left_0 : pluckerChunk 56 17 17 7 73 0 9 cML_w16ProjectionD8Device41_left rIL_w16ProjectionD8Device41_left 88 26 64 0 0 = (60306, 219151) := by decide +kernel
private theorem w16ProjectionD8Device41_left_1 : pluckerChunk 56 17 17 7 73 0 9 cML_w16ProjectionD8Device41_left rIL_w16ProjectionD8Device41_left 88 26 38 60306 219151 = (125462, 1393350) := by decide +kernel
private theorem w16ProjectionD8Device41_left_2 : pluckerChunk 56 17 17 7 73 0 9 cML_w16ProjectionD8Device41_left rIL_w16ProjectionD8Device41_left 88 26 12 125462 1393350 = (136925, 1836410) := by decide +kernel
private theorem w16ProjectionD8Device41_left_3 : pluckerChunk 56 17 17 7 73 0 9 cML_w16ProjectionD8Device41_left rIL_w16ProjectionD8Device41_left 88 12 0 136925 1836410 = (136925, 1836410) := by decide +kernel
private theorem w16ProjectionD8Device41_left : pluckerUGFast 56 17 17 7 73 0 = (136925, 1836410) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device41_left root_w16ProjectionD8Device41_left cm_w16ProjectionD8Device41_left rl_w16ProjectionD8Device41_left
  rw [show 17 + 73 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device41_left_0]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device41_left_1]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device41_left_2]
  exact w16ProjectionD8Device41_left_3
theorem w16ProjectionD8Device41_ok : proved 2601 2750 w16ProjectionD8Device41 := by
  change skewCheck 2601 2750 99 0 ⟨41,56,17,17,7,1,79⟩ = true
  exact skewCheck_of_vals w16ProjectionD8Device41_count w16ProjectionD8Device41_rank w16ProjectionD8Device41_left w16ProjectionD8Device41_right (by decide +kernel)

def w16ProjectionD8Device42 : Device := ⟨⟨41,56,17,17,7,0,54⟩, 99, 0⟩
private theorem w16ProjectionD8Device42_count : triStatsFast 56 17 17 7 = (4268, 136972, 45800) := by decide +kernel
private theorem w16ProjectionD8Device42_rank_0 : triRankChunk 41 17 17 7 57 0 0 = 51847 := by decide +kernel
private theorem w16ProjectionD8Device42_rank : triRankFastB 41 56 17 17 7 = 51847 := by
  apply triRankFastB_of_chunk
  exact w16ProjectionD8Device42_rank_0
private def cML_w16ProjectionD8Device42_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_w16ProjectionD8Device42_right : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81]
private theorem cMF_w16ProjectionD8Device42_right : cFastB 17 17 7 73 17 17 = 88 := by decide +kernel
private theorem root_w16ProjectionD8Device42_right : Nat.sqrt 88 = 9 := by decide +kernel
private theorem cm_w16ProjectionD8Device42_right : buildCMid 17 17 7 73 (nmin (56 + 1) 17) 0 = cML_w16ProjectionD8Device42_right := by decide +kernel
private theorem rl_w16ProjectionD8Device42_right : buildRInf 0 88 200 1 = rIL_w16ProjectionD8Device42_right := by decide +kernel
private theorem w16ProjectionD8Device42_right_0 : pluckerChunk 56 17 17 7 73 0 9 cML_w16ProjectionD8Device42_right rIL_w16ProjectionD8Device42_right 88 26 64 0 0 = (60306, 219151) := by decide +kernel
private theorem w16ProjectionD8Device42_right_1 : pluckerChunk 56 17 17 7 73 0 9 cML_w16ProjectionD8Device42_right rIL_w16ProjectionD8Device42_right 88 26 38 60306 219151 = (125462, 1393350) := by decide +kernel
private theorem w16ProjectionD8Device42_right_2 : pluckerChunk 56 17 17 7 73 0 9 cML_w16ProjectionD8Device42_right rIL_w16ProjectionD8Device42_right 88 26 12 125462 1393350 = (136925, 1836410) := by decide +kernel
private theorem w16ProjectionD8Device42_right_3 : pluckerChunk 56 17 17 7 73 0 9 cML_w16ProjectionD8Device42_right rIL_w16ProjectionD8Device42_right 88 12 0 136925 1836410 = (136925, 1836410) := by decide +kernel
private theorem w16ProjectionD8Device42_right : pluckerUGFast 56 17 17 7 73 0 = (136925, 1836410) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device42_right root_w16ProjectionD8Device42_right cm_w16ProjectionD8Device42_right rl_w16ProjectionD8Device42_right
  rw [show 17 + 73 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device42_right_0]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device42_right_1]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device42_right_2]
  exact w16ProjectionD8Device42_right_3
private def cML_w16ProjectionD8Device42_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_w16ProjectionD8Device42_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81]
private theorem cMF_w16ProjectionD8Device42_left : cFastB 17 17 7 73 17 17 = 88 := by decide +kernel
private theorem root_w16ProjectionD8Device42_left : Nat.sqrt 88 = 9 := by decide +kernel
private theorem cm_w16ProjectionD8Device42_left : buildCMid 17 17 7 73 (nmin (56 + 1) 17) 0 = cML_w16ProjectionD8Device42_left := by decide +kernel
private theorem rl_w16ProjectionD8Device42_left : buildRInf 0 88 200 1 = rIL_w16ProjectionD8Device42_left := by decide +kernel
private theorem w16ProjectionD8Device42_left_0 : pluckerChunk 56 17 17 7 73 0 9 cML_w16ProjectionD8Device42_left rIL_w16ProjectionD8Device42_left 88 26 64 0 0 = (60306, 219151) := by decide +kernel
private theorem w16ProjectionD8Device42_left_1 : pluckerChunk 56 17 17 7 73 0 9 cML_w16ProjectionD8Device42_left rIL_w16ProjectionD8Device42_left 88 26 38 60306 219151 = (125462, 1393350) := by decide +kernel
private theorem w16ProjectionD8Device42_left_2 : pluckerChunk 56 17 17 7 73 0 9 cML_w16ProjectionD8Device42_left rIL_w16ProjectionD8Device42_left 88 26 12 125462 1393350 = (136925, 1836410) := by decide +kernel
private theorem w16ProjectionD8Device42_left_3 : pluckerChunk 56 17 17 7 73 0 9 cML_w16ProjectionD8Device42_left rIL_w16ProjectionD8Device42_left 88 12 0 136925 1836410 = (136925, 1836410) := by decide +kernel
private theorem w16ProjectionD8Device42_left : pluckerUGFast 56 17 17 7 73 0 = (136925, 1836410) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device42_left root_w16ProjectionD8Device42_left cm_w16ProjectionD8Device42_left rl_w16ProjectionD8Device42_left
  rw [show 17 + 73 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device42_left_0]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device42_left_1]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device42_left_2]
  exact w16ProjectionD8Device42_left_3
theorem w16ProjectionD8Device42_ok : proved 2601 2750 w16ProjectionD8Device42 := by
  change skewCheck 2601 2750 99 0 ⟨41,56,17,17,7,0,54⟩ = true
  exact skewCheck_of_vals w16ProjectionD8Device42_count w16ProjectionD8Device42_rank w16ProjectionD8Device42_left w16ProjectionD8Device42_right (by decide +kernel)


end Koala7039.Projection

end BundlePiece5

section BundlePiece6

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

def w16ProjectionD8Device43 : Device := ⟨⟨36,49,15,15,6,0,79⟩, 99, 0⟩
private theorem w16ProjectionD8Device43_count : triStatsFast 49 15 15 6 = (2975, 83615, 28000) := by decide +kernel
private theorem w16ProjectionD8Device43_rank_0 : triRankChunk 36 15 15 6 50 0 0 = 31933 := by decide +kernel
private theorem w16ProjectionD8Device43_rank : triRankFastB 36 49 15 15 6 = 31933 := by
  apply triRankFastB_of_chunk
  exact w16ProjectionD8Device43_rank_0
private def cML_w16ProjectionD8Device43_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 55, 60, 64, 67, 69]
private def rIL_w16ProjectionD8Device43_right : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64]
private theorem cMF_w16ProjectionD8Device43_right : cFastB 15 15 6 64 15 15 = 70 := by decide +kernel
private theorem root_w16ProjectionD8Device43_right : Nat.sqrt 70 = 8 := by decide +kernel
private theorem cm_w16ProjectionD8Device43_right : buildCMid 15 15 6 64 (nmin (49 + 1) 15) 0 = cML_w16ProjectionD8Device43_right := by decide +kernel
private theorem rl_w16ProjectionD8Device43_right : buildRInf 0 70 200 1 = rIL_w16ProjectionD8Device43_right := by decide +kernel
private theorem w16ProjectionD8Device43_right_0 : pluckerChunk 49 15 15 6 64 0 8 cML_w16ProjectionD8Device43_right rIL_w16ProjectionD8Device43_right 70 26 53 0 0 = (44507, 181936) := by decide +kernel
private theorem w16ProjectionD8Device43_right_1 : pluckerChunk 49 15 15 6 64 0 8 cML_w16ProjectionD8Device43_right rIL_w16ProjectionD8Device43_right 70 26 27 44507 181936 = (81238, 896705) := by decide +kernel
private theorem w16ProjectionD8Device43_right_2 : pluckerChunk 49 15 15 6 64 0 8 cML_w16ProjectionD8Device43_right rIL_w16ProjectionD8Device43_right 70 26 1 81238 896705 = (83574, 986505) := by decide +kernel
private theorem w16ProjectionD8Device43_right_3 : pluckerChunk 49 15 15 6 64 0 8 cML_w16ProjectionD8Device43_right rIL_w16ProjectionD8Device43_right 70 1 0 83574 986505 = (83574, 986505) := by decide +kernel
private theorem w16ProjectionD8Device43_right : pluckerUGFast 49 15 15 6 64 0 = (83574, 986505) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device43_right root_w16ProjectionD8Device43_right cm_w16ProjectionD8Device43_right rl_w16ProjectionD8Device43_right
  rw [show 15 + 64 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device43_right_0]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device43_right_1]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device43_right_2]
  exact w16ProjectionD8Device43_right_3
private def cML_w16ProjectionD8Device43_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 55, 60, 64, 67, 69]
private def rIL_w16ProjectionD8Device43_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64]
private theorem cMF_w16ProjectionD8Device43_left : cFastB 15 15 6 64 15 15 = 70 := by decide +kernel
private theorem root_w16ProjectionD8Device43_left : Nat.sqrt 70 = 8 := by decide +kernel
private theorem cm_w16ProjectionD8Device43_left : buildCMid 15 15 6 64 (nmin (49 + 1) 15) 0 = cML_w16ProjectionD8Device43_left := by decide +kernel
private theorem rl_w16ProjectionD8Device43_left : buildRInf 0 70 200 1 = rIL_w16ProjectionD8Device43_left := by decide +kernel
private theorem w16ProjectionD8Device43_left_0 : pluckerChunk 49 15 15 6 64 0 8 cML_w16ProjectionD8Device43_left rIL_w16ProjectionD8Device43_left 70 26 53 0 0 = (44507, 181936) := by decide +kernel
private theorem w16ProjectionD8Device43_left_1 : pluckerChunk 49 15 15 6 64 0 8 cML_w16ProjectionD8Device43_left rIL_w16ProjectionD8Device43_left 70 26 27 44507 181936 = (81238, 896705) := by decide +kernel
private theorem w16ProjectionD8Device43_left_2 : pluckerChunk 49 15 15 6 64 0 8 cML_w16ProjectionD8Device43_left rIL_w16ProjectionD8Device43_left 70 26 1 81238 896705 = (83574, 986505) := by decide +kernel
private theorem w16ProjectionD8Device43_left_3 : pluckerChunk 49 15 15 6 64 0 8 cML_w16ProjectionD8Device43_left rIL_w16ProjectionD8Device43_left 70 1 0 83574 986505 = (83574, 986505) := by decide +kernel
private theorem w16ProjectionD8Device43_left : pluckerUGFast 49 15 15 6 64 0 = (83574, 986505) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device43_left root_w16ProjectionD8Device43_left cm_w16ProjectionD8Device43_left rl_w16ProjectionD8Device43_left
  rw [show 15 + 64 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device43_left_0]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device43_left_1]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device43_left_2]
  exact w16ProjectionD8Device43_left_3
theorem w16ProjectionD8Device43_ok : proved 2601 2750 w16ProjectionD8Device43 := by
  change skewCheck 2601 2750 99 0 ⟨36,49,15,15,6,0,79⟩ = true
  exact skewCheck_of_vals w16ProjectionD8Device43_count w16ProjectionD8Device43_rank w16ProjectionD8Device43_left w16ProjectionD8Device43_right (by decide +kernel)

def w16ProjectionD8Device44 : Device := ⟨⟨36,49,14,14,5,0,114⟩, 99, 0⟩
private theorem w16ProjectionD8Device44_count : triStatsFast 49 14 14 5 = (2580, 71905, 22335) := by decide +kernel
private theorem w16ProjectionD8Device44_rank_0 : triRankChunk 36 14 14 5 50 0 0 = 28020 := by decide +kernel
private theorem w16ProjectionD8Device44_rank : triRankFastB 36 49 14 14 5 = 28020 := by
  apply triRankFastB_of_chunk
  exact w16ProjectionD8Device44_rank_0
private def cML_w16ProjectionD8Device44_right : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 50, 54, 57, 59]
private def rIL_w16ProjectionD8Device44_right : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56]
private theorem cMF_w16ProjectionD8Device44_right : cFastB 14 14 5 63 14 14 = 60 := by decide +kernel
private theorem root_w16ProjectionD8Device44_right : Nat.sqrt 60 = 7 := by decide +kernel
private theorem cm_w16ProjectionD8Device44_right : buildCMid 14 14 5 63 (nmin (49 + 1) 14) 0 = cML_w16ProjectionD8Device44_right := by decide +kernel
private theorem rl_w16ProjectionD8Device44_right : buildRInf 0 60 200 1 = rIL_w16ProjectionD8Device44_right := by decide +kernel
private theorem w16ProjectionD8Device44_right_0 : pluckerChunk 49 14 14 5 63 0 7 cML_w16ProjectionD8Device44_right rIL_w16ProjectionD8Device44_right 60 26 51 0 0 = (39963, 177812) := by decide +kernel
private theorem w16ProjectionD8Device44_right_1 : pluckerChunk 49 14 14 5 63 0 7 cML_w16ProjectionD8Device44_right rIL_w16ProjectionD8Device44_right 60 26 25 39963 177812 = (70178, 802479) := by decide +kernel
private theorem w16ProjectionD8Device44_right_2 : pluckerChunk 49 14 14 5 63 0 7 cML_w16ProjectionD8Device44_right rIL_w16ProjectionD8Device44_right 60 25 0 70178 802479 = (71782, 865907) := by decide +kernel
private theorem w16ProjectionD8Device44_right : pluckerUGFast 49 14 14 5 63 0 = (71782, 865907) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device44_right root_w16ProjectionD8Device44_right cm_w16ProjectionD8Device44_right rl_w16ProjectionD8Device44_right
  rw [show 14 + 63 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device44_right_0]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device44_right_1]
  exact w16ProjectionD8Device44_right_2
private def cML_w16ProjectionD8Device44_left : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 50, 54, 57, 59]
private def rIL_w16ProjectionD8Device44_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56]
private theorem cMF_w16ProjectionD8Device44_left : cFastB 14 14 5 63 14 14 = 60 := by decide +kernel
private theorem root_w16ProjectionD8Device44_left : Nat.sqrt 60 = 7 := by decide +kernel
private theorem cm_w16ProjectionD8Device44_left : buildCMid 14 14 5 63 (nmin (49 + 1) 14) 0 = cML_w16ProjectionD8Device44_left := by decide +kernel
private theorem rl_w16ProjectionD8Device44_left : buildRInf 0 60 200 1 = rIL_w16ProjectionD8Device44_left := by decide +kernel
private theorem w16ProjectionD8Device44_left_0 : pluckerChunk 49 14 14 5 63 0 7 cML_w16ProjectionD8Device44_left rIL_w16ProjectionD8Device44_left 60 26 51 0 0 = (39963, 177812) := by decide +kernel
private theorem w16ProjectionD8Device44_left_1 : pluckerChunk 49 14 14 5 63 0 7 cML_w16ProjectionD8Device44_left rIL_w16ProjectionD8Device44_left 60 26 25 39963 177812 = (70178, 802479) := by decide +kernel
private theorem w16ProjectionD8Device44_left_2 : pluckerChunk 49 14 14 5 63 0 7 cML_w16ProjectionD8Device44_left rIL_w16ProjectionD8Device44_left 60 25 0 70178 802479 = (71782, 865907) := by decide +kernel
private theorem w16ProjectionD8Device44_left : pluckerUGFast 49 14 14 5 63 0 = (71782, 865907) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device44_left root_w16ProjectionD8Device44_left cm_w16ProjectionD8Device44_left rl_w16ProjectionD8Device44_left
  rw [show 14 + 63 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device44_left_0]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device44_left_1]
  exact w16ProjectionD8Device44_left_2
theorem w16ProjectionD8Device44_ok : proved 2601 2750 w16ProjectionD8Device44 := by
  change skewCheck 2601 2750 99 0 ⟨36,49,14,14,5,0,114⟩ = true
  exact skewCheck_of_vals w16ProjectionD8Device44_count w16ProjectionD8Device44_rank w16ProjectionD8Device44_left w16ProjectionD8Device44_right (by decide +kernel)

def w16ProjectionD8Device45 : Device := ⟨⟨81,111,32,32,14,32,338⟩, 459, 1⟩
private theorem w16ProjectionD8Device45_count : triStatsFast 111 32 32 14 = (27360, 1730425, 561650) := by decide +kernel
private theorem w16ProjectionD8Device45_rank_0 : triRankChunk 81 32 32 14 70 42 0 = 256479 := by decide +kernel
private theorem w16ProjectionD8Device45_rank_1 : triRankChunk 81 32 32 14 42 0 256479 = 652439 := by decide +kernel
private theorem w16ProjectionD8Device45_rank : triRankFastB 81 111 32 32 14 = 652439 := by
  apply triRankFastB_of_chunk
  rw [show 111 + 1 = 70 + 42 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD8Device45_rank_0]
  exact w16ProjectionD8Device45_rank_1
private def cML_w16ProjectionD8Device45_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 194, 207, 219, 230, 240, 249, 257, 264, 270, 275, 279, 282, 284]
private def rIL_w16ProjectionD8Device45_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271]
private theorem cMF_w16ProjectionD8Device45_right : cFastB 32 32 14 143 32 32 = 285 := by decide +kernel
private theorem root_w16ProjectionD8Device45_right : Nat.sqrt 285 = 16 := by decide +kernel
private theorem cm_w16ProjectionD8Device45_right : buildCMid 32 32 14 143 (nmin (111 + 1) 32) 0 = cML_w16ProjectionD8Device45_right := by decide +kernel
private theorem rl_w16ProjectionD8Device45_right : buildRInf 32 285 200 1 = rIL_w16ProjectionD8Device45_right := by decide +kernel
private theorem w16ProjectionD8Device45_right_0 : pluckerChunk 111 32 32 14 143 32 16 cML_w16ProjectionD8Device45_right rIL_w16ProjectionD8Device45_right 285 26 149 0 0 = (117348, 4090176) := by decide +kernel
private theorem w16ProjectionD8Device45_right_1 : pluckerChunk 111 32 32 14 143 32 16 cML_w16ProjectionD8Device45_right rIL_w16ProjectionD8Device45_right 285 26 123 117348 4090176 = (488499, 20197129) := by decide +kernel
private theorem w16ProjectionD8Device45_right_2 : pluckerChunk 111 32 32 14 143 32 16 cML_w16ProjectionD8Device45_right rIL_w16ProjectionD8Device45_right 285 26 97 488499 20197129 = (688504, 33682873) := by decide +kernel
private theorem w16ProjectionD8Device45_right_3 : pluckerChunk 111 32 32 14 143 32 16 cML_w16ProjectionD8Device45_right rIL_w16ProjectionD8Device45_right 285 26 71 688504 33682873 = (719399, 36438115) := by decide +kernel
private theorem w16ProjectionD8Device45_right_4 : pluckerChunk 111 32 32 14 143 32 16 cML_w16ProjectionD8Device45_right rIL_w16ProjectionD8Device45_right 285 26 45 719399 36438115 = (719399, 36438115) := by decide +kernel
private theorem w16ProjectionD8Device45_right_5 : pluckerChunk 111 32 32 14 143 32 16 cML_w16ProjectionD8Device45_right rIL_w16ProjectionD8Device45_right 285 26 19 719399 36438115 = (719399, 36438115) := by decide +kernel
private theorem w16ProjectionD8Device45_right_6 : pluckerChunk 111 32 32 14 143 32 16 cML_w16ProjectionD8Device45_right rIL_w16ProjectionD8Device45_right 285 19 0 719399 36438115 = (719399, 36438115) := by decide +kernel
private theorem w16ProjectionD8Device45_right : pluckerUGFast 111 32 32 14 143 32 = (719399, 36438115) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device45_right root_w16ProjectionD8Device45_right cm_w16ProjectionD8Device45_right rl_w16ProjectionD8Device45_right
  rw [show 32 + 143 = 26 + 149 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device45_right_0]
  rw [show 149 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device45_right_1]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device45_right_2]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device45_right_3]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device45_right_4]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device45_right_5]
  exact w16ProjectionD8Device45_right_6
private def cML_w16ProjectionD8Device45_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 194, 207, 219, 230, 240, 249, 257, 264, 270, 275, 279, 282, 284]
private def rIL_w16ProjectionD8Device45_left : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269]
private theorem cMF_w16ProjectionD8Device45_left : cFastB 32 32 14 143 32 32 = 285 := by decide +kernel
private theorem root_w16ProjectionD8Device45_left : Nat.sqrt 285 = 16 := by decide +kernel
private theorem cm_w16ProjectionD8Device45_left : buildCMid 32 32 14 143 (nmin (111 + 1) 32) 0 = cML_w16ProjectionD8Device45_left := by decide +kernel
private theorem rl_w16ProjectionD8Device45_left : buildRInf 1 285 200 1 = rIL_w16ProjectionD8Device45_left := by decide +kernel
private theorem w16ProjectionD8Device45_left_0 : pluckerChunk 111 32 32 14 143 1 16 cML_w16ProjectionD8Device45_left rIL_w16ProjectionD8Device45_left 285 26 149 0 0 = (170947, 656802) := by decide +kernel
private theorem w16ProjectionD8Device45_left_1 : pluckerChunk 111 32 32 14 143 1 16 cML_w16ProjectionD8Device45_left rIL_w16ProjectionD8Device45_left 285 26 123 170947 656802 = (785120, 6566644) := by decide +kernel
private theorem w16ProjectionD8Device45_left_2 : pluckerChunk 111 32 32 14 143 1 16 cML_w16ProjectionD8Device45_left rIL_w16ProjectionD8Device45_left 285 26 97 785120 6566644 = (1265428, 21090031) := by decide +kernel
private theorem w16ProjectionD8Device45_left_3 : pluckerChunk 111 32 32 14 143 1 16 cML_w16ProjectionD8Device45_left rIL_w16ProjectionD8Device45_left 285 26 71 1265428 21090031 = (1553313, 37082046) := by decide +kernel
private theorem w16ProjectionD8Device45_left_4 : pluckerChunk 111 32 32 14 143 1 16 cML_w16ProjectionD8Device45_left rIL_w16ProjectionD8Device45_left 285 26 45 1553313 37082046 = (1653693, 45022727) := by decide +kernel
private theorem w16ProjectionD8Device45_left_5 : pluckerChunk 111 32 32 14 143 1 16 cML_w16ProjectionD8Device45_left rIL_w16ProjectionD8Device45_left 285 26 19 1653693 45022727 = (1657083, 45359511) := by decide +kernel
private theorem w16ProjectionD8Device45_left_6 : pluckerChunk 111 32 32 14 143 1 16 cML_w16ProjectionD8Device45_left rIL_w16ProjectionD8Device45_left 285 19 0 1657083 45359511 = (1657083, 45359511) := by decide +kernel
private theorem w16ProjectionD8Device45_left : pluckerUGFast 111 32 32 14 143 1 = (1657083, 45359511) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device45_left root_w16ProjectionD8Device45_left cm_w16ProjectionD8Device45_left rl_w16ProjectionD8Device45_left
  rw [show 32 + 143 = 26 + 149 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device45_left_0]
  rw [show 149 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device45_left_1]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device45_left_2]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device45_left_3]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device45_left_4]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device45_left_5]
  exact w16ProjectionD8Device45_left_6
theorem w16ProjectionD8Device45_ok : proved 2601 2750 w16ProjectionD8Device45 := by
  change skewCheck 2601 2750 459 1 ⟨81,111,32,32,14,32,338⟩ = true
  exact skewCheck_of_vals w16ProjectionD8Device45_count w16ProjectionD8Device45_rank w16ProjectionD8Device45_left w16ProjectionD8Device45_right (by decide +kernel)

def w16ProjectionD8Device46 : Device := ⟨⟨113,153,49,49,22,30,120⟩, 207, 0⟩
private theorem w16ProjectionD8Device46_count : triStatsFast 153 49 49 22 = (83398, 7366394, 2628164) := by decide +kernel
private theorem w16ProjectionD8Device46_rank_0 : triRankChunk 113 49 49 22 70 84 0 = 451165 := by decide +kernel
private theorem w16ProjectionD8Device46_rank_1 : triRankChunk 113 49 49 22 70 14 451165 = 2701791 := by decide +kernel
private theorem w16ProjectionD8Device46_rank_2 : triRankChunk 113 49 49 22 14 0 2701791 = 2759611 := by decide +kernel
private theorem w16ProjectionD8Device46_rank : triRankFastB 113 153 49 49 22 = 2759611 := by
  apply triRankFastB_of_chunk
  rw [show 153 + 1 = 70 + 84 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD8Device46_rank_0]
  rw [show 84 = 70 + 14 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD8Device46_rank_1]
  exact w16ProjectionD8Device46_rank_2
private def cML_w16ProjectionD8Device46_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 413, 434, 454, 473, 491, 508, 524, 539, 553, 566, 578, 589, 599, 608, 616, 623, 629, 634, 638, 641, 643]
private def rIL_w16ProjectionD8Device46_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631]
private theorem cMF_w16ProjectionD8Device46_right : cFastB 49 49 22 202 49 49 = 644 := by decide +kernel
private theorem root_w16ProjectionD8Device46_right : Nat.sqrt 644 = 25 := by decide +kernel
private theorem cm_w16ProjectionD8Device46_right : buildCMid 49 49 22 202 (nmin (153 + 1) 49) 0 = cML_w16ProjectionD8Device46_right := by decide +kernel
private theorem rl_w16ProjectionD8Device46_right : buildRInf 30 644 200 1 = rIL_w16ProjectionD8Device46_right := by decide +kernel
private theorem w16ProjectionD8Device46_right_0 : pluckerChunk 153 49 49 22 202 30 25 cML_w16ProjectionD8Device46_right rIL_w16ProjectionD8Device46_right 644 26 225 0 0 = (193424, 6351820) := by decide +kernel
private theorem w16ProjectionD8Device46_right_1 : pluckerChunk 153 49 49 22 202 30 25 cML_w16ProjectionD8Device46_right rIL_w16ProjectionD8Device46_right 644 26 199 193424 6351820 = (1264131, 44531327) := by decide +kernel
private theorem w16ProjectionD8Device46_right_2 : pluckerChunk 153 49 49 22 202 30 25 cML_w16ProjectionD8Device46_right rIL_w16ProjectionD8Device46_right 644 26 173 1264131 44531327 = (2562338, 111564713) := by decide +kernel
private theorem w16ProjectionD8Device46_right_3 : pluckerChunk 153 49 49 22 202 30 25 cML_w16ProjectionD8Device46_right rIL_w16ProjectionD8Device46_right 644 26 147 2562338 111564713 = (3425174, 178409049) := by decide +kernel
private theorem w16ProjectionD8Device46_right_4 : pluckerChunk 153 49 49 22 202 30 25 cML_w16ProjectionD8Device46_right rIL_w16ProjectionD8Device46_right 644 26 121 3425174 178409049 = (3852816, 222439412) := by decide +kernel
private theorem w16ProjectionD8Device46_right_5 : pluckerChunk 153 49 49 22 202 30 25 cML_w16ProjectionD8Device46_right rIL_w16ProjectionD8Device46_right 644 26 95 3852816 222439412 = (3918563, 230745720) := by decide +kernel
private theorem w16ProjectionD8Device46_right_6 : pluckerChunk 153 49 49 22 202 30 25 cML_w16ProjectionD8Device46_right rIL_w16ProjectionD8Device46_right 644 26 69 3918563 230745720 = (3918563, 230745720) := by decide +kernel
private theorem w16ProjectionD8Device46_right_7 : pluckerChunk 153 49 49 22 202 30 25 cML_w16ProjectionD8Device46_right rIL_w16ProjectionD8Device46_right 644 26 43 3918563 230745720 = (3918563, 230745720) := by decide +kernel
private theorem w16ProjectionD8Device46_right_8 : pluckerChunk 153 49 49 22 202 30 25 cML_w16ProjectionD8Device46_right rIL_w16ProjectionD8Device46_right 644 26 17 3918563 230745720 = (3918563, 230745720) := by decide +kernel
private theorem w16ProjectionD8Device46_right_9 : pluckerChunk 153 49 49 22 202 30 25 cML_w16ProjectionD8Device46_right rIL_w16ProjectionD8Device46_right 644 17 0 3918563 230745720 = (3918563, 230745720) := by decide +kernel
private theorem w16ProjectionD8Device46_right : pluckerUGFast 153 49 49 22 202 30 = (3918563, 230745720) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device46_right root_w16ProjectionD8Device46_right cm_w16ProjectionD8Device46_right rl_w16ProjectionD8Device46_right
  rw [show 49 + 202 = 26 + 225 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device46_right_0]
  rw [show 225 = 26 + 199 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device46_right_1]
  rw [show 199 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device46_right_2]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device46_right_3]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device46_right_4]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device46_right_5]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device46_right_6]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device46_right_7]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device46_right_8]
  exact w16ProjectionD8Device46_right_9
private def cML_w16ProjectionD8Device46_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 413, 434, 454, 473, 491, 508, 524, 539, 553, 566, 578, 589, 599, 608, 616, 623, 629, 634, 638, 641, 643]
private def rIL_w16ProjectionD8Device46_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342, 361, 380, 400, 420, 441, 462, 484, 506, 529, 552, 576, 600, 625]
private theorem cMF_w16ProjectionD8Device46_left : cFastB 49 49 22 202 49 49 = 644 := by decide +kernel
private theorem root_w16ProjectionD8Device46_left : Nat.sqrt 644 = 25 := by decide +kernel
private theorem cm_w16ProjectionD8Device46_left : buildCMid 49 49 22 202 (nmin (153 + 1) 49) 0 = cML_w16ProjectionD8Device46_left := by decide +kernel
private theorem rl_w16ProjectionD8Device46_left : buildRInf 0 644 200 1 = rIL_w16ProjectionD8Device46_left := by decide +kernel
private theorem w16ProjectionD8Device46_left_0 : pluckerChunk 153 49 49 22 202 0 25 cML_w16ProjectionD8Device46_left rIL_w16ProjectionD8Device46_left 644 26 225 0 0 = (245294, 695050) := by decide +kernel
private theorem w16ProjectionD8Device46_left_1 : pluckerChunk 153 49 49 22 202 0 25 cML_w16ProjectionD8Device46_left rIL_w16ProjectionD8Device46_left 644 26 199 245294 695050 = (1645154, 8376366) := by decide +kernel
private theorem w16ProjectionD8Device46_left_2 : pluckerChunk 153 49 49 22 202 0 25 cML_w16ProjectionD8Device46_left rIL_w16ProjectionD8Device46_left 644 26 173 1645154 8376366 = (3578423, 35403687) := by decide +kernel
private theorem w16ProjectionD8Device46_left_3 : pluckerChunk 153 49 49 22 202 0 25 cML_w16ProjectionD8Device46_left rIL_w16ProjectionD8Device46_left 644 26 147 3578423 35403687 = (5162514, 89566024) := by decide +kernel
private theorem w16ProjectionD8Device46_left_4 : pluckerChunk 153 49 49 22 202 0 25 cML_w16ProjectionD8Device46_left rIL_w16ProjectionD8Device46_left 644 26 121 5162514 89566024 = (6315276, 158259558) := by decide +kernel
private theorem w16ProjectionD8Device46_left_5 : pluckerChunk 153 49 49 22 202 0 25 cML_w16ProjectionD8Device46_left rIL_w16ProjectionD8Device46_left 644 26 95 6315276 158259558 = (7032698, 219201124) := by decide +kernel
private theorem w16ProjectionD8Device46_left_6 : pluckerChunk 153 49 49 22 202 0 25 cML_w16ProjectionD8Device46_left rIL_w16ProjectionD8Device46_left 644 26 69 7032698 219201124 = (7331568, 251820039) := by decide +kernel
private theorem w16ProjectionD8Device46_left_7 : pluckerChunk 153 49 49 22 202 0 25 cML_w16ProjectionD8Device46_left rIL_w16ProjectionD8Device46_left 644 26 43 7331568 251820039 = (7365508, 256261020) := by decide +kernel
private theorem w16ProjectionD8Device46_left_8 : pluckerChunk 153 49 49 22 202 0 25 cML_w16ProjectionD8Device46_left rIL_w16ProjectionD8Device46_left 644 26 17 7365508 256261020 = (7365508, 256261020) := by decide +kernel
private theorem w16ProjectionD8Device46_left_9 : pluckerChunk 153 49 49 22 202 0 25 cML_w16ProjectionD8Device46_left rIL_w16ProjectionD8Device46_left 644 17 0 7365508 256261020 = (7365508, 256261020) := by decide +kernel
private theorem w16ProjectionD8Device46_left : pluckerUGFast 153 49 49 22 202 0 = (7365508, 256261020) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device46_left root_w16ProjectionD8Device46_left cm_w16ProjectionD8Device46_left rl_w16ProjectionD8Device46_left
  rw [show 49 + 202 = 26 + 225 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device46_left_0]
  rw [show 225 = 26 + 199 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device46_left_1]
  rw [show 199 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device46_left_2]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device46_left_3]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device46_left_4]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device46_left_5]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device46_left_6]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device46_left_7]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device46_left_8]
  exact w16ProjectionD8Device46_left_9
theorem w16ProjectionD8Device46_ok : proved 2601 2750 w16ProjectionD8Device46 := by
  change skewCheck 2601 2750 207 0 ⟨113,153,49,49,22,30,120⟩ = true
  exact skewCheck_of_vals w16ProjectionD8Device46_count w16ProjectionD8Device46_rank w16ProjectionD8Device46_left w16ProjectionD8Device46_right (by decide +kernel)

def w16ProjectionD8Device47 : Device := ⟨⟨94,128,40,40,17,20,97⟩, 201, 0⟩
private theorem w16ProjectionD8Device47_count : triStatsFast 128 40 40 17 = (47088, 3468348, 1204059) := by decide +kernel
private theorem w16ProjectionD8Device47_rank_0 : triRankChunk 94 40 40 17 70 59 0 = 351291 := by decide +kernel
private theorem w16ProjectionD8Device47_rank_1 : triRankChunk 94 40 40 17 59 0 351291 = 1294116 := by decide +kernel
private theorem w16ProjectionD8Device47_rank : triRankFastB 94 128 40 40 17 = 1294116 := by
  apply triRankFastB_of_chunk
  rw [show 128 + 1 = 70 + 59 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD8Device47_rank_0]
  exact w16ProjectionD8Device47_rank_1
private def cML_w16ProjectionD8Device47_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 296, 312, 327, 341, 354, 366, 377, 387, 396, 404, 411, 417, 422, 426, 429, 431]
private def rIL_w16ProjectionD8Device47_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 362, 394, 426]
private theorem cMF_w16ProjectionD8Device47_right : cFastB 40 40 17 168 40 40 = 432 := by decide +kernel
private theorem root_w16ProjectionD8Device47_right : Nat.sqrt 432 = 20 := by decide +kernel
private theorem cm_w16ProjectionD8Device47_right : buildCMid 40 40 17 168 (nmin (128 + 1) 40) 0 = cML_w16ProjectionD8Device47_right := by decide +kernel
private theorem rl_w16ProjectionD8Device47_right : buildRInf 20 432 200 1 = rIL_w16ProjectionD8Device47_right := by decide +kernel
private theorem w16ProjectionD8Device47_right_0 : pluckerChunk 128 40 40 17 168 20 20 cML_w16ProjectionD8Device47_right rIL_w16ProjectionD8Device47_right 432 26 182 0 0 = (167489, 3825905) := by decide +kernel
private theorem w16ProjectionD8Device47_right_1 : pluckerChunk 128 40 40 17 168 20 20 cML_w16ProjectionD8Device47_right rIL_w16ProjectionD8Device47_right 432 26 156 167489 3825905 = (941510, 25497997) := by decide +kernel
private theorem w16ProjectionD8Device47_right_2 : pluckerChunk 128 40 40 17 168 20 20 cML_w16ProjectionD8Device47_right rIL_w16ProjectionD8Device47_right 432 26 130 941510 25497997 = (1604302, 58236703) := by decide +kernel
private theorem w16ProjectionD8Device47_right_3 : pluckerChunk 128 40 40 17 168 20 20 cML_w16ProjectionD8Device47_right rIL_w16ProjectionD8Device47_right 432 26 104 1604302 58236703 = (1975062, 86016273) := by decide +kernel
private theorem w16ProjectionD8Device47_right_4 : pluckerChunk 128 40 40 17 168 20 20 cML_w16ProjectionD8Device47_right rIL_w16ProjectionD8Device47_right 432 26 78 1975062 86016273 = (2068431, 95207868) := by decide +kernel
private theorem w16ProjectionD8Device47_right_5 : pluckerChunk 128 40 40 17 168 20 20 cML_w16ProjectionD8Device47_right rIL_w16ProjectionD8Device47_right 432 26 52 2068431 95207868 = (2068481, 95214105) := by decide +kernel
private theorem w16ProjectionD8Device47_right_6 : pluckerChunk 128 40 40 17 168 20 20 cML_w16ProjectionD8Device47_right rIL_w16ProjectionD8Device47_right 432 26 26 2068481 95214105 = (2068481, 95214105) := by decide +kernel
private theorem w16ProjectionD8Device47_right_7 : pluckerChunk 128 40 40 17 168 20 20 cML_w16ProjectionD8Device47_right rIL_w16ProjectionD8Device47_right 432 26 0 2068481 95214105 = (2068481, 95214105) := by decide +kernel
private theorem w16ProjectionD8Device47_right : pluckerUGFast 128 40 40 17 168 20 = (2068481, 95214105) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device47_right root_w16ProjectionD8Device47_right cm_w16ProjectionD8Device47_right rl_w16ProjectionD8Device47_right
  rw [show 40 + 168 = 26 + 182 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device47_right_0]
  rw [show 182 = 26 + 156 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device47_right_1]
  rw [show 156 = 26 + 130 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device47_right_2]
  rw [show 130 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device47_right_3]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device47_right_4]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device47_right_5]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device47_right_6]
  exact w16ProjectionD8Device47_right_7
private def cML_w16ProjectionD8Device47_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 296, 312, 327, 341, 354, 366, 377, 387, 396, 404, 411, 417, 422, 426, 429, 431]
private def rIL_w16ProjectionD8Device47_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342, 361, 380, 400, 420]
private theorem cMF_w16ProjectionD8Device47_left : cFastB 40 40 17 168 40 40 = 432 := by decide +kernel
private theorem root_w16ProjectionD8Device47_left : Nat.sqrt 432 = 20 := by decide +kernel
private theorem cm_w16ProjectionD8Device47_left : buildCMid 40 40 17 168 (nmin (128 + 1) 40) 0 = cML_w16ProjectionD8Device47_left := by decide +kernel
private theorem rl_w16ProjectionD8Device47_left : buildRInf 0 432 200 1 = rIL_w16ProjectionD8Device47_left := by decide +kernel
private theorem w16ProjectionD8Device47_left_0 : pluckerChunk 128 40 40 17 168 0 20 cML_w16ProjectionD8Device47_left rIL_w16ProjectionD8Device47_left 432 26 182 0 0 = (202069, 573425) := by decide +kernel
private theorem w16ProjectionD8Device47_left_1 : pluckerChunk 128 40 40 17 168 0 20 cML_w16ProjectionD8Device47_left rIL_w16ProjectionD8Device47_left 432 26 156 202069 573425 = (1181139, 6751577) := by decide +kernel
private theorem w16ProjectionD8Device47_left_2 : pluckerChunk 128 40 40 17 168 0 20 cML_w16ProjectionD8Device47_left rIL_w16ProjectionD8Device47_left 432 26 130 1181139 6751577 = (2174710, 26688879) := by decide +kernel
private theorem w16ProjectionD8Device47_left_3 : pluckerChunk 128 40 40 17 168 0 20 cML_w16ProjectionD8Device47_left rIL_w16ProjectionD8Device47_left 432 26 104 2174710 26688879 = (2890489, 58343052) := by decide +kernel
private theorem w16ProjectionD8Device47_left_4 : pluckerChunk 128 40 40 17 168 0 20 cML_w16ProjectionD8Device47_left rIL_w16ProjectionD8Device47_left 432 26 78 2890489 58343052 = (3314238, 87793492) := by decide +kernel
private theorem w16ProjectionD8Device47_left_5 : pluckerChunk 128 40 40 17 168 0 20 cML_w16ProjectionD8Device47_left rIL_w16ProjectionD8Device47_left 432 26 52 3314238 87793492 = (3460618, 101424482) := by decide +kernel
private theorem w16ProjectionD8Device47_left_6 : pluckerChunk 128 40 40 17 168 0 20 cML_w16ProjectionD8Device47_left rIL_w16ProjectionD8Device47_left 432 26 26 3460618 101424482 = (3466979, 102149761) := by decide +kernel
private theorem w16ProjectionD8Device47_left_7 : pluckerChunk 128 40 40 17 168 0 20 cML_w16ProjectionD8Device47_left rIL_w16ProjectionD8Device47_left 432 26 0 3466979 102149761 = (3466979, 102149761) := by decide +kernel
private theorem w16ProjectionD8Device47_left : pluckerUGFast 128 40 40 17 168 0 = (3466979, 102149761) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device47_left root_w16ProjectionD8Device47_left cm_w16ProjectionD8Device47_left rl_w16ProjectionD8Device47_left
  rw [show 40 + 168 = 26 + 182 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device47_left_0]
  rw [show 182 = 26 + 156 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device47_left_1]
  rw [show 156 = 26 + 130 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device47_left_2]
  rw [show 130 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device47_left_3]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device47_left_4]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device47_left_5]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device47_left_6]
  exact w16ProjectionD8Device47_left_7
theorem w16ProjectionD8Device47_ok : proved 2601 2750 w16ProjectionD8Device47 := by
  change skewCheck 2601 2750 201 0 ⟨94,128,40,40,17,20,97⟩ = true
  exact skewCheck_of_vals w16ProjectionD8Device47_count w16ProjectionD8Device47_rank w16ProjectionD8Device47_left w16ProjectionD8Device47_right (by decide +kernel)

def w16ProjectionD8Device48 : Device := ⟨⟨73,99,31,31,13,12,76⟩, 459, 1⟩
private theorem w16ProjectionD8Device48_count : triStatsFast 99 31 31 13 = (22477, 1280657, 443744) := by decide +kernel
private theorem w16ProjectionD8Device48_rank_0 : triRankChunk 73 31 31 13 70 30 0 = 281637 := by decide +kernel
private theorem w16ProjectionD8Device48_rank_1 : triRankChunk 73 31 31 13 30 0 281637 = 483574 := by decide +kernel
private theorem w16ProjectionD8Device48_rank : triRankFastB 73 99 31 31 13 = 483574 := by
  apply triRankFastB_of_chunk
  rw [show 99 + 1 = 70 + 30 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD8Device48_rank_0]
  exact w16ProjectionD8Device48_rank_1
private def cML_w16ProjectionD8Device48_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 188, 200, 211, 221, 230, 238, 245, 251, 256, 260, 263, 265]
private def rIL_w16ProjectionD8Device48_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250]
private theorem cMF_w16ProjectionD8Device48_right : cFastB 31 31 13 130 31 31 = 266 := by decide +kernel
private theorem root_w16ProjectionD8Device48_right : Nat.sqrt 266 = 16 := by decide +kernel
private theorem cm_w16ProjectionD8Device48_right : buildCMid 31 31 13 130 (nmin (99 + 1) 31) 0 = cML_w16ProjectionD8Device48_right := by decide +kernel
private theorem rl_w16ProjectionD8Device48_right : buildRInf 12 266 200 1 = rIL_w16ProjectionD8Device48_right := by decide +kernel
private theorem w16ProjectionD8Device48_right_0 : pluckerChunk 99 31 31 13 130 12 16 cML_w16ProjectionD8Device48_right rIL_w16ProjectionD8Device48_right 266 26 135 0 0 = (131180, 1948120) := by decide +kernel
private theorem w16ProjectionD8Device48_right_1 : pluckerChunk 99 31 31 13 130 12 16 cML_w16ProjectionD8Device48_right rIL_w16ProjectionD8Device48_right 266 26 109 131180 1948120 = (534853, 11617329) := by decide +kernel
private theorem w16ProjectionD8Device48_right_2 : pluckerChunk 99 31 31 13 130 12 16 cML_w16ProjectionD8Device48_right rIL_w16ProjectionD8Device48_right 266 26 83 534853 11617329 = (775093, 23267500) := by decide +kernel
private theorem w16ProjectionD8Device48_right_3 : pluckerChunk 99 31 31 13 130 12 16 cML_w16ProjectionD8Device48_right rIL_w16ProjectionD8Device48_right 266 26 57 775093 23267500 = (840722, 27968784) := by decide +kernel
private theorem w16ProjectionD8Device48_right_4 : pluckerChunk 99 31 31 13 130 12 16 cML_w16ProjectionD8Device48_right rIL_w16ProjectionD8Device48_right 266 26 31 840722 27968784 = (840792, 27975465) := by decide +kernel
private theorem w16ProjectionD8Device48_right_5 : pluckerChunk 99 31 31 13 130 12 16 cML_w16ProjectionD8Device48_right rIL_w16ProjectionD8Device48_right 266 26 5 840792 27975465 = (840792, 27975465) := by decide +kernel
private theorem w16ProjectionD8Device48_right_6 : pluckerChunk 99 31 31 13 130 12 16 cML_w16ProjectionD8Device48_right rIL_w16ProjectionD8Device48_right 266 5 0 840792 27975465 = (840792, 27975465) := by decide +kernel
private theorem w16ProjectionD8Device48_right : pluckerUGFast 99 31 31 13 130 12 = (840792, 27975465) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device48_right root_w16ProjectionD8Device48_right cm_w16ProjectionD8Device48_right rl_w16ProjectionD8Device48_right
  rw [show 31 + 130 = 26 + 135 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device48_right_0]
  rw [show 135 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device48_right_1]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device48_right_2]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device48_right_3]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device48_right_4]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device48_right_5]
  exact w16ProjectionD8Device48_right_6
private def cML_w16ProjectionD8Device48_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 188, 200, 211, 221, 230, 238, 245, 251, 256, 260, 263, 265]
private def rIL_w16ProjectionD8Device48_left : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253]
private theorem cMF_w16ProjectionD8Device48_left : cFastB 31 31 13 130 31 31 = 266 := by decide +kernel
private theorem root_w16ProjectionD8Device48_left : Nat.sqrt 266 = 16 := by decide +kernel
private theorem cm_w16ProjectionD8Device48_left : buildCMid 31 31 13 130 (nmin (99 + 1) 31) 0 = cML_w16ProjectionD8Device48_left := by decide +kernel
private theorem rl_w16ProjectionD8Device48_left : buildRInf 1 266 200 1 = rIL_w16ProjectionD8Device48_left := by decide +kernel
private theorem w16ProjectionD8Device48_left_0 : pluckerChunk 99 31 31 13 130 1 16 cML_w16ProjectionD8Device48_left rIL_w16ProjectionD8Device48_left 266 26 135 0 0 = (150199, 577674) := by decide +kernel
private theorem w16ProjectionD8Device48_left_1 : pluckerChunk 99 31 31 13 130 1 16 cML_w16ProjectionD8Device48_left rIL_w16ProjectionD8Device48_left 266 26 109 150199 577674 = (649344, 5612492) := by decide +kernel
private theorem w16ProjectionD8Device48_left_2 : pluckerChunk 99 31 31 13 130 1 16 cML_w16ProjectionD8Device48_left rIL_w16ProjectionD8Device48_left 266 26 83 649344 5612492 = (1009579, 16868602) := by decide +kernel
private theorem w16ProjectionD8Device48_left_3 : pluckerChunk 99 31 31 13 130 1 16 cML_w16ProjectionD8Device48_left rIL_w16ProjectionD8Device48_left 266 26 57 1009579 16868602 = (1190163, 26992006) := by decide +kernel
private theorem w16ProjectionD8Device48_left_4 : pluckerChunk 99 31 31 13 130 1 16 cML_w16ProjectionD8Device48_left rIL_w16ProjectionD8Device48_left 266 26 31 1190163 26992006 = (1220349, 29326423) := by decide +kernel
private theorem w16ProjectionD8Device48_left_5 : pluckerChunk 99 31 31 13 130 1 16 cML_w16ProjectionD8Device48_left rIL_w16ProjectionD8Device48_left 266 26 5 1220349 29326423 = (1220349, 29326423) := by decide +kernel
private theorem w16ProjectionD8Device48_left_6 : pluckerChunk 99 31 31 13 130 1 16 cML_w16ProjectionD8Device48_left rIL_w16ProjectionD8Device48_left 266 5 0 1220349 29326423 = (1220349, 29326423) := by decide +kernel
private theorem w16ProjectionD8Device48_left : pluckerUGFast 99 31 31 13 130 1 = (1220349, 29326423) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device48_left root_w16ProjectionD8Device48_left cm_w16ProjectionD8Device48_left rl_w16ProjectionD8Device48_left
  rw [show 31 + 130 = 26 + 135 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device48_left_0]
  rw [show 135 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device48_left_1]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device48_left_2]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device48_left_3]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device48_left_4]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device48_left_5]
  exact w16ProjectionD8Device48_left_6
theorem w16ProjectionD8Device48_ok : proved 2601 2750 w16ProjectionD8Device48 := by
  change skewCheck 2601 2750 459 1 ⟨73,99,31,31,13,12,76⟩ = true
  exact skewCheck_of_vals w16ProjectionD8Device48_count w16ProjectionD8Device48_rank w16ProjectionD8Device48_left w16ProjectionD8Device48_right (by decide +kernel)

def w16ProjectionD8Device49 : Device := ⟨⟨69,94,29,29,12,9,68⟩, 229, 0⟩
private theorem w16ProjectionD8Device49_count : triStatsFast 94 29 29 12 = (18837, 1017120, 347282) := by decide +kernel
private theorem w16ProjectionD8Device49_rank_0 : triRankChunk 69 29 29 12 70 25 0 = 254120 := by decide +kernel
private theorem w16ProjectionD8Device49_rank_1 : triRankChunk 69 29 29 12 25 0 254120 = 382008 := by decide +kernel
private theorem w16ProjectionD8Device49_rank : triRankFastB 69 94 29 29 12 = 382008 := by
  apply triRankFastB_of_chunk
  rw [show 94 + 1 = 70 + 25 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD8Device49_rank_0]
  exact w16ProjectionD8Device49_rank_1
private def cML_w16ProjectionD8Device49_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_w16ProjectionD8Device49_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226]
private theorem cMF_w16ProjectionD8Device49_right : cFastB 29 29 12 123 29 29 = 234 := by decide +kernel
private theorem root_w16ProjectionD8Device49_right : Nat.sqrt 234 = 15 := by decide +kernel
private theorem cm_w16ProjectionD8Device49_right : buildCMid 29 29 12 123 (nmin (94 + 1) 29) 0 = cML_w16ProjectionD8Device49_right := by decide +kernel
private theorem rl_w16ProjectionD8Device49_right : buildRInf 9 234 200 1 = rIL_w16ProjectionD8Device49_right := by decide +kernel
private theorem w16ProjectionD8Device49_right_0 : pluckerChunk 94 29 29 12 123 9 15 cML_w16ProjectionD8Device49_right rIL_w16ProjectionD8Device49_right 234 26 126 0 0 = (127722, 1513728) := by decide +kernel
private theorem w16ProjectionD8Device49_right_1 : pluckerChunk 94 29 29 12 123 9 15 cML_w16ProjectionD8Device49_right rIL_w16ProjectionD8Device49_right 234 26 100 127722 1513728 = (475810, 9150388) := by decide +kernel
private theorem w16ProjectionD8Device49_right_2 : pluckerChunk 94 29 29 12 123 9 15 cML_w16ProjectionD8Device49_right rIL_w16ProjectionD8Device49_right 234 26 74 475810 9150388 = (672188, 18335317) := by decide +kernel
private theorem w16ProjectionD8Device49_right_3 : pluckerChunk 94 29 29 12 123 9 15 cML_w16ProjectionD8Device49_right rIL_w16ProjectionD8Device49_right 234 26 48 672188 18335317 = (718197, 21521113) := by decide +kernel
private theorem w16ProjectionD8Device49_right_4 : pluckerChunk 94 29 29 12 123 9 15 cML_w16ProjectionD8Device49_right rIL_w16ProjectionD8Device49_right 234 26 22 718197 21521113 = (718197, 21521113) := by decide +kernel
private theorem w16ProjectionD8Device49_right_5 : pluckerChunk 94 29 29 12 123 9 15 cML_w16ProjectionD8Device49_right rIL_w16ProjectionD8Device49_right 234 22 0 718197 21521113 = (718197, 21521113) := by decide +kernel
private theorem w16ProjectionD8Device49_right : pluckerUGFast 94 29 29 12 123 9 = (718197, 21521113) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device49_right root_w16ProjectionD8Device49_right cm_w16ProjectionD8Device49_right rl_w16ProjectionD8Device49_right
  rw [show 29 + 123 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device49_right_0]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device49_right_1]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device49_right_2]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device49_right_3]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device49_right_4]
  exact w16ProjectionD8Device49_right_5
private def cML_w16ProjectionD8Device49_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_w16ProjectionD8Device49_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225]
private theorem cMF_w16ProjectionD8Device49_left : cFastB 29 29 12 123 29 29 = 234 := by decide +kernel
private theorem root_w16ProjectionD8Device49_left : Nat.sqrt 234 = 15 := by decide +kernel
private theorem cm_w16ProjectionD8Device49_left : buildCMid 29 29 12 123 (nmin (94 + 1) 29) 0 = cML_w16ProjectionD8Device49_left := by decide +kernel
private theorem rl_w16ProjectionD8Device49_left : buildRInf 0 234 200 1 = rIL_w16ProjectionD8Device49_left := by decide +kernel
private theorem w16ProjectionD8Device49_left_0 : pluckerChunk 94 29 29 12 123 0 15 cML_w16ProjectionD8Device49_left rIL_w16ProjectionD8Device49_left 234 26 126 0 0 = (143283, 408015) := by decide +kernel
private theorem w16ProjectionD8Device49_left_1 : pluckerChunk 94 29 29 12 123 0 15 cML_w16ProjectionD8Device49_left rIL_w16ProjectionD8Device49_left 234 26 100 143283 408015 = (569279, 4419557) := by decide +kernel
private theorem w16ProjectionD8Device49_left_2 : pluckerChunk 94 29 29 12 123 0 15 cML_w16ProjectionD8Device49_left rIL_w16ProjectionD8Device49_left 234 26 74 569279 4419557 = (863787, 13496122) := by decide +kernel
private theorem w16ProjectionD8Device49_left_3 : pluckerChunk 94 29 29 12 123 0 15 cML_w16ProjectionD8Device49_left rIL_w16ProjectionD8Device49_left 234 26 48 863787 13496122 = (1000452, 21061574) := by decide +kernel
private theorem w16ProjectionD8Device49_left_4 : pluckerChunk 94 29 29 12 123 0 15 cML_w16ProjectionD8Device49_left rIL_w16ProjectionD8Device49_left 234 26 22 1000452 21061574 = (1016577, 22284796) := by decide +kernel
private theorem w16ProjectionD8Device49_left_5 : pluckerChunk 94 29 29 12 123 0 15 cML_w16ProjectionD8Device49_left rIL_w16ProjectionD8Device49_left 234 22 0 1016577 22284796 = (1016577, 22284796) := by decide +kernel
private theorem w16ProjectionD8Device49_left : pluckerUGFast 94 29 29 12 123 0 = (1016577, 22284796) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device49_left root_w16ProjectionD8Device49_left cm_w16ProjectionD8Device49_left rl_w16ProjectionD8Device49_left
  rw [show 29 + 123 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device49_left_0]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device49_left_1]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device49_left_2]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device49_left_3]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device49_left_4]
  exact w16ProjectionD8Device49_left_5
theorem w16ProjectionD8Device49_ok : proved 2601 2750 w16ProjectionD8Device49 := by
  change skewCheck 2601 2750 229 0 ⟨69,94,29,29,12,9,68⟩ = true
  exact skewCheck_of_vals w16ProjectionD8Device49_count w16ProjectionD8Device49_rank w16ProjectionD8Device49_left w16ProjectionD8Device49_right (by decide +kernel)


end Koala7039.Projection

end BundlePiece6

section BundlePiece7

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

def w16ProjectionD8Device50 : Device := ⟨⟨57,78,23,23,9,5,65⟩, 229, 0⟩
private theorem w16ProjectionD8Device50_count : triStatsFast 78 23 23 9 = (10125, 451075, 146825) := by decide +kernel
private theorem w16ProjectionD8Device50_rank_0 : triRankChunk 57 23 23 9 70 9 0 = 162009 := by decide +kernel
private theorem w16ProjectionD8Device50_rank_1 : triRankChunk 57 23 23 9 9 0 162009 = 170424 := by decide +kernel
private theorem w16ProjectionD8Device50_rank : triRankFastB 57 78 23 23 9 = 170424 := by
  apply triRankFastB_of_chunk
  rw [show 78 + 1 = 70 + 9 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD8Device50_rank_0]
  exact w16ProjectionD8Device50_rank_1
private def cML_w16ProjectionD8Device50_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 114, 122, 129, 135, 140, 144, 147, 149]
private def rIL_w16ProjectionD8Device50_right : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137]
private theorem cMF_w16ProjectionD8Device50_right : cFastB 23 23 9 101 23 23 = 150 := by decide +kernel
private theorem root_w16ProjectionD8Device50_right : Nat.sqrt 150 = 12 := by decide +kernel
private theorem cm_w16ProjectionD8Device50_right : buildCMid 23 23 9 101 (nmin (78 + 1) 23) 0 = cML_w16ProjectionD8Device50_right := by decide +kernel
private theorem rl_w16ProjectionD8Device50_right : buildRInf 5 150 200 1 = rIL_w16ProjectionD8Device50_right := by decide +kernel
private theorem w16ProjectionD8Device50_right_0 : pluckerChunk 78 23 23 9 101 5 12 cML_w16ProjectionD8Device50_right rIL_w16ProjectionD8Device50_right 150 26 98 0 0 = (103001, 833237) := by decide +kernel
private theorem w16ProjectionD8Device50_right_1 : pluckerChunk 78 23 23 9 101 5 12 cML_w16ProjectionD8Device50_right rIL_w16ProjectionD8Device50_right 150 26 72 103001 833237 = (276268, 4633786) := by decide +kernel
private theorem w16ProjectionD8Device50_right_2 : pluckerChunk 78 23 23 9 101 5 12 cML_w16ProjectionD8Device50_right rIL_w16ProjectionD8Device50_right 150 26 46 276268 4633786 = (348353, 7966327) := by decide +kernel
private theorem w16ProjectionD8Device50_right_3 : pluckerChunk 78 23 23 9 101 5 12 cML_w16ProjectionD8Device50_right rIL_w16ProjectionD8Device50_right 150 26 20 348353 7966327 = (351871, 8199294) := by decide +kernel
private theorem w16ProjectionD8Device50_right_4 : pluckerChunk 78 23 23 9 101 5 12 cML_w16ProjectionD8Device50_right rIL_w16ProjectionD8Device50_right 150 20 0 351871 8199294 = (351871, 8199294) := by decide +kernel
private theorem w16ProjectionD8Device50_right : pluckerUGFast 78 23 23 9 101 5 = (351871, 8199294) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device50_right root_w16ProjectionD8Device50_right cm_w16ProjectionD8Device50_right rl_w16ProjectionD8Device50_right
  rw [show 23 + 101 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device50_right_0]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device50_right_1]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device50_right_2]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device50_right_3]
  exact w16ProjectionD8Device50_right_4
private def cML_w16ProjectionD8Device50_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 114, 122, 129, 135, 140, 144, 147, 149]
private def rIL_w16ProjectionD8Device50_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144]
private theorem cMF_w16ProjectionD8Device50_left : cFastB 23 23 9 101 23 23 = 150 := by decide +kernel
private theorem root_w16ProjectionD8Device50_left : Nat.sqrt 150 = 12 := by decide +kernel
private theorem cm_w16ProjectionD8Device50_left : buildCMid 23 23 9 101 (nmin (78 + 1) 23) 0 = cML_w16ProjectionD8Device50_left := by decide +kernel
private theorem rl_w16ProjectionD8Device50_left : buildRInf 0 150 200 1 = rIL_w16ProjectionD8Device50_left := by decide +kernel
private theorem w16ProjectionD8Device50_left_0 : pluckerChunk 78 23 23 9 101 0 12 cML_w16ProjectionD8Device50_left rIL_w16ProjectionD8Device50_left 150 26 98 0 0 = (111560, 329754) := by decide +kernel
private theorem w16ProjectionD8Device50_left_1 : pluckerChunk 78 23 23 9 101 0 12 cML_w16ProjectionD8Device50_left rIL_w16ProjectionD8Device50_left 150 26 72 111560 329754 = (319887, 3100754) := by decide +kernel
private theorem w16ProjectionD8Device50_left_2 : pluckerChunk 78 23 23 9 101 0 12 cML_w16ProjectionD8Device50_left rIL_w16ProjectionD8Device50_left 150 26 46 319887 3100754 = (430465, 7197249) := by decide +kernel
private theorem w16ProjectionD8Device50_left_3 : pluckerChunk 78 23 23 9 101 0 12 cML_w16ProjectionD8Device50_left rIL_w16ProjectionD8Device50_left 150 26 20 430465 7197249 = (450623, 8369412) := by decide +kernel
private theorem w16ProjectionD8Device50_left_4 : pluckerChunk 78 23 23 9 101 0 12 cML_w16ProjectionD8Device50_left rIL_w16ProjectionD8Device50_left 150 20 0 450623 8369412 = (450623, 8369412) := by decide +kernel
private theorem w16ProjectionD8Device50_left : pluckerUGFast 78 23 23 9 101 0 = (450623, 8369412) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device50_left root_w16ProjectionD8Device50_left cm_w16ProjectionD8Device50_left rl_w16ProjectionD8Device50_left
  rw [show 23 + 101 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device50_left_0]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device50_left_1]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device50_left_2]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device50_left_3]
  exact w16ProjectionD8Device50_left_4
theorem w16ProjectionD8Device50_ok : proved 2601 2750 w16ProjectionD8Device50 := by
  change skewCheck 2601 2750 229 0 ⟨57,78,23,23,9,5,65⟩ = true
  exact skewCheck_of_vals w16ProjectionD8Device50_count w16ProjectionD8Device50_rank w16ProjectionD8Device50_left w16ProjectionD8Device50_right (by decide +kernel)

def w16ProjectionD8Device51 : Device := ⟨⟨57,78,23,23,9,4,58⟩, 229, 0⟩
private theorem w16ProjectionD8Device51_count : triStatsFast 78 23 23 9 = (10125, 451075, 146825) := by decide +kernel
private theorem w16ProjectionD8Device51_rank_0 : triRankChunk 57 23 23 9 70 9 0 = 162009 := by decide +kernel
private theorem w16ProjectionD8Device51_rank_1 : triRankChunk 57 23 23 9 9 0 162009 = 170424 := by decide +kernel
private theorem w16ProjectionD8Device51_rank : triRankFastB 57 78 23 23 9 = 170424 := by
  apply triRankFastB_of_chunk
  rw [show 78 + 1 = 70 + 9 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD8Device51_rank_0]
  exact w16ProjectionD8Device51_rank_1
private def cML_w16ProjectionD8Device51_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 114, 122, 129, 135, 140, 144, 147, 149]
private def rIL_w16ProjectionD8Device51_right : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139]
private theorem cMF_w16ProjectionD8Device51_right : cFastB 23 23 9 101 23 23 = 150 := by decide +kernel
private theorem root_w16ProjectionD8Device51_right : Nat.sqrt 150 = 12 := by decide +kernel
private theorem cm_w16ProjectionD8Device51_right : buildCMid 23 23 9 101 (nmin (78 + 1) 23) 0 = cML_w16ProjectionD8Device51_right := by decide +kernel
private theorem rl_w16ProjectionD8Device51_right : buildRInf 4 150 200 1 = rIL_w16ProjectionD8Device51_right := by decide +kernel
private theorem w16ProjectionD8Device51_right_0 : pluckerChunk 78 23 23 9 101 4 12 cML_w16ProjectionD8Device51_right rIL_w16ProjectionD8Device51_right 150 26 98 0 0 = (104695, 740534) := by decide +kernel
private theorem w16ProjectionD8Device51_right_1 : pluckerChunk 78 23 23 9 101 4 12 cML_w16ProjectionD8Device51_right rIL_w16ProjectionD8Device51_right 150 26 72 104695 740534 = (283666, 4410969) := by decide +kernel
private theorem w16ProjectionD8Device51_right_2 : pluckerChunk 78 23 23 9 101 4 12 cML_w16ProjectionD8Device51_right rIL_w16ProjectionD8Device51_right 150 26 46 283666 4410969 = (361630, 7908876) := by decide +kernel
private theorem w16ProjectionD8Device51_right_3 : pluckerChunk 78 23 23 9 101 4 12 cML_w16ProjectionD8Device51_right rIL_w16ProjectionD8Device51_right 150 26 20 361630 7908876 = (366782, 8242905) := by decide +kernel
private theorem w16ProjectionD8Device51_right_4 : pluckerChunk 78 23 23 9 101 4 12 cML_w16ProjectionD8Device51_right rIL_w16ProjectionD8Device51_right 150 20 0 366782 8242905 = (366782, 8242905) := by decide +kernel
private theorem w16ProjectionD8Device51_right : pluckerUGFast 78 23 23 9 101 4 = (366782, 8242905) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device51_right root_w16ProjectionD8Device51_right cm_w16ProjectionD8Device51_right rl_w16ProjectionD8Device51_right
  rw [show 23 + 101 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device51_right_0]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device51_right_1]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device51_right_2]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device51_right_3]
  exact w16ProjectionD8Device51_right_4
private def cML_w16ProjectionD8Device51_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 114, 122, 129, 135, 140, 144, 147, 149]
private def rIL_w16ProjectionD8Device51_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144]
private theorem cMF_w16ProjectionD8Device51_left : cFastB 23 23 9 101 23 23 = 150 := by decide +kernel
private theorem root_w16ProjectionD8Device51_left : Nat.sqrt 150 = 12 := by decide +kernel
private theorem cm_w16ProjectionD8Device51_left : buildCMid 23 23 9 101 (nmin (78 + 1) 23) 0 = cML_w16ProjectionD8Device51_left := by decide +kernel
private theorem rl_w16ProjectionD8Device51_left : buildRInf 0 150 200 1 = rIL_w16ProjectionD8Device51_left := by decide +kernel
private theorem w16ProjectionD8Device51_left_0 : pluckerChunk 78 23 23 9 101 0 12 cML_w16ProjectionD8Device51_left rIL_w16ProjectionD8Device51_left 150 26 98 0 0 = (111560, 329754) := by decide +kernel
private theorem w16ProjectionD8Device51_left_1 : pluckerChunk 78 23 23 9 101 0 12 cML_w16ProjectionD8Device51_left rIL_w16ProjectionD8Device51_left 150 26 72 111560 329754 = (319887, 3100754) := by decide +kernel
private theorem w16ProjectionD8Device51_left_2 : pluckerChunk 78 23 23 9 101 0 12 cML_w16ProjectionD8Device51_left rIL_w16ProjectionD8Device51_left 150 26 46 319887 3100754 = (430465, 7197249) := by decide +kernel
private theorem w16ProjectionD8Device51_left_3 : pluckerChunk 78 23 23 9 101 0 12 cML_w16ProjectionD8Device51_left rIL_w16ProjectionD8Device51_left 150 26 20 430465 7197249 = (450623, 8369412) := by decide +kernel
private theorem w16ProjectionD8Device51_left_4 : pluckerChunk 78 23 23 9 101 0 12 cML_w16ProjectionD8Device51_left rIL_w16ProjectionD8Device51_left 150 20 0 450623 8369412 = (450623, 8369412) := by decide +kernel
private theorem w16ProjectionD8Device51_left : pluckerUGFast 78 23 23 9 101 0 = (450623, 8369412) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device51_left root_w16ProjectionD8Device51_left cm_w16ProjectionD8Device51_left rl_w16ProjectionD8Device51_left
  rw [show 23 + 101 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device51_left_0]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device51_left_1]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device51_left_2]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device51_left_3]
  exact w16ProjectionD8Device51_left_4
theorem w16ProjectionD8Device51_ok : proved 2601 2750 w16ProjectionD8Device51 := by
  change skewCheck 2601 2750 229 0 ⟨57,78,23,23,9,4,58⟩ = true
  exact skewCheck_of_vals w16ProjectionD8Device51_count w16ProjectionD8Device51_rank w16ProjectionD8Device51_left w16ProjectionD8Device51_right (by decide +kernel)

def w16ProjectionD8Device52 : Device := ⟨⟨57,78,23,23,9,3,52⟩, 229, 0⟩
private theorem w16ProjectionD8Device52_count : triStatsFast 78 23 23 9 = (10125, 451075, 146825) := by decide +kernel
private theorem w16ProjectionD8Device52_rank_0 : triRankChunk 57 23 23 9 70 9 0 = 162009 := by decide +kernel
private theorem w16ProjectionD8Device52_rank_1 : triRankChunk 57 23 23 9 9 0 162009 = 170424 := by decide +kernel
private theorem w16ProjectionD8Device52_rank : triRankFastB 57 78 23 23 9 = 170424 := by
  apply triRankFastB_of_chunk
  rw [show 78 + 1 = 70 + 9 by decide, triRankChunk_add, Nat.zero_add, w16ProjectionD8Device52_rank_0]
  exact w16ProjectionD8Device52_rank_1
private def cML_w16ProjectionD8Device52_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 114, 122, 129, 135, 140, 144, 147, 149]
private def rIL_w16ProjectionD8Device52_right : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138]
private theorem cMF_w16ProjectionD8Device52_right : cFastB 23 23 9 101 23 23 = 150 := by decide +kernel
private theorem root_w16ProjectionD8Device52_right : Nat.sqrt 150 = 12 := by decide +kernel
private theorem cm_w16ProjectionD8Device52_right : buildCMid 23 23 9 101 (nmin (78 + 1) 23) 0 = cML_w16ProjectionD8Device52_right := by decide +kernel
private theorem rl_w16ProjectionD8Device52_right : buildRInf 3 150 200 1 = rIL_w16ProjectionD8Device52_right := by decide +kernel
private theorem w16ProjectionD8Device52_right_0 : pluckerChunk 78 23 23 9 101 3 12 cML_w16ProjectionD8Device52_right rIL_w16ProjectionD8Device52_right 150 26 98 0 0 = (106393, 644164) := by decide +kernel
private theorem w16ProjectionD8Device52_right_1 : pluckerChunk 78 23 23 9 101 3 12 cML_w16ProjectionD8Device52_right rIL_w16ProjectionD8Device52_right 150 26 72 106393 644164 = (291603, 4154492) := by decide +kernel
private theorem w16ProjectionD8Device52_right_2 : pluckerChunk 78 23 23 9 101 3 12 cML_w16ProjectionD8Device52_right rIL_w16ProjectionD8Device52_right 150 26 46 291603 4154492 = (376134, 7815308) := by decide +kernel
private theorem w16ProjectionD8Device52_right_3 : pluckerChunk 78 23 23 9 101 3 12 cML_w16ProjectionD8Device52_right rIL_w16ProjectionD8Device52_right 150 26 20 376134 7815308 = (383510, 8282678) := by decide +kernel
private theorem w16ProjectionD8Device52_right_4 : pluckerChunk 78 23 23 9 101 3 12 cML_w16ProjectionD8Device52_right rIL_w16ProjectionD8Device52_right 150 20 0 383510 8282678 = (383510, 8282678) := by decide +kernel
private theorem w16ProjectionD8Device52_right : pluckerUGFast 78 23 23 9 101 3 = (383510, 8282678) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device52_right root_w16ProjectionD8Device52_right cm_w16ProjectionD8Device52_right rl_w16ProjectionD8Device52_right
  rw [show 23 + 101 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device52_right_0]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device52_right_1]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device52_right_2]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device52_right_3]
  exact w16ProjectionD8Device52_right_4
private def cML_w16ProjectionD8Device52_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 114, 122, 129, 135, 140, 144, 147, 149]
private def rIL_w16ProjectionD8Device52_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144]
private theorem cMF_w16ProjectionD8Device52_left : cFastB 23 23 9 101 23 23 = 150 := by decide +kernel
private theorem root_w16ProjectionD8Device52_left : Nat.sqrt 150 = 12 := by decide +kernel
private theorem cm_w16ProjectionD8Device52_left : buildCMid 23 23 9 101 (nmin (78 + 1) 23) 0 = cML_w16ProjectionD8Device52_left := by decide +kernel
private theorem rl_w16ProjectionD8Device52_left : buildRInf 0 150 200 1 = rIL_w16ProjectionD8Device52_left := by decide +kernel
private theorem w16ProjectionD8Device52_left_0 : pluckerChunk 78 23 23 9 101 0 12 cML_w16ProjectionD8Device52_left rIL_w16ProjectionD8Device52_left 150 26 98 0 0 = (111560, 329754) := by decide +kernel
private theorem w16ProjectionD8Device52_left_1 : pluckerChunk 78 23 23 9 101 0 12 cML_w16ProjectionD8Device52_left rIL_w16ProjectionD8Device52_left 150 26 72 111560 329754 = (319887, 3100754) := by decide +kernel
private theorem w16ProjectionD8Device52_left_2 : pluckerChunk 78 23 23 9 101 0 12 cML_w16ProjectionD8Device52_left rIL_w16ProjectionD8Device52_left 150 26 46 319887 3100754 = (430465, 7197249) := by decide +kernel
private theorem w16ProjectionD8Device52_left_3 : pluckerChunk 78 23 23 9 101 0 12 cML_w16ProjectionD8Device52_left rIL_w16ProjectionD8Device52_left 150 26 20 430465 7197249 = (450623, 8369412) := by decide +kernel
private theorem w16ProjectionD8Device52_left_4 : pluckerChunk 78 23 23 9 101 0 12 cML_w16ProjectionD8Device52_left rIL_w16ProjectionD8Device52_left 150 20 0 450623 8369412 = (450623, 8369412) := by decide +kernel
private theorem w16ProjectionD8Device52_left : pluckerUGFast 78 23 23 9 101 0 = (450623, 8369412) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device52_left root_w16ProjectionD8Device52_left cm_w16ProjectionD8Device52_left rl_w16ProjectionD8Device52_left
  rw [show 23 + 101 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device52_left_0]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device52_left_1]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device52_left_2]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device52_left_3]
  exact w16ProjectionD8Device52_left_4
theorem w16ProjectionD8Device52_ok : proved 2601 2750 w16ProjectionD8Device52 := by
  change skewCheck 2601 2750 229 0 ⟨57,78,23,23,9,3,52⟩ = true
  exact skewCheck_of_vals w16ProjectionD8Device52_count w16ProjectionD8Device52_rank w16ProjectionD8Device52_left w16ProjectionD8Device52_right (by decide +kernel)

def w16ProjectionD8Device53 : Device := ⟨⟨49,67,20,20,8,4,71⟩, 229, 0⟩
private theorem w16ProjectionD8Device53_count : triStatsFast 67 20 20 8 = (6786, 260052, 85626) := by decide +kernel
private theorem w16ProjectionD8Device53_rank_0 : triRankChunk 49 20 20 8 68 0 0 = 98324 := by decide +kernel
private theorem w16ProjectionD8Device53_rank : triRankFastB 49 67 20 20 8 = 98324 := by
  apply triRankFastB_of_chunk
  exact w16ProjectionD8Device53_rank_0
private def cML_w16ProjectionD8Device53_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 89, 96, 102, 107, 111, 114, 116]
private def rIL_w16ProjectionD8Device53_right : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114]
private theorem cMF_w16ProjectionD8Device53_right : cFastB 20 20 8 87 20 20 = 117 := by decide +kernel
private theorem root_w16ProjectionD8Device53_right : Nat.sqrt 117 = 10 := by decide +kernel
private theorem cm_w16ProjectionD8Device53_right : buildCMid 20 20 8 87 (nmin (67 + 1) 20) 0 = cML_w16ProjectionD8Device53_right := by decide +kernel
private theorem rl_w16ProjectionD8Device53_right : buildRInf 4 117 200 1 = rIL_w16ProjectionD8Device53_right := by decide +kernel
private theorem w16ProjectionD8Device53_right_0 : pluckerChunk 67 20 20 8 87 4 10 cML_w16ProjectionD8Device53_right rIL_w16ProjectionD8Device53_right 117 26 81 0 0 = (79178, 601410) := by decide +kernel
private theorem w16ProjectionD8Device53_right_1 : pluckerChunk 67 20 20 8 87 4 10 cML_w16ProjectionD8Device53_right rIL_w16ProjectionD8Device53_right 117 26 55 79178 601410 = (180800, 2939247) := by decide +kernel
private theorem w16ProjectionD8Device53_right_2 : pluckerChunk 67 20 20 8 87 4 10 cML_w16ProjectionD8Device53_right rIL_w16ProjectionD8Device53_right 117 26 29 180800 2939247 = (206024, 4077469) := by decide +kernel
private theorem w16ProjectionD8Device53_right_3 : pluckerChunk 67 20 20 8 87 4 10 cML_w16ProjectionD8Device53_right rIL_w16ProjectionD8Device53_right 117 26 3 206024 4077469 = (206024, 4077469) := by decide +kernel
private theorem w16ProjectionD8Device53_right_4 : pluckerChunk 67 20 20 8 87 4 10 cML_w16ProjectionD8Device53_right rIL_w16ProjectionD8Device53_right 117 3 0 206024 4077469 = (206024, 4077469) := by decide +kernel
private theorem w16ProjectionD8Device53_right : pluckerUGFast 67 20 20 8 87 4 = (206024, 4077469) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device53_right root_w16ProjectionD8Device53_right cm_w16ProjectionD8Device53_right rl_w16ProjectionD8Device53_right
  rw [show 20 + 87 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device53_right_0]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device53_right_1]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device53_right_2]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device53_right_3]
  exact w16ProjectionD8Device53_right_4
private def cML_w16ProjectionD8Device53_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 89, 96, 102, 107, 111, 114, 116]
private def rIL_w16ProjectionD8Device53_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110]
private theorem cMF_w16ProjectionD8Device53_left : cFastB 20 20 8 87 20 20 = 117 := by decide +kernel
private theorem root_w16ProjectionD8Device53_left : Nat.sqrt 117 = 10 := by decide +kernel
private theorem cm_w16ProjectionD8Device53_left : buildCMid 20 20 8 87 (nmin (67 + 1) 20) 0 = cML_w16ProjectionD8Device53_left := by decide +kernel
private theorem rl_w16ProjectionD8Device53_left : buildRInf 0 117 200 1 = rIL_w16ProjectionD8Device53_left := by decide +kernel
private theorem w16ProjectionD8Device53_left_0 : pluckerChunk 67 20 20 8 87 0 10 cML_w16ProjectionD8Device53_left rIL_w16ProjectionD8Device53_left 117 26 81 0 0 = (85945, 275064) := by decide +kernel
private theorem w16ProjectionD8Device53_left_1 : pluckerChunk 67 20 20 8 87 0 10 cML_w16ProjectionD8Device53_left rIL_w16ProjectionD8Device53_left 117 26 55 85945 275064 = (211034, 2229660) := by decide +kernel
private theorem w16ProjectionD8Device53_left_2 : pluckerChunk 67 20 20 8 87 0 10 cML_w16ProjectionD8Device53_left rIL_w16ProjectionD8Device53_left 117 26 29 211034 2229660 = (258449, 4073015) := by decide +kernel
private theorem w16ProjectionD8Device53_left_3 : pluckerChunk 67 20 20 8 87 0 10 cML_w16ProjectionD8Device53_left rIL_w16ProjectionD8Device53_left 117 26 3 258449 4073015 = (259884, 4156234) := by decide +kernel
private theorem w16ProjectionD8Device53_left_4 : pluckerChunk 67 20 20 8 87 0 10 cML_w16ProjectionD8Device53_left rIL_w16ProjectionD8Device53_left 117 3 0 259884 4156234 = (259884, 4156234) := by decide +kernel
private theorem w16ProjectionD8Device53_left : pluckerUGFast 67 20 20 8 87 0 = (259884, 4156234) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device53_left root_w16ProjectionD8Device53_left cm_w16ProjectionD8Device53_left rl_w16ProjectionD8Device53_left
  rw [show 20 + 87 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device53_left_0]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device53_left_1]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device53_left_2]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device53_left_3]
  exact w16ProjectionD8Device53_left_4
theorem w16ProjectionD8Device53_ok : proved 2601 2750 w16ProjectionD8Device53 := by
  change skewCheck 2601 2750 229 0 ⟨49,67,20,20,8,4,71⟩ = true
  exact skewCheck_of_vals w16ProjectionD8Device53_count w16ProjectionD8Device53_rank w16ProjectionD8Device53_left w16ProjectionD8Device53_right (by decide +kernel)

def w16ProjectionD8Device54 : Device := ⟨⟨49,67,20,20,8,3,60⟩, 229, 0⟩
private theorem w16ProjectionD8Device54_count : triStatsFast 67 20 20 8 = (6786, 260052, 85626) := by decide +kernel
private theorem w16ProjectionD8Device54_rank_0 : triRankChunk 49 20 20 8 68 0 0 = 98324 := by decide +kernel
private theorem w16ProjectionD8Device54_rank : triRankFastB 49 67 20 20 8 = 98324 := by
  apply triRankFastB_of_chunk
  exact w16ProjectionD8Device54_rank_0
private def cML_w16ProjectionD8Device54_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 89, 96, 102, 107, 111, 114, 116]
private def rIL_w16ProjectionD8Device54_right : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114]
private theorem cMF_w16ProjectionD8Device54_right : cFastB 20 20 8 87 20 20 = 117 := by decide +kernel
private theorem root_w16ProjectionD8Device54_right : Nat.sqrt 117 = 10 := by decide +kernel
private theorem cm_w16ProjectionD8Device54_right : buildCMid 20 20 8 87 (nmin (67 + 1) 20) 0 = cML_w16ProjectionD8Device54_right := by decide +kernel
private theorem rl_w16ProjectionD8Device54_right : buildRInf 3 117 200 1 = rIL_w16ProjectionD8Device54_right := by decide +kernel
private theorem w16ProjectionD8Device54_right_0 : pluckerChunk 67 20 20 8 87 3 10 cML_w16ProjectionD8Device54_right rIL_w16ProjectionD8Device54_right 117 26 81 0 0 = (80830, 527110) := by decide +kernel
private theorem w16ProjectionD8Device54_right_1 : pluckerChunk 67 20 20 8 87 3 10 cML_w16ProjectionD8Device54_right rIL_w16ProjectionD8Device54_right 117 26 55 80830 527110 = (187231, 2812757) := by decide +kernel
private theorem w16ProjectionD8Device54_right_2 : pluckerChunk 67 20 20 8 87 3 10 cML_w16ProjectionD8Device54_right rIL_w16ProjectionD8Device54_right 117 26 29 187231 2812757 = (216528, 4100587) := by decide +kernel
private theorem w16ProjectionD8Device54_right_3 : pluckerChunk 67 20 20 8 87 3 10 cML_w16ProjectionD8Device54_right rIL_w16ProjectionD8Device54_right 117 26 3 216528 4100587 = (216548, 4101886) := by decide +kernel
private theorem w16ProjectionD8Device54_right_4 : pluckerChunk 67 20 20 8 87 3 10 cML_w16ProjectionD8Device54_right rIL_w16ProjectionD8Device54_right 117 3 0 216548 4101886 = (216548, 4101886) := by decide +kernel
private theorem w16ProjectionD8Device54_right : pluckerUGFast 67 20 20 8 87 3 = (216548, 4101886) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device54_right root_w16ProjectionD8Device54_right cm_w16ProjectionD8Device54_right rl_w16ProjectionD8Device54_right
  rw [show 20 + 87 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device54_right_0]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device54_right_1]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device54_right_2]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device54_right_3]
  exact w16ProjectionD8Device54_right_4
private def cML_w16ProjectionD8Device54_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 89, 96, 102, 107, 111, 114, 116]
private def rIL_w16ProjectionD8Device54_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110]
private theorem cMF_w16ProjectionD8Device54_left : cFastB 20 20 8 87 20 20 = 117 := by decide +kernel
private theorem root_w16ProjectionD8Device54_left : Nat.sqrt 117 = 10 := by decide +kernel
private theorem cm_w16ProjectionD8Device54_left : buildCMid 20 20 8 87 (nmin (67 + 1) 20) 0 = cML_w16ProjectionD8Device54_left := by decide +kernel
private theorem rl_w16ProjectionD8Device54_left : buildRInf 0 117 200 1 = rIL_w16ProjectionD8Device54_left := by decide +kernel
private theorem w16ProjectionD8Device54_left_0 : pluckerChunk 67 20 20 8 87 0 10 cML_w16ProjectionD8Device54_left rIL_w16ProjectionD8Device54_left 117 26 81 0 0 = (85945, 275064) := by decide +kernel
private theorem w16ProjectionD8Device54_left_1 : pluckerChunk 67 20 20 8 87 0 10 cML_w16ProjectionD8Device54_left rIL_w16ProjectionD8Device54_left 117 26 55 85945 275064 = (211034, 2229660) := by decide +kernel
private theorem w16ProjectionD8Device54_left_2 : pluckerChunk 67 20 20 8 87 0 10 cML_w16ProjectionD8Device54_left rIL_w16ProjectionD8Device54_left 117 26 29 211034 2229660 = (258449, 4073015) := by decide +kernel
private theorem w16ProjectionD8Device54_left_3 : pluckerChunk 67 20 20 8 87 0 10 cML_w16ProjectionD8Device54_left rIL_w16ProjectionD8Device54_left 117 26 3 258449 4073015 = (259884, 4156234) := by decide +kernel
private theorem w16ProjectionD8Device54_left_4 : pluckerChunk 67 20 20 8 87 0 10 cML_w16ProjectionD8Device54_left rIL_w16ProjectionD8Device54_left 117 3 0 259884 4156234 = (259884, 4156234) := by decide +kernel
private theorem w16ProjectionD8Device54_left : pluckerUGFast 67 20 20 8 87 0 = (259884, 4156234) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device54_left root_w16ProjectionD8Device54_left cm_w16ProjectionD8Device54_left rl_w16ProjectionD8Device54_left
  rw [show 20 + 87 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device54_left_0]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device54_left_1]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device54_left_2]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device54_left_3]
  exact w16ProjectionD8Device54_left_4
theorem w16ProjectionD8Device54_ok : proved 2601 2750 w16ProjectionD8Device54 := by
  change skewCheck 2601 2750 229 0 ⟨49,67,20,20,8,3,60⟩ = true
  exact skewCheck_of_vals w16ProjectionD8Device54_count w16ProjectionD8Device54_rank w16ProjectionD8Device54_left w16ProjectionD8Device54_right (by decide +kernel)

def w16ProjectionD8Device55 : Device := ⟨⟨49,67,20,20,8,2,51⟩, 229, 0⟩
private theorem w16ProjectionD8Device55_count : triStatsFast 67 20 20 8 = (6786, 260052, 85626) := by decide +kernel
private theorem w16ProjectionD8Device55_rank_0 : triRankChunk 49 20 20 8 68 0 0 = 98324 := by decide +kernel
private theorem w16ProjectionD8Device55_rank : triRankFastB 49 67 20 20 8 = 98324 := by
  apply triRankFastB_of_chunk
  exact w16ProjectionD8Device55_rank_0
private def cML_w16ProjectionD8Device55_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 89, 96, 102, 107, 111, 114, 116]
private def rIL_w16ProjectionD8Device55_right : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112]
private theorem cMF_w16ProjectionD8Device55_right : cFastB 20 20 8 87 20 20 = 117 := by decide +kernel
private theorem root_w16ProjectionD8Device55_right : Nat.sqrt 117 = 10 := by decide +kernel
private theorem cm_w16ProjectionD8Device55_right : buildCMid 20 20 8 87 (nmin (67 + 1) 20) 0 = cML_w16ProjectionD8Device55_right := by decide +kernel
private theorem rl_w16ProjectionD8Device55_right : buildRInf 2 117 200 1 = rIL_w16ProjectionD8Device55_right := by decide +kernel
private theorem w16ProjectionD8Device55_right_0 : pluckerChunk 67 20 20 8 87 2 10 cML_w16ProjectionD8Device55_right rIL_w16ProjectionD8Device55_right 117 26 81 0 0 = (82508, 448082) := by decide +kernel
private theorem w16ProjectionD8Device55_right_1 : pluckerChunk 67 20 20 8 87 2 10 cML_w16ProjectionD8Device55_right rIL_w16ProjectionD8Device55_right 117 26 55 82508 448082 = (194312, 2658406) := by decide +kernel
private theorem w16ProjectionD8Device55_right_2 : pluckerChunk 67 20 20 8 87 2 10 cML_w16ProjectionD8Device55_right rIL_w16ProjectionD8Device55_right 117 26 29 194312 2658406 = (228531, 4115450) := by decide +kernel
private theorem w16ProjectionD8Device55_right_3 : pluckerChunk 67 20 20 8 87 2 10 cML_w16ProjectionD8Device55_right rIL_w16ProjectionD8Device55_right 117 26 3 228531 4115450 = (228687, 4125207) := by decide +kernel
private theorem w16ProjectionD8Device55_right_4 : pluckerChunk 67 20 20 8 87 2 10 cML_w16ProjectionD8Device55_right rIL_w16ProjectionD8Device55_right 117 3 0 228687 4125207 = (228687, 4125207) := by decide +kernel
private theorem w16ProjectionD8Device55_right : pluckerUGFast 67 20 20 8 87 2 = (228687, 4125207) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device55_right root_w16ProjectionD8Device55_right cm_w16ProjectionD8Device55_right rl_w16ProjectionD8Device55_right
  rw [show 20 + 87 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device55_right_0]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device55_right_1]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device55_right_2]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device55_right_3]
  exact w16ProjectionD8Device55_right_4
private def cML_w16ProjectionD8Device55_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 89, 96, 102, 107, 111, 114, 116]
private def rIL_w16ProjectionD8Device55_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110]
private theorem cMF_w16ProjectionD8Device55_left : cFastB 20 20 8 87 20 20 = 117 := by decide +kernel
private theorem root_w16ProjectionD8Device55_left : Nat.sqrt 117 = 10 := by decide +kernel
private theorem cm_w16ProjectionD8Device55_left : buildCMid 20 20 8 87 (nmin (67 + 1) 20) 0 = cML_w16ProjectionD8Device55_left := by decide +kernel
private theorem rl_w16ProjectionD8Device55_left : buildRInf 0 117 200 1 = rIL_w16ProjectionD8Device55_left := by decide +kernel
private theorem w16ProjectionD8Device55_left_0 : pluckerChunk 67 20 20 8 87 0 10 cML_w16ProjectionD8Device55_left rIL_w16ProjectionD8Device55_left 117 26 81 0 0 = (85945, 275064) := by decide +kernel
private theorem w16ProjectionD8Device55_left_1 : pluckerChunk 67 20 20 8 87 0 10 cML_w16ProjectionD8Device55_left rIL_w16ProjectionD8Device55_left 117 26 55 85945 275064 = (211034, 2229660) := by decide +kernel
private theorem w16ProjectionD8Device55_left_2 : pluckerChunk 67 20 20 8 87 0 10 cML_w16ProjectionD8Device55_left rIL_w16ProjectionD8Device55_left 117 26 29 211034 2229660 = (258449, 4073015) := by decide +kernel
private theorem w16ProjectionD8Device55_left_3 : pluckerChunk 67 20 20 8 87 0 10 cML_w16ProjectionD8Device55_left rIL_w16ProjectionD8Device55_left 117 26 3 258449 4073015 = (259884, 4156234) := by decide +kernel
private theorem w16ProjectionD8Device55_left_4 : pluckerChunk 67 20 20 8 87 0 10 cML_w16ProjectionD8Device55_left rIL_w16ProjectionD8Device55_left 117 3 0 259884 4156234 = (259884, 4156234) := by decide +kernel
private theorem w16ProjectionD8Device55_left : pluckerUGFast 67 20 20 8 87 0 = (259884, 4156234) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device55_left root_w16ProjectionD8Device55_left cm_w16ProjectionD8Device55_left rl_w16ProjectionD8Device55_left
  rw [show 20 + 87 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device55_left_0]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device55_left_1]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device55_left_2]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device55_left_3]
  exact w16ProjectionD8Device55_left_4
theorem w16ProjectionD8Device55_ok : proved 2601 2750 w16ProjectionD8Device55 := by
  change skewCheck 2601 2750 229 0 ⟨49,67,20,20,8,2,51⟩ = true
  exact skewCheck_of_vals w16ProjectionD8Device55_count w16ProjectionD8Device55_rank w16ProjectionD8Device55_left w16ProjectionD8Device55_right (by decide +kernel)

def w16ProjectionD8Device56 : Device := ⟨⟨45,61,18,18,8,3,73⟩, 229, 0⟩
private theorem w16ProjectionD8Device56_count : triStatsFast 61 18 18 8 = (5247, 182820, 60201) := by decide +kernel
private theorem w16ProjectionD8Device56_rank_0 : triRankChunk 45 18 18 8 62 0 0 = 70838 := by decide +kernel
private theorem w16ProjectionD8Device56_rank : triRankFastB 45 61 18 18 8 = 70838 := by
  apply triRankFastB_of_chunk
  exact w16ProjectionD8Device56_rank_0
private def cML_w16ProjectionD8Device56_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 71, 78, 84, 89, 93, 96, 98]
private def rIL_w16ProjectionD8Device56_right : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92]
private theorem cMF_w16ProjectionD8Device56_right : cFastB 18 18 8 79 18 18 = 99 := by decide +kernel
private theorem root_w16ProjectionD8Device56_right : Nat.sqrt 99 = 9 := by decide +kernel
private theorem cm_w16ProjectionD8Device56_right : buildCMid 18 18 8 79 (nmin (61 + 1) 18) 0 = cML_w16ProjectionD8Device56_right := by decide +kernel
private theorem rl_w16ProjectionD8Device56_right : buildRInf 3 99 200 1 = rIL_w16ProjectionD8Device56_right := by decide +kernel
private theorem w16ProjectionD8Device56_right_0 : pluckerChunk 61 18 18 8 79 3 9 cML_w16ProjectionD8Device56_right rIL_w16ProjectionD8Device56_right 99 26 71 0 0 = (66275, 461593) := by decide +kernel
private theorem w16ProjectionD8Device56_right_1 : pluckerChunk 61 18 18 8 79 3 9 cML_w16ProjectionD8Device56_right rIL_w16ProjectionD8Device56_right 99 26 45 66275 461593 = (138381, 2121881) := by decide +kernel
private theorem w16ProjectionD8Device56_right_2 : pluckerChunk 61 18 18 8 79 3 9 cML_w16ProjectionD8Device56_right rIL_w16ProjectionD8Device56_right 99 26 19 138381 2121881 = (150217, 2639411) := by decide +kernel
private theorem w16ProjectionD8Device56_right_3 : pluckerChunk 61 18 18 8 79 3 9 cML_w16ProjectionD8Device56_right rIL_w16ProjectionD8Device56_right 99 19 0 150217 2639411 = (150217, 2639411) := by decide +kernel
private theorem w16ProjectionD8Device56_right : pluckerUGFast 61 18 18 8 79 3 = (150217, 2639411) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device56_right root_w16ProjectionD8Device56_right cm_w16ProjectionD8Device56_right rl_w16ProjectionD8Device56_right
  rw [show 18 + 79 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device56_right_0]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device56_right_1]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device56_right_2]
  exact w16ProjectionD8Device56_right_3
private def cML_w16ProjectionD8Device56_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 71, 78, 84, 89, 93, 96, 98]
private def rIL_w16ProjectionD8Device56_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90]
private theorem cMF_w16ProjectionD8Device56_left : cFastB 18 18 8 79 18 18 = 99 := by decide +kernel
private theorem root_w16ProjectionD8Device56_left : Nat.sqrt 99 = 9 := by decide +kernel
private theorem cm_w16ProjectionD8Device56_left : buildCMid 18 18 8 79 (nmin (61 + 1) 18) 0 = cML_w16ProjectionD8Device56_left := by decide +kernel
private theorem rl_w16ProjectionD8Device56_left : buildRInf 0 99 200 1 = rIL_w16ProjectionD8Device56_left := by decide +kernel
private theorem w16ProjectionD8Device56_left_0 : pluckerChunk 61 18 18 8 79 0 9 cML_w16ProjectionD8Device56_left rIL_w16ProjectionD8Device56_left 99 26 71 0 0 = (71356, 244659) := by decide +kernel
private theorem w16ProjectionD8Device56_left_1 : pluckerChunk 61 18 18 8 79 0 9 cML_w16ProjectionD8Device56_left rIL_w16ProjectionD8Device56_left 99 26 45 71356 244659 = (159318, 1756320) := by decide +kernel
private theorem w16ProjectionD8Device56_left_2 : pluckerChunk 61 18 18 8 79 0 9 cML_w16ProjectionD8Device56_left rIL_w16ProjectionD8Device56_left 99 26 19 159318 1756320 = (182811, 2677508) := by decide +kernel
private theorem w16ProjectionD8Device56_left_3 : pluckerChunk 61 18 18 8 79 0 9 cML_w16ProjectionD8Device56_left rIL_w16ProjectionD8Device56_left 99 19 0 182811 2677508 = (182820, 2678044) := by decide +kernel
private theorem w16ProjectionD8Device56_left : pluckerUGFast 61 18 18 8 79 0 = (182820, 2678044) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device56_left root_w16ProjectionD8Device56_left cm_w16ProjectionD8Device56_left rl_w16ProjectionD8Device56_left
  rw [show 18 + 79 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device56_left_0]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device56_left_1]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device56_left_2]
  exact w16ProjectionD8Device56_left_3
theorem w16ProjectionD8Device56_ok : proved 2601 2750 w16ProjectionD8Device56 := by
  change skewCheck 2601 2750 229 0 ⟨45,61,18,18,8,3,73⟩ = true
  exact skewCheck_of_vals w16ProjectionD8Device56_count w16ProjectionD8Device56_rank w16ProjectionD8Device56_left w16ProjectionD8Device56_right (by decide +kernel)


end Koala7039.Projection

end BundlePiece7

section BundlePiece8

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

def w16ProjectionD8Device57 : Device := ⟨⟨45,61,18,18,8,2,59⟩, 229, 0⟩
private theorem w16ProjectionD8Device57_count : triStatsFast 61 18 18 8 = (5247, 182820, 60201) := by decide +kernel
private theorem w16ProjectionD8Device57_rank_0 : triRankChunk 45 18 18 8 62 0 0 = 70838 := by decide +kernel
private theorem w16ProjectionD8Device57_rank : triRankFastB 45 61 18 18 8 = 70838 := by
  apply triRankFastB_of_chunk
  exact w16ProjectionD8Device57_rank_0
private def cML_w16ProjectionD8Device57_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 71, 78, 84, 89, 93, 96, 98]
private def rIL_w16ProjectionD8Device57_right : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91]
private theorem cMF_w16ProjectionD8Device57_right : cFastB 18 18 8 79 18 18 = 99 := by decide +kernel
private theorem root_w16ProjectionD8Device57_right : Nat.sqrt 99 = 9 := by decide +kernel
private theorem cm_w16ProjectionD8Device57_right : buildCMid 18 18 8 79 (nmin (61 + 1) 18) 0 = cML_w16ProjectionD8Device57_right := by decide +kernel
private theorem rl_w16ProjectionD8Device57_right : buildRInf 2 99 200 1 = rIL_w16ProjectionD8Device57_right := by decide +kernel
private theorem w16ProjectionD8Device57_right_0 : pluckerChunk 61 18 18 8 79 2 9 cML_w16ProjectionD8Device57_right rIL_w16ProjectionD8Device57_right 99 26 71 0 0 = (67926, 394884) := by decide +kernel
private theorem w16ProjectionD8Device57_right_1 : pluckerChunk 61 18 18 8 79 2 9 cML_w16ProjectionD8Device57_right rIL_w16ProjectionD8Device57_right 99 26 45 67926 394884 = (144504, 2031318) := by decide +kernel
private theorem w16ProjectionD8Device57_right_2 : pluckerChunk 61 18 18 8 79 2 9 cML_w16ProjectionD8Device57_right rIL_w16ProjectionD8Device57_right 99 26 19 144504 2031318 = (159218, 2655784) := by decide +kernel
private theorem w16ProjectionD8Device57_right_3 : pluckerChunk 61 18 18 8 79 2 9 cML_w16ProjectionD8Device57_right rIL_w16ProjectionD8Device57_right 99 19 0 159218 2655784 = (159218, 2655784) := by decide +kernel
private theorem w16ProjectionD8Device57_right : pluckerUGFast 61 18 18 8 79 2 = (159218, 2655784) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device57_right root_w16ProjectionD8Device57_right cm_w16ProjectionD8Device57_right rl_w16ProjectionD8Device57_right
  rw [show 18 + 79 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device57_right_0]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device57_right_1]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device57_right_2]
  exact w16ProjectionD8Device57_right_3
private def cML_w16ProjectionD8Device57_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 71, 78, 84, 89, 93, 96, 98]
private def rIL_w16ProjectionD8Device57_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90]
private theorem cMF_w16ProjectionD8Device57_left : cFastB 18 18 8 79 18 18 = 99 := by decide +kernel
private theorem root_w16ProjectionD8Device57_left : Nat.sqrt 99 = 9 := by decide +kernel
private theorem cm_w16ProjectionD8Device57_left : buildCMid 18 18 8 79 (nmin (61 + 1) 18) 0 = cML_w16ProjectionD8Device57_left := by decide +kernel
private theorem rl_w16ProjectionD8Device57_left : buildRInf 0 99 200 1 = rIL_w16ProjectionD8Device57_left := by decide +kernel
private theorem w16ProjectionD8Device57_left_0 : pluckerChunk 61 18 18 8 79 0 9 cML_w16ProjectionD8Device57_left rIL_w16ProjectionD8Device57_left 99 26 71 0 0 = (71356, 244659) := by decide +kernel
private theorem w16ProjectionD8Device57_left_1 : pluckerChunk 61 18 18 8 79 0 9 cML_w16ProjectionD8Device57_left rIL_w16ProjectionD8Device57_left 99 26 45 71356 244659 = (159318, 1756320) := by decide +kernel
private theorem w16ProjectionD8Device57_left_2 : pluckerChunk 61 18 18 8 79 0 9 cML_w16ProjectionD8Device57_left rIL_w16ProjectionD8Device57_left 99 26 19 159318 1756320 = (182811, 2677508) := by decide +kernel
private theorem w16ProjectionD8Device57_left_3 : pluckerChunk 61 18 18 8 79 0 9 cML_w16ProjectionD8Device57_left rIL_w16ProjectionD8Device57_left 99 19 0 182811 2677508 = (182820, 2678044) := by decide +kernel
private theorem w16ProjectionD8Device57_left : pluckerUGFast 61 18 18 8 79 0 = (182820, 2678044) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device57_left root_w16ProjectionD8Device57_left cm_w16ProjectionD8Device57_left rl_w16ProjectionD8Device57_left
  rw [show 18 + 79 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device57_left_0]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device57_left_1]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device57_left_2]
  exact w16ProjectionD8Device57_left_3
theorem w16ProjectionD8Device57_ok : proved 2601 2750 w16ProjectionD8Device57 := by
  change skewCheck 2601 2750 229 0 ⟨45,61,18,18,8,2,59⟩ = true
  exact skewCheck_of_vals w16ProjectionD8Device57_count w16ProjectionD8Device57_rank w16ProjectionD8Device57_left w16ProjectionD8Device57_right (by decide +kernel)

def w16ProjectionD8Device58 : Device := ⟨⟨44,60,18,18,7,3,80⟩, 229, 0⟩
private theorem w16ProjectionD8Device58_count : triStatsFast 60 18 18 7 = (4992, 171400, 56384) := by decide +kernel
private theorem w16ProjectionD8Device58_rank_0 : triRankChunk 44 18 18 7 61 0 0 = 65271 := by decide +kernel
private theorem w16ProjectionD8Device58_rank : triRankFastB 44 60 18 18 7 = 65271 := by
  apply triRankFastB_of_chunk
  exact w16ProjectionD8Device58_rank_0
private def cML_w16ProjectionD8Device58_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 75, 81, 86, 90, 93, 95]
private def rIL_w16ProjectionD8Device58_right : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92]
private theorem cMF_w16ProjectionD8Device58_right : cFastB 18 18 7 78 18 18 = 96 := by decide +kernel
private theorem root_w16ProjectionD8Device58_right : Nat.sqrt 96 = 9 := by decide +kernel
private theorem cm_w16ProjectionD8Device58_right : buildCMid 18 18 7 78 (nmin (60 + 1) 18) 0 = cML_w16ProjectionD8Device58_right := by decide +kernel
private theorem rl_w16ProjectionD8Device58_right : buildRInf 3 96 200 1 = rIL_w16ProjectionD8Device58_right := by decide +kernel
private theorem w16ProjectionD8Device58_right_0 : pluckerChunk 60 18 18 7 78 3 9 cML_w16ProjectionD8Device58_right rIL_w16ProjectionD8Device58_right 96 26 70 0 0 = (63555, 446917) := by decide +kernel
private theorem w16ProjectionD8Device58_right_1 : pluckerChunk 60 18 18 7 78 3 9 cML_w16ProjectionD8Device58_right rIL_w16ProjectionD8Device58_right 96 26 44 63555 446917 = (130552, 1996648) := by decide +kernel
private theorem w16ProjectionD8Device58_right_2 : pluckerChunk 60 18 18 7 78 3 9 cML_w16ProjectionD8Device58_right rIL_w16ProjectionD8Device58_right 96 26 18 130552 1996648 = (140381, 2425278) := by decide +kernel
private theorem w16ProjectionD8Device58_right_3 : pluckerChunk 60 18 18 7 78 3 9 cML_w16ProjectionD8Device58_right rIL_w16ProjectionD8Device58_right 96 18 0 140381 2425278 = (140381, 2425278) := by decide +kernel
private theorem w16ProjectionD8Device58_right : pluckerUGFast 60 18 18 7 78 3 = (140381, 2425278) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device58_right root_w16ProjectionD8Device58_right cm_w16ProjectionD8Device58_right rl_w16ProjectionD8Device58_right
  rw [show 18 + 78 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device58_right_0]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device58_right_1]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device58_right_2]
  exact w16ProjectionD8Device58_right_3
private def cML_w16ProjectionD8Device58_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 75, 81, 86, 90, 93, 95]
private def rIL_w16ProjectionD8Device58_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90]
private theorem cMF_w16ProjectionD8Device58_left : cFastB 18 18 7 78 18 18 = 96 := by decide +kernel
private theorem root_w16ProjectionD8Device58_left : Nat.sqrt 96 = 9 := by decide +kernel
private theorem cm_w16ProjectionD8Device58_left : buildCMid 18 18 7 78 (nmin (60 + 1) 18) 0 = cML_w16ProjectionD8Device58_left := by decide +kernel
private theorem rl_w16ProjectionD8Device58_left : buildRInf 0 96 200 1 = rIL_w16ProjectionD8Device58_left := by decide +kernel
private theorem w16ProjectionD8Device58_left_0 : pluckerChunk 60 18 18 7 78 0 9 cML_w16ProjectionD8Device58_left rIL_w16ProjectionD8Device58_left 96 26 70 0 0 = (68546, 239389) := by decide +kernel
private theorem w16ProjectionD8Device58_left_1 : pluckerChunk 60 18 18 7 78 0 9 cML_w16ProjectionD8Device58_left rIL_w16ProjectionD8Device58_left 96 26 44 68546 239389 = (150859, 1666510) := by decide +kernel
private theorem w16ProjectionD8Device58_left_2 : pluckerChunk 60 18 18 7 78 0 9 cML_w16ProjectionD8Device58_left rIL_w16ProjectionD8Device58_left 96 26 18 150859 1666510 = (171250, 2463168) := by decide +kernel
private theorem w16ProjectionD8Device58_left_3 : pluckerChunk 60 18 18 7 78 0 9 cML_w16ProjectionD8Device58_left rIL_w16ProjectionD8Device58_left 96 18 0 171250 2463168 = (171250, 2463168) := by decide +kernel
private theorem w16ProjectionD8Device58_left : pluckerUGFast 60 18 18 7 78 0 = (171250, 2463168) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device58_left root_w16ProjectionD8Device58_left cm_w16ProjectionD8Device58_left rl_w16ProjectionD8Device58_left
  rw [show 18 + 78 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device58_left_0]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device58_left_1]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device58_left_2]
  exact w16ProjectionD8Device58_left_3
theorem w16ProjectionD8Device58_ok : proved 2601 2750 w16ProjectionD8Device58 := by
  change skewCheck 2601 2750 229 0 ⟨44,60,18,18,7,3,80⟩ = true
  exact skewCheck_of_vals w16ProjectionD8Device58_count w16ProjectionD8Device58_rank w16ProjectionD8Device58_left w16ProjectionD8Device58_right (by decide +kernel)

def w16ProjectionD8Device59 : Device := ⟨⟨44,60,18,18,7,2,63⟩, 229, 0⟩
private theorem w16ProjectionD8Device59_count : triStatsFast 60 18 18 7 = (4992, 171400, 56384) := by decide +kernel
private theorem w16ProjectionD8Device59_rank_0 : triRankChunk 44 18 18 7 61 0 0 = 65271 := by decide +kernel
private theorem w16ProjectionD8Device59_rank : triRankFastB 44 60 18 18 7 = 65271 := by
  apply triRankFastB_of_chunk
  exact w16ProjectionD8Device59_rank_0
private def cML_w16ProjectionD8Device59_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 75, 81, 86, 90, 93, 95]
private def rIL_w16ProjectionD8Device59_right : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91]
private theorem cMF_w16ProjectionD8Device59_right : cFastB 18 18 7 78 18 18 = 96 := by decide +kernel
private theorem root_w16ProjectionD8Device59_right : Nat.sqrt 96 = 9 := by decide +kernel
private theorem cm_w16ProjectionD8Device59_right : buildCMid 18 18 7 78 (nmin (60 + 1) 18) 0 = cML_w16ProjectionD8Device59_right := by decide +kernel
private theorem rl_w16ProjectionD8Device59_right : buildRInf 2 96 200 1 = rIL_w16ProjectionD8Device59_right := by decide +kernel
private theorem w16ProjectionD8Device59_right_0 : pluckerChunk 60 18 18 7 78 2 9 cML_w16ProjectionD8Device59_right rIL_w16ProjectionD8Device59_right 96 26 70 0 0 = (65167, 383609) := by decide +kernel
private theorem w16ProjectionD8Device59_right_1 : pluckerChunk 60 18 18 7 78 2 9 cML_w16ProjectionD8Device59_right rIL_w16ProjectionD8Device59_right 96 26 44 65167 383609 = (136482, 1916218) := by decide +kernel
private theorem w16ProjectionD8Device59_right_2 : pluckerChunk 60 18 18 7 78 2 9 cML_w16ProjectionD8Device59_right rIL_w16ProjectionD8Device59_right 96 26 18 136482 1916218 = (148893, 2441401) := by decide +kernel
private theorem w16ProjectionD8Device59_right_3 : pluckerChunk 60 18 18 7 78 2 9 cML_w16ProjectionD8Device59_right rIL_w16ProjectionD8Device59_right 96 18 0 148893 2441401 = (148893, 2441401) := by decide +kernel
private theorem w16ProjectionD8Device59_right : pluckerUGFast 60 18 18 7 78 2 = (148893, 2441401) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device59_right root_w16ProjectionD8Device59_right cm_w16ProjectionD8Device59_right rl_w16ProjectionD8Device59_right
  rw [show 18 + 78 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device59_right_0]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device59_right_1]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device59_right_2]
  exact w16ProjectionD8Device59_right_3
private def cML_w16ProjectionD8Device59_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 75, 81, 86, 90, 93, 95]
private def rIL_w16ProjectionD8Device59_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90]
private theorem cMF_w16ProjectionD8Device59_left : cFastB 18 18 7 78 18 18 = 96 := by decide +kernel
private theorem root_w16ProjectionD8Device59_left : Nat.sqrt 96 = 9 := by decide +kernel
private theorem cm_w16ProjectionD8Device59_left : buildCMid 18 18 7 78 (nmin (60 + 1) 18) 0 = cML_w16ProjectionD8Device59_left := by decide +kernel
private theorem rl_w16ProjectionD8Device59_left : buildRInf 0 96 200 1 = rIL_w16ProjectionD8Device59_left := by decide +kernel
private theorem w16ProjectionD8Device59_left_0 : pluckerChunk 60 18 18 7 78 0 9 cML_w16ProjectionD8Device59_left rIL_w16ProjectionD8Device59_left 96 26 70 0 0 = (68546, 239389) := by decide +kernel
private theorem w16ProjectionD8Device59_left_1 : pluckerChunk 60 18 18 7 78 0 9 cML_w16ProjectionD8Device59_left rIL_w16ProjectionD8Device59_left 96 26 44 68546 239389 = (150859, 1666510) := by decide +kernel
private theorem w16ProjectionD8Device59_left_2 : pluckerChunk 60 18 18 7 78 0 9 cML_w16ProjectionD8Device59_left rIL_w16ProjectionD8Device59_left 96 26 18 150859 1666510 = (171250, 2463168) := by decide +kernel
private theorem w16ProjectionD8Device59_left_3 : pluckerChunk 60 18 18 7 78 0 9 cML_w16ProjectionD8Device59_left rIL_w16ProjectionD8Device59_left 96 18 0 171250 2463168 = (171250, 2463168) := by decide +kernel
private theorem w16ProjectionD8Device59_left : pluckerUGFast 60 18 18 7 78 0 = (171250, 2463168) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device59_left root_w16ProjectionD8Device59_left cm_w16ProjectionD8Device59_left rl_w16ProjectionD8Device59_left
  rw [show 18 + 78 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device59_left_0]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device59_left_1]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device59_left_2]
  exact w16ProjectionD8Device59_left_3
theorem w16ProjectionD8Device59_ok : proved 2601 2750 w16ProjectionD8Device59 := by
  change skewCheck 2601 2750 229 0 ⟨44,60,18,18,7,2,63⟩ = true
  exact skewCheck_of_vals w16ProjectionD8Device59_count w16ProjectionD8Device59_rank w16ProjectionD8Device59_left w16ProjectionD8Device59_right (by decide +kernel)

def w16ProjectionD8Device60 : Device := ⟨⟨43,59,17,17,7,2,68⟩, 229, 0⟩
private theorem w16ProjectionD8Device60_count : triStatsFast 59 17 17 7 = (4532, 152284, 48716) := by decide +kernel
private theorem w16ProjectionD8Device60_rank_0 : triRankChunk 43 17 17 7 60 0 0 = 57832 := by decide +kernel
private theorem w16ProjectionD8Device60_rank : triRankFastB 43 59 17 17 7 = 57832 := by
  apply triRankFastB_of_chunk
  exact w16ProjectionD8Device60_rank_0
private def cML_w16ProjectionD8Device60_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_w16ProjectionD8Device60_right : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81]
private theorem cMF_w16ProjectionD8Device60_right : cFastB 17 17 7 76 17 17 = 88 := by decide +kernel
private theorem root_w16ProjectionD8Device60_right : Nat.sqrt 88 = 9 := by decide +kernel
private theorem cm_w16ProjectionD8Device60_right : buildCMid 17 17 7 76 (nmin (59 + 1) 17) 0 = cML_w16ProjectionD8Device60_right := by decide +kernel
private theorem rl_w16ProjectionD8Device60_right : buildRInf 2 88 200 1 = rIL_w16ProjectionD8Device60_right := by decide +kernel
private theorem w16ProjectionD8Device60_right_0 : pluckerChunk 59 17 17 7 76 2 9 cML_w16ProjectionD8Device60_right rIL_w16ProjectionD8Device60_right 88 26 67 0 0 = (60887, 372917) := by decide +kernel
private theorem w16ProjectionD8Device60_right_1 : pluckerChunk 59 17 17 7 76 2 9 cML_w16ProjectionD8Device60_right rIL_w16ProjectionD8Device60_right 88 26 41 60887 372917 = (122840, 1758359) := by decide +kernel
private theorem w16ProjectionD8Device60_right_2 : pluckerChunk 59 17 17 7 76 2 9 cML_w16ProjectionD8Device60_right rIL_w16ProjectionD8Device60_right 88 26 15 122840 1758359 = (132183, 2158220) := by decide +kernel
private theorem w16ProjectionD8Device60_right_3 : pluckerChunk 59 17 17 7 76 2 9 cML_w16ProjectionD8Device60_right rIL_w16ProjectionD8Device60_right 88 15 0 132183 2158220 = (132183, 2158220) := by decide +kernel
private theorem w16ProjectionD8Device60_right : pluckerUGFast 59 17 17 7 76 2 = (132183, 2158220) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device60_right root_w16ProjectionD8Device60_right cm_w16ProjectionD8Device60_right rl_w16ProjectionD8Device60_right
  rw [show 17 + 76 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device60_right_0]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device60_right_1]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device60_right_2]
  exact w16ProjectionD8Device60_right_3
private def cML_w16ProjectionD8Device60_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_w16ProjectionD8Device60_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81]
private theorem cMF_w16ProjectionD8Device60_left : cFastB 17 17 7 76 17 17 = 88 := by decide +kernel
private theorem root_w16ProjectionD8Device60_left : Nat.sqrt 88 = 9 := by decide +kernel
private theorem cm_w16ProjectionD8Device60_left : buildCMid 17 17 7 76 (nmin (59 + 1) 17) 0 = cML_w16ProjectionD8Device60_left := by decide +kernel
private theorem rl_w16ProjectionD8Device60_left : buildRInf 0 88 200 1 = rIL_w16ProjectionD8Device60_left := by decide +kernel
private theorem w16ProjectionD8Device60_left_0 : pluckerChunk 59 17 17 7 76 0 9 cML_w16ProjectionD8Device60_left rIL_w16ProjectionD8Device60_left 88 26 67 0 0 = (64254, 233737) := by decide +kernel
private theorem w16ProjectionD8Device60_left_1 : pluckerChunk 59 17 17 7 76 0 9 cML_w16ProjectionD8Device60_left rIL_w16ProjectionD8Device60_left 88 26 41 64254 233737 = (136274, 1545372) := by decide +kernel
private theorem w16ProjectionD8Device60_left_2 : pluckerChunk 59 17 17 7 76 0 9 cML_w16ProjectionD8Device60_left rIL_w16ProjectionD8Device60_left 88 26 15 136274 1545372 = (152234, 2177049) := by decide +kernel
private theorem w16ProjectionD8Device60_left_3 : pluckerChunk 59 17 17 7 76 0 9 cML_w16ProjectionD8Device60_left rIL_w16ProjectionD8Device60_left 88 15 0 152234 2177049 = (152234, 2177049) := by decide +kernel
private theorem w16ProjectionD8Device60_left : pluckerUGFast 59 17 17 7 76 0 = (152234, 2177049) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device60_left root_w16ProjectionD8Device60_left cm_w16ProjectionD8Device60_left rl_w16ProjectionD8Device60_left
  rw [show 17 + 76 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device60_left_0]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device60_left_1]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device60_left_2]
  exact w16ProjectionD8Device60_left_3
theorem w16ProjectionD8Device60_ok : proved 2601 2750 w16ProjectionD8Device60 := by
  change skewCheck 2601 2750 229 0 ⟨43,59,17,17,7,2,68⟩ = true
  exact skewCheck_of_vals w16ProjectionD8Device60_count w16ProjectionD8Device60_rank w16ProjectionD8Device60_left w16ProjectionD8Device60_right (by decide +kernel)

def w16ProjectionD8Device61 : Device := ⟨⟨41,56,17,17,7,2,72⟩, 229, 0⟩
private theorem w16ProjectionD8Device61_count : triStatsFast 56 17 17 7 = (4268, 136972, 45800) := by decide +kernel
private theorem w16ProjectionD8Device61_rank_0 : triRankChunk 41 17 17 7 57 0 0 = 51847 := by decide +kernel
private theorem w16ProjectionD8Device61_rank : triRankFastB 41 56 17 17 7 = 51847 := by
  apply triRankFastB_of_chunk
  exact w16ProjectionD8Device61_rank_0
private def cML_w16ProjectionD8Device61_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_w16ProjectionD8Device61_right : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81]
private theorem cMF_w16ProjectionD8Device61_right : cFastB 17 17 7 73 17 17 = 88 := by decide +kernel
private theorem root_w16ProjectionD8Device61_right : Nat.sqrt 88 = 9 := by decide +kernel
private theorem cm_w16ProjectionD8Device61_right : buildCMid 17 17 7 73 (nmin (56 + 1) 17) 0 = cML_w16ProjectionD8Device61_right := by decide +kernel
private theorem rl_w16ProjectionD8Device61_right : buildRInf 2 88 200 1 = rIL_w16ProjectionD8Device61_right := by decide +kernel
private theorem w16ProjectionD8Device61_right_0 : pluckerChunk 56 17 17 7 73 2 9 cML_w16ProjectionD8Device61_right rIL_w16ProjectionD8Device61_right 88 26 64 0 0 = (56939, 348230) := by decide +kernel
private theorem w16ProjectionD8Device61_right_1 : pluckerChunk 56 17 17 7 73 2 9 cML_w16ProjectionD8Device61_right rIL_w16ProjectionD8Device61_right 88 26 38 56939 348230 = (112028, 1566035) := by decide +kernel
private theorem w16ProjectionD8Device61_right_2 : pluckerChunk 56 17 17 7 73 2 9 cML_w16ProjectionD8Device61_right rIL_w16ProjectionD8Device61_right 88 26 12 112028 1566035 = (118050, 1818643) := by decide +kernel
private theorem w16ProjectionD8Device61_right_3 : pluckerChunk 56 17 17 7 73 2 9 cML_w16ProjectionD8Device61_right rIL_w16ProjectionD8Device61_right 88 12 0 118050 1818643 = (118050, 1818643) := by decide +kernel
private theorem w16ProjectionD8Device61_right : pluckerUGFast 56 17 17 7 73 2 = (118050, 1818643) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device61_right root_w16ProjectionD8Device61_right cm_w16ProjectionD8Device61_right rl_w16ProjectionD8Device61_right
  rw [show 17 + 73 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device61_right_0]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device61_right_1]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device61_right_2]
  exact w16ProjectionD8Device61_right_3
private def cML_w16ProjectionD8Device61_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_w16ProjectionD8Device61_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81]
private theorem cMF_w16ProjectionD8Device61_left : cFastB 17 17 7 73 17 17 = 88 := by decide +kernel
private theorem root_w16ProjectionD8Device61_left : Nat.sqrt 88 = 9 := by decide +kernel
private theorem cm_w16ProjectionD8Device61_left : buildCMid 17 17 7 73 (nmin (56 + 1) 17) 0 = cML_w16ProjectionD8Device61_left := by decide +kernel
private theorem rl_w16ProjectionD8Device61_left : buildRInf 0 88 200 1 = rIL_w16ProjectionD8Device61_left := by decide +kernel
private theorem w16ProjectionD8Device61_left_0 : pluckerChunk 56 17 17 7 73 0 9 cML_w16ProjectionD8Device61_left rIL_w16ProjectionD8Device61_left 88 26 64 0 0 = (60306, 219151) := by decide +kernel
private theorem w16ProjectionD8Device61_left_1 : pluckerChunk 56 17 17 7 73 0 9 cML_w16ProjectionD8Device61_left rIL_w16ProjectionD8Device61_left 88 26 38 60306 219151 = (125462, 1393350) := by decide +kernel
private theorem w16ProjectionD8Device61_left_2 : pluckerChunk 56 17 17 7 73 0 9 cML_w16ProjectionD8Device61_left rIL_w16ProjectionD8Device61_left 88 26 12 125462 1393350 = (136925, 1836410) := by decide +kernel
private theorem w16ProjectionD8Device61_left_3 : pluckerChunk 56 17 17 7 73 0 9 cML_w16ProjectionD8Device61_left rIL_w16ProjectionD8Device61_left 88 12 0 136925 1836410 = (136925, 1836410) := by decide +kernel
private theorem w16ProjectionD8Device61_left : pluckerUGFast 56 17 17 7 73 0 = (136925, 1836410) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device61_left root_w16ProjectionD8Device61_left cm_w16ProjectionD8Device61_left rl_w16ProjectionD8Device61_left
  rw [show 17 + 73 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device61_left_0]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device61_left_1]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device61_left_2]
  exact w16ProjectionD8Device61_left_3
theorem w16ProjectionD8Device61_ok : proved 2601 2750 w16ProjectionD8Device61 := by
  change skewCheck 2601 2750 229 0 ⟨41,56,17,17,7,2,72⟩ = true
  exact skewCheck_of_vals w16ProjectionD8Device61_count w16ProjectionD8Device61_rank w16ProjectionD8Device61_left w16ProjectionD8Device61_right (by decide +kernel)

def w16ProjectionD8Device62 : Device := ⟨⟨41,56,17,17,7,1,54⟩, 229, 0⟩
private theorem w16ProjectionD8Device62_count : triStatsFast 56 17 17 7 = (4268, 136972, 45800) := by decide +kernel
private theorem w16ProjectionD8Device62_rank_0 : triRankChunk 41 17 17 7 57 0 0 = 51847 := by decide +kernel
private theorem w16ProjectionD8Device62_rank : triRankFastB 41 56 17 17 7 = 51847 := by
  apply triRankFastB_of_chunk
  exact w16ProjectionD8Device62_rank_0
private def cML_w16ProjectionD8Device62_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_w16ProjectionD8Device62_right : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87]
private theorem cMF_w16ProjectionD8Device62_right : cFastB 17 17 7 73 17 17 = 88 := by decide +kernel
private theorem root_w16ProjectionD8Device62_right : Nat.sqrt 88 = 9 := by decide +kernel
private theorem cm_w16ProjectionD8Device62_right : buildCMid 17 17 7 73 (nmin (56 + 1) 17) 0 = cML_w16ProjectionD8Device62_right := by decide +kernel
private theorem rl_w16ProjectionD8Device62_right : buildRInf 1 88 200 1 = rIL_w16ProjectionD8Device62_right := by decide +kernel
private theorem w16ProjectionD8Device62_right_0 : pluckerChunk 56 17 17 7 73 1 9 cML_w16ProjectionD8Device62_right rIL_w16ProjectionD8Device62_right 88 26 64 0 0 = (58596, 286682) := by decide +kernel
private theorem w16ProjectionD8Device62_right_1 : pluckerChunk 56 17 17 7 73 1 9 cML_w16ProjectionD8Device62_right rIL_w16ProjectionD8Device62_right 88 26 38 58596 286682 = (118256, 1494686) := by decide +kernel
private theorem w16ProjectionD8Device62_right_2 : pluckerChunk 56 17 17 7 73 1 9 cML_w16ProjectionD8Device62_right rIL_w16ProjectionD8Device62_right 88 26 12 118256 1494686 = (126536, 1829400) := by decide +kernel
private theorem w16ProjectionD8Device62_right_3 : pluckerChunk 56 17 17 7 73 1 9 cML_w16ProjectionD8Device62_right rIL_w16ProjectionD8Device62_right 88 12 0 126536 1829400 = (126536, 1829400) := by decide +kernel
private theorem w16ProjectionD8Device62_right : pluckerUGFast 56 17 17 7 73 1 = (126536, 1829400) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device62_right root_w16ProjectionD8Device62_right cm_w16ProjectionD8Device62_right rl_w16ProjectionD8Device62_right
  rw [show 17 + 73 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device62_right_0]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device62_right_1]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device62_right_2]
  exact w16ProjectionD8Device62_right_3
private def cML_w16ProjectionD8Device62_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_w16ProjectionD8Device62_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81]
private theorem cMF_w16ProjectionD8Device62_left : cFastB 17 17 7 73 17 17 = 88 := by decide +kernel
private theorem root_w16ProjectionD8Device62_left : Nat.sqrt 88 = 9 := by decide +kernel
private theorem cm_w16ProjectionD8Device62_left : buildCMid 17 17 7 73 (nmin (56 + 1) 17) 0 = cML_w16ProjectionD8Device62_left := by decide +kernel
private theorem rl_w16ProjectionD8Device62_left : buildRInf 0 88 200 1 = rIL_w16ProjectionD8Device62_left := by decide +kernel
private theorem w16ProjectionD8Device62_left_0 : pluckerChunk 56 17 17 7 73 0 9 cML_w16ProjectionD8Device62_left rIL_w16ProjectionD8Device62_left 88 26 64 0 0 = (60306, 219151) := by decide +kernel
private theorem w16ProjectionD8Device62_left_1 : pluckerChunk 56 17 17 7 73 0 9 cML_w16ProjectionD8Device62_left rIL_w16ProjectionD8Device62_left 88 26 38 60306 219151 = (125462, 1393350) := by decide +kernel
private theorem w16ProjectionD8Device62_left_2 : pluckerChunk 56 17 17 7 73 0 9 cML_w16ProjectionD8Device62_left rIL_w16ProjectionD8Device62_left 88 26 12 125462 1393350 = (136925, 1836410) := by decide +kernel
private theorem w16ProjectionD8Device62_left_3 : pluckerChunk 56 17 17 7 73 0 9 cML_w16ProjectionD8Device62_left rIL_w16ProjectionD8Device62_left 88 12 0 136925 1836410 = (136925, 1836410) := by decide +kernel
private theorem w16ProjectionD8Device62_left : pluckerUGFast 56 17 17 7 73 0 = (136925, 1836410) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device62_left root_w16ProjectionD8Device62_left cm_w16ProjectionD8Device62_left rl_w16ProjectionD8Device62_left
  rw [show 17 + 73 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device62_left_0]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device62_left_1]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device62_left_2]
  exact w16ProjectionD8Device62_left_3
theorem w16ProjectionD8Device62_ok : proved 2601 2750 w16ProjectionD8Device62 := by
  change skewCheck 2601 2750 229 0 ⟨41,56,17,17,7,1,54⟩ = true
  exact skewCheck_of_vals w16ProjectionD8Device62_count w16ProjectionD8Device62_rank w16ProjectionD8Device62_left w16ProjectionD8Device62_right (by decide +kernel)

def w16ProjectionD8Device63 : Device := ⟨⟨38,52,15,15,6,1,75⟩, 229, 0⟩
private theorem w16ProjectionD8Device63_count : triStatsFast 52 15 15 6 = (3185, 94325, 30037) := by decide +kernel
private theorem w16ProjectionD8Device63_rank_0 : triRankChunk 38 15 15 6 53 0 0 = 36134 := by decide +kernel
private theorem w16ProjectionD8Device63_rank : triRankFastB 38 52 15 15 6 = 36134 := by
  apply triRankFastB_of_chunk
  exact w16ProjectionD8Device63_rank_0
private def cML_w16ProjectionD8Device63_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 55, 60, 64, 67, 69]
private def rIL_w16ProjectionD8Device63_right : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69]
private theorem cMF_w16ProjectionD8Device63_right : cFastB 15 15 6 67 15 15 = 70 := by decide +kernel
private theorem root_w16ProjectionD8Device63_right : Nat.sqrt 70 = 8 := by decide +kernel
private theorem cm_w16ProjectionD8Device63_right : buildCMid 15 15 6 67 (nmin (52 + 1) 15) 0 = cML_w16ProjectionD8Device63_right := by decide +kernel
private theorem rl_w16ProjectionD8Device63_right : buildRInf 1 70 200 1 = rIL_w16ProjectionD8Device63_right := by decide +kernel
private theorem w16ProjectionD8Device63_right_0 : pluckerChunk 52 15 15 6 67 1 8 cML_w16ProjectionD8Device63_right rIL_w16ProjectionD8Device63_right 70 26 56 0 0 = (46278, 253471) := by decide +kernel
private theorem w16ProjectionD8Device63_right_1 : pluckerChunk 52 15 15 6 67 1 8 cML_w16ProjectionD8Device63_right rIL_w16ProjectionD8Device63_right 70 26 30 46278 253471 = (84133, 1085146) := by decide +kernel
private theorem w16ProjectionD8Device63_right_2 : pluckerChunk 52 15 15 6 67 1 8 cML_w16ProjectionD8Device63_right rIL_w16ProjectionD8Device63_right 70 26 4 84133 1085146 = (86716, 1191345) := by decide +kernel
private theorem w16ProjectionD8Device63_right_3 : pluckerChunk 52 15 15 6 67 1 8 cML_w16ProjectionD8Device63_right rIL_w16ProjectionD8Device63_right 70 4 0 86716 1191345 = (86716, 1191345) := by decide +kernel
private theorem w16ProjectionD8Device63_right : pluckerUGFast 52 15 15 6 67 1 = (86716, 1191345) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device63_right root_w16ProjectionD8Device63_right cm_w16ProjectionD8Device63_right rl_w16ProjectionD8Device63_right
  rw [show 15 + 67 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device63_right_0]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device63_right_1]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device63_right_2]
  exact w16ProjectionD8Device63_right_3
private def cML_w16ProjectionD8Device63_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 55, 60, 64, 67, 69]
private def rIL_w16ProjectionD8Device63_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64]
private theorem cMF_w16ProjectionD8Device63_left : cFastB 15 15 6 67 15 15 = 70 := by decide +kernel
private theorem root_w16ProjectionD8Device63_left : Nat.sqrt 70 = 8 := by decide +kernel
private theorem cm_w16ProjectionD8Device63_left : buildCMid 15 15 6 67 (nmin (52 + 1) 15) 0 = cML_w16ProjectionD8Device63_left := by decide +kernel
private theorem rl_w16ProjectionD8Device63_left : buildRInf 0 70 200 1 = rIL_w16ProjectionD8Device63_left := by decide +kernel
private theorem w16ProjectionD8Device63_left_0 : pluckerChunk 52 15 15 6 67 0 8 cML_w16ProjectionD8Device63_left rIL_w16ProjectionD8Device63_left 70 26 56 0 0 = (47930, 196465) := by decide +kernel
private theorem w16ProjectionD8Device63_left_1 : pluckerChunk 52 15 15 6 67 0 8 cML_w16ProjectionD8Device63_left rIL_w16ProjectionD8Device63_left 70 26 30 47930 196465 = (90117, 1032963) := by decide +kernel
private theorem w16ProjectionD8Device63_left_2 : pluckerChunk 52 15 15 6 67 0 8 cML_w16ProjectionD8Device63_left rIL_w16ProjectionD8Device63_left 70 26 4 90117 1032963 = (94281, 1196578) := by decide +kernel
private theorem w16ProjectionD8Device63_left_3 : pluckerChunk 52 15 15 6 67 0 8 cML_w16ProjectionD8Device63_left rIL_w16ProjectionD8Device63_left 70 4 0 94281 1196578 = (94281, 1196578) := by decide +kernel
private theorem w16ProjectionD8Device63_left : pluckerUGFast 52 15 15 6 67 0 = (94281, 1196578) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device63_left root_w16ProjectionD8Device63_left cm_w16ProjectionD8Device63_left rl_w16ProjectionD8Device63_left
  rw [show 15 + 67 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device63_left_0]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device63_left_1]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device63_left_2]
  exact w16ProjectionD8Device63_left_3
theorem w16ProjectionD8Device63_ok : proved 2601 2750 w16ProjectionD8Device63 := by
  change skewCheck 2601 2750 229 0 ⟨38,52,15,15,6,1,75⟩ = true
  exact skewCheck_of_vals w16ProjectionD8Device63_count w16ProjectionD8Device63_rank w16ProjectionD8Device63_left w16ProjectionD8Device63_right (by decide +kernel)


end Koala7039.Projection

end BundlePiece8

section BundlePiece9

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

def w16ProjectionD8Device64 : Device := ⟨⟨38,52,15,15,6,0,51⟩, 229, 0⟩
private theorem w16ProjectionD8Device64_count : triStatsFast 52 15 15 6 = (3185, 94325, 30037) := by decide +kernel
private theorem w16ProjectionD8Device64_rank_0 : triRankChunk 38 15 15 6 53 0 0 = 36134 := by decide +kernel
private theorem w16ProjectionD8Device64_rank : triRankFastB 38 52 15 15 6 = 36134 := by
  apply triRankFastB_of_chunk
  exact w16ProjectionD8Device64_rank_0
private def cML_w16ProjectionD8Device64_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 55, 60, 64, 67, 69]
private def rIL_w16ProjectionD8Device64_right : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64]
private theorem cMF_w16ProjectionD8Device64_right : cFastB 15 15 6 67 15 15 = 70 := by decide +kernel
private theorem root_w16ProjectionD8Device64_right : Nat.sqrt 70 = 8 := by decide +kernel
private theorem cm_w16ProjectionD8Device64_right : buildCMid 15 15 6 67 (nmin (52 + 1) 15) 0 = cML_w16ProjectionD8Device64_right := by decide +kernel
private theorem rl_w16ProjectionD8Device64_right : buildRInf 0 70 200 1 = rIL_w16ProjectionD8Device64_right := by decide +kernel
private theorem w16ProjectionD8Device64_right_0 : pluckerChunk 52 15 15 6 67 0 8 cML_w16ProjectionD8Device64_right rIL_w16ProjectionD8Device64_right 70 26 56 0 0 = (47930, 196465) := by decide +kernel
private theorem w16ProjectionD8Device64_right_1 : pluckerChunk 52 15 15 6 67 0 8 cML_w16ProjectionD8Device64_right rIL_w16ProjectionD8Device64_right 70 26 30 47930 196465 = (90117, 1032963) := by decide +kernel
private theorem w16ProjectionD8Device64_right_2 : pluckerChunk 52 15 15 6 67 0 8 cML_w16ProjectionD8Device64_right rIL_w16ProjectionD8Device64_right 70 26 4 90117 1032963 = (94281, 1196578) := by decide +kernel
private theorem w16ProjectionD8Device64_right_3 : pluckerChunk 52 15 15 6 67 0 8 cML_w16ProjectionD8Device64_right rIL_w16ProjectionD8Device64_right 70 4 0 94281 1196578 = (94281, 1196578) := by decide +kernel
private theorem w16ProjectionD8Device64_right : pluckerUGFast 52 15 15 6 67 0 = (94281, 1196578) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device64_right root_w16ProjectionD8Device64_right cm_w16ProjectionD8Device64_right rl_w16ProjectionD8Device64_right
  rw [show 15 + 67 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device64_right_0]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device64_right_1]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device64_right_2]
  exact w16ProjectionD8Device64_right_3
private def cML_w16ProjectionD8Device64_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 55, 60, 64, 67, 69]
private def rIL_w16ProjectionD8Device64_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64]
private theorem cMF_w16ProjectionD8Device64_left : cFastB 15 15 6 67 15 15 = 70 := by decide +kernel
private theorem root_w16ProjectionD8Device64_left : Nat.sqrt 70 = 8 := by decide +kernel
private theorem cm_w16ProjectionD8Device64_left : buildCMid 15 15 6 67 (nmin (52 + 1) 15) 0 = cML_w16ProjectionD8Device64_left := by decide +kernel
private theorem rl_w16ProjectionD8Device64_left : buildRInf 0 70 200 1 = rIL_w16ProjectionD8Device64_left := by decide +kernel
private theorem w16ProjectionD8Device64_left_0 : pluckerChunk 52 15 15 6 67 0 8 cML_w16ProjectionD8Device64_left rIL_w16ProjectionD8Device64_left 70 26 56 0 0 = (47930, 196465) := by decide +kernel
private theorem w16ProjectionD8Device64_left_1 : pluckerChunk 52 15 15 6 67 0 8 cML_w16ProjectionD8Device64_left rIL_w16ProjectionD8Device64_left 70 26 30 47930 196465 = (90117, 1032963) := by decide +kernel
private theorem w16ProjectionD8Device64_left_2 : pluckerChunk 52 15 15 6 67 0 8 cML_w16ProjectionD8Device64_left rIL_w16ProjectionD8Device64_left 70 26 4 90117 1032963 = (94281, 1196578) := by decide +kernel
private theorem w16ProjectionD8Device64_left_3 : pluckerChunk 52 15 15 6 67 0 8 cML_w16ProjectionD8Device64_left rIL_w16ProjectionD8Device64_left 70 4 0 94281 1196578 = (94281, 1196578) := by decide +kernel
private theorem w16ProjectionD8Device64_left : pluckerUGFast 52 15 15 6 67 0 = (94281, 1196578) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device64_left root_w16ProjectionD8Device64_left cm_w16ProjectionD8Device64_left rl_w16ProjectionD8Device64_left
  rw [show 15 + 67 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device64_left_0]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device64_left_1]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device64_left_2]
  exact w16ProjectionD8Device64_left_3
theorem w16ProjectionD8Device64_ok : proved 2601 2750 w16ProjectionD8Device64 := by
  change skewCheck 2601 2750 229 0 ⟨38,52,15,15,6,0,51⟩ = true
  exact skewCheck_of_vals w16ProjectionD8Device64_count w16ProjectionD8Device64_rank w16ProjectionD8Device64_left w16ProjectionD8Device64_right (by decide +kernel)

def w16ProjectionD8Device65 : Device := ⟨⟨36,49,14,14,5,1,134⟩, 229, 0⟩
private theorem w16ProjectionD8Device65_count : triStatsFast 49 14 14 5 = (2580, 71905, 22335) := by decide +kernel
private theorem w16ProjectionD8Device65_rank_0 : triRankChunk 36 14 14 5 50 0 0 = 28020 := by decide +kernel
private theorem w16ProjectionD8Device65_rank : triRankFastB 36 49 14 14 5 = 28020 := by
  apply triRankFastB_of_chunk
  exact w16ProjectionD8Device65_rank_0
private def cML_w16ProjectionD8Device65_right : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 50, 54, 57, 59]
private def rIL_w16ProjectionD8Device65_right : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53]
private theorem cMF_w16ProjectionD8Device65_right : cFastB 14 14 5 63 14 14 = 60 := by decide +kernel
private theorem root_w16ProjectionD8Device65_right : Nat.sqrt 60 = 7 := by decide +kernel
private theorem cm_w16ProjectionD8Device65_right : buildCMid 14 14 5 63 (nmin (49 + 1) 14) 0 = cML_w16ProjectionD8Device65_right := by decide +kernel
private theorem rl_w16ProjectionD8Device65_right : buildRInf 1 60 200 1 = rIL_w16ProjectionD8Device65_right := by decide +kernel
private theorem w16ProjectionD8Device65_right_0 : pluckerChunk 49 14 14 5 63 1 7 cML_w16ProjectionD8Device65_right rIL_w16ProjectionD8Device65_right 60 26 51 0 0 = (38402, 225891) := by decide +kernel
private theorem w16ProjectionD8Device65_right_1 : pluckerChunk 49 14 14 5 63 1 7 cML_w16ProjectionD8Device65_right rIL_w16ProjectionD8Device65_right 60 26 25 38402 225891 = (64963, 828344) := by decide +kernel
private theorem w16ProjectionD8Device65_right_2 : pluckerChunk 49 14 14 5 63 1 7 cML_w16ProjectionD8Device65_right rIL_w16ProjectionD8Device65_right 60 25 0 64963 828344 = (65757, 861247) := by decide +kernel
private theorem w16ProjectionD8Device65_right : pluckerUGFast 49 14 14 5 63 1 = (65757, 861247) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device65_right root_w16ProjectionD8Device65_right cm_w16ProjectionD8Device65_right rl_w16ProjectionD8Device65_right
  rw [show 14 + 63 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device65_right_0]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device65_right_1]
  exact w16ProjectionD8Device65_right_2
private def cML_w16ProjectionD8Device65_left : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 50, 54, 57, 59]
private def rIL_w16ProjectionD8Device65_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56]
private theorem cMF_w16ProjectionD8Device65_left : cFastB 14 14 5 63 14 14 = 60 := by decide +kernel
private theorem root_w16ProjectionD8Device65_left : Nat.sqrt 60 = 7 := by decide +kernel
private theorem cm_w16ProjectionD8Device65_left : buildCMid 14 14 5 63 (nmin (49 + 1) 14) 0 = cML_w16ProjectionD8Device65_left := by decide +kernel
private theorem rl_w16ProjectionD8Device65_left : buildRInf 0 60 200 1 = rIL_w16ProjectionD8Device65_left := by decide +kernel
private theorem w16ProjectionD8Device65_left_0 : pluckerChunk 49 14 14 5 63 0 7 cML_w16ProjectionD8Device65_left rIL_w16ProjectionD8Device65_left 60 26 51 0 0 = (39963, 177812) := by decide +kernel
private theorem w16ProjectionD8Device65_left_1 : pluckerChunk 49 14 14 5 63 0 7 cML_w16ProjectionD8Device65_left rIL_w16ProjectionD8Device65_left 60 26 25 39963 177812 = (70178, 802479) := by decide +kernel
private theorem w16ProjectionD8Device65_left_2 : pluckerChunk 49 14 14 5 63 0 7 cML_w16ProjectionD8Device65_left rIL_w16ProjectionD8Device65_left 60 25 0 70178 802479 = (71782, 865907) := by decide +kernel
private theorem w16ProjectionD8Device65_left : pluckerUGFast 49 14 14 5 63 0 = (71782, 865907) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device65_left root_w16ProjectionD8Device65_left cm_w16ProjectionD8Device65_left rl_w16ProjectionD8Device65_left
  rw [show 14 + 63 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device65_left_0]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device65_left_1]
  exact w16ProjectionD8Device65_left_2
theorem w16ProjectionD8Device65_ok : proved 2601 2750 w16ProjectionD8Device65 := by
  change skewCheck 2601 2750 229 0 ⟨36,49,14,14,5,1,134⟩ = true
  exact skewCheck_of_vals w16ProjectionD8Device65_count w16ProjectionD8Device65_rank w16ProjectionD8Device65_left w16ProjectionD8Device65_right (by decide +kernel)

def w16ProjectionD8Device66 : Device := ⟨⟨36,49,14,14,5,0,69⟩, 229, 0⟩
private theorem w16ProjectionD8Device66_count : triStatsFast 49 14 14 5 = (2580, 71905, 22335) := by decide +kernel
private theorem w16ProjectionD8Device66_rank_0 : triRankChunk 36 14 14 5 50 0 0 = 28020 := by decide +kernel
private theorem w16ProjectionD8Device66_rank : triRankFastB 36 49 14 14 5 = 28020 := by
  apply triRankFastB_of_chunk
  exact w16ProjectionD8Device66_rank_0
private def cML_w16ProjectionD8Device66_right : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 50, 54, 57, 59]
private def rIL_w16ProjectionD8Device66_right : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56]
private theorem cMF_w16ProjectionD8Device66_right : cFastB 14 14 5 63 14 14 = 60 := by decide +kernel
private theorem root_w16ProjectionD8Device66_right : Nat.sqrt 60 = 7 := by decide +kernel
private theorem cm_w16ProjectionD8Device66_right : buildCMid 14 14 5 63 (nmin (49 + 1) 14) 0 = cML_w16ProjectionD8Device66_right := by decide +kernel
private theorem rl_w16ProjectionD8Device66_right : buildRInf 0 60 200 1 = rIL_w16ProjectionD8Device66_right := by decide +kernel
private theorem w16ProjectionD8Device66_right_0 : pluckerChunk 49 14 14 5 63 0 7 cML_w16ProjectionD8Device66_right rIL_w16ProjectionD8Device66_right 60 26 51 0 0 = (39963, 177812) := by decide +kernel
private theorem w16ProjectionD8Device66_right_1 : pluckerChunk 49 14 14 5 63 0 7 cML_w16ProjectionD8Device66_right rIL_w16ProjectionD8Device66_right 60 26 25 39963 177812 = (70178, 802479) := by decide +kernel
private theorem w16ProjectionD8Device66_right_2 : pluckerChunk 49 14 14 5 63 0 7 cML_w16ProjectionD8Device66_right rIL_w16ProjectionD8Device66_right 60 25 0 70178 802479 = (71782, 865907) := by decide +kernel
private theorem w16ProjectionD8Device66_right : pluckerUGFast 49 14 14 5 63 0 = (71782, 865907) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device66_right root_w16ProjectionD8Device66_right cm_w16ProjectionD8Device66_right rl_w16ProjectionD8Device66_right
  rw [show 14 + 63 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device66_right_0]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device66_right_1]
  exact w16ProjectionD8Device66_right_2
private def cML_w16ProjectionD8Device66_left : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 50, 54, 57, 59]
private def rIL_w16ProjectionD8Device66_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56]
private theorem cMF_w16ProjectionD8Device66_left : cFastB 14 14 5 63 14 14 = 60 := by decide +kernel
private theorem root_w16ProjectionD8Device66_left : Nat.sqrt 60 = 7 := by decide +kernel
private theorem cm_w16ProjectionD8Device66_left : buildCMid 14 14 5 63 (nmin (49 + 1) 14) 0 = cML_w16ProjectionD8Device66_left := by decide +kernel
private theorem rl_w16ProjectionD8Device66_left : buildRInf 0 60 200 1 = rIL_w16ProjectionD8Device66_left := by decide +kernel
private theorem w16ProjectionD8Device66_left_0 : pluckerChunk 49 14 14 5 63 0 7 cML_w16ProjectionD8Device66_left rIL_w16ProjectionD8Device66_left 60 26 51 0 0 = (39963, 177812) := by decide +kernel
private theorem w16ProjectionD8Device66_left_1 : pluckerChunk 49 14 14 5 63 0 7 cML_w16ProjectionD8Device66_left rIL_w16ProjectionD8Device66_left 60 26 25 39963 177812 = (70178, 802479) := by decide +kernel
private theorem w16ProjectionD8Device66_left_2 : pluckerChunk 49 14 14 5 63 0 7 cML_w16ProjectionD8Device66_left rIL_w16ProjectionD8Device66_left 60 25 0 70178 802479 = (71782, 865907) := by decide +kernel
private theorem w16ProjectionD8Device66_left : pluckerUGFast 49 14 14 5 63 0 = (71782, 865907) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device66_left root_w16ProjectionD8Device66_left cm_w16ProjectionD8Device66_left rl_w16ProjectionD8Device66_left
  rw [show 14 + 63 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device66_left_0]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device66_left_1]
  exact w16ProjectionD8Device66_left_2
theorem w16ProjectionD8Device66_ok : proved 2601 2750 w16ProjectionD8Device66 := by
  change skewCheck 2601 2750 229 0 ⟨36,49,14,14,5,0,69⟩ = true
  exact skewCheck_of_vals w16ProjectionD8Device66_count w16ProjectionD8Device66_rank w16ProjectionD8Device66_left w16ProjectionD8Device66_right (by decide +kernel)

def w16ProjectionD8Device67 : Device := ⟨⟨32,44,12,12,4,0,253⟩, 229, 0⟩
private theorem w16ProjectionD8Device67_count : triStatsFast 44 12 12 4 = (1755, 43680, 12870) := by decide +kernel
private theorem w16ProjectionD8Device67_rank_0 : triRankChunk 32 12 12 4 45 0 0 = 16900 := by decide +kernel
private theorem w16ProjectionD8Device67_rank : triRankFastB 32 44 12 12 4 = 16900 := by
  apply triRankFastB_of_chunk
  exact w16ProjectionD8Device67_rank_0
private def cML_w16ProjectionD8Device67_right : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 35, 39, 42, 44]
private def rIL_w16ProjectionD8Device67_right : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42]
private theorem cMF_w16ProjectionD8Device67_right : cFastB 12 12 4 56 12 12 = 45 := by decide +kernel
private theorem root_w16ProjectionD8Device67_right : Nat.sqrt 45 = 6 := by decide +kernel
private theorem cm_w16ProjectionD8Device67_right : buildCMid 12 12 4 56 (nmin (44 + 1) 12) 0 = cML_w16ProjectionD8Device67_right := by decide +kernel
private theorem rl_w16ProjectionD8Device67_right : buildRInf 0 45 200 1 = rIL_w16ProjectionD8Device67_right := by decide +kernel
private theorem w16ProjectionD8Device67_right_0 : pluckerChunk 44 12 12 4 56 0 6 cML_w16ProjectionD8Device67_right rIL_w16ProjectionD8Device67_right 45 26 42 0 0 = (28153, 144652) := by decide +kernel
private theorem w16ProjectionD8Device67_right_1 : pluckerChunk 44 12 12 4 56 0 6 cML_w16ProjectionD8Device67_right rIL_w16ProjectionD8Device67_right 45 26 16 28153 144652 = (43480, 478158) := by decide +kernel
private theorem w16ProjectionD8Device67_right_2 : pluckerChunk 44 12 12 4 56 0 6 cML_w16ProjectionD8Device67_right rIL_w16ProjectionD8Device67_right 45 16 0 43480 478158 = (43569, 481753) := by decide +kernel
private theorem w16ProjectionD8Device67_right : pluckerUGFast 44 12 12 4 56 0 = (43569, 481753) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device67_right root_w16ProjectionD8Device67_right cm_w16ProjectionD8Device67_right rl_w16ProjectionD8Device67_right
  rw [show 12 + 56 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device67_right_0]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device67_right_1]
  exact w16ProjectionD8Device67_right_2
private def cML_w16ProjectionD8Device67_left : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 35, 39, 42, 44]
private def rIL_w16ProjectionD8Device67_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42]
private theorem cMF_w16ProjectionD8Device67_left : cFastB 12 12 4 56 12 12 = 45 := by decide +kernel
private theorem root_w16ProjectionD8Device67_left : Nat.sqrt 45 = 6 := by decide +kernel
private theorem cm_w16ProjectionD8Device67_left : buildCMid 12 12 4 56 (nmin (44 + 1) 12) 0 = cML_w16ProjectionD8Device67_left := by decide +kernel
private theorem rl_w16ProjectionD8Device67_left : buildRInf 0 45 200 1 = rIL_w16ProjectionD8Device67_left := by decide +kernel
private theorem w16ProjectionD8Device67_left_0 : pluckerChunk 44 12 12 4 56 0 6 cML_w16ProjectionD8Device67_left rIL_w16ProjectionD8Device67_left 45 26 42 0 0 = (28153, 144652) := by decide +kernel
private theorem w16ProjectionD8Device67_left_1 : pluckerChunk 44 12 12 4 56 0 6 cML_w16ProjectionD8Device67_left rIL_w16ProjectionD8Device67_left 45 26 16 28153 144652 = (43480, 478158) := by decide +kernel
private theorem w16ProjectionD8Device67_left_2 : pluckerChunk 44 12 12 4 56 0 6 cML_w16ProjectionD8Device67_left rIL_w16ProjectionD8Device67_left 45 16 0 43480 478158 = (43569, 481753) := by decide +kernel
private theorem w16ProjectionD8Device67_left : pluckerUGFast 44 12 12 4 56 0 = (43569, 481753) := by
  apply pluckerUGFast_of_chunk cMF_w16ProjectionD8Device67_left root_w16ProjectionD8Device67_left cm_w16ProjectionD8Device67_left rl_w16ProjectionD8Device67_left
  rw [show 12 + 56 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device67_left_0]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, w16ProjectionD8Device67_left_1]
  exact w16ProjectionD8Device67_left_2
theorem w16ProjectionD8Device67_ok : proved 2601 2750 w16ProjectionD8Device67 := by
  change skewCheck 2601 2750 229 0 ⟨32,44,12,12,4,0,253⟩ = true
  exact skewCheck_of_vals w16ProjectionD8Device67_count w16ProjectionD8Device67_rank w16ProjectionD8Device67_left w16ProjectionD8Device67_right (by decide +kernel)


end Koala7039.Projection

end BundlePiece9
