import ProximityPrize.SubmissionLower.Device7039

section BundlePiece0

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

def w15ProjectionD11Device1 : Device := ⟨⟨135,185,54,54,19,36,416⟩, 8500000, 19⟩
private theorem w15ProjectionD11Device1_count : triStatsFast 185 54 54 19 = (114480, 12084060, 3865410) := by decide +kernel
private theorem w15ProjectionD11Device1_rank_0 : triRankChunk 135 54 54 19 70 116 0 = 350875 := by decide +kernel
private theorem w15ProjectionD11Device1_rank_1 : triRankChunk 135 54 54 19 70 46 350875 = 3110980 := by decide +kernel
private theorem w15ProjectionD11Device1_rank_2 : triRankChunk 135 54 54 19 46 0 3110980 = 4526590 := by decide +kernel
private theorem w15ProjectionD11Device1_rank : triRankFastB 135 185 54 54 19 = 4526590 := by
  apply triRankFastB_of_chunk
  rw [show 185 + 1 = 70 + 116 by decide, triRankChunk_add, Nat.zero_add, w15ProjectionD11Device1_rank_0]
  rw [show 116 = 70 + 46 by decide, triRankChunk_add, Nat.zero_add, w15ProjectionD11Device1_rank_1]
  exact w15ProjectionD11Device1_rank_2
private def cML_w15ProjectionD11Device1_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 390, 410, 430, 450, 470, 490, 510, 530, 549, 567, 584, 600, 615, 629, 642, 654, 665, 675, 684, 692, 699, 705, 710, 714, 717, 719]
private def rIL_w15ProjectionD11Device1_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675]
private theorem cMF_w15ProjectionD11Device1_right : cFastB 54 54 19 239 54 54 = 720 := by decide +kernel
private theorem root_w15ProjectionD11Device1_right : Nat.sqrt 720 = 26 := by decide +kernel
private theorem cm_w15ProjectionD11Device1_right : buildCMid 54 54 19 239 (nmin (185 + 1) 54) 0 = cML_w15ProjectionD11Device1_right := by decide +kernel
private theorem rl_w15ProjectionD11Device1_right : buildRInf 36 720 200 1 = rIL_w15ProjectionD11Device1_right := by decide +kernel
private theorem w15ProjectionD11Device1_right_0 : pluckerChunk 185 54 54 19 239 36 26 cML_w15ProjectionD11Device1_right rIL_w15ProjectionD11Device1_right 720 26 267 0 0 = (238378, 9257198) := by decide +kernel
private theorem w15ProjectionD11Device1_right_1 : pluckerChunk 185 54 54 19 239 36 26 cML_w15ProjectionD11Device1_right rIL_w15ProjectionD11Device1_right 720 26 241 238378 9257198 = (1579745, 65130617) := by decide +kernel
private theorem w15ProjectionD11Device1_right_2 : pluckerChunk 185 54 54 19 239 36 26 cML_w15ProjectionD11Device1_right rIL_w15ProjectionD11Device1_right 720 26 215 1579745 65130617 = (3531297, 171222290) := by decide +kernel
private theorem w15ProjectionD11Device1_right_3 : pluckerChunk 185 54 54 19 239 36 26 cML_w15ProjectionD11Device1_right rIL_w15ProjectionD11Device1_right 720 26 189 3531297 171222290 = (5003547, 289291280) := by decide +kernel
private theorem w15ProjectionD11Device1_right_4 : pluckerChunk 185 54 54 19 239 36 26 cML_w15ProjectionD11Device1_right rIL_w15ProjectionD11Device1_right 720 26 163 5003547 289291280 = (5989077, 393874070) := by decide +kernel
private theorem w15ProjectionD11Device1_right_5 : pluckerChunk 185 54 54 19 239 36 26 cML_w15ProjectionD11Device1_right rIL_w15ProjectionD11Device1_right 720 26 137 5989077 393874070 = (6488037, 459677772) := by decide +kernel
private theorem w15ProjectionD11Device1_right_6 : pluckerChunk 185 54 54 19 239 36 26 cML_w15ProjectionD11Device1_right rIL_w15ProjectionD11Device1_right 720 26 111 6488037 459677772 = (6574047, 473108364) := by decide +kernel
private theorem w15ProjectionD11Device1_right_7 : pluckerChunk 185 54 54 19 239 36 26 cML_w15ProjectionD11Device1_right rIL_w15ProjectionD11Device1_right 720 26 85 6574047 473108364 = (6574047, 473108364) := by decide +kernel
private theorem w15ProjectionD11Device1_right_8 : pluckerChunk 185 54 54 19 239 36 26 cML_w15ProjectionD11Device1_right rIL_w15ProjectionD11Device1_right 720 26 59 6574047 473108364 = (6574047, 473108364) := by decide +kernel
private theorem w15ProjectionD11Device1_right_9 : pluckerChunk 185 54 54 19 239 36 26 cML_w15ProjectionD11Device1_right rIL_w15ProjectionD11Device1_right 720 26 33 6574047 473108364 = (6574047, 473108364) := by decide +kernel
private theorem w15ProjectionD11Device1_right_10 : pluckerChunk 185 54 54 19 239 36 26 cML_w15ProjectionD11Device1_right rIL_w15ProjectionD11Device1_right 720 26 7 6574047 473108364 = (6574047, 473108364) := by decide +kernel
private theorem w15ProjectionD11Device1_right_11 : pluckerChunk 185 54 54 19 239 36 26 cML_w15ProjectionD11Device1_right rIL_w15ProjectionD11Device1_right 720 7 0 6574047 473108364 = (6574047, 473108364) := by decide +kernel
private theorem w15ProjectionD11Device1_right : pluckerUGFast 185 54 54 19 239 36 = (6574047, 473108364) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device1_right root_w15ProjectionD11Device1_right cm_w15ProjectionD11Device1_right rl_w15ProjectionD11Device1_right
  rw [show 54 + 239 = 26 + 267 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device1_right_0]
  rw [show 267 = 26 + 241 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device1_right_1]
  rw [show 241 = 26 + 215 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device1_right_2]
  rw [show 215 = 26 + 189 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device1_right_3]
  rw [show 189 = 26 + 163 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device1_right_4]
  rw [show 163 = 26 + 137 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device1_right_5]
  rw [show 137 = 26 + 111 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device1_right_6]
  rw [show 111 = 26 + 85 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device1_right_7]
  rw [show 85 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device1_right_8]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device1_right_9]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device1_right_10]
  exact w15ProjectionD11Device1_right_11
private def cML_w15ProjectionD11Device1_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 390, 410, 430, 450, 470, 490, 510, 530, 549, 567, 584, 600, 615, 629, 642, 654, 665, 675, 684, 692, 699, 705, 710, 714, 717, 719]
private def rIL_w15ProjectionD11Device1_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454, 486, 519, 552, 586, 620, 655, 690]
private theorem cMF_w15ProjectionD11Device1_left : cFastB 54 54 19 239 54 54 = 720 := by decide +kernel
private theorem root_w15ProjectionD11Device1_left : Nat.sqrt 720 = 26 := by decide +kernel
private theorem cm_w15ProjectionD11Device1_left : buildCMid 54 54 19 239 (nmin (185 + 1) 54) 0 = cML_w15ProjectionD11Device1_left := by decide +kernel
private theorem rl_w15ProjectionD11Device1_left : buildRInf 19 720 200 1 = rIL_w15ProjectionD11Device1_left := by decide +kernel
private theorem w15ProjectionD11Device1_left_0 : pluckerChunk 185 54 54 19 239 19 26 cML_w15ProjectionD11Device1_left rIL_w15ProjectionD11Device1_left 720 26 267 0 0 = (267771, 5845944) := by decide +kernel
private theorem w15ProjectionD11Device1_left_1 : pluckerChunk 185 54 54 19 239 19 26 cML_w15ProjectionD11Device1_left rIL_w15ProjectionD11Device1_left 720 26 241 267771 5845944 = (1793095, 43425357) := by decide +kernel
private theorem w15ProjectionD11Device1_left_2 : pluckerChunk 185 54 54 19 239 19 26 cML_w15ProjectionD11Device1_left rIL_w15ProjectionD11Device1_left 720 26 215 1793095 43425357 = (4068222, 127672896) := by decide +kernel
private theorem w15ProjectionD11Device1_left_3 : pluckerChunk 185 54 54 19 239 19 26 cML_w15ProjectionD11Device1_left rIL_w15ProjectionD11Device1_left 720 26 189 4068222 127672896 = (5866902, 240541106) := by decide +kernel
private theorem w15ProjectionD11Device1_left_4 : pluckerChunk 185 54 54 19 239 19 26 cML_w15ProjectionD11Device1_left rIL_w15ProjectionD11Device1_left 720 26 163 5866902 240541106 = (7178862, 356897476) := by decide +kernel
private theorem w15ProjectionD11Device1_left_5 : pluckerChunk 185 54 54 19 239 19 26 cML_w15ProjectionD11Device1_left rIL_w15ProjectionD11Device1_left 720 26 137 7178862 356897476 = (8004102, 451432566) := by decide +kernel
private theorem w15ProjectionD11Device1_left_6 : pluckerChunk 185 54 54 19 239 19 26 cML_w15ProjectionD11Device1_left rIL_w15ProjectionD11Device1_left 720 26 111 8004102 451432566 = (8346718, 499411143) := by decide +kernel
private theorem w15ProjectionD11Device1_left_7 : pluckerChunk 185 54 54 19 239 19 26 cML_w15ProjectionD11Device1_left rIL_w15ProjectionD11Device1_left 720 26 85 8346718 499411143 = (8373557, 503811735) := by decide +kernel
private theorem w15ProjectionD11Device1_left_8 : pluckerChunk 185 54 54 19 239 19 26 cML_w15ProjectionD11Device1_left rIL_w15ProjectionD11Device1_left 720 26 59 8373557 503811735 = (8373557, 503811735) := by decide +kernel
private theorem w15ProjectionD11Device1_left_9 : pluckerChunk 185 54 54 19 239 19 26 cML_w15ProjectionD11Device1_left rIL_w15ProjectionD11Device1_left 720 26 33 8373557 503811735 = (8373557, 503811735) := by decide +kernel
private theorem w15ProjectionD11Device1_left_10 : pluckerChunk 185 54 54 19 239 19 26 cML_w15ProjectionD11Device1_left rIL_w15ProjectionD11Device1_left 720 26 7 8373557 503811735 = (8373557, 503811735) := by decide +kernel
private theorem w15ProjectionD11Device1_left_11 : pluckerChunk 185 54 54 19 239 19 26 cML_w15ProjectionD11Device1_left rIL_w15ProjectionD11Device1_left 720 7 0 8373557 503811735 = (8373557, 503811735) := by decide +kernel
private theorem w15ProjectionD11Device1_left : pluckerUGFast 185 54 54 19 239 19 = (8373557, 503811735) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device1_left root_w15ProjectionD11Device1_left cm_w15ProjectionD11Device1_left rl_w15ProjectionD11Device1_left
  rw [show 54 + 239 = 26 + 267 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device1_left_0]
  rw [show 267 = 26 + 241 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device1_left_1]
  rw [show 241 = 26 + 215 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device1_left_2]
  rw [show 215 = 26 + 189 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device1_left_3]
  rw [show 189 = 26 + 163 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device1_left_4]
  rw [show 163 = 26 + 137 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device1_left_5]
  rw [show 137 = 26 + 111 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device1_left_6]
  rw [show 111 = 26 + 85 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device1_left_7]
  rw [show 85 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device1_left_8]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device1_left_9]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device1_left_10]
  exact w15ProjectionD11Device1_left_11
theorem w15ProjectionD11Device1_ok : proved 2341 2600 w15ProjectionD11Device1 := by
  change skewCheck 2341 2600 8500000 19 ⟨135,185,54,54,19,36,416⟩ = true
  exact skewCheck_of_vals w15ProjectionD11Device1_count w15ProjectionD11Device1_rank w15ProjectionD11Device1_left w15ProjectionD11Device1_right (by decide +kernel)

def w15ProjectionD11Device2 : Device := ⟨⟨121,166,48,48,20,28,348⟩, 25000000, 20⟩
private theorem w15ProjectionD11Device2_count : triStatsFast 166 48 48 20 = (87087, 8240785, 2675778) := by decide +kernel
private theorem w15ProjectionD11Device2_rank_0 : triRankChunk 121 48 48 20 70 97 0 = 335295 := by decide +kernel
private theorem w15ProjectionD11Device2_rank_1 : triRankChunk 121 48 48 20 70 27 335295 = 2719972 := by decide +kernel
private theorem w15ProjectionD11Device2_rank_2 : triRankChunk 121 48 48 20 27 0 2719972 = 3085463 := by decide +kernel
private theorem w15ProjectionD11Device2_rank : triRankFastB 121 166 48 48 20 = 3085463 := by
  apply triRankFastB_of_chunk
  rw [show 166 + 1 = 70 + 97 by decide, triRankChunk_add, Nat.zero_add, w15ProjectionD11Device2_rank_0]
  rw [show 97 = 70 + 27 by decide, triRankChunk_add, Nat.zero_add, w15ProjectionD11Device2_rank_1]
  exact w15ProjectionD11Device2_rank_2
private def cML_w15ProjectionD11Device2_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 378, 399, 419, 438, 456, 473, 489, 504, 518, 531, 543, 554, 564, 573, 581, 588, 594, 599, 603, 606, 608]
private def rIL_w15ProjectionD11Device2_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588]
private theorem cMF_w15ProjectionD11Device2_right : cFastB 48 48 20 214 48 48 = 609 := by decide +kernel
private theorem root_w15ProjectionD11Device2_right : Nat.sqrt 609 = 24 := by decide +kernel
private theorem cm_w15ProjectionD11Device2_right : buildCMid 48 48 20 214 (nmin (166 + 1) 48) 0 = cML_w15ProjectionD11Device2_right := by decide +kernel
private theorem rl_w15ProjectionD11Device2_right : buildRInf 28 609 200 1 = rIL_w15ProjectionD11Device2_right := by decide +kernel
private theorem w15ProjectionD11Device2_right_0 : pluckerChunk 166 48 48 20 214 28 24 cML_w15ProjectionD11Device2_right rIL_w15ProjectionD11Device2_right 609 26 236 0 0 = (219359, 6764127) := by decide +kernel
private theorem w15ProjectionD11Device2_right_1 : pluckerChunk 166 48 48 20 214 28 24 cML_w15ProjectionD11Device2_right rIL_w15ProjectionD11Device2_right 609 26 210 219359 6764127 = (1436289, 47947243) := by decide +kernel
private theorem w15ProjectionD11Device2_right_2 : pluckerChunk 166 48 48 20 214 28 24 cML_w15ProjectionD11Device2_right rIL_w15ProjectionD11Device2_right 609 26 184 1436289 47947243 = (2892930, 121836943) := by decide +kernel
private theorem w15ProjectionD11Device2_right_3 : pluckerChunk 166 48 48 20 214 28 24 cML_w15ProjectionD11Device2_right rIL_w15ProjectionD11Device2_right 609 26 158 2892930 121836943 = (3937883, 201897469) := by decide +kernel
private theorem w15ProjectionD11Device2_right_4 : pluckerChunk 166 48 48 20 214 28 24 cML_w15ProjectionD11Device2_right rIL_w15ProjectionD11Device2_right 609 26 132 3937883 201897469 = (4571152, 266720955) := by decide +kernel
private theorem w15ProjectionD11Device2_right_5 : pluckerChunk 166 48 48 20 214 28 24 cML_w15ProjectionD11Device2_right rIL_w15ProjectionD11Device2_right 609 26 106 4571152 266720955 = (4799298, 295760919) := by decide +kernel
private theorem w15ProjectionD11Device2_right_6 : pluckerChunk 166 48 48 20 214 28 24 cML_w15ProjectionD11Device2_right rIL_w15ProjectionD11Device2_right 609 26 80 4799298 295760919 = (4806758, 296887564) := by decide +kernel
private theorem w15ProjectionD11Device2_right_7 : pluckerChunk 166 48 48 20 214 28 24 cML_w15ProjectionD11Device2_right rIL_w15ProjectionD11Device2_right 609 26 54 4806758 296887564 = (4806758, 296887564) := by decide +kernel
private theorem w15ProjectionD11Device2_right_8 : pluckerChunk 166 48 48 20 214 28 24 cML_w15ProjectionD11Device2_right rIL_w15ProjectionD11Device2_right 609 26 28 4806758 296887564 = (4806758, 296887564) := by decide +kernel
private theorem w15ProjectionD11Device2_right_9 : pluckerChunk 166 48 48 20 214 28 24 cML_w15ProjectionD11Device2_right rIL_w15ProjectionD11Device2_right 609 26 2 4806758 296887564 = (4806758, 296887564) := by decide +kernel
private theorem w15ProjectionD11Device2_right_10 : pluckerChunk 166 48 48 20 214 28 24 cML_w15ProjectionD11Device2_right rIL_w15ProjectionD11Device2_right 609 2 0 4806758 296887564 = (4806758, 296887564) := by decide +kernel
private theorem w15ProjectionD11Device2_right : pluckerUGFast 166 48 48 20 214 28 = (4806758, 296887564) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device2_right root_w15ProjectionD11Device2_right cm_w15ProjectionD11Device2_right rl_w15ProjectionD11Device2_right
  rw [show 48 + 214 = 26 + 236 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device2_right_0]
  rw [show 236 = 26 + 210 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device2_right_1]
  rw [show 210 = 26 + 184 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device2_right_2]
  rw [show 184 = 26 + 158 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device2_right_3]
  rw [show 158 = 26 + 132 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device2_right_4]
  rw [show 132 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device2_right_5]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device2_right_6]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device2_right_7]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device2_right_8]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device2_right_9]
  exact w15ProjectionD11Device2_right_10
private def cML_w15ProjectionD11Device2_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 378, 399, 419, 438, 456, 473, 489, 504, 518, 531, 543, 554, 564, 573, 581, 588, 594, 599, 603, 606, 608]
private def rIL_w15ProjectionD11Device2_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 362, 394, 426, 459, 492, 526, 560, 595]
private theorem cMF_w15ProjectionD11Device2_left : cFastB 48 48 20 214 48 48 = 609 := by decide +kernel
private theorem root_w15ProjectionD11Device2_left : Nat.sqrt 609 = 24 := by decide +kernel
private theorem cm_w15ProjectionD11Device2_left : buildCMid 48 48 20 214 (nmin (166 + 1) 48) 0 = cML_w15ProjectionD11Device2_left := by decide +kernel
private theorem rl_w15ProjectionD11Device2_left : buildRInf 20 609 200 1 = rIL_w15ProjectionD11Device2_left := by decide +kernel
private theorem w15ProjectionD11Device2_left_0 : pluckerChunk 166 48 48 20 214 20 24 cML_w15ProjectionD11Device2_left rIL_w15ProjectionD11Device2_left 609 26 236 0 0 = (233191, 5324815) := by decide +kernel
private theorem w15ProjectionD11Device2_left_1 : pluckerChunk 166 48 48 20 214 20 24 cML_w15ProjectionD11Device2_left rIL_w15ProjectionD11Device2_left 609 26 210 233191 5324815 = (1536491, 38971082) := by decide +kernel
private theorem w15ProjectionD11Device2_left_2 : pluckerChunk 166 48 48 20 214 20 24 cML_w15ProjectionD11Device2_left rIL_w15ProjectionD11Device2_left 609 26 184 1536491 38971082 = (3122340, 106491063) := by decide +kernel
private theorem w15ProjectionD11Device2_left_3 : pluckerChunk 166 48 48 20 214 20 24 cML_w15ProjectionD11Device2_left rIL_w15ProjectionD11Device2_left 609 26 158 3122340 106491063 = (4296513, 186900301) := by decide +kernel
private theorem w15ProjectionD11Device2_left_4 : pluckerChunk 166 48 48 20 214 20 24 cML_w15ProjectionD11Device2_left rIL_w15ProjectionD11Device2_left 609 26 132 4296513 186900301 = (5059002, 258791939) := by decide +kernel
private theorem w15ProjectionD11Device2_left_5 : pluckerChunk 166 48 48 20 214 20 24 cML_w15ProjectionD11Device2_left rIL_w15ProjectionD11Device2_left 609 26 106 5059002 258791939 = (5410432, 300833518) := by decide +kernel
private theorem w15ProjectionD11Device2_left_6 : pluckerChunk 166 48 48 20 214 20 24 cML_w15ProjectionD11Device2_left rIL_w15ProjectionD11Device2_left 609 26 80 5410432 300833518 = (5449812, 306454901) := by decide +kernel
private theorem w15ProjectionD11Device2_left_7 : pluckerChunk 166 48 48 20 214 20 24 cML_w15ProjectionD11Device2_left rIL_w15ProjectionD11Device2_left 609 26 54 5449812 306454901 = (5449812, 306454901) := by decide +kernel
private theorem w15ProjectionD11Device2_left_8 : pluckerChunk 166 48 48 20 214 20 24 cML_w15ProjectionD11Device2_left rIL_w15ProjectionD11Device2_left 609 26 28 5449812 306454901 = (5449812, 306454901) := by decide +kernel
private theorem w15ProjectionD11Device2_left_9 : pluckerChunk 166 48 48 20 214 20 24 cML_w15ProjectionD11Device2_left rIL_w15ProjectionD11Device2_left 609 26 2 5449812 306454901 = (5449812, 306454901) := by decide +kernel
private theorem w15ProjectionD11Device2_left_10 : pluckerChunk 166 48 48 20 214 20 24 cML_w15ProjectionD11Device2_left rIL_w15ProjectionD11Device2_left 609 2 0 5449812 306454901 = (5449812, 306454901) := by decide +kernel
private theorem w15ProjectionD11Device2_left : pluckerUGFast 166 48 48 20 214 20 = (5449812, 306454901) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device2_left root_w15ProjectionD11Device2_left cm_w15ProjectionD11Device2_left rl_w15ProjectionD11Device2_left
  rw [show 48 + 214 = 26 + 236 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device2_left_0]
  rw [show 236 = 26 + 210 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device2_left_1]
  rw [show 210 = 26 + 184 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device2_left_2]
  rw [show 184 = 26 + 158 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device2_left_3]
  rw [show 158 = 26 + 132 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device2_left_4]
  rw [show 132 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device2_left_5]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device2_left_6]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device2_left_7]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device2_left_8]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device2_left_9]
  exact w15ProjectionD11Device2_left_10
theorem w15ProjectionD11Device2_ok : proved 2341 2600 w15ProjectionD11Device2 := by
  change skewCheck 2341 2600 25000000 20 ⟨121,166,48,48,20,28,348⟩ = true
  exact skewCheck_of_vals w15ProjectionD11Device2_count w15ProjectionD11Device2_rank w15ProjectionD11Device2_left w15ProjectionD11Device2_right (by decide +kernel)

def w15ProjectionD11Device3 : Device := ⟨⟨107,147,41,41,17,24,533⟩, 25000000, 17⟩
private theorem w15ProjectionD11Device3_count : triStatsFast 147 41 41 17 = (57375, 4787400, 1504815) := by decide +kernel
private theorem w15ProjectionD11Device3_rank_0 : triRankChunk 107 41 41 17 70 78 0 = 281834 := by decide +kernel
private theorem w15ProjectionD11Device3_rank_1 : triRankChunk 107 41 41 17 70 8 281834 = 1795044 := by decide +kernel
private theorem w15ProjectionD11Device3_rank_2 : triRankChunk 107 41 41 17 8 0 1795044 = 1807254 := by decide +kernel
private theorem w15ProjectionD11Device3_rank : triRankFastB 107 147 41 41 17 = 1807254 := by
  apply triRankFastB_of_chunk
  rw [show 147 + 1 = 70 + 78 by decide, triRankChunk_add, Nat.zero_add, w15ProjectionD11Device3_rank_0]
  rw [show 78 = 70 + 8 by decide, triRankChunk_add, Nat.zero_add, w15ProjectionD11Device3_rank_1]
  exact w15ProjectionD11Device3_rank_2
private def cML_w15ProjectionD11Device3_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 314, 330, 345, 359, 372, 384, 395, 405, 414, 422, 429, 435, 440, 444, 447, 449]
private def rIL_w15ProjectionD11Device3_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432]
private theorem cMF_w15ProjectionD11Device3_right : cFastB 41 41 17 188 41 41 = 450 := by decide +kernel
private theorem root_w15ProjectionD11Device3_right : Nat.sqrt 450 = 21 := by decide +kernel
private theorem cm_w15ProjectionD11Device3_right : buildCMid 41 41 17 188 (nmin (147 + 1) 41) 0 = cML_w15ProjectionD11Device3_right := by decide +kernel
private theorem rl_w15ProjectionD11Device3_right : buildRInf 24 450 200 1 = rIL_w15ProjectionD11Device3_right := by decide +kernel
private theorem w15ProjectionD11Device3_right_0 : pluckerChunk 147 41 41 17 188 24 21 cML_w15ProjectionD11Device3_right rIL_w15ProjectionD11Device3_right 450 26 203 0 0 = (193424, 5191276) := by decide +kernel
private theorem w15ProjectionD11Device3_right_1 : pluckerChunk 147 41 41 17 188 24 21 cML_w15ProjectionD11Device3_right rIL_w15ProjectionD11Device3_right 450 26 177 193424 5191276 = (1128244, 34813750) := by decide +kernel
private theorem w15ProjectionD11Device3_right_2 : pluckerChunk 147 41 41 17 188 24 21 cML_w15ProjectionD11Device3_right rIL_w15ProjectionD11Device3_right 450 26 151 1128244 34813750 = (1997866, 80660551) := by decide +kernel
private theorem w15ProjectionD11Device3_right_3 : pluckerChunk 147 41 41 17 188 24 21 cML_w15ProjectionD11Device3_right rIL_w15ProjectionD11Device3_right 450 26 125 1997866 80660551 = (2563288, 125032996) := by decide +kernel
private theorem w15ProjectionD11Device3_right_4 : pluckerChunk 147 41 41 17 188 24 21 cML_w15ProjectionD11Device3_right rIL_w15ProjectionD11Device3_right 450 26 99 2563288 125032996 = (2824660, 152128282) := by decide +kernel
private theorem w15ProjectionD11Device3_right_5 : pluckerChunk 147 41 41 17 188 24 21 cML_w15ProjectionD11Device3_right rIL_w15ProjectionD11Device3_right 450 26 73 2824660 152128282 = (2851570, 155519559) := by decide +kernel
private theorem w15ProjectionD11Device3_right_6 : pluckerChunk 147 41 41 17 188 24 21 cML_w15ProjectionD11Device3_right rIL_w15ProjectionD11Device3_right 450 26 47 2851570 155519559 = (2851570, 155519559) := by decide +kernel
private theorem w15ProjectionD11Device3_right_7 : pluckerChunk 147 41 41 17 188 24 21 cML_w15ProjectionD11Device3_right rIL_w15ProjectionD11Device3_right 450 26 21 2851570 155519559 = (2851570, 155519559) := by decide +kernel
private theorem w15ProjectionD11Device3_right_8 : pluckerChunk 147 41 41 17 188 24 21 cML_w15ProjectionD11Device3_right rIL_w15ProjectionD11Device3_right 450 21 0 2851570 155519559 = (2851570, 155519559) := by decide +kernel
private theorem w15ProjectionD11Device3_right : pluckerUGFast 147 41 41 17 188 24 = (2851570, 155519559) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device3_right root_w15ProjectionD11Device3_right cm_w15ProjectionD11Device3_right rl_w15ProjectionD11Device3_right
  rw [show 41 + 188 = 26 + 203 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device3_right_0]
  rw [show 203 = 26 + 177 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device3_right_1]
  rw [show 177 = 26 + 151 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device3_right_2]
  rw [show 151 = 26 + 125 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device3_right_3]
  rw [show 125 = 26 + 99 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device3_right_4]
  rw [show 99 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device3_right_5]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device3_right_6]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device3_right_7]
  exact w15ProjectionD11Device3_right_8
private def cML_w15ProjectionD11Device3_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 314, 330, 345, 359, 372, 384, 395, 405, 414, 422, 429, 435, 440, 444, 447, 449]
private def rIL_w15ProjectionD11Device3_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441]
private theorem cMF_w15ProjectionD11Device3_left : cFastB 41 41 17 188 41 41 = 450 := by decide +kernel
private theorem root_w15ProjectionD11Device3_left : Nat.sqrt 450 = 21 := by decide +kernel
private theorem cm_w15ProjectionD11Device3_left : buildCMid 41 41 17 188 (nmin (147 + 1) 41) 0 = cML_w15ProjectionD11Device3_left := by decide +kernel
private theorem rl_w15ProjectionD11Device3_left : buildRInf 17 450 200 1 = rIL_w15ProjectionD11Device3_left := by decide +kernel
private theorem w15ProjectionD11Device3_left_0 : pluckerChunk 147 41 41 17 188 17 21 cML_w15ProjectionD11Device3_left rIL_w15ProjectionD11Device3_left 450 26 203 0 0 = (205527, 4077114) := by decide +kernel
private theorem w15ProjectionD11Device3_left_1 : pluckerChunk 147 41 41 17 188 17 21 cML_w15ProjectionD11Device3_left rIL_w15ProjectionD11Device3_left 450 26 177 205527 4077114 = (1208062, 28769327) := by decide +kernel
private theorem w15ProjectionD11Device3_left_2 : pluckerChunk 147 41 41 17 188 17 21 cML_w15ProjectionD11Device3_left rIL_w15ProjectionD11Device3_left 450 26 151 1208062 28769327 = (2161274, 72239286) := by decide +kernel
private theorem w15ProjectionD11Device3_left_3 : pluckerChunk 147 41 41 17 188 17 21 cML_w15ProjectionD11Device3_left rIL_w15ProjectionD11Device3_left 450 26 125 2161274 72239286 = (2810286, 118581569) := by decide +kernel
private theorem w15ProjectionD11Device3_left_4 : pluckerChunk 147 41 41 17 188 17 21 cML_w15ProjectionD11Device3_left rIL_w15ProjectionD11Device3_left 450 26 99 2810286 118581569 = (3155098, 151977755) := by decide +kernel
private theorem w15ProjectionD11Device3_left_5 : pluckerChunk 147 41 41 17 188 17 21 cML_w15ProjectionD11Device3_left rIL_w15ProjectionD11Device3_left 450 26 73 3155098 151977755 = (3224061, 160246063) := by decide +kernel
private theorem w15ProjectionD11Device3_left_6 : pluckerChunk 147 41 41 17 188 17 21 cML_w15ProjectionD11Device3_left rIL_w15ProjectionD11Device3_left 450 26 47 3224061 160246063 = (3224061, 160246063) := by decide +kernel
private theorem w15ProjectionD11Device3_left_7 : pluckerChunk 147 41 41 17 188 17 21 cML_w15ProjectionD11Device3_left rIL_w15ProjectionD11Device3_left 450 26 21 3224061 160246063 = (3224061, 160246063) := by decide +kernel
private theorem w15ProjectionD11Device3_left_8 : pluckerChunk 147 41 41 17 188 17 21 cML_w15ProjectionD11Device3_left rIL_w15ProjectionD11Device3_left 450 21 0 3224061 160246063 = (3224061, 160246063) := by decide +kernel
private theorem w15ProjectionD11Device3_left : pluckerUGFast 147 41 41 17 188 17 = (3224061, 160246063) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device3_left root_w15ProjectionD11Device3_left cm_w15ProjectionD11Device3_left rl_w15ProjectionD11Device3_left
  rw [show 41 + 188 = 26 + 203 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device3_left_0]
  rw [show 203 = 26 + 177 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device3_left_1]
  rw [show 177 = 26 + 151 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device3_left_2]
  rw [show 151 = 26 + 125 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device3_left_3]
  rw [show 125 = 26 + 99 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device3_left_4]
  rw [show 99 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device3_left_5]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device3_left_6]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device3_left_7]
  exact w15ProjectionD11Device3_left_8
theorem w15ProjectionD11Device3_ok : proved 2341 2600 w15ProjectionD11Device3 := by
  change skewCheck 2341 2600 25000000 17 ⟨107,147,41,41,17,24,533⟩ = true
  exact skewCheck_of_vals w15ProjectionD11Device3_count w15ProjectionD11Device3_rank w15ProjectionD11Device3_left w15ProjectionD11Device3_right (by decide +kernel)

def w15ProjectionD11Device4 : Device := ⟨⟨99,135,41,41,15,10,140⟩, 8500000, 15⟩
private theorem w15ProjectionD11Device4_count : triStatsFast 135 41 41 15 = (49896, 3861720, 1283160) := by decide +kernel
private theorem w15ProjectionD11Device4_rank_0 : triRankChunk 99 41 41 15 70 66 0 = 325922 := by decide +kernel
private theorem w15ProjectionD11Device4_rank_1 : triRankChunk 99 41 41 15 66 0 325922 = 1449371 := by decide +kernel
private theorem w15ProjectionD11Device4_rank : triRankFastB 99 135 41 41 15 = 1449371 := by
  apply triRankFastB_of_chunk
  rw [show 135 + 1 = 70 + 66 by decide, triRankChunk_add, Nat.zero_add, w15ProjectionD11Device4_rank_0]
  exact w15ProjectionD11Device4_rank_1
private def cML_w15ProjectionD11Device4_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 280, 296, 312, 327, 341, 354, 366, 377, 387, 396, 404, 411, 417, 422, 426, 429, 431]
private def rIL_w15ProjectionD11Device4_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276, 297, 319, 341, 364, 387, 411]
private theorem cMF_w15ProjectionD11Device4_right : cFastB 41 41 15 176 41 41 = 432 := by decide +kernel
private theorem root_w15ProjectionD11Device4_right : Nat.sqrt 432 = 20 := by decide +kernel
private theorem cm_w15ProjectionD11Device4_right : buildCMid 41 41 15 176 (nmin (135 + 1) 41) 0 = cML_w15ProjectionD11Device4_right := by decide +kernel
private theorem rl_w15ProjectionD11Device4_right : buildRInf 10 432 200 1 = rIL_w15ProjectionD11Device4_right := by decide +kernel
private theorem w15ProjectionD11Device4_right_0 : pluckerChunk 135 41 41 15 176 10 20 cML_w15ProjectionD11Device4_right rIL_w15ProjectionD11Device4_right 432 26 191 0 0 = (196882, 2527650) := by decide +kernel
private theorem w15ProjectionD11Device4_right_1 : pluckerChunk 135 41 41 15 176 10 20 cML_w15ProjectionD11Device4_right rIL_w15ProjectionD11Device4_right 432 26 165 196882 2527650 = (1125919, 18821385) := by decide +kernel
private theorem w15ProjectionD11Device4_right_2 : pluckerChunk 135 41 41 15 176 10 20 cML_w15ProjectionD11Device4_right rIL_w15ProjectionD11Device4_right 432 26 139 1125919 18821385 = (1994639, 51535697) := by decide +kernel
private theorem w15ProjectionD11Device4_right_3 : pluckerChunk 135 41 41 15 176 10 20 cML_w15ProjectionD11Device4_right rIL_w15ProjectionD11Device4_right 432 26 113 1994639 51535697 = (2571397, 88099549) := by decide +kernel
private theorem w15ProjectionD11Device4_right_4 : pluckerChunk 135 41 41 15 176 10 20 cML_w15ProjectionD11Device4_right rIL_w15ProjectionD11Device4_right 432 26 87 2571397 88099549 = (2856162, 113335844) := by decide +kernel
private theorem w15ProjectionD11Device4_right_5 : pluckerChunk 135 41 41 15 176 10 20 cML_w15ProjectionD11Device4_right rIL_w15ProjectionD11Device4_right 432 26 61 2856162 113335844 = (2899104, 118110026) := by decide +kernel
private theorem w15ProjectionD11Device4_right_6 : pluckerChunk 135 41 41 15 176 10 20 cML_w15ProjectionD11Device4_right rIL_w15ProjectionD11Device4_right 432 26 35 2899104 118110026 = (2899104, 118110026) := by decide +kernel
private theorem w15ProjectionD11Device4_right_7 : pluckerChunk 135 41 41 15 176 10 20 cML_w15ProjectionD11Device4_right rIL_w15ProjectionD11Device4_right 432 26 9 2899104 118110026 = (2899104, 118110026) := by decide +kernel
private theorem w15ProjectionD11Device4_right_8 : pluckerChunk 135 41 41 15 176 10 20 cML_w15ProjectionD11Device4_right rIL_w15ProjectionD11Device4_right 432 9 0 2899104 118110026 = (2899104, 118110026) := by decide +kernel
private theorem w15ProjectionD11Device4_right : pluckerUGFast 135 41 41 15 176 10 = (2899104, 118110026) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device4_right root_w15ProjectionD11Device4_right cm_w15ProjectionD11Device4_right rl_w15ProjectionD11Device4_right
  rw [show 41 + 176 = 26 + 191 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device4_right_0]
  rw [show 191 = 26 + 165 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device4_right_1]
  rw [show 165 = 26 + 139 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device4_right_2]
  rw [show 139 = 26 + 113 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device4_right_3]
  rw [show 113 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device4_right_4]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device4_right_5]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device4_right_6]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device4_right_7]
  exact w15ProjectionD11Device4_right_8
private def cML_w15ProjectionD11Device4_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 280, 296, 312, 327, 341, 354, 366, 377, 387, 396, 404, 411, 417, 422, 426, 429, 431]
private def rIL_w15ProjectionD11Device4_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424]
private theorem cMF_w15ProjectionD11Device4_left : cFastB 41 41 15 176 41 41 = 432 := by decide +kernel
private theorem root_w15ProjectionD11Device4_left : Nat.sqrt 432 = 20 := by decide +kernel
private theorem cm_w15ProjectionD11Device4_left : buildCMid 41 41 15 176 (nmin (135 + 1) 41) 0 = cML_w15ProjectionD11Device4_left := by decide +kernel
private theorem rl_w15ProjectionD11Device4_left : buildRInf 15 432 200 1 = rIL_w15ProjectionD11Device4_left := by decide +kernel
private theorem w15ProjectionD11Device4_left_0 : pluckerChunk 135 41 41 15 176 15 20 cML_w15ProjectionD11Device4_left rIL_w15ProjectionD11Device4_left 432 26 191 0 0 = (188237, 3358060) := by decide +kernel
private theorem w15ProjectionD11Device4_left_1 : pluckerChunk 135 41 41 15 176 15 20 cML_w15ProjectionD11Device4_left rIL_w15ProjectionD11Device4_left 432 26 165 188237 3358060 = (1068113, 23414918) := by decide +kernel
private theorem w15ProjectionD11Device4_left_2 : pluckerChunk 135 41 41 15 176 15 20 cML_w15ProjectionD11Device4_left rIL_w15ProjectionD11Device4_left 432 26 139 1068113 23414918 = (1868757, 58443782) := by decide +kernel
private theorem w15ProjectionD11Device4_left_3 : pluckerChunk 135 41 41 15 176 15 20 cML_w15ProjectionD11Device4_left rIL_w15ProjectionD11Device4_left 432 26 113 1868757 58443782 = (2377369, 93783606) := by decide +kernel
private theorem w15ProjectionD11Device4_left_4 : pluckerChunk 135 41 41 15 176 15 20 cML_w15ProjectionD11Device4_left rIL_w15ProjectionD11Device4_left 432 26 87 2377369 93783606 = (2594574, 114309954) := by decide +kernel
private theorem w15ProjectionD11Device4_left_5 : pluckerChunk 135 41 41 15 176 15 20 cML_w15ProjectionD11Device4_left rIL_w15ProjectionD11Device4_left 432 26 61 2594574 114309954 = (2610143, 116130482) := by decide +kernel
private theorem w15ProjectionD11Device4_left_6 : pluckerChunk 135 41 41 15 176 15 20 cML_w15ProjectionD11Device4_left rIL_w15ProjectionD11Device4_left 432 26 35 2610143 116130482 = (2610143, 116130482) := by decide +kernel
private theorem w15ProjectionD11Device4_left_7 : pluckerChunk 135 41 41 15 176 15 20 cML_w15ProjectionD11Device4_left rIL_w15ProjectionD11Device4_left 432 26 9 2610143 116130482 = (2610143, 116130482) := by decide +kernel
private theorem w15ProjectionD11Device4_left_8 : pluckerChunk 135 41 41 15 176 15 20 cML_w15ProjectionD11Device4_left rIL_w15ProjectionD11Device4_left 432 9 0 2610143 116130482 = (2610143, 116130482) := by decide +kernel
private theorem w15ProjectionD11Device4_left : pluckerUGFast 135 41 41 15 176 15 = (2610143, 116130482) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device4_left root_w15ProjectionD11Device4_left cm_w15ProjectionD11Device4_left rl_w15ProjectionD11Device4_left
  rw [show 41 + 176 = 26 + 191 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device4_left_0]
  rw [show 191 = 26 + 165 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device4_left_1]
  rw [show 165 = 26 + 139 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device4_left_2]
  rw [show 139 = 26 + 113 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device4_left_3]
  rw [show 113 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device4_left_4]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device4_left_5]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device4_left_6]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device4_left_7]
  exact w15ProjectionD11Device4_left_8
theorem w15ProjectionD11Device4_ok : proved 2341 2600 w15ProjectionD11Device4 := by
  change skewCheck 2341 2600 8500000 15 ⟨99,135,41,41,15,10,140⟩ = true
  exact skewCheck_of_vals w15ProjectionD11Device4_count w15ProjectionD11Device4_rank w15ProjectionD11Device4_left w15ProjectionD11Device4_right (by decide +kernel)

def w15ProjectionD11Device5 : Device := ⟨⟨83,113,33,33,12,7,151⟩, 8500000, 12⟩
private theorem w15ProjectionD11Device5_count : triStatsFast 113 33 33 12 = (27885, 1797796, 576407) := by decide +kernel
private theorem w15ProjectionD11Device5_rank_0 : triRankChunk 83 33 33 12 70 44 0 = 259749 := by decide +kernel
private theorem w15ProjectionD11Device5_rank_1 : triRankChunk 83 33 33 12 44 0 259749 = 686318 := by decide +kernel
private theorem w15ProjectionD11Device5_rank : triRankFastB 83 113 33 33 12 = 686318 := by
  apply triRankFastB_of_chunk
  rw [show 113 + 1 = 70 + 44 by decide, triRankChunk_add, Nat.zero_add, w15ProjectionD11Device5_rank_0]
  exact w15ProjectionD11Device5_rank_1
private def cML_w15ProjectionD11Device5_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 195, 208, 220, 231, 241, 250, 258, 265, 271, 276, 280, 283, 285]
private def rIL_w15ProjectionD11Device5_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277]
private theorem cMF_w15ProjectionD11Device5_right : cFastB 33 33 12 146 33 33 = 286 := by decide +kernel
private theorem root_w15ProjectionD11Device5_right : Nat.sqrt 286 = 16 := by decide +kernel
private theorem cm_w15ProjectionD11Device5_right : buildCMid 33 33 12 146 (nmin (113 + 1) 33) 0 = cML_w15ProjectionD11Device5_right := by decide +kernel
private theorem rl_w15ProjectionD11Device5_right : buildRInf 7 286 200 1 = rIL_w15ProjectionD11Device5_right := by decide +kernel
private theorem w15ProjectionD11Device5_right_0 : pluckerChunk 113 33 33 12 146 7 16 cML_w15ProjectionD11Device5_right rIL_w15ProjectionD11Device5_right 286 26 153 0 0 = (164031, 1614612) := by decide +kernel
private theorem w15ProjectionD11Device5_right_1 : pluckerChunk 113 33 33 12 146 7 16 cML_w15ProjectionD11Device5_right rIL_w15ProjectionD11Device5_right 286 26 127 164031 1614612 = (730427, 11551943) := by decide +kernel
private theorem w15ProjectionD11Device5_right_2 : pluckerChunk 113 33 33 12 146 7 16 cML_w15ProjectionD11Device5_right rIL_w15ProjectionD11Device5_right 286 26 101 730427 11551943 = (1143333, 28538016) := by decide +kernel
private theorem w15ProjectionD11Device5_right_3 : pluckerChunk 113 33 33 12 146 7 16 cML_w15ProjectionD11Device5_right rIL_w15ProjectionD11Device5_right 286 26 75 1143333 28538016 = (1362903, 43118205) := by decide +kernel
private theorem w15ProjectionD11Device5_right_4 : pluckerChunk 113 33 33 12 146 7 16 cML_w15ProjectionD11Device5_right rIL_w15ProjectionD11Device5_right 286 26 49 1362903 43118205 = (1406813, 47013882) := by decide +kernel
private theorem w15ProjectionD11Device5_right_5 : pluckerChunk 113 33 33 12 146 7 16 cML_w15ProjectionD11Device5_right rIL_w15ProjectionD11Device5_right 286 26 23 1406813 47013882 = (1406813, 47013882) := by decide +kernel
private theorem w15ProjectionD11Device5_right_6 : pluckerChunk 113 33 33 12 146 7 16 cML_w15ProjectionD11Device5_right rIL_w15ProjectionD11Device5_right 286 23 0 1406813 47013882 = (1406813, 47013882) := by decide +kernel
private theorem w15ProjectionD11Device5_right : pluckerUGFast 113 33 33 12 146 7 = (1406813, 47013882) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device5_right root_w15ProjectionD11Device5_right cm_w15ProjectionD11Device5_right rl_w15ProjectionD11Device5_right
  rw [show 33 + 146 = 26 + 153 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device5_right_0]
  rw [show 153 = 26 + 127 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device5_right_1]
  rw [show 127 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device5_right_2]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device5_right_3]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device5_right_4]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device5_right_5]
  exact w15ProjectionD11Device5_right_6
private def cML_w15ProjectionD11Device5_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 195, 208, 220, 231, 241, 250, 258, 265, 271, 276, 280, 283, 285]
private def rIL_w15ProjectionD11Device5_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272]
private theorem cMF_w15ProjectionD11Device5_left : cFastB 33 33 12 146 33 33 = 286 := by decide +kernel
private theorem root_w15ProjectionD11Device5_left : Nat.sqrt 286 = 16 := by decide +kernel
private theorem cm_w15ProjectionD11Device5_left : buildCMid 33 33 12 146 (nmin (113 + 1) 33) 0 = cML_w15ProjectionD11Device5_left := by decide +kernel
private theorem rl_w15ProjectionD11Device5_left : buildRInf 12 286 200 1 = rIL_w15ProjectionD11Device5_left := by decide +kernel
private theorem w15ProjectionD11Device5_left_0 : pluckerChunk 113 33 33 12 146 12 16 cML_w15ProjectionD11Device5_left rIL_w15ProjectionD11Device5_left 286 26 153 0 0 = (155386, 2306702) := by decide +kernel
private theorem w15ProjectionD11Device5_left_1 : pluckerChunk 113 33 33 12 146 12 16 cML_w15ProjectionD11Device5_left rIL_w15ProjectionD11Device5_left 286 26 127 155386 2306702 = (681409, 14500720) := by decide +kernel
private theorem w15ProjectionD11Device5_left_2 : pluckerChunk 113 33 33 12 146 12 16 cML_w15ProjectionD11Device5_left rIL_w15ProjectionD11Device5_left 286 26 101 681409 14500720 = (1047697, 31864937) := by decide +kernel
private theorem w15ProjectionD11Device5_left_3 : pluckerChunk 113 33 33 12 146 12 16 cML_w15ProjectionD11Device5_left rIL_w15ProjectionD11Device5_left 286 26 75 1047697 31864937 = (1220654, 44399443) := by decide +kernel
private theorem w15ProjectionD11Device5_left_4 : pluckerChunk 113 33 33 12 146 12 16 cML_w15ProjectionD11Device5_left rIL_w15ProjectionD11Device5_left 286 26 49 1220654 44399443 = (1239074, 46131740) := by decide +kernel
private theorem w15ProjectionD11Device5_left_5 : pluckerChunk 113 33 33 12 146 12 16 cML_w15ProjectionD11Device5_left rIL_w15ProjectionD11Device5_left 286 26 23 1239074 46131740 = (1239074, 46131740) := by decide +kernel
private theorem w15ProjectionD11Device5_left_6 : pluckerChunk 113 33 33 12 146 12 16 cML_w15ProjectionD11Device5_left rIL_w15ProjectionD11Device5_left 286 23 0 1239074 46131740 = (1239074, 46131740) := by decide +kernel
private theorem w15ProjectionD11Device5_left : pluckerUGFast 113 33 33 12 146 12 = (1239074, 46131740) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device5_left root_w15ProjectionD11Device5_left cm_w15ProjectionD11Device5_left rl_w15ProjectionD11Device5_left
  rw [show 33 + 146 = 26 + 153 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device5_left_0]
  rw [show 153 = 26 + 127 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device5_left_1]
  rw [show 127 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device5_left_2]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device5_left_3]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device5_left_4]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device5_left_5]
  exact w15ProjectionD11Device5_left_6
theorem w15ProjectionD11Device5_ok : proved 2341 2600 w15ProjectionD11Device5 := by
  change skewCheck 2341 2600 8500000 12 ⟨83,113,33,33,12,7,151⟩ = true
  exact skewCheck_of_vals w15ProjectionD11Device5_count w15ProjectionD11Device5_rank w15ProjectionD11Device5_left w15ProjectionD11Device5_right (by decide +kernel)

def w15ProjectionD11Device6 : Device := ⟨⟨74,101,30,30,10,3,114⟩, 8500000, 10⟩
private theorem w15ProjectionD11Device6_count : triStatsFast 101 30 30 10 = (20097, 1160236, 372020) := by decide +kernel
private theorem w15ProjectionD11Device6_rank_0 : triRankChunk 74 30 30 10 70 32 0 = 233559 := by decide +kernel
private theorem w15ProjectionD11Device6_rank_1 : triRankChunk 74 30 30 10 32 0 233559 = 439226 := by decide +kernel
private theorem w15ProjectionD11Device6_rank : triRankFastB 74 101 30 30 10 = 439226 := by
  apply triRankFastB_of_chunk
  rw [show 101 + 1 = 70 + 32 by decide, triRankChunk_add, Nat.zero_add, w15ProjectionD11Device6_rank_0]
  exact w15ProjectionD11Device6_rank_1
private def cML_w15ProjectionD11Device6_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 143, 154, 165, 176, 186, 195, 203, 210, 216, 221, 225, 228, 230]
private def rIL_w15ProjectionD11Device6_right : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222]
private theorem cMF_w15ProjectionD11Device6_right : cFastB 30 30 10 131 30 30 = 231 := by decide +kernel
private theorem root_w15ProjectionD11Device6_right : Nat.sqrt 231 = 15 := by decide +kernel
private theorem cm_w15ProjectionD11Device6_right : buildCMid 30 30 10 131 (nmin (101 + 1) 30) 0 = cML_w15ProjectionD11Device6_right := by decide +kernel
private theorem rl_w15ProjectionD11Device6_right : buildRInf 3 231 200 1 = rIL_w15ProjectionD11Device6_right := by decide +kernel
private theorem w15ProjectionD11Device6_right_0 : pluckerChunk 101 30 30 10 131 3 15 cML_w15ProjectionD11Device6_right rIL_w15ProjectionD11Device6_right 231 26 135 0 0 = (149033, 877548) := by decide +kernel
private theorem w15ProjectionD11Device6_right_1 : pluckerChunk 101 30 30 10 131 3 15 cML_w15ProjectionD11Device6_right rIL_w15ProjectionD11Device6_right 231 26 109 149033 877548 = (576947, 6965686) := by decide +kernel
private theorem w15ProjectionD11Device6_right_2 : pluckerChunk 101 30 30 10 131 3 15 cML_w15ProjectionD11Device6_right rIL_w15ProjectionD11Device6_right 231 26 83 576947 6965686 = (866704, 17877574) := by decide +kernel
private theorem w15ProjectionD11Device6_right_3 : pluckerChunk 101 30 30 10 131 3 15 cML_w15ProjectionD11Device6_right rIL_w15ProjectionD11Device6_right 231 26 57 866704 17877574 = (1000385, 26217312) := by decide +kernel
private theorem w15ProjectionD11Device6_right_4 : pluckerChunk 101 30 30 10 131 3 15 cML_w15ProjectionD11Device6_right rIL_w15ProjectionD11Device6_right 231 26 31 1000385 26217312 = (1014743, 27413163) := by decide +kernel
private theorem w15ProjectionD11Device6_right_5 : pluckerChunk 101 30 30 10 131 3 15 cML_w15ProjectionD11Device6_right rIL_w15ProjectionD11Device6_right 231 26 5 1014743 27413163 = (1014743, 27413163) := by decide +kernel
private theorem w15ProjectionD11Device6_right_6 : pluckerChunk 101 30 30 10 131 3 15 cML_w15ProjectionD11Device6_right rIL_w15ProjectionD11Device6_right 231 5 0 1014743 27413163 = (1014743, 27413163) := by decide +kernel
private theorem w15ProjectionD11Device6_right : pluckerUGFast 101 30 30 10 131 3 = (1014743, 27413163) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device6_right root_w15ProjectionD11Device6_right cm_w15ProjectionD11Device6_right rl_w15ProjectionD11Device6_right
  rw [show 30 + 131 = 26 + 135 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device6_right_0]
  rw [show 135 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device6_right_1]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device6_right_2]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device6_right_3]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device6_right_4]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device6_right_5]
  exact w15ProjectionD11Device6_right_6
private def cML_w15ProjectionD11Device6_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 143, 154, 165, 176, 186, 195, 203, 210, 216, 221, 225, 228, 230]
private def rIL_w15ProjectionD11Device6_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215]
private theorem cMF_w15ProjectionD11Device6_left : cFastB 30 30 10 131 30 30 = 231 := by decide +kernel
private theorem root_w15ProjectionD11Device6_left : Nat.sqrt 231 = 15 := by decide +kernel
private theorem cm_w15ProjectionD11Device6_left : buildCMid 30 30 10 131 (nmin (101 + 1) 30) 0 = cML_w15ProjectionD11Device6_left := by decide +kernel
private theorem rl_w15ProjectionD11Device6_left : buildRInf 10 231 200 1 = rIL_w15ProjectionD11Device6_left := by decide +kernel
private theorem w15ProjectionD11Device6_left_0 : pluckerChunk 101 30 30 10 131 10 15 cML_w15ProjectionD11Device6_left rIL_w15ProjectionD11Device6_left 231 26 135 0 0 = (137019, 1766489) := by decide +kernel
private theorem w15ProjectionD11Device6_left_1 : pluckerChunk 101 30 30 10 131 10 15 cML_w15ProjectionD11Device6_left rIL_w15ProjectionD11Device6_left 231 26 109 137019 1766489 = (512156, 10383293) := by decide +kernel
private theorem w15ProjectionD11Device6_left_2 : pluckerChunk 101 30 30 10 131 10 15 cML_w15ProjectionD11Device6_left rIL_w15ProjectionD11Device6_left 231 26 83 512156 10383293 = (740423, 21308259) := by decide +kernel
private theorem w15ProjectionD11Device6_left_3 : pluckerChunk 101 30 30 10 131 10 15 cML_w15ProjectionD11Device6_left rIL_w15ProjectionD11Device6_left 231 26 57 740423 21308259 = (814318, 26601955) := by decide +kernel
private theorem w15ProjectionD11Device6_left_4 : pluckerChunk 101 30 30 10 131 10 15 cML_w15ProjectionD11Device6_left rIL_w15ProjectionD11Device6_left 231 26 31 814318 26601955 = (814934, 26659771) := by decide +kernel
private theorem w15ProjectionD11Device6_left_5 : pluckerChunk 101 30 30 10 131 10 15 cML_w15ProjectionD11Device6_left rIL_w15ProjectionD11Device6_left 231 26 5 814934 26659771 = (814934, 26659771) := by decide +kernel
private theorem w15ProjectionD11Device6_left_6 : pluckerChunk 101 30 30 10 131 10 15 cML_w15ProjectionD11Device6_left rIL_w15ProjectionD11Device6_left 231 5 0 814934 26659771 = (814934, 26659771) := by decide +kernel
private theorem w15ProjectionD11Device6_left : pluckerUGFast 101 30 30 10 131 10 = (814934, 26659771) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device6_left root_w15ProjectionD11Device6_left cm_w15ProjectionD11Device6_left rl_w15ProjectionD11Device6_left
  rw [show 30 + 131 = 26 + 135 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device6_left_0]
  rw [show 135 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device6_left_1]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device6_left_2]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device6_left_3]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device6_left_4]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device6_left_5]
  exact w15ProjectionD11Device6_left_6
theorem w15ProjectionD11Device6_ok : proved 2341 2600 w15ProjectionD11Device6 := by
  change skewCheck 2341 2600 8500000 10 ⟨74,101,30,30,10,3,114⟩ = true
  exact skewCheck_of_vals w15ProjectionD11Device6_count w15ProjectionD11Device6_rank w15ProjectionD11Device6_left w15ProjectionD11Device6_right (by decide +kernel)


end Koala7039.Projection

end BundlePiece0

section BundlePiece1

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

def w15ProjectionD11Device7 : Device := ⟨⟨106,145,43,43,16,19,243⟩, 8500000, 16⟩
private theorem w15ProjectionD11Device7_count : triStatsFast 145 43 43 16 = (59262, 4912320, 1604154) := by decide +kernel
private theorem w15ProjectionD11Device7_rank_0 : triRankChunk 106 43 43 16 70 76 0 = 321613 := by decide +kernel
private theorem w15ProjectionD11Device7_rank_1 : triRankChunk 106 43 43 16 70 6 321613 = 1835874 := by decide +kernel
private theorem w15ProjectionD11Device7_rank_2 : triRankChunk 106 43 43 16 6 0 1835874 = 1841600 := by decide +kernel
private theorem w15ProjectionD11Device7_rank : triRankFastB 106 145 43 43 16 = 1841600 := by
  apply triRankFastB_of_chunk
  rw [show 145 + 1 = 70 + 76 by decide, triRankChunk_add, Nat.zero_add, w15ProjectionD11Device7_rank_0]
  rw [show 76 = 70 + 6 by decide, triRankChunk_add, Nat.zero_add, w15ProjectionD11Device7_rank_1]
  exact w15ProjectionD11Device7_rank_2
private def cML_w15ProjectionD11Device7_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 272, 289, 306, 323, 340, 356, 371, 385, 398, 410, 421, 431, 440, 448, 455, 461, 466, 470, 473, 475]
private def rIL_w15ProjectionD11Device7_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454]
private theorem cMF_w15ProjectionD11Device7_right : cFastB 43 43 16 188 43 43 = 476 := by decide +kernel
private theorem root_w15ProjectionD11Device7_right : Nat.sqrt 476 = 21 := by decide +kernel
private theorem cm_w15ProjectionD11Device7_right : buildCMid 43 43 16 188 (nmin (145 + 1) 43) 0 = cML_w15ProjectionD11Device7_right := by decide +kernel
private theorem rl_w15ProjectionD11Device7_right : buildRInf 19 476 200 1 = rIL_w15ProjectionD11Device7_right := by decide +kernel
private theorem w15ProjectionD11Device7_right_0 : pluckerChunk 145 43 43 16 188 19 21 cML_w15ProjectionD11Device7_right rIL_w15ProjectionD11Device7_right 476 26 205 0 0 = (198611, 4337304) := by decide +kernel
private theorem w15ProjectionD11Device7_right_1 : pluckerChunk 145 43 43 16 188 19 21 cML_w15ProjectionD11Device7_right rIL_w15ProjectionD11Device7_right 476 26 179 198611 4337304 = (1183609, 30133939) := by decide +kernel
private theorem w15ProjectionD11Device7_right_2 : pluckerChunk 145 43 43 16 188 19 21 cML_w15ProjectionD11Device7_right rIL_w15ProjectionD11Device7_right 476 26 153 1183609 30133939 = (2147221, 74705375) := by decide +kernel
private theorem w15ProjectionD11Device7_right_3 : pluckerChunk 145 43 43 16 188 19 21 cML_w15ProjectionD11Device7_right rIL_w15ProjectionD11Device7_right 476 26 127 2147221 74705375 = (2789057, 120957347) := by decide +kernel
private theorem w15ProjectionD11Device7_right_4 : pluckerChunk 145 43 43 16 188 19 21 cML_w15ProjectionD11Device7_right rIL_w15ProjectionD11Device7_right 476 26 101 2789057 120957347 = (3109133, 152158503) := by decide +kernel
private theorem w15ProjectionD11Device7_right_5 : pluckerChunk 145 43 43 16 188 19 21 cML_w15ProjectionD11Device7_right rIL_w15ProjectionD11Device7_right 476 26 75 3109133 152158503 = (3157100, 157933205) := by decide +kernel
private theorem w15ProjectionD11Device7_right_6 : pluckerChunk 145 43 43 16 188 19 21 cML_w15ProjectionD11Device7_right rIL_w15ProjectionD11Device7_right 476 26 49 3157100 157933205 = (3157100, 157933205) := by decide +kernel
private theorem w15ProjectionD11Device7_right_7 : pluckerChunk 145 43 43 16 188 19 21 cML_w15ProjectionD11Device7_right rIL_w15ProjectionD11Device7_right 476 26 23 3157100 157933205 = (3157100, 157933205) := by decide +kernel
private theorem w15ProjectionD11Device7_right_8 : pluckerChunk 145 43 43 16 188 19 21 cML_w15ProjectionD11Device7_right rIL_w15ProjectionD11Device7_right 476 23 0 3157100 157933205 = (3157100, 157933205) := by decide +kernel
private theorem w15ProjectionD11Device7_right : pluckerUGFast 145 43 43 16 188 19 = (3157100, 157933205) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device7_right root_w15ProjectionD11Device7_right cm_w15ProjectionD11Device7_right rl_w15ProjectionD11Device7_right
  rw [show 43 + 188 = 26 + 205 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device7_right_0]
  rw [show 205 = 26 + 179 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device7_right_1]
  rw [show 179 = 26 + 153 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device7_right_2]
  rw [show 153 = 26 + 127 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device7_right_3]
  rw [show 127 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device7_right_4]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device7_right_5]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device7_right_6]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device7_right_7]
  exact w15ProjectionD11Device7_right_8
private def cML_w15ProjectionD11Device7_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 272, 289, 306, 323, 340, 356, 371, 385, 398, 410, 421, 431, 440, 448, 455, 461, 466, 470, 473, 475]
private def rIL_w15ProjectionD11Device7_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462]
private theorem cMF_w15ProjectionD11Device7_left : cFastB 43 43 16 188 43 43 = 476 := by decide +kernel
private theorem root_w15ProjectionD11Device7_left : Nat.sqrt 476 = 21 := by decide +kernel
private theorem cm_w15ProjectionD11Device7_left : buildCMid 43 43 16 188 (nmin (145 + 1) 43) 0 = cML_w15ProjectionD11Device7_left := by decide +kernel
private theorem rl_w15ProjectionD11Device7_left : buildRInf 16 476 200 1 = rIL_w15ProjectionD11Device7_left := by decide +kernel
private theorem w15ProjectionD11Device7_left_0 : pluckerChunk 145 43 43 16 188 16 21 cML_w15ProjectionD11Device7_left rIL_w15ProjectionD11Device7_left 476 26 205 0 0 = (203798, 3839058) := by decide +kernel
private theorem w15ProjectionD11Device7_left_1 : pluckerChunk 145 43 43 16 188 16 21 cML_w15ProjectionD11Device7_left rIL_w15ProjectionD11Device7_left 476 26 179 203798 3839058 = (1218751, 27318284) := by decide +kernel
private theorem w15ProjectionD11Device7_left_2 : pluckerChunk 145 43 43 16 188 16 21 cML_w15ProjectionD11Device7_left rIL_w15ProjectionD11Device7_left 476 26 153 1218751 27318284 = (2222065, 70506598) := by decide +kernel
private theorem w15ProjectionD11Device7_left_3 : pluckerChunk 145 43 43 16 188 16 21 cML_w15ProjectionD11Device7_left rIL_w15ProjectionD11Device7_left 476 26 127 2222065 70506598 = (2903603, 117439952) := by decide +kernel
private theorem w15ProjectionD11Device7_left_4 : pluckerChunk 145 43 43 16 188 16 21 cML_w15ProjectionD11Device7_left rIL_w15ProjectionD11Device7_left 476 26 101 2903603 117439952 = (3263365, 151385936) := by decide +kernel
private theorem w15ProjectionD11Device7_left_5 : pluckerChunk 145 43 43 16 188 16 21 cML_w15ProjectionD11Device7_left rIL_w15ProjectionD11Device7_left 476 26 75 3263365 151385936 = (3334071, 159702663) := by decide +kernel
private theorem w15ProjectionD11Device7_left_6 : pluckerChunk 145 43 43 16 188 16 21 cML_w15ProjectionD11Device7_left rIL_w15ProjectionD11Device7_left 476 26 49 3334071 159702663 = (3334071, 159702663) := by decide +kernel
private theorem w15ProjectionD11Device7_left_7 : pluckerChunk 145 43 43 16 188 16 21 cML_w15ProjectionD11Device7_left rIL_w15ProjectionD11Device7_left 476 26 23 3334071 159702663 = (3334071, 159702663) := by decide +kernel
private theorem w15ProjectionD11Device7_left_8 : pluckerChunk 145 43 43 16 188 16 21 cML_w15ProjectionD11Device7_left rIL_w15ProjectionD11Device7_left 476 23 0 3334071 159702663 = (3334071, 159702663) := by decide +kernel
private theorem w15ProjectionD11Device7_left : pluckerUGFast 145 43 43 16 188 16 = (3334071, 159702663) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device7_left root_w15ProjectionD11Device7_left cm_w15ProjectionD11Device7_left rl_w15ProjectionD11Device7_left
  rw [show 43 + 188 = 26 + 205 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device7_left_0]
  rw [show 205 = 26 + 179 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device7_left_1]
  rw [show 179 = 26 + 153 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device7_left_2]
  rw [show 153 = 26 + 127 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device7_left_3]
  rw [show 127 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device7_left_4]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device7_left_5]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device7_left_6]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device7_left_7]
  exact w15ProjectionD11Device7_left_8
theorem w15ProjectionD11Device7_ok : proved 2341 2600 w15ProjectionD11Device7 := by
  change skewCheck 2341 2600 8500000 16 ⟨106,145,43,43,16,19,243⟩ = true
  exact skewCheck_of_vals w15ProjectionD11Device7_count w15ProjectionD11Device7_rank w15ProjectionD11Device7_left w15ProjectionD11Device7_right (by decide +kernel)

def w15ProjectionD11Device8 : Device := ⟨⟨106,145,43,43,16,14,168⟩, 8500000, 16⟩
private theorem w15ProjectionD11Device8_count : triStatsFast 145 43 43 16 = (59262, 4912320, 1604154) := by decide +kernel
private theorem w15ProjectionD11Device8_rank_0 : triRankChunk 106 43 43 16 70 76 0 = 321613 := by decide +kernel
private theorem w15ProjectionD11Device8_rank_1 : triRankChunk 106 43 43 16 70 6 321613 = 1835874 := by decide +kernel
private theorem w15ProjectionD11Device8_rank_2 : triRankChunk 106 43 43 16 6 0 1835874 = 1841600 := by decide +kernel
private theorem w15ProjectionD11Device8_rank : triRankFastB 106 145 43 43 16 = 1841600 := by
  apply triRankFastB_of_chunk
  rw [show 145 + 1 = 70 + 76 by decide, triRankChunk_add, Nat.zero_add, w15ProjectionD11Device8_rank_0]
  rw [show 76 = 70 + 6 by decide, triRankChunk_add, Nat.zero_add, w15ProjectionD11Device8_rank_1]
  exact w15ProjectionD11Device8_rank_2
private def cML_w15ProjectionD11Device8_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 272, 289, 306, 323, 340, 356, 371, 385, 398, 410, 421, 431, 440, 448, 455, 461, 466, 470, 473, 475]
private def rIL_w15ProjectionD11Device8_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469]
private theorem cMF_w15ProjectionD11Device8_right : cFastB 43 43 16 188 43 43 = 476 := by decide +kernel
private theorem root_w15ProjectionD11Device8_right : Nat.sqrt 476 = 21 := by decide +kernel
private theorem cm_w15ProjectionD11Device8_right : buildCMid 43 43 16 188 (nmin (145 + 1) 43) 0 = cML_w15ProjectionD11Device8_right := by decide +kernel
private theorem rl_w15ProjectionD11Device8_right : buildRInf 14 476 200 1 = rIL_w15ProjectionD11Device8_right := by decide +kernel
private theorem w15ProjectionD11Device8_right_0 : pluckerChunk 145 43 43 16 188 14 21 cML_w15ProjectionD11Device8_right rIL_w15ProjectionD11Device8_right 476 26 205 0 0 = (207256, 3489604) := by decide +kernel
private theorem w15ProjectionD11Device8_right_1 : pluckerChunk 145 43 43 16 188 14 21 cML_w15ProjectionD11Device8_right rIL_w15ProjectionD11Device8_right 476 26 179 207256 3489604 = (1242391, 25305537) := by decide +kernel
private theorem w15ProjectionD11Device8_right_2 : pluckerChunk 145 43 43 16 188 14 21 cML_w15ProjectionD11Device8_right rIL_w15ProjectionD11Device8_right 476 26 153 1242391 25305537 = (2273770, 67353952) := by decide +kernel
private theorem w15ProjectionD11Device8_right_3 : pluckerChunk 145 43 43 16 188 14 21 cML_w15ProjectionD11Device8_right rIL_w15ProjectionD11Device8_right 476 26 127 2273770 67353952 = (2983388, 114606430) := by decide +kernel
private theorem w15ProjectionD11Device8_right_4 : pluckerChunk 145 43 43 16 188 14 21 cML_w15ProjectionD11Device8_right rIL_w15ProjectionD11Device8_right 476 26 101 2983388 114606430 = (3371230, 150331750) := by decide +kernel
private theorem w15ProjectionD11Device8_right_5 : pluckerChunk 145 43 43 16 188 14 21 cML_w15ProjectionD11Device8_right rIL_w15ProjectionD11Device8_right 476 26 75 3371230 150331750 = (3461215, 160743546) := by decide +kernel
private theorem w15ProjectionD11Device8_right_6 : pluckerChunk 145 43 43 16 188 14 21 cML_w15ProjectionD11Device8_right rIL_w15ProjectionD11Device8_right 476 26 49 3461215 160743546 = (3461264, 160750495) := by decide +kernel
private theorem w15ProjectionD11Device8_right_7 : pluckerChunk 145 43 43 16 188 14 21 cML_w15ProjectionD11Device8_right rIL_w15ProjectionD11Device8_right 476 26 23 3461264 160750495 = (3461264, 160750495) := by decide +kernel
private theorem w15ProjectionD11Device8_right_8 : pluckerChunk 145 43 43 16 188 14 21 cML_w15ProjectionD11Device8_right rIL_w15ProjectionD11Device8_right 476 23 0 3461264 160750495 = (3461264, 160750495) := by decide +kernel
private theorem w15ProjectionD11Device8_right : pluckerUGFast 145 43 43 16 188 14 = (3461264, 160750495) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device8_right root_w15ProjectionD11Device8_right cm_w15ProjectionD11Device8_right rl_w15ProjectionD11Device8_right
  rw [show 43 + 188 = 26 + 205 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device8_right_0]
  rw [show 205 = 26 + 179 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device8_right_1]
  rw [show 179 = 26 + 153 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device8_right_2]
  rw [show 153 = 26 + 127 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device8_right_3]
  rw [show 127 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device8_right_4]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device8_right_5]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device8_right_6]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device8_right_7]
  exact w15ProjectionD11Device8_right_8
private def cML_w15ProjectionD11Device8_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 272, 289, 306, 323, 340, 356, 371, 385, 398, 410, 421, 431, 440, 448, 455, 461, 466, 470, 473, 475]
private def rIL_w15ProjectionD11Device8_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462]
private theorem cMF_w15ProjectionD11Device8_left : cFastB 43 43 16 188 43 43 = 476 := by decide +kernel
private theorem root_w15ProjectionD11Device8_left : Nat.sqrt 476 = 21 := by decide +kernel
private theorem cm_w15ProjectionD11Device8_left : buildCMid 43 43 16 188 (nmin (145 + 1) 43) 0 = cML_w15ProjectionD11Device8_left := by decide +kernel
private theorem rl_w15ProjectionD11Device8_left : buildRInf 16 476 200 1 = rIL_w15ProjectionD11Device8_left := by decide +kernel
private theorem w15ProjectionD11Device8_left_0 : pluckerChunk 145 43 43 16 188 16 21 cML_w15ProjectionD11Device8_left rIL_w15ProjectionD11Device8_left 476 26 205 0 0 = (203798, 3839058) := by decide +kernel
private theorem w15ProjectionD11Device8_left_1 : pluckerChunk 145 43 43 16 188 16 21 cML_w15ProjectionD11Device8_left rIL_w15ProjectionD11Device8_left 476 26 179 203798 3839058 = (1218751, 27318284) := by decide +kernel
private theorem w15ProjectionD11Device8_left_2 : pluckerChunk 145 43 43 16 188 16 21 cML_w15ProjectionD11Device8_left rIL_w15ProjectionD11Device8_left 476 26 153 1218751 27318284 = (2222065, 70506598) := by decide +kernel
private theorem w15ProjectionD11Device8_left_3 : pluckerChunk 145 43 43 16 188 16 21 cML_w15ProjectionD11Device8_left rIL_w15ProjectionD11Device8_left 476 26 127 2222065 70506598 = (2903603, 117439952) := by decide +kernel
private theorem w15ProjectionD11Device8_left_4 : pluckerChunk 145 43 43 16 188 16 21 cML_w15ProjectionD11Device8_left rIL_w15ProjectionD11Device8_left 476 26 101 2903603 117439952 = (3263365, 151385936) := by decide +kernel
private theorem w15ProjectionD11Device8_left_5 : pluckerChunk 145 43 43 16 188 16 21 cML_w15ProjectionD11Device8_left rIL_w15ProjectionD11Device8_left 476 26 75 3263365 151385936 = (3334071, 159702663) := by decide +kernel
private theorem w15ProjectionD11Device8_left_6 : pluckerChunk 145 43 43 16 188 16 21 cML_w15ProjectionD11Device8_left rIL_w15ProjectionD11Device8_left 476 26 49 3334071 159702663 = (3334071, 159702663) := by decide +kernel
private theorem w15ProjectionD11Device8_left_7 : pluckerChunk 145 43 43 16 188 16 21 cML_w15ProjectionD11Device8_left rIL_w15ProjectionD11Device8_left 476 26 23 3334071 159702663 = (3334071, 159702663) := by decide +kernel
private theorem w15ProjectionD11Device8_left_8 : pluckerChunk 145 43 43 16 188 16 21 cML_w15ProjectionD11Device8_left rIL_w15ProjectionD11Device8_left 476 23 0 3334071 159702663 = (3334071, 159702663) := by decide +kernel
private theorem w15ProjectionD11Device8_left : pluckerUGFast 145 43 43 16 188 16 = (3334071, 159702663) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device8_left root_w15ProjectionD11Device8_left cm_w15ProjectionD11Device8_left rl_w15ProjectionD11Device8_left
  rw [show 43 + 188 = 26 + 205 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device8_left_0]
  rw [show 205 = 26 + 179 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device8_left_1]
  rw [show 179 = 26 + 153 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device8_left_2]
  rw [show 153 = 26 + 127 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device8_left_3]
  rw [show 127 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device8_left_4]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device8_left_5]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device8_left_6]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device8_left_7]
  exact w15ProjectionD11Device8_left_8
theorem w15ProjectionD11Device8_ok : proved 2341 2600 w15ProjectionD11Device8 := by
  change skewCheck 2341 2600 8500000 16 ⟨106,145,43,43,16,14,168⟩ = true
  exact skewCheck_of_vals w15ProjectionD11Device8_count w15ProjectionD11Device8_rank w15ProjectionD11Device8_left w15ProjectionD11Device8_right (by decide +kernel)

def w15ProjectionD11Device9 : Device := ⟨⟨69,94,28,28,10,3,124⟩, 8500000, 10⟩
private theorem w15ProjectionD11Device9_count : triStatsFast 94 28 28 10 = (16929, 909986, 295471) := by decide +kernel
private theorem w15ProjectionD11Device9_rank_0 : triRankChunk 69 28 28 10 70 25 0 = 226161 := by decide +kernel
private theorem w15ProjectionD11Device9_rank_1 : triRankChunk 69 28 28 10 25 0 226161 = 345726 := by decide +kernel
private theorem w15ProjectionD11Device9_rank : triRankFastB 69 94 28 28 10 = 345726 := by
  apply triRankFastB_of_chunk
  rw [show 94 + 1 = 70 + 25 by decide, triRankChunk_add, Nat.zero_add, w15ProjectionD11Device9_rank_0]
  exact w15ProjectionD11Device9_rank_1
private def cML_w15ProjectionD11Device9_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 143, 154, 164, 173, 181, 188, 194, 199, 203, 206, 208]
private def rIL_w15ProjectionD11Device9_right : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207]
private theorem cMF_w15ProjectionD11Device9_right : cFastB 28 28 10 122 28 28 = 209 := by decide +kernel
private theorem root_w15ProjectionD11Device9_right : Nat.sqrt 209 = 14 := by decide +kernel
private theorem cm_w15ProjectionD11Device9_right : buildCMid 28 28 10 122 (nmin (94 + 1) 28) 0 = cML_w15ProjectionD11Device9_right := by decide +kernel
private theorem rl_w15ProjectionD11Device9_right : buildRInf 3 209 200 1 = rIL_w15ProjectionD11Device9_right := by decide +kernel
private theorem w15ProjectionD11Device9_right_0 : pluckerChunk 94 28 28 10 122 3 14 cML_w15ProjectionD11Device9_right rIL_w15ProjectionD11Device9_right 209 26 124 0 0 = (137021, 807205) := by decide +kernel
private theorem w15ProjectionD11Device9_right_1 : pluckerChunk 94 28 28 10 122 3 14 cML_w15ProjectionD11Device9_right rIL_w15ProjectionD11Device9_right 209 26 98 137021 807205 = (489586, 6181089) := by decide +kernel
private theorem w15ProjectionD11Device9_right_2 : pluckerChunk 94 28 28 10 122 3 14 cML_w15ProjectionD11Device9_right rIL_w15ProjectionD11Device9_right 209 26 72 489586 6181089 = (708753, 14800999) := by decide +kernel
private theorem w15ProjectionD11Device9_right_3 : pluckerChunk 94 28 28 10 122 3 14 cML_w15ProjectionD11Device9_right rIL_w15ProjectionD11Device9_right 209 26 46 708753 14800999 = (788091, 19812238) := by decide +kernel
private theorem w15ProjectionD11Device9_right_4 : pluckerChunk 94 28 28 10 122 3 14 cML_w15ProjectionD11Device9_right rIL_w15ProjectionD11Device9_right 209 26 20 788091 19812238 = (790476, 20011337) := by decide +kernel
private theorem w15ProjectionD11Device9_right_5 : pluckerChunk 94 28 28 10 122 3 14 cML_w15ProjectionD11Device9_right rIL_w15ProjectionD11Device9_right 209 20 0 790476 20011337 = (790476, 20011337) := by decide +kernel
private theorem w15ProjectionD11Device9_right : pluckerUGFast 94 28 28 10 122 3 = (790476, 20011337) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device9_right root_w15ProjectionD11Device9_right cm_w15ProjectionD11Device9_right rl_w15ProjectionD11Device9_right
  rw [show 28 + 122 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device9_right_0]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device9_right_1]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device9_right_2]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device9_right_3]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device9_right_4]
  exact w15ProjectionD11Device9_right_5
private def cML_w15ProjectionD11Device9_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 143, 154, 164, 173, 181, 188, 194, 199, 203, 206, 208]
private def rIL_w15ProjectionD11Device9_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196]
private theorem cMF_w15ProjectionD11Device9_left : cFastB 28 28 10 122 28 28 = 209 := by decide +kernel
private theorem root_w15ProjectionD11Device9_left : Nat.sqrt 209 = 14 := by decide +kernel
private theorem cm_w15ProjectionD11Device9_left : buildCMid 28 28 10 122 (nmin (94 + 1) 28) 0 = cML_w15ProjectionD11Device9_left := by decide +kernel
private theorem rl_w15ProjectionD11Device9_left : buildRInf 10 209 200 1 = rIL_w15ProjectionD11Device9_left := by decide +kernel
private theorem w15ProjectionD11Device9_left_0 : pluckerChunk 94 28 28 10 122 10 14 cML_w15ProjectionD11Device9_left rIL_w15ProjectionD11Device9_left 209 26 124 0 0 = (125007, 1612048) := by decide +kernel
private theorem w15ProjectionD11Device9_left_1 : pluckerChunk 94 28 28 10 122 10 14 cML_w15ProjectionD11Device9_left rIL_w15ProjectionD11Device9_left 209 26 98 125007 1612048 = (428619, 8923815) := by decide +kernel
private theorem w15ProjectionD11Device9_left_2 : pluckerChunk 94 28 28 10 122 10 14 cML_w15ProjectionD11Device9_left rIL_w15ProjectionD11Device9_left 209 26 72 428619 8923815 = (593550, 17032071) := by decide +kernel
private theorem w15ProjectionD11Device9_left_3 : pluckerChunk 94 28 28 10 122 10 14 cML_w15ProjectionD11Device9_left rIL_w15ProjectionD11Device9_left 209 26 46 593550 17032071 = (626829, 19401732) := by decide +kernel
private theorem w15ProjectionD11Device9_left_4 : pluckerChunk 94 28 28 10 122 10 14 cML_w15ProjectionD11Device9_left rIL_w15ProjectionD11Device9_left 209 26 20 626829 19401732 = (626829, 19401732) := by decide +kernel
private theorem w15ProjectionD11Device9_left_5 : pluckerChunk 94 28 28 10 122 10 14 cML_w15ProjectionD11Device9_left rIL_w15ProjectionD11Device9_left 209 20 0 626829 19401732 = (626829, 19401732) := by decide +kernel
private theorem w15ProjectionD11Device9_left : pluckerUGFast 94 28 28 10 122 10 = (626829, 19401732) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device9_left root_w15ProjectionD11Device9_left cm_w15ProjectionD11Device9_left rl_w15ProjectionD11Device9_left
  rw [show 28 + 122 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device9_left_0]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device9_left_1]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device9_left_2]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device9_left_3]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device9_left_4]
  exact w15ProjectionD11Device9_left_5
theorem w15ProjectionD11Device9_ok : proved 2341 2600 w15ProjectionD11Device9 := by
  change skewCheck 2341 2600 8500000 10 ⟨69,94,28,28,10,3,124⟩ = true
  exact skewCheck_of_vals w15ProjectionD11Device9_count w15ProjectionD11Device9_rank w15ProjectionD11Device9_left w15ProjectionD11Device9_right (by decide +kernel)

def w15ProjectionD11Device10 : Device := ⟨⟨65,89,26,26,9,1,96⟩, 8500000, 9⟩
private theorem w15ProjectionD11Device10_count : triStatsFast 89 26 26 9 = (13860, 703695, 223515) := by decide +kernel
private theorem w15ProjectionD11Device10_rank_0 : triRankChunk 65 26 26 9 70 20 0 = 198654 := by decide +kernel
private theorem w15ProjectionD11Device10_rank_1 : triRankChunk 65 26 26 9 20 0 198654 = 266009 := by decide +kernel
private theorem w15ProjectionD11Device10_rank : triRankFastB 65 89 26 26 9 = 266009 := by
  apply triRankFastB_of_chunk
  rw [show 89 + 1 = 70 + 20 by decide, triRankChunk_add, Nat.zero_add, w15ProjectionD11Device10_rank_0]
  exact w15ProjectionD11Device10_rank_1
private def cML_w15ProjectionD11Device10_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 125, 135, 144, 152, 159, 165, 170, 174, 177, 179]
private def rIL_w15ProjectionD11Device10_right : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179]
private theorem cMF_w15ProjectionD11Device10_right : cFastB 26 26 9 115 26 26 = 180 := by decide +kernel
private theorem root_w15ProjectionD11Device10_right : Nat.sqrt 180 = 13 := by decide +kernel
private theorem cm_w15ProjectionD11Device10_right : buildCMid 26 26 9 115 (nmin (89 + 1) 26) 0 = cML_w15ProjectionD11Device10_right := by decide +kernel
private theorem rl_w15ProjectionD11Device10_right : buildRInf 1 180 200 1 = rIL_w15ProjectionD11Device10_right := by decide +kernel
private theorem w15ProjectionD11Device10_right_0 : pluckerChunk 89 26 26 9 115 1 13 cML_w15ProjectionD11Device10_right rIL_w15ProjectionD11Device10_right 180 26 115 0 0 = (130251, 511398) := by decide +kernel
private theorem w15ProjectionD11Device10_right_1 : pluckerChunk 89 26 26 9 115 1 13 cML_w15ProjectionD11Device10_right rIL_w15ProjectionD11Device10_right 180 26 89 130251 511398 = (425256, 4468355) := by decide +kernel
private theorem w15ProjectionD11Device10_right_2 : pluckerChunk 89 26 26 9 115 1 13 cML_w15ProjectionD11Device10_right rIL_w15ProjectionD11Device10_right 180 26 63 425256 4468355 = (604552, 11137017) := by decide +kernel
private theorem w15ProjectionD11Device10_right_3 : pluckerChunk 89 26 26 9 115 1 13 cML_w15ProjectionD11Device10_right rIL_w15ProjectionD11Device10_right 180 26 37 604552 11137017 = (664444, 14767305) := by decide +kernel
private theorem w15ProjectionD11Device10_right_4 : pluckerChunk 89 26 26 9 115 1 13 cML_w15ProjectionD11Device10_right rIL_w15ProjectionD11Device10_right 180 26 11 664444 14767305 = (665526, 14854609) := by decide +kernel
private theorem w15ProjectionD11Device10_right_5 : pluckerChunk 89 26 26 9 115 1 13 cML_w15ProjectionD11Device10_right rIL_w15ProjectionD11Device10_right 180 11 0 665526 14854609 = (665526, 14854609) := by decide +kernel
private theorem w15ProjectionD11Device10_right : pluckerUGFast 89 26 26 9 115 1 = (665526, 14854609) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device10_right root_w15ProjectionD11Device10_right cm_w15ProjectionD11Device10_right rl_w15ProjectionD11Device10_right
  rw [show 26 + 115 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device10_right_0]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device10_right_1]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device10_right_2]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device10_right_3]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device10_right_4]
  exact w15ProjectionD11Device10_right_5
private def cML_w15ProjectionD11Device10_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 125, 135, 144, 152, 159, 165, 170, 174, 177, 179]
private def rIL_w15ProjectionD11Device10_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171]
private theorem cMF_w15ProjectionD11Device10_left : cFastB 26 26 9 115 26 26 = 180 := by decide +kernel
private theorem root_w15ProjectionD11Device10_left : Nat.sqrt 180 = 13 := by decide +kernel
private theorem cm_w15ProjectionD11Device10_left : buildCMid 26 26 9 115 (nmin (89 + 1) 26) 0 = cML_w15ProjectionD11Device10_left := by decide +kernel
private theorem rl_w15ProjectionD11Device10_left : buildRInf 9 180 200 1 = rIL_w15ProjectionD11Device10_left := by decide +kernel
private theorem w15ProjectionD11Device10_left_0 : pluckerChunk 89 26 26 9 115 9 13 cML_w15ProjectionD11Device10_left rIL_w15ProjectionD11Device10_left 180 26 115 0 0 = (116640, 1395140) := by decide +kernel
private theorem w15ProjectionD11Device10_left_1 : pluckerChunk 89 26 26 9 115 9 13 cML_w15ProjectionD11Device10_left rIL_w15ProjectionD11Device10_left 180 26 89 116640 1395140 = (357873, 7320984) := by decide +kernel
private theorem w15ProjectionD11Device10_left_2 : pluckerChunk 89 26 26 9 115 9 13 cML_w15ProjectionD11Device10_left rIL_w15ProjectionD11Device10_left 180 26 63 357873 7320984 = (477525, 13257798) := by decide +kernel
private theorem w15ProjectionD11Device10_left_3 : pluckerChunk 89 26 26 9 115 9 13 cML_w15ProjectionD11Device10_left rIL_w15ProjectionD11Device10_left 180 26 37 477525 13257798 = (493107, 14359063) := by decide +kernel
private theorem w15ProjectionD11Device10_left_4 : pluckerChunk 89 26 26 9 115 9 13 cML_w15ProjectionD11Device10_left rIL_w15ProjectionD11Device10_left 180 26 11 493107 14359063 = (493107, 14359063) := by decide +kernel
private theorem w15ProjectionD11Device10_left_5 : pluckerChunk 89 26 26 9 115 9 13 cML_w15ProjectionD11Device10_left rIL_w15ProjectionD11Device10_left 180 11 0 493107 14359063 = (493107, 14359063) := by decide +kernel
private theorem w15ProjectionD11Device10_left : pluckerUGFast 89 26 26 9 115 9 = (493107, 14359063) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device10_left root_w15ProjectionD11Device10_left cm_w15ProjectionD11Device10_left rl_w15ProjectionD11Device10_left
  rw [show 26 + 115 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device10_left_0]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device10_left_1]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device10_left_2]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device10_left_3]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device10_left_4]
  exact w15ProjectionD11Device10_left_5
theorem w15ProjectionD11Device10_ok : proved 2341 2600 w15ProjectionD11Device10 := by
  change skewCheck 2341 2600 8500000 9 ⟨65,89,26,26,9,1,96⟩ = true
  exact skewCheck_of_vals w15ProjectionD11Device10_count w15ProjectionD11Device10_rank w15ProjectionD11Device10_left w15ProjectionD11Device10_right (by decide +kernel)

def w15ProjectionD11Device11 : Device := ⟨⟨108,148,42,42,17,25,502⟩, 25000000, 17⟩
private theorem w15ProjectionD11Device11_count : triStatsFast 148 42 42 17 = (59904, 5042427, 1604214) := by decide +kernel
private theorem w15ProjectionD11Device11_rank_0 : triRankChunk 108 42 42 17 70 79 0 = 297301 := by decide +kernel
private theorem w15ProjectionD11Device11_rank_1 : triRankChunk 108 42 42 17 70 9 297301 = 1888451 := by decide +kernel
private theorem w15ProjectionD11Device11_rank_2 : triRankChunk 108 42 42 17 9 0 1888451 = 1905281 := by decide +kernel
private theorem w15ProjectionD11Device11_rank : triRankFastB 108 148 42 42 17 = 1905281 := by
  apply triRankFastB_of_chunk
  rw [show 148 + 1 = 70 + 79 by decide, triRankChunk_add, Nat.zero_add, w15ProjectionD11Device11_rank_0]
  rw [show 79 = 70 + 9 by decide, triRankChunk_add, Nat.zero_add, w15ProjectionD11Device11_rank_1]
  exact w15ProjectionD11Device11_rank_2
private def cML_w15ProjectionD11Device11_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 315, 332, 348, 363, 377, 390, 402, 413, 423, 432, 440, 447, 453, 458, 462, 465, 467]
private def rIL_w15ProjectionD11Device11_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432]
private theorem cMF_w15ProjectionD11Device11_right : cFastB 42 42 17 190 42 42 = 468 := by decide +kernel
private theorem root_w15ProjectionD11Device11_right : Nat.sqrt 468 = 21 := by decide +kernel
private theorem cm_w15ProjectionD11Device11_right : buildCMid 42 42 17 190 (nmin (148 + 1) 42) 0 = cML_w15ProjectionD11Device11_right := by decide +kernel
private theorem rl_w15ProjectionD11Device11_right : buildRInf 25 468 200 1 = rIL_w15ProjectionD11Device11_right := by decide +kernel
private theorem w15ProjectionD11Device11_right_0 : pluckerChunk 148 42 42 17 190 25 21 cML_w15ProjectionD11Device11_right rIL_w15ProjectionD11Device11_right 468 26 206 0 0 = (193424, 5384700) := by decide +kernel
private theorem w15ProjectionD11Device11_right_1 : pluckerChunk 148 42 42 17 190 25 21 cML_w15ProjectionD11Device11_right rIL_w15ProjectionD11Device11_right 468 26 180 193424 5384700 = (1146398, 36248577) := by decide +kernel
private theorem w15ProjectionD11Device11_right_2 : pluckerChunk 148 42 42 17 190 25 21 cML_w15ProjectionD11Device11_right rIL_w15ProjectionD11Device11_right 468 26 154 1146398 36248577 = (2054630, 84320523) := by decide +kernel
private theorem w15ProjectionD11Device11_right_3 : pluckerChunk 148 42 42 17 190 25 21 cML_w15ProjectionD11Device11_right rIL_w15ProjectionD11Device11_right 468 26 128 2054630 84320523 = (2646494, 130899861) := by decide +kernel
private theorem w15ProjectionD11Device11_right_4 : pluckerChunk 148 42 42 17 190 25 21 cML_w15ProjectionD11Device11_right rIL_w15ProjectionD11Device11_right 468 26 102 2646494 130899861 = (2922140, 159550757) := by decide +kernel
private theorem w15ProjectionD11Device11_right_5 : pluckerChunk 148 42 42 17 190 25 21 cML_w15ProjectionD11Device11_right rIL_w15ProjectionD11Device11_right 468 26 76 2922140 159550757 = (2951804, 163301611) := by decide +kernel
private theorem w15ProjectionD11Device11_right_6 : pluckerChunk 148 42 42 17 190 25 21 cML_w15ProjectionD11Device11_right rIL_w15ProjectionD11Device11_right 468 26 50 2951804 163301611 = (2951804, 163301611) := by decide +kernel
private theorem w15ProjectionD11Device11_right_7 : pluckerChunk 148 42 42 17 190 25 21 cML_w15ProjectionD11Device11_right rIL_w15ProjectionD11Device11_right 468 26 24 2951804 163301611 = (2951804, 163301611) := by decide +kernel
private theorem w15ProjectionD11Device11_right_8 : pluckerChunk 148 42 42 17 190 25 21 cML_w15ProjectionD11Device11_right rIL_w15ProjectionD11Device11_right 468 24 0 2951804 163301611 = (2951804, 163301611) := by decide +kernel
private theorem w15ProjectionD11Device11_right : pluckerUGFast 148 42 42 17 190 25 = (2951804, 163301611) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device11_right root_w15ProjectionD11Device11_right cm_w15ProjectionD11Device11_right rl_w15ProjectionD11Device11_right
  rw [show 42 + 190 = 26 + 206 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device11_right_0]
  rw [show 206 = 26 + 180 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device11_right_1]
  rw [show 180 = 26 + 154 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device11_right_2]
  rw [show 154 = 26 + 128 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device11_right_3]
  rw [show 128 = 26 + 102 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device11_right_4]
  rw [show 102 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device11_right_5]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device11_right_6]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device11_right_7]
  exact w15ProjectionD11Device11_right_8
private def cML_w15ProjectionD11Device11_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 315, 332, 348, 363, 377, 390, 402, 413, 423, 432, 440, 447, 453, 458, 462, 465, 467]
private def rIL_w15ProjectionD11Device11_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441]
private theorem cMF_w15ProjectionD11Device11_left : cFastB 42 42 17 190 42 42 = 468 := by decide +kernel
private theorem root_w15ProjectionD11Device11_left : Nat.sqrt 468 = 21 := by decide +kernel
private theorem cm_w15ProjectionD11Device11_left : buildCMid 42 42 17 190 (nmin (148 + 1) 42) 0 = cML_w15ProjectionD11Device11_left := by decide +kernel
private theorem rl_w15ProjectionD11Device11_left : buildRInf 17 468 200 1 = rIL_w15ProjectionD11Device11_left := by decide +kernel
private theorem w15ProjectionD11Device11_left_0 : pluckerChunk 148 42 42 17 190 17 21 cML_w15ProjectionD11Device11_left rIL_w15ProjectionD11Device11_left 468 26 206 0 0 = (207256, 4111372) := by decide +kernel
private theorem w15ProjectionD11Device11_left_1 : pluckerChunk 148 42 42 17 190 17 21 cML_w15ProjectionD11Device11_left rIL_w15ProjectionD11Device11_left 468 26 180 207256 4111372 = (1239026, 29206773) := by decide +kernel
private theorem w15ProjectionD11Device11_left_2 : pluckerChunk 148 42 42 17 190 17 21 cML_w15ProjectionD11Device11_left rIL_w15ProjectionD11Device11_left 468 26 154 1239026 29206773 = (2246760, 74332295) := by decide +kernel
private theorem w15ProjectionD11Device11_left_3 : pluckerChunk 148 42 42 17 190 17 21 cML_w15ProjectionD11Device11_left rIL_w15ProjectionD11Device11_left 468 26 128 2246760 74332295 = (2938126, 123139313) := by decide +kernel
private theorem w15ProjectionD11Device11_left_4 : pluckerChunk 148 42 42 17 190 17 21 cML_w15ProjectionD11Device11_left rIL_w15ProjectionD11Device11_left 468 26 102 2938126 123139313 = (3313124, 159176685) := by decide +kernel
private theorem w15ProjectionD11Device11_left_5 : pluckerChunk 148 42 42 17 190 17 21 cML_w15ProjectionD11Device11_left rIL_w15ProjectionD11Device11_left 468 26 76 3313124 159176685 = (3396042, 169082455) := by decide +kernel
private theorem w15ProjectionD11Device11_left_6 : pluckerChunk 148 42 42 17 190 17 21 cML_w15ProjectionD11Device11_left rIL_w15ProjectionD11Device11_left 468 26 50 3396042 169082455 = (3396042, 169082455) := by decide +kernel
private theorem w15ProjectionD11Device11_left_7 : pluckerChunk 148 42 42 17 190 17 21 cML_w15ProjectionD11Device11_left rIL_w15ProjectionD11Device11_left 468 26 24 3396042 169082455 = (3396042, 169082455) := by decide +kernel
private theorem w15ProjectionD11Device11_left_8 : pluckerChunk 148 42 42 17 190 17 21 cML_w15ProjectionD11Device11_left rIL_w15ProjectionD11Device11_left 468 24 0 3396042 169082455 = (3396042, 169082455) := by decide +kernel
private theorem w15ProjectionD11Device11_left : pluckerUGFast 148 42 42 17 190 17 = (3396042, 169082455) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device11_left root_w15ProjectionD11Device11_left cm_w15ProjectionD11Device11_left rl_w15ProjectionD11Device11_left
  rw [show 42 + 190 = 26 + 206 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device11_left_0]
  rw [show 206 = 26 + 180 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device11_left_1]
  rw [show 180 = 26 + 154 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device11_left_2]
  rw [show 154 = 26 + 128 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device11_left_3]
  rw [show 128 = 26 + 102 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device11_left_4]
  rw [show 102 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device11_left_5]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device11_left_6]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device11_left_7]
  exact w15ProjectionD11Device11_left_8
theorem w15ProjectionD11Device11_ok : proved 2341 2600 w15ProjectionD11Device11 := by
  change skewCheck 2341 2600 25000000 17 ⟨108,148,42,42,17,25,502⟩ = true
  exact skewCheck_of_vals w15ProjectionD11Device11_count w15ProjectionD11Device11_rank w15ProjectionD11Device11_left w15ProjectionD11Device11_right (by decide +kernel)

def w15ProjectionD11Device12 : Device := ⟨⟨92,126,37,37,13,16,338⟩, 8500000, 13⟩
private theorem w15ProjectionD11Device12_count : triStatsFast 126 37 37 13 = (37975, 2731750, 876120) := by decide +kernel
private theorem w15ProjectionD11Device12_rank_0 : triRankChunk 92 37 37 13 70 57 0 = 276460 := by decide +kernel
private theorem w15ProjectionD11Device12_rank_1 : triRankChunk 92 37 37 13 57 0 276460 = 1026161 := by decide +kernel
private theorem w15ProjectionD11Device12_rank : triRankFastB 92 126 37 37 13 = 1026161 := by
  apply triRankFastB_of_chunk
  rw [show 126 + 1 = 70 + 57 by decide, triRankChunk_add, Nat.zero_add, w15ProjectionD11Device12_rank_0]
  exact w15ProjectionD11Device12_rank_1
private def cML_w15ProjectionD11Device12_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 217, 231, 245, 259, 272, 284, 295, 305, 314, 322, 329, 335, 340, 344, 347, 349]
private def rIL_w15ProjectionD11Device12_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348]
private theorem cMF_w15ProjectionD11Device12_right : cFastB 37 37 13 163 37 37 = 350 := by decide +kernel
private theorem root_w15ProjectionD11Device12_right : Nat.sqrt 350 = 18 := by decide +kernel
private theorem cm_w15ProjectionD11Device12_right : buildCMid 37 37 13 163 (nmin (126 + 1) 37) 0 = cML_w15ProjectionD11Device12_right := by decide +kernel
private theorem rl_w15ProjectionD11Device12_right : buildRInf 16 350 200 1 = rIL_w15ProjectionD11Device12_right := by decide +kernel
private theorem w15ProjectionD11Device12_right_0 : pluckerChunk 126 37 37 13 163 16 18 cML_w15ProjectionD11Device12_right rIL_w15ProjectionD11Device12_right 350 26 174 0 0 = (170947, 3221007) := by decide +kernel
private theorem w15ProjectionD11Device12_right_1 : pluckerChunk 126 37 37 13 163 16 18 cML_w15ProjectionD11Device12_right rIL_w15ProjectionD11Device12_right 350 26 148 170947 3221007 = (856206, 20692737) := by decide +kernel
private theorem w15ProjectionD11Device12_right_2 : pluckerChunk 126 37 37 13 163 16 18 cML_w15ProjectionD11Device12_right rIL_w15ProjectionD11Device12_right 350 26 122 856206 20692737 = (1397292, 46902908) := by decide +kernel
private theorem w15ProjectionD11Device12_right_3 : pluckerChunk 126 37 37 13 163 16 18 cML_w15ProjectionD11Device12_right rIL_w15ProjectionD11Device12_right 350 26 96 1397292 46902908 = (1701778, 69426851) := by decide +kernel
private theorem w15ProjectionD11Device12_right_4 : pluckerChunk 126 37 37 13 163 16 18 cML_w15ProjectionD11Device12_right rIL_w15ProjectionD11Device12_right 350 26 70 1701778 69426851 = (1779659, 77013993) := by decide +kernel
private theorem w15ProjectionD11Device12_right_5 : pluckerChunk 126 37 37 13 163 16 18 cML_w15ProjectionD11Device12_right rIL_w15ProjectionD11Device12_right 350 26 44 1779659 77013993 = (1779692, 77018059) := by decide +kernel
private theorem w15ProjectionD11Device12_right_6 : pluckerChunk 126 37 37 13 163 16 18 cML_w15ProjectionD11Device12_right rIL_w15ProjectionD11Device12_right 350 26 18 1779692 77018059 = (1779692, 77018059) := by decide +kernel
private theorem w15ProjectionD11Device12_right_7 : pluckerChunk 126 37 37 13 163 16 18 cML_w15ProjectionD11Device12_right rIL_w15ProjectionD11Device12_right 350 18 0 1779692 77018059 = (1779692, 77018059) := by decide +kernel
private theorem w15ProjectionD11Device12_right : pluckerUGFast 126 37 37 13 163 16 = (1779692, 77018059) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device12_right root_w15ProjectionD11Device12_right cm_w15ProjectionD11Device12_right rl_w15ProjectionD11Device12_right
  rw [show 37 + 163 = 26 + 174 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device12_right_0]
  rw [show 174 = 26 + 148 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device12_right_1]
  rw [show 148 = 26 + 122 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device12_right_2]
  rw [show 122 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device12_right_3]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device12_right_4]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device12_right_5]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device12_right_6]
  exact w15ProjectionD11Device12_right_7
private def cML_w15ProjectionD11Device12_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 217, 231, 245, 259, 272, 284, 295, 305, 314, 322, 329, 335, 340, 344, 347, 349]
private def rIL_w15ProjectionD11Device12_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327]
private theorem cMF_w15ProjectionD11Device12_left : cFastB 37 37 13 163 37 37 = 350 := by decide +kernel
private theorem root_w15ProjectionD11Device12_left : Nat.sqrt 350 = 18 := by decide +kernel
private theorem cm_w15ProjectionD11Device12_left : buildCMid 37 37 13 163 (nmin (126 + 1) 37) 0 = cML_w15ProjectionD11Device12_left := by decide +kernel
private theorem rl_w15ProjectionD11Device12_left : buildRInf 13 350 200 1 = rIL_w15ProjectionD11Device12_left := by decide +kernel
private theorem w15ProjectionD11Device12_left_0 : pluckerChunk 126 37 37 13 163 13 18 cML_w15ProjectionD11Device12_left rIL_w15ProjectionD11Device12_left 350 26 174 0 0 = (176134, 2790192) := by decide +kernel
private theorem w15ProjectionD11Device12_left_1 : pluckerChunk 126 37 37 13 163 13 18 cML_w15ProjectionD11Device12_left rIL_w15ProjectionD11Device12_left 350 26 148 176134 2790192 = (886936, 18701168) := by decide +kernel
private theorem w15ProjectionD11Device12_left_2 : pluckerChunk 126 37 37 13 163 13 18 cML_w15ProjectionD11Device12_left rIL_w15ProjectionD11Device12_left 350 26 122 886936 18701168 = (1457532, 44496483) := by decide +kernel
private theorem w15ProjectionD11Device12_left_3 : pluckerChunk 126 37 37 13 163 13 18 cML_w15ProjectionD11Device12_left rIL_w15ProjectionD11Device12_left 350 26 96 1457532 44496483 = (1791528, 68140090) := by decide +kernel
private theorem w15ProjectionD11Device12_left_4 : pluckerChunk 126 37 37 13 163 13 18 cML_w15ProjectionD11Device12_left rIL_w15ProjectionD11Device12_left 350 26 70 1791528 68140090 = (1894139, 77862825) := by decide +kernel
private theorem w15ProjectionD11Device12_left_5 : pluckerChunk 126 37 37 13 163 13 18 cML_w15ProjectionD11Device12_left rIL_w15ProjectionD11Device12_left 350 26 44 1894139 77862825 = (1894960, 77959797) := by decide +kernel
private theorem w15ProjectionD11Device12_left_6 : pluckerChunk 126 37 37 13 163 13 18 cML_w15ProjectionD11Device12_left rIL_w15ProjectionD11Device12_left 350 26 18 1894960 77959797 = (1894960, 77959797) := by decide +kernel
private theorem w15ProjectionD11Device12_left_7 : pluckerChunk 126 37 37 13 163 13 18 cML_w15ProjectionD11Device12_left rIL_w15ProjectionD11Device12_left 350 18 0 1894960 77959797 = (1894960, 77959797) := by decide +kernel
private theorem w15ProjectionD11Device12_left : pluckerUGFast 126 37 37 13 163 13 = (1894960, 77959797) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device12_left root_w15ProjectionD11Device12_left cm_w15ProjectionD11Device12_left rl_w15ProjectionD11Device12_left
  rw [show 37 + 163 = 26 + 174 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device12_left_0]
  rw [show 174 = 26 + 148 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device12_left_1]
  rw [show 148 = 26 + 122 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device12_left_2]
  rw [show 122 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device12_left_3]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device12_left_4]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device12_left_5]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device12_left_6]
  exact w15ProjectionD11Device12_left_7
theorem w15ProjectionD11Device12_ok : proved 2341 2600 w15ProjectionD11Device12 := by
  change skewCheck 2341 2600 8500000 13 ⟨92,126,37,37,13,16,338⟩ = true
  exact skewCheck_of_vals w15ProjectionD11Device12_count w15ProjectionD11Device12_rank w15ProjectionD11Device12_left w15ProjectionD11Device12_right (by decide +kernel)


end Koala7039.Projection

end BundlePiece1

section BundlePiece2

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

def w15ProjectionD11Device13 : Device := ⟨⟨75,102,32,32,14,7,87⟩, 179, 2⟩
private theorem w15ProjectionD11Device13_count : triStatsFast 102 32 32 14 = (24795, 1455970, 507695) := by decide +kernel
private theorem w15ProjectionD11Device13_rank_0 : triRankChunk 75 32 32 14 70 33 0 = 291514 := by decide +kernel
private theorem w15ProjectionD11Device13_rank_1 : triRankChunk 75 32 32 14 33 0 291514 = 545544 := by decide +kernel
private theorem w15ProjectionD11Device13_rank : triRankFastB 75 102 32 32 14 = 545544 := by
  apply triRankFastB_of_chunk
  rw [show 102 + 1 = 70 + 33 by decide, triRankChunk_add, Nat.zero_add, w15ProjectionD11Device13_rank_0]
  exact w15ProjectionD11Device13_rank_1
private def cML_w15ProjectionD11Device13_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 194, 207, 219, 230, 240, 249, 257, 264, 270, 275, 279, 282, 284]
private def rIL_w15ProjectionD11Device13_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277]
private theorem cMF_w15ProjectionD11Device13_right : cFastB 32 32 14 134 32 32 = 285 := by decide +kernel
private theorem root_w15ProjectionD11Device13_right : Nat.sqrt 285 = 16 := by decide +kernel
private theorem cm_w15ProjectionD11Device13_right : buildCMid 32 32 14 134 (nmin (102 + 1) 32) 0 = cML_w15ProjectionD11Device13_right := by decide +kernel
private theorem rl_w15ProjectionD11Device13_right : buildRInf 7 285 200 1 = rIL_w15ProjectionD11Device13_right := by decide +kernel
private theorem w15ProjectionD11Device13_right_0 : pluckerChunk 102 32 32 14 134 7 16 cML_w15ProjectionD11Device13_right rIL_w15ProjectionD11Device13_right 285 26 140 0 0 = (145012, 1427964) := by decide +kernel
private theorem w15ProjectionD11Device13_right_1 : pluckerChunk 102 32 32 14 134 7 16 cML_w15ProjectionD11Device13_right rIL_w15ProjectionD11Device13_right 285 26 114 145012 1427964 = (636300, 10110192) := by decide +kernel
private theorem w15ProjectionD11Device13_right_2 : pluckerChunk 102 32 32 14 134 7 16 cML_w15ProjectionD11Device13_right rIL_w15ProjectionD11Device13_right 285 26 88 636300 10110192 = (966019, 23762012) := by decide +kernel
private theorem w15ProjectionD11Device13_right_3 : pluckerChunk 102 32 32 14 134 7 16 cML_w15ProjectionD11Device13_right rIL_w15ProjectionD11Device13_right 285 26 62 966019 23762012 = (1103488, 32820258) := by decide +kernel
private theorem w15ProjectionD11Device13_right_4 : pluckerChunk 102 32 32 14 134 7 16 cML_w15ProjectionD11Device13_right rIL_w15ProjectionD11Device13_right 285 26 36 1103488 32820258 = (1112189, 33575188) := by decide +kernel
private theorem w15ProjectionD11Device13_right_5 : pluckerChunk 102 32 32 14 134 7 16 cML_w15ProjectionD11Device13_right rIL_w15ProjectionD11Device13_right 285 26 10 1112189 33575188 = (1112189, 33575188) := by decide +kernel
private theorem w15ProjectionD11Device13_right_6 : pluckerChunk 102 32 32 14 134 7 16 cML_w15ProjectionD11Device13_right rIL_w15ProjectionD11Device13_right 285 10 0 1112189 33575188 = (1112189, 33575188) := by decide +kernel
private theorem w15ProjectionD11Device13_right : pluckerUGFast 102 32 32 14 134 7 = (1112189, 33575188) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device13_right root_w15ProjectionD11Device13_right cm_w15ProjectionD11Device13_right rl_w15ProjectionD11Device13_right
  rw [show 32 + 134 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device13_right_0]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device13_right_1]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device13_right_2]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device13_right_3]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device13_right_4]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device13_right_5]
  exact w15ProjectionD11Device13_right_6
private def cML_w15ProjectionD11Device13_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 194, 207, 219, 230, 240, 249, 257, 264, 270, 275, 279, 282, 284]
private def rIL_w15ProjectionD11Device13_left : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280]
private theorem cMF_w15ProjectionD11Device13_left : cFastB 32 32 14 134 32 32 = 285 := by decide +kernel
private theorem root_w15ProjectionD11Device13_left : Nat.sqrt 285 = 16 := by decide +kernel
private theorem cm_w15ProjectionD11Device13_left : buildCMid 32 32 14 134 (nmin (102 + 1) 32) 0 = cML_w15ProjectionD11Device13_left := by decide +kernel
private theorem rl_w15ProjectionD11Device13_left : buildRInf 2 285 200 1 = rIL_w15ProjectionD11Device13_left := by decide +kernel
private theorem w15ProjectionD11Device13_left_0 : pluckerChunk 102 32 32 14 134 2 16 cML_w15ProjectionD11Device13_left rIL_w15ProjectionD11Device13_left 285 26 140 0 0 = (153657, 744519) := by decide +kernel
private theorem w15ProjectionD11Device13_left_1 : pluckerChunk 102 32 32 14 134 2 16 cML_w15ProjectionD11Device13_left rIL_w15ProjectionD11Device13_left 285 26 114 153657 744519 = (693254, 6712067) := by decide +kernel
private theorem w15ProjectionD11Device13_left_2 : pluckerChunk 102 32 32 14 134 2 16 cML_w15ProjectionD11Device13_left rIL_w15ProjectionD11Device13_left 285 26 88 693254 6712067 = (1089365, 19558351) := by decide +kernel
private theorem w15ProjectionD11Device13_left_3 : pluckerChunk 102 32 32 14 134 2 16 cML_w15ProjectionD11Device13_left rIL_w15ProjectionD11Device13_left 285 26 62 1089365 19558351 = (1292922, 31233049) := by decide +kernel
private theorem w15ProjectionD11Device13_left_4 : pluckerChunk 102 32 32 14 134 2 16 cML_w15ProjectionD11Device13_left rIL_w15ProjectionD11Device13_left 285 26 36 1292922 31233049 = (1330661, 34213394) := by decide +kernel
private theorem w15ProjectionD11Device13_left_5 : pluckerChunk 102 32 32 14 134 2 16 cML_w15ProjectionD11Device13_left rIL_w15ProjectionD11Device13_left 285 26 10 1330661 34213394 = (1330661, 34213394) := by decide +kernel
private theorem w15ProjectionD11Device13_left_6 : pluckerChunk 102 32 32 14 134 2 16 cML_w15ProjectionD11Device13_left rIL_w15ProjectionD11Device13_left 285 10 0 1330661 34213394 = (1330661, 34213394) := by decide +kernel
private theorem w15ProjectionD11Device13_left : pluckerUGFast 102 32 32 14 134 2 = (1330661, 34213394) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device13_left root_w15ProjectionD11Device13_left cm_w15ProjectionD11Device13_left rl_w15ProjectionD11Device13_left
  rw [show 32 + 134 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device13_left_0]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device13_left_1]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device13_left_2]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device13_left_3]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device13_left_4]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device13_left_5]
  exact w15ProjectionD11Device13_left_6
theorem w15ProjectionD11Device13_ok : proved 2341 2600 w15ProjectionD11Device13 := by
  change skewCheck 2341 2600 179 2 ⟨75,102,32,32,14,7,87⟩ = true
  exact skewCheck_of_vals w15ProjectionD11Device13_count w15ProjectionD11Device13_rank w15ProjectionD11Device13_left w15ProjectionD11Device13_right (by decide +kernel)

def w15ProjectionD11Device14 : Device := ⟨⟨55,75,23,23,9,3,109⟩, 119, 1⟩
private theorem w15ProjectionD11Device14_count : triStatsFast 75 23 23 9 = (9675, 416425, 140120) := by decide +kernel
private theorem w15ProjectionD11Device14_rank_0 : triRankChunk 55 23 23 9 70 6 0 = 154051 := by decide +kernel
private theorem w15ProjectionD11Device14_rank_1 : triRankChunk 55 23 23 9 6 0 154051 = 156921 := by decide +kernel
private theorem w15ProjectionD11Device14_rank : triRankFastB 55 75 23 23 9 = 156921 := by
  apply triRankFastB_of_chunk
  rw [show 75 + 1 = 70 + 6 by decide, triRankChunk_add, Nat.zero_add, w15ProjectionD11Device14_rank_0]
  exact w15ProjectionD11Device14_rank_1
private def cML_w15ProjectionD11Device14_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 114, 122, 129, 135, 140, 144, 147, 149]
private def rIL_w15ProjectionD11Device14_right : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138]
private theorem cMF_w15ProjectionD11Device14_right : cFastB 23 23 9 98 23 23 = 150 := by decide +kernel
private theorem root_w15ProjectionD11Device14_right : Nat.sqrt 150 = 12 := by decide +kernel
private theorem cm_w15ProjectionD11Device14_right : buildCMid 23 23 9 98 (nmin (75 + 1) 23) 0 = cML_w15ProjectionD11Device14_right := by decide +kernel
private theorem rl_w15ProjectionD11Device14_right : buildRInf 3 150 200 1 = rIL_w15ProjectionD11Device14_right := by decide +kernel
private theorem w15ProjectionD11Device14_right_0 : pluckerChunk 75 23 23 9 98 3 12 cML_w15ProjectionD11Device14_right rIL_w15ProjectionD11Device14_right 150 26 95 0 0 = (101398, 614068) := by decide +kernel
private theorem w15ProjectionD11Device14_right_1 : pluckerChunk 75 23 23 9 98 3 12 cML_w15ProjectionD11Device14_right rIL_w15ProjectionD11Device14_right 150 26 69 101398 614068 = (274908, 3890276) := by decide +kernel
private theorem w15ProjectionD11Device14_right_2 : pluckerChunk 75 23 23 9 98 3 12 cML_w15ProjectionD11Device14_right rIL_w15ProjectionD11Device14_right 150 26 43 274908 3890276 = (347814, 7019225) := by decide +kernel
private theorem w15ProjectionD11Device14_right_3 : pluckerChunk 75 23 23 9 98 3 12 cML_w15ProjectionD11Device14_right rIL_w15ProjectionD11Device14_right 150 26 17 347814 7019225 = (351887, 7274663) := by decide +kernel
private theorem w15ProjectionD11Device14_right_4 : pluckerChunk 75 23 23 9 98 3 12 cML_w15ProjectionD11Device14_right rIL_w15ProjectionD11Device14_right 150 17 0 351887 7274663 = (351887, 7274663) := by decide +kernel
private theorem w15ProjectionD11Device14_right : pluckerUGFast 75 23 23 9 98 3 = (351887, 7274663) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device14_right root_w15ProjectionD11Device14_right cm_w15ProjectionD11Device14_right rl_w15ProjectionD11Device14_right
  rw [show 23 + 98 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device14_right_0]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device14_right_1]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device14_right_2]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device14_right_3]
  exact w15ProjectionD11Device14_right_4
private def cML_w15ProjectionD11Device14_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 114, 122, 129, 135, 140, 144, 147, 149]
private def rIL_w15ProjectionD11Device14_left : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141]
private theorem cMF_w15ProjectionD11Device14_left : cFastB 23 23 9 98 23 23 = 150 := by decide +kernel
private theorem root_w15ProjectionD11Device14_left : Nat.sqrt 150 = 12 := by decide +kernel
private theorem cm_w15ProjectionD11Device14_left : buildCMid 23 23 9 98 (nmin (75 + 1) 23) 0 = cML_w15ProjectionD11Device14_left := by decide +kernel
private theorem rl_w15ProjectionD11Device14_left : buildRInf 1 150 200 1 = rIL_w15ProjectionD11Device14_left := by decide +kernel
private theorem w15ProjectionD11Device14_left_0 : pluckerChunk 75 23 23 9 98 1 12 cML_w15ProjectionD11Device14_left rIL_w15ProjectionD11Device14_left 150 26 95 0 0 = (104836, 418710) := by decide +kernel
private theorem w15ProjectionD11Device14_left_1 : pluckerChunk 75 23 23 9 98 1 12 cML_w15ProjectionD11Device14_left rIL_w15ProjectionD11Device14_left 150 26 69 104836 418710 = (292929, 3298373) := by decide +kernel
private theorem w15ProjectionD11Device14_left_2 : pluckerChunk 75 23 23 9 98 1 12 cML_w15ProjectionD11Device14_left rIL_w15ProjectionD11Device14_left 150 26 43 292929 3298373 = (381838, 6779830) := by decide +kernel
private theorem w15ProjectionD11Device14_left_3 : pluckerChunk 75 23 23 9 98 1 12 cML_w15ProjectionD11Device14_left rIL_w15ProjectionD11Device14_left 150 26 17 381838 6779830 = (391291, 7339971) := by decide +kernel
private theorem w15ProjectionD11Device14_left_4 : pluckerChunk 75 23 23 9 98 1 12 cML_w15ProjectionD11Device14_left rIL_w15ProjectionD11Device14_left 150 17 0 391291 7339971 = (391291, 7339971) := by decide +kernel
private theorem w15ProjectionD11Device14_left : pluckerUGFast 75 23 23 9 98 1 = (391291, 7339971) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device14_left root_w15ProjectionD11Device14_left cm_w15ProjectionD11Device14_left rl_w15ProjectionD11Device14_left
  rw [show 23 + 98 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device14_left_0]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device14_left_1]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device14_left_2]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device14_left_3]
  exact w15ProjectionD11Device14_left_4
theorem w15ProjectionD11Device14_ok : proved 2341 2600 w15ProjectionD11Device14 := by
  change skewCheck 2341 2600 119 1 ⟨55,75,23,23,9,3,109⟩ = true
  exact skewCheck_of_vals w15ProjectionD11Device14_count w15ProjectionD11Device14_rank w15ProjectionD11Device14_left w15ProjectionD11Device14_right (by decide +kernel)

def w15ProjectionD11Device15 : Device := ⟨⟨49,67,20,20,8,1,89⟩, 119, 1⟩
private theorem w15ProjectionD11Device15_count : triStatsFast 67 20 20 8 = (6786, 260052, 85626) := by decide +kernel
private theorem w15ProjectionD11Device15_rank_0 : triRankChunk 49 20 20 8 68 0 0 = 98324 := by decide +kernel
private theorem w15ProjectionD11Device15_rank : triRankFastB 49 67 20 20 8 = 98324 := by
  apply triRankFastB_of_chunk
  exact w15ProjectionD11Device15_rank_0
private def cML_w15ProjectionD11Device15_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 89, 96, 102, 107, 111, 114, 116]
private def rIL_w15ProjectionD11Device15_right : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107]
private theorem cMF_w15ProjectionD11Device15_right : cFastB 20 20 8 87 20 20 = 117 := by decide +kernel
private theorem root_w15ProjectionD11Device15_right : Nat.sqrt 117 = 10 := by decide +kernel
private theorem cm_w15ProjectionD11Device15_right : buildCMid 20 20 8 87 (nmin (67 + 1) 20) 0 = cML_w15ProjectionD11Device15_right := by decide +kernel
private theorem rl_w15ProjectionD11Device15_right : buildRInf 1 117 200 1 = rIL_w15ProjectionD11Device15_right := by decide +kernel
private theorem w15ProjectionD11Device15_right_0 : pluckerChunk 67 20 20 8 87 1 10 cML_w15ProjectionD11Device15_right rIL_w15ProjectionD11Device15_right 117 26 81 0 0 = (84219, 363817) := by decide +kernel
private theorem w15ProjectionD11Device15_right_1 : pluckerChunk 67 20 20 8 87 1 10 cML_w15ProjectionD11Device15_right rIL_w15ProjectionD11Device15_right 117 26 55 84219 363817 = (202187, 2467308) := by decide +kernel
private theorem w15ProjectionD11Device15_right_2 : pluckerChunk 67 20 20 8 87 1 10 cML_w15ProjectionD11Device15_right rIL_w15ProjectionD11Device15_right 117 26 29 202187 2467308 = (242339, 4110270) := by decide +kernel
private theorem w15ProjectionD11Device15_right_3 : pluckerChunk 67 20 20 8 87 1 10 cML_w15ProjectionD11Device15_right rIL_w15ProjectionD11Device15_right 117 26 3 242339 4110270 = (242888, 4143363) := by decide +kernel
private theorem w15ProjectionD11Device15_right_4 : pluckerChunk 67 20 20 8 87 1 10 cML_w15ProjectionD11Device15_right rIL_w15ProjectionD11Device15_right 117 3 0 242888 4143363 = (242888, 4143363) := by decide +kernel
private theorem w15ProjectionD11Device15_right : pluckerUGFast 67 20 20 8 87 1 = (242888, 4143363) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device15_right root_w15ProjectionD11Device15_right cm_w15ProjectionD11Device15_right rl_w15ProjectionD11Device15_right
  rw [show 20 + 87 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device15_right_0]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device15_right_1]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device15_right_2]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device15_right_3]
  exact w15ProjectionD11Device15_right_4
private def cML_w15ProjectionD11Device15_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 89, 96, 102, 107, 111, 114, 116]
private def rIL_w15ProjectionD11Device15_left : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107]
private theorem cMF_w15ProjectionD11Device15_left : cFastB 20 20 8 87 20 20 = 117 := by decide +kernel
private theorem root_w15ProjectionD11Device15_left : Nat.sqrt 117 = 10 := by decide +kernel
private theorem cm_w15ProjectionD11Device15_left : buildCMid 20 20 8 87 (nmin (67 + 1) 20) 0 = cML_w15ProjectionD11Device15_left := by decide +kernel
private theorem rl_w15ProjectionD11Device15_left : buildRInf 1 117 200 1 = rIL_w15ProjectionD11Device15_left := by decide +kernel
private theorem w15ProjectionD11Device15_left_0 : pluckerChunk 67 20 20 8 87 1 10 cML_w15ProjectionD11Device15_left rIL_w15ProjectionD11Device15_left 117 26 81 0 0 = (84219, 363817) := by decide +kernel
private theorem w15ProjectionD11Device15_left_1 : pluckerChunk 67 20 20 8 87 1 10 cML_w15ProjectionD11Device15_left rIL_w15ProjectionD11Device15_left 117 26 55 84219 363817 = (202187, 2467308) := by decide +kernel
private theorem w15ProjectionD11Device15_left_2 : pluckerChunk 67 20 20 8 87 1 10 cML_w15ProjectionD11Device15_left rIL_w15ProjectionD11Device15_left 117 26 29 202187 2467308 = (242339, 4110270) := by decide +kernel
private theorem w15ProjectionD11Device15_left_3 : pluckerChunk 67 20 20 8 87 1 10 cML_w15ProjectionD11Device15_left rIL_w15ProjectionD11Device15_left 117 26 3 242339 4110270 = (242888, 4143363) := by decide +kernel
private theorem w15ProjectionD11Device15_left_4 : pluckerChunk 67 20 20 8 87 1 10 cML_w15ProjectionD11Device15_left rIL_w15ProjectionD11Device15_left 117 3 0 242888 4143363 = (242888, 4143363) := by decide +kernel
private theorem w15ProjectionD11Device15_left : pluckerUGFast 67 20 20 8 87 1 = (242888, 4143363) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device15_left root_w15ProjectionD11Device15_left cm_w15ProjectionD11Device15_left rl_w15ProjectionD11Device15_left
  rw [show 20 + 87 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device15_left_0]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device15_left_1]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device15_left_2]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device15_left_3]
  exact w15ProjectionD11Device15_left_4
theorem w15ProjectionD11Device15_ok : proved 2341 2600 w15ProjectionD11Device15 := by
  change skewCheck 2341 2600 119 1 ⟨49,67,20,20,8,1,89⟩ = true
  exact skewCheck_of_vals w15ProjectionD11Device15_count w15ProjectionD11Device15_rank w15ProjectionD11Device15_left w15ProjectionD11Device15_right (by decide +kernel)

def w15ProjectionD11Device16 : Device := ⟨⟨81,111,32,32,13,22,818⟩, 239, 3⟩
private theorem w15ProjectionD11Device16_count : triStatsFast 111 32 32 13 = (26880, 1699950, 547260) := by decide +kernel
private theorem w15ProjectionD11Device16_rank_0 : triRankChunk 81 32 32 13 70 42 0 = 252034 := by decide +kernel
private theorem w15ProjectionD11Device16_rank_1 : triRankChunk 81 32 32 13 42 0 252034 = 641164 := by decide +kernel
private theorem w15ProjectionD11Device16_rank : triRankFastB 81 111 32 32 13 = 641164 := by
  apply triRankFastB_of_chunk
  rw [show 111 + 1 = 70 + 42 by decide, triRankChunk_add, Nat.zero_add, w15ProjectionD11Device16_rank_0]
  exact w15ProjectionD11Device16_rank_1
private def cML_w15ProjectionD11Device16_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 202, 214, 225, 235, 244, 252, 259, 265, 270, 274, 277, 279]
private def rIL_w15ProjectionD11Device16_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271]
private theorem cMF_w15ProjectionD11Device16_right : cFastB 32 32 13 143 32 32 = 280 := by decide +kernel
private theorem root_w15ProjectionD11Device16_right : Nat.sqrt 280 = 16 := by decide +kernel
private theorem cm_w15ProjectionD11Device16_right : buildCMid 32 32 13 143 (nmin (111 + 1) 32) 0 = cML_w15ProjectionD11Device16_right := by decide +kernel
private theorem rl_w15ProjectionD11Device16_right : buildRInf 22 280 200 1 = rIL_w15ProjectionD11Device16_right := by decide +kernel
private theorem w15ProjectionD11Device16_right_0 : pluckerChunk 111 32 32 13 143 22 16 cML_w15ProjectionD11Device16_right rIL_w15ProjectionD11Device16_right 280 26 149 0 0 = (134638, 3345726) := by decide +kernel
private theorem w15ProjectionD11Device16_right_1 : pluckerChunk 111 32 32 13 143 22 16 cML_w15ProjectionD11Device16_right rIL_w15ProjectionD11Device16_right 280 26 123 134638 3345726 = (569300, 17946174) := by decide +kernel
private theorem w15ProjectionD11Device16_right_2 : pluckerChunk 111 32 32 13 143 22 16 cML_w15ProjectionD11Device16_right rIL_w15ProjectionD11Device16_right 280 26 97 569300 17946174 = (837750, 33511984) := by decide +kernel
private theorem w15ProjectionD11Device16_right_3 : pluckerChunk 111 32 32 13 143 22 16 cML_w15ProjectionD11Device16_right rIL_w15ProjectionD11Device16_right 280 26 71 837750 33511984 = (920084, 40232862) := by decide +kernel
private theorem w15ProjectionD11Device16_right_4 : pluckerChunk 111 32 32 13 143 22 16 cML_w15ProjectionD11Device16_right rIL_w15ProjectionD11Device16_right 280 26 45 920084 40232862 = (920445, 40270701) := by decide +kernel
private theorem w15ProjectionD11Device16_right_5 : pluckerChunk 111 32 32 13 143 22 16 cML_w15ProjectionD11Device16_right rIL_w15ProjectionD11Device16_right 280 26 19 920445 40270701 = (920445, 40270701) := by decide +kernel
private theorem w15ProjectionD11Device16_right_6 : pluckerChunk 111 32 32 13 143 22 16 cML_w15ProjectionD11Device16_right rIL_w15ProjectionD11Device16_right 280 19 0 920445 40270701 = (920445, 40270701) := by decide +kernel
private theorem w15ProjectionD11Device16_right : pluckerUGFast 111 32 32 13 143 22 = (920445, 40270701) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device16_right root_w15ProjectionD11Device16_right cm_w15ProjectionD11Device16_right rl_w15ProjectionD11Device16_right
  rw [show 32 + 143 = 26 + 149 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device16_right_0]
  rw [show 149 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device16_right_1]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device16_right_2]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device16_right_3]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device16_right_4]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device16_right_5]
  exact w15ProjectionD11Device16_right_6
private def cML_w15ProjectionD11Device16_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 202, 214, 225, 235, 244, 252, 259, 265, 270, 274, 277, 279]
private def rIL_w15ProjectionD11Device16_left : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271]
private theorem cMF_w15ProjectionD11Device16_left : cFastB 32 32 13 143 32 32 = 280 := by decide +kernel
private theorem root_w15ProjectionD11Device16_left : Nat.sqrt 280 = 16 := by decide +kernel
private theorem cm_w15ProjectionD11Device16_left : buildCMid 32 32 13 143 (nmin (111 + 1) 32) 0 = cML_w15ProjectionD11Device16_left := by decide +kernel
private theorem rl_w15ProjectionD11Device16_left : buildRInf 3 280 200 1 = rIL_w15ProjectionD11Device16_left := by decide +kernel
private theorem w15ProjectionD11Device16_left_0 : pluckerChunk 111 32 32 13 143 3 16 cML_w15ProjectionD11Device16_left rIL_w15ProjectionD11Device16_left 280 26 149 0 0 = (167489, 978592) := by decide +kernel
private theorem w15ProjectionD11Device16_left_1 : pluckerChunk 111 32 32 13 143 3 16 cML_w15ProjectionD11Device16_left rIL_w15ProjectionD11Device16_left 280 26 123 167489 978592 = (750487, 8346028) := by decide +kernel
private theorem w15ProjectionD11Device16_left_2 : pluckerChunk 111 32 32 13 143 3 16 cML_w15ProjectionD11Device16_left rIL_w15ProjectionD11Device16_left 280 26 97 750487 8346028 = (1188286, 23635389) := by decide +kernel
private theorem w15ProjectionD11Device16_left_3 : pluckerChunk 111 32 32 13 143 3 16 cML_w15ProjectionD11Device16_left rIL_w15ProjectionD11Device16_left 280 26 71 1188286 23635389 = (1436820, 38598051) := by decide +kernel
private theorem w15ProjectionD11Device16_left_4 : pluckerChunk 111 32 32 13 143 3 16 cML_w15ProjectionD11Device16_left rIL_w15ProjectionD11Device16_left 280 26 45 1436820 38598051 = (1505870, 44339465) := by decide +kernel
private theorem w15ProjectionD11Device16_left_5 : pluckerChunk 111 32 32 13 143 3 16 cML_w15ProjectionD11Device16_left rIL_w15ProjectionD11Device16_left 280 26 19 1505870 44339465 = (1506334, 44387958) := by decide +kernel
private theorem w15ProjectionD11Device16_left_6 : pluckerChunk 111 32 32 13 143 3 16 cML_w15ProjectionD11Device16_left rIL_w15ProjectionD11Device16_left 280 19 0 1506334 44387958 = (1506334, 44387958) := by decide +kernel
private theorem w15ProjectionD11Device16_left : pluckerUGFast 111 32 32 13 143 3 = (1506334, 44387958) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device16_left root_w15ProjectionD11Device16_left cm_w15ProjectionD11Device16_left rl_w15ProjectionD11Device16_left
  rw [show 32 + 143 = 26 + 149 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device16_left_0]
  rw [show 149 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device16_left_1]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device16_left_2]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device16_left_3]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device16_left_4]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device16_left_5]
  exact w15ProjectionD11Device16_left_6
theorem w15ProjectionD11Device16_ok : proved 2341 2600 w15ProjectionD11Device16 := by
  change skewCheck 2341 2600 239 3 ⟨81,111,32,32,13,22,818⟩ = true
  exact skewCheck_of_vals w15ProjectionD11Device16_count w15ProjectionD11Device16_rank w15ProjectionD11Device16_left w15ProjectionD11Device16_right (by decide +kernel)

def w15ProjectionD11Device17 : Device := ⟨⟨70,96,27,27,10,13,665⟩, 179, 2⟩
private theorem w15ProjectionD11Device17_count : triStatsFast 96 27 27 10 = (16533, 901527, 280181) := by decide +kernel
private theorem w15ProjectionD11Device17_rank_0 : triRankChunk 70 27 27 10 70 27 0 = 204677 := by decide +kernel
private theorem w15ProjectionD11Device17_rank_1 : triRankChunk 70 27 27 10 27 0 204677 = 342650 := by decide +kernel
private theorem w15ProjectionD11Device17_rank : triRankFastB 70 96 27 27 10 = 342650 := by
  apply triRankFastB_of_chunk
  rw [show 96 + 1 = 70 + 27 by decide, triRankChunk_add, Nat.zero_add, w15ProjectionD11Device17_rank_0]
  exact w15ProjectionD11Device17_rank_1
private def cML_w15ProjectionD11Device17_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 143, 153, 162, 170, 177, 183, 188, 192, 195, 197]
private def rIL_w15ProjectionD11Device17_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189]
private theorem cMF_w15ProjectionD11Device17_right : cFastB 27 27 10 123 27 27 = 198 := by decide +kernel
private theorem root_w15ProjectionD11Device17_right : Nat.sqrt 198 = 14 := by decide +kernel
private theorem cm_w15ProjectionD11Device17_right : buildCMid 27 27 10 123 (nmin (96 + 1) 27) 0 = cML_w15ProjectionD11Device17_right := by decide +kernel
private theorem rl_w15ProjectionD11Device17_right : buildRInf 13 198 200 1 = rIL_w15ProjectionD11Device17_right := by decide +kernel
private theorem w15ProjectionD11Device17_right_0 : pluckerChunk 96 27 27 10 123 13 14 cML_w15ProjectionD11Device17_right rIL_w15ProjectionD11Device17_right 198 26 124 0 0 = (123291, 1959858) := by decide +kernel
private theorem w15ProjectionD11Device17_right_1 : pluckerChunk 96 27 27 10 123 13 14 cML_w15ProjectionD11Device17_right rIL_w15ProjectionD11Device17_right 198 26 98 123291 1959858 = (404840, 9813219) := by decide +kernel
private theorem w15ProjectionD11Device17_right_2 : pluckerChunk 96 27 27 10 123 13 14 cML_w15ProjectionD11Device17_right rIL_w15ProjectionD11Device17_right 198 26 72 404840 9813219 = (553326, 17695392) := by decide +kernel
private theorem w15ProjectionD11Device17_right_3 : pluckerChunk 96 27 27 10 123 13 14 cML_w15ProjectionD11Device17_right rIL_w15ProjectionD11Device17_right 198 26 46 553326 17695392 = (579639, 19661907) := by decide +kernel
private theorem w15ProjectionD11Device17_right_4 : pluckerChunk 96 27 27 10 123 13 14 cML_w15ProjectionD11Device17_right rIL_w15ProjectionD11Device17_right 198 26 20 579639 19661907 = (579639, 19661907) := by decide +kernel
private theorem w15ProjectionD11Device17_right_5 : pluckerChunk 96 27 27 10 123 13 14 cML_w15ProjectionD11Device17_right rIL_w15ProjectionD11Device17_right 198 20 0 579639 19661907 = (579639, 19661907) := by decide +kernel
private theorem w15ProjectionD11Device17_right : pluckerUGFast 96 27 27 10 123 13 = (579639, 19661907) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device17_right root_w15ProjectionD11Device17_right cm_w15ProjectionD11Device17_right rl_w15ProjectionD11Device17_right
  rw [show 27 + 123 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device17_right_0]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device17_right_1]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device17_right_2]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device17_right_3]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device17_right_4]
  exact w15ProjectionD11Device17_right_5
private def cML_w15ProjectionD11Device17_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 143, 153, 162, 170, 177, 183, 188, 192, 195, 197]
private def rIL_w15ProjectionD11Device17_left : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187]
private theorem cMF_w15ProjectionD11Device17_left : cFastB 27 27 10 123 27 27 = 198 := by decide +kernel
private theorem root_w15ProjectionD11Device17_left : Nat.sqrt 198 = 14 := by decide +kernel
private theorem cm_w15ProjectionD11Device17_left : buildCMid 27 27 10 123 (nmin (96 + 1) 27) 0 = cML_w15ProjectionD11Device17_left := by decide +kernel
private theorem rl_w15ProjectionD11Device17_left : buildRInf 2 198 200 1 = rIL_w15ProjectionD11Device17_left := by decide +kernel
private theorem w15ProjectionD11Device17_left_0 : pluckerChunk 96 27 27 10 123 2 14 cML_w15ProjectionD11Device17_left rIL_w15ProjectionD11Device17_left 198 26 124 0 0 = (142179, 694386) := by decide +kernel
private theorem w15ProjectionD11Device17_left_1 : pluckerChunk 96 27 27 10 123 2 14 cML_w15ProjectionD11Device17_left rIL_w15ProjectionD11Device17_left 198 26 98 142179 694386 = (495200, 5735568) := by decide +kernel
private theorem w15ProjectionD11Device17_left_2 : pluckerChunk 96 27 27 10 123 2 14 cML_w15ProjectionD11Device17_left rIL_w15ProjectionD11Device17_left 198 26 72 495200 5735568 = (721114, 14394959) := by decide +kernel
private theorem w15ProjectionD11Device17_left_3 : pluckerChunk 96 27 27 10 123 2 14 cML_w15ProjectionD11Device17_left rIL_w15ProjectionD11Device17_left 198 26 46 721114 14394959 = (813679, 20184115) := by decide +kernel
private theorem w15ProjectionD11Device17_left_4 : pluckerChunk 96 27 27 10 123 2 14 cML_w15ProjectionD11Device17_left rIL_w15ProjectionD11Device17_left 198 26 20 813679 20184115 = (819195, 20639793) := by decide +kernel
private theorem w15ProjectionD11Device17_left_5 : pluckerChunk 96 27 27 10 123 2 14 cML_w15ProjectionD11Device17_left rIL_w15ProjectionD11Device17_left 198 20 0 819195 20639793 = (819195, 20639793) := by decide +kernel
private theorem w15ProjectionD11Device17_left : pluckerUGFast 96 27 27 10 123 2 = (819195, 20639793) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device17_left root_w15ProjectionD11Device17_left cm_w15ProjectionD11Device17_left rl_w15ProjectionD11Device17_left
  rw [show 27 + 123 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device17_left_0]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device17_left_1]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device17_left_2]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device17_left_3]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device17_left_4]
  exact w15ProjectionD11Device17_left_5
theorem w15ProjectionD11Device17_ok : proved 2341 2600 w15ProjectionD11Device17 := by
  change skewCheck 2341 2600 179 2 ⟨70,96,27,27,10,13,665⟩ = true
  exact skewCheck_of_vals w15ProjectionD11Device17_count w15ProjectionD11Device17_rank w15ProjectionD11Device17_left w15ProjectionD11Device17_right (by decide +kernel)

def w15ProjectionD11Device18 : Device := ⟨⟨76,104,32,32,15,11,123⟩, 179, 2⟩
private theorem w15ProjectionD11Device18_count : triStatsFast 104 32 32 15 = (25632, 1530984, 527960) := by decide +kernel
private theorem w15ProjectionD11Device18_rank_0 : triRankChunk 76 32 32 15 70 35 0 = 282502 := by decide +kernel
private theorem w15ProjectionD11Device18_rank_1 : triRankChunk 76 32 32 15 35 0 282502 = 568510 := by decide +kernel
private theorem w15ProjectionD11Device18_rank : triRankFastB 76 104 32 32 15 = 568510 := by
  apply triRankFastB_of_chunk
  rw [show 104 + 1 = 70 + 35 by decide, triRankChunk_add, Nat.zero_add, w15ProjectionD11Device18_rank_0]
  exact w15ProjectionD11Device18_rank_1
private def cML_w15ProjectionD11Device18_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 183, 197, 210, 222, 233, 243, 252, 260, 267, 273, 278, 282, 285, 287]
private def rIL_w15ProjectionD11Device18_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286]
private theorem cMF_w15ProjectionD11Device18_right : cFastB 32 32 15 136 32 32 = 288 := by decide +kernel
private theorem root_w15ProjectionD11Device18_right : Nat.sqrt 288 = 16 := by decide +kernel
private theorem cm_w15ProjectionD11Device18_right : buildCMid 32 32 15 136 (nmin (104 + 1) 32) 0 = cML_w15ProjectionD11Device18_right := by decide +kernel
private theorem rl_w15ProjectionD11Device18_right : buildRInf 11 288 200 1 = rIL_w15ProjectionD11Device18_right := by decide +kernel
private theorem w15ProjectionD11Device18_right_0 : pluckerChunk 104 32 32 15 136 11 16 cML_w15ProjectionD11Device18_right rIL_w15ProjectionD11Device18_right 288 26 142 0 0 = (141554, 1960244) := by decide +kernel
private theorem w15ProjectionD11Device18_right_1 : pluckerChunk 104 32 32 15 136 11 16 cML_w15ProjectionD11Device18_right rIL_w15ProjectionD11Device18_right 288 26 116 141554 1960244 = (618441, 12559686) := by decide +kernel
private theorem w15ProjectionD11Device18_right_2 : pluckerChunk 104 32 32 15 136 11 16 cML_w15ProjectionD11Device18_right rIL_w15ProjectionD11Device18_right 288 26 90 618441 12559686 = (928751, 26982198) := by decide +kernel
private theorem w15ProjectionD11Device18_right_3 : pluckerChunk 104 32 32 15 136 11 16 cML_w15ProjectionD11Device18_right rIL_w15ProjectionD11Device18_right 288 26 64 928751 26982198 = (1045288, 35225127) := by decide +kernel
private theorem w15ProjectionD11Device18_right_4 : pluckerChunk 104 32 32 15 136 11 16 cML_w15ProjectionD11Device18_right rIL_w15ProjectionD11Device18_right 288 26 38 1045288 35225127 = (1048828, 35551145) := by decide +kernel
private theorem w15ProjectionD11Device18_right_5 : pluckerChunk 104 32 32 15 136 11 16 cML_w15ProjectionD11Device18_right rIL_w15ProjectionD11Device18_right 288 26 12 1048828 35551145 = (1048828, 35551145) := by decide +kernel
private theorem w15ProjectionD11Device18_right_6 : pluckerChunk 104 32 32 15 136 11 16 cML_w15ProjectionD11Device18_right rIL_w15ProjectionD11Device18_right 288 12 0 1048828 35551145 = (1048828, 35551145) := by decide +kernel
private theorem w15ProjectionD11Device18_right : pluckerUGFast 104 32 32 15 136 11 = (1048828, 35551145) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device18_right root_w15ProjectionD11Device18_right cm_w15ProjectionD11Device18_right rl_w15ProjectionD11Device18_right
  rw [show 32 + 136 = 26 + 142 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device18_right_0]
  rw [show 142 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device18_right_1]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device18_right_2]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device18_right_3]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device18_right_4]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device18_right_5]
  exact w15ProjectionD11Device18_right_6
private def cML_w15ProjectionD11Device18_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 183, 197, 210, 222, 233, 243, 252, 260, 267, 273, 278, 282, 285, 287]
private def rIL_w15ProjectionD11Device18_left : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280]
private theorem cMF_w15ProjectionD11Device18_left : cFastB 32 32 15 136 32 32 = 288 := by decide +kernel
private theorem root_w15ProjectionD11Device18_left : Nat.sqrt 288 = 16 := by decide +kernel
private theorem cm_w15ProjectionD11Device18_left : buildCMid 32 32 15 136 (nmin (104 + 1) 32) 0 = cML_w15ProjectionD11Device18_left := by decide +kernel
private theorem rl_w15ProjectionD11Device18_left : buildRInf 2 288 200 1 = rIL_w15ProjectionD11Device18_left := by decide +kernel
private theorem w15ProjectionD11Device18_left_0 : pluckerChunk 104 32 32 15 136 2 16 cML_w15ProjectionD11Device18_left rIL_w15ProjectionD11Device18_left 288 26 142 0 0 = (157115, 761165) := by decide +kernel
private theorem w15ProjectionD11Device18_left_1 : pluckerChunk 104 32 32 15 136 2 16 cML_w15ProjectionD11Device18_left rIL_w15ProjectionD11Device18_left 288 26 116 157115 761165 = (716339, 6906113) := by decide +kernel
private theorem w15ProjectionD11Device18_left_2 : pluckerChunk 104 32 32 15 136 2 16 cML_w15ProjectionD11Device18_left rIL_w15ProjectionD11Device18_left 288 26 90 716339 6906113 = (1132449, 20366906) := by decide +kernel
private theorem w15ProjectionD11Device18_left_3 : pluckerChunk 104 32 32 15 136 2 16 cML_w15ProjectionD11Device18_left rIL_w15ProjectionD11Device18_left 288 26 64 1132449 20366906 = (1353970, 33076142) := by decide +kernel
private theorem w15ProjectionD11Device18_left_4 : pluckerChunk 104 32 32 15 136 2 16 cML_w15ProjectionD11Device18_left rIL_w15ProjectionD11Device18_left 288 26 38 1353970 33076142 = (1401667, 36862603) := by decide +kernel
private theorem w15ProjectionD11Device18_left_5 : pluckerChunk 104 32 32 15 136 2 16 cML_w15ProjectionD11Device18_left rIL_w15ProjectionD11Device18_left 288 26 12 1401667 36862603 = (1401675, 36863424) := by decide +kernel
private theorem w15ProjectionD11Device18_left_6 : pluckerChunk 104 32 32 15 136 2 16 cML_w15ProjectionD11Device18_left rIL_w15ProjectionD11Device18_left 288 12 0 1401675 36863424 = (1401675, 36863424) := by decide +kernel
private theorem w15ProjectionD11Device18_left : pluckerUGFast 104 32 32 15 136 2 = (1401675, 36863424) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device18_left root_w15ProjectionD11Device18_left cm_w15ProjectionD11Device18_left rl_w15ProjectionD11Device18_left
  rw [show 32 + 136 = 26 + 142 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device18_left_0]
  rw [show 142 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device18_left_1]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device18_left_2]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device18_left_3]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device18_left_4]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device18_left_5]
  exact w15ProjectionD11Device18_left_6
theorem w15ProjectionD11Device18_ok : proved 2341 2600 w15ProjectionD11Device18 := by
  change skewCheck 2341 2600 179 2 ⟨76,104,32,32,15,11,123⟩ = true
  exact skewCheck_of_vals w15ProjectionD11Device18_count w15ProjectionD11Device18_rank w15ProjectionD11Device18_left w15ProjectionD11Device18_right (by decide +kernel)


end Koala7039.Projection

end BundlePiece2

section BundlePiece3

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

def w15ProjectionD11Device19 : Device := ⟨⟨81,111,32,32,13,22,319⟩, 269, 2⟩
private theorem w15ProjectionD11Device19_count : triStatsFast 111 32 32 13 = (26880, 1699950, 547260) := by decide +kernel
private theorem w15ProjectionD11Device19_rank_0 : triRankChunk 81 32 32 13 70 42 0 = 252034 := by decide +kernel
private theorem w15ProjectionD11Device19_rank_1 : triRankChunk 81 32 32 13 42 0 252034 = 641164 := by decide +kernel
private theorem w15ProjectionD11Device19_rank : triRankFastB 81 111 32 32 13 = 641164 := by
  apply triRankFastB_of_chunk
  rw [show 111 + 1 = 70 + 42 by decide, triRankChunk_add, Nat.zero_add, w15ProjectionD11Device19_rank_0]
  exact w15ProjectionD11Device19_rank_1
private def cML_w15ProjectionD11Device19_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 202, 214, 225, 235, 244, 252, 259, 265, 270, 274, 277, 279]
private def rIL_w15ProjectionD11Device19_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271]
private theorem cMF_w15ProjectionD11Device19_right : cFastB 32 32 13 143 32 32 = 280 := by decide +kernel
private theorem root_w15ProjectionD11Device19_right : Nat.sqrt 280 = 16 := by decide +kernel
private theorem cm_w15ProjectionD11Device19_right : buildCMid 32 32 13 143 (nmin (111 + 1) 32) 0 = cML_w15ProjectionD11Device19_right := by decide +kernel
private theorem rl_w15ProjectionD11Device19_right : buildRInf 22 280 200 1 = rIL_w15ProjectionD11Device19_right := by decide +kernel
private theorem w15ProjectionD11Device19_right_0 : pluckerChunk 111 32 32 13 143 22 16 cML_w15ProjectionD11Device19_right rIL_w15ProjectionD11Device19_right 280 26 149 0 0 = (134638, 3345726) := by decide +kernel
private theorem w15ProjectionD11Device19_right_1 : pluckerChunk 111 32 32 13 143 22 16 cML_w15ProjectionD11Device19_right rIL_w15ProjectionD11Device19_right 280 26 123 134638 3345726 = (569300, 17946174) := by decide +kernel
private theorem w15ProjectionD11Device19_right_2 : pluckerChunk 111 32 32 13 143 22 16 cML_w15ProjectionD11Device19_right rIL_w15ProjectionD11Device19_right 280 26 97 569300 17946174 = (837750, 33511984) := by decide +kernel
private theorem w15ProjectionD11Device19_right_3 : pluckerChunk 111 32 32 13 143 22 16 cML_w15ProjectionD11Device19_right rIL_w15ProjectionD11Device19_right 280 26 71 837750 33511984 = (920084, 40232862) := by decide +kernel
private theorem w15ProjectionD11Device19_right_4 : pluckerChunk 111 32 32 13 143 22 16 cML_w15ProjectionD11Device19_right rIL_w15ProjectionD11Device19_right 280 26 45 920084 40232862 = (920445, 40270701) := by decide +kernel
private theorem w15ProjectionD11Device19_right_5 : pluckerChunk 111 32 32 13 143 22 16 cML_w15ProjectionD11Device19_right rIL_w15ProjectionD11Device19_right 280 26 19 920445 40270701 = (920445, 40270701) := by decide +kernel
private theorem w15ProjectionD11Device19_right_6 : pluckerChunk 111 32 32 13 143 22 16 cML_w15ProjectionD11Device19_right rIL_w15ProjectionD11Device19_right 280 19 0 920445 40270701 = (920445, 40270701) := by decide +kernel
private theorem w15ProjectionD11Device19_right : pluckerUGFast 111 32 32 13 143 22 = (920445, 40270701) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device19_right root_w15ProjectionD11Device19_right cm_w15ProjectionD11Device19_right rl_w15ProjectionD11Device19_right
  rw [show 32 + 143 = 26 + 149 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device19_right_0]
  rw [show 149 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device19_right_1]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device19_right_2]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device19_right_3]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device19_right_4]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device19_right_5]
  exact w15ProjectionD11Device19_right_6
private def cML_w15ProjectionD11Device19_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 202, 214, 225, 235, 244, 252, 259, 265, 270, 274, 277, 279]
private def rIL_w15ProjectionD11Device19_left : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263]
private theorem cMF_w15ProjectionD11Device19_left : cFastB 32 32 13 143 32 32 = 280 := by decide +kernel
private theorem root_w15ProjectionD11Device19_left : Nat.sqrt 280 = 16 := by decide +kernel
private theorem cm_w15ProjectionD11Device19_left : buildCMid 32 32 13 143 (nmin (111 + 1) 32) 0 = cML_w15ProjectionD11Device19_left := by decide +kernel
private theorem rl_w15ProjectionD11Device19_left : buildRInf 2 280 200 1 = rIL_w15ProjectionD11Device19_left := by decide +kernel
private theorem w15ProjectionD11Device19_left_0 : pluckerChunk 111 32 32 13 143 2 16 cML_w15ProjectionD11Device19_left rIL_w15ProjectionD11Device19_left 280 26 149 0 0 = (169218, 819426) := by decide +kernel
private theorem w15ProjectionD11Device19_left_1 : pluckerChunk 111 32 32 13 143 2 16 cML_w15ProjectionD11Device19_left rIL_w15ProjectionD11Device19_left 280 26 123 169218 819426 = (762441, 7473190) := by decide +kernel
private theorem w15ProjectionD11Device19_left_2 : pluckerChunk 111 32 32 13 143 2 16 cML_w15ProjectionD11Device19_left rIL_w15ProjectionD11Device19_left 280 26 97 762441 7473190 = (1215711, 22338678) := by decide +kernel
private theorem w15ProjectionD11Device19_left_3 : pluckerChunk 111 32 32 13 143 2 16 cML_w15ProjectionD11Device19_left rIL_w15ProjectionD11Device19_left 280 26 71 1215711 22338678 = (1479767, 37681486) := by decide +kernel
private theorem w15ProjectionD11Device19_left_4 : pluckerChunk 111 32 32 13 143 2 16 cML_w15ProjectionD11Device19_left rIL_w15ProjectionD11Device19_left 280 26 45 1479767 37681486 = (1561853, 44360080) := by decide +kernel
private theorem w15ProjectionD11Device19_left_5 : pluckerChunk 111 32 32 13 143 2 16 cML_w15ProjectionD11Device19_left rIL_w15ProjectionD11Device19_left 280 26 19 1561853 44360080 = (1563201, 44497651) := by decide +kernel
private theorem w15ProjectionD11Device19_left_6 : pluckerChunk 111 32 32 13 143 2 16 cML_w15ProjectionD11Device19_left rIL_w15ProjectionD11Device19_left 280 19 0 1563201 44497651 = (1563201, 44497651) := by decide +kernel
private theorem w15ProjectionD11Device19_left : pluckerUGFast 111 32 32 13 143 2 = (1563201, 44497651) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device19_left root_w15ProjectionD11Device19_left cm_w15ProjectionD11Device19_left rl_w15ProjectionD11Device19_left
  rw [show 32 + 143 = 26 + 149 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device19_left_0]
  rw [show 149 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device19_left_1]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device19_left_2]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device19_left_3]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device19_left_4]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device19_left_5]
  exact w15ProjectionD11Device19_left_6
theorem w15ProjectionD11Device19_ok : proved 2341 2600 w15ProjectionD11Device19 := by
  change skewCheck 2341 2600 269 2 ⟨81,111,32,32,13,22,319⟩ = true
  exact skewCheck_of_vals w15ProjectionD11Device19_count w15ProjectionD11Device19_rank w15ProjectionD11Device19_left w15ProjectionD11Device19_right (by decide +kernel)

def w15ProjectionD11Device20 : Device := ⟨⟨113,155,44,44,18,26,425⟩, 25000000, 18⟩
private theorem w15ProjectionD11Device20_count : triStatsFast 155 44 44 18 = (68742, 6060411, 1931730) := by decide +kernel
private theorem w15ProjectionD11Device20_rank_0 : triRankChunk 113 44 44 18 70 86 0 = 305291 := by decide +kernel
private theorem w15ProjectionD11Device20_rank_1 : triRankChunk 113 44 44 18 70 16 305291 = 2200619 := by decide +kernel
private theorem w15ProjectionD11Device20_rank_2 : triRankChunk 113 44 44 18 16 0 2200619 = 2283647 := by decide +kernel
private theorem w15ProjectionD11Device20_rank : triRankFastB 113 155 44 44 18 = 2283647 := by
  apply triRankFastB_of_chunk
  rw [show 155 + 1 = 70 + 86 by decide, triRankChunk_add, Nat.zero_add, w15ProjectionD11Device20_rank_0]
  rw [show 86 = 70 + 16 by decide, triRankChunk_add, Nat.zero_add, w15ProjectionD11Device20_rank_1]
  exact w15ProjectionD11Device20_rank_2
private def cML_w15ProjectionD11Device20_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 323, 342, 360, 377, 393, 408, 422, 435, 447, 458, 468, 477, 485, 492, 498, 503, 507, 510, 512]
private def rIL_w15ProjectionD11Device20_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507]
private theorem cMF_w15ProjectionD11Device20_right : cFastB 44 44 18 199 44 44 = 513 := by decide +kernel
private theorem root_w15ProjectionD11Device20_right : Nat.sqrt 513 = 22 := by decide +kernel
private theorem cm_w15ProjectionD11Device20_right : buildCMid 44 44 18 199 (nmin (155 + 1) 44) 0 = cML_w15ProjectionD11Device20_right := by decide +kernel
private theorem rl_w15ProjectionD11Device20_right : buildRInf 26 513 200 1 = rIL_w15ProjectionD11Device20_right := by decide +kernel
private theorem w15ProjectionD11Device20_right_0 : pluckerChunk 155 44 44 18 199 26 22 cML_w15ProjectionD11Device20_right rIL_w15ProjectionD11Device20_right 513 26 217 0 0 = (203798, 5877038) := by decide +kernel
private theorem w15ProjectionD11Device20_right_1 : pluckerChunk 155 44 44 18 199 26 22 cML_w15ProjectionD11Device20_right rIL_w15ProjectionD11Device20_right 513 26 191 203798 5877038 = (1259994, 40484597) := by decide +kernel
private theorem w15ProjectionD11Device20_right_2 : pluckerChunk 155 44 44 18 199 26 22 cML_w15ProjectionD11Device20_right rIL_w15ProjectionD11Device20_right 513 26 165 1259994 40484597 = (2346079, 97182134) := by decide +kernel
private theorem w15ProjectionD11Device20_right_3 : pluckerChunk 155 44 44 18 199 26 22 cML_w15ProjectionD11Device20_right rIL_w15ProjectionD11Device20_right 513 26 139 2346079 97182134 = (3085376, 154870011) := by decide +kernel
private theorem w15ProjectionD11Device20_right_4 : pluckerChunk 155 44 44 18 199 26 22 cML_w15ProjectionD11Device20_right rIL_w15ProjectionD11Device20_right 513 26 113 3085376 154870011 = (3477885, 195515126) := by decide +kernel
private theorem w15ProjectionD11Device20_right_5 : pluckerChunk 155 44 44 18 199 26 22 cML_w15ProjectionD11Device20_right rIL_w15ProjectionD11Device20_right 513 26 87 3477885 195515126 = (3556821, 205531742) := by decide +kernel
private theorem w15ProjectionD11Device20_right_6 : pluckerChunk 155 44 44 18 199 26 22 cML_w15ProjectionD11Device20_right rIL_w15ProjectionD11Device20_right 513 26 61 3556821 205531742 = (3556821, 205531742) := by decide +kernel
private theorem w15ProjectionD11Device20_right_7 : pluckerChunk 155 44 44 18 199 26 22 cML_w15ProjectionD11Device20_right rIL_w15ProjectionD11Device20_right 513 26 35 3556821 205531742 = (3556821, 205531742) := by decide +kernel
private theorem w15ProjectionD11Device20_right_8 : pluckerChunk 155 44 44 18 199 26 22 cML_w15ProjectionD11Device20_right rIL_w15ProjectionD11Device20_right 513 26 9 3556821 205531742 = (3556821, 205531742) := by decide +kernel
private theorem w15ProjectionD11Device20_right_9 : pluckerChunk 155 44 44 18 199 26 22 cML_w15ProjectionD11Device20_right rIL_w15ProjectionD11Device20_right 513 9 0 3556821 205531742 = (3556821, 205531742) := by decide +kernel
private theorem w15ProjectionD11Device20_right : pluckerUGFast 155 44 44 18 199 26 = (3556821, 205531742) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device20_right root_w15ProjectionD11Device20_right cm_w15ProjectionD11Device20_right rl_w15ProjectionD11Device20_right
  rw [show 44 + 199 = 26 + 217 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device20_right_0]
  rw [show 217 = 26 + 191 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device20_right_1]
  rw [show 191 = 26 + 165 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device20_right_2]
  rw [show 165 = 26 + 139 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device20_right_3]
  rw [show 139 = 26 + 113 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device20_right_4]
  rw [show 113 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device20_right_5]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device20_right_6]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device20_right_7]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device20_right_8]
  exact w15ProjectionD11Device20_right_9
private def cML_w15ProjectionD11Device20_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 323, 342, 360, 377, 393, 408, 422, 435, 447, 458, 468, 477, 485, 492, 498, 503, 507, 510, 512]
private def rIL_w15ProjectionD11Device20_left : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511]
private theorem cMF_w15ProjectionD11Device20_left : cFastB 44 44 18 199 44 44 = 513 := by decide +kernel
private theorem root_w15ProjectionD11Device20_left : Nat.sqrt 513 = 22 := by decide +kernel
private theorem cm_w15ProjectionD11Device20_left : buildCMid 44 44 18 199 (nmin (155 + 1) 44) 0 = cML_w15ProjectionD11Device20_left := by decide +kernel
private theorem rl_w15ProjectionD11Device20_left : buildRInf 18 513 200 1 = rIL_w15ProjectionD11Device20_left := by decide +kernel
private theorem w15ProjectionD11Device20_left_0 : pluckerChunk 155 44 44 18 199 18 22 cML_w15ProjectionD11Device20_left rIL_w15ProjectionD11Device20_left 513 26 217 0 0 = (217630, 4534550) := by decide +kernel
private theorem w15ProjectionD11Device20_left_1 : pluckerChunk 155 44 44 18 199 18 22 cML_w15ProjectionD11Device20_left rIL_w15ProjectionD11Device20_left 513 26 191 217630 4534550 = (1355793, 32663391) := by decide +kernel
private theorem w15ProjectionD11Device20_left_2 : pluckerChunk 155 44 44 18 199 18 22 cML_w15ProjectionD11Device20_left rIL_w15ProjectionD11Device20_left 513 26 165 1355793 32663391 = (2550818, 85311714) := by decide +kernel
private theorem w15ProjectionD11Device20_left_3 : pluckerChunk 155 44 44 18 199 18 22 cML_w15ProjectionD11Device20_left rIL_w15ProjectionD11Device20_left 513 26 139 2550818 85311714 = (3399055, 144615257) := by decide +kernel
private theorem w15ProjectionD11Device20_left_4 : pluckerChunk 155 44 44 18 199 18 22 cML_w15ProjectionD11Device20_left rIL_w15ProjectionD11Device20_left 513 26 113 3399055 144615257 = (3900504, 192541044) := by decide +kernel
private theorem w15ProjectionD11Device20_left_5 : pluckerChunk 155 44 44 18 199 18 22 cML_w15ProjectionD11Device20_left rIL_w15ProjectionD11Device20_left 513 26 87 3900504 192541044 = (4063310, 212081752) := by decide +kernel
private theorem w15ProjectionD11Device20_left_6 : pluckerChunk 155 44 44 18 199 18 22 cML_w15ProjectionD11Device20_left rIL_w15ProjectionD11Device20_left 513 26 61 4063310 212081752 = (4065990, 212467105) := by decide +kernel
private theorem w15ProjectionD11Device20_left_7 : pluckerChunk 155 44 44 18 199 18 22 cML_w15ProjectionD11Device20_left rIL_w15ProjectionD11Device20_left 513 26 35 4065990 212467105 = (4065990, 212467105) := by decide +kernel
private theorem w15ProjectionD11Device20_left_8 : pluckerChunk 155 44 44 18 199 18 22 cML_w15ProjectionD11Device20_left rIL_w15ProjectionD11Device20_left 513 26 9 4065990 212467105 = (4065990, 212467105) := by decide +kernel
private theorem w15ProjectionD11Device20_left_9 : pluckerChunk 155 44 44 18 199 18 22 cML_w15ProjectionD11Device20_left rIL_w15ProjectionD11Device20_left 513 9 0 4065990 212467105 = (4065990, 212467105) := by decide +kernel
private theorem w15ProjectionD11Device20_left : pluckerUGFast 155 44 44 18 199 18 = (4065990, 212467105) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device20_left root_w15ProjectionD11Device20_left cm_w15ProjectionD11Device20_left rl_w15ProjectionD11Device20_left
  rw [show 44 + 199 = 26 + 217 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device20_left_0]
  rw [show 217 = 26 + 191 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device20_left_1]
  rw [show 191 = 26 + 165 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device20_left_2]
  rw [show 165 = 26 + 139 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device20_left_3]
  rw [show 139 = 26 + 113 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device20_left_4]
  rw [show 113 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device20_left_5]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device20_left_6]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device20_left_7]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device20_left_8]
  exact w15ProjectionD11Device20_left_9
theorem w15ProjectionD11Device20_ok : proved 2341 2600 w15ProjectionD11Device20 := by
  change skewCheck 2341 2600 25000000 18 ⟨113,155,44,44,18,26,425⟩ = true
  exact skewCheck_of_vals w15ProjectionD11Device20_count w15ProjectionD11Device20_rank w15ProjectionD11Device20_left w15ProjectionD11Device20_right (by decide +kernel)

def w15ProjectionD11Device21 : Device := ⟨⟨73,99,31,31,13,6,73⟩, 269, 2⟩
private theorem w15ProjectionD11Device21_count : triStatsFast 99 31 31 13 = (22477, 1280657, 443744) := by decide +kernel
private theorem w15ProjectionD11Device21_rank_0 : triRankChunk 73 31 31 13 70 30 0 = 281637 := by decide +kernel
private theorem w15ProjectionD11Device21_rank_1 : triRankChunk 73 31 31 13 30 0 281637 = 483574 := by decide +kernel
private theorem w15ProjectionD11Device21_rank : triRankFastB 73 99 31 31 13 = 483574 := by
  apply triRankFastB_of_chunk
  rw [show 99 + 1 = 70 + 30 by decide, triRankChunk_add, Nat.zero_add, w15ProjectionD11Device21_rank_0]
  exact w15ProjectionD11Device21_rank_1
private def cML_w15ProjectionD11Device21_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 188, 200, 211, 221, 230, 238, 245, 251, 256, 260, 263, 265]
private def rIL_w15ProjectionD11Device21_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261]
private theorem cMF_w15ProjectionD11Device21_right : cFastB 31 31 13 130 31 31 = 266 := by decide +kernel
private theorem root_w15ProjectionD11Device21_right : Nat.sqrt 266 = 16 := by decide +kernel
private theorem cm_w15ProjectionD11Device21_right : buildCMid 31 31 13 130 (nmin (99 + 1) 31) 0 = cML_w15ProjectionD11Device21_right := by decide +kernel
private theorem rl_w15ProjectionD11Device21_right : buildRInf 6 266 200 1 = rIL_w15ProjectionD11Device21_right := by decide +kernel
private theorem w15ProjectionD11Device21_right_0 : pluckerChunk 99 31 31 13 130 6 16 cML_w15ProjectionD11Device21_right rIL_w15ProjectionD11Device21_right 266 26 135 0 0 = (141554, 1252474) := by decide +kernel
private theorem w15ProjectionD11Device21_right_1 : pluckerChunk 99 31 31 13 130 6 16 cML_w15ProjectionD11Device21_right rIL_w15ProjectionD11Device21_right 266 26 109 141554 1252474 = (592297, 8942131) := by decide +kernel
private theorem w15ProjectionD11Device21_right_2 : pluckerChunk 99 31 31 13 130 6 16 cML_w15ProjectionD11Device21_right rIL_w15ProjectionD11Device21_right 266 26 83 592297 8942131 = (885291, 20939454) := by decide +kernel
private theorem w15ProjectionD11Device21_right_3 : pluckerChunk 99 31 31 13 130 6 16 cML_w15ProjectionD11Device21_right rIL_w15ProjectionD11Device21_right 266 26 57 885291 20939454 = (999369, 28372694) := by decide +kernel
private theorem w15ProjectionD11Device21_right_4 : pluckerChunk 99 31 31 13 130 6 16 cML_w15ProjectionD11Device21_right rIL_w15ProjectionD11Device21_right 266 26 31 999369 28372694 = (1004487, 28812247) := by decide +kernel
private theorem w15ProjectionD11Device21_right_5 : pluckerChunk 99 31 31 13 130 6 16 cML_w15ProjectionD11Device21_right rIL_w15ProjectionD11Device21_right 266 26 5 1004487 28812247 = (1004487, 28812247) := by decide +kernel
private theorem w15ProjectionD11Device21_right_6 : pluckerChunk 99 31 31 13 130 6 16 cML_w15ProjectionD11Device21_right rIL_w15ProjectionD11Device21_right 266 5 0 1004487 28812247 = (1004487, 28812247) := by decide +kernel
private theorem w15ProjectionD11Device21_right : pluckerUGFast 99 31 31 13 130 6 = (1004487, 28812247) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device21_right root_w15ProjectionD11Device21_right cm_w15ProjectionD11Device21_right rl_w15ProjectionD11Device21_right
  rw [show 31 + 130 = 26 + 135 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device21_right_0]
  rw [show 135 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device21_right_1]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device21_right_2]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device21_right_3]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device21_right_4]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device21_right_5]
  exact w15ProjectionD11Device21_right_6
private def cML_w15ProjectionD11Device21_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 188, 200, 211, 221, 230, 238, 245, 251, 256, 260, 263, 265]
private def rIL_w15ProjectionD11Device21_left : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263]
private theorem cMF_w15ProjectionD11Device21_left : cFastB 31 31 13 130 31 31 = 266 := by decide +kernel
private theorem root_w15ProjectionD11Device21_left : Nat.sqrt 266 = 16 := by decide +kernel
private theorem cm_w15ProjectionD11Device21_left : buildCMid 31 31 13 130 (nmin (99 + 1) 31) 0 = cML_w15ProjectionD11Device21_left := by decide +kernel
private theorem rl_w15ProjectionD11Device21_left : buildRInf 2 266 200 1 = rIL_w15ProjectionD11Device21_left := by decide +kernel
private theorem w15ProjectionD11Device21_left_0 : pluckerChunk 99 31 31 13 130 2 16 cML_w15ProjectionD11Device21_left rIL_w15ProjectionD11Device21_left 266 26 135 0 0 = (148470, 719550) := by decide +kernel
private theorem w15ProjectionD11Device21_left_1 : pluckerChunk 99 31 31 13 130 2 16 cML_w15ProjectionD11Device21_left rIL_w15ProjectionD11Device21_left 266 26 109 148470 719550 = (637119, 6383042) := by decide +kernel
private theorem w15ProjectionD11Device21_left_2 : pluckerChunk 99 31 31 13 130 2 16 cML_w15ProjectionD11Device21_left rIL_w15ProjectionD11Device21_left 266 26 83 637119 6383042 = (981048, 17933812) := by decide +kernel
private theorem w15ProjectionD11Device21_left_3 : pluckerChunk 99 31 31 13 130 2 16 cML_w15ProjectionD11Device21_left rIL_w15ProjectionD11Device21_left 266 26 57 981048 17933812 = (1145321, 27509263) := by decide +kernel
private theorem w15ProjectionD11Device21_left_4 : pluckerChunk 99 31 31 13 130 2 16 cML_w15ProjectionD11Device21_left rIL_w15ProjectionD11Device21_left 266 26 31 1145321 27509263 = (1167354, 29254706) := by decide +kernel
private theorem w15ProjectionD11Device21_left_5 : pluckerChunk 99 31 31 13 130 2 16 cML_w15ProjectionD11Device21_left rIL_w15ProjectionD11Device21_left 266 26 5 1167354 29254706 = (1167354, 29254706) := by decide +kernel
private theorem w15ProjectionD11Device21_left_6 : pluckerChunk 99 31 31 13 130 2 16 cML_w15ProjectionD11Device21_left rIL_w15ProjectionD11Device21_left 266 5 0 1167354 29254706 = (1167354, 29254706) := by decide +kernel
private theorem w15ProjectionD11Device21_left : pluckerUGFast 99 31 31 13 130 2 = (1167354, 29254706) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device21_left root_w15ProjectionD11Device21_left cm_w15ProjectionD11Device21_left rl_w15ProjectionD11Device21_left
  rw [show 31 + 130 = 26 + 135 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device21_left_0]
  rw [show 135 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device21_left_1]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device21_left_2]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device21_left_3]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device21_left_4]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device21_left_5]
  exact w15ProjectionD11Device21_left_6
theorem w15ProjectionD11Device21_ok : proved 2341 2600 w15ProjectionD11Device21 := by
  change skewCheck 2341 2600 269 2 ⟨73,99,31,31,13,6,73⟩ = true
  exact skewCheck_of_vals w15ProjectionD11Device21_count w15ProjectionD11Device21_rank w15ProjectionD11Device21_left w15ProjectionD11Device21_right (by decide +kernel)

def w15ProjectionD11Device22 : Device := ⟨⟨52,71,21,21,9,2,77⟩, 179, 1⟩
private theorem w15ProjectionD11Device22_count : triStatsFast 71 21 21 9 = (7995, 324350, 106885) := by decide +kernel
private theorem w15ProjectionD11Device22_rank_0 : triRankChunk 52 21 21 9 70 2 0 = 122989 := by decide +kernel
private theorem w15ProjectionD11Device22_rank_1 : triRankChunk 52 21 21 9 2 0 122989 = 123194 := by decide +kernel
private theorem w15ProjectionD11Device22_rank : triRankFastB 52 71 21 21 9 = 123194 := by
  apply triRankFastB_of_chunk
  rw [show 71 + 1 = 70 + 2 by decide, triRankChunk_add, Nat.zero_add, w15ProjectionD11Device22_rank_0]
  exact w15ProjectionD11Device22_rank_1
private def cML_w15ProjectionD11Device22_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 94, 102, 109, 115, 120, 124, 127, 129]
private def rIL_w15ProjectionD11Device22_right : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123]
private theorem cMF_w15ProjectionD11Device22_right : cFastB 21 21 9 92 21 21 = 130 := by decide +kernel
private theorem root_w15ProjectionD11Device22_right : Nat.sqrt 130 = 11 := by decide +kernel
private theorem cm_w15ProjectionD11Device22_right : buildCMid 21 21 9 92 (nmin (71 + 1) 21) 0 = cML_w15ProjectionD11Device22_right := by decide +kernel
private theorem rl_w15ProjectionD11Device22_right : buildRInf 2 130 200 1 = rIL_w15ProjectionD11Device22_right := by decide +kernel
private theorem w15ProjectionD11Device22_right_0 : pluckerChunk 71 21 21 9 92 2 11 cML_w15ProjectionD11Device22_right rIL_w15ProjectionD11Device22_right 130 26 87 0 0 = (92665, 483840) := by decide +kernel
private theorem w15ProjectionD11Device22_right_1 : pluckerChunk 71 21 21 9 92 2 11 cML_w15ProjectionD11Device22_right rIL_w15ProjectionD11Device22_right 130 26 61 92665 483840 = (232634, 3115351) := by decide +kernel
private theorem w15ProjectionD11Device22_right_2 : pluckerChunk 71 21 21 9 92 2 11 cML_w15ProjectionD11Device22_right rIL_w15ProjectionD11Device22_right 130 26 35 232634 3115351 = (285520, 5357962) := by decide +kernel
private theorem w15ProjectionD11Device22_right_3 : pluckerChunk 71 21 21 9 92 2 11 cML_w15ProjectionD11Device22_right rIL_w15ProjectionD11Device22_right 130 26 9 285520 5357962 = (287075, 5454020) := by decide +kernel
private theorem w15ProjectionD11Device22_right_4 : pluckerChunk 71 21 21 9 92 2 11 cML_w15ProjectionD11Device22_right rIL_w15ProjectionD11Device22_right 130 9 0 287075 5454020 = (287075, 5454020) := by decide +kernel
private theorem w15ProjectionD11Device22_right : pluckerUGFast 71 21 21 9 92 2 = (287075, 5454020) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device22_right root_w15ProjectionD11Device22_right cm_w15ProjectionD11Device22_right rl_w15ProjectionD11Device22_right
  rw [show 21 + 92 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device22_right_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device22_right_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device22_right_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device22_right_3]
  exact w15ProjectionD11Device22_right_4
private def cML_w15ProjectionD11Device22_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 94, 102, 109, 115, 120, 124, 127, 129]
private def rIL_w15ProjectionD11Device22_left : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129]
private theorem cMF_w15ProjectionD11Device22_left : cFastB 21 21 9 92 21 21 = 130 := by decide +kernel
private theorem root_w15ProjectionD11Device22_left : Nat.sqrt 130 = 11 := by decide +kernel
private theorem cm_w15ProjectionD11Device22_left : buildCMid 21 21 9 92 (nmin (71 + 1) 21) 0 = cML_w15ProjectionD11Device22_left := by decide +kernel
private theorem rl_w15ProjectionD11Device22_left : buildRInf 1 130 200 1 = rIL_w15ProjectionD11Device22_left := by decide +kernel
private theorem w15ProjectionD11Device22_left_0 : pluckerChunk 71 21 21 9 92 1 11 cML_w15ProjectionD11Device22_left rIL_w15ProjectionD11Device22_left 130 26 87 0 0 = (94391, 391378) := by decide +kernel
private theorem w15ProjectionD11Device22_left_1 : pluckerChunk 71 21 21 9 92 1 11 cML_w15ProjectionD11Device22_left rIL_w15ProjectionD11Device22_left 130 26 61 94391 391378 = (241190, 2867132) := by decide +kernel
private theorem w15ProjectionD11Device22_left_2 : pluckerChunk 71 21 21 9 92 1 11 cML_w15ProjectionD11Device22_left rIL_w15ProjectionD11Device22_left 130 26 35 241190 2867132 = (301176, 5300223) := by decide +kernel
private theorem w15ProjectionD11Device22_left_3 : pluckerChunk 71 21 21 9 92 1 11 cML_w15ProjectionD11Device22_left rIL_w15ProjectionD11Device22_left 130 26 9 301176 5300223 = (304105, 5475618) := by decide +kernel
private theorem w15ProjectionD11Device22_left_4 : pluckerChunk 71 21 21 9 92 1 11 cML_w15ProjectionD11Device22_left rIL_w15ProjectionD11Device22_left 130 9 0 304105 5475618 = (304105, 5475618) := by decide +kernel
private theorem w15ProjectionD11Device22_left : pluckerUGFast 71 21 21 9 92 1 = (304105, 5475618) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device22_left root_w15ProjectionD11Device22_left cm_w15ProjectionD11Device22_left rl_w15ProjectionD11Device22_left
  rw [show 21 + 92 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device22_left_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device22_left_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device22_left_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device22_left_3]
  exact w15ProjectionD11Device22_left_4
theorem w15ProjectionD11Device22_ok : proved 2341 2600 w15ProjectionD11Device22 := by
  change skewCheck 2341 2600 179 1 ⟨52,71,21,21,9,2,77⟩ = true
  exact skewCheck_of_vals w15ProjectionD11Device22_count w15ProjectionD11Device22_rank w15ProjectionD11Device22_left w15ProjectionD11Device22_right (by decide +kernel)

def w15ProjectionD11Device23 : Device := ⟨⟨42,57,17,17,7,1,144⟩, 179, 1⟩
private theorem w15ProjectionD11Device23_count : triStatsFast 57 17 17 7 = (4356, 141988, 46772) := by decide +kernel
private theorem w15ProjectionD11Device23_rank_0 : triRankChunk 42 17 17 7 58 0 0 = 54795 := by decide +kernel
private theorem w15ProjectionD11Device23_rank : triRankFastB 42 57 17 17 7 = 54795 := by
  apply triRankFastB_of_chunk
  exact w15ProjectionD11Device23_rank_0
private def cML_w15ProjectionD11Device23_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_w15ProjectionD11Device23_right : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87]
private theorem cMF_w15ProjectionD11Device23_right : cFastB 17 17 7 74 17 17 = 88 := by decide +kernel
private theorem root_w15ProjectionD11Device23_right : Nat.sqrt 88 = 9 := by decide +kernel
private theorem cm_w15ProjectionD11Device23_right : buildCMid 17 17 7 74 (nmin (57 + 1) 17) 0 = cML_w15ProjectionD11Device23_right := by decide +kernel
private theorem rl_w15ProjectionD11Device23_right : buildRInf 1 88 200 1 = rIL_w15ProjectionD11Device23_right := by decide +kernel
private theorem w15ProjectionD11Device23_right_0 : pluckerChunk 57 17 17 7 74 1 9 cML_w15ProjectionD11Device23_right rIL_w15ProjectionD11Device23_right 88 26 65 0 0 = (59912, 293254) := by decide +kernel
private theorem w15ProjectionD11Device23_right_1 : pluckerChunk 57 17 17 7 74 1 9 cML_w15ProjectionD11Device23_right rIL_w15ProjectionD11Device23_right 88 26 39 59912 293254 = (121860, 1552566) := by decide +kernel
private theorem w15ProjectionD11Device23_right_2 : pluckerChunk 57 17 17 7 74 1 9 cML_w15ProjectionD11Device23_right rIL_w15ProjectionD11Device23_right 88 26 13 121860 1552566 = (131336, 1938424) := by decide +kernel
private theorem w15ProjectionD11Device23_right_3 : pluckerChunk 57 17 17 7 74 1 9 cML_w15ProjectionD11Device23_right rIL_w15ProjectionD11Device23_right 88 13 0 131336 1938424 = (131336, 1938424) := by decide +kernel
private theorem w15ProjectionD11Device23_right : pluckerUGFast 57 17 17 7 74 1 = (131336, 1938424) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device23_right root_w15ProjectionD11Device23_right cm_w15ProjectionD11Device23_right rl_w15ProjectionD11Device23_right
  rw [show 17 + 74 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device23_right_0]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device23_right_1]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device23_right_2]
  exact w15ProjectionD11Device23_right_3
private def cML_w15ProjectionD11Device23_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_w15ProjectionD11Device23_left : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87]
private theorem cMF_w15ProjectionD11Device23_left : cFastB 17 17 7 74 17 17 = 88 := by decide +kernel
private theorem root_w15ProjectionD11Device23_left : Nat.sqrt 88 = 9 := by decide +kernel
private theorem cm_w15ProjectionD11Device23_left : buildCMid 17 17 7 74 (nmin (57 + 1) 17) 0 = cML_w15ProjectionD11Device23_left := by decide +kernel
private theorem rl_w15ProjectionD11Device23_left : buildRInf 1 88 200 1 = rIL_w15ProjectionD11Device23_left := by decide +kernel
private theorem w15ProjectionD11Device23_left_0 : pluckerChunk 57 17 17 7 74 1 9 cML_w15ProjectionD11Device23_left rIL_w15ProjectionD11Device23_left 88 26 65 0 0 = (59912, 293254) := by decide +kernel
private theorem w15ProjectionD11Device23_left_1 : pluckerChunk 57 17 17 7 74 1 9 cML_w15ProjectionD11Device23_left rIL_w15ProjectionD11Device23_left 88 26 39 59912 293254 = (121860, 1552566) := by decide +kernel
private theorem w15ProjectionD11Device23_left_2 : pluckerChunk 57 17 17 7 74 1 9 cML_w15ProjectionD11Device23_left rIL_w15ProjectionD11Device23_left 88 26 13 121860 1552566 = (131336, 1938424) := by decide +kernel
private theorem w15ProjectionD11Device23_left_3 : pluckerChunk 57 17 17 7 74 1 9 cML_w15ProjectionD11Device23_left rIL_w15ProjectionD11Device23_left 88 13 0 131336 1938424 = (131336, 1938424) := by decide +kernel
private theorem w15ProjectionD11Device23_left : pluckerUGFast 57 17 17 7 74 1 = (131336, 1938424) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device23_left root_w15ProjectionD11Device23_left cm_w15ProjectionD11Device23_left rl_w15ProjectionD11Device23_left
  rw [show 17 + 74 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device23_left_0]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device23_left_1]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device23_left_2]
  exact w15ProjectionD11Device23_left_3
theorem w15ProjectionD11Device23_ok : proved 2341 2600 w15ProjectionD11Device23 := by
  change skewCheck 2341 2600 179 1 ⟨42,57,17,17,7,1,144⟩ = true
  exact skewCheck_of_vals w15ProjectionD11Device23_count w15ProjectionD11Device23_rank w15ProjectionD11Device23_left w15ProjectionD11Device23_right (by decide +kernel)

def w15ProjectionD11Device24 : Device := ⟨⟨78,107,31,31,12,21,405⟩, 269, 2⟩
private theorem w15ProjectionD11Device24_count : triStatsFast 107 31 31 12 = (24050, 1466920, 471120) := by decide +kernel
private theorem w15ProjectionD11Device24_rank_0 : triRankChunk 78 31 31 12 70 38 0 = 242683 := by decide +kernel
private theorem w15ProjectionD11Device24_rank_1 : triRankChunk 78 31 31 12 38 0 242683 = 551563 := by decide +kernel
private theorem w15ProjectionD11Device24_rank : triRankFastB 78 107 31 31 12 = 551563 := by
  apply triRankFastB_of_chunk
  rw [show 107 + 1 = 70 + 38 by decide, triRankChunk_add, Nat.zero_add, w15ProjectionD11Device24_rank_0]
  exact w15ProjectionD11Device24_rank_1
private def cML_w15ProjectionD11Device24_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 194, 205, 215, 224, 232, 239, 245, 250, 254, 257, 259]
private def rIL_w15ProjectionD11Device24_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243]
private theorem cMF_w15ProjectionD11Device24_right : cFastB 31 31 12 138 31 31 = 260 := by decide +kernel
private theorem root_w15ProjectionD11Device24_right : Nat.sqrt 260 = 16 := by decide +kernel
private theorem cm_w15ProjectionD11Device24_right : buildCMid 31 31 12 138 (nmin (107 + 1) 31) 0 = cML_w15ProjectionD11Device24_right := by decide +kernel
private theorem rl_w15ProjectionD11Device24_right : buildRInf 21 260 200 1 = rIL_w15ProjectionD11Device24_right := by decide +kernel
private theorem w15ProjectionD11Device24_right_0 : pluckerChunk 107 31 31 12 138 21 16 cML_w15ProjectionD11Device24_right rIL_w15ProjectionD11Device24_right 260 26 143 0 0 = (129451, 3087566) := by decide +kernel
private theorem w15ProjectionD11Device24_right_1 : pluckerChunk 107 31 31 12 138 21 16 cML_w15ProjectionD11Device24_right rIL_w15ProjectionD11Device24_right 260 26 117 129451 3087566 = (516359, 15936841) := by decide +kernel
private theorem w15ProjectionD11Device24_right_2 : pluckerChunk 107 31 31 12 138 21 16 cML_w15ProjectionD11Device24_right rIL_w15ProjectionD11Device24_right 260 26 91 516359 15936841 = (742195, 28994925) := by decide +kernel
private theorem w15ProjectionD11Device24_right_3 : pluckerChunk 107 31 31 12 138 21 16 cML_w15ProjectionD11Device24_right rIL_w15ProjectionD11Device24_right 260 26 65 742195 28994925 = (798832, 33566237) := by decide +kernel
private theorem w15ProjectionD11Device24_right_4 : pluckerChunk 107 31 31 12 138 21 16 cML_w15ProjectionD11Device24_right rIL_w15ProjectionD11Device24_right 260 26 39 798832 33566237 = (798832, 33566237) := by decide +kernel
private theorem w15ProjectionD11Device24_right_5 : pluckerChunk 107 31 31 12 138 21 16 cML_w15ProjectionD11Device24_right rIL_w15ProjectionD11Device24_right 260 26 13 798832 33566237 = (798832, 33566237) := by decide +kernel
private theorem w15ProjectionD11Device24_right_6 : pluckerChunk 107 31 31 12 138 21 16 cML_w15ProjectionD11Device24_right rIL_w15ProjectionD11Device24_right 260 13 0 798832 33566237 = (798832, 33566237) := by decide +kernel
private theorem w15ProjectionD11Device24_right : pluckerUGFast 107 31 31 12 138 21 = (798832, 33566237) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device24_right root_w15ProjectionD11Device24_right cm_w15ProjectionD11Device24_right rl_w15ProjectionD11Device24_right
  rw [show 31 + 138 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device24_right_0]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device24_right_1]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device24_right_2]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device24_right_3]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device24_right_4]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device24_right_5]
  exact w15ProjectionD11Device24_right_6
private def cML_w15ProjectionD11Device24_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 194, 205, 215, 224, 232, 239, 245, 250, 254, 257, 259]
private def rIL_w15ProjectionD11Device24_left : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247]
private theorem cMF_w15ProjectionD11Device24_left : cFastB 31 31 12 138 31 31 = 260 := by decide +kernel
private theorem root_w15ProjectionD11Device24_left : Nat.sqrt 260 = 16 := by decide +kernel
private theorem cm_w15ProjectionD11Device24_left : buildCMid 31 31 12 138 (nmin (107 + 1) 31) 0 = cML_w15ProjectionD11Device24_left := by decide +kernel
private theorem rl_w15ProjectionD11Device24_left : buildRInf 2 260 200 1 = rIL_w15ProjectionD11Device24_left := by decide +kernel
private theorem w15ProjectionD11Device24_left_0 : pluckerChunk 107 31 31 12 138 2 16 cML_w15ProjectionD11Device24_left rIL_w15ProjectionD11Device24_left 260 26 143 0 0 = (162302, 786134) := by decide +kernel
private theorem w15ProjectionD11Device24_left_1 : pluckerChunk 107 31 31 12 138 2 16 cML_w15ProjectionD11Device24_left rIL_w15ProjectionD11Device24_left 260 26 117 162302 786134 = (692077, 7035434) := by decide +kernel
private theorem w15ProjectionD11Device24_left_2 : pluckerChunk 107 31 31 12 138 2 16 cML_w15ProjectionD11Device24_left rIL_w15ProjectionD11Device24_left 260 26 91 692077 7035434 = (1080736, 20249523) := by decide +kernel
private theorem w15ProjectionD11Device24_left_3 : pluckerChunk 107 31 31 12 138 2 16 cML_w15ProjectionD11Device24_left rIL_w15ProjectionD11Device24_left 260 26 65 1080736 20249523 = (1293650, 32846263) := by decide +kernel
private theorem w15ProjectionD11Device24_left_4 : pluckerChunk 107 31 31 12 138 2 16 cML_w15ProjectionD11Device24_left rIL_w15ProjectionD11Device24_left 260 26 39 1293650 32846263 = (1344592, 37001228) := by decide +kernel
private theorem w15ProjectionD11Device24_left_5 : pluckerChunk 107 31 31 12 138 2 16 cML_w15ProjectionD11Device24_left rIL_w15ProjectionD11Device24_left 260 26 13 1344592 37001228 = (1344647, 37006936) := by decide +kernel
private theorem w15ProjectionD11Device24_left_6 : pluckerChunk 107 31 31 12 138 2 16 cML_w15ProjectionD11Device24_left rIL_w15ProjectionD11Device24_left 260 13 0 1344647 37006936 = (1344647, 37006936) := by decide +kernel
private theorem w15ProjectionD11Device24_left : pluckerUGFast 107 31 31 12 138 2 = (1344647, 37006936) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device24_left root_w15ProjectionD11Device24_left cm_w15ProjectionD11Device24_left rl_w15ProjectionD11Device24_left
  rw [show 31 + 138 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device24_left_0]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device24_left_1]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device24_left_2]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device24_left_3]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device24_left_4]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device24_left_5]
  exact w15ProjectionD11Device24_left_6
theorem w15ProjectionD11Device24_ok : proved 2341 2600 w15ProjectionD11Device24 := by
  change skewCheck 2341 2600 269 2 ⟨78,107,31,31,12,21,405⟩ = true
  exact skewCheck_of_vals w15ProjectionD11Device24_count w15ProjectionD11Device24_rank w15ProjectionD11Device24_left w15ProjectionD11Device24_right (by decide +kernel)


end Koala7039.Projection

end BundlePiece3

section BundlePiece4

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

def w15ProjectionD11Device25 : Device := ⟨⟨62,85,24,24,9,11,534⟩, 179, 1⟩
private theorem w15ProjectionD11Device25_count : triStatsFast 85 24 24 9 = (11840, 571880, 178430) := by decide +kernel
private theorem w15ProjectionD11Device25_rank_0 : triRankChunk 62 24 24 9 70 16 0 = 178905 := by decide +kernel
private theorem w15ProjectionD11Device25_rank_1 : triRankChunk 62 24 24 9 16 0 178905 = 217615 := by decide +kernel
private theorem w15ProjectionD11Device25_rank : triRankFastB 62 85 24 24 9 = 217615 := by
  apply triRankFastB_of_chunk
  rw [show 85 + 1 = 70 + 16 by decide, triRankChunk_add, Nat.zero_add, w15ProjectionD11Device25_rank_0]
  exact w15ProjectionD11Device25_rank_1
private def cML_w15ProjectionD11Device25_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 124, 132, 139, 145, 150, 154, 157, 159]
private def rIL_w15ProjectionD11Device25_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144]
private theorem cMF_w15ProjectionD11Device25_right : cFastB 24 24 9 109 24 24 = 160 := by decide +kernel
private theorem root_w15ProjectionD11Device25_right : Nat.sqrt 160 = 12 := by decide +kernel
private theorem cm_w15ProjectionD11Device25_right : buildCMid 24 24 9 109 (nmin (85 + 1) 24) 0 = cML_w15ProjectionD11Device25_right := by decide +kernel
private theorem rl_w15ProjectionD11Device25_right : buildRInf 11 160 200 1 = rIL_w15ProjectionD11Device25_right := by decide +kernel
private theorem w15ProjectionD11Device25_right_0 : pluckerChunk 85 24 24 9 109 11 12 cML_w15ProjectionD11Device25_right rIL_w15ProjectionD11Device25_right 160 26 107 0 0 = (105836, 1484597) := by decide +kernel
private theorem w15ProjectionD11Device25_right_1 : pluckerChunk 85 24 24 9 109 11 12 cML_w15ProjectionD11Device25_right rIL_w15ProjectionD11Device25_right 160 26 81 105836 1484597 = (292022, 6730877) := by decide +kernel
private theorem w15ProjectionD11Device25_right_2 : pluckerChunk 85 24 24 9 109 11 12 cML_w15ProjectionD11Device25_right rIL_w15ProjectionD11Device25_right 160 26 55 292022 6730877 = (370064, 10843787) := by decide +kernel
private theorem w15ProjectionD11Device25_right_3 : pluckerChunk 85 24 24 9 109 11 12 cML_w15ProjectionD11Device25_right rIL_w15ProjectionD11Device25_right 160 26 29 370064 10843787 = (373658, 11106368) := by decide +kernel
private theorem w15ProjectionD11Device25_right_4 : pluckerChunk 85 24 24 9 109 11 12 cML_w15ProjectionD11Device25_right rIL_w15ProjectionD11Device25_right 160 26 3 373658 11106368 = (373658, 11106368) := by decide +kernel
private theorem w15ProjectionD11Device25_right_5 : pluckerChunk 85 24 24 9 109 11 12 cML_w15ProjectionD11Device25_right rIL_w15ProjectionD11Device25_right 160 3 0 373658 11106368 = (373658, 11106368) := by decide +kernel
private theorem w15ProjectionD11Device25_right : pluckerUGFast 85 24 24 9 109 11 = (373658, 11106368) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device25_right root_w15ProjectionD11Device25_right cm_w15ProjectionD11Device25_right rl_w15ProjectionD11Device25_right
  rw [show 24 + 109 = 26 + 107 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device25_right_0]
  rw [show 107 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device25_right_1]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device25_right_2]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device25_right_3]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device25_right_4]
  exact w15ProjectionD11Device25_right_5
private def cML_w15ProjectionD11Device25_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 124, 132, 139, 145, 150, 154, 157, 159]
private def rIL_w15ProjectionD11Device25_left : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153]
private theorem cMF_w15ProjectionD11Device25_left : cFastB 24 24 9 109 24 24 = 160 := by decide +kernel
private theorem root_w15ProjectionD11Device25_left : Nat.sqrt 160 = 12 := by decide +kernel
private theorem cm_w15ProjectionD11Device25_left : buildCMid 24 24 9 109 (nmin (85 + 1) 24) 0 = cML_w15ProjectionD11Device25_left := by decide +kernel
private theorem rl_w15ProjectionD11Device25_left : buildRInf 1 160 200 1 = rIL_w15ProjectionD11Device25_left := by decide +kernel
private theorem w15ProjectionD11Device25_left_0 : pluckerChunk 85 24 24 9 109 1 12 cML_w15ProjectionD11Device25_left rIL_w15ProjectionD11Device25_left 160 26 107 0 0 = (122816, 484900) := by decide +kernel
private theorem w15ProjectionD11Device25_left_1 : pluckerChunk 85 24 24 9 109 1 12 cML_w15ProjectionD11Device25_left rIL_w15ProjectionD11Device25_left 160 26 81 122816 484900 = (366380, 4070321) := by decide +kernel
private theorem w15ProjectionD11Device25_left_2 : pluckerChunk 85 24 24 9 109 1 12 cML_w15ProjectionD11Device25_left rIL_w15ProjectionD11Device25_left 160 26 55 366380 4070321 = (504986, 9467765) := by decide +kernel
private theorem w15ProjectionD11Device25_left_3 : pluckerChunk 85 24 24 9 109 1 12 cML_w15ProjectionD11Device25_left rIL_w15ProjectionD11Device25_left 160 26 29 504986 9467765 = (540587, 11649105) := by decide +kernel
private theorem w15ProjectionD11Device25_left_4 : pluckerChunk 85 24 24 9 109 1 12 cML_w15ProjectionD11Device25_left rIL_w15ProjectionD11Device25_left 160 26 3 540587 11649105 = (540620, 11651825) := by decide +kernel
private theorem w15ProjectionD11Device25_left_5 : pluckerChunk 85 24 24 9 109 1 12 cML_w15ProjectionD11Device25_left rIL_w15ProjectionD11Device25_left 160 3 0 540620 11651825 = (540620, 11651825) := by decide +kernel
private theorem w15ProjectionD11Device25_left : pluckerUGFast 85 24 24 9 109 1 = (540620, 11651825) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device25_left root_w15ProjectionD11Device25_left cm_w15ProjectionD11Device25_left rl_w15ProjectionD11Device25_left
  rw [show 24 + 109 = 26 + 107 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device25_left_0]
  rw [show 107 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device25_left_1]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device25_left_2]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device25_left_3]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device25_left_4]
  exact w15ProjectionD11Device25_left_5
theorem w15ProjectionD11Device25_ok : proved 2341 2600 w15ProjectionD11Device25 := by
  change skewCheck 2341 2600 179 1 ⟨62,85,24,24,9,11,534⟩ = true
  exact skewCheck_of_vals w15ProjectionD11Device25_count w15ProjectionD11Device25_rank w15ProjectionD11Device25_left w15ProjectionD11Device25_right (by decide +kernel)

def w15ProjectionD11Device26 : Device := ⟨⟨60,82,25,25,10,8,247⟩, 179, 2⟩
private theorem w15ProjectionD11Device26_count : triStatsFast 82 25 25 10 = (12408, 583528, 196130) := by decide +kernel
private theorem w15ProjectionD11Device26_rank_0 : triRankChunk 60 25 25 10 70 13 0 = 195774 := by decide +kernel
private theorem w15ProjectionD11Device26_rank_1 : triRankChunk 60 25 25 10 13 0 195774 = 218786 := by decide +kernel
private theorem w15ProjectionD11Device26_rank : triRankFastB 60 82 25 25 10 = 218786 := by
  apply triRankFastB_of_chunk
  rw [show 82 + 1 = 70 + 13 by decide, triRankChunk_add, Nat.zero_add, w15ProjectionD11Device26_rank_0]
  exact w15ProjectionD11Device26_rank_1
private def cML_w15ProjectionD11Device26_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 131, 140, 148, 155, 161, 166, 170, 173, 175]
private def rIL_w15ProjectionD11Device26_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164]
private theorem cMF_w15ProjectionD11Device26_right : cFastB 25 25 10 107 25 25 = 176 := by decide +kernel
private theorem root_w15ProjectionD11Device26_right : Nat.sqrt 176 = 13 := by decide +kernel
private theorem cm_w15ProjectionD11Device26_right : buildCMid 25 25 10 107 (nmin (82 + 1) 25) 0 = cML_w15ProjectionD11Device26_right := by decide +kernel
private theorem rl_w15ProjectionD11Device26_right : buildRInf 8 176 200 1 = rIL_w15ProjectionD11Device26_right := by decide +kernel
private theorem w15ProjectionD11Device26_right_0 : pluckerChunk 82 25 25 10 107 8 13 cML_w15ProjectionD11Device26_right rIL_w15ProjectionD11Device26_right 176 26 106 0 0 = (107847, 1175724) := by decide +kernel
private theorem w15ProjectionD11Device26_right_1 : pluckerChunk 82 25 25 10 107 8 13 cML_w15ProjectionD11Device26_right rIL_w15ProjectionD11Device26_right 176 26 80 107847 1175724 = (316372, 6153765) := by decide +kernel
private theorem w15ProjectionD11Device26_right_2 : pluckerChunk 82 25 25 10 107 8 13 cML_w15ProjectionD11Device26_right rIL_w15ProjectionD11Device26_right 176 26 54 316372 6153765 = (406036, 10495259) := by decide +kernel
private theorem w15ProjectionD11Device26_right_3 : pluckerChunk 82 25 25 10 107 8 13 cML_w15ProjectionD11Device26_right rIL_w15ProjectionD11Device26_right 176 26 28 406036 10495259 = (411238, 10853086) := by decide +kernel
private theorem w15ProjectionD11Device26_right_4 : pluckerChunk 82 25 25 10 107 8 13 cML_w15ProjectionD11Device26_right rIL_w15ProjectionD11Device26_right 176 26 2 411238 10853086 = (411238, 10853086) := by decide +kernel
private theorem w15ProjectionD11Device26_right_5 : pluckerChunk 82 25 25 10 107 8 13 cML_w15ProjectionD11Device26_right rIL_w15ProjectionD11Device26_right 176 2 0 411238 10853086 = (411238, 10853086) := by decide +kernel
private theorem w15ProjectionD11Device26_right : pluckerUGFast 82 25 25 10 107 8 = (411238, 10853086) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device26_right root_w15ProjectionD11Device26_right cm_w15ProjectionD11Device26_right rl_w15ProjectionD11Device26_right
  rw [show 25 + 107 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device26_right_0]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device26_right_1]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device26_right_2]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device26_right_3]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device26_right_4]
  exact w15ProjectionD11Device26_right_5
private def cML_w15ProjectionD11Device26_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 131, 140, 148, 155, 161, 166, 170, 173, 175]
private def rIL_w15ProjectionD11Device26_left : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173]
private theorem cMF_w15ProjectionD11Device26_left : cFastB 25 25 10 107 25 25 = 176 := by decide +kernel
private theorem root_w15ProjectionD11Device26_left : Nat.sqrt 176 = 13 := by decide +kernel
private theorem cm_w15ProjectionD11Device26_left : buildCMid 25 25 10 107 (nmin (82 + 1) 25) 0 = cML_w15ProjectionD11Device26_left := by decide +kernel
private theorem rl_w15ProjectionD11Device26_left : buildRInf 2 176 200 1 = rIL_w15ProjectionD11Device26_left := by decide +kernel
private theorem w15ProjectionD11Device26_left_0 : pluckerChunk 82 25 25 10 107 2 13 cML_w15ProjectionD11Device26_left rIL_w15ProjectionD11Device26_left 176 26 106 0 0 = (118155, 577864) := by decide +kernel
private theorem w15ProjectionD11Device26_left_1 : pluckerChunk 82 25 25 10 107 2 13 cML_w15ProjectionD11Device26_left rIL_w15ProjectionD11Device26_left 176 26 80 118155 577864 = (366140, 4423998) := by decide +kernel
private theorem w15ProjectionD11Device26_left_2 : pluckerChunk 82 25 25 10 107 2 13 cML_w15ProjectionD11Device26_left rIL_w15ProjectionD11Device26_left 176 26 54 366140 4423998 = (498246, 9663128) := by decide +kernel
private theorem w15ProjectionD11Device26_left_3 : pluckerChunk 82 25 25 10 107 2 13 cML_w15ProjectionD11Device26_left rIL_w15ProjectionD11Device26_left 176 26 28 498246 9663128 = (523246, 11189361) := by decide +kernel
private theorem w15ProjectionD11Device26_left_4 : pluckerChunk 82 25 25 10 107 2 13 cML_w15ProjectionD11Device26_left rIL_w15ProjectionD11Device26_left 176 26 2 523246 11189361 = (523246, 11189361) := by decide +kernel
private theorem w15ProjectionD11Device26_left_5 : pluckerChunk 82 25 25 10 107 2 13 cML_w15ProjectionD11Device26_left rIL_w15ProjectionD11Device26_left 176 2 0 523246 11189361 = (523246, 11189361) := by decide +kernel
private theorem w15ProjectionD11Device26_left : pluckerUGFast 82 25 25 10 107 2 = (523246, 11189361) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device26_left root_w15ProjectionD11Device26_left cm_w15ProjectionD11Device26_left rl_w15ProjectionD11Device26_left
  rw [show 25 + 107 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device26_left_0]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device26_left_1]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device26_left_2]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device26_left_3]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device26_left_4]
  exact w15ProjectionD11Device26_left_5
theorem w15ProjectionD11Device26_ok : proved 2341 2600 w15ProjectionD11Device26 := by
  change skewCheck 2341 2600 179 2 ⟨60,82,25,25,10,8,247⟩ = true
  exact skewCheck_of_vals w15ProjectionD11Device26_count w15ProjectionD11Device26_rank w15ProjectionD11Device26_left w15ProjectionD11Device26_right (by decide +kernel)

def w15ProjectionD11Device27 : Device := ⟨⟨79,108,32,32,13,22,204⟩, 279, 1⟩
private theorem w15ProjectionD11Device27_count : triStatsFast 108 32 32 13 = (26040, 1607550, 529725) := by decide +kernel
private theorem w15ProjectionD11Device27_rank_0 : triRankChunk 79 32 32 13 70 39 0 = 263231 := by decide +kernel
private theorem w15ProjectionD11Device27_rank_1 : triRankChunk 79 32 32 13 39 0 263231 = 605041 := by decide +kernel
private theorem w15ProjectionD11Device27_rank : triRankFastB 79 108 32 32 13 = 605041 := by
  apply triRankFastB_of_chunk
  rw [show 108 + 1 = 70 + 39 by decide, triRankChunk_add, Nat.zero_add, w15ProjectionD11Device27_rank_0]
  exact w15ProjectionD11Device27_rank_1
private def cML_w15ProjectionD11Device27_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 202, 214, 225, 235, 244, 252, 259, 265, 270, 274, 277, 279]
private def rIL_w15ProjectionD11Device27_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271]
private theorem cMF_w15ProjectionD11Device27_right : cFastB 32 32 13 140 32 32 = 280 := by decide +kernel
private theorem root_w15ProjectionD11Device27_right : Nat.sqrt 280 = 16 := by decide +kernel
private theorem cm_w15ProjectionD11Device27_right : buildCMid 32 32 13 140 (nmin (108 + 1) 32) 0 = cML_w15ProjectionD11Device27_right := by decide +kernel
private theorem rl_w15ProjectionD11Device27_right : buildRInf 22 280 200 1 = rIL_w15ProjectionD11Device27_right := by decide +kernel
private theorem w15ProjectionD11Device27_right_0 : pluckerChunk 108 32 32 13 140 22 16 cML_w15ProjectionD11Device27_right rIL_w15ProjectionD11Device27_right 280 26 146 0 0 = (129451, 3217017) := by decide +kernel
private theorem w15ProjectionD11Device27_right_1 : pluckerChunk 108 32 32 13 140 22 16 cML_w15ProjectionD11Device27_right rIL_w15ProjectionD11Device27_right 280 26 120 129451 3217017 = (543155, 17102574) := by decide +kernel
private theorem w15ProjectionD11Device27_right_2 : pluckerChunk 108 32 32 13 140 22 16 cML_w15ProjectionD11Device27_right rIL_w15ProjectionD11Device27_right 280 26 94 543155 17102574 = (789765, 31377094) := by decide +kernel
private theorem w15ProjectionD11Device27_right_3 : pluckerChunk 108 32 32 13 140 22 16 cML_w15ProjectionD11Device27_right rIL_w15ProjectionD11Device27_right 280 26 68 789765 31377094 = (853656, 36548022) := by decide +kernel
private theorem w15ProjectionD11Device27_right_4 : pluckerChunk 108 32 32 13 140 22 16 cML_w15ProjectionD11Device27_right rIL_w15ProjectionD11Device27_right 280 26 42 853656 36548022 = (853665, 36548981) := by decide +kernel
private theorem w15ProjectionD11Device27_right_5 : pluckerChunk 108 32 32 13 140 22 16 cML_w15ProjectionD11Device27_right rIL_w15ProjectionD11Device27_right 280 26 16 853665 36548981 = (853665, 36548981) := by decide +kernel
private theorem w15ProjectionD11Device27_right_6 : pluckerChunk 108 32 32 13 140 22 16 cML_w15ProjectionD11Device27_right rIL_w15ProjectionD11Device27_right 280 16 0 853665 36548981 = (853665, 36548981) := by decide +kernel
private theorem w15ProjectionD11Device27_right : pluckerUGFast 108 32 32 13 140 22 = (853665, 36548981) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device27_right root_w15ProjectionD11Device27_right cm_w15ProjectionD11Device27_right rl_w15ProjectionD11Device27_right
  rw [show 32 + 140 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device27_right_0]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device27_right_1]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device27_right_2]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device27_right_3]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device27_right_4]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device27_right_5]
  exact w15ProjectionD11Device27_right_6
private def cML_w15ProjectionD11Device27_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 202, 214, 225, 235, 244, 252, 259, 265, 270, 274, 277, 279]
private def rIL_w15ProjectionD11Device27_left : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269]
private theorem cMF_w15ProjectionD11Device27_left : cFastB 32 32 13 140 32 32 = 280 := by decide +kernel
private theorem root_w15ProjectionD11Device27_left : Nat.sqrt 280 = 16 := by decide +kernel
private theorem cm_w15ProjectionD11Device27_left : buildCMid 32 32 13 140 (nmin (108 + 1) 32) 0 = cML_w15ProjectionD11Device27_left := by decide +kernel
private theorem rl_w15ProjectionD11Device27_left : buildRInf 1 280 200 1 = rIL_w15ProjectionD11Device27_left := by decide +kernel
private theorem w15ProjectionD11Device27_left_0 : pluckerChunk 108 32 32 13 140 1 16 cML_w15ProjectionD11Device27_left rIL_w15ProjectionD11Device27_left 280 26 146 0 0 = (165760, 637020) := by decide +kernel
private theorem w15ProjectionD11Device27_left_1 : pluckerChunk 108 32 32 13 140 1 16 cML_w15ProjectionD11Device27_left rIL_w15ProjectionD11Device27_left 280 26 120 165760 637020 = (748602, 6316946) := by decide +kernel
private theorem w15ProjectionD11Device27_left_2 : pluckerChunk 108 32 32 13 140 1 16 cML_w15ProjectionD11Device27_left rIL_w15ProjectionD11Device27_left 280 26 94 748602 6316946 = (1197255, 19953949) := by decide +kernel
private theorem w15ProjectionD11Device27_left_3 : pluckerChunk 108 32 32 13 140 1 16 cML_w15ProjectionD11Device27_left rIL_w15ProjectionD11Device27_left 280 26 68 1197255 19953949 = (1456865, 34394479) := by decide +kernel
private theorem w15ProjectionD11Device27_left_4 : pluckerChunk 108 32 32 13 140 1 16 cML_w15ProjectionD11Device27_left rIL_w15ProjectionD11Device27_left 280 26 42 1456865 34394479 = (1535830, 40613091) := by decide +kernel
private theorem w15ProjectionD11Device27_left_5 : pluckerChunk 108 32 32 13 140 1 16 cML_w15ProjectionD11Device27_left rIL_w15ProjectionD11Device27_left 280 26 16 1535830 40613091 = (1537010, 40730395) := by decide +kernel
private theorem w15ProjectionD11Device27_left_6 : pluckerChunk 108 32 32 13 140 1 16 cML_w15ProjectionD11Device27_left rIL_w15ProjectionD11Device27_left 280 16 0 1537010 40730395 = (1537010, 40730395) := by decide +kernel
private theorem w15ProjectionD11Device27_left : pluckerUGFast 108 32 32 13 140 1 = (1537010, 40730395) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device27_left root_w15ProjectionD11Device27_left cm_w15ProjectionD11Device27_left rl_w15ProjectionD11Device27_left
  rw [show 32 + 140 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device27_left_0]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device27_left_1]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device27_left_2]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device27_left_3]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device27_left_4]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device27_left_5]
  exact w15ProjectionD11Device27_left_6
theorem w15ProjectionD11Device27_ok : proved 2341 2600 w15ProjectionD11Device27 := by
  change skewCheck 2341 2600 279 1 ⟨79,108,32,32,13,22,204⟩ = true
  exact skewCheck_of_vals w15ProjectionD11Device27_count w15ProjectionD11Device27_rank w15ProjectionD11Device27_left w15ProjectionD11Device27_right (by decide +kernel)

def w15ProjectionD11Device28 : Device := ⟨⟨74,101,31,31,13,9,78⟩, 279, 1⟩
private theorem w15ProjectionD11Device28_count : triStatsFast 101 31 31 13 = (23009, 1334123, 454538) := by decide +kernel
private theorem w15ProjectionD11Device28_rank_0 : triRankChunk 74 31 31 13 70 32 0 = 270253 := by decide +kernel
private theorem w15ProjectionD11Device28_rank_1 : triRankChunk 74 31 31 13 32 0 270253 = 499146 := by decide +kernel
private theorem w15ProjectionD11Device28_rank : triRankFastB 74 101 31 31 13 = 499146 := by
  apply triRankFastB_of_chunk
  rw [show 101 + 1 = 70 + 32 by decide, triRankChunk_add, Nat.zero_add, w15ProjectionD11Device28_rank_0]
  exact w15ProjectionD11Device28_rank_1
private def cML_w15ProjectionD11Device28_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 188, 200, 211, 221, 230, 238, 245, 251, 256, 260, 263, 265]
private def rIL_w15ProjectionD11Device28_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265]
private theorem cMF_w15ProjectionD11Device28_right : cFastB 31 31 13 132 31 31 = 266 := by decide +kernel
private theorem root_w15ProjectionD11Device28_right : Nat.sqrt 266 = 16 := by decide +kernel
private theorem cm_w15ProjectionD11Device28_right : buildCMid 31 31 13 132 (nmin (101 + 1) 31) 0 = cML_w15ProjectionD11Device28_right := by decide +kernel
private theorem rl_w15ProjectionD11Device28_right : buildRInf 9 266 200 1 = rIL_w15ProjectionD11Device28_right := by decide +kernel
private theorem w15ProjectionD11Device28_right_0 : pluckerChunk 101 31 31 13 132 9 16 cML_w15ProjectionD11Device28_right rIL_w15ProjectionD11Device28_right 266 26 137 0 0 = (139825, 1656710) := by decide +kernel
private theorem w15ProjectionD11Device28_right_1 : pluckerChunk 101 31 31 13 132 9 16 cML_w15ProjectionD11Device28_right rIL_w15ProjectionD11Device28_right 266 26 111 139825 1656710 = (579282, 10744938) := by decide +kernel
private theorem w15ProjectionD11Device28_right_2 : pluckerChunk 101 31 31 13 132 9 16 cML_w15ProjectionD11Device28_right rIL_w15ProjectionD11Device28_right 266 26 85 579282 10744938 = (857508, 23299441) := by decide +kernel
private theorem w15ProjectionD11Device28_right_3 : pluckerChunk 101 31 31 13 132 9 16 cML_w15ProjectionD11Device28_right rIL_w15ProjectionD11Device28_right 266 26 59 857508 23299441 = (957213, 30195796) := by decide +kernel
private theorem w15ProjectionD11Device28_right_4 : pluckerChunk 101 31 31 13 132 9 16 cML_w15ProjectionD11Device28_right rIL_w15ProjectionD11Device28_right 266 26 33 957213 30195796 = (959528, 30405268) := by decide +kernel
private theorem w15ProjectionD11Device28_right_5 : pluckerChunk 101 31 31 13 132 9 16 cML_w15ProjectionD11Device28_right rIL_w15ProjectionD11Device28_right 266 26 7 959528 30405268 = (959528, 30405268) := by decide +kernel
private theorem w15ProjectionD11Device28_right_6 : pluckerChunk 101 31 31 13 132 9 16 cML_w15ProjectionD11Device28_right rIL_w15ProjectionD11Device28_right 266 7 0 959528 30405268 = (959528, 30405268) := by decide +kernel
private theorem w15ProjectionD11Device28_right : pluckerUGFast 101 31 31 13 132 9 = (959528, 30405268) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device28_right root_w15ProjectionD11Device28_right cm_w15ProjectionD11Device28_right rl_w15ProjectionD11Device28_right
  rw [show 31 + 132 = 26 + 137 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device28_right_0]
  rw [show 137 = 26 + 111 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device28_right_1]
  rw [show 111 = 26 + 85 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device28_right_2]
  rw [show 85 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device28_right_3]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device28_right_4]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device28_right_5]
  exact w15ProjectionD11Device28_right_6
private def cML_w15ProjectionD11Device28_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 188, 200, 211, 221, 230, 238, 245, 251, 256, 260, 263, 265]
private def rIL_w15ProjectionD11Device28_left : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253]
private theorem cMF_w15ProjectionD11Device28_left : cFastB 31 31 13 132 31 31 = 266 := by decide +kernel
private theorem root_w15ProjectionD11Device28_left : Nat.sqrt 266 = 16 := by decide +kernel
private theorem cm_w15ProjectionD11Device28_left : buildCMid 31 31 13 132 (nmin (101 + 1) 31) 0 = cML_w15ProjectionD11Device28_left := by decide +kernel
private theorem rl_w15ProjectionD11Device28_left : buildRInf 1 266 200 1 = rIL_w15ProjectionD11Device28_left := by decide +kernel
private theorem w15ProjectionD11Device28_left_0 : pluckerChunk 101 31 31 13 132 1 16 cML_w15ProjectionD11Device28_left rIL_w15ProjectionD11Device28_left 266 26 137 0 0 = (153657, 590862) := by decide +kernel
private theorem w15ProjectionD11Device28_left_1 : pluckerChunk 101 31 31 13 132 1 16 cML_w15ProjectionD11Device28_left rIL_w15ProjectionD11Device28_left 266 26 111 153657 590862 = (666214, 5763924) := by decide +kernel
private theorem w15ProjectionD11Device28_left_2 : pluckerChunk 101 31 31 13 132 1 16 cML_w15ProjectionD11Device28_left rIL_w15ProjectionD11Device28_left 266 26 85 666214 5763924 = (1040281, 17468368) := by decide +kernel
private theorem w15ProjectionD11Device28_left_3 : pluckerChunk 101 31 31 13 132 1 16 cML_w15ProjectionD11Device28_left rIL_w15ProjectionD11Device28_left 266 26 59 1040281 17468368 = (1234646, 28395920) := by decide +kernel
private theorem w15ProjectionD11Device28_left_4 : pluckerChunk 101 31 31 13 132 1 16 cML_w15ProjectionD11Device28_left rIL_w15ProjectionD11Device28_left 266 26 33 1234646 28395920 = (1272385, 31334828) := by decide +kernel
private theorem w15ProjectionD11Device28_left_5 : pluckerChunk 101 31 31 13 132 1 16 cML_w15ProjectionD11Device28_left rIL_w15ProjectionD11Device28_left 266 26 7 1272385 31334828 = (1272385, 31334828) := by decide +kernel
private theorem w15ProjectionD11Device28_left_6 : pluckerChunk 101 31 31 13 132 1 16 cML_w15ProjectionD11Device28_left rIL_w15ProjectionD11Device28_left 266 7 0 1272385 31334828 = (1272385, 31334828) := by decide +kernel
private theorem w15ProjectionD11Device28_left : pluckerUGFast 101 31 31 13 132 1 = (1272385, 31334828) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device28_left root_w15ProjectionD11Device28_left cm_w15ProjectionD11Device28_left rl_w15ProjectionD11Device28_left
  rw [show 31 + 132 = 26 + 137 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device28_left_0]
  rw [show 137 = 26 + 111 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device28_left_1]
  rw [show 111 = 26 + 85 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device28_left_2]
  rw [show 85 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device28_left_3]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device28_left_4]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device28_left_5]
  exact w15ProjectionD11Device28_left_6
theorem w15ProjectionD11Device28_ok : proved 2341 2600 w15ProjectionD11Device28 := by
  change skewCheck 2341 2600 279 1 ⟨74,101,31,31,13,9,78⟩ = true
  exact skewCheck_of_vals w15ProjectionD11Device28_count w15ProjectionD11Device28_rank w15ProjectionD11Device28_left w15ProjectionD11Device28_right (by decide +kernel)

def w15ProjectionD11Device29 : Device := ⟨⟨52,71,21,21,8,2,72⟩, 139, 0⟩
private theorem w15ProjectionD11Device29_count : triStatsFast 71 21 21 8 = (7749, 314328, 102093) := by decide +kernel
private theorem w15ProjectionD11Device29_rank_0 : triRankChunk 52 21 21 8 70 2 0 = 119269 := by decide +kernel
private theorem w15ProjectionD11Device29_rank_1 : triRankChunk 52 21 21 8 2 0 119269 = 119474 := by decide +kernel
private theorem w15ProjectionD11Device29_rank : triRankFastB 52 71 21 21 8 = 119474 := by
  apply triRankFastB_of_chunk
  rw [show 71 + 1 = 70 + 2 by decide, triRankChunk_add, Nat.zero_add, w15ProjectionD11Device29_rank_0]
  exact w15ProjectionD11Device29_rank_1
private def cML_w15ProjectionD11Device29_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_w15ProjectionD11Device29_right : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123]
private theorem cMF_w15ProjectionD11Device29_right : cFastB 21 21 8 92 21 21 = 126 := by decide +kernel
private theorem root_w15ProjectionD11Device29_right : Nat.sqrt 126 = 11 := by decide +kernel
private theorem cm_w15ProjectionD11Device29_right : buildCMid 21 21 8 92 (nmin (71 + 1) 21) 0 = cML_w15ProjectionD11Device29_right := by decide +kernel
private theorem rl_w15ProjectionD11Device29_right : buildRInf 2 126 200 1 = rIL_w15ProjectionD11Device29_right := by decide +kernel
private theorem w15ProjectionD11Device29_right_0 : pluckerChunk 71 21 21 8 92 2 11 cML_w15ProjectionD11Device29_right rIL_w15ProjectionD11Device29_right 126 26 87 0 0 = (91079, 482358) := by decide +kernel
private theorem w15ProjectionD11Device29_right_1 : pluckerChunk 71 21 21 8 92 2 11 cML_w15ProjectionD11Device29_right rIL_w15ProjectionD11Device29_right 126 26 61 91079 482358 = (226043, 3049620) := by decide +kernel
private theorem w15ProjectionD11Device29_right_2 : pluckerChunk 71 21 21 8 92 2 11 cML_w15ProjectionD11Device29_right rIL_w15ProjectionD11Device29_right 126 26 35 226043 3049620 = (276589, 5204221) := by decide +kernel
private theorem w15ProjectionD11Device29_right_3 : pluckerChunk 71 21 21 8 92 2 11 cML_w15ProjectionD11Device29_right rIL_w15ProjectionD11Device29_right 126 26 9 276589 5204221 = (277964, 5289605) := by decide +kernel
private theorem w15ProjectionD11Device29_right_4 : pluckerChunk 71 21 21 8 92 2 11 cML_w15ProjectionD11Device29_right rIL_w15ProjectionD11Device29_right 126 9 0 277964 5289605 = (277964, 5289605) := by decide +kernel
private theorem w15ProjectionD11Device29_right : pluckerUGFast 71 21 21 8 92 2 = (277964, 5289605) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device29_right root_w15ProjectionD11Device29_right cm_w15ProjectionD11Device29_right rl_w15ProjectionD11Device29_right
  rw [show 21 + 92 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device29_right_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device29_right_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device29_right_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device29_right_3]
  exact w15ProjectionD11Device29_right_4
private def cML_w15ProjectionD11Device29_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_w15ProjectionD11Device29_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121]
private theorem cMF_w15ProjectionD11Device29_left : cFastB 21 21 8 92 21 21 = 126 := by decide +kernel
private theorem root_w15ProjectionD11Device29_left : Nat.sqrt 126 = 11 := by decide +kernel
private theorem cm_w15ProjectionD11Device29_left : buildCMid 21 21 8 92 (nmin (71 + 1) 21) 0 = cML_w15ProjectionD11Device29_left := by decide +kernel
private theorem rl_w15ProjectionD11Device29_left : buildRInf 0 126 200 1 = rIL_w15ProjectionD11Device29_left := by decide +kernel
private theorem w15ProjectionD11Device29_left_0 : pluckerChunk 71 21 21 8 92 0 11 cML_w15ProjectionD11Device29_left rIL_w15ProjectionD11Device29_left 126 26 87 0 0 = (94516, 294947) := by decide +kernel
private theorem w15ProjectionD11Device29_left_1 : pluckerChunk 71 21 21 8 92 0 11 cML_w15ProjectionD11Device29_left rIL_w15ProjectionD11Device29_left 126 26 61 94516 294947 = (243598, 2520412) := by decide +kernel
private theorem w15ProjectionD11Device29_left_2 : pluckerChunk 71 21 21 8 92 0 11 cML_w15ProjectionD11Device29_left rIL_w15ProjectionD11Device29_left 126 26 35 243598 2520412 = (309172, 5050697) := by decide +kernel
private theorem w15ProjectionD11Device29_left_3 : pluckerChunk 71 21 21 8 92 0 11 cML_w15ProjectionD11Device29_left rIL_w15ProjectionD11Device29_left 126 26 9 309172 5050697 = (313918, 5326452) := by decide +kernel
private theorem w15ProjectionD11Device29_left_4 : pluckerChunk 71 21 21 8 92 0 11 cML_w15ProjectionD11Device29_left rIL_w15ProjectionD11Device29_left 126 9 0 313918 5326452 = (313918, 5326452) := by decide +kernel
private theorem w15ProjectionD11Device29_left : pluckerUGFast 71 21 21 8 92 0 = (313918, 5326452) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device29_left root_w15ProjectionD11Device29_left cm_w15ProjectionD11Device29_left rl_w15ProjectionD11Device29_left
  rw [show 21 + 92 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device29_left_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device29_left_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device29_left_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device29_left_3]
  exact w15ProjectionD11Device29_left_4
theorem w15ProjectionD11Device29_ok : proved 2341 2600 w15ProjectionD11Device29 := by
  change skewCheck 2341 2600 139 0 ⟨52,71,21,21,8,2,72⟩ = true
  exact skewCheck_of_vals w15ProjectionD11Device29_count w15ProjectionD11Device29_rank w15ProjectionD11Device29_left w15ProjectionD11Device29_right (by decide +kernel)

def w15ProjectionD11Device30 : Device := ⟨⟨40,55,16,16,6,1,149⟩, 139, 0⟩
private theorem w15ProjectionD11Device30_count : triStatsFast 55 16 16 6 = (3696, 115885, 36890) := by decide +kernel
private theorem w15ProjectionD11Device30_rank_0 : triRankChunk 40 16 16 6 56 0 0 = 43771 := by decide +kernel
private theorem w15ProjectionD11Device30_rank : triRankFastB 40 55 16 16 6 = 43771 := by
  apply triRankFastB_of_chunk
  exact w15ProjectionD11Device30_rank_0
private def cML_w15ProjectionD11Device30_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 62, 67, 71, 74, 76]
private def rIL_w15ProjectionD11Device30_right : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69]
private theorem cMF_w15ProjectionD11Device30_right : cFastB 16 16 6 71 16 16 = 77 := by decide +kernel
private theorem root_w15ProjectionD11Device30_right : Nat.sqrt 77 = 8 := by decide +kernel
private theorem cm_w15ProjectionD11Device30_right : buildCMid 16 16 6 71 (nmin (55 + 1) 16) 0 = cML_w15ProjectionD11Device30_right := by decide +kernel
private theorem rl_w15ProjectionD11Device30_right : buildRInf 1 77 200 1 = rIL_w15ProjectionD11Device30_right := by decide +kernel
private theorem w15ProjectionD11Device30_right_0 : pluckerChunk 55 16 16 6 71 1 8 cML_w15ProjectionD11Device30_right rIL_w15ProjectionD11Device30_right 77 26 61 0 0 = (52695, 275403) := by decide +kernel
private theorem w15ProjectionD11Device30_right_1 : pluckerChunk 55 16 16 6 71 1 8 cML_w15ProjectionD11Device30_right rIL_w15ProjectionD11Device30_right 77 26 35 52695 275403 = (101375, 1315043) := by decide +kernel
private theorem w15ProjectionD11Device30_right_2 : pluckerChunk 55 16 16 6 71 1 8 cML_w15ProjectionD11Device30_right rIL_w15ProjectionD11Device30_right 77 26 9 101375 1315043 = (106863, 1540959) := by decide +kernel
private theorem w15ProjectionD11Device30_right_3 : pluckerChunk 55 16 16 6 71 1 8 cML_w15ProjectionD11Device30_right rIL_w15ProjectionD11Device30_right 77 9 0 106863 1540959 = (106863, 1540959) := by decide +kernel
private theorem w15ProjectionD11Device30_right : pluckerUGFast 55 16 16 6 71 1 = (106863, 1540959) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device30_right root_w15ProjectionD11Device30_right cm_w15ProjectionD11Device30_right rl_w15ProjectionD11Device30_right
  rw [show 16 + 71 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device30_right_0]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device30_right_1]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device30_right_2]
  exact w15ProjectionD11Device30_right_3
private def cML_w15ProjectionD11Device30_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 62, 67, 71, 74, 76]
private def rIL_w15ProjectionD11Device30_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72]
private theorem cMF_w15ProjectionD11Device30_left : cFastB 16 16 6 71 16 16 = 77 := by decide +kernel
private theorem root_w15ProjectionD11Device30_left : Nat.sqrt 77 = 8 := by decide +kernel
private theorem cm_w15ProjectionD11Device30_left : buildCMid 16 16 6 71 (nmin (55 + 1) 16) 0 = cML_w15ProjectionD11Device30_left := by decide +kernel
private theorem rl_w15ProjectionD11Device30_left : buildRInf 0 77 200 1 = rIL_w15ProjectionD11Device30_left := by decide +kernel
private theorem w15ProjectionD11Device30_left_0 : pluckerChunk 55 16 16 6 71 0 8 cML_w15ProjectionD11Device30_left rIL_w15ProjectionD11Device30_left 77 26 61 0 0 = (54362, 212155) := by decide +kernel
private theorem w15ProjectionD11Device30_left_1 : pluckerChunk 55 16 16 6 71 0 8 cML_w15ProjectionD11Device30_left rIL_w15ProjectionD11Device30_left 77 26 35 54362 212155 = (107837, 1235982) := by decide +kernel
private theorem w15ProjectionD11Device30_left_2 : pluckerChunk 55 16 16 6 71 0 8 cML_w15ProjectionD11Device30_left rIL_w15ProjectionD11Device30_left 77 26 9 107837 1235982 = (115747, 1547490) := by decide +kernel
private theorem w15ProjectionD11Device30_left_3 : pluckerChunk 55 16 16 6 71 0 8 cML_w15ProjectionD11Device30_left rIL_w15ProjectionD11Device30_left 77 9 0 115747 1547490 = (115747, 1547490) := by decide +kernel
private theorem w15ProjectionD11Device30_left : pluckerUGFast 55 16 16 6 71 0 = (115747, 1547490) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device30_left root_w15ProjectionD11Device30_left cm_w15ProjectionD11Device30_left rl_w15ProjectionD11Device30_left
  rw [show 16 + 71 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device30_left_0]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device30_left_1]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device30_left_2]
  exact w15ProjectionD11Device30_left_3
theorem w15ProjectionD11Device30_ok : proved 2341 2600 w15ProjectionD11Device30 := by
  change skewCheck 2341 2600 139 0 ⟨40,55,16,16,6,1,149⟩ = true
  exact skewCheck_of_vals w15ProjectionD11Device30_count w15ProjectionD11Device30_rank w15ProjectionD11Device30_left w15ProjectionD11Device30_right (by decide +kernel)


end Koala7039.Projection

end BundlePiece4

section BundlePiece5

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

def w15ProjectionD11Device31 : Device := ⟨⟨70,96,28,28,11,19,365⟩, 279, 1⟩
private theorem w15ProjectionD11Device31_count : triStatsFast 96 28 28 11 = (17928, 981846, 317470) := by decide +kernel
private theorem w15ProjectionD11Device31_rank_0 : triRankChunk 70 28 28 11 70 27 0 = 224500 := by decide +kernel
private theorem w15ProjectionD11Device31_rank_1 : triRankChunk 70 28 28 11 27 0 224500 = 369137 := by decide +kernel
private theorem w15ProjectionD11Device31_rank : triRankFastB 70 96 28 28 11 = 369137 := by
  apply triRankFastB_of_chunk
  rw [show 96 + 1 = 70 + 27 by decide, triRankChunk_add, Nat.zero_add, w15ProjectionD11Device31_rank_0]
  exact w15ProjectionD11Device31_rank_1
private def cML_w15ProjectionD11Device31_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 161, 171, 180, 188, 195, 201, 206, 210, 213, 215]
private def rIL_w15ProjectionD11Device31_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192]
private theorem cMF_w15ProjectionD11Device31_right : cFastB 28 28 11 124 28 28 = 216 := by decide +kernel
private theorem root_w15ProjectionD11Device31_right : Nat.sqrt 216 = 14 := by decide +kernel
private theorem cm_w15ProjectionD11Device31_right : buildCMid 28 28 11 124 (nmin (96 + 1) 28) 0 = cML_w15ProjectionD11Device31_right := by decide +kernel
private theorem rl_w15ProjectionD11Device31_right : buildRInf 19 216 200 1 = rIL_w15ProjectionD11Device31_right := by decide +kernel
private theorem w15ProjectionD11Device31_right_0 : pluckerChunk 96 28 28 11 124 19 14 cML_w15ProjectionD11Device31_right rIL_w15ProjectionD11Device31_right 216 26 126 0 0 = (113683, 2485907) := by decide +kernel
private theorem w15ProjectionD11Device31_right_1 : pluckerChunk 96 28 28 11 124 19 14 cML_w15ProjectionD11Device31_right rIL_w15ProjectionD11Device31_right 216 26 100 113683 2485907 = (388185, 11538697) := by decide +kernel
private theorem w15ProjectionD11Device31_right_2 : pluckerChunk 96 28 28 11 124 19 14 cML_w15ProjectionD11Device31_right rIL_w15ProjectionD11Device31_right 216 26 74 388185 11538697 = (519017, 19097448) := by decide +kernel
private theorem w15ProjectionD11Device31_right_3 : pluckerChunk 96 28 28 11 124 19 14 cML_w15ProjectionD11Device31_right rIL_w15ProjectionD11Device31_right 216 26 48 519017 19097448 = (532173, 20133206) := by decide +kernel
private theorem w15ProjectionD11Device31_right_4 : pluckerChunk 96 28 28 11 124 19 14 cML_w15ProjectionD11Device31_right rIL_w15ProjectionD11Device31_right 216 26 22 532173 20133206 = (532173, 20133206) := by decide +kernel
private theorem w15ProjectionD11Device31_right_5 : pluckerChunk 96 28 28 11 124 19 14 cML_w15ProjectionD11Device31_right rIL_w15ProjectionD11Device31_right 216 22 0 532173 20133206 = (532173, 20133206) := by decide +kernel
private theorem w15ProjectionD11Device31_right : pluckerUGFast 96 28 28 11 124 19 = (532173, 20133206) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device31_right root_w15ProjectionD11Device31_right cm_w15ProjectionD11Device31_right rl_w15ProjectionD11Device31_right
  rw [show 28 + 124 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device31_right_0]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device31_right_1]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device31_right_2]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device31_right_3]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device31_right_4]
  exact w15ProjectionD11Device31_right_5
private def cML_w15ProjectionD11Device31_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 161, 171, 180, 188, 195, 201, 206, 210, 213, 215]
private def rIL_w15ProjectionD11Device31_left : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207]
private theorem cMF_w15ProjectionD11Device31_left : cFastB 28 28 11 124 28 28 = 216 := by decide +kernel
private theorem root_w15ProjectionD11Device31_left : Nat.sqrt 216 = 14 := by decide +kernel
private theorem cm_w15ProjectionD11Device31_left : buildCMid 28 28 11 124 (nmin (96 + 1) 28) 0 = cML_w15ProjectionD11Device31_left := by decide +kernel
private theorem rl_w15ProjectionD11Device31_left : buildRInf 1 216 200 1 = rIL_w15ProjectionD11Device31_left := by decide +kernel
private theorem w15ProjectionD11Device31_left_0 : pluckerChunk 96 28 28 11 124 1 14 cML_w15ProjectionD11Device31_left rIL_w15ProjectionD11Device31_left 216 26 126 0 0 = (144758, 557862) := by decide +kernel
private theorem w15ProjectionD11Device31_left_1 : pluckerChunk 96 28 28 11 124 1 14 cML_w15ProjectionD11Device31_left rIL_w15ProjectionD11Device31_left 216 26 100 144758 557862 = (540309, 5216423) := by decide +kernel
private theorem w15ProjectionD11Device31_left_2 : pluckerChunk 96 28 28 11 124 1 14 cML_w15ProjectionD11Device31_left rIL_w15ProjectionD11Device31_left 216 26 74 540309 5216423 = (804209, 14385037) := by decide +kernel
private theorem w15ProjectionD11Device31_left_3 : pluckerChunk 96 28 28 11 124 1 14 cML_w15ProjectionD11Device31_left rIL_w15ProjectionD11Device31_left 216 26 48 804209 14385037 = (922377, 21381881) := by decide +kernel
private theorem w15ProjectionD11Device31_left_4 : pluckerChunk 96 28 28 11 124 1 14 cML_w15ProjectionD11Device31_left rIL_w15ProjectionD11Device31_left 216 26 22 922377 21381881 = (933834, 22292835) := by decide +kernel
private theorem w15ProjectionD11Device31_left_5 : pluckerChunk 96 28 28 11 124 1 14 cML_w15ProjectionD11Device31_left rIL_w15ProjectionD11Device31_left 216 22 0 933834 22292835 = (933834, 22292835) := by decide +kernel
private theorem w15ProjectionD11Device31_left : pluckerUGFast 96 28 28 11 124 1 = (933834, 22292835) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device31_left root_w15ProjectionD11Device31_left cm_w15ProjectionD11Device31_left rl_w15ProjectionD11Device31_left
  rw [show 28 + 124 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device31_left_0]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device31_left_1]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device31_left_2]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device31_left_3]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device31_left_4]
  exact w15ProjectionD11Device31_left_5
theorem w15ProjectionD11Device31_ok : proved 2341 2600 w15ProjectionD11Device31 := by
  change skewCheck 2341 2600 279 1 ⟨70,96,28,28,11,19,365⟩ = true
  exact skewCheck_of_vals w15ProjectionD11Device31_count w15ProjectionD11Device31_rank w15ProjectionD11Device31_left w15ProjectionD11Device31_right (by decide +kernel)

def w15ProjectionD11Device32 : Device := ⟨⟨43,59,18,18,7,1,84⟩, 139, 0⟩
private theorem w15ProjectionD11Device32_count : triStatsFast 59 18 18 7 = (4896, 165640, 55268) := by decide +kernel
private theorem w15ProjectionD11Device32_rank_0 : triRankChunk 43 18 18 7 60 0 0 = 61911 := by decide +kernel
private theorem w15ProjectionD11Device32_rank : triRankFastB 43 59 18 18 7 = 61911 := by
  apply triRankFastB_of_chunk
  exact w15ProjectionD11Device32_rank_0
private def cML_w15ProjectionD11Device32_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 75, 81, 86, 90, 93, 95]
private def rIL_w15ProjectionD11Device32_right : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87]
private theorem cMF_w15ProjectionD11Device32_right : cFastB 18 18 7 77 18 18 = 96 := by decide +kernel
private theorem root_w15ProjectionD11Device32_right : Nat.sqrt 96 = 9 := by decide +kernel
private theorem cm_w15ProjectionD11Device32_right : buildCMid 18 18 7 77 (nmin (59 + 1) 18) 0 = cML_w15ProjectionD11Device32_right := by decide +kernel
private theorem rl_w15ProjectionD11Device32_right : buildRInf 1 96 200 1 = rIL_w15ProjectionD11Device32_right := by decide +kernel
private theorem w15ProjectionD11Device32_right_0 : pluckerChunk 59 18 18 7 77 1 9 cML_w15ProjectionD11Device32_right rIL_w15ProjectionD11Device32_right 96 26 69 0 0 = (65455, 307789) := by decide +kernel
private theorem w15ProjectionD11Device32_right_1 : pluckerChunk 59 18 18 7 77 1 9 cML_w15ProjectionD11Device32_right rIL_w15ProjectionD11Device32_right 96 26 43 65455 307789 = (139300, 1749269) := by decide +kernel
private theorem w15ProjectionD11Device32_right_2 : pluckerChunk 59 18 18 7 77 1 9 cML_w15ProjectionD11Device32_right rIL_w15ProjectionD11Device32_right 96 26 17 139300 1749269 = (153456, 2322874) := by decide +kernel
private theorem w15ProjectionD11Device32_right_3 : pluckerChunk 59 18 18 7 77 1 9 cML_w15ProjectionD11Device32_right rIL_w15ProjectionD11Device32_right 96 17 0 153456 2322874 = (153456, 2322874) := by decide +kernel
private theorem w15ProjectionD11Device32_right : pluckerUGFast 59 18 18 7 77 1 = (153456, 2322874) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device32_right root_w15ProjectionD11Device32_right cm_w15ProjectionD11Device32_right rl_w15ProjectionD11Device32_right
  rw [show 18 + 77 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device32_right_0]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device32_right_1]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device32_right_2]
  exact w15ProjectionD11Device32_right_3
private def cML_w15ProjectionD11Device32_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 75, 81, 86, 90, 93, 95]
private def rIL_w15ProjectionD11Device32_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90]
private theorem cMF_w15ProjectionD11Device32_left : cFastB 18 18 7 77 18 18 = 96 := by decide +kernel
private theorem root_w15ProjectionD11Device32_left : Nat.sqrt 96 = 9 := by decide +kernel
private theorem cm_w15ProjectionD11Device32_left : buildCMid 18 18 7 77 (nmin (59 + 1) 18) 0 = cML_w15ProjectionD11Device32_left := by decide +kernel
private theorem rl_w15ProjectionD11Device32_left : buildRInf 0 96 200 1 = rIL_w15ProjectionD11Device32_left := by decide +kernel
private theorem w15ProjectionD11Device32_left_0 : pluckerChunk 59 18 18 7 77 0 9 cML_w15ProjectionD11Device32_left rIL_w15ProjectionD11Device32_left 96 26 69 0 0 = (67166, 234527) := by decide +kernel
private theorem w15ProjectionD11Device32_left_1 : pluckerChunk 59 18 18 7 77 0 9 cML_w15ProjectionD11Device32_left rIL_w15ProjectionD11Device32_left 96 26 43 67166 234527 = (146983, 1614169) := by decide +kernel
private theorem w15ProjectionD11Device32_left_2 : pluckerChunk 59 18 18 7 77 0 9 cML_w15ProjectionD11Device32_left rIL_w15ProjectionD11Device32_left 96 26 17 146983 1614169 = (165493, 2331571) := by decide +kernel
private theorem w15ProjectionD11Device32_left_3 : pluckerChunk 59 18 18 7 77 0 9 cML_w15ProjectionD11Device32_left rIL_w15ProjectionD11Device32_left 96 17 0 165493 2331571 = (165493, 2331571) := by decide +kernel
private theorem w15ProjectionD11Device32_left : pluckerUGFast 59 18 18 7 77 0 = (165493, 2331571) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device32_left root_w15ProjectionD11Device32_left cm_w15ProjectionD11Device32_left rl_w15ProjectionD11Device32_left
  rw [show 18 + 77 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device32_left_0]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device32_left_1]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device32_left_2]
  exact w15ProjectionD11Device32_left_3
theorem w15ProjectionD11Device32_ok : proved 2341 2600 w15ProjectionD11Device32 := by
  change skewCheck 2341 2600 139 0 ⟨43,59,18,18,7,1,84⟩ = true
  exact skewCheck_of_vals w15ProjectionD11Device32_count w15ProjectionD11Device32_rank w15ProjectionD11Device32_left w15ProjectionD11Device32_right (by decide +kernel)

def w15ProjectionD11Device33 : Device := ⟨⟨59,81,23,23,8,10,431⟩, 279, 1⟩
private theorem w15ProjectionD11Device33_count : triStatsFast 81 23 23 8 = (10152, 467520, 144876) := by decide +kernel
private theorem w15ProjectionD11Device33_rank_0 : triRankChunk 59 23 23 8 70 12 0 = 159312 := by decide +kernel
private theorem w15ProjectionD11Device33_rank_1 : triRankChunk 59 23 23 8 12 0 159312 = 177300 := by decide +kernel
private theorem w15ProjectionD11Device33_rank : triRankFastB 59 81 23 23 8 = 177300 := by
  apply triRankFastB_of_chunk
  rw [show 81 + 1 = 70 + 12 by decide, triRankChunk_add, Nat.zero_add, w15ProjectionD11Device33_rank_0]
  exact w15ProjectionD11Device33_rank_1
private def cML_w15ProjectionD11Device33_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 108, 116, 123, 129, 134, 138, 141, 143]
private def rIL_w15ProjectionD11Device33_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141]
private theorem cMF_w15ProjectionD11Device33_right : cFastB 23 23 8 104 23 23 = 144 := by decide +kernel
private theorem root_w15ProjectionD11Device33_right : Nat.sqrt 144 = 12 := by decide +kernel
private theorem cm_w15ProjectionD11Device33_right : buildCMid 23 23 8 104 (nmin (81 + 1) 23) 0 = cML_w15ProjectionD11Device33_right := by decide +kernel
private theorem rl_w15ProjectionD11Device33_right : buildRInf 10 144 200 1 = rIL_w15ProjectionD11Device33_right := by decide +kernel
private theorem w15ProjectionD11Device33_right_0 : pluckerChunk 81 23 23 8 104 10 12 cML_w15ProjectionD11Device33_right rIL_w15ProjectionD11Device33_right 144 26 101 0 0 = (97525, 1290174) := by decide +kernel
private theorem w15ProjectionD11Device33_right_1 : pluckerChunk 81 23 23 8 104 10 12 cML_w15ProjectionD11Device33_right rIL_w15ProjectionD11Device33_right 144 26 75 97525 1290174 = (252043, 5627000) := by decide +kernel
private theorem w15ProjectionD11Device33_right_2 : pluckerChunk 81 23 23 8 104 10 12 cML_w15ProjectionD11Device33_right rIL_w15ProjectionD11Device33_right 144 26 49 252043 5627000 = (309367, 8614350) := by decide +kernel
private theorem w15ProjectionD11Device33_right_3 : pluckerChunk 81 23 23 8 104 10 12 cML_w15ProjectionD11Device33_right rIL_w15ProjectionD11Device33_right 144 26 23 309367 8614350 = (310374, 8687641) := by decide +kernel
private theorem w15ProjectionD11Device33_right_4 : pluckerChunk 81 23 23 8 104 10 12 cML_w15ProjectionD11Device33_right rIL_w15ProjectionD11Device33_right 144 23 0 310374 8687641 = (310374, 8687641) := by decide +kernel
private theorem w15ProjectionD11Device33_right : pluckerUGFast 81 23 23 8 104 10 = (310374, 8687641) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device33_right root_w15ProjectionD11Device33_right cm_w15ProjectionD11Device33_right rl_w15ProjectionD11Device33_right
  rw [show 23 + 104 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device33_right_0]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device33_right_1]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device33_right_2]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device33_right_3]
  exact w15ProjectionD11Device33_right_4
private def cML_w15ProjectionD11Device33_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 108, 116, 123, 129, 134, 138, 141, 143]
private def rIL_w15ProjectionD11Device33_left : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141]
private theorem cMF_w15ProjectionD11Device33_left : cFastB 23 23 8 104 23 23 = 144 := by decide +kernel
private theorem root_w15ProjectionD11Device33_left : Nat.sqrt 144 = 12 := by decide +kernel
private theorem cm_w15ProjectionD11Device33_left : buildCMid 23 23 8 104 (nmin (81 + 1) 23) 0 = cML_w15ProjectionD11Device33_left := by decide +kernel
private theorem rl_w15ProjectionD11Device33_left : buildRInf 1 144 200 1 = rIL_w15ProjectionD11Device33_left := by decide +kernel
private theorem w15ProjectionD11Device33_left_0 : pluckerChunk 81 23 23 8 104 1 12 cML_w15ProjectionD11Device33_left rIL_w15ProjectionD11Device33_left 144 26 101 0 0 = (112485, 457703) := by decide +kernel
private theorem w15ProjectionD11Device33_left_1 : pluckerChunk 81 23 23 8 104 1 12 cML_w15ProjectionD11Device33_left rIL_w15ProjectionD11Device33_left 144 26 75 112485 457703 = (314404, 3632348) := by decide +kernel
private theorem w15ProjectionD11Device33_left_2 : pluckerChunk 81 23 23 8 104 1 12 cML_w15ProjectionD11Device33_left rIL_w15ProjectionD11Device33_left 144 26 49 314404 3632348 = (421004, 7898896) := by decide +kernel
private theorem w15ProjectionD11Device33_left_3 : pluckerChunk 81 23 23 8 104 1 12 cML_w15ProjectionD11Device33_left rIL_w15ProjectionD11Device33_left 144 26 23 421004 7898896 = (440330, 9081902) := by decide +kernel
private theorem w15ProjectionD11Device33_left_4 : pluckerChunk 81 23 23 8 104 1 12 cML_w15ProjectionD11Device33_left rIL_w15ProjectionD11Device33_left 144 23 0 440330 9081902 = (440330, 9081902) := by decide +kernel
private theorem w15ProjectionD11Device33_left : pluckerUGFast 81 23 23 8 104 1 = (440330, 9081902) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device33_left root_w15ProjectionD11Device33_left cm_w15ProjectionD11Device33_left rl_w15ProjectionD11Device33_left
  rw [show 23 + 104 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device33_left_0]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device33_left_1]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device33_left_2]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device33_left_3]
  exact w15ProjectionD11Device33_left_4
theorem w15ProjectionD11Device33_ok : proved 2341 2600 w15ProjectionD11Device33 := by
  change skewCheck 2341 2600 279 1 ⟨59,81,23,23,8,10,431⟩ = true
  exact skewCheck_of_vals w15ProjectionD11Device33_count w15ProjectionD11Device33_rank w15ProjectionD11Device33_left w15ProjectionD11Device33_right (by decide +kernel)

def w15ProjectionD11Device34 : Device := ⟨⟨52,71,21,21,8,7,303⟩, 139, 0⟩
private theorem w15ProjectionD11Device34_count : triStatsFast 71 21 21 8 = (7749, 314328, 102093) := by decide +kernel
private theorem w15ProjectionD11Device34_rank_0 : triRankChunk 52 21 21 8 70 2 0 = 119269 := by decide +kernel
private theorem w15ProjectionD11Device34_rank_1 : triRankChunk 52 21 21 8 2 0 119269 = 119474 := by decide +kernel
private theorem w15ProjectionD11Device34_rank : triRankFastB 52 71 21 21 8 = 119474 := by
  apply triRankFastB_of_chunk
  rw [show 71 + 1 = 70 + 2 by decide, triRankChunk_add, Nat.zero_add, w15ProjectionD11Device34_rank_0]
  exact w15ProjectionD11Device34_rank_1
private def cML_w15ProjectionD11Device34_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_w15ProjectionD11Device34_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112]
private theorem cMF_w15ProjectionD11Device34_right : cFastB 21 21 8 92 21 21 = 126 := by decide +kernel
private theorem root_w15ProjectionD11Device34_right : Nat.sqrt 126 = 11 := by decide +kernel
private theorem cm_w15ProjectionD11Device34_right : buildCMid 21 21 8 92 (nmin (71 + 1) 21) 0 = cML_w15ProjectionD11Device34_right := by decide +kernel
private theorem rl_w15ProjectionD11Device34_right : buildRInf 7 126 200 1 = rIL_w15ProjectionD11Device34_right := by decide +kernel
private theorem w15ProjectionD11Device34_right_0 : pluckerChunk 71 21 21 8 92 7 11 cML_w15ProjectionD11Device34_right rIL_w15ProjectionD11Device34_right 126 26 87 0 0 = (82832, 872008) := by decide +kernel
private theorem w15ProjectionD11Device34_right_1 : pluckerChunk 71 21 21 8 92 7 11 cML_w15ProjectionD11Device34_right rIL_w15ProjectionD11Device34_right 126 26 61 82832 872008 = (193852, 3772269) := by decide +kernel
private theorem w15ProjectionD11Device34_right_2 : pluckerChunk 71 21 21 8 92 7 11 cML_w15ProjectionD11Device34_right rIL_w15ProjectionD11Device34_right 126 26 35 193852 3772269 = (222027, 5137194) := by decide +kernel
private theorem w15ProjectionD11Device34_right_3 : pluckerChunk 71 21 21 8 92 7 11 cML_w15ProjectionD11Device34_right rIL_w15ProjectionD11Device34_right 126 26 9 222027 5137194 = (222027, 5137194) := by decide +kernel
private theorem w15ProjectionD11Device34_right_4 : pluckerChunk 71 21 21 8 92 7 11 cML_w15ProjectionD11Device34_right rIL_w15ProjectionD11Device34_right 126 9 0 222027 5137194 = (222027, 5137194) := by decide +kernel
private theorem w15ProjectionD11Device34_right : pluckerUGFast 71 21 21 8 92 7 = (222027, 5137194) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device34_right root_w15ProjectionD11Device34_right cm_w15ProjectionD11Device34_right rl_w15ProjectionD11Device34_right
  rw [show 21 + 92 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device34_right_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device34_right_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device34_right_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device34_right_3]
  exact w15ProjectionD11Device34_right_4
private def cML_w15ProjectionD11Device34_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_w15ProjectionD11Device34_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121]
private theorem cMF_w15ProjectionD11Device34_left : cFastB 21 21 8 92 21 21 = 126 := by decide +kernel
private theorem root_w15ProjectionD11Device34_left : Nat.sqrt 126 = 11 := by decide +kernel
private theorem cm_w15ProjectionD11Device34_left : buildCMid 21 21 8 92 (nmin (71 + 1) 21) 0 = cML_w15ProjectionD11Device34_left := by decide +kernel
private theorem rl_w15ProjectionD11Device34_left : buildRInf 0 126 200 1 = rIL_w15ProjectionD11Device34_left := by decide +kernel
private theorem w15ProjectionD11Device34_left_0 : pluckerChunk 71 21 21 8 92 0 11 cML_w15ProjectionD11Device34_left rIL_w15ProjectionD11Device34_left 126 26 87 0 0 = (94516, 294947) := by decide +kernel
private theorem w15ProjectionD11Device34_left_1 : pluckerChunk 71 21 21 8 92 0 11 cML_w15ProjectionD11Device34_left rIL_w15ProjectionD11Device34_left 126 26 61 94516 294947 = (243598, 2520412) := by decide +kernel
private theorem w15ProjectionD11Device34_left_2 : pluckerChunk 71 21 21 8 92 0 11 cML_w15ProjectionD11Device34_left rIL_w15ProjectionD11Device34_left 126 26 35 243598 2520412 = (309172, 5050697) := by decide +kernel
private theorem w15ProjectionD11Device34_left_3 : pluckerChunk 71 21 21 8 92 0 11 cML_w15ProjectionD11Device34_left rIL_w15ProjectionD11Device34_left 126 26 9 309172 5050697 = (313918, 5326452) := by decide +kernel
private theorem w15ProjectionD11Device34_left_4 : pluckerChunk 71 21 21 8 92 0 11 cML_w15ProjectionD11Device34_left rIL_w15ProjectionD11Device34_left 126 9 0 313918 5326452 = (313918, 5326452) := by decide +kernel
private theorem w15ProjectionD11Device34_left : pluckerUGFast 71 21 21 8 92 0 = (313918, 5326452) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device34_left root_w15ProjectionD11Device34_left cm_w15ProjectionD11Device34_left rl_w15ProjectionD11Device34_left
  rw [show 21 + 92 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device34_left_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device34_left_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device34_left_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device34_left_3]
  exact w15ProjectionD11Device34_left_4
theorem w15ProjectionD11Device34_ok : proved 2341 2600 w15ProjectionD11Device34 := by
  change skewCheck 2341 2600 139 0 ⟨52,71,21,21,8,7,303⟩ = true
  exact skewCheck_of_vals w15ProjectionD11Device34_count w15ProjectionD11Device34_rank w15ProjectionD11Device34_left w15ProjectionD11Device34_right (by decide +kernel)

def w15ProjectionD11Device35 : Device := ⟨⟨79,108,32,32,13,22,155⟩, 459, 1⟩
private theorem w15ProjectionD11Device35_count : triStatsFast 108 32 32 13 = (26040, 1607550, 529725) := by decide +kernel
private theorem w15ProjectionD11Device35_rank_0 : triRankChunk 79 32 32 13 70 39 0 = 263231 := by decide +kernel
private theorem w15ProjectionD11Device35_rank_1 : triRankChunk 79 32 32 13 39 0 263231 = 605041 := by decide +kernel
private theorem w15ProjectionD11Device35_rank : triRankFastB 79 108 32 32 13 = 605041 := by
  apply triRankFastB_of_chunk
  rw [show 108 + 1 = 70 + 39 by decide, triRankChunk_add, Nat.zero_add, w15ProjectionD11Device35_rank_0]
  exact w15ProjectionD11Device35_rank_1
private def cML_w15ProjectionD11Device35_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 202, 214, 225, 235, 244, 252, 259, 265, 270, 274, 277, 279]
private def rIL_w15ProjectionD11Device35_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271]
private theorem cMF_w15ProjectionD11Device35_right : cFastB 32 32 13 140 32 32 = 280 := by decide +kernel
private theorem root_w15ProjectionD11Device35_right : Nat.sqrt 280 = 16 := by decide +kernel
private theorem cm_w15ProjectionD11Device35_right : buildCMid 32 32 13 140 (nmin (108 + 1) 32) 0 = cML_w15ProjectionD11Device35_right := by decide +kernel
private theorem rl_w15ProjectionD11Device35_right : buildRInf 22 280 200 1 = rIL_w15ProjectionD11Device35_right := by decide +kernel
private theorem w15ProjectionD11Device35_right_0 : pluckerChunk 108 32 32 13 140 22 16 cML_w15ProjectionD11Device35_right rIL_w15ProjectionD11Device35_right 280 26 146 0 0 = (129451, 3217017) := by decide +kernel
private theorem w15ProjectionD11Device35_right_1 : pluckerChunk 108 32 32 13 140 22 16 cML_w15ProjectionD11Device35_right rIL_w15ProjectionD11Device35_right 280 26 120 129451 3217017 = (543155, 17102574) := by decide +kernel
private theorem w15ProjectionD11Device35_right_2 : pluckerChunk 108 32 32 13 140 22 16 cML_w15ProjectionD11Device35_right rIL_w15ProjectionD11Device35_right 280 26 94 543155 17102574 = (789765, 31377094) := by decide +kernel
private theorem w15ProjectionD11Device35_right_3 : pluckerChunk 108 32 32 13 140 22 16 cML_w15ProjectionD11Device35_right rIL_w15ProjectionD11Device35_right 280 26 68 789765 31377094 = (853656, 36548022) := by decide +kernel
private theorem w15ProjectionD11Device35_right_4 : pluckerChunk 108 32 32 13 140 22 16 cML_w15ProjectionD11Device35_right rIL_w15ProjectionD11Device35_right 280 26 42 853656 36548022 = (853665, 36548981) := by decide +kernel
private theorem w15ProjectionD11Device35_right_5 : pluckerChunk 108 32 32 13 140 22 16 cML_w15ProjectionD11Device35_right rIL_w15ProjectionD11Device35_right 280 26 16 853665 36548981 = (853665, 36548981) := by decide +kernel
private theorem w15ProjectionD11Device35_right_6 : pluckerChunk 108 32 32 13 140 22 16 cML_w15ProjectionD11Device35_right rIL_w15ProjectionD11Device35_right 280 16 0 853665 36548981 = (853665, 36548981) := by decide +kernel
private theorem w15ProjectionD11Device35_right : pluckerUGFast 108 32 32 13 140 22 = (853665, 36548981) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device35_right root_w15ProjectionD11Device35_right cm_w15ProjectionD11Device35_right rl_w15ProjectionD11Device35_right
  rw [show 32 + 140 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device35_right_0]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device35_right_1]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device35_right_2]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device35_right_3]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device35_right_4]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device35_right_5]
  exact w15ProjectionD11Device35_right_6
private def cML_w15ProjectionD11Device35_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 202, 214, 225, 235, 244, 252, 259, 265, 270, 274, 277, 279]
private def rIL_w15ProjectionD11Device35_left : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269]
private theorem cMF_w15ProjectionD11Device35_left : cFastB 32 32 13 140 32 32 = 280 := by decide +kernel
private theorem root_w15ProjectionD11Device35_left : Nat.sqrt 280 = 16 := by decide +kernel
private theorem cm_w15ProjectionD11Device35_left : buildCMid 32 32 13 140 (nmin (108 + 1) 32) 0 = cML_w15ProjectionD11Device35_left := by decide +kernel
private theorem rl_w15ProjectionD11Device35_left : buildRInf 1 280 200 1 = rIL_w15ProjectionD11Device35_left := by decide +kernel
private theorem w15ProjectionD11Device35_left_0 : pluckerChunk 108 32 32 13 140 1 16 cML_w15ProjectionD11Device35_left rIL_w15ProjectionD11Device35_left 280 26 146 0 0 = (165760, 637020) := by decide +kernel
private theorem w15ProjectionD11Device35_left_1 : pluckerChunk 108 32 32 13 140 1 16 cML_w15ProjectionD11Device35_left rIL_w15ProjectionD11Device35_left 280 26 120 165760 637020 = (748602, 6316946) := by decide +kernel
private theorem w15ProjectionD11Device35_left_2 : pluckerChunk 108 32 32 13 140 1 16 cML_w15ProjectionD11Device35_left rIL_w15ProjectionD11Device35_left 280 26 94 748602 6316946 = (1197255, 19953949) := by decide +kernel
private theorem w15ProjectionD11Device35_left_3 : pluckerChunk 108 32 32 13 140 1 16 cML_w15ProjectionD11Device35_left rIL_w15ProjectionD11Device35_left 280 26 68 1197255 19953949 = (1456865, 34394479) := by decide +kernel
private theorem w15ProjectionD11Device35_left_4 : pluckerChunk 108 32 32 13 140 1 16 cML_w15ProjectionD11Device35_left rIL_w15ProjectionD11Device35_left 280 26 42 1456865 34394479 = (1535830, 40613091) := by decide +kernel
private theorem w15ProjectionD11Device35_left_5 : pluckerChunk 108 32 32 13 140 1 16 cML_w15ProjectionD11Device35_left rIL_w15ProjectionD11Device35_left 280 26 16 1535830 40613091 = (1537010, 40730395) := by decide +kernel
private theorem w15ProjectionD11Device35_left_6 : pluckerChunk 108 32 32 13 140 1 16 cML_w15ProjectionD11Device35_left rIL_w15ProjectionD11Device35_left 280 16 0 1537010 40730395 = (1537010, 40730395) := by decide +kernel
private theorem w15ProjectionD11Device35_left : pluckerUGFast 108 32 32 13 140 1 = (1537010, 40730395) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device35_left root_w15ProjectionD11Device35_left cm_w15ProjectionD11Device35_left rl_w15ProjectionD11Device35_left
  rw [show 32 + 140 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device35_left_0]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device35_left_1]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device35_left_2]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device35_left_3]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device35_left_4]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device35_left_5]
  exact w15ProjectionD11Device35_left_6
theorem w15ProjectionD11Device35_ok : proved 2341 2600 w15ProjectionD11Device35 := by
  change skewCheck 2341 2600 459 1 ⟨79,108,32,32,13,22,155⟩ = true
  exact skewCheck_of_vals w15ProjectionD11Device35_count w15ProjectionD11Device35_rank w15ProjectionD11Device35_left w15ProjectionD11Device35_right (by decide +kernel)

def w15ProjectionD11Device36 : Device := ⟨⟨106,144,46,46,20,30,132⟩, 211, 0⟩
private theorem w15ProjectionD11Device36_count : triStatsFast 144 46 46 20 = (69174, 5748435, 2039674) := by decide +kernel
private theorem w15ProjectionD11Device36_rank_0 : triRankChunk 106 46 46 20 70 75 0 = 415908 := by decide +kernel
private theorem w15ProjectionD11Device36_rank_1 : triRankChunk 106 46 46 20 70 5 415908 = 2136232 := by decide +kernel
private theorem w15ProjectionD11Device36_rank_2 : triRankChunk 106 46 46 20 5 0 2136232 = 2139837 := by decide +kernel
private theorem w15ProjectionD11Device36_rank : triRankFastB 106 144 46 46 20 = 2139837 := by
  apply triRankFastB_of_chunk
  rw [show 144 + 1 = 70 + 75 by decide, triRankChunk_add, Nat.zero_add, w15ProjectionD11Device36_rank_0]
  rw [show 75 = 70 + 5 by decide, triRankChunk_add, Nat.zero_add, w15ProjectionD11Device36_rank_1]
  exact w15ProjectionD11Device36_rank_2
private def cML_w15ProjectionD11Device36_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 377, 396, 414, 431, 447, 462, 476, 489, 501, 512, 522, 531, 539, 546, 552, 557, 561, 564, 566]
private def rIL_w15ProjectionD11Device36_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547]
private theorem cMF_w15ProjectionD11Device36_right : cFastB 46 46 20 190 46 46 = 567 := by decide +kernel
private theorem root_w15ProjectionD11Device36_right : Nat.sqrt 567 = 23 := by decide +kernel
private theorem cm_w15ProjectionD11Device36_right : buildCMid 46 46 20 190 (nmin (144 + 1) 46) 0 = cML_w15ProjectionD11Device36_right := by decide +kernel
private theorem rl_w15ProjectionD11Device36_right : buildRInf 30 567 200 1 = rIL_w15ProjectionD11Device36_right := by decide +kernel
private theorem w15ProjectionD11Device36_right_0 : pluckerChunk 144 46 46 20 190 30 23 cML_w15ProjectionD11Device36_right rIL_w15ProjectionD11Device36_right 567 26 210 0 0 = (177863, 5841205) := by decide +kernel
private theorem w15ProjectionD11Device36_right_1 : pluckerChunk 144 46 46 20 190 30 23 cML_w15ProjectionD11Device36_right rIL_w15ProjectionD11Device36_right 567 26 184 177863 5841205 = (1118654, 39912344) := by decide +kernel
private theorem w15ProjectionD11Device36_right_2 : pluckerChunk 144 46 46 20 190 30 23 cML_w15ProjectionD11Device36_right rIL_w15ProjectionD11Device36_right 567 26 158 1118654 39912344 = (2111191, 93753313) := by decide +kernel
private theorem w15ProjectionD11Device36_right_3 : pluckerChunk 144 46 46 20 190 30 23 cML_w15ProjectionD11Device36_right rIL_w15ProjectionD11Device36_right 567 26 132 2111191 93753313 = (2720436, 142478990) := by decide +kernel
private theorem w15ProjectionD11Device36_right_4 : pluckerChunk 144 46 46 20 190 30 23 cML_w15ProjectionD11Device36_right rIL_w15ProjectionD11Device36_right 567 26 106 2720436 142478990 = (2950485, 166605871) := by decide +kernel
private theorem w15ProjectionD11Device36_right_5 : pluckerChunk 144 46 46 20 190 30 23 cML_w15ProjectionD11Device36_right rIL_w15ProjectionD11Device36_right 567 26 80 2950485 166605871 = (2959815, 167801326) := by decide +kernel
private theorem w15ProjectionD11Device36_right_6 : pluckerChunk 144 46 46 20 190 30 23 cML_w15ProjectionD11Device36_right rIL_w15ProjectionD11Device36_right 567 26 54 2959815 167801326 = (2959815, 167801326) := by decide +kernel
private theorem w15ProjectionD11Device36_right_7 : pluckerChunk 144 46 46 20 190 30 23 cML_w15ProjectionD11Device36_right rIL_w15ProjectionD11Device36_right 567 26 28 2959815 167801326 = (2959815, 167801326) := by decide +kernel
private theorem w15ProjectionD11Device36_right_8 : pluckerChunk 144 46 46 20 190 30 23 cML_w15ProjectionD11Device36_right rIL_w15ProjectionD11Device36_right 567 26 2 2959815 167801326 = (2959815, 167801326) := by decide +kernel
private theorem w15ProjectionD11Device36_right_9 : pluckerChunk 144 46 46 20 190 30 23 cML_w15ProjectionD11Device36_right rIL_w15ProjectionD11Device36_right 567 2 0 2959815 167801326 = (2959815, 167801326) := by decide +kernel
private theorem w15ProjectionD11Device36_right : pluckerUGFast 144 46 46 20 190 30 = (2959815, 167801326) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device36_right root_w15ProjectionD11Device36_right cm_w15ProjectionD11Device36_right rl_w15ProjectionD11Device36_right
  rw [show 46 + 190 = 26 + 210 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device36_right_0]
  rw [show 210 = 26 + 184 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device36_right_1]
  rw [show 184 = 26 + 158 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device36_right_2]
  rw [show 158 = 26 + 132 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device36_right_3]
  rw [show 132 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device36_right_4]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device36_right_5]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device36_right_6]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device36_right_7]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device36_right_8]
  exact w15ProjectionD11Device36_right_9
private def cML_w15ProjectionD11Device36_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 377, 396, 414, 431, 447, 462, 476, 489, 501, 512, 522, 531, 539, 546, 552, 557, 561, 564, 566]
private def rIL_w15ProjectionD11Device36_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342, 361, 380, 400, 420, 441, 462, 484, 506, 529, 552]
private theorem cMF_w15ProjectionD11Device36_left : cFastB 46 46 20 190 46 46 = 567 := by decide +kernel
private theorem root_w15ProjectionD11Device36_left : Nat.sqrt 567 = 23 := by decide +kernel
private theorem cm_w15ProjectionD11Device36_left : buildCMid 46 46 20 190 (nmin (144 + 1) 46) 0 = cML_w15ProjectionD11Device36_left := by decide +kernel
private theorem rl_w15ProjectionD11Device36_left : buildRInf 0 567 200 1 = rIL_w15ProjectionD11Device36_left := by decide +kernel
private theorem w15ProjectionD11Device36_left_0 : pluckerChunk 144 46 46 20 190 0 23 cML_w15ProjectionD11Device36_left rIL_w15ProjectionD11Device36_left 567 26 210 0 0 = (229733, 651265) := by decide +kernel
private theorem w15ProjectionD11Device36_left_1 : pluckerChunk 144 46 46 20 190 0 23 cML_w15ProjectionD11Device36_left rIL_w15ProjectionD11Device36_left 567 26 184 229733 651265 = (1493996, 7798183) := by decide +kernel
private theorem w15ProjectionD11Device36_left_2 : pluckerChunk 144 46 46 20 190 0 23 cML_w15ProjectionD11Device36_left rIL_w15ProjectionD11Device36_left 567 26 158 1493996 7798183 = (3057969, 32411781) := by decide +kernel
private theorem w15ProjectionD11Device36_left_3 : pluckerChunk 144 46 46 20 190 0 23 cML_w15ProjectionD11Device36_left rIL_w15ProjectionD11Device36_left 567 26 132 3057969 32411781 = (4291738, 78667900) := by decide +kernel
private theorem w15ProjectionD11Device36_left_4 : pluckerChunk 144 46 46 20 190 0 23 cML_w15ProjectionD11Device36_left rIL_w15ProjectionD11Device36_left 567 26 106 4291738 78667900 = (5143251, 132326531) := by decide +kernel
private theorem w15ProjectionD11Device36_left_5 : pluckerChunk 144 46 46 20 190 0 23 cML_w15ProjectionD11Device36_left rIL_w15ProjectionD11Device36_left 567 26 80 5143251 132326531 = (5612053, 173596444) := by decide +kernel
private theorem w15ProjectionD11Device36_left_6 : pluckerChunk 144 46 46 20 190 0 23 cML_w15ProjectionD11Device36_left rIL_w15ProjectionD11Device36_left 567 26 54 5612053 173596444 = (5744471, 188329537) := by decide +kernel
private theorem w15ProjectionD11Device36_left_7 : pluckerChunk 144 46 46 20 190 0 23 cML_w15ProjectionD11Device36_left rIL_w15ProjectionD11Device36_left 567 26 28 5744471 188329537 = (5746897, 188652840) := by decide +kernel
private theorem w15ProjectionD11Device36_left_8 : pluckerChunk 144 46 46 20 190 0 23 cML_w15ProjectionD11Device36_left rIL_w15ProjectionD11Device36_left 567 26 2 5746897 188652840 = (5746897, 188652840) := by decide +kernel
private theorem w15ProjectionD11Device36_left_9 : pluckerChunk 144 46 46 20 190 0 23 cML_w15ProjectionD11Device36_left rIL_w15ProjectionD11Device36_left 567 2 0 5746897 188652840 = (5746897, 188652840) := by decide +kernel
private theorem w15ProjectionD11Device36_left : pluckerUGFast 144 46 46 20 190 0 = (5746897, 188652840) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device36_left root_w15ProjectionD11Device36_left cm_w15ProjectionD11Device36_left rl_w15ProjectionD11Device36_left
  rw [show 46 + 190 = 26 + 210 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device36_left_0]
  rw [show 210 = 26 + 184 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device36_left_1]
  rw [show 184 = 26 + 158 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device36_left_2]
  rw [show 158 = 26 + 132 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device36_left_3]
  rw [show 132 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device36_left_4]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device36_left_5]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device36_left_6]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device36_left_7]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device36_left_8]
  exact w15ProjectionD11Device36_left_9
theorem w15ProjectionD11Device36_ok : proved 2341 2600 w15ProjectionD11Device36 := by
  change skewCheck 2341 2600 211 0 ⟨106,144,46,46,20,30,132⟩ = true
  exact skewCheck_of_vals w15ProjectionD11Device36_count w15ProjectionD11Device36_rank w15ProjectionD11Device36_left w15ProjectionD11Device36_right (by decide +kernel)


end Koala7039.Projection

end BundlePiece5

section BundlePiece6

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

def w15ProjectionD11Device37 : Device := ⟨⟨69,94,29,29,12,9,76⟩, 229, 0⟩
private theorem w15ProjectionD11Device37_count : triStatsFast 94 29 29 12 = (18837, 1017120, 347282) := by decide +kernel
private theorem w15ProjectionD11Device37_rank_0 : triRankChunk 69 29 29 12 70 25 0 = 254120 := by decide +kernel
private theorem w15ProjectionD11Device37_rank_1 : triRankChunk 69 29 29 12 25 0 254120 = 382008 := by decide +kernel
private theorem w15ProjectionD11Device37_rank : triRankFastB 69 94 29 29 12 = 382008 := by
  apply triRankFastB_of_chunk
  rw [show 94 + 1 = 70 + 25 by decide, triRankChunk_add, Nat.zero_add, w15ProjectionD11Device37_rank_0]
  exact w15ProjectionD11Device37_rank_1
private def cML_w15ProjectionD11Device37_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_w15ProjectionD11Device37_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226]
private theorem cMF_w15ProjectionD11Device37_right : cFastB 29 29 12 123 29 29 = 234 := by decide +kernel
private theorem root_w15ProjectionD11Device37_right : Nat.sqrt 234 = 15 := by decide +kernel
private theorem cm_w15ProjectionD11Device37_right : buildCMid 29 29 12 123 (nmin (94 + 1) 29) 0 = cML_w15ProjectionD11Device37_right := by decide +kernel
private theorem rl_w15ProjectionD11Device37_right : buildRInf 9 234 200 1 = rIL_w15ProjectionD11Device37_right := by decide +kernel
private theorem w15ProjectionD11Device37_right_0 : pluckerChunk 94 29 29 12 123 9 15 cML_w15ProjectionD11Device37_right rIL_w15ProjectionD11Device37_right 234 26 126 0 0 = (127722, 1513728) := by decide +kernel
private theorem w15ProjectionD11Device37_right_1 : pluckerChunk 94 29 29 12 123 9 15 cML_w15ProjectionD11Device37_right rIL_w15ProjectionD11Device37_right 234 26 100 127722 1513728 = (475810, 9150388) := by decide +kernel
private theorem w15ProjectionD11Device37_right_2 : pluckerChunk 94 29 29 12 123 9 15 cML_w15ProjectionD11Device37_right rIL_w15ProjectionD11Device37_right 234 26 74 475810 9150388 = (672188, 18335317) := by decide +kernel
private theorem w15ProjectionD11Device37_right_3 : pluckerChunk 94 29 29 12 123 9 15 cML_w15ProjectionD11Device37_right rIL_w15ProjectionD11Device37_right 234 26 48 672188 18335317 = (718197, 21521113) := by decide +kernel
private theorem w15ProjectionD11Device37_right_4 : pluckerChunk 94 29 29 12 123 9 15 cML_w15ProjectionD11Device37_right rIL_w15ProjectionD11Device37_right 234 26 22 718197 21521113 = (718197, 21521113) := by decide +kernel
private theorem w15ProjectionD11Device37_right_5 : pluckerChunk 94 29 29 12 123 9 15 cML_w15ProjectionD11Device37_right rIL_w15ProjectionD11Device37_right 234 22 0 718197 21521113 = (718197, 21521113) := by decide +kernel
private theorem w15ProjectionD11Device37_right : pluckerUGFast 94 29 29 12 123 9 = (718197, 21521113) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device37_right root_w15ProjectionD11Device37_right cm_w15ProjectionD11Device37_right rl_w15ProjectionD11Device37_right
  rw [show 29 + 123 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device37_right_0]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device37_right_1]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device37_right_2]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device37_right_3]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device37_right_4]
  exact w15ProjectionD11Device37_right_5
private def cML_w15ProjectionD11Device37_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_w15ProjectionD11Device37_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225]
private theorem cMF_w15ProjectionD11Device37_left : cFastB 29 29 12 123 29 29 = 234 := by decide +kernel
private theorem root_w15ProjectionD11Device37_left : Nat.sqrt 234 = 15 := by decide +kernel
private theorem cm_w15ProjectionD11Device37_left : buildCMid 29 29 12 123 (nmin (94 + 1) 29) 0 = cML_w15ProjectionD11Device37_left := by decide +kernel
private theorem rl_w15ProjectionD11Device37_left : buildRInf 0 234 200 1 = rIL_w15ProjectionD11Device37_left := by decide +kernel
private theorem w15ProjectionD11Device37_left_0 : pluckerChunk 94 29 29 12 123 0 15 cML_w15ProjectionD11Device37_left rIL_w15ProjectionD11Device37_left 234 26 126 0 0 = (143283, 408015) := by decide +kernel
private theorem w15ProjectionD11Device37_left_1 : pluckerChunk 94 29 29 12 123 0 15 cML_w15ProjectionD11Device37_left rIL_w15ProjectionD11Device37_left 234 26 100 143283 408015 = (569279, 4419557) := by decide +kernel
private theorem w15ProjectionD11Device37_left_2 : pluckerChunk 94 29 29 12 123 0 15 cML_w15ProjectionD11Device37_left rIL_w15ProjectionD11Device37_left 234 26 74 569279 4419557 = (863787, 13496122) := by decide +kernel
private theorem w15ProjectionD11Device37_left_3 : pluckerChunk 94 29 29 12 123 0 15 cML_w15ProjectionD11Device37_left rIL_w15ProjectionD11Device37_left 234 26 48 863787 13496122 = (1000452, 21061574) := by decide +kernel
private theorem w15ProjectionD11Device37_left_4 : pluckerChunk 94 29 29 12 123 0 15 cML_w15ProjectionD11Device37_left rIL_w15ProjectionD11Device37_left 234 26 22 1000452 21061574 = (1016577, 22284796) := by decide +kernel
private theorem w15ProjectionD11Device37_left_5 : pluckerChunk 94 29 29 12 123 0 15 cML_w15ProjectionD11Device37_left rIL_w15ProjectionD11Device37_left 234 22 0 1016577 22284796 = (1016577, 22284796) := by decide +kernel
private theorem w15ProjectionD11Device37_left : pluckerUGFast 94 29 29 12 123 0 = (1016577, 22284796) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device37_left root_w15ProjectionD11Device37_left cm_w15ProjectionD11Device37_left rl_w15ProjectionD11Device37_left
  rw [show 29 + 123 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device37_left_0]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device37_left_1]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device37_left_2]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device37_left_3]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device37_left_4]
  exact w15ProjectionD11Device37_left_5
theorem w15ProjectionD11Device37_ok : proved 2341 2600 w15ProjectionD11Device37 := by
  change skewCheck 2341 2600 229 0 ⟨69,94,29,29,12,9,76⟩ = true
  exact skewCheck_of_vals w15ProjectionD11Device37_count w15ProjectionD11Device37_rank w15ProjectionD11Device37_left w15ProjectionD11Device37_right (by decide +kernel)

def w15ProjectionD11Device38 : Device := ⟨⟨47,64,20,20,8,2,66⟩, 229, 0⟩
private theorem w15ProjectionD11Device38_count : triStatsFast 64 20 20 8 = (6435, 236886, 81072) := by decide +kernel
private theorem w15ProjectionD11Device38_rank_0 : triRankChunk 47 20 20 8 65 0 0 = 89312 := by decide +kernel
private theorem w15ProjectionD11Device38_rank : triRankFastB 47 64 20 20 8 = 89312 := by
  apply triRankFastB_of_chunk
  exact w15ProjectionD11Device38_rank_0
private def cML_w15ProjectionD11Device38_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 89, 96, 102, 107, 111, 114, 116]
private def rIL_w15ProjectionD11Device38_right : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112]
private theorem cMF_w15ProjectionD11Device38_right : cFastB 20 20 8 84 20 20 = 117 := by decide +kernel
private theorem root_w15ProjectionD11Device38_right : Nat.sqrt 117 = 10 := by decide +kernel
private theorem cm_w15ProjectionD11Device38_right : buildCMid 20 20 8 84 (nmin (64 + 1) 20) 0 = cML_w15ProjectionD11Device38_right := by decide +kernel
private theorem rl_w15ProjectionD11Device38_right : buildRInf 2 117 200 1 = rIL_w15ProjectionD11Device38_right := by decide +kernel
private theorem w15ProjectionD11Device38_right_0 : pluckerChunk 64 20 20 8 84 2 10 cML_w15ProjectionD11Device38_right rIL_w15ProjectionD11Device38_right 117 26 78 0 0 = (77936, 423176) := by decide +kernel
private theorem w15ProjectionD11Device38_right_1 : pluckerChunk 64 20 20 8 84 2 10 cML_w15ProjectionD11Device38_right rIL_w15ProjectionD11Device38_right 117 26 52 77936 423176 = (180614, 2439604) := by decide +kernel
private theorem w15ProjectionD11Device38_right_2 : pluckerChunk 64 20 20 8 84 2 10 cML_w15ProjectionD11Device38_right rIL_w15ProjectionD11Device38_right 117 26 26 180614 2439604 = (207148, 3547119) := by decide +kernel
private theorem w15ProjectionD11Device38_right_3 : pluckerChunk 64 20 20 8 84 2 10 cML_w15ProjectionD11Device38_right rIL_w15ProjectionD11Device38_right 117 26 0 207148 3547119 = (207153, 3547434) := by decide +kernel
private theorem w15ProjectionD11Device38_right : pluckerUGFast 64 20 20 8 84 2 = (207153, 3547434) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device38_right root_w15ProjectionD11Device38_right cm_w15ProjectionD11Device38_right rl_w15ProjectionD11Device38_right
  rw [show 20 + 84 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device38_right_0]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device38_right_1]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device38_right_2]
  exact w15ProjectionD11Device38_right_3
private def cML_w15ProjectionD11Device38_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 89, 96, 102, 107, 111, 114, 116]
private def rIL_w15ProjectionD11Device38_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110]
private theorem cMF_w15ProjectionD11Device38_left : cFastB 20 20 8 84 20 20 = 117 := by decide +kernel
private theorem root_w15ProjectionD11Device38_left : Nat.sqrt 117 = 10 := by decide +kernel
private theorem cm_w15ProjectionD11Device38_left : buildCMid 20 20 8 84 (nmin (64 + 1) 20) 0 = cML_w15ProjectionD11Device38_left := by decide +kernel
private theorem rl_w15ProjectionD11Device38_left : buildRInf 0 117 200 1 = rIL_w15ProjectionD11Device38_left := by decide +kernel
private theorem w15ProjectionD11Device38_left_0 : pluckerChunk 64 20 20 8 84 0 10 cML_w15ProjectionD11Device38_left rIL_w15ProjectionD11Device38_left 117 26 78 0 0 = (81373, 260469) := by decide +kernel
private theorem w15ProjectionD11Device38_left_1 : pluckerChunk 64 20 20 8 84 0 10 cML_w15ProjectionD11Device38_left rIL_w15ProjectionD11Device38_left 117 26 52 81373 260469 = (197336, 2061024) := by decide +kernel
private theorem w15ProjectionD11Device38_left_2 : pluckerChunk 64 20 20 8 84 0 10 cML_w15ProjectionD11Device38_left rIL_w15ProjectionD11Device38_left 117 26 26 197336 2061024 = (236241, 3548919) := by decide +kernel
private theorem w15ProjectionD11Device38_left_3 : pluckerChunk 64 20 20 8 84 0 10 cML_w15ProjectionD11Device38_left rIL_w15ProjectionD11Device38_left 117 26 0 236241 3548919 = (236727, 3576883) := by decide +kernel
private theorem w15ProjectionD11Device38_left : pluckerUGFast 64 20 20 8 84 0 = (236727, 3576883) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device38_left root_w15ProjectionD11Device38_left cm_w15ProjectionD11Device38_left rl_w15ProjectionD11Device38_left
  rw [show 20 + 84 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device38_left_0]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device38_left_1]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device38_left_2]
  exact w15ProjectionD11Device38_left_3
theorem w15ProjectionD11Device38_ok : proved 2341 2600 w15ProjectionD11Device38 := by
  change skewCheck 2341 2600 229 0 ⟨47,64,20,20,8,2,66⟩ = true
  exact skewCheck_of_vals w15ProjectionD11Device38_count w15ProjectionD11Device38_rank w15ProjectionD11Device38_left w15ProjectionD11Device38_right (by decide +kernel)

def w15ProjectionD11Device39 : Device := ⟨⟨40,55,16,16,6,0,65⟩, 229, 0⟩
private theorem w15ProjectionD11Device39_count : triStatsFast 55 16 16 6 = (3696, 115885, 36890) := by decide +kernel
private theorem w15ProjectionD11Device39_rank_0 : triRankChunk 40 16 16 6 56 0 0 = 43771 := by decide +kernel
private theorem w15ProjectionD11Device39_rank : triRankFastB 40 55 16 16 6 = 43771 := by
  apply triRankFastB_of_chunk
  exact w15ProjectionD11Device39_rank_0
private def cML_w15ProjectionD11Device39_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 62, 67, 71, 74, 76]
private def rIL_w15ProjectionD11Device39_right : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72]
private theorem cMF_w15ProjectionD11Device39_right : cFastB 16 16 6 71 16 16 = 77 := by decide +kernel
private theorem root_w15ProjectionD11Device39_right : Nat.sqrt 77 = 8 := by decide +kernel
private theorem cm_w15ProjectionD11Device39_right : buildCMid 16 16 6 71 (nmin (55 + 1) 16) 0 = cML_w15ProjectionD11Device39_right := by decide +kernel
private theorem rl_w15ProjectionD11Device39_right : buildRInf 0 77 200 1 = rIL_w15ProjectionD11Device39_right := by decide +kernel
private theorem w15ProjectionD11Device39_right_0 : pluckerChunk 55 16 16 6 71 0 8 cML_w15ProjectionD11Device39_right rIL_w15ProjectionD11Device39_right 77 26 61 0 0 = (54362, 212155) := by decide +kernel
private theorem w15ProjectionD11Device39_right_1 : pluckerChunk 55 16 16 6 71 0 8 cML_w15ProjectionD11Device39_right rIL_w15ProjectionD11Device39_right 77 26 35 54362 212155 = (107837, 1235982) := by decide +kernel
private theorem w15ProjectionD11Device39_right_2 : pluckerChunk 55 16 16 6 71 0 8 cML_w15ProjectionD11Device39_right rIL_w15ProjectionD11Device39_right 77 26 9 107837 1235982 = (115747, 1547490) := by decide +kernel
private theorem w15ProjectionD11Device39_right_3 : pluckerChunk 55 16 16 6 71 0 8 cML_w15ProjectionD11Device39_right rIL_w15ProjectionD11Device39_right 77 9 0 115747 1547490 = (115747, 1547490) := by decide +kernel
private theorem w15ProjectionD11Device39_right : pluckerUGFast 55 16 16 6 71 0 = (115747, 1547490) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device39_right root_w15ProjectionD11Device39_right cm_w15ProjectionD11Device39_right rl_w15ProjectionD11Device39_right
  rw [show 16 + 71 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device39_right_0]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device39_right_1]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device39_right_2]
  exact w15ProjectionD11Device39_right_3
private def cML_w15ProjectionD11Device39_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 62, 67, 71, 74, 76]
private def rIL_w15ProjectionD11Device39_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72]
private theorem cMF_w15ProjectionD11Device39_left : cFastB 16 16 6 71 16 16 = 77 := by decide +kernel
private theorem root_w15ProjectionD11Device39_left : Nat.sqrt 77 = 8 := by decide +kernel
private theorem cm_w15ProjectionD11Device39_left : buildCMid 16 16 6 71 (nmin (55 + 1) 16) 0 = cML_w15ProjectionD11Device39_left := by decide +kernel
private theorem rl_w15ProjectionD11Device39_left : buildRInf 0 77 200 1 = rIL_w15ProjectionD11Device39_left := by decide +kernel
private theorem w15ProjectionD11Device39_left_0 : pluckerChunk 55 16 16 6 71 0 8 cML_w15ProjectionD11Device39_left rIL_w15ProjectionD11Device39_left 77 26 61 0 0 = (54362, 212155) := by decide +kernel
private theorem w15ProjectionD11Device39_left_1 : pluckerChunk 55 16 16 6 71 0 8 cML_w15ProjectionD11Device39_left rIL_w15ProjectionD11Device39_left 77 26 35 54362 212155 = (107837, 1235982) := by decide +kernel
private theorem w15ProjectionD11Device39_left_2 : pluckerChunk 55 16 16 6 71 0 8 cML_w15ProjectionD11Device39_left rIL_w15ProjectionD11Device39_left 77 26 9 107837 1235982 = (115747, 1547490) := by decide +kernel
private theorem w15ProjectionD11Device39_left_3 : pluckerChunk 55 16 16 6 71 0 8 cML_w15ProjectionD11Device39_left rIL_w15ProjectionD11Device39_left 77 9 0 115747 1547490 = (115747, 1547490) := by decide +kernel
private theorem w15ProjectionD11Device39_left : pluckerUGFast 55 16 16 6 71 0 = (115747, 1547490) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device39_left root_w15ProjectionD11Device39_left cm_w15ProjectionD11Device39_left rl_w15ProjectionD11Device39_left
  rw [show 16 + 71 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device39_left_0]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device39_left_1]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device39_left_2]
  exact w15ProjectionD11Device39_left_3
theorem w15ProjectionD11Device39_ok : proved 2341 2600 w15ProjectionD11Device39 := by
  change skewCheck 2341 2600 229 0 ⟨40,55,16,16,6,0,65⟩ = true
  exact skewCheck_of_vals w15ProjectionD11Device39_count w15ProjectionD11Device39_rank w15ProjectionD11Device39_left w15ProjectionD11Device39_right (by decide +kernel)

def w15ProjectionD11Device40 : Device := ⟨⟨36,49,14,14,5,0,137⟩, 229, 0⟩
private theorem w15ProjectionD11Device40_count : triStatsFast 49 14 14 5 = (2580, 71905, 22335) := by decide +kernel
private theorem w15ProjectionD11Device40_rank_0 : triRankChunk 36 14 14 5 50 0 0 = 28020 := by decide +kernel
private theorem w15ProjectionD11Device40_rank : triRankFastB 36 49 14 14 5 = 28020 := by
  apply triRankFastB_of_chunk
  exact w15ProjectionD11Device40_rank_0
private def cML_w15ProjectionD11Device40_right : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 50, 54, 57, 59]
private def rIL_w15ProjectionD11Device40_right : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56]
private theorem cMF_w15ProjectionD11Device40_right : cFastB 14 14 5 63 14 14 = 60 := by decide +kernel
private theorem root_w15ProjectionD11Device40_right : Nat.sqrt 60 = 7 := by decide +kernel
private theorem cm_w15ProjectionD11Device40_right : buildCMid 14 14 5 63 (nmin (49 + 1) 14) 0 = cML_w15ProjectionD11Device40_right := by decide +kernel
private theorem rl_w15ProjectionD11Device40_right : buildRInf 0 60 200 1 = rIL_w15ProjectionD11Device40_right := by decide +kernel
private theorem w15ProjectionD11Device40_right_0 : pluckerChunk 49 14 14 5 63 0 7 cML_w15ProjectionD11Device40_right rIL_w15ProjectionD11Device40_right 60 26 51 0 0 = (39963, 177812) := by decide +kernel
private theorem w15ProjectionD11Device40_right_1 : pluckerChunk 49 14 14 5 63 0 7 cML_w15ProjectionD11Device40_right rIL_w15ProjectionD11Device40_right 60 26 25 39963 177812 = (70178, 802479) := by decide +kernel
private theorem w15ProjectionD11Device40_right_2 : pluckerChunk 49 14 14 5 63 0 7 cML_w15ProjectionD11Device40_right rIL_w15ProjectionD11Device40_right 60 25 0 70178 802479 = (71782, 865907) := by decide +kernel
private theorem w15ProjectionD11Device40_right : pluckerUGFast 49 14 14 5 63 0 = (71782, 865907) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device40_right root_w15ProjectionD11Device40_right cm_w15ProjectionD11Device40_right rl_w15ProjectionD11Device40_right
  rw [show 14 + 63 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device40_right_0]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device40_right_1]
  exact w15ProjectionD11Device40_right_2
private def cML_w15ProjectionD11Device40_left : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 50, 54, 57, 59]
private def rIL_w15ProjectionD11Device40_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56]
private theorem cMF_w15ProjectionD11Device40_left : cFastB 14 14 5 63 14 14 = 60 := by decide +kernel
private theorem root_w15ProjectionD11Device40_left : Nat.sqrt 60 = 7 := by decide +kernel
private theorem cm_w15ProjectionD11Device40_left : buildCMid 14 14 5 63 (nmin (49 + 1) 14) 0 = cML_w15ProjectionD11Device40_left := by decide +kernel
private theorem rl_w15ProjectionD11Device40_left : buildRInf 0 60 200 1 = rIL_w15ProjectionD11Device40_left := by decide +kernel
private theorem w15ProjectionD11Device40_left_0 : pluckerChunk 49 14 14 5 63 0 7 cML_w15ProjectionD11Device40_left rIL_w15ProjectionD11Device40_left 60 26 51 0 0 = (39963, 177812) := by decide +kernel
private theorem w15ProjectionD11Device40_left_1 : pluckerChunk 49 14 14 5 63 0 7 cML_w15ProjectionD11Device40_left rIL_w15ProjectionD11Device40_left 60 26 25 39963 177812 = (70178, 802479) := by decide +kernel
private theorem w15ProjectionD11Device40_left_2 : pluckerChunk 49 14 14 5 63 0 7 cML_w15ProjectionD11Device40_left rIL_w15ProjectionD11Device40_left 60 25 0 70178 802479 = (71782, 865907) := by decide +kernel
private theorem w15ProjectionD11Device40_left : pluckerUGFast 49 14 14 5 63 0 = (71782, 865907) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device40_left root_w15ProjectionD11Device40_left cm_w15ProjectionD11Device40_left rl_w15ProjectionD11Device40_left
  rw [show 14 + 63 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device40_left_0]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device40_left_1]
  exact w15ProjectionD11Device40_left_2
theorem w15ProjectionD11Device40_ok : proved 2341 2600 w15ProjectionD11Device40 := by
  change skewCheck 2341 2600 229 0 ⟨36,49,14,14,5,0,137⟩ = true
  exact skewCheck_of_vals w15ProjectionD11Device40_count w15ProjectionD11Device40_rank w15ProjectionD11Device40_left w15ProjectionD11Device40_right (by decide +kernel)

def w15ProjectionD11Device41 : Device := ⟨⟨63,86,25,25,10,17,427⟩, 233, 0⟩
private theorem w15ProjectionD11Device41_count : triStatsFast 86 25 25 10 = (13112, 643016, 207570) := by decide +kernel
private theorem w15ProjectionD11Device41_rank_0 : triRankChunk 63 25 25 10 70 17 0 = 198255 := by decide +kernel
private theorem w15ProjectionD11Device41_rank_1 : triRankChunk 63 25 25 10 17 0 198255 = 244925 := by decide +kernel
private theorem w15ProjectionD11Device41_rank : triRankFastB 63 86 25 25 10 = 244925 := by
  apply triRankFastB_of_chunk
  rw [show 86 + 1 = 70 + 17 by decide, triRankChunk_add, Nat.zero_add, w15ProjectionD11Device41_rank_0]
  exact w15ProjectionD11Device41_rank_1
private def cML_w15ProjectionD11Device41_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 131, 140, 148, 155, 161, 166, 170, 173, 175]
private def rIL_w15ProjectionD11Device41_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169]
private theorem cMF_w15ProjectionD11Device41_right : cFastB 25 25 10 111 25 25 = 176 := by decide +kernel
private theorem root_w15ProjectionD11Device41_right : Nat.sqrt 176 = 13 := by decide +kernel
private theorem cm_w15ProjectionD11Device41_right : buildCMid 25 25 10 111 (nmin (86 + 1) 25) 0 = cML_w15ProjectionD11Device41_right := by decide +kernel
private theorem rl_w15ProjectionD11Device41_right : buildRInf 17 176 200 1 = rIL_w15ProjectionD11Device41_right := by decide +kernel
private theorem w15ProjectionD11Device41_right_0 : pluckerChunk 86 25 25 10 111 17 13 cML_w15ProjectionD11Device41_right rIL_w15ProjectionD11Device41_right 176 26 110 0 0 = (99267, 1975972) := by decide +kernel
private theorem w15ProjectionD11Device41_right_1 : pluckerChunk 86 25 25 10 111 17 13 cML_w15ProjectionD11Device41_right rIL_w15ProjectionD11Device41_right 176 26 84 99267 1975972 = (283247, 8068878) := by decide +kernel
private theorem w15ProjectionD11Device41_right_2 : pluckerChunk 86 25 25 10 111 17 13 cML_w15ProjectionD11Device41_right rIL_w15ProjectionD11Device41_right 176 26 58 283247 8068878 = (348657, 11799208) := by decide +kernel
private theorem w15ProjectionD11Device41_right_3 : pluckerChunk 86 25 25 10 111 17 13 cML_w15ProjectionD11Device41_right rIL_w15ProjectionD11Device41_right 176 26 32 348657 11799208 = (349515, 11866227) := by decide +kernel
private theorem w15ProjectionD11Device41_right_4 : pluckerChunk 86 25 25 10 111 17 13 cML_w15ProjectionD11Device41_right rIL_w15ProjectionD11Device41_right 176 26 6 349515 11866227 = (349515, 11866227) := by decide +kernel
private theorem w15ProjectionD11Device41_right_5 : pluckerChunk 86 25 25 10 111 17 13 cML_w15ProjectionD11Device41_right rIL_w15ProjectionD11Device41_right 176 6 0 349515 11866227 = (349515, 11866227) := by decide +kernel
private theorem w15ProjectionD11Device41_right : pluckerUGFast 86 25 25 10 111 17 = (349515, 11866227) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device41_right root_w15ProjectionD11Device41_right cm_w15ProjectionD11Device41_right rl_w15ProjectionD11Device41_right
  rw [show 25 + 111 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device41_right_0]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device41_right_1]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device41_right_2]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device41_right_3]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device41_right_4]
  exact w15ProjectionD11Device41_right_5
private def cML_w15ProjectionD11Device41_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 131, 140, 148, 155, 161, 166, 170, 173, 175]
private def rIL_w15ProjectionD11Device41_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169]
private theorem cMF_w15ProjectionD11Device41_left : cFastB 25 25 10 111 25 25 = 176 := by decide +kernel
private theorem root_w15ProjectionD11Device41_left : Nat.sqrt 176 = 13 := by decide +kernel
private theorem cm_w15ProjectionD11Device41_left : buildCMid 25 25 10 111 (nmin (86 + 1) 25) 0 = cML_w15ProjectionD11Device41_left := by decide +kernel
private theorem rl_w15ProjectionD11Device41_left : buildRInf 0 176 200 1 = rIL_w15ProjectionD11Device41_left := by decide +kernel
private theorem w15ProjectionD11Device41_left_0 : pluckerChunk 86 25 25 10 111 0 13 cML_w15ProjectionD11Device41_left rIL_w15ProjectionD11Device41_left 176 26 110 0 0 = (128477, 369017) := by decide +kernel
private theorem w15ProjectionD11Device41_left_1 : pluckerChunk 86 25 25 10 111 0 13 cML_w15ProjectionD11Device41_left rIL_w15ProjectionD11Device41_left 176 26 84 128477 369017 = (412804, 3729720) := by decide +kernel
private theorem w15ProjectionD11Device41_left_2 : pluckerChunk 86 25 25 10 111 0 13 cML_w15ProjectionD11Device41_left rIL_w15ProjectionD11Device41_left 176 26 58 412804 3729720 = (585366, 9802462) := by decide +kernel
private theorem w15ProjectionD11Device41_left_3 : pluckerChunk 86 25 25 10 111 0 13 cML_w15ProjectionD11Device41_left rIL_w15ProjectionD11Device41_left 176 26 32 585366 9802462 = (641637, 13088972) := by decide +kernel
private theorem w15ProjectionD11Device41_left_4 : pluckerChunk 86 25 25 10 111 0 13 cML_w15ProjectionD11Device41_left rIL_w15ProjectionD11Device41_left 176 26 6 641637 13088972 = (642515, 13157639) := by decide +kernel
private theorem w15ProjectionD11Device41_left_5 : pluckerChunk 86 25 25 10 111 0 13 cML_w15ProjectionD11Device41_left rIL_w15ProjectionD11Device41_left 176 6 0 642515 13157639 = (642515, 13157639) := by decide +kernel
private theorem w15ProjectionD11Device41_left : pluckerUGFast 86 25 25 10 111 0 = (642515, 13157639) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device41_left root_w15ProjectionD11Device41_left cm_w15ProjectionD11Device41_left rl_w15ProjectionD11Device41_left
  rw [show 25 + 111 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device41_left_0]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device41_left_1]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device41_left_2]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device41_left_3]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device41_left_4]
  exact w15ProjectionD11Device41_left_5
theorem w15ProjectionD11Device41_ok : proved 2341 2600 w15ProjectionD11Device41 := by
  change skewCheck 2341 2600 233 0 ⟨63,86,25,25,10,17,427⟩ = true
  exact skewCheck_of_vals w15ProjectionD11Device41_count w15ProjectionD11Device41_rank w15ProjectionD11Device41_left w15ProjectionD11Device41_right (by decide +kernel)

def w15ProjectionD11Device42 : Device := ⟨⟨41,56,17,17,7,1,76⟩, 229, 0⟩
private theorem w15ProjectionD11Device42_count : triStatsFast 56 17 17 7 = (4268, 136972, 45800) := by decide +kernel
private theorem w15ProjectionD11Device42_rank_0 : triRankChunk 41 17 17 7 57 0 0 = 51847 := by decide +kernel
private theorem w15ProjectionD11Device42_rank : triRankFastB 41 56 17 17 7 = 51847 := by
  apply triRankFastB_of_chunk
  exact w15ProjectionD11Device42_rank_0
private def cML_w15ProjectionD11Device42_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_w15ProjectionD11Device42_right : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87]
private theorem cMF_w15ProjectionD11Device42_right : cFastB 17 17 7 73 17 17 = 88 := by decide +kernel
private theorem root_w15ProjectionD11Device42_right : Nat.sqrt 88 = 9 := by decide +kernel
private theorem cm_w15ProjectionD11Device42_right : buildCMid 17 17 7 73 (nmin (56 + 1) 17) 0 = cML_w15ProjectionD11Device42_right := by decide +kernel
private theorem rl_w15ProjectionD11Device42_right : buildRInf 1 88 200 1 = rIL_w15ProjectionD11Device42_right := by decide +kernel
private theorem w15ProjectionD11Device42_right_0 : pluckerChunk 56 17 17 7 73 1 9 cML_w15ProjectionD11Device42_right rIL_w15ProjectionD11Device42_right 88 26 64 0 0 = (58596, 286682) := by decide +kernel
private theorem w15ProjectionD11Device42_right_1 : pluckerChunk 56 17 17 7 73 1 9 cML_w15ProjectionD11Device42_right rIL_w15ProjectionD11Device42_right 88 26 38 58596 286682 = (118256, 1494686) := by decide +kernel
private theorem w15ProjectionD11Device42_right_2 : pluckerChunk 56 17 17 7 73 1 9 cML_w15ProjectionD11Device42_right rIL_w15ProjectionD11Device42_right 88 26 12 118256 1494686 = (126536, 1829400) := by decide +kernel
private theorem w15ProjectionD11Device42_right_3 : pluckerChunk 56 17 17 7 73 1 9 cML_w15ProjectionD11Device42_right rIL_w15ProjectionD11Device42_right 88 12 0 126536 1829400 = (126536, 1829400) := by decide +kernel
private theorem w15ProjectionD11Device42_right : pluckerUGFast 56 17 17 7 73 1 = (126536, 1829400) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device42_right root_w15ProjectionD11Device42_right cm_w15ProjectionD11Device42_right rl_w15ProjectionD11Device42_right
  rw [show 17 + 73 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device42_right_0]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device42_right_1]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device42_right_2]
  exact w15ProjectionD11Device42_right_3
private def cML_w15ProjectionD11Device42_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_w15ProjectionD11Device42_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81]
private theorem cMF_w15ProjectionD11Device42_left : cFastB 17 17 7 73 17 17 = 88 := by decide +kernel
private theorem root_w15ProjectionD11Device42_left : Nat.sqrt 88 = 9 := by decide +kernel
private theorem cm_w15ProjectionD11Device42_left : buildCMid 17 17 7 73 (nmin (56 + 1) 17) 0 = cML_w15ProjectionD11Device42_left := by decide +kernel
private theorem rl_w15ProjectionD11Device42_left : buildRInf 0 88 200 1 = rIL_w15ProjectionD11Device42_left := by decide +kernel
private theorem w15ProjectionD11Device42_left_0 : pluckerChunk 56 17 17 7 73 0 9 cML_w15ProjectionD11Device42_left rIL_w15ProjectionD11Device42_left 88 26 64 0 0 = (60306, 219151) := by decide +kernel
private theorem w15ProjectionD11Device42_left_1 : pluckerChunk 56 17 17 7 73 0 9 cML_w15ProjectionD11Device42_left rIL_w15ProjectionD11Device42_left 88 26 38 60306 219151 = (125462, 1393350) := by decide +kernel
private theorem w15ProjectionD11Device42_left_2 : pluckerChunk 56 17 17 7 73 0 9 cML_w15ProjectionD11Device42_left rIL_w15ProjectionD11Device42_left 88 26 12 125462 1393350 = (136925, 1836410) := by decide +kernel
private theorem w15ProjectionD11Device42_left_3 : pluckerChunk 56 17 17 7 73 0 9 cML_w15ProjectionD11Device42_left rIL_w15ProjectionD11Device42_left 88 12 0 136925 1836410 = (136925, 1836410) := by decide +kernel
private theorem w15ProjectionD11Device42_left : pluckerUGFast 56 17 17 7 73 0 = (136925, 1836410) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device42_left root_w15ProjectionD11Device42_left cm_w15ProjectionD11Device42_left rl_w15ProjectionD11Device42_left
  rw [show 17 + 73 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device42_left_0]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device42_left_1]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device42_left_2]
  exact w15ProjectionD11Device42_left_3
theorem w15ProjectionD11Device42_ok : proved 2341 2600 w15ProjectionD11Device42 := by
  change skewCheck 2341 2600 229 0 ⟨41,56,17,17,7,1,76⟩ = true
  exact skewCheck_of_vals w15ProjectionD11Device42_count w15ProjectionD11Device42_rank w15ProjectionD11Device42_left w15ProjectionD11Device42_right (by decide +kernel)


end Koala7039.Projection

end BundlePiece6

section BundlePiece7

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

def w15ProjectionD11Device43 : Device := ⟨⟨54,74,21,21,8,9,264⟩, 229, 0⟩
private theorem w15ProjectionD11Device43_count : triStatsFast 74 21 21 8 = (8127, 341922, 107214) := by decide +kernel
private theorem w15ProjectionD11Device43_rank_0 : triRankChunk 54 21 21 8 70 5 0 = 128526 := by decide +kernel
private theorem w15ProjectionD11Device43_rank_1 : triRankChunk 54 21 21 8 5 0 128526 = 130311 := by decide +kernel
private theorem w15ProjectionD11Device43_rank : triRankFastB 54 74 21 21 8 = 130311 := by
  apply triRankFastB_of_chunk
  rw [show 74 + 1 = 70 + 5 by decide, triRankChunk_add, Nat.zero_add, w15ProjectionD11Device43_rank_0]
  exact w15ProjectionD11Device43_rank_1
private def cML_w15ProjectionD11Device43_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_w15ProjectionD11Device43_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121]
private theorem cMF_w15ProjectionD11Device43_right : cFastB 21 21 8 95 21 21 = 126 := by decide +kernel
private theorem root_w15ProjectionD11Device43_right : Nat.sqrt 126 = 11 := by decide +kernel
private theorem cm_w15ProjectionD11Device43_right : buildCMid 21 21 8 95 (nmin (74 + 1) 21) 0 = cML_w15ProjectionD11Device43_right := by decide +kernel
private theorem rl_w15ProjectionD11Device43_right : buildRInf 9 126 200 1 = rIL_w15ProjectionD11Device43_right := by decide +kernel
private theorem w15ProjectionD11Device43_right_0 : pluckerChunk 74 21 21 8 95 9 11 cML_w15ProjectionD11Device43_right rIL_w15ProjectionD11Device43_right 126 26 90 0 0 = (84331, 1059939) := by decide +kernel
private theorem w15ProjectionD11Device43_right_1 : pluckerChunk 74 21 21 8 95 9 11 cML_w15ProjectionD11Device43_right rIL_w15ProjectionD11Device43_right 126 26 64 84331 1059939 = (197977, 4284316) := by decide +kernel
private theorem w15ProjectionD11Device43_right_2 : pluckerChunk 74 21 21 8 95 9 11 cML_w15ProjectionD11Device43_right rIL_w15ProjectionD11Device43_right 126 26 38 197977 4284316 = (228227, 5823822) := by decide +kernel
private theorem w15ProjectionD11Device43_right_3 : pluckerChunk 74 21 21 8 95 9 11 cML_w15ProjectionD11Device43_right rIL_w15ProjectionD11Device43_right 126 26 12 228227 5823822 = (228227, 5823822) := by decide +kernel
private theorem w15ProjectionD11Device43_right_4 : pluckerChunk 74 21 21 8 95 9 11 cML_w15ProjectionD11Device43_right rIL_w15ProjectionD11Device43_right 126 12 0 228227 5823822 = (228227, 5823822) := by decide +kernel
private theorem w15ProjectionD11Device43_right : pluckerUGFast 74 21 21 8 95 9 = (228227, 5823822) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device43_right root_w15ProjectionD11Device43_right cm_w15ProjectionD11Device43_right rl_w15ProjectionD11Device43_right
  rw [show 21 + 95 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device43_right_0]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device43_right_1]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device43_right_2]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device43_right_3]
  exact w15ProjectionD11Device43_right_4
private def cML_w15ProjectionD11Device43_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_w15ProjectionD11Device43_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121]
private theorem cMF_w15ProjectionD11Device43_left : cFastB 21 21 8 95 21 21 = 126 := by decide +kernel
private theorem root_w15ProjectionD11Device43_left : Nat.sqrt 126 = 11 := by decide +kernel
private theorem cm_w15ProjectionD11Device43_left : buildCMid 21 21 8 95 (nmin (74 + 1) 21) 0 = cML_w15ProjectionD11Device43_left := by decide +kernel
private theorem rl_w15ProjectionD11Device43_left : buildRInf 0 126 200 1 = rIL_w15ProjectionD11Device43_left := by decide +kernel
private theorem w15ProjectionD11Device43_left_0 : pluckerChunk 74 21 21 8 95 0 11 cML_w15ProjectionD11Device43_left rIL_w15ProjectionD11Device43_left 126 26 90 0 0 = (99223, 309542) := by decide +kernel
private theorem w15ProjectionD11Device43_left_1 : pluckerChunk 74 21 21 8 95 0 11 cML_w15ProjectionD11Device43_left rIL_w15ProjectionD11Device43_left 126 26 64 99223 309542 = (258133, 2692183) := by decide +kernel
private theorem w15ProjectionD11Device43_left_2 : pluckerChunk 74 21 21 8 95 0 11 cML_w15ProjectionD11Device43_left rIL_w15ProjectionD11Device43_left 126 26 38 258133 2692183 = (333466, 5626685) := by decide +kernel
private theorem w15ProjectionD11Device43_left_3 : pluckerChunk 74 21 21 8 95 0 11 cML_w15ProjectionD11Device43_left rIL_w15ProjectionD11Device43_left 126 26 12 333466 5626685 = (341491, 6099219) := by decide +kernel
private theorem w15ProjectionD11Device43_left_4 : pluckerChunk 74 21 21 8 95 0 11 cML_w15ProjectionD11Device43_left rIL_w15ProjectionD11Device43_left 126 12 0 341491 6099219 = (341491, 6099219) := by decide +kernel
private theorem w15ProjectionD11Device43_left : pluckerUGFast 74 21 21 8 95 0 = (341491, 6099219) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device43_left root_w15ProjectionD11Device43_left cm_w15ProjectionD11Device43_left rl_w15ProjectionD11Device43_left
  rw [show 21 + 95 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device43_left_0]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device43_left_1]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device43_left_2]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device43_left_3]
  exact w15ProjectionD11Device43_left_4
theorem w15ProjectionD11Device43_ok : proved 2341 2600 w15ProjectionD11Device43 := by
  change skewCheck 2341 2600 229 0 ⟨54,74,21,21,8,9,264⟩ = true
  exact skewCheck_of_vals w15ProjectionD11Device43_count w15ProjectionD11Device43_rank w15ProjectionD11Device43_left w15ProjectionD11Device43_right (by decide +kernel)

def w15ProjectionD11Device44 : Device := ⟨⟨46,63,18,18,7,6,644⟩, 229, 0⟩
private theorem w15ProjectionD11Device44_count : triStatsFast 63 18 18 7 = (5280, 189256, 59732) := by decide +kernel
private theorem w15ProjectionD11Device44_rank_0 : triRankChunk 46 18 18 7 64 0 0 = 72280 := by decide +kernel
private theorem w15ProjectionD11Device44_rank : triRankFastB 46 63 18 18 7 = 72280 := by
  apply triRankFastB_of_chunk
  exact w15ProjectionD11Device44_rank_0
private def cML_w15ProjectionD11Device44_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 75, 81, 86, 90, 93, 95]
private def rIL_w15ProjectionD11Device44_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93]
private theorem cMF_w15ProjectionD11Device44_right : cFastB 18 18 7 81 18 18 = 96 := by decide +kernel
private theorem root_w15ProjectionD11Device44_right : Nat.sqrt 96 = 9 := by decide +kernel
private theorem cm_w15ProjectionD11Device44_right : buildCMid 18 18 7 81 (nmin (63 + 1) 18) 0 = cML_w15ProjectionD11Device44_right := by decide +kernel
private theorem rl_w15ProjectionD11Device44_right : buildRInf 6 96 200 1 = rIL_w15ProjectionD11Device44_right := by decide +kernel
private theorem w15ProjectionD11Device44_right_0 : pluckerChunk 63 18 18 7 81 6 9 cML_w15ProjectionD11Device44_right rIL_w15ProjectionD11Device44_right 96 26 73 0 0 = (63109, 651136) := by decide +kernel
private theorem w15ProjectionD11Device44_right_1 : pluckerChunk 63 18 18 7 81 6 9 cML_w15ProjectionD11Device44_right rIL_w15ProjectionD11Device44_right 96 26 47 63109 651136 = (127433, 2401274) := by decide +kernel
private theorem w15ProjectionD11Device44_right_2 : pluckerChunk 63 18 18 7 81 6 9 cML_w15ProjectionD11Device44_right rIL_w15ProjectionD11Device44_right 96 26 21 127433 2401274 = (135664, 2792294) := by decide +kernel
private theorem w15ProjectionD11Device44_right_3 : pluckerChunk 63 18 18 7 81 6 9 cML_w15ProjectionD11Device44_right rIL_w15ProjectionD11Device44_right 96 21 0 135664 2792294 = (135664, 2792294) := by decide +kernel
private theorem w15ProjectionD11Device44_right : pluckerUGFast 63 18 18 7 81 6 = (135664, 2792294) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device44_right root_w15ProjectionD11Device44_right cm_w15ProjectionD11Device44_right rl_w15ProjectionD11Device44_right
  rw [show 18 + 81 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device44_right_0]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device44_right_1]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device44_right_2]
  exact w15ProjectionD11Device44_right_3
private def cML_w15ProjectionD11Device44_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 75, 81, 86, 90, 93, 95]
private def rIL_w15ProjectionD11Device44_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90]
private theorem cMF_w15ProjectionD11Device44_left : cFastB 18 18 7 81 18 18 = 96 := by decide +kernel
private theorem root_w15ProjectionD11Device44_left : Nat.sqrt 96 = 9 := by decide +kernel
private theorem cm_w15ProjectionD11Device44_left : buildCMid 18 18 7 81 (nmin (63 + 1) 18) 0 = cML_w15ProjectionD11Device44_left := by decide +kernel
private theorem rl_w15ProjectionD11Device44_left : buildRInf 0 96 200 1 = rIL_w15ProjectionD11Device44_left := by decide +kernel
private theorem w15ProjectionD11Device44_left_0 : pluckerChunk 63 18 18 7 81 0 9 cML_w15ProjectionD11Device44_left rIL_w15ProjectionD11Device44_left 96 26 73 0 0 = (72686, 253975) := by decide +kernel
private theorem w15ProjectionD11Device44_left_1 : pluckerChunk 63 18 18 7 81 0 9 cML_w15ProjectionD11Device44_left rIL_w15ProjectionD11Device44_left 96 26 47 72686 253975 = (162487, 1823533) := by decide +kernel
private theorem w15ProjectionD11Device44_left_2 : pluckerChunk 63 18 18 7 81 0 9 cML_w15ProjectionD11Device44_left rIL_w15ProjectionD11Device44_left 96 26 21 162487 1823533 = (189025, 2884003) := by decide +kernel
private theorem w15ProjectionD11Device44_left_3 : pluckerChunk 63 18 18 7 81 0 9 cML_w15ProjectionD11Device44_left rIL_w15ProjectionD11Device44_left 96 21 0 189025 2884003 = (189097, 2888295) := by decide +kernel
private theorem w15ProjectionD11Device44_left : pluckerUGFast 63 18 18 7 81 0 = (189097, 2888295) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device44_left root_w15ProjectionD11Device44_left cm_w15ProjectionD11Device44_left rl_w15ProjectionD11Device44_left
  rw [show 18 + 81 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device44_left_0]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device44_left_1]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device44_left_2]
  exact w15ProjectionD11Device44_left_3
theorem w15ProjectionD11Device44_ok : proved 2341 2600 w15ProjectionD11Device44 := by
  change skewCheck 2341 2600 229 0 ⟨46,63,18,18,7,6,644⟩ = true
  exact skewCheck_of_vals w15ProjectionD11Device44_count w15ProjectionD11Device44_rank w15ProjectionD11Device44_left w15ProjectionD11Device44_right (by decide +kernel)

def w15ProjectionD11Device45 : Device := ⟨⟨79,108,32,32,13,22,137⟩, 319, 0⟩
private theorem w15ProjectionD11Device45_count : triStatsFast 108 32 32 13 = (26040, 1607550, 529725) := by decide +kernel
private theorem w15ProjectionD11Device45_rank_0 : triRankChunk 79 32 32 13 70 39 0 = 263231 := by decide +kernel
private theorem w15ProjectionD11Device45_rank_1 : triRankChunk 79 32 32 13 39 0 263231 = 605041 := by decide +kernel
private theorem w15ProjectionD11Device45_rank : triRankFastB 79 108 32 32 13 = 605041 := by
  apply triRankFastB_of_chunk
  rw [show 108 + 1 = 70 + 39 by decide, triRankChunk_add, Nat.zero_add, w15ProjectionD11Device45_rank_0]
  exact w15ProjectionD11Device45_rank_1
private def cML_w15ProjectionD11Device45_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 202, 214, 225, 235, 244, 252, 259, 265, 270, 274, 277, 279]
private def rIL_w15ProjectionD11Device45_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271]
private theorem cMF_w15ProjectionD11Device45_right : cFastB 32 32 13 140 32 32 = 280 := by decide +kernel
private theorem root_w15ProjectionD11Device45_right : Nat.sqrt 280 = 16 := by decide +kernel
private theorem cm_w15ProjectionD11Device45_right : buildCMid 32 32 13 140 (nmin (108 + 1) 32) 0 = cML_w15ProjectionD11Device45_right := by decide +kernel
private theorem rl_w15ProjectionD11Device45_right : buildRInf 22 280 200 1 = rIL_w15ProjectionD11Device45_right := by decide +kernel
private theorem w15ProjectionD11Device45_right_0 : pluckerChunk 108 32 32 13 140 22 16 cML_w15ProjectionD11Device45_right rIL_w15ProjectionD11Device45_right 280 26 146 0 0 = (129451, 3217017) := by decide +kernel
private theorem w15ProjectionD11Device45_right_1 : pluckerChunk 108 32 32 13 140 22 16 cML_w15ProjectionD11Device45_right rIL_w15ProjectionD11Device45_right 280 26 120 129451 3217017 = (543155, 17102574) := by decide +kernel
private theorem w15ProjectionD11Device45_right_2 : pluckerChunk 108 32 32 13 140 22 16 cML_w15ProjectionD11Device45_right rIL_w15ProjectionD11Device45_right 280 26 94 543155 17102574 = (789765, 31377094) := by decide +kernel
private theorem w15ProjectionD11Device45_right_3 : pluckerChunk 108 32 32 13 140 22 16 cML_w15ProjectionD11Device45_right rIL_w15ProjectionD11Device45_right 280 26 68 789765 31377094 = (853656, 36548022) := by decide +kernel
private theorem w15ProjectionD11Device45_right_4 : pluckerChunk 108 32 32 13 140 22 16 cML_w15ProjectionD11Device45_right rIL_w15ProjectionD11Device45_right 280 26 42 853656 36548022 = (853665, 36548981) := by decide +kernel
private theorem w15ProjectionD11Device45_right_5 : pluckerChunk 108 32 32 13 140 22 16 cML_w15ProjectionD11Device45_right rIL_w15ProjectionD11Device45_right 280 26 16 853665 36548981 = (853665, 36548981) := by decide +kernel
private theorem w15ProjectionD11Device45_right_6 : pluckerChunk 108 32 32 13 140 22 16 cML_w15ProjectionD11Device45_right rIL_w15ProjectionD11Device45_right 280 16 0 853665 36548981 = (853665, 36548981) := by decide +kernel
private theorem w15ProjectionD11Device45_right : pluckerUGFast 108 32 32 13 140 22 = (853665, 36548981) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device45_right root_w15ProjectionD11Device45_right cm_w15ProjectionD11Device45_right rl_w15ProjectionD11Device45_right
  rw [show 32 + 140 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device45_right_0]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device45_right_1]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device45_right_2]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device45_right_3]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device45_right_4]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device45_right_5]
  exact w15ProjectionD11Device45_right_6
private def cML_w15ProjectionD11Device45_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 202, 214, 225, 235, 244, 252, 259, 265, 270, 274, 277, 279]
private def rIL_w15ProjectionD11Device45_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272]
private theorem cMF_w15ProjectionD11Device45_left : cFastB 32 32 13 140 32 32 = 280 := by decide +kernel
private theorem root_w15ProjectionD11Device45_left : Nat.sqrt 280 = 16 := by decide +kernel
private theorem cm_w15ProjectionD11Device45_left : buildCMid 32 32 13 140 (nmin (108 + 1) 32) 0 = cML_w15ProjectionD11Device45_left := by decide +kernel
private theorem rl_w15ProjectionD11Device45_left : buildRInf 0 280 200 1 = rIL_w15ProjectionD11Device45_left := by decide +kernel
private theorem w15ProjectionD11Device45_left_0 : pluckerChunk 108 32 32 13 140 0 16 cML_w15ProjectionD11Device45_left rIL_w15ProjectionD11Device45_left 280 26 146 0 0 = (167489, 476125) := by decide +kernel
private theorem w15ProjectionD11Device45_left_1 : pluckerChunk 108 32 32 13 140 0 16 cML_w15ProjectionD11Device45_left rIL_w15ProjectionD11Device45_left 280 26 120 167489 476125 = (761132, 5376731) := by decide +kernel
private theorem w15ProjectionD11Device45_left_2 : pluckerChunk 108 32 32 13 140 0 16 cML_w15ProjectionD11Device45_left rIL_w15ProjectionD11Device45_left 280 26 94 761132 5376731 = (1228869, 18384380) := by decide +kernel
private theorem w15ProjectionD11Device45_left_3 : pluckerChunk 108 32 32 13 140 0 16 cML_w15ProjectionD11Device45_left rIL_w15ProjectionD11Device45_left 280 26 68 1228869 18384380 = (1507901, 33183216) := by decide +kernel
private theorem w15ProjectionD11Device45_left_4 : pluckerChunk 108 32 32 13 140 0 16 cML_w15ProjectionD11Device45_left rIL_w15ProjectionD11Device45_left 280 26 42 1507901 33183216 = (1603439, 40494664) := by decide +kernel
private theorem w15ProjectionD11Device45_left_5 : pluckerChunk 108 32 32 13 140 0 16 cML_w15ProjectionD11Device45_left rIL_w15ProjectionD11Device45_left 280 26 16 1603439 40494664 = (1606389, 40780221) := by decide +kernel
private theorem w15ProjectionD11Device45_left_6 : pluckerChunk 108 32 32 13 140 0 16 cML_w15ProjectionD11Device45_left rIL_w15ProjectionD11Device45_left 280 16 0 1606389 40780221 = (1606389, 40780221) := by decide +kernel
private theorem w15ProjectionD11Device45_left : pluckerUGFast 108 32 32 13 140 0 = (1606389, 40780221) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device45_left root_w15ProjectionD11Device45_left cm_w15ProjectionD11Device45_left rl_w15ProjectionD11Device45_left
  rw [show 32 + 140 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device45_left_0]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device45_left_1]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device45_left_2]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device45_left_3]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device45_left_4]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device45_left_5]
  exact w15ProjectionD11Device45_left_6
theorem w15ProjectionD11Device45_ok : proved 2341 2600 w15ProjectionD11Device45 := by
  change skewCheck 2341 2600 319 0 ⟨79,108,32,32,13,22,137⟩ = true
  exact skewCheck_of_vals w15ProjectionD11Device45_count w15ProjectionD11Device45_rank w15ProjectionD11Device45_left w15ProjectionD11Device45_right (by decide +kernel)

def w15ProjectionD11Device46 : Device := ⟨⟨113,154,49,49,21,44,178⟩, 265, 0⟩
private theorem w15ProjectionD11Device46_count : triStatsFast 154 49 49 21 = (83259, 7395696, 2612610) := by decide +kernel
private theorem w15ProjectionD11Device46_rank_0 : triRankChunk 113 49 49 21 70 85 0 = 427966 := by decide +kernel
private theorem w15ProjectionD11Device46_rank_1 : triRankChunk 113 49 49 21 70 15 427966 = 2664641 := by decide +kernel
private theorem w15ProjectionD11Device46_rank_2 : triRankChunk 113 49 49 21 15 0 2664641 = 2734341 := by decide +kernel
private theorem w15ProjectionD11Device46_rank : triRankFastB 113 154 49 49 21 = 2734341 := by
  apply triRankFastB_of_chunk
  rw [show 154 + 1 = 70 + 85 by decide, triRankChunk_add, Nat.zero_add, w15ProjectionD11Device46_rank_0]
  rw [show 85 = 70 + 15 by decide, triRankChunk_add, Nat.zero_add, w15ProjectionD11Device46_rank_1]
  exact w15ProjectionD11Device46_rank_2
private def cML_w15ProjectionD11Device46_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 428, 448, 467, 485, 502, 518, 533, 547, 560, 572, 583, 593, 602, 610, 617, 623, 628, 632, 635, 637]
private def rIL_w15ProjectionD11Device46_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631]
private theorem cMF_w15ProjectionD11Device46_right : cFastB 49 49 21 203 49 49 = 638 := by decide +kernel
private theorem root_w15ProjectionD11Device46_right : Nat.sqrt 638 = 25 := by decide +kernel
private theorem cm_w15ProjectionD11Device46_right : buildCMid 49 49 21 203 (nmin (154 + 1) 49) 0 = cML_w15ProjectionD11Device46_right := by decide +kernel
private theorem rl_w15ProjectionD11Device46_right : buildRInf 44 638 200 1 = rIL_w15ProjectionD11Device46_right := by decide +kernel
private theorem w15ProjectionD11Device46_right_0 : pluckerChunk 154 49 49 21 203 44 25 cML_w15ProjectionD11Device46_right rIL_w15ProjectionD11Device46_right 638 26 226 0 0 = (170947, 8007523) := by decide +kernel
private theorem w15ProjectionD11Device46_right_1 : pluckerChunk 154 49 49 21 203 44 25 cML_w15ProjectionD11Device46_right rIL_w15ProjectionD11Device46_right 638 26 200 170947 8007523 = (1096642, 54029037) := by decide +kernel
private theorem w15ProjectionD11Device46_right_2 : pluckerChunk 154 49 49 21 203 44 25 cML_w15ProjectionD11Device46_right rIL_w15ProjectionD11Device46_right 638 26 174 1096642 54029037 = (2165555, 124228015) := by decide +kernel
private theorem w15ProjectionD11Device46_right_3 : pluckerChunk 154 49 49 21 203 44 25 cML_w15ProjectionD11Device46_right rIL_w15ProjectionD11Device46_right 638 26 148 2165555 124228015 = (2803153, 182513346) := by decide +kernel
private theorem w15ProjectionD11Device46_right_4 : pluckerChunk 154 49 49 21 203 44 25 cML_w15ProjectionD11Device46_right rIL_w15ProjectionD11Device46_right 638 26 122 2803153 182513346 = (3019463, 207661181) := by decide +kernel
private theorem w15ProjectionD11Device46_right_5 : pluckerChunk 154 49 49 21 203 44 25 cML_w15ProjectionD11Device46_right rIL_w15ProjectionD11Device46_right 638 26 96 3019463 207661181 = (3024598, 208382311) := by decide +kernel
private theorem w15ProjectionD11Device46_right_6 : pluckerChunk 154 49 49 21 203 44 25 cML_w15ProjectionD11Device46_right rIL_w15ProjectionD11Device46_right 638 26 70 3024598 208382311 = (3024598, 208382311) := by decide +kernel
private theorem w15ProjectionD11Device46_right_7 : pluckerChunk 154 49 49 21 203 44 25 cML_w15ProjectionD11Device46_right rIL_w15ProjectionD11Device46_right 638 26 44 3024598 208382311 = (3024598, 208382311) := by decide +kernel
private theorem w15ProjectionD11Device46_right_8 : pluckerChunk 154 49 49 21 203 44 25 cML_w15ProjectionD11Device46_right rIL_w15ProjectionD11Device46_right 638 26 18 3024598 208382311 = (3024598, 208382311) := by decide +kernel
private theorem w15ProjectionD11Device46_right_9 : pluckerChunk 154 49 49 21 203 44 25 cML_w15ProjectionD11Device46_right rIL_w15ProjectionD11Device46_right 638 18 0 3024598 208382311 = (3024598, 208382311) := by decide +kernel
private theorem w15ProjectionD11Device46_right : pluckerUGFast 154 49 49 21 203 44 = (3024598, 208382311) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device46_right root_w15ProjectionD11Device46_right cm_w15ProjectionD11Device46_right rl_w15ProjectionD11Device46_right
  rw [show 49 + 203 = 26 + 226 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device46_right_0]
  rw [show 226 = 26 + 200 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device46_right_1]
  rw [show 200 = 26 + 174 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device46_right_2]
  rw [show 174 = 26 + 148 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device46_right_3]
  rw [show 148 = 26 + 122 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device46_right_4]
  rw [show 122 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device46_right_5]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device46_right_6]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device46_right_7]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device46_right_8]
  exact w15ProjectionD11Device46_right_9
private def cML_w15ProjectionD11Device46_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 428, 448, 467, 485, 502, 518, 533, 547, 560, 572, 583, 593, 602, 610, 617, 623, 628, 632, 635, 637]
private def rIL_w15ProjectionD11Device46_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342, 361, 380, 400, 420, 441, 462, 484, 506, 529, 552, 576, 600, 625]
private theorem cMF_w15ProjectionD11Device46_left : cFastB 49 49 21 203 49 49 = 638 := by decide +kernel
private theorem root_w15ProjectionD11Device46_left : Nat.sqrt 638 = 25 := by decide +kernel
private theorem cm_w15ProjectionD11Device46_left : buildCMid 49 49 21 203 (nmin (154 + 1) 49) 0 = cML_w15ProjectionD11Device46_left := by decide +kernel
private theorem rl_w15ProjectionD11Device46_left : buildRInf 0 638 200 1 = rIL_w15ProjectionD11Device46_left := by decide +kernel
private theorem w15ProjectionD11Device46_left_0 : pluckerChunk 154 49 49 21 203 0 25 cML_w15ProjectionD11Device46_left rIL_w15ProjectionD11Device46_left 638 26 226 0 0 = (247023, 699915) := by decide +kernel
private theorem w15ProjectionD11Device46_left_1 : pluckerChunk 154 49 49 21 203 0 25 cML_w15ProjectionD11Device46_left rIL_w15ProjectionD11Device46_left 638 26 200 247023 699915 = (1653480, 8439078) := by decide +kernel
private theorem w15ProjectionD11Device46_left_2 : pluckerChunk 154 49 49 21 203 0 25 cML_w15ProjectionD11Device46_left rIL_w15ProjectionD11Device46_left 638 26 174 1653480 8439078 = (3583297, 35666715) := by decide +kernel
private theorem w15ProjectionD11Device46_left_3 : pluckerChunk 154 49 49 21 203 0 25 cML_w15ProjectionD11Device46_left rIL_w15ProjectionD11Device46_left 638 26 148 3583297 35666715 = (5166603, 90081081) := by decide +kernel
private theorem w15ProjectionD11Device46_left_4 : pluckerChunk 154 49 49 21 203 0 25 cML_w15ProjectionD11Device46_left rIL_w15ProjectionD11Device46_left 638 26 122 5166603 90081081 = (6322615, 159182490) := by decide +kernel
private theorem w15ProjectionD11Device46_left_5 : pluckerChunk 154 49 49 21 203 0 25 cML_w15ProjectionD11Device46_left rIL_w15ProjectionD11Device46_left 638 26 96 6322615 159182490 = (7047340, 220900051) := by decide +kernel
private theorem w15ProjectionD11Device46_left_6 : pluckerChunk 154 49 49 21 203 0 25 cML_w15ProjectionD11Device46_left rIL_w15ProjectionD11Device46_left 638 26 70 7047340 220900051 = (7355440, 254616998) := by decide +kernel
private theorem w15ProjectionD11Device46_left_7 : pluckerChunk 154 49 49 21 203 0 25 cML_w15ProjectionD11Device46_left rIL_w15ProjectionD11Device46_left 638 26 44 7355440 254616998 = (7392928, 259537204) := by decide +kernel
private theorem w15ProjectionD11Device46_left_8 : pluckerChunk 154 49 49 21 203 0 25 cML_w15ProjectionD11Device46_left rIL_w15ProjectionD11Device46_left 638 26 18 7392928 259537204 = (7392928, 259537204) := by decide +kernel
private theorem w15ProjectionD11Device46_left_9 : pluckerChunk 154 49 49 21 203 0 25 cML_w15ProjectionD11Device46_left rIL_w15ProjectionD11Device46_left 638 18 0 7392928 259537204 = (7392928, 259537204) := by decide +kernel
private theorem w15ProjectionD11Device46_left : pluckerUGFast 154 49 49 21 203 0 = (7392928, 259537204) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device46_left root_w15ProjectionD11Device46_left cm_w15ProjectionD11Device46_left rl_w15ProjectionD11Device46_left
  rw [show 49 + 203 = 26 + 226 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device46_left_0]
  rw [show 226 = 26 + 200 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device46_left_1]
  rw [show 200 = 26 + 174 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device46_left_2]
  rw [show 174 = 26 + 148 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device46_left_3]
  rw [show 148 = 26 + 122 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device46_left_4]
  rw [show 122 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device46_left_5]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device46_left_6]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device46_left_7]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device46_left_8]
  exact w15ProjectionD11Device46_left_9
theorem w15ProjectionD11Device46_ok : proved 2341 2600 w15ProjectionD11Device46 := by
  change skewCheck 2341 2600 265 0 ⟨113,154,49,49,21,44,178⟩ = true
  exact skewCheck_of_vals w15ProjectionD11Device46_count w15ProjectionD11Device46_rank w15ProjectionD11Device46_left w15ProjectionD11Device46_right (by decide +kernel)

def w15ProjectionD11Device47 : Device := ⟨⟨75,102,32,32,13,12,76⟩, 319, 0⟩
private theorem w15ProjectionD11Device47_count : triStatsFast 102 32 32 13 = (24360, 1430310, 494655) := by decide +kernel
private theorem w15ProjectionD11Device47_rank_0 : triRankChunk 75 32 32 13 70 33 0 = 286454 := by decide +kernel
private theorem w15ProjectionD11Device47_rank_1 : triRankChunk 75 32 32 13 33 0 286454 = 536144 := by decide +kernel
private theorem w15ProjectionD11Device47_rank : triRankFastB 75 102 32 32 13 = 536144 := by
  apply triRankFastB_of_chunk
  rw [show 102 + 1 = 70 + 33 by decide, triRankChunk_add, Nat.zero_add, w15ProjectionD11Device47_rank_0]
  exact w15ProjectionD11Device47_rank_1
private def cML_w15ProjectionD11Device47_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 202, 214, 225, 235, 244, 252, 259, 265, 270, 274, 277, 279]
private def rIL_w15ProjectionD11Device47_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272]
private theorem cMF_w15ProjectionD11Device47_right : cFastB 32 32 13 134 32 32 = 280 := by decide +kernel
private theorem root_w15ProjectionD11Device47_right : Nat.sqrt 280 = 16 := by decide +kernel
private theorem cm_w15ProjectionD11Device47_right : buildCMid 32 32 13 134 (nmin (102 + 1) 32) 0 = cML_w15ProjectionD11Device47_right := by decide +kernel
private theorem rl_w15ProjectionD11Device47_right : buildRInf 12 280 200 1 = rIL_w15ProjectionD11Device47_right := by decide +kernel
private theorem w15ProjectionD11Device47_right_0 : pluckerChunk 102 32 32 13 134 12 16 cML_w15ProjectionD11Device47_right rIL_w15ProjectionD11Device47_right 280 26 140 0 0 = (136367, 2024959) := by decide +kernel
private theorem w15ProjectionD11Device47_right_1 : pluckerChunk 102 32 32 13 134 12 16 cML_w15ProjectionD11Device47_right rIL_w15ProjectionD11Device47_right 280 26 114 136367 2024959 = (579147, 12404418) := by decide +kernel
private theorem w15ProjectionD11Device47_right_2 : pluckerChunk 102 32 32 13 134 12 16 cML_w15ProjectionD11Device47_right rIL_w15ProjectionD11Device47_right 280 26 88 579147 12404418 = (856541, 25653290) := by decide +kernel
private theorem w15ProjectionD11Device47_right_3 : pluckerChunk 102 32 32 13 134 12 16 cML_w15ProjectionD11Device47_right rIL_w15ProjectionD11Device47_right 280 26 62 856541 25653290 = (947056, 32133043) := by decide +kernel
private theorem w15ProjectionD11Device47_right_4 : pluckerChunk 102 32 32 13 134 12 16 cML_w15ProjectionD11Device47_right rIL_w15ProjectionD11Device47_right 280 26 36 947056 32133043 = (947983, 32220085) := by decide +kernel
private theorem w15ProjectionD11Device47_right_5 : pluckerChunk 102 32 32 13 134 12 16 cML_w15ProjectionD11Device47_right rIL_w15ProjectionD11Device47_right 280 26 10 947983 32220085 = (947983, 32220085) := by decide +kernel
private theorem w15ProjectionD11Device47_right_6 : pluckerChunk 102 32 32 13 134 12 16 cML_w15ProjectionD11Device47_right rIL_w15ProjectionD11Device47_right 280 10 0 947983 32220085 = (947983, 32220085) := by decide +kernel
private theorem w15ProjectionD11Device47_right : pluckerUGFast 102 32 32 13 134 12 = (947983, 32220085) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device47_right root_w15ProjectionD11Device47_right cm_w15ProjectionD11Device47_right rl_w15ProjectionD11Device47_right
  rw [show 32 + 134 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device47_right_0]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device47_right_1]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device47_right_2]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device47_right_3]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device47_right_4]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device47_right_5]
  exact w15ProjectionD11Device47_right_6
private def cML_w15ProjectionD11Device47_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 202, 214, 225, 235, 244, 252, 259, 265, 270, 274, 277, 279]
private def rIL_w15ProjectionD11Device47_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272]
private theorem cMF_w15ProjectionD11Device47_left : cFastB 32 32 13 134 32 32 = 280 := by decide +kernel
private theorem root_w15ProjectionD11Device47_left : Nat.sqrt 280 = 16 := by decide +kernel
private theorem cm_w15ProjectionD11Device47_left : buildCMid 32 32 13 134 (nmin (102 + 1) 32) 0 = cML_w15ProjectionD11Device47_left := by decide +kernel
private theorem rl_w15ProjectionD11Device47_left : buildRInf 0 280 200 1 = rIL_w15ProjectionD11Device47_left := by decide +kernel
private theorem w15ProjectionD11Device47_left_0 : pluckerChunk 102 32 32 13 134 0 16 cML_w15ProjectionD11Device47_left rIL_w15ProjectionD11Device47_left 280 26 140 0 0 = (157115, 446935) := by decide +kernel
private theorem w15ProjectionD11Device47_left_1 : pluckerChunk 102 32 32 13 134 0 16 cML_w15ProjectionD11Device47_left rIL_w15ProjectionD11Device47_left 280 26 114 157115 446935 = (708842, 4997393) := by decide +kernel
private theorem w15ProjectionD11Device47_left_2 : pluckerChunk 102 32 32 13 134 0 16 cML_w15ProjectionD11Device47_left rIL_w15ProjectionD11Device47_left 280 26 88 708842 4997393 = (1132899, 16749224) := by decide +kernel
private theorem w15ProjectionD11Device47_left_3 : pluckerChunk 102 32 32 13 134 0 16 cML_w15ProjectionD11Device47_left rIL_w15ProjectionD11Device47_left 280 26 62 1132899 16749224 = (1368252, 29160080) := by decide +kernel
private theorem w15ProjectionD11Device47_left_4 : pluckerChunk 102 32 32 13 134 0 16 cML_w15ProjectionD11Device47_left rIL_w15ProjectionD11Device47_left 280 26 36 1368252 29160080 = (1428988, 33732699) := by decide +kernel
private theorem w15ProjectionD11Device47_left_5 : pluckerChunk 102 32 32 13 134 0 16 cML_w15ProjectionD11Device47_left rIL_w15ProjectionD11Device47_left 280 26 10 1428988 33732699 = (1429227, 33755821) := by decide +kernel
private theorem w15ProjectionD11Device47_left_6 : pluckerChunk 102 32 32 13 134 0 16 cML_w15ProjectionD11Device47_left rIL_w15ProjectionD11Device47_left 280 10 0 1429227 33755821 = (1429227, 33755821) := by decide +kernel
private theorem w15ProjectionD11Device47_left : pluckerUGFast 102 32 32 13 134 0 = (1429227, 33755821) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device47_left root_w15ProjectionD11Device47_left cm_w15ProjectionD11Device47_left rl_w15ProjectionD11Device47_left
  rw [show 32 + 134 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device47_left_0]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device47_left_1]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device47_left_2]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device47_left_3]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device47_left_4]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device47_left_5]
  exact w15ProjectionD11Device47_left_6
theorem w15ProjectionD11Device47_ok : proved 2341 2600 w15ProjectionD11Device47 := by
  change skewCheck 2341 2600 319 0 ⟨75,102,32,32,13,12,76⟩ = true
  exact skewCheck_of_vals w15ProjectionD11Device47_count w15ProjectionD11Device47_rank w15ProjectionD11Device47_left w15ProjectionD11Device47_right (by decide +kernel)

def w15ProjectionD11Device48 : Device := ⟨⟨52,71,21,21,8,4,77⟩, 319, 0⟩
private theorem w15ProjectionD11Device48_count : triStatsFast 71 21 21 8 = (7749, 314328, 102093) := by decide +kernel
private theorem w15ProjectionD11Device48_rank_0 : triRankChunk 52 21 21 8 70 2 0 = 119269 := by decide +kernel
private theorem w15ProjectionD11Device48_rank_1 : triRankChunk 52 21 21 8 2 0 119269 = 119474 := by decide +kernel
private theorem w15ProjectionD11Device48_rank : triRankFastB 52 71 21 21 8 = 119474 := by
  apply triRankFastB_of_chunk
  rw [show 71 + 1 = 70 + 2 by decide, triRankChunk_add, Nat.zero_add, w15ProjectionD11Device48_rank_0]
  exact w15ProjectionD11Device48_rank_1
private def cML_w15ProjectionD11Device48_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_w15ProjectionD11Device48_right : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114]
private theorem cMF_w15ProjectionD11Device48_right : cFastB 21 21 8 92 21 21 = 126 := by decide +kernel
private theorem root_w15ProjectionD11Device48_right : Nat.sqrt 126 = 11 := by decide +kernel
private theorem cm_w15ProjectionD11Device48_right : buildCMid 21 21 8 92 (nmin (71 + 1) 21) 0 = cML_w15ProjectionD11Device48_right := by decide +kernel
private theorem rl_w15ProjectionD11Device48_right : buildRInf 4 126 200 1 = rIL_w15ProjectionD11Device48_right := by decide +kernel
private theorem w15ProjectionD11Device48_right_0 : pluckerChunk 71 21 21 8 92 4 11 cML_w15ProjectionD11Device48_right rIL_w15ProjectionD11Device48_right 126 26 87 0 0 = (87738, 650401) := by decide +kernel
private theorem w15ProjectionD11Device48_right_1 : pluckerChunk 71 21 21 8 92 4 11 cML_w15ProjectionD11Device48_right rIL_w15ProjectionD11Device48_right 126 26 61 87738 650401 = (211666, 3412402) := by decide +kernel
private theorem w15ProjectionD11Device48_right_2 : pluckerChunk 71 21 21 8 92 4 11 cML_w15ProjectionD11Device48_right rIL_w15ProjectionD11Device48_right 126 26 35 211666 3412402 = (251329, 5216691) := by decide +kernel
private theorem w15ProjectionD11Device48_right_3 : pluckerChunk 71 21 21 8 92 4 11 cML_w15ProjectionD11Device48_right rIL_w15ProjectionD11Device48_right 126 26 9 251329 5216691 = (251565, 5232228) := by decide +kernel
private theorem w15ProjectionD11Device48_right_4 : pluckerChunk 71 21 21 8 92 4 11 cML_w15ProjectionD11Device48_right rIL_w15ProjectionD11Device48_right 126 9 0 251565 5232228 = (251565, 5232228) := by decide +kernel
private theorem w15ProjectionD11Device48_right : pluckerUGFast 71 21 21 8 92 4 = (251565, 5232228) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device48_right root_w15ProjectionD11Device48_right cm_w15ProjectionD11Device48_right rl_w15ProjectionD11Device48_right
  rw [show 21 + 92 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device48_right_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device48_right_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device48_right_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device48_right_3]
  exact w15ProjectionD11Device48_right_4
private def cML_w15ProjectionD11Device48_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_w15ProjectionD11Device48_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121]
private theorem cMF_w15ProjectionD11Device48_left : cFastB 21 21 8 92 21 21 = 126 := by decide +kernel
private theorem root_w15ProjectionD11Device48_left : Nat.sqrt 126 = 11 := by decide +kernel
private theorem cm_w15ProjectionD11Device48_left : buildCMid 21 21 8 92 (nmin (71 + 1) 21) 0 = cML_w15ProjectionD11Device48_left := by decide +kernel
private theorem rl_w15ProjectionD11Device48_left : buildRInf 0 126 200 1 = rIL_w15ProjectionD11Device48_left := by decide +kernel
private theorem w15ProjectionD11Device48_left_0 : pluckerChunk 71 21 21 8 92 0 11 cML_w15ProjectionD11Device48_left rIL_w15ProjectionD11Device48_left 126 26 87 0 0 = (94516, 294947) := by decide +kernel
private theorem w15ProjectionD11Device48_left_1 : pluckerChunk 71 21 21 8 92 0 11 cML_w15ProjectionD11Device48_left rIL_w15ProjectionD11Device48_left 126 26 61 94516 294947 = (243598, 2520412) := by decide +kernel
private theorem w15ProjectionD11Device48_left_2 : pluckerChunk 71 21 21 8 92 0 11 cML_w15ProjectionD11Device48_left rIL_w15ProjectionD11Device48_left 126 26 35 243598 2520412 = (309172, 5050697) := by decide +kernel
private theorem w15ProjectionD11Device48_left_3 : pluckerChunk 71 21 21 8 92 0 11 cML_w15ProjectionD11Device48_left rIL_w15ProjectionD11Device48_left 126 26 9 309172 5050697 = (313918, 5326452) := by decide +kernel
private theorem w15ProjectionD11Device48_left_4 : pluckerChunk 71 21 21 8 92 0 11 cML_w15ProjectionD11Device48_left rIL_w15ProjectionD11Device48_left 126 9 0 313918 5326452 = (313918, 5326452) := by decide +kernel
private theorem w15ProjectionD11Device48_left : pluckerUGFast 71 21 21 8 92 0 = (313918, 5326452) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device48_left root_w15ProjectionD11Device48_left cm_w15ProjectionD11Device48_left rl_w15ProjectionD11Device48_left
  rw [show 21 + 92 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device48_left_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device48_left_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device48_left_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device48_left_3]
  exact w15ProjectionD11Device48_left_4
theorem w15ProjectionD11Device48_ok : proved 2341 2600 w15ProjectionD11Device48 := by
  change skewCheck 2341 2600 319 0 ⟨52,71,21,21,8,4,77⟩ = true
  exact skewCheck_of_vals w15ProjectionD11Device48_count w15ProjectionD11Device48_rank w15ProjectionD11Device48_left w15ProjectionD11Device48_right (by decide +kernel)


end Koala7039.Projection

end BundlePiece7

section BundlePiece8

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

def w15ProjectionD11Device49 : Device := ⟨⟨40,55,16,16,6,1,93⟩, 319, 0⟩
private theorem w15ProjectionD11Device49_count : triStatsFast 55 16 16 6 = (3696, 115885, 36890) := by decide +kernel
private theorem w15ProjectionD11Device49_rank_0 : triRankChunk 40 16 16 6 56 0 0 = 43771 := by decide +kernel
private theorem w15ProjectionD11Device49_rank : triRankFastB 40 55 16 16 6 = 43771 := by
  apply triRankFastB_of_chunk
  exact w15ProjectionD11Device49_rank_0
private def cML_w15ProjectionD11Device49_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 62, 67, 71, 74, 76]
private def rIL_w15ProjectionD11Device49_right : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69]
private theorem cMF_w15ProjectionD11Device49_right : cFastB 16 16 6 71 16 16 = 77 := by decide +kernel
private theorem root_w15ProjectionD11Device49_right : Nat.sqrt 77 = 8 := by decide +kernel
private theorem cm_w15ProjectionD11Device49_right : buildCMid 16 16 6 71 (nmin (55 + 1) 16) 0 = cML_w15ProjectionD11Device49_right := by decide +kernel
private theorem rl_w15ProjectionD11Device49_right : buildRInf 1 77 200 1 = rIL_w15ProjectionD11Device49_right := by decide +kernel
private theorem w15ProjectionD11Device49_right_0 : pluckerChunk 55 16 16 6 71 1 8 cML_w15ProjectionD11Device49_right rIL_w15ProjectionD11Device49_right 77 26 61 0 0 = (52695, 275403) := by decide +kernel
private theorem w15ProjectionD11Device49_right_1 : pluckerChunk 55 16 16 6 71 1 8 cML_w15ProjectionD11Device49_right rIL_w15ProjectionD11Device49_right 77 26 35 52695 275403 = (101375, 1315043) := by decide +kernel
private theorem w15ProjectionD11Device49_right_2 : pluckerChunk 55 16 16 6 71 1 8 cML_w15ProjectionD11Device49_right rIL_w15ProjectionD11Device49_right 77 26 9 101375 1315043 = (106863, 1540959) := by decide +kernel
private theorem w15ProjectionD11Device49_right_3 : pluckerChunk 55 16 16 6 71 1 8 cML_w15ProjectionD11Device49_right rIL_w15ProjectionD11Device49_right 77 9 0 106863 1540959 = (106863, 1540959) := by decide +kernel
private theorem w15ProjectionD11Device49_right : pluckerUGFast 55 16 16 6 71 1 = (106863, 1540959) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device49_right root_w15ProjectionD11Device49_right cm_w15ProjectionD11Device49_right rl_w15ProjectionD11Device49_right
  rw [show 16 + 71 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device49_right_0]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device49_right_1]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device49_right_2]
  exact w15ProjectionD11Device49_right_3
private def cML_w15ProjectionD11Device49_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 62, 67, 71, 74, 76]
private def rIL_w15ProjectionD11Device49_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72]
private theorem cMF_w15ProjectionD11Device49_left : cFastB 16 16 6 71 16 16 = 77 := by decide +kernel
private theorem root_w15ProjectionD11Device49_left : Nat.sqrt 77 = 8 := by decide +kernel
private theorem cm_w15ProjectionD11Device49_left : buildCMid 16 16 6 71 (nmin (55 + 1) 16) 0 = cML_w15ProjectionD11Device49_left := by decide +kernel
private theorem rl_w15ProjectionD11Device49_left : buildRInf 0 77 200 1 = rIL_w15ProjectionD11Device49_left := by decide +kernel
private theorem w15ProjectionD11Device49_left_0 : pluckerChunk 55 16 16 6 71 0 8 cML_w15ProjectionD11Device49_left rIL_w15ProjectionD11Device49_left 77 26 61 0 0 = (54362, 212155) := by decide +kernel
private theorem w15ProjectionD11Device49_left_1 : pluckerChunk 55 16 16 6 71 0 8 cML_w15ProjectionD11Device49_left rIL_w15ProjectionD11Device49_left 77 26 35 54362 212155 = (107837, 1235982) := by decide +kernel
private theorem w15ProjectionD11Device49_left_2 : pluckerChunk 55 16 16 6 71 0 8 cML_w15ProjectionD11Device49_left rIL_w15ProjectionD11Device49_left 77 26 9 107837 1235982 = (115747, 1547490) := by decide +kernel
private theorem w15ProjectionD11Device49_left_3 : pluckerChunk 55 16 16 6 71 0 8 cML_w15ProjectionD11Device49_left rIL_w15ProjectionD11Device49_left 77 9 0 115747 1547490 = (115747, 1547490) := by decide +kernel
private theorem w15ProjectionD11Device49_left : pluckerUGFast 55 16 16 6 71 0 = (115747, 1547490) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device49_left root_w15ProjectionD11Device49_left cm_w15ProjectionD11Device49_left rl_w15ProjectionD11Device49_left
  rw [show 16 + 71 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device49_left_0]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device49_left_1]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device49_left_2]
  exact w15ProjectionD11Device49_left_3
theorem w15ProjectionD11Device49_ok : proved 2341 2600 w15ProjectionD11Device49 := by
  change skewCheck 2341 2600 319 0 ⟨40,55,16,16,6,1,93⟩ = true
  exact skewCheck_of_vals w15ProjectionD11Device49_count w15ProjectionD11Device49_rank w15ProjectionD11Device49_left w15ProjectionD11Device49_right (by decide +kernel)

def w15ProjectionD11Device50 : Device := ⟨⟨35,48,14,14,5,0,130⟩, 319, 0⟩
private theorem w15ProjectionD11Device50_count : triStatsFast 48 14 14 5 = (2520, 68965, 21800) := by decide +kernel
private theorem w15ProjectionD11Device50_rank_0 : triRankChunk 35 14 14 5 49 0 0 = 26280 := by decide +kernel
private theorem w15ProjectionD11Device50_rank : triRankFastB 35 48 14 14 5 = 26280 := by
  apply triRankFastB_of_chunk
  exact w15ProjectionD11Device50_rank_0
private def cML_w15ProjectionD11Device50_right : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 50, 54, 57, 59]
private def rIL_w15ProjectionD11Device50_right : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56]
private theorem cMF_w15ProjectionD11Device50_right : cFastB 14 14 5 62 14 14 = 60 := by decide +kernel
private theorem root_w15ProjectionD11Device50_right : Nat.sqrt 60 = 7 := by decide +kernel
private theorem cm_w15ProjectionD11Device50_right : buildCMid 14 14 5 62 (nmin (48 + 1) 14) 0 = cML_w15ProjectionD11Device50_right := by decide +kernel
private theorem rl_w15ProjectionD11Device50_right : buildRInf 0 60 200 1 = rIL_w15ProjectionD11Device50_right := by decide +kernel
private theorem w15ProjectionD11Device50_right_0 : pluckerChunk 48 14 14 5 62 0 7 cML_w15ProjectionD11Device50_right rIL_w15ProjectionD11Device50_right 60 26 50 0 0 = (38938, 173030) := by decide +kernel
private theorem w15ProjectionD11Device50_right_1 : pluckerChunk 48 14 14 5 62 0 7 cML_w15ProjectionD11Device50_right rIL_w15ProjectionD11Device50_right 60 26 24 38938 173030 = (67600, 761086) := by decide +kernel
private theorem w15ProjectionD11Device50_right_2 : pluckerChunk 48 14 14 5 62 0 7 cML_w15ProjectionD11Device50_right rIL_w15ProjectionD11Device50_right 60 24 0 67600 761086 = (68845, 809997) := by decide +kernel
private theorem w15ProjectionD11Device50_right : pluckerUGFast 48 14 14 5 62 0 = (68845, 809997) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device50_right root_w15ProjectionD11Device50_right cm_w15ProjectionD11Device50_right rl_w15ProjectionD11Device50_right
  rw [show 14 + 62 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device50_right_0]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device50_right_1]
  exact w15ProjectionD11Device50_right_2
private def cML_w15ProjectionD11Device50_left : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 50, 54, 57, 59]
private def rIL_w15ProjectionD11Device50_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56]
private theorem cMF_w15ProjectionD11Device50_left : cFastB 14 14 5 62 14 14 = 60 := by decide +kernel
private theorem root_w15ProjectionD11Device50_left : Nat.sqrt 60 = 7 := by decide +kernel
private theorem cm_w15ProjectionD11Device50_left : buildCMid 14 14 5 62 (nmin (48 + 1) 14) 0 = cML_w15ProjectionD11Device50_left := by decide +kernel
private theorem rl_w15ProjectionD11Device50_left : buildRInf 0 60 200 1 = rIL_w15ProjectionD11Device50_left := by decide +kernel
private theorem w15ProjectionD11Device50_left_0 : pluckerChunk 48 14 14 5 62 0 7 cML_w15ProjectionD11Device50_left rIL_w15ProjectionD11Device50_left 60 26 50 0 0 = (38938, 173030) := by decide +kernel
private theorem w15ProjectionD11Device50_left_1 : pluckerChunk 48 14 14 5 62 0 7 cML_w15ProjectionD11Device50_left rIL_w15ProjectionD11Device50_left 60 26 24 38938 173030 = (67600, 761086) := by decide +kernel
private theorem w15ProjectionD11Device50_left_2 : pluckerChunk 48 14 14 5 62 0 7 cML_w15ProjectionD11Device50_left rIL_w15ProjectionD11Device50_left 60 24 0 67600 761086 = (68845, 809997) := by decide +kernel
private theorem w15ProjectionD11Device50_left : pluckerUGFast 48 14 14 5 62 0 = (68845, 809997) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device50_left root_w15ProjectionD11Device50_left cm_w15ProjectionD11Device50_left rl_w15ProjectionD11Device50_left
  rw [show 14 + 62 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device50_left_0]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device50_left_1]
  exact w15ProjectionD11Device50_left_2
theorem w15ProjectionD11Device50_ok : proved 2341 2600 w15ProjectionD11Device50 := by
  change skewCheck 2341 2600 319 0 ⟨35,48,14,14,5,0,130⟩ = true
  exact skewCheck_of_vals w15ProjectionD11Device50_count w15ProjectionD11Device50_rank w15ProjectionD11Device50_left w15ProjectionD11Device50_right (by decide +kernel)

def w15ProjectionD11Device51 : Device := ⟨⟨33,45,13,13,5,0,243⟩, 319, 0⟩
private theorem w15ProjectionD11Device51_count : triStatsFast 45 13 13 5 = (2133, 54666, 17297) := by decide +kernel
private theorem w15ProjectionD11Device51_rank_0 : triRankChunk 33 13 13 5 46 0 0 = 21180 := by decide +kernel
private theorem w15ProjectionD11Device51_rank : triRankFastB 33 45 13 13 5 = 21180 := by
  apply triRankFastB_of_chunk
  exact w15ProjectionD11Device51_rank_0
private def cML_w15ProjectionD11Device51_right : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 44, 48, 51, 53]
private def rIL_w15ProjectionD11Device51_right : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49]
private theorem cMF_w15ProjectionD11Device51_right : cFastB 13 13 5 58 13 13 = 54 := by decide +kernel
private theorem root_w15ProjectionD11Device51_right : Nat.sqrt 54 = 7 := by decide +kernel
private theorem cm_w15ProjectionD11Device51_right : buildCMid 13 13 5 58 (nmin (45 + 1) 13) 0 = cML_w15ProjectionD11Device51_right := by decide +kernel
private theorem rl_w15ProjectionD11Device51_right : buildRInf 0 54 200 1 = rIL_w15ProjectionD11Device51_right := by decide +kernel
private theorem w15ProjectionD11Device51_right_0 : pluckerChunk 45 13 13 5 58 0 7 cML_w15ProjectionD11Device51_right rIL_w15ProjectionD11Device51_right 54 26 45 0 0 = (33396, 156656) := by decide +kernel
private theorem w15ProjectionD11Device51_right_1 : pluckerChunk 45 13 13 5 58 0 7 cML_w15ProjectionD11Device51_right rIL_w15ProjectionD11Device51_right 54 26 19 33396 156656 = (54302, 592623) := by decide +kernel
private theorem w15ProjectionD11Device51_right_2 : pluckerChunk 45 13 13 5 58 0 7 cML_w15ProjectionD11Device51_right rIL_w15ProjectionD11Device51_right 54 19 0 54302 592623 = (54628, 605457) := by decide +kernel
private theorem w15ProjectionD11Device51_right : pluckerUGFast 45 13 13 5 58 0 = (54628, 605457) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device51_right root_w15ProjectionD11Device51_right cm_w15ProjectionD11Device51_right rl_w15ProjectionD11Device51_right
  rw [show 13 + 58 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device51_right_0]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device51_right_1]
  exact w15ProjectionD11Device51_right_2
private def cML_w15ProjectionD11Device51_left : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 44, 48, 51, 53]
private def rIL_w15ProjectionD11Device51_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49]
private theorem cMF_w15ProjectionD11Device51_left : cFastB 13 13 5 58 13 13 = 54 := by decide +kernel
private theorem root_w15ProjectionD11Device51_left : Nat.sqrt 54 = 7 := by decide +kernel
private theorem cm_w15ProjectionD11Device51_left : buildCMid 13 13 5 58 (nmin (45 + 1) 13) 0 = cML_w15ProjectionD11Device51_left := by decide +kernel
private theorem rl_w15ProjectionD11Device51_left : buildRInf 0 54 200 1 = rIL_w15ProjectionD11Device51_left := by decide +kernel
private theorem w15ProjectionD11Device51_left_0 : pluckerChunk 45 13 13 5 58 0 7 cML_w15ProjectionD11Device51_left rIL_w15ProjectionD11Device51_left 54 26 45 0 0 = (33396, 156656) := by decide +kernel
private theorem w15ProjectionD11Device51_left_1 : pluckerChunk 45 13 13 5 58 0 7 cML_w15ProjectionD11Device51_left rIL_w15ProjectionD11Device51_left 54 26 19 33396 156656 = (54302, 592623) := by decide +kernel
private theorem w15ProjectionD11Device51_left_2 : pluckerChunk 45 13 13 5 58 0 7 cML_w15ProjectionD11Device51_left rIL_w15ProjectionD11Device51_left 54 19 0 54302 592623 = (54628, 605457) := by decide +kernel
private theorem w15ProjectionD11Device51_left : pluckerUGFast 45 13 13 5 58 0 = (54628, 605457) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device51_left root_w15ProjectionD11Device51_left cm_w15ProjectionD11Device51_left rl_w15ProjectionD11Device51_left
  rw [show 13 + 58 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device51_left_0]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device51_left_1]
  exact w15ProjectionD11Device51_left_2
theorem w15ProjectionD11Device51_ok : proved 2341 2600 w15ProjectionD11Device51 := by
  change skewCheck 2341 2600 319 0 ⟨33,45,13,13,5,0,243⟩ = true
  exact skewCheck_of_vals w15ProjectionD11Device51_count w15ProjectionD11Device51_rank w15ProjectionD11Device51_left w15ProjectionD11Device51_right (by decide +kernel)

def w15ProjectionD11Device52 : Device := ⟨⟨63,86,25,25,10,17,276⟩, 319, 0⟩
private theorem w15ProjectionD11Device52_count : triStatsFast 86 25 25 10 = (13112, 643016, 207570) := by decide +kernel
private theorem w15ProjectionD11Device52_rank_0 : triRankChunk 63 25 25 10 70 17 0 = 198255 := by decide +kernel
private theorem w15ProjectionD11Device52_rank_1 : triRankChunk 63 25 25 10 17 0 198255 = 244925 := by decide +kernel
private theorem w15ProjectionD11Device52_rank : triRankFastB 63 86 25 25 10 = 244925 := by
  apply triRankFastB_of_chunk
  rw [show 86 + 1 = 70 + 17 by decide, triRankChunk_add, Nat.zero_add, w15ProjectionD11Device52_rank_0]
  exact w15ProjectionD11Device52_rank_1
private def cML_w15ProjectionD11Device52_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 131, 140, 148, 155, 161, 166, 170, 173, 175]
private def rIL_w15ProjectionD11Device52_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169]
private theorem cMF_w15ProjectionD11Device52_right : cFastB 25 25 10 111 25 25 = 176 := by decide +kernel
private theorem root_w15ProjectionD11Device52_right : Nat.sqrt 176 = 13 := by decide +kernel
private theorem cm_w15ProjectionD11Device52_right : buildCMid 25 25 10 111 (nmin (86 + 1) 25) 0 = cML_w15ProjectionD11Device52_right := by decide +kernel
private theorem rl_w15ProjectionD11Device52_right : buildRInf 17 176 200 1 = rIL_w15ProjectionD11Device52_right := by decide +kernel
private theorem w15ProjectionD11Device52_right_0 : pluckerChunk 86 25 25 10 111 17 13 cML_w15ProjectionD11Device52_right rIL_w15ProjectionD11Device52_right 176 26 110 0 0 = (99267, 1975972) := by decide +kernel
private theorem w15ProjectionD11Device52_right_1 : pluckerChunk 86 25 25 10 111 17 13 cML_w15ProjectionD11Device52_right rIL_w15ProjectionD11Device52_right 176 26 84 99267 1975972 = (283247, 8068878) := by decide +kernel
private theorem w15ProjectionD11Device52_right_2 : pluckerChunk 86 25 25 10 111 17 13 cML_w15ProjectionD11Device52_right rIL_w15ProjectionD11Device52_right 176 26 58 283247 8068878 = (348657, 11799208) := by decide +kernel
private theorem w15ProjectionD11Device52_right_3 : pluckerChunk 86 25 25 10 111 17 13 cML_w15ProjectionD11Device52_right rIL_w15ProjectionD11Device52_right 176 26 32 348657 11799208 = (349515, 11866227) := by decide +kernel
private theorem w15ProjectionD11Device52_right_4 : pluckerChunk 86 25 25 10 111 17 13 cML_w15ProjectionD11Device52_right rIL_w15ProjectionD11Device52_right 176 26 6 349515 11866227 = (349515, 11866227) := by decide +kernel
private theorem w15ProjectionD11Device52_right_5 : pluckerChunk 86 25 25 10 111 17 13 cML_w15ProjectionD11Device52_right rIL_w15ProjectionD11Device52_right 176 6 0 349515 11866227 = (349515, 11866227) := by decide +kernel
private theorem w15ProjectionD11Device52_right : pluckerUGFast 86 25 25 10 111 17 = (349515, 11866227) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device52_right root_w15ProjectionD11Device52_right cm_w15ProjectionD11Device52_right rl_w15ProjectionD11Device52_right
  rw [show 25 + 111 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device52_right_0]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device52_right_1]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device52_right_2]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device52_right_3]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device52_right_4]
  exact w15ProjectionD11Device52_right_5
private def cML_w15ProjectionD11Device52_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 131, 140, 148, 155, 161, 166, 170, 173, 175]
private def rIL_w15ProjectionD11Device52_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169]
private theorem cMF_w15ProjectionD11Device52_left : cFastB 25 25 10 111 25 25 = 176 := by decide +kernel
private theorem root_w15ProjectionD11Device52_left : Nat.sqrt 176 = 13 := by decide +kernel
private theorem cm_w15ProjectionD11Device52_left : buildCMid 25 25 10 111 (nmin (86 + 1) 25) 0 = cML_w15ProjectionD11Device52_left := by decide +kernel
private theorem rl_w15ProjectionD11Device52_left : buildRInf 0 176 200 1 = rIL_w15ProjectionD11Device52_left := by decide +kernel
private theorem w15ProjectionD11Device52_left_0 : pluckerChunk 86 25 25 10 111 0 13 cML_w15ProjectionD11Device52_left rIL_w15ProjectionD11Device52_left 176 26 110 0 0 = (128477, 369017) := by decide +kernel
private theorem w15ProjectionD11Device52_left_1 : pluckerChunk 86 25 25 10 111 0 13 cML_w15ProjectionD11Device52_left rIL_w15ProjectionD11Device52_left 176 26 84 128477 369017 = (412804, 3729720) := by decide +kernel
private theorem w15ProjectionD11Device52_left_2 : pluckerChunk 86 25 25 10 111 0 13 cML_w15ProjectionD11Device52_left rIL_w15ProjectionD11Device52_left 176 26 58 412804 3729720 = (585366, 9802462) := by decide +kernel
private theorem w15ProjectionD11Device52_left_3 : pluckerChunk 86 25 25 10 111 0 13 cML_w15ProjectionD11Device52_left rIL_w15ProjectionD11Device52_left 176 26 32 585366 9802462 = (641637, 13088972) := by decide +kernel
private theorem w15ProjectionD11Device52_left_4 : pluckerChunk 86 25 25 10 111 0 13 cML_w15ProjectionD11Device52_left rIL_w15ProjectionD11Device52_left 176 26 6 641637 13088972 = (642515, 13157639) := by decide +kernel
private theorem w15ProjectionD11Device52_left_5 : pluckerChunk 86 25 25 10 111 0 13 cML_w15ProjectionD11Device52_left rIL_w15ProjectionD11Device52_left 176 6 0 642515 13157639 = (642515, 13157639) := by decide +kernel
private theorem w15ProjectionD11Device52_left : pluckerUGFast 86 25 25 10 111 0 = (642515, 13157639) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device52_left root_w15ProjectionD11Device52_left cm_w15ProjectionD11Device52_left rl_w15ProjectionD11Device52_left
  rw [show 25 + 111 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device52_left_0]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device52_left_1]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device52_left_2]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device52_left_3]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device52_left_4]
  exact w15ProjectionD11Device52_left_5
theorem w15ProjectionD11Device52_ok : proved 2341 2600 w15ProjectionD11Device52 := by
  change skewCheck 2341 2600 319 0 ⟨63,86,25,25,10,17,276⟩ = true
  exact skewCheck_of_vals w15ProjectionD11Device52_count w15ProjectionD11Device52_rank w15ProjectionD11Device52_left w15ProjectionD11Device52_right (by decide +kernel)

def w15ProjectionD11Device53 : Device := ⟨⟨42,57,17,17,6,1,82⟩, 319, 0⟩
private theorem w15ProjectionD11Device53_count : triStatsFast 57 17 17 6 = (4158, 135506, 43708) := by decide +kernel
private theorem w15ProjectionD11Device53_rank_0 : triRankChunk 42 17 17 6 58 0 0 = 52359 := by decide +kernel
private theorem w15ProjectionD11Device53_rank : triRankFastB 42 57 17 17 6 = 52359 := by
  apply triRankFastB_of_chunk
  exact w15ProjectionD11Device53_rank_0
private def cML_w15ProjectionD11Device53_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 69, 74, 78, 81, 83]
private def rIL_w15ProjectionD11Device53_right : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78]
private theorem cMF_w15ProjectionD11Device53_right : cFastB 17 17 6 74 17 17 = 84 := by decide +kernel
private theorem root_w15ProjectionD11Device53_right : Nat.sqrt 84 = 9 := by decide +kernel
private theorem cm_w15ProjectionD11Device53_right : buildCMid 17 17 6 74 (nmin (57 + 1) 17) 0 = cML_w15ProjectionD11Device53_right := by decide +kernel
private theorem rl_w15ProjectionD11Device53_right : buildRInf 1 84 200 1 = rIL_w15ProjectionD11Device53_right := by decide +kernel
private theorem w15ProjectionD11Device53_right_0 : pluckerChunk 57 17 17 6 74 1 9 cML_w15ProjectionD11Device53_right rIL_w15ProjectionD11Device53_right 84 26 65 0 0 = (57885, 290128) := by decide +kernel
private theorem w15ProjectionD11Device53_right_1 : pluckerChunk 57 17 17 6 74 1 9 cML_w15ProjectionD11Device53_right rIL_w15ProjectionD11Device53_right 84 26 39 57885 290128 = (116433, 1496161) := by decide +kernel
private theorem w15ProjectionD11Device53_right_2 : pluckerChunk 57 17 17 6 74 1 9 cML_w15ProjectionD11Device53_right rIL_w15ProjectionD11Device53_right 84 26 13 116433 1496161 = (125129, 1852488) := by decide +kernel
private theorem w15ProjectionD11Device53_right_3 : pluckerChunk 57 17 17 6 74 1 9 cML_w15ProjectionD11Device53_right rIL_w15ProjectionD11Device53_right 84 13 0 125129 1852488 = (125129, 1852488) := by decide +kernel
private theorem w15ProjectionD11Device53_right : pluckerUGFast 57 17 17 6 74 1 = (125129, 1852488) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device53_right root_w15ProjectionD11Device53_right cm_w15ProjectionD11Device53_right rl_w15ProjectionD11Device53_right
  rw [show 17 + 74 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device53_right_0]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device53_right_1]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device53_right_2]
  exact w15ProjectionD11Device53_right_3
private def cML_w15ProjectionD11Device53_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 69, 74, 78, 81, 83]
private def rIL_w15ProjectionD11Device53_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81]
private theorem cMF_w15ProjectionD11Device53_left : cFastB 17 17 6 74 17 17 = 84 := by decide +kernel
private theorem root_w15ProjectionD11Device53_left : Nat.sqrt 84 = 9 := by decide +kernel
private theorem cm_w15ProjectionD11Device53_left : buildCMid 17 17 6 74 (nmin (57 + 1) 17) 0 = cML_w15ProjectionD11Device53_left := by decide +kernel
private theorem rl_w15ProjectionD11Device53_left : buildRInf 0 84 200 1 = rIL_w15ProjectionD11Device53_left := by decide +kernel
private theorem w15ProjectionD11Device53_left_0 : pluckerChunk 57 17 17 6 74 0 9 cML_w15ProjectionD11Device53_left rIL_w15ProjectionD11Device53_left 84 26 65 0 0 = (59556, 222760) := by decide +kernel
private theorem w15ProjectionD11Device53_left_1 : pluckerChunk 57 17 17 6 74 0 9 cML_w15ProjectionD11Device53_left rIL_w15ProjectionD11Device53_left 84 26 39 59556 222760 = (123318, 1394597) := by decide +kernel
private theorem w15ProjectionD11Device53_left_2 : pluckerChunk 57 17 17 6 74 0 9 cML_w15ProjectionD11Device53_left rIL_w15ProjectionD11Device53_left 84 26 13 123318 1394597 = (135180, 1859713) := by decide +kernel
private theorem w15ProjectionD11Device53_left_3 : pluckerChunk 57 17 17 6 74 0 9 cML_w15ProjectionD11Device53_left rIL_w15ProjectionD11Device53_left 84 13 0 135180 1859713 = (135180, 1859713) := by decide +kernel
private theorem w15ProjectionD11Device53_left : pluckerUGFast 57 17 17 6 74 0 = (135180, 1859713) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device53_left root_w15ProjectionD11Device53_left cm_w15ProjectionD11Device53_left rl_w15ProjectionD11Device53_left
  rw [show 17 + 74 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device53_left_0]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device53_left_1]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device53_left_2]
  exact w15ProjectionD11Device53_left_3
theorem w15ProjectionD11Device53_ok : proved 2341 2600 w15ProjectionD11Device53 := by
  change skewCheck 2341 2600 319 0 ⟨42,57,17,17,6,1,82⟩ = true
  exact skewCheck_of_vals w15ProjectionD11Device53_count w15ProjectionD11Device53_rank w15ProjectionD11Device53_left w15ProjectionD11Device53_right (by decide +kernel)

def w15ProjectionD11Device54 : Device := ⟨⟨52,71,21,21,8,9,226⟩, 319, 0⟩
private theorem w15ProjectionD11Device54_count : triStatsFast 71 21 21 8 = (7749, 314328, 102093) := by decide +kernel
private theorem w15ProjectionD11Device54_rank_0 : triRankChunk 52 21 21 8 70 2 0 = 119269 := by decide +kernel
private theorem w15ProjectionD11Device54_rank_1 : triRankChunk 52 21 21 8 2 0 119269 = 119474 := by decide +kernel
private theorem w15ProjectionD11Device54_rank : triRankFastB 52 71 21 21 8 = 119474 := by
  apply triRankFastB_of_chunk
  rw [show 71 + 1 = 70 + 2 by decide, triRankChunk_add, Nat.zero_add, w15ProjectionD11Device54_rank_0]
  exact w15ProjectionD11Device54_rank_1
private def cML_w15ProjectionD11Device54_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_w15ProjectionD11Device54_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121]
private theorem cMF_w15ProjectionD11Device54_right : cFastB 21 21 8 92 21 21 = 126 := by decide +kernel
private theorem root_w15ProjectionD11Device54_right : Nat.sqrt 126 = 11 := by decide +kernel
private theorem cm_w15ProjectionD11Device54_right : buildCMid 21 21 8 92 (nmin (71 + 1) 21) 0 = cML_w15ProjectionD11Device54_right := by decide +kernel
private theorem rl_w15ProjectionD11Device54_right : buildRInf 9 126 200 1 = rIL_w15ProjectionD11Device54_right := by decide +kernel
private theorem w15ProjectionD11Device54_right_0 : pluckerChunk 71 21 21 8 92 9 11 cML_w15ProjectionD11Device54_right rIL_w15ProjectionD11Device54_right 126 26 87 0 0 = (79624, 1000668) := by decide +kernel
private theorem w15ProjectionD11Device54_right_1 : pluckerChunk 71 21 21 8 92 9 11 cML_w15ProjectionD11Device54_right rIL_w15ProjectionD11Device54_right 126 26 61 79624 1000668 = (183442, 3932077) := by decide +kernel
private theorem w15ProjectionD11Device54_right_2 : pluckerChunk 71 21 21 8 92 9 11 cML_w15ProjectionD11Device54_right rIL_w15ProjectionD11Device54_right 126 26 35 183442 3932077 = (206060, 5063397) := by decide +kernel
private theorem w15ProjectionD11Device54_right_3 : pluckerChunk 71 21 21 8 92 9 11 cML_w15ProjectionD11Device54_right rIL_w15ProjectionD11Device54_right 126 26 9 206060 5063397 = (206060, 5063397) := by decide +kernel
private theorem w15ProjectionD11Device54_right_4 : pluckerChunk 71 21 21 8 92 9 11 cML_w15ProjectionD11Device54_right rIL_w15ProjectionD11Device54_right 126 9 0 206060 5063397 = (206060, 5063397) := by decide +kernel
private theorem w15ProjectionD11Device54_right : pluckerUGFast 71 21 21 8 92 9 = (206060, 5063397) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device54_right root_w15ProjectionD11Device54_right cm_w15ProjectionD11Device54_right rl_w15ProjectionD11Device54_right
  rw [show 21 + 92 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device54_right_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device54_right_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device54_right_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device54_right_3]
  exact w15ProjectionD11Device54_right_4
private def cML_w15ProjectionD11Device54_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_w15ProjectionD11Device54_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121]
private theorem cMF_w15ProjectionD11Device54_left : cFastB 21 21 8 92 21 21 = 126 := by decide +kernel
private theorem root_w15ProjectionD11Device54_left : Nat.sqrt 126 = 11 := by decide +kernel
private theorem cm_w15ProjectionD11Device54_left : buildCMid 21 21 8 92 (nmin (71 + 1) 21) 0 = cML_w15ProjectionD11Device54_left := by decide +kernel
private theorem rl_w15ProjectionD11Device54_left : buildRInf 0 126 200 1 = rIL_w15ProjectionD11Device54_left := by decide +kernel
private theorem w15ProjectionD11Device54_left_0 : pluckerChunk 71 21 21 8 92 0 11 cML_w15ProjectionD11Device54_left rIL_w15ProjectionD11Device54_left 126 26 87 0 0 = (94516, 294947) := by decide +kernel
private theorem w15ProjectionD11Device54_left_1 : pluckerChunk 71 21 21 8 92 0 11 cML_w15ProjectionD11Device54_left rIL_w15ProjectionD11Device54_left 126 26 61 94516 294947 = (243598, 2520412) := by decide +kernel
private theorem w15ProjectionD11Device54_left_2 : pluckerChunk 71 21 21 8 92 0 11 cML_w15ProjectionD11Device54_left rIL_w15ProjectionD11Device54_left 126 26 35 243598 2520412 = (309172, 5050697) := by decide +kernel
private theorem w15ProjectionD11Device54_left_3 : pluckerChunk 71 21 21 8 92 0 11 cML_w15ProjectionD11Device54_left rIL_w15ProjectionD11Device54_left 126 26 9 309172 5050697 = (313918, 5326452) := by decide +kernel
private theorem w15ProjectionD11Device54_left_4 : pluckerChunk 71 21 21 8 92 0 11 cML_w15ProjectionD11Device54_left rIL_w15ProjectionD11Device54_left 126 9 0 313918 5326452 = (313918, 5326452) := by decide +kernel
private theorem w15ProjectionD11Device54_left : pluckerUGFast 71 21 21 8 92 0 = (313918, 5326452) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device54_left root_w15ProjectionD11Device54_left cm_w15ProjectionD11Device54_left rl_w15ProjectionD11Device54_left
  rw [show 21 + 92 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device54_left_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device54_left_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device54_left_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device54_left_3]
  exact w15ProjectionD11Device54_left_4
theorem w15ProjectionD11Device54_ok : proved 2341 2600 w15ProjectionD11Device54 := by
  change skewCheck 2341 2600 319 0 ⟨52,71,21,21,8,9,226⟩ = true
  exact skewCheck_of_vals w15ProjectionD11Device54_count w15ProjectionD11Device54_rank w15ProjectionD11Device54_left w15ProjectionD11Device54_right (by decide +kernel)


end Koala7039.Projection

end BundlePiece8

section BundlePiece9

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

def w15ProjectionD11Device55 : Device := ⟨⟨40,55,15,15,5,1,178⟩, 319, 0⟩
private theorem w15ProjectionD11Device55_count : triStatsFast 55 15 15 5 = (3201, 99605, 29460) := by decide +kernel
private theorem w15ProjectionD11Device55_rank_0 : triRankChunk 40 15 15 5 56 0 0 = 38340 := by decide +kernel
private theorem w15ProjectionD11Device55_rank : triRankFastB 40 55 15 15 5 = 38340 := by
  apply triRankFastB_of_chunk
  exact w15ProjectionD11Device55_rank_0
private def cML_w15ProjectionD11Device55_right : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 51, 56, 60, 63, 65]
private def rIL_w15ProjectionD11Device55_right : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61]
private theorem cMF_w15ProjectionD11Device55_right : cFastB 15 15 5 70 15 15 = 66 := by decide +kernel
private theorem root_w15ProjectionD11Device55_right : Nat.sqrt 66 = 8 := by decide +kernel
private theorem cm_w15ProjectionD11Device55_right : buildCMid 15 15 5 70 (nmin (55 + 1) 15) 0 = cML_w15ProjectionD11Device55_right := by decide +kernel
private theorem rl_w15ProjectionD11Device55_right : buildRInf 1 66 200 1 = rIL_w15ProjectionD11Device55_right := by decide +kernel
private theorem w15ProjectionD11Device55_right_0 : pluckerChunk 55 15 15 5 70 1 8 cML_w15ProjectionD11Device55_right rIL_w15ProjectionD11Device55_right 66 26 59 0 0 = (47394, 267036) := by decide +kernel
private theorem w15ProjectionD11Device55_right_1 : pluckerChunk 55 15 15 5 70 1 8 cML_w15ProjectionD11Device55_right rIL_w15ProjectionD11Device55_right 66 26 33 47394 267036 = (87720, 1178869) := by decide +kernel
private theorem w15ProjectionD11Device55_right_2 : pluckerChunk 55 15 15 5 70 1 8 cML_w15ProjectionD11Device55_right rIL_w15ProjectionD11Device55_right 66 26 7 87720 1178869 = (91760, 1349470) := by decide +kernel
private theorem w15ProjectionD11Device55_right_3 : pluckerChunk 55 15 15 5 70 1 8 cML_w15ProjectionD11Device55_right rIL_w15ProjectionD11Device55_right 66 7 0 91760 1349470 = (91760, 1349470) := by decide +kernel
private theorem w15ProjectionD11Device55_right : pluckerUGFast 55 15 15 5 70 1 = (91760, 1349470) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device55_right root_w15ProjectionD11Device55_right cm_w15ProjectionD11Device55_right rl_w15ProjectionD11Device55_right
  rw [show 15 + 70 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device55_right_0]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device55_right_1]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device55_right_2]
  exact w15ProjectionD11Device55_right_3
private def cML_w15ProjectionD11Device55_left : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 51, 56, 60, 63, 65]
private def rIL_w15ProjectionD11Device55_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64]
private theorem cMF_w15ProjectionD11Device55_left : cFastB 15 15 5 70 15 15 = 66 := by decide +kernel
private theorem root_w15ProjectionD11Device55_left : Nat.sqrt 66 = 8 := by decide +kernel
private theorem cm_w15ProjectionD11Device55_left : buildCMid 15 15 5 70 (nmin (55 + 1) 15) 0 = cML_w15ProjectionD11Device55_left := by decide +kernel
private theorem rl_w15ProjectionD11Device55_left : buildRInf 0 66 200 1 = rIL_w15ProjectionD11Device55_left := by decide +kernel
private theorem w15ProjectionD11Device55_left_0 : pluckerChunk 55 15 15 5 70 0 8 cML_w15ProjectionD11Device55_left rIL_w15ProjectionD11Device55_left 66 26 59 0 0 = (48980, 207941) := by decide +kernel
private theorem w15ProjectionD11Device55_left_1 : pluckerChunk 55 15 15 5 70 0 8 cML_w15ProjectionD11Device55_left rIL_w15ProjectionD11Device55_left 66 26 33 48980 207941 = (93352, 1114836) := by decide +kernel
private theorem w15ProjectionD11Device55_left_2 : pluckerChunk 55 15 15 5 70 0 8 cML_w15ProjectionD11Device55_left rIL_w15ProjectionD11Device55_left 66 26 7 93352 1114836 = (99286, 1355110) := by decide +kernel
private theorem w15ProjectionD11Device55_left_3 : pluckerChunk 55 15 15 5 70 0 8 cML_w15ProjectionD11Device55_left rIL_w15ProjectionD11Device55_left 66 7 0 99286 1355110 = (99286, 1355110) := by decide +kernel
private theorem w15ProjectionD11Device55_left : pluckerUGFast 55 15 15 5 70 0 = (99286, 1355110) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device55_left root_w15ProjectionD11Device55_left cm_w15ProjectionD11Device55_left rl_w15ProjectionD11Device55_left
  rw [show 15 + 70 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device55_left_0]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device55_left_1]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device55_left_2]
  exact w15ProjectionD11Device55_left_3
theorem w15ProjectionD11Device55_ok : proved 2341 2600 w15ProjectionD11Device55 := by
  change skewCheck 2341 2600 319 0 ⟨40,55,15,15,5,1,178⟩ = true
  exact skewCheck_of_vals w15ProjectionD11Device55_count w15ProjectionD11Device55_rank w15ProjectionD11Device55_left w15ProjectionD11Device55_right (by decide +kernel)

def w15ProjectionD11Device56 : Device := ⟨⟨47,64,19,19,7,6,259⟩, 319, 0⟩
private theorem w15ProjectionD11Device56_count : triStatsFast 64 19 19 7 = (5772, 211120, 68372) := by decide +kernel
private theorem w15ProjectionD11Device56_rank_0 : triRankChunk 47 19 19 7 65 0 0 = 80835 := by decide +kernel
private theorem w15ProjectionD11Device56_rank : triRankFastB 47 64 19 19 7 = 80835 := by
  apply triRankFastB_of_chunk
  exact w15ProjectionD11Device56_rank_0
private def cML_w15ProjectionD11Device56_right : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 83, 89, 94, 98, 101, 103]
private def rIL_w15ProjectionD11Device56_right : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93]
private theorem cMF_w15ProjectionD11Device56_right : cFastB 19 19 7 83 19 19 = 104 := by decide +kernel
private theorem root_w15ProjectionD11Device56_right : Nat.sqrt 104 = 10 := by decide +kernel
private theorem cm_w15ProjectionD11Device56_right : buildCMid 19 19 7 83 (nmin (64 + 1) 19) 0 = cML_w15ProjectionD11Device56_right := by decide +kernel
private theorem rl_w15ProjectionD11Device56_right : buildRInf 6 104 200 1 = rIL_w15ProjectionD11Device56_right := by decide +kernel
private theorem w15ProjectionD11Device56_right_0 : pluckerChunk 64 19 19 7 83 6 10 cML_w15ProjectionD11Device56_right rIL_w15ProjectionD11Device56_right 104 26 76 0 0 = (67142, 674185) := by decide +kernel
private theorem w15ProjectionD11Device56_right_1 : pluckerChunk 64 19 19 7 83 6 10 cML_w15ProjectionD11Device56_right rIL_w15ProjectionD11Device56_right 104 26 50 67142 674185 = (140514, 2616255) := by decide +kernel
private theorem w15ProjectionD11Device56_right_2 : pluckerChunk 64 19 19 7 83 6 10 cML_w15ProjectionD11Device56_right rIL_w15ProjectionD11Device56_right 104 26 24 140514 2616255 = (151387, 3128617) := by decide +kernel
private theorem w15ProjectionD11Device56_right_3 : pluckerChunk 64 19 19 7 83 6 10 cML_w15ProjectionD11Device56_right rIL_w15ProjectionD11Device56_right 104 24 0 151387 3128617 = (151387, 3128617) := by decide +kernel
private theorem w15ProjectionD11Device56_right : pluckerUGFast 64 19 19 7 83 6 = (151387, 3128617) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device56_right root_w15ProjectionD11Device56_right cm_w15ProjectionD11Device56_right rl_w15ProjectionD11Device56_right
  rw [show 19 + 83 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device56_right_0]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device56_right_1]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device56_right_2]
  exact w15ProjectionD11Device56_right_3
private def cML_w15ProjectionD11Device56_left : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 83, 89, 94, 98, 101, 103]
private def rIL_w15ProjectionD11Device56_left : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100]
private theorem cMF_w15ProjectionD11Device56_left : cFastB 19 19 7 83 19 19 = 104 := by decide +kernel
private theorem root_w15ProjectionD11Device56_left : Nat.sqrt 104 = 10 := by decide +kernel
private theorem cm_w15ProjectionD11Device56_left : buildCMid 19 19 7 83 (nmin (64 + 1) 19) 0 = cML_w15ProjectionD11Device56_left := by decide +kernel
private theorem rl_w15ProjectionD11Device56_left : buildRInf 0 104 200 1 = rIL_w15ProjectionD11Device56_left := by decide +kernel
private theorem w15ProjectionD11Device56_left_0 : pluckerChunk 64 19 19 7 83 0 10 cML_w15ProjectionD11Device56_left rIL_w15ProjectionD11Device56_left 104 26 76 0 0 = (76838, 259485) := by decide +kernel
private theorem w15ProjectionD11Device56_left_1 : pluckerChunk 64 19 19 7 83 0 10 cML_w15ProjectionD11Device56_left rIL_w15ProjectionD11Device56_left 104 26 50 76838 259485 = (178033, 1944020) := by decide +kernel
private theorem w15ProjectionD11Device56_left_2 : pluckerChunk 64 19 19 7 83 0 10 cML_w15ProjectionD11Device56_left rIL_w15ProjectionD11Device56_left 104 26 24 178033 1944020 = (210503, 3222656) := by decide +kernel
private theorem w15ProjectionD11Device56_left_3 : pluckerChunk 64 19 19 7 83 0 10 cML_w15ProjectionD11Device56_left rIL_w15ProjectionD11Device56_left 104 24 0 210503 3222656 = (210752, 3237297) := by decide +kernel
private theorem w15ProjectionD11Device56_left : pluckerUGFast 64 19 19 7 83 0 = (210752, 3237297) := by
  apply pluckerUGFast_of_chunk cMF_w15ProjectionD11Device56_left root_w15ProjectionD11Device56_left cm_w15ProjectionD11Device56_left rl_w15ProjectionD11Device56_left
  rw [show 19 + 83 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device56_left_0]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device56_left_1]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, w15ProjectionD11Device56_left_2]
  exact w15ProjectionD11Device56_left_3
theorem w15ProjectionD11Device56_ok : proved 2341 2600 w15ProjectionD11Device56 := by
  change skewCheck 2341 2600 319 0 ⟨47,64,19,19,7,6,259⟩ = true
  exact skewCheck_of_vals w15ProjectionD11Device56_count w15ProjectionD11Device56_rank w15ProjectionD11Device56_left w15ProjectionD11Device56_right (by decide +kernel)


end Koala7039.Projection

end BundlePiece9
