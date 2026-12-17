import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Window 4, o0
private def cML_o0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 271, 286, 300, 313, 325, 336, 346, 355, 363, 370, 376, 381, 385, 388]
private def rIL_o0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342, 361, 380]
private theorem hMF_o0 : cFastB 38 37 16 159 37 38 = 390 := by decide +kernel
private theorem hsB_o0 : Nat.sqrt 390 = 19 := by decide +kernel
private theorem hML_o0 : buildCMid 38 37 16 159 (nmin (121 + 1) 37) 0 = cML_o0 := by decide +kernel
private theorem hRL_o0 : buildRInf 0 390 200 1 = rIL_o0 := by decide +kernel
private theorem hTS_o0 : triStatsFast 121 38 37 16 = (40189, 2799138, 973543) := by decide +kernel
private theorem hTR_o0_0 : triRankChunk 89 38 37 16 80 42 0 = 504507 := by decide +kernel
private theorem hTR_o0_1 : triRankChunk 89 38 37 16 42 0 504507 = 1048190 := by decide +kernel
private theorem hTR_o0 : triRankFastB 89 121 38 37 16 = 1048190 := by
  apply triRankFastB_of_chunk
  rw [show 121 + 1 = 80 + 42 by decide, triRankChunk_add, Nat.zero_add, hTR_o0_0]
  exact hTR_o0_1
private theorem hPK_o0_0 : pluckerChunk 121 38 37 16 159 0 19 cML_o0 rIL_o0 390 40 157 0 0 = (610378, 2484392) := by decide +kernel
private theorem hPK_o0_1 : pluckerChunk 121 38 37 16 159 0 19 cML_o0 rIL_o0 390 40 117 610378 2484392 = (1922647, 26007902) := by decide +kernel
private theorem hPK_o0_2 : pluckerChunk 121 38 37 16 159 0 19 cML_o0 rIL_o0 390 40 77 1922647 26007902 = (2645647, 64772602) := by decide +kernel
private theorem hPK_o0_3 : pluckerChunk 121 38 37 16 159 0 19 cML_o0 rIL_o0 390 40 37 2645647 64772602 = (2797847, 77978165) := by decide +kernel
private theorem hPK_o0_4 : pluckerChunk 121 38 37 16 159 0 19 cML_o0 rIL_o0 390 37 0 2797847 77978165 = (2797847, 77978165) := by decide +kernel
private theorem hPK_o0 : pluckerUGFast 121 38 37 16 159 0 = (2797847, 77978165) := by
  apply pluckerUGFast_of_chunk hMF_o0 hsB_o0 hML_o0 hRL_o0
  rw [show 38 + 159 = 40 + 157 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_0]
  rw [show 157 = 40 + 117 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_1]
  rw [show 117 = 40 + 77 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_2]
  rw [show 77 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_3]
  exact hPK_o0_4
private theorem row_o0_ok : rowCheck win4.lo win4.hi 1 (win4.ones 0) = true := by
  change rowCheck 3001 3150 1 ⟨89, 121, 38, 37, 16, 0, 15296⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Window 4, o1
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 322, 339, 355, 370, 384, 397, 409, 420, 430, 439, 447, 454, 460, 465, 469, 472, 474]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459]
private theorem hMF_o1 : cFastB 42 42 18 178 42 42 = 475 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 475 = 21 := by decide +kernel
private theorem hML_o1 : buildCMid 42 42 18 178 (nmin (136 + 1) 42) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 475 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 136 42 42 18 = (55100, 4305875, 1481810) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 100 42 42 18 80 57 0 = 544881 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 100 42 42 18 57 0 544881 = 1616006 := by decide +kernel
private theorem hTR_o1 : triRankFastB 100 136 42 42 18 = 1616006 := by
  apply triRankFastB_of_chunk
  rw [show 136 + 1 = 80 + 57 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  exact hTR_o1_1
private theorem hPK_o1_0 : pluckerChunk 136 42 42 18 178 1 21 cML_o1 rIL_o1 475 40 180 0 0 = (698548, 3514893) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 136 42 42 18 178 1 21 cML_o1 rIL_o1 475 40 140 698548 3514893 = (2558245, 35430277) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 136 42 42 18 178 1 21 cML_o1 rIL_o1 475 40 100 2558245 35430277 = (3723545, 96409377) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 136 42 42 18 178 1 21 cML_o1 rIL_o1 475 40 60 3723545 96409377 = (4140609, 133368780) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 136 42 42 18 178 1 21 cML_o1 rIL_o1 475 40 20 4140609 133368780 = (4153505, 134903325) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 136 42 42 18 178 1 21 cML_o1 rIL_o1 475 20 0 4153505 134903325 = (4153505, 134903325) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 136 42 42 18 178 1 = (4153505, 134903325) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 42 + 178 = 40 + 180 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 180 = 40 + 140 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 140 = 40 + 100 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 100 = 40 + 60 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 60 = 40 + 20 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  exact hPK_o1_5
private theorem row_o1_ok : rowCheck win4.lo win4.hi 1 (win4.ones 1) = true := by
  change rowCheck 3001 3150 1 ⟨100, 136, 42, 42, 18, 1, 30577⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Window 4, o2
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 378, 399, 419, 438, 456, 473, 489, 504, 518, 531, 543, 554, 564, 573, 581, 588, 594, 599, 603, 606, 608]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591]
private theorem hMF_o2 : cFastB 48 48 20 199 48 48 = 609 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 609 = 24 := by decide +kernel
private theorem hML_o2 : buildCMid 48 48 20 199 (nmin (151 + 1) 48) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 609 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 151 48 48 20 = (77952, 6788320, 2388288) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 111 48 48 20 80 72 0 = 633166 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 111 48 48 20 72 0 633166 = 2522037 := by decide +kernel
private theorem hTR_o2 : triRankFastB 111 151 48 48 20 = 2522037 := by
  apply triRankFastB_of_chunk
  rw [show 151 + 1 = 80 + 72 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  exact hTR_o2_1
private theorem hPK_o2_0 : pluckerChunk 151 48 48 20 199 2 24 cML_o2 rIL_o2 609 40 207 0 0 = (782201, 4711397) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 151 48 48 20 199 2 24 cML_o2 rIL_o2 609 40 167 782201 4711397 = (3431452, 46493181) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 151 48 48 20 199 2 24 cML_o2 rIL_o2 609 40 127 3431452 46493181 = (5321033, 138315721) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 151 48 48 20 199 2 24 cML_o2 rIL_o2 609 40 87 5321033 138315721 = (6237318, 217684445) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 151 48 48 20 199 2 24 cML_o2 rIL_o2 609 40 47 6237318 217684445 = (6369272, 233371779) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 151 48 48 20 199 2 24 cML_o2 rIL_o2 609 40 7 6369272 233371779 = (6369272, 233371779) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 151 48 48 20 199 2 24 cML_o2 rIL_o2 609 7 0 6369272 233371779 = (6369272, 233371779) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 151 48 48 20 199 2 = (6369272, 233371779) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 48 + 199 = 40 + 207 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 207 = 40 + 167 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 167 = 40 + 127 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 127 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  exact hPK_o2_6
private theorem row_o2_ok : rowCheck win4.lo win4.hi 1 (win4.ones 2) = true := by
  change rowCheck 3001 3150 1 ⟨111, 151, 48, 48, 20, 2, 8858⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Window 4, o3
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 437, 459, 480, 500, 519, 537, 554, 570, 585, 599, 612, 624, 635, 645, 654, 662, 669, 675, 680, 684, 687]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684]
private theorem hMF_o3 : cFastB 51 50 22 216 50 51 = 689 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 689 = 26 := by decide +kernel
private theorem hML_o3 : buildCMid 51 50 22 216 (nmin (165 + 1) 50) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 689 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 165 51 50 22 = (96830, 9180565, 3166203) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 121 51 50 22 80 86 0 = 633599 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 121 51 50 22 80 6 633599 = 3412213 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 121 51 50 22 6 0 3412213 = 3418779 := by decide +kernel
private theorem hTR_o3 : triRankFastB 121 165 51 50 22 = 3418779 := by
  apply triRankFastB_of_chunk
  rw [show 165 + 1 = 80 + 86 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 86 = 80 + 6 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 165 51 50 22 216 3 26 cML_o3 rIL_o3 689 40 227 0 0 = (859551, 6032955) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 165 51 50 22 216 3 26 cML_o3 rIL_o3 689 40 187 859551 6032955 = (4117534, 57859273) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 165 51 50 22 216 3 26 cML_o3 rIL_o3 689 40 147 4117534 57859273 = (6630900, 177982193) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 165 51 50 22 216 3 26 cML_o3 rIL_o3 689 40 107 6630900 177982193 = (8042960, 300139893) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 165 51 50 22 216 3 26 cML_o3 rIL_o3 689 40 67 8042960 300139893 = (8424036, 346451498) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 165 51 50 22 216 3 26 cML_o3 rIL_o3 689 40 27 8424036 346451498 = (8426354, 346809278) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 165 51 50 22 216 3 26 cML_o3 rIL_o3 689 27 0 8426354 346809278 = (8426354, 346809278) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 165 51 50 22 216 3 = (8426354, 346809278) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 51 + 216 = 40 + 227 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 227 = 40 + 187 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 187 = 40 + 147 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 147 = 40 + 107 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 107 = 40 + 67 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 67 = 40 + 27 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  exact hPK_o3_6
private theorem row_o3_ok : rowCheck win4.lo win4.hi 1 (win4.ones 3) = true := by
  change rowCheck 3001 3150 1 ⟨121, 165, 51, 50, 22, 3, 29761⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Window 4, o4
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 475, 500, 524, 547, 569, 590, 610, 629, 647, 664, 680, 695, 709, 722, 734, 745, 755, 764, 772, 779, 785, 790, 794, 797]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782]
private theorem hMF_o4 : cFastB 55 54 24 232 54 55 = 799 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 799 = 28 := by decide +kernel
private theorem hML_o4 : buildCMid 55 54 24 232 (nmin (177 + 1) 54) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 799 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 177 55 54 24 = (120277, 12241732, 4247935) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 130 55 54 24 80 98 0 = 686333 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 130 55 54 24 80 18 686333 = 4431296 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 130 55 54 24 18 0 4431296 = 4564961 := by decide +kernel
private theorem hTR_o4 : triRankFastB 130 177 55 54 24 = 4564961 := by
  apply triRankFastB_of_chunk
  rw [show 177 + 1 = 80 + 98 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 98 = 80 + 18 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 177 55 54 24 232 4 28 cML_o4 rIL_o4 799 40 247 0 0 = (925001, 7414335) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 177 55 54 24 232 4 28 cML_o4 rIL_o4 799 40 207 925001 7414335 = (4865596, 69536621) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 177 55 54 24 232 4 28 cML_o4 rIL_o4 799 40 167 4865596 69536621 = (8171461, 220870762) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 177 55 54 24 232 4 28 cML_o4 rIL_o4 799 40 127 8171461 220870762 = (10202841, 393012002) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 177 55 54 24 232 4 28 cML_o4 rIL_o4 799 40 87 10202841 393012002 = (10978410, 487324943) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 177 55 54 24 232 4 28 cML_o4 rIL_o4 799 40 47 10978410 487324943 = (11022157, 494028717) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 177 55 54 24 232 4 28 cML_o4 rIL_o4 799 40 7 11022157 494028717 = (11022157, 494028717) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 177 55 54 24 232 4 28 cML_o4 rIL_o4 799 7 0 11022157 494028717 = (11022157, 494028717) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 177 55 54 24 232 4 = (11022157, 494028717) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 55 + 232 = 40 + 247 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 247 = 40 + 207 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 207 = 40 + 167 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 167 = 40 + 127 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 127 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  exact hPK_o4_7
private theorem row_o4_ok : rowCheck win4.lo win4.hi 1 (win4.ones 4) = true := by
  change rowCheck 3001 3150 1 ⟨130, 177, 55, 54, 24, 4, 31381⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Window 4, o5
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 533, 559, 585, 611, 636, 660, 683, 705, 726, 746, 765, 783, 800, 816, 831, 845, 858, 870, 881, 891, 900, 908, 915, 921, 926, 930, 933, 935]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916]
private theorem hMF_o5 : cFastB 60 60 25 249 60 60 = 936 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 936 = 30 := by decide +kernel
private theorem hML_o5 : buildCMid 60 60 25 249 (nmin (189 + 1) 60) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 936 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 189 60 60 25 = (149760, 16321890, 5743140) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 139 60 60 25 80 110 0 = 766140 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 139 60 60 25 80 30 766140 = 5483169 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 139 60 60 25 30 0 5483169 = 6062514 := by decide +kernel
private theorem hTR_o5 : triRankFastB 139 189 60 60 25 = 6062514 := by
  apply triRankFastB_of_chunk
  rw [show 189 + 1 = 80 + 110 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 110 = 80 + 30 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 189 60 60 25 249 5 30 cML_o5 rIL_o5 936 40 269 0 0 = (990451, 8926615) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 189 60 60 25 249 5 30 cML_o5 rIL_o5 936 40 229 990451 8926615 = (5683847, 82199855) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 189 60 60 25 249 5 30 cML_o5 rIL_o5 936 40 189 5683847 82199855 = (10026160, 268706290) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 189 60 60 25 249 5 30 cML_o5 rIL_o5 936 40 149 10026160 268706290 = (12884240, 502638690) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 189 60 60 25 249 5 30 cML_o5 rIL_o5 936 40 109 12884240 502638690 = (14248321, 666209375) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 189 60 60 25 249 5 30 cML_o5 rIL_o5 936 40 69 14248321 666209375 = (14451100, 697269658) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 189 60 60 25 249 5 30 cML_o5 rIL_o5 936 40 29 14451100 697269658 = (14451100, 697269658) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 189 60 60 25 249 5 30 cML_o5 rIL_o5 936 29 0 14451100 697269658 = (14451100, 697269658) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 189 60 60 25 249 5 = (14451100, 697269658) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 60 + 249 = 40 + 269 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 269 = 40 + 229 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 229 = 40 + 189 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 189 = 40 + 149 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 149 = 40 + 109 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 109 = 40 + 69 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 69 = 40 + 29 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  exact hPK_o5_7
private theorem row_o5_ok : rowCheck win4.lo win4.hi 1 (win4.ones 5) = true := by
  change rowCheck 3001 3150 1 ⟨139, 189, 60, 60, 25, 5, 55107⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Window 4, o6
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 602, 630, 658, 685, 711, 736, 760, 783, 805, 826, 846, 865, 883, 900, 916, 931, 945, 958, 970, 981, 991, 1000, 1008, 1015, 1021, 1026, 1030, 1033]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026]
private theorem hMF_o6 : cFastB 63 62 27 266 62 63 = 1035 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1035 = 32 := by decide +kernel
private theorem hML_o6 : buildCMid 63 62 27 266 (nmin (203 + 1) 62) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1035 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 203 63 62 27 = (178569, 20842143, 7217049) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 149 63 62 27 80 124 0 = 757170 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 149 63 62 27 80 44 757170 = 6082194 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 149 63 62 27 44 0 6082194 = 7755873 := by decide +kernel
private theorem hTR_o6 : triRankFastB 149 203 63 62 27 = 7755873 := by
  apply triRankFastB_of_chunk
  rw [show 203 + 1 = 80 + 124 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 124 = 80 + 44 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 203 63 62 27 266 6 32 cML_o6 rIL_o6 1035 40 289 0 0 = (1067801, 10688473) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 203 63 62 27 266 6 32 cML_o6 rIL_o6 1035 40 249 1067801 10688473 = (6469136, 96940290) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 203 63 62 27 266 6 32 cML_o6 rIL_o6 1035 40 209 6469136 96940290 = (11838753, 322078736) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 203 63 62 27 266 6 32 cML_o6 rIL_o6 1035 40 169 11838753 322078736 = (15573853, 623842456) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 203 63 62 27 266 6 32 cML_o6 rIL_o6 1035 40 129 15573853 623842456 = (17652958, 872464486) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 203 63 62 27 266 6 32 cML_o6 rIL_o6 1035 40 89 17652958 872464486 = (18215913, 959846663) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 203 63 62 27 266 6 32 cML_o6 rIL_o6 1035 40 49 18215913 959846663 = (18221653, 960932439) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 203 63 62 27 266 6 32 cML_o6 rIL_o6 1035 40 9 18221653 960932439 = (18221653, 960932439) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 203 63 62 27 266 6 32 cML_o6 rIL_o6 1035 9 0 18221653 960932439 = (18221653, 960932439) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 203 63 62 27 266 6 = (18221653, 960932439) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 63 + 266 = 40 + 289 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 289 = 40 + 249 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 249 = 40 + 209 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 209 = 40 + 169 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 169 = 40 + 129 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 129 = 40 + 89 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 89 = 40 + 49 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 49 = 40 + 9 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  exact hPK_o6_8
private theorem row_o6_ok : rowCheck win4.lo win4.hi 1 (win4.ones 6) = true := by
  change rowCheck 3001 3150 1 ⟨149, 203, 63, 62, 27, 6, 57017⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Window 4, o7
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 682, 713, 744, 774, 803, 831, 858, 884, 909, 933, 956, 978, 999, 1019, 1038, 1056, 1073, 1089, 1104, 1118, 1131, 1143, 1154, 1164, 1173, 1181, 1188, 1194]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176]
private theorem hMF_o7 : cFastB 68 64 30 286 64 68 = 1199 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1199 = 34 := by decide +kernel
private theorem hML_o7 : buildCMid 68 64 30 286 (nmin (218 + 1) 64) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1199 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 218 68 64 30 = (222135, 27839605, 9689620) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 160 68 64 30 80 139 0 = 806715 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 160 68 64 30 80 59 806715 = 6771333 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 160 68 64 30 59 0 6771333 = 10358248 := by decide +kernel
private theorem hTR_o7 : triRankFastB 160 218 68 64 30 = 10358248 := by
  apply triRankFastB_of_chunk
  rw [show 218 + 1 = 80 + 139 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 139 = 80 + 59 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  exact hTR_o7_2
private theorem hPK_o7_0 : pluckerChunk 218 68 64 30 286 7 34 cML_o7 rIL_o7 1199 40 314 0 0 = (1151101, 12670320) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 218 68 64 30 286 7 34 cML_o7 rIL_o7 1199 40 274 1151101 12670320 = (7436369, 113649562) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 218 68 64 30 286 7 34 cML_o7 rIL_o7 1199 40 234 7436369 113649562 = (14404657, 387169788) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 218 68 64 30 286 7 34 cML_o7 rIL_o7 1199 40 194 14404657 387169788 = (19499797, 783187868) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 218 68 64 30 286 7 34 cML_o7 rIL_o7 1199 40 154 19499797 783187868 = (22676537, 1154665148) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 218 68 64 30 286 7 34 cML_o7 rIL_o7 1199 40 114 22676537 1154665148 = (23970227, 1354315638) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 218 68 64 30 286 7 34 cML_o7 rIL_o7 1199 40 74 23970227 1354315638 = (24084117, 1375647500) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 218 68 64 30 286 7 34 cML_o7 rIL_o7 1199 40 34 24084117 1375647500 = (24084117, 1375647500) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 218 68 64 30 286 7 34 cML_o7 rIL_o7 1199 34 0 24084117 1375647500 = (24084117, 1375647500) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 218 68 64 30 286 7 = (24084117, 1375647500) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 68 + 286 = 40 + 314 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 314 = 40 + 274 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 274 = 40 + 234 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 234 = 40 + 194 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 194 = 40 + 154 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 154 = 40 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 114 = 40 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 74 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  exact hPK_o7_8
private theorem row_o7_ok : rowCheck win4.lo win4.hi 1 (win4.ones 7) = true := by
  change rowCheck 3001 3150 1 ⟨160, 218, 68, 64, 30, 7, 169854⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Window 4, o8
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 624, 656, 688, 720, 752, 784, 816, 847, 877, 906, 934, 961, 987, 1012, 1036, 1059, 1081, 1102, 1122, 1141, 1159, 1176, 1192, 1207, 1221, 1234, 1246, 1257, 1267, 1276, 1284, 1291, 1297, 1302, 1306, 1309]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298]
private theorem hMF_o8 : cFastB 71 70 31 295 70 71 = 1311 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1311 = 36 := by decide +kernel
private theorem hML_o8 : buildCMid 71 70 31 295 (nmin (224 + 1) 70) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1311 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 224 71 70 31 = (248470, 32088485, 11339450) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 165 71 70 31 80 145 0 = 897682 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 165 71 70 31 80 65 897682 = 7341326 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 165 71 70 31 65 0 7341326 = 11955256 := by decide +kernel
private theorem hTR_o8 : triRankFastB 165 224 71 70 31 = 11955256 := by
  apply triRankFastB_of_chunk
  rw [show 224 + 1 = 80 + 145 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 145 = 80 + 65 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  exact hTR_o8_2
private theorem hPK_o8_0 : pluckerChunk 224 71 70 31 295 8 36 cML_o8 rIL_o8 1311 40 326 0 0 = (1180851, 14177616) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 224 71 70 31 295 8 36 cML_o8 rIL_o8 1311 40 286 1180851 14177616 = (7848239, 125172573) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 224 71 70 31 295 8 36 cML_o8 rIL_o8 1311 40 246 7848239 125172573 = (15758226, 426609954) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 224 71 70 31 295 8 36 cML_o8 rIL_o8 1311 40 206 15758226 426609954 = (21642246, 874623134) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 224 71 70 31 295 8 36 cML_o8 rIL_o8 1311 40 166 21642246 874623134 = (25428666, 1311901914) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 224 71 70 31 295 8 36 cML_o8 rIL_o8 1311 40 126 25428666 1311901914 = (27135842, 1573823550) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 224 71 70 31 295 8 36 cML_o8 rIL_o8 1311 40 86 27135842 1573823550 = (27361126, 1616009893) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 224 71 70 31 295 8 36 cML_o8 rIL_o8 1311 40 46 27361126 1616009893 = (27361126, 1616009893) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 224 71 70 31 295 8 36 cML_o8 rIL_o8 1311 40 6 27361126 1616009893 = (27361126, 1616009893) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 224 71 70 31 295 8 36 cML_o8 rIL_o8 1311 6 0 27361126 1616009893 = (27361126, 1616009893) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 224 71 70 31 295 8 = (27361126, 1616009893) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 71 + 295 = 40 + 326 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 326 = 40 + 286 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 286 = 40 + 246 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 246 = 40 + 206 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 206 = 40 + 166 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 166 = 40 + 126 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 126 = 40 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 86 = 40 + 46 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 46 = 40 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  exact hPK_o8_9
private theorem row_o8_ok : rowCheck win4.lo win4.hi 1 (win4.ones 8) = true := by
  change rowCheck 3001 3150 1 ⟨165, 224, 71, 70, 31, 8, 23990⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Window 4, h0
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 48, 53, 57, 60, 62]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61]
private theorem hMF_h0 : cFastB 14 14 6 60 14 14 = 63 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 63 = 7 := by decide +kernel
private theorem hML_h0 : buildCMid 14 14 6 60 (nmin (46 + 1) 14) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 63 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 46 14 14 6 = (2520, 66444, 22288) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 34 14 14 6 47 0 0 = 25801 := by decide +kernel
private theorem hTR_h0 : triRankFastB 34 46 14 14 6 = 25801 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 46 14 14 6 60 1 7 cML_h0 rIL_h0 63 40 34 0 0 = (54646, 549047) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 46 14 14 6 60 1 7 cML_h0 rIL_h0 63 34 0 54646 549047 = (60549, 735725) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 46 14 14 6 60 1 = (60549, 735725) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 14 + 60 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  exact hPK_h0_1
private theorem row_h0_ok : rowCheck win4.lo win4.hi 2 (win4.h0) = true := by
  change rowCheck 3001 3150 2 ⟨34, 46, 14, 14, 6, 1, 70⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Window 4, h1
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 296, 312, 327, 341, 354, 366, 377, 387, 396, 404, 411, 417, 422, 426, 429]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416]
private theorem hMF_h1 : cFastB 40 39 17 168 39 40 = 431 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 431 = 20 := by decide +kernel
private theorem hML_h1 : buildCMid 40 39 17 168 (nmin (128 + 1) 39) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 12 431 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 128 40 39 17 = (46999, 3460872, 1200499) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 94 40 39 17 80 49 0 = 524815 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 94 40 39 17 49 0 524815 = 1292209 := by decide +kernel
private theorem hTR_h1 : triRankFastB 94 128 40 39 17 = 1292209 := by
  apply triRankFastB_of_chunk
  rw [show 128 + 1 = 80 + 49 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  exact hTR_h1_1
private theorem hPK_h1_0 : pluckerChunk 128 40 39 17 168 12 20 cML_h1 rIL_h1 431 40 168 0 0 = (584510, 9387343) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 128 40 39 17 168 12 20 cML_h1 rIL_h1 431 40 128 584510 9387343 = (1837669, 52982412) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 128 40 39 17 168 12 20 cML_h1 rIL_h1 431 40 88 1837669 52982412 = (2402425, 94053352) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 128 40 39 17 168 12 20 cML_h1 rIL_h1 431 40 48 2402425 94053352 = (2446270, 98619247) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 128 40 39 17 168 12 20 cML_h1 rIL_h1 431 40 8 2446270 98619247 = (2446270, 98619247) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 128 40 39 17 168 12 20 cML_h1 rIL_h1 431 8 0 2446270 98619247 = (2446270, 98619247) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 128 40 39 17 168 12 = (2446270, 98619247) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 40 + 168 = 40 + 168 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 168 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  exact hPK_h1_5
private theorem row_h1_ok : rowCheck win4.lo win4.hi 2 (win4.h1) = true := by
  change rowCheck 3001 3150 2 ⟨94, 128, 40, 39, 17, 12, 131⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win4_ok : windowCheck win4 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
