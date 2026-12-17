import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Window 3, o0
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
private theorem row_o0_ok : rowCheck win3.lo win3.hi 1 (win3.ones 0) = true := by
  change rowCheck 2801 3000 1 ⟨89, 121, 38, 37, 16, 0, 14394⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Window 3, o1
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 322, 339, 355, 370, 384, 397, 409, 420, 430, 439, 447, 454, 460, 465, 469, 472, 474]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459]
private theorem hMF_o1 : cFastB 42 42 18 176 42 42 = 475 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 475 = 21 := by decide +kernel
private theorem hML_o1 : buildCMid 42 42 18 176 (nmin (134 + 1) 42) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 475 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 134 42 42 18 = (54150, 4177150, 1455590) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 99 42 42 18 80 55 0 = 565754 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 99 42 42 18 55 0 565754 = 1578454 := by decide +kernel
private theorem hTR_o1 : triRankFastB 99 134 42 42 18 = 1578454 := by
  apply triRankFastB_of_chunk
  rw [show 134 + 1 = 80 + 55 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  exact hTR_o1_1
private theorem hPK_o1_0 : pluckerChunk 134 42 42 18 176 1 21 cML_o1 rIL_o1 475 40 178 0 0 = (686654, 3455715) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 134 42 42 18 176 1 21 cML_o1 rIL_o1 475 40 138 686654 3455715 = (2508465, 34694387) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 134 42 42 18 176 1 21 cML_o1 rIL_o1 475 40 98 2508465 34694387 = (3635765, 93596087) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 134 42 42 18 176 1 21 cML_o1 rIL_o1 475 40 58 3635765 93596087 = (4018730, 127386795) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 134 42 42 18 176 1 21 cML_o1 rIL_o1 475 40 18 4018730 127386795 = (4027410, 128417460) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 134 42 42 18 176 1 21 cML_o1 rIL_o1 475 18 0 4027410 128417460 = (4027410, 128417460) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 134 42 42 18 176 1 = (4027410, 128417460) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 42 + 176 = 40 + 178 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 178 = 40 + 138 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 138 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  exact hPK_o1_5
private theorem row_o1_ok : rowCheck win3.lo win3.hi 1 (win3.ones 1) = true := by
  change rowCheck 2801 3000 1 ⟨99, 134, 42, 42, 18, 1, 118445⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Window 3, o2
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 378, 398, 417, 435, 452, 468, 483, 497, 510, 522, 533, 543, 552, 560, 567, 573, 578, 582]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567]
private theorem hMF_o2 : cFastB 47 45 20 198 45 47 = 585 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 585 = 24 := by decide +kernel
private theorem hML_o2 : buildCMid 47 45 20 198 (nmin (151 + 1) 45) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 585 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 151 47 45 20 = (75241, 6531195, 2258583) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 111 47 45 20 80 72 0 = 601238 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 111 47 45 20 72 0 601238 = 2445299 := by decide +kernel
private theorem hTR_o2 : triRankFastB 111 151 47 45 20 = 2445299 := by
  apply triRankFastB_of_chunk
  rw [show 151 + 1 = 80 + 72 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  exact hTR_o2_1
private theorem hPK_o2_0 : pluckerChunk 151 47 45 20 198 2 24 cML_o2 rIL_o2 585 40 205 0 0 = (782201, 4711397) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 151 47 45 20 198 2 24 cML_o2 rIL_o2 585 40 165 782201 4711397 = (3344580, 46320090) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 151 47 45 20 198 2 24 cML_o2 rIL_o2 585 40 125 3344580 46320090 = (5144927, 135993557) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 151 47 45 20 198 2 24 cML_o2 rIL_o2 585 40 85 5144927 135993557 = (6010092, 211948365) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 151 47 45 20 198 2 24 cML_o2 rIL_o2 585 40 45 6010092 211948365 = (6128780, 226168300) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 151 47 45 20 198 2 24 cML_o2 rIL_o2 585 40 5 6128780 226168300 = (6128780, 226168300) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 151 47 45 20 198 2 24 cML_o2 rIL_o2 585 5 0 6128780 226168300 = (6128780, 226168300) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 151 47 45 20 198 2 = (6128780, 226168300) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 47 + 198 = 40 + 205 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 205 = 40 + 165 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 165 = 40 + 125 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 125 = 40 + 85 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 85 = 40 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 45 = 40 + 5 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  exact hPK_o2_6
private theorem row_o2_ok : rowCheck win3.lo win3.hi 1 (win3.ones 2) = true := by
  change rowCheck 2801 3000 1 ⟨111, 151, 47, 45, 20, 2, 23872⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Window 3, o3
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 437, 459, 480, 500, 519, 537, 554, 570, 585, 599, 612, 624, 635, 645, 654, 662, 669, 675, 680, 684, 687]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684]
private theorem hMF_o3 : cFastB 51 50 22 212 50 51 = 689 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 689 = 26 := by decide +kernel
private theorem hML_o3 : buildCMid 51 50 22 212 (nmin (161 + 1) 50) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 689 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 161 51 50 22 = (94074, 8729959, 3073763) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 118 51 50 22 80 82 0 = 658637 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 118 51 50 22 80 2 658637 = 3222866 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 118 51 50 22 2 0 3222866 = 3223335 := by decide +kernel
private theorem hTR_o3 : triRankFastB 118 161 51 50 22 = 3223335 := by
  apply triRankFastB_of_chunk
  rw [show 161 + 1 = 80 + 82 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 82 = 80 + 2 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 161 51 50 22 212 3 26 cML_o3 rIL_o3 689 40 223 0 0 = (835751, 5866999) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 161 51 50 22 212 3 26 cML_o3 rIL_o3 689 40 183 835751 5866999 = (3989494, 56008621) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 161 51 50 22 212 3 26 cML_o3 rIL_o3 689 40 143 3989494 56008621 = (6392620, 170692205) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 161 51 50 22 212 3 26 cML_o3 rIL_o3 689 40 103 6392620 170692205 = (7694441, 283005454) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 161 51 50 22 212 3 26 cML_o3 rIL_o3 689 40 63 7694441 283005454 = (7996951, 319477835) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 161 51 50 22 212 3 26 cML_o3 rIL_o3 689 40 23 7996951 319477835 = (7997260, 319525768) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 161 51 50 22 212 3 26 cML_o3 rIL_o3 689 23 0 7997260 319525768 = (7997260, 319525768) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 161 51 50 22 212 3 = (7997260, 319525768) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 51 + 212 = 40 + 223 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 223 = 40 + 183 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 183 = 40 + 143 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 143 = 40 + 103 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 103 = 40 + 63 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 63 = 40 + 23 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  exact hPK_o3_6
private theorem row_o3_ok : rowCheck win3.lo win3.hi 1 (win3.ones 3) = true := by
  change rowCheck 2801 3000 1 ⟨118, 161, 51, 50, 22, 3, 17780⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Window 3, o4
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 475, 499, 522, 544, 565, 585, 604, 622, 639, 655, 670, 684, 697, 709, 720, 730, 739, 747, 754, 760, 765, 769, 772]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754]
private theorem hMF_o4 : cFastB 54 53 24 227 53 54 = 774 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 774 = 27 := by decide +kernel
private theorem hML_o4 : buildCMid 54 53 24 227 (nmin (173 + 1) 53) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 774 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 173 54 53 24 = (113805, 11327730, 3952095) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 127 54 53 24 80 94 0 = 682542 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 127 54 53 24 80 14 682542 = 4148381 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 127 54 53 24 14 0 4148381 = 4214041 := by decide +kernel
private theorem hTR_o4 : triRankFastB 127 173 54 53 24 = 4214041 := by
  apply triRankFastB_of_chunk
  rw [show 173 + 1 = 80 + 94 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 94 = 80 + 14 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 173 54 53 24 227 4 27 cML_o4 rIL_o4 774 40 241 0 0 = (901201, 7224579) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 173 54 53 24 227 4 27 cML_o4 rIL_o4 774 40 201 901201 7224579 = (4643766, 67373216) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 173 54 53 24 227 4 27 cML_o4 rIL_o4 774 40 161 4643766 67373216 = (7705880, 210479847) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 173 54 53 24 227 4 27 cML_o4 rIL_o4 774 40 121 7705880 210479847 = (9532240, 366887347) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 173 54 53 24 227 4 27 cML_o4 rIL_o4 774 40 81 9532240 366887347 = (10157445, 443123817) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 173 54 53 24 227 4 27 cML_o4 rIL_o4 774 40 41 10157445 443123817 = (10177861, 446260114) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 173 54 53 24 227 4 27 cML_o4 rIL_o4 774 40 1 10177861 446260114 = (10177861, 446260114) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 173 54 53 24 227 4 27 cML_o4 rIL_o4 774 1 0 10177861 446260114 = (10177861, 446260114) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 173 54 53 24 227 4 = (10177861, 446260114) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 54 + 227 = 40 + 241 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 241 = 40 + 201 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 201 = 40 + 161 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 161 = 40 + 121 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 121 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  exact hPK_o4_7
private theorem row_o4_ok : rowCheck win3.lo win3.hi 1 (win3.ones 4) = true := by
  change rowCheck 2801 3000 1 ⟨127, 173, 54, 53, 24, 4, 31693⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Window 3, o5
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 475, 500, 525, 550, 575, 600, 624, 647, 669, 690, 710, 729, 747, 764, 780, 795, 809, 822, 834, 845, 855, 864, 872, 879, 885, 890, 894, 897]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885]
private theorem hMF_o5 : cFastB 59 58 24 250 58 59 = 899 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 899 = 29 := by decide +kernel
private theorem hML_o5 : buildCMid 59 58 24 250 (nmin (191 + 1) 58) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 899 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 191 59 58 24 = (146117, 16035475, 5495103) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 140 59 58 24 80 112 0 = 697563 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 140 59 58 24 80 32 697563 = 5271556 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 140 59 58 24 32 0 5271556 = 5960906 := by decide +kernel
private theorem hTR_o5 : triRankFastB 140 191 59 58 24 = 5960906 := by
  apply triRankFastB_of_chunk
  rw [show 191 + 1 = 80 + 112 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 112 = 80 + 32 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 191 59 58 24 250 5 29 cML_o5 rIL_o5 899 40 269 0 0 = (1002351, 9033393) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 191 59 58 24 250 5 29 cML_o5 rIL_o5 899 40 229 1002351 9033393 = (5641111, 83072799) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 191 59 58 24 250 5 29 cML_o5 rIL_o5 899 40 189 5641111 83072799 = (9859283, 269338754) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 191 59 58 24 250 5 29 cML_o5 rIL_o5 899 40 149 9859283 269338754 = (12648623, 501406354) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 191 59 58 24 250 5 29 cML_o5 rIL_o5 899 40 109 12648623 501406354 = (14001754, 665612932) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 191 59 58 24 250 5 29 cML_o5 rIL_o5 899 40 69 14001754 665612932 = (14213017, 698301306) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 191 59 58 24 250 5 29 cML_o5 rIL_o5 899 40 29 14213017 698301306 = (14213017, 698301306) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 191 59 58 24 250 5 29 cML_o5 rIL_o5 899 29 0 14213017 698301306 = (14213017, 698301306) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 191 59 58 24 250 5 = (14213017, 698301306) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 59 + 250 = 40 + 269 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 269 = 40 + 229 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 229 = 40 + 189 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 189 = 40 + 149 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 149 = 40 + 109 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 109 = 40 + 69 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 69 = 40 + 29 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  exact hPK_o5_7
private theorem row_o5_ok : rowCheck win3.lo win3.hi 1 (win3.ones 5) = true := by
  change rowCheck 2801 3000 1 ⟨140, 191, 59, 58, 24, 5, 186929⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Window 3, o6
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 602, 630, 657, 683, 708, 732, 755, 777, 798, 818, 837, 855, 872, 888, 903, 917, 930, 942, 953, 963, 972, 980, 987, 993, 998, 1002]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993]
private theorem hMF_o6 : cFastB 62 60 27 259 60 62 = 1005 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1005 = 31 := by decide +kernel
private theorem hML_o6 : buildCMid 62 60 27 259 (nmin (197 + 1) 60) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1005 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 197 62 60 27 = (167926, 19050070, 6680899) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 145 62 60 27 80 118 0 = 781800 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 145 62 60 27 80 38 781800 = 5976694 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 145 62 60 27 38 0 5976694 = 7110436 := by decide +kernel
private theorem hTR_o6 : triRankFastB 145 197 62 60 27 = 7110436 := by
  apply triRankFastB_of_chunk
  rw [show 197 + 1 = 80 + 118 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 118 = 80 + 38 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 197 62 60 27 259 6 31 cML_o6 rIL_o6 1005 40 281 0 0 = (1032101, 10332439) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 197 62 60 27 259 6 31 cML_o6 rIL_o6 1005 40 241 1032101 10332439 = (6153850, 93246237) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 197 62 60 27 259 6 31 cML_o6 rIL_o6 1005 40 201 6153850 93246237 = (11107808, 305631707) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 197 62 60 27 259 6 31 cML_o6 rIL_o6 1005 40 161 11107808 305631707 = (14469948, 580685847) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 197 62 60 27 259 6 31 cML_o6 rIL_o6 1005 40 121 14469948 580685847 = (16224497, 791767948) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 197 62 60 27 259 6 31 cML_o6 rIL_o6 1005 40 81 16224497 791767948 = (16594777, 849109343) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 197 62 60 27 259 6 31 cML_o6 rIL_o6 1005 40 41 16594777 849109343 = (16594977, 849147706) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 197 62 60 27 259 6 31 cML_o6 rIL_o6 1005 40 1 16594977 849147706 = (16594977, 849147706) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 197 62 60 27 259 6 31 cML_o6 rIL_o6 1005 1 0 16594977 849147706 = (16594977, 849147706) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 197 62 60 27 259 6 = (16594977, 849147706) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 62 + 259 = 40 + 281 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 281 = 40 + 241 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 241 = 40 + 201 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 201 = 40 + 161 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 161 = 40 + 121 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 121 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  exact hPK_o6_8
private theorem row_o6_ok : rowCheck win3.lo win3.hi 1 (win3.ones 6) = true := by
  change rowCheck 2801 3000 1 ⟨145, 197, 62, 60, 27, 6, 83303⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Window 3, o7
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 609, 638, 667, 696, 725, 753, 780, 806, 831, 855, 878, 900, 921, 941, 960, 978, 995, 1011, 1026, 1040, 1053, 1065, 1076, 1086, 1095, 1103, 1110, 1116, 1121, 1125]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106]
private theorem hMF_o7 : cFastB 66 64 28 276 64 66 = 1128 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1128 = 33 := by decide +kernel
private theorem hML_o7 : buildCMid 66 64 28 276 (nmin (210 + 1) 64) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1128 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 210 66 64 28 = (200881, 24288762, 8488140) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 154 66 64 28 80 131 0 = 798564 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 154 66 64 28 80 51 798564 = 6518821 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 154 66 64 28 51 0 6518821 = 8987971 := by decide +kernel
private theorem hTR_o7 : triRankFastB 154 210 66 64 28 = 8987971 := by
  apply triRankFastB_of_chunk
  rw [show 210 + 1 = 80 + 131 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 131 = 80 + 51 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  exact hTR_o7_2
private theorem hPK_o7_0 : pluckerChunk 210 66 64 28 276 7 33 cML_o7 rIL_o7 1128 40 302 0 0 = (1103501, 12148008) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 210 66 64 28 276 7 33 cML_o7 rIL_o7 1128 40 262 1103501 12148008 = (6937905, 108254142) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 210 66 64 28 276 7 33 cML_o7 rIL_o7 1128 40 222 6937905 108254142 = (13085384, 360601949) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 210 66 64 28 276 7 33 cML_o7 rIL_o7 1128 40 182 13085384 360601949 = (17459904, 709474369) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 210 66 64 28 276 7 33 cML_o7 rIL_o7 1128 40 142 17459904 709474369 = (20029624, 1014706789) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 210 66 64 28 276 7 33 cML_o7 rIL_o7 1128 40 102 20029624 1014706789 = (20880214, 1146868024) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 210 66 64 28 276 7 33 cML_o7 rIL_o7 1128 40 62 20880214 1146868024 = (20909980, 1152477046) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 210 66 64 28 276 7 33 cML_o7 rIL_o7 1128 40 22 20909980 1152477046 = (20909980, 1152477046) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 210 66 64 28 276 7 33 cML_o7 rIL_o7 1128 22 0 20909980 1152477046 = (20909980, 1152477046) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 210 66 64 28 276 7 = (20909980, 1152477046) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 66 + 276 = 40 + 302 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 302 = 40 + 262 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 262 = 40 + 222 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 222 = 40 + 182 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 182 = 40 + 142 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 142 = 40 + 102 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 102 = 40 + 62 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 62 = 40 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  exact hPK_o7_8
private theorem row_o7_ok : rowCheck win3.lo win3.hi 1 (win3.ones 7) = true := by
  change rowCheck 2801 3000 1 ⟨154, 210, 66, 64, 28, 7, 93283⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Window 3, o8
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 682, 713, 744, 775, 805, 834, 862, 889, 915, 940, 964, 987, 1009, 1030, 1050, 1069, 1087, 1104, 1120, 1135, 1149, 1162, 1174, 1185, 1195, 1204, 1212, 1219, 1225, 1230, 1234, 1237]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224]
private theorem hMF_o8 : cFastB 69 68 30 288 68 69 = 1239 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1239 = 35 := by decide +kernel
private theorem hML_o8 : buildCMid 69 68 30 288 (nmin (219 + 1) 68) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1239 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 219 69 68 30 = (229869, 29001076, 10191061) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 161 69 68 30 80 140 0 = 853158 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 161 69 68 30 80 60 853158 = 7015459 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 161 69 68 30 60 0 7015459 = 10776594 := by decide +kernel
private theorem hTR_o8 : triRankFastB 161 219 69 68 30 = 10776594 := by
  apply triRankFastB_of_chunk
  rw [show 219 + 1 = 80 + 140 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 140 = 80 + 60 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  exact hTR_o8_2
private theorem hPK_o8_0 : pluckerChunk 219 69 68 30 288 8 35 cML_o8 rIL_o8 1239 40 317 0 0 = (1151101, 13821421) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 219 69 68 30 288 8 35 cML_o8 rIL_o8 1239 40 277 1151101 13821421 = (7508677, 121562117) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 219 69 68 30 288 8 35 cML_o8 rIL_o8 1239 40 237 7508677 121562117 = (14693985, 408120144) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 219 69 68 30 288 8 35 cML_o8 rIL_o8 1239 40 197 14693985 408120144 = (19946085, 819438584) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 219 69 68 30 288 8 35 cML_o8 rIL_o8 1239 40 157 19946085 819438584 = (23215785, 1203838624) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 219 69 68 30 288 8 35 cML_o8 rIL_o8 1239 40 117 23215785 1203838624 = (24539975, 1409166746) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 219 69 68 30 288 8 35 cML_o8 rIL_o8 1239 40 77 24539975 1409166746 = (24654117, 1430656020) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 219 69 68 30 288 8 35 cML_o8 rIL_o8 1239 40 37 24654117 1430656020 = (24654117, 1430656020) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 219 69 68 30 288 8 35 cML_o8 rIL_o8 1239 37 0 24654117 1430656020 = (24654117, 1430656020) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 219 69 68 30 288 8 = (24654117, 1430656020) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 69 + 288 = 40 + 317 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 317 = 40 + 277 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 277 = 40 + 237 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 237 = 40 + 197 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 197 = 40 + 157 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 157 = 40 + 117 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 117 = 40 + 77 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 77 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  exact hPK_o8_8
private theorem row_o8_ok : rowCheck win3.lo win3.hi 1 (win3.ones 8) = true := by
  change rowCheck 2801 3000 1 ⟨161, 219, 69, 68, 30, 8, 28980⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Window 3, h0
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 55, 60, 64, 67, 69]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69]
private theorem hMF_h0 : cFastB 15 15 6 64 15 15 = 70 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 70 = 8 := by decide +kernel
private theorem hML_h0 : buildCMid 15 15 6 64 (nmin (49 + 1) 15) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 70 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 49 15 15 6 = (2975, 83615, 28000) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 36 15 15 6 50 0 0 = 31933 := by decide +kernel
private theorem hTR_h0 : triRankFastB 36 49 15 15 6 = 31933 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 49 15 15 6 64 1 8 cML_h0 rIL_h0 70 40 39 0 0 = (66178, 653694) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 49 15 15 6 64 1 8 cML_h0 rIL_h0 70 39 0 66178 653694 = (76510, 981611) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 49 15 15 6 64 1 = (76510, 981611) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 15 + 64 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  exact hPK_h0_1
private theorem row_h0_ok : rowCheck win3.lo win3.hi 2 (win3.h0) = true := by
  change rowCheck 2801 3000 2 ⟨36, 49, 15, 15, 6, 1, 70⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Window 3, h1
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 296, 312, 327, 341, 354, 366, 377, 387, 396, 404, 411, 417, 422, 426, 429, 431]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416]
private theorem hMF_h1 : cFastB 40 40 17 168 40 40 = 432 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 432 = 20 := by decide +kernel
private theorem hML_h1 : buildCMid 40 40 17 168 (nmin (128 + 1) 40) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 12 432 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 128 40 40 17 = (47088, 3468348, 1204059) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 94 40 40 17 80 49 0 = 526272 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 94 40 40 17 49 0 526272 = 1294116 := by decide +kernel
private theorem hTR_h1 : triRankFastB 94 128 40 40 17 = 1294116 := by
  apply triRankFastB_of_chunk
  rw [show 128 + 1 = 80 + 49 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  exact hTR_h1_1
private theorem hPK_h1_0 : pluckerChunk 128 40 40 17 168 12 20 cML_h1 rIL_h1 432 40 168 0 0 = (584510, 9387343) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 128 40 40 17 168 12 20 cML_h1 rIL_h1 432 40 128 584510 9387343 = (1840878, 53022670) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 128 40 40 17 168 12 20 cML_h1 rIL_h1 432 40 88 1840878 53022670 = (2407334, 94184674) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 128 40 40 17 168 12 20 cML_h1 rIL_h1 432 40 48 2407334 94184674 = (2451432, 98775233) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 128 40 40 17 168 12 20 cML_h1 rIL_h1 432 40 8 2451432 98775233 = (2451432, 98775233) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 128 40 40 17 168 12 20 cML_h1 rIL_h1 432 8 0 2451432 98775233 = (2451432, 98775233) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 128 40 40 17 168 12 = (2451432, 98775233) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 40 + 168 = 40 + 168 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 168 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  exact hPK_h1_5
private theorem row_h1_ok : rowCheck win3.lo win3.hi 2 (win3.h1) = true := by
  change rowCheck 2801 3000 2 ⟨94, 128, 40, 40, 17, 12, 130⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win3_ok : windowCheck win3 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
