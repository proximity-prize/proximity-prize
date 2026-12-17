import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win3.o0: S=88, D=120, w=37, t=36, u=16, g=0, A=17854
private def cML_o0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 254, 269, 283, 296, 308, 319, 329, 338, 346, 353, 359, 364, 368, 371]
private def rIL_o0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342, 361]
private theorem hMF_o0 : cFastB 37 36 16 157 36 37 = 373 := by decide +kernel
private theorem hsB_o0 : Nat.sqrt 373 = 19 := by decide +kernel
private theorem hML_o0 : buildCMid 37 36 16 157 (nmin (120 + 1) 36) 0 = cML_o0 := by decide +kernel
private theorem hRL_o0 : buildRInf 0 373 200 1 = rIL_o0 := by decide +kernel
private theorem hTS_o0 : triStatsFast 120 37 36 16 = (38251, 2636090, 905100) := by decide +kernel
private theorem hTR_o0_0 : triRankChunk 88 37 36 16 80 41 0 = 479436 := by decide +kernel
private theorem hTR_o0_1 : triRankChunk 88 37 36 16 41 0 479436 = 985634 := by decide +kernel
private theorem hTR_o0 : triRankFastB 88 120 37 36 16 = 985634 := by
  apply triRankFastB_of_chunk
  rw [show 120 + 1 = 80 + 41 by decide, triRankChunk_add, Nat.zero_add, hTR_o0_0]
  exact hTR_o0_1
private theorem hPK_o0_0 : pluckerChunk 120 37 36 16 157 0 19 cML_o0 rIL_o0 373 40 154 0 0 = (601301, 2460233) := by decide +kernel
private theorem hPK_o0_1 : pluckerChunk 120 37 36 16 157 0 19 cML_o0 rIL_o0 373 40 114 601301 2460233 = (1837704, 25437492) := by decide +kernel
private theorem hPK_o0_2 : pluckerChunk 120 37 36 16 157 0 19 cML_o0 rIL_o0 373 40 74 1837704 25437492 = (2505604, 61897652) := by decide +kernel
private theorem hPK_o0_3 : pluckerChunk 120 37 36 16 157 0 19 cML_o0 rIL_o0 373 40 34 2505604 61897652 = (2635393, 73228173) := by decide +kernel
private theorem hPK_o0_4 : pluckerChunk 120 37 36 16 157 0 19 cML_o0 rIL_o0 373 34 0 2635393 73228173 = (2635393, 73228173) := by decide +kernel
private theorem hPK_o0 : pluckerUGFast 120 37 36 16 157 0 = (2635393, 73228173) := by
  apply pluckerUGFast_of_chunk hMF_o0 hsB_o0 hML_o0 hRL_o0
  rw [show 37 + 157 = 40 + 154 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_0]
  rw [show 154 = 40 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_1]
  rw [show 114 = 40 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_2]
  rw [show 74 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_3]
  exact hPK_o0_4
private theorem row_o0_ok : rowCheck win3.lo win3.hi 1 (win3.ones 0) = true := by
  change rowCheck 2801 3000 1 ⟨88, 120, 37, 36, 16, 0, 17854⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win3.o1: S=97, D=132, w=41, t=41, u=18, g=1, A=451249
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 303, 320, 336, 351, 365, 378, 390, 401, 411, 420, 428, 435, 441, 446, 450, 453, 455]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438]
private theorem hMF_o1 : cFastB 41 41 18 173 41 41 = 456 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 456 = 21 := by decide +kernel
private theorem hML_o1 : buildCMid 41 41 18 173 (nmin (132 + 1) 41) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 456 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 132 41 41 18 = (51300, 3893860, 1349570) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 97 41 41 18 80 53 0 = 538991 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 97 41 41 18 53 0 538991 = 1457071 := by decide +kernel
private theorem hTR_o1 : triRankFastB 97 132 41 41 18 = 1457071 := by
  apply triRankFastB_of_chunk
  rw [show 132 + 1 = 80 + 53 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  exact hTR_o1_1
private theorem hPK_o1_0 : pluckerChunk 132 41 41 18 173 1 21 cML_o1 rIL_o1 456 40 174 0 0 = (674760, 3396537) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 132 41 41 18 173 1 21 cML_o1 rIL_o1 456 40 134 674760 3396537 = (2387543, 33731206) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 132 41 41 18 173 1 21 cML_o1 rIL_o1 456 40 94 2387543 33731206 = (3422623, 88823406) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 132 41 41 18 173 1 21 cML_o1 rIL_o1 456 40 54 3422623 88823406 = (3748557, 117747022) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 132 41 41 18 173 1 21 cML_o1 rIL_o1 456 40 14 3748557 117747022 = (3752812, 118255407) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 132 41 41 18 173 1 21 cML_o1 rIL_o1 456 14 0 3752812 118255407 = (3752812, 118255407) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 132 41 41 18 173 1 = (3752812, 118255407) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 41 + 173 = 40 + 174 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 174 = 40 + 134 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 134 = 40 + 94 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 94 = 40 + 54 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 54 = 40 + 14 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  exact hPK_o1_5
private theorem row_o1_ok : rowCheck win3.lo win3.hi 1 (win3.ones 1) = true := by
  change rowCheck 2801 3000 1 ⟨97, 132, 41, 41, 18, 1, 451249⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win3.o2: S=110, D=150, w=46, t=44, u=20, g=2, A=57758
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 377, 396, 414, 431, 447, 462, 476, 489, 501, 512, 522, 531, 539, 546, 552, 557, 561]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543]
private theorem hMF_o2 : cFastB 46 44 20 196 44 46 = 564 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 564 = 23 := by decide +kernel
private theorem hML_o2 : buildCMid 46 44 20 196 (nmin (150 + 1) 44) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 564 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 150 46 44 20 = (72259, 6219270, 2128224) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 110 46 44 20 80 71 0 = 573980 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 110 46 44 20 71 0 573980 = 2325826 := by decide +kernel
private theorem hTR_o2 : triRankFastB 110 150 46 44 20 = 2325826 := by
  apply triRankFastB_of_chunk
  rw [show 150 + 1 = 80 + 71 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  exact hTR_o2_1
private theorem hPK_o2_0 : pluckerChunk 150 46 44 20 196 2 23 cML_o2 rIL_o2 564 40 202 0 0 = (776251, 4675858) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 150 46 44 20 196 2 23 cML_o2 rIL_o2 564 40 162 776251 4675858 = (3236830, 45726030) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 150 46 44 20 196 2 23 cML_o2 rIL_o2 564 40 122 3236830 45726030 = (4937119, 132169120) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 150 46 44 20 196 2 23 cML_o2 rIL_o2 564 40 82 4937119 132169120 = (5736005, 203033912) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 150 46 44 20 196 2 23 cML_o2 rIL_o2 564 40 42 5736005 203033912 = (5834490, 214889249) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 150 46 44 20 196 2 23 cML_o2 rIL_o2 564 40 2 5834490 214889249 = (5834490, 214889249) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 150 46 44 20 196 2 23 cML_o2 rIL_o2 564 2 0 5834490 214889249 = (5834490, 214889249) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 150 46 44 20 196 2 = (5834490, 214889249) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 46 + 196 = 40 + 202 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 202 = 40 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 162 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  exact hPK_o2_6
private theorem row_o2_ok : rowCheck win3.lo win3.hi 1 (win3.ones 2) = true := by
  change rowCheck 2801 3000 1 ⟨110, 150, 46, 44, 20, 2, 57758⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win3.o3: S=116, D=158, w=50, t=49, u=22, g=3, A=22913
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 436, 457, 477, 496, 514, 531, 547, 562, 576, 589, 601, 612, 622, 631, 639, 646, 652, 657, 661, 664]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658]
private theorem hMF_o3 : cFastB 50 49 22 208 49 50 = 666 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 666 = 25 := by decide +kernel
private theorem hML_o3 : buildCMid 50 49 22 208 (nmin (158 + 1) 49) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 666 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 158 50 49 22 = (89269, 8128732, 2864904) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 116 50 49 22 80 79 0 = 654347 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 116 50 49 22 79 0 654347 = 3014614 := by decide +kernel
private theorem hTR_o3 : triRankFastB 116 158 50 49 22 = 3014614 := by
  apply triRankFastB_of_chunk
  rw [show 158 + 1 = 80 + 79 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  exact hTR_o3_1
private theorem hPK_o3_0 : pluckerChunk 158 50 49 22 208 3 25 cML_o3 rIL_o3 666 40 218 0 0 = (817901, 5742532) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 158 50 49 22 208 3 25 cML_o3 rIL_o3 666 40 178 817901 5742532 = (3814178, 54469995) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 158 50 49 22 208 3 25 cML_o3 rIL_o3 666 40 138 3814178 54469995 = (6042423, 162984663) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 158 50 49 22 208 3 25 cML_o3 rIL_o3 666 40 98 6042423 162984663 = (7205742, 264307533) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 158 50 49 22 208 3 25 cML_o3 rIL_o3 666 40 58 7205742 264307533 = (7436262, 292108098) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 158 50 49 22 208 3 25 cML_o3 rIL_o3 666 40 18 7436262 292108098 = (7436262, 292108098) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 158 50 49 22 208 3 25 cML_o3 rIL_o3 666 18 0 7436262 292108098 = (7436262, 292108098) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 158 50 49 22 208 3 = (7436262, 292108098) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 50 + 208 = 40 + 218 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 218 = 40 + 178 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 178 = 40 + 138 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 138 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  exact hPK_o3_6
private theorem row_o3_ok : rowCheck win3.lo win3.hi 1 (win3.ones 3) = true := by
  change rowCheck 2801 3000 1 ⟨116, 158, 50, 49, 22, 3, 22913⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win3.o4: S=125, D=170, w=54, t=52, u=24, g=4, A=142876
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 475, 499, 522, 544, 565, 585, 604, 622, 639, 655, 670, 684, 697, 709, 720, 730, 739, 747, 754, 760, 765, 769]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754]
private theorem hMF_o4 : cFastB 54 52 24 224 52 54 = 772 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 772 = 27 := by decide +kernel
private theorem hML_o4 : buildCMid 54 52 24 224 (nmin (170 + 1) 52) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 772 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 170 54 52 24 = (111247, 10902032, 3856756) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 125 54 52 24 80 91 0 = 706752 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 125 54 52 24 80 11 706752 = 4019596 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 125 54 52 24 11 0 4019596 = 4053201 := by decide +kernel
private theorem hTR_o4 : triRankFastB 125 170 54 52 24 = 4053201 := by
  apply triRankFastB_of_chunk
  rw [show 170 + 1 = 80 + 91 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 91 = 80 + 11 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 170 54 52 24 224 4 27 cML_o4 rIL_o4 772 40 238 0 0 = (883351, 7082262) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 170 54 52 24 224 4 27 cML_o4 rIL_o4 772 40 198 883351 7082262 = (4534465, 65837603) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 170 54 52 24 224 4 27 cML_o4 rIL_o4 772 40 158 4534465 65837603 = (7494859, 204346297) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 170 54 52 24 224 4 27 cML_o4 rIL_o4 772 40 118 7494859 204346297 = (9222459, 352249597) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 170 54 52 24 224 4 27 cML_o4 rIL_o4 772 40 78 9222459 352249597 = (9766915, 418396461) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 170 54 52 24 224 4 27 cML_o4 rIL_o4 772 40 38 9766915 418396461 = (9778164, 420123077) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 170 54 52 24 224 4 27 cML_o4 rIL_o4 772 38 0 9778164 420123077 = (9778164, 420123077) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 170 54 52 24 224 4 = (9778164, 420123077) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 54 + 224 = 40 + 238 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 238 = 40 + 198 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 198 = 40 + 158 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 158 = 40 + 118 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 118 = 40 + 78 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 78 = 40 + 38 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  exact hPK_o4_6
private theorem row_o4_ok : rowCheck win3.lo win3.hi 1 (win3.ones 4) = true := by
  change rowCheck 2801 3000 1 ⟨125, 170, 54, 52, 24, 4, 142876⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win3.o5: S=136, D=185, w=58, t=57, u=24, g=5, A=250933
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 475, 500, 525, 550, 575, 599, 622, 644, 665, 685, 704, 722, 739, 755, 770, 784, 797, 809, 820, 830, 839, 847, 854, 860, 865, 869, 872]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855]
private theorem hMF_o5 : cFastB 58 57 24 243 57 58 = 874 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 874 = 29 := by decide +kernel
private theorem hML_o5 : buildCMid 58 57 24 243 (nmin (185 + 1) 57) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 874 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 185 58 57 24 = (137247, 14616198, 5082001) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 136 58 57 24 80 106 0 = 722938 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 136 58 57 24 80 26 722938 = 5063005 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 136 58 57 24 26 0 5063005 = 5447005 := by decide +kernel
private theorem hTR_o5 : triRankFastB 136 185 58 57 24 = 5447005 := by
  apply triRankFastB_of_chunk
  rw [show 185 + 1 = 80 + 106 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 106 = 80 + 26 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 185 58 57 24 243 5 29 cML_o5 rIL_o5 874 40 261 0 0 = (966651, 8713059) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 185 58 57 24 243 5 29 cML_o5 rIL_o5 874 40 221 966651 8713059 = (5344634, 79649553) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 185 58 57 24 243 5 29 cML_o5 rIL_o5 874 40 181 5344634 79649553 = (9219454, 254159987) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 185 58 57 24 243 5 29 cML_o5 rIL_o5 874 40 141 9219454 254159987 = (11702974, 462926367) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 185 58 57 24 243 5 29 cML_o5 rIL_o5 874 40 101 11702974 462926367 = (12796274, 596018031) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 185 58 57 24 243 5 29 cML_o5 rIL_o5 874 40 61 12796274 596018031 = (12911674, 613812790) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 185 58 57 24 243 5 29 cML_o5 rIL_o5 874 40 21 12911674 613812790 = (12911674, 613812790) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 185 58 57 24 243 5 29 cML_o5 rIL_o5 874 21 0 12911674 613812790 = (12911674, 613812790) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 185 58 57 24 243 5 = (12911674, 613812790) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 58 + 243 = 40 + 261 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 261 = 40 + 221 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 221 = 40 + 181 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 181 = 40 + 141 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 141 = 40 + 101 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 101 = 40 + 61 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 61 = 40 + 21 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  exact hPK_o5_7
private theorem row_o5_ok : rowCheck win3.lo win3.hi 1 (win3.ones 5) = true := by
  change rowCheck 2801 3000 1 ⟨136, 185, 58, 57, 24, 5, 250933⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win3.o6: S=143, D=194, w=61, t=59, u=27, g=6, A=608145
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 602, 629, 655, 680, 704, 727, 749, 770, 790, 809, 827, 844, 860, 875, 889, 902, 914, 925, 935, 944, 952, 959, 965, 970, 974]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961]
private theorem hMF_o6 : cFastB 61 59 27 255 59 61 = 977 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 977 = 31 := by decide +kernel
private theorem hML_o6 : buildCMid 61 59 27 255 (nmin (194 + 1) 59) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 977 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 194 61 59 27 = (160806, 17962495, 6303743) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 143 61 59 27 80 115 0 = 778636 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 143 61 59 27 80 35 778636 = 5826074 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 143 61 59 27 35 0 5826074 = 6729767 := by decide +kernel
private theorem hTR_o6 : triRankFastB 143 194 61 59 27 = 6729767 := by
  apply triRankFastB_of_chunk
  rw [show 194 + 1 = 80 + 115 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 115 = 80 + 35 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 194 61 59 27 255 6 31 cML_o6 rIL_o6 977 40 276 0 0 = (1014251, 10154422) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 194 61 59 27 255 6 31 cML_o6 rIL_o6 977 40 236 1014251 10154422 = (5961417, 91347734) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 194 61 59 27 255 6 31 cML_o6 rIL_o6 977 40 196 5961417 91347734 = (10641813, 296287470) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 194 61 59 27 255 6 31 cML_o6 rIL_o6 977 40 156 10641813 296287470 = (13771433, 555388530) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 194 61 59 27 255 6 31 cML_o6 rIL_o6 977 40 116 13771433 555388530 = (15339114, 745222378) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 194 61 59 27 255 6 31 cML_o6 rIL_o6 977 40 76 15339114 745222378 = (15619684, 788697999) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 194 61 59 27 255 6 31 cML_o6 rIL_o6 977 40 36 15619684 788697999 = (15619684, 788697999) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 194 61 59 27 255 6 31 cML_o6 rIL_o6 977 36 0 15619684 788697999 = (15619684, 788697999) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 194 61 59 27 255 6 = (15619684, 788697999) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 61 + 255 = 40 + 276 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 276 = 40 + 236 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 236 = 40 + 196 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 196 = 40 + 156 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 156 = 40 + 116 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 116 = 40 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 76 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  exact hPK_o6_7
private theorem row_o6_ok : rowCheck win3.lo win3.hi 1 (win3.ones 6) = true := by
  change rowCheck 2801 3000 1 ⟨143, 194, 61, 59, 27, 6, 608145⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win3.o7: S=151, D=206, w=65, t=63, u=28, g=7, A=151159
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 609, 638, 667, 696, 724, 751, 777, 802, 826, 849, 871, 892, 912, 931, 949, 966, 982, 997, 1011, 1024, 1036, 1047, 1057, 1066, 1074, 1081, 1087, 1092, 1096]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072]
private theorem hMF_o7 : cFastB 65 63 28 271 63 65 = 1099 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1099 = 33 := by decide +kernel
private theorem hML_o7 : buildCMid 65 63 28 271 (nmin (206 + 1) 63) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1099 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 206 65 63 28 = (191871, 22768977, 7996101) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 151 65 63 28 80 127 0 = 796282 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 151 65 63 28 80 47 796282 = 6403083 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 151 65 63 28 47 0 6403083 = 8407279 := by decide +kernel
private theorem hTR_o7 : triRankFastB 151 206 65 63 28 = 8407279 := by
  apply triRankFastB_of_chunk
  rw [show 206 + 1 = 80 + 127 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 127 = 80 + 47 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  exact hTR_o7_2
private theorem hPK_o7_0 : pluckerChunk 206 65 63 28 271 7 33 cML_o7 rIL_o7 1099 40 296 0 0 = (1079701, 11886852) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 206 65 63 28 271 7 33 cML_o7 rIL_o7 1099 40 256 1079701 11886852 = (6709144, 105595367) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 206 65 63 28 271 7 33 cML_o7 rIL_o7 1099 40 216 6709144 105595367 = (12504644, 348444105) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 206 65 63 28 271 7 33 cML_o7 rIL_o7 1099 40 176 12504644 348444105 = (16567304, 676373185) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 206 65 63 28 271 7 33 cML_o7 rIL_o7 1099 40 136 16567304 676373185 = (18871564, 951985465) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 206 65 63 28 271 7 33 cML_o7 rIL_o7 1099 40 96 18871564 951985465 = (19541674, 1056292180) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 206 65 63 28 271 7 33 cML_o7 rIL_o7 1099 40 56 19541674 1056292180 = (19553084, 1058452090) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 206 65 63 28 271 7 33 cML_o7 rIL_o7 1099 40 16 19553084 1058452090 = (19553084, 1058452090) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 206 65 63 28 271 7 33 cML_o7 rIL_o7 1099 16 0 19553084 1058452090 = (19553084, 1058452090) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 206 65 63 28 271 7 = (19553084, 1058452090) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 65 + 271 = 40 + 296 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 296 = 40 + 256 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 256 = 40 + 216 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 216 = 40 + 176 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 176 = 40 + 136 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 136 = 40 + 96 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 96 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  exact hPK_o7_8
private theorem row_o7_ok : rowCheck win3.lo win3.hi 1 (win3.ones 7) = true := by
  change rowCheck 2801 3000 1 ⟨151, 206, 65, 63, 28, 7, 151159⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win3.o8: S=158, D=215, w=68, t=67, u=30, g=8, A=32370
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 682, 713, 744, 774, 803, 831, 858, 884, 909, 933, 956, 978, 999, 1019, 1038, 1056, 1073, 1089, 1104, 1118, 1131, 1143, 1154, 1164, 1173, 1181, 1188, 1194, 1199, 1203, 1206]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188]
private theorem hMF_o8 : cFastB 68 67 30 283 67 68 = 1208 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1208 = 34 := by decide +kernel
private theorem hML_o8 : buildCMid 68 67 30 283 (nmin (215 + 1) 67) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1208 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 215 68 67 30 = (219890, 27248859, 9619218) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 158 68 67 30 80 136 0 = 850715 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 158 68 67 30 80 56 850715 = 6925426 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 158 68 67 30 56 0 6925426 = 10105356 := by decide +kernel
private theorem hTR_o8 : triRankFastB 158 215 68 67 30 = 10105356 := by
  apply triRankFastB_of_chunk
  rw [show 215 + 1 = 80 + 136 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 136 = 80 + 56 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  exact hTR_o8_2
private theorem hPK_o8_0 : pluckerChunk 215 68 67 30 283 8 34 cML_o8 rIL_o8 1208 40 311 0 0 = (1127301, 13536465) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 215 68 67 30 283 8 34 cML_o8 rIL_o8 1208 40 271 1127301 13536465 = (7282200, 118733675) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 215 68 67 30 283 8 34 cML_o8 rIL_o8 1208 40 231 7282200 118733675 = (14075853, 395316625) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 215 68 67 30 283 8 34 cML_o8 rIL_o8 1208 40 191 14075853 395316625 = (18977213, 783981825) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 215 68 67 30 283 8 34 cML_o8 rIL_o8 1208 40 151 18977213 783981825 = (21945773, 1135619825) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 215 68 67 30 283 8 34 cML_o8 rIL_o8 1208 40 111 21945773 1135619825 = (23040703, 1305940757) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 215 68 67 30 283 8 34 cML_o8 rIL_o8 1208 40 71 23040703 1305940757 = (23104679, 1318006581) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 215 68 67 30 283 8 34 cML_o8 rIL_o8 1208 40 31 23104679 1318006581 = (23104679, 1318006581) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 215 68 67 30 283 8 34 cML_o8 rIL_o8 1208 31 0 23104679 1318006581 = (23104679, 1318006581) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 215 68 67 30 283 8 = (23104679, 1318006581) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 68 + 283 = 40 + 311 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 311 = 40 + 271 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 271 = 40 + 231 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 231 = 40 + 191 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 191 = 40 + 151 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 151 = 40 + 111 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 111 = 40 + 71 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 71 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  exact hPK_o8_8
private theorem row_o8_ok : rowCheck win3.lo win3.hi 1 (win3.ones 8) = true := by
  change rowCheck 2801 3000 1 ⟨158, 215, 68, 67, 30, 8, 32370⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win3.h0: S=36, D=49, w=15, t=15, u=6, g=1, A=69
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
  change rowCheck 2801 3000 2 ⟨36, 49, 15, 15, 6, 1, 69⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win3.h1: S=94, D=128, w=40, t=40, u=17, g=12, A=129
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
  change rowCheck 2801 3000 2 ⟨94, 128, 40, 40, 17, 12, 129⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win3_ok : windowCheck win3 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
