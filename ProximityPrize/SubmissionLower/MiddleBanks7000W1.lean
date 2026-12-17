import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win1.o0: S=105, D=143, w=44, t=44, u=21, g=0, A=40339
private def cML_o0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 318, 338, 357, 375, 392, 408, 423, 437, 450, 462, 473, 483, 492, 500, 507, 513, 518, 522, 525, 527]
private def rIL_o0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342, 361, 380, 400, 420, 441, 462, 484, 506]
private theorem hMF_o0 : cFastB 44 44 21 187 44 44 = 528 := by decide +kernel
private theorem hsB_o0 : Nat.sqrt 528 = 22 := by decide +kernel
private theorem hML_o0 : buildCMid 44 44 21 187 (nmin (143 + 1) 44) 0 = cML_o0 := by decide +kernel
private theorem hRL_o0 : buildRInf 0 528 200 1 = rIL_o0 := by decide +kernel
private theorem hTS_o0 : triStatsFast 143 44 44 21 = (64416, 5291044, 1830906) := by decide +kernel
private theorem hTR_o0_0 : triRankChunk 105 44 44 21 80 64 0 = 570692 := by decide +kernel
private theorem hTR_o0_1 : triRankChunk 105 44 44 21 64 0 570692 = 1979972 := by decide +kernel
private theorem hTR_o0 : triRankFastB 105 143 44 44 21 = 1979972 := by
  apply triRankFastB_of_chunk
  rw [show 143 + 1 = 80 + 64 by decide, triRankChunk_add, Nat.zero_add, hTR_o0_0]
  exact hTR_o0_1
private theorem hPK_o0_0 : pluckerChunk 143 44 44 21 187 0 22 cML_o0 rIL_o0 528 40 191 0 0 = (746501, 3005161) := by decide +kernel
private theorem hPK_o0_1 : pluckerChunk 143 44 44 21 187 0 22 cML_o0 rIL_o0 528 40 151 746501 3005161 = (2994330, 34758810) := by decide +kernel
private theorem hPK_o0_2 : pluckerChunk 143 44 44 21 187 0 22 cML_o0 rIL_o0 528 40 111 2994330 34758810 = (4528480, 107369584) := by decide +kernel
private theorem hPK_o0_3 : pluckerChunk 143 44 44 21 187 0 22 cML_o0 rIL_o0 528 40 71 4528480 107369584 = (5220120, 166090352) := by decide +kernel
private theorem hPK_o0_4 : pluckerChunk 143 44 44 21 187 0 22 cML_o0 rIL_o0 528 40 31 5220120 166090352 = (5291044, 174314180) := by decide +kernel
private theorem hPK_o0_5 : pluckerChunk 143 44 44 21 187 0 22 cML_o0 rIL_o0 528 31 0 5291044 174314180 = (5291044, 174314180) := by decide +kernel
private theorem hPK_o0 : pluckerUGFast 143 44 44 21 187 0 = (5291044, 174314180) := by
  apply pluckerUGFast_of_chunk hMF_o0 hsB_o0 hML_o0 hRL_o0
  rw [show 44 + 187 = 40 + 191 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_0]
  rw [show 191 = 40 + 151 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_1]
  rw [show 151 = 40 + 111 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_2]
  rw [show 111 = 40 + 71 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_3]
  rw [show 71 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_4]
  exact hPK_o0_5
private theorem row_o0_ok : rowCheck win1.lo win1.hi 1 (win1.ones 0) = true := by
  change rowCheck 1411 1580 1 ⟨105, 143, 44, 44, 21, 0, 40339⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win1.o1: S=110, D=150, w=47, t=47, u=22, g=1, A=107362
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 367, 388, 408, 427, 445, 462, 478, 493, 507, 520, 532, 543, 553, 562, 570, 577, 583, 588, 592, 595, 597]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597]
private theorem hMF_o1 : cFastB 47 47 22 197 47 47 = 598 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 598 = 24 := by decide +kernel
private theorem hML_o1 : buildCMid 47 47 22 197 (nmin (150 + 1) 47) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 598 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 150 47 47 22 = (76245, 6584279, 2312443) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 110 47 47 22 80 71 0 = 615516 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 110 47 47 22 71 0 615516 = 2442212 := by decide +kernel
private theorem hTR_o1 : triRankFastB 110 150 47 47 22 = 2442212 := by
  apply triRankFastB_of_chunk
  rw [show 150 + 1 = 80 + 71 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  exact hTR_o1_1
private theorem hPK_o1_0 : pluckerChunk 150 47 47 22 197 1 24 cML_o1 rIL_o1 598 40 204 0 0 = (782201, 3929196) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 150 47 47 22 197 1 24 cML_o1 rIL_o1 598 40 164 782201 3929196 = (3413715, 41871476) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 150 47 47 22 197 1 24 cML_o1 rIL_o1 598 40 124 3413715 41871476 = (5299223, 130132592) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 150 47 47 22 197 1 24 cML_o1 rIL_o1 598 40 84 5299223 130132592 = (6229008, 209035152) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 150 47 47 22 197 1 24 cML_o1 rIL_o1 598 40 44 6229008 209035152 = (6373254, 225933046) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 150 47 47 22 197 1 24 cML_o1 rIL_o1 598 40 4 6373254 225933046 = (6373254, 225933046) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 150 47 47 22 197 1 24 cML_o1 rIL_o1 598 4 0 6373254 225933046 = (6373254, 225933046) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 150 47 47 22 197 1 = (6373254, 225933046) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 47 + 197 = 40 + 204 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 204 = 40 + 164 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 164 = 40 + 124 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 124 = 40 + 84 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 84 = 40 + 44 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 44 = 40 + 4 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win1.lo win1.hi 1 (win1.ones 1) = true := by
  change rowCheck 1411 1580 1 ⟨110, 150, 47, 47, 22, 1, 107362⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win1.o2: S=116, D=158, w=50, t=50, u=23, g=2, A=40339
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 419, 441, 462, 482, 501, 519, 536, 552, 567, 581, 594, 606, 617, 627, 636, 644, 651, 657, 662, 666, 669, 671]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667]
private theorem hMF_o2 : cFastB 50 50 23 208 50 50 = 672 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 672 = 25 := by decide +kernel
private theorem hML_o2 : buildCMid 50 50 23 208 (nmin (158 + 1) 50) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 672 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 158 50 50 23 = (90048, 8201368, 2902504) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 116 50 50 23 80 79 0 = 660612 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 116 50 50 23 79 0 660612 = 3039807 := by decide +kernel
private theorem hTR_o2 : triRankFastB 116 158 50 50 23 = 3039807 := by
  apply triRankFastB_of_chunk
  rw [show 158 + 1 = 80 + 79 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  exact hTR_o2_1
private theorem hPK_o2_0 : pluckerChunk 158 50 50 23 208 2 25 cML_o2 rIL_o2 672 40 218 0 0 = (823851, 4960170) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 158 50 50 23 208 2 25 cML_o2 rIL_o2 672 40 178 823851 4960170 = (3882610, 49985136) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 158 50 50 23 208 2 25 cML_o2 rIL_o2 672 40 138 3882610 49985136 = (6198690, 156888806) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 158 50 50 23 208 2 25 cML_o2 rIL_o2 672 40 98 6198690 156888806 = (7440946, 261989614) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 158 50 50 23 208 2 25 cML_o2 rIL_o2 672 40 58 7440946 261989614 = (7718816, 294939711) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 158 50 50 23 208 2 25 cML_o2 rIL_o2 672 40 18 7718816 294939711 = (7718949, 294960130) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 158 50 50 23 208 2 25 cML_o2 rIL_o2 672 18 0 7718949 294960130 = (7718949, 294960130) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 158 50 50 23 208 2 = (7718949, 294960130) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 50 + 208 = 40 + 218 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 218 = 40 + 178 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 178 = 40 + 138 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 138 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  exact hPK_o2_6
private theorem row_o2_ok : rowCheck win1.lo win1.hi 1 (win1.ones 2) = true := by
  change rowCheck 1411 1580 1 ⟨116, 158, 50, 50, 23, 2, 40339⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win1.o3: S=133, D=181, w=57, t=57, u=26, g=3, A=951
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 539, 564, 588, 611, 633, 654, 674, 693, 711, 728, 744, 759, 773, 786, 798, 809, 819, 828, 836, 843, 849, 854, 858, 861, 863]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852]
private theorem hMF_o3 : cFastB 57 57 26 238 57 57 = 864 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 864 = 29 := by decide +kernel
private theorem hML_o3 : buildCMid 57 57 26 238 (nmin (181 + 1) 57) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 864 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 181 57 57 26 = (132624, 13829328, 4874958) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 133 57 57 26 80 102 0 = 733260 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 133 57 57 26 80 22 733260 = 4901005 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 133 57 57 26 22 0 4901005 = 5138319 := by decide +kernel
private theorem hTR_o3 : triRankFastB 133 181 57 57 26 = 5138319 := by
  apply triRankFastB_of_chunk
  rw [show 181 + 1 = 80 + 102 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 102 = 80 + 22 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 181 57 57 26 238 3 29 cML_o3 rIL_o3 864 40 255 0 0 = (954751, 6696779) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 181 57 57 26 238 3 29 cML_o3 rIL_o3 864 40 215 954751 6696779 = (5270552, 66224797) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 181 57 57 26 238 3 29 cML_o3 rIL_o3 864 40 175 5270552 66224797 = (9105859, 224664483) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 181 57 57 26 238 3 29 cML_o3 rIL_o3 864 40 135 9105859 224664483 = (11570379, 422096643) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 181 57 57 26 238 3 29 cML_o3 rIL_o3 864 40 95 11570379 422096643 = (12662295, 550571341) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 181 57 57 26 238 3 29 cML_o3 rIL_o3 864 40 55 12662295 550571341 = (12783565, 568741397) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 181 57 57 26 238 3 29 cML_o3 rIL_o3 864 40 15 12783565 568741397 = (12783565, 568741397) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 181 57 57 26 238 3 29 cML_o3 rIL_o3 864 15 0 12783565 568741397 = (12783565, 568741397) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 181 57 57 26 238 3 = (12783565, 568741397) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 57 + 238 = 40 + 255 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 255 = 40 + 215 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 215 = 40 + 175 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 175 = 40 + 135 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 135 = 40 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 95 = 40 + 55 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 55 = 40 + 15 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  exact hPK_o3_7
private theorem row_o3_ok : rowCheck win1.lo win1.hi 1 (win1.ones 3) = true := by
  change rowCheck 1411 1580 1 ⟨133, 181, 57, 57, 26, 3, 951⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win1.o4: S=138, D=188, w=59, t=59, u=28, g=4, A=1091
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 550, 577, 603, 628, 652, 675, 697, 718, 738, 757, 775, 792, 808, 823, 837, 850, 862, 873, 883, 892, 900, 907, 913, 918, 922, 925, 927]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900]
private theorem hMF_o4 : cFastB 59 59 28 247 59 59 = 928 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 928 = 30 := by decide +kernel
private theorem hML_o4 : buildCMid 59 59 28 247 (nmin (188 + 1) 59) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 928 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 188 59 59 28 = (148016, 16024704, 5647054) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 138 59 59 28 80 109 0 = 749130 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 138 59 59 28 80 29 749130 = 5417824 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 138 59 59 28 29 0 5417824 = 5943739 := by decide +kernel
private theorem hTR_o4 : triRankFastB 138 188 59 59 28 = 5943739 := by
  apply triRankFastB_of_chunk
  rw [show 188 + 1 = 80 + 109 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 109 = 80 + 29 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 188 59 59 28 247 4 30 cML_o4 rIL_o4 928 40 266 0 0 = (990451, 7936164) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 188 59 59 28 247 4 30 cML_o4 rIL_o4 928 40 226 990451 7936164 = (5684659, 75756050) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 188 59 59 28 247 4 30 cML_o4 rIL_o4 928 40 186 5684659 75756050 = (10026675, 255559370) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 188 59 59 28 247 4 30 cML_o4 rIL_o4 928 40 146 10026675 255559370 = (12898555, 485999930) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 188 59 59 28 247 4 30 cML_o4 rIL_o4 928 40 106 12898555 485999930 = (14289016, 650450389) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 188 59 59 28 247 4 30 cML_o4 rIL_o4 928 40 66 14289016 650450389 = (14509603, 683853977) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 188 59 59 28 247 4 30 cML_o4 rIL_o4 928 40 26 14509603 683853977 = (14509603, 683853977) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 188 59 59 28 247 4 30 cML_o4 rIL_o4 928 26 0 14509603 683853977 = (14509603, 683853977) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 188 59 59 28 247 4 = (14509603, 683853977) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 59 + 247 = 40 + 266 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 266 = 40 + 226 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 226 = 40 + 186 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 186 = 40 + 146 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 146 = 40 + 106 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 106 = 40 + 66 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 66 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  exact hPK_o4_7
private theorem row_o4_ok : rowCheck win1.lo win1.hi 1 (win1.ones 4) = true := by
  change rowCheck 1411 1580 1 ⟨138, 188, 59, 59, 28, 4, 1091⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win1.o5: S=142, D=193, w=62, t=62, u=28, g=5, A=1185
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 609, 637, 664, 690, 715, 739, 762, 784, 805, 825, 844, 862, 879, 895, 910, 924, 937, 949, 960, 970, 979, 987, 994, 1000, 1005, 1009, 1012, 1014]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011]
private theorem hMF_o5 : cFastB 62 62 28 255 62 62 = 1015 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1015 = 31 := by decide +kernel
private theorem hML_o5 : buildCMid 62 62 28 255 (nmin (193 + 1) 62) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1015 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 193 62 62 28 = (165445, 18442550, 6608665) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 142 62 62 28 80 114 0 = 822226 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 142 62 62 28 80 34 822226 = 5995280 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 142 62 62 28 34 0 5995280 = 6828595 := by decide +kernel
private theorem hTR_o5 : triRankFastB 142 193 62 62 28 = 6828595 := by
  apply triRankFastB_of_chunk
  rw [show 193 + 1 = 80 + 114 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 114 = 80 + 34 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 193 62 62 28 255 5 31 cML_o5 rIL_o5 1015 40 277 0 0 = (1014251, 9140171) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 193 62 62 28 255 5 31 cML_o5 rIL_o5 1015 40 237 1014251 9140171 = (6072324, 84788533) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 193 62 62 28 255 5 31 cML_o5 rIL_o5 1015 40 197 6072324 84788533 = (10999735, 285023682) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 193 62 62 28 255 5 31 cML_o5 rIL_o5 1015 40 157 10999735 285023682 = (14326315, 548889762) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 193 62 62 28 255 5 31 cML_o5 rIL_o5 1015 40 117 14326315 548889762 = (16030121, 749382316) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 193 62 62 28 255 5 31 cML_o5 rIL_o5 1015 40 77 16030121 749382316 = (16369871, 800992193) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 193 62 62 28 255 5 31 cML_o5 rIL_o5 1015 40 37 16369871 800992193 = (16369915, 801000548) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 193 62 62 28 255 5 31 cML_o5 rIL_o5 1015 37 0 16369915 801000548 = (16369915, 801000548) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 193 62 62 28 255 5 = (16369915, 801000548) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 62 + 255 = 40 + 277 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 277 = 40 + 237 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 237 = 40 + 197 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 197 = 40 + 157 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 157 = 40 + 117 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 117 = 40 + 77 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 77 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  exact hPK_o5_7
private theorem row_o5_ok : rowCheck win1.lo win1.hi 1 (win1.ones 5) = true := by
  change rowCheck 1411 1580 1 ⟨142, 193, 62, 62, 28, 5, 1185⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win1.o6: S=147, D=200, w=64, t=64, u=30, g=6, A=1252
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 650, 679, 707, 734, 760, 785, 809, 832, 854, 875, 895, 914, 932, 949, 965, 980, 994, 1007, 1019, 1030, 1040, 1049, 1057, 1064, 1070, 1075, 1079, 1082, 1084]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059]
private theorem hMF_o6 : cFastB 64 64 30 264 64 64 = 1085 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1085 = 32 := by decide +kernel
private theorem hML_o6 : buildCMid 64 64 30 264 (nmin (200 + 1) 64) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1085 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 200 64 64 30 = (183365, 21171605, 7582445) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 147 64 64 30 80 121 0 = 838550 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 147 64 64 30 80 41 838550 = 6413220 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 147 64 64 30 41 0 6413220 = 7827020 := by decide +kernel
private theorem hTR_o6 : triRankFastB 147 200 64 64 30 = 7827020 := by
  apply triRankFastB_of_chunk
  rw [show 200 + 1 = 80 + 121 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 121 = 80 + 41 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 200 64 64 30 264 6 32 cML_o6 rIL_o6 1085 40 288 0 0 = (1049951, 10510456) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 200 64 64 30 264 6 32 cML_o6 rIL_o6 1085 40 248 1049951 10510456 = (6486987, 95357569) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 200 64 64 30 264 6 32 cML_o6 rIL_o6 1085 40 208 6486987 95357569 = (12021297, 319896458) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 200 64 64 30 264 6 32 cML_o6 rIL_o6 1085 40 168 12021297 319896458 = (15848237, 623095578) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 200 64 64 30 264 6 32 cML_o6 rIL_o6 1085 40 128 15848237 623095578 = (17939258, 869637298) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 200 64 64 30 264 6 32 cML_o6 rIL_o6 1085 40 88 17939258 869637298 = (18472688, 951393693) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 200 64 64 30 264 6 32 cML_o6 rIL_o6 1085 40 48 18472688 951393693 = (18476350, 952081231) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 200 64 64 30 264 6 32 cML_o6 rIL_o6 1085 40 8 18476350 952081231 = (18476350, 952081231) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 200 64 64 30 264 6 32 cML_o6 rIL_o6 1085 8 0 18476350 952081231 = (18476350, 952081231) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 200 64 64 30 264 6 = (18476350, 952081231) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 64 + 264 = 40 + 288 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 288 = 40 + 248 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 248 = 40 + 208 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 208 = 40 + 168 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 168 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  exact hPK_o6_8
private theorem row_o6_ok : rowCheck win1.lo win1.hi 1 (win1.ones 6) = true := by
  change rowCheck 1411 1580 1 ⟨147, 200, 64, 64, 30, 6, 1252⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win1.o7: S=159, D=218, w=64, t=64, u=28, g=7, A=29596
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 609, 638, 667, 695, 722, 748, 773, 797, 820, 842, 863, 883, 902, 920, 937, 953, 968, 982, 995, 1007, 1018, 1028, 1037, 1045, 1052, 1058, 1063, 1067, 1070, 1072]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072]
private theorem hMF_o7 : cFastB 64 64 28 282 64 64 = 1073 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1073 = 32 := by decide +kernel
private theorem hML_o7 : buildCMid 64 64 28 282 (nmin (218 + 1) 64) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1073 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 218 64 64 28 = (200651, 24982659, 8273294) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 159 64 64 28 80 139 0 = 652939 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 159 64 64 28 80 59 652939 = 5901378 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 159 64 64 28 59 0 5901378 = 9306253 := by decide +kernel
private theorem hTR_o7 : triRankFastB 159 218 64 64 28 = 9306253 := by
  apply triRankFastB_of_chunk
  rw [show 218 + 1 = 80 + 139 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 139 = 80 + 59 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  exact hTR_o7_2
private theorem hPK_o7_0 : pluckerChunk 218 64 64 28 282 7 32 cML_o7 rIL_o7 1073 40 306 0 0 = (1151101, 12670320) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 218 64 64 28 282 7 32 cML_o7 rIL_o7 1073 40 266 1151101 12670320 = (7134355, 113248933) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 218 64 64 28 282 7 32 cML_o7 rIL_o7 1073 40 226 7134355 113248933 = (13290457, 376564534) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 218 64 64 28 282 7 32 cML_o7 rIL_o7 1073 40 186 13290457 376564534 = (17751157, 741383374) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 218 64 64 28 282 7 32 cML_o7 rIL_o7 1073 40 146 17751157 741383374 = (20495057, 1073344614) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 218 64 64 28 282 7 32 cML_o7 rIL_o7 1073 40 106 20495057 1073344614 = (21557507, 1241403393) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 218 64 64 28 282 7 32 cML_o7 rIL_o7 1073 40 66 21557507 1241403393 = (21629143, 1255074606) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 218 64 64 28 282 7 32 cML_o7 rIL_o7 1073 40 26 21629143 1255074606 = (21629143, 1255074606) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 218 64 64 28 282 7 32 cML_o7 rIL_o7 1073 26 0 21629143 1255074606 = (21629143, 1255074606) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 218 64 64 28 282 7 = (21629143, 1255074606) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 64 + 282 = 40 + 306 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 306 = 40 + 266 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 266 = 40 + 226 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 226 = 40 + 186 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 186 = 40 + 146 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 146 = 40 + 106 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 106 = 40 + 66 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 66 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  exact hPK_o7_8
private theorem row_o7_ok : rowCheck win1.lo win1.hi 1 (win1.ones 7) = true := by
  change rowCheck 1411 1580 1 ⟨159, 218, 64, 64, 28, 7, 29596⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win1.o8: S=153, D=207, w=70, t=70, u=30, g=8, A=7781
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 682, 713, 744, 775, 806, 836, 865, 893, 920, 946, 971, 995, 1018, 1040, 1061, 1081, 1100, 1118, 1135, 1151, 1166, 1180, 1193, 1205, 1216, 1226, 1235, 1243, 1250, 1256, 1261, 1265, 1268, 1270]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261]
private theorem hMF_o8 : cFastB 70 70 30 277 70 70 = 1271 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1271 = 35 := by decide +kernel
private theorem hML_o8 : buildCMid 70 70 30 277 (nmin (207 + 1) 70) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1271 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 207 70 70 30 = (219883, 26466033, 9856450) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 153 70 70 30 80 128 0 = 1033368 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 153 70 70 30 80 48 1033368 = 7555666 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 153 70 70 30 48 0 7555666 = 9747946 := by decide +kernel
private theorem hTR_o8 : triRankFastB 153 207 70 70 30 = 9747946 := by
  apply triRankFastB_of_chunk
  rw [show 207 + 1 = 80 + 128 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 128 = 80 + 48 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  exact hTR_o8_2
private theorem hPK_o8_0 : pluckerChunk 207 70 70 30 277 8 35 cML_o8 rIL_o8 1271 40 307 0 0 = (1079701, 12966553) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 207 70 70 30 277 8 35 cML_o8 rIL_o8 1271 40 267 1079701 12966553 = (7044408, 113348518) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 207 70 70 30 277 8 35 cML_o8 rIL_o8 1271 40 227 7044408 113348518 = (13823791, 377557367) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 207 70 70 30 277 8 35 cML_o8 rIL_o8 1271 40 187 13823791 377557367 = (18629411, 748038087) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 207 70 70 30 277 8 35 cML_o8 rIL_o8 1271 40 147 18629411 748038087 = (21401431, 1069811607) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 207 70 70 30 277 8 35 cML_o8 rIL_o8 1271 40 107 21401431 1069811607 = (22270085, 1202409584) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 207 70 70 30 277 8 35 cML_o8 rIL_o8 1271 40 67 22270085 1202409584 = (22295261, 1207100441) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 207 70 70 30 277 8 35 cML_o8 rIL_o8 1271 40 27 22295261 1207100441 = (22295261, 1207100441) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 207 70 70 30 277 8 35 cML_o8 rIL_o8 1271 27 0 22295261 1207100441 = (22295261, 1207100441) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 207 70 70 30 277 8 = (22295261, 1207100441) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 70 + 277 = 40 + 307 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 307 = 40 + 267 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 267 = 40 + 227 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 227 = 40 + 187 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 187 = 40 + 147 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 147 = 40 + 107 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 107 = 40 + 67 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 67 = 40 + 27 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  exact hPK_o8_8
private theorem row_o8_ok : rowCheck win1.lo win1.hi 1 (win1.ones 8) = true := by
  change rowCheck 1411 1580 1 ⟨153, 207, 70, 70, 30, 8, 7781⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win1.o9: S=127, D=173, w=55, t=55, u=26, g=1, A=524
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 485, 510, 534, 557, 579, 600, 620, 639, 657, 674, 690, 705, 719, 732, 744, 755, 765, 774, 782, 789, 795, 800, 804, 807, 809]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809]
private theorem hMF_o9 : cFastB 55 55 26 228 55 55 = 810 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 810 = 28 := by decide +kernel
private theorem hML_o9 : buildCMid 55 55 26 228 (nmin (173 + 1) 55) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 810 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 173 55 55 26 = (118665, 11841255, 4216176) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 127 55 55 26 80 94 0 = 723764 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 127 55 55 26 80 14 723764 = 4312690 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 127 55 55 26 14 0 4312690 = 4378350 := by decide +kernel
private theorem hTR_o9 : triRankFastB 127 173 55 55 26 = 4378350 := by
  apply triRankFastB_of_chunk
  rw [show 173 + 1 = 80 + 94 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 94 = 80 + 14 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 173 55 55 26 228 1 28 cML_o9 rIL_o9 810 40 243 0 0 = (919051, 4609743) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 173 55 55 26 228 1 28 cML_o9 rIL_o9 810 40 203 919051 4609743 = (4902738, 51334613) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 173 55 55 26 228 1 28 cML_o9 rIL_o9 810 40 163 4902738 51334613 = (8361342, 184357791) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 173 55 55 26 228 1 28 cML_o9 rIL_o9 810 40 123 8361342 184357791 = (10537182, 352016811) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 173 55 55 26 228 1 28 cML_o9 rIL_o9 810 40 83 10537182 352016811 = (11434963, 454498148) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 173 55 55 26 228 1 28 cML_o9 rIL_o9 810 40 43 11434963 454498148 = (11509128, 465301764) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 173 55 55 26 228 1 28 cML_o9 rIL_o9 810 40 3 11509128 465301764 = (11509128, 465301764) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 173 55 55 26 228 1 28 cML_o9 rIL_o9 810 3 0 11509128 465301764 = (11509128, 465301764) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 173 55 55 26 228 1 = (11509128, 465301764) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 55 + 228 = 40 + 243 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 243 = 40 + 203 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 203 = 40 + 163 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 163 = 40 + 123 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 123 = 40 + 83 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 83 = 40 + 43 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 43 = 40 + 3 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  exact hPK_o9_7
private theorem row_o9_ok : rowCheck win1.lo win1.hi 1 (win1.ones 9) = true := by
  change rowCheck 1411 1580 1 ⟨127, 173, 55, 55, 26, 1, 524⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win1.h0: S=59, D=80, w=25, t=25, u=11, g=1, A=84
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 125, 135, 144, 152, 159, 165, 170, 174, 177, 179]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179]
private theorem hMF_h0 : cFastB 25 25 11 105 25 25 = 180 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 180 = 13 := by decide +kernel
private theorem hML_h0 : buildCMid 25 25 11 105 (nmin (80 + 1) 25) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 180 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 80 25 25 11 = (12330, 567510, 196844) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 59 25 25 11 80 1 0 = 215055 := by decide +kernel
private theorem hTR_h0_1 : triRankChunk 59 25 25 11 1 0 215055 = 215114 := by decide +kernel
private theorem hTR_h0 : triRankFastB 59 80 25 25 11 = 215114 := by
  apply triRankFastB_of_chunk
  rw [show 80 + 1 = 80 + 1 by decide, triRankChunk_add, Nat.zero_add, hTR_h0_0]
  exact hTR_h0_1
private theorem hPK_h0_0 : pluckerChunk 80 25 25 11 105 1 13 cML_h0 rIL_h0 180 40 90 0 0 = (266830, 1802709) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 80 25 25 11 105 1 13 cML_h0 rIL_h0 180 40 50 266830 1802709 = (513764, 9269756) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 80 25 25 11 105 1 13 cML_h0 rIL_h0 180 40 10 513764 9269756 = (535512, 10574989) := by decide +kernel
private theorem hPK_h0_3 : pluckerChunk 80 25 25 11 105 1 13 cML_h0 rIL_h0 180 10 0 535512 10574989 = (535512, 10574989) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 80 25 25 11 105 1 = (535512, 10574989) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 25 + 105 = 40 + 90 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 90 = 40 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  rw [show 50 = 40 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_2]
  exact hPK_h0_3
private theorem row_h0_ok : rowCheck win1.lo win1.hi 2 (win1.h0) = true := by
  change rowCheck 1411 1580 2 ⟨59, 80, 25, 25, 11, 1, 84⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win1.h1: S=119, D=162, w=52, t=52, u=24, g=17, A=161
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 449, 472, 494, 515, 535, 554, 572, 589, 605, 620, 634, 647, 659, 670, 680, 689, 697, 704, 710, 715, 719, 722, 724]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441, 471, 502, 533, 565, 597, 630, 663, 697]
private theorem hMF_h1 : cFastB 52 52 24 214 52 52 = 725 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 725 = 26 := by decide +kernel
private theorem hML_h1 : buildCMid 52 52 24 214 (nmin (162 + 1) 52) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 17 725 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 162 52 52 24 = (99325, 9292325, 3329700) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 119 52 52 24 80 83 0 = 701216 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 119 52 52 24 80 3 701216 = 3431666 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 119 52 52 24 3 0 3431666 = 3432841 := by decide +kernel
private theorem hTR_h1 : triRankFastB 119 162 52 52 24 = 3432841 := by
  apply triRankFastB_of_chunk
  rw [show 162 + 1 = 80 + 83 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  rw [show 83 = 80 + 3 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_1]
  exact hTR_h1_2
private theorem hPK_h1_0 : pluckerChunk 162 52 52 24 214 17 26 cML_h1 rIL_h1 725 40 226 0 0 = (758401, 15945256) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 162 52 52 24 214 17 26 cML_h1 rIL_h1 725 40 186 758401 15945256 = (3592586, 108250660) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 162 52 52 24 214 17 26 cML_h1 rIL_h1 725 40 146 3592586 108250660 = (5520246, 241164940) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 162 52 52 24 214 17 26 cML_h1 rIL_h1 725 40 106 5520246 241164940 = (6291070, 323352772) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 162 52 52 24 214 17 26 cML_h1 rIL_h1 725 40 66 6291070 323352772 = (6326643, 328311686) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 162 52 52 24 214 17 26 cML_h1 rIL_h1 725 40 26 6326643 328311686 = (6326643, 328311686) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 162 52 52 24 214 17 26 cML_h1 rIL_h1 725 26 0 6326643 328311686 = (6326643, 328311686) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 162 52 52 24 214 17 = (6326643, 328311686) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 52 + 214 = 40 + 226 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 226 = 40 + 186 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 186 = 40 + 146 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 146 = 40 + 106 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 106 = 40 + 66 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 66 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  exact hPK_h1_6
private theorem row_h1_ok : rowCheck win1.lo win1.hi 2 (win1.h1) = true := by
  change rowCheck 1411 1580 2 ⟨119, 162, 52, 52, 24, 17, 161⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win1_ok : windowCheck win1 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
