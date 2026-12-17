import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win8.o0: S=97, D=132, w=41, t=40, u=18, g=0, A=26591
private def cML_o0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 303, 320, 336, 351, 365, 378, 390, 401, 411, 420, 428, 435, 441, 446, 450, 453]
private def rIL_o0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342, 361, 380, 400, 420, 441]
private theorem hMF_o0 : cFastB 41 40 18 173 40 41 = 455 := by decide +kernel
private theorem hsB_o0 : Nat.sqrt 455 = 21 := by decide +kernel
private theorem hML_o0 : buildCMid 41 40 18 173 (nmin (132 + 1) 40) 0 = cML_o0 := by decide +kernel
private theorem hRL_o0 : buildRInf 0 455 200 1 = rIL_o0 := by decide +kernel
private theorem hTS_o0 : triStatsFast 132 41 40 18 = (51208, 3885902, 1345798) := by decide +kernel
private theorem hTR_o0_0 : triRankChunk 97 41 40 18 80 53 0 = 537561 := by decide +kernel
private theorem hTR_o0_1 : triRankChunk 97 41 40 18 53 0 537561 = 1455035 := by decide +kernel
private theorem hTR_o0 : triRankFastB 97 132 41 40 18 = 1455035 := by
  apply triRankFastB_of_chunk
  rw [show 132 + 1 = 80 + 53 by decide, triRankChunk_add, Nat.zero_add, hTR_o0_0]
  exact hTR_o0_1
private theorem hPK_o0_0 : pluckerChunk 132 41 40 18 173 0 21 cML_o0 rIL_o0 455 40 174 0 0 = (680710, 2745092) := by decide +kernel
private theorem hPK_o0_1 : pluckerChunk 132 41 40 18 173 0 21 cML_o0 rIL_o0 455 40 134 680710 2745092 = (2426013, 30464613) := by decide +kernel
private theorem hPK_o0_2 : pluckerChunk 132 41 40 18 173 0 21 cML_o0 rIL_o0 455 40 94 2426013 30464613 = (3508073, 85267673) := by decide +kernel
private theorem hPK_o0_3 : pluckerChunk 132 41 40 18 173 0 21 cML_o0 rIL_o0 455 40 54 3508073 85267673 = (3876798, 117197544) := by decide +kernel
private theorem hPK_o0_4 : pluckerChunk 132 41 40 18 173 0 21 cML_o0 rIL_o0 455 40 14 3876798 117197544 = (3885135, 118172284) := by decide +kernel
private theorem hPK_o0_5 : pluckerChunk 132 41 40 18 173 0 21 cML_o0 rIL_o0 455 14 0 3885135 118172284 = (3885135, 118172284) := by decide +kernel
private theorem hPK_o0 : pluckerUGFast 132 41 40 18 173 0 = (3885135, 118172284) := by
  apply pluckerUGFast_of_chunk hMF_o0 hsB_o0 hML_o0 hRL_o0
  rw [show 41 + 173 = 40 + 174 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_0]
  rw [show 174 = 40 + 134 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_1]
  rw [show 134 = 40 + 94 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_2]
  rw [show 94 = 40 + 54 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_3]
  rw [show 54 = 40 + 14 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_4]
  exact hPK_o0_5
private theorem row_o0_ok : rowCheck win8.lo win8.hi 1 (win8.ones 0) = true := by
  change rowCheck 3201 3300 1 ⟨97, 132, 41, 40, 18, 0, 26591⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win8.o1: S=110, D=150, w=47, t=46, u=20, g=1, A=37194
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 378, 398, 417, 435, 452, 468, 483, 497, 510, 522, 533, 543, 552, 560, 567, 573, 578, 582, 585]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573]
private theorem hMF_o1 : cFastB 47 46 20 197 46 47 = 587 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 587 = 24 := by decide +kernel
private theorem hML_o1 : buildCMid 47 46 20 197 (nmin (150 + 1) 46) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 587 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 150 47 46 20 = (74866, 6463440, 2250330) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 110 47 46 20 80 71 0 = 603914 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 110 47 46 20 71 0 603914 = 2399319 := by decide +kernel
private theorem hTR_o1 : triRankFastB 110 150 47 46 20 = 2399319 := by
  apply triRankFastB_of_chunk
  rw [show 150 + 1 = 80 + 71 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  exact hTR_o1_1
private theorem hPK_o1_0 : pluckerChunk 150 47 46 20 197 1 24 cML_o1 rIL_o1 587 40 204 0 0 = (782201, 3929196) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 150 47 46 20 197 1 24 cML_o1 rIL_o1 587 40 164 782201 3929196 = (3366487, 41717762) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 150 47 46 20 197 1 24 cML_o1 rIL_o1 587 40 124 3366487 41717762 = (5210441, 128668288) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 150 47 46 20 197 1 24 cML_o1 rIL_o1 587 40 84 5210441 128668288 = (6116206, 205846117) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 150 47 46 20 197 1 24 cML_o1 rIL_o1 587 40 44 6116206 205846117 = (6253872, 222020146) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 150 47 46 20 197 1 24 cML_o1 rIL_o1 587 40 4 6253872 222020146 = (6253872, 222020146) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 150 47 46 20 197 1 24 cML_o1 rIL_o1 587 4 0 6253872 222020146 = (6253872, 222020146) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 150 47 46 20 197 1 = (6253872, 222020146) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 47 + 197 = 40 + 204 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 204 = 40 + 164 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 164 = 40 + 124 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 124 = 40 + 84 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 84 = 40 + 44 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 44 = 40 + 4 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win8.lo win8.hi 1 (win8.ones 1) = true := by
  change rowCheck 3201 3300 1 ⟨110, 150, 47, 46, 20, 1, 37194⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win8.o2: S=123, D=167, w=53, t=52, u=24, g=2, A=5464
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 474, 497, 519, 540, 560, 579, 597, 614, 630, 645, 659, 672, 684, 695, 705, 714, 722, 729, 735, 740, 744, 747]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747]
private theorem hMF_o2 : cFastB 53 52 24 220 52 53 = 749 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 749 = 27 := by decide +kernel
private theorem hML_o2 : buildCMid 53 52 24 220 (nmin (167 + 1) 52) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 749 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 167 53 52 24 = (106010, 10207350, 3616630) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 123 53 52 24 80 88 0 = 704892 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 123 53 52 24 80 8 704892 = 3794256 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 123 53 52 24 8 0 3794256 = 3808386 := by decide +kernel
private theorem hTR_o2 : triRankFastB 123 167 53 52 24 = 3808386 := by
  apply triRankFastB_of_chunk
  rw [show 167 + 1 = 80 + 88 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 88 = 80 + 8 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 167 53 52 24 220 2 27 cML_o2 rIL_o2 749 40 233 0 0 = (877401, 5280021) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 167 53 52 24 220 2 27 cML_o2 rIL_o2 749 40 193 877401 5280021 = (4445005, 54131769) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 167 53 52 24 220 2 27 cML_o2 rIL_o2 749 40 153 4445005 54131769 = (7349853, 179356031) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 167 53 52 24 220 2 27 cML_o2 rIL_o2 749 40 113 7349853 179356031 = (9060793, 319345651) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 167 53 52 24 220 2 27 cML_o2 rIL_o2 749 40 73 9060793 319345651 = (9620746, 385287030) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 167 53 52 24 220 2 27 cML_o2 rIL_o2 749 40 33 9620746 385287030 = (9635322, 387463388) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 167 53 52 24 220 2 27 cML_o2 rIL_o2 749 33 0 9635322 387463388 = (9635322, 387463388) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 167 53 52 24 220 2 = (9635322, 387463388) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 53 + 220 = 40 + 233 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 233 = 40 + 193 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 193 = 40 + 153 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 153 = 40 + 113 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 113 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  exact hPK_o2_6
private theorem row_o2_ok : rowCheck win8.lo win8.hi 1 (win8.ones 2) = true := by
  change rowCheck 3201 3300 1 ⟨123, 167, 53, 52, 24, 2, 5464⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win8.o3: S=138, D=188, w=59, t=58, u=25, g=3, A=5147
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 533, 559, 585, 610, 634, 657, 679, 700, 720, 739, 757, 774, 790, 805, 819, 832, 844, 855, 865, 874, 882, 889, 895, 900, 904, 907]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882]
private theorem hMF_o3 : cFastB 59 58 25 247 58 59 = 909 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 909 = 30 := by decide +kernel
private theorem hML_o3 : buildCMid 59 58 25 247 (nmin (188 + 1) 58) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 909 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 188 59 58 25 = (145015, 15696460, 5477875) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 138 59 58 25 80 109 0 = 733145 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 138 59 58 25 80 29 733145 = 5301076 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 138 59 58 25 29 0 5301076 = 5825886 := by decide +kernel
private theorem hTR_o3 : triRankFastB 138 188 59 58 25 = 5825886 := by
  apply triRankFastB_of_chunk
  rw [show 188 + 1 = 80 + 109 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 109 = 80 + 29 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 188 59 58 25 247 3 30 cML_o3 rIL_o3 909 40 266 0 0 = (996401, 6987202) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 188 59 58 25 247 3 30 cML_o3 rIL_o3 909 40 226 996401 6987202 = (5659043, 69592760) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 188 59 58 25 247 3 30 cML_o3 rIL_o3 909 40 186 5659043 69592760 = (9977615, 240986710) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 188 59 58 25 247 3 30 cML_o3 rIL_o3 909 40 146 9977615 240986710 = (12860635, 466967510) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 188 59 58 25 247 3 30 cML_o3 rIL_o3 909 40 106 12860635 466967510 = (14291704, 633731648) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 188 59 58 25 247 3 30 cML_o3 rIL_o3 909 40 66 14291704 633731648 = (14542561, 671369921) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 188 59 58 25 247 3 30 cML_o3 rIL_o3 909 40 26 14542561 671369921 = (14542561, 671369921) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 188 59 58 25 247 3 30 cML_o3 rIL_o3 909 26 0 14542561 671369921 = (14542561, 671369921) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 188 59 58 25 247 3 = (14542561, 671369921) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 59 + 247 = 40 + 266 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 266 = 40 + 226 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 226 = 40 + 186 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 186 = 40 + 146 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 146 = 40 + 106 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 106 = 40 + 66 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 66 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  exact hPK_o3_7
private theorem row_o3_ok : rowCheck win8.lo win8.hi 1 (win8.ones 3) = true := by
  change rowCheck 3201 3300 1 ⟨138, 188, 59, 58, 25, 3, 5147⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win8.o4: S=149, D=203, w=64, t=63, u=27, g=4, A=6213
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 602, 630, 658, 686, 713, 739, 764, 788, 811, 833, 854, 874, 893, 911, 928, 944, 959, 973, 986, 998, 1009, 1019, 1028, 1036, 1043, 1049, 1054, 1058, 1061]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059]
private theorem hMF_o4 : cFastB 64 63 27 267 63 64 = 1063 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1063 = 32 := by decide +kernel
private theorem hML_o4 : buildCMid 64 63 27 267 (nmin (203 + 1) 63) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1063 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 203 64 63 27 = (182868, 21386064, 7492044) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 149 64 63 27 80 124 0 = 789683 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 149 64 63 27 80 44 789683 = 6244266 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 149 64 63 27 44 0 6244266 = 7920969 := by decide +kernel
private theorem hTR_o4 : triRankFastB 149 203 64 63 27 = 7920969 := by
  apply triRankFastB_of_chunk
  rw [show 203 + 1 = 80 + 124 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 124 = 80 + 44 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 203 64 63 27 267 4 32 cML_o4 rIL_o4 1063 40 291 0 0 = (1079701, 8647749) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 203 64 63 27 267 4 32 cML_o4 rIL_o4 1063 40 251 1079701 8647749 = (6627885, 83745309) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 203 64 63 27 267 4 32 cML_o4 rIL_o4 1063 40 211 6627885 83745309 = (12328696, 295453483) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 203 64 63 27 267 4 32 cML_o4 rIL_o4 1063 40 171 12328696 295453483 = (16373196, 600296223) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 203 64 63 27 267 4 32 cML_o4 rIL_o4 1063 40 131 16373196 600296223 = (18716896, 868078163) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 203 64 63 27 267 4 32 cML_o4 rIL_o4 1063 40 91 18716896 868078163 = (19462591, 980273043) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 203 64 63 27 267 4 32 cML_o4 rIL_o4 1063 40 51 19462591 980273043 = (19484231, 984237892) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 203 64 63 27 267 4 32 cML_o4 rIL_o4 1063 40 11 19484231 984237892 = (19484231, 984237892) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 203 64 63 27 267 4 32 cML_o4 rIL_o4 1063 11 0 19484231 984237892 = (19484231, 984237892) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 203 64 63 27 267 4 = (19484231, 984237892) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 64 + 267 = 40 + 291 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 291 = 40 + 251 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 251 = 40 + 211 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 211 = 40 + 171 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 171 = 40 + 131 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 131 = 40 + 91 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 91 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  exact hPK_o4_8
private theorem row_o4_ok : rowCheck win8.lo win8.hi 1 (win8.ones 4) = true := by
  change rowCheck 3201 3300 1 ⟨149, 203, 64, 63, 27, 4, 6213⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win8.o5: S=155, D=211, w=67, t=65, u=29, g=5, A=120176
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 675, 705, 735, 764, 792, 819, 845, 870, 894, 917, 939, 960, 980, 999, 1017, 1034, 1050, 1065, 1079, 1092, 1104, 1115, 1125, 1134, 1142, 1149, 1155, 1160, 1164]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145]
private theorem hMF_o5 : cFastB 67 65 29 278 65 67 = 1167 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1167 = 34 := by decide +kernel
private theorem hML_o5 : buildCMid 67 65 29 278 (nmin (211 + 1) 65) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1167 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 211 67 65 29 = (208408, 25352778, 8957217) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 155 67 65 29 80 132 0 = 839358 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 155 67 65 29 80 52 839358 = 6762790 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 155 67 65 29 52 0 6762790 = 9388850 := by decide +kernel
private theorem hTR_o5 : triRankFastB 155 211 67 65 29 = 9388850 := by
  apply triRankFastB_of_chunk
  rw [show 211 + 1 = 80 + 132 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 132 = 80 + 52 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 211 67 65 29 278 5 34 cML_o5 rIL_o5 1167 40 305 0 0 = (1121351, 10101173) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 211 67 65 29 278 5 34 cML_o5 rIL_o5 1167 40 265 1121351 10101173 = (7160755, 95136154) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 211 67 65 29 278 5 34 cML_o5 rIL_o5 1167 40 225 7160755 95136154 = (13767070, 335260026) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 211 67 65 29 278 5 34 cML_o5 rIL_o5 1167 40 185 13767070 335260026 = (18568730, 692055286) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 211 67 65 29 278 5 34 cML_o5 rIL_o5 1167 40 145 18568730 692055286 = (21503190, 1024842546) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 211 67 65 29 278 5 34 cML_o5 rIL_o5 1167 40 105 21503190 1024842546 = (22626566, 1193848049) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 211 67 65 29 278 5 34 cML_o5 rIL_o5 1167 40 65 22626566 1193848049 = (22705580, 1208317295) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 211 67 65 29 278 5 34 cML_o5 rIL_o5 1167 40 25 22705580 1208317295 = (22705580, 1208317295) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 211 67 65 29 278 5 34 cML_o5 rIL_o5 1167 25 0 22705580 1208317295 = (22705580, 1208317295) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 211 67 65 29 278 5 = (22705580, 1208317295) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 67 + 278 = 40 + 305 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 305 = 40 + 265 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 265 = 40 + 225 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 225 = 40 + 185 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 185 = 40 + 145 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 145 = 40 + 105 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 105 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  exact hPK_o5_8
private theorem row_o5_ok : rowCheck win8.lo win8.hi 1 (win8.ones 5) = true := by
  change rowCheck 3201 3300 1 ⟨155, 211, 67, 65, 29, 5, 120176⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win8.o6: S=170, D=231, w=73, t=73, u=31, g=6, A=8502
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 624, 656, 688, 720, 752, 784, 816, 848, 880, 911, 941, 970, 998, 1025, 1051, 1076, 1100, 1123, 1145, 1166, 1186, 1205, 1223, 1240, 1256, 1271, 1285, 1298, 1310, 1321, 1331, 1340, 1348, 1355, 1361, 1366, 1370, 1373, 1375]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343]
private theorem hMF_o6 : cFastB 73 73 31 304 73 73 = 1376 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1376 = 37 := by decide +kernel
private theorem hML_o6 : buildCMid 73 73 31 304 (nmin (231 + 1) 73) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1376 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 231 73 73 31 = (269008, 35815216, 12592560) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 170 73 73 31 80 152 0 = 903051 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 170 73 73 31 80 72 903051 = 7480161 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 170 73 73 31 72 0 7480161 = 13323443 := by decide +kernel
private theorem hTR_o6 : triRankFastB 170 231 73 73 31 = 13323443 := by
  apply triRankFastB_of_chunk
  rw [show 231 + 1 = 80 + 152 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 152 = 80 + 72 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 231 73 73 31 304 6 37 cML_o6 rIL_o6 1376 40 337 0 0 = (1234401, 12349965) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 231 73 73 31 304 6 37 cML_o6 rIL_o6 1376 40 297 1234401 12349965 = (8328294, 114467407) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 231 73 73 31 304 6 37 cML_o6 rIL_o6 1376 40 257 8328294 114467407 = (17234812, 410629643) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 231 73 73 31 304 6 37 cML_o6 rIL_o6 1376 40 217 17234812 410629643 = (24081726, 889617949) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 231 73 73 31 304 6 37 cML_o6 rIL_o6 1376 40 177 24081726 889617949 = (28727366, 1397872549) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 231 73 73 31 304 6 37 cML_o6 rIL_o6 1376 40 137 28727366 1397872549 = (31174360, 1759803680) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 231 73 73 31 304 6 37 cML_o6 rIL_o6 1376 40 97 31174360 1759803680 = (31755460, 1866406132) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 231 73 73 31 304 6 37 cML_o6 rIL_o6 1376 40 57 31755460 1866406132 = (31758432, 1867058061) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 231 73 73 31 304 6 37 cML_o6 rIL_o6 1376 40 17 31758432 1867058061 = (31758432, 1867058061) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 231 73 73 31 304 6 37 cML_o6 rIL_o6 1376 17 0 31758432 1867058061 = (31758432, 1867058061) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 231 73 73 31 304 6 = (31758432, 1867058061) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 73 + 304 = 40 + 337 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 337 = 40 + 297 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 297 = 40 + 257 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 257 = 40 + 217 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 217 = 40 + 177 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 177 = 40 + 137 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 137 = 40 + 97 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 97 = 40 + 57 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 57 = 40 + 17 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  exact hPK_o6_9
private theorem row_o6_ok : rowCheck win8.lo win8.hi 1 (win8.ones 6) = true := by
  change rowCheck 3201 3300 1 ⟨170, 231, 73, 73, 31, 6, 8502⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win8.o7: S=182, D=248, w=77, t=75, u=32, g=7, A=48637
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 726, 759, 792, 825, 858, 891, 924, 957, 990, 1022, 1053, 1083, 1112, 1140, 1167, 1193, 1218, 1242, 1265, 1287, 1308, 1328, 1347, 1365, 1382, 1398, 1413, 1427, 1440, 1452, 1463, 1473, 1482, 1490, 1497, 1503, 1508, 1512]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476]
private theorem hMF_o7 : cFastB 77 75 32 325 75 77 = 1515 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1515 = 38 := by decide +kernel
private theorem hML_o7 : buildCMid 77 75 32 325 (nmin (248 + 1) 75) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1515 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 248 77 75 32 = (319021, 45487370, 15710351) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 182 77 75 32 80 169 0 = 876943 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 182 77 75 32 80 89 876943 = 7604072 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 182 77 75 32 80 9 7604072 = 16877084 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 182 77 75 32 9 0 16877084 = 16906124 := by decide +kernel
private theorem hTR_o7 : triRankFastB 182 248 77 75 32 = 16906124 := by
  apply triRankFastB_of_chunk
  rw [show 248 + 1 = 80 + 169 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 169 = 80 + 89 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 89 = 80 + 9 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 248 77 75 32 325 7 38 cML_o7 rIL_o7 1515 40 362 0 0 = (1329601, 14628990) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 248 77 75 32 325 7 38 cML_o7 rIL_o7 1515 40 322 1329601 14628990 = (9166443, 133404027) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 248 77 75 32 325 7 38 cML_o7 rIL_o7 1515 40 282 9166443 133404027 = (19965210, 480023188) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 248 77 75 32 325 7 38 cML_o7 rIL_o7 1515 40 242 19965210 480023188 = (28543810, 1063712457) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 248 77 75 32 325 7 38 cML_o7 rIL_o7 1515 40 202 28543810 1063712457 = (34699830, 1726227977) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 248 77 75 32 325 7 38 cML_o7 rIL_o7 1515 40 162 34699830 1726227977 = (38431850, 2273831497) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 248 77 75 32 325 7 38 cML_o7 rIL_o7 1515 40 122 38431850 2273831497 = (39843540, 2533631332) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 248 77 75 32 325 7 38 cML_o7 rIL_o7 1515 40 82 39843540 2533631332 = (39950751, 2556972464) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 248 77 75 32 325 7 38 cML_o7 rIL_o7 1515 40 42 39950751 2556972464 = (39950751, 2556972464) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 248 77 75 32 325 7 38 cML_o7 rIL_o7 1515 40 2 39950751 2556972464 = (39950751, 2556972464) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 248 77 75 32 325 7 38 cML_o7 rIL_o7 1515 2 0 39950751 2556972464 = (39950751, 2556972464) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 248 77 75 32 325 7 = (39950751, 2556972464) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 77 + 325 = 40 + 362 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 362 = 40 + 322 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 322 = 40 + 282 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 282 = 40 + 242 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 242 = 40 + 202 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 202 = 40 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 162 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  exact hPK_o7_10
private theorem row_o7_ok : rowCheck win8.lo win8.hi 1 (win8.ones 7) = true := by
  change rowCheck 3201 3300 1 ⟨182, 248, 77, 75, 32, 7, 48637⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win8.o8: S=218, D=297, w=93, t=91, u=43, g=11, A=26039
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1034, 1078, 1122, 1166, 1210, 1254, 1298, 1341, 1383, 1424, 1464, 1503, 1541, 1578, 1614, 1649, 1683, 1716, 1748, 1779, 1809, 1838, 1866, 1893, 1919, 1944, 1968, 1991, 2013, 2034, 2054, 2073, 2091, 2108, 2124, 2139, 2153, 2166, 2178, 2189, 2199, 2208, 2216, 2223, 2229, 2234, 2238]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308, 331, 354, 378, 402, 427, 452, 478, 504, 531, 558, 586, 614, 643, 672, 702, 732, 763, 794, 826, 858, 891, 924, 958, 992, 1027, 1062, 1098, 1134, 1171, 1208, 1246, 1284, 1323, 1362, 1402, 1442, 1483, 1524, 1566, 1608, 1651, 1694, 1738, 1782, 1827, 1872, 1918, 1964, 2011, 2058, 2106, 2154, 2203]
private theorem hMF_o8 : cFastB 93 91 43 390 91 93 = 2241 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 2241 = 47 := by decide +kernel
private theorem hML_o8 : buildCMid 93 91 43 390 (nmin (297 + 1) 91) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 11 2241 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 297 93 91 43 = (563749, 96385729, 33902883) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 218 93 91 43 80 218 0 = 1069409 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 218 93 91 43 80 138 1069409 = 9360589 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 218 93 91 43 80 58 9360589 = 29802032 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 218 93 91 43 58 0 29802032 = 35693457 := by decide +kernel
private theorem hTR_o8 : triRankFastB 218 297 93 91 43 = 35693457 := by
  apply triRankFastB_of_chunk
  rw [show 297 + 1 = 80 + 218 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 218 = 80 + 138 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 138 = 80 + 58 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 297 93 91 43 390 11 47 cML_o8 rIL_o8 2241 40 443 0 0 = (1597351, 23956399) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 297 93 91 43 390 11 47 cML_o8 rIL_o8 2241 40 403 1597351 23956399 = (11281191, 207606789) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 297 93 91 43 390 11 47 cML_o8 rIL_o8 2241 40 363 11281191 207606789 = (30516629, 749819113) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 297 93 91 43 390 11 47 cML_o8 rIL_o8 2241 40 323 30516629 749819113 = (47760926, 1760864652) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 297 93 91 43 390 11 47 cML_o8 rIL_o8 2241 40 283 47760926 1760864652 = (61473906, 3100780132) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 297 93 91 43 390 11 47 cML_o8 rIL_o8 2241 40 243 61473906 3100780132 = (71601286, 4492311612) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 297 93 91 43 390 11 47 cML_o8 rIL_o8 2241 40 203 71601286 4492311612 = (78143066, 5648611092) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 297 93 91 43 390 11 47 cML_o8 rIL_o8 2241 40 163 78143066 5648611092 = (81172141, 6299824022) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 297 93 91 43 390 11 47 cML_o8 rIL_o8 2241 40 123 81172141 6299824022 = (81708611, 6434415645) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 297 93 91 43 390 11 47 cML_o8 rIL_o8 2241 40 83 81708611 6434415645 = (81708649, 6434426811) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 297 93 91 43 390 11 47 cML_o8 rIL_o8 2241 40 43 81708649 6434426811 = (81708649, 6434426811) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 297 93 91 43 390 11 47 cML_o8 rIL_o8 2241 40 3 81708649 6434426811 = (81708649, 6434426811) := by decide +kernel
private theorem hPK_o8_12 : pluckerChunk 297 93 91 43 390 11 47 cML_o8 rIL_o8 2241 3 0 81708649 6434426811 = (81708649, 6434426811) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 297 93 91 43 390 11 = (81708649, 6434426811) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 93 + 390 = 40 + 443 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 443 = 40 + 403 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 403 = 40 + 363 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 363 = 40 + 323 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 323 = 40 + 283 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 283 = 40 + 243 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 243 = 40 + 203 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 203 = 40 + 163 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 163 = 40 + 123 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 123 = 40 + 83 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 83 = 40 + 43 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  rw [show 43 = 40 + 3 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_11]
  exact hPK_o8_12
private theorem row_o8_ok : rowCheck win8.lo win8.hi 1 (win8.ones 8) = true := by
  change rowCheck 3201 3300 1 ⟨218, 297, 93, 91, 43, 11, 26039⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win8.h0: S=33, D=45, w=13, t=12, u=5, g=1, A=84
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 44, 48, 51]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46]
private theorem hMF_h0 : cFastB 13 12 5 58 12 13 = 53 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 53 = 7 := by decide +kernel
private theorem hML_h0 : buildCMid 13 12 5 58 (nmin (45 + 1) 12) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 53 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 45 13 12 5 = (2100, 53709, 16868) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 33 13 12 5 46 0 0 = 20919 := by decide +kernel
private theorem hTR_h0 : triRankFastB 33 45 13 12 5 = 20919 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 45 13 12 5 58 1 7 cML_h0 rIL_h0 53 40 31 0 0 = (45123, 473484) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 45 13 12 5 58 1 7 cML_h0 rIL_h0 53 31 0 45123 473484 = (48828, 593755) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 45 13 12 5 58 1 = (48828, 593755) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 13 + 58 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  exact hPK_h0_1
private theorem row_h0_ok : rowCheck win8.lo win8.hi 2 (win8.h0) = true := by
  change rowCheck 3201 3300 2 ⟨33, 45, 13, 12, 5, 1, 84⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win8.h1: S=131, D=178, w=57, t=56, u=25, g=19, A=179
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 533, 558, 582, 605, 627, 648, 668, 687, 705, 722, 738, 753, 767, 780, 792, 803, 813, 822, 830, 837, 843, 848, 852, 855]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454, 486, 519, 552, 586, 620, 655, 690, 726, 762, 799, 836]
private theorem hMF_h1 : cFastB 57 56 25 235 56 57 = 857 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 857 = 29 := by decide +kernel
private theorem hML_h1 : buildCMid 57 56 25 235 (nmin (178 + 1) 56) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 19 857 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 178 57 56 25 = (129007, 13255207, 4721068) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 131 57 56 25 80 99 0 = 755253 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 131 57 56 25 80 19 755253 = 4764674 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 131 57 56 25 19 0 4764674 = 4920949 := by decide +kernel
private theorem hTR_h1 : triRankFastB 131 178 57 56 25 = 4920949 := by
  apply triRankFastB_of_chunk
  rw [show 178 + 1 = 80 + 99 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  rw [show 99 = 80 + 19 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_1]
  exact hTR_h1_2
private theorem hPK_h1_0 : pluckerChunk 178 57 56 25 235 19 29 cML_h1 rIL_h1 857 40 252 0 0 = (841701, 19375704) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 178 57 56 25 235 19 29 cML_h1 rIL_h1 857 40 212 841701 19375704 = (4465991, 137054754) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 178 57 56 25 235 19 29 cML_h1 rIL_h1 857 40 172 4465991 137054754 = (7286011, 326207714) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 178 57 56 25 235 19 29 cML_h1 rIL_h1 857 40 132 7286011 326207714 = (8734831, 479702983) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 178 57 56 25 235 19 29 cML_h1 rIL_h1 857 40 92 8734831 479702983 = (8979652, 514019908) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 178 57 56 25 235 19 29 cML_h1 rIL_h1 857 40 52 8979652 514019908 = (8979652, 514019908) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 178 57 56 25 235 19 29 cML_h1 rIL_h1 857 40 12 8979652 514019908 = (8979652, 514019908) := by decide +kernel
private theorem hPK_h1_7 : pluckerChunk 178 57 56 25 235 19 29 cML_h1 rIL_h1 857 12 0 8979652 514019908 = (8979652, 514019908) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 178 57 56 25 235 19 = (8979652, 514019908) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 57 + 235 = 40 + 252 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 252 = 40 + 212 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 212 = 40 + 172 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 172 = 40 + 132 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 132 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_6]
  exact hPK_h1_7
private theorem row_h1_ok : rowCheck win8.lo win8.hi 2 (win8.h1) = true := by
  change rowCheck 3201 3300 2 ⟨131, 178, 57, 56, 25, 19, 179⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win8_ok : windowCheck win8 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
