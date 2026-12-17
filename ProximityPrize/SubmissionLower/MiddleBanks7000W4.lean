import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win4.o0: S=105, D=143, w=44, t=44, u=21, g=0, A=56424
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
private theorem row_o0_ok : rowCheck win4.lo win4.hi 1 (win4.ones 0) = true := by
  change rowCheck 2001 2210 1 ⟨105, 143, 44, 44, 21, 0, 56424⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win4.o1: S=114, D=155, w=48, t=48, u=23, g=1, A=224380
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 371, 393, 414, 434, 453, 471, 488, 504, 519, 533, 546, 558, 569, 579, 588, 596, 603, 609, 614, 618, 621, 623]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622]
private theorem hMF_o1 : cFastB 48 48 23 203 48 48 = 624 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 624 = 24 := by decide +kernel
private theorem hML_o1 : buildCMid 48 48 23 203 (nmin (155 + 1) 48) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 624 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 155 48 48 23 = (82368, 7339436, 2555464) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 114 48 48 23 80 76 0 = 624287 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 114 48 48 23 76 0 624287 = 2749914 := by decide +kernel
private theorem hTR_o1 : triRankFastB 114 155 48 48 23 = 2749914 := by
  apply triRankFastB_of_chunk
  rw [show 155 + 1 = 80 + 76 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  exact hTR_o1_1
private theorem hPK_o1_0 : pluckerChunk 155 48 48 23 203 1 24 cML_o1 rIL_o1 624 40 211 0 0 = (811951, 4077141) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 155 48 48 23 203 1 24 cML_o1 rIL_o1 624 40 171 811951 4077141 = (3660143, 43903674) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 155 48 48 23 203 1 24 cML_o1 rIL_o1 624 40 131 3660143 43903674 = (5769443, 140407678) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 155 48 48 23 203 1 24 cML_o1 rIL_o1 624 40 91 5769443 140407678 = (6881309, 233934860) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 155 48 48 23 203 1 24 cML_o1 rIL_o1 624 40 51 6881309 233934860 = (7111299, 260975418) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 155 48 48 23 203 1 24 cML_o1 rIL_o1 624 40 11 7111299 260975418 = (7111301, 260975727) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 155 48 48 23 203 1 24 cML_o1 rIL_o1 624 11 0 7111301 260975727 = (7111301, 260975727) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 155 48 48 23 203 1 = (7111301, 260975727) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 48 + 203 = 40 + 211 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 211 = 40 + 171 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 171 = 40 + 131 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 131 = 40 + 91 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 91 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win4.lo win4.hi 1 (win4.ones 1) = true := by
  change rowCheck 2001 2210 1 ⟨114, 155, 48, 48, 23, 1, 224380⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win4.o2: S=121, D=164, w=53, t=53, u=24, g=2, A=56424
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 474, 497, 519, 540, 560, 579, 597, 614, 630, 645, 659, 672, 684, 695, 705, 714, 722, 729, 735, 740, 744, 747, 749]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747]
private theorem hMF_o2 : cFastB 53 53 24 217 53 53 = 750 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 750 = 27 := by decide +kernel
private theorem hML_o2 : buildCMid 53 53 24 217 (nmin (164 + 1) 53) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 750 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 164 53 53 24 = (103875, 9846500, 3543900) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 121 53 53 24 80 85 0 = 733548 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 121 53 53 24 80 5 733548 = 3663389 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 121 53 53 24 5 0 3663389 = 3667519 := by decide +kernel
private theorem hTR_o2 : triRankFastB 121 164 53 53 24 = 3667519 := by
  apply triRankFastB_of_chunk
  rw [show 164 + 1 = 80 + 85 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 85 = 80 + 5 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 164 53 53 24 217 2 27 cML_o2 rIL_o2 750 40 230 0 0 = (859551, 5173404) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 164 53 53 24 217 2 27 cML_o2 rIL_o2 750 40 190 859551 5173404 = (4346935, 52878093) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 164 53 53 24 217 2 27 cML_o2 rIL_o2 750 40 150 4346935 52878093 = (7166193, 174146572) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 164 53 53 24 217 2 27 cML_o2 rIL_o2 750 40 110 7166193 174146572 = (8790153, 306696632) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 164 53 53 24 217 2 27 cML_o2 rIL_o2 750 40 70 8790153 306696632 = (9278389, 363892823) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 164 53 53 24 217 2 27 cML_o2 rIL_o2 750 40 30 9278389 363892823 = (9286050, 365035376) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 164 53 53 24 217 2 27 cML_o2 rIL_o2 750 30 0 9286050 365035376 = (9286050, 365035376) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 164 53 53 24 217 2 = (9286050, 365035376) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 53 + 217 = 40 + 230 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 230 = 40 + 190 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 190 = 40 + 150 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 150 = 40 + 110 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 110 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  exact hPK_o2_6
private theorem row_o2_ok : rowCheck win4.lo win4.hi 1 (win4.ones 2) = true := by
  change rowCheck 2001 2210 1 ⟨121, 164, 53, 53, 24, 2, 56424⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win4.o3: S=135, D=183, w=59, t=59, u=28, g=3, A=2338
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 550, 577, 603, 628, 652, 675, 697, 718, 738, 757, 775, 792, 808, 823, 837, 850, 862, 873, 883, 892, 900, 907, 913, 918, 922, 925, 927]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912]
private theorem hMF_o3 : cFastB 59 59 28 242 59 59 = 928 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 928 = 30 := by decide +kernel
private theorem hML_o3 : buildCMid 59 59 28 242 (nmin (183 + 1) 59) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 928 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 183 59 59 28 = (143376, 15161664, 5465514) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 135 59 59 28 80 104 0 = 808717 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 135 59 59 28 80 24 808717 = 5338143 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 135 59 59 28 24 0 5338143 = 5644293 := by decide +kernel
private theorem hTR_o3 : triRankFastB 135 183 59 59 28 = 5644293 := by
  apply triRankFastB_of_chunk
  rw [show 183 + 1 = 80 + 104 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 104 = 80 + 24 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 183 59 59 28 242 3 30 cML_o3 rIL_o3 928 40 261 0 0 = (966651, 6779757) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 183 59 59 28 242 3 30 cML_o3 rIL_o3 928 40 221 966651 6779757 = (5540080, 67354018) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 183 59 59 28 242 3 30 cML_o3 rIL_o3 928 40 181 5540080 67354018 = (9777904, 233450449) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 183 59 59 28 242 3 30 cML_o3 rIL_o3 928 40 141 9777904 233450449 = (12550824, 449135649) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 183 59 59 28 242 3 30 cML_o3 rIL_o3 928 40 101 12550824 449135649 = (13845884, 598822497) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 183 59 59 28 242 3 30 cML_o3 rIL_o3 928 40 61 13845884 598822497 = (14027138, 625705888) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 183 59 59 28 242 3 30 cML_o3 rIL_o3 928 40 21 14027138 625705888 = (14027138, 625705888) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 183 59 59 28 242 3 30 cML_o3 rIL_o3 928 21 0 14027138 625705888 = (14027138, 625705888) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 183 59 59 28 242 3 = (14027138, 625705888) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 59 + 242 = 40 + 261 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 261 = 40 + 221 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 221 = 40 + 181 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 181 = 40 + 141 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 141 = 40 + 101 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 101 = 40 + 61 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 61 = 40 + 21 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  exact hPK_o3_7
private theorem row_o3_ok : rowCheck win4.lo win4.hi 1 (win4.ones 3) = true := by
  change rowCheck 2001 2210 1 ⟨135, 183, 59, 59, 28, 3, 2338⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win4.o4: S=147, D=199, w=64, t=64, u=30, g=4, A=1775
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 650, 679, 707, 734, 760, 785, 809, 832, 854, 875, 895, 914, 932, 949, 965, 980, 994, 1007, 1019, 1030, 1040, 1049, 1057, 1064, 1070, 1075, 1079, 1082, 1084]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059]
private theorem hMF_o4 : cFastB 64 64 30 263 64 64 = 1085 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1085 = 32 := by decide +kernel
private theorem hML_o4 : buildCMid 64 64 30 263 (nmin (199 + 1) 64) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1085 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 199 64 64 30 = (182280, 20954605, 7536410) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 147 64 64 30 80 120 0 = 870994 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 147 64 64 30 80 40 870994 = 6497095 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 147 64 64 30 40 0 6497095 = 7826900 := by decide +kernel
private theorem hTR_o4 : triRankFastB 147 199 64 64 30 = 7826900 := by
  apply triRankFastB_of_chunk
  rw [show 199 + 1 = 80 + 120 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 120 = 80 + 40 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 199 64 64 30 263 4 32 cML_o4 rIL_o4 1085 40 287 0 0 = (1055901, 8457993) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 199 64 64 30 263 4 32 cML_o4 rIL_o4 1085 40 247 1055901 8457993 = (6536401, 81770038) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 199 64 64 30 263 4 32 cML_o4 rIL_o4 1085 40 207 6536401 81770038 = (12199299, 289317662) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 199 64 64 30 263 4 32 cML_o4 rIL_o4 1085 40 167 12199299 289317662 = (16172719, 586563682) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 199 64 64 30 263 4 32 cML_o4 rIL_o4 1085 40 127 16172719 586563682 = (18410178, 840600606) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 199 64 64 30 263 4 32 cML_o4 rIL_o4 1085 40 87 18410178 840600606 = (19055918, 936975149) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 199 64 64 30 263 4 32 cML_o4 rIL_o4 1085 40 47 19055918 936975149 = (19066964, 938990673) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 199 64 64 30 263 4 32 cML_o4 rIL_o4 1085 40 7 19066964 938990673 = (19066964, 938990673) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 199 64 64 30 263 4 32 cML_o4 rIL_o4 1085 7 0 19066964 938990673 = (19066964, 938990673) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 199 64 64 30 263 4 = (19066964, 938990673) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 64 + 263 = 40 + 287 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 287 = 40 + 247 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 247 = 40 + 207 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 207 = 40 + 167 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 167 = 40 + 127 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 127 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  exact hPK_o4_8
private theorem row_o4_ok : rowCheck win4.lo win4.hi 1 (win4.ones 4) = true := by
  change rowCheck 2001 2210 1 ⟨147, 199, 64, 64, 30, 4, 1775⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win4.o5: S=155, D=210, w=67, t=67, u=32, g=5, A=1984
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 692, 723, 753, 782, 810, 837, 863, 888, 912, 935, 957, 978, 998, 1017, 1035, 1052, 1068, 1083, 1097, 1110, 1122, 1133, 1143, 1152, 1160, 1167, 1173, 1178, 1182, 1185, 1187]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180]
private theorem hMF_o5 : cFastB 67 67 32 277 67 67 = 1188 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1188 = 34 := by decide +kernel
private theorem hML_o5 : buildCMid 67 67 32 277 (nmin (210 + 1) 67) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1188 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 210 67 67 32 = (210870, 25555464, 9139988) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 155 67 67 32 80 131 0 = 890369 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 155 67 67 32 80 51 890369 = 6992753 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 155 67 67 32 51 0 6992753 = 9546983 := by decide +kernel
private theorem hTR_o5 : triRankFastB 155 210 67 67 32 = 9546983 := by
  apply triRankFastB_of_chunk
  rw [show 210 + 1 = 80 + 131 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 131 = 80 + 51 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 210 67 67 32 277 5 34 cML_o5 rIL_o5 1188 40 304 0 0 = (1115401, 10047784) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 210 67 67 32 277 5 34 cML_o5 rIL_o5 1188 40 264 1115401 10047784 = (7174923, 94627358) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 210 67 67 32 277 5 34 cML_o5 rIL_o5 1188 40 224 7174923 94627358 = (13868484, 335017996) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 210 67 67 32 277 5 34 cML_o5 rIL_o5 1188 40 184 13868484 335017996 = (18727524, 693610516) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 210 67 67 32 277 5 34 cML_o5 rIL_o5 1188 40 144 18727524 693610516 = (21685764, 1027502236) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 210 67 67 32 277 5 34 cML_o5 rIL_o5 1188 40 104 21685764 1027502236 = (22805528, 1195254476) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 210 67 67 32 277 5 34 cML_o5 rIL_o5 1188 40 64 22805528 1195254476 = (22881564, 1209123300) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 210 67 67 32 277 5 34 cML_o5 rIL_o5 1188 40 24 22881564 1209123300 = (22881564, 1209123300) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 210 67 67 32 277 5 34 cML_o5 rIL_o5 1188 24 0 22881564 1209123300 = (22881564, 1209123300) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 210 67 67 32 277 5 = (22881564, 1209123300) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 67 + 277 = 40 + 304 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 304 = 40 + 264 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 264 = 40 + 224 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 224 = 40 + 184 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 184 = 40 + 144 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 144 = 40 + 104 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 104 = 40 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 64 = 40 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  exact hPK_o5_8
private theorem row_o5_ok : rowCheck win4.lo win4.hi 1 (win4.ones 5) = true := by
  change rowCheck 2001 2210 1 ⟨155, 210, 67, 67, 32, 5, 1984⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win4.o6: S=162, D=220, w=70, t=70, u=33, g=6, A=2202
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 663, 697, 731, 764, 796, 827, 857, 886, 914, 941, 967, 992, 1016, 1039, 1061, 1082, 1102, 1121, 1139, 1156, 1172, 1187, 1201, 1214, 1226, 1237, 1247, 1256, 1264, 1271, 1277, 1282, 1286, 1289, 1291]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269]
private theorem hMF_o6 : cFastB 70 70 33 290 70 70 = 1292 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1292 = 35 := by decide +kernel
private theorem hML_o6 : buildCMid 70 70 33 290 (nmin (220 + 1) 70) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1292 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 220 70 70 33 = (240312, 30499921, 10878980) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 162 70 70 33 80 141 0 = 905560 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 162 70 70 33 80 61 905560 = 7335193 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 162 70 70 33 61 0 7335193 = 11337671 := by decide +kernel
private theorem hTR_o6 : triRankFastB 162 220 70 70 33 = 11337671 := by
  apply triRankFastB_of_chunk
  rw [show 220 + 1 = 80 + 141 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 141 = 80 + 61 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 220 70 70 33 290 6 35 cML_o6 rIL_o6 1292 40 320 0 0 = (1168951, 11697236) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 220 70 70 33 290 6 35 cML_o6 rIL_o6 1292 40 280 1168951 11697236 = (7746191, 107777743) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 220 70 70 33 290 6 35 cML_o6 rIL_o6 1292 40 240 7746191 107777743 = (15507536, 381120329) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 220 70 70 33 290 6 35 cML_o6 rIL_o6 1292 40 200 15507536 381120329 = (21293281, 802033476) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 220 70 70 33 290 6 35 cML_o6 rIL_o6 1292 40 160 21293281 802033476 = (25011841, 1218618756) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 220 70 70 33 290 6 35 cML_o6 rIL_o6 1292 40 120 25011841 1218618756 = (26685777, 1469363149) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 220 70 70 33 290 6 35 cML_o6 rIL_o6 1292 40 80 26685777 1469363149 = (26910466, 1510552064) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 220 70 70 33 290 6 35 cML_o6 rIL_o6 1292 40 40 26910466 1510552064 = (26910466, 1510552064) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 220 70 70 33 290 6 35 cML_o6 rIL_o6 1292 40 0 26910466 1510552064 = (26910466, 1510552064) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 220 70 70 33 290 6 = (26910466, 1510552064) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 70 + 290 = 40 + 320 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 320 = 40 + 280 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 280 = 40 + 240 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 240 = 40 + 200 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 200 = 40 + 160 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 160 = 40 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 120 = 40 + 80 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 80 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  exact hPK_o6_8
private theorem row_o6_ok : rowCheck win4.lo win4.hi 1 (win4.ones 6) = true := by
  change rowCheck 2001 2210 1 ⟨162, 220, 70, 70, 33, 6, 2202⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win4.o7: S=173, D=236, w=72, t=72, u=32, g=7, A=3844
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 726, 759, 792, 825, 857, 888, 918, 947, 975, 1002, 1028, 1053, 1077, 1100, 1122, 1143, 1163, 1182, 1200, 1217, 1233, 1248, 1262, 1275, 1287, 1298, 1308, 1317, 1325, 1332, 1338, 1343, 1347, 1350, 1352]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322]
private theorem hMF_o7 : cFastB 72 72 32 308 72 72 = 1353 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1353 = 36 := by decide +kernel
private theorem hML_o7 : buildCMid 72 72 32 308 (nmin (236 + 1) 72) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1353 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 236 72 72 32 = (271953, 36829562, 12626680) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 173 72 72 32 80 157 0 = 806850 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 173 72 72 32 80 77 806850 = 7070201 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 173 72 72 32 77 0 7070201 = 13716588 := by decide +kernel
private theorem hTR_o7 : triRankFastB 173 236 72 72 32 = 13716588 := by
  apply triRankFastB_of_chunk
  rw [show 236 + 1 = 80 + 157 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 157 = 80 + 77 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  exact hTR_o7_2
private theorem hPK_o7_0 : pluckerChunk 236 72 72 32 308 7 36 cML_o7 rIL_o7 1353 40 340 0 0 = (1258201, 13845522) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 236 72 72 32 308 7 36 cML_o7 rIL_o7 1353 40 300 1258201 13845522 = (8484674, 125536455) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 236 72 72 32 308 7 36 cML_o7 rIL_o7 1353 40 260 8484674 125536455 = (17413757, 442750214) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 236 72 72 32 308 7 36 cML_o7 rIL_o7 1353 40 220 17413757 442750214 = (24282222, 944093301) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 236 72 72 32 308 7 36 cML_o7 rIL_o7 1353 40 180 24282222 944093301 = (28985922, 1473195661) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 236 72 72 32 308 7 36 cML_o7 rIL_o7 1353 40 140 28985922 1473195661 = (31525732, 1857034769) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 236 72 72 32 308 7 36 cML_o7 rIL_o7 1353 40 100 31525732 1857034769 = (32172752, 1977963132) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 236 72 72 32 308 7 36 cML_o7 rIL_o7 1353 40 60 32172752 1977963132 = (32178507, 1979241037) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 236 72 72 32 308 7 36 cML_o7 rIL_o7 1353 40 20 32178507 1979241037 = (32178507, 1979241037) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 236 72 72 32 308 7 36 cML_o7 rIL_o7 1353 20 0 32178507 1979241037 = (32178507, 1979241037) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 236 72 72 32 308 7 = (32178507, 1979241037) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 72 + 308 = 40 + 340 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 340 = 40 + 300 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 300 = 40 + 260 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 260 = 40 + 220 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 220 = 40 + 180 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 180 = 40 + 140 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 140 = 40 + 100 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 100 = 40 + 60 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 60 = 40 + 20 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  exact hPK_o7_9
private theorem row_o7_ok : rowCheck win4.lo win4.hi 1 (win4.ones 7) = true := by
  change rowCheck 2001 2210 1 ⟨173, 236, 72, 72, 32, 7, 3844⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win4.o8: S=172, D=233, w=78, t=78, u=35, g=8, A=5233
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 738, 774, 810, 846, 882, 918, 954, 989, 1023, 1056, 1088, 1119, 1149, 1178, 1206, 1233, 1259, 1284, 1308, 1331, 1353, 1374, 1394, 1413, 1431, 1448, 1464, 1479, 1493, 1506, 1518, 1529, 1539, 1548, 1556, 1563, 1569, 1574, 1578, 1581, 1583]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573]
private theorem hMF_o8 : cFastB 78 78 35 311 78 78 = 1584 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1584 = 39 := by decide +kernel
private theorem hML_o8 : buildCMid 78 78 35 311 (nmin (233 + 1) 78) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1584 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 233 78 78 35 = (308880, 41794500, 15510210) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 172 78 78 35 80 154 0 = 1130056 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 172 78 78 35 80 74 1130056 = 8735183 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 172 78 78 35 74 0 8735183 = 15381348 := by decide +kernel
private theorem hTR_o8 : triRankFastB 172 233 78 78 35 = 15381348 := by
  apply triRankFastB_of_chunk
  rw [show 233 + 1 = 80 + 154 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 154 = 80 + 74 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  exact hTR_o8_2
private theorem hPK_o8_0 : pluckerChunk 233 78 78 35 311 8 39 cML_o8 rIL_o8 1584 40 349 0 0 = (1234401, 14818767) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 233 78 78 35 311 8 39 cML_o8 rIL_o8 1584 40 309 1234401 14818767 = (8510201, 131657591) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 233 78 78 35 311 8 39 cML_o8 rIL_o8 1584 40 269 8510201 131657591 = (18791809, 464961801) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 233 78 78 35 311 8 39 cML_o8 rIL_o8 1584 40 229 18791809 464961801 = (26749616, 1008599043) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 233 78 78 35 311 8 39 cML_o8 rIL_o8 1584 40 189 26749616 1008599043 = (32174856, 1593219963) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 233 78 78 35 311 8 39 cML_o8 rIL_o8 1584 40 149 32174856 1593219963 = (35068790, 2016794601) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 233 78 78 35 311 8 39 cML_o8 rIL_o8 1584 40 109 35068790 2016794601 = (35799470, 2150071470) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 233 78 78 35 311 8 39 cML_o8 rIL_o8 1584 40 69 35799470 2150071470 = (35806640, 2151635539) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 233 78 78 35 311 8 39 cML_o8 rIL_o8 1584 40 29 35806640 2151635539 = (35806640, 2151635539) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 233 78 78 35 311 8 39 cML_o8 rIL_o8 1584 29 0 35806640 2151635539 = (35806640, 2151635539) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 233 78 78 35 311 8 = (35806640, 2151635539) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 78 + 311 = 40 + 349 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 349 = 40 + 309 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 309 = 40 + 269 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 269 = 40 + 229 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 229 = 40 + 189 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 189 = 40 + 149 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 149 = 40 + 109 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 109 = 40 + 69 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 69 = 40 + 29 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  exact hPK_o8_9
private theorem row_o8_ok : rowCheck win4.lo win4.hi 1 (win4.ones 8) = true := by
  change rowCheck 2001 2210 1 ⟨172, 233, 78, 78, 35, 8, 5233⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win4.o9: S=142, D=193, w=61, t=61, u=29, g=1, A=551
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 584, 612, 639, 665, 690, 714, 737, 759, 780, 800, 819, 837, 854, 870, 885, 899, 912, 924, 935, 945, 954, 962, 969, 975, 980, 984, 987, 989]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989]
private theorem hMF_o9 : cFastB 61 61 29 254 61 61 = 990 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 990 = 31 := by decide +kernel
private theorem hML_o9 : buildCMid 61 61 29 254 (nmin (193 + 1) 61) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 990 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 193 61 61 29 = (161865, 18006450, 6385065) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 142 61 61 29 80 114 0 = 790908 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 142 61 61 29 80 34 790908 = 5864793 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 142 61 61 29 34 0 5864793 = 6699654 := by decide +kernel
private theorem hTR_o9 : triRankFastB 142 193 61 61 29 = 6699654 := by
  apply triRankFastB_of_chunk
  rw [show 193 + 1 = 80 + 114 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 114 = 80 + 34 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 193 61 61 29 254 1 31 cML_o9 rIL_o9 990 40 275 0 0 = (1038051, 5201523) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 193 61 61 29 254 1 31 cML_o9 rIL_o9 990 40 235 1038051 5201523 = (6189846, 59187033) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 193 61 61 29 254 1 31 cML_o9 rIL_o9 990 40 195 6189846 59187033 = (11328990, 227970624) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 193 61 61 29 254 1 31 cML_o9 rIL_o9 990 40 155 11328990 227970624 = (14938190, 482841724) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 193 61 61 29 254 1 31 cML_o9 rIL_o9 990 40 115 14938190 482841724 = (16963576, 704129376) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 193 61 61 29 254 1 31 cML_o9 rIL_o9 990 40 75 16963576 704129376 = (17541786, 787779621) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 193 61 61 29 254 1 31 cML_o9 rIL_o9 990 40 35 17541786 787779621 = (17550435, 789315283) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 193 61 61 29 254 1 31 cML_o9 rIL_o9 990 35 0 17550435 789315283 = (17550435, 789315283) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 193 61 61 29 254 1 = (17550435, 789315283) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 61 + 254 = 40 + 275 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 275 = 40 + 235 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 235 = 40 + 195 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 195 = 40 + 155 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 155 = 40 + 115 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 115 = 40 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 75 = 40 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  exact hPK_o9_7
private theorem row_o9_ok : rowCheck win4.lo win4.hi 1 (win4.ones 9) = true := by
  change rowCheck 2001 2210 1 ⟨142, 193, 61, 61, 29, 1, 551⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win4.h0: S=48, D=65, w=20, t=20, u=9, g=1, A=80
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 84, 92, 99, 105, 110, 114, 117, 119]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118]
private theorem hMF_h0 : cFastB 20 20 9 85 20 20 = 120 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 120 = 10 := by decide +kernel
private theorem hML_h0 : buildCMid 20 20 9 85 (nmin (65 + 1) 20) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 120 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 65 20 20 9 = (6720, 250790, 85780) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 48 20 20 9 66 0 0 = 96121 := by decide +kernel
private theorem hTR_h0 : triRankFastB 48 65 20 20 9 = 96121 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 65 20 20 9 85 1 10 cML_h0 rIL_h0 120 40 65 0 0 = (154280, 1274818) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 65 20 20 9 85 1 10 cML_h0 rIL_h0 120 40 25 154280 1274818 = (233916, 3841159) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 65 20 20 9 85 1 10 cML_h0 rIL_h0 120 25 0 233916 3841159 = (233971, 3844564) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 65 20 20 9 85 1 = (233971, 3844564) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 20 + 85 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  exact hPK_h0_2
private theorem row_h0_ok : rowCheck win4.lo win4.hi 2 (win4.h0) = true := by
  change rowCheck 2001 2210 2 ⟨48, 65, 20, 20, 9, 1, 80⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win4.h1: S=112, D=152, w=48, t=48, u=22, g=15, A=159
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 390, 411, 431, 450, 468, 485, 501, 516, 530, 543, 555, 566, 576, 585, 593, 600, 606, 611, 615, 618, 620]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510, 540, 570, 601]
private theorem hMF_h1 : cFastB 48 48 22 200 48 48 = 621 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 621 = 24 := by decide +kernel
private theorem hML_h1 : buildCMid 48 48 22 200 (nmin (152 + 1) 48) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 15 621 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 152 48 48 22 = (80109, 7017093, 2477721) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 112 48 48 22 80 73 0 = 645484 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 112 48 48 22 73 0 645484 = 2625598 := by decide +kernel
private theorem hTR_h1 : triRankFastB 112 152 48 48 22 = 2625598 := by
  apply triRankFastB_of_chunk
  rw [show 152 + 1 = 80 + 73 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  exact hTR_h1_1
private theorem hPK_h1_0 : pluckerChunk 152 48 48 22 200 15 24 cML_h1 rIL_h1 621 40 208 0 0 = (710801, 13525342) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 152 48 48 22 200 15 24 cML_h1 rIL_h1 621 40 168 710801 13525342 = (3015440, 88532030) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 152 48 48 22 200 15 24 cML_h1 rIL_h1 621 40 128 3015440 88532030 = (4431540, 187749310) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 152 48 48 22 200 15 24 cML_h1 rIL_h1 621 40 88 4431540 187749310 = (4871404, 234480504) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 152 48 48 22 200 15 24 cML_h1 rIL_h1 621 40 48 4871404 234480504 = (4874648, 234935319) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 152 48 48 22 200 15 24 cML_h1 rIL_h1 621 40 8 4874648 234935319 = (4874648, 234935319) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 152 48 48 22 200 15 24 cML_h1 rIL_h1 621 8 0 4874648 234935319 = (4874648, 234935319) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 152 48 48 22 200 15 = (4874648, 234935319) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 48 + 200 = 40 + 208 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 208 = 40 + 168 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 168 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  exact hPK_h1_6
private theorem row_h1_ok : rowCheck win4.lo win4.hi 2 (win4.h1) = true := by
  change rowCheck 2001 2210 2 ⟨112, 152, 48, 48, 22, 15, 159⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win4_ok : windowCheck win4 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
