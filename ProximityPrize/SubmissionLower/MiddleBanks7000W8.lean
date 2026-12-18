import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win8.o0: S=114, D=155, w=49, t=49, u=22, g=0, A=15414
private def cML_o0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 413, 434, 454, 473, 491, 508, 524, 539, 553, 566, 578, 589, 599, 608, 616, 623, 629, 634, 638, 641, 643]
private def rIL_o0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342, 361, 380, 400, 420, 441, 462, 484, 506, 529, 552, 576, 600, 625]
private theorem hMF_o0 : cFastB 49 49 22 204 49 49 = 644 := by decide +kernel
private theorem hsB_o0 : Nat.sqrt 644 = 25 := by decide +kernel
private theorem hML_o0 : buildCMid 49 49 22 204 (nmin (155 + 1) 49) 0 = cML_o0 := by decide +kernel
private theorem hRL_o0 : buildRInf 0 644 200 1 = rIL_o0 := by decide +kernel
private theorem hTS_o0 : triStatsFast 155 49 49 22 = (84686, 7565390, 2669840) := by decide +kernel
private theorem hTR_o0_0 : triRankChunk 114 49 49 22 80 76 0 = 650884 := by decide +kernel
private theorem hTR_o0_1 : triRankChunk 114 49 49 22 76 0 650884 = 2817303 := by decide +kernel
private theorem hTR_o0 : triRankFastB 114 155 49 49 22 = 2817303 := by
  apply triRankFastB_of_chunk
  rw [show 155 + 1 = 80 + 76 by decide, triRankChunk_add, Nat.zero_add, hTR_o0_0]
  exact hTR_o0_1
private theorem hPK_o0_0 : pluckerChunk 155 49 49 22 204 0 25 cML_o0 rIL_o0 644 40 213 0 0 = (817901, 3288829) := by decide +kernel
private theorem hPK_o0_1 : pluckerChunk 155 49 49 22 204 0 25 cML_o0 rIL_o0 644 40 173 817901 3288829 = (3776075, 39281205) := by decide +kernel
private theorem hPK_o0_2 : pluckerChunk 155 49 49 22 204 0 25 cML_o0 rIL_o0 644 40 133 3776075 39281205 = (6036310, 134432268) := by decide +kernel
private theorem hPK_o0_3 : pluckerChunk 155 49 49 22 204 0 25 cML_o0 rIL_o0 644 40 93 6036310 134432268 = (7268854, 233670324) := by decide +kernel
private theorem hPK_o0_4 : pluckerChunk 155 49 49 22 204 0 25 cML_o0 rIL_o0 644 40 53 7268854 233670324 = (7564054, 267537179) := by decide +kernel
private theorem hPK_o0_5 : pluckerChunk 155 49 49 22 204 0 25 cML_o0 rIL_o0 644 40 13 7564054 267537179 = (7564490, 267601918) := by decide +kernel
private theorem hPK_o0_6 : pluckerChunk 155 49 49 22 204 0 25 cML_o0 rIL_o0 644 13 0 7564490 267601918 = (7564490, 267601918) := by decide +kernel
private theorem hPK_o0 : pluckerUGFast 155 49 49 22 204 0 = (7564490, 267601918) := by
  apply pluckerUGFast_of_chunk hMF_o0 hsB_o0 hML_o0 hRL_o0
  rw [show 49 + 204 = 40 + 213 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_0]
  rw [show 213 = 40 + 173 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_1]
  rw [show 173 = 40 + 133 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_2]
  rw [show 133 = 40 + 93 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_3]
  rw [show 93 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_4]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_5]
  exact hPK_o0_6
private theorem row_o0_ok : rowCheck win8.lo win8.hi 1 (win8.ones 0) = true := by
  change rowCheck 1941 2110 1 ⟨114, 155, 49, 49, 22, 0, 15414⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win8.o1: S=124, D=169, w=53, t=53, u=24, g=1, A=22015
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 474, 497, 519, 540, 560, 579, 597, 614, 630, 645, 659, 672, 684, 695, 705, 714, 722, 729, 735, 740, 744, 747, 749]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726]
private theorem hMF_o1 : cFastB 53 53 24 222 53 53 = 750 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 750 = 27 := by decide +kernel
private theorem hML_o1 : buildCMid 53 53 24 222 (nmin (169 + 1) 53) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 750 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 169 53 53 24 = (107625, 10472750, 3675275) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 124 53 53 24 80 90 0 = 679605 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 124 53 53 24 80 10 679605 = 3858975 := by decide +kernel
private theorem hTR_o1_2 : triRankChunk 124 53 53 24 10 0 3858975 = 3884770 := by decide +kernel
private theorem hTR_o1 : triRankFastB 124 169 53 53 24 = 3884770 := by
  apply triRankFastB_of_chunk
  rw [show 169 + 1 = 80 + 90 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  rw [show 90 = 80 + 10 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_1]
  exact hTR_o1_2
private theorem hPK_o1_0 : pluckerChunk 169 53 53 24 222 1 27 cML_o1 rIL_o1 750 40 235 0 0 = (895251, 4491387) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 169 53 53 24 222 1 27 cML_o1 rIL_o1 750 40 195 895251 4491387 = (4560515, 49658040) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 169 53 53 24 222 1 27 cML_o1 rIL_o1 750 40 155 4560515 49658040 = (7605281, 173313712) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 169 53 53 24 222 1 27 cML_o1 rIL_o1 750 40 115 7605281 173313712 = (9457241, 320200092) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 169 53 53 24 222 1 27 cML_o1 rIL_o1 750 40 75 9457241 320200092 = (10138777, 399137348) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 169 53 53 24 222 1 27 cML_o1 rIL_o1 750 40 35 10138777 399137348 = (10171432, 403939132) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 169 53 53 24 222 1 27 cML_o1 rIL_o1 750 35 0 10171432 403939132 = (10171432, 403939132) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 169 53 53 24 222 1 = (10171432, 403939132) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 53 + 222 = 40 + 235 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 235 = 40 + 195 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 195 = 40 + 155 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 155 = 40 + 115 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 115 = 40 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 75 = 40 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win8.lo win8.hi 1 (win8.ones 1) = true := by
  change rowCheck 1941 2110 1 ⟨124, 169, 53, 53, 24, 1, 22015⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win8.o2: S=133, D=181, w=57, t=57, u=26, g=2, A=22693
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 539, 564, 588, 611, 633, 654, 674, 693, 711, 728, 744, 759, 773, 786, 798, 809, 819, 828, 836, 843, 849, 854, 858, 861, 863]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861]
private theorem hMF_o2 : cFastB 57 57 26 238 57 57 = 864 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 864 = 29 := by decide +kernel
private theorem hML_o2 : buildCMid 57 57 26 238 (nmin (181 + 1) 57) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 864 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 181 57 57 26 = (132624, 13829328, 4874958) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 133 57 57 26 80 102 0 = 733260 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 133 57 57 26 80 22 733260 = 4901005 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 133 57 57 26 22 0 4901005 = 5138319 := by decide +kernel
private theorem hTR_o2 : triRankFastB 133 181 57 57 26 = 5138319 := by
  apply triRankFastB_of_chunk
  rw [show 181 + 1 = 80 + 102 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 102 = 80 + 22 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 181 57 57 26 238 2 29 cML_o2 rIL_o2 864 40 255 0 0 = (960701, 5777567) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 181 57 57 26 238 2 29 cML_o2 rIL_o2 864 40 215 960701 5777567 = (5315594, 60396245) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 181 57 57 26 238 2 29 cML_o2 rIL_o2 864 40 175 5315594 60396245 = (9231364, 213172210) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 181 57 57 26 238 2 29 cML_o2 rIL_o2 864 40 135 9231364 213172210 = (11780844, 411197610) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 181 57 57 26 238 2 29 cML_o2 rIL_o2 864 40 95 11780844 411197610 = (12955234, 546699572) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 181 57 57 26 238 2 29 cML_o2 rIL_o2 864 40 55 12955234 546699572 = (13108693, 569381415) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 181 57 57 26 238 2 29 cML_o2 rIL_o2 864 40 15 13108693 569381415 = (13108693, 569381415) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 181 57 57 26 238 2 29 cML_o2 rIL_o2 864 15 0 13108693 569381415 = (13108693, 569381415) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 181 57 57 26 238 2 = (13108693, 569381415) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 57 + 238 = 40 + 255 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 255 = 40 + 215 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 215 = 40 + 175 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 175 = 40 + 135 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 135 = 40 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 95 = 40 + 55 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 55 = 40 + 15 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  exact hPK_o2_7
private theorem row_o2_ok : rowCheck win8.lo win8.hi 1 (win8.ones 2) = true := by
  change rowCheck 1941 2110 1 ⟨133, 181, 57, 57, 26, 2, 22693⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win8.o3: S=141, D=192, w=61, t=61, u=28, g=3, A=21874
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 608, 635, 661, 686, 710, 733, 755, 776, 796, 815, 833, 850, 866, 881, 895, 908, 920, 931, 941, 950, 958, 965, 971, 976, 980, 983, 985]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974]
private theorem hMF_o3 : cFastB 61 61 28 253 61 61 = 986 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 986 = 31 := by decide +kernel
private theorem hML_o3 : buildCMid 61 61 28 253 (nmin (192 + 1) 61) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 986 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 192 61 61 28 = (160225, 17743070, 6306340) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 141 61 61 28 80 113 0 = 787539 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 141 61 61 28 80 33 787539 = 5799305 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 141 61 61 28 33 0 5799305 = 6562875 := by decide +kernel
private theorem hTR_o3 : triRankFastB 141 192 61 61 28 = 6562875 := by
  apply triRankFastB_of_chunk
  rw [show 192 + 1 = 80 + 113 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 113 = 80 + 33 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 192 61 61 28 253 3 31 cML_o3 rIL_o3 986 40 274 0 0 = (1020201, 7153158) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 192 61 61 28 253 3 31 cML_o3 rIL_o3 986 40 234 1020201 7153158 = (6047174, 71679277) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 192 61 61 28 253 3 31 cML_o3 rIL_o3 986 40 194 6047174 71679277 = (10942390, 254734225) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 192 61 61 28 253 3 31 cML_o3 rIL_o3 986 40 154 10942390 254734225 = (14291710, 508598325) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 192 61 61 28 253 3 31 cML_o3 rIL_o3 986 40 114 14291710 508598325 = (16064219, 711052514) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 192 61 61 28 253 3 31 cML_o3 rIL_o3 986 40 74 16064219 711052514 = (16468499, 771203086) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 192 61 61 28 253 3 31 cML_o3 rIL_o3 986 40 34 16468499 771203086 = (16469295, 771349632) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 192 61 61 28 253 3 31 cML_o3 rIL_o3 986 34 0 16469295 771349632 = (16469295, 771349632) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 192 61 61 28 253 3 = (16469295, 771349632) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 61 + 253 = 40 + 274 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 274 = 40 + 234 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 234 = 40 + 194 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 194 = 40 + 154 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 154 = 40 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 114 = 40 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 74 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  exact hPK_o3_7
private theorem row_o3_ok : rowCheck win8.lo win8.hi 1 (win8.ones 3) = true := by
  change rowCheck 1941 2110 1 ⟨141, 192, 61, 61, 28, 3, 21874⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win8.o4: S=150, D=204, w=65, t=65, u=29, g=4, A=21364
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 675, 704, 732, 759, 785, 810, 834, 857, 879, 900, 920, 939, 957, 974, 990, 1005, 1019, 1032, 1044, 1055, 1065, 1074, 1082, 1089, 1095, 1100, 1104, 1107, 1109]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092]
private theorem hMF_o4 : cFastB 65 65 29 269 65 65 = 1110 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1110 = 33 := by decide +kernel
private theorem hML_o4 : buildCMid 65 65 29 269 (nmin (204 + 1) 65) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1110 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 204 65 65 29 = (191475, 22537070, 8014240) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 150 65 65 29 80 125 0 = 837844 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 150 65 65 29 80 45 837844 = 6540725 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 150 65 65 29 45 0 6540725 = 8350490 := by decide +kernel
private theorem hTR_o4 : triRankFastB 150 204 65 65 29 = 8350490 := by
  apply triRankFastB_of_chunk
  rw [show 204 + 1 = 80 + 125 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 125 = 80 + 45 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 204 65 65 29 269 4 33 cML_o4 rIL_o4 1110 40 294 0 0 = (1085651, 8695188) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 204 65 65 29 269 4 33 cML_o4 rIL_o4 1110 40 254 1085651 8695188 = (6794174, 84365776) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 204 65 65 29 269 4 33 cML_o4 rIL_o4 1110 40 214 6794174 84365776 = (12822690, 300990656) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 204 65 65 29 269 4 33 cML_o4 rIL_o4 1110 40 174 12822690 300990656 = (17131330, 619488196) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 204 65 65 29 269 4 33 cML_o4 rIL_o4 1110 40 134 17131330 619488196 = (19663970, 905276936) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 204 65 65 29 269 4 33 cML_o4 rIL_o4 1110 40 94 19663970 905276936 = (20514565, 1032214914) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 204 65 65 29 269 4 33 cML_o4 rIL_o4 1110 40 54 20514565 1032214914 = (20547904, 1038276119) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 204 65 65 29 269 4 33 cML_o4 rIL_o4 1110 40 14 20547904 1038276119 = (20547904, 1038276119) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 204 65 65 29 269 4 33 cML_o4 rIL_o4 1110 14 0 20547904 1038276119 = (20547904, 1038276119) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 204 65 65 29 269 4 = (20547904, 1038276119) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 65 + 269 = 40 + 294 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 294 = 40 + 254 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 254 = 40 + 214 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 214 = 40 + 174 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 174 = 40 + 134 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 134 = 40 + 94 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 94 = 40 + 54 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 54 = 40 + 14 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  exact hPK_o4_8
private theorem row_o4_ok : rowCheck win8.lo win8.hi 1 (win8.ones 4) = true := by
  change rowCheck 1941 2110 1 ⟨150, 204, 65, 65, 29, 4, 21364⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win8.o5: S=158, D=215, w=68, t=68, u=31, g=5, A=37197
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 624, 656, 688, 720, 751, 781, 810, 838, 865, 891, 916, 940, 963, 985, 1006, 1026, 1045, 1063, 1080, 1096, 1111, 1125, 1138, 1150, 1161, 1171, 1180, 1188, 1195, 1201, 1206, 1210, 1213, 1215]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215]
private theorem hMF_o5 : cFastB 68 68 31 283 68 68 = 1216 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1216 = 34 := by decide +kernel
private theorem hML_o5 : buildCMid 68 68 31 283 (nmin (215 + 1) 68) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1216 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 215 68 68 31 = (221312, 27428400, 9712064) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 158 68 68 31 80 136 0 = 857219 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 158 68 68 31 80 56 857219 = 6971004 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 158 68 68 31 56 0 6971004 = 10168427 := by decide +kernel
private theorem hTR_o5 : triRankFastB 158 215 68 68 31 = 10168427 := by
  apply triRankFastB_of_chunk
  rw [show 215 + 1 = 80 + 136 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 136 = 80 + 56 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 215 68 68 31 283 5 34 cML_o5 rIL_o5 1216 40 311 0 0 = (1145151, 10314729) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 215 68 68 31 283 5 34 cML_o5 rIL_o5 1216 40 271 1145151 10314729 = (7438207, 97446568) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 215 68 68 31 283 5 34 cML_o5 rIL_o5 1216 40 231 7438207 97446568 = (14546953, 347604106) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 215 68 68 31 283 5 34 cML_o5 rIL_o5 1216 40 191 14546953 347604106 = (19788670, 729540468) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 215 68 68 31 283 5 34 cML_o5 rIL_o5 1216 40 151 19788670 729540468 = (23084790, 1098890948) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 215 68 68 31 283 5 34 cML_o5 rIL_o5 1216 40 111 23084790 1098890948 = (24470985, 1306095203) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 215 68 68 31 283 5 34 cML_o5 rIL_o5 1216 40 71 24470985 1306095203 = (24614110, 1332203227) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 215 68 68 31 283 5 34 cML_o5 rIL_o5 1216 40 31 24614110 1332203227 = (24614110, 1332203227) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 215 68 68 31 283 5 34 cML_o5 rIL_o5 1216 31 0 24614110 1332203227 = (24614110, 1332203227) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 215 68 68 31 283 5 = (24614110, 1332203227) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 68 + 283 = 40 + 311 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 311 = 40 + 271 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 271 = 40 + 231 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 231 = 40 + 191 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 191 = 40 + 151 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 151 = 40 + 111 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 111 = 40 + 71 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 71 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  exact hPK_o5_8
private theorem row_o5_ok : rowCheck win8.lo win8.hi 1 (win8.ones 5) = true := by
  change rowCheck 1941 2110 1 ⟨158, 215, 68, 68, 31, 5, 37197⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win8.o6: S=165, D=224, w=72, t=72, u=33, g=6, A=30702
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 663, 697, 731, 765, 799, 832, 864, 895, 925, 954, 982, 1009, 1035, 1060, 1084, 1107, 1129, 1150, 1170, 1189, 1207, 1224, 1240, 1255, 1269, 1282, 1294, 1305, 1315, 1324, 1332, 1339, 1345, 1350, 1354, 1357, 1359]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343]
private theorem hMF_o6 : cFastB 72 72 33 296 72 72 = 1360 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1360 = 36 := by decide +kernel
private theorem hML_o6 : buildCMid 72 72 33 296 (nmin (224 + 1) 72) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1360 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 224 72 72 33 = (257040, 33259140, 11945475) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 165 72 72 33 80 145 0 = 947748 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 165 72 72 33 80 65 947748 = 7633906 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 165 72 72 33 65 0 7633906 = 12333840 := by decide +kernel
private theorem hTR_o6 : triRankFastB 165 224 72 72 33 = 12333840 := by
  apply triRankFastB_of_chunk
  rw [show 224 + 1 = 80 + 145 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 145 = 80 + 65 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 224 72 72 33 296 6 36 cML_o6 rIL_o6 1360 40 328 0 0 = (1192751, 11934592) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 224 72 72 33 296 6 36 cML_o6 rIL_o6 1360 40 288 1192751 11934592 = (8017936, 110261078) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 224 72 72 33 296 6 36 cML_o6 rIL_o6 1360 40 248 8017936 110261078 = (16440350, 393826929) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 224 72 72 33 296 6 36 cML_o6 rIL_o6 1360 40 208 16440350 393826929 = (22812195, 843848686) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 224 72 72 33 296 6 36 cML_o6 rIL_o6 1360 40 168 22812195 843848686 = (27008235, 1305309526) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 224 72 72 33 296 6 36 cML_o6 rIL_o6 1360 40 128 27008235 1305309526 = (29040536, 1606231243) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 224 72 72 33 296 6 36 cML_o6 rIL_o6 1360 40 88 29040536 1606231243 = (29400826, 1671963433) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 224 72 72 33 296 6 36 cML_o6 rIL_o6 1360 40 48 29400826 1671963433 = (29400826, 1671963433) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 224 72 72 33 296 6 36 cML_o6 rIL_o6 1360 40 8 29400826 1671963433 = (29400826, 1671963433) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 224 72 72 33 296 6 36 cML_o6 rIL_o6 1360 8 0 29400826 1671963433 = (29400826, 1671963433) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 224 72 72 33 296 6 = (29400826, 1671963433) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 72 + 296 = 40 + 328 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 328 = 40 + 288 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 288 = 40 + 248 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 248 = 40 + 208 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 208 = 40 + 168 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 168 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  exact hPK_o6_9
private theorem row_o6_ok : rowCheck win8.lo win8.hi 1 (win8.ones 6) = true := by
  change rowCheck 1941 2110 1 ⟨165, 224, 72, 72, 33, 6, 30702⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win8.o7: S=173, D=235, w=75, t=75, u=35, g=7, A=31641
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 738, 774, 810, 846, 881, 915, 948, 980, 1011, 1041, 1070, 1098, 1125, 1151, 1176, 1200, 1223, 1245, 1266, 1286, 1305, 1323, 1340, 1356, 1371, 1385, 1398, 1410, 1421, 1431, 1440, 1448, 1455, 1461, 1466, 1470, 1473, 1475]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437]
private theorem hMF_o7 : cFastB 75 75 35 310 75 75 = 1476 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1476 = 38 := by decide +kernel
private theorem hML_o7 : buildCMid 75 75 35 310 (nmin (235 + 1) 75) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1476 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 235 75 75 35 = (292986, 39736380, 14205960) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 173 75 75 35 80 156 0 = 965293 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 173 75 75 35 80 76 965293 = 7925393 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 173 75 75 35 76 0 7925393 = 14742791 := by decide +kernel
private theorem hTR_o7 : triRankFastB 173 235 75 75 35 = 14742791 := by
  apply triRankFastB_of_chunk
  rw [show 235 + 1 = 80 + 156 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 156 = 80 + 76 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  exact hTR_o7_2
private theorem hPK_o7_0 : pluckerChunk 235 75 75 35 310 7 38 cML_o7 rIL_o7 1476 40 345 0 0 = (1252251, 13780233) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 235 75 75 35 310 7 38 cML_o7 rIL_o7 1476 40 305 1252251 13780233 = (8588031, 125016170) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 235 75 75 35 310 7 38 cML_o7 rIL_o7 1476 40 265 8588031 125016170 = (18338196, 446344415) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 235 75 75 35 310 7 38 cML_o7 rIL_o7 1476 40 225 18338196 446344415 = (25891832, 970901068) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 235 75 75 35 310 7 38 cML_o7 rIL_o7 1476 40 185 25891832 970901068 = (31084552, 1536484148) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 235 75 75 35 310 7 38 cML_o7 rIL_o7 1476 40 145 31084552 1536484148 = (33916953, 1954460671) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 235 75 75 35 310 7 38 cML_o7 rIL_o7 1476 40 105 33916953 1954460671 = (34678983, 2094354669) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 235 75 75 35 310 7 38 cML_o7 rIL_o7 1476 40 65 34678983 2094354669 = (34689842, 2096726403) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 235 75 75 35 310 7 38 cML_o7 rIL_o7 1476 40 25 34689842 2096726403 = (34689842, 2096726403) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 235 75 75 35 310 7 38 cML_o7 rIL_o7 1476 25 0 34689842 2096726403 = (34689842, 2096726403) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 235 75 75 35 310 7 = (34689842, 2096726403) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 75 + 310 = 40 + 345 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 345 = 40 + 305 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 305 = 40 + 265 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 265 = 40 + 225 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 225 = 40 + 185 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 185 = 40 + 145 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 145 = 40 + 105 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 105 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  exact hPK_o7_9
private theorem row_o7_ok : rowCheck win8.lo win8.hi 1 (win8.ones 7) = true := by
  change rowCheck 1941 2110 1 ⟨173, 235, 75, 75, 35, 7, 31641⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win8.o8: S=181, D=246, w=79, t=79, u=35, g=8, A=34039
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 738, 774, 810, 846, 882, 918, 954, 990, 1025, 1059, 1092, 1124, 1155, 1185, 1214, 1242, 1269, 1295, 1320, 1344, 1367, 1389, 1410, 1430, 1449, 1467, 1484, 1500, 1515, 1529, 1542, 1554, 1565, 1575, 1584, 1592, 1599, 1605, 1610, 1614, 1617, 1619]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614]
private theorem hMF_o8 : cFastB 79 79 35 325 79 79 = 1620 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1620 = 40 := by decide +kernel
private theorem hML_o8 : buildCMid 79 79 35 325 (nmin (246 + 1) 79) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1620 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 246 79 79 35 = (336150, 47761380, 17100210) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 181 79 79 35 80 167 0 = 1013064 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 181 79 79 35 80 87 1013064 = 8338440 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 181 79 79 35 80 7 8338440 = 17646984 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 181 79 79 35 7 0 17646984 = 17661810 := by decide +kernel
private theorem hTR_o8 : triRankFastB 181 246 79 79 35 = 17661810 := by
  apply triRankFastB_of_chunk
  rw [show 246 + 1 = 80 + 167 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 167 = 80 + 87 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 87 = 80 + 7 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 246 79 79 35 325 8 40 cML_o8 rIL_o8 1620 40 364 0 0 = (1311751, 15744874) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 246 79 79 35 325 8 40 cML_o8 rIL_o8 1620 40 324 1311751 15744874 = (9101801, 140633153) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 246 79 79 35 325 8 40 cML_o8 rIL_o8 1620 40 284 9101801 140633153 = (20472286, 501993803) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 246 79 79 35 325 8 40 cML_o8 rIL_o8 1620 40 244 20472286 501993803 = (29488471, 1109541869) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 246 79 79 35 325 8 40 cML_o8 rIL_o8 1620 40 204 29488471 1109541869 = (35915471, 1796739069) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 246 79 79 35 325 8 40 cML_o8 rIL_o8 1620 40 164 35915471 1796739069 = (39750472, 2356576437) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 246 79 79 35 325 8 40 cML_o8 rIL_o8 1620 40 124 39750472 2356576437 = (41135592, 2610291881) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 246 79 79 35 325 8 40 cML_o8 rIL_o8 1620 40 84 41135592 2610291881 = (41225906, 2629890416) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 246 79 79 35 325 8 40 cML_o8 rIL_o8 1620 40 44 41225906 2629890416 = (41225906, 2629890416) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 246 79 79 35 325 8 40 cML_o8 rIL_o8 1620 40 4 41225906 2629890416 = (41225906, 2629890416) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 246 79 79 35 325 8 40 cML_o8 rIL_o8 1620 4 0 41225906 2629890416 = (41225906, 2629890416) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 246 79 79 35 325 8 = (41225906, 2629890416) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 79 + 325 = 40 + 364 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 364 = 40 + 324 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 324 = 40 + 284 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 284 = 40 + 244 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 244 = 40 + 204 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 204 = 40 + 164 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 164 = 40 + 124 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 124 = 40 + 84 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 84 = 40 + 44 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 44 = 40 + 4 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  exact hPK_o8_10
private theorem row_o8_ok : rowCheck win8.lo win8.hi 1 (win8.ones 8) = true := by
  change rowCheck 1941 2110 1 ⟨181, 246, 79, 79, 35, 8, 34039⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win8.o9: S=145, D=197, w=63, t=63, u=28, g=1, A=796
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 609, 638, 666, 693, 719, 744, 768, 791, 813, 834, 854, 873, 891, 908, 924, 939, 953, 966, 978, 989, 999, 1008, 1016, 1023, 1029, 1034, 1038, 1041, 1043]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021]
private theorem hMF_o9 : cFastB 63 63 28 260 63 63 = 1044 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1044 = 32 := by decide +kernel
private theorem hML_o9 : buildCMid 63 63 28 260 (nmin (197 + 1) 63) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1044 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 197 63 63 28 = (173826, 19766748, 7047348) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 145 63 63 28 80 118 0 = 825798 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 145 63 63 28 80 38 825798 = 6195262 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 145 63 63 28 38 0 6195262 = 7335109 := by decide +kernel
private theorem hTR_o9 : triRankFastB 145 197 63 63 28 = 7335109 := by
  apply triRankFastB_of_chunk
  rw [show 197 + 1 = 80 + 118 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 118 = 80 + 38 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 197 63 63 28 260 1 32 cML_o9 rIL_o9 1044 40 283 0 0 = (1061851, 5319879) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 197 63 63 28 260 1 32 cML_o9 rIL_o9 1044 40 243 1061851 5319879 = (6484443, 60761886) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 197 63 63 28 260 1 32 cML_o9 rIL_o9 1044 40 203 6484443 60761886 = (12097169, 236657032) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 197 63 63 28 260 1 32 cML_o9 rIL_o9 1044 40 163 12097169 236657032 = (16117324, 512375579) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 197 63 63 28 260 1 32 cML_o9 rIL_o9 1044 40 123 16117324 512375579 = (18467099, 764770849) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 197 63 63 28 260 1 32 cML_o9 rIL_o9 1044 40 83 18467099 764770849 = (19244949, 876439664) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 197 63 63 28 260 1 32 cML_o9 rIL_o9 1044 40 43 19244949 876439664 = (19272864, 881348487) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 197 63 63 28 260 1 32 cML_o9 rIL_o9 1044 40 3 19272864 881348487 = (19272864, 881348487) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 197 63 63 28 260 1 32 cML_o9 rIL_o9 1044 3 0 19272864 881348487 = (19272864, 881348487) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 197 63 63 28 260 1 = (19272864, 881348487) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 63 + 260 = 40 + 283 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 283 = 40 + 243 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 243 = 40 + 203 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 203 = 40 + 163 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 163 = 40 + 123 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 123 = 40 + 83 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 83 = 40 + 43 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 43 = 40 + 3 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  exact hPK_o9_8
private theorem row_o9_ok : rowCheck win8.lo win8.hi 1 (win8.ones 9) = true := by
  change rowCheck 1941 2110 1 ⟨145, 197, 63, 63, 28, 1, 796⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win8.h0: S=51, D=69, w=22, t=22, u=10, g=1, A=81
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 98, 107, 115, 122, 128, 133, 137, 140, 142]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141]
private theorem hMF_h0 : cFastB 22 22 10 91 22 22 = 143 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 143 = 11 := by decide +kernel
private theorem hML_h0 : buildCMid 22 22 10 91 (nmin (69 + 1) 22) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 143 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 69 22 22 10 = (8437, 335764, 118580) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 51 22 22 10 70 0 0 = 127480 := by decide +kernel
private theorem hTR_h0 : triRankFastB 51 69 22 22 10 = 127480 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 69 22 22 10 91 1 11 cML_h0 rIL_h0 143 40 73 0 0 = (189629, 1437608) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 69 22 22 10 91 1 11 cML_h0 rIL_h0 143 40 33 189629 1437608 = (312929, 5309853) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 69 22 22 10 91 1 11 cML_h0 rIL_h0 143 33 0 312929 5309853 = (314329, 5393926) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 69 22 22 10 91 1 = (314329, 5393926) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 22 + 91 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  exact hPK_h0_2
private theorem row_h0_ok : rowCheck win8.lo win8.hi 2 (win8.h0) = true := by
  change rowCheck 1941 2110 2 ⟨51, 69, 22, 22, 10, 1, 81⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win8.h1: S=125, D=170, w=55, t=55, u=25, g=15, A=159
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 506, 530, 553, 575, 596, 616, 635, 653, 670, 686, 701, 715, 728, 740, 751, 761, 770, 778, 785, 791, 796, 800, 803, 805]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510, 540, 570, 601, 632, 664, 696, 729, 762, 796]
private theorem hMF_h1 : cFastB 55 55 25 225 55 55 = 806 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 806 = 28 := by decide +kernel
private theorem hML_h1 : buildCMid 55 55 25 225 (nmin (170 + 1) 55) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 15 806 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 170 55 55 25 = (115661, 11366615, 4096885) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 125 55 55 25 80 91 0 = 748110 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 125 55 55 25 80 11 748110 = 4163669 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 125 55 55 25 11 0 4163669 = 4197274 := by decide +kernel
private theorem hTR_h1 : triRankFastB 125 170 55 55 25 = 4197274 := by
  apply triRankFastB_of_chunk
  rw [show 170 + 1 = 80 + 91 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  rw [show 91 = 80 + 11 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_1]
  exact hTR_h1_2
private theorem hPK_h1_0 : pluckerChunk 170 55 55 25 225 15 28 cML_h1 rIL_h1 806 40 240 0 0 = (817901, 15557344) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 170 55 55 25 225 15 28 cML_h1 rIL_h1 806 40 200 817901 15557344 = (4187426, 112967884) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 170 55 55 25 225 15 28 cML_h1 rIL_h1 806 40 160 4187426 112967884 = (6713026, 274112944) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 170 55 55 25 225 15 28 cML_h1 rIL_h1 806 40 120 6713026 274112944 = (7949065, 400668487) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 170 55 55 25 225 15 28 cML_h1 rIL_h1 806 40 80 7949065 400668487 = (8117594, 423562744) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 170 55 55 25 225 15 28 cML_h1 rIL_h1 806 40 40 8117594 423562744 = (8117594, 423562744) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 170 55 55 25 225 15 28 cML_h1 rIL_h1 806 40 0 8117594 423562744 = (8117594, 423562744) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 170 55 55 25 225 15 = (8117594, 423562744) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 55 + 225 = 40 + 240 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 240 = 40 + 200 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 200 = 40 + 160 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 160 = 40 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 120 = 40 + 80 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 80 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  exact hPK_h1_6
private theorem row_h1_ok : rowCheck win8.lo win8.hi 2 (win8.h1) = true := by
  change rowCheck 1941 2110 2 ⟨125, 170, 55, 55, 25, 15, 159⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win8_ok : windowCheck win8 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
