import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win10.o0: S=101, D=137, w=43, t=42, u=19, g=0, A=65630
private def cML_o0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 329, 347, 364, 380, 395, 409, 422, 434, 445, 455, 464, 472, 479, 485, 490, 494, 497]
private def rIL_o0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342, 361, 380, 400, 420, 441, 462, 484]
private theorem hMF_o0 : cFastB 43 42 19 180 42 43 = 499 := by decide +kernel
private theorem hsB_o0 : Nat.sqrt 499 = 22 := by decide +kernel
private theorem hML_o0 : buildCMid 43 42 19 180 (nmin (137 + 1) 42) 0 = cML_o0 := by decide +kernel
private theorem hRL_o0 : buildRInf 0 499 200 1 = rIL_o0 := by decide +kernel
private theorem hTS_o0 : triStatsFast 137 43 42 19 = (58155, 4586450, 1604095) := by decide +kernel
private theorem hTR_o0_0 : triRankChunk 101 43 42 19 80 58 0 = 576707 := by decide +kernel
private theorem hTR_o0_1 : triRankChunk 101 43 42 19 58 0 576707 = 1724192 := by decide +kernel
private theorem hTR_o0 : triRankFastB 101 137 43 42 19 = 1724192 := by
  apply triRankFastB_of_chunk
  rw [show 137 + 1 = 80 + 58 by decide, triRankChunk_add, Nat.zero_add, hTR_o0_0]
  exact hTR_o0_1
private theorem hPK_o0_0 : pluckerChunk 137 43 42 19 180 0 22 cML_o0 rIL_o0 499 40 183 0 0 = (710801, 2863327) := by decide +kernel
private theorem hPK_o0_1 : pluckerChunk 137 43 42 19 180 0 22 cML_o0 rIL_o0 499 40 143 710801 2863327 = (2721512, 32525695) := by decide +kernel
private theorem hPK_o0_2 : pluckerChunk 137 43 42 19 180 0 22 cML_o0 rIL_o0 499 40 103 2721512 32525695 = (4034781, 96248691) := by decide +kernel
private theorem hPK_o0_3 : pluckerChunk 137 43 42 19 180 0 22 cML_o0 rIL_o0 499 40 63 4034781 96248691 = (4556545, 140798570) := by decide +kernel
private theorem hPK_o0_4 : pluckerChunk 137 43 42 19 180 0 22 cML_o0 rIL_o0 499 40 23 4556545 140798570 = (4585655, 144168752) := by decide +kernel
private theorem hPK_o0_5 : pluckerChunk 137 43 42 19 180 0 22 cML_o0 rIL_o0 499 23 0 4585655 144168752 = (4585655, 144168752) := by decide +kernel
private theorem hPK_o0 : pluckerUGFast 137 43 42 19 180 0 = (4585655, 144168752) := by
  apply pluckerUGFast_of_chunk hMF_o0 hsB_o0 hML_o0 hRL_o0
  rw [show 43 + 180 = 40 + 183 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_0]
  rw [show 183 = 40 + 143 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_1]
  rw [show 143 = 40 + 103 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_2]
  rw [show 103 = 40 + 63 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_3]
  rw [show 63 = 40 + 23 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_4]
  exact hPK_o0_5
private theorem row_o0_ok : rowCheck win10.lo win10.hi 1 (win10.ones 0) = true := by
  change rowCheck 3476 3521 1 ⟨101, 137, 43, 42, 19, 0, 65630⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win10.o1: S=114, D=155, w=49, t=49, u=22, g=1, A=96541
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 413, 434, 454, 473, 491, 508, 524, 539, 553, 566, 578, 589, 599, 608, 616, 623, 629, 634, 638, 641, 643]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622]
private theorem hMF_o1 : cFastB 49 49 22 204 49 49 = 644 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 644 = 25 := by decide +kernel
private theorem hML_o1 : buildCMid 49 49 22 204 (nmin (155 + 1) 49) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 644 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 155 49 49 22 = (84686, 7565390, 2669840) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 114 49 49 22 80 76 0 = 650884 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 114 49 49 22 76 0 650884 = 2817303 := by decide +kernel
private theorem hTR_o1 : triRankFastB 114 155 49 49 22 = 2817303 := by
  apply triRankFastB_of_chunk
  rw [show 155 + 1 = 80 + 76 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  exact hTR_o1_1
private theorem hPK_o1_0 : pluckerChunk 155 49 49 22 204 1 25 cML_o1 rIL_o1 644 40 213 0 0 = (811951, 4077141) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 155 49 49 22 204 1 25 cML_o1 rIL_o1 644 40 173 811951 4077141 = (3731304, 43981988) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 155 49 49 22 204 1 25 cML_o1 rIL_o1 644 40 133 3731304 43981988 = (5921233, 142027188) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 155 49 49 22 204 1 25 cML_o1 rIL_o1 644 40 93 5921233 142027188 = (7082299, 238554064) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 155 49 49 22 204 1 25 cML_o1 rIL_o1 644 40 53 7082299 238554064 = (7329489, 267425796) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 155 49 49 22 204 1 25 cML_o1 rIL_o1 644 40 13 7329489 267425796 = (7329511, 267429153) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 155 49 49 22 204 1 25 cML_o1 rIL_o1 644 13 0 7329511 267429153 = (7329511, 267429153) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 155 49 49 22 204 1 = (7329511, 267429153) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 49 + 204 = 40 + 213 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 213 = 40 + 173 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 173 = 40 + 133 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 133 = 40 + 93 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 93 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win10.lo win10.hi 1 (win10.ones 1) = true := by
  change rowCheck 3476 3521 1 ⟨114, 155, 49, 49, 22, 1, 96541⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win10.o2: S=128, D=174, w=56, t=56, u=25, g=2, A=48270
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 532, 556, 579, 601, 622, 642, 661, 679, 696, 712, 727, 741, 754, 766, 777, 787, 796, 804, 811, 817, 822, 826, 829, 831]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803]
private theorem hMF_o2 : cFastB 56 56 25 230 56 56 = 832 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 832 = 28 := by decide +kernel
private theorem hML_o2 : buildCMid 56 56 25 230 (nmin (174 + 1) 56) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 832 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 174 56 56 25 = (122304, 12293840, 4405609) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 128 56 56 25 80 95 0 = 752602 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 128 56 56 25 80 15 752602 = 4471364 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 128 56 56 25 15 0 4471364 = 4551264 := by decide +kernel
private theorem hTR_o2 : triRankFastB 128 174 56 56 25 = 4551264 := by
  apply triRankFastB_of_chunk
  rw [show 174 + 1 = 80 + 95 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 95 = 80 + 15 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 174 56 56 25 230 2 28 cML_o2 rIL_o2 832 40 246 0 0 = (919051, 5528794) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 174 56 56 25 230 2 28 cML_o2 rIL_o2 832 40 206 919051 5528794 = (4959400, 57362380) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 174 56 56 25 230 2 28 cML_o2 rIL_o2 832 40 166 4959400 57362380 = (8476444, 198161721) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 174 56 56 25 230 2 28 cML_o2 rIL_o2 832 40 126 8476444 198161721 = (10674444, 371092041) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 174 56 56 25 230 2 28 cML_o2 rIL_o2 832 40 86 10674444 371092041 = (11562110, 473813444) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 174 56 56 25 230 2 28 cML_o2 rIL_o2 832 40 46 11562110 473813444 = (11629424, 483732623) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 174 56 56 25 230 2 28 cML_o2 rIL_o2 832 40 6 11629424 483732623 = (11629424, 483732623) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 174 56 56 25 230 2 28 cML_o2 rIL_o2 832 6 0 11629424 483732623 = (11629424, 483732623) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 174 56 56 25 230 2 = (11629424, 483732623) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 56 + 230 = 40 + 246 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 246 = 40 + 206 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 206 = 40 + 166 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 166 = 40 + 126 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 126 = 40 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 86 = 40 + 46 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 46 = 40 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  exact hPK_o2_7
private theorem row_o2_ok : rowCheck win10.lo win10.hi 1 (win10.ones 2) = true := by
  change rowCheck 3476 3521 1 ⟨128, 174, 56, 56, 25, 2, 48270⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win10.o3: S=142, D=194, w=61, t=61, u=27, g=3, A=57329
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 602, 629, 655, 680, 704, 727, 749, 770, 790, 809, 827, 844, 860, 875, 889, 902, 914, 925, 935, 944, 952, 959, 965, 970, 974, 977, 979]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974]
private theorem hMF_o3 : cFastB 61 61 27 255 61 61 = 980 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 980 = 31 := by decide +kernel
private theorem hML_o3 : buildCMid 61 61 27 255 (nmin (194 + 1) 61) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 980 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 194 61 61 27 = (161210, 18013870, 6328252) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 142 61 61 27 80 115 0 = 752910 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 142 61 61 27 80 35 752910 = 5736768 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 142 61 61 27 35 0 5736768 = 6632775 := by decide +kernel
private theorem hTR_o3 : triRankFastB 142 194 61 61 27 = 6632775 := by
  apply triRankFastB_of_chunk
  rw [show 194 + 1 = 80 + 115 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 115 = 80 + 35 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 194 61 61 27 255 3 31 cML_o3 rIL_o3 980 40 276 0 0 = (1032101, 7236136) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 194 61 61 27 255 3 31 cML_o3 rIL_o3 980 40 236 1032101 7236136 = (6104080, 72590766) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 194 61 61 27 255 3 31 cML_o3 rIL_o3 980 40 196 6104080 72590766 = (11043055, 258012150) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 194 61 61 27 255 3 31 cML_o3 rIL_o3 980 40 156 11043055 258012150 = (14445455, 516503750) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 194 61 61 27 255 3 31 cML_o3 rIL_o3 980 40 116 14445455 516503750 = (16280230, 726583079) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 194 61 61 27 255 3 31 cML_o3 rIL_o3 980 40 76 16280230 726583079 = (16728190, 793502885) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 194 61 61 27 255 3 31 cML_o3 rIL_o3 980 40 36 16728190 793502885 = (16730070, 793848562) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 194 61 61 27 255 3 31 cML_o3 rIL_o3 980 36 0 16730070 793848562 = (16730070, 793848562) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 194 61 61 27 255 3 = (16730070, 793848562) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 61 + 255 = 40 + 276 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 276 = 40 + 236 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 236 = 40 + 196 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 196 = 40 + 156 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 156 = 40 + 116 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 116 = 40 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 76 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  exact hPK_o3_7
private theorem row_o3_ok : rowCheck win10.lo win10.hi 1 (win10.ones 3) = true := by
  change rowCheck 3476 3521 1 ⟨142, 194, 61, 61, 27, 3, 57329⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win10.o4: S=156, D=213, w=67, t=67, u=29, g=4, A=44464
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 675, 705, 735, 764, 792, 819, 845, 870, 894, 917, 939, 960, 980, 999, 1017, 1034, 1050, 1065, 1079, 1092, 1104, 1115, 1125, 1134, 1142, 1149, 1155, 1160, 1164, 1167, 1169]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160]
private theorem hMF_o4 : cFastB 67 67 29 280 67 67 = 1170 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1170 = 34 := by decide +kernel
private theorem hML_o4 : buildCMid 67 67 29 280 (nmin (213 + 1) 67) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1170 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 213 67 67 29 = (211185, 25910625, 9089680) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 156 67 67 29 80 134 0 = 811380 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 156 67 67 29 80 54 811380 = 6680319 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 156 67 67 29 54 0 6680319 = 9547599 := by decide +kernel
private theorem hTR_o4 : triRankFastB 156 213 67 67 29 = 9547599 := by
  apply triRankFastB_of_chunk
  rw [show 213 + 1 = 80 + 134 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 134 = 80 + 54 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 213 67 67 29 280 4 34 cML_o4 rIL_o4 1170 40 307 0 0 = (1139201, 9122139) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 213 67 67 29 280 4 34 cML_o4 rIL_o4 1170 40 267 1139201 9122139 = (7295534, 89054962) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 213 67 67 29 280 4 34 cML_o4 rIL_o4 1170 40 227 7295534 89054962 = (14103901, 323010286) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 213 67 67 29 280 4 34 cML_o4 rIL_o4 1170 40 187 14103901 323010286 = (19120296, 683777658) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 213 67 67 29 280 4 34 cML_o4 rIL_o4 1170 40 147 19120296 683777658 = (22264696, 1033080558) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 213 67 67 29 280 4 34 cML_o4 rIL_o4 1170 40 107 22264696 1033080558 = (23574341, 1227482718) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 213 67 67 29 280 4 34 cML_o4 rIL_o4 1170 40 67 23574341 1227482718 = (23703991, 1250981822) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 213 67 67 29 280 4 34 cML_o4 rIL_o4 1170 40 27 23703991 1250981822 = (23703991, 1250981822) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 213 67 67 29 280 4 34 cML_o4 rIL_o4 1170 27 0 23703991 1250981822 = (23703991, 1250981822) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 213 67 67 29 280 4 = (23703991, 1250981822) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 67 + 280 = 40 + 307 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 307 = 40 + 267 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 267 = 40 + 227 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 227 = 40 + 187 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 187 = 40 + 147 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 147 = 40 + 107 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 107 = 40 + 67 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 67 = 40 + 27 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  exact hPK_o4_8
private theorem row_o4_ok : rowCheck win10.lo win10.hi 1 (win10.ones 4) = true := by
  change rowCheck 3476 3521 1 ⟨156, 213, 67, 67, 29, 4, 44464⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win10.o5: S=170, D=231, w=74, t=70, u=33, g=5, A=99638
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 663, 697, 731, 765, 799, 833, 867, 900, 932, 963, 993, 1022, 1050, 1077, 1103, 1128, 1152, 1175, 1197, 1218, 1238, 1257, 1275, 1292, 1308, 1323, 1337, 1350, 1362, 1373, 1383, 1392, 1400, 1407, 1413]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399]
private theorem hMF_o5 : cFastB 74 70 33 305 70 74 = 1418 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1418 = 37 := by decide +kernel
private theorem hML_o5 : buildCMid 74 70 33 305 (nmin (231 + 1) 70) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1418 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 231 74 70 33 = (276860, 36897624, 13157298) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 170 74 70 33 80 152 0 = 939598 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 170 74 70 33 80 72 939598 = 7722947 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 170 74 70 33 72 0 7722947 = 13694243 := by decide +kernel
private theorem hTR_o5 : triRankFastB 170 231 74 70 33 = 13694243 := by
  apply triRankFastB_of_chunk
  rw [show 231 + 1 = 80 + 152 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 152 = 80 + 72 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 231 74 70 33 305 5 37 cML_o5 rIL_o5 1418 40 339 0 0 = (1240351, 11168953) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 231 74 70 33 305 5 37 cML_o5 rIL_o5 1418 40 299 1240351 11168953 = (8436813, 106549736) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 231 74 70 33 305 5 37 cML_o5 rIL_o5 1418 40 259 8436813 106549736 = (17744186, 392713322) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 231 74 70 33 305 5 37 cML_o5 rIL_o5 1418 40 219 17744186 392713322 = (24965728, 874561395) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 231 74 70 33 305 5 37 cML_o5 rIL_o5 1418 40 179 24965728 874561395 = (29919328, 1400374155) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 231 74 70 33 305 5 37 cML_o5 rIL_o5 1418 40 139 29919328 1400374155 = (32606319, 1789114597) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 231 74 70 33 305 5 37 cML_o5 rIL_o5 1418 40 99 32606319 1789114597 = (33321269, 1918119288) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 231 74 70 33 305 5 37 cML_o5 rIL_o5 1418 40 59 33321269 1918119288 = (33330588, 1920123911) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 231 74 70 33 305 5 37 cML_o5 rIL_o5 1418 40 19 33330588 1920123911 = (33330588, 1920123911) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 231 74 70 33 305 5 37 cML_o5 rIL_o5 1418 19 0 33330588 1920123911 = (33330588, 1920123911) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 231 74 70 33 305 5 = (33330588, 1920123911) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 74 + 305 = 40 + 339 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 339 = 40 + 299 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 299 = 40 + 259 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 259 = 40 + 219 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 219 = 40 + 179 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 179 = 40 + 139 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 139 = 40 + 99 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 99 = 40 + 59 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 59 = 40 + 19 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  exact hPK_o5_9
private theorem row_o5_ok : rowCheck win10.lo win10.hi 1 (win10.ones 5) = true := by
  change rowCheck 3476 3521 1 ⟨170, 231, 74, 70, 33, 5, 99638⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win10.o6: S=180, D=245, w=78, t=78, u=34, g=6, A=45969
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 735, 770, 805, 840, 875, 910, 945, 980, 1014, 1047, 1079, 1110, 1140, 1169, 1197, 1224, 1250, 1275, 1299, 1322, 1344, 1365, 1385, 1404, 1422, 1439, 1455, 1470, 1484, 1497, 1509, 1520, 1530, 1539, 1547, 1554, 1560, 1565, 1569, 1572, 1574]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537]
private theorem hMF_o6 : cFastB 78 78 34 323 78 78 = 1575 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1575 = 39 := by decide +kernel
private theorem hML_o6 : buildCMid 78 78 34 323 (nmin (245 + 1) 78) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1575 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 245 78 78 34 = (326025, 46082400, 16353120) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 180 78 78 34 80 166 0 = 967474 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 180 78 78 34 80 86 967474 = 8080730 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 180 78 78 34 80 6 8080730 = 17018960 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 180 78 78 34 6 0 17018960 = 17028830 := by decide +kernel
private theorem hTR_o6 : triRankFastB 180 245 78 78 34 = 17028830 := by
  apply triRankFastB_of_chunk
  rw [show 245 + 1 = 80 + 166 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 166 = 80 + 86 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 86 = 80 + 6 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  exact hTR_o6_3
private theorem hPK_o6_0 : pluckerChunk 245 78 78 34 323 6 39 cML_o6 rIL_o6 1575 40 361 0 0 = (1317701, 13180711) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 245 78 78 34 323 6 39 cML_o6 rIL_o6 1575 40 321 1317701 13180711 = (9129091, 122991591) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 245 78 78 34 323 6 39 cML_o6 rIL_o6 1575 40 281 9129091 122991591 = (20296325, 452547383) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 245 78 78 34 323 6 39 cML_o6 rIL_o6 1575 40 241 20296325 452547383 = (29218184, 1026801983) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 245 78 78 34 323 6 39 cML_o6 rIL_o6 1575 40 201 29218184 1026801983 = (35624844, 1692133623) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 245 78 78 34 323 6 39 cML_o6 rIL_o6 1575 40 161 35624844 1692133623 = (39511504, 2247558063) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 245 78 78 34 323 6 39 cML_o6 rIL_o6 1575 40 121 39511504 2247558063 = (40995869, 2514942381) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 245 78 78 34 323 6 39 cML_o6 rIL_o6 1575 40 81 40995869 2514942381 = (41116743, 2540778659) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 245 78 78 34 323 6 39 cML_o6 rIL_o6 1575 40 41 41116743 2540778659 = (41116743, 2540778659) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 245 78 78 34 323 6 39 cML_o6 rIL_o6 1575 40 1 41116743 2540778659 = (41116743, 2540778659) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 245 78 78 34 323 6 39 cML_o6 rIL_o6 1575 1 0 41116743 2540778659 = (41116743, 2540778659) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 245 78 78 34 323 6 = (41116743, 2540778659) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 78 + 323 = 40 + 361 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 361 = 40 + 321 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 321 = 40 + 281 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 281 = 40 + 241 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 241 = 40 + 201 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 201 = 40 + 161 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 161 = 40 + 121 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 121 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  exact hPK_o6_10
private theorem row_o6_ok : rowCheck win10.lo win10.hi 1 (win10.ones 6) = true := by
  change rowCheck 3476 3521 1 ⟨180, 245, 78, 78, 34, 6, 45969⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win10.o7: S=194, D=264, w=83, t=83, u=36, g=7, A=57811
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 740, 777, 814, 851, 888, 925, 962, 999, 1036, 1073, 1110, 1146, 1181, 1215, 1248, 1280, 1311, 1341, 1370, 1398, 1425, 1451, 1476, 1500, 1523, 1545, 1566, 1586, 1605, 1623, 1640, 1656, 1671, 1685, 1698, 1710, 1721, 1731, 1740, 1748, 1755, 1761, 1766, 1770, 1773, 1775]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765]
private theorem hMF_o7 : cFastB 83 83 36 347 83 83 = 1776 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1776 = 42 := by decide +kernel
private theorem hML_o7 : buildCMid 83 83 36 347 (nmin (264 + 1) 83) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1776 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 264 83 83 36 = (396936, 60360320, 21188938) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 194 83 83 36 80 185 0 = 987077 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 194 83 83 36 80 105 987077 = 8447763 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 194 83 83 36 80 25 8447763 = 21878707 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 194 83 83 36 25 0 21878707 = 22393507 := by decide +kernel
private theorem hTR_o7 : triRankFastB 194 264 83 83 36 = 22393507 := by
  apply triRankFastB_of_chunk
  rw [show 264 + 1 = 80 + 185 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 185 = 80 + 105 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 105 = 80 + 25 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 264 83 83 36 347 7 42 cML_o7 rIL_o7 1776 40 390 0 0 = (1424801, 15673614) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 264 83 83 36 347 7 42 cML_o7 rIL_o7 1776 40 350 1424801 15673614 = (9965601, 143775636) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 264 83 83 36 347 7 42 cML_o7 rIL_o7 1776 40 310 9965601 143775636 = (23815942, 530498145) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 264 83 83 36 347 7 42 cML_o7 rIL_o7 1776 40 270 23815942 530498145 = (35282877, 1232799976) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 264 83 83 36 347 7 42 cML_o7 rIL_o7 1776 40 230 35282877 1232799976 = (43924077, 2102624696) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 264 83 83 36 347 7 42 cML_o7 rIL_o7 1776 40 190 43924077 2102624696 = (49723677, 2914983816) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 264 83 83 36 347 7 42 cML_o7 rIL_o7 1776 40 150 49723677 2914983816 = (52696787, 3445567008) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 264 83 83 36 347 7 42 cML_o7 rIL_o7 1776 40 110 52696787 3445567008 = (53387627, 3593680776) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 264 83 83 36 347 7 42 cML_o7 rIL_o7 1776 40 70 53387627 3593680776 = (53391555, 3594668069) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 264 83 83 36 347 7 42 cML_o7 rIL_o7 1776 40 30 53391555 3594668069 = (53391555, 3594668069) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 264 83 83 36 347 7 42 cML_o7 rIL_o7 1776 30 0 53391555 3594668069 = (53391555, 3594668069) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 264 83 83 36 347 7 = (53391555, 3594668069) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 83 + 347 = 40 + 390 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 390 = 40 + 350 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 350 = 40 + 310 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 310 = 40 + 270 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 270 = 40 + 230 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 230 = 40 + 190 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 190 = 40 + 150 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 150 = 40 + 110 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 110 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  exact hPK_o7_10
private theorem row_o7_ok : rowCheck win10.lo win10.hi 1 (win10.ones 7) = true := by
  change rowCheck 3476 3521 1 ⟨194, 264, 83, 83, 36, 7, 57811⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win10.o8: S=204, D=277, w=89, t=89, u=40, g=8, A=23341
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 902, 943, 984, 1025, 1066, 1107, 1148, 1189, 1230, 1270, 1309, 1347, 1384, 1420, 1455, 1489, 1522, 1554, 1585, 1615, 1644, 1672, 1699, 1725, 1750, 1774, 1797, 1819, 1840, 1860, 1879, 1897, 1914, 1930, 1945, 1959, 1972, 1984, 1995, 2005, 2014, 2022, 2029, 2035, 2040, 2044, 2047, 2049]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008]
private theorem hMF_o8 : cFastB 89 89 40 366 89 89 = 2050 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 2050 = 45 := by decide +kernel
private theorem hML_o8 : buildCMid 89 89 40 366 (nmin (277 + 1) 89) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 2050 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 277 89 89 40 = (478675, 76590050, 27480045) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 204 89 89 40 80 198 0 = 1139442 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 204 89 89 40 80 118 1139442 = 9434256 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 204 89 89 40 80 38 9434256 = 26620560 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 204 89 89 40 38 0 26620560 = 28361910 := by decide +kernel
private theorem hTR_o8 : triRankFastB 204 277 89 89 40 = 28361910 := by
  apply triRankFastB_of_chunk
  rw [show 277 + 1 = 80 + 198 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 198 = 80 + 118 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 118 = 80 + 38 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 277 89 89 40 366 8 45 cML_o8 rIL_o8 2050 40 415 0 0 = (1496201, 17953283) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 277 89 89 40 366 8 45 cML_o8 rIL_o8 2050 40 375 1496201 17953283 = (10514491, 162033403) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 277 89 89 40 366 8 45 cML_o8 rIL_o8 2050 40 335 10514491 162033403 = (27178641, 598252135) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 277 89 89 40 366 8 45 cML_o8 rIL_o8 2050 40 295 27178641 598252135 = (41599165, 1419456189) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 277 89 89 40 366 8 45 cML_o8 rIL_o8 2050 40 255 41599165 1419456189 = (52788925, 2493205609) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 277 89 89 40 366 8 45 cML_o8 rIL_o8 2050 40 215 52788925 2493205609 = (60698685, 3565055829) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 277 89 89 40 366 8 45 cML_o8 rIL_o8 2050 40 175 60698685 3565055829 = (65329359, 4372786445) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 277 89 89 40 366 8 45 cML_o8 rIL_o8 2050 40 135 65329359 4372786445 = (66965279, 4719128822) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 277 89 89 40 366 8 45 cML_o8 rIL_o8 2050 40 95 66965279 4719128822 = (67076815, 4746597246) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 277 89 89 40 366 8 45 cML_o8 rIL_o8 2050 40 55 67076815 4746597246 = (67076815, 4746597246) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 277 89 89 40 366 8 45 cML_o8 rIL_o8 2050 40 15 67076815 4746597246 = (67076815, 4746597246) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 277 89 89 40 366 8 45 cML_o8 rIL_o8 2050 15 0 67076815 4746597246 = (67076815, 4746597246) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 277 89 89 40 366 8 = (67076815, 4746597246) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 89 + 366 = 40 + 415 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 415 = 40 + 375 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 375 = 40 + 335 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 335 = 40 + 295 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 295 = 40 + 255 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 255 = 40 + 215 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 215 = 40 + 175 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 175 = 40 + 135 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 135 = 40 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 95 = 40 + 55 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 55 = 40 + 15 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  exact hPK_o8_11
private theorem row_o8_ok : rowCheck win10.lo win10.hi 1 (win10.ones 8) = true := by
  change rowCheck 3476 3521 1 ⟨204, 277, 89, 89, 40, 8, 23341⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win10.o9: S=162, D=220, w=73, t=73, u=32, g=1, A=797
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 726, 759, 792, 825, 858, 890, 921, 951, 980, 1008, 1035, 1061, 1086, 1110, 1133, 1155, 1176, 1196, 1215, 1233, 1250, 1266, 1281, 1295, 1308, 1320, 1331, 1341, 1350, 1358, 1365, 1371, 1376, 1380, 1383, 1385]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222, 1257, 1293, 1329, 1366]
private theorem hMF_o9 : cFastB 73 73 32 293 73 73 = 1386 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1386 = 37 := by decide +kernel
private theorem hML_o9 : buildCMid 73 73 32 293 (nmin (220 + 1) 73) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1386 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 220 73 73 32 = (255717, 32631060, 11991804) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 162 73 73 32 80 141 0 = 1018623 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 162 73 73 32 80 61 1018623 = 7913691 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 162 73 73 32 61 0 7913691 = 11976708 := by decide +kernel
private theorem hTR_o9 : triRankFastB 162 220 73 73 32 = 11976708 := by
  apply triRankFastB_of_chunk
  rw [show 220 + 1 = 80 + 141 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 141 = 80 + 61 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 220 73 73 32 293 1 37 cML_o9 rIL_o9 1386 40 326 0 0 = (1198701, 6000426) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 220 73 73 32 293 1 37 cML_o9 rIL_o9 1386 40 286 1198701 6000426 = (8091267, 69658252) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 220 73 73 32 293 1 37 cML_o9 rIL_o9 1386 40 246 8091267 69658252 = (16959427, 285076918) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 220 73 73 32 293 1 37 cML_o9 rIL_o9 1386 40 206 16959427 285076918 = (23926727, 686043538) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 220 73 73 32 293 1 37 cML_o9 rIL_o9 1386 40 166 23926727 686043538 = (28683607, 1146290758) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 220 73 73 32 293 1 37 cML_o9 rIL_o9 1386 40 126 28683607 1146290758 = (31229057, 1490214008) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 220 73 73 32 293 1 37 cML_o9 rIL_o9 1386 40 86 31229057 1490214008 = (31888077, 1602640438) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 220 73 73 32 293 1 37 cML_o9 rIL_o9 1386 40 46 31888077 1602640438 = (31895082, 1604078626) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 220 73 73 32 293 1 37 cML_o9 rIL_o9 1386 40 6 31895082 1604078626 = (31895082, 1604078626) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 220 73 73 32 293 1 37 cML_o9 rIL_o9 1386 6 0 31895082 1604078626 = (31895082, 1604078626) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 220 73 73 32 293 1 = (31895082, 1604078626) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 73 + 293 = 40 + 326 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 326 = 40 + 286 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 286 = 40 + 246 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 246 = 40 + 206 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 206 = 40 + 166 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 166 = 40 + 126 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 126 = 40 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 86 = 40 + 46 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  rw [show 46 = 40 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_8]
  exact hPK_o9_9
private theorem row_o9_ok : rowCheck win10.lo win10.hi 1 (win10.ones 9) = true := by
  change rowCheck 3476 3521 1 ⟨162, 220, 73, 73, 32, 1, 797⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win10.h0: S=33, D=45, w=13, t=13, u=5, g=1, A=70
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 44, 48, 51, 53]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53]
private theorem hMF_h0 : cFastB 13 13 5 58 13 13 = 54 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 54 = 7 := by decide +kernel
private theorem hML_h0 : buildCMid 13 13 5 58 (nmin (45 + 1) 13) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 54 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 45 13 13 5 = (2133, 54666, 17297) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 33 13 13 5 46 0 0 = 21180 := by decide +kernel
private theorem hTR_h0 : triRankFastB 33 45 13 13 5 = 21180 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 45 13 13 5 58 1 7 cML_h0 rIL_h0 54 40 31 0 0 = (45878, 477841) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 45 13 13 5 58 1 7 cML_h0 rIL_h0 54 31 0 45878 477841 = (49719, 601944) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 45 13 13 5 58 1 = (49719, 601944) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 13 + 58 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  exact hPK_h0_1
private theorem row_h0_ok : rowCheck win10.lo win10.hi 2 (win10.h0) = true := by
  change rowCheck 3476 3521 2 ⟨33, 45, 13, 13, 5, 1, 70⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win10.h1: S=95, D=129, w=40, t=40, u=18, g=12, A=142
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 284, 301, 317, 332, 346, 359, 371, 382, 392, 401, 409, 416, 422, 427, 431, 434, 436]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416]
private theorem hMF_h1 : cFastB 40 40 18 169 40 40 = 437 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 437 = 20 := by decide +kernel
private theorem hML_h1 : buildCMid 40 40 18 169 (nmin (129 + 1) 40) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 12 437 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 129 40 40 18 = (48070, 3565046, 1236292) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 95 40 40 18 80 50 0 = 532322 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 95 40 40 18 50 0 532322 = 1341646 := by decide +kernel
private theorem hTR_h1 : triRankFastB 95 129 40 40 18 = 1341646 := by
  apply triRankFastB_of_chunk
  rw [show 129 + 1 = 80 + 50 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  exact hTR_h1_1
private theorem hPK_h1_0 : pluckerChunk 129 40 40 18 169 12 20 cML_h1 rIL_h1 437 40 169 0 0 = (591488, 9490001) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 129 40 40 18 169 12 20 cML_h1 rIL_h1 437 40 129 591488 9490001 = (1881828, 54178400) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 129 40 40 18 169 12 20 cML_h1 rIL_h1 437 40 89 1881828 54178400 = (2474253, 97217654) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 129 40 40 18 169 12 20 cML_h1 rIL_h1 437 40 49 2474253 97217654 = (2525479, 102551574) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 129 40 40 18 169 12 20 cML_h1 rIL_h1 437 40 9 2525479 102551574 = (2525479, 102551574) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 129 40 40 18 169 12 20 cML_h1 rIL_h1 437 9 0 2525479 102551574 = (2525479, 102551574) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 129 40 40 18 169 12 = (2525479, 102551574) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 40 + 169 = 40 + 169 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 169 = 40 + 129 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 129 = 40 + 89 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 89 = 40 + 49 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 49 = 40 + 9 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  exact hPK_h1_5
private theorem row_h1_ok : rowCheck win10.lo win10.hi 2 (win10.h1) = true := by
  change rowCheck 3476 3521 2 ⟨95, 129, 40, 40, 18, 12, 142⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win10_ok : windowCheck win10 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
