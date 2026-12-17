import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win8.o0: S=102, D=138, w=44, t=43, u=20, g=0, A=13791
private def cML_o0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 335, 354, 372, 389, 405, 420, 434, 447, 459, 470, 480, 489, 497, 504, 510, 515, 519, 522]
private def rIL_o0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342, 361, 380, 400, 420, 441, 462, 484, 506]
private theorem hMF_o0 : cFastB 44 43 20 182 43 44 = 524 := by decide +kernel
private theorem hsB_o0 : Nat.sqrt 524 = 22 := by decide +kernel
private theorem hML_o0 : buildCMid 44 43 20 182 (nmin (138 + 1) 43) 0 = cML_o0 := by decide +kernel
private theorem hRL_o0 : buildRInf 0 524 200 1 = rIL_o0 := by decide +kernel
private theorem hTS_o0 : triStatsFast 138 44 43 20 = (61330, 4882080, 1734690) := by decide +kernel
private theorem hTR_o0_0 : triRankChunk 102 44 43 20 80 59 0 = 610531 := by decide +kernel
private theorem hTR_o0_1 : triRankChunk 102 44 43 20 59 0 610531 = 1837391 := by decide +kernel
private theorem hTR_o0 : triRankFastB 102 138 44 43 20 = 1837391 := by
  apply triRankFastB_of_chunk
  rw [show 138 + 1 = 80 + 59 by decide, triRankChunk_add, Nat.zero_add, hTR_o0_0]
  exact hTR_o0_1
private theorem hPK_o0_0 : pluckerChunk 138 44 43 20 182 0 22 cML_o0 rIL_o0 524 40 186 0 0 = (716751, 2886966) := by decide +kernel
private theorem hPK_o0_1 : pluckerChunk 138 44 43 20 182 0 22 cML_o0 rIL_o0 524 40 146 716751 2886966 = (2843990, 33069171) := by decide +kernel
private theorem hPK_o0_2 : pluckerChunk 138 44 43 20 182 0 22 cML_o0 rIL_o0 524 40 106 2843990 33069171 = (4259368, 100064585) := by decide +kernel
private theorem hPK_o0_3 : pluckerChunk 138 44 43 20 182 0 22 cML_o0 rIL_o0 524 40 66 4259368 100064585 = (4842234, 149252585) := by decide +kernel
private theorem hPK_o0_4 : pluckerChunk 138 44 43 20 182 0 22 cML_o0 rIL_o0 524 40 26 4842234 149252585 = (4881735, 153792833) := by decide +kernel
private theorem hPK_o0_5 : pluckerChunk 138 44 43 20 182 0 22 cML_o0 rIL_o0 524 26 0 4881735 153792833 = (4881735, 153792833) := by decide +kernel
private theorem hPK_o0 : pluckerUGFast 138 44 43 20 182 0 = (4881735, 153792833) := by
  apply pluckerUGFast_of_chunk hMF_o0 hsB_o0 hML_o0 hRL_o0
  rw [show 44 + 182 = 40 + 186 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_0]
  rw [show 186 = 40 + 146 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_1]
  rw [show 146 = 40 + 106 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_2]
  rw [show 106 = 40 + 66 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_3]
  rw [show 66 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_4]
  exact hPK_o0_5
private theorem row_o0_ok : rowCheck win8.lo win8.hi 1 (win8.ones 0) = true := by
  change rowCheck 3051 3275 1 ⟨102, 138, 44, 43, 20, 0, 13791⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win8.o1: S=114, D=155, w=49, t=49, u=22, g=1, A=45966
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
private theorem row_o1_ok : rowCheck win8.lo win8.hi 1 (win8.ones 1) = true := by
  change rowCheck 3051 3275 1 ⟨114, 155, 49, 49, 22, 1, 45966⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win8.o2: S=128, D=173, w=56, t=56, u=25, g=2, A=13818
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 532, 556, 579, 601, 622, 642, 661, 679, 696, 712, 727, 741, 754, 766, 777, 787, 796, 804, 811, 817, 822, 826, 829, 831]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803]
private theorem hMF_o2 : cFastB 56 56 25 229 56 56 = 832 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 832 = 28 := by decide +kernel
private theorem hML_o2 : buildCMid 56 56 25 229 (nmin (173 + 1) 56) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 832 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 173 56 56 25 = (121472, 12149072, 4374838) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 128 56 56 25 80 94 0 = 781560 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 128 56 56 25 80 14 781560 = 4484950 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 128 56 56 25 14 0 4484950 = 4551170 := by decide +kernel
private theorem hTR_o2 : triRankFastB 128 173 56 56 25 = 4551170 := by
  apply triRankFastB_of_chunk
  rw [show 173 + 1 = 80 + 94 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 94 = 80 + 14 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 173 56 56 25 229 2 28 cML_o2 rIL_o2 832 40 245 0 0 = (913101, 5493255) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 173 56 56 25 229 2 28 cML_o2 rIL_o2 832 40 205 913101 5493255 = (4923611, 56943069) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 173 56 56 25 229 2 28 cML_o2 rIL_o2 832 40 165 4923611 56943069 = (8407375, 196367294) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 173 56 56 25 229 2 28 cML_o2 rIL_o2 832 40 125 8407375 196367294 = (10572095, 366603454) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 173 56 56 25 229 2 28 cML_o2 rIL_o2 832 40 85 10572095 366603454 = (11429345, 465690209) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 173 56 56 25 229 2 28 cML_o2 rIL_o2 832 40 45 11429345 465690209 = (11489181, 474496758) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 173 56 56 25 229 2 28 cML_o2 rIL_o2 832 40 5 11489181 474496758 = (11489181, 474496758) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 173 56 56 25 229 2 28 cML_o2 rIL_o2 832 5 0 11489181 474496758 = (11489181, 474496758) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 173 56 56 25 229 2 = (11489181, 474496758) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 56 + 229 = 40 + 245 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 245 = 40 + 205 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 205 = 40 + 165 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 165 = 40 + 125 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 125 = 40 + 85 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 85 = 40 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 45 = 40 + 5 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  exact hPK_o2_7
private theorem row_o2_ok : rowCheck win8.lo win8.hi 1 (win8.ones 2) = true := by
  change rowCheck 3051 3275 1 ⟨128, 173, 56, 56, 25, 2, 13818⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win8.o3: S=140, D=190, w=61, t=61, u=27, g=3, A=12955
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 602, 629, 655, 680, 704, 727, 749, 770, 790, 809, 827, 844, 860, 875, 889, 902, 914, 925, 935, 944, 952, 959, 965, 970, 974, 977, 979]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974]
private theorem hMF_o3 : cFastB 61 61 27 251 61 61 = 980 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 980 = 31 := by decide +kernel
private theorem hML_o3 : buildCMid 61 61 27 251 (nmin (190 + 1) 61) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 980 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 190 61 61 27 = (157290, 17259270, 6170388) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 140 61 61 27 80 111 0 = 813136 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 140 61 61 27 80 31 813136 = 5775074 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 140 61 61 27 31 0 5775074 = 6415049 := by decide +kernel
private theorem hTR_o3 : triRankFastB 140 190 61 61 27 = 6415049 := by
  apply triRankFastB_of_chunk
  rw [show 190 + 1 = 80 + 111 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 111 = 80 + 31 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 190 61 61 27 251 3 31 cML_o3 rIL_o3 980 40 272 0 0 = (1008301, 7070180) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 190 61 61 27 251 3 31 cML_o3 rIL_o3 980 40 232 1008301 7070180 = (5948344, 70732894) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 190 61 61 27 251 3 31 cML_o3 rIL_o3 980 40 192 5948344 70732894 = (10730519, 250116578) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 190 61 61 27 251 3 31 cML_o3 rIL_o3 980 40 152 10730519 250116578 = (13976119, 496424178) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 190 61 61 27 251 3 31 cML_o3 rIL_o3 980 40 112 13976119 496424178 = (15655174, 688195980) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 190 61 61 27 251 3 31 cML_o3 rIL_o3 980 40 72 15655174 688195980 = (16006574, 740363504) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 190 61 61 27 251 3 31 cML_o3 rIL_o3 980 40 32 16006574 740363504 = (16006734, 740393130) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 190 61 61 27 251 3 31 cML_o3 rIL_o3 980 32 0 16006734 740393130 = (16006734, 740393130) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 190 61 61 27 251 3 = (16006734, 740393130) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 61 + 251 = 40 + 272 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 272 = 40 + 232 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 232 = 40 + 192 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 192 = 40 + 152 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 152 = 40 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 112 = 40 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 72 = 40 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  exact hPK_o3_7
private theorem row_o3_ok : rowCheck win8.lo win8.hi 1 (win8.ones 3) = true := by
  change rowCheck 3051 3275 1 ⟨140, 190, 61, 61, 27, 3, 12955⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win8.o4: S=152, D=206, w=66, t=66, u=30, g=4, A=12311
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 682, 712, 741, 769, 796, 822, 847, 871, 894, 916, 937, 957, 976, 994, 1011, 1027, 1042, 1056, 1069, 1081, 1092, 1102, 1111, 1119, 1126, 1132, 1137, 1141, 1144, 1146]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126]
private theorem hMF_o4 : cFastB 66 66 30 272 66 66 = 1147 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1147 = 33 := by decide +kernel
private theorem hML_o4 : buildCMid 66 66 30 272 (nmin (206 + 1) 66) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1147 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 206 66 66 30 = (199578, 23738312, 8494186) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 152 66 66 30 80 127 0 = 879031 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 152 66 66 30 80 47 879031 = 6800621 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 152 66 66 30 47 0 6800621 = 8852070 := by decide +kernel
private theorem hTR_o4 : triRankFastB 152 206 66 66 30 = 8852070 := by
  apply triRankFastB_of_chunk
  rw [show 206 + 1 = 80 + 127 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 127 = 80 + 47 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 206 66 66 30 272 4 33 cML_o4 rIL_o4 1147 40 298 0 0 = (1097551, 8790066) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 206 66 66 30 272 4 33 cML_o4 rIL_o4 1147 40 258 1097551 8790066 = (6962465, 85452902) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 206 66 66 30 272 4 33 cML_o4 rIL_o4 1147 40 218 6962465 85452902 = (13306380, 307381021) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 206 66 66 30 272 4 33 cML_o4 rIL_o4 1147 40 178 13306380 307381021 = (17883000, 640268001) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 206 66 66 30 272 4 33 cML_o4 rIL_o4 1147 40 138 17883000 640268001 = (20624420, 946551781) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 206 66 66 30 272 4 33 cML_o4 rIL_o4 1147 40 98 20624420 946551781 = (21608601, 1092599599) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 206 66 66 30 272 4 33 cML_o4 rIL_o4 1147 40 58 21608601 1092599599 = (21661797, 1102221824) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 206 66 66 30 272 4 33 cML_o4 rIL_o4 1147 40 18 21661797 1102221824 = (21661797, 1102221824) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 206 66 66 30 272 4 33 cML_o4 rIL_o4 1147 18 0 21661797 1102221824 = (21661797, 1102221824) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 206 66 66 30 272 4 = (21661797, 1102221824) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 66 + 272 = 40 + 298 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 298 = 40 + 258 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 258 = 40 + 218 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 218 = 40 + 178 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 178 = 40 + 138 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 138 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  exact hPK_o4_8
private theorem row_o4_ok : rowCheck win8.lo win8.hi 1 (win8.ones 4) = true := by
  change rowCheck 3051 3275 1 ⟨152, 206, 66, 66, 30, 4, 12311⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win8.o5: S=163, D=222, w=71, t=71, u=32, g=5, A=13453
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 726, 759, 792, 824, 855, 885, 914, 942, 969, 995, 1020, 1044, 1067, 1089, 1110, 1130, 1149, 1167, 1184, 1200, 1215, 1229, 1242, 1254, 1265, 1275, 1284, 1292, 1299, 1305, 1310, 1314, 1317, 1319]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287]
private theorem hMF_o5 : cFastB 71 71 32 293 71 71 = 1320 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1320 = 36 := by decide +kernel
private theorem hML_o5 : buildCMid 71 71 32 293 (nmin (222 + 1) 71) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1320 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 222 71 71 32 = (247500, 31717840, 11328680) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 163 71 71 32 80 143 0 = 904742 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 163 71 71 32 80 63 904742 = 7385529 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 163 71 71 32 63 0 7385529 = 11692379 := by decide +kernel
private theorem hTR_o5 : triRankFastB 163 222 71 71 32 = 11692379 := by
  apply triRankFastB_of_chunk
  rw [show 222 + 1 = 80 + 143 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 143 = 80 + 63 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 222 71 71 32 293 5 36 cML_o5 rIL_o5 1320 40 324 0 0 = (1186801, 10688452) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 222 71 71 32 293 5 36 cML_o5 rIL_o5 1320 40 284 1186801 10688452 = (7916631, 101469196) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 222 71 71 32 293 5 36 cML_o5 rIL_o5 1320 40 244 7916631 101469196 = (16058841, 368317076) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 222 71 71 32 293 5 36 cML_o5 rIL_o5 1320 40 204 16058841 368317076 = (22216915, 796849684) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 222 71 71 32 293 5 36 cML_o5 rIL_o5 1320 40 164 22216915 796849684 = (26263195, 1237543404) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 222 71 71 32 293 5 36 cML_o5 rIL_o5 1320 40 124 26263195 1237543404 = (28211089, 1523759536) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 222 71 71 32 293 5 36 cML_o5 rIL_o5 1320 40 84 28211089 1523759536 = (28549189, 1584997495) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 222 71 71 32 293 5 36 cML_o5 rIL_o5 1320 40 44 28549189 1584997495 = (28549189, 1584997495) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 222 71 71 32 293 5 36 cML_o5 rIL_o5 1320 40 4 28549189 1584997495 = (28549189, 1584997495) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 222 71 71 32 293 5 36 cML_o5 rIL_o5 1320 4 0 28549189 1584997495 = (28549189, 1584997495) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 222 71 71 32 293 5 = (28549189, 1584997495) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 71 + 293 = 40 + 324 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 324 = 40 + 284 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 284 = 40 + 244 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 244 = 40 + 204 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 204 = 40 + 164 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 164 = 40 + 124 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 124 = 40 + 84 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 84 = 40 + 44 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 44 = 40 + 4 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  exact hPK_o5_9
private theorem row_o5_ok : rowCheck win8.lo win8.hi 1 (win8.ones 5) = true := by
  change rowCheck 3051 3275 1 ⟨163, 222, 71, 71, 32, 5, 13453⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win8.o6: S=173, D=235, w=75, t=75, u=34, g=6, A=40257
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 735, 770, 805, 840, 875, 909, 942, 974, 1005, 1035, 1064, 1092, 1119, 1145, 1170, 1194, 1217, 1239, 1260, 1280, 1299, 1317, 1334, 1350, 1365, 1379, 1392, 1404, 1415, 1425, 1434, 1442, 1449, 1455, 1460, 1464, 1467, 1469]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458]
private theorem hMF_o6 : cFastB 75 75 34 310 75 75 = 1470 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1470 = 38 := by decide +kernel
private theorem hML_o6 : buildCMid 75 75 34 310 (nmin (235 + 1) 75) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1470 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 235 75 75 34 = (291795, 39574115, 14119630) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 173 75 75 34 80 156 0 = 961062 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 173 75 75 34 80 76 961062 = 7893060 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 173 75 75 34 76 0 7893060 = 14683480 := by decide +kernel
private theorem hTR_o6 : triRankFastB 173 235 75 75 34 = 14683480 := by
  apply triRankFastB_of_chunk
  rw [show 235 + 1 = 80 + 156 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 156 = 80 + 76 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 235 75 75 34 310 6 38 cML_o6 rIL_o6 1470 40 345 0 0 = (1258201, 12587321) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 235 75 75 34 310 6 38 cML_o6 rIL_o6 1470 40 305 1258201 12587321 = (8624181, 116952351) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 235 75 75 34 310 6 38 cML_o6 rIL_o6 1470 40 265 8624181 116952351 = (18426318, 425041578) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 235 75 75 34 310 6 38 cML_o6 rIL_o6 1470 40 225 18426318 425041578 = (26068041, 940181241) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 235 75 75 34 310 6 38 cML_o6 rIL_o6 1470 40 185 26068041 940181241 = (31359161, 1505656581) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 235 75 75 34 310 6 38 cML_o6 rIL_o6 1470 40 145 31359161 1505656581 = (34299181, 1933620639) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 235 75 75 34 310 6 38 cML_o6 rIL_o6 1470 40 105 34299181 1933620639 = (35145041, 2087348771) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 235 75 75 34 310 6 38 cML_o6 rIL_o6 1470 40 65 35145041 2087348771 = (35163262, 2091284127) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 235 75 75 34 310 6 38 cML_o6 rIL_o6 1470 40 25 35163262 2091284127 = (35163262, 2091284127) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 235 75 75 34 310 6 38 cML_o6 rIL_o6 1470 25 0 35163262 2091284127 = (35163262, 2091284127) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 235 75 75 34 310 6 = (35163262, 2091284127) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 75 + 310 = 40 + 345 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 345 = 40 + 305 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 305 = 40 + 265 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 265 = 40 + 225 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 225 = 40 + 185 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 185 = 40 + 145 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 145 = 40 + 105 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 105 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  exact hPK_o6_9
private theorem row_o6_ok : rowCheck win8.lo win8.hi 1 (win8.ones 6) = true := by
  change rowCheck 3051 3275 1 ⟨173, 235, 75, 75, 34, 6, 40257⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win8.o7: S=189, D=257, w=81, t=81, u=35, g=7, A=15559
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 738, 774, 810, 846, 882, 918, 954, 990, 1026, 1062, 1097, 1131, 1164, 1196, 1227, 1257, 1286, 1314, 1341, 1367, 1392, 1416, 1439, 1461, 1482, 1502, 1521, 1539, 1556, 1572, 1587, 1601, 1614, 1626, 1637, 1647, 1656, 1664, 1671, 1677, 1682, 1686, 1689, 1691]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680]
private theorem hMF_o7 : cFastB 81 81 35 338 81 81 = 1692 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1692 = 41 := by decide +kernel
private theorem hML_o7 : buildCMid 81 81 35 338 (nmin (257 + 1) 81) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1692 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 257 81 81 35 = (368010, 54494526, 19160682) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 189 81 81 35 80 178 0 = 978309 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 189 81 81 35 80 98 978309 = 8295293 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 189 81 81 35 80 18 8295293 = 20040452 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 189 81 81 35 18 0 20040452 = 20241377 := by decide +kernel
private theorem hTR_o7 : triRankFastB 189 257 81 81 35 = 20241377 := by
  apply triRankFastB_of_chunk
  rw [show 257 + 1 = 80 + 178 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 178 = 80 + 98 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 98 = 80 + 18 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 257 81 81 35 338 7 41 cML_o7 rIL_o7 1692 40 379 0 0 = (1383151, 15216591) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 257 81 81 35 338 7 41 cML_o7 rIL_o7 1692 40 339 1383151 15216591 = (9642231, 139256613) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 257 81 81 35 338 7 41 cML_o7 rIL_o7 1692 40 299 9642231 139256613 = (22376731, 510016075) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 257 81 81 35 338 7 41 cML_o7 rIL_o7 1692 40 259 22376731 510016075 = (32747678, 1167188346) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 257 81 81 35 338 7 41 cML_o7 rIL_o7 1692 40 219 32747678 1167188346 = (40420278, 1956407306) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 257 81 81 35 338 7 41 cML_o7 rIL_o7 1692 40 179 40420278 1956407306 = (45385678, 2662330266) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 257 81 81 35 338 7 41 cML_o7 rIL_o7 1692 40 139 45385678 2662330266 = (47683877, 3076397527) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 257 81 81 35 338 7 41 cML_o7 rIL_o7 1692 40 99 47683877 3076397527 = (48060127, 3157278710) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 257 81 81 35 338 7 41 cML_o7 rIL_o7 1692 40 59 48060127 3157278710 = (48060127, 3157278710) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 257 81 81 35 338 7 41 cML_o7 rIL_o7 1692 40 19 48060127 3157278710 = (48060127, 3157278710) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 257 81 81 35 338 7 41 cML_o7 rIL_o7 1692 19 0 48060127 3157278710 = (48060127, 3157278710) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 257 81 81 35 338 7 = (48060127, 3157278710) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 81 + 338 = 40 + 379 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 379 = 40 + 339 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 339 = 40 + 299 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 299 = 40 + 259 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 259 = 40 + 219 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 219 = 40 + 179 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 179 = 40 + 139 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 139 = 40 + 99 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 99 = 40 + 59 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 59 = 40 + 19 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  exact hPK_o7_10
private theorem row_o7_ok : rowCheck win8.lo win8.hi 1 (win8.ones 7) = true := by
  change rowCheck 3051 3275 1 ⟨189, 257, 81, 81, 35, 7, 15559⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win8.o8: S=198, D=269, w=86, t=86, u=37, g=8, A=22950
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 779, 817, 855, 893, 931, 969, 1007, 1045, 1083, 1121, 1159, 1197, 1234, 1270, 1305, 1339, 1372, 1404, 1435, 1465, 1494, 1522, 1549, 1575, 1600, 1624, 1647, 1669, 1690, 1710, 1729, 1747, 1764, 1780, 1795, 1809, 1822, 1834, 1845, 1855, 1864, 1872, 1879, 1885, 1890, 1894, 1897, 1899]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872]
private theorem hMF_o8 : cFastB 86 86 37 355 86 86 = 1900 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1900 = 43 := by decide +kernel
private theorem hML_o8 : buildCMid 86 86 37 355 (nmin (269 + 1) 86) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1900 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 269 86 86 37 = (431300, 66970725, 23826247) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 198 86 86 37 80 190 0 = 1075890 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 198 86 86 37 80 110 1075890 = 8971004 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 198 86 86 37 80 30 8971004 = 23939479 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 198 86 86 37 30 0 23939479 = 24813679 := by decide +kernel
private theorem hTR_o8 : triRankFastB 198 269 86 86 37 = 24813679 := by
  apply triRankFastB_of_chunk
  rw [show 269 + 1 = 80 + 190 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 190 = 80 + 110 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 110 = 80 + 30 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 269 86 86 37 355 8 43 cML_o8 rIL_o8 1900 40 401 0 0 = (1448601, 17383371) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 269 86 86 37 355 8 43 cML_o8 rIL_o8 1900 40 361 1448601 17383371 = (10150689, 156511502) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 269 86 86 37 355 8 43 cML_o8 rIL_o8 1900 40 321 10150689 156511502 = (25152549, 572908319) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 269 86 86 37 355 8 43 cML_o8 rIL_o8 1900 40 281 25152549 572908319 = (37769793, 1332742916) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 269 86 86 37 355 8 43 cML_o8 rIL_o8 1900 40 241 37769793 1332742916 = (47372033, 2288490396) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 269 86 86 37 355 8 43 cML_o8 rIL_o8 1900 40 201 47372033 2288490396 = (53934273, 3200737076) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 269 86 86 37 355 8 43 cML_o8 rIL_o8 1900 40 161 53934273 3200737076 = (57464163, 3827804147) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 269 86 86 37 355 8 43 cML_o8 rIL_o8 1900 40 121 57464163 3827804147 = (58425363, 4033740001) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 269 86 86 37 355 8 43 cML_o8 rIL_o8 1900 40 81 58425363 4033740001 = (58443507, 4038273988) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 269 86 86 37 355 8 43 cML_o8 rIL_o8 1900 40 41 58443507 4038273988 = (58443507, 4038273988) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 269 86 86 37 355 8 43 cML_o8 rIL_o8 1900 40 1 58443507 4038273988 = (58443507, 4038273988) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 269 86 86 37 355 8 43 cML_o8 rIL_o8 1900 1 0 58443507 4038273988 = (58443507, 4038273988) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 269 86 86 37 355 8 = (58443507, 4038273988) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 86 + 355 = 40 + 401 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 401 = 40 + 361 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 361 = 40 + 321 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 321 = 40 + 281 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 281 = 40 + 241 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 241 = 40 + 201 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 201 = 40 + 161 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 161 = 40 + 121 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 121 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  exact hPK_o8_11
private theorem row_o8_ok : rowCheck win8.lo win8.hi 1 (win8.ones 8) = true := by
  change rowCheck 3051 3275 1 ⟨198, 269, 86, 86, 37, 8, 22950⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win8.o9: S=159, D=219, w=73, t=73, u=32, g=1, A=797
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 726, 759, 792, 825, 858, 890, 921, 951, 980, 1008, 1035, 1061, 1086, 1110, 1133, 1155, 1176, 1196, 1215, 1233, 1250, 1266, 1281, 1295, 1308, 1320, 1331, 1341, 1350, 1358, 1365, 1371, 1376, 1380, 1383, 1385]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222, 1257, 1293, 1329, 1366]
private theorem hMF_o9 : cFastB 73 73 32 292 73 73 = 1386 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1386 = 37 := by decide +kernel
private theorem hML_o9 : buildCMid 73 73 32 292 (nmin (219 + 1) 73) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1386 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 219 73 73 32 = (254331, 32326140, 11925023) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 159 73 73 32 80 140 0 = 945060 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 159 73 73 32 80 60 945060 = 7627598 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 159 73 73 32 60 0 7627598 = 11459447 := by decide +kernel
private theorem hTR_o9 : triRankFastB 159 219 73 73 32 = 11459447 := by
  apply triRankFastB_of_chunk
  rw [show 219 + 1 = 80 + 140 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 140 = 80 + 60 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 219 73 73 32 292 1 37 cML_o9 rIL_o9 1386 40 325 0 0 = (1192751, 5970837) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 219 73 73 32 292 1 37 cML_o9 rIL_o9 1386 40 285 1192751 5970837 = (8047168, 69283963) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 219 73 73 32 292 1 37 cML_o9 rIL_o9 1386 40 245 8047168 69283963 = (16859888, 283342109) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 219 73 73 32 292 1 37 cML_o9 rIL_o9 1386 40 205 16859888 283342109 = (23771748, 681047349) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 219 73 73 32 292 1 37 cML_o9 rIL_o9 1386 40 165 23771748 681047349 = (28473188, 1135822769) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 219 73 73 32 292 1 37 cML_o9 rIL_o9 1386 40 125 28473188 1135822769 = (30964354, 1472238826) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 219 73 73 32 292 1 37 cML_o9 rIL_o9 1386 40 85 30964354 1472238826 = (31588944, 1578677312) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 219 73 73 32 292 1 37 cML_o9 rIL_o9 1386 40 45 31588944 1578677312 = (31594154, 1579747669) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 219 73 73 32 292 1 37 cML_o9 rIL_o9 1386 40 5 31594154 1579747669 = (31594154, 1579747669) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 219 73 73 32 292 1 37 cML_o9 rIL_o9 1386 5 0 31594154 1579747669 = (31594154, 1579747669) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 219 73 73 32 292 1 = (31594154, 1579747669) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 73 + 292 = 40 + 325 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 325 = 40 + 285 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 285 = 40 + 245 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 245 = 40 + 205 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 205 = 40 + 165 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 165 = 40 + 125 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 125 = 40 + 85 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 85 = 40 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  rw [show 45 = 40 + 5 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_8]
  exact hPK_o9_9
private theorem row_o9_ok : rowCheck win8.lo win8.hi 1 (win8.ones 9) = true := by
  change rowCheck 3051 3275 1 ⟨159, 219, 73, 73, 32, 1, 797⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win8.h0: S=37, D=50, w=15, t=15, u=7, g=1, A=68
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 51, 57, 62, 66, 69, 71]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69]
private theorem hMF_h0 : cFastB 15 15 7 65 15 15 = 72 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 72 = 8 := by decide +kernel
private theorem hML_h0 : buildCMid 15 15 7 65 (nmin (50 + 1) 15) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 72 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 50 15 15 7 = (3132, 89616, 29940) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 37 15 15 7 51 0 0 = 34955 := by decide +kernel
private theorem hTR_h0 : triRankFastB 37 50 15 15 7 = 34955 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 50 15 15 7 65 1 8 cML_h0 rIL_h0 72 40 40 0 0 = (70104, 691882) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 50 15 15 7 65 1 8 cML_h0 rIL_h0 72 40 0 70104 691882 = (82199, 1077897) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 50 15 15 7 65 1 = (82199, 1077897) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 15 + 65 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  exact hPK_h0_1
private theorem row_h0_ok : rowCheck win8.lo win8.hi 2 (win8.h0) = true := by
  change rowCheck 3051 3275 2 ⟨37, 50, 15, 15, 7, 1, 68⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win8.h1: S=112, D=152, w=49, t=49, u=22, g=15, A=159
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 413, 434, 454, 473, 491, 508, 524, 539, 553, 566, 578, 589, 599, 608, 616, 623, 629, 634, 638, 641, 643]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510, 540, 570, 601, 632]
private theorem hMF_h1 : cFastB 49 49 22 201 49 49 = 644 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 644 = 25 := by decide +kernel
private theorem hML_h1 : buildCMid 49 49 22 201 (nmin (152 + 1) 49) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 15 644 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 152 49 49 22 = (82754, 7267862, 2607326) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 112 49 49 22 80 73 0 = 676040 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 112 49 49 22 73 0 676040 = 2702617 := by decide +kernel
private theorem hTR_h1 : triRankFastB 112 152 49 49 22 = 2702617 := by
  apply triRankFastB_of_chunk
  rw [show 152 + 1 = 80 + 73 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  exact hTR_h1_1
private theorem hPK_h1_0 : pluckerChunk 152 49 49 22 201 15 25 cML_h1 rIL_h1 644 40 210 0 0 = (710801, 13525342) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 152 49 49 22 201 15 25 cML_h1 rIL_h1 644 40 170 710801 13525342 = (3089124, 89578577) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 152 49 49 22 201 15 25 cML_h1 rIL_h1 644 40 130 3089124 89578577 = (4568724, 191913097) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 152 49 49 22 201 15 25 cML_h1 rIL_h1 644 40 90 4568724 191913097 = (5035288, 241119625) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 152 49 49 22 201 15 25 cML_h1 rIL_h1 644 40 50 5035288 241119625 = (5039468, 241702068) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 152 49 49 22 201 15 25 cML_h1 rIL_h1 644 40 10 5039468 241702068 = (5039468, 241702068) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 152 49 49 22 201 15 25 cML_h1 rIL_h1 644 10 0 5039468 241702068 = (5039468, 241702068) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 152 49 49 22 201 15 = (5039468, 241702068) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 49 + 201 = 40 + 210 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 210 = 40 + 170 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 170 = 40 + 130 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 130 = 40 + 90 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 90 = 40 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 50 = 40 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  exact hPK_h1_6
private theorem row_h1_ok : rowCheck win8.lo win8.hi 2 (win8.h1) = true := by
  change rowCheck 3051 3275 2 ⟨112, 152, 49, 49, 22, 15, 159⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win8_ok : windowCheck win8 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
