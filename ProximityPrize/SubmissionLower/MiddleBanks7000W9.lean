import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win9.o0: S=97, D=132, w=41, t=40, u=18, g=0, A=27093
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
private theorem row_o0_ok : rowCheck win9.lo win9.hi 1 (win9.ones 0) = true := by
  change rowCheck 3301 3353 1 ⟨97, 132, 41, 40, 18, 0, 27093⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win9.o1: S=110, D=150, w=47, t=46, u=20, g=1, A=86653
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
private theorem row_o1_ok : rowCheck win9.lo win9.hi 1 (win9.ones 1) = true := by
  change rowCheck 3301 3353 1 ⟨110, 150, 47, 46, 20, 1, 86653⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win9.o2: S=124, D=169, w=53, t=52, u=24, g=2, A=5389
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 474, 497, 519, 540, 560, 579, 597, 614, 630, 645, 659, 672, 684, 695, 705, 714, 722, 729, 735, 740, 744, 747]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747]
private theorem hMF_o2 : cFastB 53 52 24 222 52 53 = 749 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 749 = 27 := by decide +kernel
private theorem hML_o2 : buildCMid 53 52 24 222 (nmin (169 + 1) 52) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 749 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 169 53 52 24 = (107508, 10459763, 3669074) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 124 53 52 24 80 90 0 = 678287 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 124 53 52 24 80 10 678287 = 3855696 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 124 53 52 24 10 0 3855696 = 3881491 := by decide +kernel
private theorem hTR_o2 : triRankFastB 124 169 53 52 24 = 3881491 := by
  apply triRankFastB_of_chunk
  rw [show 169 + 1 = 80 + 90 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 90 = 80 + 10 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 169 53 52 24 222 2 27 cML_o2 rIL_o2 749 40 235 0 0 = (889301, 5351099) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 169 53 52 24 222 2 27 cML_o2 rIL_o2 749 40 195 889301 5351099 = (4512401, 54970099) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 169 53 52 24 222 2 27 cML_o2 rIL_o2 749 40 155 4512401 54970099 = (7477169, 182865465) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 169 53 52 24 222 2 27 cML_o2 rIL_o2 749 40 115 7477169 182865465 = (9248029, 327914005) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 169 53 52 24 222 2 27 cML_o2 rIL_o2 749 40 75 9248029 327914005 = (9858649, 400036956) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 169 53 52 24 222 2 27 cML_o2 rIL_o2 749 40 35 9858649 400036956 = (9879643, 403175313) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 169 53 52 24 222 2 27 cML_o2 rIL_o2 749 35 0 9879643 403175313 = (9879643, 403175313) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 169 53 52 24 222 2 = (9879643, 403175313) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 53 + 222 = 40 + 235 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 235 = 40 + 195 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 195 = 40 + 155 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 155 = 40 + 115 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 115 = 40 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 75 = 40 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  exact hPK_o2_6
private theorem row_o2_ok : rowCheck win9.lo win9.hi 1 (win9.ones 2) = true := by
  change rowCheck 3301 3353 1 ⟨124, 169, 53, 52, 24, 2, 5389⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win9.o3: S=139, D=189, w=59, t=58, u=25, g=3, A=5859
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 533, 559, 585, 610, 634, 657, 679, 700, 720, 739, 757, 774, 790, 805, 819, 832, 844, 855, 865, 874, 882, 889, 895, 900, 904, 907]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882]
private theorem hMF_o3 : cFastB 59 58 25 248 58 59 = 909 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 909 = 30 := by decide +kernel
private theorem hML_o3 : buildCMid 59 58 25 248 (nmin (189 + 1) 58) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 909 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 189 59 58 25 = (145924, 15868261, 5513111) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 139 59 58 25 80 110 0 = 733145 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 139 59 58 25 80 30 733145 = 5346106 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 139 59 58 25 30 0 5346106 = 5925451 := by decide +kernel
private theorem hTR_o3 : triRankFastB 139 189 59 58 25 = 5925451 := by
  apply triRankFastB_of_chunk
  rw [show 189 + 1 = 80 + 110 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 110 = 80 + 30 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 189 59 58 25 248 3 30 cML_o3 rIL_o3 909 40 267 0 0 = (1002351, 7028691) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 189 59 58 25 248 3 30 cML_o3 rIL_o3 909 40 227 1002351 7028691 = (5696527, 70057042) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 189 59 58 25 248 3 30 cML_o3 rIL_o3 909 40 187 5696527 70057042 = (10051459, 242933020) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 189 59 58 25 248 3 30 cML_o3 rIL_o3 909 40 147 10051459 242933020 = (12970839, 471831400) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 189 59 58 25 248 3 30 cML_o3 rIL_o3 909 40 107 12970839 471831400 = (14437725, 642891948) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 189 59 58 25 248 3 30 cML_o3 rIL_o3 909 40 67 14437725 642891948 = (14707115, 683378236) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 189 59 58 25 248 3 30 cML_o3 rIL_o3 909 40 27 14707115 683378236 = (14707115, 683378236) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 189 59 58 25 248 3 30 cML_o3 rIL_o3 909 27 0 14707115 683378236 = (14707115, 683378236) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 189 59 58 25 248 3 = (14707115, 683378236) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 59 + 248 = 40 + 267 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 267 = 40 + 227 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 227 = 40 + 187 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 187 = 40 + 147 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 147 = 40 + 107 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 107 = 40 + 67 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 67 = 40 + 27 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  exact hPK_o3_7
private theorem row_o3_ok : rowCheck win9.lo win9.hi 1 (win9.ones 3) = true := by
  change rowCheck 3301 3353 1 ⟨139, 189, 59, 58, 25, 3, 5859⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win9.o4: S=149, D=203, w=64, t=64, u=27, g=4, A=7009
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 602, 630, 658, 686, 713, 739, 764, 788, 811, 833, 854, 874, 893, 911, 928, 944, 959, 973, 986, 998, 1009, 1019, 1028, 1036, 1043, 1049, 1054, 1058, 1061, 1063]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059]
private theorem hMF_o4 : cFastB 64 64 27 267 64 64 = 1064 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1064 = 32 := by decide +kernel
private theorem hML_o4 : buildCMid 64 64 27 267 (nmin (203 + 1) 64) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1064 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 203 64 64 27 = (183008, 21404754, 7501004) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 149 64 64 27 80 124 0 = 791035 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 149 64 64 27 80 44 791035 = 6248984 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 149 64 64 27 44 0 6248984 = 7925687 := by decide +kernel
private theorem hTR_o4 : triRankFastB 149 203 64 64 27 = 7925687 := by
  apply triRankFastB_of_chunk
  rw [show 203 + 1 = 80 + 124 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 124 = 80 + 44 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 203 64 64 27 267 4 32 cML_o4 rIL_o4 1064 40 291 0 0 = (1079701, 8647749) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 203 64 64 27 267 4 32 cML_o4 rIL_o4 1064 40 251 1079701 8647749 = (6630125, 83747474) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 203 64 64 27 267 4 32 cML_o4 rIL_o4 1064 40 211 6630125 83747474 = (12336530, 295487141) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 203 64 64 27 267 4 32 cML_o4 rIL_o4 1064 40 171 12336530 295487141 = (16385690, 600491301) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 203 64 64 27 267 4 32 cML_o4 rIL_o4 1064 40 131 16385690 600491301 = (18732450, 868519461) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 203 64 64 27 267 4 32 cML_o4 rIL_o4 1064 40 91 18732450 868519461 = (19479605, 980908158) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 203 64 64 27 267 4 32 cML_o4 rIL_o4 1064 40 51 19479605 980908158 = (19501381, 984897206) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 203 64 64 27 267 4 32 cML_o4 rIL_o4 1064 40 11 19501381 984897206 = (19501381, 984897206) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 203 64 64 27 267 4 32 cML_o4 rIL_o4 1064 11 0 19501381 984897206 = (19501381, 984897206) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 203 64 64 27 267 4 = (19501381, 984897206) := by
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
private theorem row_o4_ok : rowCheck win9.lo win9.hi 1 (win9.ones 4) = true := by
  change rowCheck 3301 3353 1 ⟨149, 203, 64, 64, 27, 4, 7009⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win9.o5: S=162, D=220, w=69, t=68, u=29, g=5, A=8294
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 675, 705, 735, 765, 795, 824, 852, 879, 905, 930, 954, 977, 999, 1020, 1040, 1059, 1077, 1094, 1110, 1125, 1139, 1152, 1164, 1175, 1185, 1194, 1202, 1209, 1215, 1220, 1224, 1227]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215]
private theorem hMF_o5 : cFastB 69 68 29 289 68 69 = 1229 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1229 = 35 := by decide +kernel
private theorem hML_o5 : buildCMid 69 68 29 289 (nmin (220 + 1) 68) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1229 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 220 69 68 29 = (229243, 29036376, 10127202) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 162 69 68 29 80 141 0 = 846317 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 162 69 68 29 80 61 846317 = 6963456 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 162 69 68 29 61 0 6963456 = 10847816 := by decide +kernel
private theorem hTR_o5 : triRankFastB 162 220 69 68 29 = 10847816 := by
  apply triRankFastB_of_chunk
  rw [show 220 + 1 = 80 + 141 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 141 = 80 + 61 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 220 69 68 29 289 5 35 cML_o5 rIL_o5 1229 40 318 0 0 = (1174901, 10581674) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 220 69 68 29 289 5 35 cML_o5 rIL_o5 1229 40 278 1174901 10581674 = (7657570, 100229732) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 220 69 68 29 289 5 35 cML_o5 rIL_o5 1229 40 238 7657570 100229732 = (15089437, 358624572) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 220 69 68 29 289 5 35 cML_o5 rIL_o5 1229 40 198 15089437 358624572 = (20644808, 759955546) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 220 69 68 29 289 5 35 cML_o5 rIL_o5 1229 40 158 20644808 759955546 = (24233788, 1160271226) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 220 69 68 29 289 5 35 cML_o5 rIL_o5 1229 40 118 24233788 1160271226 = (25874797, 1405408338) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 220 69 68 29 289 5 35 cML_o5 rIL_o5 1229 40 78 25874797 1405408338 = (26105773, 1447678343) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 220 69 68 29 289 5 35 cML_o5 rIL_o5 1229 40 38 26105773 1447678343 = (26105773, 1447678343) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 220 69 68 29 289 5 35 cML_o5 rIL_o5 1229 38 0 26105773 1447678343 = (26105773, 1447678343) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 220 69 68 29 289 5 = (26105773, 1447678343) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 69 + 289 = 40 + 318 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 318 = 40 + 278 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 278 = 40 + 238 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 238 = 40 + 198 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 198 = 40 + 158 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 158 = 40 + 118 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 118 = 40 + 78 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 78 = 40 + 38 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  exact hPK_o5_8
private theorem row_o5_ok : rowCheck win9.lo win9.hi 1 (win9.ones 5) = true := by
  change rowCheck 3301 3353 1 ⟨162, 220, 69, 68, 29, 5, 8294⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win9.o6: S=170, D=231, w=73, t=72, u=32, g=6, A=8741
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 726, 759, 792, 825, 858, 890, 921, 951, 980, 1008, 1035, 1061, 1086, 1110, 1133, 1155, 1176, 1196, 1215, 1233, 1250, 1266, 1281, 1295, 1308, 1320, 1331, 1341, 1350, 1358, 1365, 1371, 1376, 1380, 1383]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381]
private theorem hMF_o6 : cFastB 73 72 32 304 72 73 = 1385 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1385 = 37 := by decide +kernel
private theorem hML_o6 : buildCMid 73 72 32 304 (nmin (231 + 1) 72) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1385 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 231 73 72 32 = (270804, 36052488, 12714788) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 170 73 72 32 80 152 0 = 908236 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 170 73 72 32 80 72 908236 = 7528000 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 170 73 72 32 72 0 7528000 = 13412592 := by decide +kernel
private theorem hTR_o6 : triRankFastB 170 231 73 72 32 = 13412592 := by
  apply triRankFastB_of_chunk
  rw [show 231 + 1 = 80 + 152 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 152 = 80 + 72 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 231 73 72 32 304 6 37 cML_o6 rIL_o6 1385 40 337 0 0 = (1234401, 12349965) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 231 73 72 32 304 6 37 cML_o6 rIL_o6 1385 40 297 1234401 12349965 = (8349743, 114481535) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 231 73 72 32 304 6 37 cML_o6 rIL_o6 1385 40 257 8349743 114481535 = (17323322, 411561019) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 231 73 72 32 304 6 37 cML_o6 rIL_o6 1385 40 217 17323322 411561019 = (24223502, 893289181) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 231 73 72 32 304 6 37 cML_o6 rIL_o6 1385 40 177 24223502 893289181 = (28908002, 1405095441) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 231 73 72 32 304 6 37 cML_o6 rIL_o6 1385 40 137 28908002 1405095441 = (31379456, 1770237718) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 231 73 72 32 304 6 37 cML_o6 rIL_o6 1385 40 97 31379456 1770237718 = (31970616, 1878570802) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 231 73 72 32 304 6 37 cML_o6 rIL_o6 1385 40 57 31970616 1878570802 = (31973872, 1879284058) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 231 73 72 32 304 6 37 cML_o6 rIL_o6 1385 40 17 31973872 1879284058 = (31973872, 1879284058) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 231 73 72 32 304 6 37 cML_o6 rIL_o6 1385 17 0 31973872 1879284058 = (31973872, 1879284058) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 231 73 72 32 304 6 = (31973872, 1879284058) := by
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
private theorem row_o6_ok : rowCheck win9.lo win9.hi 1 (win9.ones 6) = true := by
  change rowCheck 3301 3353 1 ⟨170, 231, 73, 72, 32, 6, 8741⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win9.o7: S=183, D=248, w=80, t=80, u=32, g=7, A=62372
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 726, 759, 792, 825, 858, 891, 924, 957, 990, 1023, 1056, 1089, 1121, 1152, 1182, 1211, 1239, 1266, 1292, 1317, 1341, 1364, 1386, 1407, 1427, 1446, 1464, 1481, 1497, 1512, 1526, 1539, 1551, 1562, 1572, 1581, 1589, 1596, 1602, 1607, 1611, 1614, 1616]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597]
private theorem hMF_o7 : cFastB 80 80 32 328 80 80 = 1617 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1617 = 40 := by decide +kernel
private theorem hML_o7 : buildCMid 80 80 32 328 (nmin (248 + 1) 80) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1617 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 248 80 80 32 = (337953, 48430228, 17204704) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 183 80 80 32 80 169 0 = 1030050 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 183 80 80 32 80 89 1030050 = 8353396 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 183 80 80 32 80 9 8353396 = 17987922 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 183 80 80 32 9 0 17987922 = 18017127 := by decide +kernel
private theorem hTR_o7 : triRankFastB 183 248 80 80 32 = 18017127 := by
  apply triRankFastB_of_chunk
  rw [show 248 + 1 = 80 + 169 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 169 = 80 + 89 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 89 = 80 + 9 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 248 80 80 32 328 7 40 cML_o7 rIL_o7 1617 40 368 0 0 = (1329601, 14628990) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 248 80 80 32 328 7 40 cML_o7 rIL_o7 1617 40 328 1329601 14628990 = (9186650, 133420497) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 248 80 80 32 328 7 40 cML_o7 rIL_o7 1617 40 288 9186650 133420497 = (20739490, 482687271) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 248 80 80 32 328 7 40 cML_o7 rIL_o7 1617 40 248 20739490 482687271 = (29996422, 1083977436) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 248 80 80 32 328 7 40 cML_o7 rIL_o7 1617 40 208 29996422 1083977436 = (36671762, 1781335356) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 248 80 80 32 328 7 40 cML_o7 rIL_o7 1617 40 168 36671762 1781335356 = (40759902, 2368507676) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 248 80 80 32 328 7 40 cML_o7 rIL_o7 1617 40 128 40759902 2368507676 = (42364512, 2659207977) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 248 80 80 32 328 7 40 cML_o7 rIL_o7 1617 40 88 42364512 2659207977 = (42509706, 2690453755) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 248 80 80 32 328 7 40 cML_o7 rIL_o7 1617 40 48 42509706 2690453755 = (42509706, 2690453755) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 248 80 80 32 328 7 40 cML_o7 rIL_o7 1617 40 8 42509706 2690453755 = (42509706, 2690453755) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 248 80 80 32 328 7 40 cML_o7 rIL_o7 1617 8 0 42509706 2690453755 = (42509706, 2690453755) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 248 80 80 32 328 7 = (42509706, 2690453755) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 80 + 328 = 40 + 368 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 368 = 40 + 328 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 328 = 40 + 288 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 288 = 40 + 248 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 248 = 40 + 208 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 208 = 40 + 168 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 168 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  exact hPK_o7_10
private theorem row_o7_ok : rowCheck win9.lo win9.hi 1 (win9.ones 7) = true := by
  change rowCheck 3301 3353 1 ⟨183, 248, 80, 80, 32, 7, 62372⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win9.o8: S=220, D=299, w=94, t=93, u=43, g=11, A=22126
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1034, 1078, 1122, 1166, 1210, 1254, 1298, 1342, 1385, 1427, 1468, 1508, 1547, 1585, 1622, 1658, 1693, 1727, 1760, 1792, 1823, 1853, 1882, 1910, 1937, 1963, 1988, 2012, 2035, 2057, 2078, 2098, 2117, 2135, 2152, 2168, 2183, 2197, 2210, 2222, 2233, 2243, 2252, 2260, 2267, 2273, 2278, 2282, 2285]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308, 331, 354, 378, 402, 427, 452, 478, 504, 531, 558, 586, 614, 643, 672, 702, 732, 763, 794, 826, 858, 891, 924, 958, 992, 1027, 1062, 1098, 1134, 1171, 1208, 1246, 1284, 1323, 1362, 1402, 1442, 1483, 1524, 1566, 1608, 1651, 1694, 1738, 1782, 1827, 1872, 1918, 1964, 2011, 2058, 2106, 2154, 2203, 2252]
private theorem hMF_o8 : cFastB 94 93 43 393 93 94 = 2287 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 2287 = 47 := by decide +kernel
private theorem hML_o8 : buildCMid 94 93 43 393 (nmin (299 + 1) 93) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 11 2287 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 299 94 93 43 = (578658, 99660837, 35158438) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 220 94 93 43 80 220 0 = 1115996 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 220 94 93 43 80 140 1115996 = 9600187 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 220 94 93 43 80 60 9600187 = 30569031 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 220 94 93 43 60 0 30569031 = 37061930 := by decide +kernel
private theorem hTR_o8 : triRankFastB 220 299 94 93 43 = 37061930 := by
  apply triRankFastB_of_chunk
  rw [show 299 + 1 = 80 + 220 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 220 = 80 + 140 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 140 = 80 + 60 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 299 94 93 43 393 11 47 cML_o8 rIL_o8 2287 40 447 0 0 = (1609251, 24134577) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 299 94 93 43 393 11 47 cML_o8 rIL_o8 2287 40 407 1609251 24134577 = (11371391, 209257367) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 299 94 93 43 393 11 47 cML_o8 rIL_o8 2287 40 367 11371391 209257367 = (31049972, 756905585) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 299 94 93 43 393 11 47 cML_o8 rIL_o8 2287 40 327 31049972 756905585 = (48873627, 1784580073) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 299 94 93 43 393 11 47 cML_o8 rIL_o8 2287 40 287 48873627 1784580073 = (63104927, 3159305173) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 299 94 93 43 393 11 47 cML_o8 rIL_o8 2287 40 247 63104927 3159305173 = (73677027, 4600313473) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 299 94 93 43 393 11 47 cML_o8 rIL_o8 2287 40 207 73677027 4600313473 = (80589927, 5814868973) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 299 94 93 43 393 11 47 cML_o8 rIL_o8 2287 40 167 80589927 5814868973 = (83901848, 6523760754) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 299 94 93 43 393 11 47 cML_o8 rIL_o8 2287 40 127 83901848 6523760754 = (84559898, 6688479008) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 299 94 93 43 393 11 47 cML_o8 rIL_o8 2287 40 87 84559898 6688479008 = (84560737, 6688722910) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 299 94 93 43 393 11 47 cML_o8 rIL_o8 2287 40 47 84560737 6688722910 = (84560737, 6688722910) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 299 94 93 43 393 11 47 cML_o8 rIL_o8 2287 40 7 84560737 6688722910 = (84560737, 6688722910) := by decide +kernel
private theorem hPK_o8_12 : pluckerChunk 299 94 93 43 393 11 47 cML_o8 rIL_o8 2287 7 0 84560737 6688722910 = (84560737, 6688722910) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 299 94 93 43 393 11 = (84560737, 6688722910) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 94 + 393 = 40 + 447 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 447 = 40 + 407 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 407 = 40 + 367 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 367 = 40 + 327 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 327 = 40 + 287 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 287 = 40 + 247 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 247 = 40 + 207 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 207 = 40 + 167 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 167 = 40 + 127 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 127 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_11]
  exact hPK_o8_12
private theorem row_o8_ok : rowCheck win9.lo win9.hi 1 (win9.ones 8) = true := by
  change rowCheck 3301 3353 1 ⟨220, 299, 94, 93, 43, 11, 22126⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win9.h0: S=31, D=42, w=12, t=12, u=5, g=1, A=86
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 38, 42, 45, 47]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46]
private theorem hMF_h0 : cFastB 12 12 5 54 12 12 = 48 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 48 = 6 := by decide +kernel
private theorem hML_h0 : buildCMid 12 12 5 54 (nmin (42 + 1) 12) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 48 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 42 12 12 5 = (1776, 42428, 13409) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 31 12 12 5 43 0 0 = 16755 := by decide +kernel
private theorem hTR_h0 : triRankFastB 31 42 12 12 5 = 16755 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 42 12 12 5 54 1 6 cML_h0 rIL_h0 48 40 26 0 0 = (36679, 382975) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 42 12 12 5 54 1 6 cML_h0 rIL_h0 48 26 0 36679 382975 = (38416, 438945) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 42 12 12 5 54 1 = (38416, 438945) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 12 + 54 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  exact hPK_h0_1
private theorem row_h0_ok : rowCheck win9.lo win9.hi 2 (win9.h0) = true := by
  change rowCheck 3301 3353 2 ⟨31, 42, 12, 12, 5, 1, 86⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win9.h1: S=132, D=179, w=57, t=57, u=25, g=19, A=179
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 533, 558, 582, 605, 627, 648, 668, 687, 705, 722, 738, 753, 767, 780, 792, 803, 813, 822, 830, 837, 843, 848, 852, 855, 857]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454, 486, 519, 552, 586, 620, 655, 690, 726, 762, 799, 836]
private theorem hMF_h1 : cFastB 57 57 25 236 57 57 = 858 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 858 = 29 := by decide +kernel
private theorem hML_h1 : buildCMid 57 57 25 236 (nmin (179 + 1) 57) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 19 858 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 179 57 57 25 = (129987, 13423124, 4760275) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 132 57 57 25 80 100 0 = 756616 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 132 57 57 25 80 20 756616 = 4832027 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 132 57 57 25 20 0 4832027 = 5013362 := by decide +kernel
private theorem hTR_h1 : triRankFastB 132 179 57 57 25 = 5013362 := by
  apply triRankFastB_of_chunk
  rw [show 179 + 1 = 80 + 100 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  rw [show 100 = 80 + 20 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_1]
  exact hTR_h1_2
private theorem hPK_h1_0 : pluckerChunk 179 57 57 25 236 19 29 cML_h1 rIL_h1 858 40 253 0 0 = (847651, 19512393) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 179 57 57 25 236 19 29 cML_h1 rIL_h1 858 40 213 847651 19512393 = (4505163, 138205793) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 179 57 57 25 236 19 29 cML_h1 rIL_h1 858 40 173 4505163 138205793 = (7363323, 329830413) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 179 57 57 25 236 19 29 cML_h1 rIL_h1 858 40 133 7363323 329830413 = (8848683, 487216577) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 179 57 57 25 236 19 29 cML_h1 rIL_h1 858 40 93 8848683 487216577 = (9113679, 524406718) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 179 57 57 25 236 19 29 cML_h1 rIL_h1 858 40 53 9113679 524406718 = (9113679, 524406718) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 179 57 57 25 236 19 29 cML_h1 rIL_h1 858 40 13 9113679 524406718 = (9113679, 524406718) := by decide +kernel
private theorem hPK_h1_7 : pluckerChunk 179 57 57 25 236 19 29 cML_h1 rIL_h1 858 13 0 9113679 524406718 = (9113679, 524406718) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 179 57 57 25 236 19 = (9113679, 524406718) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 57 + 236 = 40 + 253 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 253 = 40 + 213 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 213 = 40 + 173 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 173 = 40 + 133 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 133 = 40 + 93 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 93 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_6]
  exact hPK_h1_7
private theorem row_h1_ok : rowCheck win9.lo win9.hi 2 (win9.h1) = true := by
  change rowCheck 3301 3353 2 ⟨132, 179, 57, 57, 25, 19, 179⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win9_ok : windowCheck win9 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
