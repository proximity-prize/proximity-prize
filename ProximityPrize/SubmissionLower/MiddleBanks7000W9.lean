import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win9.o0: S=100, D=136, w=43, t=43, u=20, g=0, A=124192
private def cML_o0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 314, 333, 351, 368, 384, 399, 413, 426, 438, 449, 459, 468, 476, 483, 489, 494, 498, 501, 503]
private def rIL_o0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342, 361, 380, 400, 420, 441, 462, 484]
private theorem hMF_o0 : cFastB 43 43 20 179 43 43 = 504 := by decide +kernel
private theorem hsB_o0 : Nat.sqrt 504 = 22 := by decide +kernel
private theorem hML_o0 : buildCMid 43 43 20 179 (nmin (136 + 1) 43) 0 = cML_o0 := by decide +kernel
private theorem hRL_o0 : buildRInf 0 504 200 1 = rIL_o0 := by decide +kernel
private theorem hTS_o0 : triStatsFast 136 43 43 20 = (58212, 4562880, 1613178) := by decide +kernel
private theorem hTR_o0_0 : triRankChunk 100 43 43 20 80 57 0 = 582768 := by decide +kernel
private theorem hTR_o0_1 : triRankChunk 100 43 43 20 57 0 582768 = 1699968 := by decide +kernel
private theorem hTR_o0 : triRankFastB 100 136 43 43 20 = 1699968 := by
  apply triRankFastB_of_chunk
  rw [show 136 + 1 = 80 + 57 by decide, triRankChunk_add, Nat.zero_add, hTR_o0_0]
  exact hTR_o0_1
private theorem hPK_o0_0 : pluckerChunk 136 43 43 20 179 0 22 cML_o0 rIL_o0 504 40 182 0 0 = (704851, 2839688) := by decide +kernel
private theorem hPK_o0_1 : pluckerChunk 136 43 43 20 179 0 22 cML_o0 rIL_o0 504 40 142 704851 2839688 = (2716451, 32273455) := by decide +kernel
private theorem hPK_o0_2 : pluckerChunk 136 43 43 20 179 0 22 cML_o0 rIL_o0 504 40 102 2716451 32273455 = (4025645, 95506565) := by decide +kernel
private theorem hPK_o0_3 : pluckerChunk 136 43 43 20 179 0 22 cML_o0 rIL_o0 504 40 62 4025645 95506565 = (4536571, 138959116) := by decide +kernel
private theorem hPK_o0_4 : pluckerChunk 136 43 43 20 179 0 22 cML_o0 rIL_o0 504 40 22 4536571 138959116 = (4562766, 141981402) := by decide +kernel
private theorem hPK_o0_5 : pluckerChunk 136 43 43 20 179 0 22 cML_o0 rIL_o0 504 22 0 4562766 141981402 = (4562766, 141981402) := by decide +kernel
private theorem hPK_o0 : pluckerUGFast 136 43 43 20 179 0 = (4562766, 141981402) := by
  apply pluckerUGFast_of_chunk hMF_o0 hsB_o0 hML_o0 hRL_o0
  rw [show 43 + 179 = 40 + 182 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_0]
  rw [show 182 = 40 + 142 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_1]
  rw [show 142 = 40 + 102 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_2]
  rw [show 102 = 40 + 62 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_3]
  rw [show 62 = 40 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_4]
  exact hPK_o0_5
private theorem row_o0_ok : rowCheck win9.lo win9.hi 1 (win9.ones 0) = true := by
  change rowCheck 3276 3475 1 ⟨100, 136, 43, 43, 20, 0, 124192⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win9.o1: S=116, D=158, w=49, t=49, u=23, g=1, A=31113
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 395, 417, 438, 458, 477, 495, 512, 528, 543, 557, 570, 582, 593, 603, 612, 620, 627, 633, 638, 642, 645, 647]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647]
private theorem hMF_o1 : cFastB 49 49 23 207 49 49 = 648 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 648 = 25 := by decide +kernel
private theorem hML_o1 : buildCMid 49 49 23 207 (nmin (158 + 1) 49) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 648 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 158 49 49 23 = (87156, 7917804, 2757904) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 116 49 49 23 80 79 0 = 630257 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 116 49 49 23 79 0 630257 = 2952594 := by decide +kernel
private theorem hTR_o1 : triRankFastB 116 158 49 49 23 = 2952594 := by
  apply triRankFastB_of_chunk
  rw [show 158 + 1 = 80 + 79 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  exact hTR_o1_1
private theorem hPK_o1_0 : pluckerChunk 158 49 49 23 207 1 25 cML_o1 rIL_o1 648 40 216 0 0 = (829801, 4165908) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 158 49 49 23 207 1 25 cML_o1 rIL_o1 648 40 176 829801 4165908 = (3840614, 45144883) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 158 49 49 23 207 1 25 cML_o1 rIL_o1 648 40 136 3840614 45144883 = (6124568, 147282795) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 158 49 49 23 207 1 25 cML_o1 rIL_o1 648 40 96 6124568 147282795 = (7373213, 251205005) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 158 49 49 23 207 1 25 cML_o1 rIL_o1 648 40 56 7373213 251205005 = (7675313, 286700058) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 158 49 49 23 207 1 25 cML_o1 rIL_o1 648 40 16 7675313 286700058 = (7675824, 286777288) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 158 49 49 23 207 1 25 cML_o1 rIL_o1 648 16 0 7675824 286777288 = (7675824, 286777288) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 158 49 49 23 207 1 = (7675824, 286777288) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 49 + 207 = 40 + 216 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 216 = 40 + 176 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 176 = 40 + 136 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 136 = 40 + 96 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 96 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win9.lo win9.hi 1 (win9.ones 1) = true := by
  change rowCheck 3276 3475 1 ⟨116, 158, 49, 49, 23, 1, 31113⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win9.o2: S=129, D=175, w=56, t=55, u=26, g=2, A=15966
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 512, 537, 561, 584, 606, 627, 647, 666, 684, 701, 717, 732, 746, 759, 771, 782, 792, 801, 809, 816, 822, 827, 831, 834]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832]
private theorem hMF_o2 : cFastB 56 55 26 231 55 56 = 836 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 836 = 28 := by decide +kernel
private theorem hML_o2 : buildCMid 56 55 26 231 (nmin (175 + 1) 55) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 836 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 175 56 55 26 = (123756, 12500685, 4469610) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 129 56 55 26 80 96 0 = 755823 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 129 56 55 26 80 16 755823 = 4563248 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 129 56 55 26 16 0 4563248 = 4659332 := by decide +kernel
private theorem hTR_o2 : triRankFastB 129 175 56 55 26 = 4659332 := by
  apply triRankFastB_of_chunk
  rw [show 175 + 1 = 80 + 96 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 96 = 80 + 16 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 175 56 55 26 231 2 28 cML_o2 rIL_o2 836 40 247 0 0 = (925001, 5564333) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 175 56 55 26 231 2 28 cML_o2 rIL_o2 836 40 207 925001 5564333 = (5011502, 57801018) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 175 56 55 26 231 2 28 cML_o2 rIL_o2 836 40 167 5011502 57801018 = (8582278, 200504376) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 175 56 55 26 231 2 28 cML_o2 rIL_o2 836 40 127 8582278 200504376 = (10827398, 377048656) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 175 56 55 26 231 2 28 cML_o2 rIL_o2 836 40 87 10827398 377048656 = (11753183, 484219511) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 175 56 55 26 231 2 28 cML_o2 rIL_o2 836 40 47 11753183 484219511 = (11829948, 495536094) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 175 56 55 26 231 2 28 cML_o2 rIL_o2 836 40 7 11829948 495536094 = (11829948, 495536094) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 175 56 55 26 231 2 28 cML_o2 rIL_o2 836 7 0 11829948 495536094 = (11829948, 495536094) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 175 56 55 26 231 2 = (11829948, 495536094) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 56 + 231 = 40 + 247 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 247 = 40 + 207 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 207 = 40 + 167 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 167 = 40 + 127 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 127 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  exact hPK_o2_7
private theorem row_o2_ok : rowCheck win9.lo win9.hi 1 (win9.ones 2) = true := by
  change rowCheck 3276 3475 1 ⟨129, 175, 56, 55, 26, 2, 15966⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win9.o3: S=143, D=194, w=62, t=62, u=28, g=3, A=10180
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 609, 637, 664, 690, 715, 739, 762, 784, 805, 825, 844, 862, 879, 895, 910, 924, 937, 949, 960, 970, 979, 987, 994, 1000, 1005, 1009, 1012, 1014]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006]
private theorem hMF_o3 : cFastB 62 62 28 256 62 62 = 1015 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 1015 = 31 := by decide +kernel
private theorem hML_o3 : buildCMid 62 62 28 256 (nmin (194 + 1) 62) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 1015 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 194 62 62 28 = (166460, 18639460, 6650280) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 143 62 62 28 80 115 0 = 822226 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 143 62 62 28 80 35 822226 = 6035474 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 143 62 62 28 35 0 6035474 = 6942275 := by decide +kernel
private theorem hTR_o3 : triRankFastB 143 194 62 62 28 = 6942275 := by
  apply triRankFastB_of_chunk
  rw [show 194 + 1 = 80 + 115 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 115 = 80 + 35 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 194 62 62 28 256 3 31 cML_o3 rIL_o3 1015 40 278 0 0 = (1032101, 7236136) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 194 62 62 28 256 3 31 cML_o3 rIL_o3 1015 40 238 1032101 7236136 = (6202034, 72671962) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 194 62 62 28 256 3 31 cML_o3 rIL_o3 1015 40 198 6202034 72671962 = (11340075, 260287610) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 194 62 62 28 256 3 31 cML_o3 rIL_o3 1015 40 158 11340075 260287610 = (14893335, 525889390) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 194 62 62 28 256 3 31 cML_o3 rIL_o3 1015 40 118 14893335 525889390 = (16822970, 744506964) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 194 62 62 28 256 3 31 cML_o3 rIL_o3 1015 40 78 16822970 744506964 = (17309790, 816720674) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 194 62 62 28 256 3 31 cML_o3 rIL_o3 1015 40 38 17309790 816720674 = (17312722, 817255813) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 194 62 62 28 256 3 31 cML_o3 rIL_o3 1015 38 0 17312722 817255813 = (17312722, 817255813) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 194 62 62 28 256 3 = (17312722, 817255813) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 62 + 256 = 40 + 278 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 278 = 40 + 238 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 238 = 40 + 198 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 198 = 40 + 158 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 158 = 40 + 118 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 118 = 40 + 78 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 78 = 40 + 38 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  exact hPK_o3_7
private theorem row_o3_ok : rowCheck win9.lo win9.hi 1 (win9.ones 3) = true := by
  change rowCheck 3276 3475 1 ⟨143, 194, 62, 62, 28, 3, 10180⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win9.o4: S=153, D=208, w=67, t=67, u=30, g=4, A=47054
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 682, 713, 743, 772, 800, 827, 853, 878, 902, 925, 947, 968, 988, 1007, 1025, 1042, 1058, 1073, 1087, 1100, 1112, 1123, 1133, 1142, 1150, 1157, 1163, 1168, 1172, 1175, 1177]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160]
private theorem hMF_o4 : cFastB 67 67 30 275 67 67 = 1178 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1178 = 34 := by decide +kernel
private theorem hML_o4 : buildCMid 67 67 30 275 (nmin (208 + 1) 67) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1178 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 208 67 67 30 = (206739, 24845787, 8920467) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 153 67 67 30 80 129 0 = 882395 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 153 67 67 30 80 49 882395 = 6901109 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 153 67 67 30 49 0 6901109 = 9182344 := by decide +kernel
private theorem hTR_o4 : triRankFastB 153 208 67 67 30 = 9182344 := by
  apply triRankFastB_of_chunk
  rw [show 208 + 1 = 80 + 129 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 129 = 80 + 49 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 208 67 67 30 275 4 34 cML_o4 rIL_o4 1178 40 302 0 0 = (1109451, 8884944) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 208 67 67 30 275 4 34 cML_o4 rIL_o4 1178 40 262 1109451 8884944 = (7109064, 86522091) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 208 67 67 30 275 4 34 cML_o4 rIL_o4 1178 40 222 7109064 86522091 = (13735228, 313032211) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 208 67 67 30 275 4 34 cML_o4 rIL_o4 1178 40 182 13735228 313032211 = (18557463, 658711998) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 208 67 67 30 275 4 34 cML_o4 rIL_o4 1178 40 142 18557463 658711998 = (21494903, 983996138) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 208 67 67 30 275 4 34 cML_o4 rIL_o4 1178 40 102 21494903 983996138 = (22611599, 1148899062) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 208 67 67 30 275 4 34 cML_o4 rIL_o4 1178 40 62 22611599 1148899062 = (22689413, 1162923947) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 208 67 67 30 275 4 34 cML_o4 rIL_o4 1178 40 22 22689413 1162923947 = (22689413, 1162923947) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 208 67 67 30 275 4 34 cML_o4 rIL_o4 1178 22 0 22689413 1162923947 = (22689413, 1162923947) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 208 67 67 30 275 4 = (22689413, 1162923947) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 67 + 275 = 40 + 302 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 302 = 40 + 262 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 262 = 40 + 222 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 222 = 40 + 182 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 182 = 40 + 142 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 142 = 40 + 102 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 102 = 40 + 62 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 62 = 40 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  exact hPK_o4_8
private theorem row_o4_ok : rowCheck win9.lo win9.hi 1 (win9.ones 4) = true := by
  change rowCheck 3276 3475 1 ⟨153, 208, 67, 67, 30, 4, 47054⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win9.o5: S=167, D=227, w=73, t=73, u=33, g=5, A=13493
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 663, 697, 731, 765, 799, 833, 866, 898, 929, 959, 988, 1016, 1043, 1069, 1094, 1118, 1141, 1163, 1184, 1204, 1223, 1241, 1258, 1274, 1289, 1303, 1316, 1328, 1339, 1349, 1358, 1366, 1373, 1379, 1384, 1388, 1391, 1393]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361]
private theorem hMF_o5 : cFastB 73 73 33 300 73 73 = 1394 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1394 = 37 := by decide +kernel
private theorem hML_o5 : buildCMid 73 73 33 300 (nmin (227 + 1) 73) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1394 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 227 73 73 33 = (266951, 35006128, 12565703) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 167 73 73 33 80 148 0 = 950720 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 167 73 73 33 80 68 950720 = 7712020 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 167 73 73 33 68 0 7712020 = 12940859 := by decide +kernel
private theorem hTR_o5 : triRankFastB 167 227 73 73 33 = 12940859 := by
  apply triRankFastB_of_chunk
  rw [show 227 + 1 = 80 + 148 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 148 = 80 + 68 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 227 73 73 33 300 5 37 cML_o5 rIL_o5 1394 40 333 0 0 = (1216551, 10955397) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 227 73 73 33 300 5 37 cML_o5 rIL_o5 1394 40 293 1216551 10955397 = (8235688, 104314497) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 227 73 73 33 300 5 37 cML_o5 rIL_o5 1394 40 253 8235688 104314497 = (17148437, 382664547) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 227 73 73 33 300 5 37 cML_o5 rIL_o5 1394 40 213 17148437 382664547 = (24001661, 844364850) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 227 73 73 33 300 5 37 cML_o5 rIL_o5 1394 40 173 24001661 844364850 = (28625381, 1337958990) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 227 73 73 33 300 5 37 cML_o5 rIL_o5 1394 40 133 28625381 1337958990 = (31024261, 1686044172) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 227 73 73 33 300 5 37 cML_o5 rIL_o5 1394 40 93 31024261 1686044172 = (31572651, 1784938804) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 227 73 73 33 300 5 37 cML_o5 rIL_o5 1394 40 53 31572651 1784938804 = (31574628, 1785367027) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 227 73 73 33 300 5 37 cML_o5 rIL_o5 1394 40 13 31574628 1785367027 = (31574628, 1785367027) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 227 73 73 33 300 5 37 cML_o5 rIL_o5 1394 13 0 31574628 1785367027 = (31574628, 1785367027) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 227 73 73 33 300 5 = (31574628, 1785367027) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 73 + 300 = 40 + 333 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 333 = 40 + 293 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 293 = 40 + 253 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 253 = 40 + 213 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 213 = 40 + 173 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 173 = 40 + 133 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 133 = 40 + 93 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 93 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  exact hPK_o5_9
private theorem row_o5_ok : rowCheck win9.lo win9.hi 1 (win9.ones 5) = true := by
  change rowCheck 3276 3475 1 ⟨167, 227, 73, 73, 33, 5, 13493⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win9.o6: S=181, D=246, w=78, t=78, u=35, g=6, A=12730
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 738, 774, 810, 846, 882, 918, 954, 989, 1023, 1056, 1088, 1119, 1149, 1178, 1206, 1233, 1259, 1284, 1308, 1331, 1353, 1374, 1394, 1413, 1431, 1448, 1464, 1479, 1493, 1506, 1518, 1529, 1539, 1548, 1556, 1563, 1569, 1574, 1578, 1581, 1583]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577]
private theorem hMF_o6 : cFastB 78 78 35 324 78 78 = 1584 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1584 = 39 := by decide +kernel
private theorem hML_o6 : buildCMid 78 78 35 324 (nmin (246 + 1) 78) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1584 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 246 78 78 35 = (329472, 46736580, 16572648) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 181 78 78 35 80 167 0 = 973159 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 181 78 78 35 80 87 973159 = 8126705 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 181 78 78 35 80 7 8126705 = 17334851 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 181 78 78 35 7 0 17334851 = 17349677 := by decide +kernel
private theorem hTR_o6 : triRankFastB 181 246 78 78 35 = 17349677 := by
  apply triRankFastB_of_chunk
  rw [show 246 + 1 = 80 + 167 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 167 = 80 + 87 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 87 = 80 + 7 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  exact hTR_o6_3
private theorem hPK_o6_0 : pluckerChunk 246 78 78 35 324 6 39 cML_o6 rIL_o6 1584 40 362 0 0 = (1323651, 13240050) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 246 78 78 35 324 6 39 cML_o6 rIL_o6 1584 40 322 1323651 13240050 = (9185323, 123597840) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 246 78 78 35 324 6 39 cML_o6 rIL_o6 1584 40 282 9185323 123597840 = (20487928, 455609201) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 246 78 78 35 324 6 39 cML_o6 rIL_o6 1584 40 242 20487928 455609201 = (29533168, 1036484156) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 246 78 78 35 324 6 39 cML_o6 rIL_o6 1584 40 202 29533168 1036484156 = (36049008, 1712199876) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 246 78 78 35 324 6 39 cML_o6 rIL_o6 1584 40 162 36049008 1712199876 = (40030448, 2280651596) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 246 78 78 35 324 6 39 cML_o6 rIL_o6 1584 40 122 40030448 2280651596 = (41585128, 2560570195) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 246 78 78 35 324 6 39 cML_o6 rIL_o6 1584 40 82 41585128 2560570195 = (41723119, 2590052015) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 246 78 78 35 324 6 39 cML_o6 rIL_o6 1584 40 42 41723119 2590052015 = (41723119, 2590052015) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 246 78 78 35 324 6 39 cML_o6 rIL_o6 1584 40 2 41723119 2590052015 = (41723119, 2590052015) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 246 78 78 35 324 6 39 cML_o6 rIL_o6 1584 2 0 41723119 2590052015 = (41723119, 2590052015) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 246 78 78 35 324 6 = (41723119, 2590052015) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 78 + 324 = 40 + 362 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 362 = 40 + 322 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 322 = 40 + 282 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 282 = 40 + 242 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 242 = 40 + 202 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 202 = 40 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 162 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  exact hPK_o6_10
private theorem row_o6_ok : rowCheck win9.lo win9.hi 1 (win9.ones 6) = true := by
  change rowCheck 3276 3475 1 ⟨181, 246, 78, 78, 35, 6, 12730⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win9.o7: S=194, D=264, w=83, t=83, u=36, g=7, A=22470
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
private theorem row_o7_ok : rowCheck win9.lo win9.hi 1 (win9.ones 7) = true := by
  change rowCheck 3276 3475 1 ⟨194, 264, 83, 83, 36, 7, 22470⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win9.o8: S=203, D=276, w=89, t=89, u=40, g=8, A=14991
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 902, 943, 984, 1025, 1066, 1107, 1148, 1189, 1230, 1270, 1309, 1347, 1384, 1420, 1455, 1489, 1522, 1554, 1585, 1615, 1644, 1672, 1699, 1725, 1750, 1774, 1797, 1819, 1840, 1860, 1879, 1897, 1914, 1930, 1945, 1959, 1972, 1984, 1995, 2005, 2014, 2022, 2029, 2035, 2040, 2044, 2047, 2049]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008]
private theorem hMF_o8 : cFastB 89 89 40 365 89 89 = 2050 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 2050 = 45 := by decide +kernel
private theorem hML_o8 : buildCMid 89 89 40 365 (nmin (276 + 1) 89) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 2050 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 276 89 89 40 = (476625, 76022200, 27359300) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 203 89 89 40 80 197 0 = 1139442 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 203 89 89 40 80 117 1139442 = 9434256 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 203 89 89 40 80 37 9434256 = 26426471 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 203 89 89 40 37 0 26426471 = 28034935 := by decide +kernel
private theorem hTR_o8 : triRankFastB 203 276 89 89 40 = 28034935 := by
  apply triRankFastB_of_chunk
  rw [show 276 + 1 = 80 + 197 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 197 = 80 + 117 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 117 = 80 + 37 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 276 89 89 40 365 8 45 cML_o8 rIL_o8 2050 40 414 0 0 = (1490251, 17882044) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 276 89 89 40 365 8 45 cML_o8 rIL_o8 2050 40 374 1490251 17882044 = (10469391, 161343414) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 276 89 89 40 365 8 45 cML_o8 rIL_o8 2050 40 334 10469391 161343414 = (27053386, 595469821) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 276 89 89 40 365 8 45 cML_o8 rIL_o8 2050 40 294 27053386 595469821 = (41391910, 1411947399) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 276 89 89 40 365 8 45 cML_o8 rIL_o8 2050 40 254 41391910 1411947399 = (52499670, 2477739579) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 276 89 89 40 365 8 45 cML_o8 rIL_o8 2050 40 214 52499670 2477739579 = (60327430, 3538352559) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 276 89 89 40 365 8 45 cML_o8 rIL_o8 2050 40 174 60327430 3538352559 = (64876481, 4331639874) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 276 89 89 40 365 8 45 cML_o8 rIL_o8 2050 40 134 64876481 4331639874 = (66450931, 4664816056) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 276 89 89 40 365 8 45 cML_o8 rIL_o8 2050 40 94 66450931 4664816056 = (66549841, 4689168993) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 276 89 89 40 365 8 45 cML_o8 rIL_o8 2050 40 54 66549841 4689168993 = (66549841, 4689168993) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 276 89 89 40 365 8 45 cML_o8 rIL_o8 2050 40 14 66549841 4689168993 = (66549841, 4689168993) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 276 89 89 40 365 8 45 cML_o8 rIL_o8 2050 14 0 66549841 4689168993 = (66549841, 4689168993) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 276 89 89 40 365 8 = (66549841, 4689168993) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 89 + 365 = 40 + 414 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 414 = 40 + 374 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 374 = 40 + 334 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 334 = 40 + 294 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 294 = 40 + 254 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 254 = 40 + 214 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 214 = 40 + 174 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 174 = 40 + 134 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 134 = 40 + 94 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 94 = 40 + 54 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 54 = 40 + 14 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  exact hPK_o8_11
private theorem row_o8_ok : rowCheck win9.lo win9.hi 1 (win9.ones 8) = true := by
  change rowCheck 3276 3475 1 ⟨203, 276, 89, 89, 40, 8, 14991⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win9.o9: S=160, D=219, w=73, t=73, u=32, g=1, A=797
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 726, 759, 792, 825, 858, 890, 921, 951, 980, 1008, 1035, 1061, 1086, 1110, 1133, 1155, 1176, 1196, 1215, 1233, 1250, 1266, 1281, 1295, 1308, 1320, 1331, 1341, 1350, 1358, 1365, 1371, 1376, 1380, 1383, 1385]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222, 1257, 1293, 1329, 1366]
private theorem hMF_o9 : cFastB 73 73 32 292 73 73 = 1386 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1386 = 37 := by decide +kernel
private theorem hML_o9 : buildCMid 73 73 32 292 (nmin (219 + 1) 73) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1386 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 219 73 73 32 = (254331, 32326140, 11925023) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 160 73 73 32 80 140 0 = 981388 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 160 73 73 32 80 60 981388 = 7765558 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 160 73 73 32 60 0 7765558 = 11630433 := by decide +kernel
private theorem hTR_o9 : triRankFastB 160 219 73 73 32 = 11630433 := by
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
private theorem row_o9_ok : rowCheck win9.lo win9.hi 1 (win9.ones 9) = true := by
  change rowCheck 3276 3475 1 ⟨160, 219, 73, 73, 32, 1, 797⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win9.h0: S=35, D=48, w=14, t=14, u=6, g=1, A=67
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 48, 53, 57, 60, 62]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61]
private theorem hMF_h0 : cFastB 14 14 6 62 14 14 = 63 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 63 = 7 := by decide +kernel
private theorem hML_h0 : buildCMid 14 14 6 62 (nmin (48 + 1) 14) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 63 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 48 14 14 6 = (2646, 72429, 23436) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 35 14 14 6 49 0 0 = 27566 := by decide +kernel
private theorem hTR_h0 : triRankFastB 35 48 14 14 6 = 27566 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 48 14 14 6 62 1 7 cML_h0 rIL_h0 63 40 36 0 0 = (58538, 596779) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 48 14 14 6 62 1 7 cML_h0 rIL_h0 63 36 0 58538 596779 = (66238, 844996) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 48 14 14 6 62 1 = (66238, 844996) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 14 + 62 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  exact hPK_h0_1
private theorem row_h0_ok : rowCheck win9.lo win9.hi 2 (win9.h0) = true := by
  change rowCheck 3276 3475 2 ⟨35, 48, 14, 14, 6, 1, 67⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win9.h1: S=114, D=155, w=49, t=49, u=22, g=15, A=159
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 413, 434, 454, 473, 491, 508, 524, 539, 553, 566, 578, 589, 599, 608, 616, 623, 629, 634, 638, 641, 643]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510, 540, 570, 601, 632]
private theorem hMF_h1 : cFastB 49 49 22 204 49 49 = 644 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 644 = 25 := by decide +kernel
private theorem hML_h1 : buildCMid 49 49 22 204 (nmin (155 + 1) 49) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 15 644 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 155 49 49 22 = (84686, 7565390, 2669840) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 114 49 49 22 80 76 0 = 650884 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 114 49 49 22 76 0 650884 = 2817303 := by decide +kernel
private theorem hTR_h1 : triRankFastB 114 155 49 49 22 = 2817303 := by
  apply triRankFastB_of_chunk
  rw [show 155 + 1 = 80 + 76 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  exact hTR_h1_1
private theorem hPK_h1_0 : pluckerChunk 155 49 49 22 204 15 25 cML_h1 rIL_h1 644 40 213 0 0 = (728651, 13864009) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 155 49 49 22 204 15 25 cML_h1 rIL_h1 644 40 173 728651 13864009 = (3181170, 92350187) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 155 49 49 22 204 15 25 cML_h1 rIL_h1 644 40 133 3181170 92350187 = (4738050, 200176387) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 155 49 49 22 204 15 25 cML_h1 rIL_h1 644 40 93 4738050 200176387 = (5274515, 257063344) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 155 49 49 22 204 15 25 cML_h1 rIL_h1 644 40 53 5274515 257063344 = (5284022, 258386330) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 155 49 49 22 204 15 25 cML_h1 rIL_h1 644 40 13 5284022 258386330 = (5284022, 258386330) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 155 49 49 22 204 15 25 cML_h1 rIL_h1 644 13 0 5284022 258386330 = (5284022, 258386330) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 155 49 49 22 204 15 = (5284022, 258386330) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 49 + 204 = 40 + 213 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 213 = 40 + 173 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 173 = 40 + 133 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 133 = 40 + 93 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 93 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  exact hPK_h1_6
private theorem row_h1_ok : rowCheck win9.lo win9.hi 2 (win9.h1) = true := by
  change rowCheck 3276 3475 2 ⟨114, 155, 49, 49, 22, 15, 159⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win9_ok : windowCheck win9 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
