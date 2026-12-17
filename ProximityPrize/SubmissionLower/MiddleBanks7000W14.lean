import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win14.o0: S=111, D=151, w=48, t=48, u=22, g=0, A=73179
private def cML_o0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 390, 411, 431, 450, 468, 485, 501, 516, 530, 543, 555, 566, 576, 585, 593, 600, 606, 611, 615, 618, 620]
private def rIL_o0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342, 361, 380, 400, 420, 441, 462, 484, 506, 529, 552, 576, 600]
private theorem hMF_o0 : cFastB 48 48 22 199 48 48 = 621 := by decide +kernel
private theorem hsB_o0 : Nat.sqrt 621 = 24 := by decide +kernel
private theorem hML_o0 : buildCMid 48 48 22 199 (nmin (151 + 1) 48) 0 = cML_o0 := by decide +kernel
private theorem hRL_o0 : buildRInf 0 621 200 1 = rIL_o0 := by decide +kernel
private theorem hTS_o0 : triStatsFast 151 48 48 22 = (79488, 6922701, 2458010) := by decide +kernel
private theorem hTR_o0_0 : triRankChunk 111 48 48 22 80 72 0 = 645484 := by decide +kernel
private theorem hTR_o0_1 : triRankChunk 111 48 48 22 72 0 645484 = 2570950 := by decide +kernel
private theorem hTR_o0 : triRankFastB 111 151 48 48 22 = 2570950 := by
  apply triRankFastB_of_chunk
  rw [show 151 + 1 = 80 + 72 by decide, triRankChunk_add, Nat.zero_add, hTR_o0_0]
  exact hTR_o0_1
private theorem hPK_o0_0 : pluckerChunk 151 48 48 22 199 0 24 cML_o0 rIL_o0 621 40 207 0 0 = (794101, 3194273) := by decide +kernel
private theorem hPK_o0_1 : pluckerChunk 151 48 48 22 199 0 24 cML_o0 rIL_o0 621 40 167 794101 3194273 = (3572099, 37879709) := by decide +kernel
private theorem hPK_o0_2 : pluckerChunk 151 48 48 22 199 0 24 cML_o0 rIL_o0 621 40 127 3572099 37879709 = (5637963, 126850629) := by decide +kernel
private theorem hPK_o0_3 : pluckerChunk 151 48 48 22 199 0 24 cML_o0 rIL_o0 621 40 87 5637963 126850629 = (6712143, 214181529) := by decide +kernel
private theorem hPK_o0_4 : pluckerChunk 151 48 48 22 199 0 24 cML_o0 rIL_o0 621 40 47 6712143 214181529 = (6922323, 238245968) := by decide +kernel
private theorem hPK_o0_5 : pluckerChunk 151 48 48 22 199 0 24 cML_o0 rIL_o0 621 40 7 6922323 238245968 = (6922323, 238245968) := by decide +kernel
private theorem hPK_o0_6 : pluckerChunk 151 48 48 22 199 0 24 cML_o0 rIL_o0 621 7 0 6922323 238245968 = (6922323, 238245968) := by decide +kernel
private theorem hPK_o0 : pluckerUGFast 151 48 48 22 199 0 = (6922323, 238245968) := by
  apply pluckerUGFast_of_chunk hMF_o0 hsB_o0 hML_o0 hRL_o0
  rw [show 48 + 199 = 40 + 207 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_0]
  rw [show 207 = 40 + 167 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_1]
  rw [show 167 = 40 + 127 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_2]
  rw [show 127 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_3]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_4]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_5]
  exact hPK_o0_6
private theorem row_o0_ok : rowCheck win14.lo win14.hi 1 (win14.ones 0) = true := by
  change rowCheck 2701 2830 1 ⟨111, 151, 48, 48, 22, 0, 73179⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win14.o1: S=124, D=169, w=54, t=53, u=25, g=1, A=67835
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 480, 504, 527, 549, 570, 590, 609, 627, 644, 660, 675, 689, 702, 714, 725, 735, 744, 752, 759, 765, 770, 774, 777]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753]
private theorem hMF_o1 : cFastB 54 53 25 223 53 54 = 779 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 779 = 27 := by decide +kernel
private theorem hML_o1 : buildCMid 54 53 25 223 (nmin (169 + 1) 53) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 779 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 169 54 53 25 = (111424, 10866831, 3878981) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 124 54 53 25 80 90 0 = 714020 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 124 54 53 25 80 10 714020 = 3983656 := by decide +kernel
private theorem hTR_o1_2 : triRankChunk 124 54 53 25 10 0 3983656 = 4009451 := by decide +kernel
private theorem hTR_o1 : triRankFastB 124 169 54 53 25 = 4009451 := by
  apply triRankFastB_of_chunk
  rw [show 169 + 1 = 80 + 90 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  rw [show 90 = 80 + 10 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_1]
  exact hTR_o1_2
private theorem hPK_o1_0 : pluckerChunk 169 54 53 25 223 1 27 cML_o1 rIL_o1 779 40 237 0 0 = (895251, 4491387) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 169 54 53 25 223 1 27 cML_o1 rIL_o1 779 40 197 895251 4491387 = (4660671, 49751097) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 169 54 53 25 223 1 27 cML_o1 rIL_o1 779 40 157 4660671 49751097 = (7842730, 175564097) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 169 54 53 25 223 1 27 cML_o1 rIL_o1 779 40 117 7842730 175564097 = (9787950, 327599517) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 169 54 53 25 223 1 27 cML_o1 rIL_o1 779 40 77 9787950 327599517 = (10516346, 411181712) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 169 54 53 25 223 1 27 cML_o1 rIL_o1 779 40 37 10516346 411181712 = (10555031, 416830472) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 169 54 53 25 223 1 27 cML_o1 rIL_o1 779 37 0 10555031 416830472 = (10555031, 416830472) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 169 54 53 25 223 1 = (10555031, 416830472) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 54 + 223 = 40 + 237 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 237 = 40 + 197 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 197 = 40 + 157 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 157 = 40 + 117 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 117 = 40 + 77 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 77 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win14.lo win14.hi 1 (win14.ones 1) = true := by
  change rowCheck 2701 2830 1 ⟨124, 169, 54, 53, 25, 1, 67835⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win14.o2: S=136, D=185, w=59, t=59, u=28, g=2, A=35068
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 550, 577, 603, 628, 652, 675, 697, 718, 738, 757, 775, 792, 808, 823, 837, 850, 862, 873, 883, 892, 900, 907, 913, 918, 922, 925, 927]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891, 921]
private theorem hMF_o2 : cFastB 59 59 28 244 59 59 = 928 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 928 = 30 := by decide +kernel
private theorem hML_o2 : buildCMid 59 59 28 244 (nmin (185 + 1) 59) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 928 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 185 59 59 28 = (145232, 15504096, 5538130) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 136 59 59 28 80 106 0 = 778548 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 136 59 59 28 80 26 778548 = 5359108 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 136 59 59 28 26 0 5359108 = 5743219 := by decide +kernel
private theorem hTR_o2 : triRankFastB 136 185 59 59 28 = 5743219 := by
  apply triRankFastB_of_chunk
  rw [show 185 + 1 = 80 + 106 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 106 = 80 + 26 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 185 59 59 28 244 2 30 cML_o2 rIL_o2 928 40 263 0 0 = (984501, 5919723) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 185 59 59 28 244 2 30 cML_o2 rIL_o2 928 40 223 984501 5919723 = (5661041, 62235582) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 185 59 59 28 244 2 30 cML_o2 rIL_o2 928 40 183 5661041 62235582 = (10058247, 224754266) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 185 59 59 28 244 2 30 cML_o2 rIL_o2 928 40 143 10058247 224754266 = (12997327, 446286786) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 185 59 59 28 244 2 30 cML_o2 rIL_o2 928 40 103 12997327 446286786 = (14455007, 611647019) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 185 59 59 28 244 2 30 cML_o2 rIL_o2 928 40 63 14455007 611647019 = (14713547, 649606357) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 185 59 59 28 244 2 30 cML_o2 rIL_o2 928 40 23 14713547 649606357 = (14713547, 649606357) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 185 59 59 28 244 2 30 cML_o2 rIL_o2 928 23 0 14713547 649606357 = (14713547, 649606357) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 185 59 59 28 244 2 = (14713547, 649606357) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 59 + 244 = 40 + 263 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 263 = 40 + 223 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 223 = 40 + 183 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 183 = 40 + 143 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 143 = 40 + 103 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 103 = 40 + 63 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 63 = 40 + 23 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  exact hPK_o2_7
private theorem row_o2_ok : rowCheck win14.lo win14.hi 1 (win14.ones 2) = true := by
  change rowCheck 2701 2830 1 ⟨136, 185, 59, 59, 28, 2, 35068⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win14.o3: S=152, D=207, w=65, t=64, u=31, g=3, A=8582
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 624, 655, 685, 714, 742, 769, 795, 820, 844, 867, 889, 910, 930, 949, 967, 984, 1000, 1015, 1029, 1042, 1054, 1065, 1075, 1084, 1092, 1099, 1105, 1110, 1114, 1117]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104]
private theorem hMF_o3 : cFastB 65 64 31 272 64 65 = 1119 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 1119 = 33 := by decide +kernel
private theorem hML_o3 : buildCMid 65 64 31 272 (nmin (207 + 1) 64) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 1119 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 207 65 64 31 = (196417, 23413752, 8258337) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 152 65 64 31 80 128 0 = 812497 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 152 65 64 31 80 48 812497 = 6536272 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 152 65 64 31 48 0 6536272 = 8686692 := by decide +kernel
private theorem hTR_o3 : triRankFastB 152 207 65 64 31 = 8686692 := by
  apply triRankFastB_of_chunk
  rw [show 207 + 1 = 80 + 128 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 128 = 80 + 48 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 207 65 64 31 272 3 33 cML_o3 rIL_o3 1119 40 297 0 0 = (1109451, 7775493) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 207 65 64 31 272 3 33 cML_o3 rIL_o3 1119 40 257 1109451 7775493 = (6990534, 78903243) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 207 65 64 31 272 3 33 cML_o3 rIL_o3 1119 40 217 6990534 78903243 = (13303021, 291933959) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 207 65 64 31 272 3 33 cML_o3 rIL_o3 1119 40 177 13303021 291933959 = (17895281, 619875319) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 207 65 64 31 272 3 33 cML_o3 rIL_o3 1119 40 137 17895281 619875319 = (20697141, 929314279) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 207 65 64 31 272 3 33 cML_o3 rIL_o3 1119 40 97 20697141 929314279 = (21767201, 1086912769) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 207 65 64 31 272 3 33 cML_o3 rIL_o3 1119 40 57 21767201 1086912769 = (21841815, 1100310644) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 207 65 64 31 272 3 33 cML_o3 rIL_o3 1119 40 17 21841815 1100310644 = (21841815, 1100310644) := by decide +kernel
private theorem hPK_o3_8 : pluckerChunk 207 65 64 31 272 3 33 cML_o3 rIL_o3 1119 17 0 21841815 1100310644 = (21841815, 1100310644) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 207 65 64 31 272 3 = (21841815, 1100310644) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 65 + 272 = 40 + 297 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 297 = 40 + 257 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 257 = 40 + 217 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 217 = 40 + 177 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 177 = 40 + 137 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 137 = 40 + 97 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 97 = 40 + 57 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  rw [show 57 = 40 + 17 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_7]
  exact hPK_o3_8
private theorem row_o3_ok : rowCheck win14.lo win14.hi 1 (win14.ones 3) = true := by
  change rowCheck 2701 2830 1 ⟨152, 207, 65, 64, 31, 3, 8582⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win14.o4: S=165, D=224, w=72, t=71, u=34, g=4, A=4731
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 735, 770, 804, 837, 869, 900, 930, 959, 987, 1014, 1040, 1065, 1089, 1112, 1134, 1155, 1175, 1194, 1212, 1229, 1245, 1260, 1274, 1287, 1299, 1310, 1320, 1329, 1337, 1344, 1350, 1355, 1359, 1362]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266, 1302, 1339]
private theorem hMF_o4 : cFastB 72 71 34 296 71 72 = 1364 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1364 = 36 := by decide +kernel
private theorem hML_o4 : buildCMid 72 71 34 296 (nmin (224 + 1) 71) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1364 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 224 72 71 34 = (257832, 33359341, 12000599) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 165 72 71 34 80 145 0 = 950111 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 165 72 71 34 80 65 950111 = 7656474 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 165 72 71 34 65 0 7656474 = 12373088 := by decide +kernel
private theorem hTR_o4 : triRankFastB 165 224 72 71 34 = 12373088 := by
  apply triRankFastB_of_chunk
  rw [show 224 + 1 = 80 + 145 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 145 = 80 + 65 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 224 72 71 34 296 4 36 cML_o4 rIL_o4 1364 40 328 0 0 = (1204651, 9643968) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 224 72 71 34 296 4 36 cML_o4 rIL_o4 1364 40 288 1204651 9643968 = (8116372, 94893244) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 224 72 71 34 296 4 36 cML_o4 rIL_o4 1364 40 248 8116372 94893244 = (16763136, 355109823) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 224 72 71 34 296 4 36 cML_o4 rIL_o4 1364 40 208 16763136 355109823 = (23403108, 793618157) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 224 72 71 34 296 4 36 cML_o4 rIL_o4 1364 40 168 23403108 793618157 = (27861708, 1263466317) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 224 72 71 34 296 4 36 cML_o4 rIL_o4 1364 40 128 27861708 1263466317 = (30145528, 1591442084) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 224 72 71 34 296 4 36 cML_o4 rIL_o4 1364 40 88 30145528 1591442084 = (30646698, 1680915719) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 224 72 71 34 296 4 36 cML_o4 rIL_o4 1364 40 48 30646698 1680915719 = (30647802, 1681153299) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 224 72 71 34 296 4 36 cML_o4 rIL_o4 1364 40 8 30647802 1681153299 = (30647802, 1681153299) := by decide +kernel
private theorem hPK_o4_9 : pluckerChunk 224 72 71 34 296 4 36 cML_o4 rIL_o4 1364 8 0 30647802 1681153299 = (30647802, 1681153299) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 224 72 71 34 296 4 = (30647802, 1681153299) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 72 + 296 = 40 + 328 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 328 = 40 + 288 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 288 = 40 + 248 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 248 = 40 + 208 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 208 = 40 + 168 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 168 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_8]
  exact hPK_o4_9
private theorem row_o4_ok : rowCheck win14.lo win14.hi 1 (win14.ones 4) = true := by
  change rowCheck 2701 2830 1 ⟨165, 224, 72, 71, 34, 4, 4731⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win14.o5: S=177, D=241, w=77, t=76, u=36, g=5, A=4764
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 740, 777, 814, 851, 888, 924, 959, 993, 1026, 1058, 1089, 1119, 1148, 1176, 1203, 1229, 1254, 1278, 1301, 1323, 1344, 1364, 1383, 1401, 1418, 1434, 1449, 1463, 1476, 1488, 1499, 1509, 1518, 1526, 1533, 1539, 1544, 1548, 1551]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437, 1476, 1515]
private theorem hMF_o5 : cFastB 77 76 36 318 76 77 = 1553 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1553 = 39 := by decide +kernel
private theorem hML_o5 : buildCMid 77 76 36 318 (nmin (241 + 1) 76) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1553 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 241 77 76 36 = (316074, 43965433, 15732608) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 177 77 76 36 80 162 0 = 973522 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 177 77 76 36 80 82 973522 = 8088763 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 177 77 76 36 80 2 8088763 = 16216283 := by decide +kernel
private theorem hTR_o5_3 : triRankChunk 177 77 76 36 2 0 16216283 = 16216988 := by decide +kernel
private theorem hTR_o5 : triRankFastB 177 241 77 76 36 = 16216988 := by
  apply triRankFastB_of_chunk
  rw [show 241 + 1 = 80 + 162 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 162 = 80 + 82 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  rw [show 82 = 80 + 2 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_2]
  exact hTR_o5_3
private theorem hPK_o5_0 : pluckerChunk 241 77 76 36 318 5 39 cML_o5 rIL_o5 1553 40 355 0 0 = (1299851, 11702843) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 241 77 76 36 318 5 39 cML_o5 rIL_o5 1553 40 315 1299851 11702843 = (8998623, 112169173) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 241 77 76 36 318 5 39 cML_o5 rIL_o5 1553 40 275 8998623 112169173 = (19865611, 420000282) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 241 77 76 36 318 5 39 cML_o5 rIL_o5 1553 40 235 19865611 420000282 = (28531256, 965366408) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 241 77 76 36 318 5 39 cML_o5 rIL_o5 1553 40 195 28531256 965366408 = (34717396, 1598625388) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 241 77 76 36 318 5 39 cML_o5 rIL_o5 1553 40 155 34717396 1598625388 = (38418752, 2121667792) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 241 77 76 36 318 5 39 cML_o5 rIL_o5 1553 40 115 38418752 2121667792 = (39778142, 2363984568) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 241 77 76 36 318 5 39 cML_o5 rIL_o5 1553 40 75 39778142 2363984568 = (39873456, 2384155728) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 241 77 76 36 318 5 39 cML_o5 rIL_o5 1553 40 35 39873456 2384155728 = (39873456, 2384155728) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 241 77 76 36 318 5 39 cML_o5 rIL_o5 1553 35 0 39873456 2384155728 = (39873456, 2384155728) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 241 77 76 36 318 5 = (39873456, 2384155728) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 77 + 318 = 40 + 355 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 355 = 40 + 315 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 315 = 40 + 275 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 275 = 40 + 235 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 235 = 40 + 195 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 195 = 40 + 155 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 155 = 40 + 115 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 115 = 40 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 75 = 40 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  exact hPK_o5_9
private theorem row_o5_ok : rowCheck win14.lo win14.hi 1 (win14.ones 5) = true := by
  change rowCheck 2701 2830 1 ⟨177, 241, 77, 76, 36, 5, 4764⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win14.o6: S=188, D=255, w=82, t=82, u=38, g=6, A=5113
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 819, 858, 897, 936, 975, 1014, 1052, 1089, 1125, 1160, 1194, 1227, 1259, 1290, 1320, 1349, 1377, 1404, 1430, 1455, 1479, 1502, 1524, 1545, 1565, 1584, 1602, 1619, 1635, 1650, 1664, 1677, 1689, 1700, 1710, 1719, 1727, 1734, 1740, 1745, 1749, 1752, 1754]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659, 1701, 1743]
private theorem hMF_o6 : cFastB 82 82 38 337 82 82 = 1755 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1755 = 41 := by decide +kernel
private theorem hML_o6 : buildCMid 82 82 38 337 (nmin (255 + 1) 82) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1755 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 255 82 82 38 = (377325, 55584945, 19996990) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 188 82 82 38 80 176 0 = 1074079 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 188 82 82 38 80 96 1074079 = 8795445 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 188 82 82 38 80 16 8795445 = 20493372 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 188 82 82 38 16 0 20493372 = 20637600 := by decide +kernel
private theorem hTR_o6 : triRankFastB 188 255 82 82 38 = 20637600 := by
  apply triRankFastB_of_chunk
  rw [show 255 + 1 = 80 + 176 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 176 = 80 + 96 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 96 = 80 + 16 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  exact hTR_o6_3
private theorem hPK_o6_0 : pluckerChunk 255 82 82 38 337 6 41 cML_o6 rIL_o6 1755 40 379 0 0 = (1377201, 13774101) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 255 82 82 38 337 6 41 cML_o6 rIL_o6 1755 40 339 1377201 13774101 = (9611841, 129008281) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 255 82 82 38 337 6 41 cML_o6 rIL_o6 1755 40 299 9611841 129008281 = (22799181, 481987705) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 255 82 82 38 337 6 41 cML_o6 rIL_o6 1755 40 259 22799181 481987705 = (33628383, 1129653092) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 255 82 82 38 337 6 41 cML_o6 rIL_o6 1755 40 219 33628383 1129653092 = (41666923, 1926562612) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 255 82 82 38 337 6 41 cML_o6 rIL_o6 1755 40 179 41666923 1926562612 = (46897463, 2650515332) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 255 82 82 38 337 6 41 cML_o6 rIL_o6 1755 40 139 46897463 2650515332 = (49362773, 3085306309) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 255 82 82 38 337 6 41 cML_o6 rIL_o6 1755 40 99 49362773 3085306309 = (49802053, 3178108901) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 255 82 82 38 337 6 41 cML_o6 rIL_o6 1755 40 59 49802053 3178108901 = (49802065, 3178111940) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 255 82 82 38 337 6 41 cML_o6 rIL_o6 1755 40 19 49802065 3178111940 = (49802065, 3178111940) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 255 82 82 38 337 6 41 cML_o6 rIL_o6 1755 19 0 49802065 3178111940 = (49802065, 3178111940) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 255 82 82 38 337 6 = (49802065, 3178111940) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 82 + 337 = 40 + 379 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 379 = 40 + 339 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 339 = 40 + 299 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 299 = 40 + 259 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 259 = 40 + 219 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 219 = 40 + 179 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 179 = 40 + 139 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 139 = 40 + 99 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 99 = 40 + 59 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 59 = 40 + 19 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  exact hPK_o6_10
private theorem row_o6_ok : rowCheck win14.lo win14.hi 1 (win14.ones 6) = true := by
  change rowCheck 2701 2830 1 ⟨188, 255, 82, 82, 38, 6, 5113⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win14.o7: S=191, D=260, w=83, t=82, u=39, g=7, A=138549
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 860, 900, 940, 980, 1020, 1059, 1097, 1134, 1170, 1205, 1239, 1272, 1304, 1335, 1365, 1394, 1422, 1449, 1475, 1500, 1524, 1547, 1569, 1590, 1610, 1629, 1647, 1664, 1680, 1695, 1709, 1722, 1734, 1745, 1755, 1764, 1772, 1779, 1785, 1790, 1794, 1797]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765]
private theorem hMF_o7 : cFastB 83 82 39 343 82 83 = 1799 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1799 = 42 := by decide +kernel
private theorem hML_o7 : buildCMid 83 82 39 343 (nmin (260 + 1) 82) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1799 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 260 83 82 39 = (394922, 59259073, 21203006) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 191 83 82 39 80 181 0 = 1038737 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 191 83 82 39 80 101 1038737 = 8717790 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 191 83 82 39 80 21 8717790 = 21554803 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 191 83 82 39 21 0 21554803 = 21866499 := by decide +kernel
private theorem hTR_o7 : triRankFastB 191 260 83 82 39 = 21866499 := by
  apply triRankFastB_of_chunk
  rw [show 260 + 1 = 80 + 181 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 181 = 80 + 101 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 101 = 80 + 21 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 260 83 82 39 343 7 42 cML_o7 rIL_o7 1799 40 386 0 0 = (1401001, 15412458) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 260 83 82 39 343 7 42 cML_o7 rIL_o7 1799 40 346 1401001 15412458 = (9792891, 141200688) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 260 83 82 39 343 7 42 cML_o7 rIL_o7 1799 40 306 9792891 141200688 = (23555784, 521159161) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 260 83 82 39 343 7 42 cML_o7 rIL_o7 1799 40 266 23555784 521159161 = (34907832, 1212275510) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 260 83 82 39 343 7 42 cML_o7 rIL_o7 1799 40 226 34907832 1212275510 = (43397812, 2063501850) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 260 83 82 39 343 7 42 cML_o7 rIL_o7 1799 40 186 43397812 2063501850 = (49009392, 2846915390) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 260 83 82 39 343 7 42 cML_o7 rIL_o7 1799 40 146 49009392 2846915390 = (51769802, 3337655225) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 260 83 82 39 343 7 42 cML_o7 rIL_o7 1799 40 106 51769802 3337655225 = (52334942, 3458151653) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 260 83 82 39 343 7 42 cML_o7 rIL_o7 1799 40 66 52334942 3458151653 = (52335708, 3458344679) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 260 83 82 39 343 7 42 cML_o7 rIL_o7 1799 40 26 52335708 3458344679 = (52335708, 3458344679) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 260 83 82 39 343 7 42 cML_o7 rIL_o7 1799 26 0 52335708 3458344679 = (52335708, 3458344679) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 260 83 82 39 343 7 = (52335708, 3458344679) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 83 + 343 = 40 + 386 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 386 = 40 + 346 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 346 = 40 + 306 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 306 = 40 + 266 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 266 = 40 + 226 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 226 = 40 + 186 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 186 = 40 + 146 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 146 = 40 + 106 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 106 = 40 + 66 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 66 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  exact hPK_o7_10
private theorem row_o7_ok : rowCheck win14.lo win14.hi 1 (win14.ones 7) = true := by
  change rowCheck 2701 2830 1 ⟨191, 260, 83, 82, 39, 7, 138549⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win14.o8: S=202, D=275, w=87, t=87, u=41, g=8, A=295157
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 945, 987, 1029, 1071, 1113, 1154, 1194, 1233, 1271, 1308, 1344, 1379, 1413, 1446, 1478, 1509, 1539, 1568, 1596, 1623, 1649, 1674, 1698, 1721, 1743, 1764, 1784, 1803, 1821, 1838, 1854, 1869, 1883, 1896, 1908, 1919, 1929, 1938, 1946, 1953, 1959, 1964, 1968, 1971, 1973]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962]
private theorem hMF_o8 : cFastB 87 87 41 362 87 87 = 1974 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1974 = 44 := by decide +kernel
private theorem hML_o8 : buildCMid 87 87 41 362 (nmin (275 + 1) 87) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1974 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 275 87 87 41 = (458955, 72761969, 25850608) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 202 87 87 41 80 196 0 = 1056115 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 202 87 87 41 80 116 1056115 = 9011279 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 202 87 87 41 80 36 9011279 = 25422633 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 202 87 87 41 36 0 25422633 = 26905260 := by decide +kernel
private theorem hTR_o8 : triRankFastB 202 275 87 87 41 = 26905260 := by
  apply triRankFastB_of_chunk
  rw [show 275 + 1 = 80 + 196 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 196 = 80 + 116 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 116 = 80 + 36 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 275 87 87 41 362 8 44 cML_o8 rIL_o8 1974 40 409 0 0 = (1484301, 17810805) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 275 87 87 41 362 8 44 cML_o8 rIL_o8 1974 40 369 1484301 17810805 = (10424291, 160653425) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 275 87 87 41 362 8 44 cML_o8 rIL_o8 1974 40 329 10424291 160653425 = (26441278, 591747576) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 275 87 87 41 362 8 44 cML_o8 rIL_o8 1974 40 289 26441278 591747576 = (40099660, 1394493238) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 275 87 87 41 362 8 44 cML_o8 rIL_o8 1974 40 249 40099660 1394493238 = (50632780, 2426639498) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 275 87 87 41 362 8 44 cML_o8 rIL_o8 1974 40 209 50632780 2426639498 = (58007500, 3440771358) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 275 87 87 41 362 8 44 cML_o8 rIL_o8 1974 40 169 58007500 3440771358 = (62225590, 4184567761) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 275 87 87 41 362 8 44 cML_o8 rIL_o8 1974 40 129 62225590 4184567761 = (63611710, 4480281984) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 275 87 87 41 362 8 44 cML_o8 rIL_o8 1974 40 89 63611710 4480281984 = (63680482, 4497330902) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 275 87 87 41 362 8 44 cML_o8 rIL_o8 1974 40 49 63680482 4497330902 = (63680482, 4497330902) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 275 87 87 41 362 8 44 cML_o8 rIL_o8 1974 40 9 63680482 4497330902 = (63680482, 4497330902) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 275 87 87 41 362 8 44 cML_o8 rIL_o8 1974 9 0 63680482 4497330902 = (63680482, 4497330902) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 275 87 87 41 362 8 = (63680482, 4497330902) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 87 + 362 = 40 + 409 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 409 = 40 + 369 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 369 = 40 + 329 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 329 = 40 + 289 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 289 = 40 + 249 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 249 = 40 + 209 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 209 = 40 + 169 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 169 = 40 + 129 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 129 = 40 + 89 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 89 = 40 + 49 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 49 = 40 + 9 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  exact hPK_o8_11
private theorem row_o8_ok : rowCheck win14.lo win14.hi 1 (win14.ones 8) = true := by
  change rowCheck 2701 2830 1 ⟨202, 275, 87, 87, 41, 8, 295157⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win14.o9: S=163, D=221, w=73, t=70, u=33, g=1, A=775
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 663, 697, 731, 765, 799, 833, 866, 898, 929, 959, 988, 1016, 1043, 1069, 1094, 1118, 1141, 1163, 1184, 1204, 1223, 1241, 1258, 1274, 1289, 1303, 1316, 1328, 1339, 1349, 1358, 1366, 1373, 1379, 1384]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222, 1257, 1293, 1329, 1366]
private theorem hMF_o9 : cFastB 73 70 33 294 70 73 = 1388 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1388 = 37 := by decide +kernel
private theorem hML_o9 : buildCMid 73 70 33 294 (nmin (221 + 1) 70) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1388 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 221 73 70 33 = (257685, 32996419, 12096438) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 163 73 70 33 80 142 0 = 1016048 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 163 73 70 33 80 62 1016048 = 7933961 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 163 73 70 33 62 0 7933961 = 12188043 := by decide +kernel
private theorem hTR_o9 : triRankFastB 163 221 73 70 33 = 12188043 := by
  apply triRankFastB_of_chunk
  rw [show 221 + 1 = 80 + 142 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 142 = 80 + 62 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 221 73 70 33 294 1 37 cML_o9 rIL_o9 1388 40 327 0 0 = (1204651, 6030015) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 221 73 70 33 294 1 37 cML_o9 rIL_o9 1388 40 287 1204651 6030015 = (8144073, 70034483) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 221 73 70 33 294 1 37 cML_o9 rIL_o9 1388 40 247 8144073 70034483 = (17089894, 286996138) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 221 73 70 33 294 1 37 cML_o9 rIL_o9 1388 40 207 17089894 286996138 = (24126084, 692422798) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 221 73 70 33 294 1 37 cML_o9 rIL_o9 1388 40 167 24126084 692422798 = (28947324, 1159398658) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 221 73 70 33 294 1 37 cML_o9 rIL_o9 1388 40 127 28947324 1159398658 = (31552919, 1511763847) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 221 73 70 33 294 1 37 cML_o9 rIL_o9 1388 40 87 31552919 1511763847 = (32249769, 1630758248) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 221 73 70 33 294 1 37 cML_o9 rIL_o9 1388 40 47 32249769 1630758248 = (32259066, 1632665428) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 221 73 70 33 294 1 37 cML_o9 rIL_o9 1388 40 7 32259066 1632665428 = (32259066, 1632665428) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 221 73 70 33 294 1 37 cML_o9 rIL_o9 1388 7 0 32259066 1632665428 = (32259066, 1632665428) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 221 73 70 33 294 1 = (32259066, 1632665428) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 73 + 294 = 40 + 327 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 327 = 40 + 287 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 287 = 40 + 247 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 247 = 40 + 207 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 207 = 40 + 167 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 167 = 40 + 127 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 127 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_8]
  exact hPK_o9_9
private theorem row_o9_ok : rowCheck win14.lo win14.hi 1 (win14.ones 9) = true := by
  change rowCheck 2701 2830 1 ⟨163, 221, 73, 70, 33, 1, 775⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win14.h0: S=42, D=57, w=17, t=17, u=8, g=1, A=72
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 62, 69, 75, 80, 84, 87, 89]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87]
private theorem hMF_h0 : cFastB 17 17 8 74 17 17 = 90 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 90 = 9 := by decide +kernel
private theorem hML_h0 : buildCMid 17 17 8 74 (nmin (57 + 1) 17) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 90 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 57 17 17 8 = (4455, 145230, 48405) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 42 17 17 8 58 0 0 = 56024 := by decide +kernel
private theorem hTR_h0 : triRankFastB 42 57 17 17 8 = 56024 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 57 17 17 8 74 1 9 cML_h0 rIL_h0 90 40 51 0 0 = (102666, 954668) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 57 17 17 8 74 1 9 cML_h0 rIL_h0 90 40 11 102666 954668 = (134414, 1981388) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 57 17 17 8 74 1 9 cML_h0 rIL_h0 90 11 0 134414 1981388 = (134414, 1981388) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 57 17 17 8 74 1 = (134414, 1981388) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 17 + 74 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  exact hPK_h0_2
private theorem row_h0_ok : rowCheck win14.lo win14.hi 2 (win14.h0) = true := by
  change rowCheck 2701 2830 2 ⟨42, 57, 17, 17, 8, 1, 72⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win14.h1: S=126, D=171, w=55, t=55, u=26, g=16, A=169
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 485, 510, 534, 557, 579, 600, 620, 639, 657, 674, 690, 705, 719, 732, 744, 755, 765, 774, 782, 789, 795, 800, 804, 807, 809]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553, 584, 616, 648, 681, 714, 748, 782]
private theorem hMF_h1 : cFastB 55 55 26 226 55 55 = 810 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 810 = 28 := by decide +kernel
private theorem hML_h1 : buildCMid 55 55 26 226 (nmin (171 + 1) 55) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 16 810 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 171 55 55 26 = (117045, 11561805, 4157118) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 126 55 55 26 80 92 0 = 751904 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 126 55 55 26 80 12 751904 = 4254822 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 126 55 55 26 12 0 4254822 = 4297683 := by decide +kernel
private theorem hTR_h1 : triRankFastB 126 171 55 55 26 = 4297683 := by
  apply triRankFastB_of_chunk
  rw [show 171 + 1 = 80 + 92 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  rw [show 92 = 80 + 12 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_1]
  exact hTR_h1_2
private theorem hPK_h1_0 : pluckerChunk 171 55 55 26 226 16 28 cML_h1 rIL_h1 810 40 241 0 0 = (817901, 16375245) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 171 55 55 26 226 16 28 cML_h1 rIL_h1 810 40 201 817901 16375245 = (4196885, 117709251) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 171 55 55 26 226 16 28 cML_h1 rIL_h1 810 40 161 4196885 117709251 = (6728325, 282315311) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 171 55 55 26 226 16 28 cML_h1 rIL_h1 810 40 121 6728325 282315311 = (7963804, 410328654) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 171 55 55 26 226 16 28 cML_h1 rIL_h1 810 40 81 7963804 410328654 = (8128817, 432943746) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 171 55 55 26 226 16 28 cML_h1 rIL_h1 810 40 41 8128817 432943746 = (8128817, 432943746) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 171 55 55 26 226 16 28 cML_h1 rIL_h1 810 40 1 8128817 432943746 = (8128817, 432943746) := by decide +kernel
private theorem hPK_h1_7 : pluckerChunk 171 55 55 26 226 16 28 cML_h1 rIL_h1 810 1 0 8128817 432943746 = (8128817, 432943746) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 171 55 55 26 226 16 = (8128817, 432943746) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 55 + 226 = 40 + 241 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 241 = 40 + 201 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 201 = 40 + 161 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 161 = 40 + 121 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 121 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_6]
  exact hPK_h1_7
private theorem row_h1_ok : rowCheck win14.lo win14.hi 2 (win14.h1) = true := by
  change rowCheck 2701 2830 2 ⟨126, 171, 55, 55, 26, 16, 169⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win14_ok : windowCheck win14 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
