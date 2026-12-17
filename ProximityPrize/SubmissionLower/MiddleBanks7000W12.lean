import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win12.o0: S=111, D=151, w=48, t=48, u=22, g=0, A=65189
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
private theorem row_o0_ok : rowCheck win12.lo win12.hi 1 (win12.ones 0) = true := by
  change rowCheck 2451 2550 1 ⟨111, 151, 48, 48, 22, 0, 65189⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win12.o1: S=123, D=167, w=53, t=53, u=24, g=1, A=171261
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 474, 497, 519, 540, 560, 579, 597, 614, 630, 645, 659, 672, 684, 695, 705, 714, 722, 729, 735, 740, 744, 747, 749]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726]
private theorem hMF_o1 : cFastB 53 53 24 220 53 53 = 750 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 750 = 27 := by decide +kernel
private theorem hML_o1 : buildCMid 53 53 24 220 (nmin (167 + 1) 53) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 750 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 167 53 53 24 = (106125, 10220000, 3622725) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 123 53 53 24 80 88 0 = 706242 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 123 53 53 24 80 8 706242 = 3797461 := by decide +kernel
private theorem hTR_o1_2 : triRankChunk 123 53 53 24 8 0 3797461 = 3811591 := by decide +kernel
private theorem hTR_o1 : triRankFastB 123 167 53 53 24 = 3811591 := by
  apply triRankFastB_of_chunk
  rw [show 167 + 1 = 80 + 88 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  rw [show 88 = 80 + 8 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_1]
  exact hTR_o1_2
private theorem hPK_o1_0 : pluckerChunk 167 53 53 24 220 1 27 cML_o1 rIL_o1 750 40 233 0 0 = (883351, 4432209) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 167 53 53 24 220 1 27 cML_o1 rIL_o1 750 40 193 883351 4432209 = (4493065, 48909620) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 167 53 53 24 220 1 27 cML_o1 rIL_o1 750 40 153 4493065 48909620 = (7477831, 170044824) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 167 53 53 24 220 1 27 cML_o1 rIL_o1 750 40 113 7477831 170044824 = (9269791, 312025124) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 167 53 53 24 220 1 27 cML_o1 rIL_o1 750 40 73 9269791 312025124 = (9898896, 384685764) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 167 53 53 24 220 1 27 cML_o1 rIL_o1 750 40 33 9898896 384685764 = (9922884, 388206793) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 167 53 53 24 220 1 27 cML_o1 rIL_o1 750 33 0 9922884 388206793 = (9922884, 388206793) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 167 53 53 24 220 1 = (9922884, 388206793) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 53 + 220 = 40 + 233 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 233 = 40 + 193 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 193 = 40 + 153 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 153 = 40 + 113 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 113 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win12.lo win12.hi 1 (win12.ones 1) = true := by
  change rowCheck 2451 2550 1 ⟨123, 167, 53, 53, 24, 1, 171261⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win12.o2: S=138, D=188, w=59, t=56, u=28, g=2, A=65189
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 550, 577, 603, 628, 652, 675, 697, 718, 738, 757, 775, 792, 808, 823, 837, 850, 862, 873, 883, 892, 900, 907, 913, 918]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891, 921]
private theorem hMF_o2 : cFastB 59 56 28 247 56 59 = 922 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 922 = 30 := by decide +kernel
private theorem hML_o2 : buildCMid 59 56 28 247 (nmin (188 + 1) 56) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 922 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 188 59 56 28 = (147228, 15927913, 5601089) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 138 59 56 28 80 109 0 = 741410 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 138 59 56 28 80 29 741410 = 5393104 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 138 59 56 28 29 0 5393104 = 5919019 := by decide +kernel
private theorem hTR_o2 : triRankFastB 138 188 59 56 28 = 5919019 := by
  apply triRankFastB_of_chunk
  rw [show 188 + 1 = 80 + 109 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 109 = 80 + 29 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 188 59 56 28 247 2 30 cML_o2 rIL_o2 922 40 266 0 0 = (1002351, 6026340) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 188 59 56 28 247 2 30 cML_o2 rIL_o2 922 40 226 1002351 6026340 = (5757762, 63479661) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 188 59 56 28 247 2 30 cML_o2 rIL_o2 922 40 186 5757762 63479661 = (10235043, 230028267) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 188 59 56 28 247 2 30 cML_o2 rIL_o2 922 40 146 10235043 230028267 = (13260883, 459210547) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 188 59 56 28 247 2 30 cML_o2 rIL_o2 922 40 106 13260883 459210547 = (14813209, 636119118) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 188 59 56 28 247 2 30 cML_o2 rIL_o2 922 40 66 14813209 636119118 = (15125579, 682283236) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 188 59 56 28 247 2 30 cML_o2 rIL_o2 922 40 26 15125579 682283236 = (15125612, 682289346) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 188 59 56 28 247 2 30 cML_o2 rIL_o2 922 26 0 15125612 682289346 = (15125612, 682289346) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 188 59 56 28 247 2 = (15125612, 682289346) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 59 + 247 = 40 + 266 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 266 = 40 + 226 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 226 = 40 + 186 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 186 = 40 + 146 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 146 = 40 + 106 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 106 = 40 + 66 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 66 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  exact hPK_o2_7
private theorem row_o2_ok : rowCheck win12.lo win12.hi 1 (win12.ones 2) = true := by
  change rowCheck 2451 2550 1 ⟨138, 188, 59, 56, 28, 2, 65189⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win12.o3: S=148, D=201, w=64, t=64, u=30, g=3, A=5241
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 650, 679, 707, 734, 760, 785, 809, 832, 854, 875, 895, 914, 932, 949, 965, 980, 994, 1007, 1019, 1030, 1040, 1049, 1057, 1064, 1070, 1075, 1079, 1082, 1084]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071]
private theorem hMF_o3 : cFastB 64 64 30 265 64 64 = 1085 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 1085 = 32 := by decide +kernel
private theorem hML_o3 : buildCMid 64 64 30 265 (nmin (201 + 1) 64) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 1085 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 201 64 64 30 = (184450, 21389690, 7628480) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 148 64 64 30 80 122 0 = 838550 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 148 64 64 30 80 42 838550 = 6440452 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 148 64 64 30 42 0 6440452 = 7952880 := by decide +kernel
private theorem hTR_o3 : triRankFastB 148 201 64 64 30 = 7952880 := by
  apply triRankFastB_of_chunk
  rw [show 201 + 1 = 80 + 122 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 122 = 80 + 42 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 201 64 64 30 265 3 32 cML_o3 rIL_o3 1085 40 289 0 0 = (1073751, 7526559) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 201 64 64 30 265 3 32 cML_o3 rIL_o3 1085 40 249 1073751 7526559 = (6663031, 76059570) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 201 64 64 30 265 3 32 cML_o3 rIL_o3 1085 40 209 6663031 76059570 = (12503454, 278199258) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 201 64 64 30 265 3 32 cML_o3 rIL_o3 1085 40 169 12503454 278199258 = (16666754, 579878358) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 201 64 64 30 265 3 32 cML_o3 rIL_o3 1085 40 129 16666754 579878358 = (19094055, 850061592) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 201 64 64 30 265 3 32 cML_o3 rIL_o3 1085 40 89 19094055 850061592 = (19888445, 967220000) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 201 64 64 30 265 3 32 cML_o3 rIL_o3 1085 40 49 19888445 967220000 = (19915799, 972142242) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 201 64 64 30 265 3 32 cML_o3 rIL_o3 1085 40 9 19915799 972142242 = (19915799, 972142242) := by decide +kernel
private theorem hPK_o3_8 : pluckerChunk 201 64 64 30 265 3 32 cML_o3 rIL_o3 1085 9 0 19915799 972142242 = (19915799, 972142242) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 201 64 64 30 265 3 = (19915799, 972142242) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 64 + 265 = 40 + 289 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 289 = 40 + 249 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 249 = 40 + 209 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 209 = 40 + 169 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 169 = 40 + 129 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 129 = 40 + 89 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 89 = 40 + 49 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  rw [show 49 = 40 + 9 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_7]
  exact hPK_o3_8
private theorem row_o3_ok : rowCheck win12.lo win12.hi 1 (win12.ones 3) = true := by
  change rowCheck 2451 2550 1 ⟨148, 201, 64, 64, 30, 3, 5241⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win12.o4: S=161, D=219, w=70, t=70, u=33, g=4, A=3423
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 663, 697, 731, 764, 796, 827, 857, 886, 914, 941, 967, 992, 1016, 1039, 1061, 1082, 1102, 1121, 1139, 1156, 1172, 1187, 1201, 1214, 1226, 1237, 1247, 1256, 1264, 1271, 1277, 1282, 1286, 1289, 1291]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266]
private theorem hMF_o4 : cFastB 70 70 33 289 70 70 = 1292 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1292 = 35 := by decide +kernel
private theorem hML_o4 : buildCMid 70 70 33 289 (nmin (219 + 1) 70) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1292 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 219 70 70 33 = (239020, 30215681, 10818987) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 161 70 70 33 80 140 0 = 905560 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 161 70 70 33 80 60 905560 = 7329803 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 161 70 70 33 60 0 7329803 = 11173587 := by decide +kernel
private theorem hTR_o4 : triRankFastB 161 219 70 70 33 = 11173587 := by
  apply triRankFastB_of_chunk
  rw [show 219 + 1 = 80 + 140 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 140 = 80 + 60 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 219 70 70 33 289 4 35 cML_o4 rIL_o4 1292 40 319 0 0 = (1174901, 9406773) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 219 70 70 33 289 4 35 cML_o4 rIL_o4 1292 40 279 1174901 9406773 = (7793024, 92278063) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 219 70 70 33 289 4 35 cML_o4 rIL_o4 1292 40 239 7793024 92278063 = (15693137, 341870303) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 219 70 70 33 289 4 35 cML_o4 rIL_o4 1292 40 199 15693137 341870303 = (21658674, 748873296) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 219 70 70 33 289 4 35 cML_o4 rIL_o4 1292 40 159 21658674 748873296 = (25557314, 1167992416) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 219 70 70 33 289 4 35 cML_o4 rIL_o4 1292 40 119 25557314 1167992416 = (27405853, 1436747721) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 219 70 70 33 289 4 35 cML_o4 rIL_o4 1292 40 79 27405853 1436747721 = (27710803, 1491408018) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 219 70 70 33 289 4 35 cML_o4 rIL_o4 1292 40 39 27710803 1491408018 = (27710803, 1491408018) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 219 70 70 33 289 4 35 cML_o4 rIL_o4 1292 39 0 27710803 1491408018 = (27710803, 1491408018) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 219 70 70 33 289 4 = (27710803, 1491408018) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 70 + 289 = 40 + 319 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 319 = 40 + 279 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 279 = 40 + 239 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 239 = 40 + 199 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 199 = 40 + 159 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 159 = 40 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 119 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  exact hPK_o4_8
private theorem row_o4_ok : rowCheck win12.lo win12.hi 1 (win12.ones 4) = true := by
  change rowCheck 2451 2550 1 ⟨161, 219, 70, 70, 33, 4, 3423⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win12.o5: S=172, D=234, w=75, t=74, u=35, g=5, A=3477
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 738, 774, 810, 846, 881, 915, 948, 980, 1011, 1041, 1070, 1098, 1125, 1151, 1176, 1200, 1223, 1245, 1266, 1286, 1305, 1323, 1340, 1356, 1371, 1385, 1398, 1410, 1421, 1431, 1440, 1448, 1455, 1461, 1466, 1470, 1473]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437]
private theorem hMF_o5 : cFastB 75 74 35 309 74 75 = 1475 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1475 = 38 := by decide +kernel
private theorem hML_o5 : buildCMid 75 74 35 309 (nmin (234 + 1) 74) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1475 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 234 75 74 35 = (291350, 39364800, 14120550) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 172 75 74 35 80 155 0 = 963866 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 172 75 74 35 80 75 963866 = 7919220 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 172 75 74 35 75 0 7919220 = 14536620 := by decide +kernel
private theorem hTR_o5 : triRankFastB 172 234 75 74 35 = 14536620 := by
  apply triRankFastB_of_chunk
  rw [show 234 + 1 = 80 + 155 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 155 = 80 + 75 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 234 75 74 35 309 5 38 cML_o5 rIL_o5 1475 40 344 0 0 = (1258201, 11329120) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 234 75 74 35 309 5 38 cML_o5 rIL_o5 1475 40 304 1258201 11329120 = (8632761, 108253879) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 234 75 74 35 309 5 38 cML_o5 rIL_o5 1475 40 264 8632761 108253879 = (18514277, 401686516) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 234 75 74 35 309 5 38 cML_o5 rIL_o5 1475 40 224 18514277 401686516 = (26258234, 905892471) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 234 75 74 35 309 5 38 cML_o5 rIL_o5 1475 40 184 26258234 905892471 = (31644574, 1468962371) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 234 75 74 35 309 5 38 cML_o5 rIL_o5 1475 40 144 31644574 1468962371 = (34671794, 1902525460) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 234 75 74 35 309 5 38 cML_o5 rIL_o5 1475 40 104 34671794 1902525460 = (35581714, 2065800848) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 234 75 74 35 309 5 38 cML_o5 rIL_o5 1475 40 64 35581714 2065800848 = (35606770, 2071145463) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 234 75 74 35 309 5 38 cML_o5 rIL_o5 1475 40 24 35606770 2071145463 = (35606770, 2071145463) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 234 75 74 35 309 5 38 cML_o5 rIL_o5 1475 24 0 35606770 2071145463 = (35606770, 2071145463) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 234 75 74 35 309 5 = (35606770, 2071145463) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 75 + 309 = 40 + 344 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 344 = 40 + 304 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 304 = 40 + 264 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 264 = 40 + 224 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 224 = 40 + 184 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 184 = 40 + 144 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 144 = 40 + 104 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 104 = 40 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 64 = 40 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  exact hPK_o5_9
private theorem row_o5_ok : rowCheck win12.lo win12.hi 1 (win12.ones 5) = true := by
  change rowCheck 2451 2550 1 ⟨172, 234, 75, 74, 35, 5, 3477⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win12.o6: S=182, D=247, w=79, t=79, u=37, g=6, A=3823
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 779, 817, 855, 893, 931, 968, 1004, 1039, 1073, 1106, 1138, 1169, 1199, 1228, 1256, 1283, 1309, 1334, 1358, 1381, 1403, 1424, 1444, 1463, 1481, 1498, 1514, 1529, 1543, 1556, 1568, 1579, 1589, 1598, 1606, 1613, 1619, 1624, 1628, 1631, 1633]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618]
private theorem hMF_o6 : cFastB 79 79 37 326 79 79 = 1634 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1634 = 40 := by decide +kernel
private theorem hML_o6 : buildCMid 79 79 37 326 (nmin (247 + 1) 79) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1634 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 247 79 79 37 = (340689, 48579637, 17406356) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 182 79 79 37 80 168 0 = 1022380 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 182 79 79 37 80 88 1022380 = 8410615 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 182 79 79 37 80 8 8410615 = 18024286 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 182 79 79 37 8 0 18024286 = 18045496 := by decide +kernel
private theorem hTR_o6 : triRankFastB 182 247 79 79 37 = 18045496 := by
  apply triRankFastB_of_chunk
  rw [show 247 + 1 = 80 + 168 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 168 = 80 + 88 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 88 = 80 + 8 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  exact hTR_o6_3
private theorem hPK_o6_0 : pluckerChunk 247 79 79 37 326 6 40 cML_o6 rIL_o6 1634 40 365 0 0 = (1329601, 13299389) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 247 79 79 37 326 6 40 cML_o6 rIL_o6 1634 40 325 1329601 13299389 = (9248975, 124208769) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 247 79 79 37 326 6 40 cML_o6 rIL_o6 1634 40 285 9248975 124208769 = (20996213, 459676334) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 247 79 79 37 326 6 40 cML_o6 rIL_o6 1634 40 245 20996213 459676334 = (30442128, 1054396069) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 247 79 79 37 326 6 40 cML_o6 rIL_o6 1634 40 205 30442128 1054396069 = (37280968, 1754736169) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 247 79 79 37 326 6 40 cML_o6 rIL_o6 1634 40 165 37280968 1754736169 = (41505408, 2352505069) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 247 79 79 37 326 6 40 cML_o6 rIL_o6 1634 40 125 41505408 2352505069 = (43213662, 2658068808) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 247 79 79 37 326 6 40 cML_o6 rIL_o6 1634 40 85 43213662 2658068808 = (43388597, 2695258487) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 247 79 79 37 326 6 40 cML_o6 rIL_o6 1634 40 45 43388597 2695258487 = (43388597, 2695258487) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 247 79 79 37 326 6 40 cML_o6 rIL_o6 1634 40 5 43388597 2695258487 = (43388597, 2695258487) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 247 79 79 37 326 6 40 cML_o6 rIL_o6 1634 5 0 43388597 2695258487 = (43388597, 2695258487) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 247 79 79 37 326 6 = (43388597, 2695258487) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 79 + 326 = 40 + 365 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 365 = 40 + 325 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 325 = 40 + 285 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 285 = 40 + 245 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 245 = 40 + 205 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 205 = 40 + 165 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 165 = 40 + 125 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 125 = 40 + 85 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 85 = 40 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 45 = 40 + 5 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  exact hPK_o6_10
private theorem row_o6_ok : rowCheck win12.lo win12.hi 1 (win12.ones 6) = true := by
  change rowCheck 2451 2550 1 ⟨182, 247, 79, 79, 37, 6, 3823⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win12.o7: S=182, D=247, w=80, t=79, u=38, g=7, A=131225
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 819, 858, 897, 936, 974, 1011, 1047, 1082, 1116, 1149, 1181, 1212, 1242, 1271, 1299, 1326, 1352, 1377, 1401, 1424, 1446, 1467, 1487, 1506, 1524, 1541, 1557, 1572, 1586, 1599, 1611, 1622, 1632, 1641, 1649, 1656, 1662, 1667, 1671, 1674]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638]
private theorem hMF_o7 : cFastB 80 79 38 327 79 80 = 1676 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1676 = 40 := by decide +kernel
private theorem hML_o7 : buildCMid 80 79 38 327 (nmin (247 + 1) 79) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1676 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 247 80 79 38 = (348648, 49792289, 18040986) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 182 80 79 38 80 168 0 = 1066647 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 182 80 79 38 80 88 1066647 = 8654267 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 182 80 79 38 80 8 8654267 = 18406384 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 182 80 79 38 8 0 18406384 = 18427594 := by decide +kernel
private theorem hTR_o7 : triRankFastB 182 247 80 79 38 = 18427594 := by
  apply triRankFastB_of_chunk
  rw [show 247 + 1 = 80 + 168 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 168 = 80 + 88 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 88 = 80 + 8 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 247 80 79 38 327 7 40 cML_o7 rIL_o7 1676 40 367 0 0 = (1323651, 14563701) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 247 80 79 38 327 7 40 cML_o7 rIL_o7 1676 40 327 1323651 14563701 = (9205965, 132816723) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 247 80 79 38 327 7 40 cML_o7 rIL_o7 1676 40 287 9205965 132816723 = (21168247, 484275231) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 247 80 79 38 327 7 40 cML_o7 rIL_o7 1676 40 247 21168247 484275231 = (30756270, 1097924091) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 247 80 79 38 327 7 40 cML_o7 rIL_o7 1676 40 207 30756270 1097924091 = (37669350, 1813185491) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 247 80 79 38 327 7 40 cML_o7 rIL_o7 1676 40 167 37669350 1813185491 = (41900830, 2416392491) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 247 80 79 38 327 7 40 cML_o7 rIL_o7 1676 40 127 41900830 2416392491 = (43564334, 2715647129) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 247 80 79 38 327 7 40 cML_o7 rIL_o7 1676 40 87 43564334 2715647129 = (43718565, 2748603323) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 247 80 79 38 327 7 40 cML_o7 rIL_o7 1676 40 47 43718565 2748603323 = (43718565, 2748603323) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 247 80 79 38 327 7 40 cML_o7 rIL_o7 1676 40 7 43718565 2748603323 = (43718565, 2748603323) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 247 80 79 38 327 7 40 cML_o7 rIL_o7 1676 7 0 43718565 2748603323 = (43718565, 2748603323) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 247 80 79 38 327 7 = (43718565, 2748603323) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 80 + 327 = 40 + 367 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 367 = 40 + 327 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 327 = 40 + 287 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 287 = 40 + 247 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 247 = 40 + 207 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 207 = 40 + 167 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 167 = 40 + 127 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 127 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  exact hPK_o7_10
private theorem row_o7_ok : rowCheck win12.lo win12.hi 1 (win12.ones 7) = true := by
  change rowCheck 2451 2550 1 ⟨182, 247, 80, 79, 38, 7, 131225⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win12.o8: S=191, D=259, w=84, t=84, u=39, g=8, A=161890
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 860, 900, 940, 980, 1020, 1060, 1099, 1137, 1174, 1210, 1245, 1279, 1312, 1344, 1375, 1405, 1434, 1462, 1489, 1515, 1540, 1564, 1587, 1609, 1630, 1650, 1669, 1687, 1704, 1720, 1735, 1749, 1762, 1774, 1785, 1795, 1804, 1812, 1819, 1825, 1830, 1834, 1837, 1839]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828]
private theorem hMF_o8 : cFastB 84 84 39 343 84 84 = 1840 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1840 = 42 := by decide +kernel
private theorem hML_o8 : buildCMid 84 84 39 343 (nmin (259 + 1) 84) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1840 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 259 84 84 39 = (401120, 60083820, 21775520) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 191 84 84 39 80 180 0 = 1124497 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 191 84 84 39 80 100 1124497 = 9117085 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 191 84 84 39 80 20 9117085 = 21989390 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 191 84 84 39 20 0 21989390 = 22261585 := by decide +kernel
private theorem hTR_o8 : triRankFastB 191 259 84 84 39 = 22261585 := by
  apply triRankFastB_of_chunk
  rw [show 259 + 1 = 80 + 180 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 180 = 80 + 100 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 100 = 80 + 20 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 259 84 84 39 343 8 42 cML_o8 rIL_o8 1840 40 387 0 0 = (1389101, 16670981) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 259 84 84 39 343 8 42 cML_o8 rIL_o8 1840 40 347 1389101 16670981 = (9702691, 149613601) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 259 84 84 39 343 8 42 cML_o8 rIL_o8 1840 40 307 9702691 149613601 = (23579106, 544645573) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 259 84 84 39 343 8 42 cML_o8 rIL_o8 1840 40 267 23579106 544645573 = (35006293, 1251687979) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 259 84 84 39 343 8 42 cML_o8 rIL_o8 1840 40 227 35006293 1251687979 = (43505413, 2112387339) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 259 84 84 39 343 8 42 cML_o8 rIL_o8 1840 40 187 43505413 2112387339 = (49060533, 2893464299) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 259 84 84 39 343 8 42 cML_o8 rIL_o8 1840 40 147 49060533 2893464299 = (51708543, 3366732916) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 259 84 84 39 343 8 42 cML_o8 rIL_o8 1840 40 107 51708543 3366732916 = (52197623, 3471399548) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 259 84 84 39 343 8 42 cML_o8 rIL_o8 1840 40 67 52197623 3471399548 = (52197703, 3471419953) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 259 84 84 39 343 8 42 cML_o8 rIL_o8 1840 40 27 52197703 3471419953 = (52197703, 3471419953) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 259 84 84 39 343 8 42 cML_o8 rIL_o8 1840 27 0 52197703 3471419953 = (52197703, 3471419953) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 259 84 84 39 343 8 = (52197703, 3471419953) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 84 + 343 = 40 + 387 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 387 = 40 + 347 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 347 = 40 + 307 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 307 = 40 + 267 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 267 = 40 + 227 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 227 = 40 + 187 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 187 = 40 + 147 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 147 = 40 + 107 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 107 = 40 + 67 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 67 = 40 + 27 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  exact hPK_o8_10
private theorem row_o8_ok : rowCheck win12.lo win12.hi 1 (win12.ones 8) = true := by
  change rowCheck 2451 2550 1 ⟨191, 259, 84, 84, 39, 8, 161890⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win12.o9: S=160, D=218, w=68, t=67, u=29, g=1, A=795
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 675, 705, 735, 765, 794, 822, 849, 875, 900, 924, 947, 969, 990, 1010, 1029, 1047, 1064, 1080, 1095, 1109, 1122, 1134, 1145, 1155, 1164, 1172, 1179, 1185, 1190, 1194, 1197]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187]
private theorem hMF_o9 : cFastB 68 67 29 286 67 68 = 1199 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1199 = 34 := by decide +kernel
private theorem hML_o9 : buildCMid 68 67 29 286 (nmin (218 + 1) 67) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1199 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 218 68 67 29 = (221849, 27825507, 9675357) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 160 68 67 29 80 139 0 = 812161 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 160 68 67 29 80 59 812161 = 6771134 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 160 68 67 29 59 0 6771134 = 10332369 := by decide +kernel
private theorem hTR_o9 : triRankFastB 160 218 68 67 29 = 10332369 := by
  apply triRankFastB_of_chunk
  rw [show 218 + 1 = 80 + 139 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 139 = 80 + 59 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 218 68 67 29 286 1 34 cML_o9 rIL_o9 1199 40 314 0 0 = (1186801, 5941248) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 218 68 67 29 286 1 34 cML_o9 rIL_o9 1199 40 274 1186801 5941248 = (7698274, 68789444) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 218 68 67 29 286 1 34 cML_o9 rIL_o9 1199 40 234 7698274 68789444 = (15220219, 277448843) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 218 68 67 29 286 1 34 cML_o9 rIL_o9 1199 40 194 15220219 277448843 = (20991125, 643147592) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 218 68 67 29 286 1 34 cML_o9 rIL_o9 1199 40 154 20991125 643147592 = (24844425, 1038800992) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 218 68 67 29 286 1 34 cML_o9 rIL_o9 1199 40 114 24844425 1038800992 = (26787960, 1312439358) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 218 68 67 29 286 1 34 cML_o9 rIL_o9 1199 40 74 26787960 1312439358 = (27184720, 1381956883) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 218 68 67 29 286 1 34 cML_o9 rIL_o9 1199 40 34 27184720 1381956883 = (27184928, 1382001128) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 218 68 67 29 286 1 34 cML_o9 rIL_o9 1199 34 0 27184928 1382001128 = (27184928, 1382001128) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 218 68 67 29 286 1 = (27184928, 1382001128) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 68 + 286 = 40 + 314 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 314 = 40 + 274 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 274 = 40 + 234 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 234 = 40 + 194 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 194 = 40 + 154 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 154 = 40 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 114 = 40 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 74 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  exact hPK_o9_8
private theorem row_o9_ok : rowCheck win12.lo win12.hi 1 (win12.ones 9) = true := by
  change rowCheck 2451 2550 1 ⟨160, 218, 68, 67, 29, 1, 795⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win12.h0: S=44, D=60, w=18, t=18, u=8, g=1, A=76
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 71, 78, 84, 89, 93, 96, 98]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97]
private theorem hMF_h0 : cFastB 18 18 8 78 18 18 = 99 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 99 = 9 := by decide +kernel
private theorem hML_h0 : buildCMid 18 18 8 78 (nmin (60 + 1) 18) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 99 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 60 18 18 8 = (5148, 176781, 59034) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 44 18 18 8 61 0 0 = 67274 := by decide +kernel
private theorem hTR_h0 : triRankFastB 44 60 18 18 8 = 67274 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 60 18 18 8 78 1 9 cML_h0 rIL_h0 99 40 56 0 0 = (119148, 1069640) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 60 18 18 8 78 1 9 cML_h0 rIL_h0 99 40 16 119148 1069640 = (164126, 2528889) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 60 18 18 8 78 1 9 cML_h0 rIL_h0 99 16 0 164126 2528889 = (164126, 2528889) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 60 18 18 8 78 1 = (164126, 2528889) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 18 + 78 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  exact hPK_h0_2
private theorem row_h0_ok : rowCheck win12.lo win12.hi 2 (win12.h0) = true := by
  change rowCheck 2451 2550 2 ⟨44, 60, 18, 18, 8, 1, 76⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win12.h1: S=125, D=170, w=55, t=55, u=25, g=16, A=168
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 506, 530, 553, 575, 596, 616, 635, 653, 670, 686, 701, 715, 728, 740, 751, 761, 770, 778, 785, 791, 796, 800, 803, 805]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553, 584, 616, 648, 681, 714, 748, 782]
private theorem hMF_h1 : cFastB 55 55 25 225 55 55 = 806 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 806 = 28 := by decide +kernel
private theorem hML_h1 : buildCMid 55 55 25 225 (nmin (170 + 1) 55) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 16 806 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 170 55 55 25 = (115661, 11366615, 4096885) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 125 55 55 25 80 91 0 = 748110 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 125 55 55 25 80 11 748110 = 4163669 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 125 55 55 25 11 0 4163669 = 4197274 := by decide +kernel
private theorem hTR_h1 : triRankFastB 125 170 55 55 25 = 4197274 := by
  apply triRankFastB_of_chunk
  rw [show 170 + 1 = 80 + 91 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  rw [show 91 = 80 + 11 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_1]
  exact hTR_h1_2
private theorem hPK_h1_0 : pluckerChunk 170 55 55 25 225 16 28 cML_h1 rIL_h1 806 40 240 0 0 = (811951, 16256406) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 170 55 55 25 225 16 28 cML_h1 rIL_h1 806 40 200 811951 16256406 = (4148528, 116433157) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 170 55 55 25 225 16 28 cML_h1 rIL_h1 806 40 160 4148528 116433157 = (6633088, 278129137) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 170 55 55 25 225 16 28 cML_h1 rIL_h1 806 40 120 6633088 278129137 = (7828129, 401956932) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 170 55 55 25 225 16 28 cML_h1 rIL_h1 806 40 80 7828129 401956932 = (7976959, 422340977) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 170 55 55 25 225 16 28 cML_h1 rIL_h1 806 40 40 7976959 422340977 = (7976959, 422340977) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 170 55 55 25 225 16 28 cML_h1 rIL_h1 806 40 0 7976959 422340977 = (7976959, 422340977) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 170 55 55 25 225 16 = (7976959, 422340977) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 55 + 225 = 40 + 240 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 240 = 40 + 200 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 200 = 40 + 160 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 160 = 40 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 120 = 40 + 80 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 80 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  exact hPK_h1_6
private theorem row_h1_ok : rowCheck win12.lo win12.hi 2 (win12.h1) = true := by
  change rowCheck 2451 2550 2 ⟨125, 170, 55, 55, 25, 16, 168⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win12_ok : windowCheck win12 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
