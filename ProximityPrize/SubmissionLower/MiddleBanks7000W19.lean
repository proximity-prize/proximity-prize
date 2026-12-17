import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win19.o0: S=111, D=151, w=48, t=48, u=22, g=0, A=89267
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
private theorem row_o0_ok : rowCheck win19.lo win19.hi 1 (win19.ones 0) = true := by
  change rowCheck 3301 3375 1 ⟨111, 151, 48, 48, 22, 0, 89267⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win19.o1: S=126, D=171, w=55, t=55, u=26, g=1, A=73550
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 485, 510, 534, 557, 579, 600, 620, 639, 657, 674, 690, 705, 719, 732, 744, 755, 765, 774, 782, 789, 795, 800, 804, 807, 809]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809]
private theorem hMF_o1 : cFastB 55 55 26 226 55 55 = 810 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 810 = 28 := by decide +kernel
private theorem hML_o1 : buildCMid 55 55 26 226 (nmin (171 + 1) 55) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 810 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 171 55 55 26 = (117045, 11561805, 4157118) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 126 55 55 26 80 92 0 = 751904 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 126 55 55 26 80 12 751904 = 4254822 := by decide +kernel
private theorem hTR_o1_2 : triRankChunk 126 55 55 26 12 0 4254822 = 4297683 := by decide +kernel
private theorem hTR_o1 : triRankFastB 126 171 55 55 26 = 4297683 := by
  apply triRankFastB_of_chunk
  rw [show 171 + 1 = 80 + 92 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  rw [show 92 = 80 + 12 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_1]
  exact hTR_o1_2
private theorem hPK_o1_0 : pluckerChunk 171 55 55 26 226 1 28 cML_o1 rIL_o1 810 40 241 0 0 = (907151, 4550565) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 171 55 55 26 226 1 28 cML_o1 rIL_o1 810 40 201 907151 4550565 = (4832196, 50586041) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 171 55 55 26 226 1 28 cML_o1 rIL_o1 810 40 161 4832196 50586041 = (8226000, 181033227) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 171 55 55 26 226 1 28 cML_o1 rIL_o1 810 40 121 8226000 181033227 = (10337040, 343550727) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 171 55 55 26 226 1 28 cML_o1 rIL_o1 810 40 81 10337040 343550727 = (11175300, 439012244) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 171 55 55 26 226 1 28 cML_o1 rIL_o1 810 40 41 11175300 439012244 = (11234214, 447572007) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 171 55 55 26 226 1 28 cML_o1 rIL_o1 810 40 1 11234214 447572007 = (11234214, 447572007) := by decide +kernel
private theorem hPK_o1_7 : pluckerChunk 171 55 55 26 226 1 28 cML_o1 rIL_o1 810 1 0 11234214 447572007 = (11234214, 447572007) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 171 55 55 26 226 1 = (11234214, 447572007) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 55 + 226 = 40 + 241 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 241 = 40 + 201 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 201 = 40 + 161 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 161 = 40 + 121 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 121 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_6]
  exact hPK_o1_7
private theorem row_o1_ok : rowCheck win19.lo win19.hi 1 (win19.ones 1) = true := by
  change rowCheck 3301 3375 1 ⟨126, 171, 55, 55, 26, 1, 73550⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win19.o2: S=143, D=194, w=62, t=62, u=29, g=2, A=36775
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 614, 642, 669, 695, 720, 744, 767, 789, 810, 830, 849, 867, 884, 900, 915, 929, 942, 954, 965, 975, 984, 992, 999, 1005, 1010, 1014, 1017, 1019]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891, 921, 952, 983, 1015]
private theorem hMF_o2 : cFastB 62 62 29 256 62 62 = 1020 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 1020 = 31 := by decide +kernel
private theorem hML_o2 : buildCMid 62 62 29 256 (nmin (194 + 1) 62) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 1020 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 194 62 62 29 = (167280, 18731705, 6699470) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 143 62 62 29 80 115 0 = 826443 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 143 62 62 29 80 35 826443 = 6067099 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 143 62 62 29 35 0 6067099 = 6976115 := by decide +kernel
private theorem hTR_o2 : triRankFastB 143 194 62 62 29 = 6976115 := by
  apply triRankFastB_of_chunk
  rw [show 194 + 1 = 80 + 115 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 115 = 80 + 35 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 194 62 62 29 256 2 31 cML_o2 rIL_o2 1020 40 278 0 0 = (1038051, 6239574) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 194 62 62 29 256 2 31 cML_o2 rIL_o2 1020 40 238 1038051 6239574 = (6263541, 66193882) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 194 62 62 29 256 2 31 cML_o2 rIL_o2 1020 40 198 6263541 66193882 = (11521572, 246196809) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 194 62 62 29 256 2 31 cML_o2 rIL_o2 1020 40 158 11521572 246196809 = (15198412, 511464529) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 194 62 62 29 256 2 31 cML_o2 rIL_o2 1020 40 118 15198412 511464529 = (17243473, 737981063) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 194 62 62 29 256 2 31 cML_o2 rIL_o2 1020 40 78 17243473 737981063 = (17809503, 820690103) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 194 62 62 29 256 2 31 cML_o2 rIL_o2 1020 40 38 17809503 820690103 = (17816578, 821959118) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 194 62 62 29 256 2 31 cML_o2 rIL_o2 1020 38 0 17816578 821959118 = (17816578, 821959118) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 194 62 62 29 256 2 = (17816578, 821959118) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 62 + 256 = 40 + 278 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 278 = 40 + 238 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 238 = 40 + 198 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 198 = 40 + 158 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 158 = 40 + 118 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 118 = 40 + 78 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 78 = 40 + 38 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  exact hPK_o2_7
private theorem row_o2_ok : rowCheck win19.lo win19.hi 1 (win19.ones 2) = true := by
  change rowCheck 3301 3375 1 ⟨143, 194, 62, 62, 29, 2, 36775⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win19.o3: S=158, D=215, w=69, t=68, u=32, g=3, A=9232
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 726, 758, 789, 819, 848, 876, 903, 929, 954, 978, 1001, 1023, 1044, 1064, 1083, 1101, 1118, 1134, 1149, 1163, 1176, 1188, 1199, 1209, 1218, 1226, 1233, 1239, 1244, 1248, 1251]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138, 1172, 1207, 1242]
private theorem hMF_o3 : cFastB 69 68 32 284 68 69 = 1253 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 1253 = 35 := by decide +kernel
private theorem hML_o3 : buildCMid 69 68 32 284 (nmin (215 + 1) 68) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 1253 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 215 69 68 32 = (227454, 28240106, 10133122) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 158 69 68 32 80 136 0 = 897006 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 158 69 68 32 80 56 897006 = 7194197 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 158 69 68 32 56 0 7194197 = 10424820 := by decide +kernel
private theorem hTR_o3 : triRankFastB 158 215 69 68 32 = 10424820 := by
  apply triRankFastB_of_chunk
  rw [show 215 + 1 = 80 + 136 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 136 = 80 + 56 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 215 69 68 32 284 3 35 cML_o3 rIL_o3 1253 40 313 0 0 = (1157051, 8107405) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 215 69 68 32 284 3 35 cML_o3 rIL_o3 1253 40 273 1157051 8107405 = (7598709, 82792974) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 215 69 68 32 284 3 35 cML_o3 rIL_o3 1253 40 233 7598709 82792974 = (15138150, 313105531) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 215 69 68 32 284 3 35 cML_o3 rIL_o3 1253 40 193 15138150 313105531 = (20808473, 692976259) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 215 69 68 32 284 3 35 cML_o3 rIL_o3 1253 40 153 20808473 692976259 = (24474333, 1082347079) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 215 69 68 32 284 3 35 cML_o3 rIL_o3 1253 40 113 24474333 1082347079 = (26158859, 1324768917) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 215 69 68 32 284 3 35 cML_o3 rIL_o3 1253 40 73 26158859 1324768917 = (26406974, 1368771406) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 215 69 68 32 284 3 35 cML_o3 rIL_o3 1253 40 33 26406974 1368771406 = (26406974, 1368771406) := by decide +kernel
private theorem hPK_o3_8 : pluckerChunk 215 69 68 32 284 3 35 cML_o3 rIL_o3 1253 33 0 26406974 1368771406 = (26406974, 1368771406) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 215 69 68 32 284 3 = (26406974, 1368771406) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 69 + 284 = 40 + 313 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 313 = 40 + 273 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 273 = 40 + 233 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 233 = 40 + 193 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 193 = 40 + 153 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 153 = 40 + 113 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 113 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_7]
  exact hPK_o3_8
private theorem row_o3_ok : rowCheck win19.lo win19.hi 1 (win19.ones 3) = true := by
  change rowCheck 3301 3375 1 ⟨158, 215, 69, 68, 32, 3, 9232⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win19.o4: S=169, D=230, w=73, t=73, u=34, g=4, A=64122
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 735, 770, 805, 839, 872, 904, 935, 965, 994, 1022, 1049, 1075, 1100, 1124, 1147, 1169, 1190, 1210, 1229, 1247, 1264, 1280, 1295, 1309, 1322, 1334, 1345, 1355, 1364, 1372, 1379, 1385, 1390, 1394, 1397, 1399]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266, 1302, 1339, 1376]
private theorem hMF_o4 : cFastB 73 73 34 303 73 73 = 1400 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1400 = 37 := by decide +kernel
private theorem hML_o4 : buildCMid 73 73 34 303 (nmin (230 + 1) 73) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1400 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 230 73 73 34 = (272300, 36119300, 12849970) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 169 73 73 34 80 151 0 = 919315 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 169 73 73 34 80 71 919315 = 7609914 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 169 73 73 34 71 0 7609914 = 13365705 := by decide +kernel
private theorem hTR_o4 : triRankFastB 169 230 73 73 34 = 13365705 := by
  apply triRankFastB_of_chunk
  rw [show 230 + 1 = 80 + 151 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 151 = 80 + 71 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 230 73 73 34 303 4 37 cML_o4 rIL_o4 1400 40 336 0 0 = (1240351, 9928602) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 230 73 73 34 303 4 37 cML_o4 rIL_o4 1400 40 296 1240351 9928602 = (8424441, 97977584) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 230 73 73 34 303 4 37 cML_o4 rIL_o4 1400 40 256 8424441 97977584 = (17648307, 369132518) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 230 73 73 34 303 4 37 cML_o4 rIL_o4 1400 40 216 17648307 369132518 = (24833976, 835975262) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 230 73 73 34 303 4 37 cML_o4 rIL_o4 1400 40 176 24833976 835975262 = (29781456, 1352326142) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 230 73 73 34 303 4 37 cML_o4 rIL_o4 1400 40 136 29781456 1352326142 = (32491007, 1739538746) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 230 73 73 34 303 4 37 cML_o4 rIL_o4 1400 40 96 32491007 1739538746 = (33237957, 1873020011) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 230 73 73 34 303 4 37 cML_o4 rIL_o4 1400 40 56 33237957 1873020011 = (33250116, 1875609226) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 230 73 73 34 303 4 37 cML_o4 rIL_o4 1400 40 16 33250116 1875609226 = (33250116, 1875609226) := by decide +kernel
private theorem hPK_o4_9 : pluckerChunk 230 73 73 34 303 4 37 cML_o4 rIL_o4 1400 16 0 33250116 1875609226 = (33250116, 1875609226) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 230 73 73 34 303 4 = (33250116, 1875609226) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 73 + 303 = 40 + 336 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 336 = 40 + 296 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 296 = 40 + 256 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 256 = 40 + 216 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 216 = 40 + 176 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 176 = 40 + 136 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 136 = 40 + 96 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 96 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_8]
  exact hPK_o4_9
private theorem row_o4_ok : rowCheck win19.lo win19.hi 1 (win19.ones 4) = true := by
  change rowCheck 3301 3375 1 ⟨169, 230, 73, 73, 34, 4, 64122⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win19.o5: S=187, D=254, w=81, t=80, u=37, g=5, A=10215
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 779, 817, 855, 893, 931, 969, 1007, 1044, 1080, 1115, 1149, 1182, 1214, 1245, 1275, 1304, 1332, 1359, 1385, 1410, 1434, 1457, 1479, 1500, 1520, 1539, 1557, 1574, 1590, 1605, 1619, 1632, 1644, 1655, 1665, 1674, 1682, 1689, 1695, 1700, 1704, 1707]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437, 1476, 1515, 1555, 1595, 1636, 1677]
private theorem hMF_o5 : cFastB 81 80 37 335 80 81 = 1709 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1709 = 41 := by decide +kernel
private theorem hML_o5 : buildCMid 81 80 37 335 (nmin (254 + 1) 80) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1709 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 254 81 80 37 = (366621, 53734395, 19172448) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 187 81 80 37 80 175 0 = 1026158 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 187 81 80 37 80 95 1026158 = 8534373 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 187 81 80 37 80 15 8534373 = 19820085 := by decide +kernel
private theorem hTR_o5_3 : triRankChunk 187 81 80 37 15 0 19820085 = 19940105 := by decide +kernel
private theorem hTR_o5 : triRankFastB 187 254 81 80 37 = 19940105 := by
  apply triRankFastB_of_chunk
  rw [show 254 + 1 = 80 + 175 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 175 = 80 + 95 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  rw [show 95 = 80 + 15 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_2]
  exact hTR_o5_3
private theorem hPK_o5_0 : pluckerChunk 254 81 80 37 335 5 41 cML_o5 rIL_o5 1709 40 376 0 0 = (1377201, 12396900) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 254 81 80 37 335 5 41 cML_o5 rIL_o5 1709 40 336 1377201 12396900 = (9609684, 119394785) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 254 81 80 37 335 5 41 cML_o5 rIL_o5 1709 40 296 9609684 119394785 = (22488404, 453339582) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 254 81 80 37 335 5 41 cML_o5 rIL_o5 1709 40 256 22488404 453339582 = (33071850, 1075126993) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 254 81 80 37 335 5 41 cML_o5 rIL_o5 1709 40 216 33071850 1075126993 = (40938470, 1846531233) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 254 81 80 37 335 5 41 cML_o5 rIL_o5 1709 40 176 40938470 1846531233 = (46070690, 2551295473) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 254 81 80 37 335 5 41 cML_o5 rIL_o5 1709 40 136 46070690 2551295473 = (48508680, 2978565134) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 254 81 80 37 335 5 41 cML_o5 rIL_o5 1709 40 96 48508680 2978565134 = (48953680, 3072062157) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 254 81 80 37 335 5 41 cML_o5 rIL_o5 1709 40 56 48953680 3072062157 = (48953712, 3072070192) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 254 81 80 37 335 5 41 cML_o5 rIL_o5 1709 40 16 48953712 3072070192 = (48953712, 3072070192) := by decide +kernel
private theorem hPK_o5_10 : pluckerChunk 254 81 80 37 335 5 41 cML_o5 rIL_o5 1709 16 0 48953712 3072070192 = (48953712, 3072070192) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 254 81 80 37 335 5 = (48953712, 3072070192) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 81 + 335 = 40 + 376 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 376 = 40 + 336 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 336 = 40 + 296 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 296 = 40 + 256 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 256 = 40 + 216 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 216 = 40 + 176 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 176 = 40 + 136 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 136 = 40 + 96 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 96 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_9]
  exact hPK_o5_10
private theorem row_o5_ok : rowCheck win19.lo win19.hi 1 (win19.ones 5) = true := by
  change rowCheck 3301 3375 1 ⟨187, 254, 81, 80, 37, 5, 10215⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win19.o6: S=200, D=272, w=87, t=87, u=41, g=6, A=9276
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 945, 987, 1029, 1071, 1113, 1154, 1194, 1233, 1271, 1308, 1344, 1379, 1413, 1446, 1478, 1509, 1539, 1568, 1596, 1623, 1649, 1674, 1698, 1721, 1743, 1764, 1784, 1803, 1821, 1838, 1854, 1869, 1883, 1896, 1908, 1919, 1929, 1938, 1946, 1953, 1959, 1964, 1968, 1971, 1973]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659, 1701, 1743, 1786, 1829, 1873, 1917, 1962]
private theorem hMF_o6 : cFastB 87 87 41 359 87 87 = 1974 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1974 = 44 := by decide +kernel
private theorem hML_o6 : buildCMid 87 87 41 359 (nmin (272 + 1) 87) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1974 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 272 87 87 41 = (453033, 71139341, 25508623) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 200 87 87 41 80 193 0 = 1097291 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 200 87 87 41 80 113 1097291 = 9182792 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 200 87 87 41 80 33 9182792 = 25129331 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 200 87 87 41 33 0 25129331 = 26281251 := by decide +kernel
private theorem hTR_o6 : triRankFastB 200 272 87 87 41 = 26281251 := by
  apply triRankFastB_of_chunk
  rw [show 272 + 1 = 80 + 193 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 193 = 80 + 113 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 113 = 80 + 33 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  exact hTR_o6_3
private theorem hPK_o6_0 : pluckerChunk 272 87 87 41 359 6 44 cML_o6 rIL_o6 1974 40 406 0 0 = (1478351, 14782864) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 272 87 87 41 359 6 44 cML_o6 rIL_o6 1974 40 366 1478351 14782864 = (10379191, 139205054) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 272 87 87 41 359 6 44 cML_o6 rIL_o6 1974 40 326 10379191 139205054 = (26370294, 527543999) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 272 87 87 41 359 6 44 cML_o6 rIL_o6 1974 40 286 26370294 527543999 = (40116192, 1278730277) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 272 87 87 41 359 6 44 cML_o6 rIL_o6 1974 40 246 40116192 1278730277 = (50756712, 2274114537) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 272 87 87 41 359 6 44 cML_o6 rIL_o6 1974 40 206 50756712 2274114537 = (58238832, 3269551597) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 272 87 87 41 359 6 44 cML_o6 rIL_o6 1974 40 166 58238832 3269551597 = (62564827, 4012812290) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 272 87 87 41 359 6 44 cML_o6 rIL_o6 1974 40 126 62564827 4012812290 = (64047437, 4322338448) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 272 87 87 41 359 6 44 cML_o6 rIL_o6 1974 40 86 64047437 4322338448 = (64136043, 4343876567) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 272 87 87 41 359 6 44 cML_o6 rIL_o6 1974 40 46 64136043 4343876567 = (64136043, 4343876567) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 272 87 87 41 359 6 44 cML_o6 rIL_o6 1974 40 6 64136043 4343876567 = (64136043, 4343876567) := by decide +kernel
private theorem hPK_o6_11 : pluckerChunk 272 87 87 41 359 6 44 cML_o6 rIL_o6 1974 6 0 64136043 4343876567 = (64136043, 4343876567) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 272 87 87 41 359 6 = (64136043, 4343876567) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 87 + 359 = 40 + 406 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 406 = 40 + 366 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 366 = 40 + 326 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 326 = 40 + 286 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 286 = 40 + 246 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 246 = 40 + 206 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 206 = 40 + 166 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 166 = 40 + 126 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 126 = 40 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 86 = 40 + 46 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  rw [show 46 = 40 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_10]
  exact hPK_o6_11
private theorem row_o6_ok : rowCheck win19.lo win19.hi 1 (win19.ones 6) = true := by
  change rowCheck 3301 3375 1 ⟨200, 272, 87, 87, 41, 6, 9276⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win19.o7: S=210, D=286, w=90, t=90, u=41, g=7, A=133736
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 945, 987, 1029, 1071, 1113, 1155, 1197, 1239, 1280, 1320, 1359, 1397, 1434, 1470, 1505, 1539, 1572, 1604, 1635, 1665, 1694, 1722, 1749, 1775, 1800, 1824, 1847, 1869, 1890, 1910, 1929, 1947, 1964, 1980, 1995, 2009, 2022, 2034, 2045, 2055, 2064, 2072, 2079, 2085, 2090, 2094, 2097, 2099]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852, 1896, 1941, 1986, 2032, 2078]
private theorem hMF_o7 : cFastB 90 90 41 376 90 90 = 2100 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 2100 = 45 := by decide +kernel
private theorem hML_o7 : buildCMid 90 90 41 376 (nmin (286 + 1) 90) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 2100 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 286 90 90 41 = (508200, 83734175, 29554728) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 210 90 90 41 80 207 0 = 1061665 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 210 90 90 41 80 127 1061665 = 9169343 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 210 90 90 41 80 47 9169343 = 27753597 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 210 90 90 41 47 0 27753597 = 30981234 := by decide +kernel
private theorem hTR_o7 : triRankFastB 210 286 90 90 41 = 30981234 := by
  apply triRankFastB_of_chunk
  rw [show 286 + 1 = 80 + 207 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 207 = 80 + 127 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 127 = 80 + 47 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 286 90 90 41 376 7 45 cML_o7 rIL_o7 2100 40 426 0 0 = (1555701, 17109972) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 286 90 90 41 376 7 45 cML_o7 rIL_o7 2100 40 386 1555701 17109972 = (10965491, 157967802) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 286 90 90 41 376 7 45 cML_o7 rIL_o7 2100 40 346 10965491 157967802 = (28795052, 594075120) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 286 90 90 41 376 7 45 cML_o7 rIL_o7 2100 40 306 28795052 594075120 = (44538864, 1443131575) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 286 90 90 41 376 7 45 cML_o7 rIL_o7 2100 40 266 44538864 1443131575 = (56996904, 2597217215) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 286 90 90 41 376 7 45 cML_o7 rIL_o7 2100 40 226 56996904 2597217215 = (66094944, 3800426055) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 286 90 90 41 376 7 45 cML_o7 rIL_o7 2100 40 186 66094944 3800426055 = (71832984, 4783958095) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 286 90 90 41 376 7 45 cML_o7 rIL_o7 2100 40 146 71832984 4783958095 = (74335274, 5307399057) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 286 90 90 41 376 7 45 cML_o7 rIL_o7 2100 40 106 74335274 5307399057 = (74703912, 5397411951) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 286 90 90 41 376 7 45 cML_o7 rIL_o7 2100 40 66 74703912 5397411951 = (74703912, 5397411951) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 286 90 90 41 376 7 45 cML_o7 rIL_o7 2100 40 26 74703912 5397411951 = (74703912, 5397411951) := by decide +kernel
private theorem hPK_o7_11 : pluckerChunk 286 90 90 41 376 7 45 cML_o7 rIL_o7 2100 26 0 74703912 5397411951 = (74703912, 5397411951) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 286 90 90 41 376 7 = (74703912, 5397411951) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 90 + 376 = 40 + 426 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 426 = 40 + 386 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 386 = 40 + 346 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 346 = 40 + 306 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 306 = 40 + 266 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 266 = 40 + 226 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 226 = 40 + 186 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 186 = 40 + 146 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 146 = 40 + 106 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 106 = 40 + 66 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  rw [show 66 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_10]
  exact hPK_o7_11
private theorem row_o7_ok : rowCheck win19.lo win19.hi 1 (win19.ones 7) = true := by
  change rowCheck 3301 3375 1 ⟨210, 286, 90, 90, 41, 7, 133736⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win19.o8: S=221, D=300, w=96, t=95, u=44, g=8, A=274378
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1080, 1125, 1170, 1215, 1260, 1305, 1350, 1395, 1439, 1482, 1524, 1565, 1605, 1644, 1682, 1719, 1755, 1790, 1824, 1857, 1889, 1920, 1950, 1979, 2007, 2034, 2060, 2085, 2109, 2132, 2154, 2175, 2195, 2214, 2232, 2249, 2265, 2280, 2294, 2307, 2319, 2330, 2340, 2349, 2357, 2364, 2370, 2375, 2379, 2382]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101, 2148, 2196, 2244, 2293, 2342]
private theorem hMF_o8 : cFastB 96 95 44 396 95 96 = 2384 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 2384 = 48 := by decide +kernel
private theorem hML_o8 : buildCMid 96 95 44 396 (nmin (300 + 1) 95) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 2384 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 300 96 95 44 = (603200, 104471700, 37417770) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 221 96 95 44 80 221 0 = 1211412 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 221 96 95 44 80 141 1211412 = 10102682 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 221 96 95 44 80 61 10102682 = 31913567 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 221 96 95 44 61 0 31913567 = 38748737 := by decide +kernel
private theorem hTR_o8 : triRankFastB 221 300 96 95 44 = 38748737 := by
  apply triRankFastB_of_chunk
  rw [show 300 + 1 = 80 + 221 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 221 = 80 + 141 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 141 = 80 + 61 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 300 96 95 44 396 8 48 cML_o8 rIL_o8 2384 40 452 0 0 = (1633051, 19591780) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 300 96 95 44 396 8 48 cML_o8 rIL_o8 2384 40 412 1633051 19591780 = (11551791, 177903150) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 300 96 95 44 396 8 48 cML_o8 rIL_o8 2384 40 372 11551791 177903150 = (32182091, 666155844) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 300 96 95 44 396 8 48 cML_o8 rIL_o8 2384 40 332 32182091 666155844 = (51469033, 1636090593) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 300 96 95 44 396 8 48 cML_o8 rIL_o8 2384 40 292 51469033 1636090593 = (67101747, 3013889763) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 300 96 95 44 396 8 48 cML_o8 rIL_o8 2384 40 252 67101747 3013889763 = (78920507, 4524583523) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 300 96 95 44 396 8 48 cML_o8 rIL_o8 2384 40 212 78920507 4524583523 = (86924867, 5863082083) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 300 96 95 44 396 8 48 cML_o8 rIL_o8 2384 40 172 86924867 5863082083 = (91147258, 6731580734) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 300 96 95 44 396 8 48 cML_o8 rIL_o8 2384 40 132 91147258 6731580734 = (92304868, 7012360583) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 300 96 95 44 396 8 48 cML_o8 rIL_o8 2384 40 92 92304868 7012360583 = (92330992, 7019645526) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 300 96 95 44 396 8 48 cML_o8 rIL_o8 2384 40 52 92330992 7019645526 = (92330992, 7019645526) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 300 96 95 44 396 8 48 cML_o8 rIL_o8 2384 40 12 92330992 7019645526 = (92330992, 7019645526) := by decide +kernel
private theorem hPK_o8_12 : pluckerChunk 300 96 95 44 396 8 48 cML_o8 rIL_o8 2384 12 0 92330992 7019645526 = (92330992, 7019645526) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 300 96 95 44 396 8 = (92330992, 7019645526) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 96 + 396 = 40 + 452 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 452 = 40 + 412 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 412 = 40 + 372 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 372 = 40 + 332 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 332 = 40 + 292 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 292 = 40 + 252 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 252 = 40 + 212 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 212 = 40 + 172 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 172 = 40 + 132 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 132 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_11]
  exact hPK_o8_12
private theorem row_o8_ok : rowCheck win19.lo win19.hi 1 (win19.ones 8) = true := by
  change rowCheck 3301 3375 1 ⟨221, 300, 96, 95, 44, 8, 274378⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win19.o9: S=189, D=257, w=82, t=82, u=40, g=1, A=744
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 902, 943, 983, 1022, 1060, 1097, 1133, 1168, 1202, 1235, 1267, 1298, 1328, 1357, 1385, 1412, 1438, 1463, 1487, 1510, 1532, 1553, 1573, 1592, 1610, 1627, 1643, 1658, 1672, 1685, 1697, 1708, 1718, 1727, 1735, 1742, 1748, 1753, 1757, 1760, 1762]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222, 1257, 1293, 1329, 1366, 1403, 1441, 1479, 1518, 1557, 1597, 1637, 1678, 1719, 1761]
private theorem hMF_o9 : cFastB 82 82 40 339 82 82 = 1763 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1763 = 41 := by decide +kernel
private theorem hML_o9 : buildCMid 82 82 40 339 (nmin (257 + 1) 82) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1763 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 257 82 82 40 = (382571, 56743918, 20327349) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 189 82 82 40 80 178 0 = 1039432 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 189 82 82 40 80 98 1039432 = 8674082 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 189 82 82 40 80 18 8674082 = 20791238 := by decide +kernel
private theorem hTR_o9_3 : triRankChunk 189 82 82 40 18 0 20791238 = 20992163 := by decide +kernel
private theorem hTR_o9 : triRankFastB 189 257 82 82 40 = 20992163 := by
  apply triRankFastB_of_chunk
  rw [show 257 + 1 = 80 + 178 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 178 = 80 + 98 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  rw [show 98 = 80 + 18 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_2]
  exact hTR_o9_3
private theorem hPK_o9_0 : pluckerChunk 257 82 82 40 339 1 41 cML_o9 rIL_o9 1763 40 381 0 0 = (1418851, 7095219) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 257 82 82 40 339 1 41 cML_o9 rIL_o9 1763 40 341 1418851 7095219 = (9928191, 83566209) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 257 82 82 40 339 1 41 cML_o9 rIL_o9 1763 40 301 9928191 83566209 = (23843071, 353868099) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 257 82 82 40 339 1 41 cML_o9 rIL_o9 1763 40 261 23843071 353868099 = (35704030, 922573524) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 257 82 82 40 339 1 41 cML_o9 rIL_o9 1763 40 221 35704030 922573524 = (44810089, 1710025712) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 257 82 82 40 339 1 41 cML_o9 rIL_o9 1763 40 181 44810089 1710025712 = (51095349, 2501016992) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 257 82 82 40 339 1 41 cML_o9 rIL_o9 1763 40 141 51095349 2501016992 = (54569919, 3071779413) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 257 82 82 40 339 1 41 cML_o9 rIL_o9 1763 40 101 54569919 3071779413 = (55616669, 3281610211) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 257 82 82 40 339 1 41 cML_o9 rIL_o9 1763 40 61 55616669 3281610211 = (55649531, 3289323358) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 257 82 82 40 339 1 41 cML_o9 rIL_o9 1763 40 21 55649531 3289323358 = (55649531, 3289323358) := by decide +kernel
private theorem hPK_o9_10 : pluckerChunk 257 82 82 40 339 1 41 cML_o9 rIL_o9 1763 21 0 55649531 3289323358 = (55649531, 3289323358) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 257 82 82 40 339 1 = (55649531, 3289323358) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 82 + 339 = 40 + 381 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 381 = 40 + 341 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 341 = 40 + 301 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 301 = 40 + 261 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 261 = 40 + 221 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 221 = 40 + 181 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 181 = 40 + 141 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 141 = 40 + 101 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  rw [show 101 = 40 + 61 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_8]
  rw [show 61 = 40 + 21 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_9]
  exact hPK_o9_10
private theorem row_o9_ok : rowCheck win19.lo win19.hi 1 (win19.ones 9) = true := by
  change rowCheck 3301 3375 1 ⟨189, 257, 82, 82, 40, 1, 744⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win19.h0: S=36, D=49, w=14, t=14, u=6, g=1, A=71
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 48, 53, 57, 60, 62]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61]
private theorem hMF_h0 : cFastB 14 14 6 63 14 14 = 63 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 63 = 7 := by decide +kernel
private theorem hML_h0 : buildCMid 14 14 6 63 (nmin (49 + 1) 14) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 63 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 49 14 14 6 = (2709, 75516, 24010) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 36 14 14 6 50 0 0 = 29393 := by decide +kernel
private theorem hTR_h0 : triRankFastB 36 49 14 14 6 = 29393 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 49 14 14 6 63 1 7 cML_h0 rIL_h0 63 40 37 0 0 = (60484, 620645) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 49 14 14 6 63 1 7 cML_h0 rIL_h0 63 37 0 60484 620645 = (69177, 903569) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 49 14 14 6 63 1 = (69177, 903569) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 14 + 63 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  exact hPK_h0_1
private theorem row_h0_ok : rowCheck win19.lo win19.hi 2 (win19.h0) = true := by
  change rowCheck 3301 3375 2 ⟨36, 49, 14, 14, 6, 1, 71⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win19.h1: S=108, D=147, w=48, t=48, u=23, g=12, A=142
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 371, 393, 414, 434, 453, 471, 488, 504, 519, 533, 546, 558, 569, 579, 588, 596, 603, 609, 614, 618, 621, 623]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442, 468, 495, 522, 550, 578, 607]
private theorem hMF_h1 : cFastB 48 48 23 195 48 48 = 624 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 624 = 24 := by decide +kernel
private theorem hML_h1 : buildCMid 48 48 23 195 (nmin (147 + 1) 48) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 12 624 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 147 48 48 23 = (77376, 6583148, 2396648) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 108 48 48 23 80 68 0 = 673616 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 108 48 48 23 68 0 673616 = 2422221 := by decide +kernel
private theorem hTR_h1 : triRankFastB 108 147 48 48 23 = 2422221 := by
  apply triRankFastB_of_chunk
  rw [show 147 + 1 = 80 + 68 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  exact hTR_h1_1
private theorem hPK_h1_0 : pluckerChunk 147 48 48 23 195 12 24 cML_h1 rIL_h1 624 40 203 0 0 = (698901, 11202861) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 147 48 48 23 195 12 24 cML_h1 rIL_h1 624 40 163 698901 11202861 = (2978656, 77294880) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 147 48 48 23 195 12 24 cML_h1 rIL_h1 624 40 123 2978656 77294880 = (4373976, 169435320) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 147 48 48 23 195 12 24 cML_h1 rIL_h1 624 40 83 4373976 169435320 = (4794309, 212287250) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 147 48 48 23 195 12 24 cML_h1 rIL_h1 624 40 43 4794309 212287250 = (4797277, 212689500) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 147 48 48 23 195 12 24 cML_h1 rIL_h1 624 40 3 4797277 212689500 = (4797277, 212689500) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 147 48 48 23 195 12 24 cML_h1 rIL_h1 624 3 0 4797277 212689500 = (4797277, 212689500) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 147 48 48 23 195 12 = (4797277, 212689500) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 48 + 195 = 40 + 203 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 203 = 40 + 163 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 163 = 40 + 123 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 123 = 40 + 83 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 83 = 40 + 43 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 43 = 40 + 3 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  exact hPK_h1_6
private theorem row_h1_ok : rowCheck win19.lo win19.hi 2 (win19.h1) = true := by
  change rowCheck 3301 3375 2 ⟨108, 147, 48, 48, 23, 12, 142⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win19_ok : windowCheck win19 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
