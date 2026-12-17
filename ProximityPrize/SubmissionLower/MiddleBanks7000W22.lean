import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win22.o0: S=111, D=151, w=48, t=48, u=22, g=0, A=94560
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
private theorem row_o0_ok : rowCheck win22.lo win22.hi 1 (win22.ones 0) = true := by
  change rowCheck 3511 3549 1 ⟨111, 151, 48, 48, 22, 0, 94560⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win22.o1: S=128, D=174, w=55, t=55, u=25, g=1, A=53598
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 506, 530, 553, 575, 596, 616, 635, 653, 670, 686, 701, 715, 728, 740, 751, 761, 770, 778, 785, 791, 796, 800, 803, 805]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781]
private theorem hMF_o1 : cFastB 55 55 25 229 55 55 = 806 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 806 = 28 := by decide +kernel
private theorem hML_o1 : buildCMid 55 55 25 229 (nmin (174 + 1) 55) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 806 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 174 55 55 25 = (118885, 11922755, 4214145) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 128 55 55 25 80 95 0 = 720106 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 128 55 55 25 80 15 720106 = 4358037 := by decide +kernel
private theorem hTR_o1_2 : triRankChunk 128 55 55 25 15 0 4358037 = 4437937 := by decide +kernel
private theorem hTR_o1 : triRankFastB 128 174 55 55 25 = 4437937 := by
  apply triRankFastB_of_chunk
  rw [show 174 + 1 = 80 + 95 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  rw [show 95 = 80 + 15 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_1]
  exact hTR_o1_2
private theorem hPK_o1_0 : pluckerChunk 174 55 55 25 229 1 28 cML_o1 rIL_o1 806 40 244 0 0 = (925001, 4639332) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 174 55 55 25 229 1 28 cML_o1 rIL_o1 806 40 204 925001 4639332 = (4922387, 51696008) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 174 55 55 25 229 1 28 cML_o1 rIL_o1 806 40 164 4922387 51696008 = (8393148, 185575140) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 174 55 55 25 229 1 28 cML_o1 rIL_o1 806 40 124 8393148 185575140 = (10587508, 354956320) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 174 55 55 25 229 1 28 cML_o1 rIL_o1 806 40 84 10587508 354956320 = (11507933, 460236996) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 174 55 55 25 229 1 28 cML_o1 rIL_o1 806 40 44 11507933 460236996 = (11589144, 472093428) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 174 55 55 25 229 1 28 cML_o1 rIL_o1 806 40 4 11589144 472093428 = (11589144, 472093428) := by decide +kernel
private theorem hPK_o1_7 : pluckerChunk 174 55 55 25 229 1 28 cML_o1 rIL_o1 806 4 0 11589144 472093428 = (11589144, 472093428) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 174 55 55 25 229 1 = (11589144, 472093428) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 55 + 229 = 40 + 244 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 244 = 40 + 204 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 204 = 40 + 164 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 164 = 40 + 124 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 124 = 40 + 84 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 84 = 40 + 44 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  rw [show 44 = 40 + 4 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_6]
  exact hPK_o1_7
private theorem row_o1_ok : rowCheck win22.lo win22.hi 1 (win22.ones 1) = true := by
  change rowCheck 3511 3549 1 ⟨128, 174, 55, 55, 25, 1, 53598⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win22.o2: S=143, D=194, w=62, t=62, u=29, g=2, A=37732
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
private theorem row_o2_ok : rowCheck win22.lo win22.hi 1 (win22.ones 2) = true := by
  change rowCheck 3511 3549 1 ⟨143, 194, 62, 62, 29, 2, 37732⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win22.o3: S=166, D=226, w=72, t=72, u=34, g=3, A=4180
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 735, 770, 804, 837, 869, 900, 930, 959, 987, 1014, 1040, 1065, 1089, 1112, 1134, 1155, 1175, 1194, 1212, 1229, 1245, 1260, 1274, 1287, 1299, 1310, 1320, 1329, 1337, 1344, 1350, 1355, 1359, 1362, 1364]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138, 1172, 1207, 1242, 1278, 1314, 1351]
private theorem hMF_o3 : cFastB 72 72 34 298 72 72 = 1365 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 1365 = 36 := by decide +kernel
private theorem hML_o3 : buildCMid 72 72 34 298 (nmin (226 + 1) 72) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 1365 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 226 72 72 34 = (260715, 33997600, 12142025) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 166 72 72 34 80 147 0 = 915951 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 166 72 72 34 80 67 915951 = 7530645 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 166 72 72 34 67 0 7530645 = 12556365 := by decide +kernel
private theorem hTR_o3 : triRankFastB 166 226 72 72 34 = 12556365 := by
  apply triRankFastB_of_chunk
  rw [show 226 + 1 = 80 + 147 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 147 = 80 + 67 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 226 72 72 34 298 3 36 cML_o3 rIL_o3 1365 40 330 0 0 = (1222501, 8563784) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 226 72 72 34 298 3 36 cML_o3 rIL_o3 1365 40 290 1222501 8563784 = (8250686, 87999282) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 226 72 72 34 298 3 36 cML_o3 rIL_o3 1365 40 250 8250686 87999282 = (17113049, 338688604) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 226 72 72 34 298 3 36 cML_o3 rIL_o3 1365 40 210 17113049 338688604 = (23999895, 776687318) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 226 72 72 34 298 3 36 cML_o3 rIL_o3 1365 40 170 23999895 776687318 = (28704755, 1261061118) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 226 72 72 34 298 3 36 cML_o3 rIL_o3 1365 40 130 28704755 1261061118 = (31229470, 1617954279) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 226 72 72 34 298 3 36 cML_o3 rIL_o3 1365 40 90 31229470 1617954279 = (31881170, 1733181645) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 226 72 72 34 298 3 36 cML_o3 rIL_o3 1365 40 50 31881170 1733181645 = (31887845, 1734593397) := by decide +kernel
private theorem hPK_o3_8 : pluckerChunk 226 72 72 34 298 3 36 cML_o3 rIL_o3 1365 40 10 31887845 1734593397 = (31887845, 1734593397) := by decide +kernel
private theorem hPK_o3_9 : pluckerChunk 226 72 72 34 298 3 36 cML_o3 rIL_o3 1365 10 0 31887845 1734593397 = (31887845, 1734593397) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 226 72 72 34 298 3 = (31887845, 1734593397) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 72 + 298 = 40 + 330 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 330 = 40 + 290 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 290 = 40 + 250 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 250 = 40 + 210 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 210 = 40 + 170 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 170 = 40 + 130 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 130 = 40 + 90 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  rw [show 90 = 40 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_7]
  rw [show 50 = 40 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_8]
  exact hPK_o3_9
private theorem row_o3_ok : rowCheck win22.lo win22.hi 1 (win22.ones 3) = true := by
  change rowCheck 3511 3549 1 ⟨166, 226, 72, 72, 34, 3, 4180⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win22.o4: S=174, D=237, w=74, t=74, u=35, g=4, A=124772
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 738, 774, 810, 845, 879, 912, 944, 975, 1005, 1034, 1062, 1089, 1115, 1140, 1164, 1187, 1209, 1230, 1250, 1269, 1287, 1304, 1320, 1335, 1349, 1362, 1374, 1385, 1395, 1404, 1412, 1419, 1425, 1430, 1434, 1437, 1439]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266, 1302, 1339, 1376, 1414]
private theorem hMF_o4 : cFastB 74 74 35 311 74 74 = 1440 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1440 = 37 := by decide +kernel
private theorem hML_o4 : buildCMid 74 74 35 311 (nmin (237 + 1) 74) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1440 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 237 74 74 35 = (289440, 39479640, 13865430) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 174 74 74 35 80 158 0 = 890598 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 174 74 74 35 80 78 890598 = 7569815 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 174 74 74 35 78 0 7569815 = 14651135 := by decide +kernel
private theorem hTR_o4 : triRankFastB 174 237 74 74 35 = 14651135 := by
  apply triRankFastB_of_chunk
  rw [show 237 + 1 = 80 + 158 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 158 = 80 + 78 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 237 74 74 35 311 4 37 cML_o4 rIL_o4 1440 40 345 0 0 = (1282001, 10260675) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 237 74 74 35 311 4 37 cML_o4 rIL_o4 1440 40 305 1282001 10260675 = (8780181, 101570447) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 237 74 74 35 311 4 37 cML_o4 rIL_o4 1440 40 265 8780181 101570447 = (18687194, 385525985) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 237 74 74 35 311 4 37 cML_o4 rIL_o4 1440 40 225 18687194 385525985 = (26520089, 885739890) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 237 74 74 35 311 4 37 cML_o4 rIL_o4 1440 40 185 26520089 885739890 = (32051809, 1457198130) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 237 74 74 35 311 4 37 cML_o4 rIL_o4 1440 40 145 32051809 1457198130 = (35279678, 1915954555) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 237 74 74 35 311 4 37 cML_o4 rIL_o4 1440 40 105 35279678 1915954555 = (36372478, 2111197445) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 237 74 74 35 311 4 37 cML_o4 rIL_o4 1440 40 65 36372478 2111197445 = (36425178, 2122362745) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 237 74 74 35 311 4 37 cML_o4 rIL_o4 1440 40 25 36425178 2122362745 = (36425178, 2122362745) := by decide +kernel
private theorem hPK_o4_9 : pluckerChunk 237 74 74 35 311 4 37 cML_o4 rIL_o4 1440 25 0 36425178 2122362745 = (36425178, 2122362745) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 237 74 74 35 311 4 = (36425178, 2122362745) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 74 + 311 = 40 + 345 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 345 = 40 + 305 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 305 = 40 + 265 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 265 = 40 + 225 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 225 = 40 + 185 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 185 = 40 + 145 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 145 = 40 + 105 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 105 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_8]
  exact hPK_o4_9
private theorem row_o4_ok : rowCheck win22.lo win22.hi 1 (win22.ones 4) = true := by
  change rowCheck 3511 3549 1 ⟨174, 237, 74, 74, 35, 4, 124772⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win22.o5: S=186, D=253, w=81, t=81, u=37, g=5, A=53504
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 779, 817, 855, 893, 931, 969, 1007, 1044, 1080, 1115, 1149, 1182, 1214, 1245, 1275, 1304, 1332, 1359, 1385, 1410, 1434, 1457, 1479, 1500, 1520, 1539, 1557, 1574, 1590, 1605, 1619, 1632, 1644, 1655, 1665, 1674, 1682, 1689, 1695, 1700, 1704, 1707, 1709]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437, 1476, 1515, 1555, 1595, 1636, 1677]
private theorem hMF_o5 : cFastB 81 81 37 334 81 81 = 1710 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1710 = 41 := by decide +kernel
private theorem hML_o5 : buildCMid 81 81 37 334 (nmin (253 + 1) 81) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1710 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 253 81 81 37 = (365085, 53329200, 19094791) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 186 81 81 37 80 174 0 = 1027611 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 186 81 81 37 80 94 1027611 = 8540309 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 186 81 81 37 80 14 8540309 = 19598219 := by decide +kernel
private theorem hTR_o5_3 : triRankChunk 186 81 81 37 14 0 19598219 = 19696919 := by decide +kernel
private theorem hTR_o5 : triRankFastB 186 253 81 81 37 = 19696919 := by
  apply triRankFastB_of_chunk
  rw [show 253 + 1 = 80 + 174 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 174 = 80 + 94 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  rw [show 94 = 80 + 14 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_2]
  exact hTR_o5_3
private theorem hPK_o5_0 : pluckerChunk 253 81 81 37 334 5 41 cML_o5 rIL_o5 1710 40 375 0 0 = (1371251, 12343511) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 253 81 81 37 334 5 41 cML_o5 rIL_o5 1710 40 335 1371251 12343511 = (9564597, 118840096) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 253 81 81 37 334 5 41 cML_o5 rIL_o5 1710 40 295 9564597 118840096 = (22381741, 451020516) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 253 81 81 37 334 5 41 cML_o5 rIL_o5 1710 40 255 22381741 451020516 = (32903669, 1068807166) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 253 81 81 37 334 5 41 cML_o5 rIL_o5 1710 40 215 32903669 1068807166 = (40707549, 1833678946) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 253 81 81 37 334 5 41 cML_o5 rIL_o5 1710 40 175 40707549 1833678946 = (45775429, 2529285126) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 253 81 81 37 334 5 41 cML_o5 rIL_o5 1710 40 135 45775429 2529285126 = (48152370, 2945592753) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 253 81 81 37 334 5 41 cML_o5 rIL_o5 1710 40 95 48152370 2945592753 = (48568420, 3032911696) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 253 81 81 37 334 5 41 cML_o5 rIL_o5 1710 40 55 48568420 3032911696 = (48568420, 3032911696) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 253 81 81 37 334 5 41 cML_o5 rIL_o5 1710 40 15 48568420 3032911696 = (48568420, 3032911696) := by decide +kernel
private theorem hPK_o5_10 : pluckerChunk 253 81 81 37 334 5 41 cML_o5 rIL_o5 1710 15 0 48568420 3032911696 = (48568420, 3032911696) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 253 81 81 37 334 5 = (48568420, 3032911696) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 81 + 334 = 40 + 375 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 375 = 40 + 335 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 335 = 40 + 295 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 295 = 40 + 255 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 255 = 40 + 215 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 215 = 40 + 175 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 175 = 40 + 135 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 135 = 40 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 95 = 40 + 55 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  rw [show 55 = 40 + 15 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_9]
  exact hPK_o5_10
private theorem row_o5_ok : rowCheck win22.lo win22.hi 1 (win22.ones 5) = true := by
  change rowCheck 3511 3549 1 ⟨186, 253, 81, 81, 37, 5, 53504⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win22.o6: S=200, D=272, w=87, t=87, u=41, g=6, A=42602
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
private theorem row_o6_ok : rowCheck win22.lo win22.hi 1 (win22.ones 6) = true := by
  change rowCheck 3511 3549 1 ⟨200, 272, 87, 87, 41, 6, 42602⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win22.o7: S=214, D=291, w=93, t=93, u=44, g=7, A=41175
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1080, 1125, 1170, 1215, 1260, 1304, 1347, 1389, 1430, 1470, 1509, 1547, 1584, 1620, 1655, 1689, 1722, 1754, 1785, 1815, 1844, 1872, 1899, 1925, 1950, 1974, 1997, 2019, 2040, 2060, 2079, 2097, 2114, 2130, 2145, 2159, 2172, 2184, 2195, 2205, 2214, 2222, 2229, 2235, 2240, 2244, 2247, 2249]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852, 1896, 1941, 1986, 2032, 2078, 2125, 2172, 2220]
private theorem hMF_o7 : cFastB 93 93 44 384 93 93 = 2250 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 2250 = 47 := by decide +kernel
private theorem hML_o7 : buildCMid 93 93 44 384 (nmin (291 + 1) 93) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 2250 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 291 93 93 44 = (552375, 92789250, 33262935) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 214 93 93 44 80 212 0 = 1162744 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 214 93 93 44 80 132 1162744 = 9768725 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 214 93 93 44 80 52 9768725 = 29943218 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 214 93 93 44 52 0 29943218 = 34288050 := by decide +kernel
private theorem hTR_o7 : triRankFastB 214 291 93 93 44 = 34288050 := by
  apply triRankFastB_of_chunk
  rw [show 291 + 1 = 80 + 212 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 212 = 80 + 132 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 132 = 80 + 52 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 291 93 93 44 384 7 47 cML_o7 rIL_o7 2250 40 437 0 0 = (1585451, 17436417) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 291 93 93 44 384 7 47 cML_o7 rIL_o7 2250 40 397 1585451 17436417 = (11190991, 161192247) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 291 93 93 44 384 7 47 cML_o7 rIL_o7 2250 40 357 11190991 161192247 = (30387299, 608864548) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 291 93 93 44 384 7 47 cML_o7 rIL_o7 2250 40 317 30387299 608864548 = (47846401, 1498199276) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 291 93 93 44 384 7 47 cML_o7 rIL_o7 2250 40 277 47846401 1498199276 = (61828635, 2744075282) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 291 93 93 44 384 7 47 cML_o7 rIL_o7 2250 40 237 61828635 2744075282 = (72210995, 4080723582) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 291 93 93 44 384 7 47 cML_o7 rIL_o7 2250 40 197 72210995 4080723582 = (78993355, 5220160682) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 291 93 93 44 384 7 47 cML_o7 rIL_o7 2250 40 157 78993355 5220160682 = (82253286, 5891941988) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 291 93 93 44 384 7 47 cML_o7 rIL_o7 2250 40 117 82253286 5891941988 = (82926316, 6054826373) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 291 93 93 44 384 7 47 cML_o7 rIL_o7 2250 40 77 82926316 6054826373 = (82927715, 6055220084) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 291 93 93 44 384 7 47 cML_o7 rIL_o7 2250 40 37 82927715 6055220084 = (82927715, 6055220084) := by decide +kernel
private theorem hPK_o7_11 : pluckerChunk 291 93 93 44 384 7 47 cML_o7 rIL_o7 2250 37 0 82927715 6055220084 = (82927715, 6055220084) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 291 93 93 44 384 7 = (82927715, 6055220084) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 93 + 384 = 40 + 437 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 437 = 40 + 397 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 397 = 40 + 357 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 357 = 40 + 317 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 317 = 40 + 277 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 277 = 40 + 237 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 237 = 40 + 197 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 197 = 40 + 157 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 157 = 40 + 117 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 117 = 40 + 77 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  rw [show 77 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_10]
  exact hPK_o7_11
private theorem row_o7_ok : rowCheck win22.lo win22.hi 1 (win22.ones 7) = true := by
  change rowCheck 3511 3549 1 ⟨214, 291, 93, 93, 44, 7, 41175⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win22.o8: S=229, D=312, w=99, t=98, u=44, g=8, A=113511
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1080, 1125, 1170, 1215, 1260, 1305, 1350, 1395, 1440, 1485, 1530, 1574, 1617, 1659, 1700, 1740, 1779, 1817, 1854, 1890, 1925, 1959, 1992, 2024, 2055, 2085, 2114, 2142, 2169, 2195, 2220, 2244, 2267, 2289, 2310, 2330, 2349, 2367, 2384, 2400, 2415, 2429, 2442, 2454, 2465, 2475, 2484, 2492, 2499, 2505, 2510, 2514, 2517]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101, 2148, 2196, 2244, 2293, 2342, 2392, 2442, 2493]
private theorem hMF_o8 : cFastB 99 98 44 411 98 99 = 2519 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 2519 = 50 := by decide +kernel
private theorem hML_o8 : buildCMid 99 98 44 411 (nmin (312 + 1) 98) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 2519 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 312 99 98 44 = (663806, 119435943, 42372924) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 229 99 98 44 80 233 0 = 1169532 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 229 99 98 44 80 153 1169532 = 10037194 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 229 99 98 44 80 73 10037194 = 33032374 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 229 99 98 44 73 0 33032374 = 44028415 := by decide +kernel
private theorem hTR_o8 : triRankFastB 229 312 99 98 44 = 44028415 := by
  apply triRankFastB_of_chunk
  rw [show 312 + 1 = 80 + 233 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 233 = 80 + 153 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 153 = 80 + 73 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 312 99 98 44 411 8 50 cML_o8 rIL_o8 2519 40 470 0 0 = (1704451, 20446648) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 312 99 98 44 411 8 50 cML_o8 rIL_o8 2519 40 430 1704451 20446648 = (12092991, 186183018) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 312 99 98 44 411 8 50 cML_o8 rIL_o8 2519 40 390 12092991 186183018 = (34499657, 700597474) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 312 99 98 44 411 8 50 cML_o8 rIL_o8 2519 40 350 34499657 700597474 = (56191754, 1739016864) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 312 99 98 44 411 8 50 cML_o8 rIL_o8 2519 40 310 56191754 1739016864 = (74091071, 3260482777) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 312 99 98 44 411 8 50 cML_o8 rIL_o8 2519 40 270 74091071 3260482777 = (87962451, 4990408517) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 312 99 98 44 411 8 50 cML_o8 rIL_o8 2519 40 230 87962451 4990408517 = (97803431, 6606739057) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 312 99 98 44 411 8 50 cML_o8 rIL_o8 2519 40 190 97803431 6606739057 = (103617981, 7787936900) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 312 99 98 44 411 8 50 cML_o8 rIL_o8 2519 40 150 103617981 7787936900 = (105796971, 8312517973) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 312 99 98 44 411 8 50 cML_o8 rIL_o8 2519 40 110 105796971 8312517973 = (106000676, 8368744507) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 312 99 98 44 411 8 50 cML_o8 rIL_o8 2519 40 70 106000676 8368744507 = (106000676, 8368744507) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 312 99 98 44 411 8 50 cML_o8 rIL_o8 2519 40 30 106000676 8368744507 = (106000676, 8368744507) := by decide +kernel
private theorem hPK_o8_12 : pluckerChunk 312 99 98 44 411 8 50 cML_o8 rIL_o8 2519 30 0 106000676 8368744507 = (106000676, 8368744507) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 312 99 98 44 411 8 = (106000676, 8368744507) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 99 + 411 = 40 + 470 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 470 = 40 + 430 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 430 = 40 + 390 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 390 = 40 + 350 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 350 = 40 + 310 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 310 = 40 + 270 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 270 = 40 + 230 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 230 = 40 + 190 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 190 = 40 + 150 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 150 = 40 + 110 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 110 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_11]
  exact hPK_o8_12
private theorem row_o8_ok : rowCheck win22.lo win22.hi 1 (win22.ones 8) = true := by
  change rowCheck 3511 3549 1 ⟨229, 312, 99, 98, 44, 8, 113511⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win22.o9: S=195, D=265, w=86, t=86, u=41, g=1, A=751
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 945, 987, 1029, 1071, 1112, 1152, 1191, 1229, 1266, 1302, 1337, 1371, 1404, 1436, 1467, 1497, 1526, 1554, 1581, 1607, 1632, 1656, 1679, 1701, 1722, 1742, 1761, 1779, 1796, 1812, 1827, 1841, 1854, 1866, 1877, 1887, 1896, 1904, 1911, 1917, 1922, 1926, 1929, 1931]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222, 1257, 1293, 1329, 1366, 1403, 1441, 1479, 1518, 1557, 1597, 1637, 1678, 1719, 1761, 1803, 1846, 1889]
private theorem hMF_o9 : cFastB 86 86 41 351 86 86 = 1932 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1932 = 43 := by decide +kernel
private theorem hML_o9 : buildCMid 86 86 41 351 (nmin (265 + 1) 86) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1932 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 265 86 86 41 = (430836, 66036565, 23981685) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 195 86 86 41 80 186 0 = 1136731 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 195 86 86 41 80 106 1136731 = 9293626 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 195 86 86 41 80 26 9293626 = 23756046 := by decide +kernel
private theorem hTR_o9_3 : triRankChunk 195 86 86 41 26 0 23756046 = 24333441 := by decide +kernel
private theorem hTR_o9 : triRankFastB 195 265 86 86 41 = 24333441 := by
  apply triRankFastB_of_chunk
  rw [show 265 + 1 = 80 + 186 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 186 = 80 + 106 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  rw [show 106 = 80 + 26 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_2]
  exact hTR_o9_3
private theorem hPK_o9_0 : pluckerChunk 265 86 86 41 351 1 43 cML_o9 rIL_o9 1932 40 397 0 0 = (1466451, 7331931) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 265 86 86 41 351 1 43 cML_o9 rIL_o9 1932 40 357 1466451 7331931 = (10288991, 86560521) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 265 86 86 41 351 1 43 cML_o9 rIL_o9 1932 40 317 10288991 86560521 = (25980535, 369004286) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 265 86 86 41 351 1 43 cML_o9 rIL_o9 1932 40 277 25980535 369004286 = (39739735, 977830061) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 265 86 86 41 351 1 43 cML_o9 rIL_o9 1932 40 237 39739735 977830061 = (50538818, 1862717928) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 265 86 86 41 351 1 43 cML_o9 rIL_o9 1932 40 197 50538818 1862717928 = (58246938, 2798537568) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 265 86 86 41 351 1 43 cML_o9 rIL_o9 1932 40 157 58246938 2798537568 = (62866134, 3538437710) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 265 86 86 41 351 1 43 cML_o9 rIL_o9 1932 40 117 62866134 3538437710 = (64636944, 3887613297) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 265 86 86 41 351 1 43 cML_o9 rIL_o9 1932 40 77 64636944 3887613297 = (64800513, 3925419157) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 265 86 86 41 351 1 43 cML_o9 rIL_o9 1932 40 37 64800513 3925419157 = (64800513, 3925419157) := by decide +kernel
private theorem hPK_o9_10 : pluckerChunk 265 86 86 41 351 1 43 cML_o9 rIL_o9 1932 37 0 64800513 3925419157 = (64800513, 3925419157) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 265 86 86 41 351 1 = (64800513, 3925419157) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 86 + 351 = 40 + 397 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 397 = 40 + 357 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 357 = 40 + 317 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 317 = 40 + 277 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 277 = 40 + 237 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 237 = 40 + 197 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 197 = 40 + 157 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 157 = 40 + 117 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  rw [show 117 = 40 + 77 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_8]
  rw [show 77 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_9]
  exact hPK_o9_10
private theorem row_o9_ok : rowCheck win22.lo win22.hi 1 (win22.ones 9) = true := by
  change rowCheck 3511 3549 1 ⟨195, 265, 86, 86, 41, 1, 751⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win22.h0: S=34, D=46, w=14, t=14, u=6, g=1, A=68
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 48, 53, 57, 60, 62]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61]
private theorem hMF_h0 : cFastB 14 14 6 60 14 14 = 63 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 63 = 7 := by decide +kernel
private theorem hML_h0 : buildCMid 14 14 6 60 (nmin (46 + 1) 14) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 63 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 46 14 14 6 = (2520, 66444, 22288) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 34 14 14 6 47 0 0 = 25801 := by decide +kernel
private theorem hTR_h0 : triRankFastB 34 46 14 14 6 = 25801 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 46 14 14 6 60 1 7 cML_h0 rIL_h0 63 40 34 0 0 = (54646, 549047) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 46 14 14 6 60 1 7 cML_h0 rIL_h0 63 34 0 54646 549047 = (60549, 735725) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 46 14 14 6 60 1 = (60549, 735725) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 14 + 60 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  exact hPK_h0_1
private theorem row_h0_ok : rowCheck win22.lo win22.hi 2 (win22.h0) = true := by
  change rowCheck 3511 3549 2 ⟨34, 46, 14, 14, 6, 1, 68⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win22.h1: S=110, D=149, w=48, t=48, u=21, g=12, A=142
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 406, 426, 445, 463, 480, 496, 511, 525, 538, 550, 561, 571, 580, 588, 595, 601, 606, 610, 613, 615]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442, 468, 495, 522, 550, 578, 607]
private theorem hMF_h1 : cFastB 48 48 21 197 48 48 = 616 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 616 = 24 := by decide +kernel
private theorem hML_h1 : buildCMid 48 48 21 197 (nmin (149 + 1) 48) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 12 616 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 149 48 48 21 = (77616, 6681290, 2389618) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 110 48 48 21 80 70 0 = 664939 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 110 48 48 21 70 0 664939 = 2496874 := by decide +kernel
private theorem hTR_h1 : triRankFastB 110 149 48 48 21 = 2496874 := by
  apply triRankFastB_of_chunk
  rw [show 149 + 1 = 80 + 70 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  exact hTR_h1_1
private theorem hPK_h1_0 : pluckerChunk 149 48 48 21 197 12 24 cML_h1 rIL_h1 616 40 205 0 0 = (710801, 11392939) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 149 48 48 21 197 12 24 cML_h1 rIL_h1 616 40 165 710801 11392939 = (3010121, 78367977) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 149 48 48 21 197 12 24 cML_h1 rIL_h1 616 40 125 3010121 78367977 = (4432801, 172673217) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 149 48 48 21 197 12 24 cML_h1 rIL_h1 616 40 85 4432801 172673217 = (4886876, 219235661) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 149 48 48 21 197 12 24 cML_h1 rIL_h1 616 40 45 4886876 219235661 = (4891956, 219924981) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 149 48 48 21 197 12 24 cML_h1 rIL_h1 616 40 5 4891956 219924981 = (4891956, 219924981) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 149 48 48 21 197 12 24 cML_h1 rIL_h1 616 5 0 4891956 219924981 = (4891956, 219924981) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 149 48 48 21 197 12 = (4891956, 219924981) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 48 + 197 = 40 + 205 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 205 = 40 + 165 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 165 = 40 + 125 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 125 = 40 + 85 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 85 = 40 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 45 = 40 + 5 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  exact hPK_h1_6
private theorem row_h1_ok : rowCheck win22.lo win22.hi 2 (win22.h1) = true := by
  change rowCheck 3511 3549 2 ⟨110, 149, 48, 48, 21, 12, 142⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win22_ok : windowCheck win22 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
