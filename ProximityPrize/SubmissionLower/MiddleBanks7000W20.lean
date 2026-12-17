import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win20.o0: S=111, D=151, w=48, t=48, u=22, g=0, A=91539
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
private theorem row_o0_ok : rowCheck win20.lo win20.hi 1 (win20.ones 0) = true := by
  change rowCheck 3376 3450 1 ⟨111, 151, 48, 48, 22, 0, 91539⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win20.o1: S=127, D=173, w=55, t=55, u=25, g=1, A=45077
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 506, 530, 553, 575, 596, 616, 635, 653, 670, 686, 701, 715, 728, 740, 751, 761, 770, 778, 785, 791, 796, 800, 803, 805]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781]
private theorem hMF_o1 : cFastB 55 55 25 228 55 55 = 806 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 806 = 28 := by decide +kernel
private theorem hML_o1 : buildCMid 55 55 25 228 (nmin (173 + 1) 55) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 806 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 173 55 55 25 = (118079, 11782511, 4184830) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 127 55 55 25 80 94 0 = 720106 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 127 55 55 25 80 14 720106 = 4291274 := by decide +kernel
private theorem hTR_o1_2 : triRankChunk 127 55 55 25 14 0 4291274 = 4356934 := by decide +kernel
private theorem hTR_o1 : triRankFastB 127 173 55 55 25 = 4356934 := by
  apply triRankFastB_of_chunk
  rw [show 173 + 1 = 80 + 94 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  rw [show 94 = 80 + 14 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_1]
  exact hTR_o1_2
private theorem hPK_o1_0 : pluckerChunk 173 55 55 25 228 1 28 cML_o1 rIL_o1 806 40 243 0 0 = (919051, 4609743) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 173 55 55 25 228 1 28 cML_o1 rIL_o1 806 40 203 919051 4609743 = (4887222, 51321740) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 173 55 55 25 228 1 28 cML_o1 rIL_o1 806 40 163 4887222 51321740 = (8325743, 183916233) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 173 55 55 25 228 1 28 cML_o1 rIL_o1 806 40 123 8325743 183916233 = (10487863, 350736373) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 173 55 55 25 228 1 28 cML_o1 rIL_o1 806 40 83 10487863 350736373 = (11378324, 452475267) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 173 55 55 25 228 1 28 cML_o1 rIL_o1 806 40 43 11378324 452475267 = (11451163, 463094897) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 173 55 55 25 228 1 28 cML_o1 rIL_o1 806 40 3 11451163 463094897 = (11451163, 463094897) := by decide +kernel
private theorem hPK_o1_7 : pluckerChunk 173 55 55 25 228 1 28 cML_o1 rIL_o1 806 3 0 11451163 463094897 = (11451163, 463094897) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 173 55 55 25 228 1 = (11451163, 463094897) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 55 + 228 = 40 + 243 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 243 = 40 + 203 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 203 = 40 + 163 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 163 = 40 + 123 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 123 = 40 + 83 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 83 = 40 + 43 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  rw [show 43 = 40 + 3 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_6]
  exact hPK_o1_7
private theorem row_o1_ok : rowCheck win20.lo win20.hi 1 (win20.ones 1) = true := by
  change rowCheck 3376 3450 1 ⟨127, 173, 55, 55, 25, 1, 45077⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win20.o2: S=143, D=194, w=62, t=62, u=29, g=2, A=22538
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
private theorem row_o2_ok : rowCheck win20.lo win20.hi 1 (win20.ones 2) = true := by
  change rowCheck 3376 3450 1 ⟨143, 194, 62, 62, 29, 2, 22538⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win20.o3: S=166, D=226, w=72, t=72, u=34, g=3, A=3558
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
private theorem row_o3_ok : rowCheck win20.lo win20.hi 1 (win20.ones 3) = true := by
  change rowCheck 3376 3450 1 ⟨166, 226, 72, 72, 34, 3, 3558⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win20.o4: S=170, D=231, w=74, t=74, u=34, g=4, A=55075
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 735, 770, 805, 840, 874, 907, 939, 970, 1000, 1029, 1057, 1084, 1110, 1135, 1159, 1182, 1204, 1225, 1245, 1264, 1282, 1299, 1315, 1330, 1344, 1357, 1369, 1380, 1390, 1399, 1407, 1414, 1420, 1425, 1429, 1432, 1434]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266, 1302, 1339, 1376, 1414]
private theorem hMF_o4 : cFastB 74 74 34 305 74 74 = 1435 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1435 = 37 := by decide +kernel
private theorem hML_o4 : buildCMid 74 74 34 305 (nmin (231 + 1) 74) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1435 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 231 74 74 34 = (279825, 37322915, 13370980) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 170 74 74 34 80 152 0 = 958274 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 170 74 74 34 80 72 958274 = 7822529 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 170 74 74 34 72 0 7822529 = 13822655 := by decide +kernel
private theorem hTR_o4 : triRankFastB 170 231 74 74 34 = 13822655 := by
  apply triRankFastB_of_chunk
  rw [show 231 + 1 = 80 + 152 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 152 = 80 + 72 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 231 74 74 34 305 4 37 cML_o4 rIL_o4 1435 40 339 0 0 = (1246301, 9976041) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 231 74 74 34 305 4 37 cML_o4 rIL_o4 1435 40 299 1246301 9976041 = (8505431, 98509140) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 231 74 74 34 305 4 37 cML_o4 rIL_o4 1435 40 259 8505431 98509140 = (18029056, 372167853) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 231 74 74 34 305 4 37 cML_o4 rIL_o4 1435 40 219 18029056 372167853 = (25485494, 848623352) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 231 74 74 34 305 4 37 cML_o4 rIL_o4 1435 40 179 25485494 848623352 = (30648714, 1381929312) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 231 74 74 34 305 4 37 cML_o4 rIL_o4 1435 40 139 30648714 1381929312 = (33517509, 1788992495) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 231 74 74 34 305 4 37 cML_o4 rIL_o4 1435 40 99 33517509 1788992495 = (34350009, 1937102938) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 231 74 74 34 305 4 37 cML_o4 rIL_o4 1435 40 59 34350009 1937102938 = (34368720, 1941067104) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 231 74 74 34 305 4 37 cML_o4 rIL_o4 1435 40 19 34368720 1941067104 = (34368720, 1941067104) := by decide +kernel
private theorem hPK_o4_9 : pluckerChunk 231 74 74 34 305 4 37 cML_o4 rIL_o4 1435 19 0 34368720 1941067104 = (34368720, 1941067104) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 231 74 74 34 305 4 = (34368720, 1941067104) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 74 + 305 = 40 + 339 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 339 = 40 + 299 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 299 = 40 + 259 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 259 = 40 + 219 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 219 = 40 + 179 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 179 = 40 + 139 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 139 = 40 + 99 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 99 = 40 + 59 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  rw [show 59 = 40 + 19 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_8]
  exact hPK_o4_9
private theorem row_o4_ok : rowCheck win20.lo win20.hi 1 (win20.ones 4) = true := by
  change rowCheck 3376 3450 1 ⟨170, 231, 74, 74, 34, 4, 55075⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win20.o5: S=183, D=249, w=80, t=80, u=37, g=5, A=73856
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 779, 817, 855, 893, 931, 969, 1006, 1042, 1077, 1111, 1144, 1176, 1207, 1237, 1266, 1294, 1321, 1347, 1372, 1396, 1419, 1441, 1462, 1482, 1501, 1519, 1536, 1552, 1567, 1581, 1594, 1606, 1617, 1627, 1636, 1644, 1651, 1657, 1662, 1666, 1669, 1671]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437, 1476, 1515, 1555, 1595, 1636]
private theorem hMF_o5 : cFastB 80 80 37 329 80 80 = 1672 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1672 = 40 := by decide +kernel
private theorem hML_o5 : buildCMid 80 80 37 329 (nmin (249 + 1) 80) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1672 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 249 80 80 37 = (351120, 50501506, 18150662) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 183 80 80 37 80 170 0 = 1025168 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 183 80 80 37 80 90 1025168 = 8477343 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 183 80 80 37 80 10 8477343 = 18580502 := by decide +kernel
private theorem hTR_o5_3 : triRankChunk 183 80 80 37 10 0 18580502 = 18619277 := by decide +kernel
private theorem hTR_o5 : triRankFastB 183 249 80 80 37 = 18619277 := by
  apply triRankFastB_of_chunk
  rw [show 249 + 1 = 80 + 170 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 170 = 80 + 90 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  rw [show 90 = 80 + 10 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_2]
  exact hTR_o5_3
private theorem hPK_o5_0 : pluckerChunk 249 80 80 37 329 5 40 cML_o5 rIL_o5 1672 40 369 0 0 = (1347451, 12129955) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 249 80 80 37 329 5 40 cML_o5 rIL_o5 1672 40 329 1347451 12129955 = (9384249, 116621340) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 249 80 80 37 329 5 40 cML_o5 rIL_o5 1672 40 289 9384249 116621340 = (21650359, 441071214) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 249 80 80 37 329 5 40 cML_o5 rIL_o5 1672 40 249 21650359 441071214 = (31634741, 1037274833) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 249 80 80 37 329 5 40 cML_o5 rIL_o5 1672 40 209 31634741 1037274833 = (38957741, 1762652353) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 249 80 80 37 329 5 40 cML_o5 rIL_o5 1672 40 169 38957741 1762652353 = (43605541, 2405069873) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 249 80 80 37 329 5 40 cML_o5 rIL_o5 1672 40 129 43605541 2405069873 = (45647157, 2764075115) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 249 80 80 37 329 5 40 cML_o5 rIL_o5 1672 40 89 45647157 2764075115 = (45931416, 2823758100) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 249 80 80 37 329 5 40 cML_o5 rIL_o5 1672 40 49 45931416 2823758100 = (45931416, 2823758100) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 249 80 80 37 329 5 40 cML_o5 rIL_o5 1672 40 9 45931416 2823758100 = (45931416, 2823758100) := by decide +kernel
private theorem hPK_o5_10 : pluckerChunk 249 80 80 37 329 5 40 cML_o5 rIL_o5 1672 9 0 45931416 2823758100 = (45931416, 2823758100) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 249 80 80 37 329 5 = (45931416, 2823758100) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 80 + 329 = 40 + 369 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 369 = 40 + 329 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 329 = 40 + 289 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 289 = 40 + 249 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 249 = 40 + 209 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 209 = 40 + 169 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 169 = 40 + 129 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 129 = 40 + 89 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 89 = 40 + 49 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  rw [show 49 = 40 + 9 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_9]
  exact hPK_o5_10
private theorem row_o5_ok : rowCheck win20.lo win20.hi 1 (win20.ones 5) = true := by
  change rowCheck 3376 3450 1 ⟨183, 249, 80, 80, 37, 5, 73856⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win20.o6: S=200, D=272, w=87, t=87, u=41, g=6, A=14202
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
private theorem row_o6_ok : rowCheck win20.lo win20.hi 1 (win20.ones 6) = true := by
  change rowCheck 3376 3450 1 ⟨200, 272, 87, 87, 41, 6, 14202⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win20.o7: S=211, D=287, w=91, t=91, u=43, g=7, A=99059
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1034, 1078, 1122, 1166, 1210, 1253, 1295, 1336, 1376, 1415, 1453, 1490, 1526, 1561, 1595, 1628, 1660, 1691, 1721, 1750, 1778, 1805, 1831, 1856, 1880, 1903, 1925, 1946, 1966, 1985, 2003, 2020, 2036, 2051, 2065, 2078, 2090, 2101, 2111, 2120, 2128, 2135, 2141, 2146, 2150, 2153, 2155]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852, 1896, 1941, 1986, 2032, 2078, 2125]
private theorem hMF_o7 : cFastB 91 91 43 378 91 91 = 2156 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 2156 = 46 := by decide +kernel
private theorem hML_o7 : buildCMid 91 91 43 378 (nmin (287 + 1) 91) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 2156 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 287 91 91 43 = (522830, 86531060, 30809680) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 211 91 91 43 80 208 0 = 1112326 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 211 91 91 43 80 128 1112326 = 9455546 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 211 91 91 43 80 48 9455546 = 28592956 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 211 91 91 43 48 0 28592956 = 32034361 := by decide +kernel
private theorem hTR_o7 : triRankFastB 211 287 91 91 43 = 32034361 := by
  apply triRankFastB_of_chunk
  rw [show 287 + 1 = 80 + 208 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 208 = 80 + 128 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 128 = 80 + 48 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 287 91 91 43 378 7 46 cML_o7 rIL_o7 2156 40 429 0 0 = (1561651, 17175261) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 287 91 91 43 378 7 46 cML_o7 rIL_o7 2156 40 389 1561651 17175261 = (11010591, 158612691) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 287 91 91 43 378 7 46 cML_o7 rIL_o7 2156 40 349 11010591 158612691 = (29295234, 597403430) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 287 91 91 43 378 7 46 cML_o7 rIL_o7 2156 40 309 29295234 597403430 = (45598934, 1458573053) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 287 91 91 43 378 7 46 cML_o7 rIL_o7 2156 40 269 45598934 1458573053 = (58542049, 2641035000) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 287 91 91 43 378 7 46 cML_o7 rIL_o7 2156 40 229 58542049 2641035000 = (68035569, 3884433920) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 287 91 91 43 378 7 46 cML_o7 rIL_o7 2156 40 189 68035569 3884433920 = (74079489, 4912802440) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 287 91 91 43 378 7 46 cML_o7 rIL_o7 2156 40 149 74079489 4912802440 = (76787433, 5476025965) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 287 91 91 43 378 7 46 cML_o7 rIL_o7 2156 40 109 76787433 5476025965 = (77227903, 5583151217) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 287 91 91 43 378 7 46 cML_o7 rIL_o7 2156 40 69 77227903 5583151217 = (77227903, 5583151217) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 287 91 91 43 378 7 46 cML_o7 rIL_o7 2156 40 29 77227903 5583151217 = (77227903, 5583151217) := by decide +kernel
private theorem hPK_o7_11 : pluckerChunk 287 91 91 43 378 7 46 cML_o7 rIL_o7 2156 29 0 77227903 5583151217 = (77227903, 5583151217) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 287 91 91 43 378 7 = (77227903, 5583151217) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 91 + 378 = 40 + 429 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 429 = 40 + 389 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 389 = 40 + 349 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 349 = 40 + 309 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 309 = 40 + 269 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 269 = 40 + 229 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 229 = 40 + 189 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 189 = 40 + 149 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 149 = 40 + 109 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 109 = 40 + 69 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  rw [show 69 = 40 + 29 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_10]
  exact hPK_o7_11
private theorem row_o7_ok : rowCheck win20.lo win20.hi 1 (win20.ones 7) = true := by
  change rowCheck 3376 3450 1 ⟨211, 287, 91, 91, 43, 7, 99059⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win20.o8: S=224, D=305, w=97, t=96, u=44, g=8, A=267408
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1080, 1125, 1170, 1215, 1260, 1305, 1350, 1395, 1440, 1484, 1527, 1569, 1610, 1650, 1689, 1727, 1764, 1800, 1835, 1869, 1902, 1934, 1965, 1995, 2024, 2052, 2079, 2105, 2130, 2154, 2177, 2199, 2220, 2240, 2259, 2277, 2294, 2310, 2325, 2339, 2352, 2364, 2375, 2385, 2394, 2402, 2409, 2415, 2420, 2424, 2427]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101, 2148, 2196, 2244, 2293, 2342, 2392]
private theorem hMF_o8 : cFastB 97 96 44 402 96 97 = 2429 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 2429 = 49 := by decide +kernel
private theorem hML_o8 : buildCMid 97 96 44 402 (nmin (305 + 1) 96) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 2429 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 305 97 96 44 = (625516, 110054811, 39184342) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 224 97 96 44 80 226 0 = 1167626 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 224 97 96 44 80 146 1167626 = 9956148 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 224 97 96 44 80 66 9956148 = 32168788 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 224 97 96 44 66 0 32168788 = 40602296 := by decide +kernel
private theorem hTR_o8 : triRankFastB 224 305 97 96 44 = 40602296 := by
  apply triRankFastB_of_chunk
  rw [show 305 + 1 = 80 + 226 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 226 = 80 + 146 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 146 = 80 + 66 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 305 97 96 44 402 8 49 cML_o8 rIL_o8 2429 40 459 0 0 = (1662801, 19947975) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 305 97 96 44 402 8 49 cML_o8 rIL_o8 2429 40 419 1662801 19947975 = (11777291, 181353095) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 305 97 96 44 402 8 49 cML_o8 rIL_o8 2429 40 379 11777291 181353095 = (33093439, 680442018) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 305 97 96 44 402 8 49 cML_o8 rIL_o8 2429 40 339 33093439 680442018 = (53265668, 1678251871) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 305 97 96 44 402 8 49 cML_o8 rIL_o8 2429 40 299 53265668 1678251871 = (69735330, 3112581317) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 305 97 96 44 402 8 49 cML_o8 rIL_o8 2429 40 259 69735330 3112581317 = (82319470, 4708145057) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 305 97 96 44 402 8 49 cML_o8 rIL_o8 2429 40 219 82319470 4708145057 = (91017210, 6154158397) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 305 97 96 44 402 8 49 cML_o8 rIL_o8 2429 40 179 91017210 6154158397 = (95844220, 7143256846) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 305 97 96 44 402 8 49 cML_o8 rIL_o8 2429 40 139 95844220 7143256846 = (97370760, 7512842664) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 305 97 96 44 402 8 49 cML_o8 rIL_o8 2429 40 99 97370760 7512842664 = (97441730, 7532542806) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 305 97 96 44 402 8 49 cML_o8 rIL_o8 2429 40 59 97441730 7532542806 = (97441730, 7532542806) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 305 97 96 44 402 8 49 cML_o8 rIL_o8 2429 40 19 97441730 7532542806 = (97441730, 7532542806) := by decide +kernel
private theorem hPK_o8_12 : pluckerChunk 305 97 96 44 402 8 49 cML_o8 rIL_o8 2429 19 0 97441730 7532542806 = (97441730, 7532542806) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 305 97 96 44 402 8 = (97441730, 7532542806) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 97 + 402 = 40 + 459 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 459 = 40 + 419 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 419 = 40 + 379 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 379 = 40 + 339 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 339 = 40 + 299 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 299 = 40 + 259 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 259 = 40 + 219 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 219 = 40 + 179 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 179 = 40 + 139 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 139 = 40 + 99 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 99 = 40 + 59 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  rw [show 59 = 40 + 19 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_11]
  exact hPK_o8_12
private theorem row_o8_ok : rowCheck win20.lo win20.hi 1 (win20.ones 8) = true := by
  change rowCheck 3376 3450 1 ⟨224, 305, 97, 96, 44, 8, 267408⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win20.o9: S=193, D=263, w=84, t=84, u=41, g=1, A=749
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 945, 987, 1028, 1068, 1107, 1145, 1182, 1218, 1253, 1287, 1320, 1352, 1383, 1413, 1442, 1470, 1497, 1523, 1548, 1572, 1595, 1617, 1638, 1658, 1677, 1695, 1712, 1728, 1743, 1757, 1770, 1782, 1793, 1803, 1812, 1820, 1827, 1833, 1838, 1842, 1845, 1847]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222, 1257, 1293, 1329, 1366, 1403, 1441, 1479, 1518, 1557, 1597, 1637, 1678, 1719, 1761, 1803, 1846]
private theorem hMF_o9 : cFastB 84 84 41 347 84 84 = 1848 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1848 = 42 := by decide +kernel
private theorem hML_o9 : buildCMid 84 84 41 347 (nmin (263 + 1) 84) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1848 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 263 84 84 41 = (410256, 62279294, 22331806) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 193 84 84 41 80 184 0 = 1047720 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 193 84 84 41 80 104 1047720 = 8823287 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 193 84 84 41 80 24 8823287 = 22457491 := by decide +kernel
private theorem hTR_o9_3 : triRankChunk 193 84 84 41 24 0 22457491 = 22914441 := by decide +kernel
private theorem hTR_o9 : triRankFastB 193 263 84 84 41 = 22914441 := by
  apply triRankFastB_of_chunk
  rw [show 263 + 1 = 80 + 184 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 184 = 80 + 104 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  rw [show 104 = 80 + 24 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_2]
  exact hTR_o9_3
private theorem hPK_o9_0 : pluckerChunk 263 84 84 41 347 1 42 cML_o9 rIL_o9 1848 40 391 0 0 = (1454551, 7272753) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 263 84 84 41 347 1 42 cML_o9 rIL_o9 1848 40 351 1454551 7272753 = (10198791, 85811943) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 263 84 84 41 347 1 42 cML_o9 rIL_o9 1848 40 311 10198791 85811943 = (25160814, 364949402) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 263 84 84 41 347 1 42 cML_o9 rIL_o9 1848 40 271 25160814 364949402 = (38110038, 961172763) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 263 84 84 41 347 1 42 cML_o9 rIL_o9 1848 40 231 38110038 961172763 = (48196958, 1810536199) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 263 84 84 41 347 1 42 cML_o9 rIL_o9 1848 40 191 48196958 1810536199 = (55327118, 2692170239) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 263 84 84 41 347 1 42 cML_o9 rIL_o9 1848 40 151 55327118 2692170239 = (59503979, 3370184074) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 263 84 84 41 347 1 42 cML_o9 rIL_o9 1848 40 111 59503979 3370184074 = (61000049, 3668021333) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 263 84 84 41 347 1 42 cML_o9 rIL_o9 1848 40 71 61000049 3668021333 = (61104413, 3692324232) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 263 84 84 41 347 1 42 cML_o9 rIL_o9 1848 40 31 61104413 3692324232 = (61104413, 3692324232) := by decide +kernel
private theorem hPK_o9_10 : pluckerChunk 263 84 84 41 347 1 42 cML_o9 rIL_o9 1848 31 0 61104413 3692324232 = (61104413, 3692324232) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 263 84 84 41 347 1 = (61104413, 3692324232) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 84 + 347 = 40 + 391 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 391 = 40 + 351 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 351 = 40 + 311 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 311 = 40 + 271 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 271 = 40 + 231 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 231 = 40 + 191 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 191 = 40 + 151 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 151 = 40 + 111 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  rw [show 111 = 40 + 71 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_8]
  rw [show 71 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_9]
  exact hPK_o9_10
private theorem row_o9_ok : rowCheck win20.lo win20.hi 1 (win20.ones 9) = true := by
  change rowCheck 3376 3450 1 ⟨193, 263, 84, 84, 41, 1, 749⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win20.h0: S=36, D=49, w=14, t=14, u=6, g=1, A=69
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
private theorem row_h0_ok : rowCheck win20.lo win20.hi 2 (win20.h0) = true := by
  change rowCheck 3376 3450 2 ⟨36, 49, 14, 14, 6, 1, 69⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win20.h1: S=108, D=147, w=48, t=48, u=23, g=12, A=142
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
private theorem row_h1_ok : rowCheck win20.lo win20.hi 2 (win20.h1) = true := by
  change rowCheck 3376 3450 2 ⟨108, 147, 48, 48, 23, 12, 142⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win20_ok : windowCheck win20 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
