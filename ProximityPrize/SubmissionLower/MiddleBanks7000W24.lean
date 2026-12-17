import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win24.o0: S=111, D=151, w=48, t=48, u=22, g=0, A=95450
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
private theorem row_o0_ok : rowCheck win24.lo win24.hi 1 (win24.ones 0) = true := by
  change rowCheck 3570 3578 1 ⟨111, 151, 48, 48, 22, 0, 95450⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win24.o1: S=127, D=173, w=55, t=55, u=26, g=1, A=112136
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 485, 510, 534, 557, 579, 600, 620, 639, 657, 674, 690, 705, 719, 732, 744, 755, 765, 774, 782, 789, 795, 800, 804, 807, 809]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809]
private theorem hMF_o1 : cFastB 55 55 26 228 55 55 = 810 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 810 = 28 := by decide +kernel
private theorem hML_o1 : buildCMid 55 55 26 228 (nmin (173 + 1) 55) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 810 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 173 55 55 26 = (118665, 11841255, 4216176) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 127 55 55 26 80 94 0 = 723764 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 127 55 55 26 80 14 723764 = 4312690 := by decide +kernel
private theorem hTR_o1_2 : triRankChunk 127 55 55 26 14 0 4312690 = 4378350 := by decide +kernel
private theorem hTR_o1 : triRankFastB 127 173 55 55 26 = 4378350 := by
  apply triRankFastB_of_chunk
  rw [show 173 + 1 = 80 + 94 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  rw [show 94 = 80 + 14 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_1]
  exact hTR_o1_2
private theorem hPK_o1_0 : pluckerChunk 173 55 55 26 228 1 28 cML_o1 rIL_o1 810 40 243 0 0 = (919051, 4609743) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 173 55 55 26 228 1 28 cML_o1 rIL_o1 810 40 203 919051 4609743 = (4902738, 51334613) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 173 55 55 26 228 1 28 cML_o1 rIL_o1 810 40 163 4902738 51334613 = (8361342, 184357791) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 173 55 55 26 228 1 28 cML_o1 rIL_o1 810 40 123 8361342 184357791 = (10537182, 352016811) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 173 55 55 26 228 1 28 cML_o1 rIL_o1 810 40 83 10537182 352016811 = (11434963, 454498148) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 173 55 55 26 228 1 28 cML_o1 rIL_o1 810 40 43 11434963 454498148 = (11509128, 465301764) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 173 55 55 26 228 1 28 cML_o1 rIL_o1 810 40 3 11509128 465301764 = (11509128, 465301764) := by decide +kernel
private theorem hPK_o1_7 : pluckerChunk 173 55 55 26 228 1 28 cML_o1 rIL_o1 810 3 0 11509128 465301764 = (11509128, 465301764) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 173 55 55 26 228 1 = (11509128, 465301764) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 55 + 228 = 40 + 243 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 243 = 40 + 203 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 203 = 40 + 163 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 163 = 40 + 123 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 123 = 40 + 83 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 83 = 40 + 43 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  rw [show 43 = 40 + 3 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_6]
  exact hPK_o1_7
private theorem row_o1_ok : rowCheck win24.lo win24.hi 1 (win24.ones 1) = true := by
  change rowCheck 3570 3578 1 ⟨127, 173, 55, 55, 26, 1, 112136⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win24.o2: S=143, D=194, w=62, t=62, u=29, g=2, A=57924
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
private theorem row_o2_ok : rowCheck win24.lo win24.hi 1 (win24.ones 2) = true := by
  change rowCheck 3570 3578 1 ⟨143, 194, 62, 62, 29, 2, 57924⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win24.o3: S=166, D=226, w=72, t=72, u=34, g=3, A=4397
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
private theorem row_o3_ok : rowCheck win24.lo win24.hi 1 (win24.ones 3) = true := by
  change rowCheck 3570 3578 1 ⟨166, 226, 72, 72, 34, 3, 4397⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win24.o4: S=173, D=235, w=75, t=74, u=34, g=4, A=108849
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 735, 770, 805, 840, 875, 909, 942, 974, 1005, 1035, 1064, 1092, 1119, 1145, 1170, 1194, 1217, 1239, 1260, 1280, 1299, 1317, 1334, 1350, 1365, 1379, 1392, 1404, 1415, 1425, 1434, 1442, 1449, 1455, 1460, 1464, 1467]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266, 1302, 1339, 1376, 1414, 1452]
private theorem hMF_o4 : cFastB 75 74 34 310 74 75 = 1469 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1469 = 38 := by decide +kernel
private theorem hML_o4 : buildCMid 75 74 34 310 (nmin (235 + 1) 74) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1469 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 235 75 74 34 = (291634, 39549160, 14107555) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 173 75 74 34 80 156 0 = 959635 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 173 75 74 34 80 76 959635 = 7886881 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 173 75 74 34 76 0 7886881 = 14677203 := by decide +kernel
private theorem hTR_o4 : triRankFastB 173 235 75 74 34 = 14677203 := by
  apply triRankFastB_of_chunk
  rw [show 235 + 1 = 80 + 156 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 156 = 80 + 76 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 235 75 74 34 310 4 38 cML_o4 rIL_o4 1469 40 345 0 0 = (1270101, 10165797) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 235 75 74 34 310 4 38 cML_o4 rIL_o4 1469 40 305 1270101 10165797 = (8713576, 100564904) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 235 75 74 34 310 4 38 cML_o4 rIL_o4 1469 40 265 8713576 100564904 = (18708622, 381649869) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 235 75 74 34 310 4 38 cML_o4 rIL_o4 1469 40 225 18708622 381649869 = (26609766, 878670992) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 235 75 74 34 310 4 38 cML_o4 rIL_o4 1469 40 185 26609766 878670992 = (32164426, 1446987492) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 235 75 74 34 310 4 38 cML_o4 rIL_o4 1469 40 145 32164426 1446987492 = (35369081, 1899111170) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 235 75 74 34 310 4 38 cML_o4 rIL_o4 1469 40 105 35369081 1899111170 = (36419661, 2085646666) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 235 75 74 34 310 4 38 cML_o4 rIL_o4 1469 40 65 36419661 2085646666 = (36464051, 2095011256) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 235 75 74 34 310 4 38 cML_o4 rIL_o4 1469 40 25 36464051 2095011256 = (36464051, 2095011256) := by decide +kernel
private theorem hPK_o4_9 : pluckerChunk 235 75 74 34 310 4 38 cML_o4 rIL_o4 1469 25 0 36464051 2095011256 = (36464051, 2095011256) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 235 75 74 34 310 4 = (36464051, 2095011256) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 75 + 310 = 40 + 345 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 345 = 40 + 305 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 305 = 40 + 265 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 265 = 40 + 225 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 225 = 40 + 185 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 185 = 40 + 145 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 145 = 40 + 105 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 105 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_8]
  exact hPK_o4_9
private theorem row_o4_ok : rowCheck win24.lo win24.hi 1 (win24.ones 4) = true := by
  change rowCheck 3570 3578 1 ⟨173, 235, 75, 74, 34, 4, 108849⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win24.o5: S=187, D=254, w=81, t=80, u=37, g=5, A=247408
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
private theorem row_o5_ok : rowCheck win24.lo win24.hi 1 (win24.ones 5) = true := by
  change rowCheck 3570 3578 1 ⟨187, 254, 81, 80, 37, 5, 247408⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win24.o6: S=200, D=272, w=87, t=87, u=41, g=6, A=97894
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
private theorem row_o6_ok : rowCheck win24.lo win24.hi 1 (win24.ones 6) = true := by
  change rowCheck 3570 3578 1 ⟨200, 272, 87, 87, 41, 6, 97894⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win24.o7: S=214, D=291, w=93, t=93, u=44, g=7, A=91830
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
private theorem row_o7_ok : rowCheck win24.lo win24.hi 1 (win24.ones 7) = true := by
  change rowCheck 3570 3578 1 ⟨214, 291, 93, 93, 44, 7, 91830⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win24.o8: S=229, D=311, w=100, t=100, u=44, g=8, A=148064
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1080, 1125, 1170, 1215, 1260, 1305, 1350, 1395, 1440, 1485, 1530, 1575, 1619, 1662, 1704, 1745, 1785, 1824, 1862, 1899, 1935, 1970, 2004, 2037, 2069, 2100, 2130, 2159, 2187, 2214, 2240, 2265, 2289, 2312, 2334, 2355, 2375, 2394, 2412, 2429, 2445, 2460, 2474, 2487, 2499, 2510, 2520, 2529, 2537, 2544, 2550, 2555, 2559, 2562, 2564]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101, 2148, 2196, 2244, 2293, 2342, 2392, 2442, 2493, 2544]
private theorem hMF_o8 : cFastB 100 100 44 411 100 100 = 2565 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 2565 = 50 := by decide +kernel
private theorem hML_o8 : buildCMid 100 100 44 411 (nmin (311 + 1) 100) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 2565 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 311 100 100 44 = (672030, 120737970, 43282110) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 229 100 100 44 80 232 0 = 1263748 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 229 100 100 44 80 152 1263748 = 10473261 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 229 100 100 44 80 72 10473261 = 33979196 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 229 100 100 44 72 0 33979196 = 44661111 := by decide +kernel
private theorem hTR_o8 : triRankFastB 229 311 100 100 44 = 44661111 := by
  apply triRankFastB_of_chunk
  rw [show 311 + 1 = 80 + 232 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 232 = 80 + 152 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 152 = 80 + 72 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 311 100 100 44 411 8 50 cML_o8 rIL_o8 2565 40 471 0 0 = (1698501, 20375409) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 311 100 100 44 411 8 50 cML_o8 rIL_o8 2565 40 431 1698501 20375409 = (12047891, 185493029) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 311 100 100 44 411 8 50 cML_o8 rIL_o8 2565 40 391 12047891 185493029 = (34577351, 698122405) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 311 100 100 44 411 8 50 cML_o8 rIL_o8 2565 40 351 34577351 698122405 = (56593814, 1734717660) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 311 100 100 44 411 8 50 cML_o8 rIL_o8 2565 40 311 56593814 1734717660 = (74775434, 3260508522) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 311 100 100 44 411 8 50 cML_o8 rIL_o8 2565 40 271 74775434 3260508522 = (88856934, 5001140222) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 311 100 100 44 411 8 50 cML_o8 rIL_o8 2565 40 231 88856934 5001140222 = (98834434, 6628883922) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 311 100 100 44 411 8 50 cML_o8 rIL_o8 2565 40 191 98834434 6628883922 = (104712944, 7816542478) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 311 100 100 44 411 8 50 cML_o8 rIL_o8 2565 40 151 104712944 7816542478 = (106906884, 8342347488) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 311 100 100 44 411 8 50 cML_o8 rIL_o8 2565 40 111 106906884 8342347488 = (107110339, 8398302119) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 311 100 100 44 411 8 50 cML_o8 rIL_o8 2565 40 71 107110339 8398302119 = (107110339, 8398302119) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 311 100 100 44 411 8 50 cML_o8 rIL_o8 2565 40 31 107110339 8398302119 = (107110339, 8398302119) := by decide +kernel
private theorem hPK_o8_12 : pluckerChunk 311 100 100 44 411 8 50 cML_o8 rIL_o8 2565 31 0 107110339 8398302119 = (107110339, 8398302119) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 311 100 100 44 411 8 = (107110339, 8398302119) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 100 + 411 = 40 + 471 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 471 = 40 + 431 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 431 = 40 + 391 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 391 = 40 + 351 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 351 = 40 + 311 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 311 = 40 + 271 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 271 = 40 + 231 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 231 = 40 + 191 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 191 = 40 + 151 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 151 = 40 + 111 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 111 = 40 + 71 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  rw [show 71 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_11]
  exact hPK_o8_12
private theorem row_o8_ok : rowCheck win24.lo win24.hi 1 (win24.ones 8) = true := by
  change rowCheck 3570 3578 1 ⟨229, 311, 100, 100, 44, 8, 148064⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win24.o9: S=195, D=265, w=86, t=86, u=41, g=1, A=759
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
private theorem row_o9_ok : rowCheck win24.lo win24.hi 1 (win24.ones 9) = true := by
  change rowCheck 3570 3578 1 ⟨195, 265, 86, 86, 41, 1, 759⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win24.h0: S=33, D=45, w=13, t=13, u=6, g=1, A=71
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 41, 46, 50, 53, 55]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53]
private theorem hMF_h0 : cFastB 13 13 6 58 13 13 = 56 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 56 = 7 := by decide +kernel
private theorem hML_h0 : buildCMid 13 13 6 58 (nmin (45 + 1) 13) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 56 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 45 13 13 6 = (2212, 56700, 18284) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 33 13 13 6 46 0 0 = 21952 := by decide +kernel
private theorem hTR_h0 : triRankFastB 33 45 13 13 6 = 21952 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 45 13 13 6 58 1 7 cML_h0 rIL_h0 56 40 31 0 0 = (47510, 491651) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 45 13 13 6 58 1 7 cML_h0 rIL_h0 56 31 0 47510 491651 = (51623, 623879) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 45 13 13 6 58 1 = (51623, 623879) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 13 + 58 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  exact hPK_h0_1
private theorem row_h0_ok : rowCheck win24.lo win24.hi 2 (win24.h0) = true := by
  change rowCheck 3570 3578 2 ⟨33, 45, 13, 13, 6, 1, 71⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win24.h1: S=108, D=146, w=48, t=48, u=23, g=12, A=142
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 371, 393, 414, 434, 453, 471, 488, 504, 519, 533, 546, 558, 569, 579, 588, 596, 603, 609, 614, 618, 621, 623]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442, 468, 495, 522, 550, 578, 607]
private theorem hMF_h1 : cFastB 48 48 23 194 48 48 = 624 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 624 = 24 := by decide +kernel
private theorem hML_h1 : buildCMid 48 48 23 194 (nmin (146 + 1) 48) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 12 624 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 146 48 48 23 = (76752, 6491420, 2376796) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 108 48 48 23 80 67 0 = 699167 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 108 48 48 23 67 0 699167 = 2422149 := by decide +kernel
private theorem hTR_h1 : triRankFastB 108 146 48 48 23 = 2422149 := by
  apply triRankFastB_of_chunk
  rw [show 146 + 1 = 80 + 67 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  exact hTR_h1_1
private theorem hPK_h1_0 : pluckerChunk 146 48 48 23 194 12 24 cML_h1 rIL_h1 624 40 202 0 0 = (692951, 11107822) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 146 48 48 23 194 12 24 cML_h1 rIL_h1 624 40 162 692951 11107822 = (2948588, 76480104) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 146 48 48 23 194 12 24 cML_h1 rIL_h1 624 40 122 2948588 76480104 = (4318948, 166920824) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 146 48 48 23 194 12 24 cML_h1 rIL_h1 624 40 82 4318948 166920824 = (4718104, 207526736) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 146 48 48 23 194 12 24 cML_h1 rIL_h1 624 40 42 4718104 207526736 = (4720158, 207805376) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 146 48 48 23 194 12 24 cML_h1 rIL_h1 624 40 2 4720158 207805376 = (4720158, 207805376) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 146 48 48 23 194 12 24 cML_h1 rIL_h1 624 2 0 4720158 207805376 = (4720158, 207805376) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 146 48 48 23 194 12 = (4720158, 207805376) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 48 + 194 = 40 + 202 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 202 = 40 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 162 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  exact hPK_h1_6
private theorem row_h1_ok : rowCheck win24.lo win24.hi 2 (win24.h1) = true := by
  change rowCheck 3570 3578 2 ⟨108, 146, 48, 48, 23, 12, 142⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win24_ok : windowCheck win24 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
