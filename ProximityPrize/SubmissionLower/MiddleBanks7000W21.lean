import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win21.o0: S=111, D=151, w=48, t=48, u=22, g=0, A=93367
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
private theorem row_o0_ok : rowCheck win21.lo win21.hi 1 (win21.ones 0) = true := by
  change rowCheck 3451 3510 1 ⟨111, 151, 48, 48, 22, 0, 93367⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win21.o1: S=127, D=173, w=55, t=55, u=25, g=1, A=104450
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
private theorem row_o1_ok : rowCheck win21.lo win21.hi 1 (win21.ones 1) = true := by
  change rowCheck 3451 3510 1 ⟨127, 173, 55, 55, 25, 1, 104450⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win21.o2: S=142, D=193, w=62, t=62, u=29, g=2, A=52225
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 614, 642, 669, 695, 720, 744, 767, 789, 810, 830, 849, 867, 884, 900, 915, 929, 942, 954, 965, 975, 984, 992, 999, 1005, 1010, 1014, 1017, 1019]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891, 921, 952, 983, 1015]
private theorem hMF_o2 : cFastB 62 62 29 255 62 62 = 1020 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 1020 = 31 := by decide +kernel
private theorem hML_o2 : buildCMid 62 62 29 255 (nmin (193 + 1) 62) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 1020 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 193 62 62 29 = (166260, 18533825, 6657555) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 142 62 62 29 80 114 0 = 826443 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 142 62 62 29 80 34 826443 = 6026905 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 142 62 62 29 34 0 6026905 = 6861875 := by decide +kernel
private theorem hTR_o2 : triRankFastB 142 193 62 62 29 = 6861875 := by
  apply triRankFastB_of_chunk
  rw [show 193 + 1 = 80 + 114 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 114 = 80 + 34 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 193 62 62 29 255 2 31 cML_o2 rIL_o2 1020 40 277 0 0 = (1032101, 6204035) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 193 62 62 29 255 2 31 cML_o2 rIL_o2 1020 40 237 1032101 6204035 = (6223856, 65774493) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 193 62 62 29 255 2 31 cML_o2 rIL_o2 1020 40 197 6223856 65774493 = (11441087, 244344251) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 193 62 62 29 255 2 31 cML_o2 rIL_o2 1020 40 157 11441087 244344251 = (15077127, 506597611) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 193 62 62 29 255 2 31 cML_o2 rIL_o2 1020 40 117 15077127 506597611 = (17081507, 728483730) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 193 62 62 29 255 2 31 cML_o2 rIL_o2 1020 40 77 17081507 728483730 = (17618927, 806905691) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 193 62 62 29 255 2 31 cML_o2 rIL_o2 1020 40 37 17618927 806905691 = (17624282, 807866571) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 193 62 62 29 255 2 31 cML_o2 rIL_o2 1020 37 0 17624282 807866571 = (17624282, 807866571) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 193 62 62 29 255 2 = (17624282, 807866571) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 62 + 255 = 40 + 277 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 277 = 40 + 237 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 237 = 40 + 197 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 197 = 40 + 157 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 157 = 40 + 117 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 117 = 40 + 77 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 77 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  exact hPK_o2_7
private theorem row_o2_ok : rowCheck win21.lo win21.hi 1 (win21.ones 2) = true := by
  change rowCheck 3451 3510 1 ⟨142, 193, 62, 62, 29, 2, 52225⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win21.o3: S=158, D=215, w=69, t=69, u=32, g=3, A=15520
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 726, 758, 789, 819, 848, 876, 903, 929, 954, 978, 1001, 1023, 1044, 1064, 1083, 1101, 1118, 1134, 1149, 1163, 1176, 1188, 1199, 1209, 1218, 1226, 1233, 1239, 1244, 1248, 1251, 1253]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138, 1172, 1207, 1242]
private theorem hMF_o3 : cFastB 69 69 32 284 69 69 = 1254 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 1254 = 35 := by decide +kernel
private theorem hML_o3 : buildCMid 69 69 32 284 (nmin (215 + 1) 69) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 1254 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 215 69 69 32 = (227601, 28260980, 10143265) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 158 69 69 32 80 136 0 = 898406 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 158 69 69 32 80 56 898406 = 7199407 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 158 69 69 32 56 0 7199407 = 10430030 := by decide +kernel
private theorem hTR_o3 : triRankFastB 158 215 69 69 32 = 10430030 := by
  apply triRankFastB_of_chunk
  rw [show 215 + 1 = 80 + 136 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 136 = 80 + 56 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 215 69 69 32 284 3 35 cML_o3 rIL_o3 1254 40 313 0 0 = (1157051, 8107405) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 215 69 69 32 284 3 35 cML_o3 rIL_o3 1254 40 273 1157051 8107405 = (7600326, 82794030) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 215 69 69 32 284 3 35 cML_o3 rIL_o3 1254 40 233 7600326 82794030 = (15145647, 313127697) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 215 69 69 32 284 3 35 cML_o3 rIL_o3 1254 40 193 15145647 313127697 = (20821385, 693121000) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 215 69 69 32 284 3 35 cML_o3 rIL_o3 1254 40 153 20821385 693121000 = (24491105, 1082747540) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 215 69 69 32 284 3 35 cML_o3 rIL_o3 1254 40 113 24491105 1082747540 = (26177891, 1325432963) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 215 69 69 32 284 3 35 cML_o3 rIL_o3 1254 40 73 26177891 1325432963 = (26426672, 1369546965) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 215 69 69 32 284 3 35 cML_o3 rIL_o3 1254 40 33 26426672 1369546965 = (26426672, 1369546965) := by decide +kernel
private theorem hPK_o3_8 : pluckerChunk 215 69 69 32 284 3 35 cML_o3 rIL_o3 1254 33 0 26426672 1369546965 = (26426672, 1369546965) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 215 69 69 32 284 3 = (26426672, 1369546965) := by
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
private theorem row_o3_ok : rowCheck win21.lo win21.hi 1 (win21.ones 3) = true := by
  change rowCheck 3451 3510 1 ⟨158, 215, 69, 69, 32, 3, 15520⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win21.o4: S=174, D=236, w=76, t=76, u=35, g=4, A=11694
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 738, 774, 810, 846, 882, 917, 951, 984, 1016, 1047, 1077, 1106, 1134, 1161, 1187, 1212, 1236, 1259, 1281, 1302, 1322, 1341, 1359, 1376, 1392, 1407, 1421, 1434, 1446, 1457, 1467, 1476, 1484, 1491, 1497, 1502, 1506, 1509, 1511]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266, 1302, 1339, 1376, 1414, 1452, 1491]
private theorem hMF_o4 : cFastB 76 76 35 312 76 76 = 1512 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1512 = 38 := by decide +kernel
private theorem hML_o4 : buildCMid 76 76 35 312 (nmin (236 + 1) 76) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1512 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 236 76 76 35 = (300888, 41029002, 14767746) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 174 76 76 35 80 157 0 = 1005705 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 174 76 76 35 80 77 1005705 = 8142852 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 174 76 76 35 77 0 8142852 = 15234762 := by decide +kernel
private theorem hTR_o4 : triRankFastB 174 236 76 76 35 = 15234762 := by
  apply triRankFastB_of_chunk
  rw [show 236 + 1 = 80 + 157 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 157 = 80 + 77 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 236 76 76 35 312 4 38 cML_o4 rIL_o4 1512 40 348 0 0 = (1276051, 10213236) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 236 76 76 35 312 4 38 cML_o4 rIL_o4 1512 40 308 1276051 10213236 = (8793705, 101093469) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 236 76 76 35 312 4 38 cML_o4 rIL_o4 1512 40 268 8793705 101093469 = (19156840, 384902317) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 236 76 76 35 312 4 38 cML_o4 rIL_o4 1512 40 228 19156840 384902317 = (27391675, 893002476) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 236 76 76 35 312 4 38 cML_o4 rIL_o4 1512 40 188 27391675 893002476 = (33213195, 1481443876) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 236 76 76 35 312 4 38 cML_o4 rIL_o4 1512 40 148 33213195 1481443876 = (36615766, 1957458988) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 236 76 76 35 312 4 38 cML_o4 rIL_o4 1512 40 108 36615766 1957458988 = (37781416, 2163234168) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 236 76 76 35 312 4 38 cML_o4 rIL_o4 1512 40 68 37781416 2163234168 = (37842312, 2176014976) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 236 76 76 35 312 4 38 cML_o4 rIL_o4 1512 40 28 37842312 2176014976 = (37842312, 2176014976) := by decide +kernel
private theorem hPK_o4_9 : pluckerChunk 236 76 76 35 312 4 38 cML_o4 rIL_o4 1512 28 0 37842312 2176014976 = (37842312, 2176014976) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 236 76 76 35 312 4 = (37842312, 2176014976) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 76 + 312 = 40 + 348 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 348 = 40 + 308 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 308 = 40 + 268 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 268 = 40 + 228 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 228 = 40 + 188 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 188 = 40 + 148 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 148 = 40 + 108 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 108 = 40 + 68 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  rw [show 68 = 40 + 28 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_8]
  exact hPK_o4_9
private theorem row_o4_ok : rowCheck win21.lo win21.hi 1 (win21.ones 4) = true := by
  change rowCheck 3451 3510 1 ⟨174, 236, 76, 76, 35, 4, 11694⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win21.o5: S=185, D=252, w=80, t=80, u=37, g=5, A=166624
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 779, 817, 855, 893, 931, 969, 1006, 1042, 1077, 1111, 1144, 1176, 1207, 1237, 1266, 1294, 1321, 1347, 1372, 1396, 1419, 1441, 1462, 1482, 1501, 1519, 1536, 1552, 1567, 1581, 1594, 1606, 1617, 1627, 1636, 1644, 1651, 1657, 1662, 1666, 1669, 1671]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437, 1476, 1515, 1555, 1595, 1636]
private theorem hMF_o5 : cFastB 80 80 37 332 80 80 = 1672 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1672 = 40 := by decide +kernel
private theorem hML_o5 : buildCMid 80 80 37 332 (nmin (252 + 1) 80) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1672 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 252 80 80 37 = (356136, 51760522, 18416681) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 185 80 80 37 80 173 0 = 986711 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 185 80 80 37 80 93 986711 = 8322032 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 185 80 80 37 80 13 8322032 = 19022590 := by decide +kernel
private theorem hTR_o5_3 : triRankChunk 185 80 80 37 13 0 19022590 = 19102670 := by decide +kernel
private theorem hTR_o5 : triRankFastB 185 252 80 80 37 = 19102670 := by
  apply triRankFastB_of_chunk
  rw [show 252 + 1 = 80 + 173 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 173 = 80 + 93 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  rw [show 93 = 80 + 13 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_2]
  exact hTR_o5_3
private theorem hPK_o5_0 : pluckerChunk 252 80 80 37 332 5 40 cML_o5 rIL_o5 1672 40 372 0 0 = (1365301, 12290122) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 252 80 80 37 332 5 40 cML_o5 rIL_o5 1672 40 332 1365301 12290122 = (9519510, 118285407) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 252 80 80 37 332 5 40 cML_o5 rIL_o5 1672 40 292 9519510 118285407 = (21986260, 448071351) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 252 80 80 37 332 5 40 cML_o5 rIL_o5 1672 40 252 21986260 448071351 = (32171282, 1056456224) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 252 80 80 37 332 5 40 cML_o5 rIL_o5 1672 40 212 32171282 1056456224 = (39694922, 1801999144) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 252 80 80 37 332 5 40 cML_o5 rIL_o5 1672 40 172 39694922 1801999144 = (44543362, 2472607664) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 252 80 80 37 332 5 40 cML_o5 rIL_o5 1672 40 132 44543362 2472607664 = (46766971, 2864196304) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 252 80 80 37 332 5 40 cML_o5 rIL_o5 1672 40 92 46766971 2864196304 = (47125026, 2939580994) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 252 80 80 37 332 5 40 cML_o5 rIL_o5 1672 40 52 47125026 2939580994 = (47125026, 2939580994) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 252 80 80 37 332 5 40 cML_o5 rIL_o5 1672 40 12 47125026 2939580994 = (47125026, 2939580994) := by decide +kernel
private theorem hPK_o5_10 : pluckerChunk 252 80 80 37 332 5 40 cML_o5 rIL_o5 1672 12 0 47125026 2939580994 = (47125026, 2939580994) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 252 80 80 37 332 5 = (47125026, 2939580994) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 80 + 332 = 40 + 372 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 372 = 40 + 332 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 332 = 40 + 292 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 292 = 40 + 252 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 252 = 40 + 212 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 212 = 40 + 172 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 172 = 40 + 132 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 132 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_9]
  exact hPK_o5_10
private theorem row_o5_ok : rowCheck win21.lo win21.hi 1 (win21.ones 5) = true := by
  change rowCheck 3451 3510 1 ⟨185, 252, 80, 80, 37, 5, 166624⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win21.o6: S=202, D=274, w=88, t=88, u=41, g=6, A=14524
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 945, 987, 1029, 1071, 1113, 1155, 1196, 1236, 1275, 1313, 1350, 1386, 1421, 1455, 1488, 1520, 1551, 1581, 1610, 1638, 1665, 1691, 1716, 1740, 1763, 1785, 1806, 1826, 1845, 1863, 1880, 1896, 1911, 1925, 1938, 1950, 1961, 1971, 1980, 1988, 1995, 2001, 2006, 2010, 2013, 2015]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659, 1701, 1743, 1786, 1829, 1873, 1917, 1962, 2007]
private theorem hMF_o6 : cFastB 88 88 41 362 88 88 = 2016 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 2016 = 44 := by decide +kernel
private theorem hML_o6 : buildCMid 88 88 41 362 (nmin (274 + 1) 88) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 2016 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 274 88 88 41 = (465696, 73704120, 26503533) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 202 88 88 41 80 195 0 = 1141962 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 202 88 88 41 80 115 1141962 = 9415356 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 202 88 88 41 80 35 9415356 = 25991223 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 202 88 88 41 35 0 25991223 = 27362628 := by decide +kernel
private theorem hTR_o6 : triRankFastB 202 274 88 88 41 = 27362628 := by
  apply triRankFastB_of_chunk
  rw [show 274 + 1 = 80 + 195 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 195 = 80 + 115 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 115 = 80 + 35 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  exact hTR_o6_3
private theorem hPK_o6_0 : pluckerChunk 274 88 88 41 362 6 44 cML_o6 rIL_o6 2016 40 410 0 0 = (1490251, 14901542) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 274 88 88 41 362 6 44 cML_o6 rIL_o6 2016 40 370 1490251 14901542 = (10469391, 140404632) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 274 88 88 41 362 6 44 cML_o6 rIL_o6 2016 40 330 10469391 140404632 = (26894922, 532990646) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 274 88 88 41 362 6 44 cML_o6 rIL_o6 2016 40 290 26894922 532990646 = (41133460, 1297558525) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 274 88 88 41 362 6 44 cML_o6 rIL_o6 2016 40 250 41133460 1297558525 = (52210300, 2321745925) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 274 88 88 41 362 6 44 cML_o6 rIL_o6 2016 40 210 52210300 2321745925 = (60061540, 3357942925) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 274 88 88 41 362 6 44 cML_o6 rIL_o6 2016 40 170 60061540 3357942925 = (64688441, 4148345881) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 274 88 88 41 362 6 44 cML_o6 rIL_o6 2016 40 130 64688441 4148345881 = (66365831, 4497184859) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 274 88 88 41 362 6 44 cML_o6 rIL_o6 2016 40 90 66365831 4497184859 = (66492529, 4527879317) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 274 88 88 41 362 6 44 cML_o6 rIL_o6 2016 40 50 66492529 4527879317 = (66492529, 4527879317) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 274 88 88 41 362 6 44 cML_o6 rIL_o6 2016 40 10 66492529 4527879317 = (66492529, 4527879317) := by decide +kernel
private theorem hPK_o6_11 : pluckerChunk 274 88 88 41 362 6 44 cML_o6 rIL_o6 2016 10 0 66492529 4527879317 = (66492529, 4527879317) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 274 88 88 41 362 6 = (66492529, 4527879317) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 88 + 362 = 40 + 410 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 410 = 40 + 370 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 370 = 40 + 330 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 330 = 40 + 290 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 290 = 40 + 250 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 250 = 40 + 210 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 210 = 40 + 170 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 170 = 40 + 130 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 130 = 40 + 90 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 90 = 40 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  rw [show 50 = 40 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_10]
  exact hPK_o6_11
private theorem row_o6_ok : rowCheck win21.lo win21.hi 1 (win21.ones 6) = true := by
  change rowCheck 3451 3510 1 ⟨202, 274, 88, 88, 41, 6, 14524⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win21.o7: S=211, D=287, w=93, t=93, u=42, g=7, A=208866
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 989, 1032, 1075, 1118, 1161, 1204, 1247, 1290, 1333, 1375, 1416, 1456, 1495, 1533, 1570, 1606, 1641, 1675, 1708, 1740, 1771, 1801, 1830, 1858, 1885, 1911, 1936, 1960, 1983, 2005, 2026, 2046, 2065, 2083, 2100, 2116, 2131, 2145, 2158, 2170, 2181, 2191, 2200, 2208, 2215, 2221, 2226, 2230, 2233, 2235]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852, 1896, 1941, 1986, 2032, 2078, 2125, 2172, 2220]
private theorem hMF_o7 : cFastB 93 93 42 380 93 93 = 2236 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 2236 = 47 := by decide +kernel
private theorem hML_o7 : buildCMid 93 93 42 380 (nmin (287 + 1) 93) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 2236 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 287 93 93 42 = (539994, 89619998, 32403166) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 211 93 93 42 80 208 0 = 1199463 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 211 93 93 42 80 128 1199463 = 9892817 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 211 93 93 42 80 48 9892817 = 29520699 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 211 93 93 42 48 0 29520699 = 32959624 := by decide +kernel
private theorem hTR_o7 : triRankFastB 211 287 93 93 42 = 32959624 := by
  apply triRankFastB_of_chunk
  rw [show 287 + 1 = 80 + 208 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 208 = 80 + 128 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 128 = 80 + 48 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 287 93 93 42 380 7 47 cML_o7 rIL_o7 2236 40 433 0 0 = (1561651, 17175261) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 287 93 93 42 380 7 47 cML_o7 rIL_o7 2236 40 393 1561651 17175261 = (11010591, 158612691) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 287 93 93 42 380 7 47 cML_o7 rIL_o7 2236 40 353 11010591 158612691 = (29761588, 598139949) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 287 93 93 42 380 7 47 cML_o7 rIL_o7 2236 40 313 29761588 598139949 = (46737822, 1466037653) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 287 93 93 42 380 7 47 cML_o7 rIL_o7 2236 40 273 46737822 1466037653 = (60258421, 2673185045) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 287 93 93 42 380 7 47 cML_o7 rIL_o7 2236 40 233 60258421 2673185045 = (70201541, 3954880285) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 287 93 93 42 380 7 47 cML_o7 rIL_o7 2236 40 193 70201541 3954880285 = (76567061, 5024930725) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 287 93 93 42 380 7 47 cML_o7 rIL_o7 2236 40 153 76567061 5024930725 = (79468605, 5622753063) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 287 93 93 42 380 7 47 cML_o7 rIL_o7 2236 40 113 79468605 5622753063 = (79974675, 5745013951) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 287 93 93 42 380 7 47 cML_o7 rIL_o7 2236 40 73 79974675 5745013951 = (79974691, 5745018510) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 287 93 93 42 380 7 47 cML_o7 rIL_o7 2236 40 33 79974691 5745018510 = (79974691, 5745018510) := by decide +kernel
private theorem hPK_o7_11 : pluckerChunk 287 93 93 42 380 7 47 cML_o7 rIL_o7 2236 33 0 79974691 5745018510 = (79974691, 5745018510) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 287 93 93 42 380 7 = (79974691, 5745018510) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 93 + 380 = 40 + 433 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 433 = 40 + 393 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 393 = 40 + 353 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 353 = 40 + 313 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 313 = 40 + 273 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 273 = 40 + 233 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 233 = 40 + 193 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 193 = 40 + 153 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 153 = 40 + 113 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 113 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_10]
  exact hPK_o7_11
private theorem row_o7_ok : rowCheck win21.lo win21.hi 1 (win21.ones 7) = true := by
  change rowCheck 3451 3510 1 ⟨211, 287, 93, 93, 42, 7, 208866⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win21.o8: S=227, D=309, w=98, t=97, u=44, g=8, A=257972
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1080, 1125, 1170, 1215, 1260, 1305, 1350, 1395, 1440, 1485, 1529, 1572, 1614, 1655, 1695, 1734, 1772, 1809, 1845, 1880, 1914, 1947, 1979, 2010, 2040, 2069, 2097, 2124, 2150, 2175, 2199, 2222, 2244, 2265, 2285, 2304, 2322, 2339, 2355, 2370, 2384, 2397, 2409, 2420, 2430, 2439, 2447, 2454, 2460, 2465, 2469, 2472]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101, 2148, 2196, 2244, 2293, 2342, 2392, 2442]
private theorem hMF_o8 : cFastB 98 97 44 407 97 98 = 2474 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 2474 = 49 := by decide +kernel
private theorem hML_o8 : buildCMid 98 97 44 407 (nmin (309 + 1) 97) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 2474 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 309 98 97 44 = (645763, 115065808, 40840319) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 227 98 97 44 80 230 0 = 1168667 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 227 98 97 44 80 150 1168667 = 9997853 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 227 98 97 44 80 70 9997853 = 32650970 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 227 98 97 44 70 0 32650970 = 42513360 := by decide +kernel
private theorem hTR_o8 : triRankFastB 227 309 98 97 44 = 42513360 := by
  apply triRankFastB_of_chunk
  rw [show 309 + 1 = 80 + 230 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 230 = 80 + 150 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 150 = 80 + 70 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 309 98 97 44 407 8 49 cML_o8 rIL_o8 2474 40 465 0 0 = (1686601, 20232931) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 309 98 97 44 407 8 49 cML_o8 rIL_o8 2474 40 425 1686601 20232931 = (11957691, 184113051) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 309 98 97 44 407 8 49 cML_o8 rIL_o8 2474 40 385 11957691 184113051 = (33867102, 691922056) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 309 98 97 44 407 8 49 cML_o8 rIL_o8 2474 40 345 33867102 691922056 = (54842880, 1712564068) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 309 98 97 44 407 8 49 cML_o8 rIL_o8 2474 40 305 54842880 1712564068 = (72069911, 3194844074) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 309 98 97 44 407 8 49 cML_o8 rIL_o8 2474 40 265 72069911 3194844074 = (85340071, 4863623494) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 309 98 97 44 407 8 49 cML_o8 rIL_o8 2474 40 225 85340071 4863623494 = (94651831, 6402458914) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 309 98 97 44 407 8 49 cML_o8 rIL_o8 2474 40 185 94651831 6402458914 = (100012841, 7496406876) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 309 98 97 44 407 8 49 cML_o8 rIL_o8 2474 40 145 100012841 7496406876 = (101886761, 7948933585) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 309 98 97 44 407 8 49 cML_o8 rIL_o8 2474 40 105 101886761 7948933585 = (102020297, 7985886327) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 309 98 97 44 407 8 49 cML_o8 rIL_o8 2474 40 65 102020297 7985886327 = (102020297, 7985886327) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 309 98 97 44 407 8 49 cML_o8 rIL_o8 2474 40 25 102020297 7985886327 = (102020297, 7985886327) := by decide +kernel
private theorem hPK_o8_12 : pluckerChunk 309 98 97 44 407 8 49 cML_o8 rIL_o8 2474 25 0 102020297 7985886327 = (102020297, 7985886327) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 309 98 97 44 407 8 = (102020297, 7985886327) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 98 + 407 = 40 + 465 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 465 = 40 + 425 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 425 = 40 + 385 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 385 = 40 + 345 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 345 = 40 + 305 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 305 = 40 + 265 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 265 = 40 + 225 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 225 = 40 + 185 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 185 = 40 + 145 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 145 = 40 + 105 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 105 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_11]
  exact hPK_o8_12
private theorem row_o8_ok : rowCheck win21.lo win21.hi 1 (win21.ones 8) = true := by
  change rowCheck 3451 3510 1 ⟨227, 309, 98, 97, 44, 8, 257972⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win21.o9: S=195, D=265, w=86, t=86, u=41, g=1, A=741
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
private theorem row_o9_ok : rowCheck win21.lo win21.hi 1 (win21.ones 9) = true := by
  change rowCheck 3451 3510 1 ⟨195, 265, 86, 86, 41, 1, 741⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win21.h0: S=35, D=48, w=14, t=14, u=6, g=1, A=68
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
private theorem row_h0_ok : rowCheck win21.lo win21.hi 2 (win21.h0) = true := by
  change rowCheck 3451 3510 2 ⟨35, 48, 14, 14, 6, 1, 68⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win21.h1: S=108, D=147, w=48, t=48, u=23, g=12, A=142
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
private theorem row_h1_ok : rowCheck win21.lo win21.hi 2 (win21.h1) = true := by
  change rowCheck 3451 3510 2 ⟨108, 147, 48, 48, 23, 12, 142⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win21_ok : windowCheck win21 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
