import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win16.o0: S=114, D=155, w=49, t=49, u=22, g=0, A=23050
private def cML_o0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 413, 434, 454, 473, 491, 508, 524, 539, 553, 566, 578, 589, 599, 608, 616, 623, 629, 634, 638, 641, 643]
private def rIL_o0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342, 361, 380, 400, 420, 441, 462, 484, 506, 529, 552, 576, 600, 625]
private theorem hMF_o0 : cFastB 49 49 22 204 49 49 = 644 := by decide +kernel
private theorem hsB_o0 : Nat.sqrt 644 = 25 := by decide +kernel
private theorem hML_o0 : buildCMid 49 49 22 204 (nmin (155 + 1) 49) 0 = cML_o0 := by decide +kernel
private theorem hRL_o0 : buildRInf 0 644 200 1 = rIL_o0 := by decide +kernel
private theorem hTS_o0 : triStatsFast 155 49 49 22 = (84686, 7565390, 2669840) := by decide +kernel
private theorem hTR_o0_0 : triRankChunk 114 49 49 22 80 76 0 = 650884 := by decide +kernel
private theorem hTR_o0_1 : triRankChunk 114 49 49 22 76 0 650884 = 2817303 := by decide +kernel
private theorem hTR_o0 : triRankFastB 114 155 49 49 22 = 2817303 := by
  apply triRankFastB_of_chunk
  rw [show 155 + 1 = 80 + 76 by decide, triRankChunk_add, Nat.zero_add, hTR_o0_0]
  exact hTR_o0_1
private theorem hPK_o0_0 : pluckerChunk 155 49 49 22 204 0 25 cML_o0 rIL_o0 644 40 213 0 0 = (817901, 3288829) := by decide +kernel
private theorem hPK_o0_1 : pluckerChunk 155 49 49 22 204 0 25 cML_o0 rIL_o0 644 40 173 817901 3288829 = (3776075, 39281205) := by decide +kernel
private theorem hPK_o0_2 : pluckerChunk 155 49 49 22 204 0 25 cML_o0 rIL_o0 644 40 133 3776075 39281205 = (6036310, 134432268) := by decide +kernel
private theorem hPK_o0_3 : pluckerChunk 155 49 49 22 204 0 25 cML_o0 rIL_o0 644 40 93 6036310 134432268 = (7268854, 233670324) := by decide +kernel
private theorem hPK_o0_4 : pluckerChunk 155 49 49 22 204 0 25 cML_o0 rIL_o0 644 40 53 7268854 233670324 = (7564054, 267537179) := by decide +kernel
private theorem hPK_o0_5 : pluckerChunk 155 49 49 22 204 0 25 cML_o0 rIL_o0 644 40 13 7564054 267537179 = (7564490, 267601918) := by decide +kernel
private theorem hPK_o0_6 : pluckerChunk 155 49 49 22 204 0 25 cML_o0 rIL_o0 644 13 0 7564490 267601918 = (7564490, 267601918) := by decide +kernel
private theorem hPK_o0 : pluckerUGFast 155 49 49 22 204 0 = (7564490, 267601918) := by
  apply pluckerUGFast_of_chunk hMF_o0 hsB_o0 hML_o0 hRL_o0
  rw [show 49 + 204 = 40 + 213 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_0]
  rw [show 213 = 40 + 173 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_1]
  rw [show 173 = 40 + 133 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_2]
  rw [show 133 = 40 + 93 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_3]
  rw [show 93 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_4]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_5]
  exact hPK_o0_6
private theorem row_o0_ok : rowCheck win16.lo win16.hi 1 (win16.ones 0) = true := by
  change rowCheck 2961 3080 1 ⟨114, 155, 49, 49, 22, 0, 23050⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win16.o1: S=128, D=174, w=55, t=55, u=25, g=1, A=40901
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
private theorem row_o1_ok : rowCheck win16.lo win16.hi 1 (win16.ones 1) = true := by
  change rowCheck 2961 3080 1 ⟨128, 174, 55, 55, 25, 1, 40901⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win16.o2: S=141, D=192, w=61, t=61, u=28, g=2, A=37124
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 608, 635, 661, 686, 710, 733, 755, 776, 796, 815, 833, 850, 866, 881, 895, 908, 920, 931, 941, 950, 958, 965, 971, 976, 980, 983, 985]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891, 921, 952, 983]
private theorem hMF_o2 : cFastB 61 61 28 253 61 61 = 986 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 986 = 31 := by decide +kernel
private theorem hML_o2 : buildCMid 61 61 28 253 (nmin (192 + 1) 61) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 986 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 192 61 61 28 = (160225, 17743070, 6306340) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 141 61 61 28 80 113 0 = 787539 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 141 61 61 28 80 33 787539 = 5799305 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 141 61 61 28 33 0 5799305 = 6562875 := by decide +kernel
private theorem hTR_o2 : triRankFastB 141 192 61 61 28 = 6562875 := by
  apply triRankFastB_of_chunk
  rw [show 192 + 1 = 80 + 113 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 113 = 80 + 33 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 192 61 61 28 253 2 31 cML_o2 rIL_o2 986 40 274 0 0 = (1026151, 6168496) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 192 61 61 28 253 2 31 cML_o2 rIL_o2 986 40 234 1026151 6168496 = (6092271, 65292308) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 192 61 61 28 253 2 31 cML_o2 rIL_o2 986 40 194 6092271 65292308 = (11076037, 240689547) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 192 61 61 28 253 2 31 cML_o2 rIL_o2 986 40 154 11076037 240689547 = (14523517, 493440407) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 192 61 61 28 253 2 31 cML_o2 rIL_o2 986 40 114 14523517 493440407 = (16393896, 702593026) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 192 61 61 28 253 2 31 cML_o2 rIL_o2 986 40 74 16393896 702593026 = (16864426, 771644225) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 192 61 61 28 253 2 31 cML_o2 rIL_o2 986 40 34 16864426 771644225 = (16867092, 772126281) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 192 61 61 28 253 2 31 cML_o2 rIL_o2 986 34 0 16867092 772126281 = (16867092, 772126281) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 192 61 61 28 253 2 = (16867092, 772126281) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 61 + 253 = 40 + 274 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 274 = 40 + 234 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 234 = 40 + 194 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 194 = 40 + 154 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 154 = 40 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 114 = 40 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 74 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  exact hPK_o2_7
private theorem row_o2_ok : rowCheck win16.lo win16.hi 1 (win16.ones 2) = true := by
  change rowCheck 2961 3080 1 ⟨141, 192, 61, 61, 28, 2, 37124⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win16.o3: S=154, D=209, w=67, t=67, u=31, g=3, A=31695
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 624, 656, 688, 719, 749, 778, 806, 833, 859, 884, 908, 931, 953, 974, 994, 1013, 1031, 1048, 1064, 1079, 1093, 1106, 1118, 1129, 1139, 1148, 1156, 1163, 1169, 1174, 1178, 1181, 1183]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138, 1172]
private theorem hMF_o3 : cFastB 67 67 31 276 67 67 = 1184 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 1184 = 34 := by decide +kernel
private theorem hML_o3 : buildCMid 67 67 31 276 (nmin (209 + 1) 67) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 1184 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 209 67 67 31 = (208976, 25220384, 9040928) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 154 67 67 31 80 130 0 = 887115 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 154 67 67 31 80 50 887115 = 6953695 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 154 67 67 31 50 0 6953695 = 9371235 := by decide +kernel
private theorem hTR_o3 : triRankFastB 154 209 67 67 31 = 9371235 := by
  apply triRankFastB_of_chunk
  rw [show 209 + 1 = 80 + 130 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 130 = 80 + 50 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 209 67 67 31 276 3 34 cML_o3 rIL_o3 1184 40 303 0 0 = (1121351, 7858471) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 209 67 67 31 276 3 34 cML_o3 rIL_o3 1184 40 263 1121351 7858471 = (7212663, 79925412) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 209 67 67 31 276 3 34 cML_o3 rIL_o3 1184 40 223 7212663 79925412 = (14020050, 298506556) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 209 67 67 31 276 3 34 cML_o3 rIL_o3 1184 40 183 14020050 298506556 = (19032984, 645269406) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 209 67 67 31 276 3 34 cML_o3 rIL_o3 1184 40 143 19032984 645269406 = (22151584, 982928486) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 209 67 67 31 276 3 34 cML_o3 rIL_o3 1184 40 103 22151584 982928486 = (23423345, 1167884645) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 209 67 67 31 276 3 34 cML_o3 rIL_o3 1184 40 63 23423345 1167884645 = (23541442, 1188909444) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 209 67 67 31 276 3 34 cML_o3 rIL_o3 1184 40 23 23541442 1188909444 = (23541442, 1188909444) := by decide +kernel
private theorem hPK_o3_8 : pluckerChunk 209 67 67 31 276 3 34 cML_o3 rIL_o3 1184 23 0 23541442 1188909444 = (23541442, 1188909444) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 209 67 67 31 276 3 = (23541442, 1188909444) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 67 + 276 = 40 + 303 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 303 = 40 + 263 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 263 = 40 + 223 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 223 = 40 + 183 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 183 = 40 + 143 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 143 = 40 + 103 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 103 = 40 + 63 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  rw [show 63 = 40 + 23 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_7]
  exact hPK_o3_8
private theorem row_o3_ok : rowCheck win16.lo win16.hi 1 (win16.ones 3) = true := by
  change rowCheck 2961 3080 1 ⟨154, 209, 67, 67, 31, 3, 31695⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win16.o4: S=166, D=226, w=73, t=73, u=33, g=4, A=40442
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 663, 697, 731, 765, 799, 833, 866, 898, 929, 959, 988, 1016, 1043, 1069, 1094, 1118, 1141, 1163, 1184, 1204, 1223, 1241, 1258, 1274, 1289, 1303, 1316, 1328, 1339, 1349, 1358, 1366, 1373, 1379, 1384, 1388, 1391, 1393]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266, 1302, 1339, 1376]
private theorem hMF_o4 : cFastB 73 73 33 299 73 73 = 1394 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1394 = 37 := by decide +kernel
private theorem hML_o4 : buildCMid 73 73 33 299 (nmin (226 + 1) 73) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1394 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 226 73 73 33 = (265557, 34689690, 12498366) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 166 73 73 33 80 147 0 = 950720 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 166 73 73 33 80 67 950720 = 7709976 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 166 73 73 33 67 0 7709976 = 12758942 := by decide +kernel
private theorem hTR_o4 : triRankFastB 166 226 73 73 33 = 12758942 := by
  apply triRankFastB_of_chunk
  rw [show 226 + 1 = 80 + 147 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 147 = 80 + 67 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 226 73 73 33 299 4 37 cML_o4 rIL_o4 1394 40 332 0 0 = (1216551, 9738846) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 226 73 73 33 299 4 37 cML_o4 rIL_o4 1394 40 292 1216551 9738846 = (8236605, 95933798) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 226 73 73 33 299 4 37 cML_o4 rIL_o4 1394 40 252 8236605 95933798 = (17192446, 360054900) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 226 73 73 33 299 4 37 cML_o4 rIL_o4 1394 40 212 17192446 360054900 = (24118520, 810532786) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 226 73 73 33 299 4 37 cML_o4 rIL_o4 1394 40 172 24118520 810532786 = (28815960, 1300932846) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 226 73 73 33 299 4 37 cML_o4 rIL_o4 1394 40 132 28815960 1300932846 = (31288196, 1653880439) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 226 73 73 33 299 4 37 cML_o4 rIL_o4 1394 40 92 31288196 1653880439 = (31885866, 1760337960) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 226 73 73 33 299 4 37 cML_o4 rIL_o4 1394 40 52 31885866 1760337960 = (31889576, 1761130575) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 226 73 73 33 299 4 37 cML_o4 rIL_o4 1394 40 12 31889576 1761130575 = (31889576, 1761130575) := by decide +kernel
private theorem hPK_o4_9 : pluckerChunk 226 73 73 33 299 4 37 cML_o4 rIL_o4 1394 12 0 31889576 1761130575 = (31889576, 1761130575) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 226 73 73 33 299 4 = (31889576, 1761130575) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 73 + 299 = 40 + 332 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 332 = 40 + 292 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 292 = 40 + 252 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 252 = 40 + 212 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 212 = 40 + 172 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 172 = 40 + 132 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 132 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_8]
  exact hPK_o4_9
private theorem row_o4_ok : rowCheck win16.lo win16.hi 1 (win16.ones 4) = true := by
  change rowCheck 2961 3080 1 ⟨166, 226, 73, 73, 33, 4, 40442⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win16.o5: S=178, D=242, w=78, t=78, u=36, g=5, A=48518
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 740, 777, 814, 851, 888, 925, 961, 996, 1030, 1063, 1095, 1126, 1156, 1185, 1213, 1240, 1266, 1291, 1315, 1338, 1360, 1381, 1401, 1420, 1438, 1455, 1471, 1486, 1500, 1513, 1525, 1536, 1546, 1555, 1563, 1570, 1576, 1581, 1585, 1588, 1590]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437, 1476, 1515, 1555]
private theorem hMF_o5 : cFastB 78 78 36 320 78 78 = 1591 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1591 = 39 := by decide +kernel
private theorem hML_o5 : buildCMid 78 78 36 320 (nmin (242 + 1) 78) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1591 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 242 78 78 36 = (324564, 45388048, 16352816) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 178 78 78 36 80 163 0 = 1015696 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 178 78 78 36 80 83 1015696 = 8313638 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 178 78 78 36 80 3 8313638 = 16750537 := by decide +kernel
private theorem hTR_o5_3 : triRankChunk 178 78 78 36 3 0 16750537 = 16752302 := by decide +kernel
private theorem hTR_o5 : triRankFastB 178 242 78 78 36 = 16752302 := by
  apply triRankFastB_of_chunk
  rw [show 242 + 1 = 80 + 163 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 163 = 80 + 83 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  rw [show 83 = 80 + 3 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_2]
  exact hTR_o5_3
private theorem hPK_o5_0 : pluckerChunk 242 78 78 36 320 5 39 cML_o5 rIL_o5 1591 40 358 0 0 = (1305801, 11756232) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 242 78 78 36 320 5 39 cML_o5 rIL_o5 1591 40 318 1305801 11756232 = (9057615, 112732441) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 242 78 78 36 320 5 39 cML_o5 rIL_o5 1591 40 278 9057615 112732441 = (20263440, 423115503) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 242 78 78 36 320 5 39 cML_o5 rIL_o5 1591 40 238 20263440 423115503 = (29241860, 978421616) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 242 78 78 36 320 5 39 cML_o5 rIL_o5 1591 40 198 29241860 978421616 = (35682320, 1630506796) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 242 78 78 36 320 5 39 cML_o5 rIL_o5 1591 40 158 35682320 1630506796 = (39577185, 2176703191) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 242 78 78 36 320 5 39 cML_o5 rIL_o5 1591 40 118 39577185 2176703191 = (41057864, 2439263737) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 242 78 78 36 320 5 39 cML_o5 rIL_o5 1591 40 78 41057864 2439263737 = (41178036, 2464595484) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 242 78 78 36 320 5 39 cML_o5 rIL_o5 1591 40 38 41178036 2464595484 = (41178036, 2464595484) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 242 78 78 36 320 5 39 cML_o5 rIL_o5 1591 38 0 41178036 2464595484 = (41178036, 2464595484) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 242 78 78 36 320 5 = (41178036, 2464595484) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 78 + 320 = 40 + 358 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 358 = 40 + 318 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 318 = 40 + 278 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 278 = 40 + 238 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 238 = 40 + 198 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 198 = 40 + 158 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 158 = 40 + 118 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 118 = 40 + 78 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 78 = 40 + 38 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  exact hPK_o5_9
private theorem row_o5_ok : rowCheck win16.lo win16.hi 1 (win16.ones 5) = true := by
  change rowCheck 2961 3080 1 ⟨178, 242, 78, 78, 36, 5, 48518⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win16.o6: S=191, D=260, w=83, t=83, u=38, g=6, A=42484
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 819, 858, 897, 936, 975, 1014, 1053, 1091, 1128, 1164, 1199, 1233, 1266, 1298, 1329, 1359, 1388, 1416, 1443, 1469, 1494, 1518, 1541, 1563, 1584, 1604, 1623, 1641, 1658, 1674, 1689, 1703, 1716, 1728, 1739, 1749, 1758, 1766, 1773, 1779, 1784, 1788, 1791, 1793]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659, 1701, 1743, 1786]
private theorem hMF_o6 : cFastB 83 83 38 343 83 83 = 1794 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1794 = 42 := by decide +kernel
private theorem hML_o6 : buildCMid 83 83 38 343 (nmin (260 + 1) 83) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1794 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 260 83 83 38 = (393783, 59091071, 21111779) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 191 83 83 38 80 181 0 = 1036424 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 191 83 83 38 80 101 1036424 = 8694335 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 191 83 83 38 80 21 8694335 = 21490201 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 191 83 83 38 21 0 21490201 = 21801897 := by decide +kernel
private theorem hTR_o6 : triRankFastB 191 260 83 83 38 = 21801897 := by
  apply triRankFastB_of_chunk
  rw [show 260 + 1 = 80 + 181 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 181 = 80 + 101 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 101 = 80 + 21 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  exact hTR_o6_3
private theorem hPK_o6_0 : pluckerChunk 260 83 83 38 343 6 42 cML_o6 rIL_o6 1794 40 386 0 0 = (1406951, 14070796) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 260 83 83 38 343 6 42 cML_o6 rIL_o6 1794 40 346 1406951 14070796 = (9837326, 132007226) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 260 83 83 38 343 6 42 cML_o6 rIL_o6 1794 40 306 9837326 132007226 = (23659063, 495033862) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 260 83 83 38 343 6 42 cML_o6 rIL_o6 1794 40 266 23659063 495033862 = (35125734, 1169539889) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 260 83 83 38 343 6 42 cML_o6 rIL_o6 1794 40 226 35125734 1169539889 = (43744134, 2015042669) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 260 83 83 38 343 6 42 cML_o6 rIL_o6 1794 40 186 43744134 2015042669 = (49492134, 2805148649) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 260 83 83 38 343 6 42 cML_o6 rIL_o6 1794 40 146 49492134 2805148649 = (52392310, 3314675949) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 260 83 83 38 343 6 42 cML_o6 rIL_o6 1794 40 106 52392310 3314675949 = (53041000, 3451773499) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 260 83 83 38 343 6 42 cML_o6 rIL_o6 1794 40 66 53041000 3451773499 = (53043586, 3452416705) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 260 83 83 38 343 6 42 cML_o6 rIL_o6 1794 40 26 53043586 3452416705 = (53043586, 3452416705) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 260 83 83 38 343 6 42 cML_o6 rIL_o6 1794 26 0 53043586 3452416705 = (53043586, 3452416705) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 260 83 83 38 343 6 = (53043586, 3452416705) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 83 + 343 = 40 + 386 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 386 = 40 + 346 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 346 = 40 + 306 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 306 = 40 + 266 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 266 = 40 + 226 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 226 = 40 + 186 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 186 = 40 + 146 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 146 = 40 + 106 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 106 = 40 + 66 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 66 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  exact hPK_o6_10
private theorem row_o6_ok : rowCheck win16.lo win16.hi 1 (win16.ones 6) = true := by
  change rowCheck 2961 3080 1 ⟨191, 260, 83, 83, 38, 6, 42484⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win16.o7: S=203, D=276, w=89, t=89, u=40, g=7, A=35023
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 902, 943, 984, 1025, 1066, 1107, 1148, 1189, 1230, 1270, 1309, 1347, 1384, 1420, 1455, 1489, 1522, 1554, 1585, 1615, 1644, 1672, 1699, 1725, 1750, 1774, 1797, 1819, 1840, 1860, 1879, 1897, 1914, 1930, 1945, 1959, 1972, 1984, 1995, 2005, 2014, 2022, 2029, 2035, 2040, 2044, 2047, 2049]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852, 1896, 1941, 1986, 2032]
private theorem hMF_o7 : cFastB 89 89 40 365 89 89 = 2050 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 2050 = 45 := by decide +kernel
private theorem hML_o7 : buildCMid 89 89 40 365 (nmin (276 + 1) 89) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 2050 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 276 89 89 40 = (476625, 76022200, 27359300) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 203 89 89 40 80 197 0 = 1139442 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 203 89 89 40 80 117 1139442 = 9434256 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 203 89 89 40 80 37 9434256 = 26426471 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 203 89 89 40 37 0 26426471 = 28034935 := by decide +kernel
private theorem hTR_o7 : triRankFastB 203 276 89 89 40 = 28034935 := by
  apply triRankFastB_of_chunk
  rw [show 276 + 1 = 80 + 197 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 197 = 80 + 117 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 117 = 80 + 37 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 276 89 89 40 365 7 45 cML_o7 rIL_o7 2050 40 414 0 0 = (1496201, 16457082) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 276 89 89 40 365 7 45 cML_o7 rIL_o7 2050 40 374 1496201 16457082 = (10514491, 151518912) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 276 89 89 40 365 7 45 cML_o7 rIL_o7 2050 40 334 10514491 151518912 = (27201987, 567065511) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 276 89 89 40 365 7 45 cML_o7 rIL_o7 2050 40 294 27201987 567065511 = (41704588, 1363865218) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 276 89 89 40 365 7 45 cML_o7 rIL_o7 2050 40 254 41704588 1363865218 = (52988748, 2421956158) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 276 89 89 40 365 7 45 cML_o7 rIL_o7 2050 40 214 52988748 2421956158 = (60992908, 3488979898) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 276 89 89 40 365 7 45 cML_o7 rIL_o7 2050 40 174 60992908 3488979898 = (65717978, 4302713636) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 276 89 89 40 365 7 45 cML_o7 rIL_o7 2050 40 134 65717978 4302713636 = (67435058, 4662425167) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 276 89 89 40 365 7 45 cML_o7 rIL_o7 2050 40 94 67435058 4662425167 = (67566462, 4694481541) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 276 89 89 40 365 7 45 cML_o7 rIL_o7 2050 40 54 67566462 4694481541 = (67566462, 4694481541) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 276 89 89 40 365 7 45 cML_o7 rIL_o7 2050 40 14 67566462 4694481541 = (67566462, 4694481541) := by decide +kernel
private theorem hPK_o7_11 : pluckerChunk 276 89 89 40 365 7 45 cML_o7 rIL_o7 2050 14 0 67566462 4694481541 = (67566462, 4694481541) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 276 89 89 40 365 7 = (67566462, 4694481541) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 89 + 365 = 40 + 414 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 414 = 40 + 374 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 374 = 40 + 334 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 334 = 40 + 294 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 294 = 40 + 254 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 254 = 40 + 214 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 214 = 40 + 174 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 174 = 40 + 134 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 134 = 40 + 94 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 94 = 40 + 54 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  rw [show 54 = 40 + 14 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_10]
  exact hPK_o7_11
private theorem row_o7_ok : rowCheck win16.lo win16.hi 1 (win16.ones 7) = true := by
  change rowCheck 2961 3080 1 ⟨203, 276, 89, 89, 40, 7, 35023⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win16.o8: S=215, D=292, w=94, t=94, u=42, g=8, A=47680
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 989, 1032, 1075, 1118, 1161, 1204, 1247, 1290, 1333, 1376, 1418, 1459, 1499, 1538, 1576, 1613, 1649, 1684, 1718, 1751, 1783, 1814, 1844, 1873, 1901, 1928, 1954, 1979, 2003, 2026, 2048, 2069, 2089, 2108, 2126, 2143, 2159, 2174, 2188, 2201, 2213, 2224, 2234, 2243, 2251, 2258, 2264, 2269, 2273, 2276, 2278]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101, 2148, 2196, 2244]
private theorem hMF_o8 : cFastB 94 94 42 386 94 94 = 2279 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 2279 = 47 := by decide +kernel
private theorem hML_o8 : buildCMid 94 94 42 386 (nmin (292 + 1) 94) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 2279 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 292 94 94 42 = (560634, 94585337, 33980836) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 215 94 94 42 80 213 0 = 1200810 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 215 94 94 42 80 133 1200810 = 9939086 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 215 94 94 42 80 53 9939086 = 30397899 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 215 94 94 42 53 0 30397899 = 34978904 := by decide +kernel
private theorem hTR_o8 : triRankFastB 215 292 94 94 42 = 34978904 := by
  apply triRankFastB_of_chunk
  rw [show 292 + 1 = 80 + 213 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 213 = 80 + 133 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 133 = 80 + 53 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 292 94 94 42 386 8 47 cML_o8 rIL_o8 2279 40 440 0 0 = (1585451, 19021868) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 292 94 94 42 386 8 47 cML_o8 rIL_o8 2279 40 400 1585451 19021868 = (11190991, 172383238) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 292 94 94 42 386 8 47 cML_o8 rIL_o8 2279 40 360 11190991 172383238 = (30511566, 642830586) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 292 94 94 42 386 8 47 cML_o8 rIL_o8 2279 40 320 30511566 642830586 = (48129149, 1562582199) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 292 94 94 42 386 8 47 cML_o8 rIL_o8 2279 40 280 48129149 1562582199 = (62219139, 2837084051) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 292 94 94 42 386 8 47 cML_o8 rIL_o8 2279 40 240 62219139 2837084051 = (72662799, 4195911231) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 292 94 94 42 386 8 47 cML_o8 rIL_o8 2279 40 200 72662799 4195911231 = (79460059, 5347360811) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 292 94 94 42 386 8 47 cML_o8 rIL_o8 2279 40 160 79460059 5347360811 = (82692144, 6018158293) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 292 94 94 42 386 8 47 cML_o8 rIL_o8 2279 40 120 82692144 6018158293 = (83336014, 6174998411) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 292 94 94 42 386 8 47 cML_o8 rIL_o8 2279 40 80 83336014 6174998411 = (83336843, 6175233634) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 292 94 94 42 386 8 47 cML_o8 rIL_o8 2279 40 40 83336843 6175233634 = (83336843, 6175233634) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 292 94 94 42 386 8 47 cML_o8 rIL_o8 2279 40 0 83336843 6175233634 = (83336843, 6175233634) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 292 94 94 42 386 8 = (83336843, 6175233634) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 94 + 386 = 40 + 440 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 440 = 40 + 400 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 400 = 40 + 360 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 360 = 40 + 320 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 320 = 40 + 280 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 280 = 40 + 240 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 240 = 40 + 200 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 200 = 40 + 160 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 160 = 40 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 120 = 40 + 80 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 80 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  exact hPK_o8_11
private theorem row_o8_ok : rowCheck win16.lo win16.hi 1 (win16.ones 8) = true := by
  change rowCheck 2961 3080 1 ⟨215, 292, 94, 94, 42, 8, 47680⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win16.o9: S=170, D=231, w=75, t=75, u=35, g=1, A=793
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 738, 774, 810, 846, 881, 915, 948, 980, 1011, 1041, 1070, 1098, 1125, 1151, 1176, 1200, 1223, 1245, 1266, 1286, 1305, 1323, 1340, 1356, 1371, 1385, 1398, 1410, 1421, 1431, 1440, 1448, 1455, 1461, 1466, 1470, 1473, 1475]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222, 1257, 1293, 1329, 1366, 1403, 1441]
private theorem hMF_o9 : cFastB 75 75 35 306 75 75 = 1476 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1476 = 38 := by decide +kernel
private theorem hML_o9 : buildCMid 75 75 35 306 (nmin (231 + 1) 75) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1476 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 231 75 75 35 = (287082, 38357796, 13912320) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 170 75 75 35 80 152 0 = 1002541 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 170 75 75 35 80 72 1002541 = 8068881 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 170 75 75 35 72 0 8068881 = 14147040 := by decide +kernel
private theorem hTR_o9 : triRankFastB 170 231 75 75 35 = 14147040 := by
  apply triRankFastB_of_chunk
  rw [show 231 + 1 = 80 + 152 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 152 = 80 + 72 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 231 75 75 35 306 1 38 cML_o9 rIL_o9 1476 40 341 0 0 = (1264151, 6325905) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 231 75 75 35 306 1 38 cML_o9 rIL_o9 1476 40 301 1264151 6325905 = (8679951, 73809729) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 231 75 75 35 306 1 38 cML_o9 rIL_o9 1476 40 261 8679951 73809729 = (18800147, 305719870) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 231 75 75 35 306 1 38 cML_o9 rIL_o9 1476 40 221 18800147 305719870 = (26956978, 755770782) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 231 75 75 35 306 1 38 cML_o9 rIL_o9 1476 40 181 26956978 755770782 = (32765418, 1303939662) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 231 75 75 35 306 1 38 cML_o9 rIL_o9 1476 40 141 32765418 1303939662 = (36212673, 1763053282) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 231 75 75 35 306 1 38 cML_o9 rIL_o9 1476 40 101 36212673 1763053282 = (37457823, 1974531183) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 231 75 75 35 306 1 38 cML_o9 rIL_o9 1476 40 61 37457823 1974531183 = (37538609, 1990922153) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 231 75 75 35 306 1 38 cML_o9 rIL_o9 1476 40 21 37538609 1990922153 = (37538609, 1990922153) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 231 75 75 35 306 1 38 cML_o9 rIL_o9 1476 21 0 37538609 1990922153 = (37538609, 1990922153) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 231 75 75 35 306 1 = (37538609, 1990922153) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 75 + 306 = 40 + 341 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 341 = 40 + 301 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 301 = 40 + 261 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 261 = 40 + 221 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 221 = 40 + 181 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 181 = 40 + 141 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 141 = 40 + 101 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 101 = 40 + 61 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  rw [show 61 = 40 + 21 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_8]
  exact hPK_o9_9
private theorem row_o9_ok : rowCheck win16.lo win16.hi 1 (win16.ones 9) = true := by
  change rowCheck 2961 3080 1 ⟨170, 231, 75, 75, 35, 1, 793⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win16.h0: S=39, D=53, w=16, t=16, u=7, g=1, A=71
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 59, 65, 70, 74, 77, 79]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78]
private theorem hMF_h0 : cFastB 16 16 7 69 16 16 = 80 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 80 = 8 := by decide +kernel
private theorem hML_h0 : buildCMid 16 16 7 69 (nmin (53 + 1) 16) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 80 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 53 16 16 7 = (3680, 111700, 37376) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 39 16 16 7 54 0 0 = 42883 := by decide +kernel
private theorem hTR_h0 : triRankFastB 39 53 16 16 7 = 42883 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 53 16 16 7 69 1 8 cML_h0 rIL_h0 80 40 45 0 0 = (83691, 804213) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 53 16 16 7 69 1 8 cML_h0 rIL_h0 80 40 5 83691 804213 = (102851, 1417587) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 53 16 16 7 69 1 8 cML_h0 rIL_h0 80 5 0 102851 1417587 = (102851, 1417587) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 53 16 16 7 69 1 = (102851, 1417587) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 16 + 69 = 40 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 45 = 40 + 5 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  exact hPK_h0_2
private theorem row_h0_ok : rowCheck win16.lo win16.hi 2 (win16.h0) = true := by
  change rowCheck 2961 3080 2 ⟨39, 53, 16, 16, 7, 1, 71⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win16.h1: S=137, D=186, w=60, t=60, u=28, g=16, A=168
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 579, 606, 632, 657, 681, 704, 726, 747, 767, 786, 804, 821, 837, 852, 866, 879, 891, 902, 912, 921, 929, 936, 942, 947, 951, 954, 956]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553, 584, 616, 648, 681, 714, 748, 782, 817, 852, 888, 924]
private theorem hMF_h1 : cFastB 60 60 28 246 60 60 = 957 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 957 = 30 := by decide +kernel
private theorem hML_h1 : buildCMid 60 60 28 246 (nmin (186 + 1) 60) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 16 957 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 186 60 60 28 = (150249, 16150013, 5819778) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 137 60 60 28 80 107 0 = 813721 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 137 60 60 28 80 27 813721 = 5559381 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 137 60 60 28 27 0 5559381 = 5988726 := by decide +kernel
private theorem hTR_h1 : triRankFastB 137 186 60 60 28 = 5988726 := by
  apply triRankFastB_of_chunk
  rw [show 186 + 1 = 80 + 107 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  rw [show 107 = 80 + 27 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_1]
  exact hTR_h1_2
private theorem hPK_h1_0 : pluckerChunk 186 60 60 28 246 16 30 cML_h1 rIL_h1 957 40 266 0 0 = (907151, 18157830) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 186 60 60 28 246 16 30 cML_h1 rIL_h1 957 40 226 907151 18157830 = (5168655, 137034000) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 186 60 60 28 246 16 30 cML_h1 rIL_h1 957 40 186 5168655 137034000 = (8826180, 357874862) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 186 60 60 28 246 16 30 cML_h1 rIL_h1 957 40 146 8826180 357874862 = (10952520, 569671222) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 186 60 60 28 246 16 30 cML_h1 rIL_h1 957 40 106 10952520 569671222 = (11596920, 657403208) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 186 60 60 28 246 16 30 cML_h1 rIL_h1 957 40 66 11596920 657403208 = (11604545, 658706816) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 186 60 60 28 246 16 30 cML_h1 rIL_h1 957 40 26 11604545 658706816 = (11604545, 658706816) := by decide +kernel
private theorem hPK_h1_7 : pluckerChunk 186 60 60 28 246 16 30 cML_h1 rIL_h1 957 26 0 11604545 658706816 = (11604545, 658706816) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 186 60 60 28 246 16 = (11604545, 658706816) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 60 + 246 = 40 + 266 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 266 = 40 + 226 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 226 = 40 + 186 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 186 = 40 + 146 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 146 = 40 + 106 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 106 = 40 + 66 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  rw [show 66 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_6]
  exact hPK_h1_7
private theorem row_h1_ok : rowCheck win16.lo win16.hi 2 (win16.h1) = true := by
  change rowCheck 2961 3080 2 ⟨137, 186, 60, 60, 28, 16, 168⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win16_ok : windowCheck win16 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
