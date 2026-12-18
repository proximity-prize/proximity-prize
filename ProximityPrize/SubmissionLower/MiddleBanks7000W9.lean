import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win9.o0: S=106, D=144, w=45, t=45, u=20, g=0, A=48525
private def cML_o0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 356, 375, 393, 410, 426, 441, 455, 468, 480, 491, 501, 510, 518, 525, 531, 536, 540, 543, 545]
private def rIL_o0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342, 361, 380, 400, 420, 441, 462, 484, 506, 529]
private theorem hMF_o0 : cFastB 45 45 20 189 45 45 = 546 := by decide +kernel
private theorem hsB_o0 : Nat.sqrt 546 = 23 := by decide +kernel
private theorem hML_o0 : buildCMid 45 45 20 189 (nmin (144 + 1) 45) 0 = cML_o0 := by decide +kernel
private theorem hRL_o0 : buildRInf 0 546 200 1 = rIL_o0 := by decide +kernel
private theorem hTS_o0 : triStatsFast 144 45 45 20 = (66885, 5542810, 1934380) := by decide +kernel
private theorem hTR_o0_0 : triRankChunk 106 45 45 20 80 65 0 = 595365 := by decide +kernel
private theorem hTR_o0_1 : triRankChunk 106 45 45 20 65 0 595365 = 2076855 := by decide +kernel
private theorem hTR_o0 : triRankFastB 106 144 45 45 20 = 2076855 := by
  apply triRankFastB_of_chunk
  rw [show 144 + 1 = 80 + 65 by decide, triRankChunk_add, Nat.zero_add, hTR_o0_0]
  exact hTR_o0_1
private theorem hPK_o0_0 : pluckerChunk 144 45 45 20 189 0 23 cML_o0 rIL_o0 546 40 194 0 0 = (752451, 3028800) := by decide +kernel
private theorem hPK_o0_1 : pluckerChunk 144 45 45 20 189 0 23 cML_o0 rIL_o0 546 40 154 752451 3028800 = (3088442, 35169181) := by decide +kernel
private theorem hPK_o0_2 : pluckerChunk 144 45 45 20 189 0 23 cML_o0 rIL_o0 546 40 114 3088442 35169181 = (4707947, 110260201) := by decide +kernel
private theorem hPK_o0_3 : pluckerChunk 144 45 45 20 189 0 23 cML_o0 rIL_o0 546 40 74 4707947 110260201 = (5455863, 173138167) := by decide +kernel
private theorem hPK_o0_4 : pluckerChunk 144 45 45 20 189 0 23 cML_o0 rIL_o0 546 40 34 5455863 173138167 = (5541973, 183079846) := by decide +kernel
private theorem hPK_o0_5 : pluckerChunk 144 45 45 20 189 0 23 cML_o0 rIL_o0 546 34 0 5541973 183079846 = (5541973, 183079846) := by decide +kernel
private theorem hPK_o0 : pluckerUGFast 144 45 45 20 189 0 = (5541973, 183079846) := by
  apply pluckerUGFast_of_chunk hMF_o0 hsB_o0 hML_o0 hRL_o0
  rw [show 45 + 189 = 40 + 194 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_0]
  rw [show 194 = 40 + 154 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_1]
  rw [show 154 = 40 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_2]
  rw [show 114 = 40 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_3]
  rw [show 74 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_4]
  exact hPK_o0_5
private theorem row_o0_ok : rowCheck win9.lo win9.hi 1 (win9.ones 0) = true := by
  change rowCheck 2391 2800 1 ⟨106, 144, 45, 45, 20, 0, 48525⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win9.o1: S=118, D=161, w=50, t=50, u=23, g=1, A=39682
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 419, 441, 462, 482, 501, 519, 536, 552, 567, 581, 594, 606, 617, 627, 636, 644, 651, 657, 662, 666, 669, 671]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647]
private theorem hMF_o1 : cFastB 50 50 23 211 50 50 = 672 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 672 = 25 := by decide +kernel
private theorem hML_o1 : buildCMid 50 50 23 211 (nmin (161 + 1) 50) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 672 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 161 50 50 23 = (92064, 8523928, 2969188) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 118 50 50 23 80 82 0 = 635602 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 118 50 50 23 80 2 635602 = 3163697 := by decide +kernel
private theorem hTR_o1_2 : triRankChunk 118 50 50 23 2 0 3163697 = 3164166 := by decide +kernel
private theorem hTR_o1 : triRankFastB 118 161 50 50 23 = 3164166 := by
  apply triRankFastB_of_chunk
  rw [show 161 + 1 = 80 + 82 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  rw [show 82 = 80 + 2 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_1]
  exact hTR_o1_2
private theorem hPK_o1_0 : pluckerChunk 161 50 50 23 211 1 25 cML_o1 rIL_o1 672 40 221 0 0 = (847651, 4254675) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 161 50 50 23 211 1 25 cML_o1 rIL_o1 672 40 181 847651 4254675 = (4021901, 46372375) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 161 50 50 23 211 1 25 cML_o1 rIL_o1 672 40 141 4021901 46372375 = (6486932, 154105779) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 161 50 50 23 211 1 25 cML_o1 rIL_o1 672 40 101 6486932 154105779 = (7879092, 268705459) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 161 50 50 23 211 1 25 cML_o1 rIL_o1 672 40 61 7879092 268705459 = (8264662, 313936434) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 161 50 50 23 211 1 25 cML_o1 rIL_o1 672 40 21 8264662 313936434 = (8267616, 314378354) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 161 50 50 23 211 1 25 cML_o1 rIL_o1 672 21 0 8267616 314378354 = (8267616, 314378354) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 161 50 50 23 211 1 = (8267616, 314378354) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 50 + 211 = 40 + 221 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 221 = 40 + 181 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 181 = 40 + 141 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 141 = 40 + 101 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 101 = 40 + 61 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 61 = 40 + 21 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win9.lo win9.hi 1 (win9.ones 1) = true := by
  change rowCheck 2391 2800 1 ⟨118, 161, 50, 50, 23, 1, 39682⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win9.o2: S=132, D=179, w=56, t=56, u=24, g=2, A=20155
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 475, 500, 525, 549, 572, 594, 615, 635, 654, 672, 689, 705, 720, 734, 747, 759, 770, 780, 789, 797, 804, 810, 815, 819, 822, 824]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803]
private theorem hMF_o2 : cFastB 56 56 24 235 56 56 = 825 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 825 = 28 := by decide +kernel
private theorem hML_o2 : buildCMid 56 56 24 235 (nmin (179 + 1) 56) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 825 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 179 56 56 24 = (125400, 12920050, 4503100) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 132 56 56 24 80 100 0 = 718327 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 132 56 56 24 80 20 718327 = 4670556 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 132 56 56 24 20 0 4670556 = 4851891 := by decide +kernel
private theorem hTR_o2 : triRankFastB 132 179 56 56 24 = 4851891 := by
  apply triRankFastB_of_chunk
  rw [show 179 + 1 = 80 + 100 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 100 = 80 + 20 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 179 56 56 24 235 2 28 cML_o2 rIL_o2 825 40 251 0 0 = (948801, 5706489) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 179 56 56 24 235 2 28 cML_o2 rIL_o2 825 40 211 948801 5706489 = (5109718, 59420337) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 179 56 56 24 235 2 28 cML_o2 rIL_o2 825 40 171 5109718 59420337 = (8756977, 206257519) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 179 56 56 24 235 2 28 cML_o2 rIL_o2 825 40 131 8756977 206257519 = (11096317, 391081259) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 179 56 56 24 235 2 28 cML_o2 rIL_o2 825 40 91 11096317 391081259 = (12125832, 511030771) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 179 56 56 24 235 2 28 cML_o2 rIL_o2 825 40 51 12125832 511030771 = (12236342, 527449094) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 179 56 56 24 235 2 28 cML_o2 rIL_o2 825 40 11 12236342 527449094 = (12236342, 527449094) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 179 56 56 24 235 2 28 cML_o2 rIL_o2 825 11 0 12236342 527449094 = (12236342, 527449094) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 179 56 56 24 235 2 = (12236342, 527449094) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 56 + 235 = 40 + 251 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 251 = 40 + 211 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 211 = 40 + 171 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 171 = 40 + 131 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 131 = 40 + 91 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 91 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  exact hPK_o2_7
private theorem row_o2_ok : rowCheck win9.lo win9.hi 1 (win9.ones 2) = true := by
  change rowCheck 2391 2800 1 ⟨132, 179, 56, 56, 24, 2, 20155⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win9.o3: S=142, D=194, w=63, t=63, u=29, g=3, A=4842
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 644, 672, 699, 725, 750, 774, 797, 819, 840, 860, 879, 897, 914, 930, 945, 959, 972, 984, 995, 1005, 1014, 1022, 1029, 1035, 1040, 1044, 1047, 1049]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038]
private theorem hMF_o3 : cFastB 63 63 29 257 63 63 = 1050 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 1050 = 32 := by decide +kernel
private theorem hML_o3 : buildCMid 63 63 29 257 (nmin (194 + 1) 63) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 1050 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 194 63 63 29 = (171675, 19263475, 6976355) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 142 63 63 29 80 115 0 = 830691 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 142 63 63 29 80 35 830691 = 6120985 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 142 63 63 29 35 0 6120985 = 7022375 := by decide +kernel
private theorem hTR_o3 : triRankFastB 142 194 63 63 29 = 7022375 := by
  apply triRankFastB_of_chunk
  rw [show 194 + 1 = 80 + 115 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 115 = 80 + 35 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 194 63 63 29 257 3 32 cML_o3 rIL_o3 1050 40 280 0 0 = (1032101, 7236136) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 194 63 63 29 257 3 32 cML_o3 rIL_o3 1050 40 240 1032101 7236136 = (6293156, 72743608) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 194 63 63 29 257 3 32 cML_o3 rIL_o3 1050 40 200 6293156 72743608 = (11630466, 262338020) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 194 63 63 29 257 3 32 cML_o3 rIL_o3 1050 40 160 11630466 262338020 = (15336106, 534833120) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 194 63 63 29 257 3 32 cML_o3 rIL_o3 1050 40 120 15336106 534833120 = (17362121, 761950039) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 194 63 63 29 257 3 32 cML_o3 rIL_o3 1050 40 80 17362121 761950039 = (17889321, 839602946) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 194 63 63 29 257 3 32 cML_o3 rIL_o3 1050 40 40 17889321 839602946 = (17893621, 840382203) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 194 63 63 29 257 3 32 cML_o3 rIL_o3 1050 40 0 17893621 840382203 = (17893621, 840382203) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 194 63 63 29 257 3 = (17893621, 840382203) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 63 + 257 = 40 + 280 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 280 = 40 + 240 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 240 = 40 + 200 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 200 = 40 + 160 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 160 = 40 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 120 = 40 + 80 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 80 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  exact hPK_o3_7
private theorem row_o3_ok : rowCheck win9.lo win9.hi 1 (win9.ones 3) = true := by
  change rowCheck 2391 2800 1 ⟨142, 194, 63, 63, 29, 3, 4842⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win9.o4: S=165, D=222, w=72, t=72, u=34, g=4, A=2056
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 735, 770, 804, 837, 869, 900, 930, 959, 987, 1014, 1040, 1065, 1089, 1112, 1134, 1155, 1175, 1194, 1212, 1229, 1245, 1260, 1274, 1287, 1299, 1310, 1320, 1329, 1337, 1344, 1350, 1355, 1359, 1362, 1364]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266, 1302, 1339]
private theorem hMF_o4 : cFastB 72 72 34 294 72 72 = 1365 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1365 = 36 := by decide +kernel
private theorem hML_o4 : buildCMid 72 72 34 294 (nmin (222 + 1) 72) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1365 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 222 72 72 34 = (255255, 32771830, 11881205) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 165 72 72 34 80 143 0 = 1025421 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 165 72 72 34 80 63 1025421 = 7930610 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 165 72 72 34 63 0 7930610 = 12378355 := by decide +kernel
private theorem hTR_o4 : triRankFastB 165 222 72 72 34 = 12378355 := by
  apply triRankFastB_of_chunk
  rw [show 222 + 1 = 80 + 143 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 143 = 80 + 63 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 222 72 72 34 294 4 36 cML_o4 rIL_o4 1365 40 326 0 0 = (1192751, 9549090) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 222 72 72 34 294 4 36 cML_o4 rIL_o4 1365 40 286 1192751 9549090 = (8029606, 93874912) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 222 72 72 34 294 4 36 cML_o4 rIL_o4 1365 40 246 8029606 93874912 = (16573290, 350778811) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 222 72 72 34 294 4 36 cML_o4 rIL_o4 1365 40 206 16573290 350778811 = (23109804, 782057161) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 222 72 72 34 294 4 36 cML_o4 rIL_o4 1365 40 166 23109804 782057161 = (27463424, 1240458081) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 222 72 72 34 294 4 36 cML_o4 rIL_o4 1365 40 126 27463424 1240458081 = (29643809, 1553166728) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 222 72 72 34 294 4 36 cML_o4 rIL_o4 1365 40 86 29643809 1553166728 = (30087059, 1632096805) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 222 72 72 34 294 4 36 cML_o4 rIL_o4 1365 40 46 30087059 1632096805 = (30087362, 1632162251) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 222 72 72 34 294 4 36 cML_o4 rIL_o4 1365 40 6 30087362 1632162251 = (30087362, 1632162251) := by decide +kernel
private theorem hPK_o4_9 : pluckerChunk 222 72 72 34 294 4 36 cML_o4 rIL_o4 1365 6 0 30087362 1632162251 = (30087362, 1632162251) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 222 72 72 34 294 4 = (30087362, 1632162251) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 72 + 294 = 40 + 326 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 326 = 40 + 286 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 286 = 40 + 246 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 246 = 40 + 206 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 206 = 40 + 166 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 166 = 40 + 126 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 126 = 40 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 86 = 40 + 46 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  rw [show 46 = 40 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_8]
  exact hPK_o4_9
private theorem row_o4_ok : rowCheck win9.lo win9.hi 1 (win9.ones 4) = true := by
  change rowCheck 2391 2800 1 ⟨165, 222, 72, 72, 34, 4, 2056⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win9.o5: S=184, D=249, w=84, t=83, u=41, g=5, A=1461
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 945, 987, 1028, 1068, 1107, 1145, 1182, 1218, 1253, 1287, 1320, 1352, 1383, 1413, 1442, 1470, 1497, 1523, 1548, 1572, 1595, 1617, 1638, 1658, 1677, 1695, 1712, 1728, 1743, 1757, 1770, 1782, 1793, 1803, 1812, 1820, 1827, 1833, 1838, 1842, 1845]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437, 1476, 1515, 1555, 1595, 1636, 1677, 1719, 1761, 1804]
private theorem hMF_o5 : cFastB 84 83 41 333 83 84 = 1847 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1847 = 42 := by decide +kernel
private theorem hML_o5 : buildCMid 84 83 41 333 (nmin (249 + 1) 83) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1847 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 249 84 83 41 = (384218, 55615487, 20873636) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 184 84 83 41 80 170 0 = 1259625 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 184 84 83 41 80 90 1259625 = 9665523 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 184 84 83 41 80 10 9665523 = 20422113 := by decide +kernel
private theorem hTR_o5_3 : triRankChunk 184 84 83 41 10 0 20422113 = 20461108 := by decide +kernel
private theorem hTR_o5 : triRankFastB 184 249 84 83 41 = 20461108 := by
  apply triRankFastB_of_chunk
  rw [show 249 + 1 = 80 + 170 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 170 = 80 + 90 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  rw [show 90 = 80 + 10 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_2]
  exact hTR_o5_3
private theorem hPK_o5_0 : pluckerChunk 249 84 83 41 333 5 42 cML_o5 rIL_o5 1847 40 377 0 0 = (1347451, 12129955) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 249 84 83 41 333 5 42 cML_o5 rIL_o5 1847 40 337 1347451 12129955 = (9386991, 116622705) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 249 84 83 41 333 5 42 cML_o5 rIL_o5 1847 40 297 9386991 116622705 = (22896840, 443859153) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 249 84 83 41 333 5 42 cML_o5 rIL_o5 1847 40 257 22896840 443859153 = (34104720, 1064434203) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 249 84 83 41 333 5 42 cML_o5 rIL_o5 1847 40 217 34104720 1064434203 = (42393300, 1846561943) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 249 84 83 41 333 5 42 cML_o5 rIL_o5 1847 40 177 42393300 1846561943 = (47726680, 2558819283) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 249 84 83 41 333 5 42 cML_o5 rIL_o5 1847 40 137 47726680 2558819283 = (50173876, 2978066126) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 249 84 83 41 333 5 42 cML_o5 rIL_o5 1847 40 97 50173876 2978066126 = (50584186, 3062607238) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 249 84 83 41 333 5 42 cML_o5 rIL_o5 1847 40 57 50584186 3062607238 = (50584186, 3062607238) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 249 84 83 41 333 5 42 cML_o5 rIL_o5 1847 40 17 50584186 3062607238 = (50584186, 3062607238) := by decide +kernel
private theorem hPK_o5_10 : pluckerChunk 249 84 83 41 333 5 42 cML_o5 rIL_o5 1847 17 0 50584186 3062607238 = (50584186, 3062607238) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 249 84 83 41 333 5 = (50584186, 3062607238) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 84 + 333 = 40 + 377 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 377 = 40 + 337 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 337 = 40 + 297 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 297 = 40 + 257 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 257 = 40 + 217 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 217 = 40 + 177 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 177 = 40 + 137 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 137 = 40 + 97 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 97 = 40 + 57 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  rw [show 57 = 40 + 17 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_9]
  exact hPK_o5_10
private theorem row_o5_ok : rowCheck win9.lo win9.hi 1 (win9.ones 5) = true := by
  change rowCheck 2391 2800 1 ⟨184, 249, 84, 83, 41, 5, 1461⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win9.o6: S=190, D=262, w=89, t=87, u=40, g=6, A=4274
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 902, 943, 984, 1025, 1066, 1107, 1148, 1189, 1230, 1270, 1309, 1347, 1384, 1420, 1455, 1489, 1522, 1554, 1585, 1615, 1644, 1672, 1699, 1725, 1750, 1774, 1797, 1819, 1840, 1860, 1879, 1897, 1914, 1930, 1945, 1959, 1972, 1984, 1995, 2005, 2014, 2022, 2029, 2035, 2040, 2044]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659, 1701, 1743, 1786, 1829, 1873, 1917, 1962, 2007]
private theorem hMF_o6 : cFastB 89 87 40 351 87 89 = 2047 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 2047 = 45 := by decide +kernel
private theorem hML_o6 : buildCMid 89 87 40 351 (nmin (262 + 1) 87) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 2047 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 262 89 87 40 = (447401, 68195763, 25622409) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 190 89 87 40 80 183 0 = 1178313 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 190 89 87 40 80 103 1178313 = 9594898 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 190 89 87 40 80 23 9594898 = 23549876 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 190 89 87 40 23 0 23549876 = 23948926 := by decide +kernel
private theorem hTR_o6 : triRankFastB 190 262 89 87 40 = 23948926 := by
  apply triRankFastB_of_chunk
  rw [show 262 + 1 = 80 + 183 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 183 = 80 + 103 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 103 = 80 + 23 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  exact hTR_o6_3
private theorem hPK_o6_0 : pluckerChunk 262 89 87 40 351 6 45 cML_o6 rIL_o6 2047 40 400 0 0 = (1418851, 14189474) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 262 89 87 40 351 6 45 cML_o6 rIL_o6 2047 40 360 1418851 14189474 = (9928191, 133207164) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 262 89 87 40 351 6 45 cML_o6 rIL_o6 2047 40 320 9928191 133207164 = (25580934, 503445143) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 262 89 87 40 351 6 45 cML_o6 rIL_o6 2047 40 280 25580934 503445143 = (39083440, 1217682158) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 262 89 87 40 351 6 45 cML_o6 rIL_o6 2047 40 240 39083440 1217682158 = (49384180, 2159976958) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 262 89 87 40 351 6 45 cML_o6 rIL_o6 2047 40 200 49384180 2159976958 = (56409720, 3079481358) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 262 89 87 40 351 6 45 cML_o6 rIL_o6 2047 40 160 56409720 3079481358 = (60176920, 3717406117) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 262 89 87 40 351 6 45 cML_o6 rIL_o6 2047 40 120 60176920 3717406117 = (61228650, 3933916913) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 262 89 87 40 351 6 45 cML_o6 rIL_o6 2047 40 80 61228650 3933916913 = (61252744, 3939732722) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 262 89 87 40 351 6 45 cML_o6 rIL_o6 2047 40 40 61252744 3939732722 = (61252744, 3939732722) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 262 89 87 40 351 6 45 cML_o6 rIL_o6 2047 40 0 61252744 3939732722 = (61252744, 3939732722) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 262 89 87 40 351 6 = (61252744, 3939732722) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 89 + 351 = 40 + 400 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 400 = 40 + 360 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 360 = 40 + 320 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 320 = 40 + 280 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 280 = 40 + 240 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 240 = 40 + 200 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 200 = 40 + 160 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 160 = 40 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 120 = 40 + 80 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 80 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  exact hPK_o6_10
private theorem row_o6_ok : rowCheck win9.lo win9.hi 1 (win9.ones 6) = true := by
  change rowCheck 2391 2800 1 ⟨190, 262, 89, 87, 40, 6, 4274⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win9.o7: S=202, D=271, w=87, t=85, u=42, g=7, A=2881
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 989, 1032, 1075, 1117, 1158, 1198, 1237, 1275, 1312, 1348, 1383, 1417, 1450, 1482, 1513, 1543, 1572, 1600, 1627, 1653, 1678, 1702, 1725, 1747, 1768, 1788, 1807, 1825, 1842, 1858, 1873, 1887, 1900, 1912, 1923, 1933, 1942, 1950, 1957, 1963, 1968, 1972]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852, 1896, 1941]
private theorem hMF_o7 : cFastB 87 85 42 358 85 87 = 1975 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1975 = 44 := by decide +kernel
private theorem hML_o7 : buildCMid 87 85 42 358 (nmin (271 + 1) 85) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1975 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 271 87 85 42 = (451416, 70646620, 25424497) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 202 87 85 42 80 192 0 = 1225359 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 202 87 85 42 80 112 1225359 = 9711029 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 202 87 85 42 80 32 9711029 = 25862801 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 202 87 85 42 32 0 25862801 = 26932441 := by decide +kernel
private theorem hTR_o7 : triRankFastB 202 271 87 85 42 = 26932441 := by
  apply triRankFastB_of_chunk
  rw [show 271 + 1 = 80 + 192 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 192 = 80 + 112 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 112 = 80 + 32 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 271 87 85 42 358 7 44 cML_o7 rIL_o7 1975 40 405 0 0 = (1466451, 16130637) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 271 87 85 42 358 7 44 cML_o7 rIL_o7 1975 40 365 1466451 16130637 = (10288991, 148294467) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 271 87 85 42 358 7 44 cML_o7 rIL_o7 1975 40 325 10288991 148294467 = (26111082, 553107281) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 271 87 85 42 358 7 44 cML_o7 rIL_o7 1975 40 285 26111082 553107281 = (39622814, 1319865122) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 271 87 85 42 358 7 44 cML_o7 rIL_o7 1975 40 245 39622814 1319865122 = (50015194, 2315743422) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 271 87 85 42 358 7 44 cML_o7 rIL_o7 1975 40 205 50015194 2315743422 = (57247574, 3294346522) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 271 87 85 42 358 7 44 cML_o7 rIL_o7 1975 40 165 57247574 3294346522 = (61323840, 4003637687) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 271 87 85 42 358 7 44 cML_o7 rIL_o7 1975 40 125 61323840 4003637687 = (62616690, 4276179586) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 271 87 85 42 358 7 44 cML_o7 rIL_o7 1975 40 85 62616690 4276179586 = (62671765, 4289696550) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 271 87 85 42 358 7 44 cML_o7 rIL_o7 1975 40 45 62671765 4289696550 = (62671765, 4289696550) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 271 87 85 42 358 7 44 cML_o7 rIL_o7 1975 40 5 62671765 4289696550 = (62671765, 4289696550) := by decide +kernel
private theorem hPK_o7_11 : pluckerChunk 271 87 85 42 358 7 44 cML_o7 rIL_o7 1975 5 0 62671765 4289696550 = (62671765, 4289696550) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 271 87 85 42 358 7 = (62671765, 4289696550) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 87 + 358 = 40 + 405 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 405 = 40 + 365 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 365 = 40 + 325 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 325 = 40 + 285 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 285 = 40 + 245 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 245 = 40 + 205 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 205 = 40 + 165 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 165 = 40 + 125 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 125 = 40 + 85 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 85 = 40 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  rw [show 45 = 40 + 5 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_10]
  exact hPK_o7_11
private theorem row_o7_ok : rowCheck win9.lo win9.hi 1 (win9.ones 7) = true := by
  change rowCheck 2391 2800 1 ⟨202, 271, 87, 85, 42, 7, 2881⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win9.o8: S=191, D=260, w=83, t=83, u=35, g=8, A=431344
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 738, 774, 810, 846, 882, 918, 954, 990, 1026, 1062, 1098, 1134, 1169, 1203, 1236, 1268, 1299, 1329, 1358, 1386, 1413, 1439, 1464, 1488, 1511, 1533, 1554, 1574, 1593, 1611, 1628, 1644, 1659, 1673, 1686, 1698, 1709, 1719, 1728, 1736, 1743, 1749, 1754, 1758, 1761, 1763]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741]
private theorem hMF_o8 : cFastB 83 83 35 343 83 83 = 1764 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1764 = 42 := by decide +kernel
private theorem hML_o8 : buildCMid 83 83 35 343 (nmin (260 + 1) 83) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1764 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 260 83 83 35 = (387198, 58098516, 20596002) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 191 83 83 35 80 181 0 = 1018970 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 191 83 83 35 80 101 1018970 = 8550000 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 191 83 83 35 80 21 8550000 = 21131086 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 191 83 83 35 21 0 21131086 = 21442782 := by decide +kernel
private theorem hTR_o8 : triRankFastB 191 260 83 83 35 = 21442782 := by
  apply triRankFastB_of_chunk
  rw [show 260 + 1 = 80 + 181 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 181 = 80 + 101 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 101 = 80 + 21 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 260 83 83 35 343 8 42 cML_o8 rIL_o8 1764 40 386 0 0 = (1395051, 16742220) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 260 83 83 35 343 8 42 cML_o8 rIL_o8 1764 40 346 1395051 16742220 = (9732221, 150292999) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 260 83 83 35 343 8 42 cML_o8 rIL_o8 1764 40 306 9732221 150292999 = (23097872, 544328476) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 260 83 83 35 343 8 42 cML_o8 rIL_o8 1764 40 266 23097872 544328476 = (34049102, 1239272251) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 260 83 83 35 343 8 42 cML_o8 rIL_o8 1764 40 226 34049102 1239272251 = (42188942, 2077233411) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 260 83 83 35 343 8 42 cML_o8 rIL_o8 1764 40 186 42188942 2077233411 = (47506382, 2833968971) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 260 83 83 35 343 8 42 cML_o8 rIL_o8 1764 40 146 47506382 2833968971 = (50033853, 3290184092) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 260 83 83 35 343 8 42 cML_o8 rIL_o8 1764 40 106 50033853 3290184092 = (50488543, 3388310894) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 260 83 83 35 343 8 42 cML_o8 rIL_o8 1764 40 66 50488543 3388310894 = (50488566, 3388316817) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 260 83 83 35 343 8 42 cML_o8 rIL_o8 1764 40 26 50488566 3388316817 = (50488566, 3388316817) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 260 83 83 35 343 8 42 cML_o8 rIL_o8 1764 26 0 50488566 3388316817 = (50488566, 3388316817) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 260 83 83 35 343 8 = (50488566, 3388316817) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 83 + 343 = 40 + 386 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 386 = 40 + 346 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 346 = 40 + 306 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 306 = 40 + 266 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 266 = 40 + 226 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 226 = 40 + 186 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 186 = 40 + 146 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 146 = 40 + 106 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 106 = 40 + 66 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 66 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  exact hPK_o8_10
private theorem row_o8_ok : rowCheck win9.lo win9.hi 1 (win9.ones 8) = true := by
  change rowCheck 2391 2800 1 ⟨191, 260, 83, 83, 35, 8, 431344⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win9.o9: S=143, D=194, w=62, t=62, u=28, g=1, A=796
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 609, 637, 664, 690, 715, 739, 762, 784, 805, 825, 844, 862, 879, 895, 910, 924, 937, 949, 960, 970, 979, 987, 994, 1000, 1005, 1009, 1012, 1014]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989]
private theorem hMF_o9 : cFastB 62 62 28 256 62 62 = 1015 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1015 = 31 := by decide +kernel
private theorem hML_o9 : buildCMid 62 62 28 256 (nmin (194 + 1) 62) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1015 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 194 62 62 28 = (166460, 18639460, 6650280) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 143 62 62 28 80 115 0 = 822226 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 143 62 62 28 80 35 822226 = 6035474 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 143 62 62 28 35 0 6035474 = 6942275 := by decide +kernel
private theorem hTR_o9 : triRankFastB 143 194 62 62 28 = 6942275 := by
  apply triRankFastB_of_chunk
  rw [show 194 + 1 = 80 + 115 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 115 = 80 + 35 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 194 62 62 28 256 1 31 cML_o9 rIL_o9 1015 40 278 0 0 = (1044001, 5231112) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 194 62 62 28 256 1 31 cML_o9 rIL_o9 1015 40 238 1044001 5231112 = (6292231, 59598618) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 194 62 62 28 256 1 31 cML_o9 rIL_o9 1015 40 198 6292231 59598618 = (11613445, 230480364) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 194 62 62 28 256 1 31 cML_o9 rIL_o9 1015 40 158 11613445 230480364 = (15375745, 492426064) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 194 62 62 28 256 1 31 cML_o9 rIL_o9 1015 40 118 15375745 492426064 = (17514160, 724074829) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 194 62 62 28 256 1 31 cML_o9 rIL_o9 1015 40 78 17514160 724074829 = (18154960, 816355555) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 194 62 62 28 256 1 31 cML_o9 rIL_o9 1015 40 38 18154960 816355555 = (18168190, 818693003) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 194 62 62 28 256 1 31 cML_o9 rIL_o9 1015 38 0 18168190 818693003 = (18168190, 818693003) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 194 62 62 28 256 1 = (18168190, 818693003) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 62 + 256 = 40 + 278 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 278 = 40 + 238 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 238 = 40 + 198 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 198 = 40 + 158 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 158 = 40 + 118 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 118 = 40 + 78 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 78 = 40 + 38 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  exact hPK_o9_7
private theorem row_o9_ok : rowCheck win9.lo win9.hi 1 (win9.ones 9) = true := by
  change rowCheck 2391 2800 1 ⟨143, 194, 62, 62, 28, 1, 796⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win9.h0: S=44, D=60, w=18, t=18, u=8, g=1, A=74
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
private theorem row_h0_ok : rowCheck win9.lo win9.hi 2 (win9.h0) = true := by
  change rowCheck 2391 2800 2 ⟨44, 60, 18, 18, 8, 1, 74⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win9.h1: S=101, D=137, w=44, t=44, u=20, g=12, A=142
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 335, 354, 372, 389, 405, 420, 434, 447, 459, 470, 480, 489, 497, 504, 510, 515, 519, 522, 524]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442, 468, 495, 522]
private theorem hMF_h1 : cFastB 44 44 20 181 44 44 = 525 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 525 = 22 := by decide +kernel
private theorem hML_h1 : buildCMid 44 44 20 181 (nmin (137 + 1) 44) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 12 525 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 137 44 44 20 = (60900, 4818275, 1723610) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 101 44 44 20 80 58 0 = 611975 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 101 44 44 20 58 0 611975 = 1797600 := by decide +kernel
private theorem hTR_h1 : triRankFastB 101 137 44 44 20 = 1797600 := by
  apply triRankFastB_of_chunk
  rw [show 137 + 1 = 80 + 58 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  exact hTR_h1_1
private theorem hPK_h1_0 : pluckerChunk 137 44 44 20 181 12 22 cML_h1 rIL_h1 525 40 185 0 0 = (639401, 10252471) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 137 44 44 20 181 12 22 cML_h1 rIL_h1 525 40 145 639401 10252471 = (2371845, 64941708) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 137 44 44 20 181 12 22 cML_h1 rIL_h1 525 40 105 2371845 64941708 = (3292305, 128937568) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 137 44 44 20 181 12 22 cML_h1 rIL_h1 525 40 65 3292305 128937568 = (3455394, 145695144) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 137 44 44 20 181 12 22 cML_h1 rIL_h1 525 40 25 3455394 145695144 = (3455394, 145695144) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 137 44 44 20 181 12 22 cML_h1 rIL_h1 525 25 0 3455394 145695144 = (3455394, 145695144) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 137 44 44 20 181 12 = (3455394, 145695144) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 44 + 181 = 40 + 185 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 185 = 40 + 145 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 145 = 40 + 105 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 105 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  exact hPK_h1_5
private theorem row_h1_ok : rowCheck win9.lo win9.hi 2 (win9.h1) = true := by
  change rowCheck 2391 2800 2 ⟨101, 137, 44, 44, 20, 12, 142⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win9_ok : windowCheck win9 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
