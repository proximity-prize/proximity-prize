import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win17.o0: S=111, D=151, w=48, t=48, u=22, g=0, A=84022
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
private theorem row_o0_ok : rowCheck win17.lo win17.hi 1 (win17.ones 0) = true := by
  change rowCheck 3081 3200 1 ⟨111, 151, 48, 48, 22, 0, 84022⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win17.o1: S=126, D=172, w=54, t=54, u=26, g=1, A=281868
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 458, 483, 507, 530, 552, 573, 593, 612, 630, 647, 663, 678, 692, 705, 717, 728, 738, 747, 755, 762, 768, 773, 777, 780, 782]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781]
private theorem hMF_o1 : cFastB 54 54 26 226 54 54 = 783 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 783 = 27 := by decide +kernel
private theorem hML_o1 : buildCMid 54 54 26 226 (nmin (172 + 1) 54) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 783 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 172 54 54 26 = (114318, 11323485, 3992112) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 126 54 54 26 80 93 0 = 691046 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 126 54 54 26 80 13 691046 = 4129068 := by decide +kernel
private theorem hTR_o1_2 : triRankChunk 126 54 54 26 13 0 4129068 = 4182303 := by decide +kernel
private theorem hTR_o1 : triRankFastB 126 172 54 54 26 = 4182303 := by
  apply triRankFastB_of_chunk
  rw [show 172 + 1 = 80 + 93 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  rw [show 93 = 80 + 13 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_1]
  exact hTR_o1_2
private theorem hPK_o1_0 : pluckerChunk 172 54 54 26 226 1 27 cML_o1 rIL_o1 783 40 240 0 0 = (913101, 4580154) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 172 54 54 26 226 1 27 cML_o1 rIL_o1 783 40 200 913101 4580154 = (4779042, 50887583) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 172 54 54 26 226 1 27 cML_o1 rIL_o1 783 40 160 4779042 50887583 = (8074072, 180904862) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 172 54 54 26 226 1 27 cML_o1 rIL_o1 783 40 120 8074072 180904862 = (10126212, 341260042) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 172 54 54 26 226 1 27 cML_o1 rIL_o1 783 40 80 10126212 341260042 = (10946006, 435585930) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 172 54 54 26 226 1 27 cML_o1 rIL_o1 783 40 40 10946006 435585930 = (11004142, 444096414) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 172 54 54 26 226 1 27 cML_o1 rIL_o1 783 40 0 11004142 444096414 = (11004142, 444096414) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 172 54 54 26 226 1 = (11004142, 444096414) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 54 + 226 = 40 + 240 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 240 = 40 + 200 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 200 = 40 + 160 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 160 = 40 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 120 = 40 + 80 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 80 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win17.lo win17.hi 1 (win17.ones 1) = true := by
  change rowCheck 3081 3200 1 ⟨126, 172, 54, 54, 26, 1, 281868⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win17.o2: S=141, D=192, w=61, t=59, u=28, g=2, A=84022
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 608, 635, 661, 686, 710, 733, 755, 776, 796, 815, 833, 850, 866, 881, 895, 908, 920, 931, 941, 950, 958, 965, 971, 976, 980]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891, 921, 952]
private theorem hMF_o2 : cFastB 61 59 28 253 59 61 = 983 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 983 = 31 := by decide +kernel
private theorem hML_o2 : buildCMid 61 59 28 253 (nmin (192 + 1) 59) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 983 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 192 61 59 28 = (159827, 17692856, 6282195) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 141 61 59 28 80 113 0 = 783545 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 141 61 59 28 80 33 783545 = 5786630 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 141 61 59 28 33 0 5786630 = 6550200 := by decide +kernel
private theorem hTR_o2 : triRankFastB 141 192 61 59 28 = 6550200 := by
  apply triRankFastB_of_chunk
  rw [show 192 + 1 = 80 + 113 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 113 = 80 + 33 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 192 61 59 28 253 2 31 cML_o2 rIL_o2 983 40 274 0 0 = (1026151, 6168496) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 192 61 59 28 253 2 31 cML_o2 rIL_o2 983 40 234 1026151 6168496 = (6084576, 65286429) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 192 61 59 28 253 2 31 cML_o2 rIL_o2 983 40 194 6084576 65286429 = (11052448, 240597008) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 192 61 59 28 253 2 31 cML_o2 rIL_o2 983 40 154 11052448 240597008 = (14486908, 492894168) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 192 61 59 28 253 2 31 cML_o2 rIL_o2 983 40 114 14486908 492894168 = (16349067, 701380293) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 192 61 59 28 253 2 31 cML_o2 rIL_o2 983 40 74 16349067 701380293 = (16816177, 769976198) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 192 61 59 28 253 2 31 cML_o2 rIL_o2 983 40 34 16816177 769976198 = (16818735, 770439046) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 192 61 59 28 253 2 31 cML_o2 rIL_o2 983 34 0 16818735 770439046 = (16818735, 770439046) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 192 61 59 28 253 2 = (16818735, 770439046) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 61 + 253 = 40 + 274 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 274 = 40 + 234 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 234 = 40 + 194 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 194 = 40 + 154 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 154 = 40 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 114 = 40 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 74 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  exact hPK_o2_7
private theorem row_o2_ok : rowCheck win17.lo win17.hi 1 (win17.ones 2) = true := by
  change rowCheck 3081 3200 1 ⟨141, 192, 61, 59, 28, 2, 84022⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win17.o3: S=155, D=211, w=67, t=67, u=31, g=3, A=11728
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 624, 656, 688, 719, 749, 778, 806, 833, 859, 884, 908, 931, 953, 974, 994, 1013, 1031, 1048, 1064, 1079, 1093, 1106, 1118, 1129, 1139, 1148, 1156, 1163, 1169, 1174, 1178, 1181, 1183]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138, 1172]
private theorem hMF_o3 : cFastB 67 67 31 278 67 67 = 1184 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 1184 = 34 := by decide +kernel
private theorem hML_o3 : buildCMid 67 67 31 278 (nmin (211 + 1) 67) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 1184 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 211 67 67 31 = (211344, 25718848, 9146048) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 155 67 67 31 80 132 0 = 853855 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 155 67 67 31 80 52 853855 = 6859919 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 155 67 67 31 52 0 6859919 = 9515211 := by decide +kernel
private theorem hTR_o3 : triRankFastB 155 211 67 67 31 = 9515211 := by
  apply triRankFastB_of_chunk
  rw [show 211 + 1 = 80 + 132 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 132 = 80 + 52 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 211 67 67 31 278 3 34 cML_o3 rIL_o3 1184 40 305 0 0 = (1133251, 7941449) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 211 67 67 31 278 3 34 cML_o3 rIL_o3 1184 40 265 1133251 7941449 = (7296983, 80854390) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 211 67 67 31 278 3 34 cML_o3 rIL_o3 1184 40 225 7296983 80854390 = (14199090, 302538840) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 211 67 67 31 278 3 34 cML_o3 rIL_o3 1184 40 185 14199090 302538840 = (19306744, 655993902) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 211 67 67 31 278 3 34 cML_o3 rIL_o3 1184 40 145 19306744 655993902 = (22520064, 1004133862) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 211 67 67 31 278 3 34 cML_o3 rIL_o3 1184 40 105 22520064 1004133862 = (23877115, 1201800972) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 211 67 67 31 278 3 34 cML_o3 rIL_o3 1184 40 65 23877115 1201800972 = (24020860, 1227443714) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 211 67 67 31 278 3 34 cML_o3 rIL_o3 1184 40 25 24020860 1227443714 = (24020860, 1227443714) := by decide +kernel
private theorem hPK_o3_8 : pluckerChunk 211 67 67 31 278 3 34 cML_o3 rIL_o3 1184 25 0 24020860 1227443714 = (24020860, 1227443714) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 211 67 67 31 278 3 = (24020860, 1227443714) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 67 + 278 = 40 + 305 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 305 = 40 + 265 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 265 = 40 + 225 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 225 = 40 + 185 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 185 = 40 + 145 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 145 = 40 + 105 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 105 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_7]
  exact hPK_o3_8
private theorem row_o3_ok : rowCheck win17.lo win17.hi 1 (win17.ones 3) = true := by
  change rowCheck 3081 3200 1 ⟨155, 211, 67, 67, 31, 3, 11728⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win17.o4: S=172, D=234, w=75, t=74, u=35, g=4, A=5324
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 738, 774, 810, 846, 881, 915, 948, 980, 1011, 1041, 1070, 1098, 1125, 1151, 1176, 1200, 1223, 1245, 1266, 1286, 1305, 1323, 1340, 1356, 1371, 1385, 1398, 1410, 1421, 1431, 1440, 1448, 1455, 1461, 1466, 1470, 1473]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266, 1302, 1339, 1376, 1414, 1452]
private theorem hMF_o4 : cFastB 75 74 35 309 74 75 = 1475 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1475 = 38 := by decide +kernel
private theorem hML_o4 : buildCMid 75 74 35 309 (nmin (234 + 1) 74) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1475 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 234 75 74 35 = (291350, 39364800, 14120550) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 172 75 74 35 80 155 0 = 963866 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 172 75 74 35 80 75 963866 = 7919220 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 172 75 74 35 75 0 7919220 = 14536620 := by decide +kernel
private theorem hTR_o4 : triRankFastB 172 234 75 74 35 = 14536620 := by
  apply triRankFastB_of_chunk
  rw [show 234 + 1 = 80 + 155 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 155 = 80 + 75 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 234 75 74 35 309 4 38 cML_o4 rIL_o4 1475 40 344 0 0 = (1264151, 10118358) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 234 75 74 35 309 4 38 cML_o4 rIL_o4 1475 40 304 1264151 10118358 = (8677861, 100059600) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 234 75 74 35 309 4 38 cML_o4 rIL_o4 1475 40 264 8677861 100059600 = (18660239, 379780580) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 234 75 74 35 309 4 38 cML_o4 rIL_o4 1475 40 224 18660239 379780580 = (26540594, 874572838) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 234 75 74 35 309 4 38 cML_o4 rIL_o4 1475 40 184 26540594 874572838 = (32064934, 1439068738) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 234 75 74 35 309 4 38 cML_o4 rIL_o4 1475 40 144 32064934 1439068738 = (35229864, 1885048587) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 234 75 74 35 309 4 38 cML_o4 rIL_o4 1475 40 104 35229864 1885048587 = (36245874, 2065173412) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 234 75 74 35 309 4 38 cML_o4 rIL_o4 1475 40 64 36245874 2065173412 = (36284913, 2073401116) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 234 75 74 35 309 4 38 cML_o4 rIL_o4 1475 40 24 36284913 2073401116 = (36284913, 2073401116) := by decide +kernel
private theorem hPK_o4_9 : pluckerChunk 234 75 74 35 309 4 38 cML_o4 rIL_o4 1475 24 0 36284913 2073401116 = (36284913, 2073401116) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 234 75 74 35 309 4 = (36284913, 2073401116) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 75 + 309 = 40 + 344 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 344 = 40 + 304 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 304 = 40 + 264 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 264 = 40 + 224 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 224 = 40 + 184 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 184 = 40 + 144 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 144 = 40 + 104 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 104 = 40 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  rw [show 64 = 40 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_8]
  exact hPK_o4_9
private theorem row_o4_ok : rowCheck win17.lo win17.hi 1 (win17.ones 4) = true := by
  change rowCheck 3081 3200 1 ⟨172, 234, 75, 74, 35, 4, 5324⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win17.o5: S=185, D=251, w=81, t=81, u=39, g=5, A=5485
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 860, 900, 940, 979, 1017, 1054, 1090, 1125, 1159, 1192, 1224, 1255, 1285, 1314, 1342, 1369, 1395, 1420, 1444, 1467, 1489, 1510, 1530, 1549, 1567, 1584, 1600, 1615, 1629, 1642, 1654, 1665, 1675, 1684, 1692, 1699, 1705, 1710, 1714, 1717, 1719]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437, 1476, 1515, 1555, 1595, 1636, 1677, 1719]
private theorem hMF_o5 : cFastB 81 81 39 332 81 81 = 1720 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1720 = 41 := by decide +kernel
private theorem hML_o5 : buildCMid 81 81 39 332 (nmin (251 + 1) 81) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1720 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 251 81 81 39 = (363780, 52773900, 19078140) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 185 81 81 39 80 172 0 = 1074105 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 185 81 81 39 80 92 1074105 = 8750435 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 185 81 81 39 80 12 8750435 = 19496298 := by decide +kernel
private theorem hTR_o5_3 : triRankChunk 185 81 81 39 12 0 19496298 = 19560635 := by decide +kernel
private theorem hTR_o5 : triRankFastB 185 251 81 81 39 = 19560635 := by
  apply triRankFastB_of_chunk
  rw [show 251 + 1 = 80 + 172 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 172 = 80 + 92 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  rw [show 92 = 80 + 12 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_2]
  exact hTR_o5_3
private theorem hPK_o5_0 : pluckerChunk 251 81 81 39 332 5 41 cML_o5 rIL_o5 1720 40 373 0 0 = (1359351, 12236733) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 251 81 81 39 332 5 41 cML_o5 rIL_o5 1720 40 333 1359351 12236733 = (9477191, 117732083) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 251 81 81 39 332 5 41 cML_o5 rIL_o5 1720 40 293 9477191 117732083 = (22240678, 446691422) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 251 81 81 39 332 5 41 cML_o5 rIL_o5 1720 40 253 22240678 446691422 = (32697051, 1058780679) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 251 81 81 39 332 5 41 cML_o5 rIL_o5 1720 40 213 32697051 1058780679 = (40419571, 1814178319) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 251 81 81 39 332 5 41 cML_o5 rIL_o5 1720 40 173 40419571 1814178319 = (45390091, 2495249559) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 251 81 81 39 332 5 41 cML_o5 rIL_o5 1720 40 133 45390091 2495249559 = (47664727, 2892826866) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 251 81 81 39 332 5 41 cML_o5 rIL_o5 1720 40 93 47664727 2892826866 = (48032397, 2969765687) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 251 81 81 39 332 5 41 cML_o5 rIL_o5 1720 40 53 48032397 2969765687 = (48032397, 2969765687) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 251 81 81 39 332 5 41 cML_o5 rIL_o5 1720 40 13 48032397 2969765687 = (48032397, 2969765687) := by decide +kernel
private theorem hPK_o5_10 : pluckerChunk 251 81 81 39 332 5 41 cML_o5 rIL_o5 1720 13 0 48032397 2969765687 = (48032397, 2969765687) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 251 81 81 39 332 5 = (48032397, 2969765687) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 81 + 332 = 40 + 373 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 373 = 40 + 333 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 333 = 40 + 293 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 293 = 40 + 253 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 253 = 40 + 213 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 213 = 40 + 173 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 173 = 40 + 133 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 133 = 40 + 93 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 93 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_9]
  exact hPK_o5_10
private theorem row_o5_ok : rowCheck win17.lo win17.hi 1 (win17.ones 5) = true := by
  change rowCheck 3081 3200 1 ⟨185, 251, 81, 81, 39, 5, 5485⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win17.o6: S=199, D=270, w=87, t=87, u=40, g=6, A=5473
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 902, 943, 984, 1025, 1066, 1107, 1148, 1188, 1227, 1265, 1302, 1338, 1373, 1407, 1440, 1472, 1503, 1533, 1562, 1590, 1617, 1643, 1668, 1692, 1715, 1737, 1758, 1778, 1797, 1815, 1832, 1848, 1863, 1877, 1890, 1902, 1913, 1923, 1932, 1940, 1947, 1953, 1958, 1962, 1965, 1967]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659, 1701, 1743, 1786, 1829, 1873, 1917, 1962]
private theorem hMF_o6 : cFastB 87 87 40 357 87 87 = 1968 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1968 = 44 := by decide +kernel
private theorem hML_o6 : buildCMid 87 87 40 357 (nmin (270 + 1) 87) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1968 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 270 87 87 40 = (447720, 69853504, 25165308) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 199 87 87 40 80 191 0 = 1135753 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 199 87 87 40 80 111 1135753 = 9327537 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 199 87 87 40 80 31 9327537 = 24930849 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 199 87 87 40 31 0 24930849 = 25893833 := by decide +kernel
private theorem hTR_o6 : triRankFastB 199 270 87 87 40 = 25893833 := by
  apply triRankFastB_of_chunk
  rw [show 270 + 1 = 80 + 191 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 191 = 80 + 111 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 111 = 80 + 31 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  exact hTR_o6_3
private theorem hPK_o6_0 : pluckerChunk 270 87 87 40 357 6 44 cML_o6 rIL_o6 1968 40 404 0 0 = (1466451, 14664186) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 270 87 87 40 357 6 44 cML_o6 rIL_o6 1968 40 364 1466451 14664186 = (10288991, 138005476) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 270 87 87 40 357 6 44 cML_o6 rIL_o6 1968 40 324 10288991 138005476 = (26076343, 522445675) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 270 87 87 40 357 6 44 cML_o6 rIL_o6 1968 40 284 26076343 522445675 = (39616310, 1263496562) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 270 87 87 40 357 6 44 cML_o6 rIL_o6 1968 40 244 39616310 1263496562 = (50060150, 2241291802) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 270 87 87 40 357 6 44 cML_o6 rIL_o6 1968 40 204 50060150 2241291802 = (57355190, 3212290242) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 270 87 87 40 357 6 44 cML_o6 rIL_o6 1968 40 164 57355190 3212290242 = (61505196, 3925320250) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 270 87 87 40 357 6 44 cML_o6 rIL_o6 1968 40 124 61505196 3925320250 = (62863626, 4208788937) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 270 87 87 40 357 6 44 cML_o6 rIL_o6 1968 40 84 62863626 4208788937 = (62930297, 4224998833) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 270 87 87 40 357 6 44 cML_o6 rIL_o6 1968 40 44 62930297 4224998833 = (62930297, 4224998833) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 270 87 87 40 357 6 44 cML_o6 rIL_o6 1968 40 4 62930297 4224998833 = (62930297, 4224998833) := by decide +kernel
private theorem hPK_o6_11 : pluckerChunk 270 87 87 40 357 6 44 cML_o6 rIL_o6 1968 4 0 62930297 4224998833 = (62930297, 4224998833) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 270 87 87 40 357 6 = (62930297, 4224998833) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 87 + 357 = 40 + 404 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 404 = 40 + 364 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 364 = 40 + 324 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 324 = 40 + 284 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 284 = 40 + 244 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 244 = 40 + 204 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 204 = 40 + 164 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 164 = 40 + 124 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 124 = 40 + 84 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 84 = 40 + 44 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  rw [show 44 = 40 + 4 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_10]
  exact hPK_o6_11
private theorem row_o6_ok : rowCheck win17.lo win17.hi 1 (win17.ones 6) = true := by
  change rowCheck 3081 3200 1 ⟨199, 270, 87, 87, 40, 6, 5473⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win17.o7: S=205, D=279, w=89, t=87, u=39, g=7, A=168680
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 860, 900, 940, 980, 1020, 1060, 1100, 1140, 1180, 1220, 1260, 1299, 1337, 1374, 1410, 1445, 1479, 1512, 1544, 1575, 1605, 1634, 1662, 1689, 1715, 1740, 1764, 1787, 1809, 1830, 1850, 1869, 1887, 1904, 1920, 1935, 1949, 1962, 1974, 1985, 1995, 2004, 2012, 2019, 2025, 2030, 2034]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852, 1896, 1941, 1986, 2032]
private theorem hMF_o7 : cFastB 89 87 39 368 87 89 = 2037 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 2037 = 45 := by decide +kernel
private theorem hML_o7 : buildCMid 89 87 39 368 (nmin (279 + 1) 87) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 2037 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 279 89 87 39 = (479845, 77245412, 27471637) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 205 89 87 39 80 200 0 = 1087338 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 205 89 87 39 80 120 1087338 = 9196373 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 205 89 87 39 80 40 9196373 = 26509026 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 205 89 87 39 40 0 26509026 = 28526636 := by decide +kernel
private theorem hTR_o7 : triRankFastB 205 279 89 87 39 = 28526636 := by
  apply triRankFastB_of_chunk
  rw [show 279 + 1 = 80 + 200 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 200 = 80 + 120 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 120 = 80 + 40 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 279 89 87 39 368 7 45 cML_o7 rIL_o7 2037 40 417 0 0 = (1514051, 16652949) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 279 89 87 39 368 7 45 cML_o7 rIL_o7 2037 40 377 1514051 16652949 = (10649791, 153453579) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 279 89 87 39 368 7 45 cML_o7 rIL_o7 2037 40 337 10649791 153453579 = (27476802, 574657039) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 279 89 87 39 368 7 45 cML_o7 rIL_o7 2037 40 297 27476802 574657039 = (42119381, 1382518543) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 279 89 87 39 368 7 45 cML_o7 rIL_o7 2037 40 257 42119381 1382518543 = (53561401, 2458607543) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 279 89 87 39 368 7 45 cML_o7 rIL_o7 2037 40 217 53561401 2458607543 = (61744221, 3551938143) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 279 89 87 39 368 7 45 cML_o7 rIL_o7 2037 40 177 61744221 3551938143 = (66668097, 4401824260) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 279 89 87 39 368 7 45 cML_o7 rIL_o7 2037 40 137 66668097 4401824260 = (68552107, 4797533330) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 279 89 87 39 368 7 45 cML_o7 rIL_o7 2037 40 97 68552107 4797533330 = (68726377, 4840148053) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 279 89 87 39 368 7 45 cML_o7 rIL_o7 2037 40 57 68726377 4840148053 = (68726377, 4840148053) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 279 89 87 39 368 7 45 cML_o7 rIL_o7 2037 40 17 68726377 4840148053 = (68726377, 4840148053) := by decide +kernel
private theorem hPK_o7_11 : pluckerChunk 279 89 87 39 368 7 45 cML_o7 rIL_o7 2037 17 0 68726377 4840148053 = (68726377, 4840148053) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 279 89 87 39 368 7 = (68726377, 4840148053) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 89 + 368 = 40 + 417 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 417 = 40 + 377 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 377 = 40 + 337 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 337 = 40 + 297 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 297 = 40 + 257 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 257 = 40 + 217 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 217 = 40 + 177 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 177 = 40 + 137 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 137 = 40 + 97 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 97 = 40 + 57 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  rw [show 57 = 40 + 17 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_10]
  exact hPK_o7_11
private theorem row_o7_ok : rowCheck win17.lo win17.hi 1 (win17.ones 7) = true := by
  change rowCheck 3081 3200 1 ⟨205, 279, 89, 87, 39, 7, 168680⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win17.o8: S=214, D=291, w=93, t=93, u=43, g=8, A=260268
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1034, 1078, 1122, 1166, 1210, 1254, 1298, 1341, 1383, 1424, 1464, 1503, 1541, 1578, 1614, 1649, 1683, 1716, 1748, 1779, 1809, 1838, 1866, 1893, 1919, 1944, 1968, 1991, 2013, 2034, 2054, 2073, 2091, 2108, 2124, 2139, 2153, 2166, 2178, 2189, 2199, 2208, 2216, 2223, 2229, 2234, 2238, 2241, 2243]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101, 2148, 2196]
private theorem hMF_o8 : cFastB 93 93 43 384 93 93 = 2244 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 2244 = 47 := by decide +kernel
private theorem hML_o8 : buildCMid 93 93 43 384 (nmin (291 + 1) 93) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 2244 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 291 93 93 43 = (550902, 92540690, 33129646) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 214 93 93 43 80 212 0 = 1159413 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 214 93 93 43 80 132 1159413 = 9742332 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 214 93 93 43 80 52 9742332 = 29858025 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 214 93 93 43 52 0 29858025 = 34197395 := by decide +kernel
private theorem hTR_o8 : triRankFastB 214 291 93 93 43 = 34197395 := by
  apply triRankFastB_of_chunk
  rw [show 291 + 1 = 80 + 212 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 212 = 80 + 132 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 132 = 80 + 52 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 291 93 93 43 384 8 47 cML_o8 rIL_o8 2244 40 437 0 0 = (1579501, 18950629) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 291 93 93 43 384 8 47 cML_o8 rIL_o8 2244 40 397 1579501 18950629 = (11145891, 171693249) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 291 93 93 43 384 8 47 cML_o8 rIL_o8 2244 40 357 11145891 171693249 = (30194620, 639773399) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 291 93 93 43 384 8 47 cML_o8 rIL_o8 2244 40 317 30194620 639773399 = (47424906, 1552455110) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 291 93 93 43 384 8 47 cML_o8 rIL_o8 2244 40 277 47424906 1552455110 = (61166891, 2808510267) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 291 93 93 43 384 8 47 cML_o8 rIL_o8 2244 40 237 61166891 2808510267 = (71318491, 4138864307) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 291 93 93 43 384 8 47 cML_o8 rIL_o8 2244 40 197 71318491 4138864307 = (77879691, 5256287147) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 291 93 93 43 384 8 47 cML_o8 rIL_o8 2244 40 157 77879691 5256287147 = (80940221, 5893985262) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 291 93 93 43 384 8 47 cML_o8 rIL_o8 2244 40 117 80940221 5893985262 = (81511061, 6033347870) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 291 93 93 43 384 8 47 cML_o8 rIL_o8 2244 40 77 81511061 6033347870 = (81511253, 6033402702) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 291 93 93 43 384 8 47 cML_o8 rIL_o8 2244 40 37 81511253 6033402702 = (81511253, 6033402702) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 291 93 93 43 384 8 47 cML_o8 rIL_o8 2244 37 0 81511253 6033402702 = (81511253, 6033402702) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 291 93 93 43 384 8 = (81511253, 6033402702) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 93 + 384 = 40 + 437 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 437 = 40 + 397 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 397 = 40 + 357 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 357 = 40 + 317 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 317 = 40 + 277 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 277 = 40 + 237 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 237 = 40 + 197 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 197 = 40 + 157 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 157 = 40 + 117 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 117 = 40 + 77 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 77 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  exact hPK_o8_11
private theorem row_o8_ok : rowCheck win17.lo win17.hi 1 (win17.ones 8) = true := by
  change rowCheck 3081 3200 1 ⟨214, 291, 93, 93, 43, 8, 260268⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win17.o9: S=168, D=228, w=75, t=75, u=36, g=1, A=797
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 740, 777, 814, 850, 885, 919, 952, 984, 1015, 1045, 1074, 1102, 1129, 1155, 1180, 1204, 1227, 1249, 1270, 1290, 1309, 1327, 1344, 1360, 1375, 1389, 1402, 1414, 1425, 1435, 1444, 1452, 1459, 1465, 1470, 1474, 1477, 1479]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222, 1257, 1293, 1329, 1366, 1403, 1441, 1479]
private theorem hMF_o9 : cFastB 75 75 36 303 75 75 = 1480 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1480 = 38 := by decide +kernel
private theorem hML_o9 : buildCMid 75 75 36 303 (nmin (228 + 1) 75) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1480 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 228 75 75 36 = (283420, 37441040, 13748386) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 168 75 75 36 80 149 0 = 1043866 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 168 75 75 36 80 69 1043866 = 8232755 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 168 75 75 36 69 0 8232755 = 13794149 := by decide +kernel
private theorem hTR_o9 : triRankFastB 168 228 75 75 36 = 13794149 := by
  apply triRankFastB_of_chunk
  rw [show 228 + 1 = 80 + 149 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 149 = 80 + 69 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 228 75 75 36 303 1 38 cML_o9 rIL_o9 1480 40 338 0 0 = (1246301, 6237138) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 228 75 75 36 303 1 38 cML_o9 rIL_o9 1480 40 298 1246301 6237138 = (8550925, 72688320) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 228 75 75 36 303 1 38 cML_o9 rIL_o9 1480 40 258 8550925 72688320 = (18524373, 300597362) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 228 75 75 36 303 1 38 cML_o9 rIL_o9 1480 40 218 18524373 300597362 = (26529777, 741493646) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 228 75 75 36 303 1 38 cML_o9 rIL_o9 1480 40 178 26529777 741493646 = (32180417, 1274034646) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 228 75 75 36 303 1 38 cML_o9 rIL_o9 1480 40 138 32180417 1274034646 = (35464127, 1710601765) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 228 75 75 36 303 1 38 cML_o9 rIL_o9 1480 40 98 35464127 1710601765 = (36578027, 1899257432) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 228 75 75 36 303 1 38 cML_o9 rIL_o9 1480 40 58 36578027 1899257432 = (36633478, 1910487508) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 228 75 75 36 303 1 38 cML_o9 rIL_o9 1480 40 18 36633478 1910487508 = (36633478, 1910487508) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 228 75 75 36 303 1 38 cML_o9 rIL_o9 1480 18 0 36633478 1910487508 = (36633478, 1910487508) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 228 75 75 36 303 1 = (36633478, 1910487508) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 75 + 303 = 40 + 338 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 338 = 40 + 298 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 298 = 40 + 258 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 258 = 40 + 218 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 218 = 40 + 178 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 178 = 40 + 138 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 138 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_8]
  exact hPK_o9_9
private theorem row_o9_ok : rowCheck win17.lo win17.hi 1 (win17.ones 9) = true := by
  change rowCheck 3081 3200 1 ⟨168, 228, 75, 75, 36, 1, 797⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win17.h0: S=38, D=52, w=15, t=15, u=7, g=1, A=71
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 51, 57, 62, 66, 69, 71]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69]
private theorem hMF_h0 : cFastB 15 15 7 67 15 15 = 72 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 72 = 8 := by decide +kernel
private theorem hML_h0 : buildCMid 15 15 7 67 (nmin (52 + 1) 15) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 72 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 52 15 15 7 = (3276, 97032, 31356) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 38 15 15 7 53 0 0 = 37152 := by decide +kernel
private theorem hTR_h0 : triRankFastB 38 52 15 15 7 = 37152 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 52 15 15 7 67 1 8 cML_h0 rIL_h0 72 40 42 0 0 = (74448, 742354) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 52 15 15 7 67 1 8 cML_h0 rIL_h0 72 40 2 74448 742354 = (89273, 1224849) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 52 15 15 7 67 1 8 cML_h0 rIL_h0 72 2 0 89273 1224849 = (89273, 1224849) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 52 15 15 7 67 1 = (89273, 1224849) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 15 + 67 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  exact hPK_h0_2
private theorem row_h0_ok : rowCheck win17.lo win17.hi 2 (win17.h0) = true := by
  change rowCheck 3081 3200 2 ⟨38, 52, 15, 15, 7, 1, 71⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win17.h1: S=109, D=148, w=48, t=48, u=22, g=12, A=142
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 390, 411, 431, 450, 468, 485, 501, 516, 530, 543, 555, 566, 576, 585, 593, 600, 606, 611, 615, 618, 620]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442, 468, 495, 522, 550, 578, 607]
private theorem hMF_h1 : cFastB 48 48 22 196 48 48 = 621 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 621 = 24 := by decide +kernel
private theorem hML_h1 : buildCMid 48 48 22 196 (nmin (148 + 1) 48) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 12 621 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 148 48 48 22 = (77625, 6643251, 2398877) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 109 48 48 22 80 69 0 = 670324 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 109 48 48 22 69 0 670324 = 2463463 := by decide +kernel
private theorem hTR_h1 : triRankFastB 109 148 48 48 22 = 2463463 := by
  apply triRankFastB_of_chunk
  rw [show 148 + 1 = 80 + 69 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  exact hTR_h1_1
private theorem hPK_h1_0 : pluckerChunk 148 48 48 22 196 12 24 cML_h1 rIL_h1 621 40 204 0 0 = (704851, 11297900) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 148 48 48 22 196 12 24 cML_h1 rIL_h1 621 40 164 704851 11297900 = (2998287, 77905599) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 148 48 48 22 196 12 24 cML_h1 rIL_h1 621 40 124 2998287 77905599 = (4410227, 171289479) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 148 48 48 22 196 12 24 cML_h1 rIL_h1 621 40 84 4410227 171289479 = (4848588, 216101182) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 148 48 48 22 196 12 24 cML_h1 rIL_h1 621 40 44 4848588 216101182 = (4852568, 216640712) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 148 48 48 22 196 12 24 cML_h1 rIL_h1 621 40 4 4852568 216640712 = (4852568, 216640712) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 148 48 48 22 196 12 24 cML_h1 rIL_h1 621 4 0 4852568 216640712 = (4852568, 216640712) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 148 48 48 22 196 12 = (4852568, 216640712) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 48 + 196 = 40 + 204 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 204 = 40 + 164 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 164 = 40 + 124 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 124 = 40 + 84 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 84 = 40 + 44 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 44 = 40 + 4 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  exact hPK_h1_6
private theorem row_h1_ok : rowCheck win17.lo win17.hi 2 (win17.h1) = true := by
  change rowCheck 3081 3200 2 ⟨109, 148, 48, 48, 22, 12, 142⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win17_ok : windowCheck win17 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
