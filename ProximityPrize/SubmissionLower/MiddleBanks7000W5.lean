import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win5.o0: S=108, D=147, w=47, t=47, u=21, g=0, A=19682
private def cML_o0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 384, 404, 423, 441, 458, 474, 489, 503, 516, 528, 539, 549, 558, 566, 573, 579, 584, 588, 591, 593]
private def rIL_o0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342, 361, 380, 400, 420, 441, 462, 484, 506, 529, 552, 576]
private theorem hMF_o0 : cFastB 47 47 21 194 47 47 = 594 := by decide +kernel
private theorem hsB_o0 : Nat.sqrt 594 = 24 := by decide +kernel
private theorem hML_o0 : buildCMid 47 47 21 194 (nmin (147 + 1) 47) 0 = cML_o0 := by decide +kernel
private theorem hRL_o0 : buildRInf 0 594 200 1 = rIL_o0 := by decide +kernel
private theorem hTS_o0 : triStatsFast 147 47 47 21 = (73953, 6274521, 2233968) := by decide +kernel
private theorem hTR_o0_0 : triRankChunk 108 47 47 21 80 68 0 = 635134 := by decide +kernel
private theorem hTR_o0_1 : triRankChunk 108 47 47 21 68 0 635134 = 2323843 := by decide +kernel
private theorem hTR_o0 : triRankFastB 108 147 47 47 21 = 2323843 := by
  apply triRankFastB_of_chunk
  rw [show 147 + 1 = 80 + 68 by decide, triRankChunk_add, Nat.zero_add, hTR_o0_0]
  exact hTR_o0_1
private theorem hPK_o0_0 : pluckerChunk 147 47 47 21 194 0 24 cML_o0 rIL_o0 594 40 201 0 0 = (770301, 3099717) := by decide +kernel
private theorem hPK_o0_1 : pluckerChunk 147 47 47 21 194 0 24 cML_o0 rIL_o0 594 40 161 770301 3099717 = (3353636, 36429657) := by decide +kernel
private theorem hPK_o0_2 : pluckerChunk 147 47 47 21 194 0 24 cML_o0 rIL_o0 594 40 121 3353636 36429657 = (5217920, 118765777) := by decide +kernel
private theorem hPK_o0_3 : pluckerChunk 147 47 47 21 194 0 24 cML_o0 rIL_o0 594 40 81 5217920 118765777 = (6133624, 193988405) := by decide +kernel
private theorem hPK_o0_4 : pluckerChunk 147 47 47 21 194 0 24 cML_o0 rIL_o0 594 40 41 6133624 193988405 = (6273670, 210007311) := by decide +kernel
private theorem hPK_o0_5 : pluckerChunk 147 47 47 21 194 0 24 cML_o0 rIL_o0 594 40 1 6273670 210007311 = (6273670, 210007311) := by decide +kernel
private theorem hPK_o0_6 : pluckerChunk 147 47 47 21 194 0 24 cML_o0 rIL_o0 594 1 0 6273670 210007311 = (6273670, 210007311) := by decide +kernel
private theorem hPK_o0 : pluckerUGFast 147 47 47 21 194 0 = (6273670, 210007311) := by
  apply pluckerUGFast_of_chunk hMF_o0 hsB_o0 hML_o0 hRL_o0
  rw [show 47 + 194 = 40 + 201 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_0]
  rw [show 201 = 40 + 161 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_1]
  rw [show 161 = 40 + 121 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_2]
  rw [show 121 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_3]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_4]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_5]
  exact hPK_o0_6
private theorem row_o0_ok : rowCheck win5.lo win5.hi 1 (win5.ones 0) = true := by
  change rowCheck 1601 1840 1 ⟨108, 147, 47, 47, 21, 0, 19682⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win5.o1: S=116, D=158, w=50, t=50, u=23, g=1, A=29621
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 419, 441, 462, 482, 501, 519, 536, 552, 567, 581, 594, 606, 617, 627, 636, 644, 651, 657, 662, 666, 669, 671]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647]
private theorem hMF_o1 : cFastB 50 50 23 208 50 50 = 672 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 672 = 25 := by decide +kernel
private theorem hML_o1 : buildCMid 50 50 23 208 (nmin (158 + 1) 50) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 672 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 158 50 50 23 = (90048, 8201368, 2902504) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 116 50 50 23 80 79 0 = 660612 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 116 50 50 23 79 0 660612 = 3039807 := by decide +kernel
private theorem hTR_o1 : triRankFastB 116 158 50 50 23 = 3039807 := by
  apply triRankFastB_of_chunk
  rw [show 158 + 1 = 80 + 79 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  exact hTR_o1_1
private theorem hPK_o1_0 : pluckerChunk 158 50 50 23 208 1 25 cML_o1 rIL_o1 672 40 218 0 0 = (829801, 4165908) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 158 50 50 23 208 1 25 cML_o1 rIL_o1 672 40 178 829801 4165908 = (3927305, 45250282) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 158 50 50 23 208 1 25 cML_o1 rIL_o1 672 40 138 3927305 45250282 = (6311696, 149331099) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 158 50 50 23 208 1 25 cML_o1 rIL_o1 672 40 98 6311696 149331099 = (7623221, 257060104) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 158 50 50 23 208 1 25 cML_o1 rIL_o1 672 40 58 7623221 257060104 = (7949801, 295137539) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 158 50 50 23 208 1 25 cML_o1 rIL_o1 672 40 18 7949801 295137539 = (7950672, 295268150) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 158 50 50 23 208 1 25 cML_o1 rIL_o1 672 18 0 7950672 295268150 = (7950672, 295268150) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 158 50 50 23 208 1 = (7950672, 295268150) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 50 + 208 = 40 + 218 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 218 = 40 + 178 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 178 = 40 + 138 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 138 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win5.lo win5.hi 1 (win5.ones 1) = true := by
  change rowCheck 1601 1840 1 ⟨116, 158, 50, 50, 23, 1, 29621⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win5.o2: S=125, D=171, w=53, t=53, u=25, g=2, A=800481
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 454, 478, 501, 523, 544, 564, 583, 601, 618, 634, 649, 663, 676, 688, 699, 709, 718, 726, 733, 739, 744, 748, 751, 753]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747]
private theorem hMF_o2 : cFastB 53 53 25 224 53 53 = 754 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 754 = 27 := by decide +kernel
private theorem hML_o2 : buildCMid 53 53 25 224 (nmin (171 + 1) 53) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 754 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 171 53 53 25 = (109707, 10785970, 3757793) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 125 53 53 25 80 92 0 = 657187 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 125 53 53 25 80 12 657187 = 3937101 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 125 53 53 25 12 0 3937101 = 3979598 := by decide +kernel
private theorem hTR_o2 : triRankFastB 125 171 53 53 25 = 3979598 := by
  apply triRankFastB_of_chunk
  rw [show 171 + 1 = 80 + 92 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 92 = 80 + 12 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 171 53 53 25 224 2 27 cML_o2 rIL_o2 754 40 237 0 0 = (901201, 5422177) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 171 53 53 25 224 2 27 cML_o2 rIL_o2 754 40 197 901201 5422177 = (4599478, 55842567) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 171 53 53 25 224 2 27 cML_o2 rIL_o2 754 40 157 4599478 55842567 = (7647786, 186970582) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 171 53 53 25 224 2 27 cML_o2 rIL_o2 754 40 117 7647786 186970582 = (9494466, 338082122) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 171 53 53 25 224 2 27 cML_o2 rIL_o2 754 40 77 9494466 338082122 = (10165061, 417405869) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 171 53 53 25 224 2 27 cML_o2 rIL_o2 754 40 37 10165061 417405869 = (10195011, 421884624) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 171 53 53 25 224 2 27 cML_o2 rIL_o2 754 37 0 10195011 421884624 = (10195011, 421884624) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 171 53 53 25 224 2 = (10195011, 421884624) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 53 + 224 = 40 + 237 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 237 = 40 + 197 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 197 = 40 + 157 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 157 = 40 + 117 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 117 = 40 + 77 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 77 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  exact hPK_o2_6
private theorem row_o2_ok : rowCheck win5.lo win5.hi 1 (win5.ones 2) = true := by
  change rowCheck 1601 1840 1 ⟨125, 171, 53, 53, 25, 2, 800481⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win5.o3: S=140, D=190, w=62, t=61, u=31, g=3, A=1382
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 559, 589, 618, 646, 673, 699, 724, 748, 771, 793, 814, 834, 853, 871, 888, 904, 919, 933, 946, 958, 969, 979, 988, 996, 1003, 1009, 1014, 1018, 1021]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006]
private theorem hMF_o3 : cFastB 62 61 31 252 61 62 = 1023 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 1023 = 31 := by decide +kernel
private theorem hML_o3 : buildCMid 62 61 31 252 (nmin (190 + 1) 61) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 1023 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 190 62 61 31 = (163711, 18000770, 6563010) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 140 62 61 31 80 111 0 = 860506 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 140 62 61 31 80 31 860506 = 6017084 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 140 62 61 31 31 0 6017084 = 6658164 := by decide +kernel
private theorem hTR_o3 : triRankFastB 140 190 62 61 31 = 6658164 := by
  apply triRankFastB_of_chunk
  rw [show 190 + 1 = 80 + 111 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 111 = 80 + 31 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 190 62 61 31 252 3 31 cML_o3 rIL_o3 1023 40 274 0 0 = (1008301, 7070180) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 190 62 61 31 252 3 31 cML_o3 rIL_o3 1023 40 234 1008301 7070180 = (6069381, 70832289) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 190 62 61 31 252 3 31 cML_o3 rIL_o3 1023 40 194 6069381 70832289 = (11091509, 253227145) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 190 62 61 31 252 3 31 cML_o3 rIL_o3 1023 40 154 11091509 253227145 = (14515809, 508374025) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 190 62 61 31 252 3 31 cML_o3 rIL_o3 1023 40 114 14515809 508374025 = (16304764, 710252989) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 190 62 61 31 252 3 31 cML_o3 rIL_o3 1023 40 74 16304764 710252989 = (16697264, 768048365) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 190 62 61 31 252 3 31 cML_o3 rIL_o3 1023 40 34 16697264 768048365 = (16697750, 768137377) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 190 62 61 31 252 3 31 cML_o3 rIL_o3 1023 34 0 16697750 768137377 = (16697750, 768137377) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 190 62 61 31 252 3 = (16697750, 768137377) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 62 + 252 = 40 + 274 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 274 = 40 + 234 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 234 = 40 + 194 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 194 = 40 + 154 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 154 = 40 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 114 = 40 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 74 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  exact hPK_o3_7
private theorem row_o3_ok : rowCheck win5.lo win5.hi 1 (win5.ones 3) = true := by
  change rowCheck 1601 1840 1 ⟨140, 190, 62, 61, 31, 3, 1382⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win5.o4: S=163, D=222, w=72, t=71, u=33, g=4, A=713
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 663, 697, 731, 765, 799, 832, 864, 895, 925, 954, 982, 1009, 1035, 1060, 1084, 1107, 1129, 1150, 1170, 1189, 1207, 1224, 1240, 1255, 1269, 1282, 1294, 1305, 1315, 1324, 1332, 1339, 1345, 1350, 1354, 1357]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266, 1302, 1339]
private theorem hMF_o4 : cFastB 72 71 33 294 71 72 = 1359 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1359 = 36 := by decide +kernel
private theorem hML_o4 : buildCMid 72 71 33 294 (nmin (222 + 1) 71) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1359 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 222 72 71 33 = (254169, 32629023, 11804893) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 163 72 71 33 80 143 0 = 946321 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 163 72 71 33 80 63 946321 = 7620513 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 163 72 71 33 63 0 7620513 = 11978823 := by decide +kernel
private theorem hTR_o4 : triRankFastB 163 222 72 71 33 = 11978823 := by
  apply triRankFastB_of_chunk
  rw [show 222 + 1 = 80 + 143 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 143 = 80 + 63 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 222 72 71 33 294 4 36 cML_o4 rIL_o4 1359 40 326 0 0 = (1192751, 9549090) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 222 72 71 33 294 4 36 cML_o4 rIL_o4 1359 40 286 1192751 9549090 = (8019038, 93869056) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 222 72 71 33 294 4 36 cML_o4 rIL_o4 1359 40 246 8019038 93869056 = (16520839, 350433545) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 222 72 71 33 294 4 36 cML_o4 rIL_o4 1359 40 206 16520839 350433545 = (23023014, 780315314) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 222 72 71 33 294 4 36 cML_o4 rIL_o4 1359 40 166 23023014 780315314 = (27351794, 1236696914) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 222 72 71 33 294 4 36 cML_o4 rIL_o4 1359 40 126 27351794 1236696914 = (29516939, 1547521321) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 222 72 71 33 294 4 36 cML_o4 rIL_o4 1359 40 86 29516939 1547521321 = (29954549, 1625507003) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 222 72 71 33 294 4 36 cML_o4 rIL_o4 1359 40 46 29954549 1625507003 = (29954816, 1625564744) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 222 72 71 33 294 4 36 cML_o4 rIL_o4 1359 40 6 29954816 1625564744 = (29954816, 1625564744) := by decide +kernel
private theorem hPK_o4_9 : pluckerChunk 222 72 71 33 294 4 36 cML_o4 rIL_o4 1359 6 0 29954816 1625564744 = (29954816, 1625564744) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 222 72 71 33 294 4 = (29954816, 1625564744) := by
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
private theorem row_o4_ok : rowCheck win5.lo win5.hi 1 (win5.ones 4) = true := by
  change rowCheck 1601 1840 1 ⟨163, 222, 72, 71, 33, 4, 713⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win5.o5: S=183, D=248, w=80, t=80, u=39, g=5, A=598
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 860, 900, 939, 977, 1014, 1050, 1085, 1119, 1152, 1184, 1215, 1245, 1274, 1302, 1329, 1355, 1380, 1404, 1427, 1449, 1470, 1490, 1509, 1527, 1544, 1560, 1575, 1589, 1602, 1614, 1625, 1635, 1644, 1652, 1659, 1665, 1670, 1674, 1677, 1679]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437, 1476, 1515, 1555, 1595, 1636, 1677]
private theorem hMF_o5 : cFastB 80 80 39 328 80 80 = 1680 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1680 = 40 := by decide +kernel
private theorem hML_o5 : buildCMid 80 80 39 328 (nmin (248 + 1) 80) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1680 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 248 80 80 39 = (351120, 50325940, 18193020) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 183 80 80 39 80 169 0 = 1070316 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 183 80 80 39 80 89 1070316 = 8676075 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 183 80 80 39 80 9 8676075 = 18678290 := by decide +kernel
private theorem hTR_o5_3 : triRankChunk 183 80 80 39 9 0 18678290 = 18707495 := by decide +kernel
private theorem hTR_o5 : triRankFastB 183 248 80 80 39 = 18707495 := by
  apply triRankFastB_of_chunk
  rw [show 248 + 1 = 80 + 169 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 169 = 80 + 89 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  rw [show 89 = 80 + 9 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_2]
  exact hTR_o5_3
private theorem hPK_o5_0 : pluckerChunk 248 80 80 39 328 5 40 cML_o5 rIL_o5 1680 40 368 0 0 = (1341501, 12076566) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 248 80 80 39 328 5 40 cML_o5 rIL_o5 1680 40 328 1341501 12076566 = (9341891, 116068016) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 248 80 80 39 328 5 40 cML_o5 rIL_o5 1680 40 288 9341891 116068016 = (21606975, 439033765) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 248 80 80 39 328 5 40 cML_o5 rIL_o5 1680 40 248 21606975 439033765 = (31580250, 1033180678) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 248 80 80 39 328 5 40 cML_o5 rIL_o5 1680 40 208 31580250 1033180678 = (38879530, 1755100638) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 248 80 80 39 328 5 40 cML_o5 rIL_o5 1680 40 168 38879530 1755100638 = (43490810, 2391650998) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 248 80 80 39 328 5 40 cML_o5 rIL_o5 1680 40 128 43490810 2391650998 = (45490305, 2742751387) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 248 80 80 39 328 5 40 cML_o5 rIL_o5 1680 40 88 45490305 2742751387 = (45757191, 2798690797) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 248 80 80 39 328 5 40 cML_o5 rIL_o5 1680 40 48 45757191 2798690797 = (45757191, 2798690797) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 248 80 80 39 328 5 40 cML_o5 rIL_o5 1680 40 8 45757191 2798690797 = (45757191, 2798690797) := by decide +kernel
private theorem hPK_o5_10 : pluckerChunk 248 80 80 39 328 5 40 cML_o5 rIL_o5 1680 8 0 45757191 2798690797 = (45757191, 2798690797) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 248 80 80 39 328 5 = (45757191, 2798690797) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 80 + 328 = 40 + 368 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 368 = 40 + 328 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 328 = 40 + 288 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 288 = 40 + 248 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 248 = 40 + 208 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 208 = 40 + 168 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 168 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_9]
  exact hPK_o5_10
private theorem row_o5_ok : rowCheck win5.lo win5.hi 1 (win5.ones 5) = true := by
  change rowCheck 1601 1840 1 ⟨183, 248, 80, 80, 39, 5, 598⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win5.o6: S=192, D=263, w=88, t=88, u=41, g=6, A=670
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 945, 987, 1029, 1071, 1113, 1155, 1196, 1236, 1275, 1313, 1350, 1386, 1421, 1455, 1488, 1520, 1551, 1581, 1610, 1638, 1665, 1691, 1716, 1740, 1763, 1785, 1806, 1826, 1845, 1863, 1880, 1896, 1911, 1925, 1938, 1950, 1961, 1971, 1980, 1988, 1995, 2001, 2006, 2010, 2013, 2015]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659, 1701, 1743, 1786, 1829, 1873, 1917, 1962, 2007]
private theorem hMF_o6 : cFastB 88 88 41 351 88 88 = 2016 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 2016 = 44 := by decide +kernel
private theorem hML_o6 : buildCMid 88 88 41 351 (nmin (263 + 1) 88) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 2016 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 263 88 88 41 = (443520, 67738776, 25208932) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 192 88 88 41 80 184 0 = 1185422 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 192 88 88 41 80 104 1185422 = 9592443 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 192 88 88 41 80 24 9592443 = 23813397 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 192 88 88 41 24 0 23813397 = 24267747 := by decide +kernel
private theorem hTR_o6 : triRankFastB 192 263 88 88 41 = 24267747 := by
  apply triRankFastB_of_chunk
  rw [show 263 + 1 = 80 + 184 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 184 = 80 + 104 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 104 = 80 + 24 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  exact hTR_o6_3
private theorem hPK_o6_0 : pluckerChunk 263 88 88 41 351 6 44 cML_o6 rIL_o6 2016 40 399 0 0 = (1424801, 14248813) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 263 88 88 41 351 6 44 cML_o6 rIL_o6 2016 40 359 1424801 14248813 = (9973291, 133806953) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 263 88 88 41 351 6 44 cML_o6 rIL_o6 2016 40 319 9973291 133806953 = (25528403, 505654931) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 263 88 88 41 351 6 44 cML_o6 rIL_o6 2016 40 279 25528403 505654931 = (38879901, 1221940488) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 263 88 88 41 351 6 44 cML_o6 rIL_o6 2016 40 239 38879901 1221940488 = (49069701, 2163066888) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 263 88 88 41 351 6 44 cML_o6 rIL_o6 2016 40 199 49069701 2163066888 = (56033901, 3080721288) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 263 88 88 41 351 6 44 cML_o6 rIL_o6 2016 40 159 56033901 3080721288 = (59786931, 3719629352) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 263 88 88 41 351 6 44 cML_o6 rIL_o6 2016 40 119 59786931 3719629352 = (60845791, 3938521010) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 263 88 88 41 351 6 44 cML_o6 rIL_o6 2016 40 79 60845791 3938521010 = (60871287, 3944693098) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 263 88 88 41 351 6 44 cML_o6 rIL_o6 2016 40 39 60871287 3944693098 = (60871287, 3944693098) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 263 88 88 41 351 6 44 cML_o6 rIL_o6 2016 39 0 60871287 3944693098 = (60871287, 3944693098) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 263 88 88 41 351 6 = (60871287, 3944693098) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 88 + 351 = 40 + 399 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 399 = 40 + 359 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 359 = 40 + 319 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 319 = 40 + 279 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 279 = 40 + 239 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 239 = 40 + 199 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 199 = 40 + 159 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 159 = 40 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 119 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  exact hPK_o6_10
private theorem row_o6_ok : rowCheck win5.lo win5.hi 1 (win5.ones 6) = true := by
  change rowCheck 1601 1840 1 ⟨192, 263, 88, 88, 41, 6, 670⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win5.o7: S=208, D=281, w=85, t=84, u=35, g=7, A=1132
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 738, 774, 810, 846, 882, 918, 954, 990, 1026, 1062, 1098, 1134, 1170, 1206, 1241, 1275, 1308, 1340, 1371, 1401, 1430, 1458, 1485, 1511, 1536, 1560, 1583, 1605, 1626, 1646, 1665, 1683, 1700, 1716, 1731, 1745, 1758, 1770, 1781, 1791, 1800, 1808, 1815, 1821, 1826, 1830, 1833]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808]
private theorem hMF_o7 : cFastB 85 84 35 366 84 85 = 1835 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1835 = 42 := by decide +kernel
private theorem hML_o7 : buildCMid 85 84 35 366 (nmin (281 + 1) 84) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1835 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 281 85 84 35 = (439525, 70791015, 23909725) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 208 85 84 35 80 202 0 = 943211 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 208 85 84 35 80 122 943211 = 8310691 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 208 85 84 35 80 42 8310691 = 24694399 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 208 85 84 35 42 0 24694399 = 27032476 := by decide +kernel
private theorem hTR_o7 : triRankFastB 208 281 85 84 35 = 27032476 := by
  apply triRankFastB_of_chunk
  rw [show 281 + 1 = 80 + 202 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 202 = 80 + 122 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 122 = 80 + 42 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 281 85 84 35 366 7 42 cML_o7 rIL_o7 1835 40 411 0 0 = (1525951, 16783527) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 281 85 84 35 366 7 42 cML_o7 rIL_o7 1835 40 371 1525951 16783527 = (10722951, 154733949) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 281 85 84 35 366 7 42 cML_o7 rIL_o7 1835 40 331 10722951 154733949 = (26208004, 575638065) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 281 85 84 35 366 7 42 cML_o7 rIL_o7 1835 40 291 26208004 575638065 = (39360019, 1359836468) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 281 85 84 35 366 7 42 cML_o7 rIL_o7 1835 40 251 39360019 1359836468 = (49600559, 2373422188) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 281 85 84 35 366 7 42 cML_o7 rIL_o7 1835 40 211 49600559 2373422188 = (56905099, 3385571108) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 281 85 84 35 366 7 42 cML_o7 rIL_o7 1835 40 171 56905099 3385571108 = (61273720, 4161419426) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 281 85 84 35 366 7 42 cML_o7 rIL_o7 1835 40 131 61273720 4161419426 = (62894630, 4509898348) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 281 85 84 35 366 7 42 cML_o7 rIL_o7 1835 40 91 62894630 4509898348 = (63021796, 4541596975) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 281 85 84 35 366 7 42 cML_o7 rIL_o7 1835 40 51 63021796 4541596975 = (63021796, 4541596975) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 281 85 84 35 366 7 42 cML_o7 rIL_o7 1835 40 11 63021796 4541596975 = (63021796, 4541596975) := by decide +kernel
private theorem hPK_o7_11 : pluckerChunk 281 85 84 35 366 7 42 cML_o7 rIL_o7 1835 11 0 63021796 4541596975 = (63021796, 4541596975) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 281 85 84 35 366 7 = (63021796, 4541596975) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 85 + 366 = 40 + 411 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 411 = 40 + 371 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 371 = 40 + 331 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 331 = 40 + 291 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 291 = 40 + 251 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 251 = 40 + 211 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 211 = 40 + 171 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 171 = 40 + 131 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 131 = 40 + 91 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 91 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_10]
  exact hPK_o7_11
private theorem row_o7_ok : rowCheck win5.lo win5.hi 1 (win5.ones 7) = true := by
  change rowCheck 1601 1840 1 ⟨208, 281, 85, 84, 35, 7, 1132⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win5.o8: S=165, D=225, w=70, t=70, u=32, g=8, A=711914
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 726, 759, 791, 822, 852, 881, 909, 936, 962, 987, 1011, 1034, 1056, 1077, 1097, 1116, 1134, 1151, 1167, 1182, 1196, 1209, 1221, 1232, 1242, 1251, 1259, 1266, 1272, 1277, 1281, 1284, 1286]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261]
private theorem hMF_o8 : cFastB 70 70 32 295 70 70 = 1287 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1287 = 35 := by decide +kernel
private theorem hML_o8 : buildCMid 70 70 32 295 (nmin (225 + 1) 70) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1287 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 225 70 70 32 = (245817, 31816356, 11114015) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 165 70 70 32 80 146 0 = 834585 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 165 70 70 32 80 66 834585 = 7062510 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 165 70 70 32 66 0 7062510 = 11792484 := by decide +kernel
private theorem hTR_o8 : triRankFastB 165 225 70 70 32 = 11792484 := by
  apply triRankFastB_of_chunk
  rw [show 225 + 1 = 80 + 146 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 146 = 80 + 66 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  exact hTR_o8_2
private theorem hPK_o8_0 : pluckerChunk 225 70 70 32 295 8 35 cML_o8 rIL_o8 1287 40 325 0 0 = (1186801, 14248855) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 225 70 70 32 295 8 35 cML_o8 rIL_o8 1287 40 285 1186801 14248855 = (7861377, 125834555) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 225 70 70 32 295 8 35 cML_o8 rIL_o8 1287 40 245 7861377 125834555 = (15665926, 428501645) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 225 70 70 32 295 8 35 cML_o8 rIL_o8 1287 40 205 15665926 428501645 = (21472746, 875724805) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 225 70 70 32 295 8 35 cML_o8 rIL_o8 1287 40 165 21472746 875724805 = (25220366, 1311818365) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 225 70 70 32 295 8 35 cML_o8 rIL_o8 1287 40 125 25220366 1311818365 = (26924456, 1574782455) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 225 70 70 32 295 8 35 cML_o8 rIL_o8 1287 40 85 26924456 1574782455 = (27154347, 1618020445) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 225 70 70 32 295 8 35 cML_o8 rIL_o8 1287 40 45 27154347 1618020445 = (27154347, 1618020445) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 225 70 70 32 295 8 35 cML_o8 rIL_o8 1287 40 5 27154347 1618020445 = (27154347, 1618020445) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 225 70 70 32 295 8 35 cML_o8 rIL_o8 1287 5 0 27154347 1618020445 = (27154347, 1618020445) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 225 70 70 32 295 8 = (27154347, 1618020445) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 70 + 295 = 40 + 325 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 325 = 40 + 285 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 285 = 40 + 245 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 245 = 40 + 205 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 205 = 40 + 165 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 165 = 40 + 125 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 125 = 40 + 85 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 85 = 40 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 45 = 40 + 5 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  exact hPK_o8_9
private theorem row_o8_ok : rowCheck win5.lo win5.hi 1 (win5.ones 8) = true := by
  change rowCheck 1601 1840 1 ⟨165, 225, 70, 70, 32, 8, 711914⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win5.o9: S=130, D=177, w=57, t=57, u=26, g=1, A=794
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 539, 564, 588, 611, 633, 654, 674, 693, 711, 728, 744, 759, 773, 786, 798, 809, 819, 828, 836, 843, 849, 854, 858, 861, 863]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838]
private theorem hMF_o9 : cFastB 57 57 26 234 57 57 = 864 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 864 = 29 := by decide +kernel
private theorem hML_o9 : buildCMid 57 57 26 234 (nmin (177 + 1) 57) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 864 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 177 57 57 26 = (129168, 13208976, 4744638) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 130 57 57 26 80 98 0 = 761925 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 130 57 57 26 80 18 761925 = 4736310 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 130 57 57 26 18 0 4736310 = 4869975 := by decide +kernel
private theorem hTR_o9 : triRankFastB 130 177 57 57 26 = 4869975 := by
  apply triRankFastB_of_chunk
  rw [show 177 + 1 = 80 + 98 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 98 = 80 + 18 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 177 57 57 26 234 1 29 cML_o9 rIL_o9 864 40 251 0 0 = (942851, 4728099) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 177 57 57 26 234 1 29 cML_o9 rIL_o9 864 40 211 942851 4728099 = (5214516, 52961351) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 177 57 57 26 234 1 29 cML_o9 rIL_o9 864 40 171 5214516 52961351 = (9076523, 194239975) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 177 57 57 26 234 1 29 cML_o9 rIL_o9 864 40 131 9076523 194239975 = (11578483, 381809535) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 177 57 57 26 234 1 29 cML_o9 rIL_o9 864 40 91 11578483 381809535 = (12708153, 508943631) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 177 57 57 26 234 1 29 cML_o9 rIL_o9 864 40 51 12708153 508943631 = (12845729, 528859753) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 177 57 57 26 234 1 29 cML_o9 rIL_o9 864 40 11 12845729 528859753 = (12845729, 528859753) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 177 57 57 26 234 1 29 cML_o9 rIL_o9 864 11 0 12845729 528859753 = (12845729, 528859753) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 177 57 57 26 234 1 = (12845729, 528859753) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 57 + 234 = 40 + 251 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 251 = 40 + 211 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 211 = 40 + 171 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 171 = 40 + 131 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 131 = 40 + 91 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 91 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  exact hPK_o9_7
private theorem row_o9_ok : rowCheck win5.lo win5.hi 1 (win5.ones 9) = true := by
  change rowCheck 1601 1840 1 ⟨130, 177, 57, 57, 26, 1, 794⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win5.h0: S=57, D=78, w=24, t=24, u=11, g=1, A=83
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 113, 123, 132, 140, 147, 153, 158, 162, 165, 167]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166]
private theorem hMF_h0 : cFastB 24 24 11 102 24 24 = 168 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 168 = 12 := by decide +kernel
private theorem hML_h0 : buildCMid 24 24 11 102 (nmin (78 + 1) 24) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 168 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 78 24 24 11 = (11256, 504154, 173086) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 57 24 24 11 79 0 0 = 187994 := by decide +kernel
private theorem hTR_h0 : triRankFastB 57 78 24 24 11 = 187994 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 78 24 24 11 102 1 12 cML_h0 rIL_h0 168 40 86 0 0 = (247653, 1734171) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 78 24 24 11 102 1 12 cML_h0 rIL_h0 168 40 46 247653 1734171 = (460778, 8339042) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 78 24 24 11 102 1 12 cML_h0 rIL_h0 168 40 6 460778 8339042 = (475188, 9207949) := by decide +kernel
private theorem hPK_h0_3 : pluckerChunk 78 24 24 11 102 1 12 cML_h0 rIL_h0 168 6 0 475188 9207949 = (475188, 9207949) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 78 24 24 11 102 1 = (475188, 9207949) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 24 + 102 = 40 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 86 = 40 + 46 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  rw [show 46 = 40 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_2]
  exact hPK_h0_3
private theorem row_h0_ok : rowCheck win5.lo win5.hi 2 (win5.h0) = true := by
  change rowCheck 1601 1840 2 ⟨57, 78, 24, 24, 11, 1, 83⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win5.h1: S=131, D=178, w=57, t=57, u=27, g=18, A=170
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 517, 543, 568, 592, 615, 637, 658, 678, 697, 715, 732, 748, 763, 777, 790, 802, 813, 823, 832, 840, 847, 853, 858, 862, 865, 867]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511, 543, 576, 609, 643, 677, 712, 747, 783, 819, 856]
private theorem hMF_h1 : cFastB 57 57 27 235 57 57 = 868 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 868 = 29 := by decide +kernel
private theorem hML_h1 : buildCMid 57 57 27 235 (nmin (178 + 1) 57) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 18 868 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 178 57 57 27 = (130634, 13424922, 4810624) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 131 57 57 27 80 99 0 = 765559 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 131 57 57 27 80 19 765559 = 4825002 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 131 57 57 27 19 0 4825002 = 4981277 := by decide +kernel
private theorem hTR_h1 : triRankFastB 131 178 57 57 27 = 4981277 := by
  apply triRankFastB_of_chunk
  rw [show 178 + 1 = 80 + 99 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  rw [show 99 = 80 + 19 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_1]
  exact hTR_h1_2
private theorem hPK_h1_0 : pluckerChunk 178 57 57 27 235 18 29 cML_h1 rIL_h1 868 40 252 0 0 = (847651, 18664742) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 178 57 57 27 235 18 29 cML_h1 rIL_h1 868 40 212 847651 18664742 = (4540232, 134190090) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 178 57 57 27 235 18 29 cML_h1 rIL_h1 868 40 172 4540232 134190090 = (7443592, 324862610) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 178 57 57 27 235 18 29 cML_h1 rIL_h1 868 40 132 7443592 324862610 = (8958152, 483237474) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 178 57 57 27 235 18 29 cML_h1 rIL_h1 868 40 92 8958152 483237474 = (9234944, 521699721) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 178 57 57 27 235 18 29 cML_h1 rIL_h1 868 40 52 9234944 521699721 = (9234944, 521699721) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 178 57 57 27 235 18 29 cML_h1 rIL_h1 868 40 12 9234944 521699721 = (9234944, 521699721) := by decide +kernel
private theorem hPK_h1_7 : pluckerChunk 178 57 57 27 235 18 29 cML_h1 rIL_h1 868 12 0 9234944 521699721 = (9234944, 521699721) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 178 57 57 27 235 18 = (9234944, 521699721) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 57 + 235 = 40 + 252 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 252 = 40 + 212 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 212 = 40 + 172 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 172 = 40 + 132 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 132 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_6]
  exact hPK_h1_7
private theorem row_h1_ok : rowCheck win5.lo win5.hi 2 (win5.h1) = true := by
  change rowCheck 1601 1840 2 ⟨131, 178, 57, 57, 27, 18, 170⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win5_ok : windowCheck win5 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
