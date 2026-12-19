import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win19.o0: S=108, D=147, w=47, t=47, u=21, g=0, A=39807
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
private theorem row_o0_ok : rowCheck win19.lo win19.hi 1 (win19.ones 0) = true := by
  change rowCheck 3401 3460 1 ⟨108, 147, 47, 47, 21, 0, 39807⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win19.o1: S=123, D=167, w=53, t=53, u=25, g=1, A=254408
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 454, 478, 501, 523, 544, 564, 583, 601, 618, 634, 649, 663, 676, 688, 699, 709, 718, 726, 733, 739, 744, 748, 751, 753]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753]
private theorem hMF_o1 : cFastB 53 53 25 220 53 53 = 754 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 754 = 27 := by decide +kernel
private theorem hML_o1 : buildCMid 53 53 25 220 (nmin (167 + 1) 53) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 754 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 167 53 53 25 = (106691, 10274758, 3651869) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 123 53 53 25 80 88 0 = 710072 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 123 53 53 25 80 8 710072 = 3817591 := by decide +kernel
private theorem hTR_o1_2 : triRankChunk 123 53 53 25 8 0 3817591 = 3831721 := by decide +kernel
private theorem hTR_o1 : triRankFastB 123 167 53 53 25 = 3831721 := by
  apply triRankFastB_of_chunk
  rw [show 167 + 1 = 80 + 88 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  rw [show 88 = 80 + 8 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_1]
  exact hTR_o1_2
private theorem hPK_o1_0 : pluckerChunk 167 53 53 25 220 1 27 cML_o1 rIL_o1 754 40 233 0 0 = (883351, 4432209) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 167 53 53 25 220 1 27 cML_o1 rIL_o1 754 40 193 883351 4432209 = (4509144, 48928927) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 167 53 53 25 220 1 27 cML_o1 rIL_o1 754 40 153 4509144 48928927 = (7512726, 170519593) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 167 53 53 25 220 1 27 cML_o1 rIL_o1 754 40 113 7512726 170519593 = (9317126, 313298333) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 167 53 53 25 220 1 27 cML_o1 rIL_o1 754 40 73 9317126 313298333 = (9952271, 386588861) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 167 53 53 25 220 1 27 cML_o1 rIL_o1 754 40 33 9952271 386588861 = (9976889, 390198815) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 167 53 53 25 220 1 27 cML_o1 rIL_o1 754 33 0 9976889 390198815 = (9976889, 390198815) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 167 53 53 25 220 1 = (9976889, 390198815) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 53 + 220 = 40 + 233 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 233 = 40 + 193 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 193 = 40 + 153 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 153 = 40 + 113 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 113 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win19.lo win19.hi 1 (win19.ones 1) = true := by
  change rowCheck 3401 3460 1 ⟨123, 167, 53, 53, 25, 1, 254408⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win19.o2: S=139, D=189, w=59, t=59, u=28, g=2, A=212755
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 550, 577, 603, 628, 652, 675, 697, 718, 738, 757, 775, 792, 808, 823, 837, 850, 862, 873, 883, 892, 900, 907, 913, 918, 922, 925, 927]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891, 921]
private theorem hMF_o2 : cFastB 59 59 28 248 59 59 = 928 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 928 = 30 := by decide +kernel
private theorem hML_o2 : buildCMid 59 59 28 248 (nmin (189 + 1) 59) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 928 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 189 59 59 28 = (148944, 16200096, 5683362) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 139 59 59 28 80 110 0 = 749130 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 139 59 59 28 80 30 749130 = 5463905 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 139 59 59 28 30 0 5463905 = 6045355 := by decide +kernel
private theorem hTR_o2 : triRankFastB 139 189 59 59 28 = 6045355 := by
  apply triRankFastB_of_chunk
  rw [show 189 + 1 = 80 + 110 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 110 = 80 + 30 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 189 59 59 28 248 2 30 cML_o2 rIL_o2 928 40 267 0 0 = (1008301, 6061879) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 189 59 59 28 248 2 30 cML_o2 rIL_o2 928 40 227 1008301 6061879 = (5812769, 63913138) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 189 59 59 28 248 2 30 cML_o2 rIL_o2 928 40 187 5812769 63913138 = (10358455, 232080118) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 189 59 59 28 248 2 30 cML_o2 rIL_o2 928 40 147 10358455 232080118 = (13446015, 465093438) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 189 59 59 28 248 2 30 cML_o2 rIL_o2 928 40 107 13446015 465093438 = (15050065, 647585762) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 189 59 59 28 248 2 30 cML_o2 rIL_o2 928 40 67 15050065 647585762 = (15389165, 697720955) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 189 59 59 28 248 2 30 cML_o2 rIL_o2 928 40 27 15389165 697720955 = (15389327, 697750789) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 189 59 59 28 248 2 30 cML_o2 rIL_o2 928 27 0 15389327 697750789 = (15389327, 697750789) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 189 59 59 28 248 2 = (15389327, 697750789) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 59 + 248 = 40 + 267 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 267 = 40 + 227 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 227 = 40 + 187 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 187 = 40 + 147 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 147 = 40 + 107 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 107 = 40 + 67 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 67 = 40 + 27 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  exact hPK_o2_7
private theorem row_o2_ok : rowCheck win19.lo win19.hi 1 (win19.ones 2) = true := by
  change rowCheck 3401 3460 1 ⟨139, 189, 59, 59, 28, 2, 212755⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win19.o3: S=151, D=205, w=66, t=66, u=32, g=3, A=51010
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 659, 690, 720, 749, 777, 804, 830, 855, 879, 902, 924, 945, 965, 984, 1002, 1019, 1035, 1050, 1064, 1077, 1089, 1100, 1110, 1119, 1127, 1134, 1140, 1145, 1149, 1152, 1154]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138]
private theorem hMF_o3 : cFastB 66 66 32 271 66 66 = 1155 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 1155 = 33 := by decide +kernel
private theorem hML_o3 : buildCMid 66 66 32 271 (nmin (205 + 1) 66) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 1155 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 205 66 66 32 = (199815, 23666720, 8533173) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 151 66 66 32 80 126 0 = 885626 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 151 66 66 32 80 46 885626 = 6828509 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 151 66 66 32 46 0 6828509 = 8775839 := by decide +kernel
private theorem hTR_o3 : triRankFastB 151 205 66 66 32 = 8775839 := by
  apply triRankFastB_of_chunk
  rw [show 205 + 1 = 80 + 126 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 126 = 80 + 46 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 205 66 66 32 271 3 33 cML_o3 rIL_o3 1155 40 297 0 0 = (1097551, 7692515) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 205 66 66 32 271 3 33 cML_o3 rIL_o3 1155 40 257 1097551 7692515 = (6987538, 78028588) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 205 66 66 32 271 3 33 cML_o3 rIL_o3 1155 40 217 6987538 78028588 = (13430454, 289501752) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 205 66 66 32 271 3 33 cML_o3 rIL_o3 1155 40 177 13430454 289501752 = (18110259, 617828604) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 205 66 66 32 271 3 33 cML_o3 rIL_o3 1155 40 137 18110259 617828604 = (20942079, 926915724) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 205 66 66 32 271 3 33 cML_o3 rIL_o3 1155 40 97 20942079 926915724 = (21997315, 1080863512) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 205 66 66 32 271 3 33 cML_o3 rIL_o3 1155 40 57 21997315 1080863512 = (22065037, 1092934290) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 205 66 66 32 271 3 33 cML_o3 rIL_o3 1155 40 17 22065037 1092934290 = (22065037, 1092934290) := by decide +kernel
private theorem hPK_o3_8 : pluckerChunk 205 66 66 32 271 3 33 cML_o3 rIL_o3 1155 17 0 22065037 1092934290 = (22065037, 1092934290) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 205 66 66 32 271 3 = (22065037, 1092934290) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 66 + 271 = 40 + 297 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 297 = 40 + 257 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 257 = 40 + 217 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 217 = 40 + 177 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 177 = 40 + 137 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 137 = 40 + 97 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 97 = 40 + 57 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  rw [show 57 = 40 + 17 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_7]
  exact hPK_o3_8
private theorem row_o3_ok : rowCheck win19.lo win19.hi 1 (win19.ones 3) = true := by
  change rowCheck 3401 3460 1 ⟨151, 205, 66, 66, 32, 3, 51010⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win19.o4: S=166, D=226, w=71, t=71, u=34, g=4, A=126803
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 735, 769, 802, 834, 865, 895, 924, 952, 979, 1005, 1030, 1054, 1077, 1099, 1120, 1140, 1159, 1177, 1194, 1210, 1225, 1239, 1252, 1264, 1275, 1285, 1294, 1302, 1309, 1315, 1320, 1324, 1327, 1329]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266, 1302]
private theorem hMF_o4 : cFastB 71 71 34 297 71 71 = 1330 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1330 = 36 := by decide +kernel
private theorem hML_o4 : buildCMid 71 71 34 297 (nmin (226 + 1) 71) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1330 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 226 71 71 34 = (254695, 33153575, 11708585) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 166 71 71 34 80 147 0 = 877684 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 166 71 71 34 80 67 877684 = 7318765 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 166 71 71 34 67 0 7318765 = 12296925 := by decide +kernel
private theorem hTR_o4 : triRankFastB 166 226 71 71 34 = 12296925 := by
  apply triRankFastB_of_chunk
  rw [show 226 + 1 = 80 + 147 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 147 = 80 + 67 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 226 71 71 34 297 4 36 cML_o4 rIL_o4 1330 40 328 0 0 = (1216551, 9738846) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 226 71 71 34 297 4 36 cML_o4 rIL_o4 1330 40 288 1216551 9738846 = (8157426, 95883215) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 226 71 71 34 297 4 36 cML_o4 rIL_o4 1330 40 248 8157426 95883215 = (16680778, 358446331) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 226 71 71 34 297 4 36 cML_o4 rIL_o4 1330 40 208 16680778 358446331 = (23230039, 798080719) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 226 71 71 34 297 4 36 cML_o4 rIL_o4 1330 40 168 23230039 798080719 = (27651919, 1269004739) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 226 71 71 34 297 4 36 cML_o4 rIL_o4 1330 40 128 27651919 1269004739 = (29950995, 1601917084) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 226 71 71 34 297 4 36 cML_o4 rIL_o4 1330 40 88 29950995 1601917084 = (30477905, 1696675173) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 226 71 71 34 297 4 36 cML_o4 rIL_o4 1330 40 48 30477905 1696675173 = (30479742, 1697071664) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 226 71 71 34 297 4 36 cML_o4 rIL_o4 1330 40 8 30479742 1697071664 = (30479742, 1697071664) := by decide +kernel
private theorem hPK_o4_9 : pluckerChunk 226 71 71 34 297 4 36 cML_o4 rIL_o4 1330 8 0 30479742 1697071664 = (30479742, 1697071664) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 226 71 71 34 297 4 = (30479742, 1697071664) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 71 + 297 = 40 + 328 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 328 = 40 + 288 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 288 = 40 + 248 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 248 = 40 + 208 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 208 = 40 + 168 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 168 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_8]
  exact hPK_o4_9
private theorem row_o4_ok : rowCheck win19.lo win19.hi 1 (win19.ones 4) = true := by
  change rowCheck 3401 3460 1 ⟨166, 226, 71, 71, 34, 4, 126803⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win19.o5: S=178, D=242, w=77, t=77, u=37, g=5, A=139588
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 779, 817, 855, 892, 928, 963, 997, 1030, 1062, 1093, 1123, 1152, 1180, 1207, 1233, 1258, 1282, 1305, 1327, 1348, 1368, 1387, 1405, 1422, 1438, 1453, 1467, 1480, 1492, 1503, 1513, 1522, 1530, 1537, 1543, 1548, 1552, 1555, 1557]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437, 1476, 1515, 1555]
private theorem hMF_o5 : cFastB 77 77 37 319 77 77 = 1558 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1558 = 39 := by decide +kernel
private theorem hML_o5 : buildCMid 77 77 37 319 (nmin (242 + 1) 77) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1558 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 242 77 77 37 = (318611, 44482458, 15886432) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 178 77 77 37 80 163 0 = 977763 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 178 77 77 37 80 83 977763 = 8115882 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 178 77 77 37 80 3 8115882 = 16480577 := by decide +kernel
private theorem hTR_o5_3 : triRankChunk 178 77 77 37 3 0 16480577 = 16482342 := by decide +kernel
private theorem hTR_o5 : triRankFastB 178 242 77 77 37 = 16482342 := by
  apply triRankFastB_of_chunk
  rw [show 242 + 1 = 80 + 163 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 163 = 80 + 83 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  rw [show 83 = 80 + 3 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_2]
  exact hTR_o5_3
private theorem hPK_o5_0 : pluckerChunk 242 77 77 37 319 5 39 cML_o5 rIL_o5 1558 40 356 0 0 = (1305801, 11756232) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 242 77 77 37 319 5 39 cML_o5 rIL_o5 1558 40 316 1305801 11756232 = (9047759, 112726128) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 242 77 77 37 319 5 39 cML_o5 rIL_o5 1558 40 276 9047759 112726128 = (20015401, 422553820) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 242 77 77 37 319 5 39 cML_o5 rIL_o5 1558 40 236 20015401 422553820 = (28776108, 973059438) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 242 77 77 37 319 5 39 cML_o5 rIL_o5 1558 40 196 28776108 973059438 = (35049588, 1614666298) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 242 77 77 37 319 5 39 cML_o5 rIL_o5 1558 40 156 35049588 1614666298 = (38830273, 2148662778) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 242 77 77 37 319 5 39 cML_o5 rIL_o5 1558 40 116 38830273 2148662778 = (40249572, 2401658644) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 242 77 77 37 319 5 39 cML_o5 rIL_o5 1558 40 76 40249572 2401658644 = (40358161, 2424637608) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 242 77 77 37 319 5 39 cML_o5 rIL_o5 1558 40 36 40358161 2424637608 = (40358161, 2424637608) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 242 77 77 37 319 5 39 cML_o5 rIL_o5 1558 36 0 40358161 2424637608 = (40358161, 2424637608) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 242 77 77 37 319 5 = (40358161, 2424637608) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 77 + 319 = 40 + 356 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 356 = 40 + 316 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 316 = 40 + 276 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 276 = 40 + 236 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 236 = 40 + 196 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 196 = 40 + 156 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 156 = 40 + 116 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 116 = 40 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 76 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  exact hPK_o5_9
private theorem row_o5_ok : rowCheck win19.lo win19.hi 1 (win19.ones 5) = true := by
  change rowCheck 3401 3460 1 ⟨178, 242, 77, 77, 37, 5, 139588⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win19.o6: S=190, D=258, w=83, t=83, u=40, g=6, A=418093
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 902, 943, 984, 1024, 1063, 1101, 1138, 1174, 1209, 1243, 1276, 1308, 1339, 1369, 1398, 1426, 1453, 1479, 1504, 1528, 1551, 1573, 1594, 1614, 1633, 1651, 1668, 1684, 1699, 1713, 1726, 1738, 1749, 1759, 1768, 1776, 1783, 1789, 1794, 1798, 1801, 1803]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659, 1701, 1743, 1786]
private theorem hMF_o6 : cFastB 83 83 40 341 83 83 = 1804 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1804 = 42 := by decide +kernel
private theorem hML_o6 : buildCMid 83 83 40 341 (nmin (258 + 1) 83) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1804 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 258 83 83 40 = (392370, 58485680, 21090400) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 190 83 83 40 80 179 0 = 1083149 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 190 83 83 40 80 99 1083149 = 8907229 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 190 83 83 40 80 19 8907229 = 21417744 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 190 83 83 40 19 0 21417744 = 21652489 := by decide +kernel
private theorem hTR_o6 : triRankFastB 190 258 83 83 40 = 21652489 := by
  apply triRankFastB_of_chunk
  rw [show 258 + 1 = 80 + 179 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 179 = 80 + 99 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 99 = 80 + 19 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  exact hTR_o6_3
private theorem hPK_o6_0 : pluckerChunk 258 83 83 40 341 6 42 cML_o6 rIL_o6 1804 40 384 0 0 = (1395051, 13952118) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 258 83 83 40 341 6 42 cML_o6 rIL_o6 1804 40 344 1395051 13952118 = (9747791, 130808008) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 258 83 83 40 341 6 42 cML_o6 rIL_o6 1804 40 304 9747791 130808008 = (23509768, 490412903) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 258 83 83 40 341 6 42 cML_o6 rIL_o6 1804 40 264 23509768 490412903 = (34906723, 1158879153) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 258 83 83 40 341 6 42 cML_o6 rIL_o6 1804 40 224 34906723 1158879153 = (43439803, 1994399393) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 258 83 83 40 341 6 42 cML_o6 rIL_o6 1804 40 184 43439803 1994399393 = (49086483, 2769318033) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 258 83 83 40 341 6 42 cML_o6 rIL_o6 1804 40 144 49086483 2769318033 = (51876324, 3258539292) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 258 83 83 40 341 6 42 cML_o6 rIL_o6 1804 40 104 51876324 3258539292 = (52461314, 3381838380) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 258 83 83 40 341 6 42 cML_o6 rIL_o6 1804 40 64 52461314 3381838380 = (52462433, 3382117107) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 258 83 83 40 341 6 42 cML_o6 rIL_o6 1804 40 24 52462433 3382117107 = (52462433, 3382117107) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 258 83 83 40 341 6 42 cML_o6 rIL_o6 1804 24 0 52462433 3382117107 = (52462433, 3382117107) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 258 83 83 40 341 6 = (52462433, 3382117107) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 83 + 341 = 40 + 384 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 384 = 40 + 344 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 344 = 40 + 304 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 304 = 40 + 264 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 264 = 40 + 224 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 224 = 40 + 184 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 184 = 40 + 144 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 144 = 40 + 104 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 104 = 40 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 64 = 40 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  exact hPK_o6_10
private theorem row_o6_ok : rowCheck win19.lo win19.hi 1 (win19.ones 6) = true := by
  change rowCheck 3401 3460 1 ⟨190, 258, 83, 83, 40, 6, 418093⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win19.o7: S=204, D=278, w=88, t=88, u=43, g=7, A=435801
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1034, 1078, 1121, 1163, 1204, 1244, 1283, 1321, 1358, 1394, 1429, 1463, 1496, 1528, 1559, 1589, 1618, 1646, 1673, 1699, 1724, 1748, 1771, 1793, 1814, 1834, 1853, 1871, 1888, 1904, 1919, 1933, 1946, 1958, 1969, 1979, 1988, 1996, 2003, 2009, 2014, 2018, 2021, 2023]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852, 1896, 1941, 1986]
private theorem hMF_o7 : cFastB 88 88 43 366 88 88 = 2024 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 2024 = 44 := by decide +kernel
private theorem hML_o7 : buildCMid 88 88 43 366 (nmin (278 + 1) 88) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 2024 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 278 88 88 43 = (475640, 76236490, 27136670) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 204 88 88 43 80 199 0 = 1062935 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 204 88 88 43 80 119 1062935 = 9103696 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 204 88 88 43 80 39 9103696 = 26245820 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 204 88 88 43 39 0 26245820 = 28116650 := by decide +kernel
private theorem hTR_o7 : triRankFastB 204 278 88 88 43 = 28116650 := by
  apply triRankFastB_of_chunk
  rw [show 278 + 1 = 80 + 199 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 199 = 80 + 119 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 119 = 80 + 39 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 278 88 88 43 366 7 44 cML_o7 rIL_o7 2024 40 414 0 0 = (1508101, 16587660) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 278 88 88 43 366 7 44 cML_o7 rIL_o7 2024 40 374 1508101 16587660 = (10604691, 152808690) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 278 88 88 43 366 7 44 cML_o7 rIL_o7 2024 40 334 10604691 152808690 = (27305546, 572205629) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 278 88 88 43 366 7 44 cML_o7 rIL_o7 2024 40 294 27305546 572205629 = (41765383, 1377156597) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 278 88 88 43 366 7 44 cML_o7 rIL_o7 2024 40 254 41765383 1377156597 = (53038623, 2443941557) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 278 88 88 43 366 7 44 cML_o7 rIL_o7 2024 40 214 53038623 2443941557 = (61073463, 3522025717) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 278 88 88 43 366 7 44 cML_o7 rIL_o7 2024 40 174 61073463 3522025717 = (65870313, 4352417381) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 278 88 88 43 366 7 44 cML_o7 rIL_o7 2024 40 134 65870313 4352417381 = (67664833, 4729954696) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 278 88 88 43 366 7 44 cML_o7 rIL_o7 2024 40 94 67664833 4729954696 = (67817153, 4767229452) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 278 88 88 43 366 7 44 cML_o7 rIL_o7 2024 40 54 67817153 4767229452 = (67817153, 4767229452) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 278 88 88 43 366 7 44 cML_o7 rIL_o7 2024 40 14 67817153 4767229452 = (67817153, 4767229452) := by decide +kernel
private theorem hPK_o7_11 : pluckerChunk 278 88 88 43 366 7 44 cML_o7 rIL_o7 2024 14 0 67817153 4767229452 = (67817153, 4767229452) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 278 88 88 43 366 7 = (67817153, 4767229452) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 88 + 366 = 40 + 414 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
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
private theorem row_o7_ok : rowCheck win19.lo win19.hi 1 (win19.ones 7) = true := by
  change rowCheck 3401 3460 1 ⟨204, 278, 88, 88, 43, 7, 435801⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win19.o8: S=216, D=293, w=94, t=94, u=44, g=8, A=517893
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1080, 1125, 1170, 1215, 1260, 1305, 1349, 1392, 1434, 1475, 1515, 1554, 1592, 1629, 1665, 1700, 1734, 1767, 1799, 1830, 1860, 1889, 1917, 1944, 1970, 1995, 2019, 2042, 2064, 2085, 2105, 2124, 2142, 2159, 2175, 2190, 2204, 2217, 2229, 2240, 2250, 2259, 2267, 2274, 2280, 2285, 2289, 2292, 2294]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101, 2148, 2196, 2244, 2293]
private theorem hMF_o8 : cFastB 94 94 44 387 94 94 = 2295 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 2295 = 47 := by decide +kernel
private theorem hML_o8 : buildCMid 94 94 44 387 (nmin (293 + 1) 94) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 2295 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 293 94 94 44 = (566865, 95924880, 34479885) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 216 94 94 44 80 214 0 = 1209523 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 216 94 94 44 80 134 1209523 = 10009154 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 216 94 94 44 80 54 10009154 = 30752769 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 216 94 94 44 54 0 30752769 = 35609559 := by decide +kernel
private theorem hTR_o8 : triRankFastB 216 293 94 94 44 = 35609559 := by
  apply triRankFastB_of_chunk
  rw [show 293 + 1 = 80 + 214 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 214 = 80 + 134 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 134 = 80 + 54 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 293 94 94 44 387 8 47 cML_o8 rIL_o8 2295 40 441 0 0 = (1591401, 19093107) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 293 94 94 44 387 8 47 cML_o8 rIL_o8 2295 40 401 1591401 19093107 = (11236091, 173073227) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 293 94 94 44 387 8 47 cML_o8 rIL_o8 2295 40 361 11236091 173073227 = (30759776, 645876267) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 293 94 94 44 387 8 47 cML_o8 rIL_o8 2295 40 321 30759776 645876267 = (48611565, 1573997677) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 293 94 94 44 387 8 47 cML_o8 rIL_o8 2295 40 281 48611565 1573997677 = (62911504, 2864324883) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 293 94 94 44 387 8 47 cML_o8 rIL_o8 2295 40 241 62911504 2864324883 = (73539524, 4244779123) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 293 94 94 44 387 8 47 cML_o8 rIL_o8 2295 40 201 73539524 4244779123 = (80495544, 5421610963) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 293 94 94 44 387 8 47 cML_o8 rIL_o8 2295 40 161 80495544 5421610963 = (83852878, 6117714343) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 293 94 94 44 387 8 47 cML_o8 rIL_o8 2295 40 121 83852878 6117714343 = (84554738, 6288583018) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 293 94 94 44 387 8 47 cML_o8 rIL_o8 2295 40 81 84554738 6288583018 = (84556471, 6289073109) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 293 94 94 44 387 8 47 cML_o8 rIL_o8 2295 40 41 84556471 6289073109 = (84556471, 6289073109) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 293 94 94 44 387 8 47 cML_o8 rIL_o8 2295 40 1 84556471 6289073109 = (84556471, 6289073109) := by decide +kernel
private theorem hPK_o8_12 : pluckerChunk 293 94 94 44 387 8 47 cML_o8 rIL_o8 2295 1 0 84556471 6289073109 = (84556471, 6289073109) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 293 94 94 44 387 8 = (84556471, 6289073109) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 94 + 387 = 40 + 441 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 441 = 40 + 401 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 401 = 40 + 361 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 361 = 40 + 321 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 321 = 40 + 281 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 281 = 40 + 241 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 241 = 40 + 201 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 201 = 40 + 161 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 161 = 40 + 121 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 121 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_11]
  exact hPK_o8_12
private theorem row_o8_ok : rowCheck win19.lo win19.hi 1 (win19.ones 8) = true := by
  change rowCheck 3401 3460 1 ⟨216, 293, 94, 94, 44, 8, 517893⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win19.o9: S=168, D=228, w=74, t=74, u=35, g=1, A=795
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 738, 774, 810, 845, 879, 912, 944, 975, 1005, 1034, 1062, 1089, 1115, 1140, 1164, 1187, 1209, 1230, 1250, 1269, 1287, 1304, 1320, 1335, 1349, 1362, 1374, 1385, 1395, 1404, 1412, 1419, 1425, 1430, 1434, 1437, 1439]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222, 1257, 1293, 1329, 1366, 1403]
private theorem hMF_o9 : cFastB 74 74 35 302 74 74 = 1440 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1440 = 37 := by decide +kernel
private theorem hML_o9 : buildCMid 74 74 35 302 (nmin (228 + 1) 74) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1440 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 228 74 74 35 = (276480, 36459960, 13229040) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 168 74 74 35 80 149 0 = 998969 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 168 74 74 35 80 69 998969 = 7989290 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 168 74 74 35 69 0 7989290 = 13488600 := by decide +kernel
private theorem hTR_o9 : triRankFastB 168 228 74 74 35 = 13488600 := by
  apply triRankFastB_of_chunk
  rw [show 228 + 1 = 80 + 149 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 149 = 80 + 69 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 228 74 74 35 302 1 37 cML_o9 rIL_o9 1440 40 336 0 0 = (1246301, 6237138) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 228 74 74 35 302 1 37 cML_o9 rIL_o9 1440 40 296 1246301 6237138 = (8515071, 72675968) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 228 74 74 35 302 1 37 cML_o9 rIL_o9 1440 40 256 8515071 72675968 = (18211337, 300040908) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 228 74 74 35 302 1 37 cML_o9 rIL_o9 1440 40 216 18211337 300040908 = (25963316, 735754386) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 228 74 74 35 302 1 37 cML_o9 rIL_o9 1440 40 176 25963316 735754386 = (31421156, 1256661666) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 228 74 74 35 302 1 37 cML_o9 rIL_o9 1440 40 136 31421156 1256661666 = (34576066, 1679836135) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 228 74 74 35 302 1 37 cML_o9 rIL_o9 1440 40 96 34576066 1679836135 = (35625166, 1858669194) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 228 74 74 35 302 1 37 cML_o9 rIL_o9 1440 40 56 35625166 1858669194 = (35672216, 1868248839) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 228 74 74 35 302 1 37 cML_o9 rIL_o9 1440 40 16 35672216 1868248839 = (35672216, 1868248839) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 228 74 74 35 302 1 37 cML_o9 rIL_o9 1440 16 0 35672216 1868248839 = (35672216, 1868248839) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 228 74 74 35 302 1 = (35672216, 1868248839) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 74 + 302 = 40 + 336 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 336 = 40 + 296 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 296 = 40 + 256 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 256 = 40 + 216 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 216 = 40 + 176 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 176 = 40 + 136 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 136 = 40 + 96 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 96 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_8]
  exact hPK_o9_9
private theorem row_o9_ok : rowCheck win19.lo win19.hi 1 (win19.ones 9) = true := by
  change rowCheck 3401 3460 1 ⟨168, 228, 74, 74, 35, 1, 795⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win19.h0: S=33, D=45, w=13, t=13, u=6, g=1, A=75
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
private theorem row_h0_ok : rowCheck win19.lo win19.hi 2 (win19.h0) = true := by
  change rowCheck 3401 3460 2 ⟨33, 45, 13, 13, 6, 1, 75⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win19.h1: S=125, D=170, w=55, t=55, u=25, g=16, A=169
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
private theorem row_h1_ok : rowCheck win19.lo win19.hi 2 (win19.h1) = true := by
  change rowCheck 3401 3460 2 ⟨125, 170, 55, 55, 25, 16, 169⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win19_ok : windowCheck win19 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
