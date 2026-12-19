import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win18.o0: S=108, D=147, w=47, t=47, u=21, g=0, A=39007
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
private theorem row_o0_ok : rowCheck win18.lo win18.hi 1 (win18.ones 0) = true := by
  change rowCheck 3341 3400 1 ⟨108, 147, 47, 47, 21, 0, 39007⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win18.o1: S=123, D=167, w=53, t=53, u=25, g=1, A=57236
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
private theorem row_o1_ok : rowCheck win18.lo win18.hi 1 (win18.ones 1) = true := by
  change rowCheck 3341 3400 1 ⟨123, 167, 53, 53, 25, 1, 57236⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win18.o2: S=137, D=187, w=59, t=59, u=28, g=2, A=195961
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 550, 577, 603, 628, 652, 675, 697, 718, 738, 757, 775, 792, 808, 823, 837, 850, 862, 873, 883, 892, 900, 907, 913, 918, 922, 925, 927]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891, 921]
private theorem hMF_o2 : cFastB 59 59 28 246 59 59 = 928 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 928 = 30 := by decide +kernel
private theorem hML_o2 : buildCMid 59 59 28 246 (nmin (187 + 1) 59) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 928 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 187 59 59 28 = (147088, 15850240, 5610746) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 137 59 59 28 80 108 0 = 749130 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 137 59 59 28 80 28 749130 = 5369046 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 137 59 59 28 28 0 5369046 = 5843051 := by decide +kernel
private theorem hTR_o2 : triRankFastB 137 187 59 59 28 = 5843051 := by
  apply triRankFastB_of_chunk
  rw [show 187 + 1 = 80 + 108 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 108 = 80 + 28 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 187 59 59 28 246 2 30 cML_o2 rIL_o2 928 40 265 0 0 = (996401, 5990801) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 187 59 59 28 246 2 30 cML_o2 rIL_o2 928 40 225 996401 5990801 = (5736905, 63074360) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 187 59 59 28 246 2 30 cML_o2 rIL_o2 928 40 185 5736905 63074360 = (10208351, 228417192) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 187 59 59 28 246 2 30 cML_o2 rIL_o2 928 40 145 10208351 228417192 = (13221671, 455690112) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 187 59 59 28 246 2 30 cML_o2 rIL_o2 928 40 105 13221671 455690112 = (14752354, 629591701) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 187 59 59 28 246 2 30 cML_o2 rIL_o2 928 40 65 14752354 629591701 = (15049574, 673383097) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 187 59 59 28 246 2 30 cML_o2 rIL_o2 928 40 25 15049574 673383097 = (15049581, 673384397) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 187 59 59 28 246 2 30 cML_o2 rIL_o2 928 25 0 15049581 673384397 = (15049581, 673384397) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 187 59 59 28 246 2 = (15049581, 673384397) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 59 + 246 = 40 + 265 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 265 = 40 + 225 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 225 = 40 + 185 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 185 = 40 + 145 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 145 = 40 + 105 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 105 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  exact hPK_o2_7
private theorem row_o2_ok : rowCheck win18.lo win18.hi 1 (win18.ones 2) = true := by
  change rowCheck 3341 3400 1 ⟨137, 187, 59, 59, 28, 2, 195961⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win18.o3: S=151, D=205, w=65, t=65, u=31, g=3, A=113948
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 624, 655, 685, 714, 742, 769, 795, 820, 844, 867, 889, 910, 930, 949, 967, 984, 1000, 1015, 1029, 1042, 1054, 1065, 1075, 1084, 1092, 1099, 1105, 1110, 1114, 1117, 1119]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104]
private theorem hMF_o3 : cFastB 65 65 31 270 65 65 = 1120 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 1120 = 33 := by decide +kernel
private theorem hML_o3 : buildCMid 65 65 31 270 (nmin (205 + 1) 65) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 1120 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 205 65 65 31 = (194320, 22970640, 8171024) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 151 65 65 31 80 126 0 = 845818 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 151 65 65 31 80 46 845818 = 6621914 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 151 65 65 31 46 0 6621914 = 8557659 := by decide +kernel
private theorem hTR_o3 : triRankFastB 151 205 65 65 31 = 8557659 := by
  apply triRankFastB_of_chunk
  rw [show 205 + 1 = 80 + 126 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 126 = 80 + 46 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 205 65 65 31 270 3 33 cML_o3 rIL_o3 1120 40 295 0 0 = (1097551, 7692515) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 205 65 65 31 270 3 33 cML_o3 rIL_o3 1120 40 255 1097551 7692515 = (6910087, 77975853) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 205 65 65 31 270 3 33 cML_o3 rIL_o3 1120 40 215 6910087 77975853 = (13138694, 287943909) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 205 65 65 31 270 3 33 cML_o3 rIL_o3 1120 40 175 13138694 287943909 = (17646333, 609501237) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 205 65 65 31 270 3 33 cML_o3 rIL_o3 1120 40 135 17646333 609501237 = (20361973, 909077677) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 205 65 65 31 270 3 33 cML_o3 rIL_o3 1120 40 95 20361973 909077677 = (21357029, 1055329965) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 205 65 65 31 270 3 33 cML_o3 rIL_o3 1120 40 55 21357029 1055329965 = (21415505, 1065812580) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 205 65 65 31 270 3 33 cML_o3 rIL_o3 1120 40 15 21415505 1065812580 = (21415505, 1065812580) := by decide +kernel
private theorem hPK_o3_8 : pluckerChunk 205 65 65 31 270 3 33 cML_o3 rIL_o3 1120 15 0 21415505 1065812580 = (21415505, 1065812580) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 205 65 65 31 270 3 = (21415505, 1065812580) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 65 + 270 = 40 + 295 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 295 = 40 + 255 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 255 = 40 + 215 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 215 = 40 + 175 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 175 = 40 + 135 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 135 = 40 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 95 = 40 + 55 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  rw [show 55 = 40 + 15 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_7]
  exact hPK_o3_8
private theorem row_o3_ok : rowCheck win18.lo win18.hi 1 (win18.ones 3) = true := by
  change rowCheck 3341 3400 1 ⟨151, 205, 65, 65, 31, 3, 113948⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win18.o4: S=163, D=222, w=71, t=71, u=34, g=4, A=171517
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 735, 769, 802, 834, 865, 895, 924, 952, 979, 1005, 1030, 1054, 1077, 1099, 1120, 1140, 1159, 1177, 1194, 1210, 1225, 1239, 1252, 1264, 1275, 1285, 1294, 1302, 1309, 1315, 1320, 1324, 1327, 1329]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266, 1302]
private theorem hMF_o4 : cFastB 71 71 34 293 71 71 = 1330 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1330 = 36 := by decide +kernel
private theorem hML_o4 : buildCMid 71 71 34 293 (nmin (222 + 1) 71) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1330 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 222 71 71 34 = (249375, 31959235, 11457845) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 163 71 71 34 80 143 0 = 912162 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 163 71 71 34 80 63 912162 = 7441820 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 163 71 71 34 63 0 7441820 = 11780100 := by decide +kernel
private theorem hTR_o4 : triRankFastB 163 222 71 71 34 = 11780100 := by
  apply triRankFastB_of_chunk
  rw [show 222 + 1 = 80 + 143 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 143 = 80 + 63 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 222 71 71 34 293 4 36 cML_o4 rIL_o4 1330 40 324 0 0 = (1192751, 9549090) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 222 71 71 34 293 4 36 cML_o4 rIL_o4 1330 40 284 1192751 9549090 = (7982566, 93844859) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 222 71 71 34 293 4 36 cML_o4 rIL_o4 1330 40 244 7982566 93844859 = (16293118, 349750183) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 222 71 71 34 293 4 36 cML_o4 rIL_o4 1330 40 204 16293118 349750183 = (22629579, 774830415) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 222 71 71 34 293 4 36 cML_o4 rIL_o4 1330 40 164 22629579 774830415 = (26838659, 1222690755) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 222 71 71 34 293 4 36 cML_o4 rIL_o4 1330 40 124 26838659 1222690755 = (28930504, 1524954387) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 222 71 71 34 293 4 36 cML_o4 rIL_o4 1330 40 84 28930504 1524954387 = (29341214, 1598458005) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 222 71 71 34 293 4 36 cML_o4 rIL_o4 1330 40 44 29341214 1598458005 = (29341334, 1598484106) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 222 71 71 34 293 4 36 cML_o4 rIL_o4 1330 40 4 29341334 1598484106 = (29341334, 1598484106) := by decide +kernel
private theorem hPK_o4_9 : pluckerChunk 222 71 71 34 293 4 36 cML_o4 rIL_o4 1330 4 0 29341334 1598484106 = (29341334, 1598484106) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 222 71 71 34 293 4 = (29341334, 1598484106) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 71 + 293 = 40 + 324 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 324 = 40 + 284 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 284 = 40 + 244 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 244 = 40 + 204 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 204 = 40 + 164 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 164 = 40 + 124 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 124 = 40 + 84 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 84 = 40 + 44 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  rw [show 44 = 40 + 4 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_8]
  exact hPK_o4_9
private theorem row_o4_ok : rowCheck win18.lo win18.hi 1 (win18.ones 4) = true := by
  change rowCheck 3341 3400 1 ⟨163, 222, 71, 71, 34, 4, 171517⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win18.o5: S=176, D=239, w=77, t=77, u=37, g=5, A=102726
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 779, 817, 855, 892, 928, 963, 997, 1030, 1062, 1093, 1123, 1152, 1180, 1207, 1233, 1258, 1282, 1305, 1327, 1348, 1368, 1387, 1405, 1422, 1438, 1453, 1467, 1480, 1492, 1503, 1513, 1522, 1530, 1537, 1543, 1548, 1552, 1555, 1557]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437, 1476, 1515, 1555]
private theorem hMF_o5 : cFastB 77 77 37 316 77 77 = 1558 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1558 = 39 := by decide +kernel
private theorem hML_o5 : buildCMid 77 77 37 316 (nmin (239 + 1) 77) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1558 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 239 77 77 37 = (313937, 43356024, 15647431) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 176 77 77 37 80 160 0 = 1015644 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 176 77 77 37 80 80 1015644 = 8265265 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 176 77 77 37 80 0 8265265 = 16049033 := by decide +kernel
private theorem hTR_o5 : triRankFastB 176 239 77 77 37 = 16049033 := by
  apply triRankFastB_of_chunk
  rw [show 239 + 1 = 80 + 160 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 160 = 80 + 80 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 239 77 77 37 316 5 39 cML_o5 rIL_o5 1558 40 353 0 0 = (1287951, 11596065) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 239 77 77 37 316 5 39 cML_o5 rIL_o5 1558 40 313 1287951 11596065 = (8912840, 111062061) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 239 77 77 37 316 5 39 cML_o5 rIL_o5 1558 40 273 8912840 111062061 = (19693522, 415559359) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 239 77 77 37 316 5 39 cML_o5 rIL_o5 1558 40 233 19693522 415559359 = (28267269, 954113778) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 239 77 77 37 316 5 39 cML_o5 rIL_o5 1558 40 193 28267269 954113778 = (34353789, 1576307758) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 239 77 77 37 316 5 39 cML_o5 rIL_o5 1558 40 153 34353789 1576307758 = (37947590, 2083425422) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 239 77 77 37 316 5 39 cML_o5 rIL_o5 1558 40 113 37947590 2083425422 = (39216340, 2309142407) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 239 77 77 37 316 5 39 cML_o5 rIL_o5 1558 40 73 39216340 2309142407 = (39292342, 2325202193) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 239 77 77 37 316 5 39 cML_o5 rIL_o5 1558 40 33 39292342 2325202193 = (39292342, 2325202193) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 239 77 77 37 316 5 39 cML_o5 rIL_o5 1558 33 0 39292342 2325202193 = (39292342, 2325202193) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 239 77 77 37 316 5 = (39292342, 2325202193) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 77 + 316 = 40 + 353 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 353 = 40 + 313 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 313 = 40 + 273 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 273 = 40 + 233 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 233 = 40 + 193 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 193 = 40 + 153 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 153 = 40 + 113 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 113 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  exact hPK_o5_9
private theorem row_o5_ok : rowCheck win18.lo win18.hi 1 (win18.ones 5) = true := by
  change rowCheck 3341 3400 1 ⟨176, 239, 77, 77, 37, 5, 102726⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win18.o6: S=189, D=257, w=82, t=82, u=40, g=6, A=285869
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 902, 943, 983, 1022, 1060, 1097, 1133, 1168, 1202, 1235, 1267, 1298, 1328, 1357, 1385, 1412, 1438, 1463, 1487, 1510, 1532, 1553, 1573, 1592, 1610, 1627, 1643, 1658, 1672, 1685, 1697, 1708, 1718, 1727, 1735, 1742, 1748, 1753, 1757, 1760, 1762]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659, 1701, 1743]
private theorem hMF_o6 : cFastB 82 82 40 339 82 82 = 1763 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1763 = 41 := by decide +kernel
private theorem hML_o6 : buildCMid 82 82 40 339 (nmin (257 + 1) 82) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1763 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 257 82 82 40 = (382571, 56743918, 20327349) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 189 82 82 40 80 178 0 = 1039432 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 189 82 82 40 80 98 1039432 = 8674082 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 189 82 82 40 80 18 8674082 = 20791238 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 189 82 82 40 18 0 20791238 = 20992163 := by decide +kernel
private theorem hTR_o6 : triRankFastB 189 257 82 82 40 = 20992163 := by
  apply triRankFastB_of_chunk
  rw [show 257 + 1 = 80 + 178 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 178 = 80 + 98 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 98 = 80 + 18 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  exact hTR_o6_3
private theorem hPK_o6_0 : pluckerChunk 257 82 82 40 339 6 41 cML_o6 rIL_o6 1763 40 381 0 0 = (1389101, 13892779) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 257 82 82 40 339 6 41 cML_o6 rIL_o6 1763 40 341 1389101 13892779 = (9702691, 130208219) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 257 82 82 40 339 6 41 cML_o6 rIL_o6 1763 40 301 9702691 130208219 = (23097316, 487257345) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 257 82 82 40 339 6 41 cML_o6 rIL_o6 1763 40 261 23097316 487257345 = (34125364, 1145531052) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 257 82 82 40 339 6 41 cML_o6 rIL_o6 1763 40 221 34125364 1145531052 = (42350224, 1959994532) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 257 82 82 40 339 6 41 cML_o6 rIL_o6 1763 40 181 42350224 1959994532 = (47754284, 2707501212) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 257 82 82 40 339 6 41 cML_o6 rIL_o6 1763 40 141 47754284 2707501212 = (50371123, 3169021847) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 257 82 82 40 339 6 41 cML_o6 rIL_o6 1763 40 101 50371123 3169021847 = (50881323, 3276928421) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 257 82 82 40 339 6 41 cML_o6 rIL_o6 1763 40 61 50881323 3276928421 = (50881611, 3277000725) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 257 82 82 40 339 6 41 cML_o6 rIL_o6 1763 40 21 50881611 3277000725 = (50881611, 3277000725) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 257 82 82 40 339 6 41 cML_o6 rIL_o6 1763 21 0 50881611 3277000725 = (50881611, 3277000725) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 257 82 82 40 339 6 = (50881611, 3277000725) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 82 + 339 = 40 + 381 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 381 = 40 + 341 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 341 = 40 + 301 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 301 = 40 + 261 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 261 = 40 + 221 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 221 = 40 + 181 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 181 = 40 + 141 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 141 = 40 + 101 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 101 = 40 + 61 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 61 = 40 + 21 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  exact hPK_o6_10
private theorem row_o6_ok : rowCheck win18.lo win18.hi 1 (win18.ones 6) = true := by
  change rowCheck 3341 3400 1 ⟨189, 257, 82, 82, 40, 6, 285869⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win18.o7: S=201, D=273, w=88, t=88, u=43, g=7, A=159656
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1034, 1078, 1121, 1163, 1204, 1244, 1283, 1321, 1358, 1394, 1429, 1463, 1496, 1528, 1559, 1589, 1618, 1646, 1673, 1699, 1724, 1748, 1771, 1793, 1814, 1834, 1853, 1871, 1888, 1904, 1919, 1933, 1946, 1958, 1969, 1979, 1988, 1996, 2003, 2009, 2014, 2018, 2021, 2023]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852, 1896, 1941, 1986]
private theorem hMF_o7 : cFastB 88 88 43 361 88 88 = 2024 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 2024 = 44 := by decide +kernel
private theorem hML_o7 : buildCMid 88 88 43 361 (nmin (273 + 1) 88) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 2024 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 273 88 88 43 = (465520, 73443370, 26544760) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 201 88 88 43 80 194 0 = 1147049 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 201 88 88 43 80 114 1147049 = 9453357 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 201 88 88 43 80 34 9453357 = 25892282 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 201 88 88 43 34 0 25892282 = 27150707 := by decide +kernel
private theorem hTR_o7 : triRankFastB 201 273 88 88 43 = 27150707 := by
  apply triRankFastB_of_chunk
  rw [show 273 + 1 = 80 + 194 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 194 = 80 + 114 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 114 = 80 + 34 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 273 88 88 43 361 7 44 cML_o7 rIL_o7 2024 40 409 0 0 = (1478351, 16261215) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 273 88 88 43 361 7 44 cML_o7 rIL_o7 2024 40 369 1478351 16261215 = (10379191, 149584245) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 273 88 88 43 361 7 44 cML_o7 rIL_o7 2024 40 329 10379191 149584245 = (26683056, 559032709) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 273 88 88 43 361 7 44 cML_o7 rIL_o7 2024 40 289 26683056 559032709 = (40738093, 1341154862) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 273 88 88 43 361 7 44 cML_o7 rIL_o7 2024 40 249 40738093 1341154862 = (51606533, 2369178022) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 273 88 88 43 361 7 44 cML_o7 rIL_o7 2024 40 209 51606533 2369178022 = (59236573, 3392308382) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 273 88 88 43 361 7 44 cML_o7 rIL_o7 2024 40 169 59236573 3392308382 = (63630544, 4151929531) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 273 88 88 43 361 7 44 cML_o7 rIL_o7 2024 40 129 63630544 4151929531 = (65118314, 4464183935) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 273 88 88 43 361 7 44 cML_o7 rIL_o7 2024 40 89 65118314 4464183935 = (65203608, 4485024947) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 273 88 88 43 361 7 44 cML_o7 rIL_o7 2024 40 49 65203608 4485024947 = (65203608, 4485024947) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 273 88 88 43 361 7 44 cML_o7 rIL_o7 2024 40 9 65203608 4485024947 = (65203608, 4485024947) := by decide +kernel
private theorem hPK_o7_11 : pluckerChunk 273 88 88 43 361 7 44 cML_o7 rIL_o7 2024 9 0 65203608 4485024947 = (65203608, 4485024947) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 273 88 88 43 361 7 = (65203608, 4485024947) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 88 + 361 = 40 + 409 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 409 = 40 + 369 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 369 = 40 + 329 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 329 = 40 + 289 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 289 = 40 + 249 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 249 = 40 + 209 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 209 = 40 + 169 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 169 = 40 + 129 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 129 = 40 + 89 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 89 = 40 + 49 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  rw [show 49 = 40 + 9 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_10]
  exact hPK_o7_11
private theorem row_o7_ok : rowCheck win18.lo win18.hi 1 (win18.ones 7) = true := by
  change rowCheck 3341 3400 1 ⟨201, 273, 88, 88, 43, 7, 159656⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win18.o8: S=214, D=291, w=93, t=93, u=44, g=8, A=120129
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1080, 1125, 1170, 1215, 1260, 1304, 1347, 1389, 1430, 1470, 1509, 1547, 1584, 1620, 1655, 1689, 1722, 1754, 1785, 1815, 1844, 1872, 1899, 1925, 1950, 1974, 1997, 2019, 2040, 2060, 2079, 2097, 2114, 2130, 2145, 2159, 2172, 2184, 2195, 2205, 2214, 2222, 2229, 2235, 2240, 2244, 2247, 2249]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101, 2148, 2196, 2244]
private theorem hMF_o8 : cFastB 93 93 44 384 93 93 = 2250 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 2250 = 47 := by decide +kernel
private theorem hML_o8 : buildCMid 93 93 44 384 (nmin (291 + 1) 93) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 2250 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 291 93 93 44 = (552375, 92789250, 33262935) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 214 93 93 44 80 212 0 = 1162744 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 214 93 93 44 80 132 1162744 = 9768725 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 214 93 93 44 80 52 9768725 = 29943218 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 214 93 93 44 52 0 29943218 = 34288050 := by decide +kernel
private theorem hTR_o8 : triRankFastB 214 291 93 93 44 = 34288050 := by
  apply triRankFastB_of_chunk
  rw [show 291 + 1 = 80 + 212 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 212 = 80 + 132 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 132 = 80 + 52 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 291 93 93 44 384 8 47 cML_o8 rIL_o8 2250 40 437 0 0 = (1579501, 18950629) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 291 93 93 44 384 8 47 cML_o8 rIL_o8 2250 40 397 1579501 18950629 = (11145891, 171693249) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 291 93 93 44 384 8 47 cML_o8 rIL_o8 2250 40 357 11145891 171693249 = (30237929, 639870600) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 291 93 93 44 384 8 47 cML_o8 rIL_o8 2250 40 317 30237929 639870600 = (47521255, 1553925239) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 291 93 93 44 384 8 47 cML_o8 rIL_o8 2250 40 277 47521255 1553925239 = (61307264, 2812789266) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 291 93 93 44 384 8 47 cML_o8 rIL_o8 2250 40 237 61307264 2812789266 = (71493304, 4146732526) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 291 93 93 44 384 8 47 cML_o8 rIL_o8 2250 40 197 71493304 4146732526 = (78079344, 5267758986) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 291 93 93 44 384 8 47 cML_o8 rIL_o8 2250 40 157 78079344 5267758986 = (81155114, 5908305766) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 291 93 93 44 384 8 47 cML_o8 rIL_o8 2250 40 117 81155114 5908305766 = (81731594, 6048977607) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 291 93 93 44 384 8 47 cML_o8 rIL_o8 2250 40 77 81731594 6048977607 = (81731822, 6049042676) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 291 93 93 44 384 8 47 cML_o8 rIL_o8 2250 40 37 81731822 6049042676 = (81731822, 6049042676) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 291 93 93 44 384 8 47 cML_o8 rIL_o8 2250 37 0 81731822 6049042676 = (81731822, 6049042676) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 291 93 93 44 384 8 = (81731822, 6049042676) := by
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
private theorem row_o8_ok : rowCheck win18.lo win18.hi 1 (win18.ones 8) = true := by
  change rowCheck 3341 3400 1 ⟨214, 291, 93, 93, 44, 8, 120129⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win18.o9: S=166, D=226, w=73, t=73, u=34, g=1, A=796
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 735, 770, 805, 839, 872, 904, 935, 965, 994, 1022, 1049, 1075, 1100, 1124, 1147, 1169, 1190, 1210, 1229, 1247, 1264, 1280, 1295, 1309, 1322, 1334, 1345, 1355, 1364, 1372, 1379, 1385, 1390, 1394, 1397, 1399]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222, 1257, 1293, 1329, 1366]
private theorem hMF_o9 : cFastB 73 73 34 299 73 73 = 1400 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1400 = 37 := by decide +kernel
private theorem hML_o9 : buildCMid 73 73 34 299 (nmin (226 + 1) 73) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1400 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 226 73 73 34 = (266700, 34839700, 12578930) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 166 73 73 34 80 147 0 = 955110 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 166 73 73 34 80 67 955110 = 7743281 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 166 73 73 34 67 0 7743281 = 12813255 := by decide +kernel
private theorem hTR_o9 : triRankFastB 166 226 73 73 34 = 12813255 := by
  apply triRankFastB_of_chunk
  rw [show 226 + 1 = 80 + 147 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 147 = 80 + 67 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 226 73 73 34 299 1 37 cML_o9 rIL_o9 1400 40 332 0 0 = (1234401, 6177960) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 226 73 73 34 299 1 37 cML_o9 rIL_o9 1400 40 292 1234401 6177960 = (8382781, 71911955) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 226 73 73 34 299 1 37 cML_o9 rIL_o9 1400 40 252 8382781 71911955 = (17688506, 295945095) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 226 73 73 34 299 1 37 cML_o9 rIL_o9 1400 40 212 17688506 295945095 = (25076071, 719561687) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 226 73 73 34 299 1 37 cML_o9 rIL_o9 1400 40 172 25076071 719561687 = (30230831, 1217566207) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 226 73 73 34 299 1 37 cML_o9 rIL_o9 1400 40 132 30230831 1217566207 = (33147390, 1611915748) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 226 73 73 34 299 1 37 cML_o9 rIL_o9 1400 40 92 33147390 1611915748 = (34051210, 1766715913) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 226 73 73 34 299 1 37 cML_o9 rIL_o9 1400 40 52 34051210 1766715913 = (34079650, 1772535812) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 226 73 73 34 299 1 37 cML_o9 rIL_o9 1400 40 12 34079650 1772535812 = (34079650, 1772535812) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 226 73 73 34 299 1 37 cML_o9 rIL_o9 1400 12 0 34079650 1772535812 = (34079650, 1772535812) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 226 73 73 34 299 1 = (34079650, 1772535812) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 73 + 299 = 40 + 332 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 332 = 40 + 292 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 292 = 40 + 252 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 252 = 40 + 212 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 212 = 40 + 172 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 172 = 40 + 132 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 132 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_8]
  exact hPK_o9_9
private theorem row_o9_ok : rowCheck win18.lo win18.hi 1 (win18.ones 9) = true := by
  change rowCheck 3341 3400 1 ⟨166, 226, 73, 73, 34, 1, 796⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win18.h0: S=32, D=43, w=13, t=13, u=6, g=1, A=85
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 41, 46, 50, 53, 55]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53]
private theorem hMF_h0 : cFastB 13 13 6 56 13 13 = 56 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 56 = 7 := by decide +kernel
private theorem hML_h0 : buildCMid 13 13 6 56 (nmin (43 + 1) 13) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 56 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 43 13 13 6 = (2100, 51716, 17332) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 32 13 13 6 44 0 0 = 20467 := by decide +kernel
private theorem hTR_h0 : triRankFastB 32 43 13 13 6 = 20467 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 43 13 13 6 56 1 7 cML_h0 rIL_h0 56 40 29 0 0 = (43982, 446279) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 43 13 13 6 56 1 7 cML_h0 rIL_h0 56 29 0 43982 446279 = (46897, 538271) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 43 13 13 6 56 1 = (46897, 538271) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 13 + 56 = 40 + 29 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  exact hPK_h0_1
private theorem row_h0_ok : rowCheck win18.lo win18.hi 2 (win18.h0) = true := by
  change rowCheck 3341 3400 2 ⟨32, 43, 13, 13, 6, 1, 85⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win18.h1: S=125, D=170, w=55, t=55, u=26, g=16, A=169
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 485, 510, 534, 557, 579, 600, 620, 639, 657, 674, 690, 705, 719, 732, 744, 755, 765, 774, 782, 789, 795, 800, 804, 807, 809]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553, 584, 616, 648, 681, 714, 748, 782]
private theorem hMF_h1 : cFastB 55 55 26 225 55 55 = 810 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 810 = 28 := by decide +kernel
private theorem hML_h1 : buildCMid 55 55 26 225 (nmin (170 + 1) 55) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 16 810 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 170 55 55 26 = (116235, 11423295, 4127589) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 125 55 55 26 80 91 0 = 751904 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 125 55 55 26 80 11 751904 = 4184293 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 125 55 55 26 11 0 4184293 = 4217898 := by decide +kernel
private theorem hTR_h1 : triRankFastB 125 170 55 55 26 = 4217898 := by
  apply triRankFastB_of_chunk
  rw [show 170 + 1 = 80 + 91 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  rw [show 91 = 80 + 11 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_1]
  exact hTR_h1_2
private theorem hPK_h1_0 : pluckerChunk 170 55 55 26 225 16 28 cML_h1 rIL_h1 810 40 240 0 0 = (811951, 16256406) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 170 55 55 26 225 16 28 cML_h1 rIL_h1 810 40 200 811951 16256406 = (4161614, 116699654) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 170 55 55 26 225 16 28 cML_h1 rIL_h1 810 40 160 4161614 116699654 = (6660654, 279155354) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 170 55 55 26 225 16 28 cML_h1 rIL_h1 810 40 120 6660654 279155354 = (7863775, 403727062) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 170 55 55 26 225 16 28 cML_h1 rIL_h1 810 40 80 7863775 403727062 = (8014465, 424351993) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 170 55 55 26 225 16 28 cML_h1 rIL_h1 810 40 40 8014465 424351993 = (8014465, 424351993) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 170 55 55 26 225 16 28 cML_h1 rIL_h1 810 40 0 8014465 424351993 = (8014465, 424351993) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 170 55 55 26 225 16 = (8014465, 424351993) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 55 + 225 = 40 + 240 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 240 = 40 + 200 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 200 = 40 + 160 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 160 = 40 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 120 = 40 + 80 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 80 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  exact hPK_h1_6
private theorem row_h1_ok : rowCheck win18.lo win18.hi 2 (win18.h1) = true := by
  change rowCheck 3341 3400 2 ⟨125, 170, 55, 55, 26, 16, 169⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win18_ok : windowCheck win18 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
