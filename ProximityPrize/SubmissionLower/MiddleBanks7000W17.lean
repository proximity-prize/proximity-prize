import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win17.o0: S=108, D=147, w=47, t=47, u=21, g=0, A=38212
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
private theorem row_o0_ok : rowCheck win17.lo win17.hi 1 (win17.ones 0) = true := by
  change rowCheck 3281 3340 1 ⟨108, 147, 47, 47, 21, 0, 38212⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win17.o1: S=123, D=167, w=53, t=53, u=24, g=1, A=67982
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 474, 497, 519, 540, 560, 579, 597, 614, 630, 645, 659, 672, 684, 695, 705, 714, 722, 729, 735, 740, 744, 747, 749]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726]
private theorem hMF_o1 : cFastB 53 53 24 220 53 53 = 750 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 750 = 27 := by decide +kernel
private theorem hML_o1 : buildCMid 53 53 24 220 (nmin (167 + 1) 53) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 750 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 167 53 53 24 = (106125, 10220000, 3622725) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 123 53 53 24 80 88 0 = 706242 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 123 53 53 24 80 8 706242 = 3797461 := by decide +kernel
private theorem hTR_o1_2 : triRankChunk 123 53 53 24 8 0 3797461 = 3811591 := by decide +kernel
private theorem hTR_o1 : triRankFastB 123 167 53 53 24 = 3811591 := by
  apply triRankFastB_of_chunk
  rw [show 167 + 1 = 80 + 88 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  rw [show 88 = 80 + 8 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_1]
  exact hTR_o1_2
private theorem hPK_o1_0 : pluckerChunk 167 53 53 24 220 1 27 cML_o1 rIL_o1 750 40 233 0 0 = (883351, 4432209) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 167 53 53 24 220 1 27 cML_o1 rIL_o1 750 40 193 883351 4432209 = (4493065, 48909620) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 167 53 53 24 220 1 27 cML_o1 rIL_o1 750 40 153 4493065 48909620 = (7477831, 170044824) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 167 53 53 24 220 1 27 cML_o1 rIL_o1 750 40 113 7477831 170044824 = (9269791, 312025124) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 167 53 53 24 220 1 27 cML_o1 rIL_o1 750 40 73 9269791 312025124 = (9898896, 384685764) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 167 53 53 24 220 1 27 cML_o1 rIL_o1 750 40 33 9898896 384685764 = (9922884, 388206793) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 167 53 53 24 220 1 27 cML_o1 rIL_o1 750 33 0 9922884 388206793 = (9922884, 388206793) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 167 53 53 24 220 1 = (9922884, 388206793) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 53 + 220 = 40 + 233 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 233 = 40 + 193 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 193 = 40 + 153 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 153 = 40 + 113 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 113 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win17.lo win17.hi 1 (win17.ones 1) = true := by
  change rowCheck 3281 3340 1 ⟨123, 167, 53, 53, 24, 1, 67982⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win17.o2: S=136, D=185, w=59, t=59, u=28, g=2, A=88476
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 550, 577, 603, 628, 652, 675, 697, 718, 738, 757, 775, 792, 808, 823, 837, 850, 862, 873, 883, 892, 900, 907, 913, 918, 922, 925, 927]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891, 921]
private theorem hMF_o2 : cFastB 59 59 28 244 59 59 = 928 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 928 = 30 := by decide +kernel
private theorem hML_o2 : buildCMid 59 59 28 244 (nmin (185 + 1) 59) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 928 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 185 59 59 28 = (145232, 15504096, 5538130) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 136 59 59 28 80 106 0 = 778548 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 136 59 59 28 80 26 778548 = 5359108 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 136 59 59 28 26 0 5359108 = 5743219 := by decide +kernel
private theorem hTR_o2 : triRankFastB 136 185 59 59 28 = 5743219 := by
  apply triRankFastB_of_chunk
  rw [show 185 + 1 = 80 + 106 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 106 = 80 + 26 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 185 59 59 28 244 2 30 cML_o2 rIL_o2 928 40 263 0 0 = (984501, 5919723) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 185 59 59 28 244 2 30 cML_o2 rIL_o2 928 40 223 984501 5919723 = (5661041, 62235582) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 185 59 59 28 244 2 30 cML_o2 rIL_o2 928 40 183 5661041 62235582 = (10058247, 224754266) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 185 59 59 28 244 2 30 cML_o2 rIL_o2 928 40 143 10058247 224754266 = (12997327, 446286786) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 185 59 59 28 244 2 30 cML_o2 rIL_o2 928 40 103 12997327 446286786 = (14455007, 611647019) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 185 59 59 28 244 2 30 cML_o2 rIL_o2 928 40 63 14455007 611647019 = (14713547, 649606357) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 185 59 59 28 244 2 30 cML_o2 rIL_o2 928 40 23 14713547 649606357 = (14713547, 649606357) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 185 59 59 28 244 2 30 cML_o2 rIL_o2 928 23 0 14713547 649606357 = (14713547, 649606357) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 185 59 59 28 244 2 = (14713547, 649606357) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 59 + 244 = 40 + 263 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 263 = 40 + 223 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 223 = 40 + 183 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 183 = 40 + 143 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 143 = 40 + 103 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 103 = 40 + 63 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 63 = 40 + 23 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  exact hPK_o2_7
private theorem row_o2_ok : rowCheck win17.lo win17.hi 1 (win17.ones 2) = true := by
  change rowCheck 3281 3340 1 ⟨136, 185, 59, 59, 28, 2, 88476⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win17.o3: S=149, D=203, w=65, t=65, u=31, g=3, A=114854
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 624, 655, 685, 714, 742, 769, 795, 820, 844, 867, 889, 910, 930, 949, 967, 984, 1000, 1015, 1029, 1042, 1054, 1065, 1075, 1084, 1092, 1099, 1105, 1110, 1114, 1117, 1119]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104]
private theorem hMF_o3 : cFastB 65 65 31 268 65 65 = 1120 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 1120 = 33 := by decide +kernel
private theorem hML_o3 : buildCMid 65 65 31 268 (nmin (203 + 1) 65) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 1120 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 203 65 65 31 = (192080, 22512560, 8074416) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 149 65 65 31 80 124 0 = 845818 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 149 65 65 31 80 44 845818 = 6578479 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 149 65 65 31 44 0 6578479 = 8293339 := by decide +kernel
private theorem hTR_o3 : triRankFastB 149 203 65 65 31 = 8293339 := by
  apply triRankFastB_of_chunk
  rw [show 203 + 1 = 80 + 124 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 124 = 80 + 44 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 203 65 65 31 268 3 33 cML_o3 rIL_o3 1120 40 293 0 0 = (1085651, 7609537) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 203 65 65 31 268 3 33 cML_o3 rIL_o3 1120 40 253 1085651 7609537 = (6827495, 77046875) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 203 65 65 31 268 3 33 cML_o3 rIL_o3 1120 40 213 6827495 77046875 = (12966502, 283926545) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 203 65 65 31 268 3 33 cML_o3 rIL_o3 1120 40 173 12966502 283926545 = (17384541, 598953551) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 203 65 65 31 268 3 33 cML_o3 rIL_o3 1120 40 133 17384541 598953551 = (20010581, 888415671) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 203 65 65 31 268 3 33 cML_o3 rIL_o3 1120 40 93 20010581 888415671 = (20930806, 1023411798) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 203 65 65 31 268 3 33 cML_o3 rIL_o3 1120 40 53 20930806 1023411798 = (20975371, 1031390688) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 203 65 65 31 268 3 33 cML_o3 rIL_o3 1120 40 13 20975371 1031390688 = (20975371, 1031390688) := by decide +kernel
private theorem hPK_o3_8 : pluckerChunk 203 65 65 31 268 3 33 cML_o3 rIL_o3 1120 13 0 20975371 1031390688 = (20975371, 1031390688) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 203 65 65 31 268 3 = (20975371, 1031390688) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 65 + 268 = 40 + 293 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 293 = 40 + 253 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 253 = 40 + 213 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 213 = 40 + 173 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 173 = 40 + 133 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 133 = 40 + 93 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 93 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_7]
  exact hPK_o3_8
private theorem row_o3_ok : rowCheck win17.lo win17.hi 1 (win17.ones 3) = true := by
  change rowCheck 3281 3340 1 ⟨149, 203, 65, 65, 31, 3, 114854⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win17.o4: S=162, D=220, w=71, t=71, u=34, g=4, A=84411
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 735, 769, 802, 834, 865, 895, 924, 952, 979, 1005, 1030, 1054, 1077, 1099, 1120, 1140, 1159, 1177, 1194, 1210, 1225, 1239, 1252, 1264, 1275, 1285, 1294, 1302, 1309, 1315, 1320, 1324, 1327, 1329]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266, 1302]
private theorem hMF_o4 : cFastB 71 71 34 291 71 71 = 1330 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1330 = 36 := by decide +kernel
private theorem hML_o4 : buildCMid 71 71 34 291 (nmin (220 + 1) 71) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1330 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 220 71 71 34 = (246715, 31370045, 11332475) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 162 71 71 34 80 141 0 = 947524 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 162 71 71 34 80 61 947524 = 7566065 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 162 71 71 34 61 0 7566065 = 11610375 := by decide +kernel
private theorem hTR_o4 : triRankFastB 162 220 71 71 34 = 11610375 := by
  apply triRankFastB_of_chunk
  rw [show 220 + 1 = 80 + 141 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 141 = 80 + 61 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 220 71 71 34 291 4 36 cML_o4 rIL_o4 1330 40 322 0 0 = (1180851, 9454212) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 220 71 71 34 291 4 36 cML_o4 rIL_o4 1330 40 282 1180851 9454212 = (7895136, 92825681) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 220 71 71 34 291 4 36 cML_o4 rIL_o4 1330 40 242 7895136 92825681 = (16099288, 345402109) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 220 71 71 34 291 4 36 cML_o4 rIL_o4 1330 40 202 16099288 345402109 = (22329349, 763205263) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 220 71 71 34 291 4 36 cML_o4 rIL_o4 1330 40 162 22329349 763205263 = (26432029, 1199533763) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 220 71 71 34 291 4 36 cML_o4 rIL_o4 1330 40 122 26432029 1199533763 = (28421460, 1486670482) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 220 71 71 34 291 4 36 cML_o4 rIL_o4 1330 40 82 28421460 1486670482 = (28780110, 1550691897) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 220 71 71 34 291 4 36 cML_o4 rIL_o4 1330 40 42 28780110 1550691897 = (28780110, 1550691897) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 220 71 71 34 291 4 36 cML_o4 rIL_o4 1330 40 2 28780110 1550691897 = (28780110, 1550691897) := by decide +kernel
private theorem hPK_o4_9 : pluckerChunk 220 71 71 34 291 4 36 cML_o4 rIL_o4 1330 2 0 28780110 1550691897 = (28780110, 1550691897) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 220 71 71 34 291 4 = (28780110, 1550691897) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 71 + 291 = 40 + 322 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 322 = 40 + 282 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 282 = 40 + 242 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 242 = 40 + 202 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 202 = 40 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 162 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_8]
  exact hPK_o4_9
private theorem row_o4_ok : rowCheck win17.lo win17.hi 1 (win17.ones 4) = true := by
  change rowCheck 3281 3340 1 ⟨162, 220, 71, 71, 34, 4, 84411⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win17.o5: S=175, D=238, w=76, t=76, u=37, g=5, A=153919
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 779, 817, 854, 890, 925, 959, 992, 1024, 1055, 1085, 1114, 1142, 1169, 1195, 1220, 1244, 1267, 1289, 1310, 1330, 1349, 1367, 1384, 1400, 1415, 1429, 1442, 1454, 1465, 1475, 1484, 1492, 1499, 1505, 1510, 1514, 1517, 1519]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437, 1476, 1515]
private theorem hMF_o5 : cFastB 76 76 37 314 76 76 = 1520 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1520 = 38 := by decide +kernel
private theorem hML_o5 : buildCMid 76 76 37 314 (nmin (238 + 1) 76) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1520 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 238 76 76 37 = (305520, 41969100, 15039621) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 175 76 76 37 80 159 0 = 973974 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 175 76 76 37 80 79 973974 = 8039084 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 175 76 76 37 79 0 8039084 = 15523184 := by decide +kernel
private theorem hTR_o5 : triRankFastB 175 238 76 76 37 = 15523184 := by
  apply triRankFastB_of_chunk
  rw [show 238 + 1 = 80 + 159 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 159 = 80 + 79 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 238 76 76 37 314 5 38 cML_o5 rIL_o5 1520 40 350 0 0 = (1282001, 11542676) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 238 76 76 37 314 5 38 cML_o5 rIL_o5 1520 40 310 1282001 11542676 = (8847290, 110494603) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 238 76 76 37 314 5 38 cML_o5 rIL_o5 1520 40 270 8847290 110494603 = (19292451, 412354312) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 238 76 76 37 314 5 38 cML_o5 rIL_o5 1520 40 230 19292451 412354312 = (27559954, 940607825) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 238 76 76 37 314 5 38 cML_o5 rIL_o5 1520 40 190 27559954 940607825 = (33399354, 1543981425) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 238 76 76 37 314 5 38 cML_o5 rIL_o5 1520 40 150 33399354 1543981425 = (36806904, 2028419774) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 238 76 76 37 314 5 38 cML_o5 rIL_o5 1520 40 110 36806904 2028419774 = (37963724, 2235266477) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 238 76 76 37 314 5 38 cML_o5 rIL_o5 1520 40 70 37963724 2235266477 = (38021639, 2247556638) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 238 76 76 37 314 5 38 cML_o5 rIL_o5 1520 40 30 38021639 2247556638 = (38021639, 2247556638) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 238 76 76 37 314 5 38 cML_o5 rIL_o5 1520 30 0 38021639 2247556638 = (38021639, 2247556638) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 238 76 76 37 314 5 = (38021639, 2247556638) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 76 + 314 = 40 + 350 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 350 = 40 + 310 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 310 = 40 + 270 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 270 = 40 + 230 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 230 = 40 + 190 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 190 = 40 + 150 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 150 = 40 + 110 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 110 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  exact hPK_o5_9
private theorem row_o5_ok : rowCheck win17.lo win17.hi 1 (win17.ones 5) = true := by
  change rowCheck 3281 3340 1 ⟨175, 238, 76, 76, 37, 5, 153919⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win17.o6: S=189, D=257, w=81, t=81, u=39, g=6, A=399627
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 860, 900, 940, 979, 1017, 1054, 1090, 1125, 1159, 1192, 1224, 1255, 1285, 1314, 1342, 1369, 1395, 1420, 1444, 1467, 1489, 1510, 1530, 1549, 1567, 1584, 1600, 1615, 1629, 1642, 1654, 1665, 1675, 1684, 1692, 1699, 1705, 1710, 1714, 1717, 1719]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659, 1701]
private theorem hMF_o6 : cFastB 81 81 39 338 81 81 = 1720 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1720 = 41 := by decide +kernel
private theorem hML_o6 : buildCMid 81 81 39 338 (nmin (257 + 1) 81) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1720 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 257 81 81 39 = (374100, 55400340, 19633380) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 189 81 81 39 80 178 0 = 995365 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 189 81 81 39 80 98 995365 = 8432645 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 189 81 81 39 80 18 8432645 = 20371480 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 189 81 81 39 18 0 20371480 = 20572405 := by decide +kernel
private theorem hTR_o6 : triRankFastB 189 257 81 81 39 = 20572405 := by
  apply triRankFastB_of_chunk
  rw [show 257 + 1 = 80 + 178 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 178 = 80 + 98 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 98 = 80 + 18 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  exact hTR_o6_3
private theorem hPK_o6_0 : pluckerChunk 257 81 81 39 338 6 41 cML_o6 rIL_o6 1720 40 379 0 0 = (1389101, 13892779) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 257 81 81 39 338 6 41 cML_o6 rIL_o6 1720 40 339 1389101 13892779 = (9702691, 130208219) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 257 81 81 39 338 6 41 cML_o6 rIL_o6 1720 40 299 9702691 130208219 = (22775616, 486438387) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 257 81 81 39 338 6 41 cML_o6 rIL_o6 1720 40 259 22775616 486438387 = (33493110, 1137900045) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 257 81 81 39 338 6 41 cML_o6 rIL_o6 1720 40 219 33493110 1137900045 = (41472070, 1937284045) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 257 81 81 39 338 6 41 cML_o6 rIL_o6 1720 40 179 41472070 1937284045 = (46699030, 2666344845) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 257 81 81 39 338 6 41 cML_o6 rIL_o6 1720 40 139 46699030 2666344845 = (49207569, 3111592232) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 257 81 81 39 338 6 41 cML_o6 rIL_o6 1720 40 99 49207569 3111592232 = (49678269, 3211598409) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 257 81 81 39 338 6 41 cML_o6 rIL_o6 1720 40 59 49678269 3211598409 = (49678368, 3211623437) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 257 81 81 39 338 6 41 cML_o6 rIL_o6 1720 40 19 49678368 3211623437 = (49678368, 3211623437) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 257 81 81 39 338 6 41 cML_o6 rIL_o6 1720 19 0 49678368 3211623437 = (49678368, 3211623437) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 257 81 81 39 338 6 = (49678368, 3211623437) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 81 + 338 = 40 + 379 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 379 = 40 + 339 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 339 = 40 + 299 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 299 = 40 + 259 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 259 = 40 + 219 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 219 = 40 + 179 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 179 = 40 + 139 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 139 = 40 + 99 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 99 = 40 + 59 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 59 = 40 + 19 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  exact hPK_o6_10
private theorem row_o6_ok : rowCheck win17.lo win17.hi 1 (win17.ones 6) = true := by
  change rowCheck 3281 3340 1 ⟨189, 257, 81, 81, 39, 6, 399627⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win17.o7: S=199, D=271, w=87, t=87, u=42, g=7, A=213737
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 989, 1032, 1075, 1117, 1158, 1198, 1237, 1275, 1312, 1348, 1383, 1417, 1450, 1482, 1513, 1543, 1572, 1600, 1627, 1653, 1678, 1702, 1725, 1747, 1768, 1788, 1807, 1825, 1842, 1858, 1873, 1887, 1900, 1912, 1923, 1933, 1942, 1950, 1957, 1963, 1968, 1972, 1975, 1977]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852, 1896, 1941]
private theorem hMF_o7 : cFastB 87 87 42 358 87 87 = 1978 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1978 = 44 := by decide +kernel
private theorem hML_o7 : buildCMid 87 87 42 358 (nmin (271 + 1) 87) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1978 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 271 87 87 42 = (451973, 70746137, 25472770) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 199 87 87 42 80 192 0 = 1099795 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 199 87 87 42 80 112 1099795 = 9201726 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 199 87 87 42 80 32 9201726 = 24972928 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 199 87 87 42 32 0 24972928 = 26024616 := by decide +kernel
private theorem hTR_o7 : triRankFastB 199 271 87 87 42 = 26024616 := by
  apply triRankFastB_of_chunk
  rw [show 271 + 1 = 80 + 192 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 192 = 80 + 112 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 112 = 80 + 32 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 271 87 87 42 358 7 44 cML_o7 rIL_o7 1978 40 405 0 0 = (1466451, 16130637) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 271 87 87 42 358 7 44 cML_o7 rIL_o7 1978 40 365 1466451 16130637 = (10288991, 148294467) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 271 87 87 42 358 7 44 cML_o7 rIL_o7 1978 40 325 10288991 148294467 = (26129649, 553146038) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 271 87 87 42 358 7 44 cML_o7 rIL_o7 1978 40 285 26129649 553146038 = (39663604, 1320115445) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 271 87 87 42 358 7 44 cML_o7 rIL_o7 1978 40 245 39663604 1320115445 = (50075124, 2316779625) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 271 87 87 42 358 7 44 cML_o7 rIL_o7 1978 40 205 50075124 2316779625 = (57321844, 3296616605) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 271 87 87 42 358 7 44 cML_o7 rIL_o7 1978 40 165 57321844 3296616605 = (61407650, 4007204924) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 271 87 87 42 358 7 44 cML_o7 rIL_o7 1978 40 125 61407650 4007204924 = (62705240, 4280652836) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 271 87 87 42 358 7 44 cML_o7 rIL_o7 1978 40 85 62705240 4280652836 = (62760885, 4294305795) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 271 87 87 42 358 7 44 cML_o7 rIL_o7 1978 40 45 62760885 4294305795 = (62760885, 4294305795) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 271 87 87 42 358 7 44 cML_o7 rIL_o7 1978 40 5 62760885 4294305795 = (62760885, 4294305795) := by decide +kernel
private theorem hPK_o7_11 : pluckerChunk 271 87 87 42 358 7 44 cML_o7 rIL_o7 1978 5 0 62760885 4294305795 = (62760885, 4294305795) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 271 87 87 42 358 7 = (62760885, 4294305795) := by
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
private theorem row_o7_ok : rowCheck win17.lo win17.hi 1 (win17.ones 7) = true := by
  change rowCheck 3281 3340 1 ⟨199, 271, 87, 87, 42, 7, 213737⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win17.o8: S=212, D=288, w=92, t=92, u=44, g=8, A=218686
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1080, 1125, 1170, 1215, 1259, 1302, 1344, 1385, 1425, 1464, 1502, 1539, 1575, 1610, 1644, 1677, 1709, 1740, 1770, 1799, 1827, 1854, 1880, 1905, 1929, 1952, 1974, 1995, 2015, 2034, 2052, 2069, 2085, 2100, 2114, 2127, 2139, 2150, 2160, 2169, 2177, 2184, 2190, 2195, 2199, 2202, 2204]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101, 2148, 2196]
private theorem hMF_o8 : cFastB 92 92 44 380 92 92 = 2205 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 2205 = 46 := by decide +kernel
private theorem hML_o8 : buildCMid 92 92 44 380 (nmin (288 + 1) 92) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 2205 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 288 92 92 44 = (535815, 89074650, 31933770) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 212 92 92 44 80 209 0 = 1160462 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 212 92 92 44 80 129 1160462 = 9713286 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 212 92 92 44 80 49 9713286 = 29334870 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 212 92 92 44 49 0 29334870 = 32996775 := by decide +kernel
private theorem hTR_o8 : triRankFastB 212 288 92 92 44 = 32996775 := by
  apply triRankFastB_of_chunk
  rw [show 288 + 1 = 80 + 209 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 209 = 80 + 129 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 129 = 80 + 49 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 288 92 92 44 380 8 46 cML_o8 rIL_o8 2205 40 432 0 0 = (1561651, 18736912) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 288 92 92 44 380 8 46 cML_o8 rIL_o8 2205 40 392 1561651 18736912 = (11010591, 169623282) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 288 92 92 44 380 8 46 cML_o8 rIL_o8 2205 40 352 11010591 169623282 = (29579904, 631053280) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 288 92 92 44 380 8 46 cML_o8 rIL_o8 2205 40 312 29579904 631053280 = (46213486, 1525958460) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 288 92 92 44 380 8 46 cML_o8 rIL_o8 2205 40 272 46213486 1525958460 = (59406181, 2744904882) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 288 92 92 44 380 8 46 cML_o8 rIL_o8 2205 40 232 59406181 2744904882 = (69070881, 4020842682) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 288 92 92 44 380 8 46 cML_o8 rIL_o8 2205 40 192 69070881 4020842682 = (75207581, 5071532482) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 288 92 92 44 380 8 46 cML_o8 rIL_o8 2205 40 152 75207581 5071532482 = (77935361, 5641900545) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 288 92 92 44 380 8 46 cML_o8 rIL_o8 2205 40 112 77935361 5641900545 = (78368551, 5747765724) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 288 92 92 44 380 8 46 cML_o8 rIL_o8 2205 40 72 78368551 5747765724 = (78368551, 5747765724) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 288 92 92 44 380 8 46 cML_o8 rIL_o8 2205 40 32 78368551 5747765724 = (78368551, 5747765724) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 288 92 92 44 380 8 46 cML_o8 rIL_o8 2205 32 0 78368551 5747765724 = (78368551, 5747765724) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 288 92 92 44 380 8 = (78368551, 5747765724) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 92 + 380 = 40 + 432 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 432 = 40 + 392 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 392 = 40 + 352 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 352 = 40 + 312 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 312 = 40 + 272 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 272 = 40 + 232 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 232 = 40 + 192 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 192 = 40 + 152 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 152 = 40 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 112 = 40 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 72 = 40 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  exact hPK_o8_11
private theorem row_o8_ok : rowCheck win17.lo win17.hi 1 (win17.ones 8) = true := by
  change rowCheck 3281 3340 1 ⟨212, 288, 92, 92, 44, 8, 218686⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win17.o9: S=164, D=223, w=72, t=72, u=34, g=1, A=794
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 735, 770, 804, 837, 869, 900, 930, 959, 987, 1014, 1040, 1065, 1089, 1112, 1134, 1155, 1175, 1194, 1212, 1229, 1245, 1260, 1274, 1287, 1299, 1310, 1320, 1329, 1337, 1344, 1350, 1355, 1359, 1362, 1364]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222, 1257, 1293, 1329]
private theorem hMF_o9 : cFastB 72 72 34 295 72 72 = 1365 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1365 = 36 := by decide +kernel
private theorem hML_o9 : buildCMid 72 72 34 295 (nmin (223 + 1) 72) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1365 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 223 72 72 34 = (256620, 33076225, 11946410) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 164 72 72 34 80 144 0 = 951538 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 164 72 72 34 80 64 951538 = 7658635 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 164 72 72 34 64 0 7658635 = 12202680 := by decide +kernel
private theorem hTR_o9 : triRankFastB 164 223 72 72 34 = 12202680 := by
  apply triRankFastB_of_chunk
  rw [show 223 + 1 = 80 + 144 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 144 = 80 + 64 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 223 72 72 34 295 1 36 cML_o9 rIL_o9 1365 40 327 0 0 = (1216551, 6089193) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 223 72 72 34 295 1 36 cML_o9 rIL_o9 1365 40 287 1216551 6089193 = (8208901, 70773570) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 223 72 72 34 295 1 36 cML_o9 rIL_o9 1365 40 247 8208901 70773570 = (17111754, 290205631) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 223 72 72 34 295 1 36 cML_o9 rIL_o9 1365 40 207 17111754 290205631 = (24118543, 699338363) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 223 72 72 34 295 1 36 cML_o9 rIL_o9 1365 40 167 24118543 699338363 = (28946443, 1170870263) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 223 72 72 34 295 1 36 cML_o9 rIL_o9 1365 40 127 28946443 1170870263 = (31593844, 1531239799) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 223 72 72 34 295 1 36 cML_o9 rIL_o9 1365 40 87 31593844 1531239799 = (32333254, 1658249045) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 223 72 72 34 295 1 36 cML_o9 rIL_o9 1365 40 47 32333254 1658249045 = (32346063, 1660884087) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 223 72 72 34 295 1 36 cML_o9 rIL_o9 1365 40 7 32346063 1660884087 = (32346063, 1660884087) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 223 72 72 34 295 1 36 cML_o9 rIL_o9 1365 7 0 32346063 1660884087 = (32346063, 1660884087) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 223 72 72 34 295 1 = (32346063, 1660884087) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 72 + 295 = 40 + 327 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 327 = 40 + 287 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 287 = 40 + 247 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 247 = 40 + 207 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 207 = 40 + 167 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 167 = 40 + 127 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 127 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_8]
  exact hPK_o9_9
private theorem row_o9_ok : rowCheck win17.lo win17.hi 1 (win17.ones 9) = true := by
  change rowCheck 3281 3340 1 ⟨164, 223, 72, 72, 34, 1, 794⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win17.h0: S=32, D=44, w=13, t=13, u=6, g=1, A=85
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 41, 46, 50, 53, 55]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53]
private theorem hMF_h0 : cFastB 13 13 6 57 13 13 = 56 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 56 = 7 := by decide +kernel
private theorem hML_h0 : buildCMid 13 13 6 57 (nmin (44 + 1) 13) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 56 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 44 13 13 6 = (2156, 54180, 17808) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 32 13 13 6 45 0 0 = 20468 := by decide +kernel
private theorem hTR_h0 : triRankFastB 32 44 13 13 6 = 20468 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 44 13 13 6 57 1 7 cML_h0 rIL_h0 56 40 30 0 0 = (45746, 468965) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 44 13 13 6 57 1 7 cML_h0 rIL_h0 56 30 0 45746 468965 = (49232, 579997) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 44 13 13 6 57 1 = (49232, 579997) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 13 + 57 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  exact hPK_h0_1
private theorem row_h0_ok : rowCheck win17.lo win17.hi 2 (win17.h0) = true := by
  change rowCheck 3281 3340 2 ⟨32, 44, 13, 13, 6, 1, 85⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win17.h1: S=124, D=169, w=55, t=55, u=26, g=16, A=169
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 485, 510, 534, 557, 579, 600, 620, 639, 657, 674, 690, 705, 719, 732, 744, 755, 765, 774, 782, 789, 795, 800, 804, 807, 809]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553, 584, 616, 648, 681, 714, 748, 782]
private theorem hMF_h1 : cFastB 55 55 26 224 55 55 = 810 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 810 = 28 := by decide +kernel
private theorem hML_h1 : buildCMid 55 55 26 224 (nmin (169 + 1) 55) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 16 810 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 169 55 55 26 = (115425, 11285595, 4098060) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 124 55 55 26 80 90 0 = 751904 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 124 55 55 26 80 10 751904 = 4113128 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 124 55 55 26 10 0 4113128 = 4138923 := by decide +kernel
private theorem hTR_h1 : triRankFastB 124 169 55 55 26 = 4138923 := by
  apply triRankFastB_of_chunk
  rw [show 169 + 1 = 80 + 90 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  rw [show 90 = 80 + 10 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_1]
  exact hTR_h1_2
private theorem hPK_h1_0 : pluckerChunk 169 55 55 26 224 16 28 cML_h1 rIL_h1 810 40 239 0 0 = (806001, 16137567) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 169 55 55 26 224 16 28 cML_h1 rIL_h1 810 40 199 806001 16137567 = (4126343, 115690057) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 169 55 55 26 224 16 28 cML_h1 rIL_h1 810 40 159 4126343 115690057 = (6592983, 275995397) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 169 55 55 26 224 16 28 cML_h1 rIL_h1 810 40 119 6592983 275995397 = (7763773, 397128613) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 169 55 55 26 224 16 28 cML_h1 rIL_h1 810 40 79 7763773 397128613 = (7900923, 415876475) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 169 55 55 26 224 16 28 cML_h1 rIL_h1 810 40 39 7900923 415876475 = (7900923, 415876475) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 169 55 55 26 224 16 28 cML_h1 rIL_h1 810 39 0 7900923 415876475 = (7900923, 415876475) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 169 55 55 26 224 16 = (7900923, 415876475) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 55 + 224 = 40 + 239 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 239 = 40 + 199 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 199 = 40 + 159 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 159 = 40 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 119 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  exact hPK_h1_6
private theorem row_h1_ok : rowCheck win17.lo win17.hi 2 (win17.h1) = true := by
  change rowCheck 3281 3340 2 ⟨124, 169, 55, 55, 26, 16, 169⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win17_ok : windowCheck win17 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
