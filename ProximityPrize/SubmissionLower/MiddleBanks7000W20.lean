import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win20.o0: S=108, D=147, w=47, t=47, u=21, g=0, A=40866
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
private theorem row_o0_ok : rowCheck win20.lo win20.hi 1 (win20.ones 0) = true := by
  change rowCheck 3461 3539 1 ⟨108, 147, 47, 47, 21, 0, 40866⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win20.o1: S=124, D=169, w=53, t=53, u=25, g=1, A=83121
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 454, 478, 501, 523, 544, 564, 583, 601, 618, 634, 649, 663, 676, 688, 699, 709, 718, 726, 733, 739, 744, 748, 751, 753]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753]
private theorem hMF_o1 : cFastB 53 53 25 222 53 53 = 754 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 754 = 27 := by decide +kernel
private theorem hML_o1 : buildCMid 53 53 25 222 (nmin (169 + 1) 53) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 754 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 169 53 53 25 = (108199, 10528856, 3704831) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 124 53 53 25 80 90 0 = 683295 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 124 53 53 25 80 10 683295 = 3879495 := by decide +kernel
private theorem hTR_o1_2 : triRankChunk 124 53 53 25 10 0 3879495 = 3905290 := by decide +kernel
private theorem hTR_o1 : triRankFastB 124 169 53 53 25 = 3905290 := by
  apply triRankFastB_of_chunk
  rw [show 169 + 1 = 80 + 90 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  rw [show 90 = 80 + 10 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_1]
  exact hTR_o1_2
private theorem hPK_o1_0 : pluckerChunk 169 53 53 25 222 1 27 cML_o1 rIL_o1 754 40 235 0 0 = (895251, 4491387) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 169 53 53 25 222 1 27 cML_o1 rIL_o1 754 40 195 895251 4491387 = (4576822, 49677461) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 169 53 53 25 222 1 27 cML_o1 rIL_o1 754 40 155 4576822 49677461 = (7640724, 173796243) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 169 53 53 25 222 1 27 cML_o1 rIL_o1 754 40 115 7640724 173796243 = (9505444, 321501463) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 169 53 53 25 222 1 27 cML_o1 rIL_o1 754 40 75 9505444 321501463 = (10193340, 401102083) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 169 53 53 25 222 1 27 cML_o1 rIL_o1 754 40 35 10193340 401102083 = (10226775, 406013822) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 169 53 53 25 222 1 27 cML_o1 rIL_o1 754 35 0 10226775 406013822 = (10226775, 406013822) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 169 53 53 25 222 1 = (10226775, 406013822) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 53 + 222 = 40 + 235 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 235 = 40 + 195 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 195 = 40 + 155 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 155 = 40 + 115 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 115 = 40 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 75 = 40 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win20.lo win20.hi 1 (win20.ones 1) = true := by
  change rowCheck 3461 3539 1 ⟨124, 169, 53, 53, 25, 1, 83121⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win20.o2: S=138, D=187, w=60, t=60, u=28, g=2, A=210537
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 579, 606, 632, 657, 681, 704, 726, 747, 767, 786, 804, 821, 837, 852, 866, 879, 891, 902, 912, 921, 929, 936, 942, 947, 951, 954, 956]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891, 921, 952]
private theorem hMF_o2 : cFastB 60 60 28 247 60 60 = 957 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 957 = 30 := by decide +kernel
private theorem hML_o2 : buildCMid 60 60 28 247 (nmin (187 + 1) 60) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 957 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 187 60 60 28 = (151206, 16328972, 5857826) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 138 60 60 28 80 108 0 = 813721 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 138 60 60 28 80 28 813721 = 5614017 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 138 60 60 28 28 0 5614017 = 6092082 := by decide +kernel
private theorem hTR_o2 : triRankFastB 138 187 60 60 28 = 6092082 := by
  apply triRankFastB_of_chunk
  rw [show 187 + 1 = 80 + 108 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 108 = 80 + 28 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 187 60 60 28 247 2 30 cML_o2 rIL_o2 957 40 267 0 0 = (996401, 5990801) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 187 60 60 28 247 2 30 cML_o2 rIL_o2 957 40 227 996401 5990801 = (5819265, 63137275) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 187 60 60 28 247 2 30 cML_o2 rIL_o2 957 40 187 5819265 63137275 = (10448318, 230012349) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 187 60 60 28 247 2 30 cML_o2 rIL_o2 957 40 147 10448318 230012349 = (13579578, 462695889) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 187 60 60 28 247 2 30 cML_o2 rIL_o2 957 40 107 13579578 462695889 = (15181801, 642996335) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 187 60 60 28 247 2 30 cML_o2 rIL_o2 957 40 67 15181801 642996335 = (15504161, 690209020) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 187 60 60 28 247 2 30 cML_o2 rIL_o2 957 40 27 15504161 690209020 = (15504207, 690217477) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 187 60 60 28 247 2 30 cML_o2 rIL_o2 957 27 0 15504207 690217477 = (15504207, 690217477) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 187 60 60 28 247 2 = (15504207, 690217477) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 60 + 247 = 40 + 267 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 267 = 40 + 227 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 227 = 40 + 187 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 187 = 40 + 147 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 147 = 40 + 107 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 107 = 40 + 67 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 67 = 40 + 27 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  exact hPK_o2_7
private theorem row_o2_ok : rowCheck win20.lo win20.hi 1 (win20.ones 2) = true := by
  change rowCheck 3461 3539 1 ⟨138, 187, 60, 60, 28, 2, 210537⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win20.o3: S=152, D=207, w=66, t=66, u=31, g=3, A=83312
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 624, 656, 687, 717, 746, 774, 801, 827, 852, 876, 899, 921, 942, 962, 981, 999, 1016, 1032, 1047, 1061, 1074, 1086, 1097, 1107, 1116, 1124, 1131, 1137, 1142, 1146, 1149, 1151]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138]
private theorem hMF_o3 : cFastB 66 66 31 273 66 66 = 1152 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 1152 = 33 := by decide +kernel
private theorem hML_o3 : buildCMid 66 66 31 273 (nmin (207 + 1) 66) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 1152 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 207 66 66 31 = (201600, 24080736, 8600272) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 152 66 66 31 80 128 0 = 850066 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 152 66 66 31 80 48 850066 = 6730056 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 152 66 66 31 48 0 6730056 = 8890395 := by decide +kernel
private theorem hTR_o3 : triRankFastB 152 207 66 66 31 = 8890395 := by
  apply triRankFastB_of_chunk
  rw [show 207 + 1 = 80 + 128 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 128 = 80 + 48 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 207 66 66 31 273 3 33 cML_o3 rIL_o3 1152 40 299 0 0 = (1109451, 7775493) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 207 66 66 31 273 3 33 cML_o3 rIL_o3 1152 40 259 1109451 7775493 = (7063239, 78953069) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 207 66 66 31 273 3 33 cML_o3 rIL_o3 1152 40 219 7063239 78953069 = (13578949, 293280431) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 207 66 66 31 273 3 33 cML_o3 rIL_o3 1152 40 179 13578949 293280431 = (18336094, 627472993) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 207 66 66 31 273 3 33 cML_o3 rIL_o3 1152 40 139 18336094 627472993 = (21250054, 945948993) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 207 66 66 31 273 3 33 cML_o3 rIL_o3 1152 40 99 21250054 945948993 = (22379414, 1111080384) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 207 66 66 31 273 3 33 cML_o3 rIL_o3 1152 40 59 22379414 1111080384 = (22464278, 1126237871) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 207 66 66 31 273 3 33 cML_o3 rIL_o3 1152 40 19 22464278 1126237871 = (22464278, 1126237871) := by decide +kernel
private theorem hPK_o3_8 : pluckerChunk 207 66 66 31 273 3 33 cML_o3 rIL_o3 1152 19 0 22464278 1126237871 = (22464278, 1126237871) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 207 66 66 31 273 3 = (22464278, 1126237871) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 66 + 273 = 40 + 299 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 299 = 40 + 259 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 259 = 40 + 219 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 219 = 40 + 179 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 179 = 40 + 139 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 139 = 40 + 99 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 99 = 40 + 59 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  rw [show 59 = 40 + 19 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_7]
  exact hPK_o3_8
private theorem row_o3_ok : rowCheck win20.lo win20.hi 1 (win20.ones 3) = true := by
  change rowCheck 3461 3539 1 ⟨152, 207, 66, 66, 31, 3, 83312⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win20.o4: S=166, D=226, w=72, t=72, u=33, g=4, A=159675
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 663, 697, 731, 765, 799, 832, 864, 895, 925, 954, 982, 1009, 1035, 1060, 1084, 1107, 1129, 1150, 1170, 1189, 1207, 1224, 1240, 1255, 1269, 1282, 1294, 1305, 1315, 1324, 1332, 1339, 1345, 1350, 1354, 1357, 1359]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266, 1302, 1339]
private theorem hMF_o4 : cFastB 72 72 33 298 72 72 = 1360 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1360 = 36 := by decide +kernel
private theorem hML_o4 : buildCMid 72 72 33 298 (nmin (226 + 1) 72) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1360 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 226 72 72 33 = (259760, 33872500, 12075185) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 166 72 72 33 80 147 0 = 912296 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 166 72 72 33 80 67 912296 = 7502900 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 166 72 72 33 67 0 7502900 = 12510790 := by decide +kernel
private theorem hTR_o4 : triRankFastB 166 226 72 72 33 = 12510790 := by
  apply triRankFastB_of_chunk
  rw [show 226 + 1 = 80 + 147 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 147 = 80 + 67 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 226 72 72 33 298 4 36 cML_o4 rIL_o4 1360 40 330 0 0 = (1216551, 9738846) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 226 72 72 33 298 4 36 cML_o4 rIL_o4 1360 40 290 1216551 9738846 = (8196026, 95908258) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 226 72 72 33 298 4 36 cML_o4 rIL_o4 1360 40 250 8196026 95908258 = (16921467, 359152973) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 226 72 72 33 298 4 36 cML_o4 rIL_o4 1360 40 210 16921467 359152973 = (23646904, 803811341) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 226 72 72 33 298 4 36 cML_o4 rIL_o4 1360 40 170 23646904 803811341 = (28197424, 1283814581) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 226 72 72 33 298 4 36 cML_o4 rIL_o4 1360 40 130 28197424 1283814581 = (30577140, 1626068150) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 226 72 72 33 298 4 36 cML_o4 rIL_o4 1360 40 90 30577140 1626068150 = (31136690, 1726240332) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 226 72 72 33 298 4 36 cML_o4 rIL_o4 1360 40 50 31136690 1726240332 = (31139304, 1726801787) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 226 72 72 33 298 4 36 cML_o4 rIL_o4 1360 40 10 31139304 1726801787 = (31139304, 1726801787) := by decide +kernel
private theorem hPK_o4_9 : pluckerChunk 226 72 72 33 298 4 36 cML_o4 rIL_o4 1360 10 0 31139304 1726801787 = (31139304, 1726801787) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 226 72 72 33 298 4 = (31139304, 1726801787) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 72 + 298 = 40 + 330 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 330 = 40 + 290 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 290 = 40 + 250 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 250 = 40 + 210 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 210 = 40 + 170 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 170 = 40 + 130 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 130 = 40 + 90 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 90 = 40 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  rw [show 50 = 40 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_8]
  exact hPK_o4_9
private theorem row_o4_ok : rowCheck win20.lo win20.hi 1 (win20.ones 4) = true := by
  change rowCheck 3461 3539 1 ⟨166, 226, 72, 72, 33, 4, 159675⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win20.o5: S=179, D=244, w=78, t=78, u=36, g=5, A=316078
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 740, 777, 814, 851, 888, 925, 961, 996, 1030, 1063, 1095, 1126, 1156, 1185, 1213, 1240, 1266, 1291, 1315, 1338, 1360, 1381, 1401, 1420, 1438, 1455, 1471, 1486, 1500, 1513, 1525, 1536, 1546, 1555, 1563, 1570, 1576, 1581, 1585, 1588, 1590]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437, 1476, 1515, 1555]
private theorem hMF_o5 : cFastB 78 78 36 322 78 78 = 1591 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1591 = 39 := by decide +kernel
private theorem hML_o5 : buildCMid 78 78 36 322 (nmin (244 + 1) 78) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1591 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 244 78 78 36 = (327746, 46162865, 16517318) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 179 78 78 36 80 165 0 = 977737 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 179 78 78 36 80 85 977737 = 8162678 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 179 78 78 36 80 5 8162678 = 16969067 := by decide +kernel
private theorem hTR_o5_3 : triRankChunk 179 78 78 36 5 0 16969067 = 16975227 := by decide +kernel
private theorem hTR_o5 : triRankFastB 179 244 78 78 36 = 16975227 := by
  apply triRankFastB_of_chunk
  rw [show 244 + 1 = 80 + 165 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 165 = 80 + 85 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  rw [show 85 = 80 + 5 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_2]
  exact hTR_o5_3
private theorem hPK_o5_0 : pluckerChunk 244 78 78 36 322 5 39 cML_o5 rIL_o5 1591 40 360 0 0 = (1317701, 11863010) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 244 78 78 36 322 5 39 cML_o5 rIL_o5 1591 40 320 1317701 11863010 = (9147673, 113841819) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 244 78 78 36 322 5 39 cML_o5 rIL_o5 1591 40 280 9147673 113841819 = (20480778, 427778351) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 244 78 78 36 322 5 39 cML_o5 rIL_o5 1591 40 240 20480778 427778351 = (29586478, 991092744) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 244 78 78 36 322 5 39 cML_o5 rIL_o5 1591 40 200 29586478 991092744 = (36154218, 1656262124) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 244 78 78 36 322 5 39 cML_o5 rIL_o5 1591 40 160 36154218 1656262124 = (40176358, 2220633104) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 244 78 78 36 322 5 39 cML_o5 rIL_o5 1591 40 120 40176358 2220633104 = (41763463, 2502403184) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 244 78 78 36 322 5 39 cML_o5 rIL_o5 1591 40 80 41763463 2502403184 = (41911499, 2533647579) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 244 78 78 36 322 5 39 cML_o5 rIL_o5 1591 40 40 41911499 2533647579 = (41911499, 2533647579) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 244 78 78 36 322 5 39 cML_o5 rIL_o5 1591 40 0 41911499 2533647579 = (41911499, 2533647579) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 244 78 78 36 322 5 = (41911499, 2533647579) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 78 + 322 = 40 + 360 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 360 = 40 + 320 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 320 = 40 + 280 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 280 = 40 + 240 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 240 = 40 + 200 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 200 = 40 + 160 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 160 = 40 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 120 = 40 + 80 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 80 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  exact hPK_o5_9
private theorem row_o5_ok : rowCheck win20.lo win20.hi 1 (win20.ones 5) = true := by
  change rowCheck 3461 3539 1 ⟨179, 244, 78, 78, 36, 5, 316078⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win20.o6: S=192, D=261, w=84, t=84, u=39, g=6, A=219318
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 860, 900, 940, 980, 1020, 1060, 1099, 1137, 1174, 1210, 1245, 1279, 1312, 1344, 1375, 1405, 1434, 1462, 1489, 1515, 1540, 1564, 1587, 1609, 1630, 1650, 1669, 1687, 1704, 1720, 1735, 1749, 1762, 1774, 1785, 1795, 1804, 1812, 1819, 1825, 1830, 1834, 1837, 1839]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659, 1701, 1743, 1786, 1829]
private theorem hMF_o6 : cFastB 84 84 39 345 84 84 = 1840 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1840 = 42 := by decide +kernel
private theorem hML_o6 : buildCMid 84 84 39 345 (nmin (261 + 1) 84) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1840 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 261 84 84 39 = (404800, 61042460, 21980520) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 192 84 84 39 80 182 0 = 1083053 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 192 84 84 39 80 102 1083053 = 8949915 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 192 84 84 39 80 22 8949915 = 22181125 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 192 84 84 39 22 0 22181125 = 22537855 := by decide +kernel
private theorem hTR_o6 : triRankFastB 192 261 84 84 39 = 22537855 := by
  apply triRankFastB_of_chunk
  rw [show 261 + 1 = 80 + 182 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 182 = 80 + 102 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 102 = 80 + 22 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  exact hTR_o6_3
private theorem hPK_o6_0 : pluckerChunk 261 84 84 39 345 6 42 cML_o6 rIL_o6 1840 40 389 0 0 = (1412901, 14130135) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 261 84 84 39 345 6 42 cML_o6 rIL_o6 1840 40 349 1412901 14130135 = (9883091, 132607375) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 261 84 84 39 345 6 42 cML_o6 rIL_o6 1840 40 309 9883091 132607375 = (24111454, 498332178) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 261 84 84 39 345 6 42 cML_o6 rIL_o6 1840 40 269 24111454 498332178 = (35991134, 1184064209) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 261 84 84 39 345 6 42 cML_o6 rIL_o6 1840 40 229 35991134 1184064209 = (44954974, 2052813969) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 261 84 84 39 345 6 42 cML_o6 rIL_o6 1840 40 189 44954974 2052813969 = (50974814, 2873230929) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 261 84 84 39 345 6 42 cML_o6 rIL_o6 1840 40 149 50974814 2873230929 = (54070223, 3413636027) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 261 84 84 39 345 6 42 cML_o6 rIL_o6 1840 40 109 54070223 3413636027 = (54810523, 3569445704) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 261 84 84 39 345 6 42 cML_o6 rIL_o6 1840 40 69 54810523 3569445704 = (54816098, 3570823135) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 261 84 84 39 345 6 42 cML_o6 rIL_o6 1840 40 29 54816098 3570823135 = (54816098, 3570823135) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 261 84 84 39 345 6 42 cML_o6 rIL_o6 1840 29 0 54816098 3570823135 = (54816098, 3570823135) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 261 84 84 39 345 6 = (54816098, 3570823135) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 84 + 345 = 40 + 389 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 389 = 40 + 349 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 349 = 40 + 309 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 309 = 40 + 269 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 269 = 40 + 229 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 229 = 40 + 189 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 189 = 40 + 149 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 149 = 40 + 109 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 109 = 40 + 69 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 69 = 40 + 29 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  exact hPK_o6_10
private theorem row_o6_ok : rowCheck win20.lo win20.hi 1 (win20.ones 6) = true := by
  change rowCheck 3461 3539 1 ⟨192, 261, 84, 84, 39, 6, 219318⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win20.o7: S=208, D=283, w=89, t=89, u=41, g=7, A=334711
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 945, 987, 1029, 1071, 1113, 1155, 1197, 1238, 1278, 1317, 1355, 1392, 1428, 1463, 1497, 1530, 1562, 1593, 1623, 1652, 1680, 1707, 1733, 1758, 1782, 1805, 1827, 1848, 1868, 1887, 1905, 1922, 1938, 1953, 1967, 1980, 1992, 2003, 2013, 2022, 2030, 2037, 2043, 2048, 2052, 2055, 2057]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852, 1896, 1941, 1986, 2032]
private theorem hMF_o7 : cFastB 89 89 41 372 89 89 = 2058 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 2058 = 45 := by decide +kernel
private theorem hML_o7 : buildCMid 89 89 41 372 (nmin (283 + 1) 89) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 2058 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 283 89 89 41 = (492891, 80353924, 28368291) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 208 89 89 41 80 204 0 = 1060084 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 208 89 89 41 80 124 1060084 = 9119716 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 208 89 89 41 80 44 9119716 = 27138157 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 208 89 89 41 44 0 27138157 = 29805381 := by decide +kernel
private theorem hTR_o7 : triRankFastB 208 283 89 89 41 = 29805381 := by
  apply triRankFastB_of_chunk
  rw [show 283 + 1 = 80 + 204 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 204 = 80 + 124 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 124 = 80 + 44 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 283 89 89 41 372 7 45 cML_o7 rIL_o7 2058 40 421 0 0 = (1537851, 16914105) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 283 89 89 41 372 7 45 cML_o7 rIL_o7 2058 40 381 1537851 16914105 = (10830191, 156033135) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 283 89 89 41 372 7 45 cML_o7 rIL_o7 2058 40 341 10830191 156033135 = (28144430, 585697739) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 283 89 89 41 372 7 45 cML_o7 rIL_o7 2058 40 301 28144430 585697739 = (43288844, 1416395379) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 283 89 89 41 372 7 45 cML_o7 rIL_o7 2058 40 261 43288844 1416395379 = (55202524, 2532709239) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 283 89 89 41 372 7 45 cML_o7 rIL_o7 2058 40 221 55202524 2532709239 = (63823404, 3681779899) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 283 89 89 41 372 7 45 cML_o7 rIL_o7 2058 40 181 63823404 3681779899 = (69151500, 4600186479) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 283 89 89 41 372 7 45 cML_o7 rIL_o7 2058 40 141 69151500 4600186479 = (71347205, 5061205422) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 283 89 89 41 372 7 45 cML_o7 rIL_o7 2058 40 101 71347205 5061205422 = (71612439, 5126079108) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 283 89 89 41 372 7 45 cML_o7 rIL_o7 2058 40 61 71612439 5126079108 = (71612439, 5126079108) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 283 89 89 41 372 7 45 cML_o7 rIL_o7 2058 40 21 71612439 5126079108 = (71612439, 5126079108) := by decide +kernel
private theorem hPK_o7_11 : pluckerChunk 283 89 89 41 372 7 45 cML_o7 rIL_o7 2058 21 0 71612439 5126079108 = (71612439, 5126079108) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 283 89 89 41 372 7 = (71612439, 5126079108) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 89 + 372 = 40 + 421 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 421 = 40 + 381 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 381 = 40 + 341 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 341 = 40 + 301 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 301 = 40 + 261 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 261 = 40 + 221 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 221 = 40 + 181 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 181 = 40 + 141 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 141 = 40 + 101 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 101 = 40 + 61 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  rw [show 61 = 40 + 21 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_10]
  exact hPK_o7_11
private theorem row_o7_ok : rowCheck win20.lo win20.hi 1 (win20.ones 7) = true := by
  change rowCheck 3461 3539 1 ⟨208, 283, 89, 89, 41, 7, 334711⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win20.o8: S=218, D=296, w=96, t=96, u=44, g=8, A=178571
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1080, 1125, 1170, 1215, 1260, 1305, 1350, 1395, 1439, 1482, 1524, 1565, 1605, 1644, 1682, 1719, 1755, 1790, 1824, 1857, 1889, 1920, 1950, 1979, 2007, 2034, 2060, 2085, 2109, 2132, 2154, 2175, 2195, 2214, 2232, 2249, 2265, 2280, 2294, 2307, 2319, 2330, 2340, 2349, 2357, 2364, 2370, 2375, 2379, 2382, 2384]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101, 2148, 2196, 2244, 2293, 2342]
private theorem hMF_o8 : cFastB 96 96 44 392 96 96 = 2385 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 2385 = 48 := by decide +kernel
private theorem hML_o8 : buildCMid 96 96 44 392 (nmin (296 + 1) 96) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 2385 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 296 96 96 44 = (593865, 101664600, 36830370) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 218 96 96 44 80 217 0 = 1259142 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 218 96 96 44 80 137 1259142 = 10301316 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 218 96 96 44 80 57 10301316 = 31869531 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 218 96 96 44 57 0 31869531 = 37527891 := by decide +kernel
private theorem hTR_o8 : triRankFastB 218 296 96 96 44 = 37527891 := by
  apply triRankFastB_of_chunk
  rw [show 296 + 1 = 80 + 217 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 217 = 80 + 137 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 137 = 80 + 57 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 296 96 96 44 392 8 48 cML_o8 rIL_o8 2385 40 448 0 0 = (1609251, 19306824) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 296 96 96 44 392 8 48 cML_o8 rIL_o8 2385 40 408 1609251 19306824 = (11371391, 175143194) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 296 96 96 44 392 8 48 cML_o8 rIL_o8 2385 40 368 11371391 175143194 = (31649291, 655027738) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 296 96 96 44 392 8 48 cML_o8 rIL_o8 2385 40 328 31649291 655027738 = (50562833, 1605651762) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 296 96 96 44 392 8 48 cML_o8 rIL_o8 2385 40 288 50562833 1605651762 = (65821682, 2949673648) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 296 96 96 44 392 8 48 cML_o8 rIL_o8 2385 40 248 65821682 2949673648 = (77265022, 4411552368) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 296 96 96 44 392 8 48 cML_o8 rIL_o8 2385 40 208 77265022 4411552368 = (84892362, 5686074288) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 296 96 96 44 392 8 48 cML_o8 rIL_o8 2385 40 168 84892362 5686074288 = (88756588, 6479896376) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 296 96 96 44 392 8 48 cML_o8 rIL_o8 2385 40 128 88756588 6479896376 = (89701618, 6708634355) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 296 96 96 44 392 8 48 cML_o8 rIL_o8 2385 40 88 89701618 6708634355 = (89711938, 6711518249) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 296 96 96 44 392 8 48 cML_o8 rIL_o8 2385 40 48 89711938 6711518249 = (89711938, 6711518249) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 296 96 96 44 392 8 48 cML_o8 rIL_o8 2385 40 8 89711938 6711518249 = (89711938, 6711518249) := by decide +kernel
private theorem hPK_o8_12 : pluckerChunk 296 96 96 44 392 8 48 cML_o8 rIL_o8 2385 8 0 89711938 6711518249 = (89711938, 6711518249) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 296 96 96 44 392 8 = (89711938, 6711518249) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 96 + 392 = 40 + 448 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 448 = 40 + 408 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 408 = 40 + 368 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 368 = 40 + 328 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 328 = 40 + 288 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 288 = 40 + 248 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 248 = 40 + 208 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 208 = 40 + 168 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 168 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_11]
  exact hPK_o8_12
private theorem row_o8_ok : rowCheck win20.lo win20.hi 1 (win20.ones 8) = true := by
  change rowCheck 3461 3539 1 ⟨218, 296, 96, 96, 44, 8, 178571⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win20.o9: S=171, D=232, w=76, t=76, u=36, g=1, A=792
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 740, 777, 814, 851, 887, 922, 956, 989, 1021, 1052, 1082, 1111, 1139, 1166, 1192, 1217, 1241, 1264, 1286, 1307, 1327, 1346, 1364, 1381, 1397, 1412, 1426, 1439, 1451, 1462, 1472, 1481, 1489, 1496, 1502, 1507, 1511, 1514, 1516]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222, 1257, 1293, 1329, 1366, 1403, 1441, 1479]
private theorem hMF_o9 : cFastB 76 76 36 308 76 76 = 1517 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1517 = 38 := by decide +kernel
private theorem hML_o9 : buildCMid 76 76 36 308 (nmin (232 + 1) 76) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1517 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 232 76 76 36 = (295815, 39742366, 14535302) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 171 76 76 36 80 153 0 = 1047880 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 171 76 76 36 80 73 1047880 = 8317433 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 171 76 76 36 73 0 8317433 = 14670087 := by decide +kernel
private theorem hTR_o9 : triRankFastB 171 232 76 76 36 = 14670087 := by
  apply triRankFastB_of_chunk
  rw [show 232 + 1 = 80 + 153 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 153 = 80 + 73 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 232 76 76 36 308 1 38 cML_o9 rIL_o9 1517 40 344 0 0 = (1270101, 6355494) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 232 76 76 36 308 1 38 cML_o9 rIL_o9 1517 40 304 1270101 6355494 = (8755609, 74194372) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 232 76 76 36 308 1 38 cML_o9 rIL_o9 1517 40 264 8755609 74194372 = (19224758, 307994203) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 232 76 76 36 308 1 38 cML_o9 rIL_o9 1517 40 224 19224758 307994203 = (27707791, 766536061) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 232 76 76 36 308 1 38 cML_o9 rIL_o9 1517 40 184 27707791 766536061 = (33780971, 1332467341) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 232 76 76 36 308 1 38 cML_o9 rIL_o9 1517 40 144 33780971 1332467341 = (37427235, 1813905041) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 232 76 76 36 308 1 38 cML_o9 rIL_o9 1517 40 104 37427235 1813905041 = (38794155, 2044692731) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 232 76 76 36 308 1 38 cML_o9 rIL_o9 1517 40 64 38794155 2044692731 = (38898441, 2065753276) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 232 76 76 36 308 1 38 cML_o9 rIL_o9 1517 40 24 38898441 2065753276 = (38898441, 2065753276) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 232 76 76 36 308 1 38 cML_o9 rIL_o9 1517 24 0 38898441 2065753276 = (38898441, 2065753276) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 232 76 76 36 308 1 = (38898441, 2065753276) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 76 + 308 = 40 + 344 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 344 = 40 + 304 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 304 = 40 + 264 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 264 = 40 + 224 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 224 = 40 + 184 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 184 = 40 + 144 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 144 = 40 + 104 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 104 = 40 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  rw [show 64 = 40 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_8]
  exact hPK_o9_9
private theorem row_o9_ok : rowCheck win20.lo win20.hi 1 (win20.ones 9) = true := by
  change rowCheck 3461 3539 1 ⟨171, 232, 76, 76, 36, 1, 792⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win20.h0: S=32, D=44, w=12, t=12, u=5, g=1, A=84
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 38, 42, 45, 47]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46]
private theorem hMF_h0 : cFastB 12 12 5 56 12 12 = 48 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 48 = 6 := by decide +kernel
private theorem hML_h0 : buildCMid 12 12 5 56 (nmin (44 + 1) 12) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 48 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 44 12 12 5 = (1872, 46604, 14155) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 32 12 12 5 45 0 0 = 18003 := by decide +kernel
private theorem hTR_h0 : triRankFastB 32 44 12 12 5 = 18003 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 44 12 12 5 56 1 6 cML_h0 rIL_h0 48 40 28 0 0 = (39773, 424879) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 44 12 12 5 56 1 6 cML_h0 rIL_h0 48 28 0 39773 424879 = (42374, 510185) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 44 12 12 5 56 1 = (42374, 510185) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 12 + 56 = 40 + 28 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  exact hPK_h0_1
private theorem row_h0_ok : rowCheck win20.lo win20.hi 2 (win20.h0) = true := by
  change rowCheck 3461 3539 2 ⟨32, 44, 12, 12, 5, 1, 84⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win20.h1: S=125, D=170, w=55, t=55, u=25, g=17, A=179
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 506, 530, 553, 575, 596, 616, 635, 653, 670, 686, 701, 715, 728, 740, 751, 761, 770, 778, 785, 791, 796, 800, 803, 805]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441, 471, 502, 533, 565, 597, 630, 663, 697, 731, 766, 801]
private theorem hMF_h1 : cFastB 55 55 25 225 55 55 = 806 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 806 = 28 := by decide +kernel
private theorem hML_h1 : buildCMid 55 55 25 225 (nmin (170 + 1) 55) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 17 806 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 170 55 55 25 = (115661, 11366615, 4096885) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 125 55 55 25 80 91 0 = 748110 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 125 55 55 25 80 11 748110 = 4163669 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 125 55 55 25 11 0 4163669 = 4197274 := by decide +kernel
private theorem hTR_h1 : triRankFastB 125 170 55 55 25 = 4197274 := by
  apply triRankFastB_of_chunk
  rw [show 170 + 1 = 80 + 91 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  rw [show 91 = 80 + 11 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_1]
  exact hTR_h1_2
private theorem hPK_h1_0 : pluckerChunk 170 55 55 25 225 17 28 cML_h1 rIL_h1 806 40 240 0 0 = (806001, 16943568) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 170 55 55 25 225 17 28 cML_h1 rIL_h1 806 40 200 806001 16943568 = (4110030, 119783193) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 170 55 55 25 225 17 28 cML_h1 rIL_h1 806 40 160 4110030 119783193 = (6554750, 281905693) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 170 55 55 25 225 17 28 cML_h1 rIL_h1 806 40 120 6554750 281905693 = (7710020, 402980390) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 170 55 55 25 225 17 28 cML_h1 rIL_h1 806 40 80 7710020 402980390 = (7841060, 421071760) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 170 55 55 25 225 17 28 cML_h1 rIL_h1 806 40 40 7841060 421071760 = (7841060, 421071760) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 170 55 55 25 225 17 28 cML_h1 rIL_h1 806 40 0 7841060 421071760 = (7841060, 421071760) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 170 55 55 25 225 17 = (7841060, 421071760) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 55 + 225 = 40 + 240 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 240 = 40 + 200 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 200 = 40 + 160 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 160 = 40 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 120 = 40 + 80 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 80 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  exact hPK_h1_6
private theorem row_h1_ok : rowCheck win20.lo win20.hi 2 (win20.h1) = true := by
  change rowCheck 3461 3539 2 ⟨125, 170, 55, 55, 25, 17, 179⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win20_ok : windowCheck win20 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
