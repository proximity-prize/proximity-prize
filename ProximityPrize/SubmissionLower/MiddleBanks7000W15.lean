import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win15.o0: S=108, D=147, w=47, t=47, u=21, g=0, A=33918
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
private theorem row_o0_ok : rowCheck win15.lo win15.hi 1 (win15.ones 0) = true := by
  change rowCheck 2961 3010 1 ⟨108, 147, 47, 47, 21, 0, 33918⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win15.o1: S=122, D=166, w=52, t=52, u=24, g=1, A=65656
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 449, 472, 494, 515, 535, 554, 572, 589, 605, 620, 634, 647, 659, 670, 680, 689, 697, 704, 710, 715, 719, 722, 724]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699]
private theorem hMF_o1 : cFastB 52 52 24 218 52 52 = 725 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 725 = 26 := by decide +kernel
private theorem hML_o1 : buildCMid 52 52 24 218 (nmin (166 + 1) 52) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 725 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 166 52 52 24 = (102225, 9769375, 3429500) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 122 52 52 24 80 87 0 = 674849 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 122 52 52 24 80 7 674849 = 3629650 := by decide +kernel
private theorem hTR_o1_2 : triRankChunk 122 52 52 24 7 0 3629650 = 3639520 := by decide +kernel
private theorem hTR_o1 : triRankFastB 122 166 52 52 24 = 3639520 := by
  apply triRankFastB_of_chunk
  rw [show 166 + 1 = 80 + 87 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  rw [show 87 = 80 + 7 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_1]
  exact hTR_o1_2
private theorem hPK_o1_0 : pluckerChunk 166 52 52 24 218 1 26 cML_o1 rIL_o1 725 40 230 0 0 = (877401, 4402620) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 166 52 52 24 218 1 26 cML_o1 rIL_o1 725 40 190 877401 4402620 = (4374294, 48454826) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 166 52 52 24 218 1 26 cML_o1 rIL_o1 725 40 150 4374294 48454826 = (7214683, 166581440) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 166 52 52 24 218 1 26 cML_o1 rIL_o1 725 40 110 7214683 166581440 = (8900183, 301890440) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 166 52 52 24 218 1 26 cML_o1 rIL_o1 725 40 70 8900183 301890440 = (9467112, 367826817) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 166 52 52 24 218 1 26 cML_o1 rIL_o1 725 40 30 9467112 367826817 = (9484008, 370320731) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 166 52 52 24 218 1 26 cML_o1 rIL_o1 725 30 0 9484008 370320731 = (9484008, 370320731) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 166 52 52 24 218 1 = (9484008, 370320731) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 52 + 218 = 40 + 230 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 230 = 40 + 190 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 190 = 40 + 150 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 150 = 40 + 110 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 110 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win15.lo win15.hi 1 (win15.ones 1) = true := by
  change rowCheck 2961 3010 1 ⟨122, 166, 52, 52, 24, 1, 65656⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win15.o2: S=133, D=181, w=58, t=58, u=28, g=2, A=52492
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 521, 548, 574, 599, 623, 646, 668, 689, 709, 728, 746, 763, 779, 794, 808, 821, 833, 844, 854, 863, 871, 878, 884, 889, 893, 896, 898]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891]
private theorem hMF_o2 : cFastB 58 58 28 239 58 58 = 899 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 899 = 29 := by decide +kernel
private theorem hML_o2 : buildCMid 58 58 28 239 (nmin (181 + 1) 58) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 899 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 181 58 58 28 = (137547, 14375010, 5158491) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 133 58 58 28 80 102 0 = 773273 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 133 58 58 28 80 22 773273 = 5075110 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 133 58 58 28 22 0 5075110 = 5312424 := by decide +kernel
private theorem hTR_o2 : triRankFastB 133 181 58 58 28 = 5312424 := by
  apply triRankFastB_of_chunk
  rw [show 181 + 1 = 80 + 102 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 102 = 80 + 22 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 181 58 58 28 239 2 29 cML_o2 rIL_o2 899 40 257 0 0 = (960701, 5777567) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 181 58 58 28 239 2 29 cML_o2 rIL_o2 899 40 217 960701 5777567 = (5425880, 60489751) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 181 58 58 28 239 2 29 cML_o2 rIL_o2 899 40 177 5425880 60489751 = (9523992, 215728163) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 181 58 58 28 239 2 29 cML_o2 rIL_o2 899 40 137 9523992 215728163 = (12204692, 420515563) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 181 58 58 28 239 2 29 cML_o2 rIL_o2 899 40 97 12204692 420515563 = (13454302, 563150355) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 181 58 58 28 239 2 29 cML_o2 rIL_o2 899 40 57 13454302 563150355 = (13627668, 588587391) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 181 58 58 28 239 2 29 cML_o2 rIL_o2 899 40 17 13627668 588587391 = (13627668, 588587391) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 181 58 58 28 239 2 29 cML_o2 rIL_o2 899 17 0 13627668 588587391 = (13627668, 588587391) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 181 58 58 28 239 2 = (13627668, 588587391) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 58 + 239 = 40 + 257 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 257 = 40 + 217 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 217 = 40 + 177 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 177 = 40 + 137 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 137 = 40 + 97 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 97 = 40 + 57 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 57 = 40 + 17 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  exact hPK_o2_7
private theorem row_o2_ok : rowCheck win15.lo win15.hi 1 (win15.ones 2) = true := by
  change rowCheck 2961 3010 1 ⟨133, 181, 58, 58, 28, 2, 52492⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win15.o3: S=150, D=204, w=66, t=66, u=30, g=3, A=4818
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 682, 712, 741, 769, 796, 822, 847, 871, 894, 916, 937, 957, 976, 994, 1011, 1027, 1042, 1056, 1069, 1081, 1092, 1102, 1111, 1119, 1126, 1132, 1137, 1141, 1144, 1146]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138]
private theorem hMF_o3 : cFastB 66 66 30 270 66 66 = 1147 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 1147 = 33 := by decide +kernel
private theorem hML_o3 : buildCMid 66 66 30 270 (nmin (204 + 1) 66) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 1147 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 204 66 66 30 = (197284, 23266895, 8393994) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 150 66 66 30 80 125 0 = 879031 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 150 66 66 30 80 45 879031 = 6757186 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 150 66 66 30 45 0 6757186 = 8580231 := by decide +kernel
private theorem hTR_o3 : triRankFastB 150 204 66 66 30 = 8580231 := by
  apply triRankFastB_of_chunk
  rw [show 204 + 1 = 80 + 125 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 125 = 80 + 45 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 204 66 66 30 270 3 33 cML_o3 rIL_o3 1147 40 296 0 0 = (1091601, 7651026) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 204 66 66 30 270 3 33 cML_o3 rIL_o3 1147 40 256 1091601 7651026 = (6924237, 77551715) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 204 66 66 30 270 3 33 cML_o3 rIL_o3 1147 40 216 6924237 77551715 = (13269682, 286825069) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 204 66 66 30 270 3 33 cML_o3 rIL_o3 1147 40 176 13269682 286825069 = (17864087, 609860166) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 204 66 66 30 270 3 33 cML_o3 rIL_o3 1147 40 136 17864087 609860166 = (20623307, 911385146) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 204 66 66 30 270 3 33 cML_o3 rIL_o3 1147 40 96 20623307 911385146 = (21625872, 1057703240) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 204 66 66 30 270 3 33 cML_o3 rIL_o3 1147 40 56 21625872 1057703240 = (21683523, 1067985413) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 204 66 66 30 270 3 33 cML_o3 rIL_o3 1147 40 16 21683523 1067985413 = (21683523, 1067985413) := by decide +kernel
private theorem hPK_o3_8 : pluckerChunk 204 66 66 30 270 3 33 cML_o3 rIL_o3 1147 16 0 21683523 1067985413 = (21683523, 1067985413) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 204 66 66 30 270 3 = (21683523, 1067985413) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 66 + 270 = 40 + 296 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 296 = 40 + 256 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 256 = 40 + 216 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 216 = 40 + 176 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 176 = 40 + 136 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 136 = 40 + 96 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 96 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_7]
  exact hPK_o3_8
private theorem row_o3_ok : rowCheck win15.lo win15.hi 1 (win15.ones 3) = true := by
  change rowCheck 2961 3010 1 ⟨150, 204, 66, 66, 30, 3, 4818⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win15.o4: S=157, D=214, w=68, t=68, u=31, g=4, A=301428
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 624, 656, 688, 720, 751, 781, 810, 838, 865, 891, 916, 940, 963, 985, 1006, 1026, 1045, 1063, 1080, 1096, 1111, 1125, 1138, 1150, 1161, 1171, 1180, 1188, 1195, 1201, 1206, 1210, 1213, 1215]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195]
private theorem hMF_o4 : cFastB 68 68 31 282 68 68 = 1216 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1216 = 34 := by decide +kernel
private theorem hML_o4 : buildCMid 68 68 31 282 (nmin (214 + 1) 68) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1216 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 214 68 68 31 = (220096, 27166960, 9657328) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 157 68 68 31 80 135 0 = 857219 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 157 68 68 31 80 55 857219 = 6962086 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 157 68 68 31 55 0 6962086 = 10017643 := by decide +kernel
private theorem hTR_o4 : triRankFastB 157 214 68 68 31 = 10017643 := by
  apply triRankFastB_of_chunk
  rw [show 214 + 1 = 80 + 135 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 135 = 80 + 55 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 214 68 68 31 282 4 34 cML_o4 rIL_o4 1216 40 310 0 0 = (1145151, 9169578) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 214 68 68 31 282 4 34 cML_o4 rIL_o4 1216 40 270 1145151 9169578 = (7440763, 89636139) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 214 68 68 31 282 4 34 cML_o4 rIL_o4 1216 40 230 7440763 89636139 = (14594298, 327835280) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 214 68 68 31 282 4 34 cML_o4 rIL_o4 1216 40 190 14594298 327835280 = (19898423, 702055167) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 214 68 68 31 282 4 34 cML_o4 rIL_o4 1216 40 150 19898423 702055167 = (23256983, 1070626887) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 214 68 68 31 282 4 34 cML_o4 rIL_o4 1216 40 110 23256983 1070626887 = (24703018, 1283491240) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 214 68 68 31 282 4 34 cML_o4 rIL_o4 1216 40 70 24703018 1283491240 = (24867874, 1313196658) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 214 68 68 31 282 4 34 cML_o4 rIL_o4 1216 40 30 24867874 1313196658 = (24867874, 1313196658) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 214 68 68 31 282 4 34 cML_o4 rIL_o4 1216 30 0 24867874 1313196658 = (24867874, 1313196658) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 214 68 68 31 282 4 = (24867874, 1313196658) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 68 + 282 = 40 + 310 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 310 = 40 + 270 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 270 = 40 + 230 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 230 = 40 + 190 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 190 = 40 + 150 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 150 = 40 + 110 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 110 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  exact hPK_o4_8
private theorem row_o4_ok : rowCheck win15.lo win15.hi 1 (win15.ones 4) = true := by
  change rowCheck 2961 3010 1 ⟨157, 214, 68, 68, 31, 4, 301428⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win15.o5: S=168, D=228, w=73, t=73, u=34, g=5, A=2662967
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 735, 770, 805, 839, 872, 904, 935, 965, 994, 1022, 1049, 1075, 1100, 1124, 1147, 1169, 1190, 1210, 1229, 1247, 1264, 1280, 1295, 1309, 1322, 1334, 1345, 1355, 1364, 1372, 1379, 1385, 1390, 1394, 1397, 1399]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399]
private theorem hMF_o5 : cFastB 73 73 34 301 73 73 = 1400 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1400 = 37 := by decide +kernel
private theorem hML_o5 : buildCMid 73 73 34 301 (nmin (228 + 1) 73) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1400 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 228 73 73 34 = (269500, 35476700, 12714450) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 168 73 73 34 80 149 0 = 955110 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 168 73 73 34 80 69 955110 = 7746790 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 168 73 73 34 69 0 7746790 = 13180055 := by decide +kernel
private theorem hTR_o5 : triRankFastB 168 228 73 73 34 = 13180055 := by
  apply triRankFastB_of_chunk
  rw [show 228 + 1 = 80 + 149 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 149 = 80 + 69 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 228 73 73 34 301 5 37 cML_o5 rIL_o5 1400 40 334 0 0 = (1222501, 11008786) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 228 73 73 34 301 5 37 cML_o5 rIL_o5 1400 40 294 1222501 11008786 = (8290861, 104875520) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 228 73 73 34 301 5 37 cML_o5 rIL_o5 1400 40 254 8290861 104875520 = (17303434, 385428696) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 228 73 73 34 301 5 37 cML_o5 rIL_o5 1400 40 214 17303434 385428696 = (24247837, 852582397) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 228 73 73 34 301 5 37 cML_o5 rIL_o5 1400 40 174 24247837 852582397 = (28953157, 1354460037) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 228 73 73 34 301 5 37 cML_o5 rIL_o5 1400 40 134 28953157 1354460037 = (31422982, 1712717114) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 228 73 73 34 301 5 37 cML_o5 rIL_o5 1400 40 94 31422982 1712717114 = (32010722, 1818745603) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 228 73 73 34 301 5 37 cML_o5 rIL_o5 1400 40 54 32010722 1818745603 = (32013870, 1819426095) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 228 73 73 34 301 5 37 cML_o5 rIL_o5 1400 40 14 32013870 1819426095 = (32013870, 1819426095) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 228 73 73 34 301 5 37 cML_o5 rIL_o5 1400 14 0 32013870 1819426095 = (32013870, 1819426095) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 228 73 73 34 301 5 = (32013870, 1819426095) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 73 + 301 = 40 + 334 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 334 = 40 + 294 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 294 = 40 + 254 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 254 = 40 + 214 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 214 = 40 + 174 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 174 = 40 + 134 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 134 = 40 + 94 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 94 = 40 + 54 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 54 = 40 + 14 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  exact hPK_o5_9
private theorem row_o5_ok : rowCheck win15.lo win15.hi 1 (win15.ones 5) = true := by
  change rowCheck 2961 3010 1 ⟨168, 228, 73, 73, 34, 5, 2662967⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win15.o6: S=191, D=260, w=82, t=82, u=39, g=6, A=4055
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 860, 900, 940, 980, 1019, 1057, 1094, 1130, 1165, 1199, 1232, 1264, 1295, 1325, 1354, 1382, 1409, 1435, 1460, 1484, 1507, 1529, 1550, 1570, 1589, 1607, 1624, 1640, 1655, 1669, 1682, 1694, 1705, 1715, 1724, 1732, 1739, 1745, 1750, 1754, 1757, 1759]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659, 1701, 1743]
private theorem hMF_o6 : cFastB 82 82 39 342 82 82 = 1760 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1760 = 41 := by decide +kernel
private theorem hML_o6 : buildCMid 82 82 39 342 (nmin (260 + 1) 82) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1760 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 260 82 82 39 = (387200, 58014440, 20562080) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 191 82 82 39 80 181 0 = 998337 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 191 82 82 39 80 101 998337 = 8499085 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 191 82 82 39 80 21 8499085 = 21171349 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 191 82 82 39 21 0 21171349 = 21483045 := by decide +kernel
private theorem hTR_o6 : triRankFastB 191 260 82 82 39 = 21483045 := by
  apply triRankFastB_of_chunk
  rw [show 260 + 1 = 80 + 181 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 181 = 80 + 101 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 101 = 80 + 21 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  exact hTR_o6_3
private theorem hPK_o6_0 : pluckerChunk 260 82 82 39 342 6 41 cML_o6 rIL_o6 1760 40 384 0 0 = (1406951, 14070796) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 260 82 82 39 342 6 41 cML_o6 rIL_o6 1760 40 344 1406951 14070796 = (9837991, 132007586) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 260 82 82 39 342 6 41 cML_o6 rIL_o6 1760 40 304 9837991 132007586 = (23418434, 494597078) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 260 82 82 39 342 6 41 cML_o6 rIL_o6 1760 40 264 23418434 494597078 = (34635760, 1164903390) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 260 82 82 39 342 6 41 cML_o6 rIL_o6 1760 40 224 34635760 1164903390 = (43054600, 1999282510) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 260 82 82 39 342 6 41 cML_o6 rIL_o6 1760 40 184 43054600 1999282510 = (48657440, 2775008830) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 260 82 82 39 342 6 41 cML_o6 rIL_o6 1760 40 144 48657440 2775008830 = (51466856, 3271275046) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 260 82 82 39 342 6 41 cML_o6 rIL_o6 1760 40 104 51466856 3271275046 = (52079186, 3401173998) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 260 82 82 39 342 6 41 cML_o6 rIL_o6 1760 40 64 52079186 3401173998 = (52081002, 3401627605) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 260 82 82 39 342 6 41 cML_o6 rIL_o6 1760 40 24 52081002 3401627605 = (52081002, 3401627605) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 260 82 82 39 342 6 41 cML_o6 rIL_o6 1760 24 0 52081002 3401627605 = (52081002, 3401627605) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 260 82 82 39 342 6 = (52081002, 3401627605) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 82 + 342 = 40 + 384 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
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
private theorem row_o6_ok : rowCheck win15.lo win15.hi 1 (win15.ones 6) = true := by
  change rowCheck 2961 3010 1 ⟨191, 260, 82, 82, 39, 6, 4055⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win15.o7: S=204, D=277, w=90, t=90, u=41, g=7, A=3343
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 945, 987, 1029, 1071, 1113, 1155, 1197, 1239, 1280, 1320, 1359, 1397, 1434, 1470, 1505, 1539, 1572, 1604, 1635, 1665, 1694, 1722, 1749, 1775, 1800, 1824, 1847, 1869, 1890, 1910, 1929, 1947, 1964, 1980, 1995, 2009, 2022, 2034, 2045, 2055, 2064, 2072, 2079, 2085, 2090, 2094, 2097, 2099]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852, 1896, 1941, 1986, 2032, 2078]
private theorem hMF_o7 : cFastB 90 90 41 367 90 90 = 2100 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 2100 = 45 := by decide +kernel
private theorem hML_o7 : buildCMid 90 90 41 367 (nmin (277 + 1) 90) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 2100 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 277 90 90 41 = (489300, 78404375, 28427847) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 204 90 90 41 80 198 0 = 1189685 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 204 90 90 41 80 118 1189685 = 9704083 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 204 90 90 41 80 38 9704083 = 27191568 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 204 90 90 41 38 0 27191568 = 28932918 := by decide +kernel
private theorem hTR_o7 : triRankFastB 204 277 90 90 41 = 28932918 := by
  apply triRankFastB_of_chunk
  rw [show 277 + 1 = 80 + 198 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 198 = 80 + 118 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 118 = 80 + 38 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 277 90 90 41 367 7 45 cML_o7 rIL_o7 2100 40 417 0 0 = (1502151, 16522371) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 277 90 90 41 367 7 45 cML_o7 rIL_o7 2100 40 377 1502151 16522371 = (10559591, 152163801) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 277 90 90 41 367 7 45 cML_o7 rIL_o7 2100 40 337 10559591 152163801 = (27653933, 570367140) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 277 90 90 41 367 7 45 cML_o7 rIL_o7 2100 40 297 27653933 570367140 = (42641745, 1378165903) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 277 90 90 41 367 7 45 cML_o7 rIL_o7 2100 40 257 42641745 1378165903 = (54343785, 2461421903) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 277 90 90 41 367 7 45 cML_o7 rIL_o7 2100 40 217 54343785 2461421903 = (62685825, 3563561103) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 277 90 90 41 367 7 45 cML_o7 rIL_o7 2100 40 177 62685825 3563561103 = (67668489, 4415904433) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 277 90 90 41 367 7 45 cML_o7 rIL_o7 2100 40 137 67668489 4415904433 = (69544779, 4806973679) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 277 90 90 41 367 7 45 cML_o7 rIL_o7 2100 40 97 69544779 4806973679 = (69710784, 4847304888) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 277 90 90 41 367 7 45 cML_o7 rIL_o7 2100 40 57 69710784 4847304888 = (69710784, 4847304888) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 277 90 90 41 367 7 45 cML_o7 rIL_o7 2100 40 17 69710784 4847304888 = (69710784, 4847304888) := by decide +kernel
private theorem hPK_o7_11 : pluckerChunk 277 90 90 41 367 7 45 cML_o7 rIL_o7 2100 17 0 69710784 4847304888 = (69710784, 4847304888) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 277 90 90 41 367 7 = (69710784, 4847304888) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 90 + 367 = 40 + 417 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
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
private theorem row_o7_ok : rowCheck win15.lo win15.hi 1 (win15.ones 7) = true := by
  change rowCheck 2961 3010 1 ⟨204, 277, 90, 90, 41, 7, 3343⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win15.o8: S=213, D=290, w=98, t=98, u=42, g=8, A=7899
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 989, 1032, 1075, 1118, 1161, 1204, 1247, 1290, 1333, 1376, 1419, 1462, 1505, 1548, 1590, 1631, 1671, 1710, 1748, 1785, 1821, 1856, 1890, 1923, 1955, 1986, 2016, 2045, 2073, 2100, 2126, 2151, 2175, 2198, 2220, 2241, 2261, 2280, 2298, 2315, 2331, 2346, 2360, 2373, 2385, 2396, 2406, 2415, 2423, 2430, 2436, 2441, 2445, 2448, 2450]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101, 2148, 2196, 2244, 2293, 2342, 2392, 2442]
private theorem hMF_o8 : cFastB 98 98 42 388 98 98 = 2451 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 2451 = 49 := by decide +kernel
private theorem hML_o8 : buildCMid 98 98 42 388 (nmin (290 + 1) 98) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 2451 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 290 98 98 42 = (593142, 100017140, 37274034) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 213 98 98 42 80 211 0 = 1394871 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 213 98 98 42 80 131 1394871 = 10887842 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 213 98 98 42 80 51 10887842 = 32139330 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 213 98 98 42 51 0 32139330 = 36230823 := by decide +kernel
private theorem hTR_o8 : triRankFastB 213 290 98 98 42 = 36230823 := by
  apply triRankFastB_of_chunk
  rw [show 290 + 1 = 80 + 211 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 211 = 80 + 131 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 131 = 80 + 51 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 290 98 98 42 388 8 49 cML_o8 rIL_o8 2451 40 446 0 0 = (1573551, 18879390) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 290 98 98 42 388 8 49 cML_o8 rIL_o8 2451 40 406 1573551 18879390 = (11100791, 171003260) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 290 98 98 42 388 8 49 cML_o8 rIL_o8 2451 40 366 11100791 171003260 = (31119328, 638727079) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 290 98 98 42 388 8 49 cML_o8 rIL_o8 2451 40 326 31119328 638727079 = (50008838, 1562706722) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 290 98 98 42 388 8 49 cML_o8 rIL_o8 2451 40 286 50008838 1562706722 = (65184147, 2871389018) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 290 98 98 42 388 8 49 cML_o8 rIL_o8 2451 40 246 65184147 2871389018 = (76439287, 4288133158) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 290 98 98 42 388 8 49 cML_o8 rIL_o8 2451 40 206 76439287 4288133158 = (83772827, 5499397298) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 290 98 98 42 388 8 49 cML_o8 rIL_o8 2451 40 166 83772827 5499397298 = (87283623, 6213452454) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 290 98 98 42 388 8 49 cML_o8 rIL_o8 2451 40 126 87283623 6213452454 = (88016913, 6389321869) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 290 98 98 42 388 8 49 cML_o8 rIL_o8 2451 40 86 88016913 6389321869 = (88018841, 6389860731) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 290 98 98 42 388 8 49 cML_o8 rIL_o8 2451 40 46 88018841 6389860731 = (88018841, 6389860731) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 290 98 98 42 388 8 49 cML_o8 rIL_o8 2451 40 6 88018841 6389860731 = (88018841, 6389860731) := by decide +kernel
private theorem hPK_o8_12 : pluckerChunk 290 98 98 42 388 8 49 cML_o8 rIL_o8 2451 6 0 88018841 6389860731 = (88018841, 6389860731) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 290 98 98 42 388 8 = (88018841, 6389860731) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 98 + 388 = 40 + 446 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 446 = 40 + 406 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 406 = 40 + 366 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 366 = 40 + 326 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 326 = 40 + 286 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 286 = 40 + 246 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 246 = 40 + 206 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 206 = 40 + 166 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 166 = 40 + 126 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 126 = 40 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 86 = 40 + 46 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  rw [show 46 = 40 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_11]
  exact hPK_o8_12
private theorem row_o8_ok : rowCheck win15.lo win15.hi 1 (win15.ones 8) = true := by
  change rowCheck 2961 3010 1 ⟨213, 290, 98, 98, 42, 8, 7899⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win15.o9: S=163, D=223, w=71, t=71, u=30, g=1, A=789
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 682, 713, 744, 775, 806, 837, 867, 896, 924, 951, 977, 1002, 1026, 1049, 1071, 1092, 1112, 1131, 1149, 1166, 1182, 1197, 1211, 1224, 1236, 1247, 1257, 1266, 1274, 1281, 1287, 1292, 1296, 1299, 1301]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222, 1257, 1293]
private theorem hMF_o9 : cFastB 71 71 30 294 71 71 = 1302 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1302 = 36 := by decide +kernel
private theorem hML_o9 : buildCMid 71 71 30 294 (nmin (223 + 1) 71) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1302 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 223 71 71 30 = (245427, 31573717, 11163658) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 163 71 71 30 80 144 0 = 858500 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 163 71 71 30 80 64 858500 = 7158716 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 163 71 71 30 64 0 7158716 = 11535550 := by decide +kernel
private theorem hTR_o9 : triRankFastB 163 223 71 71 30 = 11535550 := by
  apply triRankFastB_of_chunk
  rw [show 223 + 1 = 80 + 144 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 144 = 80 + 64 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 223 71 71 30 294 1 36 cML_o9 rIL_o9 1302 40 325 0 0 = (1216551, 6089193) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 223 71 71 30 294 1 36 cML_o9 rIL_o9 1302 40 285 1216551 6089193 = (8096213, 70735173) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 223 71 71 30 294 1 36 cML_o9 rIL_o9 1302 40 245 8096213 70735173 = (16556842, 288452082) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 223 71 71 30 294 1 36 cML_o9 rIL_o9 1302 40 205 16556842 288452082 = (23182083, 686191466) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 223 71 71 30 294 1 36 cML_o9 rIL_o9 1302 40 165 23182083 686191466 = (27727563, 1137812726) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 223 71 71 30 294 1 36 cML_o9 rIL_o9 1302 40 125 27727563 1137812726 = (30193344, 1477624385) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 223 71 71 30 294 1 36 cML_o9 rIL_o9 1302 40 85 30193344 1477624385 = (30851934, 1591815570) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 223 71 71 30 294 1 36 cML_o9 rIL_o9 1302 40 45 30851934 1591815570 = (30860153, 1593522492) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 223 71 71 30 294 1 36 cML_o9 rIL_o9 1302 40 5 30860153 1593522492 = (30860153, 1593522492) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 223 71 71 30 294 1 36 cML_o9 rIL_o9 1302 5 0 30860153 1593522492 = (30860153, 1593522492) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 223 71 71 30 294 1 = (30860153, 1593522492) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 71 + 294 = 40 + 325 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 325 = 40 + 285 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 285 = 40 + 245 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 245 = 40 + 205 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 205 = 40 + 165 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 165 = 40 + 125 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 125 = 40 + 85 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 85 = 40 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  rw [show 45 = 40 + 5 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_8]
  exact hPK_o9_9
private theorem row_o9_ok : rowCheck win15.lo win15.hi 1 (win15.ones 9) = true := by
  change rowCheck 2961 3010 1 ⟨163, 223, 71, 71, 30, 1, 789⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win15.h0: S=39, D=53, w=16, t=16, u=7, g=1, A=69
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
private theorem row_h0_ok : rowCheck win15.lo win15.hi 2 (win15.h0) = true := by
  change rowCheck 2961 3010 2 ⟨39, 53, 16, 16, 7, 1, 69⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win15.h1: S=122, D=166, w=53, t=53, u=25, g=16, A=169
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 454, 478, 501, 523, 544, 564, 583, 601, 618, 634, 649, 663, 676, 688, 699, 709, 718, 726, 733, 739, 744, 748, 751, 753]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553, 584, 616, 648, 681, 714, 748]
private theorem hMF_h1 : cFastB 53 53 25 219 53 53 = 754 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 754 = 27 := by decide +kernel
private theorem hML_h1 : buildCMid 53 53 25 219 (nmin (166 + 1) 53) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 16 754 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 166 53 53 25 = (105937, 10148840, 3625388) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 122 53 53 25 80 87 0 = 710072 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 122 53 53 25 80 7 710072 = 3749090 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 122 53 53 25 7 0 3749090 = 3758960 := by decide +kernel
private theorem hTR_h1 : triRankFastB 122 166 53 53 25 = 3758960 := by
  apply triRankFastB_of_chunk
  rw [show 166 + 1 = 80 + 87 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  rw [show 87 = 80 + 7 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_1]
  exact hTR_h1_2
private theorem hPK_h1_0 : pluckerChunk 166 53 53 25 219 16 27 cML_h1 rIL_h1 754 40 232 0 0 = (788151, 15781050) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 166 53 53 25 219 16 27 cML_h1 rIL_h1 754 40 192 788151 15781050 = (3853212, 110647061) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 166 53 53 25 219 16 27 cML_h1 rIL_h1 754 40 152 3853212 110647061 = (6030012, 256178441) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 166 53 53 25 219 16 27 cML_h1 rIL_h1 754 40 112 6030012 256178441 = (7001037, 358171784) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 166 53 53 25 219 16 27 cML_h1 rIL_h1 754 40 72 7001037 358171784 = (7083231, 369498860) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 166 53 53 25 219 16 27 cML_h1 rIL_h1 754 40 32 7083231 369498860 = (7083231, 369498860) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 166 53 53 25 219 16 27 cML_h1 rIL_h1 754 32 0 7083231 369498860 = (7083231, 369498860) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 166 53 53 25 219 16 = (7083231, 369498860) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 53 + 219 = 40 + 232 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 232 = 40 + 192 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 192 = 40 + 152 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 152 = 40 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 112 = 40 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 72 = 40 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  exact hPK_h1_6
private theorem row_h1_ok : rowCheck win15.lo win15.hi 2 (win15.h1) = true := by
  change rowCheck 2961 3010 2 ⟨122, 166, 53, 53, 25, 16, 169⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win15_ok : windowCheck win15 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
