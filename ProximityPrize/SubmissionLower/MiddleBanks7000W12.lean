import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win12.o0: S=108, D=147, w=47, t=47, u=21, g=0, A=34110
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
private theorem row_o0_ok : rowCheck win12.lo win12.hi 1 (win12.ones 0) = true := by
  change rowCheck 2961 3025 1 ⟨108, 147, 47, 47, 21, 0, 34110⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win12.o1: S=122, D=166, w=52, t=52, u=24, g=1, A=88229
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
private theorem row_o1_ok : rowCheck win12.lo win12.hi 1 (win12.ones 1) = true := by
  change rowCheck 2961 3025 1 ⟨122, 166, 52, 52, 24, 1, 88229⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win12.o2: S=133, D=181, w=58, t=58, u=28, g=2, A=78990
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
private theorem row_o2_ok : rowCheck win12.lo win12.hi 1 (win12.ones 2) = true := by
  change rowCheck 2961 3025 1 ⟨133, 181, 58, 58, 28, 2, 78990⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win12.o3: S=146, D=198, w=63, t=63, u=30, g=3, A=132767
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 619, 648, 676, 703, 729, 754, 778, 801, 823, 844, 864, 883, 901, 918, 934, 949, 963, 976, 988, 999, 1009, 1018, 1026, 1033, 1039, 1044, 1048, 1051, 1053]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038]
private theorem hMF_o3 : cFastB 63 63 30 261 63 63 = 1054 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 1054 = 32 := by decide +kernel
private theorem hML_o3 : buildCMid 63 63 30 261 (nmin (198 + 1) 63) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 1054 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 198 63 63 30 = (176545, 20165655, 7192775) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 146 63 63 30 80 119 0 = 834059 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 146 63 63 30 80 39 834059 = 6289732 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 146 63 63 30 39 0 6289732 = 7525297 := by decide +kernel
private theorem hTR_o3 : triRankFastB 146 198 63 63 30 = 7525297 := by
  apply triRankFastB_of_chunk
  rw [show 198 + 1 = 80 + 119 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 119 = 80 + 39 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 198 63 63 30 261 3 32 cML_o3 rIL_o3 1054 40 284 0 0 = (1055901, 7402092) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 198 63 63 30 261 3 32 cML_o3 rIL_o3 1054 40 244 1055901 7402092 = (6466336, 74609647) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 198 63 63 30 261 3 32 cML_o3 rIL_o3 1054 40 204 6466336 74609647 = (11996004, 270712169) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 198 63 63 30 261 3 32 cML_o3 rIL_o3 1054 40 164 11996004 270712169 = (15887804, 556847389) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 198 63 63 30 261 3 32 cML_o3 rIL_o3 1054 40 124 15887804 556847389 = (18093243, 804403874) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 198 63 63 30 261 3 32 cML_o3 rIL_o3 1054 40 84 18093243 804403874 = (18745083, 900848945) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 198 63 63 30 261 3 32 cML_o3 rIL_o3 1054 40 44 18745083 900848945 = (18757767, 903142934) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 198 63 63 30 261 3 32 cML_o3 rIL_o3 1054 40 4 18757767 903142934 = (18757767, 903142934) := by decide +kernel
private theorem hPK_o3_8 : pluckerChunk 198 63 63 30 261 3 32 cML_o3 rIL_o3 1054 4 0 18757767 903142934 = (18757767, 903142934) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 198 63 63 30 261 3 = (18757767, 903142934) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 63 + 261 = 40 + 284 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 284 = 40 + 244 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 244 = 40 + 204 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 204 = 40 + 164 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 164 = 40 + 124 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 124 = 40 + 84 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 84 = 40 + 44 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  rw [show 44 = 40 + 4 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_7]
  exact hPK_o3_8
private theorem row_o3_ok : rowCheck win12.lo win12.hi 1 (win12.ones 3) = true := by
  change rowCheck 2961 3025 1 ⟨146, 198, 63, 63, 30, 3, 132767⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win12.o4: S=157, D=214, w=68, t=68, u=33, g=4, A=219244
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 663, 696, 728, 759, 789, 818, 846, 873, 899, 924, 948, 971, 993, 1014, 1034, 1053, 1071, 1088, 1104, 1119, 1133, 1146, 1158, 1169, 1179, 1188, 1196, 1203, 1209, 1214, 1218, 1221, 1223]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195]
private theorem hMF_o4 : cFastB 68 68 33 282 68 68 = 1224 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1224 = 34 := by decide +kernel
private theorem hML_o4 : buildCMid 68 68 33 282 (nmin (214 + 1) 68) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1224 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 214 68 68 33 = (221544, 27346506, 9753427) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 157 68 68 33 80 135 0 = 863363 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 157 68 68 33 80 55 863363 = 7008457 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 157 68 68 33 55 0 7008457 = 10083004 := by decide +kernel
private theorem hTR_o4 : triRankFastB 157 214 68 68 33 = 10083004 := by
  apply triRankFastB_of_chunk
  rw [show 214 + 1 = 80 + 135 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 135 = 80 + 55 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 214 68 68 33 282 4 34 cML_o4 rIL_o4 1224 40 310 0 0 = (1145151, 9169578) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 214 68 68 33 282 4 34 cML_o4 rIL_o4 1224 40 270 1145151 9169578 = (7460504, 89648239) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 214 68 68 33 282 4 34 cML_o4 rIL_o4 1224 40 230 7460504 89648239 = (14668206, 328531241) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 214 68 68 33 282 4 34 cML_o4 rIL_o4 1224 40 190 14668206 328531241 = (20014411, 704872648) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 214 68 68 33 282 4 34 cML_o4 rIL_o4 1224 40 150 20014411 704872648 = (23402251, 1076103488) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 214 68 68 33 282 4 34 cML_o4 rIL_o4 1224 40 110 23402251 1076103488 = (24864766, 1291137912) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 214 68 68 33 282 4 34 cML_o4 rIL_o4 1224 40 70 24864766 1291137912 = (25033590, 1321523763) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 214 68 68 33 282 4 34 cML_o4 rIL_o4 1224 40 30 25033590 1321523763 = (25033590, 1321523763) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 214 68 68 33 282 4 34 cML_o4 rIL_o4 1224 30 0 25033590 1321523763 = (25033590, 1321523763) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 214 68 68 33 282 4 = (25033590, 1321523763) := by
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
private theorem row_o4_ok : rowCheck win12.lo win12.hi 1 (win12.ones 4) = true := by
  change rowCheck 2961 3025 1 ⟨157, 214, 68, 68, 33, 4, 219244⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win12.o5: S=169, D=230, w=73, t=73, u=35, g=5, A=65678
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 738, 774, 809, 843, 876, 908, 939, 969, 998, 1026, 1053, 1079, 1104, 1128, 1151, 1173, 1194, 1214, 1233, 1251, 1268, 1284, 1299, 1313, 1326, 1338, 1349, 1359, 1368, 1376, 1383, 1389, 1394, 1398, 1401, 1403]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399]
private theorem hMF_o5 : cFastB 73 73 35 303 73 73 = 1404 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1404 = 37 := by decide +kernel
private theorem hML_o5 : buildCMid 73 73 35 303 (nmin (230 + 1) 73) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1404 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 230 73 73 35 = (273078, 36222966, 12905592) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 169 73 73 35 80 151 0 = 922235 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 169 73 73 35 80 71 922235 = 7631848 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 169 73 73 35 71 0 7631848 = 13403615 := by decide +kernel
private theorem hTR_o5 : triRankFastB 169 230 73 73 35 = 13403615 := by
  apply triRankFastB_of_chunk
  rw [show 230 + 1 = 80 + 151 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 151 = 80 + 71 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 230 73 73 35 303 5 37 cML_o5 rIL_o5 1404 40 336 0 0 = (1234401, 11115564) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 230 73 73 35 303 5 37 cML_o5 rIL_o5 1404 40 296 1234401 11115564 = (8385959, 105988696) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 230 73 73 35 303 5 37 cML_o5 rIL_o5 1404 40 256 8385959 105988696 = (17540276, 390363522) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 230 73 73 35 303 5 37 cML_o5 rIL_o5 1404 40 216 17540276 390363522 = (24620717, 866277896) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 230 73 73 35 303 5 37 cML_o5 rIL_o5 1404 40 176 24620717 866277896 = (29455717, 1381814856) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 230 73 73 35 303 5 37 cML_o5 rIL_o5 1404 40 136 29455717 1381814856 = (32047151, 1757845841) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 230 73 73 35 303 5 37 cML_o5 rIL_o5 1404 40 96 32047151 1757845841 = (32708531, 1877344551) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 230 73 73 35 303 5 37 cML_o5 rIL_o5 1404 40 56 32708531 1877344551 = (32714876, 1878713002) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 230 73 73 35 303 5 37 cML_o5 rIL_o5 1404 40 16 32714876 1878713002 = (32714876, 1878713002) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 230 73 73 35 303 5 37 cML_o5 rIL_o5 1404 16 0 32714876 1878713002 = (32714876, 1878713002) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 230 73 73 35 303 5 = (32714876, 1878713002) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 73 + 303 = 40 + 336 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 336 = 40 + 296 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 296 = 40 + 256 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 256 = 40 + 216 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 216 = 40 + 176 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 176 = 40 + 136 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 136 = 40 + 96 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 96 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  exact hPK_o5_9
private theorem row_o5_ok : rowCheck win12.lo win12.hi 1 (win12.ones 5) = true := by
  change rowCheck 2961 3025 1 ⟨169, 230, 73, 73, 35, 5, 65678⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win12.o6: S=179, D=244, w=78, t=78, u=38, g=6, A=326611
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 819, 858, 896, 933, 969, 1004, 1038, 1071, 1103, 1134, 1164, 1193, 1221, 1248, 1274, 1299, 1323, 1346, 1368, 1389, 1409, 1428, 1446, 1463, 1479, 1494, 1508, 1521, 1533, 1544, 1554, 1563, 1571, 1578, 1584, 1589, 1593, 1596, 1598]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577]
private theorem hMF_o6 : cFastB 78 78 38 322 78 78 = 1599 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1599 = 39 := by decide +kernel
private theorem hML_o6 : buildCMid 78 78 38 322 (nmin (244 + 1) 78) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1599 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 244 78 78 38 = (329394, 46396051, 16643172) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 179 78 78 38 80 165 0 = 983235 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 179 78 78 38 80 85 983235 = 8204160 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 179 78 78 38 80 5 8204160 = 17053795 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 179 78 78 38 5 0 17053795 = 17059955 := by decide +kernel
private theorem hTR_o6 : triRankFastB 179 244 78 78 38 = 17059955 := by
  apply triRankFastB_of_chunk
  rw [show 244 + 1 = 80 + 165 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 165 = 80 + 85 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 85 = 80 + 5 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  exact hTR_o6_3
private theorem hPK_o6_0 : pluckerChunk 244 78 78 38 322 6 39 cML_o6 rIL_o6 1599 40 360 0 0 = (1311751, 13121372) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 244 78 78 38 322 6 39 cML_o6 rIL_o6 1599 40 320 1311751 13121372 = (9108559, 122405922) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 244 78 78 38 322 6 39 cML_o6 rIL_o6 1599 40 280 9108559 122405922 = (20404330, 451544432) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 244 78 78 38 322 6 39 cML_o6 rIL_o6 1599 40 240 20404330 451544432 = (29422454, 1028252675) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 244 78 78 38 322 6 39 cML_o6 rIL_o6 1599 40 200 29422454 1028252675 = (35887474, 1696792215) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 244 78 78 38 322 6 39 cML_o6 rIL_o6 1599 40 160 35887474 1696792215 = (39794095, 2253167120) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 244 78 78 38 322 6 39 cML_o6 rIL_o6 1599 40 120 39794095 2253167120 = (41270750, 2518267949) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 244 78 78 38 322 6 39 cML_o6 rIL_o6 1599 40 80 41270750 2518267949 = (41387386, 2543115285) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 244 78 78 38 322 6 39 cML_o6 rIL_o6 1599 40 40 41387386 2543115285 = (41387386, 2543115285) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 244 78 78 38 322 6 39 cML_o6 rIL_o6 1599 40 0 41387386 2543115285 = (41387386, 2543115285) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 244 78 78 38 322 6 = (41387386, 2543115285) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 78 + 322 = 40 + 360 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 360 = 40 + 320 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 320 = 40 + 280 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 280 = 40 + 240 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 240 = 40 + 200 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 200 = 40 + 160 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 160 = 40 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 120 = 40 + 80 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 80 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  exact hPK_o6_9
private theorem row_o6_ok : rowCheck win12.lo win12.hi 1 (win12.ones 6) = true := by
  change rowCheck 2961 3025 1 ⟨179, 244, 78, 78, 38, 6, 326611⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win12.o7: S=190, D=258, w=83, t=83, u=40, g=7, A=171271
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 902, 943, 984, 1024, 1063, 1101, 1138, 1174, 1209, 1243, 1276, 1308, 1339, 1369, 1398, 1426, 1453, 1479, 1504, 1528, 1551, 1573, 1594, 1614, 1633, 1651, 1668, 1684, 1699, 1713, 1726, 1738, 1749, 1759, 1768, 1776, 1783, 1789, 1794, 1798, 1801, 1803]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765]
private theorem hMF_o7 : cFastB 83 83 40 341 83 83 = 1804 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1804 = 42 := by decide +kernel
private theorem hML_o7 : buildCMid 83 83 40 341 (nmin (258 + 1) 83) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1804 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 258 83 83 40 = (392370, 58485680, 21090400) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 190 83 83 40 80 179 0 = 1083149 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 190 83 83 40 80 99 1083149 = 8907229 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 190 83 83 40 80 19 8907229 = 21417744 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 190 83 83 40 19 0 21417744 = 21652489 := by decide +kernel
private theorem hTR_o7 : triRankFastB 190 258 83 83 40 = 21652489 := by
  apply triRankFastB_of_chunk
  rw [show 258 + 1 = 80 + 179 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 179 = 80 + 99 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 99 = 80 + 19 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 258 83 83 40 341 7 42 cML_o7 rIL_o7 1804 40 384 0 0 = (1389101, 15281880) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 258 83 83 40 341 7 42 cML_o7 rIL_o7 1804 40 344 1389101 15281880 = (9702691, 139910910) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 258 83 83 40 341 7 42 cML_o7 rIL_o7 1804 40 304 9702691 139910910 = (23361546, 516082211) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 258 83 83 40 341 7 42 cML_o7 rIL_o7 1804 40 264 23361546 516082211 = (34605722, 1199469113) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 258 83 83 40 341 7 42 cML_o7 rIL_o7 1804 40 224 34605722 1199469113 = (42980282, 2038104193) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 258 83 83 40 341 7 42 cML_o7 rIL_o7 1804 40 184 42980282 2038104193 = (48468442, 2803456073) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 258 83 83 40 341 7 42 cML_o7 rIL_o7 1804 40 144 48468442 2803456073 = (51105552, 3271619823) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 258 83 83 40 341 7 42 cML_o7 rIL_o7 1804 40 104 51105552 3271619823 = (51606592, 3378202978) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 258 83 83 40 341 7 42 cML_o7 rIL_o7 1804 40 64 51606592 3378202978 = (51606752, 3378243456) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 258 83 83 40 341 7 42 cML_o7 rIL_o7 1804 40 24 51606752 3378243456 = (51606752, 3378243456) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 258 83 83 40 341 7 42 cML_o7 rIL_o7 1804 24 0 51606752 3378243456 = (51606752, 3378243456) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 258 83 83 40 341 7 = (51606752, 3378243456) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 83 + 341 = 40 + 384 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 384 = 40 + 344 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 344 = 40 + 304 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 304 = 40 + 264 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 264 = 40 + 224 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 224 = 40 + 184 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 184 = 40 + 144 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 144 = 40 + 104 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 104 = 40 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 64 = 40 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  exact hPK_o7_10
private theorem row_o7_ok : rowCheck win12.lo win12.hi 1 (win12.ones 7) = true := by
  change rowCheck 2961 3025 1 ⟨190, 258, 83, 83, 40, 7, 171271⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win12.o8: S=202, D=275, w=87, t=87, u=42, g=8, A=396814
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 989, 1032, 1075, 1117, 1158, 1198, 1237, 1275, 1312, 1348, 1383, 1417, 1450, 1482, 1513, 1543, 1572, 1600, 1627, 1653, 1678, 1702, 1725, 1747, 1768, 1788, 1807, 1825, 1842, 1858, 1873, 1887, 1900, 1912, 1923, 1933, 1942, 1950, 1957, 1963, 1968, 1972, 1975, 1977]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962]
private theorem hMF_o8 : cFastB 87 87 42 362 87 87 = 1978 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1978 = 44 := by decide +kernel
private theorem hML_o8 : buildCMid 87 87 42 362 (nmin (275 + 1) 87) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1978 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 275 87 87 42 = (459885, 72910069, 25930118) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 202 87 87 42 80 196 0 = 1058521 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 202 87 87 42 80 116 1058521 = 9029865 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 202 87 87 42 80 36 9029865 = 25476819 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 202 87 87 42 36 0 25476819 = 26959446 := by decide +kernel
private theorem hTR_o8 : triRankFastB 202 275 87 87 42 = 26959446 := by
  apply triRankFastB_of_chunk
  rw [show 275 + 1 = 80 + 196 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 196 = 80 + 116 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 116 = 80 + 36 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 275 87 87 42 362 8 44 cML_o8 rIL_o8 1978 40 409 0 0 = (1484301, 17810805) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 275 87 87 42 362 8 44 cML_o8 rIL_o8 1978 40 369 1484301 17810805 = (10424291, 160653425) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 275 87 87 42 362 8 44 cML_o8 rIL_o8 1978 40 329 10424291 160653425 = (26472950, 591885465) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 275 87 87 42 362 8 44 cML_o8 rIL_o8 1978 40 289 26472950 591885465 = (40163345, 1395710015) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 275 87 87 42 362 8 44 cML_o8 rIL_o8 1978 40 249 40163345 1395710015 = (50722305, 2429732395) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 275 87 87 42 362 8 44 cML_o8 rIL_o8 1978 40 209 50722305 2429732395 = (58116465, 3446063575) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 275 87 87 42 362 8 44 cML_o8 rIL_o8 1978 40 169 58116465 3446063575 = (62347595, 4191870498) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 275 87 87 42 362 8 44 cML_o8 rIL_o8 1978 40 129 62347595 4191870498 = (63740355, 4488891062) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 275 87 87 42 362 8 44 cML_o8 rIL_o8 1978 40 89 63740355 4488891062 = (63810051, 4506162488) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 275 87 87 42 362 8 44 cML_o8 rIL_o8 1978 40 49 63810051 4506162488 = (63810051, 4506162488) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 275 87 87 42 362 8 44 cML_o8 rIL_o8 1978 40 9 63810051 4506162488 = (63810051, 4506162488) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 275 87 87 42 362 8 44 cML_o8 rIL_o8 1978 9 0 63810051 4506162488 = (63810051, 4506162488) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 275 87 87 42 362 8 = (63810051, 4506162488) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 87 + 362 = 40 + 409 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 409 = 40 + 369 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 369 = 40 + 329 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 329 = 40 + 289 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 289 = 40 + 249 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 249 = 40 + 209 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 209 = 40 + 169 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 169 = 40 + 129 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 129 = 40 + 89 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 89 = 40 + 49 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 49 = 40 + 9 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  exact hPK_o8_11
private theorem row_o8_ok : rowCheck win12.lo win12.hi 1 (win12.ones 8) = true := by
  change rowCheck 2961 3025 1 ⟨202, 275, 87, 87, 42, 8, 396814⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win12.o9: S=154, D=209, w=68, t=68, u=32, g=1, A=793
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 725, 756, 786, 815, 843, 870, 896, 921, 945, 968, 990, 1011, 1031, 1050, 1068, 1085, 1101, 1116, 1130, 1143, 1155, 1166, 1176, 1185, 1193, 1200, 1206, 1211, 1215, 1218, 1220]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187]
private theorem hMF_o9 : cFastB 68 68 32 277 68 68 = 1221 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1221 = 34 := by decide +kernel
private theorem hML_o9 : buildCMid 68 68 32 277 (nmin (209 + 1) 68) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1221 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 209 68 68 32 = (214896, 25984915, 9441718) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 154 68 68 32 80 130 0 = 929079 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 154 68 68 32 80 50 929079 = 7174818 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 154 68 68 32 50 0 7174818 = 9611282 := by decide +kernel
private theorem hTR_o9 : triRankFastB 154 209 68 68 32 = 9611282 := by
  apply triRankFastB_of_chunk
  rw [show 209 + 1 = 80 + 130 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 130 = 80 + 50 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 209 68 68 32 277 1 34 cML_o9 rIL_o9 1221 40 305 0 0 = (1133251, 5674947) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 209 68 68 32 277 1 34 cML_o9 rIL_o9 1221 40 265 1133251 5674947 = (7375673, 65441992) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 209 68 68 32 277 1 34 cML_o9 rIL_o9 1221 40 225 7375673 65441992 = (14613976, 263043361) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 209 68 68 32 277 1 34 cML_o9 rIL_o9 1221 40 185 14613976 263043361 = (20071521, 605722307) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 209 68 68 32 277 1 34 cML_o9 rIL_o9 1221 40 145 20071521 605722307 = (23576341, 963008687) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 209 68 68 32 277 1 34 cML_o9 rIL_o9 1221 40 105 23576341 963008687 = (25157137, 1183496796) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 209 68 68 32 277 1 34 cML_o9 rIL_o9 1221 40 65 25157137 1183496796 = (25375281, 1221151156) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 209 68 68 32 277 1 34 cML_o9 rIL_o9 1221 40 25 25375281 1221151156 = (25375281, 1221151156) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 209 68 68 32 277 1 34 cML_o9 rIL_o9 1221 25 0 25375281 1221151156 = (25375281, 1221151156) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 209 68 68 32 277 1 = (25375281, 1221151156) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 68 + 277 = 40 + 305 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 305 = 40 + 265 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 265 = 40 + 225 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 225 = 40 + 185 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 185 = 40 + 145 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 145 = 40 + 105 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 105 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  exact hPK_o9_8
private theorem row_o9_ok : rowCheck win12.lo win12.hi 1 (win12.ones 9) = true := by
  change rowCheck 2961 3025 1 ⟨154, 209, 68, 68, 32, 1, 793⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win12.h0: S=37, D=50, w=15, t=15, u=7, g=1, A=76
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 51, 57, 62, 66, 69, 71]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69]
private theorem hMF_h0 : cFastB 15 15 7 65 15 15 = 72 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 72 = 8 := by decide +kernel
private theorem hML_h0 : buildCMid 15 15 7 65 (nmin (50 + 1) 15) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 72 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 50 15 15 7 = (3132, 89616, 29940) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 37 15 15 7 51 0 0 = 34955 := by decide +kernel
private theorem hTR_h0 : triRankFastB 37 50 15 15 7 = 34955 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 50 15 15 7 65 1 8 cML_h0 rIL_h0 72 40 40 0 0 = (70104, 691882) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 50 15 15 7 65 1 8 cML_h0 rIL_h0 72 40 0 70104 691882 = (82199, 1077897) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 50 15 15 7 65 1 = (82199, 1077897) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 15 + 65 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  exact hPK_h0_1
private theorem row_h0_ok : rowCheck win12.lo win12.hi 2 (win12.h0) = true := by
  change rowCheck 2961 3025 2 ⟨37, 50, 15, 15, 7, 1, 76⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win12.h1: S=122, D=166, w=53, t=53, u=25, g=16, A=169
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
private theorem row_h1_ok : rowCheck win12.lo win12.hi 2 (win12.h1) = true := by
  change rowCheck 2961 3025 2 ⟨122, 166, 53, 53, 25, 16, 169⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win12_ok : windowCheck win12 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
