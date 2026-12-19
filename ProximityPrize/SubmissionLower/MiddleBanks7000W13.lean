import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win13.o0: S=108, D=147, w=47, t=47, u=21, g=0, A=32769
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
private theorem row_o0_ok : rowCheck win13.lo win13.hi 1 (win13.ones 0) = true := by
  change rowCheck 2881 2920 1 ⟨108, 147, 47, 47, 21, 0, 32769⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win13.o1: S=121, D=165, w=52, t=52, u=24, g=1, A=51029
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 449, 472, 494, 515, 535, 554, 572, 589, 605, 620, 634, 647, 659, 670, 680, 689, 697, 704, 710, 715, 719, 722, 724]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699]
private theorem hMF_o1 : cFastB 52 52 24 217 52 52 = 725 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 725 = 26 := by decide +kernel
private theorem hML_o1 : buildCMid 52 52 24 217 (nmin (165 + 1) 52) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 725 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 165 52 52 24 = (101500, 9649025, 3404550) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 121 52 52 24 80 86 0 = 674849 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 121 52 52 24 80 6 674849 = 3563354 := by decide +kernel
private theorem hTR_o1_2 : triRankChunk 121 52 52 24 6 0 3563354 = 3569920 := by decide +kernel
private theorem hTR_o1 : triRankFastB 121 165 52 52 24 = 3569920 := by
  apply triRankFastB_of_chunk
  rw [show 165 + 1 = 80 + 86 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  rw [show 86 = 80 + 6 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_1]
  exact hTR_o1_2
private theorem hPK_o1_0 : pluckerChunk 165 52 52 24 217 1 26 cML_o1 rIL_o1 725 40 229 0 0 = (871451, 4373031) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 165 52 52 24 217 1 26 cML_o1 rIL_o1 725 40 189 871451 4373031 = (4341244, 48080620) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 165 52 52 24 217 1 26 cML_o1 rIL_o1 725 40 149 4341244 48080620 = (7152633, 164958623) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 165 52 52 24 217 1 26 cML_o1 rIL_o1 725 40 109 7152633 164958623 = (8809133, 297864123) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 165 52 52 24 217 1 26 cML_o1 rIL_o1 725 40 69 8809133 297864123 = (9351704, 360869039) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 165 52 52 24 217 1 26 cML_o1 rIL_o1 725 40 29 9351704 360869039 = (9365683, 362931189) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 165 52 52 24 217 1 26 cML_o1 rIL_o1 725 29 0 9365683 362931189 = (9365683, 362931189) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 165 52 52 24 217 1 = (9365683, 362931189) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 52 + 217 = 40 + 229 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 229 = 40 + 189 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 189 = 40 + 149 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 149 = 40 + 109 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 109 = 40 + 69 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 69 = 40 + 29 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win13.lo win13.hi 1 (win13.ones 1) = true := by
  change rowCheck 2881 2920 1 ⟨121, 165, 52, 52, 24, 1, 51029⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win13.o2: S=133, D=181, w=57, t=57, u=27, g=2, A=796400
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 517, 543, 568, 592, 615, 637, 658, 678, 697, 715, 732, 748, 763, 777, 790, 802, 813, 823, 832, 840, 847, 853, 858, 862, 865, 867]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861]
private theorem hMF_o2 : cFastB 57 57 27 238 57 57 = 868 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 868 = 29 := by decide +kernel
private theorem hML_o2 : buildCMid 57 57 27 238 (nmin (181 + 1) 57) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 868 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 181 57 57 27 = (133238, 13893642, 4909030) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 133 57 57 27 80 102 0 = 736766 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 133 57 57 27 80 22 736766 = 4924579 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 133 57 57 27 22 0 4924579 = 5161893 := by decide +kernel
private theorem hTR_o2 : triRankFastB 133 181 57 57 27 = 5161893 := by
  apply triRankFastB_of_chunk
  rw [show 181 + 1 = 80 + 102 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 102 = 80 + 22 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 181 57 57 27 238 2 29 cML_o2 rIL_o2 868 40 255 0 0 = (960701, 5777567) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 181 57 57 27 238 2 29 cML_o2 rIL_o2 868 40 215 960701 5777567 = (5330624, 60409611) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 181 57 57 27 238 2 29 cML_o2 rIL_o2 868 40 175 5330624 60409611 = (9267642, 213636740) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 181 57 57 27 238 2 29 cML_o2 rIL_o2 868 40 135 9267642 213636740 = (11832082, 412570500) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 181 57 57 27 238 2 29 cML_o2 rIL_o2 868 40 95 11832082 412570500 = (13015032, 548938349) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 181 57 57 27 238 2 29 cML_o2 rIL_o2 868 40 55 13015032 548938349 = (13170735, 571933732) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 181 57 57 27 238 2 29 cML_o2 rIL_o2 868 40 15 13170735 571933732 = (13170735, 571933732) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 181 57 57 27 238 2 29 cML_o2 rIL_o2 868 15 0 13170735 571933732 = (13170735, 571933732) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 181 57 57 27 238 2 = (13170735, 571933732) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 57 + 238 = 40 + 255 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 255 = 40 + 215 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 215 = 40 + 175 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 175 = 40 + 135 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 135 = 40 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 95 = 40 + 55 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 55 = 40 + 15 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  exact hPK_o2_7
private theorem row_o2_ok : rowCheck win13.lo win13.hi 1 (win13.ones 2) = true := by
  change rowCheck 2881 2920 1 ⟨133, 181, 57, 57, 27, 2, 796400⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win13.o3: S=146, D=199, w=62, t=62, u=29, g=3, A=214526
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 614, 642, 669, 695, 720, 744, 767, 789, 810, 830, 849, 867, 884, 900, 915, 929, 942, 954, 965, 975, 984, 992, 999, 1005, 1010, 1014, 1017, 1019]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006]
private theorem hMF_o3 : cFastB 62 62 29 261 62 62 = 1020 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 1020 = 31 := by decide +kernel
private theorem hML_o3 : buildCMid 62 62 29 261 (nmin (199 + 1) 62) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 1020 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 199 62 62 29 = (172380, 19736405, 6909045) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 146 62 62 29 80 120 0 = 765137 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 146 62 62 29 80 40 765137 = 6014928 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 146 62 62 29 40 0 6014928 = 7325121 := by decide +kernel
private theorem hTR_o3 : triRankFastB 146 199 62 62 29 = 7325121 := by
  apply triRankFastB_of_chunk
  rw [show 199 + 1 = 80 + 120 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 120 = 80 + 40 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 199 62 62 29 261 3 31 cML_o3 rIL_o3 1020 40 283 0 0 = (1061851, 7443581) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 199 62 62 29 261 3 31 cML_o3 rIL_o3 1020 40 243 1061851 7443581 = (6416866, 75006102) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 199 62 62 29 261 3 31 cML_o3 rIL_o3 1020 40 203 6416866 75006102 = (11788370, 270751980) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 199 62 62 29 261 3 31 cML_o3 rIL_o3 1020 40 163 11788370 270751980 = (15567330, 553154860) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 199 62 62 29 261 3 31 cML_o3 rIL_o3 1020 40 123 15567330 553154860 = (17714306, 796788716) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 199 62 62 29 261 3 31 cML_o3 rIL_o3 1020 40 83 17714306 796788716 = (18351576, 891862745) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 199 62 62 29 261 3 31 cML_o3 rIL_o3 1020 40 43 18351576 891862745 = (18363917, 894108710) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 199 62 62 29 261 3 31 cML_o3 rIL_o3 1020 40 3 18363917 894108710 = (18363917, 894108710) := by decide +kernel
private theorem hPK_o3_8 : pluckerChunk 199 62 62 29 261 3 31 cML_o3 rIL_o3 1020 3 0 18363917 894108710 = (18363917, 894108710) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 199 62 62 29 261 3 = (18363917, 894108710) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 62 + 261 = 40 + 283 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 283 = 40 + 243 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 243 = 40 + 203 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 203 = 40 + 163 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 163 = 40 + 123 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 123 = 40 + 83 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 83 = 40 + 43 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  rw [show 43 = 40 + 3 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_7]
  exact hPK_o3_8
private theorem row_o3_ok : rowCheck win13.lo win13.hi 1 (win13.ones 3) = true := by
  change rowCheck 2881 2920 1 ⟨146, 199, 62, 62, 29, 3, 214526⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win13.o4: S=157, D=214, w=67, t=67, u=31, g=4, A=123968
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 624, 656, 688, 719, 749, 778, 806, 833, 859, 884, 908, 931, 953, 974, 994, 1013, 1031, 1048, 1064, 1079, 1093, 1106, 1118, 1129, 1139, 1148, 1156, 1163, 1169, 1174, 1178, 1181, 1183]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160]
private theorem hMF_o4 : cFastB 67 67 31 281 67 67 = 1184 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1184 = 34 := by decide +kernel
private theorem hML_o4 : buildCMid 67 67 31 281 (nmin (214 + 1) 67) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1184 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 214 67 67 31 = (214896, 26475424, 9303728) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 157 67 67 31 80 135 0 = 821430 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 157 67 67 31 80 55 821430 = 6769594 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 157 67 67 31 55 0 6769594 = 9806569 := by decide +kernel
private theorem hTR_o4 : triRankFastB 157 214 67 67 31 = 9806569 := by
  apply triRankFastB_of_chunk
  rw [show 214 + 1 = 80 + 135 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 135 = 80 + 55 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 214 67 67 31 281 4 34 cML_o4 rIL_o4 1184 40 308 0 0 = (1145151, 9169578) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 214 67 67 31 281 4 34 cML_o4 rIL_o4 1184 40 268 1145151 9169578 = (7378363, 89590029) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 214 67 67 31 281 4 34 cML_o4 rIL_o4 1184 40 228 7378363 89590029 = (14327654, 326524782) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 214 67 67 31 281 4 34 cML_o4 rIL_o4 1184 40 188 14327654 326524782 = (19463929, 694512259) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 214 67 67 31 281 4 34 cML_o4 rIL_o4 1184 40 148 19463929 694512259 = (22705809, 1053792059) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 214 67 67 31 281 4 34 cML_o4 rIL_o4 1184 40 108 22705809 1053792059 = (24086364, 1258432448) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 214 67 67 31 281 4 34 cML_o4 rIL_o4 1184 40 68 24086364 1258432448 = (24235689, 1285469502) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 214 67 67 31 281 4 34 cML_o4 rIL_o4 1184 40 28 24235689 1285469502 = (24235689, 1285469502) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 214 67 67 31 281 4 34 cML_o4 rIL_o4 1184 28 0 24235689 1285469502 = (24235689, 1285469502) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 214 67 67 31 281 4 = (24235689, 1285469502) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 67 + 281 = 40 + 308 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 308 = 40 + 268 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 268 = 40 + 228 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 228 = 40 + 188 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 188 = 40 + 148 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 148 = 40 + 108 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 108 = 40 + 68 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 68 = 40 + 28 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  exact hPK_o4_8
private theorem row_o4_ok : rowCheck win13.lo win13.hi 1 (win13.ones 4) = true := by
  change rowCheck 2881 2920 1 ⟨157, 214, 67, 67, 31, 4, 123968⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win13.o5: S=176, D=239, w=76, t=76, u=36, g=5, A=3769
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 740, 777, 814, 851, 887, 922, 956, 989, 1021, 1052, 1082, 1111, 1139, 1166, 1192, 1217, 1241, 1264, 1286, 1307, 1327, 1346, 1364, 1381, 1397, 1412, 1426, 1439, 1451, 1462, 1472, 1481, 1489, 1496, 1502, 1507, 1511, 1514, 1516]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437, 1476, 1515]
private theorem hMF_o5 : cFastB 76 76 36 315 76 76 = 1517 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1517 = 38 := by decide +kernel
private theorem hML_o5 : buildCMid 76 76 36 315 (nmin (239 + 1) 76) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1517 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 239 76 76 36 = (306434, 42248450, 15070914) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 176 76 76 36 80 160 0 = 971785 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 176 76 76 36 80 80 971785 = 8023003 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 176 76 76 36 80 0 8023003 = 15702057 := by decide +kernel
private theorem hTR_o5 : triRankFastB 176 239 76 76 36 = 15702057 := by
  apply triRankFastB_of_chunk
  rw [show 239 + 1 = 80 + 160 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 160 = 80 + 80 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 239 76 76 36 315 5 38 cML_o5 rIL_o5 1517 40 351 0 0 = (1287951, 11596065) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 239 76 76 36 315 5 38 cML_o5 rIL_o5 1517 40 311 1287951 11596065 = (8889117, 111047641) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 239 76 76 36 315 5 38 cML_o5 rIL_o5 1517 40 271 8889117 111047641 = (19371540, 414517748) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 239 76 76 36 315 5 38 cML_o5 rIL_o5 1517 40 231 19371540 414517748 = (27680406, 945923508) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 239 76 76 36 315 5 38 cML_o5 rIL_o5 1517 40 191 27680406 945923508 = (33565906, 1554486808) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 239 76 76 36 315 5 38 cML_o5 rIL_o5 1517 40 151 33565906 1554486808 = (37024287, 2046521073) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 239 76 76 36 315 5 38 cML_o5 rIL_o5 1517 40 111 37024287 2046521073 = (38223217, 2261127025) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 239 76 76 36 315 5 38 cML_o5 rIL_o5 1517 40 71 38223217 2261127025 = (38288777, 2275049497) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 239 76 76 36 315 5 38 cML_o5 rIL_o5 1517 40 31 38288777 2275049497 = (38288777, 2275049497) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 239 76 76 36 315 5 38 cML_o5 rIL_o5 1517 31 0 38288777 2275049497 = (38288777, 2275049497) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 239 76 76 36 315 5 = (38288777, 2275049497) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 76 + 315 = 40 + 351 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 351 = 40 + 311 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 311 = 40 + 271 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 271 = 40 + 231 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 231 = 40 + 191 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 191 = 40 + 151 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 151 = 40 + 111 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 111 = 40 + 71 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 71 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  exact hPK_o5_9
private theorem row_o5_ok : rowCheck win13.lo win13.hi 1 (win13.ones 5) = true := by
  change rowCheck 2881 2920 1 ⟨176, 239, 76, 76, 36, 5, 3769⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win13.o6: S=193, D=262, w=84, t=84, u=37, g=6, A=2875
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 779, 817, 855, 893, 931, 969, 1007, 1045, 1083, 1121, 1158, 1194, 1229, 1263, 1296, 1328, 1359, 1389, 1418, 1446, 1473, 1499, 1524, 1548, 1571, 1593, 1614, 1634, 1653, 1671, 1688, 1704, 1719, 1733, 1746, 1758, 1769, 1779, 1788, 1796, 1803, 1809, 1814, 1818, 1821, 1823]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659, 1701, 1743, 1786]
private theorem hMF_o6 : cFastB 84 84 37 346 84 84 = 1824 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1824 = 42 := by decide +kernel
private theorem hML_o6 : buildCMid 84 84 37 346 (nmin (262 + 1) 84) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1824 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 262 84 84 37 = (403104, 60987112, 21798681) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 193 84 84 37 80 183 0 = 1073190 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 193 84 84 37 80 103 1073190 = 8872090 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 193 84 84 37 80 23 8872090 = 22213780 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 193 84 84 37 23 0 22213780 = 22619730 := by decide +kernel
private theorem hTR_o6 : triRankFastB 193 262 84 84 37 = 22619730 := by
  apply triRankFastB_of_chunk
  rw [show 262 + 1 = 80 + 183 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 183 = 80 + 103 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 103 = 80 + 23 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  exact hTR_o6_3
private theorem hPK_o6_0 : pluckerChunk 262 84 84 37 346 6 42 cML_o6 rIL_o6 1824 40 390 0 0 = (1418851, 14189474) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 262 84 84 37 346 6 42 cML_o6 rIL_o6 1824 40 350 1418851 14189474 = (9925280, 133205604) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 262 84 84 37 346 6 42 cML_o6 rIL_o6 1824 40 310 9925280 133205604 = (24091572, 500259087) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 262 84 84 37 346 6 42 cML_o6 rIL_o6 1824 40 270 24091572 500259087 = (35923830, 1186286686) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 262 84 84 37 346 6 42 cML_o6 rIL_o6 1824 40 230 35923830 1186286686 = (44865150, 2055305246) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 262 84 84 37 346 6 42 cML_o6 rIL_o6 1824 40 190 44865150 2055305246 = (50888070, 2877927006) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 262 84 84 37 346 6 42 cML_o6 rIL_o6 1824 40 150 50888070 2877927006 = (54009450, 3423991912) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 262 84 84 37 346 6 42 cML_o6 rIL_o6 1824 40 110 54009450 3423991912 = (54772160, 3584894847) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 262 84 84 37 346 6 42 cML_o6 rIL_o6 1824 40 70 54772160 3584894847 = (54778900, 3586561884) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 262 84 84 37 346 6 42 cML_o6 rIL_o6 1824 40 30 54778900 3586561884 = (54778900, 3586561884) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 262 84 84 37 346 6 42 cML_o6 rIL_o6 1824 30 0 54778900 3586561884 = (54778900, 3586561884) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 262 84 84 37 346 6 = (54778900, 3586561884) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 84 + 346 = 40 + 390 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 390 = 40 + 350 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 350 = 40 + 310 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 310 = 40 + 270 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 270 = 40 + 230 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 230 = 40 + 190 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 190 = 40 + 150 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 150 = 40 + 110 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 110 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  exact hPK_o6_10
private theorem row_o6_ok : rowCheck win13.lo win13.hi 1 (win13.ones 6) = true := by
  change rowCheck 2881 2920 1 ⟨193, 262, 84, 84, 37, 6, 2875⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win13.o7: S=206, D=285, w=88, t=88, u=41, g=7, A=6648
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 945, 987, 1029, 1071, 1113, 1155, 1196, 1236, 1275, 1313, 1350, 1386, 1421, 1455, 1488, 1520, 1551, 1581, 1610, 1638, 1665, 1691, 1716, 1740, 1763, 1785, 1806, 1826, 1845, 1863, 1880, 1896, 1911, 1925, 1938, 1950, 1961, 1971, 1980, 1988, 1995, 2001, 2006, 2010, 2013, 2015]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852, 1896, 1941, 1986]
private theorem hMF_o7 : cFastB 88 88 41 373 88 88 = 2016 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 2016 = 44 := by decide +kernel
private theorem hML_o7 : buildCMid 88 88 41 373 (nmin (285 + 1) 88) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 2016 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 285 88 88 41 = (487872, 79913400, 27798134) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 206 88 88 41 80 206 0 = 867151 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 206 88 88 41 80 126 867151 = 8230959 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 206 88 88 41 80 46 8230959 = 25682015 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 206 88 88 41 46 0 25682015 = 28658016 := by decide +kernel
private theorem hTR_o7 : triRankFastB 206 285 88 88 41 = 28658016 := by
  apply triRankFastB_of_chunk
  rw [show 285 + 1 = 80 + 206 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 206 = 80 + 126 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 126 = 80 + 46 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 285 88 88 41 373 7 44 cML_o7 rIL_o7 2016 40 421 0 0 = (1549751, 17044683) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 285 88 88 41 373 7 44 cML_o7 rIL_o7 2016 40 381 1549751 17044683 = (10920391, 157322913) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 285 88 88 41 373 7 44 cML_o7 rIL_o7 2016 40 341 10920391 157322913 = (28112348, 590461242) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 285 88 88 41 373 7 44 cML_o7 rIL_o7 2016 40 301 28112348 590461242 = (43070635, 1425329081) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 285 88 88 41 373 7 44 cML_o7 rIL_o7 2016 40 261 43070635 1425329081 = (54854755, 2542523841) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 285 88 88 41 373 7 44 cML_o7 rIL_o7 2016 40 221 54854755 2542523841 = (63413275, 3692829001) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 285 88 88 41 373 7 44 cML_o7 rIL_o7 2016 40 181 63413275 3692829001 = (68746196, 4618196757) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 285 88 88 41 373 7 44 cML_o7 rIL_o7 2016 40 141 68746196 4618196757 = (70989091, 5091802607) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 285 88 88 41 373 7 44 cML_o7 rIL_o7 2016 40 101 70989091 5091802607 = (71276850, 5162528938) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 285 88 88 41 373 7 44 cML_o7 rIL_o7 2016 40 61 71276850 5162528938 = (71276850, 5162528938) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 285 88 88 41 373 7 44 cML_o7 rIL_o7 2016 40 21 71276850 5162528938 = (71276850, 5162528938) := by decide +kernel
private theorem hPK_o7_11 : pluckerChunk 285 88 88 41 373 7 44 cML_o7 rIL_o7 2016 21 0 71276850 5162528938 = (71276850, 5162528938) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 285 88 88 41 373 7 = (71276850, 5162528938) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 88 + 373 = 40 + 421 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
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
private theorem row_o7_ok : rowCheck win13.lo win13.hi 1 (win13.ones 7) = true := by
  change rowCheck 2881 2920 1 ⟨206, 285, 88, 88, 41, 7, 6648⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win13.o8: S=209, D=288, w=96, t=96, u=43, g=8, A=16409
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1034, 1078, 1122, 1166, 1210, 1254, 1298, 1342, 1386, 1430, 1473, 1515, 1556, 1596, 1635, 1673, 1710, 1746, 1781, 1815, 1848, 1880, 1911, 1941, 1970, 1998, 2025, 2051, 2076, 2100, 2123, 2145, 2166, 2186, 2205, 2223, 2240, 2256, 2271, 2285, 2298, 2310, 2321, 2331, 2340, 2348, 2355, 2361, 2366, 2370, 2373, 2375]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101, 2148, 2196, 2244, 2293, 2342]
private theorem hMF_o8 : cFastB 96 96 43 384 96 96 = 2376 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 2376 = 48 := by decide +kernel
private theorem hML_o8 : buildCMid 96 96 43 384 (nmin (288 + 1) 96) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 2376 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 288 96 96 43 = (572616, 95719338, 35416722) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 209 96 96 43 80 209 0 = 1208331 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 209 96 96 43 80 129 1208331 = 10070049 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 209 96 96 43 80 49 10070049 = 30241595 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 209 96 96 43 49 0 30241595 = 33838650 := by decide +kernel
private theorem hTR_o8 : triRankFastB 209 288 96 96 43 = 33838650 := by
  apply triRankFastB_of_chunk
  rw [show 288 + 1 = 80 + 209 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 209 = 80 + 129 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 129 = 80 + 49 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 288 96 96 43 384 8 48 cML_o8 rIL_o8 2376 40 440 0 0 = (1561651, 18736912) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 288 96 96 43 384 8 48 cML_o8 rIL_o8 2376 40 400 1561651 18736912 = (11010591, 169623282) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 288 96 96 43 384 8 48 cML_o8 rIL_o8 2376 40 360 11010591 169623282 = (30513222, 632637616) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 288 96 96 43 384 8 48 cML_o8 rIL_o8 2376 40 320 30513222 632637616 = (48584388, 1542744596) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 288 96 96 43 384 8 48 cML_o8 rIL_o8 2376 40 280 48584388 1542744596 = (63014346, 2814835208) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 288 96 96 43 384 8 48 cML_o8 rIL_o8 2376 40 240 63014346 2814835208 = (73643186, 4173050168) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 288 96 96 43 384 8 48 cML_o8 rIL_o8 2376 40 200 73643186 4173050168 = (80470426, 5313322728) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 288 96 96 43 384 8 48 cML_o8 rIL_o8 2376 40 160 80470426 5313322728 = (83615146, 5958209351) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 288 96 96 43 384 8 48 cML_o8 rIL_o8 2376 40 120 83615146 5958209351 = (84191676, 6097154712) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 288 96 96 43 384 8 48 cML_o8 rIL_o8 2376 40 80 84191676 6097154712 = (84191827, 6097197456) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 288 96 96 43 384 8 48 cML_o8 rIL_o8 2376 40 40 84191827 6097197456 = (84191827, 6097197456) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 288 96 96 43 384 8 48 cML_o8 rIL_o8 2376 40 0 84191827 6097197456 = (84191827, 6097197456) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 288 96 96 43 384 8 = (84191827, 6097197456) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 96 + 384 = 40 + 440 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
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
private theorem row_o8_ok : rowCheck win13.lo win13.hi 1 (win13.ones 8) = true := by
  change rowCheck 2881 2920 1 ⟨209, 288, 96, 96, 43, 8, 16409⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win13.o9: S=172, D=236, w=72, t=72, u=31, g=1, A=786
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 624, 656, 688, 720, 752, 784, 816, 848, 879, 909, 938, 966, 993, 1019, 1044, 1068, 1091, 1113, 1134, 1154, 1173, 1191, 1208, 1224, 1239, 1253, 1266, 1278, 1289, 1299, 1308, 1316, 1323, 1329, 1334, 1338, 1341, 1343]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222, 1257, 1293, 1329]
private theorem hMF_o9 : cFastB 72 72 31 308 72 72 = 1344 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1344 = 36 := by decide +kernel
private theorem hML_o9 : buildCMid 72 72 31 308 (nmin (236 + 1) 72) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1344 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 236 72 72 31 = (270144, 36583568, 12503728) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 172 72 72 31 80 157 0 = 769841 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 172 72 72 31 80 77 769841 = 6894455 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 172 72 72 31 77 0 6894455 = 13442535 := by decide +kernel
private theorem hTR_o9 : triRankFastB 172 236 72 72 31 = 13442535 := by
  apply triRankFastB_of_chunk
  rw [show 236 + 1 = 80 + 157 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 157 = 80 + 77 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 236 72 72 31 308 1 36 cML_o9 rIL_o9 1344 40 340 0 0 = (1293901, 6473850) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 236 72 72 31 308 1 36 cML_o9 rIL_o9 1344 40 300 1293901 6473850 = (8733503, 75625754) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 236 72 72 31 308 1 36 cML_o9 rIL_o9 1344 40 260 8733503 75625754 = (18180474, 311960381) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 236 72 72 31 308 1 36 cML_o9 rIL_o9 1344 40 220 18180474 311960381 = (25758079, 758364890) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 236 72 72 31 308 1 36 cML_o9 rIL_o9 1344 40 180 25758079 758364890 = (31190359, 1292475250) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 236 72 72 31 308 1 36 cML_o9 rIL_o9 1344 40 140 31190359 1292475250 = (34472273, 1742927050) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 236 72 72 31 308 1 36 cML_o9 rIL_o9 1344 40 100 34472273 1742927050 = (35711013, 1958604902) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 236 72 72 31 308 1 36 cML_o9 rIL_o9 1344 40 60 35711013 1958604902 = (35802624, 1977567431) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 236 72 72 31 308 1 36 cML_o9 rIL_o9 1344 40 20 35802624 1977567431 = (35802624, 1977567431) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 236 72 72 31 308 1 36 cML_o9 rIL_o9 1344 20 0 35802624 1977567431 = (35802624, 1977567431) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 236 72 72 31 308 1 = (35802624, 1977567431) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 72 + 308 = 40 + 340 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 340 = 40 + 300 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 300 = 40 + 260 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 260 = 40 + 220 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 220 = 40 + 180 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 180 = 40 + 140 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 140 = 40 + 100 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 100 = 40 + 60 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  rw [show 60 = 40 + 20 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_8]
  exact hPK_o9_9
private theorem row_o9_ok : rowCheck win13.lo win13.hi 1 (win13.ones 9) = true := by
  change rowCheck 2881 2920 1 ⟨172, 236, 72, 72, 31, 1, 786⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win13.h0: S=39, D=53, w=16, t=16, u=7, g=1, A=71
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
private theorem row_h0_ok : rowCheck win13.lo win13.hi 2 (win13.h0) = true := by
  change rowCheck 2881 2920 2 ⟨39, 53, 16, 16, 7, 1, 71⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win13.h1: S=122, D=166, w=53, t=53, u=25, g=16, A=169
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
private theorem row_h1_ok : rowCheck win13.lo win13.hi 2 (win13.h1) = true := by
  change rowCheck 2881 2920 2 ⟨122, 166, 53, 53, 25, 16, 169⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win13_ok : windowCheck win13 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
