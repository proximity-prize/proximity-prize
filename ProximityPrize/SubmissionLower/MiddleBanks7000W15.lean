import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win15.o0: S=108, D=147, w=47, t=47, u=21, g=0, A=36636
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
  change rowCheck 3156 3220 1 ⟨108, 147, 47, 47, 21, 0, 36636⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win15.o1: S=122, D=166, w=53, t=53, u=24, g=1, A=44255
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 474, 497, 519, 540, 560, 579, 597, 614, 630, 645, 659, 672, 684, 695, 705, 714, 722, 729, 735, 740, 744, 747, 749]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726]
private theorem hMF_o1 : cFastB 53 53 24 219 53 53 = 750 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 750 = 27 := by decide +kernel
private theorem hML_o1 : buildCMid 53 53 24 219 (nmin (166 + 1) 53) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 750 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 166 53 53 24 = (105375, 10094750, 3596450) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 122 53 53 24 80 87 0 = 706242 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 122 53 53 24 80 7 706242 = 3729346 := by decide +kernel
private theorem hTR_o1_2 : triRankChunk 122 53 53 24 7 0 3729346 = 3739216 := by decide +kernel
private theorem hTR_o1 : triRankFastB 122 166 53 53 24 = 3739216 := by
  apply triRankFastB_of_chunk
  rw [show 166 + 1 = 80 + 87 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  rw [show 87 = 80 + 7 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_1]
  exact hTR_o1_2
private theorem hPK_o1_0 : pluckerChunk 166 53 53 24 219 1 27 cML_o1 rIL_o1 750 40 232 0 0 = (877401, 4402620) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 166 53 53 24 219 1 27 cML_o1 rIL_o1 750 40 192 877401 4402620 = (4459340, 48535410) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 166 53 53 24 219 1 27 cML_o1 rIL_o1 750 40 152 4459340 48535410 = (7414106, 168410380) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 166 53 53 24 219 1 27 cML_o1 rIL_o1 750 40 112 7414106 168410380 = (9176066, 307937640) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 166 53 53 24 219 1 27 cML_o1 rIL_o1 750 40 72 9176066 307937640 = (9779455, 377525677) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 166 53 53 24 219 1 27 cML_o1 rIL_o1 750 40 32 9779455 377525677 = (9799735, 380500186) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 166 53 53 24 219 1 27 cML_o1 rIL_o1 750 32 0 9799735 380500186 = (9799735, 380500186) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 166 53 53 24 219 1 = (9799735, 380500186) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 53 + 219 = 40 + 232 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 232 = 40 + 192 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 192 = 40 + 152 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 152 = 40 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 112 = 40 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 72 = 40 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win15.lo win15.hi 1 (win15.ones 1) = true := by
  change rowCheck 3156 3220 1 ⟨122, 166, 53, 53, 24, 1, 44255⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win15.o2: S=135, D=183, w=59, t=59, u=28, g=2, A=83036
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 550, 577, 603, 628, 652, 675, 697, 718, 738, 757, 775, 792, 808, 823, 837, 850, 862, 873, 883, 892, 900, 907, 913, 918, 922, 925, 927]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891, 921]
private theorem hMF_o2 : cFastB 59 59 28 242 59 59 = 928 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 928 = 30 := by decide +kernel
private theorem hML_o2 : buildCMid 59 59 28 242 (nmin (183 + 1) 59) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 928 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 183 59 59 28 = (143376, 15161664, 5465514) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 135 59 59 28 80 104 0 = 808717 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 135 59 59 28 80 24 808717 = 5338143 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 135 59 59 28 24 0 5338143 = 5644293 := by decide +kernel
private theorem hTR_o2 : triRankFastB 135 183 59 59 28 = 5644293 := by
  apply triRankFastB_of_chunk
  rw [show 183 + 1 = 80 + 104 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 104 = 80 + 24 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 183 59 59 28 242 2 30 cML_o2 rIL_o2 928 40 261 0 0 = (972601, 5848645) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 183 59 59 28 242 2 30 cML_o2 rIL_o2 928 40 221 972601 5848645 = (5585177, 61396804) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 183 59 59 28 242 2 30 cML_o2 rIL_o2 928 40 181 5585177 61396804 = (9908143, 221091340) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 183 59 59 28 242 2 30 cML_o2 rIL_o2 928 40 141 9908143 221091340 = (12772983, 436883460) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 183 59 59 28 242 2 30 cML_o2 rIL_o2 928 40 101 12772983 436883460 = (14158108, 593762822) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 183 59 59 28 242 2 30 cML_o2 rIL_o2 928 40 61 14158108 593762822 = (14381225, 626409245) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 183 59 59 28 242 2 30 cML_o2 rIL_o2 928 40 21 14381225 626409245 = (14381225, 626409245) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 183 59 59 28 242 2 30 cML_o2 rIL_o2 928 21 0 14381225 626409245 = (14381225, 626409245) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 183 59 59 28 242 2 = (14381225, 626409245) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 59 + 242 = 40 + 261 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 261 = 40 + 221 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 221 = 40 + 181 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 181 = 40 + 141 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 141 = 40 + 101 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 101 = 40 + 61 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 61 = 40 + 21 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  exact hPK_o2_7
private theorem row_o2_ok : rowCheck win15.lo win15.hi 1 (win15.ones 2) = true := by
  change rowCheck 3156 3220 1 ⟨135, 183, 59, 59, 28, 2, 83036⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win15.o3: S=149, D=202, w=64, t=64, u=31, g=3, A=252656
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 623, 653, 682, 710, 737, 763, 788, 812, 835, 857, 878, 898, 917, 935, 952, 968, 983, 997, 1010, 1022, 1033, 1043, 1052, 1060, 1067, 1073, 1078, 1082, 1085, 1087]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071]
private theorem hMF_o3 : cFastB 64 64 31 266 64 64 = 1088 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 1088 = 32 := by decide +kernel
private theorem hML_o3 : buildCMid 64 64 31 266 (nmin (202 + 1) 64) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 1088 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 202 64 64 31 = (186048, 21668880, 7706832) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 149 64 64 31 80 123 0 = 841075 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 149 64 64 31 80 43 841075 = 6484004 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 149 64 64 31 43 0 6484004 = 8102027 := by decide +kernel
private theorem hTR_o3 : triRankFastB 149 202 64 64 31 = 8102027 := by
  apply triRankFastB_of_chunk
  rw [show 202 + 1 = 80 + 123 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 123 = 80 + 43 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 202 64 64 31 266 3 32 cML_o3 rIL_o3 1088 40 290 0 0 = (1079701, 7568048) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 202 64 64 31 266 3 32 cML_o3 rIL_o3 1088 40 250 1079701 7568048 = (6712519, 76529501) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 202 64 64 31 266 3 32 cML_o3 rIL_o3 1088 40 210 6712519 76529501 = (12615192, 280483622) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 202 64 64 31 266 3 32 cML_o3 rIL_o3 1088 40 170 12615192 280483622 = (16836112, 586135742) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 202 64 64 31 266 3 32 cML_o3 rIL_o3 1088 40 130 16836112 586135742 = (19316232, 862152662) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 202 64 64 31 266 3 32 cML_o3 rIL_o3 1088 40 90 19316232 862152662 = (20149911, 985174956) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 202 64 64 31 266 3 32 cML_o3 rIL_o3 1088 40 50 20149911 985174956 = (20182635, 991062734) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 202 64 64 31 266 3 32 cML_o3 rIL_o3 1088 40 10 20182635 991062734 = (20182635, 991062734) := by decide +kernel
private theorem hPK_o3_8 : pluckerChunk 202 64 64 31 266 3 32 cML_o3 rIL_o3 1088 10 0 20182635 991062734 = (20182635, 991062734) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 202 64 64 31 266 3 = (20182635, 991062734) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 64 + 266 = 40 + 290 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 290 = 40 + 250 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 250 = 40 + 210 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 210 = 40 + 170 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 170 = 40 + 130 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 130 = 40 + 90 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 90 = 40 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  rw [show 50 = 40 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_7]
  exact hPK_o3_8
private theorem row_o3_ok : rowCheck win15.lo win15.hi 1 (win15.ones 3) = true := by
  change rowCheck 3156 3220 1 ⟨149, 202, 64, 64, 31, 3, 252656⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win15.o4: S=160, D=217, w=70, t=70, u=34, g=4, A=275979
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 734, 767, 799, 830, 860, 889, 917, 944, 970, 995, 1019, 1042, 1064, 1085, 1105, 1124, 1142, 1159, 1175, 1190, 1204, 1217, 1229, 1240, 1250, 1259, 1267, 1274, 1280, 1285, 1289, 1292, 1294]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266]
private theorem hMF_o4 : cFastB 70 70 34 287 70 70 = 1295 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1295 = 35 := by decide +kernel
private theorem hML_o4 : buildCMid 70 70 34 287 (nmin (217 + 1) 70) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1295 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 217 70 70 34 = (236985, 29720250, 10736880) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 160 70 70 34 80 138 0 = 943033 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 160 70 70 34 80 58 943033 = 7464583 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 160 70 70 34 58 0 7464583 = 11036060 := by decide +kernel
private theorem hTR_o4 : triRankFastB 160 217 70 70 34 = 11036060 := by
  apply triRankFastB_of_chunk
  rw [show 217 + 1 = 80 + 138 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 138 = 80 + 58 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 217 70 70 34 287 4 35 cML_o4 rIL_o4 1295 40 317 0 0 = (1163001, 9311895) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 217 70 70 34 287 4 35 cML_o4 rIL_o4 1295 40 277 1163001 9311895 = (7712331, 91262408) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 217 70 70 34 287 4 35 cML_o4 rIL_o4 1295 40 237 7712331 91262408 = (15529905, 337752100) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 217 70 70 34 287 4 35 cML_o4 rIL_o4 1295 40 197 15529905 337752100 = (21408462, 738343407) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 217 70 70 34 287 4 35 cML_o4 rIL_o4 1295 40 157 21408462 738343407 = (25215322, 1147157047) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 217 70 70 34 287 4 35 cML_o4 rIL_o4 1295 40 117 25215322 1147157047 = (26972771, 1402238756) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 217 70 70 34 287 4 35 cML_o4 rIL_o4 1295 40 77 26972771 1402238756 = (27236921, 1449450271) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 217 70 70 34 287 4 35 cML_o4 rIL_o4 1295 40 37 27236921 1449450271 = (27236921, 1449450271) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 217 70 70 34 287 4 35 cML_o4 rIL_o4 1295 37 0 27236921 1449450271 = (27236921, 1449450271) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 217 70 70 34 287 4 = (27236921, 1449450271) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 70 + 287 = 40 + 317 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 317 = 40 + 277 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 277 = 40 + 237 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 237 = 40 + 197 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 197 = 40 + 157 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 157 = 40 + 117 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 117 = 40 + 77 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 77 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  exact hPK_o4_8
private theorem row_o4_ok : rowCheck win15.lo win15.hi 1 (win15.ones 4) = true := by
  change rowCheck 3156 3220 1 ⟨160, 217, 70, 70, 34, 4, 275979⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win15.o5: S=172, D=234, w=75, t=75, u=36, g=5, A=201235
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 740, 777, 814, 850, 885, 919, 952, 984, 1015, 1045, 1074, 1102, 1129, 1155, 1180, 1204, 1227, 1249, 1270, 1290, 1309, 1327, 1344, 1360, 1375, 1389, 1402, 1414, 1425, 1435, 1444, 1452, 1459, 1465, 1470, 1474, 1477, 1479]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437, 1476]
private theorem hMF_o5 : cFastB 75 75 36 309 75 75 = 1480 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1480 = 38 := by decide +kernel
private theorem hML_o5 : buildCMid 75 75 36 309 (nmin (234 + 1) 75) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1480 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 234 75 75 36 = (292300, 39496760, 14190610) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 172 75 75 36 80 155 0 = 968213 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 172 75 75 36 80 75 968213 = 7947079 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 172 75 75 36 75 0 7947079 = 14581919 := by decide +kernel
private theorem hTR_o5 : triRankFastB 172 234 75 75 36 = 14581919 := by
  apply triRankFastB_of_chunk
  rw [show 234 + 1 = 80 + 155 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 155 = 80 + 75 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 234 75 75 36 309 5 38 cML_o5 rIL_o5 1480 40 344 0 0 = (1258201, 11329120) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 234 75 75 36 309 5 38 cML_o5 rIL_o5 1480 40 304 1258201 11329120 = (8638701, 108257355) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 234 75 75 36 309 5 38 cML_o5 rIL_o5 1480 40 264 8638701 108257355 = (18557133, 401951204) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 234 75 75 36 309 5 38 cML_o5 rIL_o5 1480 40 224 18557133 401951204 = (26332156, 907333311) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 234 75 75 36 309 5 38 cML_o5 rIL_o5 1480 40 184 26332156 907333311 = (31741756, 1472217711) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 234 75 75 36 309 5 38 cML_o5 rIL_o5 1480 40 144 31741756 1472217711 = (34784236, 1907616065) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 234 75 75 36 309 5 38 cML_o5 rIL_o5 1480 40 104 34784236 1907616065 = (35701416, 2072087340) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 234 75 75 36 309 5 38 cML_o5 rIL_o5 1480 40 64 35701416 2072087340 = (35727136, 2077569922) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 234 75 75 36 309 5 38 cML_o5 rIL_o5 1480 40 24 35727136 2077569922 = (35727136, 2077569922) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 234 75 75 36 309 5 38 cML_o5 rIL_o5 1480 24 0 35727136 2077569922 = (35727136, 2077569922) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 234 75 75 36 309 5 = (35727136, 2077569922) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 75 + 309 = 40 + 344 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 344 = 40 + 304 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 304 = 40 + 264 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 264 = 40 + 224 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 224 = 40 + 184 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 184 = 40 + 144 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 144 = 40 + 104 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 104 = 40 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 64 = 40 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  exact hPK_o5_9
private theorem row_o5_ok : rowCheck win15.lo win15.hi 1 (win15.ones 5) = true := by
  change rowCheck 3156 3220 1 ⟨172, 234, 75, 75, 36, 5, 201235⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win15.o6: S=185, D=252, w=80, t=80, u=39, g=6, A=94382
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 860, 900, 939, 977, 1014, 1050, 1085, 1119, 1152, 1184, 1215, 1245, 1274, 1302, 1329, 1355, 1380, 1404, 1427, 1449, 1470, 1490, 1509, 1527, 1544, 1560, 1575, 1589, 1602, 1614, 1625, 1635, 1644, 1652, 1659, 1665, 1670, 1674, 1677, 1679]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659]
private theorem hMF_o6 : cFastB 80 80 39 332 80 80 = 1680 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1680 = 40 := by decide +kernel
private theorem hML_o6 : buildCMid 80 80 39 332 (nmin (252 + 1) 80) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1680 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 252 80 80 39 = (357840, 52009300, 18550220) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 185 80 80 39 80 173 0 = 992001 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 185 80 80 39 80 93 992001 = 8362325 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 185 80 80 39 80 13 8362325 = 19113345 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 185 80 80 39 13 0 19113345 = 19193425 := by decide +kernel
private theorem hTR_o6 : triRankFastB 185 252 80 80 39 = 19193425 := by
  apply triRankFastB_of_chunk
  rw [show 252 + 1 = 80 + 173 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 173 = 80 + 93 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 93 = 80 + 13 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  exact hTR_o6_3
private theorem hPK_o6_0 : pluckerChunk 252 80 80 39 332 6 40 cML_o6 rIL_o6 1680 40 372 0 0 = (1359351, 13596084) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 252 80 80 39 332 6 40 cML_o6 rIL_o6 1680 40 332 1359351 13596084 = (9477191, 127209274) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 252 80 80 39 332 6 40 cML_o6 rIL_o6 1680 40 292 9477191 127209274 = (21908272, 473248364) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 252 80 80 39 332 6 40 cML_o6 rIL_o6 1680 40 252 21908272 473248364 = (32001928, 1097197908) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 252 80 80 39 332 6 40 cML_o6 rIL_o6 1680 40 212 32001928 1097197908 = (39417728, 1848001108) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 252 80 80 39 332 6 40 cML_o6 rIL_o6 1680 40 172 39417728 1848001108 = (44145528, 2512004308) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 252 80 80 39 332 6 40 cML_o6 rIL_o6 1680 40 132 44145528 2512004308 = (46245098, 2886045846) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 252 80 80 39 332 6 40 cML_o6 rIL_o6 1680 40 92 46245098 2886045846 = (46546493, 2950051628) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 252 80 80 39 332 6 40 cML_o6 rIL_o6 1680 40 52 46546493 2950051628 = (46546493, 2950051628) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 252 80 80 39 332 6 40 cML_o6 rIL_o6 1680 40 12 46546493 2950051628 = (46546493, 2950051628) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 252 80 80 39 332 6 40 cML_o6 rIL_o6 1680 12 0 46546493 2950051628 = (46546493, 2950051628) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 252 80 80 39 332 6 = (46546493, 2950051628) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 80 + 332 = 40 + 372 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 372 = 40 + 332 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 332 = 40 + 292 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 292 = 40 + 252 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 252 = 40 + 212 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 212 = 40 + 172 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 172 = 40 + 132 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 132 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  exact hPK_o6_10
private theorem row_o6_ok : rowCheck win15.lo win15.hi 1 (win15.ones 6) = true := by
  change rowCheck 3156 3220 1 ⟨185, 252, 80, 80, 39, 6, 94382⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win15.o7: S=197, D=268, w=85, t=85, u=41, g=7, A=132139
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 945, 987, 1029, 1070, 1110, 1149, 1187, 1224, 1260, 1295, 1329, 1362, 1394, 1425, 1455, 1484, 1512, 1539, 1565, 1590, 1614, 1637, 1659, 1680, 1700, 1719, 1737, 1754, 1770, 1785, 1799, 1812, 1824, 1835, 1845, 1854, 1862, 1869, 1875, 1880, 1884, 1887, 1889]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852]
private theorem hMF_o7 : cFastB 85 85 41 353 85 85 = 1890 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1890 = 43 := by decide +kernel
private theorem hML_o7 : buildCMid 85 85 41 353 (nmin (268 + 1) 85) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1890 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 268 85 85 41 = (428085, 66161970, 23577666) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 197 85 85 41 80 189 0 = 1050884 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 197 85 85 41 80 109 1050884 = 8889549 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 197 85 85 41 80 29 8889549 = 23698804 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 197 85 85 41 29 0 23698804 = 24489924 := by decide +kernel
private theorem hTR_o7 : triRankFastB 197 268 85 85 41 = 24489924 := by
  apply triRankFastB_of_chunk
  rw [show 268 + 1 = 80 + 189 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 189 = 80 + 109 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 109 = 80 + 29 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 268 85 85 41 353 7 43 cML_o7 rIL_o7 1890 40 398 0 0 = (1448601, 15934770) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 268 85 85 41 353 7 43 cML_o7 rIL_o7 1890 40 358 1448601 15934770 = (10153691, 146359800) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 268 85 85 41 353 7 43 cML_o7 rIL_o7 1890 40 318 10153691 146359800 = (25158852, 543930960) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 268 85 85 41 353 7 43 cML_o7 rIL_o7 1890 40 278 25158852 543930960 = (37780973, 1285109377) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 268 85 85 41 353 7 43 cML_o7 rIL_o7 1890 40 238 37780973 1285109377 = (47406533, 2228154677) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 268 85 85 41 353 7 43 cML_o7 rIL_o7 1890 40 198 47406533 2228154677 = (54008093, 3135348777) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 268 85 85 41 353 7 43 cML_o7 rIL_o7 1890 40 158 54008093 3135348777 = (57593083, 3766241679) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 268 85 85 41 353 7 43 cML_o7 rIL_o7 1890 40 118 57593083 3766241679 = (58603723, 3980927194) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 268 85 85 41 353 7 43 cML_o7 rIL_o7 1890 40 78 58603723 3980927194 = (58626949, 3986678109) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 268 85 85 41 353 7 43 cML_o7 rIL_o7 1890 40 38 58626949 3986678109 = (58626949, 3986678109) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 268 85 85 41 353 7 43 cML_o7 rIL_o7 1890 38 0 58626949 3986678109 = (58626949, 3986678109) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 268 85 85 41 353 7 = (58626949, 3986678109) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 85 + 353 = 40 + 398 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 398 = 40 + 358 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 358 = 40 + 318 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 318 = 40 + 278 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 278 = 40 + 238 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 238 = 40 + 198 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 198 = 40 + 158 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 158 = 40 + 118 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 118 = 40 + 78 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 78 = 40 + 38 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  exact hPK_o7_10
private theorem row_o7_ok : rowCheck win15.lo win15.hi 1 (win15.ones 7) = true := by
  change rowCheck 3156 3220 1 ⟨197, 268, 85, 85, 41, 7, 132139⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win15.o8: S=209, D=284, w=90, t=90, u=44, g=8, A=234082
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1080, 1125, 1169, 1212, 1254, 1295, 1335, 1374, 1412, 1449, 1485, 1520, 1554, 1587, 1619, 1650, 1680, 1709, 1737, 1764, 1790, 1815, 1839, 1862, 1884, 1905, 1925, 1944, 1962, 1979, 1995, 2010, 2024, 2037, 2049, 2060, 2070, 2079, 2087, 2094, 2100, 2105, 2109, 2112, 2114]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101]
private theorem hMF_o8 : cFastB 90 90 44 374 90 90 = 2115 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 2115 = 45 := by decide +kernel
private theorem hML_o8 : buildCMid 90 90 44 374 (nmin (284 + 1) 90) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 2115 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 284 90 90 44 = (507600, 83127255, 29620110) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 209 90 90 44 80 205 0 = 1111846 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 209 90 90 44 80 125 1111846 = 9413196 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 209 90 90 44 80 45 9413196 = 27997740 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 209 90 90 44 45 0 27997740 = 30851580 := by decide +kernel
private theorem hTR_o8 : triRankFastB 209 284 90 90 44 = 30851580 := by
  apply triRankFastB_of_chunk
  rw [show 284 + 1 = 80 + 205 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 205 = 80 + 125 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 125 = 80 + 45 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 284 90 90 44 374 8 45 cML_o8 rIL_o8 2115 40 424 0 0 = (1537851, 18451956) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 284 90 90 44 374 8 45 cML_o8 rIL_o8 2115 40 384 1537851 18451956 = (10830191, 166863326) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 284 90 90 44 374 8 45 cML_o8 rIL_o8 2115 40 344 10830191 166863326 = (28507856, 618889015) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 284 90 90 44 374 8 45 cML_o8 rIL_o8 2115 40 304 28507856 618889015 = (44043315, 1484209265) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 284 90 90 44 374 8 45 cML_o8 rIL_o8 2115 40 264 44043315 1484209265 = (56255975, 2639380845) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 284 90 90 44 374 8 45 cML_o8 rIL_o8 2115 40 224 56255975 2639380845 = (65084635, 3824045225) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 284 90 90 44 374 8 45 cML_o8 rIL_o8 2115 40 184 65084635 3824045225 = (70529311, 4767485541) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 284 90 90 44 374 8 45 cML_o8 rIL_o8 2115 40 144 70529311 4767485541 = (72758166, 5237547822) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 284 90 90 44 374 8 45 cML_o8 rIL_o8 2115 40 104 72758166 5237547822 = (73022652, 5302506749) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 284 90 90 44 374 8 45 cML_o8 rIL_o8 2115 40 64 73022652 5302506749 = (73022652, 5302506749) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 284 90 90 44 374 8 45 cML_o8 rIL_o8 2115 40 24 73022652 5302506749 = (73022652, 5302506749) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 284 90 90 44 374 8 45 cML_o8 rIL_o8 2115 24 0 73022652 5302506749 = (73022652, 5302506749) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 284 90 90 44 374 8 = (73022652, 5302506749) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 90 + 374 = 40 + 424 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 424 = 40 + 384 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 384 = 40 + 344 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 344 = 40 + 304 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 304 = 40 + 264 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 264 = 40 + 224 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 224 = 40 + 184 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 184 = 40 + 144 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 144 = 40 + 104 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 104 = 40 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 64 = 40 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  exact hPK_o8_11
private theorem row_o8_ok : rowCheck win15.lo win15.hi 1 (win15.ones 8) = true := by
  change rowCheck 3156 3220 1 ⟨209, 284, 90, 90, 44, 8, 234082⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win15.o9: S=161, D=219, w=70, t=70, u=33, g=1, A=796
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 663, 697, 731, 764, 796, 827, 857, 886, 914, 941, 967, 992, 1016, 1039, 1061, 1082, 1102, 1121, 1139, 1156, 1172, 1187, 1201, 1214, 1226, 1237, 1247, 1256, 1264, 1271, 1277, 1282, 1286, 1289, 1291]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222, 1257]
private theorem hMF_o9 : cFastB 70 70 33 289 70 70 = 1292 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1292 = 35 := by decide +kernel
private theorem hML_o9 : buildCMid 70 70 33 289 (nmin (219 + 1) 70) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1292 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 219 70 70 33 = (239020, 30215681, 10818987) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 161 70 70 33 80 140 0 = 905560 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 161 70 70 33 80 60 905560 = 7329803 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 161 70 70 33 60 0 7329803 = 11173587 := by decide +kernel
private theorem hTR_o9 : triRankFastB 161 219 70 70 33 = 11173587 := by
  apply triRankFastB_of_chunk
  rw [show 219 + 1 = 80 + 140 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 140 = 80 + 60 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 219 70 70 33 289 1 35 cML_o9 rIL_o9 1292 40 319 0 0 = (1192751, 5970837) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 219 70 70 33 289 1 35 cML_o9 rIL_o9 1292 40 279 1192751 5970837 = (7928324, 69235860) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 219 70 70 33 289 1 35 cML_o9 rIL_o9 1292 40 239 7928324 69235860 = (16128877, 281927770) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 219 70 70 33 289 1 35 cML_o9 rIL_o9 1292 40 199 16128877 281927770 = (22487948, 667387736) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 219 70 70 33 289 1 35 cML_o9 rIL_o9 1292 40 159 22487948 667387736 = (26782148, 1096377976) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 219 70 70 33 289 1 35 cML_o9 rIL_o9 1292 40 119 26782148 1096377976 = (29016474, 1404967049) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 219 70 70 33 289 1 35 cML_o9 rIL_o9 1292 40 79 29016474 1404967049 = (29534624, 1494607868) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 219 70 70 33 289 1 35 cML_o9 rIL_o9 1292 40 39 29534624 1494607868 = (29536573, 1495014565) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 219 70 70 33 289 1 35 cML_o9 rIL_o9 1292 39 0 29536573 1495014565 = (29536573, 1495014565) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 219 70 70 33 289 1 = (29536573, 1495014565) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 70 + 289 = 40 + 319 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 319 = 40 + 279 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 279 = 40 + 239 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 239 = 40 + 199 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 199 = 40 + 159 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 159 = 40 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 119 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  exact hPK_o9_8
private theorem row_o9_ok : rowCheck win15.lo win15.hi 1 (win15.ones 9) = true := by
  change rowCheck 3156 3220 1 ⟨161, 219, 70, 70, 33, 1, 796⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win15.h0: S=35, D=48, w=14, t=14, u=7, g=1, A=76
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 43, 49, 54, 58, 61, 63]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61]
private theorem hMF_h0 : cFastB 14 14 7 62 14 14 = 64 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 64 = 8 := by decide +kernel
private theorem hML_h0 : buildCMid 14 14 7 62 (nmin (48 + 1) 14) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 64 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 48 14 14 7 = (2688, 73584, 24024) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 35 14 14 7 49 0 0 = 28000 := by decide +kernel
private theorem hTR_h0 : triRankFastB 35 48 14 14 7 = 28000 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 48 14 14 7 62 1 8 cML_h0 rIL_h0 64 40 36 0 0 = (59394, 603697) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 48 14 14 7 62 1 8 cML_h0 rIL_h0 64 36 0 59394 603697 = (67304, 858129) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 48 14 14 7 62 1 = (67304, 858129) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 14 + 62 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  exact hPK_h0_1
private theorem row_h0_ok : rowCheck win15.lo win15.hi 2 (win15.h0) = true := by
  change rowCheck 3156 3220 2 ⟨35, 48, 14, 14, 7, 1, 76⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win15.h1: S=127, D=172, w=56, t=56, u=27, g=15, A=159
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 489, 515, 540, 564, 587, 609, 630, 650, 669, 687, 704, 720, 735, 749, 762, 774, 785, 795, 804, 812, 819, 825, 830, 834, 837, 839]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510, 540, 570, 601, 632, 664, 696, 729, 762, 796, 830]
private theorem hMF_h1 : cFastB 56 56 27 228 56 56 = 840 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 840 = 28 := by decide +kernel
private theorem hML_h1 : buildCMid 56 56 27 228 (nmin (172 + 1) 56) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 15 840 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 172 56 56 27 = (121800, 12121130, 4407130) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 127 56 56 27 80 93 0 = 789233 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 127 56 56 27 80 13 789233 = 4456799 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 127 56 56 27 13 0 4456799 = 4510489 := by decide +kernel
private theorem hTR_h1 : triRankFastB 127 172 56 56 27 = 4510489 := by
  apply triRankFastB_of_chunk
  rw [show 172 + 1 = 80 + 93 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  rw [show 93 = 80 + 13 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_1]
  exact hTR_h1_2
private theorem hPK_h1_0 : pluckerChunk 172 56 56 27 228 15 28 cML_h1 rIL_h1 840 40 244 0 0 = (829801, 15783122) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 172 56 56 27 228 15 28 cML_h1 rIL_h1 840 40 204 829801 15783122 = (4360818, 116083188) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 172 56 56 27 228 15 28 cML_h1 rIL_h1 840 40 164 4360818 116083188 = (7079818, 286720388) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 172 56 56 27 228 15 28 cML_h1 rIL_h1 840 40 124 7079818 286720388 = (8454823, 426237956) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 172 56 56 27 228 15 28 cML_h1 rIL_h1 840 40 84 8454823 426237956 = (8675138, 456052013) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 172 56 56 27 228 15 28 cML_h1 rIL_h1 840 40 44 8675138 456052013 = (8675138, 456052013) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 172 56 56 27 228 15 28 cML_h1 rIL_h1 840 40 4 8675138 456052013 = (8675138, 456052013) := by decide +kernel
private theorem hPK_h1_7 : pluckerChunk 172 56 56 27 228 15 28 cML_h1 rIL_h1 840 4 0 8675138 456052013 = (8675138, 456052013) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 172 56 56 27 228 15 = (8675138, 456052013) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 56 + 228 = 40 + 244 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 244 = 40 + 204 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 204 = 40 + 164 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 164 = 40 + 124 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 124 = 40 + 84 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 84 = 40 + 44 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  rw [show 44 = 40 + 4 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_6]
  exact hPK_h1_7
private theorem row_h1_ok : rowCheck win15.lo win15.hi 2 (win15.h1) = true := by
  change rowCheck 3156 3220 2 ⟨127, 172, 56, 56, 27, 15, 159⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win15_ok : windowCheck win15 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
