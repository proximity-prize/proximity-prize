import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win16.o0: S=108, D=147, w=47, t=47, u=21, g=0, A=37422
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
private theorem row_o0_ok : rowCheck win16.lo win16.hi 1 (win16.ones 0) = true := by
  change rowCheck 3221 3280 1 ⟨108, 147, 47, 47, 21, 0, 37422⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win16.o1: S=122, D=166, w=53, t=53, u=24, g=1, A=125005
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
private theorem row_o1_ok : rowCheck win16.lo win16.hi 1 (win16.ones 1) = true := by
  change rowCheck 3221 3280 1 ⟨122, 166, 53, 53, 24, 1, 125005⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win16.o2: S=135, D=184, w=59, t=59, u=28, g=2, A=184647
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 550, 577, 603, 628, 652, 675, 697, 718, 738, 757, 775, 792, 808, 823, 837, 850, 862, 873, 883, 892, 900, 907, 913, 918, 922, 925, 927]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891, 921]
private theorem hMF_o2 : cFastB 59 59 28 243 59 59 = 928 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 928 = 30 := by decide +kernel
private theorem hML_o2 : buildCMid 59 59 28 243 (nmin (184 + 1) 59) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 928 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 184 59 59 28 = (144304, 15332416, 5501822) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 135 59 59 28 80 105 0 = 778548 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 135 59 59 28 80 25 778548 = 5302162 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 135 59 59 28 25 0 5302162 = 5644387 := by decide +kernel
private theorem hTR_o2 : triRankFastB 135 184 59 59 28 = 5644387 := by
  apply triRankFastB_of_chunk
  rw [show 184 + 1 = 80 + 105 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 105 = 80 + 25 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 184 59 59 28 243 2 30 cML_o2 rIL_o2 928 40 262 0 0 = (978551, 5884184) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 184 59 59 28 243 2 30 cML_o2 rIL_o2 928 40 222 978551 5884184 = (5623109, 61816193) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 184 59 59 28 243 2 30 cML_o2 rIL_o2 928 40 182 5623109 61816193 = (9983195, 222922803) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 184 59 59 28 243 2 30 cML_o2 rIL_o2 928 40 142 9983195 222922803 = (12885155, 441585123) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 184 59 59 28 243 2 30 cML_o2 rIL_o2 928 40 102 12885155 441585123 = (14306496, 602696638) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 184 59 59 28 243 2 30 cML_o2 rIL_o2 928 40 62 14306496 602696638 = (14546922, 637935649) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 184 59 59 28 243 2 30 cML_o2 rIL_o2 928 40 22 14546922 637935649 = (14546922, 637935649) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 184 59 59 28 243 2 30 cML_o2 rIL_o2 928 22 0 14546922 637935649 = (14546922, 637935649) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 184 59 59 28 243 2 = (14546922, 637935649) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 59 + 243 = 40 + 262 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 262 = 40 + 222 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 222 = 40 + 182 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 182 = 40 + 142 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 142 = 40 + 102 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 102 = 40 + 62 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 62 = 40 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  exact hPK_o2_7
private theorem row_o2_ok : rowCheck win16.lo win16.hi 1 (win16.ones 2) = true := by
  change rowCheck 3221 3280 1 ⟨135, 184, 59, 59, 28, 2, 184647⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win16.o3: S=148, D=201, w=65, t=65, u=31, g=3, A=175527
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 624, 655, 685, 714, 742, 769, 795, 820, 844, 867, 889, 910, 930, 949, 967, 984, 1000, 1015, 1029, 1042, 1054, 1065, 1075, 1084, 1092, 1099, 1105, 1110, 1114, 1117, 1119]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104]
private theorem hMF_o3 : cFastB 65 65 31 266 65 65 = 1120 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 1120 = 33 := by decide +kernel
private theorem hML_o3 : buildCMid 65 65 31 266 (nmin (201 + 1) 65) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 1120 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 201 65 65 31 = (189840, 22058960, 7977808) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 148 65 65 31 80 122 0 = 878610 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 148 65 65 31 80 42 878610 = 6643029 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 148 65 65 31 42 0 6643029 = 8162739 := by decide +kernel
private theorem hTR_o3 : triRankFastB 148 201 65 65 31 = 8162739 := by
  apply triRankFastB_of_chunk
  rw [show 201 + 1 = 80 + 122 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 122 = 80 + 42 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 201 65 65 31 266 3 33 cML_o3 rIL_o3 1120 40 291 0 0 = (1073751, 7526559) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 201 65 65 31 266 3 33 cML_o3 rIL_o3 1120 40 251 1073751 7526559 = (6744903, 76117897) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 201 65 65 31 266 3 33 cML_o3 rIL_o3 1120 40 211 6744903 76117897 = (12794310, 279909181) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 201 65 65 31 266 3 33 cML_o3 rIL_o3 1120 40 171 12794310 279909181 = (17122749, 588405865) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 201 65 65 31 266 3 33 cML_o3 rIL_o3 1120 40 131 17122749 588405865 = (19659190, 867753798) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 201 65 65 31 266 3 33 cML_o3 rIL_o3 1120 40 91 19659190 867753798 = (20506720, 991835090) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 201 65 65 31 266 3 33 cML_o3 rIL_o3 1120 40 51 20506720 991835090 = (20539717, 997737116) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 201 65 65 31 266 3 33 cML_o3 rIL_o3 1120 40 11 20539717 997737116 = (20539717, 997737116) := by decide +kernel
private theorem hPK_o3_8 : pluckerChunk 201 65 65 31 266 3 33 cML_o3 rIL_o3 1120 11 0 20539717 997737116 = (20539717, 997737116) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 201 65 65 31 266 3 = (20539717, 997737116) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 65 + 266 = 40 + 291 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 291 = 40 + 251 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 251 = 40 + 211 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 211 = 40 + 171 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 171 = 40 + 131 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 131 = 40 + 91 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 91 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_7]
  exact hPK_o3_8
private theorem row_o3_ok : rowCheck win16.lo win16.hi 1 (win16.ones 3) = true := by
  change rowCheck 3221 3280 1 ⟨148, 201, 65, 65, 31, 3, 175527⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win16.o4: S=162, D=220, w=70, t=70, u=34, g=4, A=86746
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 734, 767, 799, 830, 860, 889, 917, 944, 970, 995, 1019, 1042, 1064, 1085, 1105, 1124, 1142, 1159, 1175, 1190, 1204, 1217, 1229, 1240, 1250, 1259, 1267, 1274, 1280, 1285, 1289, 1292, 1294]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266]
private theorem hMF_o4 : cFastB 70 70 34 290 70 70 = 1295 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1295 = 35 := by decide +kernel
private theorem hML_o4 : buildCMid 70 70 34 290 (nmin (220 + 1) 70) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1295 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 220 70 70 34 = (240870, 30571065, 10917480) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 162 70 70 34 80 141 0 = 907914 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 162 70 70 34 80 61 907914 = 7352435 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 162 70 70 34 61 0 7352435 = 11363845 := by decide +kernel
private theorem hTR_o4 : triRankFastB 162 220 70 70 34 = 11363845 := by
  apply triRankFastB_of_chunk
  rw [show 220 + 1 = 80 + 141 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 141 = 80 + 61 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 220 70 70 34 290 4 35 cML_o4 rIL_o4 1295 40 320 0 0 = (1180851, 9454212) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 220 70 70 34 290 4 35 cML_o4 rIL_o4 1295 40 280 1180851 9454212 = (7842531, 92791175) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 220 70 70 34 290 4 35 cML_o4 rIL_o4 1295 40 240 7842531 92791175 = (15815505, 344266345) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 220 70 70 34 290 4 35 cML_o4 rIL_o4 1295 40 200 15815505 344266345 = (21849462, 755660181) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 220 70 70 34 290 4 35 cML_o4 rIL_o4 1295 40 160 21849462 755660181 = (25811722, 1181491441) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 220 70 70 34 290 4 35 cML_o4 rIL_o4 1295 40 120 25811722 1181491441 = (27716733, 1458504307) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 220 70 70 34 290 4 35 cML_o4 rIL_o4 1295 40 80 27716733 1458504307 = (28046963, 1517748225) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 220 70 70 34 290 4 35 cML_o4 rIL_o4 1295 40 40 28046963 1517748225 = (28046963, 1517748225) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 220 70 70 34 290 4 35 cML_o4 rIL_o4 1295 40 0 28046963 1517748225 = (28046963, 1517748225) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 220 70 70 34 290 4 = (28046963, 1517748225) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 70 + 290 = 40 + 320 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 320 = 40 + 280 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 280 = 40 + 240 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 240 = 40 + 200 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 200 = 40 + 160 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 160 = 40 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 120 = 40 + 80 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 80 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  exact hPK_o4_8
private theorem row_o4_ok : rowCheck win16.lo win16.hi 1 (win16.ones 4) = true := by
  change rowCheck 3221 3280 1 ⟨162, 220, 70, 70, 34, 4, 86746⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win16.o5: S=173, D=235, w=76, t=76, u=37, g=5, A=231155
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 779, 817, 854, 890, 925, 959, 992, 1024, 1055, 1085, 1114, 1142, 1169, 1195, 1220, 1244, 1267, 1289, 1310, 1330, 1349, 1367, 1384, 1400, 1415, 1429, 1442, 1454, 1465, 1475, 1484, 1492, 1499, 1505, 1510, 1514, 1517, 1519]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437, 1476, 1515]
private theorem hMF_o5 : cFastB 76 76 37 311 76 76 = 1520 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1520 = 38 := by decide +kernel
private theorem hML_o5 : buildCMid 76 76 37 311 (nmin (235 + 1) 76) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1520 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 235 76 76 37 = (300960, 40888380, 14809398) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 173 76 76 37 80 156 0 = 1011630 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 173 76 76 37 80 76 1011630 = 8186339 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 173 76 76 37 76 0 8186339 = 15108039 := by decide +kernel
private theorem hTR_o5 : triRankFastB 173 235 76 76 37 = 15108039 := by
  apply triRankFastB_of_chunk
  rw [show 235 + 1 = 80 + 156 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 156 = 80 + 76 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 235 76 76 37 311 5 38 cML_o5 rIL_o5 1520 40 347 0 0 = (1264151, 11382509) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 235 76 76 37 311 5 38 cML_o5 rIL_o5 1520 40 307 1264151 11382509 = (8712713, 108830536) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 235 76 76 37 311 5 38 cML_o5 rIL_o5 1520 40 267 8712713 108830536 = (18975474, 405363328) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 235 76 76 37 311 5 38 cML_o5 rIL_o5 1520 40 227 18975474 405363328 = (27060577, 921756950) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 235 76 76 37 311 5 38 cML_o5 rIL_o5 1520 40 187 27060577 921756950 = (32717577, 1505986350) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 235 76 76 37 311 5 38 cML_o5 rIL_o5 1520 40 147 32717577 1505986350 = (35943187, 1964060344) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 235 76 76 37 311 5 38 cML_o5 rIL_o5 1520 40 107 35943187 1964060344 = (36963017, 2146006777) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 235 76 76 37 311 5 38 cML_o5 rIL_o5 1520 40 67 36963017 2146006777 = (36999947, 2153838688) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 235 76 76 37 311 5 38 cML_o5 rIL_o5 1520 40 27 36999947 2153838688 = (36999947, 2153838688) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 235 76 76 37 311 5 38 cML_o5 rIL_o5 1520 27 0 36999947 2153838688 = (36999947, 2153838688) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 235 76 76 37 311 5 = (36999947, 2153838688) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 76 + 311 = 40 + 347 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 347 = 40 + 307 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 307 = 40 + 267 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 267 = 40 + 227 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 227 = 40 + 187 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 187 = 40 + 147 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 147 = 40 + 107 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 107 = 40 + 67 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 67 = 40 + 27 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  exact hPK_o5_9
private theorem row_o5_ok : rowCheck win16.lo win16.hi 1 (win16.ones 5) = true := by
  change rowCheck 3221 3280 1 ⟨173, 235, 76, 76, 37, 5, 231155⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win16.o6: S=186, D=253, w=81, t=81, u=39, g=6, A=69714
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 860, 900, 940, 979, 1017, 1054, 1090, 1125, 1159, 1192, 1224, 1255, 1285, 1314, 1342, 1369, 1395, 1420, 1444, 1467, 1489, 1510, 1530, 1549, 1567, 1584, 1600, 1615, 1629, 1642, 1654, 1665, 1675, 1684, 1692, 1699, 1705, 1710, 1714, 1717, 1719]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659, 1701]
private theorem hMF_o6 : cFastB 81 81 39 334 81 81 = 1720 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1720 = 41 := by decide +kernel
private theorem hML_o6 : buildCMid 81 81 39 334 (nmin (253 + 1) 81) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1720 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 253 81 81 39 = (367220, 53642500, 19263220) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 186 81 81 39 80 174 0 = 1034238 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 186 81 81 39 80 94 1034238 = 8590700 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 186 81 81 39 80 14 8590700 = 19712420 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 186 81 81 39 14 0 19712420 = 19811120 := by decide +kernel
private theorem hTR_o6 : triRankFastB 186 253 81 81 39 = 19811120 := by
  apply triRankFastB_of_chunk
  rw [show 253 + 1 = 80 + 174 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 174 = 80 + 94 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 94 = 80 + 14 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  exact hTR_o6_3
private theorem hPK_o6_0 : pluckerChunk 253 81 81 39 334 6 41 cML_o6 rIL_o6 1720 40 375 0 0 = (1365301, 13655423) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 253 81 81 39 334 6 41 cML_o6 rIL_o6 1720 40 335 1365301 13655423 = (9522291, 127809063) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 253 81 81 39 334 6 41 cML_o6 rIL_o6 1720 40 295 9522291 127809063 = (22320176, 476506371) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 253 81 81 39 334 6 41 cML_o6 rIL_o6 1720 40 255 22320176 476506371 = (32762470, 1110982005) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 253 81 81 39 334 6 41 cML_o6 rIL_o6 1720 40 215 32762470 1110982005 = (40466230, 1882425845) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 253 81 81 39 334 6 41 cML_o6 rIL_o6 1720 40 175 40466230 1882425845 = (45417990, 2572538485) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 253 81 81 39 334 6 41 cML_o6 rIL_o6 1720 40 135 45417990 2572538485 = (47671395, 2971773434) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 253 81 81 39 334 6 41 cML_o6 rIL_o6 1720 40 95 47671395 2971773434 = (48025992, 3046822925) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 253 81 81 39 334 6 41 cML_o6 rIL_o6 1720 40 55 48025992 3046822925 = (48025992, 3046822925) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 253 81 81 39 334 6 41 cML_o6 rIL_o6 1720 40 15 48025992 3046822925 = (48025992, 3046822925) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 253 81 81 39 334 6 41 cML_o6 rIL_o6 1720 15 0 48025992 3046822925 = (48025992, 3046822925) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 253 81 81 39 334 6 = (48025992, 3046822925) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 81 + 334 = 40 + 375 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 375 = 40 + 335 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 335 = 40 + 295 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 295 = 40 + 255 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 255 = 40 + 215 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 215 = 40 + 175 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 175 = 40 + 135 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 135 = 40 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 95 = 40 + 55 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 55 = 40 + 15 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  exact hPK_o6_10
private theorem row_o6_ok : rowCheck win16.lo win16.hi 1 (win16.ones 6) = true := by
  change rowCheck 3221 3280 1 ⟨186, 253, 81, 81, 39, 6, 69714⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win16.o7: S=198, D=269, w=86, t=86, u=42, g=7, A=227113
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 989, 1032, 1074, 1115, 1155, 1194, 1232, 1269, 1305, 1340, 1374, 1407, 1439, 1470, 1500, 1529, 1557, 1584, 1610, 1635, 1659, 1682, 1704, 1725, 1745, 1764, 1782, 1799, 1815, 1830, 1844, 1857, 1869, 1880, 1890, 1899, 1907, 1914, 1920, 1925, 1929, 1932, 1934]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852, 1896]
private theorem hMF_o7 : cFastB 86 86 42 355 86 86 = 1935 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1935 = 43 := by decide +kernel
private theorem hML_o7 : buildCMid 86 86 42 355 (nmin (269 + 1) 86) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1935 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 269 86 86 42 = (439245, 68210040, 24480932) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 198 86 86 42 80 190 0 = 1096631 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 198 86 86 42 80 110 1096631 = 9136409 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 198 86 86 42 80 30 9136409 = 24391079 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 198 86 86 42 30 0 24391079 = 25265279 := by decide +kernel
private theorem hTR_o7 : triRankFastB 198 269 86 86 42 = 25265279 := by
  apply triRankFastB_of_chunk
  rw [show 269 + 1 = 80 + 190 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 190 = 80 + 110 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 110 = 80 + 30 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 269 86 86 42 355 7 43 cML_o7 rIL_o7 1935 40 401 0 0 = (1454551, 16000059) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 269 86 86 42 355 7 43 cML_o7 rIL_o7 1935 40 361 1454551 16000059 = (10198791, 147004689) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 269 86 86 42 355 7 43 cML_o7 rIL_o7 1935 40 321 10198791 147004689 = (25594302, 547280022) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 269 86 86 42 355 7 43 cML_o7 rIL_o7 1935 40 281 25594302 547280022 = (38638568, 1299519087) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 269 86 86 42 355 7 43 cML_o7 rIL_o7 1935 40 241 38638568 1299519087 = (48621188, 2266100287) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 269 86 86 42 355 7 43 cML_o7 rIL_o7 1935 40 201 48621188 2266100287 = (55507808, 3204659087) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 269 86 86 42 355 7 43 cML_o7 rIL_o7 1935 40 161 55507808 3204659087 = (59304494, 3868710367) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 269 86 86 42 355 7 43 cML_o7 rIL_o7 1935 40 121 59304494 3868710367 = (60429604, 4106679451) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 269 86 86 42 355 7 43 cML_o7 rIL_o7 1935 40 81 60429604 4106679451 = (60463792, 4115104158) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 269 86 86 42 355 7 43 cML_o7 rIL_o7 1935 40 41 60463792 4115104158 = (60463792, 4115104158) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 269 86 86 42 355 7 43 cML_o7 rIL_o7 1935 40 1 60463792 4115104158 = (60463792, 4115104158) := by decide +kernel
private theorem hPK_o7_11 : pluckerChunk 269 86 86 42 355 7 43 cML_o7 rIL_o7 1935 1 0 60463792 4115104158 = (60463792, 4115104158) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 269 86 86 42 355 7 = (60463792, 4115104158) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 86 + 355 = 40 + 401 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 401 = 40 + 361 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 361 = 40 + 321 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 321 = 40 + 281 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 281 = 40 + 241 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 241 = 40 + 201 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 201 = 40 + 161 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 161 = 40 + 121 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 121 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_10]
  exact hPK_o7_11
private theorem row_o7_ok : rowCheck win16.lo win16.hi 1 (win16.ones 7) = true := by
  change rowCheck 3221 3280 1 ⟨198, 269, 86, 86, 42, 7, 227113⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win16.o8: S=210, D=286, w=91, t=91, u=44, g=8, A=190306
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1080, 1125, 1170, 1214, 1257, 1299, 1340, 1380, 1419, 1457, 1494, 1530, 1565, 1599, 1632, 1664, 1695, 1725, 1754, 1782, 1809, 1835, 1860, 1884, 1907, 1929, 1950, 1970, 1989, 2007, 2024, 2040, 2055, 2069, 2082, 2094, 2105, 2115, 2124, 2132, 2139, 2145, 2150, 2154, 2157, 2159]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101, 2148]
private theorem hMF_o8 : cFastB 91 91 44 377 91 91 = 2160 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 2160 = 46 := by decide +kernel
private theorem hML_o8 : buildCMid 91 91 44 377 (nmin (286 + 1) 91) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 2160 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 286 91 91 44 = (521640, 86072400, 30765870) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 210 91 91 44 80 207 0 = 1114634 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 210 91 91 44 80 127 1114634 = 9473460 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 210 91 91 44 80 47 9473460 = 28503210 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 210 91 91 44 47 0 28503210 = 31735965 := by decide +kernel
private theorem hTR_o8 : triRankFastB 210 286 91 91 44 = 31735965 := by
  apply triRankFastB_of_chunk
  rw [show 286 + 1 = 80 + 207 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 207 = 80 + 127 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 127 = 80 + 47 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 286 91 91 44 377 8 46 cML_o8 rIL_o8 2160 40 428 0 0 = (1549751, 18594434) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 286 91 91 44 377 8 46 cML_o8 rIL_o8 2160 40 388 1549751 18594434 = (10920391, 168243304) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 286 91 91 44 377 8 46 cML_o8 rIL_o8 2160 40 348 10920391 168243304 = (29046833, 624988907) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 286 91 91 44 377 8 46 cML_o8 rIL_o8 2160 40 308 29046833 624988907 = (45127739, 1505258498) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 286 91 91 44 377 8 46 cML_o8 rIL_o8 2160 40 268 45127739 1505258498 = (57825979, 2692404018) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 286 91 91 44 377 8 46 cML_o8 rIL_o8 2160 40 228 57825979 2692404018 = (67068219, 3922544738) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 286 91 91 44 377 8 46 cML_o8 rIL_o8 2160 40 188 67068219 3922544738 = (72854460, 4919200853) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 286 91 91 44 377 8 46 cML_o8 rIL_o8 2160 40 148 72854460 4919200853 = (75326820, 5438398059) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 286 91 91 44 377 8 46 cML_o8 rIL_o8 2160 40 108 75326820 5438398059 = (75668841, 5522182347) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 286 91 91 44 377 8 46 cML_o8 rIL_o8 2160 40 68 75668841 5522182347 = (75668841, 5522182347) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 286 91 91 44 377 8 46 cML_o8 rIL_o8 2160 40 28 75668841 5522182347 = (75668841, 5522182347) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 286 91 91 44 377 8 46 cML_o8 rIL_o8 2160 28 0 75668841 5522182347 = (75668841, 5522182347) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 286 91 91 44 377 8 = (75668841, 5522182347) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 91 + 377 = 40 + 428 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 428 = 40 + 388 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 388 = 40 + 348 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 348 = 40 + 308 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 308 = 40 + 268 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 268 = 40 + 228 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 228 = 40 + 188 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 188 = 40 + 148 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 148 = 40 + 108 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 108 = 40 + 68 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 68 = 40 + 28 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  exact hPK_o8_11
private theorem row_o8_ok : rowCheck win16.lo win16.hi 1 (win16.ones 8) = true := by
  change rowCheck 3221 3280 1 ⟨210, 286, 91, 91, 44, 8, 190306⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win16.o9: S=162, D=220, w=71, t=71, u=34, g=1, A=795
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 735, 769, 802, 834, 865, 895, 924, 952, 979, 1005, 1030, 1054, 1077, 1099, 1120, 1140, 1159, 1177, 1194, 1210, 1225, 1239, 1252, 1264, 1275, 1285, 1294, 1302, 1309, 1315, 1320, 1324, 1327, 1329]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222, 1257, 1293, 1329]
private theorem hMF_o9 : cFastB 71 71 34 291 71 71 = 1330 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1330 = 36 := by decide +kernel
private theorem hML_o9 : buildCMid 71 71 34 291 (nmin (220 + 1) 71) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1330 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 220 71 71 34 = (246715, 31370045, 11332475) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 162 71 71 34 80 141 0 = 947524 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 162 71 71 34 80 61 947524 = 7566065 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 162 71 71 34 61 0 7566065 = 11610375 := by decide +kernel
private theorem hTR_o9 : triRankFastB 162 220 71 71 34 = 11610375 := by
  apply triRankFastB_of_chunk
  rw [show 220 + 1 = 80 + 141 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 141 = 80 + 61 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 220 71 71 34 291 1 36 cML_o9 rIL_o9 1330 40 322 0 0 = (1198701, 6000426) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 220 71 71 34 291 1 36 cML_o9 rIL_o9 1330 40 282 1198701 6000426 = (8030436, 69632894) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 220 71 71 34 291 1 36 cML_o9 rIL_o9 1330 40 242 8030436 69632894 = (16537571, 284419933) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 220 71 71 34 291 1 36 cML_o9 rIL_o9 1330 40 202 16537571 284419933 = (23172835, 678922119) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 220 71 71 34 291 1 36 cML_o9 rIL_o9 1330 40 162 23172835 678922119 = (27683635, 1124261419) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 220 71 71 34 291 1 36 cML_o9 rIL_o9 1330 40 122 27683635 1124261419 = (30072605, 1451589937) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 220 71 71 34 291 1 36 cML_o9 rIL_o9 1330 40 82 30072605 1451589937 = (30664745, 1553547504) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 220 71 71 34 291 1 36 cML_o9 rIL_o9 1330 40 42 30664745 1553547504 = (30669030, 1554435143) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 220 71 71 34 291 1 36 cML_o9 rIL_o9 1330 40 2 30669030 1554435143 = (30669030, 1554435143) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 220 71 71 34 291 1 36 cML_o9 rIL_o9 1330 2 0 30669030 1554435143 = (30669030, 1554435143) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 220 71 71 34 291 1 = (30669030, 1554435143) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 71 + 291 = 40 + 322 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 322 = 40 + 282 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 282 = 40 + 242 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 242 = 40 + 202 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 202 = 40 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 162 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_8]
  exact hPK_o9_9
private theorem row_o9_ok : rowCheck win16.lo win16.hi 1 (win16.ones 9) = true := by
  change rowCheck 3221 3280 1 ⟨162, 220, 71, 71, 34, 1, 795⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win16.h0: S=33, D=45, w=13, t=13, u=6, g=1, A=84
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
private theorem row_h0_ok : rowCheck win16.lo win16.hi 2 (win16.h0) = true := by
  change rowCheck 3221 3280 2 ⟨33, 45, 13, 13, 6, 1, 84⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win16.h1: S=128, D=174, w=56, t=56, u=26, g=15, A=159
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 512, 537, 561, 584, 606, 627, 647, 666, 684, 701, 717, 732, 746, 759, 771, 782, 792, 801, 809, 816, 822, 827, 831, 834, 836]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510, 540, 570, 601, 632, 664, 696, 729, 762, 796, 830]
private theorem hMF_h1 : cFastB 56 56 26 230 56 56 = 837 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 837 = 28 := by decide +kernel
private theorem hML_h1 : buildCMid 56 56 26 230 (nmin (174 + 1) 56) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 15 837 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 174 56 56 26 = (123039, 12368070, 4445289) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 128 56 56 26 80 95 0 = 757182 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 128 56 56 26 80 15 757182 = 4498394 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 128 56 56 26 15 0 4498394 = 4578294 := by decide +kernel
private theorem hTR_h1 : triRankFastB 128 174 56 56 26 = 4578294 := by
  apply triRankFastB_of_chunk
  rw [show 174 + 1 = 80 + 95 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  rw [show 95 = 80 + 15 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_1]
  exact hTR_h1_2
private theorem hPK_h1_0 : pluckerChunk 174 56 56 26 230 15 28 cML_h1 rIL_h1 837 40 246 0 0 = (841701, 16008900) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 174 56 56 26 230 15 28 cML_h1 rIL_h1 837 40 206 841701 16008900 = (4423135, 117856575) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 174 56 56 26 230 15 28 cML_h1 rIL_h1 837 40 166 4423135 117856575 = (7197635, 292223975) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 174 56 56 26 230 15 28 cML_h1 rIL_h1 837 40 126 7197635 292223975 = (8632935, 438120919) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 174 56 56 26 230 15 28 cML_h1 rIL_h1 837 40 86 8632935 438120919 = (8887976, 472756990) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 174 56 56 26 230 15 28 cML_h1 rIL_h1 837 40 46 8887976 472756990 = (8887976, 472756990) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 174 56 56 26 230 15 28 cML_h1 rIL_h1 837 40 6 8887976 472756990 = (8887976, 472756990) := by decide +kernel
private theorem hPK_h1_7 : pluckerChunk 174 56 56 26 230 15 28 cML_h1 rIL_h1 837 6 0 8887976 472756990 = (8887976, 472756990) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 174 56 56 26 230 15 = (8887976, 472756990) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 56 + 230 = 40 + 246 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 246 = 40 + 206 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 206 = 40 + 166 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 166 = 40 + 126 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 126 = 40 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 86 = 40 + 46 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  rw [show 46 = 40 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_6]
  exact hPK_h1_7
private theorem row_h1_ok : rowCheck win16.lo win16.hi 2 (win16.h1) = true := by
  change rowCheck 3221 3280 2 ⟨128, 174, 56, 56, 26, 15, 159⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win16_ok : windowCheck win16 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
