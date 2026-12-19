import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win17.o0: S=108, D=147, w=47, t=47, u=21, g=0, A=36505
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
  change rowCheck 3111 3210 1 ⟨108, 147, 47, 47, 21, 0, 36505⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win17.o1: S=122, D=166, w=53, t=53, u=24, g=1, A=39869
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
private theorem row_o1_ok : rowCheck win17.lo win17.hi 1 (win17.ones 1) = true := by
  change rowCheck 3111 3210 1 ⟨122, 166, 53, 53, 24, 1, 39869⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win17.o2: S=135, D=183, w=59, t=59, u=28, g=2, A=62649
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
private theorem row_o2_ok : rowCheck win17.lo win17.hi 1 (win17.ones 2) = true := by
  change rowCheck 3111 3210 1 ⟨135, 183, 59, 59, 28, 2, 62649⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win17.o3: S=150, D=203, w=65, t=65, u=30, g=3, A=19033
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 681, 710, 738, 765, 791, 816, 840, 863, 885, 906, 926, 945, 963, 980, 996, 1011, 1025, 1038, 1050, 1061, 1071, 1080, 1088, 1095, 1101, 1106, 1110, 1113, 1115]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104]
private theorem hMF_o3 : cFastB 65 65 30 268 65 65 = 1116 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 1116 = 33 := by decide +kernel
private theorem hML_o3 : buildCMid 65 65 30 268 (nmin (203 + 1) 65) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 1116 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 203 65 65 30 = (191394, 22431786, 8030860) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 150 65 65 30 80 124 0 = 875242 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 150 65 65 30 80 44 875242 = 6670630 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 150 65 65 30 44 0 6670630 = 8394975 := by decide +kernel
private theorem hTR_o3 : triRankFastB 150 203 65 65 30 = 8394975 := by
  apply triRankFastB_of_chunk
  rw [show 203 + 1 = 80 + 124 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 124 = 80 + 44 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 203 65 65 30 268 3 33 cML_o3 rIL_o3 1116 40 293 0 0 = (1085651, 7609537) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 203 65 65 30 268 3 33 cML_o3 rIL_o3 1116 40 253 1085651 7609537 = (6816171, 77040163) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 203 65 65 30 268 3 33 cML_o3 rIL_o3 1116 40 213 6816171 77040163 = (12929794, 283572432) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 203 65 65 30 268 3 33 cML_o3 rIL_o3 1116 40 173 12929794 283572432 = (17328553, 597598678) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 203 65 65 30 268 3 33 cML_o3 rIL_o3 1116 40 133 17328553 597598678 = (19941713, 885871238) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 203 65 65 30 268 3 33 cML_o3 rIL_o3 1116 40 93 19941713 885871238 = (20855458, 1020003757) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 203 65 65 30 268 3 33 cML_o3 rIL_o3 1116 40 53 20855458 1020003757 = (20899183, 1027837550) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 203 65 65 30 268 3 33 cML_o3 rIL_o3 1116 40 13 20899183 1027837550 = (20899183, 1027837550) := by decide +kernel
private theorem hPK_o3_8 : pluckerChunk 203 65 65 30 268 3 33 cML_o3 rIL_o3 1116 13 0 20899183 1027837550 = (20899183, 1027837550) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 203 65 65 30 268 3 = (20899183, 1027837550) := by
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
  change rowCheck 3111 3210 1 ⟨150, 203, 65, 65, 30, 3, 19033⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win17.o4: S=173, D=235, w=74, t=74, u=34, g=4, A=3402
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 735, 770, 805, 840, 874, 907, 939, 970, 1000, 1029, 1057, 1084, 1110, 1135, 1159, 1182, 1204, 1225, 1245, 1264, 1282, 1299, 1315, 1330, 1344, 1357, 1369, 1380, 1390, 1399, 1407, 1414, 1420, 1425, 1429, 1432, 1434]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266, 1302, 1339, 1376, 1414]
private theorem hMF_o4 : cFastB 74 74 34 309 74 74 = 1435 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1435 = 37 := by decide +kernel
private theorem hML_o4 : buildCMid 74 74 34 309 (nmin (235 + 1) 74) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1435 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 235 74 74 34 = (285565, 38663205, 13652380) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 173 74 74 34 80 156 0 = 922287 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 173 74 74 34 80 76 922287 = 7682440 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 173 74 74 34 76 0 7682440 = 14403980 := by decide +kernel
private theorem hTR_o4 : triRankFastB 173 235 74 74 34 = 14403980 := by
  apply triRankFastB_of_chunk
  rw [show 235 + 1 = 80 + 156 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 156 = 80 + 76 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 235 74 74 34 309 4 37 cML_o4 rIL_o4 1435 40 343 0 0 = (1270101, 10165797) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 235 74 74 34 309 4 37 cML_o4 rIL_o4 1435 40 303 1270101 10165797 = (8683231, 100547496) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 235 74 74 34 309 4 37 cML_o4 rIL_o4 1435 40 263 8683231 100547496 = (18436456, 380883709) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 235 74 74 34 309 4 37 cML_o4 rIL_o4 1435 40 223 18436456 380883709 = (26122494, 872285456) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 235 74 74 34 309 4 37 cML_o4 rIL_o4 1435 40 183 26122494 872285456 = (31515314, 1429710536) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 235 74 74 34 309 4 37 cML_o4 rIL_o4 1435 40 143 31515314 1429710536 = (34612529, 1869882385) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 235 74 74 34 309 4 37 cML_o4 rIL_o4 1435 40 103 34612529 1869882385 = (35610069, 2047943620) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 235 74 74 34 309 4 37 cML_o4 rIL_o4 1435 40 63 35610069 2047943620 = (35648322, 2056049068) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 235 74 74 34 309 4 37 cML_o4 rIL_o4 1435 40 23 35648322 2056049068 = (35648322, 2056049068) := by decide +kernel
private theorem hPK_o4_9 : pluckerChunk 235 74 74 34 309 4 37 cML_o4 rIL_o4 1435 23 0 35648322 2056049068 = (35648322, 2056049068) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 235 74 74 34 309 4 = (35648322, 2056049068) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 74 + 309 = 40 + 343 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 343 = 40 + 303 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 303 = 40 + 263 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 263 = 40 + 223 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 223 = 40 + 183 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 183 = 40 + 143 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 143 = 40 + 103 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 103 = 40 + 63 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  rw [show 63 = 40 + 23 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_8]
  exact hPK_o4_9
private theorem row_o4_ok : rowCheck win17.lo win17.hi 1 (win17.ones 4) = true := by
  change rowCheck 3111 3210 1 ⟨173, 235, 74, 74, 34, 4, 3402⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win17.o5: S=187, D=255, w=82, t=82, u=38, g=5, A=2842
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 819, 858, 897, 936, 975, 1014, 1052, 1089, 1125, 1160, 1194, 1227, 1259, 1290, 1320, 1349, 1377, 1404, 1430, 1455, 1479, 1502, 1524, 1545, 1565, 1584, 1602, 1619, 1635, 1650, 1664, 1677, 1689, 1700, 1710, 1719, 1727, 1734, 1740, 1745, 1749, 1752, 1754]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437, 1476, 1515, 1555, 1595, 1636, 1677, 1719]
private theorem hMF_o5 : cFastB 82 82 38 337 82 82 = 1755 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1755 = 41 := by decide +kernel
private theorem hML_o5 : buildCMid 82 82 38 337 (nmin (255 + 1) 82) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1755 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 255 82 82 38 = (377325, 55584945, 19996990) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 187 82 82 38 80 176 0 = 1034142 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 187 82 82 38 80 96 1034142 = 8634210 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 187 82 82 38 80 16 8634210 = 20236428 := by decide +kernel
private theorem hTR_o5_3 : triRankChunk 187 82 82 38 16 0 20236428 = 20379840 := by decide +kernel
private theorem hTR_o5 : triRankFastB 187 255 82 82 38 = 20379840 := by
  apply triRankFastB_of_chunk
  rw [show 255 + 1 = 80 + 176 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 176 = 80 + 96 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  rw [show 96 = 80 + 16 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_2]
  exact hTR_o5_3
private theorem hPK_o5_0 : pluckerChunk 255 82 82 38 337 5 41 cML_o5 rIL_o5 1755 40 379 0 0 = (1383151, 12450289) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 255 82 82 38 337 5 41 cML_o5 rIL_o5 1755 40 339 1383151 12450289 = (9656941, 119950524) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 255 82 82 38 337 5 41 cML_o5 rIL_o5 1755 40 299 9656941 119950524 = (22947434, 456484795) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 255 82 82 38 337 5 41 cML_o5 rIL_o5 1755 40 259 22947434 456484795 = (33930986, 1089193858) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 255 82 82 38 337 5 41 cML_o5 rIL_o5 1755 40 219 33930986 1089193858 = (42129606, 1883078698) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 255 82 82 38 337 5 41 cML_o5 rIL_o5 1755 40 179 42129606 1883078698 = (47520226, 2616813138) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 255 82 82 38 337 5 41 cML_o5 rIL_o5 1755 40 139 47520226 2616813138 = (50138521, 3072737840) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 255 82 82 38 337 5 41 cML_o5 rIL_o5 1755 40 99 50138521 3072737840 = (50657371, 3181321950) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 255 82 82 38 337 5 41 cML_o5 rIL_o5 1755 40 59 50657371 3181321950 = (50657754, 3181417116) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 255 82 82 38 337 5 41 cML_o5 rIL_o5 1755 40 19 50657754 3181417116 = (50657754, 3181417116) := by decide +kernel
private theorem hPK_o5_10 : pluckerChunk 255 82 82 38 337 5 41 cML_o5 rIL_o5 1755 19 0 50657754 3181417116 = (50657754, 3181417116) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 255 82 82 38 337 5 = (50657754, 3181417116) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 82 + 337 = 40 + 379 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 379 = 40 + 339 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 339 = 40 + 299 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 299 = 40 + 259 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 259 = 40 + 219 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 219 = 40 + 179 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 179 = 40 + 139 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 139 = 40 + 99 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 99 = 40 + 59 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  rw [show 59 = 40 + 19 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_9]
  exact hPK_o5_10
private theorem row_o5_ok : rowCheck win17.lo win17.hi 1 (win17.ones 5) = true := by
  change rowCheck 3111 3210 1 ⟨187, 255, 82, 82, 38, 5, 2842⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win17.o6: S=186, D=253, w=80, t=80, u=36, g=6, A=131325
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 740, 777, 814, 851, 888, 925, 962, 999, 1035, 1070, 1104, 1137, 1169, 1200, 1230, 1259, 1287, 1314, 1340, 1365, 1389, 1412, 1434, 1455, 1475, 1494, 1512, 1529, 1545, 1560, 1574, 1587, 1599, 1610, 1620, 1629, 1637, 1644, 1650, 1655, 1659, 1662, 1664]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659]
private theorem hMF_o6 : cFastB 80 80 36 333 80 80 = 1665 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1665 = 40 := by decide +kernel
private theorem hML_o6 : buildCMid 80 80 36 333 (nmin (253 + 1) 80) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1665 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 253 80 80 36 = (356310, 51964095, 18390036) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 186 80 80 36 80 174 0 = 982308 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 186 80 80 36 80 94 982308 = 8287109 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 186 80 80 36 80 14 8287109 = 19167974 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 186 80 80 36 14 0 19167974 = 19266674 := by decide +kernel
private theorem hTR_o6 : triRankFastB 186 253 80 80 36 = 19266674 := by
  apply triRankFastB_of_chunk
  rw [show 253 + 1 = 80 + 174 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 174 = 80 + 94 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 94 = 80 + 14 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  exact hTR_o6_3
private theorem hPK_o6_0 : pluckerChunk 253 80 80 36 333 6 40 cML_o6 rIL_o6 1665 40 373 0 0 = (1365301, 13655423) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 253 80 80 36 333 6 40 cML_o6 rIL_o6 1665 40 333 1365301 13655423 = (9514975, 127804998) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 253 80 80 36 333 6 40 cML_o6 rIL_o6 1665 40 293 9514975 127804998 = (21887670, 474988987) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 253 80 80 36 333 6 40 cML_o6 rIL_o6 1665 40 253 21887670 474988987 = (31942445, 1099081315) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 253 80 80 36 333 6 40 cML_o6 rIL_o6 1665 40 213 31942445 1099081315 = (39342945, 1850339615) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 253 80 80 36 333 6 40 cML_o6 rIL_o6 1665 40 173 39342945 1850339615 = (44079445, 2516981915) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 253 80 80 36 333 6 40 cML_o6 rIL_o6 1665 40 133 44079445 2516981915 = (46205590, 2896568114) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 253 80 80 36 333 6 40 cML_o6 rIL_o6 1665 40 93 46205590 2896568114 = (46520800, 2963673036) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 253 80 80 36 333 6 40 cML_o6 rIL_o6 1665 40 53 46520800 2963673036 = (46520800, 2963673036) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 253 80 80 36 333 6 40 cML_o6 rIL_o6 1665 40 13 46520800 2963673036 = (46520800, 2963673036) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 253 80 80 36 333 6 40 cML_o6 rIL_o6 1665 13 0 46520800 2963673036 = (46520800, 2963673036) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 253 80 80 36 333 6 = (46520800, 2963673036) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 80 + 333 = 40 + 373 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 373 = 40 + 333 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 333 = 40 + 293 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 293 = 40 + 253 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 253 = 40 + 213 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 213 = 40 + 173 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 173 = 40 + 133 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 133 = 40 + 93 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 93 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  exact hPK_o6_10
private theorem row_o6_ok : rowCheck win17.lo win17.hi 1 (win17.ones 6) = true := by
  change rowCheck 3111 3210 1 ⟨186, 253, 80, 80, 36, 6, 131325⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win17.o7: S=199, D=271, w=85, t=85, u=38, g=7, A=351025
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 819, 858, 897, 936, 975, 1014, 1053, 1092, 1131, 1169, 1206, 1242, 1277, 1311, 1344, 1376, 1407, 1437, 1466, 1494, 1521, 1547, 1572, 1596, 1619, 1641, 1662, 1682, 1701, 1719, 1736, 1752, 1767, 1781, 1794, 1806, 1817, 1827, 1836, 1844, 1851, 1857, 1862, 1866, 1869, 1871]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852]
private theorem hMF_o7 : cFastB 85 85 38 356 85 85 = 1872 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1872 = 43 := by decide +kernel
private theorem hML_o7 : buildCMid 85 85 38 356 (nmin (271 + 1) 85) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1872 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 271 85 85 38 = (429624, 67045368, 23558028) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 199 85 85 38 80 192 0 = 1000752 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 199 85 85 38 80 112 1000752 = 8639777 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 199 85 85 38 80 32 8639777 = 23791497 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 199 85 85 38 32 0 23791497 = 24843185 := by decide +kernel
private theorem hTR_o7 : triRankFastB 199 271 85 85 38 = 24843185 := by
  apply triRankFastB_of_chunk
  rw [show 271 + 1 = 80 + 192 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 192 = 80 + 112 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 112 = 80 + 32 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 271 85 85 38 356 7 43 cML_o7 rIL_o7 1872 40 401 0 0 = (1466451, 16130637) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 271 85 85 38 356 7 43 cML_o7 rIL_o7 1872 40 361 1466451 16130637 = (10288293, 148294059) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 271 85 85 38 356 7 43 cML_o7 rIL_o7 1872 40 321 10288293 148294059 = (25365343, 551152920) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 271 85 85 38 356 7 43 cML_o7 rIL_o7 1872 40 281 25365343 551152920 = (38072747, 1300999022) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 271 85 85 38 356 7 43 cML_o7 rIL_o7 1872 40 241 38072747 1300999022 = (47811707, 2258205342) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 271 85 85 38 356 7 43 cML_o7 rIL_o7 1872 40 201 47811707 2258205342 = (54555467, 3187322062) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 271 85 85 38 356 7 43 cML_o7 rIL_o7 1872 40 161 54555467 3187322062 = (58307913, 3849503493) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 271 85 85 38 356 7 43 cML_o7 rIL_o7 1872 40 121 58307913 3849503493 = (59441743, 4091203678) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 271 85 85 38 356 7 43 cML_o7 rIL_o7 1872 40 81 59441743 4091203678 = (59478991, 4100438549) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 271 85 85 38 356 7 43 cML_o7 rIL_o7 1872 40 41 59478991 4100438549 = (59478991, 4100438549) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 271 85 85 38 356 7 43 cML_o7 rIL_o7 1872 40 1 59478991 4100438549 = (59478991, 4100438549) := by decide +kernel
private theorem hPK_o7_11 : pluckerChunk 271 85 85 38 356 7 43 cML_o7 rIL_o7 1872 1 0 59478991 4100438549 = (59478991, 4100438549) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 271 85 85 38 356 7 = (59478991, 4100438549) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 85 + 356 = 40 + 401 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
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
private theorem row_o7_ok : rowCheck win17.lo win17.hi 1 (win17.ones 7) = true := by
  change rowCheck 3111 3210 1 ⟨199, 271, 85, 85, 38, 7, 351025⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win17.o8: S=208, D=283, w=90, t=90, u=41, g=8, A=1748212
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 945, 987, 1029, 1071, 1113, 1155, 1197, 1239, 1280, 1320, 1359, 1397, 1434, 1470, 1505, 1539, 1572, 1604, 1635, 1665, 1694, 1722, 1749, 1775, 1800, 1824, 1847, 1869, 1890, 1910, 1929, 1947, 1964, 1980, 1995, 2009, 2022, 2034, 2045, 2055, 2064, 2072, 2079, 2085, 2090, 2094, 2097, 2099]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054]
private theorem hMF_o8 : cFastB 90 90 41 373 90 90 = 2100 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 2100 = 45 := by decide +kernel
private theorem hML_o8 : buildCMid 90 90 41 373 (nmin (283 + 1) 90) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 2100 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 283 90 90 41 = (501900, 81938675, 29179101) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 208 90 90 41 80 204 0 = 1103262 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 208 90 90 41 80 124 1103262 = 9345545 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 208 90 90 41 80 44 9345545 = 27622885 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 208 90 90 41 44 0 27622885 = 30290109 := by decide +kernel
private theorem hTR_o8 : triRankFastB 208 283 90 90 41 = 30290109 := by
  apply triRankFastB_of_chunk
  rw [show 283 + 1 = 80 + 204 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 204 = 80 + 124 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 124 = 80 + 44 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 283 90 90 41 373 8 45 cML_o8 rIL_o8 2100 40 423 0 0 = (1531901, 18380717) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 283 90 90 41 373 8 45 cML_o8 rIL_o8 2100 40 383 1531901 18380717 = (10785091, 166173337) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 283 90 90 41 373 8 45 cML_o8 rIL_o8 2100 40 343 10785091 166173337 = (28265774, 615735516) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 283 90 90 41 373 8 45 cML_o8 rIL_o8 2100 40 303 28265774 615735516 = (43590339, 1472517038) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 283 90 90 41 373 8 45 cML_o8 rIL_o8 2100 40 263 43590339 1472517038 = (55614939, 2612529638) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 283 90 90 41 373 8 45 cML_o8 rIL_o8 2100 40 223 55614939 2612529638 = (64279539, 3777070238) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 283 90 90 41 373 8 45 cML_o8 rIL_o8 2100 40 183 64279539 3777070238 = (69584178, 4697346481) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 283 90 90 41 373 8 45 cML_o8 rIL_o8 2100 40 143 69584178 4697346481 = (71711213, 5146354516) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 283 90 90 41 373 8 45 cML_o8 rIL_o8 2100 40 103 71711213 5146354516 = (71945389, 5203912528) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 283 90 90 41 373 8 45 cML_o8 rIL_o8 2100 40 63 71945389 5203912528 = (71945389, 5203912528) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 283 90 90 41 373 8 45 cML_o8 rIL_o8 2100 40 23 71945389 5203912528 = (71945389, 5203912528) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 283 90 90 41 373 8 45 cML_o8 rIL_o8 2100 23 0 71945389 5203912528 = (71945389, 5203912528) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 283 90 90 41 373 8 = (71945389, 5203912528) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 90 + 373 = 40 + 423 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 423 = 40 + 383 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 383 = 40 + 343 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 343 = 40 + 303 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 303 = 40 + 263 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 263 = 40 + 223 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 223 = 40 + 183 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 183 = 40 + 143 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 143 = 40 + 103 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 103 = 40 + 63 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 63 = 40 + 23 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  exact hPK_o8_11
private theorem row_o8_ok : rowCheck win17.lo win17.hi 1 (win17.ones 8) = true := by
  change rowCheck 3111 3210 1 ⟨208, 283, 90, 90, 41, 8, 1748212⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win17.o9: S=160, D=217, w=70, t=70, u=33, g=1, A=796
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 663, 697, 731, 764, 796, 827, 857, 886, 914, 941, 967, 992, 1016, 1039, 1061, 1082, 1102, 1121, 1139, 1156, 1172, 1187, 1201, 1214, 1226, 1237, 1247, 1256, 1264, 1271, 1277, 1282, 1286, 1289, 1291]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222, 1257]
private theorem hMF_o9 : cFastB 70 70 33 287 70 70 = 1292 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1292 = 35 := by decide +kernel
private theorem hML_o9 : buildCMid 70 70 33 287 (nmin (217 + 1) 70) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1292 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 217 70 70 33 = (236436, 29651077, 10699001) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 160 70 70 33 80 138 0 = 940595 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 160 70 70 33 80 58 940595 = 7447035 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 160 70 70 33 58 0 7447035 = 11010645 := by decide +kernel
private theorem hTR_o9 : triRankFastB 160 217 70 70 33 = 11010645 := by
  apply triRankFastB_of_chunk
  rw [show 217 + 1 = 80 + 138 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 138 = 80 + 58 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 217 70 70 33 287 1 35 cML_o9 rIL_o9 1292 40 317 0 0 = (1180851, 5911659) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 217 70 70 33 287 1 35 cML_o9 rIL_o9 1292 40 277 1180851 5911659 = (7841590, 68487282) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 217 70 70 33 287 1 35 cML_o9 rIL_o9 1292 40 237 7841590 68487282 = (15938783, 278458698) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 217 70 70 33 287 1 35 cML_o9 rIL_o9 1292 40 197 15938783 278458698 = (22194494, 657515206) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 217 70 70 33 287 1 35 cML_o9 rIL_o9 1292 40 157 22194494 657515206 = (26385334, 1075972246) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 217 70 70 33 287 1 35 cML_o9 rIL_o9 1292 40 117 26385334 1075972246 = (28519084, 1370340631) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 217 70 70 33 287 1 35 cML_o9 rIL_o9 1292 40 77 28519084 1370340631 = (28978614, 1449641962) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 217 70 70 33 287 1 35 cML_o9 rIL_o9 1292 40 37 28978614 1449641962 = (28979313, 1449788257) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 217 70 70 33 287 1 35 cML_o9 rIL_o9 1292 37 0 28979313 1449788257 = (28979313, 1449788257) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 217 70 70 33 287 1 = (28979313, 1449788257) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 70 + 287 = 40 + 317 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 317 = 40 + 277 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 277 = 40 + 237 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 237 = 40 + 197 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 197 = 40 + 157 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 157 = 40 + 117 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 117 = 40 + 77 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 77 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  exact hPK_o9_8
private theorem row_o9_ok : rowCheck win17.lo win17.hi 1 (win17.ones 9) = true := by
  change rowCheck 3111 3210 1 ⟨160, 217, 70, 70, 33, 1, 796⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win17.h0: S=37, D=50, w=15, t=15, u=7, g=1, A=70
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
private theorem row_h0_ok : rowCheck win17.lo win17.hi 2 (win17.h0) = true := by
  change rowCheck 3111 3210 2 ⟨37, 50, 15, 15, 7, 1, 70⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win17.h1: S=124, D=168, w=54, t=54, u=26, g=16, A=169
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 458, 483, 507, 530, 552, 573, 593, 612, 630, 647, 663, 678, 692, 705, 717, 728, 738, 747, 755, 762, 768, 773, 777, 780, 782]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553, 584, 616, 648, 681, 714, 748, 782]
private theorem hMF_h1 : cFastB 54 54 26 222 54 54 = 783 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 783 = 27 := by decide +kernel
private theorem hML_h1 : buildCMid 54 54 26 222 (nmin (168 + 1) 54) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 16 783 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 168 54 54 26 = (111186, 10789479, 3879936) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 124 54 54 26 80 89 0 = 746046 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 124 54 54 26 80 9 746046 = 4008456 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 124 54 54 26 9 0 4008456 = 4027926 := by decide +kernel
private theorem hTR_h1 : triRankFastB 124 168 54 54 26 = 4027926 := by
  apply triRankFastB_of_chunk
  rw [show 168 + 1 = 80 + 89 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  rw [show 89 = 80 + 9 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_1]
  exact hTR_h1_2
private theorem hPK_h1_0 : pluckerChunk 168 54 54 26 222 16 27 cML_h1 rIL_h1 783 40 236 0 0 = (800051, 16018728) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 168 54 54 26 222 16 27 cML_h1 rIL_h1 783 40 196 800051 16018728 = (4010909, 113784779) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 168 54 54 26 222 16 27 cML_h1 rIL_h1 783 40 156 4010909 113784779 = (6349569, 267936839) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 168 54 54 26 222 16 27 cML_h1 rIL_h1 783 40 116 6349569 267936839 = (7435685, 381201345) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 168 54 54 26 222 16 27 cML_h1 rIL_h1 783 40 76 7435685 381201345 = (7549106, 396773133) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 168 54 54 26 222 16 27 cML_h1 rIL_h1 783 40 36 7549106 396773133 = (7549106, 396773133) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 168 54 54 26 222 16 27 cML_h1 rIL_h1 783 36 0 7549106 396773133 = (7549106, 396773133) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 168 54 54 26 222 16 = (7549106, 396773133) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 54 + 222 = 40 + 236 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 236 = 40 + 196 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 196 = 40 + 156 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 156 = 40 + 116 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 116 = 40 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 76 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  exact hPK_h1_6
private theorem row_h1_ok : rowCheck win17.lo win17.hi 2 (win17.h1) = true := by
  change rowCheck 3111 3210 2 ⟨124, 168, 54, 54, 26, 16, 169⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win17_ok : windowCheck win17 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
