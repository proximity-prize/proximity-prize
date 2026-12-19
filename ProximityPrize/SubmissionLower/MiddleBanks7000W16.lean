import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win16.o0: S=108, D=147, w=47, t=47, u=21, g=0, A=35206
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
  change rowCheck 3011 3110 1 ⟨108, 147, 47, 47, 21, 0, 35206⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win16.o1: S=121, D=165, w=53, t=53, u=24, g=1, A=170089
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 474, 497, 519, 540, 560, 579, 597, 614, 630, 645, 659, 672, 684, 695, 705, 714, 722, 729, 735, 740, 744, 747, 749]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726]
private theorem hMF_o1 : cFastB 53 53 24 218 53 53 = 750 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 750 = 27 := by decide +kernel
private theorem hML_o1 : buildCMid 53 53 24 218 (nmin (165 + 1) 53) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 750 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 165 53 53 24 = (104625, 9970250, 3570175) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 121 53 53 24 80 86 0 = 706242 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 121 53 53 24 80 6 706242 = 3661025 := by decide +kernel
private theorem hTR_o1_2 : triRankChunk 121 53 53 24 6 0 3661025 = 3667591 := by decide +kernel
private theorem hTR_o1 : triRankFastB 121 165 53 53 24 = 3667591 := by
  apply triRankFastB_of_chunk
  rw [show 165 + 1 = 80 + 86 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  rw [show 86 = 80 + 6 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_1]
  exact hTR_o1_2
private theorem hPK_o1_0 : pluckerChunk 165 53 53 24 218 1 27 cML_o1 rIL_o1 750 40 231 0 0 = (871451, 4373031) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 165 53 53 24 218 1 27 cML_o1 rIL_o1 750 40 191 871451 4373031 = (4425615, 48161200) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 165 53 53 24 218 1 27 cML_o1 rIL_o1 750 40 151 4425615 48161200 = (7350381, 166775936) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 165 53 53 24 218 1 27 cML_o1 rIL_o1 750 40 111 7350381 166775936 = (9082341, 303850156) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 165 53 53 24 218 1 27 cML_o1 rIL_o1 750 40 71 9082341 303850156 = (9660372, 370412435) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 165 53 53 24 218 1 27 cML_o1 rIL_o1 750 40 31 9660372 370412435 = (9677336, 372898954) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 165 53 53 24 218 1 27 cML_o1 rIL_o1 750 31 0 9677336 372898954 = (9677336, 372898954) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 165 53 53 24 218 1 = (9677336, 372898954) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 53 + 218 = 40 + 231 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 231 = 40 + 191 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 191 = 40 + 151 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 151 = 40 + 111 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 111 = 40 + 71 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 71 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win16.lo win16.hi 1 (win16.ones 1) = true := by
  change rowCheck 3011 3110 1 ⟨121, 165, 53, 53, 24, 1, 170089⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win16.o2: S=135, D=183, w=58, t=58, u=27, g=2, A=344034
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 545, 571, 596, 620, 643, 665, 686, 706, 725, 743, 760, 776, 791, 805, 818, 830, 841, 851, 860, 868, 875, 881, 886, 890, 893, 895]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891]
private theorem hMF_o2 : cFastB 58 58 27 241 58 58 = 896 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 896 = 29 := by decide +kernel
private theorem hML_o2 : buildCMid 58 58 27 241 (nmin (183 + 1) 58) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 896 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 183 58 58 27 = (138880, 14653856, 5201182) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 135 58 58 27 80 104 0 = 770563 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 135 58 58 27 80 24 770563 = 5177727 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 135 58 58 27 24 0 5177727 = 5483877 := by decide +kernel
private theorem hTR_o2 : triRankFastB 135 183 58 58 27 = 5483877 := by
  apply triRankFastB_of_chunk
  rw [show 183 + 1 = 80 + 104 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 104 = 80 + 24 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 183 58 58 27 241 2 29 cML_o2 rIL_o2 896 40 259 0 0 = (972601, 5848645) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 183 58 58 27 241 2 29 cML_o2 rIL_o2 896 40 219 972601 5848645 = (5489832, 61320557) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 183 58 58 27 241 2 29 cML_o2 rIL_o2 896 40 179 5489832 61320557 = (9643570, 219044362) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 183 58 58 27 241 2 29 cML_o2 rIL_o2 896 40 139 9643570 219044362 = (12384610, 428789122) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 183 58 58 27 241 2 29 cML_o2 rIL_o2 896 40 99 12384610 428789122 = (13697135, 578964095) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 183 58 58 27 241 2 29 cML_o2 rIL_o2 896 40 59 13697135 578964095 = (13898681, 608649998) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 183 58 58 27 241 2 29 cML_o2 rIL_o2 896 40 19 13898681 608649998 = (13898681, 608649998) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 183 58 58 27 241 2 29 cML_o2 rIL_o2 896 19 0 13898681 608649998 = (13898681, 608649998) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 183 58 58 27 241 2 = (13898681, 608649998) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 58 + 241 = 40 + 259 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 259 = 40 + 219 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 219 = 40 + 179 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 179 = 40 + 139 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 139 = 40 + 99 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 99 = 40 + 59 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 59 = 40 + 19 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  exact hPK_o2_7
private theorem row_o2_ok : rowCheck win16.lo win16.hi 1 (win16.ones 2) = true := by
  change rowCheck 3011 3110 1 ⟨135, 183, 58, 58, 27, 2, 344034⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win16.o3: S=149, D=203, w=63, t=63, u=30, g=3, A=1474823
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 619, 648, 676, 703, 729, 754, 778, 801, 823, 844, 864, 883, 901, 918, 934, 949, 963, 976, 988, 999, 1009, 1018, 1026, 1033, 1039, 1044, 1048, 1051, 1053]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038]
private theorem hMF_o3 : cFastB 63 63 30 266 63 63 = 1054 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 1054 = 32 := by decide +kernel
private theorem hML_o3 : buildCMid 63 63 30 266 (nmin (203 + 1) 63) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 1054 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 203 63 63 30 = (181815, 21224925, 7413030) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 149 63 63 30 80 124 0 = 772066 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 149 63 63 30 80 44 772066 = 6194981 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 149 63 63 30 44 0 6194981 = 7893836 := by decide +kernel
private theorem hTR_o3 : triRankFastB 149 203 63 63 30 = 7893836 := by
  apply triRankFastB_of_chunk
  rw [show 203 + 1 = 80 + 124 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 124 = 80 + 44 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 203 63 63 30 266 3 32 cML_o3 rIL_o3 1054 40 289 0 0 = (1085651, 7609537) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 203 63 63 30 266 3 32 cML_o3 rIL_o3 1054 40 249 1085651 7609537 = (6667681, 76932092) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 203 63 63 30 266 3 32 cML_o3 rIL_o3 1054 40 209 6667681 76932092 = (12408149, 280695274) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 203 63 63 30 266 3 32 cML_o3 rIL_o3 1054 40 169 12408149 280695274 = (16510749, 582680494) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 203 63 63 30 266 3 32 cML_o3 rIL_o3 1054 40 129 16510749 582680494 = (18926949, 854513714) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 203 63 63 30 266 3 32 cML_o3 rIL_o3 1054 40 89 18926949 854513714 = (19742934, 975921793) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 203 63 63 30 266 3 32 cML_o3 rIL_o3 1054 40 49 19742934 975921793 = (19774962, 981720694) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 203 63 63 30 266 3 32 cML_o3 rIL_o3 1054 40 9 19774962 981720694 = (19774962, 981720694) := by decide +kernel
private theorem hPK_o3_8 : pluckerChunk 203 63 63 30 266 3 32 cML_o3 rIL_o3 1054 9 0 19774962 981720694 = (19774962, 981720694) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 203 63 63 30 266 3 = (19774962, 981720694) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 63 + 266 = 40 + 289 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 289 = 40 + 249 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 249 = 40 + 209 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 209 = 40 + 169 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 169 = 40 + 129 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 129 = 40 + 89 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 89 = 40 + 49 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  rw [show 49 = 40 + 9 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_7]
  exact hPK_o3_8
private theorem row_o3_ok : rowCheck win16.lo win16.hi 1 (win16.ones 3) = true := by
  change rowCheck 3011 3110 1 ⟨149, 203, 63, 63, 30, 3, 1474823⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win16.o4: S=159, D=216, w=69, t=69, u=32, g=4, A=47561
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 726, 758, 789, 819, 848, 876, 903, 929, 954, 978, 1001, 1023, 1044, 1064, 1083, 1101, 1118, 1134, 1149, 1163, 1176, 1188, 1199, 1209, 1218, 1226, 1233, 1239, 1244, 1248, 1251, 1253]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230]
private theorem hMF_o4 : cFastB 69 69 32 285 69 69 = 1254 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1254 = 35 := by decide +kernel
private theorem hML_o4 : buildCMid 69 69 32 285 (nmin (216 + 1) 69) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1254 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 216 69 69 32 = (228855, 28531844, 10200608) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 159 69 69 32 80 137 0 = 898406 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 159 69 69 32 80 57 898406 = 7208325 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 159 69 69 32 57 0 7208325 = 10586153 := by decide +kernel
private theorem hTR_o4 : triRankFastB 159 216 69 69 32 = 10586153 := by
  apply triRankFastB_of_chunk
  rw [show 216 + 1 = 80 + 137 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 137 = 80 + 57 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 216 69 69 32 285 4 35 cML_o4 rIL_o4 1254 40 314 0 0 = (1157051, 9264456) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 216 69 69 32 285 4 35 cML_o4 rIL_o4 1254 40 274 1157051 9264456 = (7598203, 90705334) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 216 69 69 32 285 4 35 cML_o4 rIL_o4 1254 40 234 7598203 90705334 = (15096381, 333849457) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 216 69 69 32 285 4 35 cML_o4 rIL_o4 1254 40 194 15096381 333849457 = (20701579, 722721305) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 216 69 69 32 285 4 35 cML_o4 rIL_o4 1254 40 154 20701579 722721305 = (24300499, 1113582685) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 216 69 69 32 285 4 35 cML_o4 rIL_o4 1254 40 114 24300499 1113582685 = (25918785, 1350266839) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 216 69 69 32 285 4 35 cML_o4 rIL_o4 1254 40 74 25918785 1350266839 = (26137524, 1389547898) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 216 69 69 32 285 4 35 cML_o4 rIL_o4 1254 40 34 26137524 1389547898 = (26137524, 1389547898) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 216 69 69 32 285 4 35 cML_o4 rIL_o4 1254 34 0 26137524 1389547898 = (26137524, 1389547898) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 216 69 69 32 285 4 = (26137524, 1389547898) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 69 + 285 = 40 + 314 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 314 = 40 + 274 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 274 = 40 + 234 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 234 = 40 + 194 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 194 = 40 + 154 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 154 = 40 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 114 = 40 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 74 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  exact hPK_o4_8
private theorem row_o4_ok : rowCheck win16.lo win16.hi 1 (win16.ones 4) = true := by
  change rowCheck 3011 3110 1 ⟨159, 216, 69, 69, 32, 4, 47561⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win16.o5: S=180, D=246, w=77, t=77, u=36, g=5, A=5085
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 740, 777, 814, 851, 888, 924, 959, 993, 1026, 1058, 1089, 1119, 1148, 1176, 1203, 1229, 1254, 1278, 1301, 1323, 1344, 1364, 1383, 1401, 1418, 1434, 1449, 1463, 1476, 1488, 1499, 1509, 1518, 1526, 1533, 1539, 1544, 1548, 1551, 1553]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437, 1476, 1515]
private theorem hMF_o5 : cFastB 77 77 36 323 77 77 = 1554 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1554 = 39 := by decide +kernel
private theorem hML_o5 : buildCMid 77 77 36 323 (nmin (246 + 1) 77) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1554 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 246 77 77 36 = (324009, 45887548, 16142138) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 180 77 77 36 80 167 0 = 902230 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 180 77 77 36 80 87 902230 = 7801384 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 180 77 77 36 80 7 7801384 = 16864074 := by decide +kernel
private theorem hTR_o5_3 : triRankChunk 180 77 77 36 7 0 16864074 = 16878816 := by decide +kernel
private theorem hTR_o5 : triRankFastB 180 246 77 77 36 = 16878816 := by
  apply triRankFastB_of_chunk
  rw [show 246 + 1 = 80 + 167 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 167 = 80 + 87 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  rw [show 87 = 80 + 7 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_2]
  exact hTR_o5_3
private theorem hPK_o5_0 : pluckerChunk 246 77 77 36 323 5 39 cML_o5 rIL_o5 1554 40 360 0 0 = (1329601, 11969788) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 246 77 77 36 323 5 39 cML_o5 rIL_o5 1554 40 320 1329601 11969788 = (9223893, 114942948) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 246 77 77 36 323 5 39 cML_o5 rIL_o5 1554 40 280 9223893 114942948 = (20408281, 431671706) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 246 77 77 36 323 5 39 cML_o5 rIL_o5 1554 40 240 20408281 431671706 = (29391116, 997027066) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 246 77 77 36 323 5 39 cML_o5 rIL_o5 1554 40 200 29391116 997027066 = (35893036, 1662855246) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 246 77 77 36 323 5 39 cML_o5 rIL_o5 1554 40 160 35893036 1662855246 = (39908556, 2230966626) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 246 77 77 36 323 5 39 cML_o5 rIL_o5 1554 40 120 39908556 2230966626 = (41529906, 2520811785) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 246 77 77 36 323 5 39 cML_o5 rIL_o5 1554 40 80 41529906 2520811785 = (41692471, 2555317434) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 246 77 77 36 323 5 39 cML_o5 rIL_o5 1554 40 40 41692471 2555317434 = (41692471, 2555317434) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 246 77 77 36 323 5 39 cML_o5 rIL_o5 1554 40 0 41692471 2555317434 = (41692471, 2555317434) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 246 77 77 36 323 5 = (41692471, 2555317434) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 77 + 323 = 40 + 360 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 360 = 40 + 320 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 320 = 40 + 280 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 280 = 40 + 240 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 240 = 40 + 200 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 200 = 40 + 160 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 160 = 40 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 120 = 40 + 80 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 80 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  exact hPK_o5_9
private theorem row_o5_ok : rowCheck win16.lo win16.hi 1 (win16.ones 5) = true := by
  change rowCheck 3011 3110 1 ⟨180, 246, 77, 77, 36, 5, 5085⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win16.o6: S=194, D=267, w=88, t=88, u=42, g=6, A=5459
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 989, 1032, 1075, 1118, 1160, 1201, 1241, 1280, 1318, 1355, 1391, 1426, 1460, 1493, 1525, 1556, 1586, 1615, 1643, 1670, 1696, 1721, 1745, 1768, 1790, 1811, 1831, 1850, 1868, 1885, 1901, 1916, 1930, 1943, 1955, 1966, 1976, 1985, 1993, 2000, 2006, 2011, 2015, 2018, 2020]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659, 1701, 1743, 1786, 1829, 1873, 1917, 1962, 2007]
private theorem hMF_o6 : cFastB 88 88 42 355 88 88 = 2021 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 2021 = 44 := by decide +kernel
private theorem hML_o6 : buildCMid 88 88 42 355 (nmin (267 + 1) 88) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 2021 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 267 88 88 42 = (452704, 70053923, 25776006) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 194 88 88 42 80 188 0 = 1102583 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 194 88 88 42 80 108 1102583 = 9263473 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 194 88 88 42 80 28 9263473 = 24226862 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 194 88 88 42 28 0 24226862 = 24932287 := by decide +kernel
private theorem hTR_o6 : triRankFastB 194 267 88 88 42 = 24932287 := by
  apply triRankFastB_of_chunk
  rw [show 267 + 1 = 80 + 188 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 188 = 80 + 108 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 108 = 80 + 28 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  exact hTR_o6_3
private theorem hPK_o6_0 : pluckerChunk 267 88 88 42 355 6 44 cML_o6 rIL_o6 2021 40 403 0 0 = (1448601, 14486169) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 267 88 88 42 355 6 44 cML_o6 rIL_o6 2021 40 363 1448601 14486169 = (10153691, 136206109) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 267 88 88 42 355 6 44 cML_o6 rIL_o6 2021 40 323 10153691 136206109 = (26063248, 515682110) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 267 88 88 42 355 6 44 cML_o6 rIL_o6 2021 40 283 26063248 515682110 = (39776906, 1250611970) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 267 88 88 42 355 6 44 cML_o6 rIL_o6 2021 40 243 39776906 1250611970 = (50321166, 2224060470) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 267 88 88 42 355 6 44 cML_o6 rIL_o6 2021 40 203 50321166 2224060470 = (57631826, 3187379370) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 267 88 88 42 355 6 44 cML_o6 rIL_o6 2021 40 163 57631826 3187379370 = (61716030, 3883256819) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 267 88 88 42 355 6 44 cML_o6 rIL_o6 2021 40 123 61716030 3883256819 = (62993430, 4147822409) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 267 88 88 42 355 6 44 cML_o6 rIL_o6 2021 40 83 62993430 4147822409 = (63045230, 4160349005) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 267 88 88 42 355 6 44 cML_o6 rIL_o6 2021 40 43 63045230 4160349005 = (63045230, 4160349005) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 267 88 88 42 355 6 44 cML_o6 rIL_o6 2021 40 3 63045230 4160349005 = (63045230, 4160349005) := by decide +kernel
private theorem hPK_o6_11 : pluckerChunk 267 88 88 42 355 6 44 cML_o6 rIL_o6 2021 3 0 63045230 4160349005 = (63045230, 4160349005) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 267 88 88 42 355 6 = (63045230, 4160349005) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 88 + 355 = 40 + 403 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 403 = 40 + 363 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 363 = 40 + 323 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 323 = 40 + 283 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 283 = 40 + 243 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 243 = 40 + 203 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 203 = 40 + 163 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 163 = 40 + 123 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 123 = 40 + 83 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 83 = 40 + 43 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  rw [show 43 = 40 + 3 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_10]
  exact hPK_o6_11
private theorem row_o6_ok : rowCheck win16.lo win16.hi 1 (win16.ones 6) = true := by
  change rowCheck 3011 3110 1 ⟨194, 267, 88, 88, 42, 6, 5459⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win16.o7: S=209, D=281, w=92, t=92, u=42, g=7, A=4510
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 989, 1032, 1075, 1118, 1161, 1204, 1247, 1290, 1332, 1373, 1413, 1452, 1490, 1527, 1563, 1598, 1632, 1665, 1697, 1728, 1758, 1787, 1815, 1842, 1868, 1893, 1917, 1940, 1962, 1983, 2003, 2022, 2040, 2057, 2073, 2088, 2102, 2115, 2127, 2138, 2148, 2157, 2165, 2172, 2178, 2183, 2187, 2190, 2192]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852, 1896, 1941, 1986, 2032, 2078, 2125, 2172]
private theorem hMF_o7 : cFastB 92 92 42 373 92 92 = 2193 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 2193 = 46 := by decide +kernel
private theorem hML_o7 : buildCMid 92 92 42 373 (nmin (281 + 1) 92) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 2193 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 281 92 92 42 = (517548, 84212662, 30737260) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 209 92 92 42 80 202 0 = 1337190 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 209 92 92 42 80 122 1337190 = 10408299 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 209 92 92 42 80 42 10408299 = 29370847 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 209 92 92 42 42 0 29370847 = 31731590 := by decide +kernel
private theorem hTR_o7 : triRankFastB 209 281 92 92 42 = 31731590 := by
  apply triRankFastB_of_chunk
  rw [show 281 + 1 = 80 + 202 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 202 = 80 + 122 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 122 = 80 + 42 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 281 92 92 42 373 7 46 cML_o7 rIL_o7 2193 40 425 0 0 = (1525951, 16783527) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 281 92 92 42 373 7 46 cML_o7 rIL_o7 2193 40 385 1525951 16783527 = (10739991, 154743357) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 281 92 92 42 373 7 46 cML_o7 rIL_o7 2193 40 345 10739991 154743357 = (28733974, 581927592) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 281 92 92 42 373 7 46 cML_o7 rIL_o7 2193 40 305 28733974 581927592 = (44821663, 1418241891) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 281 92 92 42 373 7 46 cML_o7 rIL_o7 2193 40 265 44821663 1418241891 = (57504928, 2563765918) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 281 92 92 42 373 7 46 cML_o7 rIL_o7 2193 40 225 57504928 2563765918 = (66679428, 3755520938) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 281 92 92 42 373 7 46 cML_o7 rIL_o7 2193 40 185 66679428 3755520938 = (72345209, 4712822629) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 281 92 92 42 373 7 46 cML_o7 rIL_o7 2193 40 145 72345209 4712822629 = (74690479, 5197356093) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 281 92 92 42 373 7 46 cML_o7 rIL_o7 2193 40 105 74690479 5197356093 = (74985973, 5268712097) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 281 92 92 42 373 7 46 cML_o7 rIL_o7 2193 40 65 74985973 5268712097 = (74985973, 5268712097) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 281 92 92 42 373 7 46 cML_o7 rIL_o7 2193 40 25 74985973 5268712097 = (74985973, 5268712097) := by decide +kernel
private theorem hPK_o7_11 : pluckerChunk 281 92 92 42 373 7 46 cML_o7 rIL_o7 2193 25 0 74985973 5268712097 = (74985973, 5268712097) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 281 92 92 42 373 7 = (74985973, 5268712097) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 92 + 373 = 40 + 425 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 425 = 40 + 385 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 385 = 40 + 345 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 345 = 40 + 305 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 305 = 40 + 265 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 265 = 40 + 225 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 225 = 40 + 185 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 185 = 40 + 145 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 145 = 40 + 105 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 105 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_10]
  exact hPK_o7_11
private theorem row_o7_ok : rowCheck win16.lo win16.hi 1 (win16.ones 7) = true := by
  change rowCheck 3011 3110 1 ⟨209, 281, 92, 92, 42, 7, 4510⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win16.o8: S=203, D=276, w=90, t=90, u=41, g=8, A=622806
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 945, 987, 1029, 1071, 1113, 1155, 1197, 1239, 1280, 1320, 1359, 1397, 1434, 1470, 1505, 1539, 1572, 1604, 1635, 1665, 1694, 1722, 1749, 1775, 1800, 1824, 1847, 1869, 1890, 1910, 1929, 1947, 1964, 1980, 1995, 2009, 2022, 2034, 2045, 2055, 2064, 2072, 2079, 2085, 2090, 2094, 2097, 2099]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054]
private theorem hMF_o8 : cFastB 90 90 41 366 90 90 = 2100 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 2100 = 45 := by decide +kernel
private theorem hML_o8 : buildCMid 90 90 41 366 (nmin (276 + 1) 90) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 2100 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 276 90 90 41 = (487200, 77822675, 28302638) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 203 90 90 41 80 197 0 = 1189685 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 203 90 90 41 80 117 1189685 = 9704083 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 203 90 90 41 80 37 9704083 = 26990554 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 203 90 90 41 37 0 26990554 = 28599018 := by decide +kernel
private theorem hTR_o8 : triRankFastB 203 276 90 90 41 = 28599018 := by
  apply triRankFastB_of_chunk
  rw [show 276 + 1 = 80 + 197 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 197 = 80 + 117 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 117 = 80 + 37 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 276 90 90 41 366 8 45 cML_o8 rIL_o8 2100 40 416 0 0 = (1490251, 17882044) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 276 90 90 41 366 8 45 cML_o8 rIL_o8 2100 40 376 1490251 17882044 = (10469391, 161343414) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 276 90 90 41 366 8 45 cML_o8 rIL_o8 2100 40 336 10469391 161343414 = (27378237, 596253641) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 276 90 90 41 366 8 45 cML_o8 rIL_o8 2100 40 296 27378237 596253641 = (42114802, 1419775118) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 276 90 90 41 366 8 45 cML_o8 rIL_o8 2100 40 256 42114802 1419775118 = (53551402, 2503427918) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 276 90 90 41 366 8 45 cML_o8 rIL_o8 2100 40 216 53551402 2503427918 = (61628002, 3588088718) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 276 90 90 41 366 8 45 cML_o8 rIL_o8 2100 40 176 61628002 3588088718 = (66345893, 4405209762) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 276 90 90 41 366 8 45 cML_o8 rIL_o8 2100 40 136 66345893 4405209762 = (68009183, 4755289760) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 276 90 90 41 366 8 45 cML_o8 rIL_o8 2100 40 96 68009183 4755289760 = (68122997, 4783185753) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 276 90 90 41 366 8 45 cML_o8 rIL_o8 2100 40 56 68122997 4783185753 = (68122997, 4783185753) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 276 90 90 41 366 8 45 cML_o8 rIL_o8 2100 40 16 68122997 4783185753 = (68122997, 4783185753) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 276 90 90 41 366 8 45 cML_o8 rIL_o8 2100 16 0 68122997 4783185753 = (68122997, 4783185753) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 276 90 90 41 366 8 = (68122997, 4783185753) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 90 + 366 = 40 + 416 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 416 = 40 + 376 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 376 = 40 + 336 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 336 = 40 + 296 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 296 = 40 + 256 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 256 = 40 + 216 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 216 = 40 + 176 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 176 = 40 + 136 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 136 = 40 + 96 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 96 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  exact hPK_o8_11
private theorem row_o8_ok : rowCheck win16.lo win16.hi 1 (win16.ones 8) = true := by
  change rowCheck 3011 3110 1 ⟨203, 276, 90, 90, 41, 8, 622806⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win16.o9: S=174, D=235, w=79, t=79, u=34, g=1, A=709
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 735, 770, 805, 840, 875, 910, 945, 980, 1015, 1049, 1082, 1114, 1145, 1175, 1204, 1232, 1259, 1285, 1310, 1334, 1357, 1379, 1400, 1420, 1439, 1457, 1474, 1490, 1505, 1519, 1532, 1544, 1555, 1565, 1574, 1582, 1589, 1595, 1600, 1604, 1607, 1609]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222, 1257, 1293, 1329, 1366, 1403, 1441, 1479, 1518, 1557, 1597]
private theorem hMF_o9 : cFastB 79 79 34 314 79 79 = 1610 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1610 = 40 := by decide +kernel
private theorem hML_o9 : buildCMid 79 79 34 314 (nmin (235 + 1) 79) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1610 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 235 79 79 34 = (316365, 43197105, 16023630) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 174 79 79 34 80 156 0 = 1167133 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 174 79 79 34 80 76 1167133 = 8906616 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 174 79 79 34 76 0 8906616 = 15992396 := by decide +kernel
private theorem hTR_o9 : triRankFastB 174 235 79 79 34 = 15992396 := by
  apply triRankFastB_of_chunk
  rw [show 235 + 1 = 80 + 156 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 156 = 80 + 76 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 235 79 79 34 314 1 40 cML_o9 rIL_o9 1610 40 353 0 0 = (1287951, 6444261) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 235 79 79 34 314 1 40 cML_o9 rIL_o9 1610 40 313 1287951 6444261 = (8911281, 75325180) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 235 79 79 34 314 1 40 cML_o9 rIL_o9 1610 40 273 8911281 75325180 = (20203135, 314073992) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 235 79 79 34 314 1 40 cML_o9 rIL_o9 1610 40 233 20203135 314073992 = (29483363, 790776079) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 235 79 79 34 314 1 40 cML_o9 rIL_o9 1610 40 193 29483363 790776079 = (36222923, 1398760139) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 235 79 79 34 314 1 40 cML_o9 rIL_o9 1610 40 153 36222923 1398760139 = (40386549, 1936695031) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 235 79 79 34 314 1 40 cML_o9 rIL_o9 1610 40 113 40386549 1936695031 = (42090699, 2220329914) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 235 79 79 34 314 1 40 cML_o9 rIL_o9 1610 40 73 42090699 2220329914 = (42276387, 2257478679) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 235 79 79 34 314 1 40 cML_o9 rIL_o9 1610 40 33 42276387 2257478679 = (42276387, 2257478679) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 235 79 79 34 314 1 40 cML_o9 rIL_o9 1610 33 0 42276387 2257478679 = (42276387, 2257478679) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 235 79 79 34 314 1 = (42276387, 2257478679) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 79 + 314 = 40 + 353 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 353 = 40 + 313 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 313 = 40 + 273 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 273 = 40 + 233 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 233 = 40 + 193 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 193 = 40 + 153 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 153 = 40 + 113 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 113 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_8]
  exact hPK_o9_9
private theorem row_o9_ok : rowCheck win16.lo win16.hi 1 (win16.ones 9) = true := by
  change rowCheck 3011 3110 1 ⟨174, 235, 79, 79, 34, 1, 709⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win16.h0: S=38, D=52, w=15, t=15, u=7, g=1, A=72
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 51, 57, 62, 66, 69, 71]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69]
private theorem hMF_h0 : cFastB 15 15 7 67 15 15 = 72 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 72 = 8 := by decide +kernel
private theorem hML_h0 : buildCMid 15 15 7 67 (nmin (52 + 1) 15) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 72 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 52 15 15 7 = (3276, 97032, 31356) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 38 15 15 7 53 0 0 = 37152 := by decide +kernel
private theorem hTR_h0 : triRankFastB 38 52 15 15 7 = 37152 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 52 15 15 7 67 1 8 cML_h0 rIL_h0 72 40 42 0 0 = (74448, 742354) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 52 15 15 7 67 1 8 cML_h0 rIL_h0 72 40 2 74448 742354 = (89273, 1224849) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 52 15 15 7 67 1 8 cML_h0 rIL_h0 72 2 0 89273 1224849 = (89273, 1224849) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 52 15 15 7 67 1 = (89273, 1224849) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 15 + 67 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  exact hPK_h0_2
private theorem row_h0_ok : rowCheck win16.lo win16.hi 2 (win16.h0) = true := by
  change rowCheck 3011 3110 2 ⟨38, 52, 15, 15, 7, 1, 72⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win16.h1: S=123, D=168, w=54, t=54, u=26, g=16, A=169
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 458, 483, 507, 530, 552, 573, 593, 612, 630, 647, 663, 678, 692, 705, 717, 728, 738, 747, 755, 762, 768, 773, 777, 780, 782]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553, 584, 616, 648, 681, 714, 748, 782]
private theorem hMF_h1 : cFastB 54 54 26 222 54 54 = 783 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 783 = 27 := by decide +kernel
private theorem hML_h1 : buildCMid 54 54 26 222 (nmin (168 + 1) 54) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 16 783 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 168 54 54 26 = (111186, 10789479, 3879936) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 123 54 54 26 80 89 0 = 718202 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 123 54 54 26 80 9 718202 = 3932742 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 123 54 54 26 9 0 3932742 = 3952047 := by decide +kernel
private theorem hTR_h1 : triRankFastB 123 168 54 54 26 = 3952047 := by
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
private theorem row_h1_ok : rowCheck win16.lo win16.hi 2 (win16.h1) = true := by
  change rowCheck 3011 3110 2 ⟨123, 168, 54, 54, 26, 16, 169⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win16_ok : windowCheck win16 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
