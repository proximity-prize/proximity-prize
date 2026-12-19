import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win19.o0: S=108, D=147, w=47, t=47, u=21, g=0, A=39273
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
private theorem row_o0_ok : rowCheck win19.lo win19.hi 1 (win19.ones 0) = true := by
  change rowCheck 3321 3420 1 ⟨108, 147, 47, 47, 21, 0, 39273⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win19.o1: S=124, D=169, w=53, t=53, u=24, g=1, A=44552
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 474, 497, 519, 540, 560, 579, 597, 614, 630, 645, 659, 672, 684, 695, 705, 714, 722, 729, 735, 740, 744, 747, 749]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726]
private theorem hMF_o1 : cFastB 53 53 24 222 53 53 = 750 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 750 = 27 := by decide +kernel
private theorem hML_o1 : buildCMid 53 53 24 222 (nmin (169 + 1) 53) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 750 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 169 53 53 24 = (107625, 10472750, 3675275) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 124 53 53 24 80 90 0 = 679605 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 124 53 53 24 80 10 679605 = 3858975 := by decide +kernel
private theorem hTR_o1_2 : triRankChunk 124 53 53 24 10 0 3858975 = 3884770 := by decide +kernel
private theorem hTR_o1 : triRankFastB 124 169 53 53 24 = 3884770 := by
  apply triRankFastB_of_chunk
  rw [show 169 + 1 = 80 + 90 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  rw [show 90 = 80 + 10 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_1]
  exact hTR_o1_2
private theorem hPK_o1_0 : pluckerChunk 169 53 53 24 222 1 27 cML_o1 rIL_o1 750 40 235 0 0 = (895251, 4491387) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 169 53 53 24 222 1 27 cML_o1 rIL_o1 750 40 195 895251 4491387 = (4560515, 49658040) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 169 53 53 24 222 1 27 cML_o1 rIL_o1 750 40 155 4560515 49658040 = (7605281, 173313712) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 169 53 53 24 222 1 27 cML_o1 rIL_o1 750 40 115 7605281 173313712 = (9457241, 320200092) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 169 53 53 24 222 1 27 cML_o1 rIL_o1 750 40 75 9457241 320200092 = (10138777, 399137348) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 169 53 53 24 222 1 27 cML_o1 rIL_o1 750 40 35 10138777 399137348 = (10171432, 403939132) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 169 53 53 24 222 1 27 cML_o1 rIL_o1 750 35 0 10171432 403939132 = (10171432, 403939132) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 169 53 53 24 222 1 = (10171432, 403939132) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 53 + 222 = 40 + 235 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 235 = 40 + 195 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 195 = 40 + 155 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 155 = 40 + 115 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 115 = 40 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 75 = 40 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win19.lo win19.hi 1 (win19.ones 1) = true := by
  change rowCheck 3321 3420 1 ⟨124, 169, 53, 53, 24, 1, 44552⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win19.o2: S=138, D=188, w=59, t=59, u=28, g=2, A=65417
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 550, 577, 603, 628, 652, 675, 697, 718, 738, 757, 775, 792, 808, 823, 837, 850, 862, 873, 883, 892, 900, 907, 913, 918, 922, 925, 927]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891, 921]
private theorem hMF_o2 : cFastB 59 59 28 247 59 59 = 928 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 928 = 30 := by decide +kernel
private theorem hML_o2 : buildCMid 59 59 28 247 (nmin (188 + 1) 59) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 928 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 188 59 59 28 = (148016, 16024704, 5647054) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 138 59 59 28 80 109 0 = 749130 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 138 59 59 28 80 29 749130 = 5417824 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 138 59 59 28 29 0 5417824 = 5943739 := by decide +kernel
private theorem hTR_o2 : triRankFastB 138 188 59 59 28 = 5943739 := by
  apply triRankFastB_of_chunk
  rw [show 188 + 1 = 80 + 109 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 109 = 80 + 29 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 188 59 59 28 247 2 30 cML_o2 rIL_o2 928 40 266 0 0 = (1002351, 6026340) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 188 59 59 28 247 2 30 cML_o2 rIL_o2 928 40 226 1002351 6026340 = (5774837, 63493749) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 188 59 59 28 247 2 30 cML_o2 rIL_o2 928 40 186 5774837 63493749 = (10283403, 230248655) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 188 59 59 28 247 2 30 cML_o2 rIL_o2 928 40 146 10283403 230248655 = (13333843, 460391775) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 188 59 59 28 247 2 30 cML_o2 rIL_o2 928 40 106 13333843 460391775 = (14901169, 638583225) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 188 59 59 28 247 2 30 cML_o2 rIL_o2 928 40 66 14901169 638583225 = (15218939, 685484163) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 188 59 59 28 247 2 30 cML_o2 rIL_o2 928 40 26 15218939 685484163 = (15218990, 685493585) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 188 59 59 28 247 2 30 cML_o2 rIL_o2 928 26 0 15218990 685493585 = (15218990, 685493585) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 188 59 59 28 247 2 = (15218990, 685493585) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 59 + 247 = 40 + 266 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 266 = 40 + 226 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 226 = 40 + 186 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 186 = 40 + 146 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 146 = 40 + 106 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 106 = 40 + 66 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 66 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  exact hPK_o2_7
private theorem row_o2_ok : rowCheck win19.lo win19.hi 1 (win19.ones 2) = true := by
  change rowCheck 3321 3420 1 ⟨138, 188, 59, 59, 28, 2, 65417⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win19.o3: S=154, D=210, w=66, t=66, u=30, g=3, A=13747
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 682, 712, 741, 769, 796, 822, 847, 871, 894, 916, 937, 957, 976, 994, 1011, 1027, 1042, 1056, 1069, 1081, 1092, 1102, 1111, 1119, 1126, 1132, 1137, 1141, 1144, 1146]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138]
private theorem hMF_o3 : cFastB 66 66 30 276 66 66 = 1147 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 1147 = 33 := by decide +kernel
private theorem hML_o3 : buildCMid 66 66 30 276 (nmin (210 + 1) 66) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 1147 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 210 66 66 30 = (204166, 24694910, 8694570) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 154 66 66 30 80 131 0 = 814068 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 154 66 66 30 80 51 814068 = 6627117 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 154 66 66 30 51 0 6627117 = 9128711 := by decide +kernel
private theorem hTR_o3 : triRankFastB 154 210 66 66 30 = 9128711 := by
  apply triRankFastB_of_chunk
  rw [show 210 + 1 = 80 + 131 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 131 = 80 + 51 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 210 66 66 30 276 3 33 cML_o3 rIL_o3 1147 40 302 0 0 = (1127301, 7899960) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 210 66 66 30 276 3 33 cML_o3 rIL_o3 1147 40 262 1127301 7899960 = (7174221, 80338649) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 210 66 66 30 276 3 33 cML_o3 rIL_o3 1147 40 222 7174221 80338649 = (13794946, 298887493) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 210 66 66 30 276 3 33 cML_o3 rIL_o3 1147 40 182 13794946 298887493 = (18664631, 641704320) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 210 66 66 30 276 3 33 cML_o3 rIL_o3 1147 40 142 18664631 641704320 = (21699131, 974022140) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 210 66 66 30 276 3 33 cML_o3 rIL_o3 1147 40 102 21699131 974022140 = (22941086, 1156211112) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 210 66 66 30 276 3 33 cML_o3 rIL_o3 1147 40 62 22941086 1156211112 = (23056236, 1176850894) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 210 66 66 30 276 3 33 cML_o3 rIL_o3 1147 40 22 23056236 1176850894 = (23056236, 1176850894) := by decide +kernel
private theorem hPK_o3_8 : pluckerChunk 210 66 66 30 276 3 33 cML_o3 rIL_o3 1147 22 0 23056236 1176850894 = (23056236, 1176850894) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 210 66 66 30 276 3 = (23056236, 1176850894) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 66 + 276 = 40 + 302 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 302 = 40 + 262 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 262 = 40 + 222 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 222 = 40 + 182 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 182 = 40 + 142 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 142 = 40 + 102 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 102 = 40 + 62 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  rw [show 62 = 40 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_7]
  exact hPK_o3_8
private theorem row_o3_ok : rowCheck win19.lo win19.hi 1 (win19.ones 3) = true := by
  change rowCheck 3321 3420 1 ⟨154, 210, 66, 66, 30, 3, 13747⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win19.o4: S=164, D=223, w=71, t=71, u=33, g=4, A=152383
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 663, 697, 731, 765, 798, 830, 861, 891, 920, 948, 975, 1001, 1026, 1050, 1073, 1095, 1116, 1136, 1155, 1173, 1190, 1206, 1221, 1235, 1248, 1260, 1271, 1281, 1290, 1298, 1305, 1311, 1316, 1320, 1323, 1325]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266, 1302]
private theorem hMF_o4 : cFastB 71 71 33 294 71 71 = 1326 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1326 = 36 := by decide +kernel
private theorem hML_o4 : buildCMid 71 71 33 294 (nmin (223 + 1) 71) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1326 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 223 71 71 33 = (249951, 32158373, 11468132) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 164 71 71 33 80 144 0 = 909132 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 164 71 71 33 80 64 909132 = 7422746 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 164 71 71 33 64 0 7422746 = 11915331 := by decide +kernel
private theorem hTR_o4 : triRankFastB 164 223 71 71 33 = 11915331 := by
  apply triRankFastB_of_chunk
  rw [show 223 + 1 = 80 + 144 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 144 = 80 + 64 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 223 71 71 33 294 4 36 cML_o4 rIL_o4 1326 40 325 0 0 = (1198701, 9596529) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 223 71 71 33 294 4 36 cML_o4 rIL_o4 1326 40 285 1198701 9596529 = (8018359, 94350052) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 223 71 71 33 294 4 36 cML_o4 rIL_o4 1326 40 245 8018359 94350052 = (16353329, 351641836) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 223 71 71 33 294 4 36 cML_o4 rIL_o4 1326 40 205 16353329 351641836 = (22720036, 779305429) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 223 71 71 33 294 4 36 cML_o4 rIL_o4 1326 40 165 22720036 779305429 = (26965756, 1231503009) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 223 71 71 33 294 4 36 cML_o4 rIL_o4 1326 40 125 26965756 1231503009 = (29098971, 1540091981) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 223 71 71 33 294 4 36 cML_o4 rIL_o4 1326 40 85 29098971 1540091981 = (29533491, 1617993583) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 223 71 71 33 294 4 36 cML_o4 rIL_o4 1326 40 45 29533491 1617993583 = (29533779, 1618056111) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 223 71 71 33 294 4 36 cML_o4 rIL_o4 1326 40 5 29533779 1618056111 = (29533779, 1618056111) := by decide +kernel
private theorem hPK_o4_9 : pluckerChunk 223 71 71 33 294 4 36 cML_o4 rIL_o4 1326 5 0 29533779 1618056111 = (29533779, 1618056111) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 223 71 71 33 294 4 = (29533779, 1618056111) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 71 + 294 = 40 + 325 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 325 = 40 + 285 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 285 = 40 + 245 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 245 = 40 + 205 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 205 = 40 + 165 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 165 = 40 + 125 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 125 = 40 + 85 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 85 = 40 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  rw [show 45 = 40 + 5 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_8]
  exact hPK_o4_9
private theorem row_o4_ok : rowCheck win19.lo win19.hi 1 (win19.ones 4) = true := by
  change rowCheck 3321 3420 1 ⟨164, 223, 71, 71, 33, 4, 152383⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win19.o5: S=179, D=244, w=77, t=77, u=34, g=5, A=169316
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 735, 770, 805, 840, 875, 910, 945, 979, 1012, 1044, 1075, 1105, 1134, 1162, 1189, 1215, 1240, 1264, 1287, 1309, 1330, 1350, 1369, 1387, 1404, 1420, 1435, 1449, 1462, 1474, 1485, 1495, 1504, 1512, 1519, 1525, 1530, 1534, 1537, 1539]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437, 1476, 1515]
private theorem hMF_o5 : cFastB 77 77 34 321 77 77 = 1540 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1540 = 39 := by decide +kernel
private theorem hML_o5 : buildCMid 77 77 34 321 (nmin (244 + 1) 77) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1540 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 244 77 77 34 = (318010, 44716210, 15769740) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 179 77 77 34 80 165 0 = 929162 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 179 77 77 34 80 85 929162 = 7875675 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 179 77 77 34 80 5 7875675 = 16504295 := by decide +kernel
private theorem hTR_o5_3 : triRankChunk 179 77 77 34 5 0 16504295 = 16510455 := by decide +kernel
private theorem hTR_o5 : triRankFastB 179 244 77 77 34 = 16510455 := by
  apply triRankFastB_of_chunk
  rw [show 244 + 1 = 80 + 165 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 165 = 80 + 85 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  rw [show 85 = 80 + 5 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_2]
  exact hTR_o5_3
private theorem hPK_o5_0 : pluckerChunk 244 77 77 34 321 5 39 cML_o5 rIL_o5 1540 40 358 0 0 = (1317701, 11863010) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 244 77 77 34 321 5 39 cML_o5 rIL_o5 1540 40 318 1317701 11863010 = (9116371, 113824677) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 244 77 77 34 321 5 39 cML_o5 rIL_o5 1540 40 278 9116371 113824677 = (20063997, 426230996) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 244 77 77 34 321 5 39 cML_o5 rIL_o5 1540 40 238 20063997 426230996 = (28828861, 979851276) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 244 77 77 34 321 5 39 cML_o5 rIL_o5 1540 40 198 28828861 979851276 = (35135061, 1627020476) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 244 77 77 34 321 5 39 cML_o5 rIL_o5 1540 40 158 35135061 1627020476 = (38977261, 2171309676) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 244 77 77 34 321 5 39 cML_o5 rIL_o5 1540 40 118 38977261 2171309676 = (40466026, 2437567644) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 244 77 77 34 321 5 39 cML_o5 rIL_o5 1540 40 78 40466026 2437567644 = (40593776, 2464689731) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 244 77 77 34 321 5 39 cML_o5 rIL_o5 1540 40 38 40593776 2464689731 = (40593776, 2464689731) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 244 77 77 34 321 5 39 cML_o5 rIL_o5 1540 38 0 40593776 2464689731 = (40593776, 2464689731) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 244 77 77 34 321 5 = (40593776, 2464689731) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 77 + 321 = 40 + 358 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 358 = 40 + 318 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 318 = 40 + 278 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 278 = 40 + 238 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 238 = 40 + 198 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 198 = 40 + 158 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 158 = 40 + 118 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 118 = 40 + 78 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 78 = 40 + 38 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  exact hPK_o5_9
private theorem row_o5_ok : rowCheck win19.lo win19.hi 1 (win19.ones 5) = true := by
  change rowCheck 3321 3420 1 ⟨179, 244, 77, 77, 34, 5, 169316⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win19.o6: S=190, D=258, w=83, t=83, u=37, g=6, A=544418
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 779, 817, 855, 893, 931, 969, 1007, 1045, 1083, 1120, 1156, 1191, 1225, 1258, 1290, 1321, 1351, 1380, 1408, 1435, 1461, 1486, 1510, 1533, 1555, 1576, 1596, 1615, 1633, 1650, 1666, 1681, 1695, 1708, 1720, 1731, 1741, 1750, 1758, 1765, 1771, 1776, 1780, 1783, 1785]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659, 1701, 1743]
private theorem hMF_o6 : cFastB 83 83 37 341 83 83 = 1786 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1786 = 42 := by decide +kernel
private theorem hML_o6 : buildCMid 83 83 37 341 (nmin (258 + 1) 83) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1786 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 258 83 83 37 = (388455, 57899441, 20776177) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 190 83 83 37 80 179 0 = 1071482 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 190 83 83 37 80 99 1071482 = 8817864 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 190 83 83 37 80 19 8817864 = 21203888 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 190 83 83 37 19 0 21203888 = 21438633 := by decide +kernel
private theorem hTR_o6 : triRankFastB 190 258 83 83 37 = 21438633 := by
  apply triRankFastB_of_chunk
  rw [show 258 + 1 = 80 + 179 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 179 = 80 + 99 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 99 = 80 + 19 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  exact hTR_o6_3
private theorem hPK_o6_0 : pluckerChunk 258 83 83 37 341 6 42 cML_o6 rIL_o6 1786 40 384 0 0 = (1395051, 13952118) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 258 83 83 37 341 6 42 cML_o6 rIL_o6 1786 40 344 1395051 13952118 = (9744932, 130806448) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 258 83 83 37 341 6 42 cML_o6 rIL_o6 1786 40 304 9744932 130806448 = (23356364, 489758881) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 258 83 83 37 341 6 42 cML_o6 rIL_o6 1786 40 264 23356364 489758881 = (34620528, 1153662006) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 258 83 83 37 341 6 42 cML_o6 rIL_o6 1786 40 224 34620528 1153662006 = (43048848, 1981470226) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 258 83 83 37 341 6 42 cML_o6 rIL_o6 1786 40 184 43048848 1981470226 = (48619568, 2747712046) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 258 83 83 37 341 6 42 cML_o6 rIL_o6 1786 40 144 48619568 2747712046 = (51362249, 3229597284) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 258 83 83 37 341 6 42 cML_o6 rIL_o6 1786 40 104 51362249 3229597284 = (51928879, 3349240886) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 258 83 83 37 341 6 42 cML_o6 rIL_o6 1786 40 64 51928879 3349240886 = (51929728, 3349452903) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 258 83 83 37 341 6 42 cML_o6 rIL_o6 1786 40 24 51929728 3349452903 = (51929728, 3349452903) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 258 83 83 37 341 6 42 cML_o6 rIL_o6 1786 24 0 51929728 3349452903 = (51929728, 3349452903) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 258 83 83 37 341 6 = (51929728, 3349452903) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 83 + 341 = 40 + 384 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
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
private theorem row_o6_ok : rowCheck win19.lo win19.hi 1 (win19.ones 6) = true := by
  change rowCheck 3321 3420 1 ⟨190, 258, 83, 83, 37, 6, 544418⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win19.o7: S=202, D=274, w=88, t=88, u=41, g=7, A=4956308
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 945, 987, 1029, 1071, 1113, 1155, 1196, 1236, 1275, 1313, 1350, 1386, 1421, 1455, 1488, 1520, 1551, 1581, 1610, 1638, 1665, 1691, 1716, 1740, 1763, 1785, 1806, 1826, 1845, 1863, 1880, 1896, 1911, 1925, 1938, 1950, 1961, 1971, 1980, 1988, 1995, 2001, 2006, 2010, 2013, 2015]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852, 1896, 1941, 1986]
private theorem hMF_o7 : cFastB 88 88 41 362 88 88 = 2016 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 2016 = 44 := by decide +kernel
private theorem hML_o7 : buildCMid 88 88 41 362 (nmin (274 + 1) 88) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 2016 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 274 88 88 41 = (465696, 73704120, 26503533) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 202 88 88 41 80 195 0 = 1141962 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 202 88 88 41 80 115 1141962 = 9415356 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 202 88 88 41 80 35 9415356 = 25991223 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 202 88 88 41 35 0 25991223 = 27362628 := by decide +kernel
private theorem hTR_o7 : triRankFastB 202 274 88 88 41 = 27362628 := by
  apply triRankFastB_of_chunk
  rw [show 274 + 1 = 80 + 195 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 195 = 80 + 115 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 115 = 80 + 35 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 274 88 88 41 362 7 44 cML_o7 rIL_o7 2016 40 410 0 0 = (1484301, 16326504) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 274 88 88 41 362 7 44 cML_o7 rIL_o7 2016 40 370 1484301 16326504 = (10424291, 150229134) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 274 88 88 41 362 7 44 cML_o7 rIL_o7 2016 40 330 10424291 150229134 = (26745829, 561485504) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 274 88 88 41 362 7 44 cML_o7 rIL_o7 2016 40 290 26745829 561485504 = (40817076, 1346230820) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 274 88 88 41 362 7 44 cML_o7 rIL_o7 2016 40 250 40817076 1346230820 = (51714156, 2378387220) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 274 88 88 41 362 7 44 cML_o7 rIL_o7 2016 40 210 51714156 2378387220 = (59385636, 3408172420) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 274 88 88 41 362 7 44 cML_o7 rIL_o7 2016 40 170 59385636 3408172420 = (63833266, 4177880628) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 274 88 88 41 362 7 44 cML_o7 rIL_o7 2016 40 130 63833266 4177880628 = (65366586, 4500092688) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 274 88 88 41 362 7 44 cML_o7 rIL_o7 2016 40 90 65366586 4500092688 = (65461106, 4523209873) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 274 88 88 41 362 7 44 cML_o7 rIL_o7 2016 40 50 65461106 4523209873 = (65461106, 4523209873) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 274 88 88 41 362 7 44 cML_o7 rIL_o7 2016 40 10 65461106 4523209873 = (65461106, 4523209873) := by decide +kernel
private theorem hPK_o7_11 : pluckerChunk 274 88 88 41 362 7 44 cML_o7 rIL_o7 2016 10 0 65461106 4523209873 = (65461106, 4523209873) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 274 88 88 41 362 7 = (65461106, 4523209873) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 88 + 362 = 40 + 410 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 410 = 40 + 370 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 370 = 40 + 330 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 330 = 40 + 290 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 290 = 40 + 250 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 250 = 40 + 210 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 210 = 40 + 170 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 170 = 40 + 130 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 130 = 40 + 90 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 90 = 40 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  rw [show 50 = 40 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_10]
  exact hPK_o7_11
private theorem row_o7_ok : rowCheck win19.lo win19.hi 1 (win19.ones 7) = true := by
  change rowCheck 3321 3420 1 ⟨202, 274, 88, 88, 41, 7, 4956308⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win19.o8: S=215, D=293, w=93, t=93, u=43, g=8, A=740599
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1034, 1078, 1122, 1166, 1210, 1254, 1298, 1341, 1383, 1424, 1464, 1503, 1541, 1578, 1614, 1649, 1683, 1716, 1748, 1779, 1809, 1838, 1866, 1893, 1919, 1944, 1968, 1991, 2013, 2034, 2054, 2073, 2091, 2108, 2124, 2139, 2153, 2166, 2178, 2189, 2199, 2208, 2216, 2223, 2229, 2234, 2238, 2241, 2243]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101, 2148, 2196]
private theorem hMF_o8 : cFastB 93 93 43 386 93 93 = 2244 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 2244 = 47 := by decide +kernel
private theorem hML_o8 : buildCMid 93 93 43 386 (nmin (293 + 1) 93) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 2244 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 293 93 93 43 = (555390, 93853430, 33406450) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 215 93 93 43 80 214 0 = 1116015 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 215 93 93 43 80 134 1116015 = 9558474 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 215 93 93 43 80 54 9558474 = 29755609 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 215 93 93 43 54 0 29755609 = 34575779 := by decide +kernel
private theorem hTR_o8 : triRankFastB 215 293 93 93 43 = 34575779 := by
  apply triRankFastB_of_chunk
  rw [show 293 + 1 = 80 + 214 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 214 = 80 + 134 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 134 = 80 + 54 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 293 93 93 43 386 8 47 cML_o8 rIL_o8 2244 40 439 0 0 = (1591401, 19093107) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 293 93 93 43 386 8 47 cML_o8 rIL_o8 2244 40 399 1591401 19093107 = (11236091, 173073227) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 293 93 93 43 386 8 47 cML_o8 rIL_o8 2244 40 359 11236091 173073227 = (30456376, 645341347) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 293 93 93 43 386 8 47 cML_o8 rIL_o8 2244 40 319 30456376 645341347 = (47866182, 1567634646) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 293 93 93 43 386 8 47 cML_o8 rIL_o8 2244 40 279 47866182 1567634646 = (61787687, 2840277993) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 293 93 93 43 386 8 47 cML_o8 rIL_o8 2244 40 239 61787687 2840277993 = (72118807, 4194400993) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 293 93 93 43 386 8 47 cML_o8 rIL_o8 2244 40 199 72118807 4194400993 = (78859527, 5342773593) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 293 93 93 43 386 8 47 cML_o8 rIL_o8 2244 40 159 78859527 5342773593 = (82083161, 6014893416) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 293 93 93 43 386 8 47 cML_o8 rIL_o8 2244 40 119 82083161 6014893416 = (82732921, 6173745870) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 293 93 93 43 386 8 47 cML_o8 rIL_o8 2244 40 79 82732921 6173745870 = (82733877, 6174017730) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 293 93 93 43 386 8 47 cML_o8 rIL_o8 2244 40 39 82733877 6174017730 = (82733877, 6174017730) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 293 93 93 43 386 8 47 cML_o8 rIL_o8 2244 39 0 82733877 6174017730 = (82733877, 6174017730) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 293 93 93 43 386 8 = (82733877, 6174017730) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 93 + 386 = 40 + 439 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 439 = 40 + 399 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 399 = 40 + 359 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 359 = 40 + 319 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 319 = 40 + 279 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 279 = 40 + 239 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 239 = 40 + 199 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 199 = 40 + 159 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 159 = 40 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 119 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  exact hPK_o8_11
private theorem row_o8_ok : rowCheck win19.lo win19.hi 1 (win19.ones 8) = true := by
  change rowCheck 3321 3420 1 ⟨215, 293, 93, 93, 43, 8, 740599⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win19.o9: S=167, D=227, w=73, t=73, u=35, g=1, A=797
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 738, 774, 809, 843, 876, 908, 939, 969, 998, 1026, 1053, 1079, 1104, 1128, 1151, 1173, 1194, 1214, 1233, 1251, 1268, 1284, 1299, 1313, 1326, 1338, 1349, 1359, 1368, 1376, 1383, 1389, 1394, 1398, 1401, 1403]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222, 1257, 1293, 1329, 1366, 1403]
private theorem hMF_o9 : cFastB 73 73 35 300 73 73 = 1404 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1404 = 37 := by decide +kernel
private theorem hML_o9 : buildCMid 73 73 35 300 (nmin (227 + 1) 73) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1404 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 227 73 73 35 = (268866, 35258418, 12701454) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 167 73 73 35 80 148 0 = 958140 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 167 73 73 35 80 68 958140 = 7767655 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 167 73 73 35 68 0 7767655 = 13032809 := by decide +kernel
private theorem hTR_o9 : triRankFastB 167 227 73 73 35 = 13032809 := by
  apply triRankFastB_of_chunk
  rw [show 227 + 1 = 80 + 148 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 148 = 80 + 68 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 227 73 73 35 300 1 37 cML_o9 rIL_o9 1404 40 333 0 0 = (1240351, 6207549) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 227 73 73 35 300 1 37 cML_o9 rIL_o9 1404 40 293 1240351 6207549 = (8433537, 72288238) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 227 73 73 35 300 1 37 cML_o9 rIL_o9 1404 40 253 8433537 72288238 = (17825484, 297799408) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 227 73 73 35 300 1 37 cML_o9 rIL_o9 1404 40 213 17825484 297799408 = (25294266, 725578059) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 227 73 73 35 300 1 37 cML_o9 rIL_o9 1404 40 173 25294266 725578059 = (30523866, 1230511059) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 227 73 73 35 300 1 37 cML_o9 rIL_o9 1404 40 133 30523866 1230511059 = (33508466, 1633991653) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 227 73 73 35 300 1 37 cML_o9 rIL_o9 1404 40 93 33508466 1633991653 = (34459056, 1796859399) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 227 73 73 35 300 1 37 cML_o9 rIL_o9 1404 40 53 34459056 1796859399 = (34493364, 1803877233) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 227 73 73 35 300 1 37 cML_o9 rIL_o9 1404 40 13 34493364 1803877233 = (34493364, 1803877233) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 227 73 73 35 300 1 37 cML_o9 rIL_o9 1404 13 0 34493364 1803877233 = (34493364, 1803877233) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 227 73 73 35 300 1 = (34493364, 1803877233) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 73 + 300 = 40 + 333 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 333 = 40 + 293 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 293 = 40 + 253 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 253 = 40 + 213 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 213 = 40 + 173 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 173 = 40 + 133 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 133 = 40 + 93 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 93 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_8]
  exact hPK_o9_9
private theorem row_o9_ok : rowCheck win19.lo win19.hi 1 (win19.ones 9) = true := by
  change rowCheck 3321 3420 1 ⟨167, 227, 73, 73, 35, 1, 797⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win19.h0: S=36, D=49, w=14, t=14, u=6, g=1, A=69
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 48, 53, 57, 60, 62]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61]
private theorem hMF_h0 : cFastB 14 14 6 63 14 14 = 63 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 63 = 7 := by decide +kernel
private theorem hML_h0 : buildCMid 14 14 6 63 (nmin (49 + 1) 14) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 63 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 49 14 14 6 = (2709, 75516, 24010) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 36 14 14 6 50 0 0 = 29393 := by decide +kernel
private theorem hTR_h0 : triRankFastB 36 49 14 14 6 = 29393 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 49 14 14 6 63 1 7 cML_h0 rIL_h0 63 40 37 0 0 = (60484, 620645) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 49 14 14 6 63 1 7 cML_h0 rIL_h0 63 37 0 60484 620645 = (69177, 903569) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 49 14 14 6 63 1 = (69177, 903569) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 14 + 63 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  exact hPK_h0_1
private theorem row_h0_ok : rowCheck win19.lo win19.hi 2 (win19.h0) = true := by
  change rowCheck 3321 3420 2 ⟨36, 49, 14, 14, 6, 1, 69⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win19.h1: S=125, D=170, w=55, t=55, u=26, g=16, A=169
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
private theorem row_h1_ok : rowCheck win19.lo win19.hi 2 (win19.h1) = true := by
  change rowCheck 3321 3420 2 ⟨125, 170, 55, 55, 26, 16, 169⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win19_ok : windowCheck win19 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
