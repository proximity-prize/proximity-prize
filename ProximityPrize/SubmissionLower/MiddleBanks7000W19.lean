import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win19.o0: S=106, D=144, w=46, t=46, u=21, g=0, A=73808
private def cML_o0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 362, 382, 401, 419, 436, 452, 467, 481, 494, 506, 517, 527, 536, 544, 551, 557, 562, 566, 569, 571]
private def rIL_o0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342, 361, 380, 400, 420, 441, 462, 484, 506, 529, 552]
private theorem hMF_o0 : cFastB 46 46 21 190 46 46 = 572 := by decide +kernel
private theorem hsB_o0 : Nat.sqrt 572 = 23 := by decide +kernel
private theorem hML_o0 : buildCMid 46 46 21 190 (nmin (144 + 1) 46) 0 = cML_o0 := by decide +kernel
private theorem hRL_o0 : buildRInf 0 572 200 1 = rIL_o0 := by decide +kernel
private theorem hTS_o0 : triStatsFast 144 46 46 21 = (69784, 5799365, 2066504) := by decide +kernel
private theorem hTR_o0_0 : triRankChunk 106 46 46 21 80 65 0 = 629327 := by decide +kernel
private theorem hTR_o0_1 : triRankChunk 106 46 46 21 65 0 629327 = 2158447 := by decide +kernel
private theorem hTR_o0 : triRankFastB 106 144 46 46 21 = 2158447 := by
  apply triRankFastB_of_chunk
  rw [show 144 + 1 = 80 + 65 by decide, triRankChunk_add, Nat.zero_add, hTR_o0_0]
  exact hTR_o0_1
private theorem hPK_o0_0 : pluckerChunk 144 46 46 21 190 0 23 cML_o0 rIL_o0 572 40 196 0 0 = (752451, 3028800) := by decide +kernel
private theorem hPK_o0_1 : pluckerChunk 144 46 46 21 190 0 23 cML_o0 rIL_o0 572 40 156 752451 3028800 = (3187690, 35340502) := by decide +kernel
private theorem hPK_o0_2 : pluckerChunk 144 46 46 21 190 0 23 cML_o0 rIL_o0 572 40 116 3187690 35340502 = (4900789, 112700228) := by decide +kernel
private theorem hPK_o0_3 : pluckerChunk 144 46 46 21 190 0 23 cML_o0 rIL_o0 572 40 76 4900789 112700228 = (5700985, 179031578) := by decide +kernel
private theorem hPK_o0_4 : pluckerChunk 144 46 46 21 190 0 23 cML_o0 rIL_o0 572 40 36 5700985 179031578 = (5799005, 190250111) := by decide +kernel
private theorem hPK_o0_5 : pluckerChunk 144 46 46 21 190 0 23 cML_o0 rIL_o0 572 36 0 5799005 190250111 = (5799005, 190250111) := by decide +kernel
private theorem hPK_o0 : pluckerUGFast 144 46 46 21 190 0 = (5799005, 190250111) := by
  apply pluckerUGFast_of_chunk hMF_o0 hsB_o0 hML_o0 hRL_o0
  rw [show 46 + 190 = 40 + 196 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_0]
  rw [show 196 = 40 + 156 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_1]
  rw [show 156 = 40 + 116 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_2]
  rw [show 116 = 40 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_3]
  rw [show 76 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_4]
  exact hPK_o0_5
private theorem row_o0_ok : rowCheck win19.lo win19.hi 1 (win19.ones 0) = true := by
  change rowCheck 3321 3420 1 ⟨106, 144, 46, 46, 21, 0, 73808⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win19.o1: S=122, D=166, w=52, t=52, u=24, g=1, A=51293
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
private theorem row_o1_ok : rowCheck win19.lo win19.hi 1 (win19.ones 1) = true := by
  change rowCheck 3321 3420 1 ⟨122, 166, 52, 52, 24, 1, 51293⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win19.o2: S=136, D=184, w=59, t=59, u=28, g=2, A=27385
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 550, 577, 603, 628, 652, 675, 697, 718, 738, 757, 775, 792, 808, 823, 837, 850, 862, 873, 883, 892, 900, 907, 913, 918, 922, 925, 927]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891, 921]
private theorem hMF_o2 : cFastB 59 59 28 243 59 59 = 928 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 928 = 30 := by decide +kernel
private theorem hML_o2 : buildCMid 59 59 28 243 (nmin (184 + 1) 59) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 928 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 184 59 59 28 = (144304, 15332416, 5501822) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 136 59 59 28 80 105 0 = 808717 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 136 59 59 28 80 25 808717 = 5397975 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 136 59 59 28 25 0 5397975 = 5743125 := by decide +kernel
private theorem hTR_o2 : triRankFastB 136 184 59 59 28 = 5743125 := by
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
private theorem row_o2_ok : rowCheck win19.lo win19.hi 1 (win19.ones 2) = true := by
  change rowCheck 3321 3420 1 ⟨136, 184, 59, 59, 28, 2, 27385⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win19.o3: S=154, D=210, w=66, t=66, u=30, g=3, A=6628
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
  change rowCheck 3321 3420 1 ⟨154, 210, 66, 66, 30, 3, 6628⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win19.o4: S=161, D=219, w=71, t=71, u=33, g=4, A=38834
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 663, 697, 731, 765, 798, 830, 861, 891, 920, 948, 975, 1001, 1026, 1050, 1073, 1095, 1116, 1136, 1155, 1173, 1190, 1206, 1221, 1235, 1248, 1260, 1271, 1281, 1290, 1298, 1305, 1311, 1316, 1320, 1323, 1325]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266, 1302]
private theorem hMF_o4 : cFastB 71 71 33 290 71 71 = 1326 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1326 = 36 := by decide +kernel
private theorem hML_o4 : buildCMid 71 71 33 290 (nmin (219 + 1) 71) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1326 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 219 71 71 33 = (244647, 30983537, 11218504) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 161 71 71 33 80 140 0 = 944384 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 161 71 71 33 80 60 944384 = 7536625 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 161 71 71 33 60 0 7536625 = 11407986 := by decide +kernel
private theorem hTR_o4 : triRankFastB 161 219 71 71 33 = 11407986 := by
  apply triRankFastB_of_chunk
  rw [show 219 + 1 = 80 + 140 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 140 = 80 + 60 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 219 71 71 33 290 4 36 cML_o4 rIL_o4 1326 40 321 0 0 = (1174901, 9406773) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 219 71 71 33 290 4 36 cML_o4 rIL_o4 1326 40 281 1174901 9406773 = (7843667, 92311696) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 219 71 71 33 290 4 36 cML_o4 rIL_o4 1326 40 241 7843667 92311696 = (15966477, 342951200) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 219 71 71 33 290 4 36 cML_o4 rIL_o4 1326 40 201 15966477 342951200 = (22121024, 756089461) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 219 71 71 33 290 4 36 cML_o4 rIL_o4 1326 40 161 22121024 756089461 = (26154584, 1185277761) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 219 71 71 33 290 4 36 cML_o4 rIL_o4 1326 40 121 26154584 1185277761 = (28083643, 1463697959) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 219 71 71 33 290 4 36 cML_o4 rIL_o4 1326 40 81 28083643 1463697959 = (28414723, 1522752077) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 219 71 71 33 290 4 36 cML_o4 rIL_o4 1326 40 41 28414723 1522752077 = (28414723, 1522752077) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 219 71 71 33 290 4 36 cML_o4 rIL_o4 1326 40 1 28414723 1522752077 = (28414723, 1522752077) := by decide +kernel
private theorem hPK_o4_9 : pluckerChunk 219 71 71 33 290 4 36 cML_o4 rIL_o4 1326 1 0 28414723 1522752077 = (28414723, 1522752077) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 219 71 71 33 290 4 = (28414723, 1522752077) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 71 + 290 = 40 + 321 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 321 = 40 + 281 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 281 = 40 + 241 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 241 = 40 + 201 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 201 = 40 + 161 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 161 = 40 + 121 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 121 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_8]
  exact hPK_o4_9
private theorem row_o4_ok : rowCheck win19.lo win19.hi 1 (win19.ones 4) = true := by
  change rowCheck 3321 3420 1 ⟨161, 219, 71, 71, 33, 4, 38834⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win19.o5: S=177, D=240, w=77, t=77, u=34, g=5, A=22325
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 735, 770, 805, 840, 875, 910, 945, 979, 1012, 1044, 1075, 1105, 1134, 1162, 1189, 1215, 1240, 1264, 1287, 1309, 1330, 1350, 1369, 1387, 1404, 1420, 1435, 1449, 1462, 1474, 1485, 1495, 1504, 1512, 1519, 1525, 1530, 1534, 1537, 1539]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437, 1476, 1515]
private theorem hMF_o5 : cFastB 77 77 34 317 77 77 = 1540 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1540 = 39 := by decide +kernel
private theorem hML_o5 : buildCMid 77 77 34 317 (nmin (240 + 1) 77) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1540 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 240 77 77 34 = (311850, 43222410, 15456420) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 177 77 77 34 80 161 0 = 1003045 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 177 77 77 34 80 81 1003045 = 8169480 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 177 77 77 34 80 1 8169480 = 16078743 := by decide +kernel
private theorem hTR_o5_3 : triRankChunk 177 77 77 34 1 0 16078743 = 16078920 := by decide +kernel
private theorem hTR_o5 : triRankFastB 177 240 77 77 34 = 16078920 := by
  apply triRankFastB_of_chunk
  rw [show 240 + 1 = 80 + 161 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 161 = 80 + 81 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  rw [show 81 = 80 + 1 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_2]
  exact hTR_o5_3
private theorem hPK_o5_0 : pluckerChunk 240 77 77 34 317 5 39 cML_o5 rIL_o5 1540 40 354 0 0 = (1293901, 11649454) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 240 77 77 34 317 5 39 cML_o5 rIL_o5 1540 40 314 1293901 11649454 = (8936891, 111605921) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 240 77 77 34 317 5 39 cML_o5 rIL_o5 1540 40 274 8936891 111605921 = (19638117, 416921144) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 240 77 77 34 317 5 39 cML_o5 rIL_o5 1540 40 234 19638117 416921144 = (28156581, 954719280) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 240 77 77 34 317 5 39 cML_o5 rIL_o5 1540 40 194 28156581 954719280 = (34216381, 1576231680) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 240 77 77 34 317 5 39 cML_o5 rIL_o5 1540 40 154 34216381 1576231680 = (37812220, 2085014476) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 240 77 77 34 317 5 39 cML_o5 rIL_o5 1540 40 114 37812220 2085014476 = (39099000, 2314576565) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 240 77 77 34 317 5 39 cML_o5 rIL_o5 1540 40 74 39099000 2314576565 = (39179996, 2331735475) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 240 77 77 34 317 5 39 cML_o5 rIL_o5 1540 40 34 39179996 2331735475 = (39179996, 2331735475) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 240 77 77 34 317 5 39 cML_o5 rIL_o5 1540 34 0 39179996 2331735475 = (39179996, 2331735475) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 240 77 77 34 317 5 = (39179996, 2331735475) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 77 + 317 = 40 + 354 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 354 = 40 + 314 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 314 = 40 + 274 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 274 = 40 + 234 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 234 = 40 + 194 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 194 = 40 + 154 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 154 = 40 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 114 = 40 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 74 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  exact hPK_o5_9
private theorem row_o5_ok : rowCheck win19.lo win19.hi 1 (win19.ones 5) = true := by
  change rowCheck 3321 3420 1 ⟨177, 240, 77, 77, 34, 5, 22325⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win19.o6: S=188, D=255, w=83, t=83, u=37, g=6, A=31116
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 779, 817, 855, 893, 931, 969, 1007, 1045, 1083, 1120, 1156, 1191, 1225, 1258, 1290, 1321, 1351, 1380, 1408, 1435, 1461, 1486, 1510, 1533, 1555, 1576, 1596, 1615, 1633, 1650, 1666, 1681, 1695, 1708, 1720, 1731, 1741, 1750, 1758, 1765, 1771, 1776, 1780, 1783, 1785]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659, 1701, 1743]
private theorem hMF_o6 : cFastB 83 83 37 338 83 83 = 1786 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1786 = 42 := by decide +kernel
private theorem hML_o6 : buildCMid 83 83 37 338 (nmin (255 + 1) 83) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1786 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 255 83 83 37 = (383097, 56522435, 20482114) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 188 83 83 37 80 176 0 = 1112393 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 188 83 83 37 80 96 1112393 = 8981906 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 188 83 83 37 80 16 8981906 = 20765479 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 188 83 83 37 16 0 20765479 = 20909707 := by decide +kernel
private theorem hTR_o6 : triRankFastB 188 255 83 83 37 = 20909707 := by
  apply triRankFastB_of_chunk
  rw [show 255 + 1 = 80 + 176 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 176 = 80 + 96 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 96 = 80 + 16 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  exact hTR_o6_3
private theorem hPK_o6_0 : pluckerChunk 255 83 83 37 338 6 42 cML_o6 rIL_o6 1786 40 381 0 0 = (1377201, 13774101) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 255 83 83 37 338 6 42 cML_o6 rIL_o6 1786 40 341 1377201 13774101 = (9609671, 129007081) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 255 83 83 37 338 6 42 cML_o6 rIL_o6 1786 40 301 9609671 129007081 = (23007467, 482312704) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 255 83 83 37 338 6 42 cML_o6 rIL_o6 1786 40 261 23007467 482312704 = (34057311, 1133393721) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 255 83 83 37 338 6 42 cML_o6 rIL_o6 1786 40 221 34057311 1133393721 = (42271311, 1939872301) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 255 83 83 37 338 6 42 cML_o6 rIL_o6 1786 40 181 42271311 1939872301 = (47627711, 2676211681) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 255 83 83 37 338 6 42 cML_o6 rIL_o6 1786 40 141 47627711 2676211681 = (50169281, 3122197371) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 255 83 83 37 338 6 42 cML_o6 rIL_o6 1786 40 101 50169281 3122197371 = (50635221, 3220307052) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 255 83 83 37 338 6 42 cML_o6 rIL_o6 1786 40 61 50635221 3220307052 = (50635264, 3220317872) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 255 83 83 37 338 6 42 cML_o6 rIL_o6 1786 40 21 50635264 3220317872 = (50635264, 3220317872) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 255 83 83 37 338 6 42 cML_o6 rIL_o6 1786 21 0 50635264 3220317872 = (50635264, 3220317872) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 255 83 83 37 338 6 = (50635264, 3220317872) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 83 + 338 = 40 + 381 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 381 = 40 + 341 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 341 = 40 + 301 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 301 = 40 + 261 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 261 = 40 + 221 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 221 = 40 + 181 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 181 = 40 + 141 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 141 = 40 + 101 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 101 = 40 + 61 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 61 = 40 + 21 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  exact hPK_o6_10
private theorem row_o6_ok : rowCheck win19.lo win19.hi 1 (win19.ones 6) = true := by
  change rowCheck 3321 3420 1 ⟨188, 255, 83, 83, 37, 6, 31116⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win19.o7: S=200, D=272, w=87, t=87, u=41, g=7, A=31533
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 945, 987, 1029, 1071, 1113, 1154, 1194, 1233, 1271, 1308, 1344, 1379, 1413, 1446, 1478, 1509, 1539, 1568, 1596, 1623, 1649, 1674, 1698, 1721, 1743, 1764, 1784, 1803, 1821, 1838, 1854, 1869, 1883, 1896, 1908, 1919, 1929, 1938, 1946, 1953, 1959, 1964, 1968, 1971, 1973]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852, 1896, 1941]
private theorem hMF_o7 : cFastB 87 87 41 359 87 87 = 1974 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1974 = 44 := by decide +kernel
private theorem hML_o7 : buildCMid 87 87 41 359 (nmin (272 + 1) 87) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1974 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 272 87 87 41 = (453033, 71139341, 25508623) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 200 87 87 41 80 193 0 = 1097291 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 200 87 87 41 80 113 1097291 = 9182792 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 200 87 87 41 80 33 9182792 = 25129331 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 200 87 87 41 33 0 25129331 = 26281251 := by decide +kernel
private theorem hTR_o7 : triRankFastB 200 272 87 87 41 = 26281251 := by
  apply triRankFastB_of_chunk
  rw [show 272 + 1 = 80 + 193 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 193 = 80 + 113 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 113 = 80 + 33 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 272 87 87 41 359 7 44 cML_o7 rIL_o7 1974 40 406 0 0 = (1472401, 16195926) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 272 87 87 41 359 7 44 cML_o7 rIL_o7 1974 40 366 1472401 16195926 = (10334091, 148939356) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 272 87 87 41 359 7 44 cML_o7 rIL_o7 1974 40 326 10334091 148939356 = (26221264, 555676917) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 272 87 87 41 359 7 44 cML_o7 rIL_o7 1974 40 286 26221264 555676917 = (39802425, 1326190885) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 272 87 87 41 359 7 44 cML_o7 rIL_o7 1974 40 246 39802425 1326190885 = (50267385, 2328709065) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 272 87 87 41 359 7 44 cML_o7 rIL_o7 1974 40 206 50267385 2328709065 = (57573945, 3317235245) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 272 87 87 41 359 7 44 cML_o7 rIL_o7 1974 40 166 57573945 3317235245 = (61725143, 4039693909) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 272 87 87 41 359 7 44 cML_o7 rIL_o7 1974 40 126 61725143 4039693909 = (63071903, 4323761251) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 272 87 87 41 359 7 44 cML_o7 rIL_o7 1974 40 86 63071903 4323761251 = (63135383, 4339343541) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 272 87 87 41 359 7 44 cML_o7 rIL_o7 1974 40 46 63135383 4339343541 = (63135383, 4339343541) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 272 87 87 41 359 7 44 cML_o7 rIL_o7 1974 40 6 63135383 4339343541 = (63135383, 4339343541) := by decide +kernel
private theorem hPK_o7_11 : pluckerChunk 272 87 87 41 359 7 44 cML_o7 rIL_o7 1974 6 0 63135383 4339343541 = (63135383, 4339343541) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 272 87 87 41 359 7 = (63135383, 4339343541) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 87 + 359 = 40 + 406 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 406 = 40 + 366 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 366 = 40 + 326 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 326 = 40 + 286 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 286 = 40 + 246 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 246 = 40 + 206 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 206 = 40 + 166 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 166 = 40 + 126 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 126 = 40 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 86 = 40 + 46 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  rw [show 46 = 40 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_10]
  exact hPK_o7_11
private theorem row_o7_ok : rowCheck win19.lo win19.hi 1 (win19.ones 7) = true := by
  change rowCheck 3321 3420 1 ⟨200, 272, 87, 87, 41, 7, 31533⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win19.o8: S=214, D=290, w=93, t=93, u=42, g=8, A=31474
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 989, 1032, 1075, 1118, 1161, 1204, 1247, 1290, 1333, 1375, 1416, 1456, 1495, 1533, 1570, 1606, 1641, 1675, 1708, 1740, 1771, 1801, 1830, 1858, 1885, 1911, 1936, 1960, 1983, 2005, 2026, 2046, 2065, 2083, 2100, 2116, 2131, 2145, 2158, 2170, 2181, 2191, 2200, 2208, 2215, 2221, 2226, 2230, 2233, 2235]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101, 2148, 2196]
private theorem hMF_o8 : cFastB 93 93 42 383 93 93 = 2236 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 2236 = 47 := by decide +kernel
private theorem hML_o8 : buildCMid 93 93 42 383 (nmin (290 + 1) 93) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 2236 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 290 93 93 42 = (546702, 91558610, 32816224) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 214 93 93 42 80 211 0 = 1199463 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 214 93 93 42 80 131 1199463 = 9892817 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 214 93 93 42 80 51 9892817 = 29961707 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 214 93 93 42 51 0 29961707 = 34076506 := by decide +kernel
private theorem hTR_o8 : triRankFastB 214 290 93 93 42 = 34076506 := by
  apply triRankFastB_of_chunk
  rw [show 290 + 1 = 80 + 211 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 211 = 80 + 131 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 131 = 80 + 51 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 290 93 93 42 383 8 47 cML_o8 rIL_o8 2236 40 436 0 0 = (1573551, 18879390) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 290 93 93 42 383 8 47 cML_o8 rIL_o8 2236 40 396 1573551 18879390 = (11100791, 171003260) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 290 93 93 42 383 8 47 cML_o8 rIL_o8 2236 40 356 11100791 171003260 = (30004339, 636840636) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 290 93 93 42 383 8 47 cML_o8 rIL_o8 2236 40 316 30004339 636840636 = (47074556, 1542875609) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 290 93 93 42 383 8 47 cML_o8 rIL_o8 2236 40 276 47074556 1542875609 = (60668701, 2786884176) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 290 93 93 42 383 8 47 cML_o8 rIL_o8 2236 40 236 60668701 2786884176 = (70685261, 4100596456) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 290 93 93 42 383 8 47 cML_o8 rIL_o8 2236 40 196 70685261 4100596456 = (77124221, 5197806336) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 290 93 93 42 383 8 47 cML_o8 rIL_o8 2236 40 156 77124221 5197806336 = (80084437, 5814804163) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 290 93 93 42 383 8 47 cML_o8 rIL_o8 2236 40 116 80084437 5814804163 = (80611147, 5943379591) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 290 93 93 42 383 8 47 cML_o8 rIL_o8 2236 40 76 80611147 5943379591 = (80611187, 5943391061) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 290 93 93 42 383 8 47 cML_o8 rIL_o8 2236 40 36 80611187 5943391061 = (80611187, 5943391061) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 290 93 93 42 383 8 47 cML_o8 rIL_o8 2236 36 0 80611187 5943391061 = (80611187, 5943391061) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 290 93 93 42 383 8 = (80611187, 5943391061) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 93 + 383 = 40 + 436 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 436 = 40 + 396 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 396 = 40 + 356 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 356 = 40 + 316 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 316 = 40 + 276 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 276 = 40 + 236 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 236 = 40 + 196 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 196 = 40 + 156 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 156 = 40 + 116 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 116 = 40 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 76 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  exact hPK_o8_11
private theorem row_o8_ok : rowCheck win19.lo win19.hi 1 (win19.ones 8) = true := by
  change rowCheck 3321 3420 1 ⟨214, 290, 93, 93, 42, 8, 31474⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win19.o9: S=162, D=220, w=71, t=71, u=33, g=1, A=793
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 663, 697, 731, 765, 798, 830, 861, 891, 920, 948, 975, 1001, 1026, 1050, 1073, 1095, 1116, 1136, 1155, 1173, 1190, 1206, 1221, 1235, 1248, 1260, 1271, 1281, 1290, 1298, 1305, 1311, 1316, 1320, 1323, 1325]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222, 1257, 1293]
private theorem hMF_o9 : cFastB 71 71 33 291 71 71 = 1326 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1326 = 36 := by decide +kernel
private theorem hML_o9 : buildCMid 71 71 33 291 (nmin (220 + 1) 71) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1326 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 220 71 71 33 = (245973, 31275257, 11280911) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 162 71 71 33 80 141 0 = 944384 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 162 71 71 33 80 61 944384 = 7543071 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 162 71 71 33 61 0 7543071 = 11575725 := by decide +kernel
private theorem hTR_o9 : triRankFastB 162 220 71 71 33 = 11575725 := by
  apply triRankFastB_of_chunk
  rw [show 220 + 1 = 80 + 141 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 141 = 80 + 61 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 220 71 71 33 291 1 36 cML_o9 rIL_o9 1326 40 322 0 0 = (1198701, 6000426) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 220 71 71 33 291 1 36 cML_o9 rIL_o9 1326 40 282 1198701 6000426 = (8022640, 69630320) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 220 71 71 33 291 1 36 cML_o9 rIL_o9 1326 40 242 8022640 69630320 = (16500699, 284272421) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 220 71 71 33 291 1 36 cML_o9 rIL_o9 1326 40 202 16500699 284272421 = (23112182, 677872096) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 220 71 71 33 291 1 36 cML_o9 rIL_o9 1326 40 162 23112182 677872096 = (27605582, 1121850156) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 220 71 71 33 291 1 36 cML_o9 rIL_o9 1326 40 122 27605582 1121850156 = (29983552, 1447869339) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 220 71 71 33 291 1 36 cML_o9 rIL_o9 1326 40 82 29983552 1447869339 = (30571092, 1549087926) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 220 71 71 33 291 1 36 cML_o9 rIL_o9 1326 40 42 30571092 1549087926 = (30575224, 1549944398) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 220 71 71 33 291 1 36 cML_o9 rIL_o9 1326 40 2 30575224 1549944398 = (30575224, 1549944398) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 220 71 71 33 291 1 36 cML_o9 rIL_o9 1326 2 0 30575224 1549944398 = (30575224, 1549944398) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 220 71 71 33 291 1 = (30575224, 1549944398) := by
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
private theorem row_o9_ok : rowCheck win19.lo win19.hi 1 (win19.ones 9) = true := by
  change rowCheck 3321 3420 1 ⟨162, 220, 71, 71, 33, 1, 793⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win19.h0: S=36, D=49, w=14, t=14, u=6, g=1, A=68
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
  change rowCheck 3321 3420 2 ⟨36, 49, 14, 14, 6, 1, 68⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win19.h1: S=102, D=139, w=44, t=44, u=20, g=12, A=142
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 335, 354, 372, 389, 405, 420, 434, 447, 459, 470, 480, 489, 497, 504, 510, 515, 519, 522, 524]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442, 468, 495, 522]
private theorem hMF_h1 : cFastB 44 44 20 183 44 44 = 525 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 525 = 22 := by decide +kernel
private theorem hML_h1 : buildCMid 44 44 20 183 (nmin (139 + 1) 44) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 12 525 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 139 44 44 20 = (61950, 4963700, 1754130) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 102 44 44 20 80 60 0 = 589438 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 102 44 44 20 60 0 589438 = 1839639 := by decide +kernel
private theorem hTR_h1 : triRankFastB 102 139 44 44 20 = 1839639 := by
  apply triRankFastB_of_chunk
  rw [show 139 + 1 = 80 + 60 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  exact hTR_h1_1
private theorem hPK_h1_0 : pluckerChunk 139 44 44 20 183 12 22 cML_h1 rIL_h1 525 40 187 0 0 = (651301, 10442549) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 139 44 44 20 183 12 22 cML_h1 rIL_h1 525 40 147 651301 10442549 = (2425325, 66494798) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 139 44 44 20 183 12 22 cML_h1 rIL_h1 525 40 107 2425325 66494798 = (3387785, 133521738) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 139 44 44 20 183 12 22 cML_h1 rIL_h1 525 40 67 3387785 133521738 = (3576947, 153052705) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 139 44 44 20 183 12 22 cML_h1 rIL_h1 525 40 27 3576947 153052705 = (3576947, 153052705) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 139 44 44 20 183 12 22 cML_h1 rIL_h1 525 27 0 3576947 153052705 = (3576947, 153052705) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 139 44 44 20 183 12 = (3576947, 153052705) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 44 + 183 = 40 + 187 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 187 = 40 + 147 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 147 = 40 + 107 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 107 = 40 + 67 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 67 = 40 + 27 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  exact hPK_h1_5
private theorem row_h1_ok : rowCheck win19.lo win19.hi 2 (win19.h1) = true := by
  change rowCheck 3321 3420 2 ⟨102, 139, 44, 44, 20, 12, 142⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win19_ok : windowCheck win19 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
