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
  change rowCheck 3421 3539 1 ⟨108, 147, 47, 47, 21, 0, 40866⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win20.o1: S=125, D=170, w=53, t=53, u=24, g=1, A=262146
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 474, 497, 519, 540, 560, 579, 597, 614, 630, 645, 659, 672, 684, 695, 705, 714, 722, 729, 735, 740, 744, 747, 749]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726]
private theorem hMF_o1 : cFastB 53 53 24 223 53 53 = 750 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 750 = 27 := by decide +kernel
private theorem hML_o1 : buildCMid 53 53 24 223 (nmin (170 + 1) 53) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 750 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 170 53 53 24 = (108375, 10600250, 3701550) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 125 53 53 24 80 91 0 = 679605 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 125 53 53 24 80 11 679605 = 3925040 := by decide +kernel
private theorem hTR_o1_2 : triRankChunk 125 53 53 24 11 0 3925040 = 3958645 := by decide +kernel
private theorem hTR_o1 : triRankFastB 125 170 53 53 24 = 3958645 := by
  apply triRankFastB_of_chunk
  rw [show 170 + 1 = 80 + 91 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  rw [show 91 = 80 + 11 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_1]
  exact hTR_o1_2
private theorem hPK_o1_0 : pluckerChunk 170 53 53 24 223 1 27 cML_o1 rIL_o1 750 40 236 0 0 = (901201, 4520976) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 170 53 53 24 223 1 27 cML_o1 rIL_o1 750 40 196 901201 4520976 = (4594240, 50032250) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 170 53 53 24 223 1 27 cML_o1 rIL_o1 750 40 156 4594240 50032250 = (7669006, 174948156) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 170 53 53 24 223 1 27 cML_o1 rIL_o1 750 40 116 7669006 174948156 = (9550966, 324287576) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 170 53 53 24 223 1 27 cML_o1 rIL_o1 750 40 76 9550966 324287576 = (10259181, 406424430) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 170 53 53 24 223 1 27 cML_o1 rIL_o1 750 40 36 10259181 406424430 = (10296831, 411966364) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 170 53 53 24 223 1 27 cML_o1 rIL_o1 750 36 0 10296831 411966364 = (10296831, 411966364) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 170 53 53 24 223 1 = (10296831, 411966364) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 53 + 223 = 40 + 236 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 236 = 40 + 196 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 196 = 40 + 156 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 156 = 40 + 116 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 116 = 40 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 76 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win20.lo win20.hi 1 (win20.ones 1) = true := by
  change rowCheck 3421 3539 1 ⟨125, 170, 53, 53, 24, 1, 262146⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win20.o2: S=138, D=188, w=60, t=60, u=27, g=2, A=178269
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 601, 627, 652, 676, 699, 721, 742, 762, 781, 799, 816, 832, 847, 861, 874, 886, 897, 907, 916, 924, 931, 937, 942, 946, 949, 951]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891, 921]
private theorem hMF_o2 : cFastB 60 60 27 248 60 60 = 952 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 952 = 30 := by decide +kernel
private theorem hML_o2 : buildCMid 60 60 27 248 (nmin (188 + 1) 60) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 952 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 188 60 60 27 = (151368, 16422238, 5849774) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 138 60 60 27 80 109 0 = 779068 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 138 60 60 27 80 29 779068 = 5534886 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 138 60 60 27 29 0 5534886 = 6060691 := by decide +kernel
private theorem hTR_o2 : triRankFastB 138 188 60 60 27 = 6060691 := by
  apply triRankFastB_of_chunk
  rw [show 188 + 1 = 80 + 109 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 109 = 80 + 29 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 188 60 60 27 248 2 30 cML_o2 rIL_o2 952 40 268 0 0 = (1002351, 6026340) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 188 60 60 27 248 2 30 cML_o2 rIL_o2 952 40 228 1002351 6026340 = (5840280, 63545228) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 188 60 60 27 248 2 30 cML_o2 rIL_o2 952 40 188 5840280 63545228 = (10479161, 231344738) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 188 60 60 27 248 2 30 cML_o2 rIL_o2 952 40 148 10479161 231344738 = (13628001, 465780858) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 188 60 60 27 248 2 30 cML_o2 rIL_o2 952 40 108 13628001 465780858 = (15255327, 649236422) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 188 60 60 27 248 2 30 cML_o2 rIL_o2 952 40 68 15255327 649236422 = (15594697, 699069095) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 188 60 60 27 248 2 30 cML_o2 rIL_o2 952 40 28 15594697 699069095 = (15594820, 699091665) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 188 60 60 27 248 2 30 cML_o2 rIL_o2 952 28 0 15594820 699091665 = (15594820, 699091665) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 188 60 60 27 248 2 = (15594820, 699091665) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 60 + 248 = 40 + 268 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 268 = 40 + 228 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 228 = 40 + 188 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 188 = 40 + 148 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 148 = 40 + 108 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 108 = 40 + 68 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 68 = 40 + 28 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  exact hPK_o2_7
private theorem row_o2_ok : rowCheck win20.lo win20.hi 1 (win20.ones 2) = true := by
  change rowCheck 3421 3539 1 ⟨138, 188, 60, 60, 27, 2, 178269⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win20.o3: S=152, D=207, w=66, t=66, u=30, g=3, A=866846
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 682, 712, 741, 769, 796, 822, 847, 871, 894, 916, 937, 957, 976, 994, 1011, 1027, 1042, 1056, 1069, 1081, 1092, 1102, 1111, 1119, 1126, 1132, 1137, 1141, 1144, 1146]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138]
private theorem hMF_o3 : cFastB 66 66 30 273 66 66 = 1147 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 1147 = 33 := by decide +kernel
private theorem hML_o3 : buildCMid 66 66 30 273 (nmin (207 + 1) 66) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 1147 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 207 66 66 30 = (200725, 23975741, 8544282) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 152 66 66 30 80 128 0 = 846136 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 152 66 66 30 80 48 846136 = 6700256 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 152 66 66 30 48 0 6700256 = 8852190 := by decide +kernel
private theorem hTR_o3 : triRankFastB 152 207 66 66 30 = 8852190 := by
  apply triRankFastB_of_chunk
  rw [show 207 + 1 = 80 + 128 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 128 = 80 + 48 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 207 66 66 30 273 3 33 cML_o3 rIL_o3 1147 40 299 0 0 = (1109451, 7775493) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 207 66 66 30 273 3 33 cML_o3 rIL_o3 1147 40 259 1109451 7775493 = (7049229, 78945182) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 207 66 66 30 273 3 33 cML_o3 rIL_o3 1147 40 219 7049229 78945182 = (13532314, 292856281) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 207 66 66 30 273 3 33 cML_o3 rIL_o3 1147 40 179 13532314 292856281 = (18264359, 625782243) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 207 66 66 30 273 3 33 cML_o3 rIL_o3 1147 40 139 18264359 625782243 = (21161219, 942703643) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 207 66 66 30 273 3 33 cML_o3 rIL_o3 1147 40 99 21161219 942703643 = (22281479, 1106635533) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 207 66 66 30 273 3 33 cML_o3 rIL_o3 1147 40 59 22281479 1106635533 = (22364718, 1121514891) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 207 66 66 30 273 3 33 cML_o3 rIL_o3 1147 40 19 22364718 1121514891 = (22364718, 1121514891) := by decide +kernel
private theorem hPK_o3_8 : pluckerChunk 207 66 66 30 273 3 33 cML_o3 rIL_o3 1147 19 0 22364718 1121514891 = (22364718, 1121514891) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 207 66 66 30 273 3 = (22364718, 1121514891) := by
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
  change rowCheck 3421 3539 1 ⟨152, 207, 66, 66, 30, 3, 866846⟩ = true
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
  change rowCheck 3421 3539 1 ⟨166, 226, 72, 72, 33, 4, 159675⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win20.o5: S=180, D=245, w=78, t=78, u=35, g=5, A=435873
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 738, 774, 810, 846, 882, 918, 954, 989, 1023, 1056, 1088, 1119, 1149, 1178, 1206, 1233, 1259, 1284, 1308, 1331, 1353, 1374, 1394, 1413, 1431, 1448, 1464, 1479, 1493, 1506, 1518, 1529, 1539, 1548, 1556, 1563, 1569, 1574, 1578, 1581, 1583]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437, 1476, 1515, 1555]
private theorem hMF_o5 : cFastB 78 78 35 323 78 78 = 1584 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1584 = 39 := by decide +kernel
private theorem hML_o5 : buildCMid 78 78 35 323 (nmin (245 + 1) 78) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1584 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 245 78 78 35 = (327888, 46346916, 16490922) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 180 78 78 35 80 166 0 = 973159 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 180 78 78 35 80 86 973159 = 8126705 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 180 78 78 35 80 6 8126705 = 17114879 := by decide +kernel
private theorem hTR_o5_3 : triRankChunk 180 78 78 35 6 0 17114879 = 17124749 := by decide +kernel
private theorem hTR_o5 : triRankFastB 180 245 78 78 35 = 17124749 := by
  apply triRankFastB_of_chunk
  rw [show 245 + 1 = 80 + 166 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 166 = 80 + 86 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  rw [show 86 = 80 + 6 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_2]
  exact hTR_o5_3
private theorem hPK_o5_0 : pluckerChunk 245 78 78 35 323 5 39 cML_o5 rIL_o5 1584 40 361 0 0 = (1323651, 11916399) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 245 78 78 35 323 5 39 cML_o5 rIL_o5 1584 40 321 1323651 11916399 = (9185429, 114392888) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 245 78 78 35 323 5 39 cML_o5 rIL_o5 1584 40 281 9185429 114392888 = (20525594, 429760396) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 245 78 78 35 323 5 39 cML_o5 rIL_o5 1584 40 241 20525594 429760396 = (29647562, 995232931) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 245 78 78 35 323 5 39 cML_o5 rIL_o5 1584 40 201 29647562 995232931 = (36242682, 1664080011) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 245 78 78 35 323 5 39 cML_o5 rIL_o5 1584 40 161 36242682 1664080011 = (40303402, 2234539891) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 245 78 78 35 323 5 39 cML_o5 rIL_o5 1584 40 121 40303402 2234539891 = (41930817, 2523864120) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 245 78 78 35 323 5 39 cML_o5 rIL_o5 1584 40 81 41930817 2523864120 = (42091167, 2557757466) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 245 78 78 35 323 5 39 cML_o5 rIL_o5 1584 40 41 42091167 2557757466 = (42091167, 2557757466) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 245 78 78 35 323 5 39 cML_o5 rIL_o5 1584 40 1 42091167 2557757466 = (42091167, 2557757466) := by decide +kernel
private theorem hPK_o5_10 : pluckerChunk 245 78 78 35 323 5 39 cML_o5 rIL_o5 1584 1 0 42091167 2557757466 = (42091167, 2557757466) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 245 78 78 35 323 5 = (42091167, 2557757466) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 78 + 323 = 40 + 361 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 361 = 40 + 321 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 321 = 40 + 281 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 281 = 40 + 241 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 241 = 40 + 201 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 201 = 40 + 161 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 161 = 40 + 121 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 121 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_9]
  exact hPK_o5_10
private theorem row_o5_ok : rowCheck win20.lo win20.hi 1 (win20.ones 5) = true := by
  change rowCheck 3421 3539 1 ⟨180, 245, 78, 78, 35, 5, 435873⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win20.o6: S=193, D=262, w=84, t=84, u=38, g=6, A=414182
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 819, 858, 897, 936, 975, 1014, 1053, 1092, 1130, 1167, 1203, 1238, 1272, 1305, 1337, 1368, 1398, 1427, 1455, 1482, 1508, 1533, 1557, 1580, 1602, 1623, 1643, 1662, 1680, 1697, 1713, 1728, 1742, 1755, 1767, 1778, 1788, 1797, 1805, 1812, 1818, 1823, 1827, 1830, 1832]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659, 1701, 1743, 1786, 1829]
private theorem hMF_o6 : cFastB 84 84 38 346 84 84 = 1833 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1833 = 42 := by decide +kernel
private theorem hML_o6 : buildCMid 84 84 38 346 (nmin (262 + 1) 84) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1833 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 262 84 84 38 = (405093, 61289410, 21957741) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 193 84 84 38 80 183 0 = 1078650 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 193 84 84 38 80 103 1078650 = 8915734 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 193 84 84 38 80 23 8915734 = 22323883 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 193 84 84 38 23 0 22323883 = 22729833 := by decide +kernel
private theorem hTR_o6 : triRankFastB 193 262 84 84 38 = 22729833 := by
  apply triRankFastB_of_chunk
  rw [show 262 + 1 = 80 + 183 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 183 = 80 + 103 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 103 = 80 + 23 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  exact hTR_o6_3
private theorem hPK_o6_0 : pluckerChunk 262 84 84 38 346 6 42 cML_o6 rIL_o6 1833 40 390 0 0 = (1418851, 14189474) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 262 84 84 38 346 6 42 cML_o6 rIL_o6 1833 40 350 1418851 14189474 = (9927520, 133206804) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 262 84 84 38 346 6 42 cML_o6 rIL_o6 1833 40 310 9927520 133206804 = (24170119, 500584798) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 262 84 84 38 346 6 42 cML_o6 rIL_o6 1833 40 270 24170119 500584798 = (36070389, 1188880720) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 262 84 84 38 346 6 42 cML_o6 rIL_o6 1833 40 230 36070389 1188880720 = (45065689, 2061818680) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 262 84 84 38 346 6 42 cML_o6 rIL_o6 1833 40 190 45065689 2061818680 = (51128189, 2888919840) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 262 84 84 38 346 6 42 cML_o6 rIL_o6 1833 40 150 51128189 2888919840 = (54274749, 3438872146) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 262 84 84 38 346 6 42 cML_o6 rIL_o6 1833 40 110 54274749 3438872146 = (55048239, 3601905660) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 262 84 84 38 346 6 42 cML_o6 rIL_o6 1833 40 70 55048239 3601905660 = (55055424, 3603680935) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 262 84 84 38 346 6 42 cML_o6 rIL_o6 1833 40 30 55055424 3603680935 = (55055424, 3603680935) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 262 84 84 38 346 6 42 cML_o6 rIL_o6 1833 30 0 55055424 3603680935 = (55055424, 3603680935) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 262 84 84 38 346 6 = (55055424, 3603680935) := by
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
private theorem row_o6_ok : rowCheck win20.lo win20.hi 1 (win20.ones 6) = true := by
  change rowCheck 3421 3539 1 ⟨193, 262, 84, 84, 38, 6, 414182⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win20.o7: S=207, D=282, w=89, t=89, u=41, g=7, A=838440
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 945, 987, 1029, 1071, 1113, 1155, 1197, 1238, 1278, 1317, 1355, 1392, 1428, 1463, 1497, 1530, 1562, 1593, 1623, 1652, 1680, 1707, 1733, 1758, 1782, 1805, 1827, 1848, 1868, 1887, 1905, 1922, 1938, 1953, 1967, 1980, 1992, 2003, 2013, 2022, 2030, 2037, 2043, 2048, 2052, 2055, 2057]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852, 1896, 1941, 1986, 2032]
private theorem hMF_o7 : cFastB 89 89 41 371 89 89 = 2058 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 2058 = 45 := by decide +kernel
private theorem hML_o7 : buildCMid 89 89 41 371 (nmin (282 + 1) 89) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 2058 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 282 89 89 41 = (490833, 79771510, 28246862) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 207 89 89 41 80 203 0 = 1060084 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 207 89 89 41 80 123 1060084 = 9119716 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 207 89 89 41 80 43 9119716 = 26978718 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 207 89 89 41 43 0 26978718 = 29468898 := by decide +kernel
private theorem hTR_o7 : triRankFastB 207 282 89 89 41 = 29468898 := by
  apply triRankFastB_of_chunk
  rw [show 282 + 1 = 80 + 203 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 203 = 80 + 123 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 123 = 80 + 43 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 282 89 89 41 371 7 45 cML_o7 rIL_o7 2058 40 420 0 0 = (1531901, 16848816) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 282 89 89 41 371 7 45 cML_o7 rIL_o7 2058 40 380 1531901 16848816 = (10785091, 155388246) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 282 89 89 41 371 7 45 cML_o7 rIL_o7 2058 40 340 10785091 155388246 = (28018899, 583063540) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 282 89 89 41 371 7 45 cML_o7 rIL_o7 2058 40 300 28018899 583063540 = (43080993, 1409189954) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 282 89 89 41 371 7 45 cML_o7 rIL_o7 2058 40 260 43080993 1409189954 = (54912353, 2517701854) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 282 89 89 41 371 7 45 cML_o7 rIL_o7 2058 40 220 54912353 2517701854 = (63450913, 3655677754) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 282 89 89 41 371 7 45 cML_o7 rIL_o7 2058 40 180 63450913 3655677754 = (68696712, 4559701259) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 282 89 89 41 371 7 45 cML_o7 rIL_o7 2058 40 140 68696712 4559701259 = (70823671, 5006105382) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 282 89 89 41 371 7 45 cML_o7 rIL_o7 2058 40 100 70823671 5006105382 = (71066615, 5065493004) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 282 89 89 41 371 7 45 cML_o7 rIL_o7 2058 40 60 71066615 5065493004 = (71066615, 5065493004) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 282 89 89 41 371 7 45 cML_o7 rIL_o7 2058 40 20 71066615 5065493004 = (71066615, 5065493004) := by decide +kernel
private theorem hPK_o7_11 : pluckerChunk 282 89 89 41 371 7 45 cML_o7 rIL_o7 2058 20 0 71066615 5065493004 = (71066615, 5065493004) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 282 89 89 41 371 7 = (71066615, 5065493004) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 89 + 371 = 40 + 420 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 420 = 40 + 380 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 380 = 40 + 340 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 340 = 40 + 300 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 300 = 40 + 260 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 260 = 40 + 220 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 220 = 40 + 180 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 180 = 40 + 140 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 140 = 40 + 100 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 100 = 40 + 60 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  rw [show 60 = 40 + 20 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_10]
  exact hPK_o7_11
private theorem row_o7_ok : rowCheck win20.lo win20.hi 1 (win20.ones 7) = true := by
  change rowCheck 3421 3539 1 ⟨207, 282, 89, 89, 41, 7, 838440⟩ = true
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
  change rowCheck 3421 3539 1 ⟨218, 296, 96, 96, 44, 8, 178571⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win20.o9: S=173, D=235, w=76, t=76, u=34, g=1, A=797
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 735, 770, 805, 840, 875, 910, 944, 977, 1009, 1040, 1070, 1099, 1127, 1154, 1180, 1205, 1229, 1252, 1274, 1295, 1315, 1334, 1352, 1369, 1385, 1400, 1414, 1427, 1439, 1450, 1460, 1469, 1477, 1484, 1490, 1495, 1499, 1502, 1504]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222, 1257, 1293, 1329, 1366, 1403, 1441, 1479]
private theorem hMF_o9 : cFastB 76 76 34 311 76 76 = 1505 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1505 = 38 := by decide +kernel
private theorem hML_o9 : buildCMid 76 76 34 311 (nmin (235 + 1) 76) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1505 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 235 76 76 34 = (297990, 40482995, 14590450) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 173 76 76 34 80 156 0 = 1000763 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 173 76 76 34 80 76 1000763 = 8105115 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 173 76 76 34 76 0 8105115 = 14960390 := by decide +kernel
private theorem hTR_o9 : triRankFastB 173 235 76 76 34 = 14960390 := by
  apply triRankFastB_of_chunk
  rw [show 235 + 1 = 80 + 156 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 156 = 80 + 76 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 235 76 76 34 311 1 38 cML_o9 rIL_o9 1505 40 347 0 0 = (1287951, 6444261) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 235 76 76 34 311 1 38 cML_o9 rIL_o9 1505 40 307 1287951 6444261 = (8874461, 75312882) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 235 76 76 34 311 1 38 cML_o9 rIL_o9 1505 40 267 8874461 75312882 = (19431375, 312944131) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 235 76 76 34 311 1 38 cML_o9 rIL_o9 1505 40 227 19431375 312944131 = (28015583, 779050614) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 235 76 76 34 311 1 38 cML_o9 rIL_o9 1505 40 187 28015583 779050614 = (34209123, 1357880594) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 235 76 76 34 311 1 38 cML_o9 rIL_o9 1505 40 147 34209123 1357880594 = (37994729, 1859100004) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 235 76 76 34 311 1 38 cML_o9 rIL_o9 1505 40 107 37994729 1859100004 = (39488859, 2112260116) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 235 76 76 34 311 1 38 cML_o9 rIL_o9 1505 40 67 39488859 2112260116 = (39627256, 2140307176) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 235 76 76 34 311 1 38 cML_o9 rIL_o9 1505 40 27 39627256 2140307176 = (39627256, 2140307176) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 235 76 76 34 311 1 38 cML_o9 rIL_o9 1505 27 0 39627256 2140307176 = (39627256, 2140307176) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 235 76 76 34 311 1 = (39627256, 2140307176) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 76 + 311 = 40 + 347 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 347 = 40 + 307 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 307 = 40 + 267 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 267 = 40 + 227 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 227 = 40 + 187 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 187 = 40 + 147 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 147 = 40 + 107 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 107 = 40 + 67 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  rw [show 67 = 40 + 27 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_8]
  exact hPK_o9_9
private theorem row_o9_ok : rowCheck win20.lo win20.hi 1 (win20.ones 9) = true := by
  change rowCheck 3421 3539 1 ⟨173, 235, 76, 76, 34, 1, 797⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win20.h0: S=34, D=46, w=14, t=14, u=6, g=1, A=69
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 48, 53, 57, 60, 62]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61]
private theorem hMF_h0 : cFastB 14 14 6 60 14 14 = 63 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 63 = 7 := by decide +kernel
private theorem hML_h0 : buildCMid 14 14 6 60 (nmin (46 + 1) 14) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 63 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 46 14 14 6 = (2520, 66444, 22288) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 34 14 14 6 47 0 0 = 25801 := by decide +kernel
private theorem hTR_h0 : triRankFastB 34 46 14 14 6 = 25801 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 46 14 14 6 60 1 7 cML_h0 rIL_h0 63 40 34 0 0 = (54646, 549047) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 46 14 14 6 60 1 7 cML_h0 rIL_h0 63 34 0 54646 549047 = (60549, 735725) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 46 14 14 6 60 1 = (60549, 735725) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 14 + 60 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  exact hPK_h0_1
private theorem row_h0_ok : rowCheck win20.lo win20.hi 2 (win20.h0) = true := by
  change rowCheck 3421 3539 2 ⟨34, 46, 14, 14, 6, 1, 69⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win20.h1: S=127, D=172, w=56, t=56, u=27, g=16, A=169
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 489, 515, 540, 564, 587, 609, 630, 650, 669, 687, 704, 720, 735, 749, 762, 774, 785, 795, 804, 812, 819, 825, 830, 834, 837, 839]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553, 584, 616, 648, 681, 714, 748, 782, 817]
private theorem hMF_h1 : cFastB 56 56 27 228 56 56 = 840 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 840 = 28 := by decide +kernel
private theorem hML_h1 : buildCMid 56 56 27 228 (nmin (172 + 1) 56) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 16 840 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 172 56 56 27 = (121800, 12121130, 4407130) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 127 56 56 27 80 93 0 = 789233 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 127 56 56 27 80 13 789233 = 4456799 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 127 56 56 27 13 0 4456799 = 4510489 := by decide +kernel
private theorem hTR_h1 : triRankFastB 127 172 56 56 27 = 4510489 := by
  apply triRankFastB_of_chunk
  rw [show 172 + 1 = 80 + 93 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  rw [show 93 = 80 + 13 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_1]
  exact hTR_h1_2
private theorem hPK_h1_0 : pluckerChunk 172 56 56 27 228 16 28 cML_h1 rIL_h1 840 40 244 0 0 = (823851, 16494084) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 172 56 56 27 228 16 28 cML_h1 rIL_h1 840 40 204 823851 16494084 = (4321059, 119725221) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 172 56 56 27 228 16 28 cML_h1 rIL_h1 840 40 164 4321059 119725221 = (6996819, 291103541) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 172 56 56 27 228 16 28 cML_h1 rIL_h1 840 40 124 6996819 291103541 = (8328595, 427904199) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 172 56 56 27 228 16 28 cML_h1 rIL_h1 840 40 84 8328595 427904199 = (8525321, 454742548) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 172 56 56 27 228 16 28 cML_h1 rIL_h1 840 40 44 8525321 454742548 = (8525321, 454742548) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 172 56 56 27 228 16 28 cML_h1 rIL_h1 840 40 4 8525321 454742548 = (8525321, 454742548) := by decide +kernel
private theorem hPK_h1_7 : pluckerChunk 172 56 56 27 228 16 28 cML_h1 rIL_h1 840 4 0 8525321 454742548 = (8525321, 454742548) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 172 56 56 27 228 16 = (8525321, 454742548) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 56 + 228 = 40 + 244 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 244 = 40 + 204 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 204 = 40 + 164 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 164 = 40 + 124 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 124 = 40 + 84 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 84 = 40 + 44 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  rw [show 44 = 40 + 4 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_6]
  exact hPK_h1_7
private theorem row_h1_ok : rowCheck win20.lo win20.hi 2 (win20.h1) = true := by
  change rowCheck 3421 3539 2 ⟨127, 172, 56, 56, 27, 16, 169⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win20_ok : windowCheck win20 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
