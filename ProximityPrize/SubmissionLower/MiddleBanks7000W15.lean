import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win15.o0: S=111, D=151, w=48, t=48, u=22, g=0, A=76951
private def cML_o0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 390, 411, 431, 450, 468, 485, 501, 516, 530, 543, 555, 566, 576, 585, 593, 600, 606, 611, 615, 618, 620]
private def rIL_o0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342, 361, 380, 400, 420, 441, 462, 484, 506, 529, 552, 576, 600]
private theorem hMF_o0 : cFastB 48 48 22 199 48 48 = 621 := by decide +kernel
private theorem hsB_o0 : Nat.sqrt 621 = 24 := by decide +kernel
private theorem hML_o0 : buildCMid 48 48 22 199 (nmin (151 + 1) 48) 0 = cML_o0 := by decide +kernel
private theorem hRL_o0 : buildRInf 0 621 200 1 = rIL_o0 := by decide +kernel
private theorem hTS_o0 : triStatsFast 151 48 48 22 = (79488, 6922701, 2458010) := by decide +kernel
private theorem hTR_o0_0 : triRankChunk 111 48 48 22 80 72 0 = 645484 := by decide +kernel
private theorem hTR_o0_1 : triRankChunk 111 48 48 22 72 0 645484 = 2570950 := by decide +kernel
private theorem hTR_o0 : triRankFastB 111 151 48 48 22 = 2570950 := by
  apply triRankFastB_of_chunk
  rw [show 151 + 1 = 80 + 72 by decide, triRankChunk_add, Nat.zero_add, hTR_o0_0]
  exact hTR_o0_1
private theorem hPK_o0_0 : pluckerChunk 151 48 48 22 199 0 24 cML_o0 rIL_o0 621 40 207 0 0 = (794101, 3194273) := by decide +kernel
private theorem hPK_o0_1 : pluckerChunk 151 48 48 22 199 0 24 cML_o0 rIL_o0 621 40 167 794101 3194273 = (3572099, 37879709) := by decide +kernel
private theorem hPK_o0_2 : pluckerChunk 151 48 48 22 199 0 24 cML_o0 rIL_o0 621 40 127 3572099 37879709 = (5637963, 126850629) := by decide +kernel
private theorem hPK_o0_3 : pluckerChunk 151 48 48 22 199 0 24 cML_o0 rIL_o0 621 40 87 5637963 126850629 = (6712143, 214181529) := by decide +kernel
private theorem hPK_o0_4 : pluckerChunk 151 48 48 22 199 0 24 cML_o0 rIL_o0 621 40 47 6712143 214181529 = (6922323, 238245968) := by decide +kernel
private theorem hPK_o0_5 : pluckerChunk 151 48 48 22 199 0 24 cML_o0 rIL_o0 621 40 7 6922323 238245968 = (6922323, 238245968) := by decide +kernel
private theorem hPK_o0_6 : pluckerChunk 151 48 48 22 199 0 24 cML_o0 rIL_o0 621 7 0 6922323 238245968 = (6922323, 238245968) := by decide +kernel
private theorem hPK_o0 : pluckerUGFast 151 48 48 22 199 0 = (6922323, 238245968) := by
  apply pluckerUGFast_of_chunk hMF_o0 hsB_o0 hML_o0 hRL_o0
  rw [show 48 + 199 = 40 + 207 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_0]
  rw [show 207 = 40 + 167 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_1]
  rw [show 167 = 40 + 127 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_2]
  rw [show 127 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_3]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_4]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_5]
  exact hPK_o0_6
private theorem row_o0_ok : rowCheck win15.lo win15.hi 1 (win15.ones 0) = true := by
  change rowCheck 2831 2960 1 ⟨111, 151, 48, 48, 22, 0, 76951⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win15.o1: S=125, D=170, w=54, t=53, u=25, g=1, A=83774
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 480, 504, 527, 549, 570, 590, 609, 627, 644, 660, 675, 689, 702, 714, 725, 735, 744, 752, 759, 765, 770, 774, 777]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753]
private theorem hMF_o1 : cFastB 54 53 25 224 53 54 = 779 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 779 = 27 := by decide +kernel
private theorem hML_o1 : buildCMid 54 53 25 224 (nmin (170 + 1) 53) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 779 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 170 54 53 25 = (112203, 10999261, 3906812) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 125 54 53 25 80 91 0 = 714020 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 125 54 53 25 80 11 714020 = 4052215 := by decide +kernel
private theorem hTR_o1_2 : triRankChunk 125 54 53 25 11 0 4052215 = 4085820 := by decide +kernel
private theorem hTR_o1 : triRankFastB 125 170 54 53 25 = 4085820 := by
  apply triRankFastB_of_chunk
  rw [show 170 + 1 = 80 + 91 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  rw [show 91 = 80 + 11 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_1]
  exact hTR_o1_2
private theorem hPK_o1_0 : pluckerChunk 170 54 53 25 224 1 27 cML_o1 rIL_o1 779 40 238 0 0 = (901201, 4520976) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 170 54 53 25 224 1 27 cML_o1 rIL_o1 779 40 198 901201 4520976 = (4695160, 50125365) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 170 54 53 25 224 1 27 cML_o1 rIL_o1 779 40 158 4695160 50125365 = (7908379, 177213266) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 170 54 53 25 224 1 27 cML_o1 rIL_o1 779 40 118 7908379 177213266 = (9884759, 331760426) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 170 54 53 25 224 1 27 cML_o1 rIL_o1 779 40 78 9884759 331760426 = (10640994, 418650592) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 170 54 53 25 224 1 27 cML_o1 rIL_o1 779 40 38 10640994 418650592 = (10685280, 425124196) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 170 54 53 25 224 1 27 cML_o1 rIL_o1 779 38 0 10685280 425124196 = (10685280, 425124196) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 170 54 53 25 224 1 = (10685280, 425124196) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 54 + 224 = 40 + 238 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 238 = 40 + 198 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 198 = 40 + 158 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 158 = 40 + 118 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 118 = 40 + 78 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 78 = 40 + 38 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win15.lo win15.hi 1 (win15.ones 1) = true := by
  change rowCheck 2831 2960 1 ⟨125, 170, 54, 53, 25, 1, 83774⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win15.o2: S=138, D=188, w=60, t=59, u=27, g=2, A=41887
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 601, 627, 652, 676, 699, 721, 742, 762, 781, 799, 816, 832, 847, 861, 874, 886, 897, 907, 916, 924, 931, 937, 942, 946, 949]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891, 921]
private theorem hMF_o2 : cFastB 60 59 27 248 59 60 = 951 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 951 = 30 := by decide +kernel
private theorem hML_o2 : buildCMid 60 59 27 248 (nmin (188 + 1) 59) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 951 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 188 60 59 27 = (151239, 16406242, 5842034) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 138 60 59 27 80 109 0 = 777716 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 138 60 59 27 80 29 777716 = 5530884 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 138 60 59 27 29 0 5530884 = 6056689 := by decide +kernel
private theorem hTR_o2 : triRankFastB 138 188 60 59 27 = 6056689 := by
  apply triRankFastB_of_chunk
  rw [show 188 + 1 = 80 + 109 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 109 = 80 + 29 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 188 60 59 27 248 2 30 cML_o2 rIL_o2 951 40 268 0 0 = (1002351, 6026340) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 188 60 59 27 248 2 30 cML_o2 rIL_o2 951 40 228 1002351 6026340 = (5837700, 63543099) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 188 60 59 27 248 2 30 cML_o2 rIL_o2 951 40 188 5837700 63543099 = (10471442, 231311384) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 188 60 59 27 248 2 30 cML_o2 rIL_o2 951 40 148 10471442 231311384 = (13616182, 465595184) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 188 60 59 27 248 2 30 cML_o2 rIL_o2 951 40 108 13616182 465595184 = (15241008, 648840884) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 188 60 59 27 248 2 30 cML_o2 rIL_o2 951 40 68 15241008 648840884 = (15579478, 698551734) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 188 60 59 27 248 2 30 cML_o2 rIL_o2 951 40 28 15579478 698551734 = (15579598, 698573759) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 188 60 59 27 248 2 30 cML_o2 rIL_o2 951 28 0 15579598 698573759 = (15579598, 698573759) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 188 60 59 27 248 2 = (15579598, 698573759) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 60 + 248 = 40 + 268 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 268 = 40 + 228 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 228 = 40 + 188 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 188 = 40 + 148 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 148 = 40 + 108 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 108 = 40 + 68 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 68 = 40 + 28 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  exact hPK_o2_7
private theorem row_o2_ok : rowCheck win15.lo win15.hi 1 (win15.ones 2) = true := by
  change rowCheck 2831 2960 1 ⟨138, 188, 60, 59, 27, 2, 41887⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win15.o3: S=152, D=207, w=66, t=66, u=31, g=3, A=8302
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 624, 656, 687, 717, 746, 774, 801, 827, 852, 876, 899, 921, 942, 962, 981, 999, 1016, 1032, 1047, 1061, 1074, 1086, 1097, 1107, 1116, 1124, 1131, 1137, 1142, 1146, 1149, 1151]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138]
private theorem hMF_o3 : cFastB 66 66 31 273 66 66 = 1152 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 1152 = 33 := by decide +kernel
private theorem hML_o3 : buildCMid 66 66 31 273 (nmin (207 + 1) 66) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 1152 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 207 66 66 31 = (201600, 24080736, 8600272) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 152 66 66 31 80 128 0 = 850066 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 152 66 66 31 80 48 850066 = 6730056 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 152 66 66 31 48 0 6730056 = 8890395 := by decide +kernel
private theorem hTR_o3 : triRankFastB 152 207 66 66 31 = 8890395 := by
  apply triRankFastB_of_chunk
  rw [show 207 + 1 = 80 + 128 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 128 = 80 + 48 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 207 66 66 31 273 3 33 cML_o3 rIL_o3 1152 40 299 0 0 = (1109451, 7775493) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 207 66 66 31 273 3 33 cML_o3 rIL_o3 1152 40 259 1109451 7775493 = (7063239, 78953069) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 207 66 66 31 273 3 33 cML_o3 rIL_o3 1152 40 219 7063239 78953069 = (13578949, 293280431) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 207 66 66 31 273 3 33 cML_o3 rIL_o3 1152 40 179 13578949 293280431 = (18336094, 627472993) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 207 66 66 31 273 3 33 cML_o3 rIL_o3 1152 40 139 18336094 627472993 = (21250054, 945948993) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 207 66 66 31 273 3 33 cML_o3 rIL_o3 1152 40 99 21250054 945948993 = (22379414, 1111080384) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 207 66 66 31 273 3 33 cML_o3 rIL_o3 1152 40 59 22379414 1111080384 = (22464278, 1126237871) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 207 66 66 31 273 3 33 cML_o3 rIL_o3 1152 40 19 22464278 1126237871 = (22464278, 1126237871) := by decide +kernel
private theorem hPK_o3_8 : pluckerChunk 207 66 66 31 273 3 33 cML_o3 rIL_o3 1152 19 0 22464278 1126237871 = (22464278, 1126237871) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 207 66 66 31 273 3 = (22464278, 1126237871) := by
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
private theorem row_o3_ok : rowCheck win15.lo win15.hi 1 (win15.ones 3) = true := by
  change rowCheck 2831 2960 1 ⟨152, 207, 66, 66, 31, 3, 8302⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win15.o4: S=169, D=230, w=73, t=72, u=34, g=4, A=4546
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 735, 770, 805, 839, 872, 904, 935, 965, 994, 1022, 1049, 1075, 1100, 1124, 1147, 1169, 1190, 1210, 1229, 1247, 1264, 1280, 1295, 1309, 1322, 1334, 1345, 1355, 1364, 1372, 1379, 1385, 1390, 1394, 1397]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266, 1302, 1339, 1376]
private theorem hMF_o4 : cFastB 73 72 34 303 72 73 = 1399 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1399 = 37 := by decide +kernel
private theorem hML_o4 : buildCMid 73 72 34 303 (nmin (230 + 1) 72) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1399 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 230 73 72 34 = (272142, 36095363, 12838436) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 169 73 72 34 80 151 0 = 917915 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 169 73 72 34 80 71 917915 = 7603909 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 169 73 72 34 71 0 7603909 = 13359700 := by decide +kernel
private theorem hTR_o4 : triRankFastB 169 230 73 72 34 = 13359700 := by
  apply triRankFastB_of_chunk
  rw [show 230 + 1 = 80 + 151 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 151 = 80 + 71 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 230 73 72 34 303 4 37 cML_o4 rIL_o4 1399 40 336 0 0 = (1240351, 9928602) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 230 73 72 34 303 4 37 cML_o4 rIL_o4 1399 40 296 1240351 9928602 = (8423335, 97976874) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 230 73 72 34 303 4 37 cML_o4 rIL_o4 1399 40 256 8423335 97976874 = (17640881, 369112474) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 230 73 72 34 303 4 37 cML_o4 rIL_o4 1399 40 216 17640881 369112474 = (24820555, 835842038) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 230 73 72 34 303 4 37 cML_o4 rIL_o4 1399 40 176 24820555 835842038 = (29763535, 1351920298) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 230 73 72 34 303 4 37 cML_o4 rIL_o4 1399 40 136 29763535 1351920298 = (32470186, 1738817166) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 230 73 72 34 303 4 37 cML_o4 rIL_o4 1399 40 96 32470186 1738817166 = (33215836, 1872086668) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 230 73 72 34 303 4 37 cML_o4 rIL_o4 1399 40 56 33215836 1872086668 = (33227917, 1874659639) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 230 73 72 34 303 4 37 cML_o4 rIL_o4 1399 40 16 33227917 1874659639 = (33227917, 1874659639) := by decide +kernel
private theorem hPK_o4_9 : pluckerChunk 230 73 72 34 303 4 37 cML_o4 rIL_o4 1399 16 0 33227917 1874659639 = (33227917, 1874659639) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 230 73 72 34 303 4 = (33227917, 1874659639) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 73 + 303 = 40 + 336 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 336 = 40 + 296 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 296 = 40 + 256 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 256 = 40 + 216 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 216 = 40 + 176 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 176 = 40 + 136 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 136 = 40 + 96 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 96 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_8]
  exact hPK_o4_9
private theorem row_o4_ok : rowCheck win15.lo win15.hi 1 (win15.ones 4) = true := by
  change rowCheck 2831 2960 1 ⟨169, 230, 73, 72, 34, 4, 4546⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win15.o5: S=181, D=246, w=79, t=79, u=36, g=5, A=4381
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 740, 777, 814, 851, 888, 925, 962, 998, 1033, 1067, 1100, 1132, 1163, 1193, 1222, 1250, 1277, 1303, 1328, 1352, 1375, 1397, 1418, 1438, 1457, 1475, 1492, 1508, 1523, 1537, 1550, 1562, 1573, 1583, 1592, 1600, 1607, 1613, 1618, 1622, 1625, 1627]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437, 1476, 1515, 1555, 1595]
private theorem hMF_o5 : cFastB 79 79 36 325 79 79 = 1628 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1628 = 40 := by decide +kernel
private theorem hML_o5 : buildCMid 79 79 36 325 (nmin (246 + 1) 79) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1628 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 246 79 79 36 = (337810, 47998324, 17225498) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 181 79 79 36 80 167 0 = 1018308 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 181 79 79 36 80 87 1018308 = 8379572 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 181 79 79 36 80 7 8379572 = 17733072 := by decide +kernel
private theorem hTR_o5_3 : triRankChunk 181 79 79 36 7 0 17733072 = 17747898 := by decide +kernel
private theorem hTR_o5 : triRankFastB 181 246 79 79 36 = 17747898 := by
  apply triRankFastB_of_chunk
  rw [show 246 + 1 = 80 + 167 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 167 = 80 + 87 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  rw [show 87 = 80 + 7 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_2]
  exact hTR_o5_3
private theorem hPK_o5_0 : pluckerChunk 246 79 79 36 325 5 40 cML_o5 rIL_o5 1628 40 364 0 0 = (1329601, 11969788) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 246 79 79 36 325 5 40 cML_o5 rIL_o5 1628 40 324 1329601 11969788 = (9244613, 114955082) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 246 79 79 36 325 5 40 cML_o5 rIL_o5 1628 40 284 9244613 114955082 = (20979727, 433144647) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 246 79 79 36 325 5 40 cML_o5 rIL_o5 1628 40 244 20979727 433144647 = (30463653, 1010104588) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 246 79 79 36 325 5 40 cML_o5 rIL_o5 1628 40 204 30463653 1010104588 = (37353133, 1700545188) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 246 79 79 36 325 5 40 cML_o5 rIL_o5 1628 40 164 37353133 1700545188 = (41637813, 2297456188) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 246 79 79 36 325 5 40 cML_o5 rIL_o5 1628 40 124 41637813 2297456188 = (43409923, 2610623285) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 246 79 79 36 325 5 40 cML_o5 rIL_o5 1628 40 84 43409923 2610623285 = (43607891, 2652289333) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 246 79 79 36 325 5 40 cML_o5 rIL_o5 1628 40 44 43607891 2652289333 = (43607891, 2652289333) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 246 79 79 36 325 5 40 cML_o5 rIL_o5 1628 40 4 43607891 2652289333 = (43607891, 2652289333) := by decide +kernel
private theorem hPK_o5_10 : pluckerChunk 246 79 79 36 325 5 40 cML_o5 rIL_o5 1628 4 0 43607891 2652289333 = (43607891, 2652289333) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 246 79 79 36 325 5 = (43607891, 2652289333) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 79 + 325 = 40 + 364 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 364 = 40 + 324 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 324 = 40 + 284 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 284 = 40 + 244 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 244 = 40 + 204 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 204 = 40 + 164 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 164 = 40 + 124 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 124 = 40 + 84 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 84 = 40 + 44 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  rw [show 44 = 40 + 4 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_9]
  exact hPK_o5_10
private theorem row_o5_ok : rowCheck win15.lo win15.hi 1 (win15.ones 5) = true := by
  change rowCheck 2831 2960 1 ⟨181, 246, 79, 79, 36, 5, 4381⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win15.o6: S=192, D=261, w=83, t=83, u=40, g=6, A=5502
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 902, 943, 984, 1024, 1063, 1101, 1138, 1174, 1209, 1243, 1276, 1308, 1339, 1369, 1398, 1426, 1453, 1479, 1504, 1528, 1551, 1573, 1594, 1614, 1633, 1651, 1668, 1684, 1699, 1713, 1726, 1738, 1749, 1759, 1768, 1776, 1783, 1789, 1794, 1798, 1801, 1803]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659, 1701, 1743, 1786]
private theorem hMF_o6 : cFastB 83 83 40 344 83 83 = 1804 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1804 = 42 := by decide +kernel
private theorem hML_o6 : buildCMid 83 83 40 344 (nmin (261 + 1) 83) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1804 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 261 83 83 40 = (397782, 59892800, 21388798) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 192 83 83 40 80 182 0 = 1042796 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 192 83 83 40 80 102 1042796 = 8743290 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 192 83 83 40 80 22 8743290 = 21837184 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 192 83 83 40 22 0 21837184 = 22193914 := by decide +kernel
private theorem hTR_o6 : triRankFastB 192 261 83 83 40 = 22193914 := by
  apply triRankFastB_of_chunk
  rw [show 261 + 1 = 80 + 182 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 182 = 80 + 102 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 102 = 80 + 22 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  exact hTR_o6_3
private theorem hPK_o6_0 : pluckerChunk 261 83 83 40 344 6 42 cML_o6 rIL_o6 1804 40 387 0 0 = (1412901, 14130135) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 261 83 83 40 344 6 42 cML_o6 rIL_o6 1804 40 347 1412901 14130135 = (9883091, 132607375) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 261 83 83 40 344 6 42 cML_o6 rIL_o6 1804 40 307 9883091 132607375 = (23860810, 497865599) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 261 83 83 40 344 6 42 cML_o6 rIL_o6 1804 40 267 23860810 497865599 = (35474245, 1179225384) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 261 83 83 40 344 6 42 cML_o6 rIL_o6 1804 40 227 35474245 1179225384 = (44223805, 2036230784) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 261 83 83 40 344 6 42 cML_o6 rIL_o6 1804 40 187 44223805 2036230784 = (50086965, 2841293784) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 261 83 83 40 344 6 42 cML_o6 rIL_o6 1804 40 147 50086965 2841293784 = (53083294, 3367362936) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 261 83 83 40 344 6 42 cML_o6 rIL_o6 1804 40 107 53083294 3367362936 = (53782114, 3515030849) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 261 83 83 40 344 6 42 cML_o6 rIL_o6 1804 40 67 53782114 3515030849 = (53786294, 3516068029) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 261 83 83 40 344 6 42 cML_o6 rIL_o6 1804 40 27 53786294 3516068029 = (53786294, 3516068029) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 261 83 83 40 344 6 42 cML_o6 rIL_o6 1804 27 0 53786294 3516068029 = (53786294, 3516068029) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 261 83 83 40 344 6 = (53786294, 3516068029) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 83 + 344 = 40 + 387 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 387 = 40 + 347 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 347 = 40 + 307 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 307 = 40 + 267 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 267 = 40 + 227 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 227 = 40 + 187 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 187 = 40 + 147 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 147 = 40 + 107 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 107 = 40 + 67 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 67 = 40 + 27 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  exact hPK_o6_10
private theorem row_o6_ok : rowCheck win15.lo win15.hi 1 (win15.ones 6) = true := by
  change rowCheck 2831 2960 1 ⟨192, 261, 83, 83, 40, 6, 5502⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win15.o7: S=194, D=263, w=86, t=86, u=40, g=7, A=194945
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 902, 943, 984, 1025, 1066, 1107, 1147, 1186, 1224, 1261, 1297, 1332, 1366, 1399, 1431, 1462, 1492, 1521, 1549, 1576, 1602, 1627, 1651, 1674, 1696, 1717, 1737, 1756, 1774, 1791, 1807, 1822, 1836, 1849, 1861, 1872, 1882, 1891, 1899, 1906, 1912, 1917, 1921, 1924, 1926]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852, 1896]
private theorem hMF_o7 : cFastB 86 86 40 349 86 86 = 1927 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1927 = 43 := by decide +kernel
private theorem hML_o7 : buildCMid 86 86 40 349 (nmin (263 + 1) 86) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1927 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 263 86 86 40 = (425867, 64845477, 23668193) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 194 86 86 40 80 184 0 = 1176448 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 194 86 86 40 80 104 1176448 = 9442385 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 194 86 86 40 80 24 9442385 = 23518196 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 194 86 86 40 24 0 23518196 = 23977746 := by decide +kernel
private theorem hTR_o7 : triRankFastB 194 263 86 86 40 = 23977746 := by
  apply triRankFastB_of_chunk
  rw [show 263 + 1 = 80 + 184 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 184 = 80 + 104 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 104 = 80 + 24 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 263 86 86 40 349 7 43 cML_o7 rIL_o7 1927 40 395 0 0 = (1418851, 15608325) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 263 86 86 40 349 7 43 cML_o7 rIL_o7 1927 40 355 1418851 15608325 = (9928191, 143135355) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 263 86 86 40 349 7 43 cML_o7 rIL_o7 1927 40 315 9928191 143135355 = (24802371, 531239088) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 263 86 86 40 349 7 43 cML_o7 rIL_o7 1927 40 275 24802371 531239088 = (37321581, 1254337266) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 263 86 86 40 349 7 43 cML_o7 rIL_o7 1927 40 235 37321581 1254337266 = (46791641, 2171921546) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 263 86 86 40 349 7 43 cML_o7 rIL_o7 1927 40 195 46791641 2171921546 = (53178501, 3042395426) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 263 86 86 40 349 7 43 cML_o7 rIL_o7 1927 40 155 53178501 3042395426 = (56499837, 3622569102) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 263 86 86 40 349 7 43 cML_o7 rIL_o7 1927 40 115 56499837 3622569102 = (57326927, 3796953494) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 263 86 86 40 349 7 43 cML_o7 rIL_o7 1927 40 75 57326927 3796953494 = (57335762, 3799137608) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 263 86 86 40 349 7 43 cML_o7 rIL_o7 1927 40 35 57335762 3799137608 = (57335762, 3799137608) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 263 86 86 40 349 7 43 cML_o7 rIL_o7 1927 35 0 57335762 3799137608 = (57335762, 3799137608) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 263 86 86 40 349 7 = (57335762, 3799137608) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 86 + 349 = 40 + 395 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 395 = 40 + 355 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 355 = 40 + 315 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 315 = 40 + 275 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 275 = 40 + 235 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 235 = 40 + 195 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 195 = 40 + 155 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 155 = 40 + 115 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 115 = 40 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 75 = 40 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  exact hPK_o7_10
private theorem row_o7_ok : rowCheck win15.lo win15.hi 1 (win15.ones 7) = true := by
  change rowCheck 2831 2960 1 ⟨194, 263, 86, 86, 40, 7, 194945⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win15.o8: S=205, D=279, w=90, t=89, u=42, g=8, A=147738
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 989, 1032, 1075, 1118, 1161, 1204, 1246, 1287, 1327, 1366, 1404, 1441, 1477, 1512, 1546, 1579, 1611, 1642, 1672, 1701, 1729, 1756, 1782, 1807, 1831, 1854, 1876, 1897, 1917, 1936, 1954, 1971, 1987, 2002, 2016, 2029, 2041, 2052, 2062, 2071, 2079, 2086, 2092, 2097, 2101, 2104]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101]
private theorem hMF_o8 : cFastB 90 89 42 369 89 90 = 2106 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 2106 = 45 := by decide +kernel
private theorem hML_o8 : buildCMid 90 89 42 369 (nmin (279 + 1) 89) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 2106 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 279 90 89 42 = (494955, 79805496, 28804252) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 205 90 89 42 80 200 0 = 1148484 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 205 90 89 42 80 120 1148484 = 9550066 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 205 90 89 42 80 40 9550066 = 27339476 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 205 90 89 42 40 0 27339476 = 29357086 := by decide +kernel
private theorem hTR_o8 : triRankFastB 205 279 90 89 42 = 29357086 := by
  apply triRankFastB_of_chunk
  rw [show 279 + 1 = 80 + 200 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 200 = 80 + 120 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 120 = 80 + 40 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 279 90 89 42 369 8 45 cML_o8 rIL_o8 2106 40 419 0 0 = (1508101, 18095761) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 279 90 89 42 369 8 45 cML_o8 rIL_o8 2106 40 379 1508101 18095761 = (10604691, 163413381) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 279 90 89 42 369 8 45 cML_o8 rIL_o8 2106 40 339 10604691 163413381 = (27806740, 604774516) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 279 90 89 42 369 8 45 cML_o8 rIL_o8 2106 40 299 27806740 604774516 = (42845490, 1444216696) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 279 90 89 42 369 8 45 cML_o8 rIL_o8 2106 40 259 42845490 1444216696 = (54574490, 2554998516) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 279 90 89 42 369 8 45 cML_o8 rIL_o8 2106 40 219 54574490 2554998516 = (62933890, 3677388336) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 279 90 89 42 369 8 45 cML_o8 rIL_o8 2106 40 179 62933890 3677388336 = (67924100, 4541898425) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 279 90 89 42 369 8 45 cML_o8 rIL_o8 2106 40 139 67924100 4541898425 = (69792260, 4935411822) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 279 90 89 42 369 8 45 cML_o8 rIL_o8 2106 40 99 69792260 4935411822 = (69953288, 4974897473) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 279 90 89 42 369 8 45 cML_o8 rIL_o8 2106 40 59 69953288 4974897473 = (69953288, 4974897473) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 279 90 89 42 369 8 45 cML_o8 rIL_o8 2106 40 19 69953288 4974897473 = (69953288, 4974897473) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 279 90 89 42 369 8 45 cML_o8 rIL_o8 2106 19 0 69953288 4974897473 = (69953288, 4974897473) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 279 90 89 42 369 8 = (69953288, 4974897473) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 90 + 369 = 40 + 419 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 419 = 40 + 379 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 379 = 40 + 339 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 339 = 40 + 299 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 299 = 40 + 259 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 259 = 40 + 219 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 219 = 40 + 179 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 179 = 40 + 139 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 139 = 40 + 99 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 99 = 40 + 59 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 59 = 40 + 19 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  exact hPK_o8_11
private theorem row_o8_ok : rowCheck win15.lo win15.hi 1 (win15.ones 8) = true := by
  change rowCheck 2831 2960 1 ⟨205, 279, 90, 89, 42, 8, 147738⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win15.o9: S=163, D=221, w=72, t=70, u=33, g=1, A=797
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 663, 697, 731, 765, 799, 832, 864, 895, 925, 954, 982, 1009, 1035, 1060, 1084, 1107, 1129, 1150, 1170, 1189, 1207, 1224, 1240, 1255, 1269, 1282, 1294, 1305, 1315, 1324, 1332, 1339, 1345, 1350, 1354]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222, 1257, 1293, 1329]
private theorem hMF_o9 : cFastB 72 70 33 293 70 72 = 1357 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1357 = 36 := by decide +kernel
private theorem hML_o9 : buildCMid 72 70 33 293 (nmin (221 + 1) 70) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1357 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 221 72 70 33 = (252508, 32283233, 11718517) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 163 72 70 33 80 142 0 = 979789 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 163 72 70 33 80 62 979789 = 7741031 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 163 72 70 33 62 0 7741031 = 11967536 := by decide +kernel
private theorem hTR_o9 : triRankFastB 163 221 72 70 33 = 11967536 := by
  apply triRankFastB_of_chunk
  rw [show 221 + 1 = 80 + 142 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 142 = 80 + 62 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 221 72 70 33 293 1 36 cML_o9 rIL_o9 1357 40 325 0 0 = (1204651, 6030015) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 221 72 70 33 293 1 36 cML_o9 rIL_o9 1357 40 285 1204651 6030015 = (8107834, 70020513) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 221 72 70 33 293 1 36 cML_o9 rIL_o9 1357 40 245 8107834 70020513 = (16846864, 286522361) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 221 72 70 33 293 1 36 cML_o9 rIL_o9 1357 40 205 16846864 286522361 = (23696883, 687769871) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 221 72 70 33 293 1 36 cML_o9 rIL_o9 1357 40 165 23696883 687769871 = (28380223, 1145994451) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 221 72 70 33 293 1 36 cML_o9 rIL_o9 1357 40 125 28380223 1145994451 = (30897518, 1488848373) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 221 72 70 33 293 1 36 cML_o9 rIL_o9 1357 40 85 30897518 1488848373 = (31555668, 1601794909) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 221 72 70 33 293 1 36 cML_o9 rIL_o9 1357 40 45 31555668 1601794909 = (31563018, 1603309871) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 221 72 70 33 293 1 36 cML_o9 rIL_o9 1357 40 5 31563018 1603309871 = (31563018, 1603309871) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 221 72 70 33 293 1 36 cML_o9 rIL_o9 1357 5 0 31563018 1603309871 = (31563018, 1603309871) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 221 72 70 33 293 1 = (31563018, 1603309871) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 72 + 293 = 40 + 325 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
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
  change rowCheck 2831 2960 1 ⟨163, 221, 72, 70, 33, 1, 797⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win15.h0: S=39, D=53, w=16, t=16, u=7, g=1, A=75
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
  change rowCheck 2831 2960 2 ⟨39, 53, 16, 16, 7, 1, 75⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win15.h1: S=109, D=148, w=48, t=48, u=22, g=12, A=142
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 390, 411, 431, 450, 468, 485, 501, 516, 530, 543, 555, 566, 576, 585, 593, 600, 606, 611, 615, 618, 620]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442, 468, 495, 522, 550, 578, 607]
private theorem hMF_h1 : cFastB 48 48 22 196 48 48 = 621 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 621 = 24 := by decide +kernel
private theorem hML_h1 : buildCMid 48 48 22 196 (nmin (148 + 1) 48) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 12 621 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 148 48 48 22 = (77625, 6643251, 2398877) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 109 48 48 22 80 69 0 = 670324 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 109 48 48 22 69 0 670324 = 2463463 := by decide +kernel
private theorem hTR_h1 : triRankFastB 109 148 48 48 22 = 2463463 := by
  apply triRankFastB_of_chunk
  rw [show 148 + 1 = 80 + 69 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  exact hTR_h1_1
private theorem hPK_h1_0 : pluckerChunk 148 48 48 22 196 12 24 cML_h1 rIL_h1 621 40 204 0 0 = (704851, 11297900) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 148 48 48 22 196 12 24 cML_h1 rIL_h1 621 40 164 704851 11297900 = (2998287, 77905599) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 148 48 48 22 196 12 24 cML_h1 rIL_h1 621 40 124 2998287 77905599 = (4410227, 171289479) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 148 48 48 22 196 12 24 cML_h1 rIL_h1 621 40 84 4410227 171289479 = (4848588, 216101182) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 148 48 48 22 196 12 24 cML_h1 rIL_h1 621 40 44 4848588 216101182 = (4852568, 216640712) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 148 48 48 22 196 12 24 cML_h1 rIL_h1 621 40 4 4852568 216640712 = (4852568, 216640712) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 148 48 48 22 196 12 24 cML_h1 rIL_h1 621 4 0 4852568 216640712 = (4852568, 216640712) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 148 48 48 22 196 12 = (4852568, 216640712) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 48 + 196 = 40 + 204 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 204 = 40 + 164 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 164 = 40 + 124 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 124 = 40 + 84 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 84 = 40 + 44 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 44 = 40 + 4 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  exact hPK_h1_6
private theorem row_h1_ok : rowCheck win15.lo win15.hi 2 (win15.h1) = true := by
  change rowCheck 2831 2960 2 ⟨109, 148, 48, 48, 22, 12, 142⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win15_ok : windowCheck win15 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
