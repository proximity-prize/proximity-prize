import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win15.o0: S=106, D=144, w=46, t=46, u=21, g=0, A=63890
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
private theorem row_o0_ok : rowCheck win15.lo win15.hi 1 (win15.ones 0) = true := by
  change rowCheck 2961 3010 1 ⟨106, 144, 46, 46, 21, 0, 63890⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win15.o1: S=120, D=163, w=52, t=52, u=23, g=1, A=28404
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 467, 489, 510, 530, 549, 567, 584, 600, 615, 629, 642, 654, 665, 675, 684, 692, 699, 705, 710, 714, 717, 719]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699]
private theorem hMF_o1 : cFastB 52 52 23 215 52 52 = 720 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 720 = 26 := by decide +kernel
private theorem hML_o1 : buildCMid 52 52 23 215 (nmin (163 + 1) 52) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 720 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 163 52 52 23 = (99360, 9345300, 3320160) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 120 52 52 23 80 84 0 = 696366 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 120 52 52 23 80 4 696366 = 3474786 := by decide +kernel
private theorem hTR_o1_2 : triRankChunk 120 52 52 23 4 0 3474786 = 3477141 := by decide +kernel
private theorem hTR_o1 : triRankFastB 120 163 52 52 23 = 3477141 := by
  apply triRankFastB_of_chunk
  rw [show 163 + 1 = 80 + 84 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  rw [show 84 = 80 + 4 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_1]
  exact hTR_o1_2
private theorem hPK_o1_0 : pluckerChunk 163 52 52 23 215 1 26 cML_o1 rIL_o1 720 40 227 0 0 = (859551, 4313853) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 163 52 52 23 215 1 26 cML_o1 rIL_o1 720 40 187 859551 4313853 = (4254563, 47300293) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 163 52 52 23 215 1 26 cML_o1 rIL_o1 720 40 147 4254563 47300293 = (6985455, 161102373) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 163 52 52 23 215 1 26 cML_o1 rIL_o1 720 40 107 6985455 161102373 = (8569455, 288246973) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 163 52 52 23 215 1 26 cML_o1 rIL_o1 720 40 67 8569455 288246973 = (9057961, 344852081) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 163 52 52 23 215 1 26 cML_o1 rIL_o1 720 40 27 9057961 344852081 = (9066740, 346147799) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 163 52 52 23 215 1 26 cML_o1 rIL_o1 720 27 0 9066740 346147799 = (9066740, 346147799) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 163 52 52 23 215 1 = (9066740, 346147799) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 52 + 215 = 40 + 227 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 227 = 40 + 187 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 187 = 40 + 147 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 147 = 40 + 107 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 107 = 40 + 67 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 67 = 40 + 27 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win15.lo win15.hi 1 (win15.ones 1) = true := by
  change rowCheck 2961 3010 1 ⟨120, 163, 52, 52, 23, 1, 28404⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win15.o2: S=132, D=179, w=58, t=58, u=28, g=2, A=14407
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 521, 548, 574, 599, 623, 646, 668, 689, 709, 728, 746, 763, 779, 794, 808, 821, 833, 844, 854, 863, 871, 878, 884, 889, 893, 896, 898]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891]
private theorem hMF_o2 : cFastB 58 58 28 237 58 58 = 899 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 899 = 29 := by decide +kernel
private theorem hML_o2 : buildCMid 58 58 28 237 (nmin (179 + 1) 58) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 899 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 179 58 58 28 = (135749, 14050471, 5089297) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 132 58 58 28 80 100 0 = 803162 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 132 58 58 28 80 20 803162 = 5037499 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 132 58 58 28 20 0 5037499 = 5218834 := by decide +kernel
private theorem hTR_o2 : triRankFastB 132 179 58 58 28 = 5218834 := by
  apply triRankFastB_of_chunk
  rw [show 179 + 1 = 80 + 100 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 100 = 80 + 20 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 179 58 58 28 237 2 29 cML_o2 rIL_o2 899 40 255 0 0 = (948801, 5706489) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 179 58 58 28 237 2 29 cML_o2 rIL_o2 899 40 215 948801 5706489 = (5351234, 59650973) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 179 58 58 28 237 2 29 cML_o2 rIL_o2 899 40 175 5351234 59650973 = (9377426, 212081849) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 179 58 58 28 237 2 29 cML_o2 rIL_o2 899 40 135 9377426 212081849 = (11986206, 411226889) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 179 58 58 28 237 2 29 cML_o2 rIL_o2 899 40 95 11986206 411226889 = (13166761, 545732451) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 179 58 58 28 237 2 29 cML_o2 rIL_o2 899 40 55 13166761 545732451 = (13312905, 567107237) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 179 58 58 28 237 2 29 cML_o2 rIL_o2 899 40 15 13312905 567107237 = (13312905, 567107237) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 179 58 58 28 237 2 29 cML_o2 rIL_o2 899 15 0 13312905 567107237 = (13312905, 567107237) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 179 58 58 28 237 2 = (13312905, 567107237) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 58 + 237 = 40 + 255 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 255 = 40 + 215 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 215 = 40 + 175 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 175 = 40 + 135 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 135 = 40 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 95 = 40 + 55 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 55 = 40 + 15 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  exact hPK_o2_7
private theorem row_o2_ok : rowCheck win15.lo win15.hi 1 (win15.ones 2) = true := by
  change rowCheck 2961 3010 1 ⟨132, 179, 58, 58, 28, 2, 14407⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win15.o3: S=150, D=204, w=66, t=66, u=30, g=3, A=3337
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 682, 712, 741, 769, 796, 822, 847, 871, 894, 916, 937, 957, 976, 994, 1011, 1027, 1042, 1056, 1069, 1081, 1092, 1102, 1111, 1119, 1126, 1132, 1137, 1141, 1144, 1146]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138]
private theorem hMF_o3 : cFastB 66 66 30 270 66 66 = 1147 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 1147 = 33 := by decide +kernel
private theorem hML_o3 : buildCMid 66 66 30 270 (nmin (204 + 1) 66) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 1147 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 204 66 66 30 = (197284, 23266895, 8393994) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 150 66 66 30 80 125 0 = 879031 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 150 66 66 30 80 45 879031 = 6757186 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 150 66 66 30 45 0 6757186 = 8580231 := by decide +kernel
private theorem hTR_o3 : triRankFastB 150 204 66 66 30 = 8580231 := by
  apply triRankFastB_of_chunk
  rw [show 204 + 1 = 80 + 125 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 125 = 80 + 45 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 204 66 66 30 270 3 33 cML_o3 rIL_o3 1147 40 296 0 0 = (1091601, 7651026) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 204 66 66 30 270 3 33 cML_o3 rIL_o3 1147 40 256 1091601 7651026 = (6924237, 77551715) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 204 66 66 30 270 3 33 cML_o3 rIL_o3 1147 40 216 6924237 77551715 = (13269682, 286825069) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 204 66 66 30 270 3 33 cML_o3 rIL_o3 1147 40 176 13269682 286825069 = (17864087, 609860166) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 204 66 66 30 270 3 33 cML_o3 rIL_o3 1147 40 136 17864087 609860166 = (20623307, 911385146) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 204 66 66 30 270 3 33 cML_o3 rIL_o3 1147 40 96 20623307 911385146 = (21625872, 1057703240) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 204 66 66 30 270 3 33 cML_o3 rIL_o3 1147 40 56 21625872 1057703240 = (21683523, 1067985413) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 204 66 66 30 270 3 33 cML_o3 rIL_o3 1147 40 16 21683523 1067985413 = (21683523, 1067985413) := by decide +kernel
private theorem hPK_o3_8 : pluckerChunk 204 66 66 30 270 3 33 cML_o3 rIL_o3 1147 16 0 21683523 1067985413 = (21683523, 1067985413) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 204 66 66 30 270 3 = (21683523, 1067985413) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 66 + 270 = 40 + 296 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 296 = 40 + 256 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 256 = 40 + 216 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 216 = 40 + 176 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 176 = 40 + 136 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 136 = 40 + 96 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 96 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_7]
  exact hPK_o3_8
private theorem row_o3_ok : rowCheck win15.lo win15.hi 1 (win15.ones 3) = true := by
  change rowCheck 2961 3010 1 ⟨150, 204, 66, 66, 30, 3, 3337⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win15.o4: S=155, D=211, w=68, t=68, u=30, g=4, A=51308
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 682, 713, 744, 774, 803, 831, 858, 884, 909, 933, 956, 978, 999, 1019, 1038, 1056, 1073, 1089, 1104, 1118, 1131, 1143, 1154, 1164, 1173, 1181, 1188, 1194, 1199, 1203, 1206, 1208]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195]
private theorem hMF_o4 : cFastB 68 68 30 279 68 68 = 1209 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1209 = 34 := by decide +kernel
private theorem hML_o4 : buildCMid 68 68 30 279 (nmin (211 + 1) 68) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1209 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 211 68 68 30 = (215202, 26237315, 9412158) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 155 68 68 30 80 132 0 = 885367 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 155 68 68 30 80 52 885367 = 7010251 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 155 68 68 30 52 0 7010251 = 9664394 := by decide +kernel
private theorem hTR_o4 : triRankFastB 155 211 68 68 30 = 9664394 := by
  apply triRankFastB_of_chunk
  rw [show 211 + 1 = 80 + 132 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 132 = 80 + 52 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 211 68 68 30 279 4 34 cML_o4 rIL_o4 1209 40 307 0 0 = (1127301, 9027261) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 211 68 68 30 279 4 34 cML_o4 rIL_o4 1209 40 267 1127301 9027261 = (7294413, 88096017) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 211 68 68 30 279 4 34 cML_o4 rIL_o4 1209 40 227 7294413 88096017 = (14255616, 320734515) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 211 68 68 30 279 4 34 cML_o4 rIL_o4 1209 40 187 14255616 320734515 = (19377841, 682640157) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 211 68 68 30 279 4 34 cML_o4 rIL_o4 1209 40 147 19377841 682640157 = (22565701, 1032624137) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 211 68 68 30 279 4 34 cML_o4 rIL_o4 1209 40 107 22565701 1032624137 = (23865876, 1223797809) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 211 68 68 30 279 4 34 cML_o4 rIL_o4 1209 40 67 23865876 1223797809 = (23986710, 1245527546) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 211 68 68 30 279 4 34 cML_o4 rIL_o4 1209 40 27 23986710 1245527546 = (23986710, 1245527546) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 211 68 68 30 279 4 34 cML_o4 rIL_o4 1209 27 0 23986710 1245527546 = (23986710, 1245527546) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 211 68 68 30 279 4 = (23986710, 1245527546) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 68 + 279 = 40 + 307 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 307 = 40 + 267 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 267 = 40 + 227 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 227 = 40 + 187 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 187 = 40 + 147 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 147 = 40 + 107 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 107 = 40 + 67 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 67 = 40 + 27 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  exact hPK_o4_8
private theorem row_o4_ok : rowCheck win15.lo win15.hi 1 (win15.ones 4) = true := by
  change rowCheck 2961 3010 1 ⟨155, 211, 68, 68, 30, 4, 51308⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win15.o5: S=166, D=226, w=72, t=72, u=34, g=5, A=33873
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 735, 770, 804, 837, 869, 900, 930, 959, 987, 1014, 1040, 1065, 1089, 1112, 1134, 1155, 1175, 1194, 1212, 1229, 1245, 1260, 1274, 1287, 1299, 1310, 1320, 1329, 1337, 1344, 1350, 1355, 1359, 1362, 1364]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361]
private theorem hMF_o5 : cFastB 72 72 34 298 72 72 = 1365 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1365 = 36 := by decide +kernel
private theorem hML_o5 : buildCMid 72 72 34 298 (nmin (226 + 1) 72) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1365 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 226 72 72 34 = (260715, 33997600, 12142025) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 166 72 72 34 80 147 0 = 915951 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 166 72 72 34 80 67 915951 = 7530645 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 166 72 72 34 67 0 7530645 = 12556365 := by decide +kernel
private theorem hTR_o5 : triRankFastB 166 226 72 72 34 = 12556365 := by
  apply triRankFastB_of_chunk
  rw [show 226 + 1 = 80 + 147 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 147 = 80 + 67 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 226 72 72 34 298 5 36 cML_o5 rIL_o5 1365 40 330 0 0 = (1210601, 10902008) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 226 72 72 34 298 5 36 cML_o5 rIL_o5 1365 40 290 1210601 10902008 = (8160486, 103735949) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 226 72 72 34 298 5 36 cML_o5 rIL_o5 1365 40 250 8160486 103735949 = (16824034, 379664320) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 226 72 72 34 298 5 36 cML_o5 rIL_o5 1365 40 210 16824034 379664320 = (23453110, 832697840) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 226 72 72 34 298 5 36 cML_o5 rIL_o5 1365 40 170 23453110 832697840 = (27898690, 1311539400) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 226 72 72 34 298 5 36 cML_o5 rIL_o5 1365 40 130 27898690 1311539400 = (30167050, 1642664420) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 226 72 72 34 298 5 36 cML_o5 rIL_o5 1365 40 90 30167050 1642664420 = (30654130, 1730777792) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 226 72 72 34 298 5 36 cML_o5 rIL_o5 1365 40 50 30654130 1730777792 = (30654926, 1730951308) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 226 72 72 34 298 5 36 cML_o5 rIL_o5 1365 40 10 30654926 1730951308 = (30654926, 1730951308) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 226 72 72 34 298 5 36 cML_o5 rIL_o5 1365 10 0 30654926 1730951308 = (30654926, 1730951308) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 226 72 72 34 298 5 = (30654926, 1730951308) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 72 + 298 = 40 + 330 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 330 = 40 + 290 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 290 = 40 + 250 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 250 = 40 + 210 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 210 = 40 + 170 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 170 = 40 + 130 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 130 = 40 + 90 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 90 = 40 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 50 = 40 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  exact hPK_o5_9
private theorem row_o5_ok : rowCheck win15.lo win15.hi 1 (win15.ones 5) = true := by
  change rowCheck 2961 3010 1 ⟨166, 226, 72, 72, 34, 5, 33873⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win15.o6: S=191, D=260, w=82, t=82, u=39, g=6, A=3136
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 860, 900, 940, 980, 1019, 1057, 1094, 1130, 1165, 1199, 1232, 1264, 1295, 1325, 1354, 1382, 1409, 1435, 1460, 1484, 1507, 1529, 1550, 1570, 1589, 1607, 1624, 1640, 1655, 1669, 1682, 1694, 1705, 1715, 1724, 1732, 1739, 1745, 1750, 1754, 1757, 1759]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659, 1701, 1743]
private theorem hMF_o6 : cFastB 82 82 39 342 82 82 = 1760 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1760 = 41 := by decide +kernel
private theorem hML_o6 : buildCMid 82 82 39 342 (nmin (260 + 1) 82) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1760 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 260 82 82 39 = (387200, 58014440, 20562080) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 191 82 82 39 80 181 0 = 998337 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 191 82 82 39 80 101 998337 = 8499085 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 191 82 82 39 80 21 8499085 = 21171349 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 191 82 82 39 21 0 21171349 = 21483045 := by decide +kernel
private theorem hTR_o6 : triRankFastB 191 260 82 82 39 = 21483045 := by
  apply triRankFastB_of_chunk
  rw [show 260 + 1 = 80 + 181 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 181 = 80 + 101 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 101 = 80 + 21 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  exact hTR_o6_3
private theorem hPK_o6_0 : pluckerChunk 260 82 82 39 342 6 41 cML_o6 rIL_o6 1760 40 384 0 0 = (1406951, 14070796) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 260 82 82 39 342 6 41 cML_o6 rIL_o6 1760 40 344 1406951 14070796 = (9837991, 132007586) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 260 82 82 39 342 6 41 cML_o6 rIL_o6 1760 40 304 9837991 132007586 = (23418434, 494597078) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 260 82 82 39 342 6 41 cML_o6 rIL_o6 1760 40 264 23418434 494597078 = (34635760, 1164903390) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 260 82 82 39 342 6 41 cML_o6 rIL_o6 1760 40 224 34635760 1164903390 = (43054600, 1999282510) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 260 82 82 39 342 6 41 cML_o6 rIL_o6 1760 40 184 43054600 1999282510 = (48657440, 2775008830) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 260 82 82 39 342 6 41 cML_o6 rIL_o6 1760 40 144 48657440 2775008830 = (51466856, 3271275046) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 260 82 82 39 342 6 41 cML_o6 rIL_o6 1760 40 104 51466856 3271275046 = (52079186, 3401173998) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 260 82 82 39 342 6 41 cML_o6 rIL_o6 1760 40 64 52079186 3401173998 = (52081002, 3401627605) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 260 82 82 39 342 6 41 cML_o6 rIL_o6 1760 40 24 52081002 3401627605 = (52081002, 3401627605) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 260 82 82 39 342 6 41 cML_o6 rIL_o6 1760 24 0 52081002 3401627605 = (52081002, 3401627605) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 260 82 82 39 342 6 = (52081002, 3401627605) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 82 + 342 = 40 + 384 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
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
private theorem row_o6_ok : rowCheck win15.lo win15.hi 1 (win15.ones 6) = true := by
  change rowCheck 2961 3010 1 ⟨191, 260, 82, 82, 39, 6, 3136⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win15.o7: S=204, D=277, w=90, t=90, u=41, g=7, A=2720
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 945, 987, 1029, 1071, 1113, 1155, 1197, 1239, 1280, 1320, 1359, 1397, 1434, 1470, 1505, 1539, 1572, 1604, 1635, 1665, 1694, 1722, 1749, 1775, 1800, 1824, 1847, 1869, 1890, 1910, 1929, 1947, 1964, 1980, 1995, 2009, 2022, 2034, 2045, 2055, 2064, 2072, 2079, 2085, 2090, 2094, 2097, 2099]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852, 1896, 1941, 1986, 2032, 2078]
private theorem hMF_o7 : cFastB 90 90 41 367 90 90 = 2100 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 2100 = 45 := by decide +kernel
private theorem hML_o7 : buildCMid 90 90 41 367 (nmin (277 + 1) 90) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 2100 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 277 90 90 41 = (489300, 78404375, 28427847) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 204 90 90 41 80 198 0 = 1189685 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 204 90 90 41 80 118 1189685 = 9704083 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 204 90 90 41 80 38 9704083 = 27191568 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 204 90 90 41 38 0 27191568 = 28932918 := by decide +kernel
private theorem hTR_o7 : triRankFastB 204 277 90 90 41 = 28932918 := by
  apply triRankFastB_of_chunk
  rw [show 277 + 1 = 80 + 198 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 198 = 80 + 118 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 118 = 80 + 38 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 277 90 90 41 367 7 45 cML_o7 rIL_o7 2100 40 417 0 0 = (1502151, 16522371) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 277 90 90 41 367 7 45 cML_o7 rIL_o7 2100 40 377 1502151 16522371 = (10559591, 152163801) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 277 90 90 41 367 7 45 cML_o7 rIL_o7 2100 40 337 10559591 152163801 = (27653933, 570367140) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 277 90 90 41 367 7 45 cML_o7 rIL_o7 2100 40 297 27653933 570367140 = (42641745, 1378165903) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 277 90 90 41 367 7 45 cML_o7 rIL_o7 2100 40 257 42641745 1378165903 = (54343785, 2461421903) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 277 90 90 41 367 7 45 cML_o7 rIL_o7 2100 40 217 54343785 2461421903 = (62685825, 3563561103) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 277 90 90 41 367 7 45 cML_o7 rIL_o7 2100 40 177 62685825 3563561103 = (67668489, 4415904433) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 277 90 90 41 367 7 45 cML_o7 rIL_o7 2100 40 137 67668489 4415904433 = (69544779, 4806973679) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 277 90 90 41 367 7 45 cML_o7 rIL_o7 2100 40 97 69544779 4806973679 = (69710784, 4847304888) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 277 90 90 41 367 7 45 cML_o7 rIL_o7 2100 40 57 69710784 4847304888 = (69710784, 4847304888) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 277 90 90 41 367 7 45 cML_o7 rIL_o7 2100 40 17 69710784 4847304888 = (69710784, 4847304888) := by decide +kernel
private theorem hPK_o7_11 : pluckerChunk 277 90 90 41 367 7 45 cML_o7 rIL_o7 2100 17 0 69710784 4847304888 = (69710784, 4847304888) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 277 90 90 41 367 7 = (69710784, 4847304888) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 90 + 367 = 40 + 417 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 417 = 40 + 377 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 377 = 40 + 337 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 337 = 40 + 297 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 297 = 40 + 257 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 257 = 40 + 217 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 217 = 40 + 177 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 177 = 40 + 137 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 137 = 40 + 97 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 97 = 40 + 57 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  rw [show 57 = 40 + 17 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_10]
  exact hPK_o7_11
private theorem row_o7_ok : rowCheck win15.lo win15.hi 1 (win15.ones 7) = true := by
  change rowCheck 2961 3010 1 ⟨204, 277, 90, 90, 41, 7, 2720⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win15.o8: S=213, D=290, w=98, t=98, u=42, g=8, A=5200
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 989, 1032, 1075, 1118, 1161, 1204, 1247, 1290, 1333, 1376, 1419, 1462, 1505, 1548, 1590, 1631, 1671, 1710, 1748, 1785, 1821, 1856, 1890, 1923, 1955, 1986, 2016, 2045, 2073, 2100, 2126, 2151, 2175, 2198, 2220, 2241, 2261, 2280, 2298, 2315, 2331, 2346, 2360, 2373, 2385, 2396, 2406, 2415, 2423, 2430, 2436, 2441, 2445, 2448, 2450]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101, 2148, 2196, 2244, 2293, 2342, 2392, 2442]
private theorem hMF_o8 : cFastB 98 98 42 388 98 98 = 2451 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 2451 = 49 := by decide +kernel
private theorem hML_o8 : buildCMid 98 98 42 388 (nmin (290 + 1) 98) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 2451 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 290 98 98 42 = (593142, 100017140, 37274034) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 213 98 98 42 80 211 0 = 1394871 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 213 98 98 42 80 131 1394871 = 10887842 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 213 98 98 42 80 51 10887842 = 32139330 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 213 98 98 42 51 0 32139330 = 36230823 := by decide +kernel
private theorem hTR_o8 : triRankFastB 213 290 98 98 42 = 36230823 := by
  apply triRankFastB_of_chunk
  rw [show 290 + 1 = 80 + 211 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 211 = 80 + 131 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 131 = 80 + 51 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 290 98 98 42 388 8 49 cML_o8 rIL_o8 2451 40 446 0 0 = (1573551, 18879390) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 290 98 98 42 388 8 49 cML_o8 rIL_o8 2451 40 406 1573551 18879390 = (11100791, 171003260) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 290 98 98 42 388 8 49 cML_o8 rIL_o8 2451 40 366 11100791 171003260 = (31119328, 638727079) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 290 98 98 42 388 8 49 cML_o8 rIL_o8 2451 40 326 31119328 638727079 = (50008838, 1562706722) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 290 98 98 42 388 8 49 cML_o8 rIL_o8 2451 40 286 50008838 1562706722 = (65184147, 2871389018) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 290 98 98 42 388 8 49 cML_o8 rIL_o8 2451 40 246 65184147 2871389018 = (76439287, 4288133158) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 290 98 98 42 388 8 49 cML_o8 rIL_o8 2451 40 206 76439287 4288133158 = (83772827, 5499397298) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 290 98 98 42 388 8 49 cML_o8 rIL_o8 2451 40 166 83772827 5499397298 = (87283623, 6213452454) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 290 98 98 42 388 8 49 cML_o8 rIL_o8 2451 40 126 87283623 6213452454 = (88016913, 6389321869) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 290 98 98 42 388 8 49 cML_o8 rIL_o8 2451 40 86 88016913 6389321869 = (88018841, 6389860731) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 290 98 98 42 388 8 49 cML_o8 rIL_o8 2451 40 46 88018841 6389860731 = (88018841, 6389860731) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 290 98 98 42 388 8 49 cML_o8 rIL_o8 2451 40 6 88018841 6389860731 = (88018841, 6389860731) := by decide +kernel
private theorem hPK_o8_12 : pluckerChunk 290 98 98 42 388 8 49 cML_o8 rIL_o8 2451 6 0 88018841 6389860731 = (88018841, 6389860731) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 290 98 98 42 388 8 = (88018841, 6389860731) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 98 + 388 = 40 + 446 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 446 = 40 + 406 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 406 = 40 + 366 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 366 = 40 + 326 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 326 = 40 + 286 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 286 = 40 + 246 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 246 = 40 + 206 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 206 = 40 + 166 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 166 = 40 + 126 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 126 = 40 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 86 = 40 + 46 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  rw [show 46 = 40 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_11]
  exact hPK_o8_12
private theorem row_o8_ok : rowCheck win15.lo win15.hi 1 (win15.ones 8) = true := by
  change rowCheck 2961 3010 1 ⟨213, 290, 98, 98, 42, 8, 5200⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win15.o9: S=165, D=223, w=71, t=71, u=29, g=1, A=791
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 675, 705, 735, 765, 795, 825, 855, 884, 912, 939, 965, 990, 1014, 1037, 1059, 1080, 1100, 1119, 1137, 1154, 1170, 1185, 1199, 1212, 1224, 1235, 1245, 1254, 1262, 1269, 1275, 1280, 1284, 1287, 1289]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222, 1257]
private theorem hMF_o9 : cFastB 71 71 29 294 71 71 = 1290 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1290 = 35 := by decide +kernel
private theorem hML_o9 : buildCMid 71 71 29 294 (nmin (223 + 1) 71) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1290 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 223 71 71 29 = (243165, 31281425, 11015640) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 165 71 71 29 80 144 0 = 918599 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 165 71 71 29 80 64 918599 = 7352302 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 165 71 71 29 64 0 7352302 = 11763860 := by decide +kernel
private theorem hTR_o9 : triRankFastB 165 223 71 71 29 = 11763860 := by
  apply triRankFastB_of_chunk
  rw [show 223 + 1 = 80 + 144 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 144 = 80 + 64 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 223 71 71 29 294 1 35 cML_o9 rIL_o9 1290 40 325 0 0 = (1216551, 6089193) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 223 71 71 29 294 1 35 cML_o9 rIL_o9 1290 40 285 1216551 6089193 = (8063271, 70725139) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 223 71 71 29 294 1 35 cML_o9 rIL_o9 1290 40 245 8063271 70725139 = (16436079, 287865383) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 223 71 71 29 294 1 35 cML_o9 rIL_o9 1290 40 205 16436079 287865383 = (22988865, 682807797) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 223 71 71 29 294 1 35 cML_o9 rIL_o9 1290 40 165 22988865 682807797 = (27480945, 1130229737) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 223 71 71 29 294 1 35 cML_o9 rIL_o9 1290 40 125 27480945 1130229737 = (29912526, 1465957276) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 223 71 71 29 294 1 35 cML_o9 rIL_o9 1290 40 85 29912526 1465957276 = (30556116, 1577728009) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 223 71 71 29 294 1 35 cML_o9 rIL_o9 1290 40 45 30556116 1577728009 = (30563576, 1579280225) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 223 71 71 29 294 1 35 cML_o9 rIL_o9 1290 40 5 30563576 1579280225 = (30563576, 1579280225) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 223 71 71 29 294 1 35 cML_o9 rIL_o9 1290 5 0 30563576 1579280225 = (30563576, 1579280225) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 223 71 71 29 294 1 = (30563576, 1579280225) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 71 + 294 = 40 + 325 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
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
  change rowCheck 2961 3010 1 ⟨165, 223, 71, 71, 29, 1, 791⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win15.h0: S=39, D=53, w=16, t=16, u=7, g=1, A=68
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
  change rowCheck 2961 3010 2 ⟨39, 53, 16, 16, 7, 1, 68⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win15.h1: S=102, D=138, w=45, t=45, u=21, g=12, A=142
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 340, 360, 379, 397, 414, 430, 445, 459, 472, 484, 495, 505, 514, 522, 529, 535, 540, 544, 547, 549]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442, 468, 495, 522]
private theorem hMF_h1 : cFastB 45 45 21 183 45 45 = 550 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 550 = 23 := by decide +kernel
private theorem hML_h1 : buildCMid 45 45 21 183 (nmin (138 + 1) 45) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 12 550 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 138 45 45 21 = (64075, 5116650, 1857416) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 102 45 45 21 80 59 0 = 646409 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 102 45 45 21 59 0 646409 = 1911410 := by decide +kernel
private theorem hTR_h1 : triRankFastB 102 138 45 45 21 = 1911410 := by
  apply triRankFastB_of_chunk
  rw [show 138 + 1 = 80 + 59 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  exact hTR_h1_1
private theorem hPK_h1_0 : pluckerChunk 138 45 45 21 183 12 23 cML_h1 rIL_h1 550 40 188 0 0 = (645351, 10347510) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 138 45 45 21 183 12 23 cML_h1 rIL_h1 550 40 148 645351 10347510 = (2480389, 66950564) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 138 45 45 21 183 12 23 cML_h1 rIL_h1 550 40 108 2480389 66950564 = (3478349, 135396504) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 138 45 45 21 183 12 23 cML_h1 rIL_h1 550 40 68 3478349 135396504 = (3670862, 155066658) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 138 45 45 21 183 12 23 cML_h1 rIL_h1 550 40 28 3670862 155066658 = (3670862, 155066658) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 138 45 45 21 183 12 23 cML_h1 rIL_h1 550 28 0 3670862 155066658 = (3670862, 155066658) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 138 45 45 21 183 12 = (3670862, 155066658) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 45 + 183 = 40 + 188 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 188 = 40 + 148 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 148 = 40 + 108 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 108 = 40 + 68 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 68 = 40 + 28 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  exact hPK_h1_5
private theorem row_h1_ok : rowCheck win15.lo win15.hi 2 (win15.h1) = true := by
  change rowCheck 2961 3010 2 ⟨102, 138, 45, 45, 21, 12, 142⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win15_ok : windowCheck win15 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
