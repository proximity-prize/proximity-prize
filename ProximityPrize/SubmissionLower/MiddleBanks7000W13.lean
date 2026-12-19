import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win13.o0: S=108, D=147, w=47, t=47, u=21, g=0, A=34947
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
  change rowCheck 3026 3090 1 ⟨108, 147, 47, 47, 21, 0, 34947⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win13.o1: S=121, D=165, w=53, t=53, u=24, g=1, A=90896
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
private theorem row_o1_ok : rowCheck win13.lo win13.hi 1 (win13.ones 1) = true := by
  change rowCheck 3026 3090 1 ⟨121, 165, 53, 53, 24, 1, 90896⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win13.o2: S=134, D=182, w=58, t=58, u=28, g=2, A=119379
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 521, 548, 574, 599, 623, 646, 668, 689, 709, 728, 746, 763, 779, 794, 808, 821, 833, 844, 854, 863, 871, 878, 884, 889, 893, 896, 898]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891]
private theorem hMF_o2 : cFastB 58 58 28 240 58 58 = 899 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 899 = 29 := by decide +kernel
private theorem hML_o2 : buildCMid 58 58 28 240 (nmin (182 + 1) 58) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 899 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 182 58 58 28 = (138446, 14538628, 5193088) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 134 58 58 28 80 103 0 = 773273 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 134 58 58 28 80 23 773273 = 5136569 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 134 58 58 28 23 0 5136569 = 5406819 := by decide +kernel
private theorem hTR_o2 : triRankFastB 134 182 58 58 28 = 5406819 := by
  apply triRankFastB_of_chunk
  rw [show 182 + 1 = 80 + 103 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 103 = 80 + 23 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 182 58 58 28 240 2 29 cML_o2 rIL_o2 899 40 258 0 0 = (966651, 5813106) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 182 58 58 28 240 2 29 cML_o2 rIL_o2 899 40 218 966651 5813106 = (5463203, 60909140) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 182 58 58 28 240 2 29 cML_o2 rIL_o2 899 40 178 5463203 60909140 = (9597275, 217551320) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 182 58 58 28 240 2 29 cML_o2 rIL_o2 899 40 138 9597275 217551320 = (12313935, 425159900) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 182 58 58 28 240 2 29 cML_o2 rIL_o2 899 40 98 12313935 425159900 = (13598319, 571892424) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 182 58 58 28 240 2 29 cML_o2 rIL_o2 899 40 58 13598319 571892424 = (13786398, 599533339) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 182 58 58 28 240 2 29 cML_o2 rIL_o2 899 40 18 13786398 599533339 = (13786398, 599533339) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 182 58 58 28 240 2 29 cML_o2 rIL_o2 899 18 0 13786398 599533339 = (13786398, 599533339) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 182 58 58 28 240 2 = (13786398, 599533339) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 58 + 240 = 40 + 258 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 258 = 40 + 218 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 218 = 40 + 178 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 178 = 40 + 138 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 138 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  exact hPK_o2_7
private theorem row_o2_ok : rowCheck win13.lo win13.hi 1 (win13.ones 2) = true := by
  change rowCheck 3026 3090 1 ⟨134, 182, 58, 58, 28, 2, 119379⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win13.o3: S=146, D=198, w=64, t=64, u=31, g=3, A=84454
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 623, 653, 682, 710, 737, 763, 788, 812, 835, 857, 878, 898, 917, 935, 952, 968, 983, 997, 1010, 1022, 1033, 1043, 1052, 1060, 1067, 1073, 1078, 1082, 1085, 1087]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071]
private theorem hMF_o3 : cFastB 64 64 31 262 64 64 = 1088 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 1088 = 32 := by decide +kernel
private theorem hML_o3 : buildCMid 64 64 31 262 (nmin (198 + 1) 64) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 1088 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 198 64 64 31 = (181696, 20796304, 7521936) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 146 64 64 31 80 119 0 = 873606 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 146 64 64 31 80 39 873606 = 6483746 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 146 64 64 31 39 0 6483746 = 7723283 := by decide +kernel
private theorem hTR_o3 : triRankFastB 146 198 64 64 31 = 7723283 := by
  apply triRankFastB_of_chunk
  rw [show 198 + 1 = 80 + 119 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 119 = 80 + 39 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 198 64 64 31 262 3 32 cML_o3 rIL_o3 1088 40 286 0 0 = (1055901, 7402092) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 198 64 64 31 262 3 32 cML_o3 rIL_o3 1088 40 246 1055901 7402092 = (6549255, 74671545) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 198 64 64 31 262 3 32 cML_o3 rIL_o3 1088 40 206 6549255 74671545 = (12277848, 272468678) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 198 64 64 31 262 3 32 cML_o3 rIL_o3 1088 40 166 12277848 272468678 = (16324688, 565236798) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 198 64 64 31 262 3 32 cML_o3 rIL_o3 1088 40 126 16324688 565236798 = (18630767, 821411744) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 198 64 64 31 262 3 32 cML_o3 rIL_o3 1088 40 86 18630767 821411744 = (19328847, 923971245) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 198 64 64 31 262 3 32 cML_o3 rIL_o3 1088 40 46 19328847 923971245 = (19344863, 926849958) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 198 64 64 31 262 3 32 cML_o3 rIL_o3 1088 40 6 19344863 926849958 = (19344863, 926849958) := by decide +kernel
private theorem hPK_o3_8 : pluckerChunk 198 64 64 31 262 3 32 cML_o3 rIL_o3 1088 6 0 19344863 926849958 = (19344863, 926849958) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 198 64 64 31 262 3 = (19344863, 926849958) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 64 + 262 = 40 + 286 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 286 = 40 + 246 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 246 = 40 + 206 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 206 = 40 + 166 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 166 = 40 + 126 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 126 = 40 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 86 = 40 + 46 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  rw [show 46 = 40 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_7]
  exact hPK_o3_8
private theorem row_o3_ok : rowCheck win13.lo win13.hi 1 (win13.ones 3) = true := by
  change rowCheck 3026 3090 1 ⟨146, 198, 64, 64, 31, 3, 84454⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win13.o4: S=158, D=215, w=69, t=69, u=33, g=4, A=47530
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 663, 697, 730, 762, 793, 823, 852, 880, 907, 933, 958, 982, 1005, 1027, 1048, 1068, 1087, 1105, 1122, 1138, 1153, 1167, 1180, 1192, 1203, 1213, 1222, 1230, 1237, 1243, 1248, 1252, 1255, 1257]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230]
private theorem hMF_o4 : cFastB 69 69 33 284 69 69 = 1258 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1258 = 35 := by decide +kernel
private theorem hML_o4 : buildCMid 69 69 33 284 (nmin (215 + 1) 69) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1258 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 215 69 69 33 = (228327, 28351546, 10192265) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 158 69 69 33 80 136 0 = 901546 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 158 69 69 33 80 56 901546 = 7222673 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 158 69 69 33 56 0 7222673 = 10463038 := by decide +kernel
private theorem hTR_o4 : triRankFastB 158 215 69 69 33 = 10463038 := by
  apply triRankFastB_of_chunk
  rw [show 215 + 1 = 80 + 136 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 136 = 80 + 56 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 215 69 69 33 284 4 35 cML_o4 rIL_o4 1258 40 313 0 0 = (1151101, 9217017) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 215 69 69 33 284 4 35 cML_o4 rIL_o4 1258 40 273 1151101 9217017 = (7564306, 90201133) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 215 69 69 33 284 4 35 cML_o4 rIL_o4 1258 40 233 7564306 90201133 = (15039666, 332005729) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 215 69 69 33 284 4 35 cML_o4 rIL_o4 1258 40 193 15039666 332005729 = (20616064, 718374935) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 215 69 69 33 284 4 35 cML_o4 rIL_o4 1258 40 153 20616064 718374935 = (24179784, 1105018595) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 215 69 69 33 284 4 35 cML_o4 rIL_o4 1258 40 113 24179784 1105018595 = (25759959, 1335837050) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 215 69 69 33 284 4 35 cML_o4 rIL_o4 1258 40 73 25759959 1335837050 = (25963347, 1372299277) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 215 69 69 33 284 4 35 cML_o4 rIL_o4 1258 40 33 25963347 1372299277 = (25963347, 1372299277) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 215 69 69 33 284 4 35 cML_o4 rIL_o4 1258 33 0 25963347 1372299277 = (25963347, 1372299277) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 215 69 69 33 284 4 = (25963347, 1372299277) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 69 + 284 = 40 + 313 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 313 = 40 + 273 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 273 = 40 + 233 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 233 = 40 + 193 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 193 = 40 + 153 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 153 = 40 + 113 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 113 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  exact hPK_o4_8
private theorem row_o4_ok : rowCheck win13.lo win13.hi 1 (win13.ones 4) = true := by
  change rowCheck 3026 3090 1 ⟨158, 215, 69, 69, 33, 4, 47530⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win13.o5: S=169, D=230, w=74, t=74, u=36, g=5, A=210846
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 740, 777, 813, 848, 882, 915, 947, 978, 1008, 1037, 1065, 1092, 1118, 1143, 1167, 1190, 1212, 1233, 1253, 1272, 1290, 1307, 1323, 1338, 1352, 1365, 1377, 1388, 1398, 1407, 1415, 1422, 1428, 1433, 1437, 1440, 1442]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437]
private theorem hMF_o5 : cFastB 74 74 36 304 74 74 = 1443 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1443 = 37 := by decide +kernel
private theorem hML_o5 : buildCMid 74 74 36 304 (nmin (230 + 1) 74) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1443 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 230 74 74 36 = (279942, 37198616, 13412944) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 169 74 74 36 80 151 0 = 964199 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 169 74 74 36 80 71 964199 = 7865925 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 169 74 74 36 71 0 7865925 = 13707202 := by decide +kernel
private theorem hTR_o5 : triRankFastB 169 230 74 74 36 = 13707202 := by
  apply triRankFastB_of_chunk
  rw [show 230 + 1 = 80 + 151 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 151 = 80 + 71 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 230 74 74 36 304 5 37 cML_o5 rIL_o5 1443 40 338 0 0 = (1234401, 11115564) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 230 74 74 36 304 5 37 cML_o5 rIL_o5 1443 40 298 1234401 11115564 = (8427727, 106016917) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 230 74 74 36 304 5 37 cML_o5 rIL_o5 1443 40 258 8427727 106016917 = (17853631, 391627787) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 230 74 74 36 304 5 37 cML_o5 rIL_o5 1443 40 218 17853631 391627787 = (25168405, 874873016) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 230 74 74 36 304 5 37 cML_o5 rIL_o5 1443 40 178 25168405 874873016 = (30176025, 1402984916) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 230 74 74 36 304 5 37 cML_o5 rIL_o5 1443 40 138 30176025 1402984916 = (32877679, 1791919207) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 230 74 74 36 304 5 37 cML_o5 rIL_o5 1443 40 98 32877679 1791919207 = (33586879, 1919337734) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 230 74 74 36 304 5 37 cML_o5 rIL_o5 1443 40 58 33586879 1919337734 = (33595435, 1921172662) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 230 74 74 36 304 5 37 cML_o5 rIL_o5 1443 40 18 33595435 1921172662 = (33595435, 1921172662) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 230 74 74 36 304 5 37 cML_o5 rIL_o5 1443 18 0 33595435 1921172662 = (33595435, 1921172662) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 230 74 74 36 304 5 = (33595435, 1921172662) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 74 + 304 = 40 + 338 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 338 = 40 + 298 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 298 = 40 + 258 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 258 = 40 + 218 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 218 = 40 + 178 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 178 = 40 + 138 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 138 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  exact hPK_o5_9
private theorem row_o5_ok : rowCheck win13.lo win13.hi 1 (win13.ones 5) = true := by
  change rowCheck 3026 3090 1 ⟨169, 230, 74, 74, 36, 5, 210846⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win13.o6: S=181, D=246, w=79, t=79, u=38, g=6, A=69414
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 819, 858, 897, 935, 972, 1008, 1043, 1077, 1110, 1142, 1173, 1203, 1232, 1260, 1287, 1313, 1338, 1362, 1385, 1407, 1428, 1448, 1467, 1485, 1502, 1518, 1533, 1547, 1560, 1572, 1583, 1593, 1602, 1610, 1617, 1623, 1628, 1632, 1635, 1637]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618]
private theorem hMF_o6 : cFastB 79 79 38 325 79 79 = 1638 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1638 = 40 := by decide +kernel
private theorem hML_o6 : buildCMid 79 79 38 325 (nmin (246 + 1) 79) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1638 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 246 79 79 38 = (339885, 48294519, 17385043) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 181 79 79 38 80 167 0 = 1025194 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 181 79 79 38 80 87 1025194 = 8431449 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 181 79 79 38 80 7 8431449 = 17841129 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 181 79 79 38 7 0 17841129 = 17855955 := by decide +kernel
private theorem hTR_o6 : triRankFastB 181 246 79 79 38 = 17855955 := by
  apply triRankFastB_of_chunk
  rw [show 246 + 1 = 80 + 167 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 167 = 80 + 87 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 87 = 80 + 7 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  exact hTR_o6_3
private theorem hPK_o6_0 : pluckerChunk 246 79 79 38 325 6 40 cML_o6 rIL_o6 1638 40 364 0 0 = (1323651, 13240050) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 246 79 79 38 325 6 40 cML_o6 rIL_o6 1638 40 324 1323651 13240050 = (9205968, 123610180) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 246 79 79 38 325 6 40 cML_o6 rIL_o6 1638 40 284 9205968 123610180 = (20920220, 457403540) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 246 79 79 38 325 6 40 cML_o6 rIL_o6 1638 40 244 20920220 457403540 = (30327809, 1049016427) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 246 79 79 38 325 6 40 cML_o6 rIL_o6 1638 40 204 30327809 1049016427 = (37122009, 1744216807) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 246 79 79 38 325 6 40 cML_o6 rIL_o6 1638 40 164 37122009 1744216807 = (41295409, 2334305187) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 246 79 79 38 325 6 40 cML_o6 rIL_o6 1638 40 124 41295409 2334305187 = (42955649, 2630980713) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 246 79 79 38 325 6 40 cML_o6 rIL_o6 1638 40 84 42955649 2630980713 = (43116144, 2665061911) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 246 79 79 38 325 6 40 cML_o6 rIL_o6 1638 40 44 43116144 2665061911 = (43116144, 2665061911) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 246 79 79 38 325 6 40 cML_o6 rIL_o6 1638 40 4 43116144 2665061911 = (43116144, 2665061911) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 246 79 79 38 325 6 40 cML_o6 rIL_o6 1638 4 0 43116144 2665061911 = (43116144, 2665061911) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 246 79 79 38 325 6 = (43116144, 2665061911) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 79 + 325 = 40 + 364 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 364 = 40 + 324 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 324 = 40 + 284 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 284 = 40 + 244 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 244 = 40 + 204 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 204 = 40 + 164 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 164 = 40 + 124 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 124 = 40 + 84 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 84 = 40 + 44 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 44 = 40 + 4 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  exact hPK_o6_10
private theorem row_o6_ok : rowCheck win13.lo win13.hi 1 (win13.ones 6) = true := by
  change rowCheck 3026 3090 1 ⟨181, 246, 79, 79, 38, 6, 69414⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win13.o7: S=192, D=261, w=84, t=84, u=41, g=7, A=81514
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 945, 987, 1028, 1068, 1107, 1145, 1182, 1218, 1253, 1287, 1320, 1352, 1383, 1413, 1442, 1470, 1497, 1523, 1548, 1572, 1595, 1617, 1638, 1658, 1677, 1695, 1712, 1728, 1743, 1757, 1770, 1782, 1793, 1803, 1812, 1820, 1827, 1833, 1838, 1842, 1845, 1847]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808]
private theorem hMF_o7 : cFastB 84 84 41 345 84 84 = 1848 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1848 = 42 := by decide +kernel
private theorem hML_o7 : buildCMid 84 84 41 345 (nmin (261 + 1) 84) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1848 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 261 84 84 41 = (406560, 61309094, 22125488) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 192 84 84 41 80 182 0 = 1088343 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 192 84 84 41 80 102 1088343 = 8989382 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 192 84 84 41 80 22 8989382 = 22278438 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 192 84 84 41 22 0 22278438 = 22635168 := by decide +kernel
private theorem hTR_o7 : triRankFastB 192 261 84 84 41 = 22635168 := by
  apply triRankFastB_of_chunk
  rw [show 261 + 1 = 80 + 182 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 182 = 80 + 102 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 102 = 80 + 22 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 261 84 84 41 345 7 42 cML_o7 rIL_o7 1848 40 389 0 0 = (1406951, 15477747) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 261 84 84 41 345 7 42 cML_o7 rIL_o7 1848 40 349 1406951 15477747 = (9837991, 141845577) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 261 84 84 41 345 7 42 cML_o7 rIL_o7 1848 40 309 9837991 141845577 = (24028407, 524812201) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 261 84 84 41 345 7 42 cML_o7 rIL_o7 1848 40 269 24028407 524812201 = (35812254, 1228481218) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 261 84 84 41 345 7 42 cML_o7 rIL_o7 1848 40 229 35812254 1228481218 = (44660974, 2104669138) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 261 84 84 41 345 7 42 cML_o7 rIL_o7 1848 40 189 44660974 2104669138 = (50552894, 2919986658) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 261 84 84 41 345 7 42 cML_o7 rIL_o7 1848 40 149 50552894 2919986658 = (53511730, 3442579848) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 261 84 84 41 345 7 42 cML_o7 rIL_o7 1848 40 109 53511730 3442579848 = (54164620, 3581197228) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 261 84 84 41 345 7 42 cML_o7 rIL_o7 1848 40 69 54164620 3581197228 = (54166954, 3581780734) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 261 84 84 41 345 7 42 cML_o7 rIL_o7 1848 40 29 54166954 3581780734 = (54166954, 3581780734) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 261 84 84 41 345 7 42 cML_o7 rIL_o7 1848 29 0 54166954 3581780734 = (54166954, 3581780734) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 261 84 84 41 345 7 = (54166954, 3581780734) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 84 + 345 = 40 + 389 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 389 = 40 + 349 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 349 = 40 + 309 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 309 = 40 + 269 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 269 = 40 + 229 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 229 = 40 + 189 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 189 = 40 + 149 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 149 = 40 + 109 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 109 = 40 + 69 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 69 = 40 + 29 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  exact hPK_o7_10
private theorem row_o7_ok : rowCheck win13.lo win13.hi 1 (win13.ones 7) = true := by
  change rowCheck 3026 3090 1 ⟨192, 261, 84, 84, 41, 7, 81514⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win13.o8: S=204, D=278, w=88, t=88, u=43, g=8, A=557783
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1034, 1078, 1121, 1163, 1204, 1244, 1283, 1321, 1358, 1394, 1429, 1463, 1496, 1528, 1559, 1589, 1618, 1646, 1673, 1699, 1724, 1748, 1771, 1793, 1814, 1834, 1853, 1871, 1888, 1904, 1919, 1933, 1946, 1958, 1969, 1979, 1988, 1996, 2003, 2009, 2014, 2018, 2021, 2023]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008]
private theorem hMF_o8 : cFastB 88 88 43 366 88 88 = 2024 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 2024 = 44 := by decide +kernel
private theorem hML_o8 : buildCMid 88 88 43 366 (nmin (278 + 1) 88) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 2024 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 278 88 88 43 = (475640, 76236490, 27136670) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 204 88 88 43 80 199 0 = 1062935 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 204 88 88 43 80 119 1062935 = 9103696 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 204 88 88 43 80 39 9103696 = 26245820 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 204 88 88 43 39 0 26245820 = 28116650 := by decide +kernel
private theorem hTR_o8 : triRankFastB 204 278 88 88 43 = 28116650 := by
  apply triRankFastB_of_chunk
  rw [show 278 + 1 = 80 + 199 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 199 = 80 + 119 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 119 = 80 + 39 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 278 88 88 43 366 8 44 cML_o8 rIL_o8 2024 40 414 0 0 = (1502151, 18024522) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 278 88 88 43 366 8 44 cML_o8 rIL_o8 2024 40 374 1502151 18024522 = (10559591, 162723392) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 278 88 88 43 366 8 44 cML_o8 rIL_o8 2024 40 334 10559591 162723392 = (27156514, 600959062) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 278 88 88 43 366 8 44 cML_o8 rIL_o8 2024 40 294 27156514 600959062 = (41453212, 1425672880) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 278 88 88 43 366 8 44 cML_o8 rIL_o8 2024 40 254 41453212 1425672880 = (52552852, 2500161800) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 278 88 88 43 366 8 44 cML_o8 rIL_o8 2024 40 214 52552852 2500161800 = (60414092, 3572061920) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 278 88 88 43 366 8 44 cML_o8 rIL_o8 2024 40 174 60414092 3572061920 = (65037557, 4382424738) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 278 88 88 43 366 8 44 cML_o8 rIL_o8 2024 40 134 65037557 4382424738 = (66688587, 4733260501) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 278 88 88 43 366 8 44 cML_o8 rIL_o8 2024 40 94 66688587 4733260501 = (66805301, 4762079392) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 278 88 88 43 366 8 44 cML_o8 rIL_o8 2024 40 54 66805301 4762079392 = (66805301, 4762079392) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 278 88 88 43 366 8 44 cML_o8 rIL_o8 2024 40 14 66805301 4762079392 = (66805301, 4762079392) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 278 88 88 43 366 8 44 cML_o8 rIL_o8 2024 14 0 66805301 4762079392 = (66805301, 4762079392) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 278 88 88 43 366 8 = (66805301, 4762079392) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 88 + 366 = 40 + 414 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 414 = 40 + 374 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 374 = 40 + 334 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 334 = 40 + 294 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 294 = 40 + 254 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 254 = 40 + 214 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 214 = 40 + 174 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 174 = 40 + 134 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 134 = 40 + 94 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 94 = 40 + 54 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 54 = 40 + 14 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  exact hPK_o8_11
private theorem row_o8_ok : rowCheck win13.lo win13.hi 1 (win13.ones 8) = true := by
  change rowCheck 3026 3090 1 ⟨204, 278, 88, 88, 43, 8, 557783⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win13.o9: S=156, D=212, w=69, t=69, u=32, g=1, A=791
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 726, 758, 789, 819, 848, 876, 903, 929, 954, 978, 1001, 1023, 1044, 1064, 1083, 1101, 1118, 1134, 1149, 1163, 1176, 1188, 1199, 1209, 1218, 1226, 1233, 1239, 1244, 1248, 1251, 1253]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222]
private theorem hMF_o9 : cFastB 69 69 32 281 69 69 = 1254 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1254 = 35 := by decide +kernel
private theorem hML_o9 : buildCMid 69 69 32 281 (nmin (212 + 1) 69) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1254 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 212 69 69 32 = (223839, 27455912, 9971236) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 156 69 69 32 80 133 0 = 933093 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 156 69 69 32 80 53 933093 = 7292476 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 156 69 69 32 53 0 7292476 = 10121396 := by decide +kernel
private theorem hTR_o9 : triRankFastB 156 212 69 69 32 = 10121396 := by
  apply triRankFastB_of_chunk
  rw [show 212 + 1 = 80 + 133 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 133 = 80 + 53 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 212 69 69 32 281 1 35 cML_o9 rIL_o9 1254 40 310 0 0 = (1151101, 5763714) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 212 69 69 32 281 1 35 cML_o9 rIL_o9 1254 40 270 1151101 5763714 = (7561595, 66589818) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 212 69 69 32 281 1 35 cML_o9 rIL_o9 1254 40 230 7561595 66589818 = (15156583, 268942420) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 212 69 69 32 281 1 35 cML_o9 rIL_o9 1254 40 190 15156583 268942420 = (20942832, 626089392) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 212 69 69 32 281 1 35 cML_o9 rIL_o9 1254 40 150 20942832 626089392 = (24724152, 1007701412) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 212 69 69 32 281 1 35 cML_o9 rIL_o9 1254 40 110 24724152 1007701412 = (26519526, 1256725430) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 212 69 69 32 281 1 35 cML_o9 rIL_o9 1254 40 70 26519526 1256725430 = (26819783, 1308489096) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 212 69 69 32 281 1 35 cML_o9 rIL_o9 1254 40 30 26819783 1308489096 = (26819783, 1308489096) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 212 69 69 32 281 1 35 cML_o9 rIL_o9 1254 30 0 26819783 1308489096 = (26819783, 1308489096) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 212 69 69 32 281 1 = (26819783, 1308489096) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 69 + 281 = 40 + 310 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 310 = 40 + 270 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 270 = 40 + 230 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 230 = 40 + 190 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 190 = 40 + 150 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 150 = 40 + 110 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 110 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  exact hPK_o9_8
private theorem row_o9_ok : rowCheck win13.lo win13.hi 1 (win13.ones 9) = true := by
  change rowCheck 3026 3090 1 ⟨156, 212, 69, 69, 32, 1, 791⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win13.h0: S=36, D=49, w=15, t=15, u=7, g=1, A=75
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 51, 57, 62, 66, 69, 71]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69]
private theorem hMF_h0 : cFastB 15 15 7 64 15 15 = 72 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 72 = 8 := by decide +kernel
private theorem hML_h0 : buildCMid 15 15 7 64 (nmin (49 + 1) 15) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 72 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 49 15 15 7 = (3060, 86016, 29232) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 36 15 15 7 50 0 0 = 32831 := by decide +kernel
private theorem hTR_h0 : triRankFastB 36 49 15 15 7 = 32831 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 49 15 15 7 64 1 8 cML_h0 rIL_h0 72 40 39 0 0 = (67932, 666646) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 49 15 15 7 64 1 8 cML_h0 rIL_h0 72 39 0 67932 666646 = (78770, 1009155) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 49 15 15 7 64 1 = (78770, 1009155) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 15 + 64 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  exact hPK_h0_1
private theorem row_h0_ok : rowCheck win13.lo win13.hi 2 (win13.h0) = true := by
  change rowCheck 3026 3090 2 ⟨36, 49, 15, 15, 7, 1, 75⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win13.h1: S=125, D=170, w=55, t=55, u=26, g=15, A=159
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 485, 510, 534, 557, 579, 600, 620, 639, 657, 674, 690, 705, 719, 732, 744, 755, 765, 774, 782, 789, 795, 800, 804, 807, 809]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510, 540, 570, 601, 632, 664, 696, 729, 762, 796]
private theorem hMF_h1 : cFastB 55 55 26 225 55 55 = 810 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 810 = 28 := by decide +kernel
private theorem hML_h1 : buildCMid 55 55 26 225 (nmin (170 + 1) 55) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 15 810 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 170 55 55 26 = (116235, 11423295, 4127589) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 125 55 55 26 80 91 0 = 751904 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 125 55 55 26 80 11 751904 = 4184293 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 125 55 55 26 11 0 4184293 = 4217898 := by decide +kernel
private theorem hTR_h1 : triRankFastB 125 170 55 55 26 = 4217898 := by
  apply triRankFastB_of_chunk
  rw [show 170 + 1 = 80 + 91 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  rw [show 91 = 80 + 11 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_1]
  exact hTR_h1_2
private theorem hPK_h1_0 : pluckerChunk 170 55 55 26 225 15 28 cML_h1 rIL_h1 810 40 240 0 0 = (817901, 15557344) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 170 55 55 26 225 15 28 cML_h1 rIL_h1 810 40 200 817901 15557344 = (4200679, 113217771) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 170 55 55 26 225 15 28 cML_h1 rIL_h1 810 40 160 4200679 113217771 = (6741079, 275112071) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 170 55 55 26 225 15 28 cML_h1 rIL_h1 810 40 120 6741079 275112071 = (7985518, 402426454) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 170 55 55 26 225 15 28 cML_h1 rIL_h1 810 40 80 7985518 402426454 = (8156159, 425591582) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 170 55 55 26 225 15 28 cML_h1 rIL_h1 810 40 40 8156159 425591582 = (8156159, 425591582) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 170 55 55 26 225 15 28 cML_h1 rIL_h1 810 40 0 8156159 425591582 = (8156159, 425591582) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 170 55 55 26 225 15 = (8156159, 425591582) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 55 + 225 = 40 + 240 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 240 = 40 + 200 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 200 = 40 + 160 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 160 = 40 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 120 = 40 + 80 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 80 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  exact hPK_h1_6
private theorem row_h1_ok : rowCheck win13.lo win13.hi 2 (win13.h1) = true := by
  change rowCheck 3026 3090 2 ⟨125, 170, 55, 55, 26, 15, 159⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win13_ok : windowCheck win13 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
