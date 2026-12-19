import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win18.o0: S=108, D=147, w=47, t=47, u=21, g=0, A=37948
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
private theorem row_o0_ok : rowCheck win18.lo win18.hi 1 (win18.ones 0) = true := by
  change rowCheck 3211 3320 1 ⟨108, 147, 47, 47, 21, 0, 37948⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win18.o1: S=123, D=167, w=53, t=53, u=24, g=1, A=51522
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 474, 497, 519, 540, 560, 579, 597, 614, 630, 645, 659, 672, 684, 695, 705, 714, 722, 729, 735, 740, 744, 747, 749]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726]
private theorem hMF_o1 : cFastB 53 53 24 220 53 53 = 750 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 750 = 27 := by decide +kernel
private theorem hML_o1 : buildCMid 53 53 24 220 (nmin (167 + 1) 53) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 750 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 167 53 53 24 = (106125, 10220000, 3622725) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 123 53 53 24 80 88 0 = 706242 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 123 53 53 24 80 8 706242 = 3797461 := by decide +kernel
private theorem hTR_o1_2 : triRankChunk 123 53 53 24 8 0 3797461 = 3811591 := by decide +kernel
private theorem hTR_o1 : triRankFastB 123 167 53 53 24 = 3811591 := by
  apply triRankFastB_of_chunk
  rw [show 167 + 1 = 80 + 88 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  rw [show 88 = 80 + 8 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_1]
  exact hTR_o1_2
private theorem hPK_o1_0 : pluckerChunk 167 53 53 24 220 1 27 cML_o1 rIL_o1 750 40 233 0 0 = (883351, 4432209) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 167 53 53 24 220 1 27 cML_o1 rIL_o1 750 40 193 883351 4432209 = (4493065, 48909620) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 167 53 53 24 220 1 27 cML_o1 rIL_o1 750 40 153 4493065 48909620 = (7477831, 170044824) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 167 53 53 24 220 1 27 cML_o1 rIL_o1 750 40 113 7477831 170044824 = (9269791, 312025124) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 167 53 53 24 220 1 27 cML_o1 rIL_o1 750 40 73 9269791 312025124 = (9898896, 384685764) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 167 53 53 24 220 1 27 cML_o1 rIL_o1 750 40 33 9898896 384685764 = (9922884, 388206793) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 167 53 53 24 220 1 27 cML_o1 rIL_o1 750 33 0 9922884 388206793 = (9922884, 388206793) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 167 53 53 24 220 1 = (9922884, 388206793) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 53 + 220 = 40 + 233 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 233 = 40 + 193 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 193 = 40 + 153 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 153 = 40 + 113 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 113 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win18.lo win18.hi 1 (win18.ones 1) = true := by
  change rowCheck 3211 3320 1 ⟨123, 167, 53, 53, 24, 1, 51522⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win18.o2: S=138, D=188, w=59, t=59, u=26, g=2, A=103282
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 593, 618, 642, 665, 687, 708, 728, 747, 765, 782, 798, 813, 827, 840, 852, 863, 873, 882, 890, 897, 903, 908, 912, 915, 917]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891]
private theorem hMF_o2 : cFastB 59 59 26 247 59 59 = 918 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 918 = 30 := by decide +kernel
private theorem hML_o2 : buildCMid 59 59 26 247 (nmin (188 + 1) 59) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 918 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 188 59 59 26 = (146421, 15851259, 5556321) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 138 59 59 26 80 109 0 = 740846 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 138 59 59 26 80 29 740846 = 5354913 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 138 59 59 26 29 0 5354913 = 5880387 := by decide +kernel
private theorem hTR_o2 : triRankFastB 138 188 59 59 26 = 5880387 := by
  apply triRankFastB_of_chunk
  rw [show 188 + 1 = 80 + 109 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 109 = 80 + 29 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 188 59 59 26 247 2 30 cML_o2 rIL_o2 918 40 266 0 0 = (1002351, 6026340) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 188 59 59 26 247 2 30 cML_o2 rIL_o2 918 40 226 1002351 6026340 = (5737991, 63466714) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 188 59 59 26 247 2 30 cML_o2 rIL_o2 918 40 186 5737991 63466714 = (10190022, 229161985) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 188 59 59 26 247 2 30 cML_o2 rIL_o2 918 40 146 10190022 229161985 = (13199582, 456936525) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 188 59 59 26 247 2 30 cML_o2 rIL_o2 918 40 106 13199582 456936525 = (14742028, 632681366) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 188 59 59 26 247 2 30 cML_o2 rIL_o2 918 40 66 14742028 632681366 = (15050918, 678350147) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 188 59 59 26 247 2 30 cML_o2 rIL_o2 918 40 26 15050918 678350147 = (15050945, 678355150) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 188 59 59 26 247 2 30 cML_o2 rIL_o2 918 26 0 15050945 678355150 = (15050945, 678355150) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 188 59 59 26 247 2 = (15050945, 678355150) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 59 + 247 = 40 + 266 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 266 = 40 + 226 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 226 = 40 + 186 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 186 = 40 + 146 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 146 = 40 + 106 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 106 = 40 + 66 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 66 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  exact hPK_o2_7
private theorem row_o2_ok : rowCheck win18.lo win18.hi 1 (win18.ones 2) = true := by
  change rowCheck 3211 3320 1 ⟨138, 188, 59, 59, 26, 2, 103282⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win18.o3: S=157, D=214, w=68, t=68, u=32, g=3, A=3994
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 725, 756, 786, 815, 843, 870, 896, 921, 945, 968, 990, 1011, 1031, 1050, 1068, 1085, 1101, 1116, 1130, 1143, 1155, 1166, 1176, 1185, 1193, 1200, 1206, 1211, 1215, 1218, 1220]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138, 1172, 1207]
private theorem hMF_o3 : cFastB 68 68 32 282 68 68 = 1221 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 1221 = 34 := by decide +kernel
private theorem hML_o3 : buildCMid 68 68 32 282 (nmin (214 + 1) 68) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 1221 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 214 68 68 32 = (221001, 27279175, 9717048) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 157 68 68 32 80 135 0 = 861009 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 157 68 68 32 80 55 861009 = 6991011 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 157 68 68 32 55 0 6991011 = 10058438 := by decide +kernel
private theorem hTR_o3 : triRankFastB 157 214 68 68 32 = 10058438 := by
  apply triRankFastB_of_chunk
  rw [show 214 + 1 = 80 + 135 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 135 = 80 + 55 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 214 68 68 32 282 3 34 cML_o3 rIL_o3 1221 40 310 0 0 = (1151101, 8065916) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 214 68 68 32 282 3 34 cML_o3 rIL_o3 1221 40 270 1151101 8065916 = (7498543, 82293604) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 214 68 68 32 282 3 34 cML_o3 rIL_o3 1221 40 230 7498543 82293604 = (14782253, 310062218) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 214 68 68 32 282 3 34 cML_o3 rIL_o3 1221 40 190 14782253 310062218 = (20230012, 680743834) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 214 68 68 32 282 3 34 cML_o3 rIL_o3 1221 40 150 20230012 680743834 = (23724352, 1055496954) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 214 68 68 32 282 3 34 cML_o3 rIL_o3 1221 40 110 23724352 1055496954 = (25291747, 1282502575) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 214 68 68 32 282 3 34 cML_o3 rIL_o3 1221 40 70 25291747 1282502575 = (25501408, 1319819311) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 214 68 68 32 282 3 34 cML_o3 rIL_o3 1221 40 30 25501408 1319819311 = (25501408, 1319819311) := by decide +kernel
private theorem hPK_o3_8 : pluckerChunk 214 68 68 32 282 3 34 cML_o3 rIL_o3 1221 30 0 25501408 1319819311 = (25501408, 1319819311) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 214 68 68 32 282 3 = (25501408, 1319819311) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 68 + 282 = 40 + 310 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 310 = 40 + 270 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 270 = 40 + 230 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 230 = 40 + 190 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 190 = 40 + 150 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 150 = 40 + 110 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 110 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_7]
  exact hPK_o3_8
private theorem row_o3_ok : rowCheck win18.lo win18.hi 1 (win18.ones 3) = true := by
  change rowCheck 3211 3320 1 ⟨157, 214, 68, 68, 32, 3, 3994⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win18.o4: S=163, D=222, w=70, t=70, u=33, g=4, A=143323
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 663, 697, 731, 764, 796, 827, 857, 886, 914, 941, 967, 992, 1016, 1039, 1061, 1082, 1102, 1121, 1139, 1156, 1172, 1187, 1201, 1214, 1226, 1237, 1247, 1256, 1264, 1271, 1277, 1282, 1286, 1289, 1291]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266]
private theorem hMF_o4 : cFastB 70 70 33 292 70 70 = 1292 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1292 = 35 := by decide +kernel
private theorem hML_o4 : buildCMid 70 70 33 292 (nmin (222 + 1) 70) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1292 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 222 70 70 33 = (242896, 31072277, 10998966) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 163 70 70 33 80 143 0 = 871400 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 163 70 70 33 80 63 871400 = 7212882 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 163 70 70 33 63 0 7212882 = 11503167 := by decide +kernel
private theorem hTR_o4 : triRankFastB 163 222 70 70 33 = 11503167 := by
  apply triRankFastB_of_chunk
  rw [show 222 + 1 = 80 + 143 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 143 = 80 + 63 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 222 70 70 33 292 4 35 cML_o4 rIL_o4 1292 40 322 0 0 = (1192751, 9549090) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 222 70 70 33 292 4 35 cML_o4 rIL_o4 1292 40 282 1192751 9549090 = (7923125, 93806830) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 222 70 70 33 292 4 35 cML_o4 rIL_o4 1292 40 242 7923125 93806830 = (15978278, 348381131) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 222 70 70 33 292 4 35 cML_o4 rIL_o4 1292 40 202 15978278 348381131 = (22098855, 766169913) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 222 70 70 33 292 4 35 cML_o4 rIL_o4 1292 40 162 22098855 766169913 = (26152535, 1202275513) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 222 70 70 33 292 4 35 cML_o4 rIL_o4 1292 40 122 26152535 1202275513 = (28149780, 1493162918) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 222 70 70 33 292 4 35 cML_o4 rIL_o4 1292 40 82 28149780 1493162918 = (28526690, 1560982337) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 222 70 70 33 292 4 35 cML_o4 rIL_o4 1292 40 42 28526690 1560982337 = (28526716, 1560988040) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 222 70 70 33 292 4 35 cML_o4 rIL_o4 1292 40 2 28526716 1560988040 = (28526716, 1560988040) := by decide +kernel
private theorem hPK_o4_9 : pluckerChunk 222 70 70 33 292 4 35 cML_o4 rIL_o4 1292 2 0 28526716 1560988040 = (28526716, 1560988040) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 222 70 70 33 292 4 = (28526716, 1560988040) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 70 + 292 = 40 + 322 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 322 = 40 + 282 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 282 = 40 + 242 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 242 = 40 + 202 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 202 = 40 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 162 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_8]
  exact hPK_o4_9
private theorem row_o4_ok : rowCheck win18.lo win18.hi 1 (win18.ones 4) = true := by
  change rowCheck 3211 3320 1 ⟨163, 222, 70, 70, 33, 4, 143323⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win18.o5: S=176, D=239, w=76, t=76, u=34, g=5, A=278562
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 735, 770, 805, 840, 875, 910, 944, 977, 1009, 1040, 1070, 1099, 1127, 1154, 1180, 1205, 1229, 1252, 1274, 1295, 1315, 1334, 1352, 1369, 1385, 1400, 1414, 1427, 1439, 1450, 1460, 1469, 1477, 1484, 1490, 1495, 1499, 1502, 1504]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437, 1476]
private theorem hMF_o5 : cFastB 76 76 34 315 76 76 = 1505 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1505 = 38 := by decide +kernel
private theorem hML_o5 : buildCMid 76 76 34 315 (nmin (239 + 1) 76) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1505 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 239 76 76 34 = (304010, 41912745, 14892990) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 176 76 76 34 80 160 0 = 963505 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 176 76 76 34 80 80 963505 = 7959315 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 176 76 76 34 80 0 7959315 = 15579130 := by decide +kernel
private theorem hTR_o5 : triRankFastB 176 239 76 76 34 = 15579130 := by
  apply triRankFastB_of_chunk
  rw [show 239 + 1 = 80 + 160 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 160 = 80 + 80 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 239 76 76 34 315 5 38 cML_o5 rIL_o5 1505 40 351 0 0 = (1287951, 11596065) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 239 76 76 34 315 5 38 cML_o5 rIL_o5 1505 40 311 1287951 11596065 = (8873121, 111039228) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 239 76 76 34 315 5 38 cML_o5 rIL_o5 1505 40 271 8873121 111039228 = (19261596, 413812159) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 239 76 76 34 315 5 38 cML_o5 rIL_o5 1505 40 231 19261596 413812159 = (27492990, 941988796) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 239 76 76 34 315 5 38 cML_o5 rIL_o5 1505 40 191 27492990 941988796 = (33320090, 1545777896) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 239 76 76 34 315 5 38 cML_o5 rIL_o5 1505 40 151 33320090 1545777896 = (36739271, 2033012361) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 239 76 76 34 315 5 38 cML_o5 rIL_o5 1505 40 111 36739271 2033012361 = (37918201, 2244336543) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 239 76 76 34 315 5 38 cML_o5 rIL_o5 1505 40 71 37918201 2244336543 = (37980945, 2257680313) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 239 76 76 34 315 5 38 cML_o5 rIL_o5 1505 40 31 37980945 2257680313 = (37980945, 2257680313) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 239 76 76 34 315 5 38 cML_o5 rIL_o5 1505 31 0 37980945 2257680313 = (37980945, 2257680313) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 239 76 76 34 315 5 = (37980945, 2257680313) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 76 + 315 = 40 + 351 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 351 = 40 + 311 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 311 = 40 + 271 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 271 = 40 + 231 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 231 = 40 + 191 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 191 = 40 + 151 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 151 = 40 + 111 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 111 = 40 + 71 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 71 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  exact hPK_o5_9
private theorem row_o5_ok : rowCheck win18.lo win18.hi 1 (win18.ones 5) = true := by
  change rowCheck 3211 3320 1 ⟨176, 239, 76, 76, 34, 5, 278562⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win18.o6: S=188, D=256, w=81, t=81, u=37, g=6, A=348991
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 779, 817, 855, 893, 931, 969, 1007, 1044, 1080, 1115, 1149, 1182, 1214, 1245, 1275, 1304, 1332, 1359, 1385, 1410, 1434, 1457, 1479, 1500, 1520, 1539, 1557, 1574, 1590, 1605, 1619, 1632, 1644, 1655, 1665, 1674, 1682, 1689, 1695, 1700, 1704, 1707, 1709]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659, 1701]
private theorem hMF_o6 : cFastB 81 81 37 337 81 81 = 1710 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1710 = 41 := by decide +kernel
private theorem hML_o6 : buildCMid 81 81 37 337 (nmin (256 + 1) 81) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1710 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 256 81 81 37 = (370215, 54637350, 19370044) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 188 81 81 37 80 177 0 = 988993 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 188 81 81 37 80 97 988993 = 8383174 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 188 81 81 37 80 17 8383174 = 20029300 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 188 81 81 37 17 0 20029300 = 20199844 := by decide +kernel
private theorem hTR_o6 : triRankFastB 188 256 81 81 37 = 20199844 := by
  apply triRankFastB_of_chunk
  rw [show 256 + 1 = 80 + 177 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 177 = 80 + 97 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 97 = 80 + 17 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  exact hTR_o6_3
private theorem hPK_o6_0 : pluckerChunk 256 81 81 37 337 6 41 cML_o6 rIL_o6 1710 40 378 0 0 = (1383151, 13833440) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 256 81 81 37 337 6 41 cML_o6 rIL_o6 1710 40 338 1383151 13833440 = (9654758, 129606870) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 256 81 81 37 337 6 41 cML_o6 rIL_o6 1710 40 298 9654758 129606870 = (22574331, 483515733) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 256 81 81 37 337 6 41 cML_o6 rIL_o6 1710 40 258 22574331 483515733 = (33150739, 1128052171) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 256 81 81 37 337 6 41 cML_o6 rIL_o6 1710 40 218 33150739 1128052171 = (41004299, 1916113231) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 256 81 81 37 337 6 41 cML_o6 rIL_o6 1710 40 178 41004299 1916113231 = (46121859, 2630675091) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 256 81 81 37 337 6 41 cML_o6 rIL_o6 1710 40 138 46121859 2630675091 = (48541394, 3060399095) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 256 81 81 37 337 6 41 cML_o6 rIL_o6 1710 40 98 48541394 3060399095 = (48972564, 3152009712) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 256 81 81 37 337 6 41 cML_o6 rIL_o6 1710 40 58 48972564 3152009712 = (48972573, 3152012003) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 256 81 81 37 337 6 41 cML_o6 rIL_o6 1710 40 18 48972573 3152012003 = (48972573, 3152012003) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 256 81 81 37 337 6 41 cML_o6 rIL_o6 1710 18 0 48972573 3152012003 = (48972573, 3152012003) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 256 81 81 37 337 6 = (48972573, 3152012003) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 81 + 337 = 40 + 378 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 378 = 40 + 338 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 338 = 40 + 298 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 298 = 40 + 258 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 258 = 40 + 218 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 218 = 40 + 178 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 178 = 40 + 138 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 138 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  exact hPK_o6_10
private theorem row_o6_ok : rowCheck win18.lo win18.hi 1 (win18.ones 6) = true := by
  change rowCheck 3211 3320 1 ⟨188, 256, 81, 81, 37, 6, 348991⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win18.o7: S=202, D=275, w=86, t=86, u=40, g=7, A=4404691
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 902, 943, 984, 1025, 1066, 1107, 1147, 1186, 1224, 1261, 1297, 1332, 1366, 1399, 1431, 1462, 1492, 1521, 1549, 1576, 1602, 1627, 1651, 1674, 1696, 1717, 1737, 1756, 1774, 1791, 1807, 1822, 1836, 1849, 1861, 1872, 1882, 1891, 1899, 1906, 1912, 1917, 1921, 1924, 1926]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852, 1896]
private theorem hMF_o7 : cFastB 86 86 40 361 86 86 = 1927 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1927 = 43 := by decide +kernel
private theorem hML_o7 : buildCMid 86 86 40 361 (nmin (275 + 1) 86) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1927 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 275 86 86 40 = (448991, 71077395, 24987245) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 202 86 86 40 80 196 0 = 1010812 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 202 86 86 40 80 116 1010812 = 8761228 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 202 86 86 40 80 36 8761228 = 24893308 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 202 86 86 40 36 0 24893308 = 26375935 := by decide +kernel
private theorem hTR_o7 : triRankFastB 202 275 86 86 40 = 26375935 := by
  apply triRankFastB_of_chunk
  rw [show 275 + 1 = 80 + 196 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 196 = 80 + 116 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 116 = 80 + 36 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 275 86 86 40 361 7 43 cML_o7 rIL_o7 1927 40 407 0 0 = (1490251, 16391793) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 275 86 86 40 361 7 43 cML_o7 rIL_o7 1927 40 367 1490251 16391793 = (10469391, 150874023) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 275 86 86 40 361 7 43 cML_o7 rIL_o7 1927 40 327 10469391 150874023 = (26258199, 562840800) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 275 86 86 40 361 7 43 cML_o7 rIL_o7 1927 40 287 26258199 562840800 = (39702369, 1340124618) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 275 86 86 40 361 7 43 cML_o7 rIL_o7 1927 40 247 39702369 1340124618 = (50097389, 2348484338) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 275 86 86 40 361 7 43 cML_o7 rIL_o7 1927 40 207 50097389 2348484338 = (57409209, 3346732058) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 275 86 86 40 361 7 43 cML_o7 rIL_o7 1927 40 167 57409209 3346732058 = (61639110, 4088464954) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 275 86 86 40 361 7 43 cML_o7 rIL_o7 1927 40 127 61639110 4088464954 = (63077040, 4393822213) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 275 86 86 40 361 7 43 cML_o7 rIL_o7 1927 40 87 63077040 4393822213 = (63158792, 4413988776) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 275 86 86 40 361 7 43 cML_o7 rIL_o7 1927 40 47 63158792 4413988776 = (63158792, 4413988776) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 275 86 86 40 361 7 43 cML_o7 rIL_o7 1927 40 7 63158792 4413988776 = (63158792, 4413988776) := by decide +kernel
private theorem hPK_o7_11 : pluckerChunk 275 86 86 40 361 7 43 cML_o7 rIL_o7 1927 7 0 63158792 4413988776 = (63158792, 4413988776) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 275 86 86 40 361 7 = (63158792, 4413988776) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 86 + 361 = 40 + 407 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 407 = 40 + 367 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 367 = 40 + 327 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 327 = 40 + 287 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 287 = 40 + 247 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 247 = 40 + 207 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 207 = 40 + 167 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 167 = 40 + 127 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 127 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_10]
  exact hPK_o7_11
private theorem row_o7_ok : rowCheck win18.lo win18.hi 1 (win18.ones 7) = true := by
  change rowCheck 3211 3320 1 ⟨202, 275, 86, 86, 40, 7, 4404691⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win18.o8: S=213, D=290, w=92, t=92, u=41, g=8, A=176338
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 945, 987, 1029, 1071, 1113, 1155, 1197, 1239, 1281, 1323, 1364, 1404, 1443, 1481, 1518, 1554, 1589, 1623, 1656, 1688, 1719, 1749, 1778, 1806, 1833, 1859, 1884, 1908, 1931, 1953, 1974, 1994, 2013, 2031, 2048, 2064, 2079, 2093, 2106, 2118, 2129, 2139, 2148, 2156, 2163, 2169, 2174, 2178, 2181, 2183]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101, 2148]
private theorem hMF_o8 : cFastB 92 92 41 382 92 92 = 2184 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 2184 = 46 := by decide +kernel
private theorem hML_o8 : buildCMid 92 92 41 382 (nmin (290 + 1) 92) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 2184 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 290 92 92 41 = (535080, 89487034, 31746463) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 213 92 92 41 80 211 0 = 1105962 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 213 92 92 41 80 131 1105962 = 9439111 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 213 92 92 41 80 51 9439111 = 28966710 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 213 92 92 41 51 0 28966710 = 33050748 := by decide +kernel
private theorem hTR_o8 : triRankFastB 213 290 92 92 41 = 33050748 := by
  apply triRankFastB_of_chunk
  rw [show 290 + 1 = 80 + 211 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 211 = 80 + 131 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 131 = 80 + 51 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 290 92 92 41 382 8 46 cML_o8 rIL_o8 2184 40 434 0 0 = (1573551, 18879390) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 290 92 92 41 382 8 46 cML_o8 rIL_o8 2184 40 394 1573551 18879390 = (11100791, 171003260) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 290 92 92 41 382 8 46 cML_o8 rIL_o8 2184 40 354 11100791 171003260 = (29679957, 636185536) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 290 92 92 41 382 8 46 cML_o8 rIL_o8 2184 40 314 29679957 636185536 = (46306031, 1535645037) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 290 92 92 41 382 8 46 cML_o8 rIL_o8 2184 40 274 46306031 1535645037 = (59523150, 2761073962) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 290 92 92 41 382 8 46 cML_o8 rIL_o8 2184 40 234 59523150 2761073962 = (69245870, 4047968362) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 290 92 92 41 382 8 46 cML_o8 rIL_o8 2184 40 194 69245870 4047968362 = (75474190, 5116776362) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 290 92 92 41 382 8 46 cML_o8 rIL_o8 2184 40 154 75474190 5116776362 = (78306966, 5710555910) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 290 92 92 41 382 8 46 cML_o8 rIL_o8 2184 40 114 78306966 5710555910 = (78789436, 5828832236) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 290 92 92 41 382 8 46 cML_o8 rIL_o8 2184 40 74 78789436 5828832236 = (78789436, 5828832236) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 290 92 92 41 382 8 46 cML_o8 rIL_o8 2184 40 34 78789436 5828832236 = (78789436, 5828832236) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 290 92 92 41 382 8 46 cML_o8 rIL_o8 2184 34 0 78789436 5828832236 = (78789436, 5828832236) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 290 92 92 41 382 8 = (78789436, 5828832236) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 92 + 382 = 40 + 434 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 434 = 40 + 394 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 394 = 40 + 354 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 354 = 40 + 314 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 314 = 40 + 274 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 274 = 40 + 234 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 234 = 40 + 194 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 194 = 40 + 154 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 154 = 40 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 114 = 40 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 74 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  exact hPK_o8_11
private theorem row_o8_ok : rowCheck win18.lo win18.hi 1 (win18.ones 8) = true := by
  change rowCheck 3211 3320 1 ⟨213, 290, 92, 92, 41, 8, 176338⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win18.o9: S=164, D=223, w=72, t=72, u=33, g=1, A=792
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 663, 697, 731, 765, 799, 832, 864, 895, 925, 954, 982, 1009, 1035, 1060, 1084, 1107, 1129, 1150, 1170, 1189, 1207, 1224, 1240, 1255, 1269, 1282, 1294, 1305, 1315, 1324, 1332, 1339, 1345, 1350, 1354, 1357, 1359]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222, 1257, 1293, 1329]
private theorem hMF_o9 : cFastB 72 72 33 295 72 72 = 1360 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1360 = 36 := by decide +kernel
private theorem hML_o9 : buildCMid 72 72 33 295 (nmin (223 + 1) 72) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1360 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 223 72 72 33 = (255680, 32954500, 11880620) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 164 72 72 33 80 144 0 = 947748 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 164 72 72 33 80 64 947748 = 7630390 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 164 72 72 33 64 0 7630390 = 12158400 := by decide +kernel
private theorem hTR_o9 : triRankFastB 164 223 72 72 33 = 12158400 := by
  apply triRankFastB_of_chunk
  rw [show 223 + 1 = 80 + 144 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 144 = 80 + 64 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 223 72 72 33 295 1 36 cML_o9 rIL_o9 1360 40 327 0 0 = (1216551, 6089193) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 223 72 72 33 295 1 36 cML_o9 rIL_o9 1360 40 287 1216551 6089193 = (8199491, 70770630) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 223 72 72 33 295 1 36 cML_o9 rIL_o9 1360 40 247 8199491 70770630 = (17065401, 290036543) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 223 72 72 33 295 1 36 cML_o9 rIL_o9 1360 40 207 17065401 290036543 = (24041690, 698052975) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 223 72 72 33 295 1 36 cML_o9 rIL_o9 1360 40 167 24041690 698052975 = (28847090, 1167852575) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 223 72 72 33 295 1 36 cML_o9 rIL_o9 1360 40 127 28847090 1167852575 = (31479991, 1526514732) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 223 72 72 33 295 1 36 cML_o9 rIL_o9 1360 40 87 31479991 1526514732 = (32212901, 1652488609) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 223 72 72 33 295 1 36 cML_o9 rIL_o9 1360 40 47 32212901 1652488609 = (32225320, 1655045244) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 223 72 72 33 295 1 36 cML_o9 rIL_o9 1360 40 7 32225320 1655045244 = (32225320, 1655045244) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 223 72 72 33 295 1 36 cML_o9 rIL_o9 1360 7 0 32225320 1655045244 = (32225320, 1655045244) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 223 72 72 33 295 1 = (32225320, 1655045244) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 72 + 295 = 40 + 327 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 327 = 40 + 287 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 287 = 40 + 247 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 247 = 40 + 207 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 207 = 40 + 167 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 167 = 40 + 127 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 127 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_8]
  exact hPK_o9_9
private theorem row_o9_ok : rowCheck win18.lo win18.hi 1 (win18.ones 9) = true := by
  change rowCheck 3211 3320 1 ⟨164, 223, 72, 72, 33, 1, 792⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win18.h0: S=36, D=49, w=14, t=14, u=6, g=1, A=73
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
private theorem row_h0_ok : rowCheck win18.lo win18.hi 2 (win18.h0) = true := by
  change rowCheck 3211 3320 2 ⟨36, 49, 14, 14, 6, 1, 73⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win18.h1: S=124, D=168, w=55, t=55, u=26, g=16, A=169
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 485, 510, 534, 557, 579, 600, 620, 639, 657, 674, 690, 705, 719, 732, 744, 755, 765, 774, 782, 789, 795, 800, 804, 807, 809]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553, 584, 616, 648, 681, 714, 748, 782]
private theorem hMF_h1 : cFastB 55 55 26 223 55 55 = 810 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 810 = 28 := by decide +kernel
private theorem hML_h1 : buildCMid 55 55 26 223 (nmin (168 + 1) 55) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 16 810 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 168 55 55 26 = (114615, 11148705, 4068531) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 124 55 55 26 80 89 0 = 780748 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 124 55 55 26 80 9 780748 = 4119359 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 124 55 55 26 9 0 4119359 = 4138829 := by decide +kernel
private theorem hTR_h1 : triRankFastB 124 168 55 55 26 = 4138829 := by
  apply triRankFastB_of_chunk
  rw [show 168 + 1 = 80 + 89 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  rw [show 89 = 80 + 9 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_1]
  exact hTR_h1_2
private theorem hPK_h1_0 : pluckerChunk 168 55 55 26 223 16 28 cML_h1 rIL_h1 810 40 238 0 0 = (800051, 16018728) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 168 55 55 26 223 16 28 cML_h1 rIL_h1 810 40 198 800051 16018728 = (4091072, 114680460) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 168 55 55 26 223 16 28 cML_h1 rIL_h1 810 40 158 4091072 114680460 = (6525312, 272835440) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 168 55 55 26 223 16 28 cML_h1 rIL_h1 810 40 118 6525312 272835440 = (7663808, 390534499) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 168 55 55 26 223 16 28 cML_h1 rIL_h1 810 40 78 7663808 390534499 = (7788191, 407516382) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 168 55 55 26 223 16 28 cML_h1 rIL_h1 810 40 38 7788191 407516382 = (7788191, 407516382) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 168 55 55 26 223 16 28 cML_h1 rIL_h1 810 38 0 7788191 407516382 = (7788191, 407516382) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 168 55 55 26 223 16 = (7788191, 407516382) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 55 + 223 = 40 + 238 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 238 = 40 + 198 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 198 = 40 + 158 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 158 = 40 + 118 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 118 = 40 + 78 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 78 = 40 + 38 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  exact hPK_h1_6
private theorem row_h1_ok : rowCheck win18.lo win18.hi 2 (win18.h1) = true := by
  change rowCheck 3211 3320 2 ⟨124, 168, 55, 55, 26, 16, 169⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win18_ok : windowCheck win18 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
