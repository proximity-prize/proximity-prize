import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win2.o0: S=105, D=143, w=45, t=45, u=20, g=0, A=158884
private def cML_o0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 356, 375, 393, 410, 426, 441, 455, 468, 480, 491, 501, 510, 518, 525, 531, 536, 540, 543, 545]
private def rIL_o0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342, 361, 380, 400, 420, 441, 462, 484, 506, 529]
private theorem hMF_o0 : cFastB 45 45 20 188 45 45 = 546 := by decide +kernel
private theorem hsB_o0 : Nat.sqrt 546 = 23 := by decide +kernel
private theorem hML_o0 : buildCMid 45 45 20 188 (nmin (143 + 1) 45) 0 = cML_o0 := by decide +kernel
private theorem hRL_o0 : buildRInf 0 546 200 1 = rIL_o0 := by decide +kernel
private theorem hTS_o0 : triStatsFast 143 45 45 20 = (66339, 5464186, 1918175) := by decide +kernel
private theorem hTR_o0_0 : triRankChunk 105 45 45 20 80 64 0 = 595365 := by decide +kernel
private theorem hTR_o0_1 : triRankChunk 105 45 45 20 64 0 595365 = 2031264 := by decide +kernel
private theorem hTR_o0 : triRankFastB 105 143 45 45 20 = 2031264 := by
  apply triRankFastB_of_chunk
  rw [show 143 + 1 = 80 + 64 by decide, triRankChunk_add, Nat.zero_add, hTR_o0_0]
  exact hTR_o0_1
private theorem hPK_o0_0 : pluckerChunk 143 45 45 20 188 0 23 cML_o0 rIL_o0 546 40 193 0 0 = (746501, 3005161) := by decide +kernel
private theorem hPK_o0_1 : pluckerChunk 143 45 45 20 188 0 23 cML_o0 rIL_o0 546 40 153 746501 3005161 = (3060967, 34841203) := by decide +kernel
private theorem hPK_o0_2 : pluckerChunk 143 45 45 20 188 0 23 cML_o0 rIL_o0 546 40 113 3060967 34841203 = (4658632, 108876328) := by decide +kernel
private theorem hPK_o0_3 : pluckerChunk 143 45 45 20 188 0 23 cML_o0 rIL_o0 546 40 73 4658632 108876328 = (5385152, 169872716) := by decide +kernel
private theorem hPK_o0_4 : pluckerChunk 143 45 45 20 188 0 23 cML_o0 rIL_o0 546 40 33 5385152 169872716 = (5463356, 178882071) := by decide +kernel
private theorem hPK_o0_5 : pluckerChunk 143 45 45 20 188 0 23 cML_o0 rIL_o0 546 33 0 5463356 178882071 = (5463356, 178882071) := by decide +kernel
private theorem hPK_o0 : pluckerUGFast 143 45 45 20 188 0 = (5463356, 178882071) := by
  apply pluckerUGFast_of_chunk hMF_o0 hsB_o0 hML_o0 hRL_o0
  rw [show 45 + 188 = 40 + 193 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_0]
  rw [show 193 = 40 + 153 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_1]
  rw [show 153 = 40 + 113 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_2]
  rw [show 113 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_3]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_4]
  exact hPK_o0_5
private theorem row_o0_ok : rowCheck win2.lo win2.hi 1 (win2.ones 0) = true := by
  change rowCheck 1081 1200 1 ⟨105, 143, 45, 45, 20, 0, 158884⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win2.o1: S=110, D=150, w=47, t=47, u=22, g=1, A=33755
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 367, 388, 408, 427, 445, 462, 478, 493, 507, 520, 532, 543, 553, 562, 570, 577, 583, 588, 592, 595, 597]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597]
private theorem hMF_o1 : cFastB 47 47 22 197 47 47 = 598 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 598 = 24 := by decide +kernel
private theorem hML_o1 : buildCMid 47 47 22 197 (nmin (150 + 1) 47) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 598 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 150 47 47 22 = (76245, 6584279, 2312443) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 110 47 47 22 80 71 0 = 615516 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 110 47 47 22 71 0 615516 = 2442212 := by decide +kernel
private theorem hTR_o1 : triRankFastB 110 150 47 47 22 = 2442212 := by
  apply triRankFastB_of_chunk
  rw [show 150 + 1 = 80 + 71 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  exact hTR_o1_1
private theorem hPK_o1_0 : pluckerChunk 150 47 47 22 197 1 24 cML_o1 rIL_o1 598 40 204 0 0 = (782201, 3929196) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 150 47 47 22 197 1 24 cML_o1 rIL_o1 598 40 164 782201 3929196 = (3413715, 41871476) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 150 47 47 22 197 1 24 cML_o1 rIL_o1 598 40 124 3413715 41871476 = (5299223, 130132592) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 150 47 47 22 197 1 24 cML_o1 rIL_o1 598 40 84 5299223 130132592 = (6229008, 209035152) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 150 47 47 22 197 1 24 cML_o1 rIL_o1 598 40 44 6229008 209035152 = (6373254, 225933046) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 150 47 47 22 197 1 24 cML_o1 rIL_o1 598 40 4 6373254 225933046 = (6373254, 225933046) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 150 47 47 22 197 1 24 cML_o1 rIL_o1 598 4 0 6373254 225933046 = (6373254, 225933046) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 150 47 47 22 197 1 = (6373254, 225933046) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 47 + 197 = 40 + 204 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 204 = 40 + 164 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 164 = 40 + 124 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 124 = 40 + 84 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 84 = 40 + 44 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 44 = 40 + 4 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win2.lo win2.hi 1 (win2.ones 1) = true := by
  change rowCheck 1081 1200 1 ⟨110, 150, 47, 47, 22, 1, 33755⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win2.o2: S=121, D=167, w=56, t=56, u=27, g=2, A=20196
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 489, 515, 540, 564, 587, 609, 630, 650, 669, 687, 704, 720, 735, 749, 762, 774, 785, 795, 804, 812, 819, 825, 830, 834, 837, 839]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832]
private theorem hMF_o2 : cFastB 56 56 27 223 56 56 = 840 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 840 = 28 := by decide +kernel
private theorem hML_o2 : buildCMid 56 56 27 223 (nmin (167 + 1) 56) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 840 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 167 56 56 27 = (117600, 11407130, 4251100) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 121 56 56 27 80 88 0 = 760003 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 121 56 56 27 80 8 760003 = 4010333 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 121 56 56 27 8 0 4010333 = 4024223 := by decide +kernel
private theorem hTR_o2 : triRankFastB 121 167 56 56 27 = 4024223 := by
  apply triRankFastB_of_chunk
  rw [show 167 + 1 = 80 + 88 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 88 = 80 + 8 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 167 56 56 27 223 2 28 cML_o2 rIL_o2 840 40 239 0 0 = (877401, 5280021) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 167 56 56 27 223 2 28 cML_o2 rIL_o2 840 40 199 877401 5280021 = (4737514, 54459994) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 167 56 56 27 223 2 28 cML_o2 rIL_o2 840 40 159 4737514 54459994 = (8059311, 186488452) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 167 56 56 27 223 2 28 cML_o2 rIL_o2 840 40 119 8059311 186488452 = (10049471, 342122932) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 167 56 56 27 223 2 28 cML_o2 rIL_o2 840 40 79 10049471 342122932 = (10743044, 421523680) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 167 56 56 27 223 2 28 cML_o2 rIL_o2 840 40 39 10743044 421523680 = (10770353, 425511848) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 167 56 56 27 223 2 28 cML_o2 rIL_o2 840 39 0 10770353 425511848 = (10770353, 425511848) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 167 56 56 27 223 2 = (10770353, 425511848) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 56 + 223 = 40 + 239 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 239 = 40 + 199 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 199 = 40 + 159 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 159 = 40 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 119 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  exact hPK_o2_6
private theorem row_o2_ok : rowCheck win2.lo win2.hi 1 (win2.ones 2) = true := by
  change rowCheck 1081 1200 1 ⟨121, 167, 56, 56, 27, 2, 20196⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win2.o3: S=155, D=209, w=72, t=71, u=34, g=3, A=327
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 735, 770, 804, 837, 869, 900, 930, 959, 987, 1014, 1040, 1065, 1089, 1112, 1134, 1155, 1175, 1194, 1212, 1229, 1245, 1260, 1274, 1287, 1299, 1310, 1320, 1329, 1337, 1344, 1350, 1355, 1359, 1362]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138, 1172, 1207, 1242, 1278, 1314, 1351]
private theorem hMF_o3 : cFastB 72 71 34 281 71 72 = 1364 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 1364 = 36 := by decide +kernel
private theorem hML_o3 : buildCMid 72 71 34 281 (nmin (209 + 1) 71) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 1364 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 209 72 71 34 = (237372, 28919521, 11023604) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 155 72 71 34 80 130 0 = 1141563 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 155 72 71 34 80 50 1141563 = 8165362 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 155 72 71 34 50 0 8165362 = 10673196 := by decide +kernel
private theorem hTR_o3 : triRankFastB 155 209 72 71 34 = 10673196 := by
  apply triRankFastB_of_chunk
  rw [show 209 + 1 = 80 + 130 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 130 = 80 + 50 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 209 72 71 34 281 3 36 cML_o3 rIL_o3 1364 40 313 0 0 = (1121351, 7858471) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 209 72 71 34 281 3 36 cML_o3 rIL_o3 1364 40 273 1121351 7858471 = (7501667, 80102235) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 209 72 71 34 281 3 36 cML_o3 rIL_o3 1364 40 233 7501667 80102235 = (15430310, 304147564) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 209 72 71 34 281 3 36 cML_o3 rIL_o3 1364 40 193 15430310 304147564 = (21383736, 681833400) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 209 72 71 34 281 3 36 cML_o3 rIL_o3 1364 40 153 21383736 681833400 = (25156656, 1068669320) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 209 72 71 34 281 3 36 cML_o3 rIL_o3 1364 40 113 25156656 1068669320 = (26794737, 1297943576) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 209 72 71 34 281 3 36 cML_o3 rIL_o3 1364 40 73 26794737 1297943576 = (26998822, 1333297960) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 209 72 71 34 281 3 36 cML_o3 rIL_o3 1364 40 33 26998822 1333297960 = (26998822, 1333297960) := by decide +kernel
private theorem hPK_o3_8 : pluckerChunk 209 72 71 34 281 3 36 cML_o3 rIL_o3 1364 33 0 26998822 1333297960 = (26998822, 1333297960) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 209 72 71 34 281 3 = (26998822, 1333297960) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 72 + 281 = 40 + 313 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 313 = 40 + 273 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 273 = 40 + 233 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 233 = 40 + 193 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 193 = 40 + 153 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 153 = 40 + 113 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 113 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_7]
  exact hPK_o3_8
private theorem row_o3_ok : rowCheck win2.lo win2.hi 1 (win2.ones 3) = true := by
  change rowCheck 1081 1200 1 ⟨155, 209, 72, 71, 34, 3, 327⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win2.o4: S=165, D=227, w=77, t=77, u=35, g=4, A=354
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 738, 774, 810, 846, 882, 918, 953, 987, 1020, 1052, 1083, 1113, 1142, 1170, 1197, 1223, 1248, 1272, 1295, 1317, 1338, 1358, 1377, 1395, 1412, 1428, 1443, 1457, 1470, 1482, 1493, 1503, 1512, 1520, 1527, 1533, 1538, 1542, 1545, 1547]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266, 1302, 1339, 1376, 1414, 1452, 1491, 1530]
private theorem hMF_o4 : cFastB 77 77 35 304 77 77 = 1548 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1548 = 39 := by decide +kernel
private theorem hML_o4 : buildCMid 77 77 35 304 (nmin (227 + 1) 77) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1548 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 227 77 77 35 = (293346, 38738958, 14549514) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 165 77 77 35 80 148 0 = 1047062 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 165 77 77 35 80 68 1047062 = 8346108 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 165 77 77 35 68 0 8346108 = 13690515 := by decide +kernel
private theorem hTR_o4 : triRankFastB 165 227 77 77 35 = 13690515 := by
  apply triRankFastB_of_chunk
  rw [show 227 + 1 = 80 + 148 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 148 = 80 + 68 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 227 77 77 35 304 4 39 cML_o4 rIL_o4 1548 40 341 0 0 = (1222501, 9786285) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 227 77 77 35 304 4 39 cML_o4 rIL_o4 1548 40 301 1222501 9786285 = (8408577, 96517761) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 227 77 77 35 304 4 39 cML_o4 rIL_o4 1548 40 261 8408577 96517761 = (18469481, 365938102) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 227 77 77 35 304 4 39 cML_o4 rIL_o4 1548 40 221 18469481 365938102 = (26378101, 844962295) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 227 77 77 35 304 4 39 cML_o4 rIL_o4 1548 40 181 26378101 844962295 = (31818021, 1387965735) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 227 77 77 35 304 4 39 cML_o4 rIL_o4 1548 40 141 31818021 1387965735 = (34785360, 1798417304) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 227 77 77 35 304 4 39 cML_o4 rIL_o4 1548 40 101 34785360 1798417304 = (35610960, 1942316217) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 227 77 77 35 304 4 39 cML_o4 rIL_o4 1548 40 61 35610960 1942316217 = (35626374, 1945534582) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 227 77 77 35 304 4 39 cML_o4 rIL_o4 1548 40 21 35626374 1945534582 = (35626374, 1945534582) := by decide +kernel
private theorem hPK_o4_9 : pluckerChunk 227 77 77 35 304 4 39 cML_o4 rIL_o4 1548 21 0 35626374 1945534582 = (35626374, 1945534582) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 227 77 77 35 304 4 = (35626374, 1945534582) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 77 + 304 = 40 + 341 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 341 = 40 + 301 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 301 = 40 + 261 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 261 = 40 + 221 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 221 = 40 + 181 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 181 = 40 + 141 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 141 = 40 + 101 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 101 = 40 + 61 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  rw [show 61 = 40 + 21 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_8]
  exact hPK_o4_9
private theorem row_o4_ok : rowCheck win2.lo win2.hi 1 (win2.ones 4) = true := by
  change rowCheck 1081 1200 1 ⟨165, 227, 77, 77, 35, 4, 354⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win2.o5: S=177, D=244, w=82, t=82, u=36, g=5, A=344
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 740, 777, 814, 851, 888, 925, 962, 999, 1036, 1073, 1109, 1144, 1178, 1211, 1243, 1274, 1304, 1333, 1361, 1388, 1414, 1439, 1463, 1486, 1508, 1529, 1549, 1568, 1586, 1603, 1619, 1634, 1648, 1661, 1673, 1684, 1694, 1703, 1711, 1718, 1724, 1729, 1733, 1736, 1738]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437, 1476, 1515, 1555, 1595, 1636, 1677, 1719]
private theorem hMF_o5 : cFastB 82 82 36 326 82 82 = 1739 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1739 = 41 := by decide +kernel
private theorem hML_o5 : buildCMid 82 82 36 326 (nmin (244 + 1) 82) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1739 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 244 82 82 36 = (354756, 50293619, 18691438) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 177 82 82 36 80 165 0 = 1063816 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 177 82 82 36 80 85 1063816 = 8715307 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 177 82 82 36 80 5 8715307 = 17729410 := by decide +kernel
private theorem hTR_o5_3 : triRankChunk 177 82 82 36 5 0 17729410 = 17735500 := by decide +kernel
private theorem hTR_o5 : triRankFastB 177 244 82 82 36 = 17735500 := by
  apply triRankFastB_of_chunk
  rw [show 244 + 1 = 80 + 165 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 165 = 80 + 85 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  rw [show 85 = 80 + 5 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_2]
  exact hTR_o5_3
private theorem hPK_o5_0 : pluckerChunk 244 82 82 36 326 5 41 cML_o5 rIL_o5 1739 40 368 0 0 = (1317701, 11863010) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 244 82 82 36 326 5 41 cML_o5 rIL_o5 1739 40 328 1317701 11863010 = (9154481, 113845704) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 244 82 82 36 326 5 41 cML_o5 rIL_o5 1739 40 288 9154481 113845704 = (21546505, 430278616) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 244 82 82 36 326 5 41 cML_o5 rIL_o5 1739 40 248 21546505 430278616 = (31647870, 1014100880) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 244 82 82 36 326 5 41 cML_o5 rIL_o5 1739 40 208 31647870 1014100880 = (38989490, 1725943220) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 244 82 82 36 326 5 41 cML_o5 rIL_o5 1739 40 168 38989490 1725943220 = (43548710, 2346209560) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 244 82 82 36 326 5 41 cML_o5 rIL_o5 1739 40 128 43548710 2346209560 = (45436095, 2673692091) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 244 82 82 36 326 5 41 cML_o5 rIL_o5 1739 40 88 45436095 2673692091 = (45654047, 2718927427) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 244 82 82 36 326 5 41 cML_o5 rIL_o5 1739 40 48 45654047 2718927427 = (45654047, 2718927427) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 244 82 82 36 326 5 41 cML_o5 rIL_o5 1739 40 8 45654047 2718927427 = (45654047, 2718927427) := by decide +kernel
private theorem hPK_o5_10 : pluckerChunk 244 82 82 36 326 5 41 cML_o5 rIL_o5 1739 8 0 45654047 2718927427 = (45654047, 2718927427) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 244 82 82 36 326 5 = (45654047, 2718927427) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 82 + 326 = 40 + 368 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 368 = 40 + 328 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 328 = 40 + 288 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 288 = 40 + 248 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 248 = 40 + 208 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 208 = 40 + 168 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 168 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_9]
  exact hPK_o5_10
private theorem row_o5_ok : rowCheck win2.lo win2.hi 1 (win2.ones 5) = true := by
  change rowCheck 1081 1200 1 ⟨177, 244, 82, 82, 36, 5, 344⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win2.o6: S=194, D=264, w=88, t=86, u=38, g=6, A=275
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 819, 858, 897, 936, 975, 1014, 1053, 1092, 1131, 1170, 1209, 1248, 1286, 1323, 1359, 1394, 1428, 1461, 1493, 1524, 1554, 1583, 1611, 1638, 1664, 1689, 1713, 1736, 1758, 1779, 1799, 1818, 1836, 1853, 1869, 1884, 1898, 1911, 1923, 1934, 1944, 1953, 1961, 1968, 1974, 1979, 1983]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659, 1701, 1743, 1786, 1829, 1873, 1917, 1962]
private theorem hMF_o6 : cFastB 88 86 38 352 86 88 = 1986 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1986 = 44 := by decide +kernel
private theorem hML_o6 : buildCMid 88 86 38 352 (nmin (264 + 1) 86) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1986 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 264 88 86 38 = (439036, 67258551, 24779751) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 194 88 86 38 80 185 0 = 1208360 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 194 88 86 38 80 105 1208360 = 9623154 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 194 88 86 38 80 25 9623154 = 24004067 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 194 88 86 38 25 0 24004067 = 24518867 := by decide +kernel
private theorem hTR_o6 : triRankFastB 194 264 88 86 38 = 24518867 := by
  apply triRankFastB_of_chunk
  rw [show 264 + 1 = 80 + 185 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 185 = 80 + 105 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 105 = 80 + 25 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  exact hTR_o6_3
private theorem hPK_o6_0 : pluckerChunk 264 88 86 38 352 6 44 cML_o6 rIL_o6 1986 40 400 0 0 = (1430751, 14308152) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 264 88 86 38 352 6 44 cML_o6 rIL_o6 1986 40 360 1430751 14308152 = (10017714, 134406382) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 264 88 86 38 352 6 44 cML_o6 rIL_o6 1986 40 320 10017714 134406382 = (25421044, 507502783) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 264 88 86 38 352 6 44 cML_o6 rIL_o6 1986 40 280 25421044 507502783 = (38621956, 1222094431) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 264 88 86 38 352 6 44 cML_o6 rIL_o6 1986 40 240 38621956 1222094431 = (48705436, 2158788311) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 264 88 86 38 352 6 44 cML_o6 rIL_o6 1986 40 200 48705436 2158788311 = (55611316, 3072598991) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 264 88 86 38 352 6 44 cML_o6 rIL_o6 1986 40 160 55611316 3072598991 = (59351857, 3711683777) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 264 88 86 38 352 6 44 cML_o6 rIL_o6 1986 40 120 59351857 3711683777 = (60418787, 3933033431) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 264 88 86 38 352 6 44 cML_o6 rIL_o6 1986 40 80 60418787 3933033431 = (60445831, 3939598735) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 264 88 86 38 352 6 44 cML_o6 rIL_o6 1986 40 40 60445831 3939598735 = (60445831, 3939598735) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 264 88 86 38 352 6 44 cML_o6 rIL_o6 1986 40 0 60445831 3939598735 = (60445831, 3939598735) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 264 88 86 38 352 6 = (60445831, 3939598735) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 88 + 352 = 40 + 400 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 400 = 40 + 360 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 360 = 40 + 320 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 320 = 40 + 280 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 280 = 40 + 240 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 240 = 40 + 200 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 200 = 40 + 160 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 160 = 40 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 120 = 40 + 80 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 80 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  exact hPK_o6_10
private theorem row_o6_ok : rowCheck win2.lo win2.hi 1 (win2.ones 6) = true := by
  change rowCheck 1081 1200 1 ⟨194, 264, 88, 86, 38, 6, 275⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win2.o7: S=188, D=257, w=82, t=81, u=38, g=7, A=300
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 819, 858, 897, 936, 975, 1014, 1052, 1089, 1125, 1160, 1194, 1227, 1259, 1290, 1320, 1349, 1377, 1404, 1430, 1455, 1479, 1502, 1524, 1545, 1565, 1584, 1602, 1619, 1635, 1650, 1664, 1677, 1689, 1700, 1710, 1719, 1727, 1734, 1740, 1745, 1749, 1752]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722]
private theorem hMF_o7 : cFastB 82 81 38 339 81 82 = 1754 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1754 = 41 := by decide +kernel
private theorem hML_o7 : buildCMid 82 81 38 339 (nmin (257 + 1) 81) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1754 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 257 82 81 38 = (380659, 56455428, 20173398) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 188 82 81 38 80 178 0 = 993775 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 188 82 81 38 80 98 993775 = 8468894 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 188 82 81 38 80 18 8468894 = 20430853 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 188 82 81 38 18 0 20430853 = 20630638 := by decide +kernel
private theorem hTR_o7 : triRankFastB 188 257 82 81 38 = 20630638 := by
  apply triRankFastB_of_chunk
  rw [show 257 + 1 = 80 + 178 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 178 = 80 + 98 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 98 = 80 + 18 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 257 82 81 38 339 7 41 cML_o7 rIL_o7 1754 40 381 0 0 = (1383151, 15216591) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 257 82 81 38 339 7 41 cML_o7 rIL_o7 1754 40 341 1383151 15216591 = (9656935, 139265613) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 257 82 81 38 339 7 41 cML_o7 rIL_o7 1754 40 301 9656935 139265613 = (22875358, 512256560) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 257 82 81 38 339 7 41 cML_o7 rIL_o7 1754 40 261 22875358 512256560 = (33689270, 1182474351) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 257 82 81 38 339 7 41 cML_o7 rIL_o7 1754 40 221 33689270 1182474351 = (41709110, 1995751171) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 257 82 81 38 339 7 41 cML_o7 rIL_o7 1754 40 181 41709110 1995751171 = (46922550, 2729304791) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 257 82 81 38 339 7 41 cML_o7 rIL_o7 1754 40 141 46922550 2729304791 = (49369589, 3166594898) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 257 82 81 38 339 7 41 cML_o7 rIL_o7 1754 40 101 49369589 3166594898 = (49795479, 3257571273) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 257 82 81 38 339 7 41 cML_o7 rIL_o7 1754 40 61 49795479 3257571273 = (49795479, 3257571273) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 257 82 81 38 339 7 41 cML_o7 rIL_o7 1754 40 21 49795479 3257571273 = (49795479, 3257571273) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 257 82 81 38 339 7 41 cML_o7 rIL_o7 1754 21 0 49795479 3257571273 = (49795479, 3257571273) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 257 82 81 38 339 7 = (49795479, 3257571273) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 82 + 339 = 40 + 381 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 381 = 40 + 341 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 341 = 40 + 301 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 301 = 40 + 261 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 261 = 40 + 221 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 221 = 40 + 181 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 181 = 40 + 141 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 141 = 40 + 101 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 101 = 40 + 61 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 61 = 40 + 21 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  exact hPK_o7_10
private theorem row_o7_ok : rowCheck win2.lo win2.hi 1 (win2.ones 7) = true := by
  change rowCheck 1081 1200 1 ⟨188, 257, 82, 81, 38, 7, 300⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win2.o8: S=141, D=192, w=60, t=60, u=26, g=8, A=17412
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 594, 620, 645, 669, 692, 714, 735, 755, 774, 792, 809, 825, 840, 854, 867, 879, 890, 900, 909, 917, 924, 930, 935, 939, 942, 944]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916]
private theorem hMF_o8 : cFastB 60 60 26 252 60 60 = 945 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 945 = 30 := by decide +kernel
private theorem hML_o8 : buildCMid 60 60 26 252 (nmin (192 + 1) 60) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 945 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 192 60 60 26 = (154035, 17021025, 5935797) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 141 60 60 26 80 113 0 = 744010 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 141 60 60 26 80 33 744010 = 5569104 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 141 60 60 26 33 0 5569104 = 6328695 := by decide +kernel
private theorem hTR_o8 : triRankFastB 141 192 60 60 26 = 6328695 := by
  apply triRankFastB_of_chunk
  rw [show 192 + 1 = 80 + 113 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 113 = 80 + 33 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  exact hTR_o8_2
private theorem hPK_o8_0 : pluckerChunk 192 60 60 26 252 8 30 cML_o8 rIL_o8 945 40 272 0 0 = (990451, 11897968) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 192 60 60 26 252 8 30 cML_o8 rIL_o8 945 40 232 990451 11897968 = (5699872, 101548538) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 192 60 60 26 252 8 30 cML_o8 rIL_o8 945 40 192 5699872 101548538 = (9989277, 309393701) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 192 60 60 26 252 8 30 cML_o8 rIL_o8 945 40 152 9989277 309393701 = (12771337, 553321381) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 192 60 60 26 252 8 30 cML_o8 rIL_o8 945 40 112 12771337 553321381 = (14045367, 713457763) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 192 60 60 26 252 8 30 cML_o8 rIL_o8 945 40 72 14045367 713457763 = (14199311, 737896718) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 192 60 60 26 252 8 30 cML_o8 rIL_o8 945 40 32 14199311 737896718 = (14199311, 737896718) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 192 60 60 26 252 8 30 cML_o8 rIL_o8 945 32 0 14199311 737896718 = (14199311, 737896718) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 192 60 60 26 252 8 = (14199311, 737896718) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 60 + 252 = 40 + 272 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 272 = 40 + 232 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 232 = 40 + 192 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 192 = 40 + 152 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 152 = 40 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 112 = 40 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 72 = 40 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  exact hPK_o8_7
private theorem row_o8_ok : rowCheck win2.lo win2.hi 1 (win2.ones 8) = true := by
  change rowCheck 1081 1200 1 ⟨141, 192, 60, 60, 26, 8, 17412⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win2.o9: S=117, D=159, w=51, t=51, u=23, g=1, A=781
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 443, 465, 486, 506, 525, 543, 560, 576, 591, 605, 618, 630, 641, 651, 660, 668, 675, 681, 686, 690, 693, 695]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673]
private theorem hMF_o9 : cFastB 51 51 23 210 51 51 = 696 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 696 = 26 := by decide +kernel
private theorem hML_o9 : buildCMid 51 51 23 210 (nmin (159 + 1) 51) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 696 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 159 51 51 23 = (93612, 8594672, 3072224) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 117 51 51 23 80 80 0 = 691589 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 117 51 51 23 80 0 691589 = 3189501 := by decide +kernel
private theorem hTR_o9 : triRankFastB 117 159 51 51 23 = 3189501 := by
  apply triRankFastB_of_chunk
  rw [show 159 + 1 = 80 + 80 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  exact hTR_o9_1
private theorem hPK_o9_0 : pluckerChunk 159 51 51 23 210 1 26 cML_o9 rIL_o9 696 40 221 0 0 = (835751, 4195497) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 159 51 51 23 210 1 26 cML_o9 rIL_o9 696 40 181 835751 4195497 = (4042671, 45718643) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 159 51 51 23 210 1 26 cML_o9 rIL_o9 696 40 141 4042671 45718643 = (6555914, 152844352) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 159 51 51 23 210 1 26 cML_o9 rIL_o9 696 40 101 6555914 152844352 = (7959075, 266672336) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 159 51 51 23 210 1 26 cML_o9 rIL_o9 696 40 61 7959075 266672336 = (8331185, 309812583) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 159 51 51 23 210 1 26 cML_o9 rIL_o9 696 40 21 8331185 309812583 = (8333239, 310118024) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 159 51 51 23 210 1 26 cML_o9 rIL_o9 696 21 0 8333239 310118024 = (8333239, 310118024) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 159 51 51 23 210 1 = (8333239, 310118024) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 51 + 210 = 40 + 221 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 221 = 40 + 181 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 181 = 40 + 141 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 141 = 40 + 101 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 101 = 40 + 61 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 61 = 40 + 21 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  exact hPK_o9_6
private theorem row_o9_ok : rowCheck win2.lo win2.hi 1 (win2.ones 9) = true := by
  change rowCheck 1081 1200 1 ⟨117, 159, 51, 51, 23, 1, 781⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win2.h0: S=68, D=93, w=29, t=29, u=14, g=1, A=87
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 149, 162, 174, 185, 195, 204, 212, 219, 225, 230, 234, 237, 239]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237]
private theorem hMF_h0 : cFastB 29 29 14 122 29 29 = 240 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 240 = 15 := by decide +kernel
private theorem hML_h0 : buildCMid 29 29 14 122 (nmin (93 + 1) 29) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 240 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 93 29 29 14 = (19080, 1020760, 356120) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 68 29 29 14 80 14 0 = 345970 := by decide +kernel
private theorem hTR_h0_1 : triRankChunk 68 29 29 14 14 0 345970 = 378590 := by decide +kernel
private theorem hTR_h0 : triRankFastB 68 93 29 29 14 = 378590 := by
  apply triRankFastB_of_chunk
  rw [show 93 + 1 = 80 + 14 by decide, triRankChunk_add, Nat.zero_add, hTR_h0_0]
  exact hTR_h0_1
private theorem hPK_h0_0 : pluckerChunk 93 29 29 14 122 1 15 cML_h0 rIL_h0 240 40 111 0 0 = (377491, 2218606) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 93 29 29 14 122 1 15 cML_h0 rIL_h0 240 40 71 377491 2218606 = (856258, 15132309) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 93 29 29 14 122 1 15 cML_h0 rIL_h0 240 40 31 856258 15132309 = (970479, 22008702) := by decide +kernel
private theorem hPK_h0_3 : pluckerChunk 93 29 29 14 122 1 15 cML_h0 rIL_h0 240 31 0 970479 22008702 = (970479, 22008702) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 93 29 29 14 122 1 = (970479, 22008702) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 29 + 122 = 40 + 111 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 111 = 40 + 71 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  rw [show 71 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_2]
  exact hPK_h0_3
private theorem row_h0_ok : rowCheck win2.lo win2.hi 2 (win2.h0) = true := by
  change rowCheck 1081 1200 2 ⟨68, 93, 29, 29, 14, 1, 87⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win2.h1: S=127, D=173, w=55, t=55, u=26, g=20, A=167
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 485, 510, 534, 557, 579, 600, 620, 639, 657, 674, 690, 705, 719, 732, 744, 755, 765, 774, 782, 789, 795, 800, 804, 807, 809]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 362, 394, 426, 459, 492, 526, 560, 595, 630, 666, 702, 739, 776]
private theorem hMF_h1 : cFastB 55 55 26 228 55 55 = 810 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 810 = 28 := by decide +kernel
private theorem hML_h1 : buildCMid 55 55 26 228 (nmin (173 + 1) 55) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 20 810 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 173 55 55 26 = (118665, 11841255, 4216176) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 127 55 55 26 80 94 0 = 723764 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 127 55 55 26 80 14 723764 = 4312690 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 127 55 55 26 14 0 4312690 = 4378350 := by decide +kernel
private theorem hTR_h1 : triRankFastB 127 173 55 55 26 = 4378350 := by
  apply triRankFastB_of_chunk
  rw [show 173 + 1 = 80 + 94 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  rw [show 94 = 80 + 14 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_1]
  exact hTR_h1_2
private theorem hPK_h1_0 : pluckerChunk 173 55 55 26 228 20 28 cML_h1 rIL_h1 810 40 243 0 0 = (806001, 19361571) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 173 55 55 26 228 20 28 cML_h1 rIL_h1 810 40 203 806001 19361571 = (4115236, 132984437) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 173 55 55 26 228 20 28 cML_h1 rIL_h1 810 40 163 4115236 132984437 = (6557716, 303451417) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 173 55 55 26 228 20 28 cML_h1 rIL_h1 810 40 123 6557716 303451417 = (7704346, 427629444) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 173 55 55 26 228 20 28 cML_h1 rIL_h1 810 40 83 7704346 427629444 = (7827581, 445074489) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 173 55 55 26 228 20 28 cML_h1 rIL_h1 810 40 43 7827581 445074489 = (7827581, 445074489) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 173 55 55 26 228 20 28 cML_h1 rIL_h1 810 40 3 7827581 445074489 = (7827581, 445074489) := by decide +kernel
private theorem hPK_h1_7 : pluckerChunk 173 55 55 26 228 20 28 cML_h1 rIL_h1 810 3 0 7827581 445074489 = (7827581, 445074489) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 173 55 55 26 228 20 = (7827581, 445074489) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 55 + 228 = 40 + 243 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 243 = 40 + 203 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 203 = 40 + 163 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 163 = 40 + 123 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 123 = 40 + 83 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 83 = 40 + 43 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  rw [show 43 = 40 + 3 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_6]
  exact hPK_h1_7
private theorem row_h1_ok : rowCheck win2.lo win2.hi 2 (win2.h1) = true := by
  change rowCheck 1081 1200 2 ⟨127, 173, 55, 55, 26, 20, 167⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win2_ok : windowCheck win2 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
