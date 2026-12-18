import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win10.o0: S=106, D=144, w=45, t=45, u=20, g=0, A=51523
private def cML_o0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 356, 375, 393, 410, 426, 441, 455, 468, 480, 491, 501, 510, 518, 525, 531, 536, 540, 543, 545]
private def rIL_o0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342, 361, 380, 400, 420, 441, 462, 484, 506, 529]
private theorem hMF_o0 : cFastB 45 45 20 189 45 45 = 546 := by decide +kernel
private theorem hsB_o0 : Nat.sqrt 546 = 23 := by decide +kernel
private theorem hML_o0 : buildCMid 45 45 20 189 (nmin (144 + 1) 45) 0 = cML_o0 := by decide +kernel
private theorem hRL_o0 : buildRInf 0 546 200 1 = rIL_o0 := by decide +kernel
private theorem hTS_o0 : triStatsFast 144 45 45 20 = (66885, 5542810, 1934380) := by decide +kernel
private theorem hTR_o0_0 : triRankChunk 106 45 45 20 80 65 0 = 595365 := by decide +kernel
private theorem hTR_o0_1 : triRankChunk 106 45 45 20 65 0 595365 = 2076855 := by decide +kernel
private theorem hTR_o0 : triRankFastB 106 144 45 45 20 = 2076855 := by
  apply triRankFastB_of_chunk
  rw [show 144 + 1 = 80 + 65 by decide, triRankChunk_add, Nat.zero_add, hTR_o0_0]
  exact hTR_o0_1
private theorem hPK_o0_0 : pluckerChunk 144 45 45 20 189 0 23 cML_o0 rIL_o0 546 40 194 0 0 = (752451, 3028800) := by decide +kernel
private theorem hPK_o0_1 : pluckerChunk 144 45 45 20 189 0 23 cML_o0 rIL_o0 546 40 154 752451 3028800 = (3088442, 35169181) := by decide +kernel
private theorem hPK_o0_2 : pluckerChunk 144 45 45 20 189 0 23 cML_o0 rIL_o0 546 40 114 3088442 35169181 = (4707947, 110260201) := by decide +kernel
private theorem hPK_o0_3 : pluckerChunk 144 45 45 20 189 0 23 cML_o0 rIL_o0 546 40 74 4707947 110260201 = (5455863, 173138167) := by decide +kernel
private theorem hPK_o0_4 : pluckerChunk 144 45 45 20 189 0 23 cML_o0 rIL_o0 546 40 34 5455863 173138167 = (5541973, 183079846) := by decide +kernel
private theorem hPK_o0_5 : pluckerChunk 144 45 45 20 189 0 23 cML_o0 rIL_o0 546 34 0 5541973 183079846 = (5541973, 183079846) := by decide +kernel
private theorem hPK_o0 : pluckerUGFast 144 45 45 20 189 0 = (5541973, 183079846) := by
  apply pluckerUGFast_of_chunk hMF_o0 hsB_o0 hML_o0 hRL_o0
  rw [show 45 + 189 = 40 + 194 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_0]
  rw [show 194 = 40 + 154 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_1]
  rw [show 154 = 40 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_2]
  rw [show 114 = 40 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_3]
  rw [show 74 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_4]
  exact hPK_o0_5
private theorem row_o0_ok : rowCheck win10.lo win10.hi 1 (win10.ones 0) = true := by
  change rowCheck 2801 2940 1 ⟨106, 144, 45, 45, 20, 0, 51523⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win10.o1: S=117, D=159, w=51, t=51, u=23, g=1, A=42887
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 443, 465, 486, 506, 525, 543, 560, 576, 591, 605, 618, 630, 641, 651, 660, 668, 675, 681, 686, 690, 693, 695]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673]
private theorem hMF_o1 : cFastB 51 51 23 210 51 51 = 696 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 696 = 26 := by decide +kernel
private theorem hML_o1 : buildCMid 51 51 23 210 (nmin (159 + 1) 51) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 696 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 159 51 51 23 = (93612, 8594672, 3072224) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 117 51 51 23 80 80 0 = 691589 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 117 51 51 23 80 0 691589 = 3189501 := by decide +kernel
private theorem hTR_o1 : triRankFastB 117 159 51 51 23 = 3189501 := by
  apply triRankFastB_of_chunk
  rw [show 159 + 1 = 80 + 80 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  exact hTR_o1_1
private theorem hPK_o1_0 : pluckerChunk 159 51 51 23 210 1 26 cML_o1 rIL_o1 696 40 221 0 0 = (835751, 4195497) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 159 51 51 23 210 1 26 cML_o1 rIL_o1 696 40 181 835751 4195497 = (4042671, 45718643) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 159 51 51 23 210 1 26 cML_o1 rIL_o1 696 40 141 4042671 45718643 = (6555914, 152844352) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 159 51 51 23 210 1 26 cML_o1 rIL_o1 696 40 101 6555914 152844352 = (7959075, 266672336) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 159 51 51 23 210 1 26 cML_o1 rIL_o1 696 40 61 7959075 266672336 = (8331185, 309812583) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 159 51 51 23 210 1 26 cML_o1 rIL_o1 696 40 21 8331185 309812583 = (8333239, 310118024) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 159 51 51 23 210 1 26 cML_o1 rIL_o1 696 21 0 8333239 310118024 = (8333239, 310118024) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 159 51 51 23 210 1 = (8333239, 310118024) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 51 + 210 = 40 + 221 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 221 = 40 + 181 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 181 = 40 + 141 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 141 = 40 + 101 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 101 = 40 + 61 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 61 = 40 + 21 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win10.lo win10.hi 1 (win10.ones 1) = true := by
  change rowCheck 2801 2940 1 ⟨117, 159, 51, 51, 23, 1, 42887⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win10.o2: S=130, D=177, w=56, t=56, u=25, g=2, A=23175
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 532, 556, 579, 601, 622, 642, 661, 679, 696, 712, 727, 741, 754, 766, 777, 787, 796, 804, 811, 817, 822, 826, 829, 831]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803]
private theorem hMF_o2 : cFastB 56 56 25 233 56 56 = 832 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 832 = 28 := by decide +kernel
private theorem hML_o2 : buildCMid 56 56 25 233 (nmin (177 + 1) 56) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 832 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 177 56 56 25 = (124800, 12733136, 4497922) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 130 56 56 25 80 98 0 = 724354 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 130 56 56 25 80 18 724354 = 4586567 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 130 56 56 25 18 0 4586567 = 4720232 := by decide +kernel
private theorem hTR_o2 : triRankFastB 130 177 56 56 25 = 4720232 := by
  apply triRankFastB_of_chunk
  rw [show 177 + 1 = 80 + 98 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 98 = 80 + 18 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 177 56 56 25 233 2 28 cML_o2 rIL_o2 832 40 249 0 0 = (936901, 5635411) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 177 56 56 25 233 2 28 cML_o2 rIL_o2 832 40 209 936901 5635411 = (5066767, 58620313) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 177 56 56 25 233 2 28 cML_o2 rIL_o2 832 40 169 5066767 58620313 = (8683651, 203545002) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 177 56 56 25 233 2 28 cML_o2 rIL_o2 832 40 129 8683651 203545002 = (10981491, 384557802) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 177 56 56 25 233 2 28 cML_o2 rIL_o2 832 40 89 10981491 384557802 = (11961919, 498385386) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 177 56 56 25 233 2 28 cML_o2 rIL_o2 832 40 49 11961919 498385386 = (12055145, 512177370) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 177 56 56 25 233 2 28 cML_o2 rIL_o2 832 40 9 12055145 512177370 = (12055145, 512177370) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 177 56 56 25 233 2 28 cML_o2 rIL_o2 832 9 0 12055145 512177370 = (12055145, 512177370) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 177 56 56 25 233 2 = (12055145, 512177370) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 56 + 233 = 40 + 249 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 249 = 40 + 209 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 209 = 40 + 169 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 169 = 40 + 129 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 129 = 40 + 89 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 89 = 40 + 49 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 49 = 40 + 9 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  exact hPK_o2_7
private theorem row_o2_ok : rowCheck win10.lo win10.hi 1 (win10.ones 2) = true := by
  change rowCheck 2801 2940 1 ⟨130, 177, 56, 56, 25, 2, 23175⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win10.o3: S=144, D=196, w=62, t=61, u=29, g=3, A=6590
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 614, 642, 669, 695, 720, 744, 767, 789, 810, 830, 849, 867, 884, 900, 915, 929, 942, 954, 965, 975, 984, 992, 999, 1005, 1010, 1014, 1017]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006]
private theorem hMF_o3 : cFastB 62 61 29 258 61 62 = 1019 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 1019 = 31 := by decide +kernel
private theorem hML_o3 : buildCMid 62 61 29 258 (nmin (196 + 1) 61) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 1019 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 196 62 61 29 = (169185, 19113110, 6774930) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 144 62 61 29 80 117 0 = 794052 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 144 62 61 29 80 37 794052 = 6028108 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 144 62 61 29 37 0 6028108 = 7087088 := by decide +kernel
private theorem hTR_o3 : triRankFastB 144 196 62 61 29 = 7087088 := by
  apply triRankFastB_of_chunk
  rw [show 196 + 1 = 80 + 117 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 117 = 80 + 37 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 196 62 61 29 258 3 31 cML_o3 rIL_o3 1019 40 280 0 0 = (1044001, 7319114) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 196 62 61 29 258 3 31 cML_o3 rIL_o3 1019 40 240 1044001 7319114 = (6295381, 73610493) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 196 62 61 29 258 3 31 cML_o3 rIL_o3 1019 40 200 6295381 73610493 = (11539095, 264754563) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 196 62 61 29 258 3 31 cML_o3 rIL_o3 1019 40 160 11539095 264754563 = (15191235, 537652723) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 196 62 61 29 258 3 31 cML_o3 rIL_o3 1019 40 120 15191235 537652723 = (17213120, 766829803) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 196 62 61 29 258 3 31 cML_o3 rIL_o3 1019 40 80 17213120 766829803 = (17760300, 848171483) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 196 62 61 29 258 3 31 cML_o3 rIL_o3 1019 40 40 17760300 848171483 = (17766095, 849226998) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 196 62 61 29 258 3 31 cML_o3 rIL_o3 1019 40 0 17766095 849226998 = (17766095, 849226998) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 196 62 61 29 258 3 = (17766095, 849226998) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 62 + 258 = 40 + 280 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 280 = 40 + 240 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 240 = 40 + 200 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 200 = 40 + 160 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 160 = 40 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 120 = 40 + 80 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 80 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  exact hPK_o3_7
private theorem row_o3_ok : rowCheck win10.lo win10.hi 1 (win10.ones 3) = true := by
  change rowCheck 2801 2940 1 ⟨144, 196, 62, 61, 29, 3, 6590⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win10.o4: S=150, D=204, w=66, t=66, u=31, g=4, A=102212
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 624, 656, 687, 717, 746, 774, 801, 827, 852, 876, 899, 921, 942, 962, 981, 999, 1016, 1032, 1047, 1061, 1074, 1086, 1097, 1107, 1116, 1124, 1131, 1137, 1142, 1146, 1149, 1151]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126]
private theorem hMF_o4 : cFastB 66 66 31 270 66 66 = 1152 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1152 = 33 := by decide +kernel
private theorem hML_o4 : buildCMid 66 66 31 270 (nmin (204 + 1) 66) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1152 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 204 66 66 31 = (198144, 23368800, 8449024) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 150 66 66 31 80 125 0 = 883101 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 150 66 66 31 80 45 883101 = 6787511 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 150 66 66 31 45 0 6787511 = 8617251 := by decide +kernel
private theorem hTR_o4 : triRankFastB 150 204 66 66 31 = 8617251 := by
  apply triRankFastB_of_chunk
  rw [show 204 + 1 = 80 + 125 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 125 = 80 + 45 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 204 66 66 31 270 4 33 cML_o4 rIL_o4 1152 40 296 0 0 = (1085651, 8695188) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 204 66 66 31 270 4 33 cML_o4 rIL_o4 1152 40 256 1085651 8695188 = (6892907, 84443112) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 204 66 66 31 270 4 33 cML_o4 rIL_o4 1152 40 216 6892907 84443112 = (13176637, 303564420) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 204 66 66 31 270 4 33 cML_o4 rIL_o4 1152 40 176 13176637 303564420 = (17685397, 630912900) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 204 66 66 31 270 4 33 cML_o4 rIL_o4 1152 40 136 17685397 630912900 = (20350957, 928203780) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 204 66 66 31 270 4 33 cML_o4 rIL_o4 1152 40 96 20350957 928203780 = (21267272, 1063819679) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 204 66 66 31 270 4 33 cML_o4 rIL_o4 1152 40 56 21267272 1063819679 = (21308287, 1071224588) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 204 66 66 31 270 4 33 cML_o4 rIL_o4 1152 40 16 21308287 1071224588 = (21308287, 1071224588) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 204 66 66 31 270 4 33 cML_o4 rIL_o4 1152 16 0 21308287 1071224588 = (21308287, 1071224588) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 204 66 66 31 270 4 = (21308287, 1071224588) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 66 + 270 = 40 + 296 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 296 = 40 + 256 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 256 = 40 + 216 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 216 = 40 + 176 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 176 = 40 + 136 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 136 = 40 + 96 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 96 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  exact hPK_o4_8
private theorem row_o4_ok : rowCheck win10.lo win10.hi 1 (win10.ones 4) = true := by
  change rowCheck 2801 2940 1 ⟨150, 204, 66, 66, 31, 4, 102212⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win10.o5: S=162, D=221, w=72, t=72, u=32, g=5, A=39004
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 726, 759, 792, 825, 857, 888, 918, 947, 975, 1002, 1028, 1053, 1077, 1100, 1122, 1143, 1163, 1182, 1200, 1217, 1233, 1248, 1262, 1275, 1287, 1298, 1308, 1317, 1325, 1332, 1338, 1343, 1347, 1350, 1352]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324]
private theorem hMF_o5 : cFastB 72 72 32 293 72 72 = 1353 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1353 = 36 := by decide +kernel
private theorem hML_o5 : buildCMid 72 72 32 293 (nmin (221 + 1) 72) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1353 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 221 72 72 32 = (251658, 32182007, 11661100) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 162 72 72 32 80 142 0 = 942617 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 162 72 72 32 80 62 942617 = 7581342 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 162 72 72 32 62 0 7581342 = 11751596 := by decide +kernel
private theorem hTR_o5 : triRankFastB 162 221 72 72 32 = 11751596 := by
  apply triRankFastB_of_chunk
  rw [show 221 + 1 = 80 + 142 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 142 = 80 + 62 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 221 72 72 32 293 5 36 cML_o5 rIL_o5 1353 40 325 0 0 = (1180851, 10635063) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 221 72 72 32 293 5 36 cML_o5 rIL_o5 1353 40 285 1180851 10635063 = (7916851, 100948063) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 221 72 72 32 293 5 36 cML_o5 rIL_o5 1353 40 245 7916851 100948063 = (16222888, 367126051) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 221 72 72 32 293 5 36 cML_o5 rIL_o5 1353 40 205 16222888 367126051 = (22511884, 797986165) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 221 72 72 32 293 5 36 cML_o5 rIL_o5 1353 40 165 22511884 797986165 = (26636544, 1242710505) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 221 72 72 32 293 5 36 cML_o5 rIL_o5 1353 40 125 26636544 1242710505 = (28612295, 1530827666) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 221 72 72 32 293 5 36 cML_o5 rIL_o5 1353 40 85 28612295 1530827666 = (28952405, 1592067979) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 221 72 72 32 293 5 36 cML_o5 rIL_o5 1353 40 45 28952405 1592067979 = (28952405, 1592067979) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 221 72 72 32 293 5 36 cML_o5 rIL_o5 1353 40 5 28952405 1592067979 = (28952405, 1592067979) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 221 72 72 32 293 5 36 cML_o5 rIL_o5 1353 5 0 28952405 1592067979 = (28952405, 1592067979) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 221 72 72 32 293 5 = (28952405, 1592067979) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 72 + 293 = 40 + 325 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 325 = 40 + 285 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 285 = 40 + 245 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 245 = 40 + 205 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 205 = 40 + 165 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 165 = 40 + 125 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 125 = 40 + 85 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 85 = 40 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 45 = 40 + 5 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  exact hPK_o5_9
private theorem row_o5_ok : rowCheck win10.lo win10.hi 1 (win10.ones 5) = true := by
  change rowCheck 2801 2940 1 ⟨162, 221, 72, 72, 32, 5, 39004⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win10.o6: S=192, D=266, w=90, t=89, u=39, g=6, A=30093
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 860, 900, 940, 980, 1020, 1060, 1100, 1140, 1180, 1220, 1260, 1300, 1339, 1377, 1414, 1450, 1485, 1519, 1552, 1584, 1615, 1645, 1674, 1702, 1729, 1755, 1780, 1804, 1827, 1849, 1870, 1890, 1909, 1927, 1944, 1960, 1975, 1989, 2002, 2014, 2025, 2035, 2044, 2052, 2059, 2065, 2070, 2074, 2077]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659, 1701, 1743, 1786, 1829, 1873, 1917, 1962, 2007, 2053]
private theorem hMF_o6 : cFastB 90 89 39 356 89 90 = 2079 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 2079 = 45 := by decide +kernel
private theorem hML_o6 : buildCMid 90 89 39 356 (nmin (266 + 1) 89) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 2079 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 266 90 89 39 = (461583, 71399334, 26655390) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 192 90 89 39 80 187 0 = 1133467 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 192 90 89 39 80 107 1133467 = 9427868 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 192 90 89 39 80 27 9427868 = 24192656 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 192 90 89 39 27 0 24192656 = 24822971 := by decide +kernel
private theorem hTR_o6 : triRankFastB 192 266 90 89 39 = 24822971 := by
  apply triRankFastB_of_chunk
  rw [show 266 + 1 = 80 + 187 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 187 = 80 + 107 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 107 = 80 + 27 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  exact hTR_o6_3
private theorem hPK_o6_0 : pluckerChunk 266 90 89 39 356 6 45 cML_o6 rIL_o6 2079 40 406 0 0 = (1442651, 14426830) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 266 90 89 39 356 6 45 cML_o6 rIL_o6 2079 40 366 1442651 14426830 = (10108591, 135606320) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 266 90 89 39 356 6 45 cML_o6 rIL_o6 2079 40 326 10108591 135606320 = (26250284, 513612826) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 266 90 89 39 356 6 45 cML_o6 rIL_o6 2079 40 286 26250284 513612826 = (40320594, 1247091209) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 266 90 89 39 356 6 45 cML_o6 rIL_o6 2079 40 246 40320594 1247091209 = (51152772, 2227876421) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 266 90 89 39 356 6 45 cML_o6 rIL_o6 2079 40 206 51152772 2227876421 = (58658552, 3203647021) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 266 90 89 39 356 6 45 cML_o6 rIL_o6 2079 40 166 58658552 3203647021 = (62846567, 3909940027) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 266 90 89 39 356 6 45 cML_o6 rIL_o6 2079 40 126 62846567 3909940027 = (64159857, 4179890561) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 266 90 89 39 356 6 45 cML_o6 rIL_o6 2079 40 86 64159857 4179890561 = (64214552, 4193042341) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 266 90 89 39 356 6 45 cML_o6 rIL_o6 2079 40 46 64214552 4193042341 = (64214552, 4193042341) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 266 90 89 39 356 6 45 cML_o6 rIL_o6 2079 40 6 64214552 4193042341 = (64214552, 4193042341) := by decide +kernel
private theorem hPK_o6_11 : pluckerChunk 266 90 89 39 356 6 45 cML_o6 rIL_o6 2079 6 0 64214552 4193042341 = (64214552, 4193042341) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 266 90 89 39 356 6 = (64214552, 4193042341) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 90 + 356 = 40 + 406 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 406 = 40 + 366 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 366 = 40 + 326 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 326 = 40 + 286 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 286 = 40 + 246 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 246 = 40 + 206 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 206 = 40 + 166 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 166 = 40 + 126 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 126 = 40 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 86 = 40 + 46 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  rw [show 46 = 40 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_10]
  exact hPK_o6_11
private theorem row_o6_ok : rowCheck win10.lo win10.hi 1 (win10.ones 6) = true := by
  change rowCheck 2801 2940 1 ⟨192, 266, 90, 89, 39, 6, 30093⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win10.o7: S=213, D=287, w=92, t=92, u=41, g=7, A=1960
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 945, 987, 1029, 1071, 1113, 1155, 1197, 1239, 1281, 1323, 1364, 1404, 1443, 1481, 1518, 1554, 1589, 1623, 1656, 1688, 1719, 1749, 1778, 1806, 1833, 1859, 1884, 1908, 1931, 1953, 1974, 1994, 2013, 2031, 2048, 2064, 2079, 2093, 2106, 2118, 2129, 2139, 2148, 2156, 2163, 2169, 2174, 2178, 2181, 2183]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852, 1896, 1941, 1986, 2032, 2078, 2125, 2172]
private theorem hMF_o7 : cFastB 92 92 41 379 92 92 = 2184 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 2184 = 46 := by decide +kernel
private theorem hML_o7 : buildCMid 92 92 41 379 (nmin (287 + 1) 92) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 2184 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 287 92 92 41 = (528528, 87593506, 31347778) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 213 92 92 41 80 208 0 = 1237952 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 213 92 92 41 80 128 1237952 = 9988675 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 213 92 92 41 80 48 9988675 = 29575245 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 213 92 92 41 48 0 29575245 = 33049779 := by decide +kernel
private theorem hTR_o7 : triRankFastB 213 287 92 92 41 = 33049779 := by
  apply triRankFastB_of_chunk
  rw [show 287 + 1 = 80 + 208 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 208 = 80 + 128 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 128 = 80 + 48 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 287 92 92 41 379 7 46 cML_o7 rIL_o7 2184 40 431 0 0 = (1561651, 17175261) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 287 92 92 41 379 7 46 cML_o7 rIL_o7 2184 40 391 1561651 17175261 = (11010591, 158612691) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 287 92 92 41 379 7 46 cML_o7 rIL_o7 2184 40 351 11010591 158612691 = (29441354, 597578696) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 287 92 92 41 379 7 46 cML_o7 rIL_o7 2184 40 311 29441354 597578696 = (45976802, 1459598993) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 287 92 92 41 379 7 46 cML_o7 rIL_o7 2184 40 271 45976802 1459598993 = (59121407, 2649125775) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 287 92 92 41 379 7 46 cML_o7 rIL_o7 2184 40 231 59121407 2649125775 = (68771647, 3904798575) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 287 92 92 41 379 7 46 cML_o7 rIL_o7 2184 40 191 68771647 3904798575 = (74927487, 4947069775) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 287 92 92 41 379 7 46 cML_o7 rIL_o7 2184 40 151 74927487 4947069775 = (77702551, 5522132566) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 287 92 92 41 379 7 46 cML_o7 rIL_o7 2184 40 111 77702551 5522132566 = (78165341, 5634418866) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 287 92 92 41 379 7 46 cML_o7 rIL_o7 2184 40 71 78165341 5634418866 = (78165341, 5634418866) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 287 92 92 41 379 7 46 cML_o7 rIL_o7 2184 40 31 78165341 5634418866 = (78165341, 5634418866) := by decide +kernel
private theorem hPK_o7_11 : pluckerChunk 287 92 92 41 379 7 46 cML_o7 rIL_o7 2184 31 0 78165341 5634418866 = (78165341, 5634418866) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 287 92 92 41 379 7 = (78165341, 5634418866) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 92 + 379 = 40 + 431 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 431 = 40 + 391 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 391 = 40 + 351 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 351 = 40 + 311 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 311 = 40 + 271 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 271 = 40 + 231 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 231 = 40 + 191 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 191 = 40 + 151 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 151 = 40 + 111 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 111 = 40 + 71 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  rw [show 71 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_10]
  exact hPK_o7_11
private theorem row_o7_ok : rowCheck win10.lo win10.hi 1 (win10.ones 7) = true := by
  change rowCheck 2801 2940 1 ⟨213, 287, 92, 92, 41, 7, 1960⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win10.o8: S=210, D=284, w=90, t=90, u=40, g=8, A=3662
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 902, 943, 984, 1025, 1066, 1107, 1148, 1189, 1230, 1271, 1311, 1350, 1388, 1425, 1461, 1496, 1530, 1563, 1595, 1626, 1656, 1685, 1713, 1740, 1766, 1791, 1815, 1838, 1860, 1881, 1901, 1920, 1938, 1955, 1971, 1986, 2000, 2013, 2025, 2036, 2046, 2055, 2063, 2070, 2076, 2081, 2085, 2088, 2090]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054]
private theorem hMF_o8 : cFastB 90 90 40 374 90 90 = 2091 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 2091 = 45 := by decide +kernel
private theorem hML_o8 : buildCMid 90 90 40 374 (nmin (284 + 1) 90) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 2091 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 284 90 90 40 = (501840, 82179785, 29118610) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 210 90 90 40 80 205 0 = 1140903 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 210 90 90 40 80 125 1140903 = 9483029 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 210 90 90 40 80 45 9483029 = 27982865 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 210 90 90 40 45 0 27982865 = 30849585 := by decide +kernel
private theorem hTR_o8 : triRankFastB 210 284 90 90 40 = 30849585 := by
  apply triRankFastB_of_chunk
  rw [show 284 + 1 = 80 + 205 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 205 = 80 + 125 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 125 = 80 + 45 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 284 90 90 40 374 8 45 cML_o8 rIL_o8 2091 40 424 0 0 = (1537851, 18451956) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 284 90 90 40 374 8 45 cML_o8 rIL_o8 2091 40 384 1537851 18451956 = (10830191, 166863326) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 284 90 90 40 374 8 45 cML_o8 rIL_o8 2091 40 344 10830191 166863326 = (28319813, 618251118) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 284 90 90 40 374 8 45 cML_o8 rIL_o8 2091 40 304 28319813 618251118 = (43652407, 1477483732) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 284 90 90 40 374 8 45 cML_o8 rIL_o8 2091 40 264 43652407 1477483732 = (55698907, 2621256592) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 284 90 90 40 374 8 45 cML_o8 rIL_o8 2091 40 224 55698907 2621256592 = (64399807, 3791981452) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 284 90 90 40 374 8 45 cML_o8 rIL_o8 2091 40 184 64399807 3791981452 = (69755123, 4722013448) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 284 90 90 40 374 8 45 cML_o8 rIL_o8 2091 40 144 69755123 4722013448 = (71933018, 5182291164) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 284 90 90 40 374 8 45 cML_o8 rIL_o8 2091 40 104 71933018 5182291164 = (72184370, 5244150051) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 284 90 90 40 374 8 45 cML_o8 rIL_o8 2091 40 64 72184370 5244150051 = (72184370, 5244150051) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 284 90 90 40 374 8 45 cML_o8 rIL_o8 2091 40 24 72184370 5244150051 = (72184370, 5244150051) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 284 90 90 40 374 8 45 cML_o8 rIL_o8 2091 24 0 72184370 5244150051 = (72184370, 5244150051) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 284 90 90 40 374 8 = (72184370, 5244150051) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 90 + 374 = 40 + 424 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 424 = 40 + 384 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 384 = 40 + 344 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 344 = 40 + 304 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 304 = 40 + 264 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 264 = 40 + 224 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 224 = 40 + 184 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 184 = 40 + 144 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 144 = 40 + 104 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 104 = 40 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 64 = 40 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  exact hPK_o8_11
private theorem row_o8_ok : rowCheck win10.lo win10.hi 1 (win10.ones 8) = true := by
  change rowCheck 2801 2940 1 ⟨210, 284, 90, 90, 40, 8, 3662⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win10.o9: S=170, D=235, w=76, t=76, u=31, g=1, A=772
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 624, 656, 688, 720, 752, 784, 816, 848, 880, 912, 944, 976, 1007, 1037, 1066, 1094, 1121, 1147, 1172, 1196, 1219, 1241, 1262, 1282, 1301, 1319, 1336, 1352, 1367, 1381, 1394, 1406, 1417, 1427, 1436, 1444, 1451, 1457, 1462, 1466, 1469, 1471]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222, 1257, 1293, 1329, 1366, 1403, 1441]
private theorem hMF_o9 : cFastB 76 76 31 311 76 76 = 1472 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1472 = 38 := by decide +kernel
private theorem hML_o9 : buildCMid 76 76 31 311 (nmin (235 + 1) 76) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1472 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 235 76 76 31 = (291456, 39591280, 14127680) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 170 76 76 31 80 156 0 = 872515 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 170 76 76 31 80 76 872515 = 7505691 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 170 76 76 31 76 0 7505691 = 14046891 := by decide +kernel
private theorem hTR_o9 : triRankFastB 170 235 76 76 31 = 14046891 := by
  apply triRankFastB_of_chunk
  rw [show 235 + 1 = 80 + 156 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 156 = 80 + 76 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 235 76 76 31 311 1 38 cML_o9 rIL_o9 1472 40 347 0 0 = (1287951, 6444261) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 235 76 76 31 311 1 38 cML_o9 rIL_o9 1472 40 307 1287951 6444261 = (8814511, 75296674) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 235 76 76 31 311 1 38 cML_o9 rIL_o9 1472 40 267 8814511 75296674 = (19113434, 311996581) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 235 76 76 31 311 1 38 cML_o9 rIL_o9 1472 40 227 19113434 311996581 = (27476158, 771138792) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 235 76 76 31 311 1 38 cML_o9 rIL_o9 1472 40 187 27476158 771138792 = (33500358, 1337899792) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 235 76 76 31 311 1 38 cML_o9 rIL_o9 1472 40 147 33500358 1337899792 = (37169424, 1826069488) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 235 76 76 31 311 1 38 cML_o9 rIL_o9 1472 40 107 37169424 1826069488 = (38599814, 2069451645) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 235 76 76 31 311 1 38 cML_o9 rIL_o9 1472 40 67 38599814 2069451645 = (38725009, 2094927413) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 235 76 76 31 311 1 38 cML_o9 rIL_o9 1472 40 27 38725009 2094927413 = (38725009, 2094927413) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 235 76 76 31 311 1 38 cML_o9 rIL_o9 1472 27 0 38725009 2094927413 = (38725009, 2094927413) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 235 76 76 31 311 1 = (38725009, 2094927413) := by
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
private theorem row_o9_ok : rowCheck win10.lo win10.hi 1 (win10.ones 9) = true := by
  change rowCheck 2801 2940 1 ⟨170, 235, 76, 76, 31, 1, 772⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win10.h0: S=37, D=50, w=15, t=15, u=7, g=1, A=81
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
private theorem row_h0_ok : rowCheck win10.lo win10.hi 2 (win10.h0) = true := by
  change rowCheck 2801 2940 2 ⟨37, 50, 15, 15, 7, 1, 81⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win10.h1: S=118, D=160, w=51, t=50, u=25, g=16, A=169
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 402, 426, 449, 471, 492, 512, 531, 549, 566, 582, 597, 611, 624, 636, 647, 657, 666, 674, 681, 687, 692, 696, 699]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553, 584, 616, 648, 681]
private theorem hMF_h1 : cFastB 51 50 25 211 50 51 = 701 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 701 = 26 := by decide +kernel
private theorem hML_h1 : buildCMid 51 50 25 211 (nmin (160 + 1) 50) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 16 701 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 160 51 50 25 = (95011, 8769830, 3130575) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 118 51 50 25 80 81 0 = 696304 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 118 51 50 25 80 1 696304 = 3278634 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 118 51 50 25 1 0 3278634 = 3278752 := by decide +kernel
private theorem hTR_h1 : triRankFastB 118 160 51 50 25 = 3278752 := by
  apply triRankFastB_of_chunk
  rw [show 160 + 1 = 80 + 81 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  rw [show 81 = 80 + 1 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_1]
  exact hTR_h1_2
private theorem hPK_h1_0 : pluckerChunk 160 51 50 25 211 16 26 cML_h1 rIL_h1 701 40 222 0 0 = (752451, 15068016) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 160 51 50 25 211 16 26 cML_h1 rIL_h1 701 40 182 752451 15068016 = (3488802, 102570846) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 160 51 50 25 211 16 26 cML_h1 rIL_h1 701 40 142 3488802 102570846 = (5318502, 228146406) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 160 51 50 25 211 16 26 cML_h1 rIL_h1 701 40 102 5318502 228146406 = (6030698, 303714061) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 160 51 50 25 211 16 26 cML_h1 rIL_h1 701 40 62 6030698 303714061 = (6058970, 307637085) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 160 51 50 25 211 16 26 cML_h1 rIL_h1 701 40 22 6058970 307637085 = (6058970, 307637085) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 160 51 50 25 211 16 26 cML_h1 rIL_h1 701 22 0 6058970 307637085 = (6058970, 307637085) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 160 51 50 25 211 16 = (6058970, 307637085) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 51 + 211 = 40 + 222 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 222 = 40 + 182 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 182 = 40 + 142 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 142 = 40 + 102 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 102 = 40 + 62 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 62 = 40 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  exact hPK_h1_6
private theorem row_h1_ok : rowCheck win10.lo win10.hi 2 (win10.h1) = true := by
  change rowCheck 2801 2940 2 ⟨118, 160, 51, 50, 25, 16, 169⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win10_ok : windowCheck win10 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
