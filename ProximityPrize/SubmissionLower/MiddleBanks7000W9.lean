import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win9.o0: S=105, D=143, w=44, t=44, u=21, g=0, A=84253
private def cML_o0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 318, 338, 357, 375, 392, 408, 423, 437, 450, 462, 473, 483, 492, 500, 507, 513, 518, 522, 525, 527]
private def rIL_o0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342, 361, 380, 400, 420, 441, 462, 484, 506]
private theorem hMF_o0 : cFastB 44 44 21 187 44 44 = 528 := by decide +kernel
private theorem hsB_o0 : Nat.sqrt 528 = 22 := by decide +kernel
private theorem hML_o0 : buildCMid 44 44 21 187 (nmin (143 + 1) 44) 0 = cML_o0 := by decide +kernel
private theorem hRL_o0 : buildRInf 0 528 200 1 = rIL_o0 := by decide +kernel
private theorem hTS_o0 : triStatsFast 143 44 44 21 = (64416, 5291044, 1830906) := by decide +kernel
private theorem hTR_o0_0 : triRankChunk 105 44 44 21 80 64 0 = 570692 := by decide +kernel
private theorem hTR_o0_1 : triRankChunk 105 44 44 21 64 0 570692 = 1979972 := by decide +kernel
private theorem hTR_o0 : triRankFastB 105 143 44 44 21 = 1979972 := by
  apply triRankFastB_of_chunk
  rw [show 143 + 1 = 80 + 64 by decide, triRankChunk_add, Nat.zero_add, hTR_o0_0]
  exact hTR_o0_1
private theorem hPK_o0_0 : pluckerChunk 143 44 44 21 187 0 22 cML_o0 rIL_o0 528 40 191 0 0 = (746501, 3005161) := by decide +kernel
private theorem hPK_o0_1 : pluckerChunk 143 44 44 21 187 0 22 cML_o0 rIL_o0 528 40 151 746501 3005161 = (2994330, 34758810) := by decide +kernel
private theorem hPK_o0_2 : pluckerChunk 143 44 44 21 187 0 22 cML_o0 rIL_o0 528 40 111 2994330 34758810 = (4528480, 107369584) := by decide +kernel
private theorem hPK_o0_3 : pluckerChunk 143 44 44 21 187 0 22 cML_o0 rIL_o0 528 40 71 4528480 107369584 = (5220120, 166090352) := by decide +kernel
private theorem hPK_o0_4 : pluckerChunk 143 44 44 21 187 0 22 cML_o0 rIL_o0 528 40 31 5220120 166090352 = (5291044, 174314180) := by decide +kernel
private theorem hPK_o0_5 : pluckerChunk 143 44 44 21 187 0 22 cML_o0 rIL_o0 528 31 0 5291044 174314180 = (5291044, 174314180) := by decide +kernel
private theorem hPK_o0 : pluckerUGFast 143 44 44 21 187 0 = (5291044, 174314180) := by
  apply pluckerUGFast_of_chunk hMF_o0 hsB_o0 hML_o0 hRL_o0
  rw [show 44 + 187 = 40 + 191 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_0]
  rw [show 191 = 40 + 151 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_1]
  rw [show 151 = 40 + 111 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_2]
  rw [show 111 = 40 + 71 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_3]
  rw [show 71 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_4]
  exact hPK_o0_5
private theorem row_o0_ok : rowCheck win9.lo win9.hi 1 (win9.ones 0) = true := by
  change rowCheck 3021 3300 1 ⟨105, 143, 44, 44, 21, 0, 84253⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win9.o1: S=117, D=159, w=51, t=51, u=23, g=1, A=39795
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
private theorem row_o1_ok : rowCheck win9.lo win9.hi 1 (win9.ones 1) = true := by
  change rowCheck 3021 3300 1 ⟨117, 159, 51, 51, 23, 1, 39795⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win9.o2: S=131, D=178, w=57, t=57, u=26, g=2, A=19897
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 539, 564, 588, 611, 633, 654, 674, 693, 711, 728, 744, 759, 773, 786, 798, 809, 819, 828, 836, 843, 849, 854, 858, 861, 863]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861]
private theorem hMF_o2 : cFastB 57 57 26 235 57 57 = 864 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 864 = 29 := by decide +kernel
private theorem hML_o2 : buildCMid 57 57 26 235 (nmin (178 + 1) 57) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 864 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 178 57 57 26 = (130032, 13362768, 4777218) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 131 57 57 26 80 99 0 = 761925 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 131 57 57 26 80 19 761925 = 4802260 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 131 57 57 26 19 0 4802260 = 4958535 := by decide +kernel
private theorem hTR_o2 : triRankFastB 131 178 57 57 26 = 4958535 := by
  apply triRankFastB_of_chunk
  rw [show 178 + 1 = 80 + 99 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 99 = 80 + 19 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 178 57 57 26 235 2 29 cML_o2 rIL_o2 864 40 252 0 0 = (942851, 5670950) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 178 57 57 26 235 2 29 cML_o2 rIL_o2 864 40 212 942851 5670950 = (5205974, 59138141) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 178 57 57 26 235 2 29 cML_o2 rIL_o2 864 40 172 5205974 59138141 = (9018064, 207746536) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 178 57 57 26 235 2 29 cML_o2 rIL_o2 864 40 132 9018064 207746536 = (11463864, 397505496) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 178 57 57 26 235 2 29 cML_o2 rIL_o2 864 40 92 11463864 397505496 = (12539145, 521220468) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 178 57 57 26 235 2 29 cML_o2 rIL_o2 864 40 52 12539145 521220468 = (12656230, 538446969) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 178 57 57 26 235 2 29 cML_o2 rIL_o2 864 40 12 12656230 538446969 = (12656230, 538446969) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 178 57 57 26 235 2 29 cML_o2 rIL_o2 864 12 0 12656230 538446969 = (12656230, 538446969) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 178 57 57 26 235 2 = (12656230, 538446969) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 57 + 235 = 40 + 252 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 252 = 40 + 212 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 212 = 40 + 172 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 172 = 40 + 132 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 132 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  exact hPK_o2_7
private theorem row_o2_ok : rowCheck win9.lo win9.hi 1 (win9.ones 2) = true := by
  change rowCheck 3021 3300 1 ⟨131, 178, 57, 57, 26, 2, 19897⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win9.o3: S=147, D=200, w=63, t=63, u=29, g=3, A=6856
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 644, 672, 699, 725, 750, 774, 797, 819, 840, 860, 879, 897, 914, 930, 945, 959, 972, 984, 995, 1005, 1014, 1022, 1029, 1035, 1040, 1044, 1047, 1049]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038]
private theorem hMF_o3 : cFastB 63 63 29 263 63 63 = 1050 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 1050 = 32 := by decide +kernel
private theorem hML_o3 : buildCMid 63 63 29 263 (nmin (200 + 1) 63) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 1050 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 200 63 63 29 = (177975, 20507725, 7239185) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 147 63 63 29 80 121 0 = 799413 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 147 63 63 29 80 41 799413 = 6211826 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 147 63 63 29 41 0 6211826 = 7618344 := by decide +kernel
private theorem hTR_o3 : triRankFastB 147 200 63 63 29 = 7618344 := by
  apply triRankFastB_of_chunk
  rw [show 200 + 1 = 80 + 121 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 121 = 80 + 41 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 200 63 63 29 263 3 32 cML_o3 rIL_o3 1050 40 286 0 0 = (1067801, 7485070) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 200 63 63 29 263 3 32 cML_o3 rIL_o3 1050 40 246 1067801 7485070 = (6534326, 75530542) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 200 63 63 29 263 3 32 cML_o3 rIL_o3 1050 40 206 6534326 75530542 = (12123636, 274303094) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 200 63 63 29 263 3 32 cML_o3 rIL_o3 1050 40 166 12123636 274303094 = (16081276, 565766354) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 200 63 63 29 263 3 32 cML_o3 rIL_o3 1050 40 126 16081276 565766354 = (18358921, 821881489) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 200 63 63 29 263 3 32 cML_o3 rIL_o3 1050 40 86 18358921 821881489 = (19068961, 927253010) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 200 63 63 29 263 3 32 cML_o3 rIL_o3 1050 40 46 19068961 927253010 = (19087537, 930615582) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 200 63 63 29 263 3 32 cML_o3 rIL_o3 1050 40 6 19087537 930615582 = (19087537, 930615582) := by decide +kernel
private theorem hPK_o3_8 : pluckerChunk 200 63 63 29 263 3 32 cML_o3 rIL_o3 1050 6 0 19087537 930615582 = (19087537, 930615582) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 200 63 63 29 263 3 = (19087537, 930615582) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 63 + 263 = 40 + 286 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 286 = 40 + 246 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 246 = 40 + 206 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 206 = 40 + 166 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 166 = 40 + 126 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 126 = 40 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 86 = 40 + 46 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  rw [show 46 = 40 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_7]
  exact hPK_o3_8
private theorem row_o3_ok : rowCheck win9.lo win9.hi 1 (win9.ones 3) = true := by
  change rowCheck 3021 3300 1 ⟨147, 200, 63, 63, 29, 3, 6856⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win9.o4: S=161, D=219, w=69, t=69, u=32, g=4, A=5756
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 726, 758, 789, 819, 848, 876, 903, 929, 954, 978, 1001, 1023, 1044, 1064, 1083, 1101, 1118, 1134, 1149, 1163, 1176, 1188, 1199, 1209, 1218, 1226, 1233, 1239, 1244, 1248, 1251, 1253]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230]
private theorem hMF_o4 : cFastB 69 69 32 288 69 69 = 1254 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1254 = 35 := by decide +kernel
private theorem hML_o4 : buildCMid 69 69 32 288 (nmin (219 + 1) 69) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1254 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 219 69 69 32 = (232617, 29351960, 10372637) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 161 69 69 32 80 140 0 = 864581 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 161 69 69 32 80 60 864581 = 7100329 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 161 69 69 32 60 0 7100329 = 10902281 := by decide +kernel
private theorem hTR_o4 : triRankFastB 161 219 69 69 32 = 10902281 := by
  apply triRankFastB_of_chunk
  rw [show 219 + 1 = 80 + 140 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 140 = 80 + 60 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 219 69 69 32 288 4 35 cML_o4 rIL_o4 1254 40 317 0 0 = (1174901, 9406773) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 219 69 69 32 288 4 35 cML_o4 rIL_o4 1254 40 277 1174901 9406773 = (7727134, 92234101) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 219 69 69 32 288 4 35 cML_o4 rIL_o4 1254 40 237 7727134 92234101 = (15375792, 340346290) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 219 69 69 32 288 4 35 cML_o4 rIL_o4 1254 40 197 15375792 340346290 = (21131470, 739865144) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 219 69 69 32 288 4 35 cML_o4 rIL_o4 1254 40 157 21131470 739865144 = (24880870, 1147392364) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 219 69 69 32 288 4 35 cML_o4 rIL_o4 1254 40 117 24880870 1147392364 = (26640969, 1405314019) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 219 69 69 32 288 4 35 cML_o4 rIL_o4 1254 40 77 26640969 1405314019 = (26918217, 1455281006) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 219 69 69 32 288 4 35 cML_o4 rIL_o4 1254 40 37 26918217 1455281006 = (26918217, 1455281006) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 219 69 69 32 288 4 35 cML_o4 rIL_o4 1254 37 0 26918217 1455281006 = (26918217, 1455281006) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 219 69 69 32 288 4 = (26918217, 1455281006) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 69 + 288 = 40 + 317 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 317 = 40 + 277 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 277 = 40 + 237 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 237 = 40 + 197 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 197 = 40 + 157 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 157 = 40 + 117 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 117 = 40 + 77 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 77 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  exact hPK_o4_8
private theorem row_o4_ok : rowCheck win9.lo win9.hi 1 (win9.ones 4) = true := by
  change rowCheck 3021 3300 1 ⟨161, 219, 69, 69, 32, 4, 5756⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win9.o5: S=175, D=238, w=76, t=76, u=35, g=5, A=4300
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 738, 774, 810, 846, 882, 917, 951, 984, 1016, 1047, 1077, 1106, 1134, 1161, 1187, 1212, 1236, 1259, 1281, 1302, 1322, 1341, 1359, 1376, 1392, 1407, 1421, 1434, 1446, 1457, 1467, 1476, 1484, 1491, 1497, 1502, 1506, 1509, 1511]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437, 1476]
private theorem hMF_o5 : cFastB 76 76 35 314 76 76 = 1512 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1512 = 38 := by decide +kernel
private theorem hML_o5 : buildCMid 76 76 35 314 (nmin (238 + 1) 76) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1512 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 238 76 76 35 = (303912, 41747202, 14920038) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 175 76 76 35 80 159 0 = 968265 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 175 76 76 35 80 79 968265 = 7996373 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 175 76 76 35 79 0 7996373 = 15442091 := by decide +kernel
private theorem hTR_o5 : triRankFastB 175 238 76 76 35 = 15442091 := by
  apply triRankFastB_of_chunk
  rw [show 238 + 1 = 80 + 159 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 159 = 80 + 79 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 238 76 76 35 314 5 38 cML_o5 rIL_o5 1512 40 350 0 0 = (1282001, 11542676) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 238 76 76 35 314 5 38 cML_o5 rIL_o5 1512 40 310 1282001 11542676 = (8838233, 110489736) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 238 76 76 35 314 5 38 cML_o5 rIL_o5 1512 40 270 8838233 110489736 = (19220988, 411903199) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 238 76 76 35 314 5 38 cML_o5 rIL_o5 1512 40 230 19220988 411903199 = (27437062, 938026095) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 238 76 76 35 314 5 38 cML_o5 rIL_o5 1512 40 190 27437062 938026095 = (33237702, 1538245215) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 238 76 76 35 314 5 38 cML_o5 rIL_o5 1512 40 150 33237702 1538245215 = (36619292, 2019513084) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 238 76 76 35 314 5 38 cML_o5 rIL_o5 1512 40 110 36619292 2019513084 = (37762952, 2224203667) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 238 76 76 35 314 5 38 cML_o5 rIL_o5 1512 40 70 37762952 2224203667 = (37819082, 2236126893) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 238 76 76 35 314 5 38 cML_o5 rIL_o5 1512 40 30 37819082 2236126893 = (37819082, 2236126893) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 238 76 76 35 314 5 38 cML_o5 rIL_o5 1512 30 0 37819082 2236126893 = (37819082, 2236126893) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 238 76 76 35 314 5 = (37819082, 2236126893) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 76 + 314 = 40 + 350 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 350 = 40 + 310 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 310 = 40 + 270 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 270 = 40 + 230 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 230 = 40 + 190 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 190 = 40 + 150 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 150 = 40 + 110 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 110 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  exact hPK_o5_9
private theorem row_o5_ok : rowCheck win9.lo win9.hi 1 (win9.ones 5) = true := by
  change rowCheck 3021 3300 1 ⟨175, 238, 76, 76, 35, 5, 4300⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win9.o6: S=180, D=244, w=79, t=79, u=34, g=6, A=291216
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 735, 770, 805, 840, 875, 910, 945, 980, 1015, 1049, 1082, 1114, 1145, 1175, 1204, 1232, 1259, 1285, 1310, 1334, 1357, 1379, 1400, 1420, 1439, 1457, 1474, 1490, 1505, 1519, 1532, 1544, 1555, 1565, 1574, 1582, 1589, 1595, 1600, 1604, 1607, 1609]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577]
private theorem hMF_o6 : cFastB 79 79 34 323 79 79 = 1610 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1610 = 40 := by decide +kernel
private theorem hML_o6 : buildCMid 79 79 34 323 (nmin (244 + 1) 79) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1610 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 244 79 79 34 = (330855, 46674705, 16778055) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 180 79 79 34 80 165 0 = 1045371 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 180 79 79 34 80 85 1045371 = 8440050 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 180 79 79 34 80 5 8440050 = 17320250 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 180 79 79 34 5 0 17320250 = 17326445 := by decide +kernel
private theorem hTR_o6 : triRankFastB 180 244 79 79 34 = 17326445 := by
  apply triRankFastB_of_chunk
  rw [show 244 + 1 = 80 + 165 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 165 = 80 + 85 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 85 = 80 + 5 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  exact hTR_o6_3
private theorem hPK_o6_0 : pluckerChunk 244 79 79 34 323 6 40 cML_o6 rIL_o6 1610 40 362 0 0 = (1311751, 13121372) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 244 79 79 34 323 6 40 cML_o6 rIL_o6 1610 40 322 1311751 13121372 = (9090556, 122396231) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 244 79 79 34 323 6 40 cML_o6 rIL_o6 1610 40 282 9090556 122396231 = (20450209, 450852717) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 244 79 79 34 323 6 40 cML_o6 rIL_o6 1610 40 242 20450209 450852717 = (29540114, 1026612048) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 244 79 79 34 323 6 40 cML_o6 rIL_o6 1610 40 202 29540114 1026612048 = (36060794, 1696832148) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 244 79 79 34 323 6 40 cML_o6 rIL_o6 1610 40 162 36060794 1696832148 = (40005475, 2256298812) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 244 79 79 34 323 6 40 cML_o6 rIL_o6 1610 40 122 40005475 2256298812 = (41502590, 2524377214) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 244 79 79 34 323 6 40 cML_o6 rIL_o6 1610 40 82 41502590 2524377214 = (41623087, 2550014593) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 244 79 79 34 323 6 40 cML_o6 rIL_o6 1610 40 42 41623087 2550014593 = (41623087, 2550014593) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 244 79 79 34 323 6 40 cML_o6 rIL_o6 1610 40 2 41623087 2550014593 = (41623087, 2550014593) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 244 79 79 34 323 6 40 cML_o6 rIL_o6 1610 2 0 41623087 2550014593 = (41623087, 2550014593) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 244 79 79 34 323 6 = (41623087, 2550014593) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 79 + 323 = 40 + 362 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 362 = 40 + 322 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 322 = 40 + 282 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 282 = 40 + 242 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 242 = 40 + 202 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 202 = 40 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 162 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  exact hPK_o6_10
private theorem row_o6_ok : rowCheck win9.lo win9.hi 1 (win9.ones 6) = true := by
  change rowCheck 3021 3300 1 ⟨180, 244, 79, 79, 34, 6, 291216⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win9.o7: S=193, D=261, w=88, t=88, u=39, g=7, A=48568
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 860, 900, 940, 980, 1020, 1060, 1100, 1140, 1180, 1220, 1259, 1297, 1334, 1370, 1405, 1439, 1472, 1504, 1535, 1565, 1594, 1622, 1649, 1675, 1700, 1724, 1747, 1769, 1790, 1810, 1829, 1847, 1864, 1880, 1895, 1909, 1922, 1934, 1945, 1955, 1964, 1972, 1979, 1985, 1990, 1994, 1997, 1999]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852, 1896, 1941, 1986]
private theorem hMF_o7 : cFastB 88 88 39 349 88 88 = 2000 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 2000 = 44 := by decide +kernel
private theorem hML_o7 : buildCMid 88 88 39 349 (nmin (261 + 1) 88) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 2000 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 261 88 88 39 = (436000, 66148500, 24679120) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 193 88 88 39 80 182 0 = 1311219 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 193 88 88 39 80 102 1311219 = 10054874 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 193 88 88 39 80 22 10054874 = 24015620 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 193 88 88 39 22 0 24015620 = 24374374 := by decide +kernel
private theorem hTR_o7 : triRankFastB 193 261 88 88 39 = 24374374 := by
  apply triRankFastB_of_chunk
  rw [show 261 + 1 = 80 + 182 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 182 = 80 + 102 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 102 = 80 + 22 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 261 88 88 39 349 7 44 cML_o7 rIL_o7 2000 40 397 0 0 = (1406951, 15477747) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 261 88 88 39 349 7 44 cML_o7 rIL_o7 2000 40 357 1406951 15477747 = (9837991, 141845577) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 261 88 88 39 349 7 44 cML_o7 rIL_o7 2000 40 317 9837991 141845577 = (25007953, 526812806) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 261 88 88 39 349 7 44 cML_o7 rIL_o7 2000 40 277 25007953 526812806 = (37909897, 1248644189) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 261 88 88 39 349 7 44 cML_o7 rIL_o7 2000 40 237 37909897 1248644189 = (47662337, 2173622789) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 261 88 88 39 349 7 44 cML_o7 rIL_o7 2000 40 197 47662337 2173622789 = (54214777, 3053196589) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 261 88 88 39 349 7 44 cML_o7 rIL_o7 2000 40 157 54214777 3053196589 = (57590933, 3635960397) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 261 88 88 39 349 7 44 cML_o7 rIL_o7 2000 40 117 57590933 3635960397 = (58417943, 3808697550) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 261 88 88 39 349 7 44 cML_o7 rIL_o7 2000 40 77 58417943 3808697550 = (58426008, 3810678124) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 261 88 88 39 349 7 44 cML_o7 rIL_o7 2000 40 37 58426008 3810678124 = (58426008, 3810678124) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 261 88 88 39 349 7 44 cML_o7 rIL_o7 2000 37 0 58426008 3810678124 = (58426008, 3810678124) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 261 88 88 39 349 7 = (58426008, 3810678124) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 88 + 349 = 40 + 397 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 397 = 40 + 357 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 357 = 40 + 317 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 317 = 40 + 277 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 277 = 40 + 237 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 237 = 40 + 197 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 197 = 40 + 157 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 157 = 40 + 117 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 117 = 40 + 77 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 77 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  exact hPK_o7_10
private theorem row_o7_ok : rowCheck win9.lo win9.hi 1 (win9.ones 7) = true := by
  change rowCheck 3021 3300 1 ⟨193, 261, 88, 88, 39, 7, 48568⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win9.o8: S=204, D=276, w=92, t=92, u=40, g=8, A=59966
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 902, 943, 984, 1025, 1066, 1107, 1148, 1189, 1230, 1271, 1312, 1353, 1393, 1432, 1470, 1507, 1543, 1578, 1612, 1645, 1677, 1708, 1738, 1767, 1795, 1822, 1848, 1873, 1897, 1920, 1942, 1963, 1983, 2002, 2020, 2037, 2053, 2068, 2082, 2095, 2107, 2118, 2128, 2137, 2145, 2152, 2158, 2163, 2167, 2170, 2172]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101, 2148]
private theorem hMF_o8 : cFastB 92 92 40 368 92 92 = 2173 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 2173 = 46 := by decide +kernel
private theorem hML_o8 : buildCMid 92 92 40 368 (nmin (276 + 1) 92) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 2173 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 276 92 92 40 = (501963, 80409692, 29664976) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 204 92 92 40 80 197 0 = 1324795 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 204 92 92 40 80 117 1324795 = 10313801 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 204 92 92 40 80 37 10313801 = 28079379 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 204 92 92 40 37 0 28079379 = 29696982 := by decide +kernel
private theorem hTR_o8 : triRankFastB 204 276 92 92 40 = 29696982 := by
  apply triRankFastB_of_chunk
  rw [show 276 + 1 = 80 + 197 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 197 = 80 + 117 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 117 = 80 + 37 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 276 92 92 40 368 8 46 cML_o8 rIL_o8 2173 40 420 0 0 = (1490251, 17882044) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 276 92 92 40 368 8 46 cML_o8 rIL_o8 2173 40 380 1490251 17882044 = (10469391, 161343414) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 276 92 92 40 368 8 46 cML_o8 rIL_o8 2173 40 340 10469391 161343414 = (27788159, 596943161) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 276 92 92 40 368 8 46 cML_o8 rIL_o8 2173 40 300 27788159 596943161 = (43101279, 1426996582) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 276 92 92 40 368 8 46 cML_o8 rIL_o8 2173 40 260 43101279 1426996582 = (55022098, 2532960133) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 276 92 92 40 368 8 46 cML_o8 rIL_o8 2173 40 220 55022098 2532960133 = (63466118, 3650376373) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 276 92 92 40 368 8 46 cML_o8 rIL_o8 2173 40 180 63466118 3650376373 = (68434629, 4501351075) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 276 92 92 40 368 8 46 cML_o8 rIL_o8 2173 40 140 68434629 4501351075 = (70231739, 4876431919) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 276 92 92 40 368 8 46 cML_o8 rIL_o8 2173 40 100 70231739 4876431919 = (70369903, 4910075392) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 276 92 92 40 368 8 46 cML_o8 rIL_o8 2173 40 60 70369903 4910075392 = (70369903, 4910075392) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 276 92 92 40 368 8 46 cML_o8 rIL_o8 2173 40 20 70369903 4910075392 = (70369903, 4910075392) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 276 92 92 40 368 8 46 cML_o8 rIL_o8 2173 20 0 70369903 4910075392 = (70369903, 4910075392) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 276 92 92 40 368 8 = (70369903, 4910075392) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 92 + 368 = 40 + 420 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 420 = 40 + 380 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 380 = 40 + 340 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 340 = 40 + 300 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 300 = 40 + 260 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 260 = 40 + 220 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 220 = 40 + 180 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 180 = 40 + 140 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 140 = 40 + 100 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 100 = 40 + 60 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 60 = 40 + 20 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  exact hPK_o8_11
private theorem row_o8_ok : rowCheck win9.lo win9.hi 1 (win9.ones 8) = true := by
  change rowCheck 3021 3300 1 ⟨204, 276, 92, 92, 40, 8, 59966⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win9.o9: S=162, D=220, w=73, t=73, u=32, g=1, A=699
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 726, 759, 792, 825, 858, 890, 921, 951, 980, 1008, 1035, 1061, 1086, 1110, 1133, 1155, 1176, 1196, 1215, 1233, 1250, 1266, 1281, 1295, 1308, 1320, 1331, 1341, 1350, 1358, 1365, 1371, 1376, 1380, 1383, 1385]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222, 1257, 1293, 1329, 1366]
private theorem hMF_o9 : cFastB 73 73 32 293 73 73 = 1386 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1386 = 37 := by decide +kernel
private theorem hML_o9 : buildCMid 73 73 32 293 (nmin (220 + 1) 73) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1386 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 220 73 73 32 = (255717, 32631060, 11991804) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 162 73 73 32 80 141 0 = 1018623 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 162 73 73 32 80 61 1018623 = 7913691 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 162 73 73 32 61 0 7913691 = 11976708 := by decide +kernel
private theorem hTR_o9 : triRankFastB 162 220 73 73 32 = 11976708 := by
  apply triRankFastB_of_chunk
  rw [show 220 + 1 = 80 + 141 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 141 = 80 + 61 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 220 73 73 32 293 1 37 cML_o9 rIL_o9 1386 40 326 0 0 = (1198701, 6000426) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 220 73 73 32 293 1 37 cML_o9 rIL_o9 1386 40 286 1198701 6000426 = (8091267, 69658252) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 220 73 73 32 293 1 37 cML_o9 rIL_o9 1386 40 246 8091267 69658252 = (16959427, 285076918) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 220 73 73 32 293 1 37 cML_o9 rIL_o9 1386 40 206 16959427 285076918 = (23926727, 686043538) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 220 73 73 32 293 1 37 cML_o9 rIL_o9 1386 40 166 23926727 686043538 = (28683607, 1146290758) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 220 73 73 32 293 1 37 cML_o9 rIL_o9 1386 40 126 28683607 1146290758 = (31229057, 1490214008) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 220 73 73 32 293 1 37 cML_o9 rIL_o9 1386 40 86 31229057 1490214008 = (31888077, 1602640438) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 220 73 73 32 293 1 37 cML_o9 rIL_o9 1386 40 46 31888077 1602640438 = (31895082, 1604078626) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 220 73 73 32 293 1 37 cML_o9 rIL_o9 1386 40 6 31895082 1604078626 = (31895082, 1604078626) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 220 73 73 32 293 1 37 cML_o9 rIL_o9 1386 6 0 31895082 1604078626 = (31895082, 1604078626) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 220 73 73 32 293 1 = (31895082, 1604078626) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 73 + 293 = 40 + 326 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 326 = 40 + 286 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 286 = 40 + 246 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 246 = 40 + 206 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 206 = 40 + 166 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 166 = 40 + 126 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 126 = 40 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 86 = 40 + 46 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  rw [show 46 = 40 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_8]
  exact hPK_o9_9
private theorem row_o9_ok : rowCheck win9.lo win9.hi 1 (win9.ones 9) = true := by
  change rowCheck 3021 3300 1 ⟨162, 220, 73, 73, 32, 1, 699⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win9.h0: S=36, D=49, w=15, t=15, u=7, g=1, A=72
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
private theorem row_h0_ok : rowCheck win9.lo win9.hi 2 (win9.h0) = true := by
  change rowCheck 3021 3300 2 ⟨36, 49, 15, 15, 7, 1, 72⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win9.h1: S=98, D=133, w=43, t=43, u=20, g=12, A=142
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 314, 333, 351, 368, 384, 399, 413, 426, 438, 449, 459, 468, 476, 483, 489, 494, 498, 501, 503]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442, 468, 495]
private theorem hMF_h1 : cFastB 43 43 20 176 43 43 = 504 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 504 = 22 := by decide +kernel
private theorem hML_h1 : buildCMid 43 43 20 176 (nmin (133 + 1) 43) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 12 504 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 133 43 43 20 = (56700, 4358760, 1570170) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 98 43 43 20 80 54 0 = 604905 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 98 43 43 20 54 0 604905 = 1621305 := by decide +kernel
private theorem hTR_h1 : triRankFastB 98 133 43 43 20 = 1621305 := by
  apply triRankFastB_of_chunk
  rw [show 133 + 1 = 80 + 54 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  exact hTR_h1_1
private theorem hPK_h1_0 : pluckerChunk 133 43 43 20 176 12 22 cML_h1 rIL_h1 504 40 179 0 0 = (615601, 9872315) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 133 43 43 20 176 12 22 cML_h1 rIL_h1 504 40 139 615601 9872315 = (2198809, 60863167) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 133 43 43 20 176 12 22 cML_h1 rIL_h1 504 40 99 2198809 60863167 = (2992729, 116566086) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 133 43 43 20 176 12 22 cML_h1 rIL_h1 504 40 59 2992729 116566086 = (3100114, 127578595) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 133 43 43 20 176 12 22 cML_h1 rIL_h1 504 40 19 3100114 127578595 = (3100114, 127578595) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 133 43 43 20 176 12 22 cML_h1 rIL_h1 504 19 0 3100114 127578595 = (3100114, 127578595) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 133 43 43 20 176 12 = (3100114, 127578595) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 43 + 176 = 40 + 179 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 179 = 40 + 139 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 139 = 40 + 99 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 99 = 40 + 59 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 59 = 40 + 19 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  exact hPK_h1_5
private theorem row_h1_ok : rowCheck win9.lo win9.hi 2 (win9.h1) = true := by
  change rowCheck 3021 3300 2 ⟨98, 133, 43, 43, 20, 12, 142⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win9_ok : windowCheck win9 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
