import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win7.o0: S=105, D=143, w=44, t=44, u=21, g=0, A=72764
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
private theorem row_o0_ok : rowCheck win7.lo win7.hi 1 (win7.ones 0) = true := by
  change rowCheck 2651 2850 1 ⟨105, 143, 44, 44, 21, 0, 72764⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win7.o1: S=115, D=156, w=50, t=50, u=23, g=1, A=47523
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 419, 441, 462, 482, 501, 519, 536, 552, 567, 581, 594, 606, 617, 627, 636, 644, 651, 657, 662, 666, 669, 671]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647]
private theorem hMF_o1 : cFastB 50 50 23 206 50 50 = 672 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 672 = 25 := by decide +kernel
private theorem hML_o1 : buildCMid 50 50 23 206 (nmin (156 + 1) 50) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 672 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 156 50 50 23 = (88704, 7989688, 2858048) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 115 50 50 23 80 77 0 = 686244 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 115 50 50 23 77 0 686244 = 2978601 := by decide +kernel
private theorem hTR_o1 : triRankFastB 115 156 50 50 23 = 2978601 := by
  apply triRankFastB_of_chunk
  rw [show 156 + 1 = 80 + 77 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  exact hTR_o1_1
private theorem hPK_o1_0 : pluckerChunk 156 50 50 23 206 1 25 cML_o1 rIL_o1 672 40 216 0 0 = (817901, 4106730) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 156 50 50 23 206 1 25 cML_o1 rIL_o1 672 40 176 817901 4106730 = (3864241, 44502220) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 156 50 50 23 206 1 25 cML_o1 rIL_o1 672 40 136 3864241 44502220 = (6194872, 146147979) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 156 50 50 23 206 1 25 cML_o1 rIL_o1 672 40 96 6194872 146147979 = (7452666, 249299229) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 156 50 50 23 206 1 25 cML_o1 rIL_o1 672 40 56 7452666 249299229 = (7742486, 282941758) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 156 50 50 23 206 1 25 cML_o1 rIL_o1 672 40 16 7742486 282941758 = (7742736, 282979374) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 156 50 50 23 206 1 25 cML_o1 rIL_o1 672 16 0 7742736 282979374 = (7742736, 282979374) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 156 50 50 23 206 1 = (7742736, 282979374) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 50 + 206 = 40 + 216 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 216 = 40 + 176 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 176 = 40 + 136 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 136 = 40 + 96 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 96 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win7.lo win7.hi 1 (win7.ones 1) = true := by
  change rowCheck 2651 2850 1 ⟨115, 156, 50, 50, 23, 1, 47523⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win7.o2: S=127, D=173, w=55, t=55, u=25, g=2, A=23761
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 506, 530, 553, 575, 596, 616, 635, 653, 670, 686, 701, 715, 728, 740, 751, 761, 770, 778, 785, 791, 796, 800, 803, 805]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803]
private theorem hMF_o2 : cFastB 55 55 25 228 55 55 = 806 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 806 = 28 := by decide +kernel
private theorem hML_o2 : buildCMid 55 55 25 228 (nmin (173 + 1) 55) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 806 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 173 55 55 25 = (118079, 11782511, 4184830) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 127 55 55 25 80 94 0 = 720106 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 127 55 55 25 80 14 720106 = 4291274 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 127 55 55 25 14 0 4291274 = 4356934 := by decide +kernel
private theorem hTR_o2 : triRankFastB 127 173 55 55 25 = 4356934 := by
  apply triRankFastB_of_chunk
  rw [show 173 + 1 = 80 + 94 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 94 = 80 + 14 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 173 55 55 25 228 2 28 cML_o2 rIL_o2 806 40 243 0 0 = (913101, 5493255) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 173 55 55 25 228 2 28 cML_o2 rIL_o2 806 40 203 913101 5493255 = (4842180, 56862910) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 173 55 55 25 228 2 28 cML_o2 rIL_o2 806 40 163 4842180 56862910 = (8200540, 194559092) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 173 55 55 25 228 2 28 cML_o2 rIL_o2 806 40 123 8200540 194559092 = (10278420, 360204392) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 173 55 55 25 228 2 28 cML_o2 rIL_o2 806 40 83 10278420 360204392 = (11090430, 454870487) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 173 55 55 25 228 2 28 cML_o2 rIL_o2 806 40 43 11090430 454870487 = (11143090, 462666597) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 173 55 55 25 228 2 28 cML_o2 rIL_o2 806 40 3 11143090 462666597 = (11143090, 462666597) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 173 55 55 25 228 2 28 cML_o2 rIL_o2 806 3 0 11143090 462666597 = (11143090, 462666597) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 173 55 55 25 228 2 = (11143090, 462666597) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 55 + 228 = 40 + 243 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 243 = 40 + 203 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 203 = 40 + 163 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 163 = 40 + 123 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 123 = 40 + 83 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 83 = 40 + 43 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 43 = 40 + 3 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  exact hPK_o2_7
private theorem row_o2_ok : rowCheck win7.lo win7.hi 1 (win7.ones 2) = true := by
  change rowCheck 2651 2850 1 ⟨127, 173, 55, 55, 25, 2, 23761⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win7.o3: S=140, D=190, w=61, t=61, u=28, g=3, A=6021
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 608, 635, 661, 686, 710, 733, 755, 776, 796, 815, 833, 850, 866, 881, 895, 908, 920, 931, 941, 950, 958, 965, 971, 976, 980, 983, 985]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974]
private theorem hMF_o3 : cFastB 61 61 28 251 61 61 = 986 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 986 = 31 := by decide +kernel
private theorem hML_o3 : buildCMid 61 61 28 251 (nmin (190 + 1) 61) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 986 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 190 61 61 28 = (158253, 17365432, 6226706) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 140 61 61 28 80 111 0 = 818212 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 140 61 61 28 80 31 818212 = 5813189 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 140 61 61 28 31 0 5813189 = 6453828 := by decide +kernel
private theorem hTR_o3 : triRankFastB 140 190 61 61 28 = 6453828 := by
  apply triRankFastB_of_chunk
  rw [show 190 + 1 = 80 + 111 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 111 = 80 + 31 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 190 61 61 28 251 3 31 cML_o3 rIL_o3 986 40 272 0 0 = (1008301, 7070180) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 190 61 61 28 251 3 31 cML_o3 rIL_o3 986 40 232 1008301 7070180 = (5969048, 70750305) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 190 61 61 28 251 3 31 cML_o3 rIL_o3 986 40 192 5969048 70750305 = (10785384, 250777685) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 190 61 61 28 251 3 31 cML_o3 rIL_o3 986 40 152 10785384 250777685 = (14055824, 498522425) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 190 61 61 28 251 3 31 cML_o3 rIL_o3 986 40 112 14055824 498522425 = (15750119, 691793254) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 190 61 61 28 251 3 31 cML_o3 rIL_o3 986 40 72 15750119 691793254 = (16107159, 744744486) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 190 61 61 28 251 3 31 cML_o3 rIL_o3 986 40 32 16107159 744744486 = (16107355, 744780719) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 190 61 61 28 251 3 31 cML_o3 rIL_o3 986 32 0 16107355 744780719 = (16107355, 744780719) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 190 61 61 28 251 3 = (16107355, 744780719) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 61 + 251 = 40 + 272 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 272 = 40 + 232 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 232 = 40 + 192 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 192 = 40 + 152 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 152 = 40 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 112 = 40 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 72 = 40 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  exact hPK_o3_7
private theorem row_o3_ok : rowCheck win7.lo win7.hi 1 (win7.ones 3) = true := by
  change rowCheck 2651 2850 1 ⟨140, 190, 61, 61, 28, 3, 6021⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win7.o4: S=155, D=211, w=67, t=67, u=31, g=4, A=3286
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 624, 656, 688, 719, 749, 778, 806, 833, 859, 884, 908, 931, 953, 974, 994, 1013, 1031, 1048, 1064, 1079, 1093, 1106, 1118, 1129, 1139, 1148, 1156, 1163, 1169, 1174, 1178, 1181, 1183]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160]
private theorem hMF_o4 : cFastB 67 67 31 278 67 67 = 1184 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1184 = 34 := by decide +kernel
private theorem hML_o4 : buildCMid 67 67 31 278 (nmin (211 + 1) 67) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1184 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 211 67 67 31 = (211344, 25718848, 9146048) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 155 67 67 31 80 132 0 = 853855 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 155 67 67 31 80 52 853855 = 6859919 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 155 67 67 31 52 0 6859919 = 9515211 := by decide +kernel
private theorem hTR_o4 : triRankFastB 155 211 67 67 31 = 9515211 := by
  apply triRankFastB_of_chunk
  rw [show 211 + 1 = 80 + 132 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 132 = 80 + 52 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 211 67 67 31 278 4 34 cML_o4 rIL_o4 1184 40 305 0 0 = (1127301, 9027261) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 211 67 67 31 278 4 34 cML_o4 rIL_o4 1184 40 265 1127301 9027261 = (7251883, 88061262) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 211 67 67 31 278 4 34 cML_o4 rIL_o4 1184 40 225 7251883 88061262 = (14059094, 320056368) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 211 67 67 31 278 4 34 cML_o4 rIL_o4 1184 40 185 14059094 320056368 = (19053289, 677665150) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 211 67 67 31 278 4 34 cML_o4 rIL_o4 1184 40 145 19053289 677665150 = (22153089, 1020883070) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 211 67 67 31 278 4 34 cML_o4 rIL_o4 1184 40 105 22153089 1020883070 = (23405204, 1206064630) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 211 67 67 31 278 4 34 cML_o4 rIL_o4 1184 40 65 23405204 1206064630 = (23516196, 1226101912) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 211 67 67 31 278 4 34 cML_o4 rIL_o4 1184 40 25 23516196 1226101912 = (23516196, 1226101912) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 211 67 67 31 278 4 34 cML_o4 rIL_o4 1184 25 0 23516196 1226101912 = (23516196, 1226101912) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 211 67 67 31 278 4 = (23516196, 1226101912) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 67 + 278 = 40 + 305 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 305 = 40 + 265 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 265 = 40 + 225 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 225 = 40 + 185 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 185 = 40 + 145 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 145 = 40 + 105 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 105 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  exact hPK_o4_8
private theorem row_o4_ok : rowCheck win7.lo win7.hi 1 (win7.ones 4) = true := by
  change rowCheck 2651 2850 1 ⟨155, 211, 67, 67, 31, 4, 3286⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win7.o5: S=168, D=229, w=72, t=72, u=34, g=5, A=3112
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 735, 770, 804, 837, 869, 900, 930, 959, 987, 1014, 1040, 1065, 1089, 1112, 1134, 1155, 1175, 1194, 1212, 1229, 1245, 1260, 1274, 1287, 1299, 1310, 1320, 1329, 1337, 1344, 1350, 1355, 1359, 1362, 1364]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361]
private theorem hMF_o5 : cFastB 72 72 34 301 72 72 = 1365 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1365 = 36 := by decide +kernel
private theorem hML_o5 : buildCMid 72 72 34 301 (nmin (229 + 1) 72) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1365 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 229 72 72 34 = (264810, 34931260, 12337640) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 168 72 72 34 80 150 0 = 881256 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 168 72 72 34 80 70 881256 = 7398669 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 168 72 72 34 70 0 7398669 = 12915480 := by decide +kernel
private theorem hTR_o5 : triRankFastB 168 229 72 72 34 = 12915480 := by
  apply triRankFastB_of_chunk
  rw [show 229 + 1 = 80 + 150 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 150 = 80 + 70 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 229 72 72 34 301 5 36 cML_o5 rIL_o5 1365 40 333 0 0 = (1228451, 11062175) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 229 72 72 34 301 5 36 cML_o5 rIL_o5 1365 40 293 1228451 11062175 = (8292471, 105400016) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 229 72 72 34 301 5 36 cML_o5 rIL_o5 1365 40 253 8292471 105400016 = (17119819, 386623543) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 229 72 72 34 301 5 36 cML_o5 rIL_o5 1365 40 213 17119819 386623543 = (23912695, 851055635) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 229 72 72 34 301 5 36 cML_o5 rIL_o5 1365 40 173 23912695 851055635 = (28522075, 1347846255) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 229 72 72 34 301 5 36 cML_o5 rIL_o5 1365 40 133 28522075 1347846255 = (30951056, 1702938946) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 229 72 72 34 301 5 36 cML_o5 rIL_o5 1365 40 93 30951056 1702938946 = (31532766, 1808525103) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 229 72 72 34 301 5 36 cML_o5 rIL_o5 1365 40 53 31532766 1808525103 = (31535972, 1809221188) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 229 72 72 34 301 5 36 cML_o5 rIL_o5 1365 40 13 31535972 1809221188 = (31535972, 1809221188) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 229 72 72 34 301 5 36 cML_o5 rIL_o5 1365 13 0 31535972 1809221188 = (31535972, 1809221188) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 229 72 72 34 301 5 = (31535972, 1809221188) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 72 + 301 = 40 + 333 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 333 = 40 + 293 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 293 = 40 + 253 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 253 = 40 + 213 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 213 = 40 + 173 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 173 = 40 + 133 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 133 = 40 + 93 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 93 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  exact hPK_o5_9
private theorem row_o5_ok : rowCheck win7.lo win7.hi 1 (win7.ones 5) = true := by
  change rowCheck 2651 2850 1 ⟨168, 229, 72, 72, 34, 5, 3112⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win7.o6: S=170, D=231, w=74, t=74, u=34, g=6, A=9666
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 735, 770, 805, 840, 874, 907, 939, 970, 1000, 1029, 1057, 1084, 1110, 1135, 1159, 1182, 1204, 1225, 1245, 1264, 1282, 1299, 1315, 1330, 1344, 1357, 1369, 1380, 1390, 1399, 1407, 1414, 1420, 1425, 1429, 1432, 1434]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419]
private theorem hMF_o6 : cFastB 74 74 34 305 74 74 = 1435 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1435 = 37 := by decide +kernel
private theorem hML_o6 : buildCMid 74 74 34 305 (nmin (231 + 1) 74) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1435 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 231 74 74 34 = (279825, 37322915, 13370980) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 170 74 74 34 80 152 0 = 958274 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 170 74 74 34 80 72 958274 = 7822529 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 170 74 74 34 72 0 7822529 = 13822655 := by decide +kernel
private theorem hTR_o6 : triRankFastB 170 231 74 74 34 = 13822655 := by
  apply triRankFastB_of_chunk
  rw [show 231 + 1 = 80 + 152 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 152 = 80 + 72 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 231 74 74 34 305 6 37 cML_o6 rIL_o6 1435 40 339 0 0 = (1234401, 12349965) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 231 74 74 34 305 6 37 cML_o6 rIL_o6 1435 40 299 1234401 12349965 = (8415231, 114529571) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 231 74 74 34 305 6 37 cML_o6 rIL_o6 1435 40 259 8415231 114529571 = (17740729, 414062297) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 231 74 74 34 305 6 37 cML_o6 rIL_o6 1435 40 219 17740729 414062297 = (24938050, 906651098) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 231 74 74 34 305 6 37 cML_o6 rIL_o6 1435 40 179 24938050 906651098 = (29840190, 1435439938) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 231 74 74 34 305 6 37 cML_o6 rIL_o6 1435 40 139 29840190 1435439938 = (32449284, 1817338375) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 231 74 74 34 305 6 37 cML_o6 rIL_o6 1435 40 99 32449284 1817338375 = (33098084, 1935423045) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 231 74 74 34 305 6 37 cML_o6 rIL_o6 1435 40 59 33098084 1935423045 = (33103284, 1936553653) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 231 74 74 34 305 6 37 cML_o6 rIL_o6 1435 40 19 33103284 1936553653 = (33103284, 1936553653) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 231 74 74 34 305 6 37 cML_o6 rIL_o6 1435 19 0 33103284 1936553653 = (33103284, 1936553653) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 231 74 74 34 305 6 = (33103284, 1936553653) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 74 + 305 = 40 + 339 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 339 = 40 + 299 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 299 = 40 + 259 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 259 = 40 + 219 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 219 = 40 + 179 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 179 = 40 + 139 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 139 = 40 + 99 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 99 = 40 + 59 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 59 = 40 + 19 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  exact hPK_o6_9
private theorem row_o6_ok : rowCheck win7.lo win7.hi 1 (win7.ones 6) = true := by
  change rowCheck 2651 2850 1 ⟨170, 231, 74, 74, 34, 6, 9666⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win7.o7: S=190, D=259, w=80, t=80, u=33, g=7, A=12282
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 663, 697, 731, 765, 799, 833, 867, 901, 935, 969, 1003, 1037, 1071, 1104, 1136, 1167, 1197, 1226, 1254, 1281, 1307, 1332, 1356, 1379, 1401, 1422, 1442, 1461, 1479, 1496, 1512, 1527, 1541, 1554, 1566, 1577, 1587, 1596, 1604, 1611, 1617, 1622, 1626, 1629, 1631]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597]
private theorem hMF_o7 : cFastB 80 80 33 339 80 80 = 1632 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1632 = 40 := by decide +kernel
private theorem hML_o7 : buildCMid 80 80 33 339 (nmin (259 + 1) 80) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1632 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 259 80 80 33 = (359040, 53441336, 18375572) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 190 80 80 33 80 180 0 = 890925 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 190 80 80 33 80 100 890925 = 7826186 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 190 80 80 33 80 20 7826186 = 19590035 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 190 80 80 33 20 0 19590035 = 19860690 := by decide +kernel
private theorem hTR_o7 : triRankFastB 190 259 80 80 33 = 19860690 := by
  apply triRankFastB_of_chunk
  rw [show 259 + 1 = 80 + 180 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 180 = 80 + 100 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 100 = 80 + 20 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 259 80 80 33 339 7 40 cML_o7 rIL_o7 1632 40 379 0 0 = (1395051, 15347169) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 259 80 80 33 339 7 40 cML_o7 rIL_o7 1632 40 339 1395051 15347169 = (9702739, 140528809) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 259 80 80 33 339 7 40 cML_o7 rIL_o7 1632 40 299 9702739 140528809 = (22093759, 512647576) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 259 80 80 33 339 7 40 cML_o7 rIL_o7 1632 40 259 22093759 512647576 = (32169587, 1165333710) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 259 80 80 33 339 7 40 cML_o7 rIL_o7 1632 40 219 32169587 1165333710 = (39640107, 1944820710) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 259 80 80 33 339 7 40 cML_o7 rIL_o7 1632 40 179 39640107 1944820710 = (44499427, 2643037310) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 259 80 80 33 339 7 40 cML_o7 rIL_o7 1632 40 139 44499427 2643037310 = (46778648, 3057367138) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 259 80 80 33 339 7 40 cML_o7 rIL_o7 1632 40 99 46778648 3057367138 = (47162958, 3140647145) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 259 80 80 33 339 7 40 cML_o7 rIL_o7 1632 40 59 47162958 3140647145 = (47162958, 3140647145) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 259 80 80 33 339 7 40 cML_o7 rIL_o7 1632 40 19 47162958 3140647145 = (47162958, 3140647145) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 259 80 80 33 339 7 40 cML_o7 rIL_o7 1632 19 0 47162958 3140647145 = (47162958, 3140647145) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 259 80 80 33 339 7 = (47162958, 3140647145) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 80 + 339 = 40 + 379 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 379 = 40 + 339 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 339 = 40 + 299 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 299 = 40 + 259 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 259 = 40 + 219 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 219 = 40 + 179 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 179 = 40 + 139 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 139 = 40 + 99 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 99 = 40 + 59 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 59 = 40 + 19 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  exact hPK_o7_10
private theorem row_o7_ok : rowCheck win7.lo win7.hi 1 (win7.ones 7) = true := by
  change rowCheck 2651 2850 1 ⟨190, 259, 80, 80, 33, 7, 12282⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win7.o8: S=190, D=258, w=83, t=83, u=35, g=8, A=85870
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 738, 774, 810, 846, 882, 918, 954, 990, 1026, 1062, 1098, 1134, 1169, 1203, 1236, 1268, 1299, 1329, 1358, 1386, 1413, 1439, 1464, 1488, 1511, 1533, 1554, 1574, 1593, 1611, 1628, 1644, 1659, 1673, 1686, 1698, 1709, 1719, 1728, 1736, 1743, 1749, 1754, 1758, 1761, 1763]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741]
private theorem hMF_o8 : cFastB 83 83 35 341 83 83 = 1764 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1764 = 42 := by decide +kernel
private theorem hML_o8 : buildCMid 83 83 35 341 (nmin (258 + 1) 83) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1764 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 258 83 83 35 = (383670, 57183000, 20403390) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 190 83 83 35 80 179 0 = 1058345 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 190 83 83 35 80 99 1058345 = 8710299 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 190 83 83 35 80 19 8710299 = 20944094 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 190 83 83 35 19 0 20944094 = 21178839 := by decide +kernel
private theorem hTR_o8 : triRankFastB 190 258 83 83 35 = 21178839 := by
  apply triRankFastB_of_chunk
  rw [show 258 + 1 = 80 + 179 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 179 = 80 + 99 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 99 = 80 + 19 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 258 83 83 35 341 8 42 cML_o8 rIL_o8 1764 40 384 0 0 = (1383151, 16599742) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 258 83 83 35 341 8 42 cML_o8 rIL_o8 1764 40 344 1383151 16599742 = (9642161, 148913021) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 258 83 83 35 341 8 42 cML_o8 rIL_o8 1764 40 304 9642161 148913021 = (22867124, 538788704) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 258 83 83 35 341 8 42 cML_o8 rIL_o8 1764 40 264 22867124 538788704 = (33677234, 1224659099) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 258 83 83 35 341 8 42 cML_o8 rIL_o8 1764 40 224 33677234 1224659099 = (41675954, 2047924099) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 258 83 83 35 341 8 42 cML_o8 rIL_o8 1764 40 184 41675954 2047924099 = (46852274, 2784318699) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 258 83 83 35 341 8 42 cML_o8 rIL_o8 1764 40 144 46852274 2784318699 = (49247964, 3216401907) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 258 83 83 35 341 8 42 cML_o8 rIL_o8 1764 40 104 49247964 3216401907 = (49642674, 3301431283) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 258 83 83 35 341 8 42 cML_o8 rIL_o8 1764 40 64 49642674 3301431283 = (49642674, 3301431283) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 258 83 83 35 341 8 42 cML_o8 rIL_o8 1764 40 24 49642674 3301431283 = (49642674, 3301431283) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 258 83 83 35 341 8 42 cML_o8 rIL_o8 1764 24 0 49642674 3301431283 = (49642674, 3301431283) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 258 83 83 35 341 8 = (49642674, 3301431283) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 83 + 341 = 40 + 384 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 384 = 40 + 344 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 344 = 40 + 304 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 304 = 40 + 264 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 264 = 40 + 224 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 224 = 40 + 184 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 184 = 40 + 144 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 144 = 40 + 104 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 104 = 40 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 64 = 40 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  exact hPK_o8_10
private theorem row_o8_ok : rowCheck win7.lo win7.hi 1 (win7.ones 8) = true := by
  change rowCheck 2651 2850 1 ⟨190, 258, 83, 83, 35, 8, 85870⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win7.o9: S=154, D=209, w=68, t=68, u=31, g=1, A=612
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 624, 656, 688, 720, 751, 781, 810, 838, 865, 891, 916, 940, 963, 985, 1006, 1026, 1045, 1063, 1080, 1096, 1111, 1125, 1138, 1150, 1161, 1171, 1180, 1188, 1195, 1201, 1206, 1210, 1213, 1215]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187]
private theorem hMF_o9 : cFastB 68 68 31 277 68 68 = 1216 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1216 = 34 := by decide +kernel
private theorem hML_o9 : buildCMid 68 68 31 277 (nmin (209 + 1) 68) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1216 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 209 68 68 31 = (214016, 25878000, 9383648) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 154 68 68 31 80 130 0 = 925009 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 154 68 68 31 80 50 925009 = 7144858 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 154 68 68 31 50 0 7144858 = 9572317 := by decide +kernel
private theorem hTR_o9 : triRankFastB 154 209 68 68 31 = 9572317 := by
  apply triRankFastB_of_chunk
  rw [show 209 + 1 = 80 + 130 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 130 = 80 + 50 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 209 68 68 31 277 1 34 cML_o9 rIL_o9 1216 40 305 0 0 = (1133251, 5674947) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 209 68 68 31 277 1 34 cML_o9 rIL_o9 1216 40 265 1133251 5674947 = (7363343, 65437419) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 209 68 68 31 277 1 34 cML_o9 rIL_o9 1216 40 225 7363343 65437419 = (14567658, 262793735) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 209 68 68 31 277 1 34 cML_o9 rIL_o9 1216 40 185 14567658 262793735 = (19998303, 604332166) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 209 68 68 31 277 1 34 cML_o9 rIL_o9 1216 40 145 19998303 604332166 = (23484223, 960054046) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 209 68 68 31 277 1 34 cML_o9 rIL_o9 1216 40 105 23484223 960054046 = (25054119, 1179194688) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 209 68 68 31 277 1 34 cML_o9 rIL_o9 1216 40 65 25054119 1179194688 = (25269288, 1216362165) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 209 68 68 31 277 1 34 cML_o9 rIL_o9 1216 40 25 25269288 1216362165 = (25269288, 1216362165) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 209 68 68 31 277 1 34 cML_o9 rIL_o9 1216 25 0 25269288 1216362165 = (25269288, 1216362165) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 209 68 68 31 277 1 = (25269288, 1216362165) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 68 + 277 = 40 + 305 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 305 = 40 + 265 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 265 = 40 + 225 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 225 = 40 + 185 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 185 = 40 + 145 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 145 = 40 + 105 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 105 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  exact hPK_o9_8
private theorem row_o9_ok : rowCheck win7.lo win7.hi 1 (win7.ones 9) = true := by
  change rowCheck 2651 2850 1 ⟨154, 209, 68, 68, 31, 1, 612⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win7.h0: S=41, D=56, w=17, t=17, u=8, g=1, A=70
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 62, 69, 75, 80, 84, 87, 89]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87]
private theorem hMF_h0 : cFastB 17 17 8 73 17 17 = 90 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 90 = 9 := by decide +kernel
private theorem hML_h0 : buildCMid 17 17 8 73 (nmin (56 + 1) 17) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 90 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 56 17 17 8 = (4365, 140100, 47400) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 41 17 17 8 57 0 0 = 53009 := by decide +kernel
private theorem hTR_h0 : triRankFastB 41 56 17 17 8 = 53009 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 56 17 17 8 73 1 9 cML_h0 rIL_h0 90 40 50 0 0 = (100071, 927539) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 56 17 17 8 73 1 9 cML_h0 rIL_h0 90 40 10 100071 927539 = (129503, 1869911) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 56 17 17 8 73 1 9 cML_h0 rIL_h0 90 10 0 129503 1869911 = (129503, 1869911) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 56 17 17 8 73 1 = (129503, 1869911) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 17 + 73 = 40 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 50 = 40 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  exact hPK_h0_2
private theorem row_h0_ok : rowCheck win7.lo win7.hi 2 (win7.h0) = true := by
  change rowCheck 2651 2850 2 ⟨41, 56, 17, 17, 8, 1, 70⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win7.h1: S=114, D=155, w=50, t=50, u=23, g=15, A=159
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 419, 441, 462, 482, 501, 519, 536, 552, 567, 581, 594, 606, 617, 627, 636, 644, 651, 657, 662, 666, 669, 671]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510, 540, 570, 601, 632, 664]
private theorem hMF_h1 : cFastB 50 50 23 205 50 50 = 672 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 672 = 25 := by decide +kernel
private theorem hML_h1 : buildCMid 50 50 23 205 (nmin (155 + 1) 50) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 15 672 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 155 50 50 23 = (88032, 7884856, 2835820) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 114 50 50 23 80 76 0 = 686244 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 114 50 50 23 76 0 686244 = 2918121 := by decide +kernel
private theorem hTR_h1 : triRankFastB 114 155 50 50 23 = 2918121 := by
  apply triRankFastB_of_chunk
  rw [show 155 + 1 = 80 + 76 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  exact hTR_h1_1
private theorem hPK_h1_0 : pluckerChunk 155 50 50 23 205 15 25 cML_h1 rIL_h1 672 40 215 0 0 = (728651, 13864009) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 155 50 50 23 205 15 25 cML_h1 rIL_h1 672 40 175 728651 13864009 = (3271972, 93713679) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 155 50 50 23 205 15 25 cML_h1 rIL_h1 672 40 135 3271972 93713679 = (4910372, 205553199) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 155 50 50 23 205 15 25 cML_h1 rIL_h1 672 40 95 4910372 205553199 = (5483557, 265819881) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 155 50 50 23 205 15 25 cML_h1 rIL_h1 672 40 55 5483557 265819881 = (5495352, 267449937) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 155 50 50 23 205 15 25 cML_h1 rIL_h1 672 40 15 5495352 267449937 = (5495352, 267449937) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 155 50 50 23 205 15 25 cML_h1 rIL_h1 672 15 0 5495352 267449937 = (5495352, 267449937) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 155 50 50 23 205 15 = (5495352, 267449937) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 50 + 205 = 40 + 215 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 215 = 40 + 175 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 175 = 40 + 135 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 135 = 40 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 95 = 40 + 55 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 55 = 40 + 15 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  exact hPK_h1_6
private theorem row_h1_ok : rowCheck win7.lo win7.hi 2 (win7.h1) = true := by
  change rowCheck 2651 2850 2 ⟨114, 155, 50, 50, 23, 15, 159⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win7_ok : windowCheck win7 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
