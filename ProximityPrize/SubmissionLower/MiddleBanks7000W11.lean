import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win11.o0: S=111, D=151, w=48, t=48, u=22, g=0, A=62380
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
private theorem row_o0_ok : rowCheck win11.lo win11.hi 1 (win11.ones 0) = true := by
  change rowCheck 2366 2450 1 ⟨111, 151, 48, 48, 22, 0, 62380⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win11.o1: S=122, D=166, w=53, t=53, u=24, g=1, A=88052
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 474, 497, 519, 540, 560, 579, 597, 614, 630, 645, 659, 672, 684, 695, 705, 714, 722, 729, 735, 740, 744, 747, 749]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726]
private theorem hMF_o1 : cFastB 53 53 24 219 53 53 = 750 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 750 = 27 := by decide +kernel
private theorem hML_o1 : buildCMid 53 53 24 219 (nmin (166 + 1) 53) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 750 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 166 53 53 24 = (105375, 10094750, 3596450) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 122 53 53 24 80 87 0 = 706242 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 122 53 53 24 80 7 706242 = 3729346 := by decide +kernel
private theorem hTR_o1_2 : triRankChunk 122 53 53 24 7 0 3729346 = 3739216 := by decide +kernel
private theorem hTR_o1 : triRankFastB 122 166 53 53 24 = 3739216 := by
  apply triRankFastB_of_chunk
  rw [show 166 + 1 = 80 + 87 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  rw [show 87 = 80 + 7 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_1]
  exact hTR_o1_2
private theorem hPK_o1_0 : pluckerChunk 166 53 53 24 219 1 27 cML_o1 rIL_o1 750 40 232 0 0 = (877401, 4402620) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 166 53 53 24 219 1 27 cML_o1 rIL_o1 750 40 192 877401 4402620 = (4459340, 48535410) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 166 53 53 24 219 1 27 cML_o1 rIL_o1 750 40 152 4459340 48535410 = (7414106, 168410380) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 166 53 53 24 219 1 27 cML_o1 rIL_o1 750 40 112 7414106 168410380 = (9176066, 307937640) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 166 53 53 24 219 1 27 cML_o1 rIL_o1 750 40 72 9176066 307937640 = (9779455, 377525677) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 166 53 53 24 219 1 27 cML_o1 rIL_o1 750 40 32 9779455 377525677 = (9799735, 380500186) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 166 53 53 24 219 1 27 cML_o1 rIL_o1 750 32 0 9799735 380500186 = (9799735, 380500186) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 166 53 53 24 219 1 = (9799735, 380500186) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 53 + 219 = 40 + 232 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 232 = 40 + 192 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 192 = 40 + 152 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 152 = 40 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 112 = 40 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 72 = 40 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win11.lo win11.hi 1 (win11.ones 1) = true := by
  change rowCheck 2366 2450 1 ⟨122, 166, 53, 53, 24, 1, 88052⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win11.o2: S=133, D=181, w=58, t=57, u=26, g=2, A=81334
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 566, 591, 615, 638, 660, 681, 701, 720, 738, 755, 771, 786, 800, 813, 825, 836, 846, 855, 863, 870, 876, 881, 885, 888]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861]
private theorem hMF_o2 : cFastB 58 57 26 239 57 58 = 890 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 890 = 29 := by decide +kernel
private theorem hML_o2 : buildCMid 58 57 26 239 (nmin (181 + 1) 57) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 890 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 181 58 57 26 = (136199, 14231678, 5082308) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 133 58 57 26 80 102 0 = 764816 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 133 58 57 26 80 22 764816 = 5024581 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 133 58 57 26 22 0 5024581 = 5261895 := by decide +kernel
private theorem hTR_o2 : triRankFastB 133 181 58 57 26 = 5261895 := by
  apply triRankFastB_of_chunk
  rw [show 181 + 1 = 80 + 102 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 102 = 80 + 22 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 181 58 57 26 239 2 29 cML_o2 rIL_o2 890 40 257 0 0 = (960701, 5777567) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 181 58 57 26 239 2 29 cML_o2 rIL_o2 890 40 217 960701 5777567 = (5394244, 60463771) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 181 58 57 26 239 2 29 cML_o2 rIL_o2 890 40 177 5394244 60463771 = (9444680, 214812763) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 181 58 57 26 239 2 29 cML_o2 rIL_o2 890 40 137 9444680 214812763 = (12091400, 417652223) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 181 58 57 26 239 2 29 cML_o2 rIL_o2 890 40 97 12091400 417652223 = (13321430, 558356246) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 181 58 57 26 239 2 29 cML_o2 rIL_o2 890 40 57 13321430 558356246 = (13489475, 583056089) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 181 58 57 26 239 2 29 cML_o2 rIL_o2 890 40 17 13489475 583056089 = (13489475, 583056089) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 181 58 57 26 239 2 29 cML_o2 rIL_o2 890 17 0 13489475 583056089 = (13489475, 583056089) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 181 58 57 26 239 2 = (13489475, 583056089) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 58 + 239 = 40 + 257 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 257 = 40 + 217 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 217 = 40 + 177 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 177 = 40 + 137 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 137 = 40 + 97 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 97 = 40 + 57 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 57 = 40 + 17 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  exact hPK_o2_7
private theorem row_o2_ok : rowCheck win11.lo win11.hi 1 (win11.ones 2) = true := by
  change rowCheck 2366 2450 1 ⟨133, 181, 58, 57, 26, 2, 81334⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win11.o3: S=148, D=201, w=64, t=63, u=30, g=3, A=4196
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 650, 679, 707, 734, 760, 785, 809, 832, 854, 875, 895, 914, 932, 949, 965, 980, 994, 1007, 1019, 1030, 1040, 1049, 1057, 1064, 1070, 1075, 1079, 1082]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071]
private theorem hMF_o3 : cFastB 64 63 30 265 63 64 = 1084 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 1084 = 32 := by decide +kernel
private theorem hML_o3 : buildCMid 64 63 30 265 (nmin (201 + 1) 63) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 1084 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 201 64 63 30 = (184312, 21371405, 7619648) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 148 64 63 30 80 122 0 = 837177 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 148 64 63 30 80 42 837177 = 6435844 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 148 64 63 30 42 0 6435844 = 7948272 := by decide +kernel
private theorem hTR_o3 : triRankFastB 148 201 64 63 30 = 7948272 := by
  apply triRankFastB_of_chunk
  rw [show 201 + 1 = 80 + 122 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 122 = 80 + 42 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 201 64 63 30 265 3 32 cML_o3 rIL_o3 1084 40 289 0 0 = (1073751, 7526559) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 201 64 63 30 265 3 32 cML_o3 rIL_o3 1084 40 249 1073751 7526559 = (6660823, 76057811) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 201 64 63 30 265 3 32 cML_o3 rIL_o3 1084 40 209 6660823 76057811 = (12495726, 278170410) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 201 64 63 30 265 3 32 cML_o3 rIL_o3 1084 40 169 12495726 278170410 = (16654326, 579701250) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 201 64 63 30 265 3 32 cML_o3 rIL_o3 1084 40 129 16654326 579701250 = (19078527, 849645024) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 201 64 63 30 265 3 32 cML_o3 rIL_o3 1084 40 89 19078527 849645024 = (19871417, 966609249) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 201 64 63 30 265 3 32 cML_o3 rIL_o3 1084 40 49 19871417 966609249 = (19898618, 971504822) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 201 64 63 30 265 3 32 cML_o3 rIL_o3 1084 40 9 19898618 971504822 = (19898618, 971504822) := by decide +kernel
private theorem hPK_o3_8 : pluckerChunk 201 64 63 30 265 3 32 cML_o3 rIL_o3 1084 9 0 19898618 971504822 = (19898618, 971504822) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 201 64 63 30 265 3 = (19898618, 971504822) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 64 + 265 = 40 + 289 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 289 = 40 + 249 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 249 = 40 + 209 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 209 = 40 + 169 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 169 = 40 + 129 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 129 = 40 + 89 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 89 = 40 + 49 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  rw [show 49 = 40 + 9 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_7]
  exact hPK_o3_8
private theorem row_o3_ok : rowCheck win11.lo win11.hi 1 (win11.ones 3) = true := by
  change rowCheck 2366 2450 1 ⟨148, 201, 64, 63, 30, 3, 4196⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win11.o4: S=161, D=219, w=70, t=70, u=32, g=4, A=2764
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 726, 759, 791, 822, 852, 881, 909, 936, 962, 987, 1011, 1034, 1056, 1077, 1097, 1116, 1134, 1151, 1167, 1182, 1196, 1209, 1221, 1232, 1242, 1251, 1259, 1266, 1272, 1277, 1281, 1284, 1286]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266]
private theorem hMF_o4 : cFastB 70 70 32 289 70 70 = 1287 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1287 = 35 := by decide +kernel
private theorem hML_o4 : buildCMid 70 70 32 289 (nmin (219 + 1) 70) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1287 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 219 70 70 32 = (238095, 30098211, 10756097) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 161 70 70 32 80 140 0 = 901770 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 161 70 70 32 80 60 901770 = 7301223 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 161 70 70 32 60 0 7301223 = 11130752 := by decide +kernel
private theorem hTR_o4 : triRankFastB 161 219 70 70 32 = 11130752 := by
  apply triRankFastB_of_chunk
  rw [show 219 + 1 = 80 + 140 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 140 = 80 + 60 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 219 70 70 32 289 4 35 cML_o4 rIL_o4 1287 40 319 0 0 = (1174901, 9406773) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 219 70 70 32 289 4 35 cML_o4 rIL_o4 1287 40 279 1174901 9406773 = (7781914, 92271667) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 219 70 70 32 289 4 35 cML_o4 rIL_o4 1287 40 239 7781914 92271667 = (15646974, 341487768) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 219 70 70 32 289 4 35 cML_o4 rIL_o4 1287 40 199 15646974 341487768 = (21584814, 747173640) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 219 70 70 32 289 4 35 cML_o4 rIL_o4 1287 40 159 21584814 747173640 = (25463754, 1164559960) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 219 70 70 32 289 4 35 cML_o4 rIL_o4 1287 40 119 25463754 1164559960 = (27300593, 1431808357) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 219 70 70 32 289 4 35 cML_o4 rIL_o4 1287 40 79 27300593 1431808357 = (27601838, 1485839979) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 219 70 70 32 289 4 35 cML_o4 rIL_o4 1287 40 39 27601838 1485839979 = (27601838, 1485839979) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 219 70 70 32 289 4 35 cML_o4 rIL_o4 1287 39 0 27601838 1485839979 = (27601838, 1485839979) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 219 70 70 32 289 4 = (27601838, 1485839979) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 70 + 289 = 40 + 319 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 319 = 40 + 279 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 279 = 40 + 239 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 239 = 40 + 199 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 199 = 40 + 159 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 159 = 40 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 119 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  exact hPK_o4_8
private theorem row_o4_ok : rowCheck win11.lo win11.hi 1 (win11.ones 4) = true := by
  change rowCheck 2366 2450 1 ⟨161, 219, 70, 70, 32, 4, 2764⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win11.o5: S=171, D=233, w=74, t=74, u=35, g=5, A=2989
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 738, 774, 810, 845, 879, 912, 944, 975, 1005, 1034, 1062, 1089, 1115, 1140, 1164, 1187, 1209, 1230, 1250, 1269, 1287, 1304, 1320, 1335, 1349, 1362, 1374, 1385, 1395, 1404, 1412, 1419, 1425, 1430, 1434, 1437, 1439]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437]
private theorem hMF_o5 : cFastB 74 74 35 307 74 74 = 1440 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1440 = 37 := by decide +kernel
private theorem hML_o5 : buildCMid 74 74 35 307 (nmin (233 + 1) 74) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1440 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 233 74 74 35 = (283680, 38123160, 13582590) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 171 74 74 35 80 154 0 = 925807 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 171 74 74 35 80 74 925807 = 7709375 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 171 74 74 35 74 0 7709375 = 14063495 := by decide +kernel
private theorem hTR_o5 : triRankFastB 171 233 74 74 35 = 14063495 := by
  apply triRankFastB_of_chunk
  rw [show 233 + 1 = 80 + 154 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 154 = 80 + 74 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 233 74 74 35 307 5 37 cML_o5 rIL_o5 1440 40 341 0 0 = (1252251, 11275731) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 233 74 74 35 307 5 37 cML_o5 rIL_o5 1440 40 301 1252251 11275731 = (8557121, 107678680) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 233 74 74 35 307 5 37 cML_o5 rIL_o5 1440 40 261 8557121 107678680 = (18133454, 398407894) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 233 74 74 35 307 5 37 cML_o5 rIL_o5 1440 40 221 18133454 398407894 = (25602886, 892489374) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 233 74 74 35 307 5 37 cML_o5 rIL_o5 1440 40 181 25602886 892489374 = (30769926, 1438017854) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 233 74 74 35 307 5 37 cML_o5 rIL_o5 1440 40 141 30769926 1438017854 = (33634192, 1851066024) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 233 74 74 35 307 5 37 cML_o5 rIL_o5 1440 40 101 33634192 1851066024 = (34454402, 1998890041) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 233 74 74 35 307 5 37 cML_o5 rIL_o5 1440 40 61 34454402 1998890041 = (34471426, 2002538761) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 233 74 74 35 307 5 37 cML_o5 rIL_o5 1440 40 21 34471426 2002538761 = (34471426, 2002538761) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 233 74 74 35 307 5 37 cML_o5 rIL_o5 1440 21 0 34471426 2002538761 = (34471426, 2002538761) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 233 74 74 35 307 5 = (34471426, 2002538761) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 74 + 307 = 40 + 341 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 341 = 40 + 301 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 301 = 40 + 261 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 261 = 40 + 221 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 221 = 40 + 181 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 181 = 40 + 141 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 141 = 40 + 101 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 101 = 40 + 61 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 61 = 40 + 21 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  exact hPK_o5_9
private theorem row_o5_ok : rowCheck win11.lo win11.hi 1 (win11.ones 5) = true := by
  change rowCheck 2366 2450 1 ⟨171, 233, 74, 74, 35, 5, 2989⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win11.o6: S=179, D=243, w=78, t=78, u=37, g=6, A=3532
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 779, 817, 855, 893, 930, 966, 1001, 1035, 1068, 1100, 1131, 1161, 1190, 1218, 1245, 1271, 1296, 1320, 1343, 1365, 1386, 1406, 1425, 1443, 1460, 1476, 1491, 1505, 1518, 1530, 1541, 1551, 1560, 1568, 1575, 1581, 1586, 1590, 1593, 1595]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577]
private theorem hMF_o6 : cFastB 78 78 37 321 78 78 = 1596 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1596 = 39 := by decide +kernel
private theorem hML_o6 : buildCMid 78 78 37 321 (nmin (243 + 1) 78) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1596 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 243 78 78 37 = (327180, 45919181, 16512957) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 179 78 78 37 80 164 0 = 1019216 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 179 78 78 37 80 84 1019216 = 8339973 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 179 78 78 37 80 4 8339973 = 17024397 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 179 78 78 37 4 0 17024397 = 17027932 := by decide +kernel
private theorem hTR_o6 : triRankFastB 179 243 78 78 37 = 17027932 := by
  apply triRankFastB_of_chunk
  rw [show 243 + 1 = 80 + 164 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 164 = 80 + 84 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 84 = 80 + 4 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  exact hTR_o6_3
private theorem hPK_o6_0 : pluckerChunk 243 78 78 37 321 6 39 cML_o6 rIL_o6 1596 40 359 0 0 = (1305801, 13062033) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 243 78 78 37 321 6 39 cML_o6 rIL_o6 1596 40 319 1305801 13062033 = (9061654, 121805053) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 243 78 78 37 321 6 39 cML_o6 rIL_o6 1596 40 279 9061654 121805053 = (20269567, 448895645) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 243 78 78 37 321 6 39 cML_o6 rIL_o6 1596 40 239 20269567 448895645 = (29203919, 1020632542) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 243 78 78 37 321 6 39 cML_o6 rIL_o6 1596 40 199 29203919 1020632542 = (35589919, 1681241022) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 243 78 78 37 321 6 39 cML_o6 rIL_o6 1596 40 159 35589919 1681241022 = (39422324, 2227098327) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 243 78 78 37 321 6 39 cML_o6 rIL_o6 1596 40 119 39422324 2227098327 = (40840979, 2481718740) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 243 78 78 37 321 6 39 cML_o6 rIL_o6 1596 40 79 40840979 2481718740 = (40944290, 2503723242) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 243 78 78 37 321 6 39 cML_o6 rIL_o6 1596 40 39 40944290 2503723242 = (40944290, 2503723242) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 243 78 78 37 321 6 39 cML_o6 rIL_o6 1596 39 0 40944290 2503723242 = (40944290, 2503723242) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 243 78 78 37 321 6 = (40944290, 2503723242) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 78 + 321 = 40 + 359 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 359 = 40 + 319 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 319 = 40 + 279 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 279 = 40 + 239 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 239 = 40 + 199 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 199 = 40 + 159 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 159 = 40 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 119 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  exact hPK_o6_9
private theorem row_o6_ok : rowCheck win11.lo win11.hi 1 (win11.ones 6) = true := by
  change rowCheck 2366 2450 1 ⟨179, 243, 78, 78, 37, 6, 3532⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win11.o7: S=179, D=243, w=78, t=78, u=37, g=7, A=293699
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 779, 817, 855, 893, 930, 966, 1001, 1035, 1068, 1100, 1131, 1161, 1190, 1218, 1245, 1271, 1296, 1320, 1343, 1365, 1386, 1406, 1425, 1443, 1460, 1476, 1491, 1505, 1518, 1530, 1541, 1551, 1560, 1568, 1575, 1581, 1586, 1590, 1593, 1595]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556]
private theorem hMF_o7 : cFastB 78 78 37 321 78 78 = 1596 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1596 = 39 := by decide +kernel
private theorem hML_o7 : buildCMid 78 78 37 321 (nmin (243 + 1) 78) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1596 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 243 78 78 37 = (327180, 45919181, 16512957) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 179 78 78 37 80 164 0 = 1019216 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 179 78 78 37 80 84 1019216 = 8339973 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 179 78 78 37 80 4 8339973 = 17024397 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 179 78 78 37 4 0 17024397 = 17027932 := by decide +kernel
private theorem hTR_o7 : triRankFastB 179 243 78 78 37 = 17027932 := by
  apply triRankFastB_of_chunk
  rw [show 243 + 1 = 80 + 164 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 164 = 80 + 84 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 84 = 80 + 4 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 243 78 78 37 321 7 39 cML_o7 rIL_o7 1596 40 359 0 0 = (1299851, 14302545) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 243 78 78 37 321 7 39 cML_o7 rIL_o7 1596 40 319 1299851 14302545 = (9016554, 130230639) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 243 78 78 37 321 7 39 cML_o7 rIL_o7 1596 40 279 9016554 130230639 = (20124165, 471550074) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 243 78 78 37 321 7 39 cML_o7 rIL_o7 1596 40 239 20124165 471550074 = (28922761, 1053444611) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 243 78 78 37 321 7 39 cML_o7 rIL_o7 1596 40 199 28922761 1053444611 = (35171001, 1713451851) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 243 78 78 37 321 7 39 cML_o7 rIL_o7 1596 40 159 35171001 1713451851 = (38865657, 2247688963) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 243 78 78 37 321 7 39 cML_o7 rIL_o7 1596 40 119 38865657 2247688963 = (40167122, 2483976975) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 243 78 78 37 321 7 39 cML_o7 rIL_o7 1596 40 79 40167122 2483976975 = (40244067, 2500535378) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 243 78 78 37 321 7 39 cML_o7 rIL_o7 1596 40 39 40244067 2500535378 = (40244067, 2500535378) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 243 78 78 37 321 7 39 cML_o7 rIL_o7 1596 39 0 40244067 2500535378 = (40244067, 2500535378) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 243 78 78 37 321 7 = (40244067, 2500535378) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 78 + 321 = 40 + 359 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 359 = 40 + 319 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 319 = 40 + 279 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 279 = 40 + 239 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 239 = 40 + 199 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 199 = 40 + 159 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 159 = 40 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 119 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  exact hPK_o7_9
private theorem row_o7_ok : rowCheck win11.lo win11.hi 1 (win11.ones 7) = true := by
  change rowCheck 2366 2450 1 ⟨179, 243, 78, 78, 37, 7, 293699⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win11.o8: S=188, D=256, w=82, t=81, u=38, g=8, A=148227
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 819, 858, 897, 936, 975, 1014, 1052, 1089, 1125, 1160, 1194, 1227, 1259, 1290, 1320, 1349, 1377, 1404, 1430, 1455, 1479, 1502, 1524, 1545, 1565, 1584, 1602, 1619, 1635, 1650, 1664, 1677, 1689, 1700, 1710, 1719, 1727, 1734, 1740, 1745, 1749, 1752]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741]
private theorem hMF_o8 : cFastB 82 81 38 338 81 82 = 1754 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1754 = 41 := by decide +kernel
private theorem hML_o8 : buildCMid 82 81 38 338 (nmin (256 + 1) 81) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1754 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 256 82 81 38 = (378905, 56004650, 20078060) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 188 82 81 38 80 177 0 = 1032689 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 188 82 81 38 80 97 1032689 = 8628328 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 188 82 81 38 80 17 8628328 = 20459914 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 188 82 81 38 17 0 20459914 = 20630458 := by decide +kernel
private theorem hTR_o8 : triRankFastB 188 256 82 81 38 = 20630458 := by
  apply triRankFastB_of_chunk
  rw [show 256 + 1 = 80 + 177 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 177 = 80 + 97 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 97 = 80 + 17 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 256 82 81 38 338 8 41 cML_o8 rIL_o8 1754 40 380 0 0 = (1371251, 16457264) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 256 82 81 38 338 8 41 cML_o8 rIL_o8 1754 40 340 1371251 16457264 = (9566738, 147543175) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 256 82 81 38 338 8 41 cML_o8 rIL_o8 1754 40 300 9566738 147543175 = (22613768, 534277344) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 256 82 81 38 338 8 41 cML_o8 rIL_o8 1754 40 260 22613768 534277344 = (33214093, 1212995955) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 256 82 81 38 338 8 41 cML_o8 rIL_o8 1754 40 220 33214093 1212995955 = (41016693, 2020744215) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 256 82 81 38 338 8 41 cML_o8 rIL_o8 1754 40 180 41016693 2020744215 = (46012893, 2734196475) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 256 82 81 38 338 8 41 cML_o8 rIL_o8 1754 40 140 46012893 2734196475 = (48255579, 3139443103) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 256 82 81 38 338 8 41 cML_o8 rIL_o8 1754 40 100 48255579 3139443103 = (48588535, 3211129565) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 256 82 81 38 338 8 41 cML_o8 rIL_o8 1754 40 60 48588535 3211129565 = (48588535, 3211129565) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 256 82 81 38 338 8 41 cML_o8 rIL_o8 1754 40 20 48588535 3211129565 = (48588535, 3211129565) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 256 82 81 38 338 8 41 cML_o8 rIL_o8 1754 20 0 48588535 3211129565 = (48588535, 3211129565) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 256 82 81 38 338 8 = (48588535, 3211129565) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 82 + 338 = 40 + 380 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 380 = 40 + 340 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 340 = 40 + 300 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 300 = 40 + 260 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 260 = 40 + 220 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 220 = 40 + 180 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 180 = 40 + 140 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 140 = 40 + 100 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 100 = 40 + 60 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 60 = 40 + 20 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  exact hPK_o8_10
private theorem row_o8_ok : rowCheck win11.lo win11.hi 1 (win11.ones 8) = true := by
  change rowCheck 2366 2450 1 ⟨188, 256, 82, 81, 38, 8, 148227⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win11.o9: S=152, D=207, w=65, t=65, u=29, g=1, A=790
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 675, 704, 732, 759, 785, 810, 834, 857, 879, 900, 920, 939, 957, 974, 990, 1005, 1019, 1032, 1044, 1055, 1065, 1074, 1082, 1089, 1095, 1100, 1104, 1107, 1109]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086]
private theorem hMF_o9 : cFastB 65 65 29 272 65 65 = 1110 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1110 = 33 := by decide +kernel
private theorem hML_o9 : buildCMid 65 65 29 272 (nmin (207 + 1) 65) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1110 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 207 65 65 29 = (194805, 23223050, 8157265) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 152 65 65 29 80 128 0 = 806149 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 152 65 65 29 80 48 806149 = 6481754 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 152 65 65 29 48 0 6481754 = 8614764 := by decide +kernel
private theorem hTR_o9 : triRankFastB 152 207 65 65 29 = 8614764 := by
  apply triRankFastB_of_chunk
  rw [show 207 + 1 = 80 + 128 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 128 = 80 + 48 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 207 65 65 29 272 1 33 cML_o9 rIL_o9 1110 40 297 0 0 = (1121351, 5615769) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 207 65 65 29 272 1 33 cML_o9 rIL_o9 1110 40 257 1121351 5615769 = (7052846, 64586398) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 207 65 65 29 272 1 33 cML_o9 rIL_o9 1110 40 217 7052846 64586398 = (13497163, 256210287) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 207 65 65 29 272 1 33 cML_o9 rIL_o9 1110 40 177 13497163 256210287 = (18274664, 573475947) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 207 65 65 29 272 1 33 cML_o9 rIL_o9 1110 40 137 18274664 573475947 = (21276264, 890212047) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 207 65 65 29 272 1 33 cML_o9 rIL_o9 1110 40 97 21276264 890212047 = (22539009, 1070480557) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 207 65 65 29 272 1 33 cML_o9 rIL_o9 1110 40 57 22539009 1070480557 = (22668764, 1093221879) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 207 65 65 29 272 1 33 cML_o9 rIL_o9 1110 40 17 22668764 1093221879 = (22668764, 1093221879) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 207 65 65 29 272 1 33 cML_o9 rIL_o9 1110 17 0 22668764 1093221879 = (22668764, 1093221879) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 207 65 65 29 272 1 = (22668764, 1093221879) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 65 + 272 = 40 + 297 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 297 = 40 + 257 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 257 = 40 + 217 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 217 = 40 + 177 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 177 = 40 + 137 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 137 = 40 + 97 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 97 = 40 + 57 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 57 = 40 + 17 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  exact hPK_o9_8
private theorem row_o9_ok : rowCheck win11.lo win11.hi 1 (win11.ones 9) = true := by
  change rowCheck 2366 2450 1 ⟨152, 207, 65, 65, 29, 1, 790⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win11.h0: S=44, D=60, w=18, t=18, u=8, g=1, A=80
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 71, 78, 84, 89, 93, 96, 98]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97]
private theorem hMF_h0 : cFastB 18 18 8 78 18 18 = 99 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 99 = 9 := by decide +kernel
private theorem hML_h0 : buildCMid 18 18 8 78 (nmin (60 + 1) 18) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 99 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 60 18 18 8 = (5148, 176781, 59034) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 44 18 18 8 61 0 0 = 67274 := by decide +kernel
private theorem hTR_h0 : triRankFastB 44 60 18 18 8 = 67274 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 60 18 18 8 78 1 9 cML_h0 rIL_h0 99 40 56 0 0 = (119148, 1069640) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 60 18 18 8 78 1 9 cML_h0 rIL_h0 99 40 16 119148 1069640 = (164126, 2528889) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 60 18 18 8 78 1 9 cML_h0 rIL_h0 99 16 0 164126 2528889 = (164126, 2528889) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 60 18 18 8 78 1 = (164126, 2528889) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 18 + 78 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  exact hPK_h0_2
private theorem row_h0_ok : rowCheck win11.lo win11.hi 2 (win11.h0) = true := by
  change rowCheck 2366 2450 2 ⟨44, 60, 18, 18, 8, 1, 80⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win11.h1: S=125, D=169, w=55, t=55, u=26, g=16, A=168
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 485, 510, 534, 557, 579, 600, 620, 639, 657, 674, 690, 705, 719, 732, 744, 755, 765, 774, 782, 789, 795, 800, 804, 807, 809]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553, 584, 616, 648, 681, 714, 748, 782]
private theorem hMF_h1 : cFastB 55 55 26 224 55 55 = 810 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 810 = 28 := by decide +kernel
private theorem hML_h1 : buildCMid 55 55 26 224 (nmin (169 + 1) 55) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 16 810 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 169 55 55 26 = (115425, 11285595, 4098060) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 125 55 55 26 80 90 0 = 780748 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 125 55 55 26 80 10 780748 = 4191789 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 125 55 55 26 10 0 4191789 = 4217804 := by decide +kernel
private theorem hTR_h1 : triRankFastB 125 169 55 55 26 = 4217804 := by
  apply triRankFastB_of_chunk
  rw [show 169 + 1 = 80 + 90 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  rw [show 90 = 80 + 10 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_1]
  exact hTR_h1_2
private theorem hPK_h1_0 : pluckerChunk 169 55 55 26 224 16 28 cML_h1 rIL_h1 810 40 239 0 0 = (806001, 16137567) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 169 55 55 26 224 16 28 cML_h1 rIL_h1 810 40 199 806001 16137567 = (4126343, 115690057) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 169 55 55 26 224 16 28 cML_h1 rIL_h1 810 40 159 4126343 115690057 = (6592983, 275995397) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 169 55 55 26 224 16 28 cML_h1 rIL_h1 810 40 119 6592983 275995397 = (7763773, 397128613) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 169 55 55 26 224 16 28 cML_h1 rIL_h1 810 40 79 7763773 397128613 = (7900923, 415876475) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 169 55 55 26 224 16 28 cML_h1 rIL_h1 810 40 39 7900923 415876475 = (7900923, 415876475) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 169 55 55 26 224 16 28 cML_h1 rIL_h1 810 39 0 7900923 415876475 = (7900923, 415876475) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 169 55 55 26 224 16 = (7900923, 415876475) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 55 + 224 = 40 + 239 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 239 = 40 + 199 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 199 = 40 + 159 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 159 = 40 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 119 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  exact hPK_h1_6
private theorem row_h1_ok : rowCheck win11.lo win11.hi 2 (win11.h1) = true := by
  change rowCheck 2366 2450 2 ⟨125, 169, 55, 55, 26, 16, 168⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win11_ok : windowCheck win11 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
