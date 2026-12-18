import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win11.o0: S=106, D=144, w=45, t=45, u=20, g=0, A=54810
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
private theorem row_o0_ok : rowCheck win11.lo win11.hi 1 (win11.ones 0) = true := by
  change rowCheck 2941 3090 1 ⟨106, 144, 45, 45, 20, 0, 54810⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win11.o1: S=117, D=159, w=51, t=51, u=24, g=1, A=258815
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 424, 447, 469, 490, 510, 529, 547, 564, 580, 595, 609, 622, 634, 645, 655, 664, 672, 679, 685, 690, 694, 697, 699]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699]
private theorem hMF_o1 : cFastB 51 51 24 210 51 51 = 700 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 700 = 26 := by decide +kernel
private theorem hML_o1 : buildCMid 51 51 24 210 (nmin (159 + 1) 51) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 700 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 159 51 51 24 = (94150, 8644300, 3098850) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 117 51 51 24 80 80 0 = 695611 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 117 51 51 24 80 0 695611 = 3207641 := by decide +kernel
private theorem hTR_o1 : triRankFastB 117 159 51 51 24 = 3207641 := by
  apply triRankFastB_of_chunk
  rw [show 159 + 1 = 80 + 80 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  exact hTR_o1_1
private theorem hPK_o1_0 : pluckerChunk 159 51 51 24 210 1 26 cML_o1 rIL_o1 700 40 221 0 0 = (835751, 4195497) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 159 51 51 24 210 1 26 cML_o1 rIL_o1 700 40 181 835751 4195497 = (4058961, 45747025) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 159 51 51 24 210 1 26 cML_o1 rIL_o1 700 40 141 4058961 45747025 = (6589425, 153338397) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 159 51 51 24 210 1 26 cML_o1 rIL_o1 700 40 101 6589425 153338397 = (8003426, 267892501) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 159 51 51 24 210 1 26 cML_o1 rIL_o1 700 40 61 8003426 267892501 = (8379976, 311507182) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 159 51 51 24 210 1 26 cML_o1 rIL_o1 700 40 21 8379976 311507182 = (8382150, 311830091) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 159 51 51 24 210 1 26 cML_o1 rIL_o1 700 21 0 8382150 311830091 = (8382150, 311830091) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 159 51 51 24 210 1 = (8382150, 311830091) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 51 + 210 = 40 + 221 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 221 = 40 + 181 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 181 = 40 + 141 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 141 = 40 + 101 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 101 = 40 + 61 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 61 = 40 + 21 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win11.lo win11.hi 1 (win11.ones 1) = true := by
  change rowCheck 2941 3090 1 ⟨117, 159, 51, 51, 24, 1, 258815⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win11.o2: S=130, D=177, w=56, t=56, u=26, g=2, A=233972
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 512, 537, 561, 584, 606, 627, 647, 666, 684, 701, 717, 732, 746, 759, 771, 782, 792, 801, 809, 816, 822, 827, 831, 834, 836]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832]
private theorem hMF_o2 : cFastB 56 56 26 233 56 56 = 837 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 837 = 28 := by decide +kernel
private theorem hML_o2 : buildCMid 56 56 26 233 (nmin (177 + 1) 56) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 837 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 177 56 56 26 = (125550, 12810006, 4538412) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 130 56 56 26 80 98 0 = 728769 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 130 56 56 26 80 18 728769 = 4614612 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 130 56 56 26 18 0 4614612 = 4748277 := by decide +kernel
private theorem hTR_o2 : triRankFastB 130 177 56 56 26 = 4748277 := by
  apply triRankFastB_of_chunk
  rw [show 177 + 1 = 80 + 98 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 98 = 80 + 18 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 177 56 56 26 233 2 28 cML_o2 rIL_o2 837 40 249 0 0 = (936901, 5635411) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 177 56 56 26 233 2 28 cML_o2 rIL_o2 837 40 209 936901 5635411 = (5086220, 58642690) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 177 56 56 26 233 2 28 cML_o2 rIL_o2 837 40 169 5086220 58642690 = (8728665, 204147088) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 177 56 56 26 233 2 28 cML_o2 rIL_o2 837 40 129 8728665 204147088 = (11044205, 386259988) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 177 56 56 26 233 2 28 cML_o2 rIL_o2 837 40 89 11044205 386259988 = (12034333, 501082619) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 177 56 56 26 233 2 28 cML_o2 rIL_o2 837 40 49 12034333 501082619 = (12129589, 515160184) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 177 56 56 26 233 2 28 cML_o2 rIL_o2 837 40 9 12129589 515160184 = (12129589, 515160184) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 177 56 56 26 233 2 28 cML_o2 rIL_o2 837 9 0 12129589 515160184 = (12129589, 515160184) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 177 56 56 26 233 2 = (12129589, 515160184) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 56 + 233 = 40 + 249 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 249 = 40 + 209 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 209 = 40 + 169 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 169 = 40 + 129 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 129 = 40 + 89 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 89 = 40 + 49 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 49 = 40 + 9 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  exact hPK_o2_7
private theorem row_o2_ok : rowCheck win11.lo win11.hi 1 (win11.ones 2) = true := by
  change rowCheck 2941 3090 1 ⟨130, 177, 56, 56, 26, 2, 233972⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win11.o3: S=144, D=196, w=62, t=62, u=29, g=3, A=11554
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 614, 642, 669, 695, 720, 744, 767, 789, 810, 830, 849, 867, 884, 900, 915, 929, 942, 954, 965, 975, 984, 992, 999, 1005, 1010, 1014, 1017, 1019]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006]
private theorem hMF_o3 : cFastB 62 62 29 258 62 62 = 1020 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 1020 = 31 := by decide +kernel
private theorem hML_o3 : buildCMid 62 62 29 258 (nmin (196 + 1) 62) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 1020 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 196 62 62 29 = (169320, 19130525, 6783300) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 144 62 62 29 80 117 0 = 795399 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 144 62 62 29 80 37 795399 = 6032489 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 144 62 62 29 37 0 6032489 = 7091469 := by decide +kernel
private theorem hTR_o3 : triRankFastB 144 196 62 62 29 = 7091469 := by
  apply triRankFastB_of_chunk
  rw [show 196 + 1 = 80 + 117 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 117 = 80 + 37 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 196 62 62 29 258 3 31 cML_o3 rIL_o3 1020 40 280 0 0 = (1044001, 7319114) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 196 62 62 29 258 3 31 cML_o3 rIL_o3 1020 40 240 1044001 7319114 = (6297811, 73612635) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 196 62 62 29 258 3 31 cML_o3 rIL_o3 1020 40 200 6297811 73612635 = (11546915, 264787425) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 196 62 62 29 258 3 31 cML_o3 rIL_o3 1020 40 160 11546915 264787425 = (15203475, 537841585) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 196 62 62 29 258 3 31 cML_o3 rIL_o3 1020 40 120 15203475 537841585 = (17228180, 767248265) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 196 62 62 29 258 3 31 cML_o3 rIL_o3 1020 40 80 17228180 767248265 = (17776580, 848753175) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 196 62 62 29 258 3 31 cML_o3 rIL_o3 1020 40 40 17776580 848753175 = (17782430, 849818498) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 196 62 62 29 258 3 31 cML_o3 rIL_o3 1020 40 0 17782430 849818498 = (17782430, 849818498) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 196 62 62 29 258 3 = (17782430, 849818498) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 62 + 258 = 40 + 280 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 280 = 40 + 240 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 240 = 40 + 200 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 200 = 40 + 160 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 160 = 40 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 120 = 40 + 80 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 80 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  exact hPK_o3_7
private theorem row_o3_ok : rowCheck win11.lo win11.hi 1 (win11.ones 3) = true := by
  change rowCheck 2941 3090 1 ⟨144, 196, 62, 62, 29, 3, 11554⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win11.o4: S=160, D=217, w=69, t=68, u=32, g=4, A=5225
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 726, 758, 789, 819, 848, 876, 903, 929, 954, 978, 1001, 1023, 1044, 1064, 1083, 1101, 1118, 1134, 1149, 1163, 1176, 1188, 1199, 1209, 1218, 1226, 1233, 1239, 1244, 1248, 1251]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230]
private theorem hMF_o4 : cFastB 69 68 32 286 68 69 = 1253 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1253 = 35 := by decide +kernel
private theorem hML_o4 : buildCMid 69 68 32 286 (nmin (217 + 1) 68) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1253 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 217 69 68 32 = (229960, 28782655, 10247670) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 160 69 68 32 80 138 0 = 897006 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 160 69 68 32 80 58 897006 = 7210604 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 160 69 68 32 58 0 7210604 = 10738139 := by decide +kernel
private theorem hTR_o4 : triRankFastB 160 217 69 68 32 = 10738139 := by
  apply triRankFastB_of_chunk
  rw [show 217 + 1 = 80 + 138 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 138 = 80 + 58 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 217 69 68 32 286 4 35 cML_o4 rIL_o4 1253 40 315 0 0 = (1163001, 9311895) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 217 69 68 32 286 4 35 cML_o4 rIL_o4 1253 40 275 1163001 9311895 = (7639541, 91213693) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 217 69 68 32 286 4 35 cML_o4 rIL_o4 1253 40 235 7639541 91213693 = (15181919, 335990158) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 217 69 68 32 286 4 35 cML_o4 rIL_o4 1253 40 195 15181919 335990158 = (20831878, 728274990) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 217 69 68 32 286 4 35 cML_o4 rIL_o4 1253 40 155 20831878 728274990 = (24477138, 1124426490) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 217 69 68 32 286 4 35 cML_o4 rIL_o4 1253 40 115 24477138 1124426490 = (26140187, 1367876557) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 217 69 68 32 286 4 35 cML_o4 rIL_o4 1253 40 75 26140187 1367876557 = (26376833, 1410429333) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 217 69 68 32 286 4 35 cML_o4 rIL_o4 1253 40 35 26376833 1410429333 = (26376833, 1410429333) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 217 69 68 32 286 4 35 cML_o4 rIL_o4 1253 35 0 26376833 1410429333 = (26376833, 1410429333) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 217 69 68 32 286 4 = (26376833, 1410429333) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 69 + 286 = 40 + 315 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 315 = 40 + 275 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 275 = 40 + 235 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 235 = 40 + 195 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 195 = 40 + 155 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 155 = 40 + 115 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 115 = 40 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 75 = 40 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  exact hPK_o4_8
private theorem row_o4_ok : rowCheck win11.lo win11.hi 1 (win11.ones 4) = true := by
  change rowCheck 2941 3090 1 ⟨160, 217, 69, 68, 32, 4, 5225⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win11.o5: S=183, D=248, w=78, t=78, u=38, g=5, A=2486
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 819, 858, 896, 933, 969, 1004, 1038, 1071, 1103, 1134, 1164, 1193, 1221, 1248, 1274, 1299, 1323, 1346, 1368, 1389, 1409, 1428, 1446, 1463, 1479, 1494, 1508, 1521, 1533, 1544, 1554, 1563, 1571, 1578, 1584, 1589, 1593, 1596, 1598]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437, 1476, 1515, 1555, 1595]
private theorem hMF_o5 : cFastB 78 78 38 326 78 78 = 1599 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1599 = 39 := by decide +kernel
private theorem hML_o5 : buildCMid 78 78 38 326 (nmin (248 + 1) 78) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1599 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 248 78 78 38 = (335790, 47972665, 16974620) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 183 78 78 38 80 169 0 = 983235 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 183 78 78 38 80 89 983235 = 8204160 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 183 78 78 38 80 9 8204160 = 17942180 := by decide +kernel
private theorem hTR_o5_3 : triRankChunk 183 78 78 38 9 0 17942180 = 17971385 := by decide +kernel
private theorem hTR_o5 : triRankFastB 183 248 78 78 38 = 17971385 := by
  apply triRankFastB_of_chunk
  rw [show 248 + 1 = 80 + 169 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 169 = 80 + 89 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  rw [show 89 = 80 + 9 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_2]
  exact hTR_o5_3
private theorem hPK_o5_0 : pluckerChunk 248 78 78 38 326 5 39 cML_o5 rIL_o5 1599 40 364 0 0 = (1341501, 12076566) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 248 78 78 38 326 5 39 cML_o5 rIL_o5 1599 40 324 1341501 12076566 = (9333891, 116063606) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 248 78 78 38 326 5 39 cML_o5 rIL_o5 1599 40 284 9333891 116063606 = (20987322, 437480882) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 248 78 78 38 326 5 39 cML_o5 rIL_o5 1599 40 244 20987322 437480882 = (30402779, 1018947693) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 248 78 78 38 326 5 39 cML_o5 rIL_o5 1599 40 204 30402779 1018947693 = (37267639, 1713628273) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 248 78 78 38 326 5 39 cML_o5 rIL_o5 1599 40 164 37267639 1713628273 = (41574099, 2317897653) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 248 78 78 38 326 5 39 cML_o5 rIL_o5 1599 40 124 41574099 2317897653 = (43398374, 2642207383) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 248 78 78 38 326 5 39 cML_o5 rIL_o5 1599 40 84 43398374 2642207383 = (43618218, 2688703695) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 248 78 78 38 326 5 39 cML_o5 rIL_o5 1599 40 44 43618218 2688703695 = (43618218, 2688703695) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 248 78 78 38 326 5 39 cML_o5 rIL_o5 1599 40 4 43618218 2688703695 = (43618218, 2688703695) := by decide +kernel
private theorem hPK_o5_10 : pluckerChunk 248 78 78 38 326 5 39 cML_o5 rIL_o5 1599 4 0 43618218 2688703695 = (43618218, 2688703695) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 248 78 78 38 326 5 = (43618218, 2688703695) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 78 + 326 = 40 + 364 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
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
private theorem row_o5_ok : rowCheck win11.lo win11.hi 1 (win11.ones 5) = true := by
  change rowCheck 2941 3090 1 ⟨183, 248, 78, 78, 38, 5, 2486⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win11.o6: S=193, D=266, w=90, t=89, u=38, g=6, A=14203
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 819, 858, 897, 936, 975, 1014, 1053, 1092, 1131, 1170, 1209, 1248, 1287, 1326, 1364, 1401, 1437, 1472, 1506, 1539, 1571, 1602, 1632, 1661, 1689, 1716, 1742, 1767, 1791, 1814, 1836, 1857, 1877, 1896, 1914, 1931, 1947, 1962, 1976, 1989, 2001, 2012, 2022, 2031, 2039, 2046, 2052, 2057, 2061, 2064]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659, 1701, 1743, 1786, 1829, 1873, 1917, 1962, 2007, 2053]
private theorem hMF_o6 : cFastB 90 89 38 356 89 90 = 2066 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 2066 = 45 := by decide +kernel
private theorem hML_o6 : buildCMid 90 89 38 356 (nmin (266 + 1) 89) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 2066 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 266 90 89 38 = (458697, 70950652, 26413148) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 193 90 89 38 80 187 0 = 1169667 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 193 90 89 38 80 107 1169667 = 9547208 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 193 90 89 38 80 27 9547208 = 24342478 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 193 90 89 38 27 0 24342478 = 24976447 := by decide +kernel
private theorem hTR_o6 : triRankFastB 193 266 90 89 38 = 24976447 := by
  apply triRankFastB_of_chunk
  rw [show 266 + 1 = 80 + 187 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 187 = 80 + 107 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 107 = 80 + 27 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  exact hTR_o6_3
private theorem hPK_o6_0 : pluckerChunk 266 90 89 38 356 6 45 cML_o6 rIL_o6 2066 40 406 0 0 = (1442651, 14426830) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 266 90 89 38 356 6 45 cML_o6 rIL_o6 2066 40 366 1442651 14426830 = (10107908, 135605960) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 266 90 89 38 356 6 45 cML_o6 rIL_o6 2066 40 326 10107908 135605960 = (26146961, 513326742) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 266 90 89 38 356 6 45 cML_o6 rIL_o6 2066 40 286 26146961 513326742 = (40114703, 1244111414) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 266 90 89 38 356 6 45 cML_o6 rIL_o6 2066 40 246 40114703 1244111414 = (50863941, 2219552326) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 266 90 89 38 356 6 45 cML_o6 rIL_o6 2066 40 206 50863941 2219552326 = (58307581, 3188793026) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 266 90 89 38 356 6 45 cML_o6 rIL_o6 2066 40 166 58307581 3188793026 = (62454256, 3889035620) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 266 90 89 38 356 6 45 cML_o6 rIL_o6 2066 40 126 62454256 3889035620 = (63747006, 4155099514) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 266 90 89 38 356 6 45 cML_o6 rIL_o6 2066 40 86 63747006 4155099514 = (63799231, 4167673335) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 266 90 89 38 356 6 45 cML_o6 rIL_o6 2066 40 46 63799231 4167673335 = (63799231, 4167673335) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 266 90 89 38 356 6 45 cML_o6 rIL_o6 2066 40 6 63799231 4167673335 = (63799231, 4167673335) := by decide +kernel
private theorem hPK_o6_11 : pluckerChunk 266 90 89 38 356 6 45 cML_o6 rIL_o6 2066 6 0 63799231 4167673335 = (63799231, 4167673335) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 266 90 89 38 356 6 = (63799231, 4167673335) := by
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
private theorem row_o6_ok : rowCheck win11.lo win11.hi 1 (win11.ones 6) = true := by
  change rowCheck 2941 3090 1 ⟨193, 266, 90, 89, 38, 6, 14203⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win11.o7: S=187, D=254, w=82, t=82, u=37, g=7, A=33402
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 779, 817, 855, 893, 931, 969, 1007, 1045, 1082, 1118, 1153, 1187, 1220, 1252, 1283, 1313, 1342, 1370, 1397, 1423, 1448, 1472, 1495, 1517, 1538, 1558, 1577, 1595, 1612, 1628, 1643, 1657, 1670, 1682, 1693, 1703, 1712, 1720, 1727, 1733, 1738, 1742, 1745, 1747]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722]
private theorem hMF_o7 : cFastB 82 82 37 336 82 82 = 1748 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1748 = 41 := by decide +kernel
private theorem hML_o7 : buildCMid 82 82 37 336 (nmin (254 + 1) 82) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1748 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 254 82 82 37 = (374072, 54916479, 19783256) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 187 82 82 37 80 175 0 = 1069501 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 187 82 82 37 80 95 1069501 = 8760256 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 187 82 82 37 80 15 8760256 = 20179221 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 187 82 82 37 15 0 20179221 = 20299241 := by decide +kernel
private theorem hTR_o7 : triRankFastB 187 254 82 82 37 = 20299241 := by
  apply triRankFastB_of_chunk
  rw [show 254 + 1 = 80 + 175 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 175 = 80 + 95 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 95 = 80 + 15 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 254 82 82 37 336 7 41 cML_o7 rIL_o7 1748 40 378 0 0 = (1365301, 15020724) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 254 82 82 37 336 7 41 cML_o7 rIL_o7 1748 40 338 1365301 15020724 = (9519484, 137329586) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 254 82 82 37 336 7 41 cML_o7 rIL_o7 1748 40 298 9519484 137329586 = (22476440, 504024151) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 254 82 82 37 336 7 41 cML_o7 rIL_o7 1748 40 258 22476440 504024151 = (33037152, 1159196405) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 254 82 82 37 336 7 41 cML_o7 rIL_o7 1748 40 218 33037152 1159196405 = (40813512, 1948127925) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 254 82 82 37 336 7 41 cML_o7 rIL_o7 1748 40 178 40813512 1948127925 = (45793072, 2648781045) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 254 82 82 37 336 7 41 cML_o7 rIL_o7 1748 40 138 45793072 2648781045 = (48032402, 3048648431) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 254 82 82 37 336 7 41 cML_o7 rIL_o7 1748 40 98 48032402 3048648431 = (48370108, 3120631660) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 254 82 82 37 336 7 41 cML_o7 rIL_o7 1748 40 58 48370108 3120631660 = (48370108, 3120631660) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 254 82 82 37 336 7 41 cML_o7 rIL_o7 1748 40 18 48370108 3120631660 = (48370108, 3120631660) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 254 82 82 37 336 7 41 cML_o7 rIL_o7 1748 18 0 48370108 3120631660 = (48370108, 3120631660) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 254 82 82 37 336 7 = (48370108, 3120631660) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 82 + 336 = 40 + 378 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 378 = 40 + 338 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 338 = 40 + 298 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 298 = 40 + 258 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 258 = 40 + 218 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 218 = 40 + 178 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 178 = 40 + 138 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 138 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  exact hPK_o7_10
private theorem row_o7_ok : rowCheck win11.lo win11.hi 1 (win11.ones 7) = true := by
  change rowCheck 2941 3090 1 ⟨187, 254, 82, 82, 37, 7, 33402⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win11.o8: S=201, D=274, w=88, t=88, u=37, g=8, A=72534
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 779, 817, 855, 893, 931, 969, 1007, 1045, 1083, 1121, 1159, 1197, 1235, 1273, 1310, 1346, 1381, 1415, 1448, 1480, 1511, 1541, 1570, 1598, 1625, 1651, 1676, 1700, 1723, 1745, 1766, 1786, 1805, 1823, 1840, 1856, 1871, 1885, 1898, 1910, 1921, 1931, 1940, 1948, 1955, 1961, 1966, 1970, 1973, 1975]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962]
private theorem hMF_o8 : cFastB 88 88 37 362 88 88 = 1976 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1976 = 44 := by decide +kernel
private theorem hML_o8 : buildCMid 88 88 37 362 (nmin (274 + 1) 88) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1976 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 274 88 88 37 = (456456, 72235150, 25734683) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 201 88 88 37 80 195 0 = 1077796 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 201 88 88 37 80 115 1077796 = 9058213 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 201 88 88 37 80 35 9058213 = 25152045 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 201 88 88 37 35 0 25152045 = 26515680 := by decide +kernel
private theorem hTR_o8 : triRankFastB 201 274 88 88 37 = 26515680 := by
  apply triRankFastB_of_chunk
  rw [show 274 + 1 = 80 + 195 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 195 = 80 + 115 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 115 = 80 + 35 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 274 88 88 37 362 8 44 cML_o8 rIL_o8 1976 40 410 0 0 = (1478351, 17739566) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 274 88 88 37 362 8 44 cML_o8 rIL_o8 1976 40 370 1478351 17739566 = (10376124, 159961447) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 274 88 88 37 362 8 44 cML_o8 rIL_o8 1976 40 330 10376124 159961447 = (26262481, 587967708) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 274 88 88 37 362 8 44 cML_o8 rIL_o8 1976 40 290 26262481 587967708 = (39852692, 1381132672) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 274 88 88 37 362 8 44 cML_o8 rIL_o8 1976 40 250 39852692 1381132672 = (50319692, 2401749232) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 274 88 88 37 362 8 44 cML_o8 rIL_o8 1976 40 210 50319692 2401749232 = (57625092, 3402932192) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 274 88 88 37 362 8 44 cML_o8 rIL_o8 1976 40 170 57625092 3402932192 = (61771258, 4132221013) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 274 88 88 37 362 8 44 cML_o8 rIL_o8 1976 40 130 61771258 4132221013 = (63104168, 4416166043) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 274 88 88 37 362 8 44 cML_o8 rIL_o8 1976 40 90 63104168 4416166043 = (63164273, 4431062149) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 274 88 88 37 362 8 44 cML_o8 rIL_o8 1976 40 50 63164273 4431062149 = (63164273, 4431062149) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 274 88 88 37 362 8 44 cML_o8 rIL_o8 1976 40 10 63164273 4431062149 = (63164273, 4431062149) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 274 88 88 37 362 8 44 cML_o8 rIL_o8 1976 10 0 63164273 4431062149 = (63164273, 4431062149) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 274 88 88 37 362 8 = (63164273, 4431062149) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 88 + 362 = 40 + 410 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 410 = 40 + 370 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 370 = 40 + 330 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 330 = 40 + 290 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 290 = 40 + 250 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 250 = 40 + 210 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 210 = 40 + 170 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 170 = 40 + 130 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 130 = 40 + 90 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 90 = 40 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 50 = 40 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  exact hPK_o8_11
private theorem row_o8_ok : rowCheck win11.lo win11.hi 1 (win11.ones 8) = true := by
  change rowCheck 2941 3090 1 ⟨201, 274, 88, 88, 37, 8, 72534⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win11.o9: S=148, D=201, w=65, t=65, u=30, g=1, A=794
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 681, 710, 738, 765, 791, 816, 840, 863, 885, 906, 926, 945, 963, 980, 996, 1011, 1025, 1038, 1050, 1061, 1071, 1080, 1088, 1095, 1101, 1106, 1110, 1113, 1115]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086]
private theorem hMF_o9 : cFastB 65 65 30 266 65 65 = 1116 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1116 = 33 := by decide +kernel
private theorem hML_o9 : buildCMid 65 65 30 266 (nmin (201 + 1) 65) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1116 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 201 65 65 30 = (189162, 21979806, 7934760) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 148 65 65 30 80 122 0 = 875242 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 148 65 65 30 80 42 875242 = 6618351 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 148 65 65 30 42 0 6618351 = 8133831 := by decide +kernel
private theorem hTR_o9 : triRankFastB 148 201 65 65 30 = 8133831 := by
  apply triRankFastB_of_chunk
  rw [show 201 + 1 = 80 + 122 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 122 = 80 + 42 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 201 65 65 30 266 1 33 cML_o9 rIL_o9 1116 40 291 0 0 = (1085651, 5438235) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 201 65 65 30 266 1 33 cML_o9 rIL_o9 1116 40 251 1085651 5438235 = (6823911, 62347869) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 201 65 65 30 266 1 33 cML_o9 rIL_o9 1116 40 211 6823911 62347869 = (13040372, 246266209) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 201 65 65 30 266 1 33 cML_o9 rIL_o9 1116 40 171 13040372 246266209 = (17581113, 546833535) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 201 65 65 30 266 1 33 cML_o9 rIL_o9 1116 40 131 17581113 546833535 = (20336353, 836575895) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 201 65 65 30 266 1 33 cML_o9 rIL_o9 1116 40 91 20336353 836575895 = (21374603, 983881756) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 201 65 65 30 266 1 33 cML_o9 rIL_o9 1116 40 51 21374603 983881756 = (21443889, 995943813) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 201 65 65 30 266 1 33 cML_o9 rIL_o9 1116 40 11 21443889 995943813 = (21443889, 995943813) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 201 65 65 30 266 1 33 cML_o9 rIL_o9 1116 11 0 21443889 995943813 = (21443889, 995943813) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 201 65 65 30 266 1 = (21443889, 995943813) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 65 + 266 = 40 + 291 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 291 = 40 + 251 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 251 = 40 + 211 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 211 = 40 + 171 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 171 = 40 + 131 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 131 = 40 + 91 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 91 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  exact hPK_o9_8
private theorem row_o9_ok : rowCheck win11.lo win11.hi 1 (win11.ones 9) = true := by
  change rowCheck 2941 3090 1 ⟨148, 201, 65, 65, 30, 1, 794⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win11.h0: S=35, D=48, w=14, t=14, u=6, g=1, A=84
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 48, 53, 57, 60, 62]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61]
private theorem hMF_h0 : cFastB 14 14 6 62 14 14 = 63 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 63 = 7 := by decide +kernel
private theorem hML_h0 : buildCMid 14 14 6 62 (nmin (48 + 1) 14) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 63 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 48 14 14 6 = (2646, 72429, 23436) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 35 14 14 6 49 0 0 = 27566 := by decide +kernel
private theorem hTR_h0 : triRankFastB 35 48 14 14 6 = 27566 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 48 14 14 6 62 1 7 cML_h0 rIL_h0 63 40 36 0 0 = (58538, 596779) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 48 14 14 6 62 1 7 cML_h0 rIL_h0 63 36 0 58538 596779 = (66238, 844996) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 48 14 14 6 62 1 = (66238, 844996) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 14 + 62 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  exact hPK_h0_1
private theorem row_h0_ok : rowCheck win11.lo win11.hi 2 (win11.h0) = true := by
  change rowCheck 2941 3090 2 ⟨35, 48, 14, 14, 6, 1, 84⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win11.h1: S=119, D=162, w=51, t=50, u=24, g=16, A=169
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 424, 447, 469, 490, 510, 529, 547, 564, 580, 595, 609, 622, 634, 645, 655, 664, 672, 679, 685, 690, 694, 697]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553, 584, 616, 648, 681]
private theorem hMF_h1 : cFastB 51 50 24 213 50 51 = 699 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 699 = 26 := by decide +kernel
private theorem hML_h1 : buildCMid 51 50 24 213 (nmin (162 + 1) 50) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 16 699 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 162 51 50 24 = (96138, 8970472, 3164088) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 119 51 50 24 80 83 0 = 668208 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 119 51 50 24 80 3 668208 = 3333708 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 119 51 50 24 3 0 3333708 = 3334883 := by decide +kernel
private theorem hTR_h1 : triRankFastB 119 162 51 50 24 = 3334883 := by
  apply triRankFastB_of_chunk
  rw [show 162 + 1 = 80 + 83 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  rw [show 83 = 80 + 3 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_1]
  exact hTR_h1_2
private theorem hPK_h1_0 : pluckerChunk 162 51 50 24 213 16 26 cML_h1 rIL_h1 699 40 224 0 0 = (764351, 15305694) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 162 51 50 24 213 16 26 cML_h1 rIL_h1 699 40 184 764351 15305694 = (3546818, 104377252) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 162 51 50 24 213 16 26 cML_h1 rIL_h1 699 40 144 3546818 104377252 = (5426238, 233530312) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 162 51 50 24 213 16 26 cML_h1 rIL_h1 699 40 104 5426238 233530312 = (6189659, 314771057) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 162 51 50 24 213 16 26 cML_h1 rIL_h1 699 40 64 6189659 314771057 = (6228013, 320101209) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 162 51 50 24 213 16 26 cML_h1 rIL_h1 699 40 24 6228013 320101209 = (6228013, 320101209) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 162 51 50 24 213 16 26 cML_h1 rIL_h1 699 24 0 6228013 320101209 = (6228013, 320101209) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 162 51 50 24 213 16 = (6228013, 320101209) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 51 + 213 = 40 + 224 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 224 = 40 + 184 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 184 = 40 + 144 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 144 = 40 + 104 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 104 = 40 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 64 = 40 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  exact hPK_h1_6
private theorem row_h1_ok : rowCheck win11.lo win11.hi 2 (win11.h1) = true := by
  change rowCheck 2941 3090 2 ⟨119, 162, 51, 50, 24, 16, 169⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win11_ok : windowCheck win11 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
