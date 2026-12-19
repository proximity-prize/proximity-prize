import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win9.o0: S=108, D=147, w=47, t=47, u=21, g=0, A=29875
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
private theorem row_o0_ok : rowCheck win9.lo win9.hi 1 (win9.ones 0) = true := by
  change rowCheck 2601 2690 1 ⟨108, 147, 47, 47, 21, 0, 29875⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win9.o1: S=119, D=162, w=52, t=52, u=24, g=1, A=89101
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 449, 472, 494, 515, 535, 554, 572, 589, 605, 620, 634, 647, 659, 670, 680, 689, 697, 704, 710, 715, 719, 722, 724]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699]
private theorem hMF_o1 : cFastB 52 52 24 214 52 52 = 725 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 725 = 26 := by decide +kernel
private theorem hML_o1 : buildCMid 52 52 24 214 (nmin (162 + 1) 52) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 725 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 162 52 52 24 = (99325, 9292325, 3329700) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 119 52 52 24 80 83 0 = 701216 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 119 52 52 24 80 3 701216 = 3431666 := by decide +kernel
private theorem hTR_o1_2 : triRankChunk 119 52 52 24 3 0 3431666 = 3432841 := by decide +kernel
private theorem hTR_o1 : triRankFastB 119 162 52 52 24 = 3432841 := by
  apply triRankFastB_of_chunk
  rw [show 162 + 1 = 80 + 83 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  rw [show 83 = 80 + 3 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_1]
  exact hTR_o1_2
private theorem hPK_o1_0 : pluckerChunk 162 52 52 24 214 1 26 cML_o1 rIL_o1 725 40 226 0 0 = (853601, 4284264) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 162 52 52 24 214 1 26 cML_o1 rIL_o1 725 40 186 853601 4284264 = (4242094, 46958002) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 162 52 52 24 214 1 26 cML_o1 rIL_o1 725 40 146 4242094 46958002 = (6966483, 160090172) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 162 52 52 24 214 1 26 cML_o1 rIL_o1 725 40 106 6966483 160090172 = (8535983, 285785172) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 162 52 52 24 214 1 26 cML_o1 rIL_o1 725 40 66 8535983 285785172 = (9007822, 340302245) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 162 52 52 24 214 1 26 cML_o1 rIL_o1 725 40 26 9007822 340302245 = (9015058, 341368663) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 162 52 52 24 214 1 26 cML_o1 rIL_o1 725 26 0 9015058 341368663 = (9015058, 341368663) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 162 52 52 24 214 1 = (9015058, 341368663) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 52 + 214 = 40 + 226 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 226 = 40 + 186 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 186 = 40 + 146 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 146 = 40 + 106 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 106 = 40 + 66 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 66 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win9.lo win9.hi 1 (win9.ones 1) = true := by
  change rowCheck 2601 2690 1 ⟨119, 162, 52, 52, 24, 1, 89101⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win9.o2: S=130, D=177, w=57, t=57, u=26, g=2, A=287323
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 539, 564, 588, 611, 633, 654, 674, 693, 711, 728, 744, 759, 773, 786, 798, 809, 819, 828, 836, 843, 849, 854, 858, 861, 863]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861]
private theorem hMF_o2 : cFastB 57 57 26 234 57 57 = 864 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 864 = 29 := by decide +kernel
private theorem hML_o2 : buildCMid 57 57 26 234 (nmin (177 + 1) 57) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 864 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 177 57 57 26 = (129168, 13208976, 4744638) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 130 57 57 26 80 98 0 = 761925 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 130 57 57 26 80 18 761925 = 4736310 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 130 57 57 26 18 0 4736310 = 4869975 := by decide +kernel
private theorem hTR_o2 : triRankFastB 130 177 57 57 26 = 4869975 := by
  apply triRankFastB_of_chunk
  rw [show 177 + 1 = 80 + 98 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 98 = 80 + 18 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 177 57 57 26 234 2 29 cML_o2 rIL_o2 864 40 251 0 0 = (936901, 5635411) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 177 57 57 26 234 2 29 cML_o2 rIL_o2 864 40 211 936901 5635411 = (5169434, 58718773) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 177 57 57 26 234 2 29 cML_o2 rIL_o2 864 40 171 5169434 58718773 = (8946964, 205937978) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 177 57 57 26 234 2 29 cML_o2 rIL_o2 864 40 131 8946964 205937978 = (11358204, 392941458) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 177 57 57 26 234 2 29 cML_o2 rIL_o2 864 40 91 11358204 392941458 = (12400832, 512778977) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 177 57 57 26 234 2 29 cML_o2 rIL_o2 864 40 51 12400832 512778977 = (12507137, 528396703) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 177 57 57 26 234 2 29 cML_o2 rIL_o2 864 40 11 12507137 528396703 = (12507137, 528396703) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 177 57 57 26 234 2 29 cML_o2 rIL_o2 864 11 0 12507137 528396703 = (12507137, 528396703) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 177 57 57 26 234 2 = (12507137, 528396703) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 57 + 234 = 40 + 251 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 251 = 40 + 211 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 211 = 40 + 171 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 171 = 40 + 131 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 131 = 40 + 91 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 91 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  exact hPK_o2_7
private theorem row_o2_ok : rowCheck win9.lo win9.hi 1 (win9.ones 2) = true := by
  change rowCheck 2601 2690 1 ⟨130, 177, 57, 57, 26, 2, 287323⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win9.o3: S=144, D=195, w=62, t=62, u=29, g=3, A=11141
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 614, 642, 669, 695, 720, 744, 767, 789, 810, 830, 849, 867, 884, 900, 915, 929, 942, 954, 965, 975, 984, 992, 999, 1005, 1010, 1014, 1017, 1019]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006]
private theorem hMF_o3 : cFastB 62 62 29 257 62 62 = 1020 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 1020 = 31 := by decide +kernel
private theorem hML_o3 : buildCMid 62 62 29 257 (nmin (195 + 1) 62) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 1020 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 195 62 62 29 = (168300, 18930605, 6741385) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 144 62 62 29 80 116 0 = 826443 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 144 62 62 29 80 36 826443 = 6104647 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 144 62 62 29 36 0 6104647 = 7091375 := by decide +kernel
private theorem hTR_o3 : triRankFastB 144 195 62 62 29 = 7091375 := by
  apply triRankFastB_of_chunk
  rw [show 195 + 1 = 80 + 116 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 116 = 80 + 36 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 195 62 62 29 257 3 31 cML_o3 rIL_o3 1020 40 279 0 0 = (1038051, 7277625) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 195 62 62 29 257 3 31 cML_o3 rIL_o3 1020 40 239 1038051 7277625 = (6258126, 73148146) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 195 62 62 29 257 3 31 cML_o3 rIL_o3 1020 40 199 6258126 73148146 = (11466430, 262799240) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 195 62 62 29 257 3 31 cML_o3 rIL_o3 1020 40 159 11466430 262799240 = (15082190, 532737160) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 195 62 62 29 257 3 31 cML_o3 rIL_o3 1020 40 119 15082190 532737160 = (17066191, 757408655) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 195 62 62 29 257 3 31 cML_o3 rIL_o3 1020 40 79 17066191 757408655 = (17586301, 834604356) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 195 62 62 29 257 3 31 cML_o3 rIL_o3 1020 40 39 17586301 834604356 = (17590641, 835395094) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 195 62 62 29 257 3 31 cML_o3 rIL_o3 1020 39 0 17590641 835395094 = (17590641, 835395094) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 195 62 62 29 257 3 = (17590641, 835395094) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 62 + 257 = 40 + 279 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 279 = 40 + 239 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 239 = 40 + 199 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 199 = 40 + 159 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 159 = 40 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 119 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  exact hPK_o3_7
private theorem row_o3_ok : rowCheck win9.lo win9.hi 1 (win9.ones 3) = true := by
  change rowCheck 2601 2690 1 ⟨144, 195, 62, 62, 29, 3, 11141⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win9.o4: S=153, D=208, w=66, t=66, u=29, g=4, A=104116
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 675, 705, 734, 762, 789, 815, 840, 864, 887, 909, 930, 950, 969, 987, 1004, 1020, 1035, 1049, 1062, 1074, 1085, 1095, 1104, 1112, 1119, 1125, 1130, 1134, 1137, 1139]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126]
private theorem hMF_o4 : cFastB 66 66 29 274 66 66 = 1140 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1140 = 33 := by decide +kernel
private theorem hML_o4 : buildCMid 66 66 29 274 (nmin (208 + 1) 66) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1140 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 208 66 66 29 = (200640, 24065875, 8516790) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 153 66 66 29 80 129 0 = 840816 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 153 66 66 29 80 49 840816 = 6675540 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 153 66 66 29 49 0 6675540 = 8935685 := by decide +kernel
private theorem hTR_o4 : triRankFastB 153 208 66 66 29 = 8935685 := by
  apply triRankFastB_of_chunk
  rw [show 208 + 1 = 80 + 129 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 129 = 80 + 49 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 208 66 66 29 274 4 33 cML_o4 rIL_o4 1140 40 300 0 0 = (1109451, 8884944) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 208 66 66 29 274 4 33 cML_o4 rIL_o4 1140 40 260 1109451 8884944 = (7024824, 86457930) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 208 66 66 29 274 4 33 cML_o4 rIL_o4 1140 40 220 7024824 86457930 = (13415288, 310971597) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 208 66 66 29 274 4 33 cML_o4 rIL_o4 1140 40 180 13415288 310971597 = (18049088, 648828197) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 208 66 66 29 274 4 33 cML_o4 rIL_o4 1140 40 140 18049088 648828197 = (20858888, 963404797) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 208 66 66 29 274 4 33 cML_o4 rIL_o4 1140 40 100 20858888 963404797 = (21908744, 1119646575) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 208 66 66 29 274 4 33 cML_o4 rIL_o4 1140 40 60 21908744 1119646575 = (21975638, 1131776204) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 208 66 66 29 274 4 33 cML_o4 rIL_o4 1140 40 20 21975638 1131776204 = (21975638, 1131776204) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 208 66 66 29 274 4 33 cML_o4 rIL_o4 1140 20 0 21975638 1131776204 = (21975638, 1131776204) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 208 66 66 29 274 4 = (21975638, 1131776204) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 66 + 274 = 40 + 300 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 300 = 40 + 260 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 260 = 40 + 220 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 220 = 40 + 180 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 180 = 40 + 140 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 140 = 40 + 100 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 100 = 40 + 60 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 60 = 40 + 20 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  exact hPK_o4_8
private theorem row_o4_ok : rowCheck win9.lo win9.hi 1 (win9.ones 4) = true := by
  change rowCheck 2601 2690 1 ⟨153, 208, 66, 66, 29, 4, 104116⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win9.o5: S=176, D=240, w=78, t=78, u=37, g=5, A=2055
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 779, 817, 855, 893, 930, 966, 1001, 1035, 1068, 1100, 1131, 1161, 1190, 1218, 1245, 1271, 1296, 1320, 1343, 1365, 1386, 1406, 1425, 1443, 1460, 1476, 1491, 1505, 1518, 1530, 1541, 1551, 1560, 1568, 1575, 1581, 1586, 1590, 1593, 1595]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437, 1476, 1515, 1555, 1595]
private theorem hMF_o5 : cFastB 78 78 37 318 78 78 = 1596 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1596 = 39 := by decide +kernel
private theorem hML_o5 : buildCMid 78 78 37 318 (nmin (240 + 1) 78) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1596 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 240 78 78 37 = (322392, 44760485, 16265064) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 176 78 78 37 80 161 0 = 1019216 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 176 78 78 37 80 81 1019216 = 8339973 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 176 78 78 37 80 1 8339973 = 16362224 := by decide +kernel
private theorem hTR_o5_3 : triRankChunk 176 78 78 37 1 0 16362224 = 16362400 := by decide +kernel
private theorem hTR_o5 : triRankFastB 176 240 78 78 37 = 16362400 := by
  apply triRankFastB_of_chunk
  rw [show 240 + 1 = 80 + 161 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 161 = 80 + 81 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  rw [show 81 = 80 + 1 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_2]
  exact hTR_o5_3
private theorem hPK_o5_0 : pluckerChunk 240 78 78 37 318 5 39 cML_o5 rIL_o5 1596 40 356 0 0 = (1293901, 11649454) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 240 78 78 37 318 5 39 cML_o5 rIL_o5 1596 40 316 1293901 11649454 = (8971607, 111625149) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 240 78 78 37 318 5 39 cML_o5 rIL_o5 1596 40 276 8971607 111625149 = (20089640, 418684051) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 240 78 78 37 318 5 39 cML_o5 rIL_o5 1596 40 236 20089640 418684051 = (28973645, 967259696) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 240 78 78 37 318 5 39 cML_o5 rIL_o5 1596 40 196 28973645 967259696 = (35311765, 1608228096) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 240 78 78 37 318 5 39 cML_o5 rIL_o5 1596 40 156 35311765 1608228096 = (39096324, 2138281253) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 240 78 78 37 318 5 39 cML_o5 rIL_o5 1596 40 116 39096324 2138281253 = (40482224, 2383583984) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 240 78 78 37 318 5 39 cML_o5 rIL_o5 1596 40 76 40482224 2383583984 = (40579685, 2404094248) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 240 78 78 37 318 5 39 cML_o5 rIL_o5 1596 40 36 40579685 2404094248 = (40579685, 2404094248) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 240 78 78 37 318 5 39 cML_o5 rIL_o5 1596 36 0 40579685 2404094248 = (40579685, 2404094248) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 240 78 78 37 318 5 = (40579685, 2404094248) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 78 + 318 = 40 + 356 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 356 = 40 + 316 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 316 = 40 + 276 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 276 = 40 + 236 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 236 = 40 + 196 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 196 = 40 + 156 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 156 = 40 + 116 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 116 = 40 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 76 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  exact hPK_o5_9
private theorem row_o5_ok : rowCheck win9.lo win9.hi 1 (win9.ones 5) = true := by
  change rowCheck 2601 2690 1 ⟨176, 240, 78, 78, 37, 5, 2055⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win9.o6: S=201, D=273, w=92, t=92, u=44, g=6, A=1438
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1080, 1125, 1170, 1215, 1259, 1302, 1344, 1385, 1425, 1464, 1502, 1539, 1575, 1610, 1644, 1677, 1709, 1740, 1770, 1799, 1827, 1854, 1880, 1905, 1929, 1952, 1974, 1995, 2015, 2034, 2052, 2069, 2085, 2100, 2114, 2127, 2139, 2150, 2160, 2169, 2177, 2184, 2190, 2195, 2199, 2202, 2204]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659, 1701, 1743, 1786, 1829, 1873, 1917, 1962, 2007, 2053, 2099, 2146, 2193]
private theorem hMF_o6 : cFastB 92 92 44 365 92 92 = 2205 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 2205 = 46 := by decide +kernel
private theorem hML_o6 : buildCMid 92 92 44 365 (nmin (273 + 1) 92) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 2205 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 273 92 92 44 = (502740, 79780575, 29912370) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 201 92 92 44 80 194 0 = 1345158 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 201 92 92 44 80 114 1345158 = 10465883 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 201 92 92 44 80 34 10465883 = 27831644 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 201 92 92 44 34 0 27831644 = 29090069 := by decide +kernel
private theorem hTR_o6 : triRankFastB 201 273 92 92 44 = 29090069 := by
  apply triRankFastB_of_chunk
  rw [show 273 + 1 = 80 + 194 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 194 = 80 + 114 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 114 = 80 + 34 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  exact hTR_o6_3
private theorem hPK_o6_0 : pluckerChunk 273 92 92 44 365 6 46 cML_o6 rIL_o6 2205 40 417 0 0 = (1484301, 14842203) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 273 92 92 44 365 6 46 cML_o6 rIL_o6 2205 40 377 1484301 14842203 = (10424291, 139804843) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 273 92 92 44 365 6 46 cML_o6 rIL_o6 2205 40 337 10424291 139804843 = (27931086, 532408782) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 273 92 92 44 365 6 46 cML_o6 rIL_o6 2205 40 297 27931086 532408782 = (43593305, 1311993396) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 273 92 92 44 365 6 46 cML_o6 rIL_o6 2205 40 257 43593305 1311993396 = (55853663, 2388351388) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 273 92 92 44 365 6 46 cML_o6 rIL_o6 2205 40 217 55853663 2388351388 = (64586203, 3500027648) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 273 92 92 44 365 6 46 cML_o6 rIL_o6 2205 40 177 64586203 3500027648 = (69792458, 4365126991) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 273 92 92 44 365 6 46 cML_o6 rIL_o6 2205 40 137 69792458 4365126991 = (71765858, 4766642392) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 273 92 92 44 365 6 46 cML_o6 rIL_o6 2205 40 97 71765858 4766642392 = (71949158, 4810277458) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 273 92 92 44 365 6 46 cML_o6 rIL_o6 2205 40 57 71949158 4810277458 = (71949158, 4810277458) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 273 92 92 44 365 6 46 cML_o6 rIL_o6 2205 40 17 71949158 4810277458 = (71949158, 4810277458) := by decide +kernel
private theorem hPK_o6_11 : pluckerChunk 273 92 92 44 365 6 46 cML_o6 rIL_o6 2205 17 0 71949158 4810277458 = (71949158, 4810277458) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 273 92 92 44 365 6 = (71949158, 4810277458) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 92 + 365 = 40 + 417 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 417 = 40 + 377 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 377 = 40 + 337 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 337 = 40 + 297 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 297 = 40 + 257 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 257 = 40 + 217 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 217 = 40 + 177 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 177 = 40 + 137 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 137 = 40 + 97 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 97 = 40 + 57 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  rw [show 57 = 40 + 17 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_10]
  exact hPK_o6_11
private theorem row_o6_ok : rowCheck win9.lo win9.hi 1 (win9.ones 6) = true := by
  change rowCheck 2601 2690 1 ⟨201, 273, 92, 92, 44, 6, 1438⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win9.o7: S=216, D=299, w=100, t=99, u=44, g=7, A=2594
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1080, 1125, 1170, 1215, 1260, 1305, 1350, 1395, 1440, 1485, 1530, 1575, 1619, 1662, 1704, 1745, 1785, 1824, 1862, 1899, 1935, 1970, 2004, 2037, 2069, 2100, 2130, 2159, 2187, 2214, 2240, 2265, 2289, 2312, 2334, 2355, 2375, 2394, 2412, 2429, 2445, 2460, 2474, 2487, 2499, 2510, 2520, 2529, 2537, 2544, 2550, 2555, 2559, 2562]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852, 1896, 1941, 1986, 2032, 2078, 2125, 2172, 2220, 2268, 2317, 2366, 2416, 2466, 2517]
private theorem hMF_o7 : cFastB 100 99 44 399 99 100 = 2564 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 2564 = 50 := by decide +kernel
private theorem hML_o7 : buildCMid 100 99 44 399 (nmin (299 + 1) 99) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 2564 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 299 100 99 44 = (641050, 111294780, 41228110) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 216 100 99 44 80 220 0 = 1215631 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 216 100 99 44 80 140 1215631 = 10269809 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 216 100 99 44 80 60 10269809 = 32498613 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 216 100 99 44 60 0 32498613 = 38883483 := by decide +kernel
private theorem hTR_o7 : triRankFastB 216 299 100 99 44 = 38883483 := by
  apply triRankFastB_of_chunk
  rw [show 299 + 1 = 80 + 220 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 220 = 80 + 140 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 140 = 80 + 60 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 299 100 99 44 399 7 50 cML_o7 rIL_o7 2564 40 459 0 0 = (1633051, 17958729) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 299 100 99 44 399 7 50 cML_o7 rIL_o7 2564 40 419 1633051 17958729 = (11551791, 166351359) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 299 100 99 44 399 7 50 cML_o7 rIL_o7 2564 40 379 11551791 166351359 = (33063124, 632265794) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 299 100 99 44 399 7 50 cML_o7 rIL_o7 2564 40 339 33063124 632265794 = (54027104, 1581356942) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 299 100 99 44 399 7 50 cML_o7 rIL_o7 2564 40 299 54027104 1581356942 = (71195288, 2983351047) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 299 100 99 44 399 7 50 cML_o7 rIL_o7 2564 40 259 71195288 2983351047 = (84266968, 4568650607) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 299 100 99 44 399 7 50 cML_o7 rIL_o7 2564 40 219 84266968 4568650607 = (93236248, 6009908567) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 299 100 99 44 399 7 50 cML_o7 rIL_o7 2564 40 179 93236248 6009908567 = (98134229, 6985789583) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 299 100 99 44 399 7 50 cML_o7 rIL_o7 2564 40 139 98134229 6985789583 = (99646099, 7343280132) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 299 100 99 44 399 7 50 cML_o7 rIL_o7 2564 40 99 99646099 7343280132 = (99710484, 7360808393) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 299 100 99 44 399 7 50 cML_o7 rIL_o7 2564 40 59 99710484 7360808393 = (99710484, 7360808393) := by decide +kernel
private theorem hPK_o7_11 : pluckerChunk 299 100 99 44 399 7 50 cML_o7 rIL_o7 2564 40 19 99710484 7360808393 = (99710484, 7360808393) := by decide +kernel
private theorem hPK_o7_12 : pluckerChunk 299 100 99 44 399 7 50 cML_o7 rIL_o7 2564 19 0 99710484 7360808393 = (99710484, 7360808393) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 299 100 99 44 399 7 = (99710484, 7360808393) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 100 + 399 = 40 + 459 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 459 = 40 + 419 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 419 = 40 + 379 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 379 = 40 + 339 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 339 = 40 + 299 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 299 = 40 + 259 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 259 = 40 + 219 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 219 = 40 + 179 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 179 = 40 + 139 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 139 = 40 + 99 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  rw [show 99 = 40 + 59 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_10]
  rw [show 59 = 40 + 19 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_11]
  exact hPK_o7_12
private theorem row_o7_ok : rowCheck win9.lo win9.hi 1 (win9.ones 7) = true := by
  change rowCheck 2601 2690 1 ⟨216, 299, 100, 99, 44, 7, 2594⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win9.o8: S=197, D=268, w=85, t=85, u=35, g=8, A=542691
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 738, 774, 810, 846, 882, 918, 954, 990, 1026, 1062, 1098, 1134, 1170, 1206, 1241, 1275, 1308, 1340, 1371, 1401, 1430, 1458, 1485, 1511, 1536, 1560, 1583, 1605, 1626, 1646, 1665, 1683, 1700, 1716, 1731, 1745, 1758, 1770, 1781, 1791, 1800, 1808, 1815, 1821, 1826, 1830, 1833, 1835]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828]
private theorem hMF_o8 : cFastB 85 85 35 353 85 85 = 1836 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1836 = 42 := by decide +kernel
private theorem hML_o8 : buildCMid 85 85 35 353 (nmin (268 + 1) 85) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1836 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 268 85 85 35 = (415854, 64263366, 22595400) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 197 85 85 35 80 189 0 = 1020705 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 197 85 85 35 80 109 1020705 = 8637276 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 197 85 85 35 80 29 8637276 = 23009068 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 197 85 85 35 29 0 23009068 = 23800188 := by decide +kernel
private theorem hTR_o8 : triRankFastB 197 268 85 85 35 = 23800188 := by
  apply triRankFastB_of_chunk
  rw [show 268 + 1 = 80 + 189 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 189 = 80 + 109 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 109 = 80 + 29 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 268 85 85 35 353 8 42 cML_o8 rIL_o8 1836 40 398 0 0 = (1442651, 17312132) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 268 85 85 35 353 8 42 cML_o8 rIL_o8 1836 40 358 1442651 17312132 = (10092461, 155812911) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 268 85 85 35 353 8 42 cML_o8 rIL_o8 1836 40 318 10092461 155812911 = (24536282, 567893728) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 268 85 85 35 353 8 42 cML_o8 rIL_o8 1836 40 278 24536282 567893728 = (36592628, 1310242857) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 268 85 85 35 353 8 42 cML_o8 rIL_o8 1836 40 238 36592628 1310242857 = (45729908, 2232938337) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 268 85 85 35 353 8 42 cML_o8 rIL_o8 1836 40 198 45729908 2232938337 = (51929588, 3103745817) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 268 85 85 35 353 8 42 cML_o8 rIL_o8 1836 40 158 51929588 3103745817 = (55200953, 3689512518) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 268 85 85 35 353 8 42 cML_o8 rIL_o8 1836 40 118 55200953 3689512518 = (56033323, 3868917677) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 268 85 85 35 353 8 42 cML_o8 rIL_o8 1836 40 78 56033323 3868917677 = (56043236, 3871413085) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 268 85 85 35 353 8 42 cML_o8 rIL_o8 1836 40 38 56043236 3871413085 = (56043236, 3871413085) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 268 85 85 35 353 8 42 cML_o8 rIL_o8 1836 38 0 56043236 3871413085 = (56043236, 3871413085) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 268 85 85 35 353 8 = (56043236, 3871413085) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 85 + 353 = 40 + 398 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 398 = 40 + 358 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 358 = 40 + 318 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 318 = 40 + 278 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 278 = 40 + 238 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 238 = 40 + 198 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 198 = 40 + 158 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 158 = 40 + 118 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 118 = 40 + 78 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 78 = 40 + 38 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  exact hPK_o8_10
private theorem row_o8_ok : rowCheck win9.lo win9.hi 1 (win9.ones 8) = true := by
  change rowCheck 2601 2690 1 ⟨197, 268, 85, 85, 35, 8, 542691⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win9.o9: S=147, D=200, w=64, t=64, u=29, g=1, A=794
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 674, 702, 729, 755, 780, 804, 827, 849, 870, 890, 909, 927, 944, 960, 975, 989, 1002, 1014, 1025, 1035, 1044, 1052, 1059, 1065, 1070, 1074, 1077, 1079]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053]
private theorem hMF_o9 : cFastB 64 64 29 264 64 64 = 1080 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1080 = 32 := by decide +kernel
private theorem hML_o9 : buildCMid 64 64 29 264 (nmin (200 + 1) 64) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1080 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 200 64 64 29 = (182520, 21073590, 7530065) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 147 64 64 29 80 121 0 = 834480 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 147 64 64 29 80 41 834480 = 6382520 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 147 64 64 29 41 0 6382520 = 7791320 := by decide +kernel
private theorem hTR_o9 : triRankFastB 147 200 64 64 29 = 7791320 := by
  apply triRankFastB_of_chunk
  rw [show 200 + 1 = 80 + 121 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 121 = 80 + 41 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 200 64 64 29 264 1 32 cML_o9 rIL_o9 1080 40 288 0 0 = (1079701, 5408646) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 200 64 64 29 264 1 32 cML_o9 rIL_o9 1080 40 248 1079701 5408646 = (6697246, 61931468) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 200 64 64 29 264 1 32 cML_o9 rIL_o9 1080 40 208 6697246 61931468 = (12652364, 243254034) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 200 64 64 29 264 1 32 cML_o9 rIL_o9 1080 40 168 12652364 243254034 = (16972373, 534415274) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 200 64 64 29 264 1 32 cML_o9 rIL_o9 1080 40 128 16972373 534415274 = (19564413, 810024954) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 200 64 64 29 264 1 32 cML_o9 rIL_o9 1080 40 88 19564413 810024954 = (20503793, 944239346) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 200 64 64 29 264 1 32 cML_o9 rIL_o9 1080 40 48 20503793 944239346 = (20556010, 953379025) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 200 64 64 29 264 1 32 cML_o9 rIL_o9 1080 40 8 20556010 953379025 = (20556010, 953379025) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 200 64 64 29 264 1 32 cML_o9 rIL_o9 1080 8 0 20556010 953379025 = (20556010, 953379025) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 200 64 64 29 264 1 = (20556010, 953379025) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 64 + 264 = 40 + 288 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 288 = 40 + 248 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 248 = 40 + 208 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 208 = 40 + 168 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 168 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  exact hPK_o9_8
private theorem row_o9_ok : rowCheck win9.lo win9.hi 1 (win9.ones 9) = true := by
  change rowCheck 2601 2690 1 ⟨147, 200, 64, 64, 29, 1, 794⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win9.h0: S=42, D=57, w=17, t=17, u=8, g=1, A=74
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 62, 69, 75, 80, 84, 87, 89]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87]
private theorem hMF_h0 : cFastB 17 17 8 74 17 17 = 90 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 90 = 9 := by decide +kernel
private theorem hML_h0 : buildCMid 17 17 8 74 (nmin (57 + 1) 17) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 90 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 57 17 17 8 = (4455, 145230, 48405) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 42 17 17 8 58 0 0 = 56024 := by decide +kernel
private theorem hTR_h0 : triRankFastB 42 57 17 17 8 = 56024 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 57 17 17 8 74 1 9 cML_h0 rIL_h0 90 40 51 0 0 = (102666, 954668) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 57 17 17 8 74 1 9 cML_h0 rIL_h0 90 40 11 102666 954668 = (134414, 1981388) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 57 17 17 8 74 1 9 cML_h0 rIL_h0 90 11 0 134414 1981388 = (134414, 1981388) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 57 17 17 8 74 1 = (134414, 1981388) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 17 + 74 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  exact hPK_h0_2
private theorem row_h0_ok : rowCheck win9.lo win9.hi 2 (win9.h0) = true := by
  change rowCheck 2601 2690 2 ⟨42, 57, 17, 17, 8, 1, 74⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win9.h1: S=121, D=164, w=53, t=53, u=25, g=15, A=159
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 454, 478, 501, 523, 544, 564, 583, 601, 618, 634, 649, 663, 676, 688, 699, 709, 718, 726, 733, 739, 744, 748, 751, 753]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510, 540, 570, 601, 632, 664, 696, 729]
private theorem hMF_h1 : cFastB 53 53 25 217 53 53 = 754 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 754 = 27 := by decide +kernel
private theorem hML_h1 : buildCMid 53 53 25 217 (nmin (164 + 1) 53) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 15 754 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 164 53 53 25 = (104429, 9899266, 3572426) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 121 53 53 25 80 85 0 = 737522 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 121 53 53 25 80 5 737522 = 3682751 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 121 53 53 25 5 0 3682751 = 3686881 := by decide +kernel
private theorem hTR_h1 : triRankFastB 121 164 53 53 25 = 3686881 := by
  apply triRankFastB_of_chunk
  rw [show 164 + 1 = 80 + 85 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  rw [show 85 = 80 + 5 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_1]
  exact hTR_h1_2
private theorem hPK_h1_0 : pluckerChunk 164 53 53 25 217 15 27 cML_h1 rIL_h1 754 40 230 0 0 = (782201, 14880010) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 164 53 53 25 217 15 27 cML_h1 rIL_h1 754 40 190 782201 14880010 = (3823092, 105567431) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 164 53 53 25 217 15 27 cML_h1 rIL_h1 754 40 150 3823092 105567431 = (5977332, 246807891) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 164 53 53 25 217 15 27 cML_h1 rIL_h1 754 40 110 5977332 246807891 = (6926087, 345152697) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 164 53 53 25 217 15 27 cML_h1 rIL_h1 754 40 70 6926087 345152697 = (7002608, 355586513) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 164 53 53 25 217 15 27 cML_h1 rIL_h1 754 40 30 7002608 355586513 = (7002608, 355586513) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 164 53 53 25 217 15 27 cML_h1 rIL_h1 754 30 0 7002608 355586513 = (7002608, 355586513) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 164 53 53 25 217 15 = (7002608, 355586513) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 53 + 217 = 40 + 230 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 230 = 40 + 190 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 190 = 40 + 150 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 150 = 40 + 110 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 110 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  exact hPK_h1_6
private theorem row_h1_ok : rowCheck win9.lo win9.hi 2 (win9.h1) = true := by
  change rowCheck 2601 2690 2 ⟨121, 164, 53, 53, 25, 15, 159⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win9_ok : windowCheck win9 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
