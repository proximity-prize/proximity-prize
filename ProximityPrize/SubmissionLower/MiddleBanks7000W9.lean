import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win9.o0: S=106, D=144, w=46, t=46, u=21, g=0, A=56373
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
private theorem row_o0_ok : rowCheck win9.lo win9.hi 1 (win9.ones 0) = true := by
  change rowCheck 2601 2690 1 ⟨106, 144, 46, 46, 21, 0, 56373⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win9.o1: S=118, D=160, w=51, t=51, u=24, g=1, A=37944
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 424, 447, 469, 490, 510, 529, 547, 564, 580, 595, 609, 622, 634, 645, 655, 664, 672, 679, 685, 690, 694, 697, 699]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699]
private theorem hMF_o1 : cFastB 51 51 24 211 51 51 = 700 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 700 = 26 := by decide +kernel
private theorem hML_o1 : buildCMid 51 51 24 211 (nmin (160 + 1) 51) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 700 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 160 51 51 24 = (94850, 8756300, 3122500) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 118 51 51 24 80 81 0 = 695611 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 118 51 51 24 80 1 695611 = 3272273 := by decide +kernel
private theorem hTR_o1_2 : triRankChunk 118 51 51 24 1 0 3272273 = 3272391 := by decide +kernel
private theorem hTR_o1 : triRankFastB 118 160 51 51 24 = 3272391 := by
  apply triRankFastB_of_chunk
  rw [show 160 + 1 = 80 + 81 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  rw [show 81 = 80 + 1 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_1]
  exact hTR_o1_2
private theorem hPK_o1_0 : pluckerChunk 160 51 51 24 211 1 26 cML_o1 rIL_o1 700 40 222 0 0 = (841701, 4225086) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 160 51 51 24 211 1 26 cML_o1 rIL_o1 700 40 182 841701 4225086 = (4091311, 46121214) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 160 51 51 24 211 1 26 cML_o1 rIL_o1 700 40 142 4091311 46121214 = (6649775, 154948122) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 160 51 51 24 211 1 26 cML_o1 rIL_o1 700 40 102 6649775 154948122 = (8091775, 271854122) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 160 51 51 24 211 1 26 cML_o1 rIL_o1 700 40 62 8091775 271854122 = (8489115, 317967947) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 160 51 51 24 211 1 26 cML_o1 rIL_o1 700 40 22 8489115 317967947 = (8492200, 318425916) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 160 51 51 24 211 1 26 cML_o1 rIL_o1 700 22 0 8492200 318425916 = (8492200, 318425916) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 160 51 51 24 211 1 = (8492200, 318425916) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 51 + 211 = 40 + 222 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 222 = 40 + 182 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 182 = 40 + 142 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 142 = 40 + 102 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 102 = 40 + 62 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 62 = 40 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win9.lo win9.hi 1 (win9.ones 1) = true := by
  change rowCheck 2601 2690 1 ⟨118, 160, 51, 51, 24, 1, 37944⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win9.o2: S=129, D=176, w=56, t=56, u=26, g=2, A=20502
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 512, 537, 561, 584, 606, 627, 647, 666, 684, 701, 717, 732, 746, 759, 771, 782, 792, 801, 809, 816, 822, 827, 831, 834, 836]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832]
private theorem hMF_o2 : cFastB 56 56 26 232 56 56 = 837 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 837 = 28 := by decide +kernel
private theorem hML_o2 : buildCMid 56 56 26 232 (nmin (176 + 1) 56) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 837 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 176 56 56 26 = (124713, 12661857, 4507371) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 129 56 56 26 80 97 0 = 728769 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 129 56 56 26 80 17 728769 = 4549530 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 129 56 56 26 17 0 4549530 = 4662903 := by decide +kernel
private theorem hTR_o2 : triRankFastB 129 176 56 56 26 = 4662903 := by
  apply triRankFastB_of_chunk
  rw [show 176 + 1 = 80 + 97 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 97 = 80 + 17 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 176 56 56 26 232 2 28 cML_o2 rIL_o2 837 40 248 0 0 = (930951, 5599872) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 176 56 56 26 232 2 28 cML_o2 rIL_o2 837 40 208 930951 5599872 = (5050301, 58223322) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 176 56 56 26 232 2 28 cML_o2 rIL_o2 837 40 168 5050301 58223322 = (8659266, 202348165) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 176 56 56 26 232 2 28 cML_o2 rIL_o2 837 40 128 8659266 202348165 = (10941326, 381754605) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 176 56 56 26 232 2 28 cML_o2 rIL_o2 837 40 88 10941326 381754605 = (11900097, 492823094) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 176 56 56 26 232 2 28 cML_o2 rIL_o2 837 40 48 11900097 492823094 = (11985980, 505497890) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 176 56 56 26 232 2 28 cML_o2 rIL_o2 837 40 8 11985980 505497890 = (11985980, 505497890) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 176 56 56 26 232 2 28 cML_o2 rIL_o2 837 8 0 11985980 505497890 = (11985980, 505497890) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 176 56 56 26 232 2 = (11985980, 505497890) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 56 + 232 = 40 + 248 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 248 = 40 + 208 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 208 = 40 + 168 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 168 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  exact hPK_o2_7
private theorem row_o2_ok : rowCheck win9.lo win9.hi 1 (win9.ones 2) = true := by
  change rowCheck 2601 2690 1 ⟨129, 176, 56, 56, 26, 2, 20502⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win9.o3: S=144, D=195, w=62, t=62, u=29, g=3, A=5060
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
  change rowCheck 2601 2690 1 ⟨144, 195, 62, 62, 29, 3, 5060⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win9.o4: S=150, D=204, w=65, t=65, u=29, g=4, A=40505
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 675, 704, 732, 759, 785, 810, 834, 857, 879, 900, 920, 939, 957, 974, 990, 1005, 1019, 1032, 1044, 1055, 1065, 1074, 1082, 1089, 1095, 1100, 1104, 1107, 1109]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092]
private theorem hMF_o4 : cFastB 65 65 29 269 65 65 = 1110 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1110 = 33 := by decide +kernel
private theorem hML_o4 : buildCMid 65 65 29 269 (nmin (204 + 1) 65) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1110 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 204 65 65 29 = (191475, 22537070, 8014240) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 150 65 65 29 80 125 0 = 837844 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 150 65 65 29 80 45 837844 = 6540725 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 150 65 65 29 45 0 6540725 = 8350490 := by decide +kernel
private theorem hTR_o4 : triRankFastB 150 204 65 65 29 = 8350490 := by
  apply triRankFastB_of_chunk
  rw [show 204 + 1 = 80 + 125 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 125 = 80 + 45 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 204 65 65 29 269 4 33 cML_o4 rIL_o4 1110 40 294 0 0 = (1085651, 8695188) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 204 65 65 29 269 4 33 cML_o4 rIL_o4 1110 40 254 1085651 8695188 = (6794174, 84365776) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 204 65 65 29 269 4 33 cML_o4 rIL_o4 1110 40 214 6794174 84365776 = (12822690, 300990656) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 204 65 65 29 269 4 33 cML_o4 rIL_o4 1110 40 174 12822690 300990656 = (17131330, 619488196) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 204 65 65 29 269 4 33 cML_o4 rIL_o4 1110 40 134 17131330 619488196 = (19663970, 905276936) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 204 65 65 29 269 4 33 cML_o4 rIL_o4 1110 40 94 19663970 905276936 = (20514565, 1032214914) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 204 65 65 29 269 4 33 cML_o4 rIL_o4 1110 40 54 20514565 1032214914 = (20547904, 1038276119) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 204 65 65 29 269 4 33 cML_o4 rIL_o4 1110 40 14 20547904 1038276119 = (20547904, 1038276119) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 204 65 65 29 269 4 33 cML_o4 rIL_o4 1110 14 0 20547904 1038276119 = (20547904, 1038276119) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 204 65 65 29 269 4 = (20547904, 1038276119) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 65 + 269 = 40 + 294 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 294 = 40 + 254 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 254 = 40 + 214 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 214 = 40 + 174 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 174 = 40 + 134 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 134 = 40 + 94 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 94 = 40 + 54 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 54 = 40 + 14 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  exact hPK_o4_8
private theorem row_o4_ok : rowCheck win9.lo win9.hi 1 (win9.ones 4) = true := by
  change rowCheck 2601 2690 1 ⟨150, 204, 65, 65, 29, 4, 40505⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win9.o5: S=176, D=240, w=78, t=78, u=37, g=5, A=1741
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
  change rowCheck 2601 2690 1 ⟨176, 240, 78, 78, 37, 5, 1741⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win9.o6: S=201, D=273, w=92, t=92, u=44, g=6, A=1293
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
  change rowCheck 2601 2690 1 ⟨201, 273, 92, 92, 44, 6, 1293⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win9.o7: S=216, D=299, w=100, t=99, u=44, g=7, A=2195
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
  change rowCheck 2601 2690 1 ⟨216, 299, 100, 99, 44, 7, 2195⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win9.o8: S=196, D=265, w=85, t=84, u=35, g=8, A=41789
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 738, 774, 810, 846, 882, 918, 954, 990, 1026, 1062, 1098, 1134, 1170, 1206, 1241, 1275, 1308, 1340, 1371, 1401, 1430, 1458, 1485, 1511, 1536, 1560, 1583, 1605, 1626, 1646, 1665, 1683, 1700, 1716, 1731, 1745, 1758, 1770, 1781, 1791, 1800, 1808, 1815, 1821, 1826, 1830, 1833]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828]
private theorem hMF_o8 : cFastB 85 84 35 350 84 85 = 1835 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1835 = 42 := by decide +kernel
private theorem hML_o8 : buildCMid 85 84 35 350 (nmin (265 + 1) 84) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1835 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 265 85 84 35 = (410165, 62761055, 22272845) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 196 85 84 35 80 186 0 = 1099297 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 196 85 84 35 80 106 1099297 = 8959470 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 196 85 84 35 80 26 8959470 = 22927284 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 196 85 84 35 26 0 22927284 = 23507955 := by decide +kernel
private theorem hTR_o8 : triRankFastB 196 265 85 84 35 = 23507955 := by
  apply triRankFastB_of_chunk
  rw [show 265 + 1 = 80 + 186 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 186 = 80 + 106 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 106 = 80 + 26 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 265 85 84 35 350 8 42 cML_o8 rIL_o8 1835 40 395 0 0 = (1424801, 17098415) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 265 85 84 35 350 8 42 cML_o8 rIL_o8 1835 40 355 1424801 17098415 = (9957371, 153742944) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 265 85 84 35 350 8 42 cML_o8 rIL_o8 1835 40 315 9957371 153742944 = (24176157, 559564743) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 265 85 84 35 350 8 42 cML_o8 rIL_o8 1835 40 275 24176157 559564743 = (36005021, 1288092693) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 265 85 84 35 350 8 42 cML_o8 rIL_o8 1835 40 235 36005021 1288092693 = (44916041, 2188013213) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 265 85 84 35 350 8 42 cML_o8 rIL_o8 1835 40 195 44916041 2188013213 = (50891061, 3027111333) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 265 85 84 35 350 8 42 cML_o8 rIL_o8 1835 40 155 50891061 3027111333 = (53945751, 3573631429) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 265 85 84 35 350 8 42 cML_o8 rIL_o8 1835 40 115 53945751 3573631429 = (54650371, 3725199529) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 265 85 84 35 350 8 42 cML_o8 rIL_o8 1835 40 75 54650371 3725199529 = (54654239, 3726175742) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 265 85 84 35 350 8 42 cML_o8 rIL_o8 1835 40 35 54654239 3726175742 = (54654239, 3726175742) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 265 85 84 35 350 8 42 cML_o8 rIL_o8 1835 35 0 54654239 3726175742 = (54654239, 3726175742) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 265 85 84 35 350 8 = (54654239, 3726175742) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 85 + 350 = 40 + 395 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 395 = 40 + 355 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 355 = 40 + 315 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 315 = 40 + 275 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 275 = 40 + 235 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 235 = 40 + 195 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 195 = 40 + 155 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 155 = 40 + 115 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 115 = 40 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 75 = 40 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  exact hPK_o8_10
private theorem row_o8_ok : rowCheck win9.lo win9.hi 1 (win9.ones 8) = true := by
  change rowCheck 2601 2690 1 ⟨196, 265, 85, 84, 35, 8, 41789⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win9.o9: S=144, D=196, w=63, t=63, u=28, g=1, A=789
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 609, 638, 666, 693, 719, 744, 768, 791, 813, 834, 854, 873, 891, 908, 924, 939, 953, 966, 978, 989, 999, 1008, 1016, 1023, 1029, 1034, 1038, 1041, 1043]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021]
private theorem hMF_o9 : cFastB 63 63 28 259 63 63 = 1044 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1044 = 32 := by decide +kernel
private theorem hML_o9 : buildCMid 63 63 28 259 (nmin (196 + 1) 63) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1044 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 196 63 63 28 = (172782, 19561080, 7003906) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 144 63 63 28 80 117 0 = 825798 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 144 63 63 28 80 37 825798 = 6160630 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 144 63 63 28 37 0 6160630 = 7216615 := by decide +kernel
private theorem hTR_o9 : triRankFastB 144 196 63 63 28 = 7216615 := by
  apply triRankFastB_of_chunk
  rw [show 196 + 1 = 80 + 117 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 117 = 80 + 37 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 196 63 63 28 259 1 32 cML_o9 rIL_o9 1044 40 282 0 0 = (1055901, 5290290) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 196 63 63 28 259 1 32 cML_o9 rIL_o9 1044 40 242 1055901 5290290 = (6444365, 60387597) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 196 63 63 28 259 1 32 cML_o9 rIL_o9 1044 40 202 6444365 60387597 = (12015331, 234942429) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 196 63 63 28 259 1 32 cML_o9 rIL_o9 1044 40 162 12015331 234942429 = (15993726, 507728091) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 196 63 63 28 259 1 32 cML_o9 rIL_o9 1044 40 122 15993726 507728091 = (18301760, 755522551) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 196 63 63 28 259 1 32 cML_o9 rIL_o9 1044 40 82 18301760 755522551 = (19046620, 862335346) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 196 63 63 28 259 1 32 cML_o9 rIL_o9 1044 40 42 19046620 862335346 = (19070164, 866474005) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 196 63 63 28 259 1 32 cML_o9 rIL_o9 1044 40 2 19070164 866474005 = (19070164, 866474005) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 196 63 63 28 259 1 32 cML_o9 rIL_o9 1044 2 0 19070164 866474005 = (19070164, 866474005) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 196 63 63 28 259 1 = (19070164, 866474005) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 63 + 259 = 40 + 282 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 282 = 40 + 242 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 242 = 40 + 202 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 202 = 40 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 162 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  exact hPK_o9_8
private theorem row_o9_ok : rowCheck win9.lo win9.hi 1 (win9.ones 9) = true := by
  change rowCheck 2601 2690 1 ⟨144, 196, 63, 63, 28, 1, 789⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win9.h0: S=42, D=57, w=17, t=17, u=8, g=1, A=73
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
  change rowCheck 2601 2690 2 ⟨42, 57, 17, 17, 8, 1, 73⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win9.h1: S=103, D=140, w=45, t=45, u=20, g=12, A=142
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 356, 375, 393, 410, 426, 441, 455, 468, 480, 491, 501, 510, 518, 525, 531, 536, 540, 543, 545]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442, 468, 495, 522]
private theorem hMF_h1 : cFastB 45 45 20 185 45 45 = 546 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 546 = 23 := by decide +kernel
private theorem hML_h1 : buildCMid 45 45 20 185 (nmin (140 + 1) 45) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 12 546 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 140 45 45 20 = (64701, 5231590, 1869560) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 103 45 45 20 80 61 0 = 618264 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 103 45 45 20 61 0 618264 = 1941681 := by decide +kernel
private theorem hTR_h1 : triRankFastB 103 140 45 45 20 = 1941681 := by
  apply triRankFastB_of_chunk
  rw [show 140 + 1 = 80 + 61 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  exact hTR_h1_1
private theorem hPK_h1_0 : pluckerChunk 140 45 45 20 185 12 23 cML_h1 rIL_h1 546 40 190 0 0 = (657251, 10537588) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 140 45 45 20 185 12 23 cML_h1 rIL_h1 546 40 150 657251 10537588 = (2521542, 68222780) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 140 45 45 20 185 12 23 cML_h1 rIL_h1 546 40 110 2521542 68222780 = (3554142, 139248760) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 140 45 45 20 185 12 23 cML_h1 rIL_h1 546 40 70 3554142 139248760 = (3772689, 161709657) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 140 45 45 20 185 12 23 cML_h1 rIL_h1 546 40 30 3772689 161709657 = (3772689, 161709657) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 140 45 45 20 185 12 23 cML_h1 rIL_h1 546 30 0 3772689 161709657 = (3772689, 161709657) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 140 45 45 20 185 12 = (3772689, 161709657) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 45 + 185 = 40 + 190 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 190 = 40 + 150 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 150 = 40 + 110 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 110 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  exact hPK_h1_5
private theorem row_h1_ok : rowCheck win9.lo win9.hi 2 (win9.h1) = true := by
  change rowCheck 2601 2690 2 ⟨103, 140, 45, 45, 20, 12, 142⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win9_ok : windowCheck win9 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
