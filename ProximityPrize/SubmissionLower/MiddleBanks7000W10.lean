import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win10.o0: S=108, D=147, w=47, t=47, u=21, g=0, A=30750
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
private theorem row_o0_ok : rowCheck win10.lo win10.hi 1 (win10.ones 0) = true := by
  change rowCheck 2691 2760 1 ⟨108, 147, 47, 47, 21, 0, 30750⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win10.o1: S=120, D=163, w=52, t=52, u=24, g=1, A=33694
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 449, 472, 494, 515, 535, 554, 572, 589, 605, 620, 634, 647, 659, 670, 680, 689, 697, 704, 710, 715, 719, 722, 724]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699]
private theorem hMF_o1 : cFastB 52 52 24 215 52 52 = 725 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 725 = 26 := by decide +kernel
private theorem hML_o1 : buildCMid 52 52 24 215 (nmin (163 + 1) 52) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 725 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 163 52 52 24 = (100050, 9410500, 3354650) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 120 52 52 24 80 84 0 = 701216 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 120 52 52 24 80 4 701216 = 3498636 := by decide +kernel
private theorem hTR_o1_2 : triRankChunk 120 52 52 24 4 0 3498636 = 3500991 := by decide +kernel
private theorem hTR_o1 : triRankFastB 120 163 52 52 24 = 3500991 := by
  apply triRankFastB_of_chunk
  rw [show 163 + 1 = 80 + 84 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  rw [show 84 = 80 + 4 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_1]
  exact hTR_o1_2
private theorem hPK_o1_0 : pluckerChunk 163 52 52 24 215 1 26 cML_o1 rIL_o1 725 40 227 0 0 = (859551, 4313853) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 163 52 52 24 215 1 26 cML_o1 rIL_o1 725 40 187 859551 4313853 = (4275144, 47332208) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 163 52 52 24 215 1 26 cML_o1 rIL_o1 725 40 147 4275144 47332208 = (7028533, 161712989) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 163 52 52 24 215 1 26 cML_o1 rIL_o1 725 40 107 7028533 161712989 = (8627033, 289811489) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 163 52 52 24 215 1 26 cML_o1 rIL_o1 725 40 67 8627033 289811489 = (9122039, 347104350) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 163 52 52 24 215 1 26 cML_o1 rIL_o1 725 40 27 9122039 347104350 = (9131208, 348455880) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 163 52 52 24 215 1 26 cML_o1 rIL_o1 725 27 0 9131208 348455880 = (9131208, 348455880) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 163 52 52 24 215 1 = (9131208, 348455880) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 52 + 215 = 40 + 227 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 227 = 40 + 187 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 187 = 40 + 147 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 147 = 40 + 107 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 107 = 40 + 67 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 67 = 40 + 27 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win10.lo win10.hi 1 (win10.ones 1) = true := by
  change rowCheck 2691 2760 1 ⟨120, 163, 52, 52, 24, 1, 33694⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win10.o2: S=131, D=178, w=57, t=57, u=26, g=2, A=150422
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
private theorem row_o2_ok : rowCheck win10.lo win10.hi 1 (win10.ones 2) = true := by
  change rowCheck 2691 2760 1 ⟨131, 178, 57, 57, 26, 2, 150422⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win10.o3: S=142, D=193, w=62, t=61, u=29, g=3, A=124238
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 614, 642, 669, 695, 720, 744, 767, 789, 810, 830, 849, 867, 884, 900, 915, 929, 942, 954, 965, 975, 984, 992, 999, 1005, 1010, 1014, 1017]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006]
private theorem hMF_o3 : cFastB 62 61 29 255 61 62 = 1019 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 1019 = 31 := by decide +kernel
private theorem hML_o3 : buildCMid 62 61 29 255 (nmin (193 + 1) 61) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 1019 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 193 62 61 29 = (166128, 18516995, 6649371) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 142 62 61 29 80 114 0 = 825069 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 142 62 61 29 80 34 825069 = 6022691 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 142 62 61 29 34 0 6022691 = 6857661 := by decide +kernel
private theorem hTR_o3 : triRankFastB 142 193 62 61 29 = 6857661 := by
  apply triRankFastB_of_chunk
  rw [show 193 + 1 = 80 + 114 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 114 = 80 + 34 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 193 62 61 29 255 3 31 cML_o3 rIL_o3 1019 40 277 0 0 = (1026151, 7194647) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 193 62 61 29 255 3 31 cML_o3 rIL_o3 1019 40 237 1026151 7194647 = (6176380, 72217026) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 193 62 61 29 255 3 31 cML_o3 rIL_o3 1019 40 197 6176380 72217026 = (11297814, 258790038) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 193 62 61 29 255 3 31 cML_o3 rIL_o3 1019 40 157 11297814 258790038 = (14827674, 522342418) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 193 62 61 29 255 3 31 cML_o3 rIL_o3 1019 40 117 14827674 522342418 = (16727689, 737338267) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 193 62 61 29 255 3 31 cML_o3 rIL_o3 1019 40 77 16727689 737338267 = (17192239, 806106250) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 193 62 61 29 255 3 31 cML_o3 rIL_o3 1019 40 37 17192239 806106250 = (17194349, 806491378) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 193 62 61 29 255 3 31 cML_o3 rIL_o3 1019 37 0 17194349 806491378 = (17194349, 806491378) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 193 62 61 29 255 3 = (17194349, 806491378) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 62 + 255 = 40 + 277 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 277 = 40 + 237 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 237 = 40 + 197 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 197 = 40 + 157 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 157 = 40 + 117 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 117 = 40 + 77 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 77 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  exact hPK_o3_7
private theorem row_o3_ok : rowCheck win10.lo win10.hi 1 (win10.ones 3) = true := by
  change rowCheck 2691 2760 1 ⟨142, 193, 62, 61, 29, 3, 124238⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win10.o4: S=160, D=218, w=69, t=69, u=33, g=4, A=3821
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 663, 697, 730, 762, 793, 823, 852, 880, 907, 933, 958, 982, 1005, 1027, 1048, 1068, 1087, 1105, 1122, 1138, 1153, 1167, 1180, 1192, 1203, 1213, 1222, 1230, 1237, 1243, 1248, 1252, 1255, 1257]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230]
private theorem hMF_o4 : cFastB 69 69 33 287 69 69 = 1258 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1258 = 35 := by decide +kernel
private theorem hML_o4 : buildCMid 69 69 33 287 (nmin (218 + 1) 69) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1258 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 218 69 69 33 = (232101, 29170504, 10365104) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 160 69 69 33 80 139 0 = 867611 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 160 69 69 33 80 59 867611 = 7117797 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 160 69 69 33 59 0 7117797 = 10777658 := by decide +kernel
private theorem hTR_o4 : triRankFastB 160 218 69 69 33 = 10777658 := by
  apply triRankFastB_of_chunk
  rw [show 218 + 1 = 80 + 139 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 139 = 80 + 59 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 218 69 69 33 287 4 35 cML_o4 rIL_o4 1258 40 316 0 0 = (1168951, 9359334) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 218 69 69 33 287 4 35 cML_o4 rIL_o4 1258 40 276 1168951 9359334 = (7693387, 91729900) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 218 69 69 33 287 4 35 cML_o4 rIL_o4 1258 40 236 7693387 91729900 = (15319707, 338507656) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 218 69 69 33 287 4 35 cML_o4 rIL_o4 1258 40 196 15319707 338507656 = (21047065, 735546908) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 218 69 69 33 287 4 35 cML_o4 rIL_o4 1258 40 156 21047065 735546908 = (24761745, 1138898648) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 218 69 69 33 287 4 35 cML_o4 rIL_o4 1258 40 116 24761745 1138898648 = (26483331, 1390871709) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 218 69 69 33 287 4 35 cML_o4 rIL_o4 1258 40 76 26483331 1390871709 = (26742768, 1437546566) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 218 69 69 33 287 4 35 cML_o4 rIL_o4 1258 40 36 26742768 1437546566 = (26742768, 1437546566) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 218 69 69 33 287 4 35 cML_o4 rIL_o4 1258 36 0 26742768 1437546566 = (26742768, 1437546566) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 218 69 69 33 287 4 = (26742768, 1437546566) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 69 + 287 = 40 + 316 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 316 = 40 + 276 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 276 = 40 + 236 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 236 = 40 + 196 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 196 = 40 + 156 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 156 = 40 + 116 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 116 = 40 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 76 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  exact hPK_o4_8
private theorem row_o4_ok : rowCheck win10.lo win10.hi 1 (win10.ones 4) = true := by
  change rowCheck 2691 2760 1 ⟨160, 218, 69, 69, 33, 4, 3821⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win10.o5: S=190, D=259, w=81, t=79, u=37, g=5, A=1684
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 779, 817, 855, 893, 931, 969, 1007, 1044, 1080, 1115, 1149, 1182, 1214, 1245, 1275, 1304, 1332, 1359, 1385, 1410, 1434, 1457, 1479, 1500, 1520, 1539, 1557, 1574, 1590, 1605, 1619, 1632, 1644, 1655, 1665, 1674, 1682, 1689, 1695, 1700, 1704]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437, 1476, 1515, 1555, 1595, 1636, 1677]
private theorem hMF_o5 : cFastB 81 79 37 340 79 81 = 1707 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1707 = 41 := by decide +kernel
private theorem hML_o5 : buildCMid 81 79 37 340 (nmin (259 + 1) 79) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1707 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 259 81 79 37 = (374806, 55869440, 19601818) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 190 81 79 37 80 180 0 = 947206 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 190 81 79 37 80 100 947206 = 8210500 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 190 81 79 37 80 20 8210500 = 20415785 := by decide +kernel
private theorem hTR_o5_3 : triRankChunk 190 81 79 37 20 0 20415785 = 20686440 := by decide +kernel
private theorem hTR_o5 : triRankFastB 190 259 81 79 37 = 20686440 := by
  apply triRankFastB_of_chunk
  rw [show 259 + 1 = 80 + 180 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 180 = 80 + 100 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  rw [show 100 = 80 + 20 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_2]
  exact hTR_o5_3
private theorem hPK_o5_0 : pluckerChunk 259 81 79 37 340 5 41 cML_o5 rIL_o5 1707 40 381 0 0 = (1406951, 12663845) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 259 81 79 37 340 5 41 cML_o5 rIL_o5 1707 40 341 1406951 12663845 = (9835119, 122168230) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 259 81 79 37 340 5 41 cML_o5 rIL_o5 1707 40 301 9835119 122168230 = (23041234, 464978581) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 259 81 79 37 340 5 41 cML_o5 rIL_o5 1707 40 261 23041234 464978581 = (33952262, 1107006838) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 259 81 79 37 340 5 41 cML_o5 rIL_o5 1707 40 221 33952262 1107006838 = (42148962, 1911846938) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 259 81 79 37 340 5 41 cML_o5 rIL_o5 1707 40 181 42148962 1911846938 = (47614462, 2663485438) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 259 81 79 37 340 5 41 cML_o5 rIL_o5 1707 40 141 47614462 2663485438 = (50370008, 3147625174) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 259 81 79 37 340 5 41 cML_o5 rIL_o5 1707 40 101 50370008 3147625174 = (50979938, 3276406823) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 259 81 79 37 340 5 41 cML_o5 rIL_o5 1707 40 61 50979938 3276406823 = (50981992, 3276917129) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 259 81 79 37 340 5 41 cML_o5 rIL_o5 1707 40 21 50981992 3276917129 = (50981992, 3276917129) := by decide +kernel
private theorem hPK_o5_10 : pluckerChunk 259 81 79 37 340 5 41 cML_o5 rIL_o5 1707 21 0 50981992 3276917129 = (50981992, 3276917129) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 259 81 79 37 340 5 = (50981992, 3276917129) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 81 + 340 = 40 + 381 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 381 = 40 + 341 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 341 = 40 + 301 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 301 = 40 + 261 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 261 = 40 + 221 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 221 = 40 + 181 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 181 = 40 + 141 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 141 = 40 + 101 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 101 = 40 + 61 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  rw [show 61 = 40 + 21 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_9]
  exact hPK_o5_10
private theorem row_o5_ok : rowCheck win10.lo win10.hi 1 (win10.ones 5) = true := by
  change rowCheck 2691 2760 1 ⟨190, 259, 81, 79, 37, 5, 1684⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win10.o6: S=207, D=278, w=94, t=92, u=45, g=6, A=1589
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1127, 1173, 1219, 1265, 1310, 1354, 1397, 1439, 1480, 1520, 1559, 1597, 1634, 1670, 1705, 1739, 1772, 1804, 1835, 1865, 1894, 1922, 1949, 1975, 2000, 2024, 2047, 2069, 2090, 2110, 2129, 2147, 2164, 2180, 2195, 2209, 2222, 2234, 2245, 2255, 2264, 2272, 2279, 2285, 2290, 2294]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659, 1701, 1743, 1786, 1829, 1873, 1917, 1962, 2007, 2053, 2099, 2146, 2193, 2241, 2289]
private theorem hMF_o6 : cFastB 94 92 45 372 92 94 = 2297 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 2297 = 47 := by decide +kernel
private theorem hML_o6 : buildCMid 94 92 45 372 (nmin (278 + 1) 92) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 2297 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 278 94 92 45 = (533043, 86164409, 32386798) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 207 94 92 45 80 199 0 = 1501013 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 207 94 92 45 80 119 1501013 = 11190141 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 207 94 92 45 80 39 11190141 = 30338942 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 207 94 92 45 39 0 30338942 = 32241752 := by decide +kernel
private theorem hTR_o6 : triRankFastB 207 278 94 92 45 = 32241752 := by
  apply triRankFastB_of_chunk
  rw [show 278 + 1 = 80 + 199 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 199 = 80 + 119 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 119 = 80 + 39 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  exact hTR_o6_3
private theorem hPK_o6_0 : pluckerChunk 278 94 92 45 372 6 47 cML_o6 rIL_o6 2297 40 426 0 0 = (1514051, 15138898) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 278 94 92 45 372 6 47 cML_o6 rIL_o6 2297 40 386 1514051 15138898 = (10649791, 142803788) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 278 94 92 45 372 6 47 cML_o6 rIL_o6 2297 40 346 10649791 142803788 = (29093012, 545588065) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 278 94 92 45 372 6 47 cML_o6 rIL_o6 2297 40 306 29093012 545588065 = (45948031, 1355106041) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 278 94 92 45 372 6 47 cML_o6 rIL_o6 2297 40 266 45948031 1355106041 = (59293682, 2498019760) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 278 94 92 45 372 6 47 cML_o6 rIL_o6 2297 40 226 59293682 2498019760 = (68964742, 3708683160) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 278 94 92 45 372 6 47 cML_o6 rIL_o6 2297 40 186 68964742 3708683160 = (74960858, 4693202432) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 278 94 92 45 372 6 47 cML_o6 rIL_o6 2297 40 146 74960858 4693202432 = (77489628, 5203472714) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 278 94 92 45 372 6 47 cML_o6 rIL_o6 2297 40 106 77489628 5203472714 = (77836755, 5285671040) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 278 94 92 45 372 6 47 cML_o6 rIL_o6 2297 40 66 77836755 5285671040 = (77836755, 5285671040) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 278 94 92 45 372 6 47 cML_o6 rIL_o6 2297 40 26 77836755 5285671040 = (77836755, 5285671040) := by decide +kernel
private theorem hPK_o6_11 : pluckerChunk 278 94 92 45 372 6 47 cML_o6 rIL_o6 2297 26 0 77836755 5285671040 = (77836755, 5285671040) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 278 94 92 45 372 6 = (77836755, 5285671040) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 94 + 372 = 40 + 426 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 426 = 40 + 386 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 386 = 40 + 346 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 346 = 40 + 306 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 306 = 40 + 266 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 266 = 40 + 226 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 226 = 40 + 186 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 186 = 40 + 146 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 146 = 40 + 106 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 106 = 40 + 66 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  rw [show 66 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_10]
  exact hPK_o6_11
private theorem row_o6_ok : rowCheck win10.lo win10.hi 1 (win10.ones 6) = true := by
  change rowCheck 2691 2760 1 ⟨207, 278, 94, 92, 45, 6, 1589⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win10.o7: S=213, D=293, w=98, t=97, u=42, g=7, A=2436
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 989, 1032, 1075, 1118, 1161, 1204, 1247, 1290, 1333, 1376, 1419, 1462, 1505, 1548, 1590, 1631, 1671, 1710, 1748, 1785, 1821, 1856, 1890, 1923, 1955, 1986, 2016, 2045, 2073, 2100, 2126, 2151, 2175, 2198, 2220, 2241, 2261, 2280, 2298, 2315, 2331, 2346, 2360, 2373, 2385, 2396, 2406, 2415, 2423, 2430, 2436, 2441, 2445, 2448]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852, 1896, 1941, 1986, 2032, 2078, 2125, 2172, 2220, 2268, 2317, 2366, 2416]
private theorem hMF_o7 : cFastB 98 97 42 391 97 98 = 2450 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 2450 = 49 := by decide +kernel
private theorem hML_o7 : buildCMid 98 97 42 391 (nmin (293 + 1) 97) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 2450 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 293 98 97 42 = (600299, 102125898, 37729804) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 213 98 97 42 80 214 0 = 1248660 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 213 98 97 42 80 134 1248660 = 10287047 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 213 98 97 42 80 54 10287047 = 31467236 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 213 98 97 42 54 0 31467236 = 36223251 := by decide +kernel
private theorem hTR_o7 : triRankFastB 213 293 98 97 42 = 36223251 := by
  apply triRankFastB_of_chunk
  rw [show 293 + 1 = 80 + 214 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 214 = 80 + 134 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 134 = 80 + 54 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 293 98 97 42 391 7 49 cML_o7 rIL_o7 2450 40 449 0 0 = (1597351, 17566995) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 293 98 97 42 391 7 49 cML_o7 rIL_o7 2450 40 409 1597351 17566995 = (11281191, 162482025) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 293 98 97 42 391 7 49 cML_o7 rIL_o7 2450 40 369 11281191 162482025 = (31671550, 615650878) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 293 98 97 42 391 7 49 cML_o7 rIL_o7 2450 40 329 31671550 615650878 = (51029339, 1527289686) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 293 98 97 42 391 7 49 cML_o7 rIL_o7 2450 40 289 51029339 1527289686 = (66706491, 2845154889) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 293 98 97 42 391 7 49 cML_o7 rIL_o7 2450 40 249 66706491 2845154889 = (78466171, 4299772029) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 293 98 97 42 391 7 49 cML_o7 rIL_o7 2450 40 209 78466171 4299772029 = (86305851, 5577885169) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 293 98 97 42 391 7 49 cML_o7 rIL_o7 2450 40 169 86305851 5577885169 = (90288577, 6379874821) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 293 98 97 42 391 7 49 cML_o7 rIL_o7 2450 40 129 90288577 6379874821 = (91284987, 6617175828) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 293 98 97 42 391 7 49 cML_o7 rIL_o7 2450 40 89 91284987 6617175828 = (91297936, 6620742176) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 293 98 97 42 391 7 49 cML_o7 rIL_o7 2450 40 49 91297936 6620742176 = (91297936, 6620742176) := by decide +kernel
private theorem hPK_o7_11 : pluckerChunk 293 98 97 42 391 7 49 cML_o7 rIL_o7 2450 40 9 91297936 6620742176 = (91297936, 6620742176) := by decide +kernel
private theorem hPK_o7_12 : pluckerChunk 293 98 97 42 391 7 49 cML_o7 rIL_o7 2450 9 0 91297936 6620742176 = (91297936, 6620742176) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 293 98 97 42 391 7 = (91297936, 6620742176) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 98 + 391 = 40 + 449 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 449 = 40 + 409 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 409 = 40 + 369 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 369 = 40 + 329 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 329 = 40 + 289 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 289 = 40 + 249 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 249 = 40 + 209 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 209 = 40 + 169 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 169 = 40 + 129 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 129 = 40 + 89 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  rw [show 89 = 40 + 49 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_10]
  rw [show 49 = 40 + 9 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_11]
  exact hPK_o7_12
private theorem row_o7_ok : rowCheck win10.lo win10.hi 1 (win10.ones 7) = true := by
  change rowCheck 2691 2760 1 ⟨213, 293, 98, 97, 42, 7, 2436⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win10.o8: S=204, D=278, w=88, t=88, u=35, g=8, A=1092818
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 738, 774, 810, 846, 882, 918, 954, 990, 1026, 1062, 1098, 1134, 1170, 1206, 1242, 1278, 1314, 1349, 1383, 1416, 1448, 1479, 1509, 1538, 1566, 1593, 1619, 1644, 1668, 1691, 1713, 1734, 1754, 1773, 1791, 1808, 1824, 1839, 1853, 1866, 1878, 1889, 1899, 1908, 1916, 1923, 1929, 1934, 1938, 1941, 1943]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917]
private theorem hMF_o8 : cFastB 88 88 35 366 88 88 = 1944 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1944 = 44 := by decide +kernel
private theorem hML_o8 : buildCMid 88 88 35 366 (nmin (278 + 1) 88) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1944 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 278 88 88 35 = (456840, 73210230, 25587690) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 204 88 88 35 80 199 0 = 1022265 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 204 88 88 35 80 119 1022265 = 8748296 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 204 88 88 35 80 39 8748296 = 25153545 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 204 88 88 35 39 0 25153545 = 27022710 := by decide +kernel
private theorem hTR_o8 : triRankFastB 204 278 88 88 35 = 27022710 := by
  apply triRankFastB_of_chunk
  rw [show 278 + 1 = 80 + 199 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 199 = 80 + 119 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 119 = 80 + 39 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 278 88 88 35 366 8 44 cML_o8 rIL_o8 1944 40 414 0 0 = (1502151, 18024522) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 278 88 88 35 366 8 44 cML_o8 rIL_o8 1944 40 374 1502151 18024522 = (10542761, 162712801) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 278 88 88 35 366 8 44 cML_o8 rIL_o8 1944 40 334 10542761 162712801 = (26461744, 597361813) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 278 88 88 35 366 8 44 cML_o8 rIL_o8 1944 40 294 26461744 597361813 = (40109322, 1400370095) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 278 88 88 35 366 8 44 cML_o8 rIL_o8 1944 40 254 40109322 1400370095 = (50682642, 2436897455) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 278 88 88 35 366 8 44 cML_o8 rIL_o8 1944 40 214 50682642 2436897455 = (58145562, 3463930415) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 278 88 88 35 366 8 44 cML_o8 rIL_o8 1944 40 174 58145562 3463930415 = (62498707, 4232760888) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 278 88 88 35 366 8 44 cML_o8 rIL_o8 1944 40 134 62498707 4232760888 = (64007417, 4555699022) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 278 88 88 35 366 8 44 cML_o8 rIL_o8 1944 40 94 64007417 4555699022 = (64100163, 4578767663) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 278 88 88 35 366 8 44 cML_o8 rIL_o8 1944 40 54 64100163 4578767663 = (64100163, 4578767663) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 278 88 88 35 366 8 44 cML_o8 rIL_o8 1944 40 14 64100163 4578767663 = (64100163, 4578767663) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 278 88 88 35 366 8 44 cML_o8 rIL_o8 1944 14 0 64100163 4578767663 = (64100163, 4578767663) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 278 88 88 35 366 8 = (64100163, 4578767663) := by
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
private theorem row_o8_ok : rowCheck win10.lo win10.hi 1 (win10.ones 8) = true := by
  change rowCheck 2691 2760 1 ⟨204, 278, 88, 88, 35, 8, 1092818⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win10.o9: S=150, D=204, w=65, t=65, u=29, g=1, A=791
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 675, 704, 732, 759, 785, 810, 834, 857, 879, 900, 920, 939, 957, 974, 990, 1005, 1019, 1032, 1044, 1055, 1065, 1074, 1082, 1089, 1095, 1100, 1104, 1107, 1109]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086]
private theorem hMF_o9 : cFastB 65 65 29 269 65 65 = 1110 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1110 = 33 := by decide +kernel
private theorem hML_o9 : buildCMid 65 65 29 269 (nmin (204 + 1) 65) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1110 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 204 65 65 29 = (191475, 22537070, 8014240) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 150 65 65 29 80 125 0 = 837844 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 150 65 65 29 80 45 837844 = 6540725 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 150 65 65 29 45 0 6540725 = 8350490 := by decide +kernel
private theorem hTR_o9 : triRankFastB 150 204 65 65 29 = 8350490 := by
  apply triRankFastB_of_chunk
  rw [show 204 + 1 = 80 + 125 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 125 = 80 + 45 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 204 65 65 29 269 1 33 cML_o9 rIL_o9 1110 40 294 0 0 = (1103501, 5527002) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 204 65 65 29 269 1 33 cML_o9 rIL_o9 1110 40 254 1103501 5527002 = (6929471, 63463531) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 204 65 65 29 269 1 33 cML_o9 rIL_o9 1110 40 214 6929471 63463531 = (13240588, 251043771) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 204 65 65 29 269 1 33 cML_o9 rIL_o9 1110 40 174 13240588 251043771 = (17884889, 559265334) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 204 65 65 29 269 1 33 cML_o9 rIL_o9 1110 40 134 17884889 559265334 = (20753289, 861629634) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 204 65 65 29 269 1 33 cML_o9 rIL_o9 1110 40 94 20753289 861629634 = (21896779, 1024466209) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 204 65 65 29 269 1 33 cML_o9 rIL_o9 1110 40 54 21896779 1024466209 = (21992264, 1041149886) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 204 65 65 29 269 1 33 cML_o9 rIL_o9 1110 40 14 21992264 1041149886 = (21992264, 1041149886) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 204 65 65 29 269 1 33 cML_o9 rIL_o9 1110 14 0 21992264 1041149886 = (21992264, 1041149886) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 204 65 65 29 269 1 = (21992264, 1041149886) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 65 + 269 = 40 + 294 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 294 = 40 + 254 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 254 = 40 + 214 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 214 = 40 + 174 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 174 = 40 + 134 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 134 = 40 + 94 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 94 = 40 + 54 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 54 = 40 + 14 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  exact hPK_o9_8
private theorem row_o9_ok : rowCheck win10.lo win10.hi 1 (win10.ones 9) = true := by
  change rowCheck 2691 2760 1 ⟨150, 204, 65, 65, 29, 1, 791⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win10.h0: S=40, D=54, w=17, t=17, u=7, g=1, A=76
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87]
private theorem hMF_h0 : cFastB 17 17 7 71 17 17 = 88 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 88 = 9 := by decide +kernel
private theorem hML_h0 : buildCMid 17 17 7 71 (nmin (54 + 1) 17) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 88 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 54 17 17 7 = (4092, 127204, 43856) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 40 17 17 7 55 0 0 = 48984 := by decide +kernel
private theorem hTR_h0 : triRankFastB 40 54 17 17 7 = 48984 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 54 17 17 7 71 1 9 cML_h0 rIL_h0 88 40 48 0 0 = (93000, 861734) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 54 17 17 7 71 1 9 cML_h0 rIL_h0 88 40 8 93000 861734 = (117200, 1624068) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 54 17 17 7 71 1 9 cML_h0 rIL_h0 88 8 0 117200 1624068 = (117200, 1624068) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 54 17 17 7 71 1 = (117200, 1624068) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 17 + 71 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  exact hPK_h0_2
private theorem row_h0_ok : rowCheck win10.lo win10.hi 2 (win10.h0) = true := by
  change rowCheck 2691 2760 2 ⟨40, 54, 17, 17, 7, 1, 76⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win10.h1: S=122, D=166, w=53, t=53, u=25, g=15, A=159
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 454, 478, 501, 523, 544, 564, 583, 601, 618, 634, 649, 663, 676, 688, 699, 709, 718, 726, 733, 739, 744, 748, 751, 753]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510, 540, 570, 601, 632, 664, 696, 729]
private theorem hMF_h1 : cFastB 53 53 25 219 53 53 = 754 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 754 = 27 := by decide +kernel
private theorem hML_h1 : buildCMid 53 53 25 219 (nmin (166 + 1) 53) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 15 754 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 166 53 53 25 = (105937, 10148840, 3625388) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 122 53 53 25 80 87 0 = 710072 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 122 53 53 25 80 7 710072 = 3749090 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 122 53 53 25 7 0 3749090 = 3758960 := by decide +kernel
private theorem hTR_h1 : triRankFastB 122 166 53 53 25 = 3758960 := by
  apply triRankFastB_of_chunk
  rw [show 166 + 1 = 80 + 87 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  rw [show 87 = 80 + 7 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_1]
  exact hTR_h1_2
private theorem hPK_h1_0 : pluckerChunk 166 53 53 25 219 15 27 cML_h1 rIL_h1 754 40 232 0 0 = (794101, 15105788) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 166 53 53 25 219 15 27 cML_h1 rIL_h1 754 40 192 794101 15105788 = (3890770, 107485035) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 166 53 53 25 219 15 27 cML_h1 rIL_h1 754 40 152 3890770 107485035 = (6105330, 252771335) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 166 53 53 25 219 15 27 cML_h1 rIL_h1 754 40 112 6105330 252771335 = (7113900, 357514937) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 166 53 53 25 219 15 27 cML_h1 rIL_h1 754 40 72 7113900 357514937 = (7209666, 370601582) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 166 53 53 25 219 15 27 cML_h1 rIL_h1 754 40 32 7209666 370601582 = (7209666, 370601582) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 166 53 53 25 219 15 27 cML_h1 rIL_h1 754 32 0 7209666 370601582 = (7209666, 370601582) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 166 53 53 25 219 15 = (7209666, 370601582) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 53 + 219 = 40 + 232 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 232 = 40 + 192 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 192 = 40 + 152 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 152 = 40 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 112 = 40 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 72 = 40 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  exact hPK_h1_6
private theorem row_h1_ok : rowCheck win10.lo win10.hi 2 (win10.h1) = true := by
  change rowCheck 2691 2760 2 ⟨122, 166, 53, 53, 25, 15, 159⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win10_ok : windowCheck win10 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
