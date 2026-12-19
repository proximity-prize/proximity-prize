import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win7.o0: S=108, D=147, w=47, t=47, u=21, g=0, A=29689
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
private theorem row_o0_ok : rowCheck win7.lo win7.hi 1 (win7.ones 0) = true := by
  change rowCheck 2601 2675 1 ⟨108, 147, 47, 47, 21, 0, 29689⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win7.o1: S=119, D=162, w=52, t=52, u=24, g=1, A=63129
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
private theorem row_o1_ok : rowCheck win7.lo win7.hi 1 (win7.ones 1) = true := by
  change rowCheck 2601 2675 1 ⟨119, 162, 52, 52, 24, 1, 63129⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win7.o2: S=132, D=180, w=56, t=56, u=27, g=2, A=252052
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 489, 515, 540, 564, 587, 609, 630, 650, 669, 687, 704, 720, 735, 749, 762, 774, 785, 795, 804, 812, 819, 825, 830, 834, 837, 839]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832]
private theorem hMF_o2 : cFastB 56 56 27 236 56 56 = 840 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 840 = 28 := by decide +kernel
private theorem hML_o2 : buildCMid 56 56 27 236 (nmin (180 + 1) 56) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 840 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 180 56 56 27 = (128520, 13307210, 4656778) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 132 56 56 27 80 101 0 = 703693 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 132 56 56 27 80 21 703693 = 4731902 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 132 56 56 27 21 0 4731902 = 4939109 := by decide +kernel
private theorem hTR_o2 : triRankFastB 132 180 56 56 27 = 4939109 := by
  apply triRankFastB_of_chunk
  rw [show 180 + 1 = 80 + 101 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 101 = 80 + 21 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 180 56 56 27 236 2 28 cML_o2 rIL_o2 840 40 252 0 0 = (954751, 5742028) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 180 56 56 27 236 2 28 cML_o2 rIL_o2 840 40 212 954751 5742028 = (5205436, 59912012) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 180 56 56 27 236 2 28 cML_o2 rIL_o2 840 40 172 5205436 59912012 = (8964033, 209909109) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 180 56 56 27 236 2 28 cML_o2 rIL_o2 840 40 132 8964033 209909109 = (11390993, 400823509) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 180 56 56 27 236 2 28 cML_o2 rIL_o2 840 40 92 11390993 400823509 = (12482609, 527709137) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 180 56 56 27 236 2 28 cML_o2 rIL_o2 840 40 52 12482609 527709137 = (12611257, 546793957) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 180 56 56 27 236 2 28 cML_o2 rIL_o2 840 40 12 12611257 546793957 = (12611257, 546793957) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 180 56 56 27 236 2 28 cML_o2 rIL_o2 840 12 0 12611257 546793957 = (12611257, 546793957) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 180 56 56 27 236 2 = (12611257, 546793957) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 56 + 236 = 40 + 252 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 252 = 40 + 212 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 212 = 40 + 172 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 172 = 40 + 132 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 132 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  exact hPK_o2_7
private theorem row_o2_ok : rowCheck win7.lo win7.hi 1 (win7.ones 2) = true := by
  change rowCheck 2601 2675 1 ⟨132, 180, 56, 56, 27, 2, 252052⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win7.o3: S=141, D=192, w=61, t=61, u=29, g=3, A=70841
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 584, 612, 639, 665, 690, 714, 737, 759, 780, 800, 819, 837, 854, 870, 885, 899, 912, 924, 935, 945, 954, 962, 969, 975, 980, 984, 987, 989]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974]
private theorem hMF_o3 : cFastB 61 61 29 253 61 61 = 990 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 990 = 31 := by decide +kernel
private theorem hML_o3 : buildCMid 61 61 29 253 (nmin (192 + 1) 61) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 990 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 192 61 61 29 = (160875, 17815380, 6345010) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 141 61 61 29 80 113 0 = 790908 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 141 61 61 29 80 33 790908 = 5824599 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 141 61 61 29 33 0 5824599 = 6589269 := by decide +kernel
private theorem hTR_o3 : triRankFastB 141 192 61 61 29 = 6589269 := by
  apply triRankFastB_of_chunk
  rw [show 192 + 1 = 80 + 113 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 113 = 80 + 33 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 192 61 61 29 253 3 31 cML_o3 rIL_o3 990 40 274 0 0 = (1020201, 7153158) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 192 61 61 29 253 3 31 cML_o3 rIL_o3 990 40 234 1020201 7153158 = (6060501, 71689285) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 192 61 61 29 253 3 31 cML_o3 rIL_o3 990 40 194 6060501 71689285 = (10978856, 255173224) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 192 61 61 29 253 3 31 cML_o3 rIL_o3 990 40 154 10978856 255173224 = (14345056, 510013324) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 192 61 61 29 253 3 31 cML_o3 rIL_o3 990 40 114 14345056 510013324 = (16128045, 713497461) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 192 61 61 29 253 3 31 cML_o3 rIL_o3 990 40 74 16128045 713497461 = (16536405, 774214735) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 192 61 61 29 253 3 31 cML_o3 rIL_o3 990 40 34 16536405 774214735 = (16537261, 774372166) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 192 61 61 29 253 3 31 cML_o3 rIL_o3 990 34 0 16537261 774372166 = (16537261, 774372166) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 192 61 61 29 253 3 = (16537261, 774372166) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 61 + 253 = 40 + 274 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 274 = 40 + 234 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 234 = 40 + 194 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 194 = 40 + 154 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 154 = 40 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 114 = 40 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 74 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  exact hPK_o3_7
private theorem row_o3_ok : rowCheck win7.lo win7.hi 1 (win7.ones 3) = true := by
  change rowCheck 2601 2675 1 ⟨141, 192, 61, 61, 29, 3, 70841⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win7.o4: S=151, D=205, w=66, t=66, u=32, g=4, A=50442
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 659, 690, 720, 749, 777, 804, 830, 855, 879, 902, 924, 945, 965, 984, 1002, 1019, 1035, 1050, 1064, 1077, 1089, 1100, 1110, 1119, 1127, 1134, 1140, 1145, 1149, 1152, 1154]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126]
private theorem hMF_o4 : cFastB 66 66 32 271 66 66 = 1155 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1155 = 33 := by decide +kernel
private theorem hML_o4 : buildCMid 66 66 32 271 (nmin (205 + 1) 66) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1155 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 205 66 66 32 = (199815, 23666720, 8533173) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 151 66 66 32 80 126 0 = 885626 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 151 66 66 32 80 46 885626 = 6828509 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 151 66 66 32 46 0 6828509 = 8775839 := by decide +kernel
private theorem hTR_o4 : triRankFastB 151 205 66 66 32 = 8775839 := by
  apply triRankFastB_of_chunk
  rw [show 205 + 1 = 80 + 126 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 126 = 80 + 46 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 205 66 66 32 271 4 33 cML_o4 rIL_o4 1155 40 297 0 0 = (1091601, 8742627) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 205 66 66 32 271 4 33 cML_o4 rIL_o4 1155 40 257 1091601 8742627 = (6942438, 84958080) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 205 66 66 32 271 4 33 cML_o4 rIL_o4 1155 40 217 6942438 84958080 = (13291344, 306001514) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 205 66 66 32 271 4 33 cML_o4 rIL_o4 1155 40 177 13291344 306001514 = (17860644, 637537914) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 205 66 66 32 271 4 33 cML_o4 rIL_o4 1155 40 137 17860644 637537914 = (20581944, 940994314) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 205 66 66 32 271 4 33 cML_o4 rIL_o4 1155 40 97 20581944 940994314 = (21540929, 1082995532) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 205 66 66 32 271 4 33 cML_o4 rIL_o4 1155 40 57 21540929 1082995532 = (21588939, 1091663619) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 205 66 66 32 271 4 33 cML_o4 rIL_o4 1155 40 17 21588939 1091663619 = (21588939, 1091663619) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 205 66 66 32 271 4 33 cML_o4 rIL_o4 1155 17 0 21588939 1091663619 = (21588939, 1091663619) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 205 66 66 32 271 4 = (21588939, 1091663619) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 66 + 271 = 40 + 297 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 297 = 40 + 257 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 257 = 40 + 217 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 217 = 40 + 177 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 177 = 40 + 137 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 137 = 40 + 97 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 97 = 40 + 57 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 57 = 40 + 17 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  exact hPK_o4_8
private theorem row_o4_ok : rowCheck win7.lo win7.hi 1 (win7.ones 4) = true := by
  change rowCheck 2601 2675 1 ⟨151, 205, 66, 66, 32, 4, 50442⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win7.o5: S=161, D=219, w=70, t=70, u=34, g=5, A=61672
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 734, 767, 799, 830, 860, 889, 917, 944, 970, 995, 1019, 1042, 1064, 1085, 1105, 1124, 1142, 1159, 1175, 1190, 1204, 1217, 1229, 1240, 1250, 1259, 1267, 1274, 1280, 1285, 1289, 1292, 1294]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287]
private theorem hMF_o5 : cFastB 70 70 34 289 70 70 = 1295 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1295 = 35 := by decide +kernel
private theorem hML_o5 : buildCMid 70 70 34 289 (nmin (219 + 1) 70) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1295 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 219 70 70 34 = (239575, 30286165, 10857280) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 161 70 70 34 80 140 0 = 907914 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 161 70 70 34 80 60 907914 = 7347045 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 161 70 70 34 60 0 7347045 = 11199380 := by decide +kernel
private theorem hTR_o5 : triRankFastB 161 219 70 70 34 = 11199380 := by
  apply triRankFastB_of_chunk
  rw [show 219 + 1 = 80 + 140 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 140 = 80 + 60 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 219 70 70 34 289 5 35 cML_o5 rIL_o5 1295 40 319 0 0 = (1168951, 10528285) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 219 70 70 34 289 5 35 cML_o5 rIL_o5 1295 40 279 1168951 10528285 = (7754031, 99778188) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 219 70 70 34 289 5 35 cML_o5 rIL_o5 1295 40 239 7754031 99778188 = (15578571, 360861936) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 219 70 70 34 289 5 35 cML_o5 rIL_o5 1295 40 199 15578571 360861936 = (21441847, 774088532) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 219 70 70 34 289 5 35 cML_o5 rIL_o5 1295 40 159 21441847 774088532 = (25233227, 1190175172) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 219 70 70 34 289 5 35 cML_o5 rIL_o5 1295 40 119 25233227 1190175172 = (26973853, 1446969246) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 219 70 70 34 289 5 35 cML_o5 rIL_o5 1295 40 79 26973853 1446969246 = (27227740, 1492955451) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 219 70 70 34 289 5 35 cML_o5 rIL_o5 1295 40 39 27227740 1492955451 = (27227740, 1492955451) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 219 70 70 34 289 5 35 cML_o5 rIL_o5 1295 39 0 27227740 1492955451 = (27227740, 1492955451) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 219 70 70 34 289 5 = (27227740, 1492955451) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 70 + 289 = 40 + 319 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 319 = 40 + 279 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 279 = 40 + 239 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 239 = 40 + 199 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 199 = 40 + 159 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 159 = 40 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 119 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  exact hPK_o5_8
private theorem row_o5_ok : rowCheck win7.lo win7.hi 1 (win7.ones 5) = true := by
  change rowCheck 2601 2675 1 ⟨161, 219, 70, 70, 34, 5, 61672⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win7.o6: S=171, D=233, w=74, t=74, u=36, g=6, A=85324
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 740, 777, 813, 848, 882, 915, 947, 978, 1008, 1037, 1065, 1092, 1118, 1143, 1167, 1190, 1212, 1233, 1253, 1272, 1290, 1307, 1323, 1338, 1352, 1365, 1377, 1388, 1398, 1407, 1415, 1422, 1428, 1433, 1437, 1440, 1442]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419]
private theorem hMF_o6 : cFastB 74 74 36 307 74 74 = 1443 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1443 = 37 := by decide +kernel
private theorem hML_o6 : buildCMid 74 74 36 307 (nmin (233 + 1) 74) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1443 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 233 74 74 36 = (284271, 38202944, 13625731) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 171 74 74 36 80 154 0 = 927996 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 171 74 74 36 80 74 927996 = 7725636 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 171 74 74 36 74 0 7725636 = 14092633 := by decide +kernel
private theorem hTR_o6 : triRankFastB 171 233 74 74 36 = 14092633 := by
  apply triRankFastB_of_chunk
  rw [show 233 + 1 = 80 + 154 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 154 = 80 + 74 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 233 74 74 36 307 6 37 cML_o6 rIL_o6 1443 40 341 0 0 = (1246301, 12468643) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 233 74 74 36 307 6 37 cML_o6 rIL_o6 1443 40 301 1246301 12468643 = (8516160, 115736986) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 233 74 74 36 307 6 37 cML_o6 rIL_o6 1443 40 261 8516160 115736986 = (18016441, 419637492) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 233 74 74 36 307 6 37 cML_o6 rIL_o6 1443 40 221 18016441 419637492 = (25376998, 922480439) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 233 74 74 36 307 6 37 cML_o6 rIL_o6 1443 40 181 25376998 922480439 = (30429618, 1466953119) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 233 74 74 36 307 6 37 cML_o6 rIL_o6 1443 40 141 30429618 1466953119 = (33175153, 1868738842) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 233 74 74 36 307 6 37 cML_o6 rIL_o6 1443 40 101 33175153 1868738842 = (33907033, 2002070350) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 233 74 74 36 307 6 37 cML_o6 rIL_o6 1443 40 61 33907033 2002070350 = (33916777, 2004183922) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 233 74 74 36 307 6 37 cML_o6 rIL_o6 1443 40 21 33916777 2004183922 = (33916777, 2004183922) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 233 74 74 36 307 6 37 cML_o6 rIL_o6 1443 21 0 33916777 2004183922 = (33916777, 2004183922) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 233 74 74 36 307 6 = (33916777, 2004183922) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 74 + 307 = 40 + 341 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 341 = 40 + 301 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 301 = 40 + 261 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 261 = 40 + 221 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 221 = 40 + 181 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 181 = 40 + 141 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 141 = 40 + 101 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 101 = 40 + 61 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 61 = 40 + 21 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  exact hPK_o6_9
private theorem row_o6_ok : rowCheck win7.lo win7.hi 1 (win7.ones 6) = true := by
  change rowCheck 2601 2675 1 ⟨171, 233, 74, 74, 36, 6, 85324⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win7.o7: S=181, D=246, w=78, t=78, u=38, g=7, A=142591
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 819, 858, 896, 933, 969, 1004, 1038, 1071, 1103, 1134, 1164, 1193, 1221, 1248, 1274, 1299, 1323, 1346, 1368, 1389, 1409, 1428, 1446, 1463, 1479, 1494, 1508, 1521, 1533, 1544, 1554, 1563, 1571, 1578, 1584, 1589, 1593, 1596, 1598]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597]
private theorem hMF_o7 : cFastB 78 78 38 324 78 78 = 1599 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1599 = 39 := by decide +kernel
private theorem hML_o7 : buildCMid 78 78 38 324 (nmin (246 + 1) 78) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1599 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 246 78 78 38 = (332592, 47181160, 16808896) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 181 78 78 38 80 167 0 = 983235 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 181 78 78 38 80 87 983235 = 8204160 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 181 78 78 38 80 7 8204160 = 17497646 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 181 78 78 38 7 0 17497646 = 17512472 := by decide +kernel
private theorem hTR_o7 : triRankFastB 181 246 78 78 38 = 17512472 := by
  apply triRankFastB_of_chunk
  rw [show 246 + 1 = 80 + 167 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 167 = 80 + 87 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 87 = 80 + 7 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 246 78 78 38 324 7 39 cML_o7 rIL_o7 1599 40 362 0 0 = (1317701, 14498412) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 246 78 78 38 324 7 39 cML_o7 rIL_o7 1599 40 322 1317701 14498412 = (9153575, 132166530) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 246 78 78 38 324 7 39 cML_o7 rIL_o7 1599 40 282 9153575 132166530 = (20476767, 479631006) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 246 78 78 38 324 7 39 cML_o7 rIL_o7 1599 40 242 20476767 479631006 = (29486769, 1075254362) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 246 78 78 38 324 7 39 cML_o7 rIL_o7 1599 40 202 29486769 1075254362 = (35941669, 1757039462) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 246 78 78 38 324 7 39 cML_o7 rIL_o7 1599 40 162 35941669 1757039462 = (39838169, 2320733362) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 246 78 78 38 324 7 39 cML_o7 rIL_o7 1599 40 122 39838169 2320733362 = (41300519, 2586625984) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 246 78 78 38 324 7 39 cML_o7 rIL_o7 1599 40 82 41300519 2586625984 = (41411682, 2610571384) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 246 78 78 38 324 7 39 cML_o7 rIL_o7 1599 40 42 41411682 2610571384 = (41411682, 2610571384) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 246 78 78 38 324 7 39 cML_o7 rIL_o7 1599 40 2 41411682 2610571384 = (41411682, 2610571384) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 246 78 78 38 324 7 39 cML_o7 rIL_o7 1599 2 0 41411682 2610571384 = (41411682, 2610571384) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 246 78 78 38 324 7 = (41411682, 2610571384) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 78 + 324 = 40 + 362 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 362 = 40 + 322 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 322 = 40 + 282 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 282 = 40 + 242 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 242 = 40 + 202 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 202 = 40 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 162 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  exact hPK_o7_10
private theorem row_o7_ok : rowCheck win7.lo win7.hi 1 (win7.ones 7) = true := by
  change rowCheck 2601 2675 1 ⟨181, 246, 78, 78, 38, 7, 142591⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win7.o8: S=190, D=259, w=82, t=82, u=40, g=8, A=278868
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 902, 943, 983, 1022, 1060, 1097, 1133, 1168, 1202, 1235, 1267, 1298, 1328, 1357, 1385, 1412, 1438, 1463, 1487, 1510, 1532, 1553, 1573, 1592, 1610, 1627, 1643, 1658, 1672, 1685, 1697, 1708, 1718, 1727, 1735, 1742, 1748, 1753, 1757, 1760, 1762]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741]
private theorem hMF_o8 : cFastB 82 82 40 341 82 82 = 1763 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1763 = 41 := by decide +kernel
private theorem hML_o8 : buildCMid 82 82 40 341 (nmin (259 + 1) 82) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1763 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 259 82 82 40 = (386097, 57655389, 20519475) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 190 82 82 40 80 180 0 = 1000289 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 190 82 82 40 80 100 1000289 = 8513834 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 190 82 82 40 80 20 8513834 = 20984380 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 190 82 82 40 20 0 20984380 = 21255035 := by decide +kernel
private theorem hTR_o8 : triRankFastB 190 259 82 82 40 = 21255035 := by
  apply triRankFastB_of_chunk
  rw [show 259 + 1 = 80 + 180 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 180 = 80 + 100 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 100 = 80 + 20 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 259 82 82 40 341 8 41 cML_o8 rIL_o8 1763 40 383 0 0 = (1389101, 16670981) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 259 82 82 40 341 8 41 cML_o8 rIL_o8 1763 40 343 1389101 16670981 = (9702691, 149613601) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 259 82 82 40 341 8 41 cML_o8 rIL_o8 1763 40 303 9702691 149613601 = (23033483, 543109250) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 259 82 82 40 341 8 41 cML_o8 rIL_o8 1763 40 263 23033483 543109250 = (33908803, 1237920456) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 259 82 82 40 341 8 41 cML_o8 rIL_o8 1763 40 223 33908803 1237920456 = (41972463, 2071625336) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 259 82 82 40 341 8 41 cML_o8 rIL_o8 1763 40 183 41972463 2071625336 = (47215323, 2819835816) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 259 82 82 40 341 8 41 cML_o8 rIL_o8 1763 40 143 47215323 2819835816 = (49674273, 3264300108) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 259 82 82 40 341 8 41 cML_o8 rIL_o8 1763 40 103 49674273 3264300108 = (50097493, 3355585223) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 259 82 82 40 341 8 41 cML_o8 rIL_o8 1763 40 63 50097493 3355585223 = (50097493, 3355585223) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 259 82 82 40 341 8 41 cML_o8 rIL_o8 1763 40 23 50097493 3355585223 = (50097493, 3355585223) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 259 82 82 40 341 8 41 cML_o8 rIL_o8 1763 23 0 50097493 3355585223 = (50097493, 3355585223) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 259 82 82 40 341 8 = (50097493, 3355585223) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 82 + 341 = 40 + 383 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 383 = 40 + 343 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 343 = 40 + 303 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 303 = 40 + 263 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 263 = 40 + 223 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 223 = 40 + 183 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 183 = 40 + 143 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 143 = 40 + 103 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 103 = 40 + 63 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 63 = 40 + 23 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  exact hPK_o8_10
private theorem row_o8_ok : rowCheck win7.lo win7.hi 1 (win7.ones 8) = true := by
  change rowCheck 2601 2675 1 ⟨190, 259, 82, 82, 40, 8, 278868⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win7.o9: S=146, D=198, w=64, t=64, u=30, g=1, A=789
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 650, 679, 707, 734, 760, 785, 809, 832, 854, 875, 895, 914, 932, 949, 965, 980, 994, 1007, 1019, 1030, 1040, 1049, 1057, 1064, 1070, 1075, 1079, 1082, 1084]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053]
private theorem hMF_o9 : cFastB 64 64 30 262 64 64 = 1085 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1085 = 32 := by decide +kernel
private theorem hML_o9 : buildCMid 64 64 30 262 (nmin (198 + 1) 64) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1085 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 198 64 64 30 = (181195, 20738690, 7490375) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 146 64 64 30 80 119 0 = 870994 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 146 64 64 30 80 39 870994 = 6464920 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 146 64 64 30 39 0 6464920 = 7702125 := by decide +kernel
private theorem hTR_o9 : triRankFastB 146 198 64 64 30 = 7702125 := by
  apply triRankFastB_of_chunk
  rw [show 198 + 1 = 80 + 119 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 119 = 80 + 39 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 198 64 64 30 262 1 32 cML_o9 rIL_o9 1085 40 286 0 0 = (1067801, 5349468) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 198 64 64 30 262 1 32 cML_o9 rIL_o9 1085 40 246 1067801 5349468 = (6630936, 61189305) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 198 64 64 30 262 1 32 cML_o9 rIL_o9 1085 40 206 6630936 61189305 = (12531107, 240156679) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 198 64 64 30 262 1 32 cML_o9 rIL_o9 1085 40 166 12531107 240156679 = (16788616, 526511337) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 198 64 64 30 262 1 32 cML_o9 rIL_o9 1085 40 126 16788616 526511337 = (19310161, 794115142) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 198 64 64 30 262 1 32 cML_o9 rIL_o9 1085 40 86 19310161 794115142 = (20185961, 918887976) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 198 64 64 30 262 1 32 cML_o9 rIL_o9 1085 40 46 20185961 918887976 = (20226361, 925944317) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 198 64 64 30 262 1 32 cML_o9 rIL_o9 1085 40 6 20226361 925944317 = (20226361, 925944317) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 198 64 64 30 262 1 32 cML_o9 rIL_o9 1085 6 0 20226361 925944317 = (20226361, 925944317) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 198 64 64 30 262 1 = (20226361, 925944317) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 64 + 262 = 40 + 286 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 286 = 40 + 246 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 246 = 40 + 206 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 206 = 40 + 166 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 166 = 40 + 126 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 126 = 40 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 86 = 40 + 46 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 46 = 40 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  exact hPK_o9_8
private theorem row_o9_ok : rowCheck win7.lo win7.hi 1 (win7.ones 9) = true := by
  change rowCheck 2601 2675 1 ⟨146, 198, 64, 64, 30, 1, 789⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win7.h0: S=41, D=56, w=17, t=17, u=8, g=1, A=75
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
  change rowCheck 2601 2675 2 ⟨41, 56, 17, 17, 8, 1, 75⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win7.h1: S=121, D=164, w=53, t=53, u=25, g=15, A=159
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
private theorem row_h1_ok : rowCheck win7.lo win7.hi 2 (win7.h1) = true := by
  change rowCheck 2601 2675 2 ⟨121, 164, 53, 53, 25, 15, 159⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win7_ok : windowCheck win7 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
