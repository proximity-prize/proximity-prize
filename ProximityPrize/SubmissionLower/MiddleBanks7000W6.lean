import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win6.o0: S=108, D=147, w=47, t=47, u=21, g=0, A=28759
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
private theorem row_o0_ok : rowCheck win6.lo win6.hi 1 (win6.ones 0) = true := by
  change rowCheck 2401 2600 1 ⟨108, 147, 47, 47, 21, 0, 28759⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win6.o1: S=119, D=162, w=52, t=52, u=24, g=1, A=25171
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
private theorem row_o1_ok : rowCheck win6.lo win6.hi 1 (win6.ones 1) = true := by
  change rowCheck 2401 2600 1 ⟨119, 162, 52, 52, 24, 1, 25171⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win6.o2: S=130, D=177, w=56, t=56, u=27, g=2, A=69065
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 489, 515, 540, 564, 587, 609, 630, 650, 669, 687, 704, 720, 735, 749, 762, 774, 785, 795, 804, 812, 819, 825, 830, 834, 837, 839]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832]
private theorem hMF_o2 : cFastB 56 56 27 233 56 56 = 840 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 840 = 28 := by decide +kernel
private theorem hML_o2 : buildCMid 56 56 27 233 (nmin (177 + 1) 56) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 840 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 177 56 56 27 = (126000, 12856130, 4563160) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 130 56 56 27 80 98 0 = 731491 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 130 56 56 27 80 18 731491 = 4631510 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 130 56 56 27 18 0 4631510 = 4765175 := by decide +kernel
private theorem hTR_o2 : triRankFastB 130 177 56 56 27 = 4765175 := by
  apply triRankFastB_of_chunk
  rw [show 177 + 1 = 80 + 98 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 98 = 80 + 18 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 177 56 56 27 233 2 28 cML_o2 rIL_o2 840 40 249 0 0 = (936901, 5635411) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 177 56 56 27 233 2 28 cML_o2 rIL_o2 840 40 209 936901 5635411 = (5097454, 58653854) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 177 56 56 27 233 2 28 cML_o2 rIL_o2 840 40 169 5097454 58653854 = (8755251, 204504342) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 177 56 56 27 233 2 28 cML_o2 rIL_o2 840 40 129 8755251 204504342 = (11081411, 387277222) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 177 56 56 27 233 2 28 cML_o2 rIL_o2 840 40 89 11081411 387277222 = (12077359, 502696707) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 177 56 56 27 233 2 28 cML_o2 rIL_o2 840 40 49 12077359 502696707 = (12173833, 516945178) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 177 56 56 27 233 2 28 cML_o2 rIL_o2 840 40 9 12173833 516945178 = (12173833, 516945178) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 177 56 56 27 233 2 28 cML_o2 rIL_o2 840 9 0 12173833 516945178 = (12173833, 516945178) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 177 56 56 27 233 2 = (12173833, 516945178) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 56 + 233 = 40 + 249 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 249 = 40 + 209 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 209 = 40 + 169 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 169 = 40 + 129 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 129 = 40 + 89 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 89 = 40 + 49 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 49 = 40 + 9 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  exact hPK_o2_7
private theorem row_o2_ok : rowCheck win6.lo win6.hi 1 (win6.ones 2) = true := by
  change rowCheck 2401 2600 1 ⟨130, 177, 56, 56, 27, 2, 69065⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win6.o3: S=140, D=190, w=61, t=61, u=29, g=3, A=44455
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 584, 612, 639, 665, 690, 714, 737, 759, 780, 800, 819, 837, 854, 870, 885, 899, 912, 924, 935, 945, 954, 962, 969, 975, 980, 984, 987, 989]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974]
private theorem hMF_o3 : cFastB 61 61 29 251 61 61 = 990 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 990 = 31 := by decide +kernel
private theorem hML_o3 : buildCMid 61 61 29 251 (nmin (190 + 1) 61) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 990 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 190 61 61 29 = (158895, 17436210, 6264900) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 140 61 61 29 80 111 0 = 821700 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 140 61 61 29 80 31 821700 = 5838810 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 140 61 61 29 31 0 5838810 = 6479780 := by decide +kernel
private theorem hTR_o3 : triRankFastB 140 190 61 61 29 = 6479780 := by
  apply triRankFastB_of_chunk
  rw [show 190 + 1 = 80 + 111 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 111 = 80 + 31 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 190 61 61 29 251 3 31 cML_o3 rIL_o3 990 40 272 0 0 = (1008301, 7070180) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 190 61 61 29 251 3 31 cML_o3 rIL_o3 990 40 232 1008301 7070180 = (5982211, 70760307) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 190 61 61 29 251 3 31 cML_o3 rIL_o3 990 40 192 5982211 70760307 = (10821366, 251210956) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 190 61 61 29 251 3 31 cML_o3 rIL_o3 990 40 152 10821366 251210956 = (14108366, 499913456) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 190 61 61 29 251 3 31 cML_o3 rIL_o3 990 40 112 14108366 499913456 = (15812821, 694183039) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 190 61 61 29 251 3 31 cML_o3 rIL_o3 990 40 72 15812821 694183039 = (16173621, 747656291) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 190 61 61 29 251 3 31 cML_o3 rIL_o3 990 40 32 16173621 747656291 = (16173841, 747696913) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 190 61 61 29 251 3 31 cML_o3 rIL_o3 990 32 0 16173841 747696913 = (16173841, 747696913) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 190 61 61 29 251 3 = (16173841, 747696913) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 61 + 251 = 40 + 272 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 272 = 40 + 232 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 232 = 40 + 192 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 192 = 40 + 152 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 152 = 40 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 112 = 40 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 72 = 40 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  exact hPK_o3_7
private theorem row_o3_ok : rowCheck win6.lo win6.hi 1 (win6.ones 3) = true := by
  change rowCheck 2401 2600 1 ⟨140, 190, 61, 61, 29, 3, 44455⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win6.o4: S=150, D=204, w=65, t=65, u=31, g=4, A=56128
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 624, 655, 685, 714, 742, 769, 795, 820, 844, 867, 889, 910, 930, 949, 967, 984, 1000, 1015, 1029, 1042, 1054, 1065, 1075, 1084, 1092, 1099, 1105, 1110, 1114, 1117, 1119]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092]
private theorem hMF_o4 : cFastB 65 65 31 269 65 65 = 1120 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1120 = 33 := by decide +kernel
private theorem hML_o4 : buildCMid 65 65 31 269 (nmin (204 + 1) 65) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1120 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 204 65 65 31 = (193200, 22741040, 8122720) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 150 65 65 31 80 125 0 = 845818 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 150 65 65 31 80 45 845818 = 6601194 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 150 65 65 31 45 0 6601194 = 8424939 := by decide +kernel
private theorem hTR_o4 : triRankFastB 150 204 65 65 31 = 8424939 := by
  apply triRankFastB_of_chunk
  rw [show 204 + 1 = 80 + 125 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 125 = 80 + 45 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 204 65 65 31 269 4 33 cML_o4 rIL_o4 1120 40 294 0 0 = (1085651, 8695188) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 204 65 65 31 269 4 33 cML_o4 rIL_o4 1120 40 254 1085651 8695188 = (6823691, 84386682) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 204 65 65 31 269 4 33 cML_o4 rIL_o4 1120 40 214 6823691 84386682 = (12915044, 302026650) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 204 65 65 31 269 4 33 cML_o4 rIL_o4 1120 40 174 12915044 302026650 = (17271084, 623119090) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 204 65 65 31 269 4 33 cML_o4 rIL_o4 1120 40 134 17271084 623119090 = (19835124, 911894730) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 204 65 65 31 269 4 33 cML_o4 rIL_o4 1120 40 94 19835124 911894730 = (20701119, 1040928195) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 204 65 65 31 269 4 33 cML_o4 rIL_o4 1120 40 54 20701119 1040928195 = (20736168, 1047289705) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 204 65 65 31 269 4 33 cML_o4 rIL_o4 1120 40 14 20736168 1047289705 = (20736168, 1047289705) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 204 65 65 31 269 4 33 cML_o4 rIL_o4 1120 14 0 20736168 1047289705 = (20736168, 1047289705) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 204 65 65 31 269 4 = (20736168, 1047289705) := by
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
private theorem row_o4_ok : rowCheck win6.lo win6.hi 1 (win6.ones 4) = true := by
  change rowCheck 2401 2600 1 ⟨150, 204, 65, 65, 31, 4, 56128⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win6.o5: S=160, D=218, w=69, t=69, u=33, g=5, A=72601
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 663, 697, 730, 762, 793, 823, 852, 880, 907, 933, 958, 982, 1005, 1027, 1048, 1068, 1087, 1105, 1122, 1138, 1153, 1167, 1180, 1192, 1203, 1213, 1222, 1230, 1237, 1243, 1248, 1252, 1255, 1257]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251]
private theorem hMF_o5 : cFastB 69 69 33 287 69 69 = 1258 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1258 = 35 := by decide +kernel
private theorem hML_o5 : buildCMid 69 69 33 287 (nmin (218 + 1) 69) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1258 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 218 69 69 33 = (232101, 29170504, 10365104) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 160 69 69 33 80 139 0 = 867611 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 160 69 69 33 80 59 867611 = 7117797 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 160 69 69 33 59 0 7117797 = 10777658 := by decide +kernel
private theorem hTR_o5 : triRankFastB 160 218 69 69 33 = 10777658 := by
  apply triRankFastB_of_chunk
  rw [show 218 + 1 = 80 + 139 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 139 = 80 + 59 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 218 69 69 33 287 5 35 cML_o5 rIL_o5 1258 40 316 0 0 = (1163001, 10474896) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 218 69 69 33 287 5 35 cML_o5 rIL_o5 1258 40 276 1163001 10474896 = (7648287, 99174929) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 218 69 69 33 287 5 35 cML_o5 rIL_o5 1258 40 236 7648287 99174929 = (15179281, 356876843) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 218 69 69 33 287 5 35 cML_o5 rIL_o5 1258 40 196 15179281 356876843 = (20791449, 758862120) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 218 69 69 33 287 5 35 cML_o5 rIL_o5 1258 40 156 20791449 758862120 = (24390849, 1157946660) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 218 69 69 33 287 5 35 cML_o5 rIL_o5 1258 40 116 24390849 1157946660 = (26001809, 1397255440) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 218 69 69 33 287 5 35 cML_o5 rIL_o5 1258 40 76 26001809 1397255440 = (26213850, 1435820923) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 218 69 69 33 287 5 35 cML_o5 rIL_o5 1258 40 36 26213850 1435820923 = (26213850, 1435820923) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 218 69 69 33 287 5 35 cML_o5 rIL_o5 1258 36 0 26213850 1435820923 = (26213850, 1435820923) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 218 69 69 33 287 5 = (26213850, 1435820923) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 69 + 287 = 40 + 316 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 316 = 40 + 276 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 276 = 40 + 236 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 236 = 40 + 196 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 196 = 40 + 156 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 156 = 40 + 116 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 116 = 40 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 76 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  exact hPK_o5_8
private theorem row_o5_ok : rowCheck win6.lo win6.hi 1 (win6.ones 5) = true := by
  change rowCheck 2401 2600 1 ⟨160, 218, 69, 69, 33, 5, 72601⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win6.o6: S=169, D=230, w=73, t=73, u=35, g=6, A=277862
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 738, 774, 809, 843, 876, 908, 939, 969, 998, 1026, 1053, 1079, 1104, 1128, 1151, 1173, 1194, 1214, 1233, 1251, 1268, 1284, 1299, 1313, 1326, 1338, 1349, 1359, 1368, 1376, 1383, 1389, 1394, 1398, 1401, 1403]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381]
private theorem hMF_o6 : cFastB 73 73 35 303 73 73 = 1404 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1404 = 37 := by decide +kernel
private theorem hML_o6 : buildCMid 73 73 35 303 (nmin (230 + 1) 73) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1404 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 230 73 73 35 = (273078, 36222966, 12905592) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 169 73 73 35 80 151 0 = 922235 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 169 73 73 35 80 71 922235 = 7631848 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 169 73 73 35 71 0 7631848 = 13403615 := by decide +kernel
private theorem hTR_o6 : triRankFastB 169 230 73 73 35 = 13403615 := by
  apply triRankFastB_of_chunk
  rw [show 230 + 1 = 80 + 151 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 151 = 80 + 71 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 230 73 73 35 303 6 37 cML_o6 rIL_o6 1404 40 336 0 0 = (1228451, 12290626) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 230 73 73 35 303 6 37 cML_o6 rIL_o6 1404 40 296 1228451 12290626 = (8340859, 113905317) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 230 73 73 35 303 6 37 cML_o6 rIL_o6 1404 40 256 8340859 113905317 = (17397479, 410726214) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 230 73 73 35 303 6 37 cML_o6 rIL_o6 1404 40 216 17397479 410726214 = (24354229, 893770486) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 230 73 73 35 303 6 37 cML_o6 rIL_o6 1404 40 176 24354229 893770486 = (29065029, 1406560526) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 230 73 73 35 303 6 37 cML_o6 rIL_o6 1404 40 136 29065029 1406560526 = (31533195, 1770072473) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 230 73 73 35 303 6 37 cML_o6 rIL_o6 1404 40 96 31533195 1770072473 = (32112185, 1875818301) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 230 73 73 35 303 6 37 cML_o6 rIL_o6 1404 40 56 32112185 1875818301 = (32114911, 1876414304) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 230 73 73 35 303 6 37 cML_o6 rIL_o6 1404 40 16 32114911 1876414304 = (32114911, 1876414304) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 230 73 73 35 303 6 37 cML_o6 rIL_o6 1404 16 0 32114911 1876414304 = (32114911, 1876414304) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 230 73 73 35 303 6 = (32114911, 1876414304) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 73 + 303 = 40 + 336 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 336 = 40 + 296 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 296 = 40 + 256 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 256 = 40 + 216 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 216 = 40 + 176 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 176 = 40 + 136 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 136 = 40 + 96 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 96 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  exact hPK_o6_9
private theorem row_o6_ok : rowCheck win6.lo win6.hi 1 (win6.ones 6) = true := by
  change rowCheck 2401 2600 1 ⟨169, 230, 73, 73, 35, 6, 277862⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win6.o7: S=181, D=246, w=77, t=77, u=37, g=7, A=69203
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 779, 817, 855, 892, 928, 963, 997, 1030, 1062, 1093, 1123, 1152, 1180, 1207, 1233, 1258, 1282, 1305, 1327, 1348, 1368, 1387, 1405, 1422, 1438, 1453, 1467, 1480, 1492, 1503, 1513, 1522, 1530, 1537, 1543, 1548, 1552, 1555, 1557]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556]
private theorem hMF_o7 : cFastB 77 77 37 323 77 77 = 1558 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1558 = 39 := by decide +kernel
private theorem hML_o7 : buildCMid 77 77 37 323 (nmin (246 + 1) 77) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1558 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 246 77 77 37 = (324843, 46006182, 16205100) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 181 77 77 37 80 167 0 = 940829 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 181 77 77 37 80 87 940829 = 7968022 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 181 77 77 37 80 7 7968022 = 17129037 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 181 77 77 37 7 0 17129037 = 17143863 := by decide +kernel
private theorem hTR_o7 : triRankFastB 181 246 77 77 37 = 17143863 := by
  apply triRankFastB_of_chunk
  rw [show 246 + 1 = 80 + 167 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 167 = 80 + 87 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 87 = 80 + 7 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 246 77 77 37 323 7 39 cML_o7 rIL_o7 1558 40 360 0 0 = (1317701, 14498412) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 246 77 77 37 323 7 39 cML_o7 rIL_o7 1558 40 320 1317701 14498412 = (9137451, 132154387) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 246 77 77 37 323 7 39 cML_o7 rIL_o7 1558 40 280 9137451 132154387 = (20153631, 478292346) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 246 77 77 37 323 7 39 cML_o7 rIL_o7 1558 40 240 20153631 478292346 = (28893314, 1065900935) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 246 77 77 37 323 7 39 cML_o7 rIL_o7 1558 40 200 28893314 1065900935 = (35142314, 1733124955) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 246 77 77 37 323 7 39 cML_o7 rIL_o7 1558 40 160 35142314 1733124955 = (38898514, 2280808175) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 246 77 77 37 323 7 39 cML_o7 rIL_o7 1558 40 120 38898514 2280808175 = (40286164, 2534616377) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 246 77 77 37 323 7 39 cML_o7 rIL_o7 1558 40 80 40286164 2534616377 = (40383950, 2555779242) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 246 77 77 37 323 7 39 cML_o7 rIL_o7 1558 40 40 40383950 2555779242 = (40383950, 2555779242) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 246 77 77 37 323 7 39 cML_o7 rIL_o7 1558 40 0 40383950 2555779242 = (40383950, 2555779242) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 246 77 77 37 323 7 = (40383950, 2555779242) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 77 + 323 = 40 + 360 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 360 = 40 + 320 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 320 = 40 + 280 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 280 = 40 + 240 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 240 = 40 + 200 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 200 = 40 + 160 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 160 = 40 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 120 = 40 + 80 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 80 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  exact hPK_o7_9
private theorem row_o7_ok : rowCheck win6.lo win6.hi 1 (win6.ones 7) = true := by
  change rowCheck 2401 2600 1 ⟨181, 246, 77, 77, 37, 7, 69203⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win6.o8: S=191, D=260, w=83, t=83, u=35, g=8, A=135765
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 738, 774, 810, 846, 882, 918, 954, 990, 1026, 1062, 1098, 1134, 1169, 1203, 1236, 1268, 1299, 1329, 1358, 1386, 1413, 1439, 1464, 1488, 1511, 1533, 1554, 1574, 1593, 1611, 1628, 1644, 1659, 1673, 1686, 1698, 1709, 1719, 1728, 1736, 1743, 1749, 1754, 1758, 1761, 1763]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741]
private theorem hMF_o8 : cFastB 83 83 35 343 83 83 = 1764 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1764 = 42 := by decide +kernel
private theorem hML_o8 : buildCMid 83 83 35 343 (nmin (260 + 1) 83) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1764 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 260 83 83 35 = (387198, 58098516, 20596002) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 191 83 83 35 80 181 0 = 1018970 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 191 83 83 35 80 101 1018970 = 8550000 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 191 83 83 35 80 21 8550000 = 21131086 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 191 83 83 35 21 0 21131086 = 21442782 := by decide +kernel
private theorem hTR_o8 : triRankFastB 191 260 83 83 35 = 21442782 := by
  apply triRankFastB_of_chunk
  rw [show 260 + 1 = 80 + 181 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 181 = 80 + 101 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 101 = 80 + 21 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 260 83 83 35 343 8 42 cML_o8 rIL_o8 1764 40 386 0 0 = (1395051, 16742220) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 260 83 83 35 343 8 42 cML_o8 rIL_o8 1764 40 346 1395051 16742220 = (9732221, 150292999) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 260 83 83 35 343 8 42 cML_o8 rIL_o8 1764 40 306 9732221 150292999 = (23097872, 544328476) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 260 83 83 35 343 8 42 cML_o8 rIL_o8 1764 40 266 23097872 544328476 = (34049102, 1239272251) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 260 83 83 35 343 8 42 cML_o8 rIL_o8 1764 40 226 34049102 1239272251 = (42188942, 2077233411) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 260 83 83 35 343 8 42 cML_o8 rIL_o8 1764 40 186 42188942 2077233411 = (47506382, 2833968971) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 260 83 83 35 343 8 42 cML_o8 rIL_o8 1764 40 146 47506382 2833968971 = (50033853, 3290184092) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 260 83 83 35 343 8 42 cML_o8 rIL_o8 1764 40 106 50033853 3290184092 = (50488543, 3388310894) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 260 83 83 35 343 8 42 cML_o8 rIL_o8 1764 40 66 50488543 3388310894 = (50488566, 3388316817) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 260 83 83 35 343 8 42 cML_o8 rIL_o8 1764 40 26 50488566 3388316817 = (50488566, 3388316817) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 260 83 83 35 343 8 42 cML_o8 rIL_o8 1764 26 0 50488566 3388316817 = (50488566, 3388316817) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 260 83 83 35 343 8 = (50488566, 3388316817) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 83 + 343 = 40 + 386 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 386 = 40 + 346 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 346 = 40 + 306 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 306 = 40 + 266 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 266 = 40 + 226 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 226 = 40 + 186 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 186 = 40 + 146 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 146 = 40 + 106 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 106 = 40 + 66 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 66 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  exact hPK_o8_10
private theorem row_o8_ok : rowCheck win6.lo win6.hi 1 (win6.ones 8) = true := by
  change rowCheck 2401 2600 1 ⟨191, 260, 83, 83, 35, 8, 135765⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win6.o9: S=145, D=197, w=63, t=63, u=29, g=1, A=791
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 644, 672, 699, 725, 750, 774, 797, 819, 840, 860, 879, 897, 914, 930, 945, 959, 972, 984, 995, 1005, 1014, 1022, 1029, 1035, 1040, 1044, 1047, 1049]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021]
private theorem hMF_o9 : cFastB 63 63 29 260 63 63 = 1050 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1050 = 32 := by decide +kernel
private theorem hML_o9 : buildCMid 63 63 29 260 (nmin (197 + 1) 63) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1050 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 197 63 63 29 = (174825, 19880875, 7107770) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 145 63 63 29 80 118 0 = 830691 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 145 63 63 29 80 38 830691 = 6232575 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 145 63 63 29 38 0 6232575 = 7376750 := by decide +kernel
private theorem hTR_o9 : triRankFastB 145 197 63 63 29 = 7376750 := by
  apply triRankFastB_of_chunk
  rw [show 197 + 1 = 80 + 118 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 118 = 80 + 38 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 197 63 63 29 260 1 32 cML_o9 rIL_o9 1050 40 283 0 0 = (1061851, 5319879) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 197 63 63 29 260 1 32 cML_o9 rIL_o9 1050 40 243 1061851 5319879 = (6503941, 60770482) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 197 63 63 29 260 1 32 cML_o9 rIL_o9 1050 40 203 6503941 60770482 = (12153996, 237107712) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 197 63 63 29 260 1 32 cML_o9 rIL_o9 1050 40 163 12153996 237107712 = (16202351, 514229319) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 197 63 63 29 260 1 32 cML_o9 rIL_o9 1050 40 123 16202351 514229319 = (18570726, 768301249) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 197 63 63 29 260 1 32 cML_o9 rIL_o9 1050 40 83 18570726 768301249 = (19357576, 881148830) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 197 63 63 29 260 1 32 cML_o9 rIL_o9 1050 40 43 19357576 881148830 = (19386409, 886213761) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 197 63 63 29 260 1 32 cML_o9 rIL_o9 1050 40 3 19386409 886213761 = (19386409, 886213761) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 197 63 63 29 260 1 32 cML_o9 rIL_o9 1050 3 0 19386409 886213761 = (19386409, 886213761) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 197 63 63 29 260 1 = (19386409, 886213761) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 63 + 260 = 40 + 283 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 283 = 40 + 243 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 243 = 40 + 203 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 203 = 40 + 163 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 163 = 40 + 123 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 123 = 40 + 83 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 83 = 40 + 43 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 43 = 40 + 3 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  exact hPK_o9_8
private theorem row_o9_ok : rowCheck win6.lo win6.hi 1 (win6.ones 9) = true := by
  change rowCheck 2401 2600 1 ⟨145, 197, 63, 63, 29, 1, 791⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win6.h0: S=44, D=60, w=18, t=18, u=9, g=1, A=76
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 64, 72, 79, 85, 90, 94, 97, 99]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97]
private theorem hMF_h0 : cFastB 18 18 9 78 18 18 = 100 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 100 = 10 := by decide +kernel
private theorem hML_h0 : buildCMid 18 18 9 78 (nmin (60 + 1) 18) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 100 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 60 18 18 9 = (5200, 178575, 59970) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 44 18 18 9 61 0 0 = 67949 := by decide +kernel
private theorem hTR_h0 : triRankFastB 44 60 18 18 9 = 67949 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 60 18 18 9 78 1 10 cML_h0 rIL_h0 100 40 56 0 0 = (120165, 1075350) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 60 18 18 9 78 1 10 cML_h0 rIL_h0 100 40 16 120165 1075350 = (165809, 2553750) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 60 18 18 9 78 1 10 cML_h0 rIL_h0 100 16 0 165809 2553750 = (165809, 2553750) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 60 18 18 9 78 1 = (165809, 2553750) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 18 + 78 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  exact hPK_h0_2
private theorem row_h0_ok : rowCheck win6.lo win6.hi 2 (win6.h0) = true := by
  change rowCheck 2401 2600 2 ⟨44, 60, 18, 18, 9, 1, 76⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win6.h1: S=120, D=163, w=53, t=53, u=25, g=15, A=159
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 454, 478, 501, 523, 544, 564, 583, 601, 618, 634, 649, 663, 676, 688, 699, 709, 718, 726, 733, 739, 744, 748, 751, 753]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510, 540, 570, 601, 632, 664, 696, 729]
private theorem hMF_h1 : cFastB 53 53 25 216 53 53 = 754 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 754 = 27 := by decide +kernel
private theorem hML_h1 : buildCMid 53 53 25 216 (nmin (163 + 1) 53) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 15 754 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 163 53 53 25 = (103675, 9775610, 3545945) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 120 53 53 25 80 84 0 = 737522 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 120 53 53 25 80 4 737522 = 3613273 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 120 53 53 25 4 0 3613273 = 3615628 := by decide +kernel
private theorem hTR_h1 : triRankFastB 120 163 53 53 25 = 3615628 := by
  apply triRankFastB_of_chunk
  rw [show 163 + 1 = 80 + 84 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  rw [show 84 = 80 + 4 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_1]
  exact hTR_h1_2
private theorem hPK_h1_0 : pluckerChunk 163 53 53 25 216 15 27 cML_h1 rIL_h1 754 40 229 0 0 = (776251, 14767121) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 163 53 53 25 216 15 27 cML_h1 rIL_h1 754 40 189 776251 14767121 = (3789253, 104608629) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 163 53 53 25 216 15 27 cML_h1 rIL_h1 754 40 149 3789253 104608629 = (5913333, 243826169) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 163 53 53 25 216 15 27 cML_h1 rIL_h1 754 40 109 5913333 243826169 = (6832309, 338986869) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 163 53 53 25 216 15 27 cML_h1 rIL_h1 754 40 69 6832309 338986869 = (6900210, 348235999) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 163 53 53 25 216 15 27 cML_h1 rIL_h1 754 40 29 6900210 348235999 = (6900210, 348235999) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 163 53 53 25 216 15 27 cML_h1 rIL_h1 754 29 0 6900210 348235999 = (6900210, 348235999) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 163 53 53 25 216 15 = (6900210, 348235999) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 53 + 216 = 40 + 229 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 229 = 40 + 189 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 189 = 40 + 149 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 149 = 40 + 109 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 109 = 40 + 69 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 69 = 40 + 29 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  exact hPK_h1_6
private theorem row_h1_ok : rowCheck win6.lo win6.hi 2 (win6.h1) = true := by
  change rowCheck 2401 2600 2 ⟨120, 163, 53, 53, 25, 15, 159⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win6_ok : windowCheck win6 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
