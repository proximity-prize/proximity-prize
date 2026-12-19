import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win4.o0: S=108, D=147, w=47, t=47, u=21, g=0, A=23906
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
private theorem row_o0_ok : rowCheck win4.lo win4.hi 1 (win4.ones 0) = true := by
  change rowCheck 2001 2200 1 ⟨108, 147, 47, 47, 21, 0, 23906⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win4.o1: S=118, D=160, w=51, t=51, u=23, g=1, A=36950
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 443, 465, 486, 506, 525, 543, 560, 576, 591, 605, 618, 630, 641, 651, 660, 668, 675, 681, 686, 690, 693, 695]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673]
private theorem hMF_o1 : cFastB 51 51 23 211 51 51 = 696 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 696 = 26 := by decide +kernel
private theorem hML_o1 : buildCMid 51 51 23 211 (nmin (160 + 1) 51) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 696 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 160 51 51 23 = (94308, 8706032, 3095676) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 118 51 51 23 80 81 0 = 691589 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 118 51 51 23 80 1 691589 = 3253763 := by decide +kernel
private theorem hTR_o1_2 : triRankChunk 118 51 51 23 1 0 3253763 = 3253881 := by decide +kernel
private theorem hTR_o1 : triRankFastB 118 160 51 51 23 = 3253881 := by
  apply triRankFastB_of_chunk
  rw [show 160 + 1 = 80 + 81 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  rw [show 81 = 80 + 1 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_1]
  exact hTR_o1_2
private theorem hPK_o1_0 : pluckerChunk 160 51 51 23 211 1 26 cML_o1 rIL_o1 696 40 222 0 0 = (841701, 4225086) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 160 51 51 23 211 1 26 cML_o1 rIL_o1 696 40 182 841701 4225086 = (4074899, 46092708) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 160 51 51 23 211 1 26 cML_o1 rIL_o1 696 40 142 4074899 46092708 = (6615982, 154449654) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 160 51 51 23 211 1 26 cML_o1 rIL_o1 696 40 102 6615982 154449654 = (8046982, 270618854) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 160 51 51 23 211 1 26 cML_o1 rIL_o1 696 40 62 8046982 270618854 = (8439722, 316241001) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 160 51 51 23 211 1 26 cML_o1 rIL_o1 696 40 22 8439722 316241001 = (8442654, 316676750) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 160 51 51 23 211 1 26 cML_o1 rIL_o1 696 22 0 8442654 316676750 = (8442654, 316676750) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 160 51 51 23 211 1 = (8442654, 316676750) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 51 + 211 = 40 + 222 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 222 = 40 + 182 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 182 = 40 + 142 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 142 = 40 + 102 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 102 = 40 + 62 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 62 = 40 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win4.lo win4.hi 1 (win4.ones 1) = true := by
  change rowCheck 2001 2200 1 ⟨118, 160, 51, 51, 23, 1, 36950⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win4.o2: S=126, D=171, w=55, t=55, u=26, g=2, A=69532
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 485, 510, 534, 557, 579, 600, 620, 639, 657, 674, 690, 705, 719, 732, 744, 755, 765, 774, 782, 789, 795, 800, 804, 807, 809]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803]
private theorem hMF_o2 : cFastB 55 55 26 226 55 55 = 810 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 810 = 28 := by decide +kernel
private theorem hML_o2 : buildCMid 55 55 26 226 (nmin (171 + 1) 55) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 810 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 171 55 55 26 = (117045, 11561805, 4157118) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 126 55 55 26 80 92 0 = 751904 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 126 55 55 26 80 12 751904 = 4254822 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 126 55 55 26 12 0 4254822 = 4297683 := by decide +kernel
private theorem hTR_o2 : triRankFastB 126 171 55 55 26 = 4297683 := by
  apply triRankFastB_of_chunk
  rw [show 171 + 1 = 80 + 92 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 92 = 80 + 12 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 171 55 55 26 226 2 28 cML_o2 rIL_o2 810 40 241 0 0 = (901201, 5422177) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 171 55 55 26 226 2 28 cML_o2 rIL_o2 810 40 201 901201 5422177 = (4787115, 56044202) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 171 55 55 26 226 2 28 cML_o2 rIL_o2 810 40 161 4787115 56044202 = (8100348, 191474780) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 171 55 55 26 226 2 28 cML_o2 rIL_o2 810 40 121 8100348 191474780 = (10126788, 352658680) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 171 55 55 26 226 2 28 cML_o2 rIL_o2 810 40 81 10126788 352658680 = (10887543, 441047202) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 171 55 55 26 226 2 28 cML_o2 rIL_o2 810 40 41 10887543 441047202 = (10928980, 447162934) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 171 55 55 26 226 2 28 cML_o2 rIL_o2 810 40 1 10928980 447162934 = (10928980, 447162934) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 171 55 55 26 226 2 28 cML_o2 rIL_o2 810 1 0 10928980 447162934 = (10928980, 447162934) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 171 55 55 26 226 2 = (10928980, 447162934) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 55 + 226 = 40 + 241 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 241 = 40 + 201 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 201 = 40 + 161 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 161 = 40 + 121 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 121 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  exact hPK_o2_7
private theorem row_o2_ok : rowCheck win4.lo win4.hi 1 (win4.ones 2) = true := by
  change rowCheck 2001 2200 1 ⟨126, 171, 55, 55, 26, 2, 69532⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win4.o3: S=136, D=185, w=58, t=58, u=28, g=3, A=286641
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 521, 548, 574, 599, 623, 646, 668, 689, 709, 728, 746, 763, 779, 794, 808, 821, 833, 844, 854, 863, 871, 878, 884, 889, 893, 896, 898]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882]
private theorem hMF_o3 : cFastB 58 58 28 243 58 58 = 899 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 899 = 29 := by decide +kernel
private theorem hML_o3 : buildCMid 58 58 28 243 (nmin (185 + 1) 58) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 899 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 185 58 58 28 = (141143, 15034876, 5296879) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 136 58 58 28 80 106 0 = 744126 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 136 58 58 28 80 26 744126 = 5214267 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 136 58 58 28 26 0 5214267 = 5598378 := by decide +kernel
private theorem hTR_o3 : triRankFastB 136 185 58 58 28 = 5598378 := by
  apply triRankFastB_of_chunk
  rw [show 185 + 1 = 80 + 106 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 106 = 80 + 26 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 185 58 58 28 243 3 29 cML_o3 rIL_o3 899 40 261 0 0 = (978551, 6862735) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 185 58 58 28 243 3 29 cML_o3 rIL_o3 899 40 221 978551 6862735 = (5530075, 68201205) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 185 58 58 28 243 3 29 cML_o3 rIL_o3 899 40 181 5530075 68201205 = (9688811, 235375401) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 185 58 58 28 243 3 29 cML_o3 rIL_o3 899 40 141 9688811 235375401 = (12424551, 451363161) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 185 58 58 28 243 3 29 cML_o3 rIL_o3 899 40 101 12424551 451363161 = (13726632, 603509152) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 185 58 58 28 243 3 29 cML_o3 rIL_o3 899 40 61 13726632 603509152 = (13920381, 632509820) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 185 58 58 28 243 3 29 cML_o3 rIL_o3 899 40 21 13920381 632509820 = (13920381, 632509820) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 185 58 58 28 243 3 29 cML_o3 rIL_o3 899 21 0 13920381 632509820 = (13920381, 632509820) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 185 58 58 28 243 3 = (13920381, 632509820) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 58 + 243 = 40 + 261 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 261 = 40 + 221 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 221 = 40 + 181 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 181 = 40 + 141 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 141 = 40 + 101 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 101 = 40 + 61 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 61 = 40 + 21 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  exact hPK_o3_7
private theorem row_o3_ok : rowCheck win4.lo win4.hi 1 (win4.ones 3) = true := by
  change rowCheck 2001 2200 1 ⟨136, 185, 58, 58, 28, 3, 286641⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win4.o4: S=145, D=198, w=62, t=62, u=30, g=4, A=23918
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 588, 617, 645, 672, 698, 723, 747, 770, 792, 813, 833, 852, 870, 887, 903, 918, 932, 945, 957, 968, 978, 987, 995, 1002, 1008, 1013, 1017, 1020, 1022]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994]
private theorem hMF_o4 : cFastB 62 62 30 260 62 62 = 1023 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1023 = 31 := by decide +kernel
private theorem hML_o4 : buildCMid 62 62 30 260 (nmin (198 + 1) 62) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1023 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 198 62 62 30 = (171864, 19591132, 6897872) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 145 62 62 30 80 119 0 = 767575 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 145 62 62 30 80 39 767575 = 6006108 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 145 62 62 30 39 0 6006108 = 7228886 := by decide +kernel
private theorem hTR_o4 : triRankFastB 145 198 62 62 30 = 7228886 := by
  apply triRankFastB_of_chunk
  rw [show 198 + 1 = 80 + 119 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 119 = 80 + 39 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 198 62 62 30 260 4 31 cML_o4 rIL_o4 1023 40 282 0 0 = (1049951, 8410554) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 198 62 62 30 260 4 31 cML_o4 rIL_o4 1023 40 242 1049951 8410554 = (6341659, 81121525) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 198 62 62 30 260 4 31 cML_o4 rIL_o4 1023 40 202 6341659 81121525 = (11602990, 283559192) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 198 62 62 30 260 4 31 cML_o4 rIL_o4 1023 40 162 11602990 283559192 = (15258050, 565037772) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 198 62 62 30 260 4 31 cML_o4 rIL_o4 1023 40 122 15258050 565037772 = (17276391, 798478010) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 198 62 62 30 260 4 31 cML_o4 rIL_o4 1023 40 82 17276391 798478010 = (17814201, 879669060) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 198 62 62 30 260 4 31 cML_o4 rIL_o4 1023 40 42 17814201 879669060 = (17819216, 880595163) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 198 62 62 30 260 4 31 cML_o4 rIL_o4 1023 40 2 17819216 880595163 = (17819216, 880595163) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 198 62 62 30 260 4 31 cML_o4 rIL_o4 1023 2 0 17819216 880595163 = (17819216, 880595163) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 198 62 62 30 260 4 = (17819216, 880595163) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 62 + 260 = 40 + 282 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 282 = 40 + 242 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 242 = 40 + 202 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 202 = 40 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 162 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  exact hPK_o4_8
private theorem row_o4_ok : rowCheck win4.lo win4.hi 1 (win4.ones 4) = true := by
  change rowCheck 2001 2200 1 ⟨145, 198, 62, 62, 30, 4, 23918⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win4.o5: S=157, D=214, w=66, t=66, u=32, g=5, A=10332
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 659, 690, 720, 749, 777, 804, 830, 855, 879, 902, 924, 945, 965, 984, 1002, 1019, 1035, 1050, 1064, 1077, 1089, 1100, 1110, 1119, 1127, 1134, 1140, 1145, 1149, 1152, 1154]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145]
private theorem hMF_o5 : cFastB 66 66 32 280 66 66 = 1155 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1155 = 33 := by decide +kernel
private theorem hML_o5 : buildCMid 66 66 32 280 (nmin (214 + 1) 66) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1155 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 214 66 66 32 = (210210, 25849670, 8988672) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 157 66 66 32 80 135 0 = 788741 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 157 66 66 32 80 55 788741 = 6594363 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 157 66 66 32 55 0 6594363 = 9618120 := by decide +kernel
private theorem hTR_o5 : triRankFastB 157 214 66 66 32 = 9618120 := by
  apply triRankFastB_of_chunk
  rw [show 214 + 1 = 80 + 135 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 135 = 80 + 55 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 214 66 66 32 280 5 33 cML_o5 rIL_o5 1155 40 306 0 0 = (1139201, 10261340) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 214 66 66 32 280 5 33 cML_o5 rIL_o5 1155 40 266 1139201 10261340 = (7273439, 96785264) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 214 66 66 32 280 5 33 cML_o5 rIL_o5 1155 40 226 7273439 96785264 = (13946887, 342429376) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 214 66 66 32 280 5 33 cML_o5 rIL_o5 1155 40 186 13946887 342429376 = (18827387, 708297076) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 214 66 66 32 280 5 33 cML_o5 rIL_o5 1155 40 146 18827387 708297076 = (21859887, 1054348776) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 214 66 66 32 280 5 33 cML_o5 rIL_o5 1155 40 106 21859887 1054348776 = (23084557, 1239671012) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 214 66 66 32 280 5 33 cML_o5 rIL_o5 1155 40 66 23084557 1239671012 = (23190257, 1259111356) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 214 66 66 32 280 5 33 cML_o5 rIL_o5 1155 40 26 23190257 1259111356 = (23190257, 1259111356) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 214 66 66 32 280 5 33 cML_o5 rIL_o5 1155 26 0 23190257 1259111356 = (23190257, 1259111356) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 214 66 66 32 280 5 = (23190257, 1259111356) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 66 + 280 = 40 + 306 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 306 = 40 + 266 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 266 = 40 + 226 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 226 = 40 + 186 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 186 = 40 + 146 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 146 = 40 + 106 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 106 = 40 + 66 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 66 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  exact hPK_o5_8
private theorem row_o5_ok : rowCheck win4.lo win4.hi 1 (win4.ones 5) = true := by
  change rowCheck 2001 2200 1 ⟨157, 214, 66, 66, 32, 5, 10332⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win4.o6: S=169, D=230, w=72, t=72, u=35, g=6, A=3047
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 738, 773, 807, 840, 872, 903, 933, 962, 990, 1017, 1043, 1068, 1092, 1115, 1137, 1158, 1178, 1197, 1215, 1232, 1248, 1263, 1277, 1290, 1302, 1313, 1323, 1332, 1340, 1347, 1353, 1358, 1362, 1365, 1367]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343]
private theorem hMF_o6 : cFastB 72 72 35 302 72 72 = 1368 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1368 = 36 := by decide +kernel
private theorem hML_o6 : buildCMid 72 72 35 302 (nmin (230 + 1) 72) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1368 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 230 72 72 35 = (266760, 35323014, 12444378) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 169 72 72 35 80 151 0 = 883445 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 169 72 72 35 80 71 883445 = 7415409 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 169 72 72 35 71 0 7415409 = 13125653 := by decide +kernel
private theorem hTR_o6 : triRankFastB 169 230 72 72 35 = 13125653 := by
  apply triRankFastB_of_chunk
  rw [show 230 + 1 = 80 + 151 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 151 = 80 + 71 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 230 72 72 35 302 6 36 cML_o6 rIL_o6 1368 40 334 0 0 = (1228451, 12290626) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 230 72 72 35 302 6 36 cML_o6 rIL_o6 1368 40 294 1228451 12290626 = (8296633, 113870073) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 230 72 72 35 302 6 36 cML_o6 rIL_o6 1368 40 254 8296633 113870073 = (17104126, 409325240) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 230 72 72 35 302 6 36 cML_o6 rIL_o6 1368 40 214 17104126 409325240 = (23849240, 885126364) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 230 72 72 35 302 6 36 cML_o6 rIL_o6 1368 40 174 23849240 885126364 = (28405760, 1386162564) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 230 72 72 35 302 6 36 cML_o6 rIL_o6 1368 40 134 28405760 1386162564 = (30777246, 1737995512) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 230 72 72 35 302 6 36 cML_o6 rIL_o6 1368 40 94 30777246 1737995512 = (31317156, 1837104529) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 230 72 72 35 302 6 36 cML_o6 rIL_o6 1368 40 54 31317156 1837104529 = (31318965, 1837502275) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 230 72 72 35 302 6 36 cML_o6 rIL_o6 1368 40 14 31318965 1837502275 = (31318965, 1837502275) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 230 72 72 35 302 6 36 cML_o6 rIL_o6 1368 14 0 31318965 1837502275 = (31318965, 1837502275) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 230 72 72 35 302 6 = (31318965, 1837502275) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 72 + 302 = 40 + 334 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 334 = 40 + 294 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 294 = 40 + 254 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 254 = 40 + 214 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 214 = 40 + 174 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 174 = 40 + 134 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 134 = 40 + 94 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 94 = 40 + 54 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 54 = 40 + 14 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  exact hPK_o6_9
private theorem row_o6_ok : rowCheck win4.lo win4.hi 1 (win4.ones 6) = true := by
  change rowCheck 2001 2200 1 ⟨169, 230, 72, 72, 35, 6, 3047⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win4.o7: S=181, D=246, w=77, t=77, u=37, g=7, A=2397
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
private theorem row_o7_ok : rowCheck win4.lo win4.hi 1 (win4.ones 7) = true := by
  change rowCheck 2001 2200 1 ⟨181, 246, 77, 77, 37, 7, 2397⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win4.o8: S=174, D=236, w=76, t=76, u=35, g=8, A=71563
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 738, 774, 810, 846, 882, 917, 951, 984, 1016, 1047, 1077, 1106, 1134, 1161, 1187, 1212, 1236, 1259, 1281, 1302, 1322, 1341, 1359, 1376, 1392, 1407, 1421, 1434, 1446, 1457, 1467, 1476, 1484, 1491, 1497, 1502, 1506, 1509, 1511]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492]
private theorem hMF_o8 : cFastB 76 76 35 312 76 76 = 1512 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1512 = 38 := by decide +kernel
private theorem hML_o8 : buildCMid 76 76 35 312 (nmin (236 + 1) 76) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1512 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 236 76 76 35 = (300888, 41029002, 14767746) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 174 76 76 35 80 157 0 = 1005705 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 174 76 76 35 80 77 1005705 = 8142852 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 174 76 76 35 77 0 8142852 = 15234762 := by decide +kernel
private theorem hTR_o8 : triRankFastB 174 236 76 76 35 = 15234762 := by
  apply triRankFastB_of_chunk
  rw [show 236 + 1 = 80 + 157 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 157 = 80 + 77 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  exact hTR_o8_2
private theorem hPK_o8_0 : pluckerChunk 236 76 76 35 312 8 38 cML_o8 rIL_o8 1512 40 348 0 0 = (1252251, 15032484) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 236 76 76 35 312 8 38 cML_o8 rIL_o8 1512 40 308 1252251 15032484 = (8613305, 133698109) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 236 76 76 35 312 8 38 cML_o8 rIL_o8 1512 40 268 8613305 133698109 = (18580509, 470756854) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 236 76 76 35 312 8 38 cML_o8 rIL_o8 1512 40 228 18580509 470756854 = (26290763, 1013851997) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 236 76 76 35 312 8 38 cML_o8 rIL_o8 1512 40 188 26290763 1013851997 = (31582443, 1595558557) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 236 76 76 35 312 8 38 cML_o8 rIL_o8 1512 40 148 31582443 1595558557 = (34456214, 2022630266) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 236 76 76 35 312 8 38 cML_o8 rIL_o8 1512 40 108 34456214 2022630266 = (35216184, 2162991859) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 236 76 76 35 312 8 38 cML_o8 rIL_o8 1512 40 68 35216184 2162991859 = (35226009, 2165151851) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 236 76 76 35 312 8 38 cML_o8 rIL_o8 1512 40 28 35226009 2165151851 = (35226009, 2165151851) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 236 76 76 35 312 8 38 cML_o8 rIL_o8 1512 28 0 35226009 2165151851 = (35226009, 2165151851) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 236 76 76 35 312 8 = (35226009, 2165151851) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 76 + 312 = 40 + 348 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 348 = 40 + 308 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 308 = 40 + 268 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 268 = 40 + 228 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 228 = 40 + 188 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 188 = 40 + 148 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 148 = 40 + 108 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 108 = 40 + 68 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 68 = 40 + 28 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  exact hPK_o8_9
private theorem row_o8_ok : rowCheck win4.lo win4.hi 1 (win4.ones 8) = true := by
  change rowCheck 2001 2200 1 ⟨174, 236, 76, 76, 35, 8, 71563⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win4.o9: S=136, D=185, w=60, t=60, u=28, g=1, A=785
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 579, 606, 632, 657, 681, 704, 726, 747, 767, 786, 804, 821, 837, 852, 866, 879, 891, 902, 912, 921, 929, 936, 942, 947, 951, 954, 956]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927]
private theorem hMF_o9 : cFastB 60 60 28 245 60 60 = 957 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 957 = 30 := by decide +kernel
private theorem hML_o9 : buildCMid 60 60 28 245 (nmin (185 + 1) 60) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 957 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 185 60 60 28 = (149292, 15972011, 5781730) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 136 60 60 28 80 106 0 = 813721 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 136 60 60 28 80 26 813721 = 5502216 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 136 60 60 28 26 0 5502216 = 5886327 := by decide +kernel
private theorem hTR_o9 : triRankFastB 136 185 60 60 28 = 5886327 := by
  apply triRankFastB_of_chunk
  rw [show 185 + 1 = 80 + 106 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 106 = 80 + 26 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 185 60 60 28 245 1 30 cML_o9 rIL_o9 957 40 265 0 0 = (990451, 4964811) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 185 60 60 28 245 1 30 cML_o9 rIL_o9 957 40 225 990451 4964811 = (5787341, 56138475) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 185 60 60 28 245 1 30 cML_o9 rIL_o9 957 40 185 5787341 56138475 = (10430235, 212755525) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 185 60 60 28 245 1 30 cML_o9 rIL_o9 957 40 145 10430235 212755525 = (13586015, 438867945) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 185 60 60 28 245 1 30 cML_o9 rIL_o9 957 40 105 13586015 438867945 = (15212871, 617630658) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 185 60 60 28 245 1 30 cML_o9 rIL_o9 957 40 65 15212871 617630658 = (15551341, 666336897) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 185 60 60 28 245 1 30 cML_o9 rIL_o9 957 40 25 15551341 666336897 = (15551461, 666358562) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 185 60 60 28 245 1 30 cML_o9 rIL_o9 957 25 0 15551461 666358562 = (15551461, 666358562) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 185 60 60 28 245 1 = (15551461, 666358562) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 60 + 245 = 40 + 265 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 265 = 40 + 225 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 225 = 40 + 185 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 185 = 40 + 145 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 145 = 40 + 105 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 105 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  exact hPK_o9_7
private theorem row_o9_ok : rowCheck win4.lo win4.hi 1 (win4.ones 9) = true := by
  change rowCheck 2001 2200 1 ⟨136, 185, 60, 60, 28, 1, 785⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win4.h0: S=47, D=64, w=20, t=20, u=10, g=1, A=85
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 76, 85, 93, 100, 106, 111, 115, 118, 120]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118]
private theorem hMF_h0 : cFastB 20 20 10 84 20 20 = 121 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 121 = 11 := by decide +kernel
private theorem hML_h0 : buildCMid 20 20 10 84 (nmin (64 + 1) 20) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 121 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 64 20 20 10 = (6655, 245025, 85305) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 47 20 20 10 65 0 0 = 92319 := by decide +kernel
private theorem hTR_h0 : triRankFastB 47 64 20 20 10 = 92319 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 64 20 20 10 84 1 11 cML_h0 rIL_h0 121 40 64 0 0 = (152069, 1250529) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 64 20 20 10 84 1 11 cML_h0 rIL_h0 121 40 24 152069 1250529 = (228369, 3681914) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 64 20 20 10 84 1 11 cML_h0 rIL_h0 121 24 0 228369 3681914 = (228389, 3683153) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 64 20 20 10 84 1 = (228389, 3683153) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 20 + 84 = 40 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 64 = 40 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  exact hPK_h0_2
private theorem row_h0_ok : rowCheck win4.lo win4.hi 2 (win4.h0) = true := by
  change rowCheck 2001 2200 2 ⟨47, 64, 20, 20, 10, 1, 85⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win4.h1: S=119, D=162, w=51, t=51, u=24, g=15, A=159
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 424, 447, 469, 490, 510, 529, 547, 564, 580, 595, 609, 622, 634, 645, 655, 664, 672, 679, 685, 690, 694, 697, 699]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510, 540, 570, 601, 632, 664, 696]
private theorem hMF_h1 : cFastB 51 51 24 213 51 51 = 700 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 700 = 26 := by decide +kernel
private theorem hML_h1 : buildCMid 51 51 24 213 (nmin (162 + 1) 51) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 15 700 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 162 51 51 24 = (96250, 8982400, 3169800) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 119 51 51 24 80 83 0 = 669540 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 119 51 51 24 80 3 669540 = 3336720 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 119 51 51 24 3 0 3336720 = 3337895 := by decide +kernel
private theorem hTR_h1 : triRankFastB 119 162 51 51 24 = 3337895 := by
  apply triRankFastB_of_chunk
  rw [show 162 + 1 = 80 + 83 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  rw [show 83 = 80 + 3 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_1]
  exact hTR_h1_2
private theorem hPK_h1_0 : pluckerChunk 162 51 51 24 213 15 26 cML_h1 rIL_h1 700 40 224 0 0 = (770301, 14654232) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 162 51 51 24 213 15 26 cML_h1 rIL_h1 700 40 184 770301 14654232 = (3585854, 101558258) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 162 51 51 24 213 15 26 cML_h1 rIL_h1 700 40 144 3585854 101558258 = (5502734, 230857658) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 162 51 51 24 213 15 26 cML_h1 rIL_h1 700 40 104 5502734 230857658 = (6301399, 314921857) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 162 51 51 24 213 15 26 cML_h1 rIL_h1 700 40 64 6301399 314921857 = (6348302, 321381491) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 162 51 51 24 213 15 26 cML_h1 rIL_h1 700 40 24 6348302 321381491 = (6348302, 321381491) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 162 51 51 24 213 15 26 cML_h1 rIL_h1 700 24 0 6348302 321381491 = (6348302, 321381491) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 162 51 51 24 213 15 = (6348302, 321381491) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 51 + 213 = 40 + 224 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 224 = 40 + 184 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 184 = 40 + 144 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 144 = 40 + 104 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 104 = 40 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 64 = 40 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  exact hPK_h1_6
private theorem row_h1_ok : rowCheck win4.lo win4.hi 2 (win4.h1) = true := by
  change rowCheck 2001 2200 2 ⟨119, 162, 51, 51, 24, 15, 159⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win4_ok : windowCheck win4 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
