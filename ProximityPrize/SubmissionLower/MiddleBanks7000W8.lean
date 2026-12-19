import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win8.o0: S=108, D=147, w=47, t=47, u=21, g=0, A=30625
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
private theorem row_o0_ok : rowCheck win8.lo win8.hi 1 (win8.ones 0) = true := by
  change rowCheck 2676 2750 1 ⟨108, 147, 47, 47, 21, 0, 30625⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win8.o1: S=120, D=163, w=52, t=52, u=24, g=1, A=30580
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
private theorem row_o1_ok : rowCheck win8.lo win8.hi 1 (win8.ones 1) = true := by
  change rowCheck 2676 2750 1 ⟨120, 163, 52, 52, 24, 1, 30580⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win8.o2: S=131, D=178, w=57, t=57, u=27, g=2, A=39017
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 517, 543, 568, 592, 615, 637, 658, 678, 697, 715, 732, 748, 763, 777, 790, 802, 813, 823, 832, 840, 847, 853, 858, 862, 865, 867]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861]
private theorem hMF_o2 : cFastB 57 57 27 235 57 57 = 868 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 868 = 29 := by decide +kernel
private theorem hML_o2 : buildCMid 57 57 27 235 (nmin (178 + 1) 57) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 868 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 178 57 57 27 = (130634, 13424922, 4810624) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 131 57 57 27 80 99 0 = 765559 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 131 57 57 27 80 19 765559 = 4825002 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 131 57 57 27 19 0 4825002 = 4981277 := by decide +kernel
private theorem hTR_o2 : triRankFastB 131 178 57 57 27 = 4981277 := by
  apply triRankFastB_of_chunk
  rw [show 178 + 1 = 80 + 99 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 99 = 80 + 19 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 178 57 57 27 235 2 29 cML_o2 rIL_o2 868 40 252 0 0 = (942851, 5670950) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 178 57 57 27 235 2 29 cML_o2 rIL_o2 868 40 212 942851 5670950 = (5220710, 59151453) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 178 57 57 27 235 2 29 cML_o2 rIL_o2 868 40 172 5220710 59151453 = (9053568, 208201076) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 178 57 57 27 235 2 29 cML_o2 rIL_o2 868 40 132 9053568 208201076 = (11513848, 398839596) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 178 57 57 27 235 2 29 cML_o2 rIL_o2 868 40 92 11513848 398839596 = (12597209, 523372221) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 178 57 57 27 235 2 29 cML_o2 rIL_o2 868 40 52 12597209 523372221 = (12716154, 540857862) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 178 57 57 27 235 2 29 cML_o2 rIL_o2 868 40 12 12716154 540857862 = (12716154, 540857862) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 178 57 57 27 235 2 29 cML_o2 rIL_o2 868 12 0 12716154 540857862 = (12716154, 540857862) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 178 57 57 27 235 2 = (12716154, 540857862) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 57 + 235 = 40 + 252 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 252 = 40 + 212 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 212 = 40 + 172 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 172 = 40 + 132 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 132 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  exact hPK_o2_7
private theorem row_o2_ok : rowCheck win8.lo win8.hi 1 (win8.ones 2) = true := by
  change rowCheck 2676 2750 1 ⟨131, 178, 57, 57, 27, 2, 39017⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win8.o3: S=142, D=193, w=62, t=62, u=30, g=3, A=27713
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 588, 617, 645, 672, 698, 723, 747, 770, 792, 813, 833, 852, 870, 887, 903, 918, 932, 945, 957, 968, 978, 987, 995, 1002, 1008, 1013, 1017, 1020, 1022]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006]
private theorem hMF_o3 : cFastB 62 62 30 255 62 62 = 1023 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 1023 = 31 := by decide +kernel
private theorem hML_o3 : buildCMid 62 62 30 255 (nmin (193 + 1) 62) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 1023 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 193 62 62 30 = (166749, 18588592, 6687382) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 142 62 62 30 80 114 0 = 829055 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 142 62 62 30 80 34 829055 = 6045962 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 142 62 62 30 34 0 6045962 = 6881923 := by decide +kernel
private theorem hTR_o3 : triRankFastB 142 193 62 62 30 = 6881923 := by
  apply triRankFastB_of_chunk
  rw [show 193 + 1 = 80 + 114 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 114 = 80 + 34 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 193 62 62 30 255 3 31 cML_o3 rIL_o3 1023 40 277 0 0 = (1026151, 7194647) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 193 62 62 30 255 3 31 cML_o3 rIL_o3 1023 40 237 1026151 7194647 = (6188049, 72225756) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 193 62 62 30 255 3 31 cML_o3 rIL_o3 1023 40 197 6188049 72225756 = (11332340, 259130420) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 193 62 62 30 255 3 31 cML_o3 rIL_o3 1023 40 157 11332340 259130420 = (14879400, 523561060) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 193 62 62 30 255 3 31 cML_o3 rIL_o3 1023 40 117 14879400 523561060 = (16790215, 739561559) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 193 62 62 30 255 3 31 cML_o3 rIL_o3 1023 40 77 16790215 739561559 = (17259165, 808931704) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 193 62 62 30 255 3 31 cML_o3 rIL_o3 1023 40 37 17259165 808931704 = (17261387, 809336927) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 193 62 62 30 255 3 31 cML_o3 rIL_o3 1023 37 0 17261387 809336927 = (17261387, 809336927) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 193 62 62 30 255 3 = (17261387, 809336927) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 62 + 255 = 40 + 277 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 277 = 40 + 237 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 237 = 40 + 197 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 197 = 40 + 157 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 157 = 40 + 117 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 117 = 40 + 77 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 77 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  exact hPK_o3_7
private theorem row_o3_ok : rowCheck win8.lo win8.hi 1 (win8.ones 3) = true := by
  change rowCheck 2676 2750 1 ⟨142, 193, 62, 62, 30, 3, 27713⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win8.o4: S=153, D=208, w=66, t=66, u=32, g=4, A=59227
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 659, 690, 720, 749, 777, 804, 830, 855, 879, 902, 924, 945, 965, 984, 1002, 1019, 1035, 1050, 1064, 1077, 1089, 1100, 1110, 1119, 1127, 1134, 1140, 1145, 1149, 1152, 1154]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126]
private theorem hMF_o4 : cFastB 66 66 32 274 66 66 = 1155 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1155 = 33 := by decide +kernel
private theorem hML_o4 : buildCMid 66 66 32 274 (nmin (208 + 1) 66) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1155 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 208 66 66 32 = (203280, 24383975, 8685006) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 153 66 66 32 80 129 0 = 852504 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 153 66 66 32 80 49 852504 = 6764839 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 153 66 66 32 49 0 6764839 = 9052004 := by decide +kernel
private theorem hTR_o4 : triRankFastB 153 208 66 66 32 = 9052004 := by
  apply triRankFastB_of_chunk
  rw [show 208 + 1 = 80 + 129 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 129 = 80 + 49 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 208 66 66 32 274 4 33 cML_o4 rIL_o4 1155 40 300 0 0 = (1109451, 8884944) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 208 66 66 32 274 4 33 cML_o4 rIL_o4 1155 40 260 1109451 8884944 = (7067805, 86486847) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 208 66 66 32 274 4 33 cML_o4 rIL_o4 1155 40 220 7067805 86486847 = (13555311, 312461363) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 208 66 66 32 274 4 33 cML_o4 rIL_o4 1155 40 180 13555311 312461363 = (18263211, 654267663) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 208 66 66 32 274 4 33 cML_o4 rIL_o4 1155 40 140 18263211 654267663 = (21123111, 973537963) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 208 66 66 32 274 4 33 cML_o4 rIL_o4 1155 40 100 21123111 973537963 = (22199067, 1133292850) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 208 66 66 32 274 4 33 cML_o4 rIL_o4 1155 40 60 22199067 1133292850 = (22270101, 1146142848) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 208 66 66 32 274 4 33 cML_o4 rIL_o4 1155 40 20 22270101 1146142848 = (22270101, 1146142848) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 208 66 66 32 274 4 33 cML_o4 rIL_o4 1155 20 0 22270101 1146142848 = (22270101, 1146142848) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 208 66 66 32 274 4 = (22270101, 1146142848) := by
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
private theorem row_o4_ok : rowCheck win8.lo win8.hi 1 (win8.ones 4) = true := by
  change rowCheck 2676 2750 1 ⟨153, 208, 66, 66, 32, 4, 59227⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win8.o5: S=162, D=220, w=71, t=71, u=34, g=5, A=133374
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 735, 769, 802, 834, 865, 895, 924, 952, 979, 1005, 1030, 1054, 1077, 1099, 1120, 1140, 1159, 1177, 1194, 1210, 1225, 1239, 1252, 1264, 1275, 1285, 1294, 1302, 1309, 1315, 1320, 1324, 1327, 1329]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324]
private theorem hMF_o5 : cFastB 71 71 34 291 71 71 = 1330 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1330 = 36 := by decide +kernel
private theorem hML_o5 : buildCMid 71 71 34 291 (nmin (220 + 1) 71) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1330 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 220 71 71 34 = (246715, 31370045, 11332475) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 162 71 71 34 80 141 0 = 947524 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 162 71 71 34 80 61 947524 = 7566065 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 162 71 71 34 61 0 7566065 = 11610375 := by decide +kernel
private theorem hTR_o5 : triRankFastB 162 220 71 71 34 = 11610375 := by
  apply triRankFastB_of_chunk
  rw [show 220 + 1 = 80 + 141 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 141 = 80 + 61 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 220 71 71 34 291 5 36 cML_o5 rIL_o5 1330 40 322 0 0 = (1174901, 10581674) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 220 71 71 34 291 5 36 cML_o5 rIL_o5 1330 40 282 1174901 10581674 = (7850036, 100372948) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 220 71 71 34 291 5 36 cML_o5 rIL_o5 1330 40 242 7850036 100372948 = (15956540, 364525145) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 220 71 71 34 291 5 36 cML_o5 rIL_o5 1330 40 202 15956540 364525145 = (22064214, 788254731) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 220 71 71 34 291 5 36 cML_o5 rIL_o5 1330 40 162 22064214 788254731 = (26044134, 1220729031) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 220 71 71 34 291 5 36 cML_o5 rIL_o5 1330 40 122 26044134 1220729031 = (27914483, 1494836494) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 220 71 71 34 291 5 36 cML_o5 rIL_o5 1330 40 82 27914483 1494836494 = (28213752, 1548839323) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 220 71 71 34 291 5 36 cML_o5 rIL_o5 1330 40 42 28213752 1548839323 = (28213752, 1548839323) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 220 71 71 34 291 5 36 cML_o5 rIL_o5 1330 40 2 28213752 1548839323 = (28213752, 1548839323) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 220 71 71 34 291 5 36 cML_o5 rIL_o5 1330 2 0 28213752 1548839323 = (28213752, 1548839323) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 220 71 71 34 291 5 = (28213752, 1548839323) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 71 + 291 = 40 + 322 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 322 = 40 + 282 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 282 = 40 + 242 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 242 = 40 + 202 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 202 = 40 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 162 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  exact hPK_o5_9
private theorem row_o5_ok : rowCheck win8.lo win8.hi 1 (win8.ones 5) = true := by
  change rowCheck 2676 2750 1 ⟨162, 220, 71, 71, 34, 5, 133374⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win8.o6: S=172, D=234, w=75, t=75, u=36, g=6, A=223548
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 740, 777, 814, 850, 885, 919, 952, 984, 1015, 1045, 1074, 1102, 1129, 1155, 1180, 1204, 1227, 1249, 1270, 1290, 1309, 1327, 1344, 1360, 1375, 1389, 1402, 1414, 1425, 1435, 1444, 1452, 1459, 1465, 1470, 1474, 1477, 1479]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458]
private theorem hMF_o6 : cFastB 75 75 36 309 75 75 = 1480 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1480 = 38 := by decide +kernel
private theorem hML_o6 : buildCMid 75 75 36 309 (nmin (234 + 1) 75) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1480 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 234 75 75 36 = (292300, 39496760, 14190610) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 172 75 75 36 80 155 0 = 968213 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 172 75 75 36 80 75 968213 = 7947079 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 172 75 75 36 75 0 7947079 = 14581919 := by decide +kernel
private theorem hTR_o6 : triRankFastB 172 234 75 75 36 = 14581919 := by
  apply triRankFastB_of_chunk
  rw [show 234 + 1 = 80 + 155 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 155 = 80 + 75 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 234 75 75 36 309 6 38 cML_o6 rIL_o6 1480 40 344 0 0 = (1252251, 12527982) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 234 75 75 36 309 6 38 cML_o6 rIL_o6 1480 40 304 1252251 12527982 = (8593601, 116361478) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 234 75 75 36 309 6 38 cML_o6 rIL_o6 1480 40 264 8593601 116361478 = (18412437, 423320352) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 234 75 75 36 309 6 38 cML_o6 rIL_o6 1480 40 224 18412437 423320352 = (26056679, 937205396) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 234 75 75 36 309 6 38 cML_o6 rIL_o6 1480 40 184 26056679 937205396 = (31334399, 1500176836) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 234 75 75 36 309 6 38 cML_o6 rIL_o6 1480 40 144 31334399 1500176836 = (34245380, 1923177262) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 234 75 75 36 309 6 38 cML_o6 rIL_o6 1480 40 104 34245380 1923177262 = (35064450, 2071731225) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 234 75 75 36 309 6 38 cML_o6 rIL_o6 1480 40 64 35064450 2071731225 = (35080067, 2075100435) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 234 75 75 36 309 6 38 cML_o6 rIL_o6 1480 40 24 35080067 2075100435 = (35080067, 2075100435) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 234 75 75 36 309 6 38 cML_o6 rIL_o6 1480 24 0 35080067 2075100435 = (35080067, 2075100435) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 234 75 75 36 309 6 = (35080067, 2075100435) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 75 + 309 = 40 + 344 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 344 = 40 + 304 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 304 = 40 + 264 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 264 = 40 + 224 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 224 = 40 + 184 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 184 = 40 + 144 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 144 = 40 + 104 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 104 = 40 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 64 = 40 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  exact hPK_o6_9
private theorem row_o6_ok : rowCheck win8.lo win8.hi 1 (win8.ones 6) = true := by
  change rowCheck 2676 2750 1 ⟨172, 234, 75, 75, 36, 6, 223548⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win8.o7: S=183, D=249, w=79, t=79, u=38, g=7, A=95480
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 819, 858, 897, 935, 972, 1008, 1043, 1077, 1110, 1142, 1173, 1203, 1232, 1260, 1287, 1313, 1338, 1362, 1385, 1407, 1428, 1448, 1467, 1485, 1502, 1518, 1533, 1547, 1560, 1572, 1583, 1593, 1602, 1610, 1617, 1623, 1628, 1632, 1635, 1637]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597]
private theorem hMF_o7 : cFastB 79 79 38 328 79 79 = 1638 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1638 = 40 := by decide +kernel
private theorem hML_o7 : buildCMid 79 79 38 328 (nmin (249 + 1) 79) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1638 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 249 79 79 38 = (344799, 49513191, 17642872) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 183 79 79 38 80 170 0 = 986807 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 183 79 79 38 80 90 986807 = 8277662 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 183 79 79 38 80 10 8277662 = 18285833 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 183 79 79 38 10 0 18285833 = 18324608 := by decide +kernel
private theorem hTR_o7 : triRankFastB 183 249 79 79 38 = 18324608 := by
  apply triRankFastB_of_chunk
  rw [show 249 + 1 = 80 + 170 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 170 = 80 + 90 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 90 = 80 + 10 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 249 79 79 38 328 7 40 cML_o7 rIL_o7 1638 40 367 0 0 = (1335551, 14694279) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 249 79 79 38 328 7 40 cML_o7 rIL_o7 1638 40 327 1335551 14694279 = (9296159, 134106501) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 249 79 79 38 328 7 40 cML_o7 rIL_o7 1638 40 287 9296159 134106501 = (21105845, 488582198) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 249 79 79 38 328 7 40 cML_o7 rIL_o7 1638 40 247 21105845 488582198 = (30570617, 1104251538) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 249 79 79 38 328 7 40 cML_o7 rIL_o7 1638 40 207 30570617 1104251538 = (37419417, 1820347758) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 249 79 79 38 328 7 40 cML_o7 rIL_o7 1638 40 167 37419417 1820347758 = (41647417, 2427837578) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 249 79 79 38 328 7 40 cML_o7 rIL_o7 1638 40 127 41647417 2427837578 = (43348978, 2735984089) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 249 79 79 38 328 7 40 cML_o7 rIL_o7 1638 40 87 43348978 2735984089 = (43518608, 2772430128) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 249 79 79 38 328 7 40 cML_o7 rIL_o7 1638 40 47 43518608 2772430128 = (43518608, 2772430128) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 249 79 79 38 328 7 40 cML_o7 rIL_o7 1638 40 7 43518608 2772430128 = (43518608, 2772430128) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 249 79 79 38 328 7 40 cML_o7 rIL_o7 1638 7 0 43518608 2772430128 = (43518608, 2772430128) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 249 79 79 38 328 7 = (43518608, 2772430128) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 79 + 328 = 40 + 367 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 367 = 40 + 327 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 327 = 40 + 287 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 287 = 40 + 247 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 247 = 40 + 207 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 207 = 40 + 167 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 167 = 40 + 127 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 127 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  exact hPK_o7_10
private theorem row_o7_ok : rowCheck win8.lo win8.hi 1 (win8.ones 7) = true := by
  change rowCheck 2676 2750 1 ⟨183, 249, 79, 79, 38, 7, 95480⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win8.o8: S=193, D=263, w=83, t=83, u=40, g=8, A=212809
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 902, 943, 984, 1024, 1063, 1101, 1138, 1174, 1209, 1243, 1276, 1308, 1339, 1369, 1398, 1426, 1453, 1479, 1504, 1528, 1551, 1573, 1594, 1614, 1633, 1651, 1668, 1684, 1699, 1713, 1726, 1738, 1749, 1759, 1768, 1776, 1783, 1789, 1794, 1798, 1801, 1803]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784]
private theorem hMF_o8 : cFastB 83 83 40 346 83 83 = 1804 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1804 = 42 := by decide +kernel
private theorem hML_o8 : buildCMid 83 83 40 346 (nmin (263 + 1) 83) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1804 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 263 83 83 40 = (401390, 60839900, 21587730) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 193 83 83 40 80 184 0 = 1003453 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 193 83 83 40 80 104 1003453 = 8581115 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 193 83 83 40 80 24 8581115 = 22010455 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 193 83 83 40 24 0 22010455 = 22467405 := by decide +kernel
private theorem hTR_o8 : triRankFastB 193 263 83 83 40 = 22467405 := by
  apply triRankFastB_of_chunk
  rw [show 263 + 1 = 80 + 184 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 184 = 80 + 104 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 104 = 80 + 24 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 263 83 83 40 346 8 42 cML_o8 rIL_o8 1804 40 389 0 0 = (1412901, 16955937) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 263 83 83 40 346 8 42 cML_o8 rIL_o8 1804 40 349 1412901 16955937 = (9883091, 152373557) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 263 83 83 40 346 8 42 cML_o8 rIL_o8 1804 40 309 9883091 152373557 = (23799232, 555163864) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 263 83 83 40 346 8 42 cML_o8 rIL_o8 1804 40 269 23799232 555163864 = (35256864, 1275360743) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 263 83 83 40 346 8 42 cML_o8 rIL_o8 1804 40 229 35256864 1275360743 = (43840384, 2153700143) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 263 83 83 40 346 8 42 cML_o8 rIL_o8 1804 40 189 43840384 2153700143 = (49537504, 2961041143) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 263 83 83 40 346 8 42 cML_o8 rIL_o8 1804 40 149 49537504 2961041143 = (52369578, 3470755157) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 263 83 83 40 346 8 42 cML_o8 rIL_o8 1804 40 109 52369578 3470755157 = (52963938, 3598880431) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 263 83 83 40 346 8 42 cML_o8 rIL_o8 1804 40 69 52963938 3598880431 = (52965094, 3599174055) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 263 83 83 40 346 8 42 cML_o8 rIL_o8 1804 40 29 52965094 3599174055 = (52965094, 3599174055) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 263 83 83 40 346 8 42 cML_o8 rIL_o8 1804 29 0 52965094 3599174055 = (52965094, 3599174055) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 263 83 83 40 346 8 = (52965094, 3599174055) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 83 + 346 = 40 + 389 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 389 = 40 + 349 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 349 = 40 + 309 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 309 = 40 + 269 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 269 = 40 + 229 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 229 = 40 + 189 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 189 = 40 + 149 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 149 = 40 + 109 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 109 = 40 + 69 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 69 = 40 + 29 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  exact hPK_o8_10
private theorem row_o8_ok : rowCheck win8.lo win8.hi 1 (win8.ones 8) = true := by
  change rowCheck 2676 2750 1 ⟨193, 263, 83, 83, 40, 8, 212809⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win8.o9: S=147, D=200, w=65, t=65, u=30, g=1, A=796
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 681, 710, 738, 765, 791, 816, 840, 863, 885, 906, 926, 945, 963, 980, 996, 1011, 1025, 1038, 1050, 1061, 1071, 1080, 1088, 1095, 1101, 1106, 1110, 1113, 1115]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086]
private theorem hMF_o9 : cFastB 65 65 30 265 65 65 = 1116 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1116 = 33 := by decide +kernel
private theorem hML_o9 : buildCMid 65 65 30 265 (nmin (200 + 1) 65) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1116 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 200 65 65 30 = (188046, 21755490, 7886710) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 147 65 65 30 80 121 0 = 875242 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 147 65 65 30 80 41 875242 = 6588851 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 147 65 65 30 41 0 6588851 = 8004933 := by decide +kernel
private theorem hTR_o9 : triRankFastB 147 200 65 65 30 = 8004933 := by
  apply triRankFastB_of_chunk
  rw [show 200 + 1 = 80 + 121 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 121 = 80 + 41 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 200 65 65 30 265 1 33 cML_o9 rIL_o9 1116 40 290 0 0 = (1079701, 5408646) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 200 65 65 30 265 1 33 cML_o9 rIL_o9 1116 40 250 1079701 5408646 = (6782681, 61973580) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 200 65 65 30 265 1 33 cML_o9 rIL_o9 1116 40 210 6782681 61973580 = (12954502, 244541901) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 200 65 65 30 265 1 33 cML_o9 rIL_o9 1116 40 170 12954502 244541901 = (17450603, 542083488) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 200 65 65 30 265 1 33 cML_o9 rIL_o9 1116 40 130 17450603 542083488 = (20161203, 827014608) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 200 65 65 30 265 1 33 cML_o9 rIL_o9 1116 40 90 20161203 827014608 = (21161543, 968806587) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 200 65 65 30 265 1 33 cML_o9 rIL_o9 1116 40 50 21161543 968806587 = (21222736, 979451426) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 200 65 65 30 265 1 33 cML_o9 rIL_o9 1116 40 10 21222736 979451426 = (21222736, 979451426) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 200 65 65 30 265 1 33 cML_o9 rIL_o9 1116 10 0 21222736 979451426 = (21222736, 979451426) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 200 65 65 30 265 1 = (21222736, 979451426) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 65 + 265 = 40 + 290 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 290 = 40 + 250 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 250 = 40 + 210 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 210 = 40 + 170 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 170 = 40 + 130 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 130 = 40 + 90 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 90 = 40 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 50 = 40 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  exact hPK_o9_8
private theorem row_o9_ok : rowCheck win8.lo win8.hi 1 (win8.ones 9) = true := by
  change rowCheck 2676 2750 1 ⟨147, 200, 65, 65, 30, 1, 796⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win8.h0: S=40, D=54, w=17, t=17, u=8, g=1, A=75
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 62, 69, 75, 80, 84, 87, 89]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87]
private theorem hMF_h0 : cFastB 17 17 8 71 17 17 = 90 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 90 = 9 := by decide +kernel
private theorem hML_h0 : buildCMid 17 17 8 71 (nmin (54 + 1) 17) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 90 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 54 17 17 8 = (4185, 130110, 45390) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 40 17 17 8 55 0 0 = 50081 := by decide +kernel
private theorem hTR_h0 : triRankFastB 40 54 17 17 8 = 50081 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 54 17 17 8 71 1 9 cML_h0 rIL_h0 90 40 48 0 0 = (94881, 873281) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 54 17 17 8 71 1 9 cML_h0 rIL_h0 90 40 8 94881 873281 = (119951, 1659962) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 54 17 17 8 71 1 9 cML_h0 rIL_h0 90 8 0 119951 1659962 = (119951, 1659962) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 54 17 17 8 71 1 = (119951, 1659962) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 17 + 71 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  exact hPK_h0_2
private theorem row_h0_ok : rowCheck win8.lo win8.hi 2 (win8.h0) = true := by
  change rowCheck 2676 2750 2 ⟨40, 54, 17, 17, 8, 1, 75⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win8.h1: S=122, D=166, w=53, t=53, u=25, g=15, A=159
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
private theorem row_h1_ok : rowCheck win8.lo win8.hi 2 (win8.h1) = true := by
  change rowCheck 2676 2750 2 ⟨122, 166, 53, 53, 25, 15, 159⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win8_ok : windowCheck win8 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
