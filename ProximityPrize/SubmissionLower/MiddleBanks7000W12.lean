import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win12.o0: S=108, D=147, w=47, t=47, u=21, g=0, A=32262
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
private theorem row_o0_ok : rowCheck win12.lo win12.hi 1 (win12.ones 0) = true := by
  change rowCheck 2841 2880 1 ⟨108, 147, 47, 47, 21, 0, 32262⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win12.o1: S=121, D=164, w=52, t=52, u=24, g=1, A=141224
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 449, 472, 494, 515, 535, 554, 572, 589, 605, 620, 634, 647, 659, 670, 680, 689, 697, 704, 710, 715, 719, 722, 724]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699]
private theorem hMF_o1 : cFastB 52 52 24 216 52 52 = 725 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 725 = 26 := by decide +kernel
private theorem hML_o1 : buildCMid 52 52 24 216 (nmin (164 + 1) 52) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 725 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 164 52 52 24 = (100775, 9529400, 3379600) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 121 52 52 24 80 85 0 = 701216 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 121 52 52 24 80 5 701216 = 3565736 := by decide +kernel
private theorem hTR_o1_2 : triRankChunk 121 52 52 24 5 0 3565736 = 3569866 := by decide +kernel
private theorem hTR_o1 : triRankFastB 121 164 52 52 24 = 3569866 := by
  apply triRankFastB_of_chunk
  rw [show 164 + 1 = 80 + 85 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  rw [show 85 = 80 + 5 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_1]
  exact hTR_o1_2
private theorem hPK_o1_0 : pluckerChunk 164 52 52 24 216 1 26 cML_o1 rIL_o1 725 40 228 0 0 = (865501, 4343442) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 164 52 52 24 216 1 26 cML_o1 rIL_o1 725 40 188 865501 4343442 = (4308194, 47706414) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 164 52 52 24 216 1 26 cML_o1 rIL_o1 725 40 148 4308194 47706414 = (7090583, 163335806) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 164 52 52 24 216 1 26 cML_o1 rIL_o1 725 40 108 7090583 163335806 = (8718083, 293837806) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 164 52 52 24 216 1 26 cML_o1 rIL_o1 725 40 68 8718083 293837806 = (9236673, 353960745) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 164 52 52 24 216 1 26 cML_o1 rIL_o1 725 40 28 9236673 353960745 = (9248083, 355643147) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 164 52 52 24 216 1 26 cML_o1 rIL_o1 725 28 0 9248083 355643147 = (9248083, 355643147) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 164 52 52 24 216 1 = (9248083, 355643147) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 52 + 216 = 40 + 228 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 228 = 40 + 188 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 188 = 40 + 148 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 148 = 40 + 108 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 108 = 40 + 68 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 68 = 40 + 28 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win12.lo win12.hi 1 (win12.ones 1) = true := by
  change rowCheck 2841 2880 1 ⟨121, 164, 52, 52, 24, 1, 141224⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win12.o2: S=133, D=181, w=57, t=57, u=27, g=2, A=53111
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 517, 543, 568, 592, 615, 637, 658, 678, 697, 715, 732, 748, 763, 777, 790, 802, 813, 823, 832, 840, 847, 853, 858, 862, 865, 867]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861]
private theorem hMF_o2 : cFastB 57 57 27 238 57 57 = 868 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 868 = 29 := by decide +kernel
private theorem hML_o2 : buildCMid 57 57 27 238 (nmin (181 + 1) 57) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 868 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 181 57 57 27 = (133238, 13893642, 4909030) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 133 57 57 27 80 102 0 = 736766 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 133 57 57 27 80 22 736766 = 4924579 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 133 57 57 27 22 0 4924579 = 5161893 := by decide +kernel
private theorem hTR_o2 : triRankFastB 133 181 57 57 27 = 5161893 := by
  apply triRankFastB_of_chunk
  rw [show 181 + 1 = 80 + 102 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 102 = 80 + 22 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 181 57 57 27 238 2 29 cML_o2 rIL_o2 868 40 255 0 0 = (960701, 5777567) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 181 57 57 27 238 2 29 cML_o2 rIL_o2 868 40 215 960701 5777567 = (5330624, 60409611) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 181 57 57 27 238 2 29 cML_o2 rIL_o2 868 40 175 5330624 60409611 = (9267642, 213636740) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 181 57 57 27 238 2 29 cML_o2 rIL_o2 868 40 135 9267642 213636740 = (11832082, 412570500) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 181 57 57 27 238 2 29 cML_o2 rIL_o2 868 40 95 11832082 412570500 = (13015032, 548938349) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 181 57 57 27 238 2 29 cML_o2 rIL_o2 868 40 55 13015032 548938349 = (13170735, 571933732) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 181 57 57 27 238 2 29 cML_o2 rIL_o2 868 40 15 13170735 571933732 = (13170735, 571933732) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 181 57 57 27 238 2 29 cML_o2 rIL_o2 868 15 0 13170735 571933732 = (13170735, 571933732) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 181 57 57 27 238 2 = (13170735, 571933732) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 57 + 238 = 40 + 255 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 255 = 40 + 215 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 215 = 40 + 175 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 175 = 40 + 135 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 135 = 40 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 95 = 40 + 55 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 55 = 40 + 15 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  exact hPK_o2_7
private theorem row_o2_ok : rowCheck win12.lo win12.hi 1 (win12.ones 2) = true := by
  change rowCheck 2841 2880 1 ⟨133, 181, 57, 57, 27, 2, 53111⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win12.o3: S=144, D=196, w=62, t=62, u=29, g=3, A=107697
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
private theorem row_o3_ok : rowCheck win12.lo win12.hi 1 (win12.ones 3) = true := by
  change rowCheck 2841 2880 1 ⟨144, 196, 62, 62, 29, 3, 107697⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win12.o4: S=164, D=222, w=71, t=70, u=35, g=4, A=3676
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 737, 771, 804, 836, 867, 897, 926, 954, 981, 1007, 1032, 1056, 1079, 1101, 1122, 1142, 1161, 1179, 1196, 1212, 1227, 1241, 1254, 1266, 1277, 1287, 1296, 1304, 1311, 1317, 1322, 1326, 1329]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266, 1302]
private theorem hMF_o4 : cFastB 71 70 35 293 70 71 = 1331 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1331 = 36 := by decide +kernel
private theorem hML_o4 : buildCMid 71 70 35 293 (nmin (222 + 1) 70) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1331 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 222 71 70 35 = (249598, 31985248, 11473490) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 164 71 70 35 80 143 0 = 947722 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 164 71 70 35 80 63 947722 = 7581806 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 164 71 70 35 63 0 7581806 = 11963120 := by decide +kernel
private theorem hTR_o4 : triRankFastB 164 222 71 70 35 = 11963120 := by
  apply triRankFastB_of_chunk
  rw [show 222 + 1 = 80 + 143 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 143 = 80 + 63 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 222 71 70 35 293 4 36 cML_o4 rIL_o4 1331 40 324 0 0 = (1192751, 9549090) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 222 71 70 35 293 4 36 cML_o4 rIL_o4 1331 40 284 1192751 9549090 = (7984761, 93845919) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 222 71 70 35 293 4 36 cML_o4 rIL_o4 1331 40 244 7984761 93845919 = (16303556, 349866261) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 222 71 70 35 293 4 36 cML_o4 rIL_o4 1331 40 204 16303556 349866261 = (22645772, 775347011) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 222 71 70 35 293 4 36 cML_o4 rIL_o4 1331 40 164 22645772 775347011 = (26858952, 1223648791) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 222 71 70 35 293 4 36 cML_o4 rIL_o4 1331 40 124 26858952 1223648791 = (28953297, 1526261743) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 222 71 70 35 293 4 36 cML_o4 rIL_o4 1331 40 84 28953297 1526261743 = (29364907, 1599918687) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 222 71 70 35 293 4 36 cML_o4 rIL_o4 1331 40 44 29364907 1599918687 = (29365030, 1599945435) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 222 71 70 35 293 4 36 cML_o4 rIL_o4 1331 40 4 29365030 1599945435 = (29365030, 1599945435) := by decide +kernel
private theorem hPK_o4_9 : pluckerChunk 222 71 70 35 293 4 36 cML_o4 rIL_o4 1331 4 0 29365030 1599945435 = (29365030, 1599945435) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 222 71 70 35 293 4 = (29365030, 1599945435) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 71 + 293 = 40 + 324 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 324 = 40 + 284 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 284 = 40 + 244 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 244 = 40 + 204 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 204 = 40 + 164 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 164 = 40 + 124 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 124 = 40 + 84 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 84 = 40 + 44 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  rw [show 44 = 40 + 4 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_8]
  exact hPK_o4_9
private theorem row_o4_ok : rowCheck win12.lo win12.hi 1 (win12.ones 4) = true := by
  change rowCheck 2841 2880 1 ⟨164, 222, 71, 70, 35, 4, 3676⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win12.o5: S=165, D=224, w=72, t=72, u=35, g=5, A=176649
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 738, 773, 807, 840, 872, 903, 933, 962, 990, 1017, 1043, 1068, 1092, 1115, 1137, 1158, 1178, 1197, 1215, 1232, 1248, 1263, 1277, 1290, 1302, 1313, 1323, 1332, 1340, 1347, 1353, 1358, 1362, 1365, 1367]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361]
private theorem hMF_o5 : cFastB 72 72 35 296 72 72 = 1368 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1368 = 36 := by decide +kernel
private theorem hML_o5 : buildCMid 72 72 35 296 (nmin (224 + 1) 72) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1368 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 224 72 72 35 = (258552, 33455694, 12051870) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 165 72 72 35 80 145 0 = 953892 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 165 72 72 35 80 65 953892 = 7679195 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 165 72 72 35 65 0 7679195 = 12405815 := by decide +kernel
private theorem hTR_o5 : triRankFastB 165 224 72 72 35 = 12405815 := by
  apply triRankFastB_of_chunk
  rw [show 224 + 1 = 80 + 145 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 145 = 80 + 65 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 224 72 72 35 296 5 36 cML_o5 rIL_o5 1368 40 328 0 0 = (1198701, 10795230) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 224 72 72 35 296 5 36 cML_o5 rIL_o5 1368 40 288 1198701 10795230 = (8077601, 102629742) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 224 72 72 35 296 5 36 cML_o5 rIL_o5 1368 40 248 8077601 102629742 = (16653496, 375253445) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 224 72 72 35 296 5 36 cML_o5 rIL_o5 1368 40 208 16653496 375253445 = (23190569, 821493899) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 224 72 72 35 296 5 36 cML_o5 rIL_o5 1368 40 168 23190569 821493899 = (27539369, 1289451379) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 224 72 72 35 296 5 36 cML_o5 rIL_o5 1368 40 128 27539369 1289451379 = (29709144, 1605718621) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 224 72 72 35 296 5 36 cML_o5 rIL_o5 1368 40 88 29709144 1605718621 = (30140924, 1683610771) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 224 72 72 35 296 5 36 cML_o5 rIL_o5 1368 40 48 30140924 1683610771 = (30141114, 1683652346) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 224 72 72 35 296 5 36 cML_o5 rIL_o5 1368 40 8 30141114 1683652346 = (30141114, 1683652346) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 224 72 72 35 296 5 36 cML_o5 rIL_o5 1368 8 0 30141114 1683652346 = (30141114, 1683652346) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 224 72 72 35 296 5 = (30141114, 1683652346) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 72 + 296 = 40 + 328 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 328 = 40 + 288 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 288 = 40 + 248 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 248 = 40 + 208 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 208 = 40 + 168 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 168 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  exact hPK_o5_9
private theorem row_o5_ok : rowCheck win12.lo win12.hi 1 (win12.ones 5) = true := by
  change rowCheck 2841 2880 1 ⟨165, 224, 72, 72, 35, 5, 176649⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win12.o6: S=207, D=279, w=94, t=94, u=44, g=6, A=1648
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1080, 1125, 1170, 1215, 1260, 1305, 1349, 1392, 1434, 1475, 1515, 1554, 1592, 1629, 1665, 1700, 1734, 1767, 1799, 1830, 1860, 1889, 1917, 1944, 1970, 1995, 2019, 2042, 2064, 2085, 2105, 2124, 2142, 2159, 2175, 2190, 2204, 2217, 2229, 2240, 2250, 2259, 2267, 2274, 2280, 2285, 2289, 2292, 2294]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659, 1701, 1743, 1786, 1829, 1873, 1917, 1962, 2007, 2053, 2099, 2146, 2193, 2241, 2289]
private theorem hMF_o6 : cFastB 94 94 44 373 94 94 = 2295 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 2295 = 47 := by decide +kernel
private theorem hML_o6 : buildCMid 94 94 44 373 (nmin (279 + 1) 94) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 2295 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 279 94 94 44 = (534735, 86719635, 32475435) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 207 94 94 44 80 200 0 = 1450665 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 207 94 94 44 80 120 1450665 = 10982318 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 207 94 94 44 80 40 10982318 = 30158324 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 207 94 94 44 40 0 30158324 = 32198894 := by decide +kernel
private theorem hTR_o6 : triRankFastB 207 279 94 94 44 = 32198894 := by
  apply triRankFastB_of_chunk
  rw [show 279 + 1 = 80 + 200 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 200 = 80 + 120 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 120 = 80 + 40 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  exact hTR_o6_3
private theorem hPK_o6_0 : pluckerChunk 279 94 94 44 373 6 47 cML_o6 rIL_o6 2295 40 427 0 0 = (1520001, 15198237) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 279 94 94 44 373 6 47 cML_o6 rIL_o6 2295 40 387 1520001 15198237 = (10694891, 143403577) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 279 94 94 44 373 6 47 cML_o6 rIL_o6 2295 40 347 10694891 143403577 = (29207421, 548055360) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 279 94 94 44 373 6 47 cML_o6 rIL_o6 2295 40 307 29207421 548055360 = (46133669, 1361352398) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 279 94 94 44 373 6 47 cML_o6 rIL_o6 2295 40 267 46133669 1361352398 = (59556863, 2510758215) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 279 94 94 44 373 6 47 cML_o6 rIL_o6 2295 40 227 59556863 2510758215 = (69308803, 3731532015) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 279 94 94 44 373 6 47 cML_o6 rIL_o6 2295 40 187 69308803 3731532015 = (75388893, 4730033065) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 279 94 94 44 373 6 47 cML_o6 rIL_o6 2295 40 147 75388893 4730033065 = (77989733, 5255099130) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 279 94 94 44 373 6 47 cML_o6 rIL_o6 2295 40 107 77989733 5255099130 = (78363995, 5343795368) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 279 94 94 44 373 6 47 cML_o6 rIL_o6 2295 40 67 78363995 5343795368 = (78363995, 5343795368) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 279 94 94 44 373 6 47 cML_o6 rIL_o6 2295 40 27 78363995 5343795368 = (78363995, 5343795368) := by decide +kernel
private theorem hPK_o6_11 : pluckerChunk 279 94 94 44 373 6 47 cML_o6 rIL_o6 2295 27 0 78363995 5343795368 = (78363995, 5343795368) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 279 94 94 44 373 6 = (78363995, 5343795368) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 94 + 373 = 40 + 427 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 427 = 40 + 387 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 387 = 40 + 347 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 347 = 40 + 307 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 307 = 40 + 267 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 267 = 40 + 227 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 227 = 40 + 187 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 187 = 40 + 147 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 147 = 40 + 107 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 107 = 40 + 67 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  rw [show 67 = 40 + 27 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_10]
  exact hPK_o6_11
private theorem row_o6_ok : rowCheck win12.lo win12.hi 1 (win12.ones 6) = true := by
  change rowCheck 2841 2880 1 ⟨207, 279, 94, 94, 44, 6, 1648⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win12.o7: S=214, D=289, w=95, t=95, u=44, g=7, A=1888
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1080, 1125, 1170, 1215, 1260, 1305, 1350, 1394, 1437, 1479, 1520, 1560, 1599, 1637, 1674, 1710, 1745, 1779, 1812, 1844, 1875, 1905, 1934, 1962, 1989, 2015, 2040, 2064, 2087, 2109, 2130, 2150, 2169, 2187, 2204, 2220, 2235, 2249, 2262, 2274, 2285, 2295, 2304, 2312, 2319, 2325, 2330, 2334, 2337, 2339]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852, 1896, 1941, 1986, 2032, 2078, 2125, 2172, 2220, 2268, 2317]
private theorem hMF_o7 : cFastB 95 95 44 384 95 95 = 2340 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 2340 = 48 := by decide +kernel
private theorem hML_o7 : buildCMid 95 95 44 384 (nmin (289 + 1) 95) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 2340 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 289 95 95 44 = (567450, 95012580, 34834860) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 214 95 95 44 80 210 0 = 1353024 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 214 95 95 44 80 130 1353024 = 10641889 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 214 95 95 44 80 50 10641889 = 31467719 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 214 95 95 44 50 0 31467719 = 35379134 := by decide +kernel
private theorem hTR_o7 : triRankFastB 214 289 95 95 44 = 35379134 := by
  apply triRankFastB_of_chunk
  rw [show 289 + 1 = 80 + 210 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 210 = 80 + 130 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 130 = 80 + 50 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 289 95 95 44 384 7 48 cML_o7 rIL_o7 2340 40 439 0 0 = (1573551, 17305839) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 289 95 95 44 384 7 48 cML_o7 rIL_o7 2340 40 399 1573551 17305839 = (11100791, 159902469) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 289 95 95 44 384 7 48 cML_o7 rIL_o7 2340 40 359 11100791 159902469 = (30624374, 604364057) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 289 95 95 44 384 7 48 cML_o7 rIL_o7 2340 40 319 30624374 604364057 = (48669453, 1491980399) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 289 95 95 44 384 7 48 cML_o7 rIL_o7 2340 40 279 48669453 1491980399 = (63135574, 2749070454) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 289 95 95 44 384 7 48 cML_o7 rIL_o7 2340 40 239 63135574 2749070454 = (73858334, 4105738134) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 289 95 95 44 384 7 48 cML_o7 rIL_o7 2340 40 199 73858334 4105738134 = (80837094, 5262546614) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 289 95 95 44 384 7 48 cML_o7 rIL_o7 2340 40 159 80837094 5262546614 = (84166215, 5941096386) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 289 95 95 44 384 7 48 cML_o7 rIL_o7 2340 40 119 84166215 5941096386 = (84847265, 6104455742) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 289 95 95 44 384 7 48 cML_o7 rIL_o7 2340 40 79 84847265 6104455742 = (84848579, 6104823123) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 289 95 95 44 384 7 48 cML_o7 rIL_o7 2340 40 39 84848579 6104823123 = (84848579, 6104823123) := by decide +kernel
private theorem hPK_o7_11 : pluckerChunk 289 95 95 44 384 7 48 cML_o7 rIL_o7 2340 39 0 84848579 6104823123 = (84848579, 6104823123) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 289 95 95 44 384 7 = (84848579, 6104823123) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 95 + 384 = 40 + 439 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 439 = 40 + 399 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 399 = 40 + 359 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 359 = 40 + 319 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 319 = 40 + 279 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 279 = 40 + 239 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 239 = 40 + 199 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 199 = 40 + 159 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 159 = 40 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 119 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_10]
  exact hPK_o7_11
private theorem row_o7_ok : rowCheck win12.lo win12.hi 1 (win12.ones 7) = true := by
  change rowCheck 2841 2880 1 ⟨214, 289, 95, 95, 44, 7, 1888⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win12.o8: S=198, D=269, w=85, t=85, u=39, g=8, A=619974
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 860, 900, 940, 980, 1020, 1060, 1100, 1139, 1177, 1214, 1250, 1285, 1319, 1352, 1384, 1415, 1445, 1474, 1502, 1529, 1555, 1580, 1604, 1627, 1649, 1670, 1690, 1709, 1727, 1744, 1760, 1775, 1789, 1802, 1814, 1825, 1835, 1844, 1852, 1859, 1865, 1870, 1874, 1877, 1879]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872]
private theorem hMF_o8 : cFastB 85 85 39 354 85 85 = 1880 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1880 = 43 := by decide +kernel
private theorem hML_o8 : buildCMid 85 85 39 354 (nmin (269 + 1) 85) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1880 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 269 85 85 39 = (427700, 66316060, 23495820) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 198 85 85 39 80 190 0 = 1044761 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 198 85 85 39 80 110 1044761 = 8841980 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 198 85 85 39 80 30 8841980 = 23779520 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 198 85 85 39 30 0 23779520 = 24653720 := by decide +kernel
private theorem hTR_o8 : triRankFastB 198 269 85 85 39 = 24653720 := by
  apply triRankFastB_of_chunk
  rw [show 269 + 1 = 80 + 190 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 190 = 80 + 110 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 110 = 80 + 30 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 269 85 85 39 354 8 43 cML_o8 rIL_o8 1880 40 399 0 0 = (1448601, 17383371) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 269 85 85 39 354 8 43 cML_o8 rIL_o8 1880 40 359 1448601 17383371 = (10153691, 156513491) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 269 85 85 39 354 8 43 cML_o8 rIL_o8 1880 40 319 10153691 156513491 = (25047855, 573194674) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 269 85 85 39 354 8 43 cML_o8 rIL_o8 1880 40 279 25047855 573194674 = (37514815, 1332655623) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 269 85 85 39 354 8 43 cML_o8 rIL_o8 1880 40 239 37514815 1332655623 = (46994255, 2283374103) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 269 85 85 39 354 8 43 cML_o8 rIL_o8 1880 40 199 46994255 2283374103 = (53465695, 3187807783) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 269 85 85 39 354 8 43 cML_o8 rIL_o8 1880 40 159 53465695 3187807783 = (56936785, 3806842685) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 269 85 85 39 354 8 43 cML_o8 rIL_o8 1880 40 119 56936785 3806842685 = (57871185, 4007535817) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 269 85 85 39 354 8 43 cML_o8 rIL_o8 1880 40 79 57871185 4007535817 = (57887509, 4011623624) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 269 85 85 39 354 8 43 cML_o8 rIL_o8 1880 40 39 57887509 4011623624 = (57887509, 4011623624) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 269 85 85 39 354 8 43 cML_o8 rIL_o8 1880 39 0 57887509 4011623624 = (57887509, 4011623624) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 269 85 85 39 354 8 = (57887509, 4011623624) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 85 + 354 = 40 + 399 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 399 = 40 + 359 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 359 = 40 + 319 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 319 = 40 + 279 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 279 = 40 + 239 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 239 = 40 + 199 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 199 = 40 + 159 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 159 = 40 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 119 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  exact hPK_o8_10
private theorem row_o8_ok : rowCheck win12.lo win12.hi 1 (win12.ones 8) = true := by
  change rowCheck 2841 2880 1 ⟨198, 269, 85, 85, 39, 8, 619974⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win12.o9: S=152, D=207, w=66, t=66, u=30, g=1, A=795
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 682, 712, 741, 769, 796, 822, 847, 871, 894, 916, 937, 957, 976, 994, 1011, 1027, 1042, 1056, 1069, 1081, 1092, 1102, 1111, 1119, 1126, 1132, 1137, 1141, 1144, 1146]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119]
private theorem hMF_o9 : cFastB 66 66 30 273 66 66 = 1147 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1147 = 33 := by decide +kernel
private theorem hML_o9 : buildCMid 66 66 30 273 (nmin (207 + 1) 66) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1147 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 207 66 66 30 = (200725, 23975741, 8544282) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 152 66 66 30 80 128 0 = 846136 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 152 66 66 30 80 48 846136 = 6700256 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 152 66 66 30 48 0 6700256 = 8852190 := by decide +kernel
private theorem hTR_o9 : triRankFastB 152 207 66 66 30 = 8852190 := by
  apply triRankFastB_of_chunk
  rw [show 207 + 1 = 80 + 128 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 128 = 80 + 48 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 207 66 66 30 273 1 33 cML_o9 rIL_o9 1147 40 299 0 0 = (1121351, 5615769) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 207 66 66 30 273 1 33 cML_o9 rIL_o9 1147 40 259 1121351 5615769 = (7139429, 64626235) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 207 66 66 30 273 1 33 cML_o9 rIL_o9 1147 40 219 7139429 64626235 = (13816520, 257476608) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 207 66 66 30 273 1 33 cML_o9 rIL_o9 1147 40 179 13816520 257476608 = (18786663, 581421221) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 207 66 66 30 273 1 33 cML_o9 rIL_o9 1147 40 139 18786663 581421221 = (21921843, 908405221) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 207 66 66 30 273 1 33 cML_o9 rIL_o9 1147 40 99 21921843 908405221 = (23258968, 1097724838) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 207 66 66 30 273 1 33 cML_o9 rIL_o9 1147 40 59 23258968 1097724838 = (23405658, 1123281041) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 207 66 66 30 273 1 33 cML_o9 rIL_o9 1147 40 19 23405658 1123281041 = (23405658, 1123281041) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 207 66 66 30 273 1 33 cML_o9 rIL_o9 1147 19 0 23405658 1123281041 = (23405658, 1123281041) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 207 66 66 30 273 1 = (23405658, 1123281041) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 66 + 273 = 40 + 299 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 299 = 40 + 259 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 259 = 40 + 219 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 219 = 40 + 179 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 179 = 40 + 139 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 139 = 40 + 99 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 99 = 40 + 59 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 59 = 40 + 19 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  exact hPK_o9_8
private theorem row_o9_ok : rowCheck win12.lo win12.hi 1 (win12.ones 9) = true := by
  change rowCheck 2841 2880 1 ⟨152, 207, 66, 66, 30, 1, 795⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win12.h0: S=39, D=53, w=16, t=16, u=7, g=1, A=73
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 59, 65, 70, 74, 77, 79]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78]
private theorem hMF_h0 : cFastB 16 16 7 69 16 16 = 80 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 80 = 8 := by decide +kernel
private theorem hML_h0 : buildCMid 16 16 7 69 (nmin (53 + 1) 16) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 80 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 53 16 16 7 = (3680, 111700, 37376) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 39 16 16 7 54 0 0 = 42883 := by decide +kernel
private theorem hTR_h0 : triRankFastB 39 53 16 16 7 = 42883 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 53 16 16 7 69 1 8 cML_h0 rIL_h0 80 40 45 0 0 = (83691, 804213) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 53 16 16 7 69 1 8 cML_h0 rIL_h0 80 40 5 83691 804213 = (102851, 1417587) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 53 16 16 7 69 1 8 cML_h0 rIL_h0 80 5 0 102851 1417587 = (102851, 1417587) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 53 16 16 7 69 1 = (102851, 1417587) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 16 + 69 = 40 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 45 = 40 + 5 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  exact hPK_h0_2
private theorem row_h0_ok : rowCheck win12.lo win12.hi 2 (win12.h0) = true := by
  change rowCheck 2841 2880 2 ⟨39, 53, 16, 16, 7, 1, 73⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win12.h1: S=124, D=168, w=54, t=54, u=26, g=15, A=159
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 458, 483, 507, 530, 552, 573, 593, 612, 630, 647, 663, 678, 692, 705, 717, 728, 738, 747, 755, 762, 768, 773, 777, 780, 782]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510, 540, 570, 601, 632, 664, 696, 729, 762]
private theorem hMF_h1 : cFastB 54 54 26 222 54 54 = 783 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 783 = 27 := by decide +kernel
private theorem hML_h1 : buildCMid 54 54 26 222 (nmin (168 + 1) 54) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 15 783 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 168 54 54 26 = (111186, 10789479, 3879936) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 124 54 54 26 80 89 0 = 746046 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 124 54 54 26 80 9 746046 = 4008456 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 124 54 54 26 9 0 4008456 = 4027926 := by decide +kernel
private theorem hTR_h1 : triRankFastB 124 168 54 54 26 = 4027926 := by
  apply triRankFastB_of_chunk
  rw [show 168 + 1 = 80 + 89 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  rw [show 89 = 80 + 9 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_1]
  exact hTR_h1_2
private theorem hPK_h1_0 : pluckerChunk 168 54 54 26 222 15 27 cML_h1 rIL_h1 783 40 236 0 0 = (806001, 15331566) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 168 54 54 26 222 15 27 cML_h1 rIL_h1 783 40 196 806001 15331566 = (4049308, 110456994) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 168 54 54 26 222 15 27 cML_h1 rIL_h1 783 40 156 4049308 110456994 = (6427688, 264207854) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 168 54 54 26 222 15 27 cML_h1 rIL_h1 783 40 116 6427688 264207854 = (7553418, 380236412) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 168 54 54 26 222 15 27 cML_h1 rIL_h1 783 40 76 7553418 380236412 = (7683583, 397958945) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 168 54 54 26 222 15 27 cML_h1 rIL_h1 783 40 36 7683583 397958945 = (7683583, 397958945) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 168 54 54 26 222 15 27 cML_h1 rIL_h1 783 36 0 7683583 397958945 = (7683583, 397958945) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 168 54 54 26 222 15 = (7683583, 397958945) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 54 + 222 = 40 + 236 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 236 = 40 + 196 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 196 = 40 + 156 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 156 = 40 + 116 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 116 = 40 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 76 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  exact hPK_h1_6
private theorem row_h1_ok : rowCheck win12.lo win12.hi 2 (win12.h1) = true := by
  change rowCheck 2841 2880 2 ⟨124, 168, 54, 54, 26, 15, 159⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win12_ok : windowCheck win12 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
