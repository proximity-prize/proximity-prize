import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win10.o0: S=108, D=147, w=47, t=47, u=21, g=0, A=32388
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
  change rowCheck 2821 2890 1 ⟨108, 147, 47, 47, 21, 0, 32388⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win10.o1: S=121, D=164, w=52, t=52, u=24, g=1, A=231516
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
private theorem row_o1_ok : rowCheck win10.lo win10.hi 1 (win10.ones 1) = true := by
  change rowCheck 2821 2890 1 ⟨121, 164, 52, 52, 24, 1, 231516⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win10.o2: S=133, D=181, w=57, t=57, u=27, g=2, A=69495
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
private theorem row_o2_ok : rowCheck win10.lo win10.hi 1 (win10.ones 2) = true := by
  change rowCheck 2821 2890 1 ⟨133, 181, 57, 57, 27, 2, 69495⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win10.o3: S=144, D=196, w=62, t=62, u=30, g=3, A=203386
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 588, 617, 645, 672, 698, 723, 747, 770, 792, 813, 833, 852, 870, 887, 903, 918, 932, 945, 957, 968, 978, 987, 995, 1002, 1008, 1013, 1017, 1020, 1022]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006]
private theorem hMF_o3 : cFastB 62 62 30 258 62 62 = 1023 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 1023 = 31 := by decide +kernel
private theorem hML_o3 : buildCMid 62 62 30 258 (nmin (196 + 1) 62) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 1023 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 196 62 62 30 = (169818, 19187047, 6813676) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 144 62 62 30 80 117 0 = 797924 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 144 62 62 30 80 37 797924 = 6051222 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 144 62 62 30 37 0 6051222 = 7112192 := by decide +kernel
private theorem hTR_o3 : triRankFastB 144 196 62 62 30 = 7112192 := by
  apply triRankFastB_of_chunk
  rw [show 196 + 1 = 80 + 117 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 117 = 80 + 37 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 196 62 62 30 258 3 31 cML_o3 rIL_o3 1023 40 280 0 0 = (1044001, 7319114) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 196 62 62 30 258 3 31 cML_o3 rIL_o3 1023 40 240 1044001 7319114 = (6307275, 73619223) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 196 62 62 30 258 3 31 cML_o3 rIL_o3 1023 40 200 6307275 73619223 = (11574326, 265100894) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 196 62 62 30 258 3 31 cML_o3 rIL_o3 1023 40 160 11574326 265100894 = (15244146, 538900234) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 196 62 62 30 258 3 31 cML_o3 rIL_o3 1023 40 120 15244146 538900234 = (17277311, 769124094) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 196 62 62 30 258 3 31 cML_o3 rIL_o3 1023 40 80 17277311 769124094 = (17829371, 851132445) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 196 62 62 30 258 3 31 cML_o3 rIL_o3 1023 40 40 17829371 851132445 = (17835386, 852227174) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 196 62 62 30 258 3 31 cML_o3 rIL_o3 1023 40 0 17835386 852227174 = (17835386, 852227174) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 196 62 62 30 258 3 = (17835386, 852227174) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 62 + 258 = 40 + 280 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 280 = 40 + 240 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 240 = 40 + 200 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 200 = 40 + 160 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 160 = 40 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 120 = 40 + 80 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 80 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  exact hPK_o3_7
private theorem row_o3_ok : rowCheck win10.lo win10.hi 1 (win10.ones 3) = true := by
  change rowCheck 2821 2890 1 ⟨144, 196, 62, 62, 30, 3, 203386⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win10.o4: S=155, D=211, w=67, t=67, u=32, g=4, A=85601
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 692, 723, 753, 782, 810, 837, 863, 888, 912, 935, 957, 978, 998, 1017, 1035, 1052, 1068, 1083, 1097, 1110, 1122, 1133, 1143, 1152, 1160, 1167, 1173, 1178, 1182, 1185, 1187]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160]
private theorem hMF_o4 : cFastB 67 67 32 278 67 67 = 1188 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1188 = 34 := by decide +kernel
private theorem hML_o4 : buildCMid 67 67 32 278 (nmin (211 + 1) 67) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1188 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 211 67 67 32 = (212058, 25806132, 9192810) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 155 67 67 32 80 132 0 = 856995 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 155 67 67 32 80 52 856995 = 6883465 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 155 67 67 32 52 0 6883465 = 9547103 := by decide +kernel
private theorem hTR_o4 : triRankFastB 155 211 67 67 32 = 9547103 := by
  apply triRankFastB_of_chunk
  rw [show 211 + 1 = 80 + 132 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 132 = 80 + 52 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 211 67 67 32 278 4 34 cML_o4 rIL_o4 1188 40 305 0 0 = (1127301, 9027261) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 211 67 67 32 278 4 34 cML_o4 rIL_o4 1188 40 265 1127301 9027261 = (7262241, 88067914) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 211 67 67 32 278 4 34 cML_o4 rIL_o4 1188 40 225 7262241 88067914 = (14095964, 320424786) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 211 67 67 32 278 4 34 cML_o4 rIL_o4 1188 40 185 14095964 320424786 = (19110559, 679091448) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 211 67 67 32 278 4 34 cML_o4 rIL_o4 1188 40 145 19110559 679091448 = (22224359, 1023600848) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 211 67 67 32 278 4 34 cML_o4 rIL_o4 1188 40 105 22224359 1023600848 = (23484074, 1209794148) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 211 67 67 32 278 4 34 cML_o4 rIL_o4 1188 40 65 23484074 1209794148 = (23596578, 1230092580) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 211 67 67 32 278 4 34 cML_o4 rIL_o4 1188 40 25 23596578 1230092580 = (23596578, 1230092580) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 211 67 67 32 278 4 34 cML_o4 rIL_o4 1188 25 0 23596578 1230092580 = (23596578, 1230092580) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 211 67 67 32 278 4 = (23596578, 1230092580) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 67 + 278 = 40 + 305 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 305 = 40 + 265 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 265 = 40 + 225 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 225 = 40 + 185 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 185 = 40 + 145 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 145 = 40 + 105 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 105 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  exact hPK_o4_8
private theorem row_o4_ok : rowCheck win10.lo win10.hi 1 (win10.ones 4) = true := by
  change rowCheck 2821 2890 1 ⟨155, 211, 67, 67, 32, 4, 85601⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win10.o5: S=166, D=225, w=72, t=72, u=35, g=5, A=174564
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 738, 773, 807, 840, 872, 903, 933, 962, 990, 1017, 1043, 1068, 1092, 1115, 1137, 1158, 1178, 1197, 1215, 1232, 1248, 1263, 1277, 1290, 1302, 1313, 1323, 1332, 1340, 1347, 1353, 1358, 1362, 1365, 1367]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361]
private theorem hMF_o5 : cFastB 72 72 35 297 72 72 = 1368 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1368 = 36 := by decide +kernel
private theorem hML_o5 : buildCMid 72 72 35 297 (nmin (225 + 1) 72) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1368 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 225 72 72 35 = (259920, 33763494, 12117288) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 166 72 72 35 80 146 0 = 953892 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 166 72 72 35 80 66 953892 = 7681939 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 166 72 72 35 66 0 7681939 = 12583655 := by decide +kernel
private theorem hTR_o5 : triRankFastB 166 225 72 72 35 = 12583655 := by
  apply triRankFastB_of_chunk
  rw [show 225 + 1 = 80 + 146 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 146 = 80 + 66 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 225 72 72 35 297 5 36 cML_o5 rIL_o5 1368 40 329 0 0 = (1204651, 10848619) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 225 72 72 35 297 5 36 cML_o5 rIL_o5 1368 40 289 1204651 10848619 = (8121623, 103184431) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 225 72 72 35 297 5 36 cML_o5 rIL_o5 1368 40 249 8121623 103184431 = (16752238, 377574319) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 225 72 72 35 297 5 36 cML_o5 rIL_o5 1368 40 209 16752238 377574319 = (23344031, 827619780) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 225 72 72 35 297 5 36 cML_o5 rIL_o5 1368 40 169 23344031 827619780 = (27747551, 1301570540) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 225 72 72 35 297 5 36 cML_o5 rIL_o5 1368 40 129 27747551 1301570540 = (29970451, 1625753331) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 225 72 72 35 297 5 36 cML_o5 rIL_o5 1368 40 89 29970451 1625753331 = (30430901, 1708918828) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 225 72 72 35 297 5 36 cML_o5 rIL_o5 1368 40 49 30430901 1708918828 = (30431340, 1709014653) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 225 72 72 35 297 5 36 cML_o5 rIL_o5 1368 40 9 30431340 1709014653 = (30431340, 1709014653) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 225 72 72 35 297 5 36 cML_o5 rIL_o5 1368 9 0 30431340 1709014653 = (30431340, 1709014653) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 225 72 72 35 297 5 = (30431340, 1709014653) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 72 + 297 = 40 + 329 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 329 = 40 + 289 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 289 = 40 + 249 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 249 = 40 + 209 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 209 = 40 + 169 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 169 = 40 + 129 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 129 = 40 + 89 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 89 = 40 + 49 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 49 = 40 + 9 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  exact hPK_o5_9
private theorem row_o5_ok : rowCheck win10.lo win10.hi 1 (win10.ones 5) = true := by
  change rowCheck 2821 2890 1 ⟨166, 225, 72, 72, 35, 5, 174564⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win10.o6: S=175, D=238, w=77, t=77, u=37, g=6, A=407489
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 779, 817, 855, 892, 928, 963, 997, 1030, 1062, 1093, 1123, 1152, 1180, 1207, 1233, 1258, 1282, 1305, 1327, 1348, 1368, 1387, 1405, 1422, 1438, 1453, 1467, 1480, 1492, 1503, 1513, 1522, 1530, 1537, 1543, 1548, 1552, 1555, 1557]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537]
private theorem hMF_o6 : cFastB 77 77 37 315 77 77 = 1558 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1558 = 39 := by decide +kernel
private theorem hML_o6 : buildCMid 77 77 37 315 (nmin (238 + 1) 77) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1558 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 238 77 77 37 = (312379, 42983662, 15567764) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 175 77 77 37 80 159 0 = 1015644 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 175 77 77 37 80 79 1015644 = 8265265 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 175 77 77 37 79 0 8265265 = 15834808 := by decide +kernel
private theorem hTR_o6 : triRankFastB 175 238 77 77 37 = 15834808 := by
  apply triRankFastB_of_chunk
  rw [show 238 + 1 = 80 + 159 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 159 = 80 + 79 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 238 77 77 37 315 6 39 cML_o6 rIL_o6 1558 40 352 0 0 = (1276051, 12765338) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 238 77 77 37 315 6 39 cML_o6 rIL_o6 1558 40 312 1276051 12765338 = (8822767, 118796487) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 238 77 77 37 315 6 39 cML_o6 rIL_o6 1558 40 272 8822767 118796487 = (19440008, 435558970) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 238 77 77 37 315 6 39 cML_o6 rIL_o6 1558 40 232 19440008 435558970 = (27813586, 980091735) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 238 77 77 37 315 6 39 cML_o6 rIL_o6 1558 40 192 27813586 980091735 = (33697986, 1594843555) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 238 77 77 37 315 6 39 cML_o6 rIL_o6 1558 40 152 33697986 1594843555 = (37089842, 2080871450) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 238 77 77 37 315 6 39 cML_o6 rIL_o6 1558 40 112 37089842 2080871450 = (38196752, 2279999087) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 238 77 77 37 315 6 39 cML_o6 rIL_o6 1558 40 72 38196752 2279999087 = (38243657, 2290017103) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 238 77 77 37 315 6 39 cML_o6 rIL_o6 1558 40 32 38243657 2290017103 = (38243657, 2290017103) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 238 77 77 37 315 6 39 cML_o6 rIL_o6 1558 32 0 38243657 2290017103 = (38243657, 2290017103) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 238 77 77 37 315 6 = (38243657, 2290017103) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 77 + 315 = 40 + 352 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 352 = 40 + 312 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 312 = 40 + 272 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 272 = 40 + 232 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 232 = 40 + 192 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 192 = 40 + 152 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 152 = 40 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 112 = 40 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 72 = 40 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  exact hPK_o6_9
private theorem row_o6_ok : rowCheck win10.lo win10.hi 1 (win10.ones 6) = true := by
  change rowCheck 2821 2890 1 ⟨175, 238, 77, 77, 37, 6, 407489⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win10.o7: S=186, D=253, w=81, t=81, u=39, g=7, A=246205
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 860, 900, 940, 979, 1017, 1054, 1090, 1125, 1159, 1192, 1224, 1255, 1285, 1314, 1342, 1369, 1395, 1420, 1444, 1467, 1489, 1510, 1530, 1549, 1567, 1584, 1600, 1615, 1629, 1642, 1654, 1665, 1675, 1684, 1692, 1699, 1705, 1710, 1714, 1717, 1719]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680]
private theorem hMF_o7 : cFastB 81 81 39 334 81 81 = 1720 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1720 = 41 := by decide +kernel
private theorem hML_o7 : buildCMid 81 81 39 334 (nmin (253 + 1) 81) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1720 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 253 81 81 39 = (367220, 53642500, 19263220) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 186 81 81 39 80 174 0 = 1034238 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 186 81 81 39 80 94 1034238 = 8590700 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 186 81 81 39 80 14 8590700 = 19712420 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 186 81 81 39 14 0 19712420 = 19811120 := by decide +kernel
private theorem hTR_o7 : triRankFastB 186 253 81 81 39 = 19811120 := by
  apply triRankFastB_of_chunk
  rw [show 253 + 1 = 80 + 174 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 174 = 80 + 94 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 94 = 80 + 14 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 253 81 81 39 334 7 41 cML_o7 rIL_o7 1720 40 375 0 0 = (1359351, 14955435) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 253 81 81 39 334 7 41 cML_o7 rIL_o7 1720 40 335 1359351 14955435 = (9477191, 136686465) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 253 81 81 39 334 7 41 cML_o7 rIL_o7 1720 40 295 9477191 136686465 = (22172793, 501160571) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 253 81 81 39 334 7 41 cML_o7 rIL_o7 1720 40 255 22172793 501160571 = (32468928, 1148728316) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 253 81 81 39 334 7 41 cML_o7 rIL_o7 1720 40 215 32468928 1148728316 = (40022568, 1921825476) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 253 81 81 39 334 7 41 cML_o7 rIL_o7 1720 40 175 40022568 1921825476 = (44824208, 2601581836) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 253 81 81 39 334 7 41 cML_o7 rIL_o7 1720 40 135 44824208 2601581836 = (46936894, 2980407192) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 253 81 81 39 334 7 41 cML_o7 rIL_o7 1720 40 95 46936894 2980407192 = (47230813, 3043192875) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 253 81 81 39 334 7 41 cML_o7 rIL_o7 1720 40 55 47230813 3043192875 = (47230813, 3043192875) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 253 81 81 39 334 7 41 cML_o7 rIL_o7 1720 40 15 47230813 3043192875 = (47230813, 3043192875) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 253 81 81 39 334 7 41 cML_o7 rIL_o7 1720 15 0 47230813 3043192875 = (47230813, 3043192875) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 253 81 81 39 334 7 = (47230813, 3043192875) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 81 + 334 = 40 + 375 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 375 = 40 + 335 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 335 = 40 + 295 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 295 = 40 + 255 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 255 = 40 + 215 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 215 = 40 + 175 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 175 = 40 + 135 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 135 = 40 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 95 = 40 + 55 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 55 = 40 + 15 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  exact hPK_o7_10
private theorem row_o7_ok : rowCheck win10.lo win10.hi 1 (win10.ones 7) = true := by
  change rowCheck 2821 2890 1 ⟨186, 253, 81, 81, 39, 7, 246205⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win10.o8: S=196, D=266, w=86, t=86, u=42, g=8, A=222727
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 989, 1032, 1074, 1115, 1155, 1194, 1232, 1269, 1305, 1340, 1374, 1407, 1439, 1470, 1500, 1529, 1557, 1584, 1610, 1635, 1659, 1682, 1704, 1725, 1745, 1764, 1782, 1799, 1815, 1830, 1844, 1857, 1869, 1880, 1890, 1899, 1907, 1914, 1920, 1925, 1929, 1932, 1934]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917]
private theorem hMF_o8 : cFastB 86 86 42 352 86 86 = 1935 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1935 = 43 := by decide +kernel
private theorem hML_o8 : buildCMid 86 86 42 352 (nmin (266 + 1) 86) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1935 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 266 86 86 42 = (433440, 66654300, 24149144) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 196 86 86 42 80 187 0 = 1138761 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 196 86 86 42 80 107 1138761 = 9308354 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 196 86 86 42 80 27 9308354 = 24022163 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 196 86 86 42 27 0 24022163 = 24667094 := by decide +kernel
private theorem hTR_o8 : triRankFastB 196 266 86 86 42 = 24667094 := by
  apply triRankFastB_of_chunk
  rw [show 266 + 1 = 80 + 187 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 187 = 80 + 107 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 107 = 80 + 27 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 266 86 86 42 352 8 43 cML_o8 rIL_o8 1935 40 398 0 0 = (1430751, 17169654) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 266 86 86 42 352 8 43 cML_o8 rIL_o8 1935 40 358 1430751 17169654 = (10018391, 154443524) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 266 86 86 42 352 8 43 cML_o8 rIL_o8 1935 40 318 10018391 154443524 = (25080901, 566146558) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 266 86 86 42 352 8 43 cML_o8 rIL_o8 1935 40 278 25080901 566146558 = (37735875, 1321506780) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 266 86 86 42 352 8 43 cML_o8 rIL_o8 1935 40 238 37735875 1321506780 = (47321535, 2270075520) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 266 86 86 42 352 8 43 cML_o8 rIL_o8 1935 40 198 47321535 2270075520 = (53811195, 3168153060) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 266 86 86 42 352 8 43 cML_o8 rIL_o8 1935 40 158 53811195 3168153060 = (57218131, 3770688266) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 266 86 86 42 352 8 43 cML_o8 rIL_o8 1935 40 118 57218131 3770688266 = (58084981, 3955437938) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 266 86 86 42 352 8 43 cML_o8 rIL_o8 1935 40 78 58084981 3955437938 = (58095774, 3958129062) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 266 86 86 42 352 8 43 cML_o8 rIL_o8 1935 40 38 58095774 3958129062 = (58095774, 3958129062) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 266 86 86 42 352 8 43 cML_o8 rIL_o8 1935 38 0 58095774 3958129062 = (58095774, 3958129062) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 266 86 86 42 352 8 = (58095774, 3958129062) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 86 + 352 = 40 + 398 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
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
private theorem row_o8_ok : rowCheck win10.lo win10.hi 1 (win10.ones 8) = true := by
  change rowCheck 2821 2890 1 ⟨196, 266, 86, 86, 42, 8, 222727⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win10.o9: S=151, D=205, w=66, t=66, u=31, g=1, A=794
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 624, 656, 687, 717, 746, 774, 801, 827, 852, 876, 899, 921, 942, 962, 981, 999, 1016, 1032, 1047, 1061, 1074, 1086, 1097, 1107, 1116, 1124, 1131, 1137, 1142, 1146, 1149, 1151]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119]
private theorem hMF_o9 : cFastB 66 66 31 271 66 66 = 1152 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1152 = 33 := by decide +kernel
private theorem hML_o9 : buildCMid 66 66 31 271 (nmin (205 + 1) 66) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1152 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 205 66 66 31 = (199296, 23604960, 8499440) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 151 66 66 31 80 126 0 = 883101 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 151 66 66 31 80 46 883101 = 6810226 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 151 66 66 31 46 0 6810226 = 8753187 := by decide +kernel
private theorem hTR_o9 : triRankFastB 151 205 66 66 31 = 8753187 := by
  apply triRankFastB_of_chunk
  rw [show 205 + 1 = 80 + 126 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 126 = 80 + 46 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 205 66 66 31 271 1 33 cML_o9 rIL_o9 1152 40 297 0 0 = (1109451, 5556591) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 205 66 66 31 271 1 33 cML_o9 rIL_o9 1152 40 257 1109451 5556591 = (7069951, 63883056) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 205 66 66 31 271 1 33 cML_o9 rIL_o9 1152 40 217 7069951 63883056 = (13688325, 254321711) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 205 66 66 31 271 1 33 cML_o9 rIL_o9 1152 40 177 13688325 254321711 = (18592408, 573316410) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 205 66 66 31 271 1 33 cML_o9 rIL_o9 1152 40 137 18592408 573316410 = (21653528, 892032570) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 205 66 66 31 271 1 33 cML_o9 rIL_o9 1152 40 97 21653528 892032570 = (22917519, 1070565462) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 205 66 66 31 271 1 33 cML_o9 rIL_o9 1152 40 57 22917519 1070565462 = (23040488, 1091926365) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 205 66 66 31 271 1 33 cML_o9 rIL_o9 1152 40 17 23040488 1091926365 = (23040488, 1091926365) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 205 66 66 31 271 1 33 cML_o9 rIL_o9 1152 17 0 23040488 1091926365 = (23040488, 1091926365) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 205 66 66 31 271 1 = (23040488, 1091926365) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 66 + 271 = 40 + 297 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 297 = 40 + 257 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 257 = 40 + 217 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 217 = 40 + 177 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 177 = 40 + 137 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 137 = 40 + 97 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 97 = 40 + 57 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 57 = 40 + 17 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  exact hPK_o9_8
private theorem row_o9_ok : rowCheck win10.lo win10.hi 1 (win10.ones 9) = true := by
  change rowCheck 2821 2890 1 ⟨151, 205, 66, 66, 31, 1, 794⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win10.h0: S=38, D=52, w=16, t=16, u=8, g=1, A=75
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 53, 60, 66, 71, 75, 78, 80]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78]
private theorem hMF_h0 : cFastB 16 16 8 68 16 16 = 81 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 81 = 9 := by decide +kernel
private theorem hML_h0 : buildCMid 16 16 8 68 (nmin (52 + 1) 16) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 81 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 52 16 16 8 = (3645, 108810, 37260) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 38 16 16 8 53 0 0 = 40904 := by decide +kernel
private theorem hTR_h0 : triRankFastB 38 52 16 16 8 = 40904 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 52 16 16 8 68 1 9 cML_h0 rIL_h0 81 40 44 0 0 = (82230, 784239) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 52 16 16 8 68 1 9 cML_h0 rIL_h0 81 40 4 82230 784239 = (100058, 1348172) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 52 16 16 8 68 1 9 cML_h0 rIL_h0 81 4 0 100058 1348172 = (100058, 1348172) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 52 16 16 8 68 1 = (100058, 1348172) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 16 + 68 = 40 + 44 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 44 = 40 + 4 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  exact hPK_h0_2
private theorem row_h0_ok : rowCheck win10.lo win10.hi 2 (win10.h0) = true := by
  change rowCheck 2821 2890 2 ⟨38, 52, 16, 16, 8, 1, 75⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win10.h1: S=123, D=167, w=54, t=54, u=26, g=15, A=159
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 458, 483, 507, 530, 552, 573, 593, 612, 630, 647, 663, 678, 692, 705, 717, 728, 738, 747, 755, 762, 768, 773, 777, 780, 782]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510, 540, 570, 601, 632, 664, 696, 729, 762]
private theorem hMF_h1 : cFastB 54 54 26 221 54 54 = 783 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 783 = 27 := by decide +kernel
private theorem hML_h1 : buildCMid 54 54 26 221 (nmin (167 + 1) 54) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 15 783 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 167 54 54 26 = (110403, 10657935, 3851892) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 123 54 54 26 80 88 0 = 746046 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 123 54 54 26 80 8 746046 = 3937845 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 123 54 54 26 8 0 3937845 = 3951975 := by decide +kernel
private theorem hTR_h1 : triRankFastB 123 167 54 54 26 = 3951975 := by
  apply triRankFastB_of_chunk
  rw [show 167 + 1 = 80 + 88 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  rw [show 88 = 80 + 8 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_1]
  exact hTR_h1_2
private theorem hPK_h1_0 : pluckerChunk 167 54 54 26 221 15 27 cML_h1 rIL_h1 783 40 235 0 0 = (800051, 15218677) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 167 54 54 26 221 15 27 cML_h1 rIL_h1 783 40 195 800051 15218677 = (4014712, 109491358) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 167 54 54 26 221 15 27 cML_h1 rIL_h1 783 40 155 4014712 109491358 = (6361772, 261173158) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 167 54 54 26 221 15 27 cML_h1 rIL_h1 783 40 115 6361772 261173158 = (7456288, 373892211) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 167 54 54 26 221 15 27 cML_h1 rIL_h1 783 40 75 7456288 373892211 = (7574259, 389934185) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 167 54 54 26 221 15 27 cML_h1 rIL_h1 783 40 35 7574259 389934185 = (7574259, 389934185) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 167 54 54 26 221 15 27 cML_h1 rIL_h1 783 35 0 7574259 389934185 = (7574259, 389934185) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 167 54 54 26 221 15 = (7574259, 389934185) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 54 + 221 = 40 + 235 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 235 = 40 + 195 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 195 = 40 + 155 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 155 = 40 + 115 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 115 = 40 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 75 = 40 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  exact hPK_h1_6
private theorem row_h1_ok : rowCheck win10.lo win10.hi 2 (win10.h1) = true := by
  change rowCheck 2821 2890 2 ⟨123, 167, 54, 54, 26, 15, 159⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win10_ok : windowCheck win10 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
