import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win7.o0: S=114, D=155, w=49, t=49, u=22, g=0, A=14113
private def cML_o0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 413, 434, 454, 473, 491, 508, 524, 539, 553, 566, 578, 589, 599, 608, 616, 623, 629, 634, 638, 641, 643]
private def rIL_o0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342, 361, 380, 400, 420, 441, 462, 484, 506, 529, 552, 576, 600, 625]
private theorem hMF_o0 : cFastB 49 49 22 204 49 49 = 644 := by decide +kernel
private theorem hsB_o0 : Nat.sqrt 644 = 25 := by decide +kernel
private theorem hML_o0 : buildCMid 49 49 22 204 (nmin (155 + 1) 49) 0 = cML_o0 := by decide +kernel
private theorem hRL_o0 : buildRInf 0 644 200 1 = rIL_o0 := by decide +kernel
private theorem hTS_o0 : triStatsFast 155 49 49 22 = (84686, 7565390, 2669840) := by decide +kernel
private theorem hTR_o0_0 : triRankChunk 114 49 49 22 80 76 0 = 650884 := by decide +kernel
private theorem hTR_o0_1 : triRankChunk 114 49 49 22 76 0 650884 = 2817303 := by decide +kernel
private theorem hTR_o0 : triRankFastB 114 155 49 49 22 = 2817303 := by
  apply triRankFastB_of_chunk
  rw [show 155 + 1 = 80 + 76 by decide, triRankChunk_add, Nat.zero_add, hTR_o0_0]
  exact hTR_o0_1
private theorem hPK_o0_0 : pluckerChunk 155 49 49 22 204 0 25 cML_o0 rIL_o0 644 40 213 0 0 = (817901, 3288829) := by decide +kernel
private theorem hPK_o0_1 : pluckerChunk 155 49 49 22 204 0 25 cML_o0 rIL_o0 644 40 173 817901 3288829 = (3776075, 39281205) := by decide +kernel
private theorem hPK_o0_2 : pluckerChunk 155 49 49 22 204 0 25 cML_o0 rIL_o0 644 40 133 3776075 39281205 = (6036310, 134432268) := by decide +kernel
private theorem hPK_o0_3 : pluckerChunk 155 49 49 22 204 0 25 cML_o0 rIL_o0 644 40 93 6036310 134432268 = (7268854, 233670324) := by decide +kernel
private theorem hPK_o0_4 : pluckerChunk 155 49 49 22 204 0 25 cML_o0 rIL_o0 644 40 53 7268854 233670324 = (7564054, 267537179) := by decide +kernel
private theorem hPK_o0_5 : pluckerChunk 155 49 49 22 204 0 25 cML_o0 rIL_o0 644 40 13 7564054 267537179 = (7564490, 267601918) := by decide +kernel
private theorem hPK_o0_6 : pluckerChunk 155 49 49 22 204 0 25 cML_o0 rIL_o0 644 13 0 7564490 267601918 = (7564490, 267601918) := by decide +kernel
private theorem hPK_o0 : pluckerUGFast 155 49 49 22 204 0 = (7564490, 267601918) := by
  apply pluckerUGFast_of_chunk hMF_o0 hsB_o0 hML_o0 hRL_o0
  rw [show 49 + 204 = 40 + 213 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_0]
  rw [show 213 = 40 + 173 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_1]
  rw [show 173 = 40 + 133 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_2]
  rw [show 133 = 40 + 93 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_3]
  rw [show 93 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_4]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_5]
  exact hPK_o0_6
private theorem row_o0_ok : rowCheck win7.lo win7.hi 1 (win7.ones 0) = true := by
  change rowCheck 1781 1940 1 ⟨114, 155, 49, 49, 22, 0, 14113⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win7.o1: S=122, D=166, w=53, t=53, u=24, g=1, A=22721
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 474, 497, 519, 540, 560, 579, 597, 614, 630, 645, 659, 672, 684, 695, 705, 714, 722, 729, 735, 740, 744, 747, 749]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726]
private theorem hMF_o1 : cFastB 53 53 24 219 53 53 = 750 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 750 = 27 := by decide +kernel
private theorem hML_o1 : buildCMid 53 53 24 219 (nmin (166 + 1) 53) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 750 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 166 53 53 24 = (105375, 10094750, 3596450) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 122 53 53 24 80 87 0 = 706242 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 122 53 53 24 80 7 706242 = 3729346 := by decide +kernel
private theorem hTR_o1_2 : triRankChunk 122 53 53 24 7 0 3729346 = 3739216 := by decide +kernel
private theorem hTR_o1 : triRankFastB 122 166 53 53 24 = 3739216 := by
  apply triRankFastB_of_chunk
  rw [show 166 + 1 = 80 + 87 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  rw [show 87 = 80 + 7 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_1]
  exact hTR_o1_2
private theorem hPK_o1_0 : pluckerChunk 166 53 53 24 219 1 27 cML_o1 rIL_o1 750 40 232 0 0 = (877401, 4402620) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 166 53 53 24 219 1 27 cML_o1 rIL_o1 750 40 192 877401 4402620 = (4459340, 48535410) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 166 53 53 24 219 1 27 cML_o1 rIL_o1 750 40 152 4459340 48535410 = (7414106, 168410380) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 166 53 53 24 219 1 27 cML_o1 rIL_o1 750 40 112 7414106 168410380 = (9176066, 307937640) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 166 53 53 24 219 1 27 cML_o1 rIL_o1 750 40 72 9176066 307937640 = (9779455, 377525677) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 166 53 53 24 219 1 27 cML_o1 rIL_o1 750 40 32 9779455 377525677 = (9799735, 380500186) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 166 53 53 24 219 1 27 cML_o1 rIL_o1 750 32 0 9799735 380500186 = (9799735, 380500186) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 166 53 53 24 219 1 = (9799735, 380500186) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 53 + 219 = 40 + 232 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 232 = 40 + 192 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 192 = 40 + 152 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 152 = 40 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 112 = 40 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 72 = 40 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win7.lo win7.hi 1 (win7.ones 1) = true := by
  change rowCheck 1781 1940 1 ⟨122, 166, 53, 53, 24, 1, 22721⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win7.o2: S=131, D=178, w=57, t=57, u=25, g=2, A=38821
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 533, 558, 582, 605, 627, 648, 668, 687, 705, 722, 738, 753, 767, 780, 792, 803, 813, 822, 830, 837, 843, 848, 852, 855, 857]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832]
private theorem hMF_o2 : cFastB 57 57 25 235 57 57 = 858 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 858 = 29 := by decide +kernel
private theorem hML_o2 : buildCMid 57 57 25 235 (nmin (178 + 1) 57) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 858 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 178 57 57 25 = (129129, 13269542, 4728022) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 131 57 57 25 80 99 0 = 756616 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 131 57 57 25 80 19 756616 = 4768284 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 131 57 57 25 19 0 4768284 = 4924559 := by decide +kernel
private theorem hTR_o2 : triRankFastB 131 178 57 57 25 = 4924559 := by
  apply triRankFastB_of_chunk
  rw [show 178 + 1 = 80 + 99 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 99 = 80 + 19 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 178 57 57 25 235 2 29 cML_o2 rIL_o2 858 40 252 0 0 = (942851, 5670950) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 178 57 57 25 235 2 29 cML_o2 rIL_o2 858 40 212 942851 5670950 = (5182987, 59113684) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 178 57 57 25 235 2 29 cML_o2 rIL_o2 858 40 172 5182987 59113684 = (8964013, 207051973) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 178 57 57 25 235 2 29 cML_o2 rIL_o2 858 40 132 8964013 207051973 = (11388213, 395490193) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 178 57 57 25 235 2 29 cML_o2 rIL_o2 858 40 92 11388213 395490193 = (12451494, 517986574) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 178 57 57 25 235 2 29 cML_o2 rIL_o2 858 40 52 12451494 517986574 = (12565879, 534836129) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 178 57 57 25 235 2 29 cML_o2 rIL_o2 858 40 12 12565879 534836129 = (12565879, 534836129) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 178 57 57 25 235 2 29 cML_o2 rIL_o2 858 12 0 12565879 534836129 = (12565879, 534836129) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 178 57 57 25 235 2 = (12565879, 534836129) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 57 + 235 = 40 + 252 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 252 = 40 + 212 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 212 = 40 + 172 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 172 = 40 + 132 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 132 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  exact hPK_o2_7
private theorem row_o2_ok : rowCheck win7.lo win7.hi 1 (win7.ones 2) = true := by
  change rowCheck 1781 1940 1 ⟨131, 178, 57, 57, 25, 2, 38821⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win7.o3: S=139, D=189, w=60, t=60, u=27, g=3, A=29252
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 601, 627, 652, 676, 699, 721, 742, 762, 781, 799, 816, 832, 847, 861, 874, 886, 897, 907, 916, 924, 931, 937, 942, 946, 949, 951]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943]
private theorem hMF_o3 : cFastB 60 60 27 249 60 60 = 952 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 952 = 30 := by decide +kernel
private theorem hML_o3 : buildCMid 60 60 27 249 (nmin (189 + 1) 60) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 952 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 189 60 60 27 = (152320, 16602166, 5887532) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 139 60 60 27 80 110 0 = 779068 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 139 60 60 27 80 30 779068 = 5583340 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 139 60 60 27 30 0 5583340 = 6164459 := by decide +kernel
private theorem hTR_o3 : triRankFastB 139 189 60 60 27 = 6164459 := by
  apply triRankFastB_of_chunk
  rw [show 189 + 1 = 80 + 110 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 110 = 80 + 30 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 189 60 60 27 249 3 30 cML_o3 rIL_o3 952 40 269 0 0 = (1002351, 7028691) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 189 60 60 27 249 3 30 cML_o3 rIL_o3 952 40 229 1002351 7028691 = (5833600, 70200621) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 189 60 60 27 249 3 30 cML_o3 rIL_o3 952 40 189 5833600 70200621 = (10424164, 246511634) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 189 60 60 27 249 3 30 cML_o3 rIL_o3 952 40 149 10424164 246511634 = (13516644, 484453274) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 189 60 60 27 249 3 30 cML_o3 rIL_o3 952 40 109 13516644 484453274 = (15087830, 665417392) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 189 60 60 27 249 3 30 cML_o3 rIL_o3 952 40 69 15087830 665417392 = (15392720, 710861538) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 189 60 60 27 249 3 30 cML_o3 rIL_o3 952 40 29 15392720 710861538 = (15392729, 710863226) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 189 60 60 27 249 3 30 cML_o3 rIL_o3 952 29 0 15392729 710863226 = (15392729, 710863226) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 189 60 60 27 249 3 = (15392729, 710863226) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 60 + 249 = 40 + 269 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 269 = 40 + 229 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 229 = 40 + 189 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 189 = 40 + 149 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 149 = 40 + 109 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 109 = 40 + 69 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 69 = 40 + 29 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  exact hPK_o3_7
private theorem row_o3_ok : rowCheck win7.lo win7.hi 1 (win7.ones 3) = true := by
  change rowCheck 1781 1940 1 ⟨139, 189, 60, 60, 27, 3, 29252⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win7.o4: S=146, D=198, w=64, t=64, u=29, g=4, A=30510
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 674, 702, 729, 755, 780, 804, 827, 849, 870, 890, 909, 927, 944, 960, 975, 989, 1002, 1014, 1025, 1035, 1044, 1052, 1059, 1065, 1070, 1074, 1077, 1079]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059]
private theorem hMF_o4 : cFastB 64 64 29 262 64 64 = 1080 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1080 = 32 := by decide +kernel
private theorem hML_o4 : buildCMid 64 64 29 262 (nmin (198 + 1) 64) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1080 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 198 64 64 29 = (180360, 20642670, 7438615) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 146 64 64 29 80 119 0 = 866779 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 146 64 64 29 80 39 866779 = 6433685 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 146 64 64 29 39 0 6433685 = 7667000 := by decide +kernel
private theorem hTR_o4 : triRankFastB 146 198 64 64 29 = 7667000 := by
  apply triRankFastB_of_chunk
  rw [show 198 + 1 = 80 + 119 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 119 = 80 + 39 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 198 64 64 29 262 4 32 cML_o4 rIL_o4 1080 40 286 0 0 = (1049951, 8410554) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 198 64 64 29 262 4 32 cML_o4 rIL_o4 1080 40 246 1049951 8410554 = (6480599, 81248974) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 198 64 64 29 262 4 32 cML_o4 rIL_o4 1080 40 206 6480599 81248974 = (12070024, 286646202) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 198 64 64 29 262 4 32 cML_o4 rIL_o4 1080 40 166 12070024 286646202 = (15977744, 579319362) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 198 64 64 29 262 4 32 cML_o4 rIL_o4 1080 40 126 15977744 579319362 = (18157545, 826925218) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 198 64 64 29 262 4 32 cML_o4 rIL_o4 1080 40 86 18157545 826925218 = (18765615, 917639017) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 198 64 64 29 262 4 32 cML_o4 rIL_o4 1080 40 46 18765615 917639017 = (18773966, 919164503) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 198 64 64 29 262 4 32 cML_o4 rIL_o4 1080 40 6 18773966 919164503 = (18773966, 919164503) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 198 64 64 29 262 4 32 cML_o4 rIL_o4 1080 6 0 18773966 919164503 = (18773966, 919164503) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 198 64 64 29 262 4 = (18773966, 919164503) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 64 + 262 = 40 + 286 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 286 = 40 + 246 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 246 = 40 + 206 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 206 = 40 + 166 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 166 = 40 + 126 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 126 = 40 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 86 = 40 + 46 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 46 = 40 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  exact hPK_o4_8
private theorem row_o4_ok : rowCheck win7.lo win7.hi 1 (win7.ones 4) = true := by
  change rowCheck 1781 1940 1 ⟨146, 198, 64, 64, 29, 4, 30510⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win7.o5: S=154, D=209, w=67, t=67, u=30, g=5, A=30672
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 682, 713, 743, 772, 800, 827, 853, 878, 902, 925, 947, 968, 988, 1007, 1025, 1042, 1058, 1073, 1087, 1100, 1112, 1123, 1133, 1142, 1150, 1157, 1163, 1168, 1172, 1175, 1177]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145]
private theorem hMF_o5 : cFastB 67 67 30 276 67 67 = 1178 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1178 = 34 := by decide +kernel
private theorem hML_o5 : buildCMid 67 67 30 276 (nmin (209 + 1) 67) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1178 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 209 67 67 30 = (207917, 25091989, 8972640) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 154 67 67 30 80 130 0 = 882395 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 154 67 67 30 80 50 882395 = 6917924 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 154 67 67 30 50 0 6917924 = 9324293 := by decide +kernel
private theorem hTR_o5 : triRankFastB 154 209 67 67 30 = 9324293 := by
  apply triRankFastB_of_chunk
  rw [show 209 + 1 = 80 + 130 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 130 = 80 + 50 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 209 67 67 30 276 5 34 cML_o5 rIL_o5 1178 40 303 0 0 = (1109451, 9994395) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 209 67 67 30 276 5 34 cML_o5 rIL_o5 1178 40 263 1109451 9994395 = (7106034, 94052324) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 209 67 67 30 276 5 34 cML_o5 rIL_o5 1178 40 223 7106034 94052324 = (13687604, 331664448) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 209 67 67 30 276 5 34 cML_o5 rIL_o5 1178 40 183 13687604 331664448 = (18449804, 684015268) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 209 67 67 30 276 5 34 cML_o5 rIL_o5 1178 40 143 18449804 684015268 = (21327204, 1009282888) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 209 67 67 30 276 5 34 cML_o5 rIL_o5 1178 40 103 21327204 1009282888 = (22388820, 1168435455) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 209 67 67 30 276 5 34 cML_o5 rIL_o5 1178 40 63 22388820 1168435455 = (22453368, 1180219413) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 209 67 67 30 276 5 34 cML_o5 rIL_o5 1178 40 23 22453368 1180219413 = (22453368, 1180219413) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 209 67 67 30 276 5 34 cML_o5 rIL_o5 1178 23 0 22453368 1180219413 = (22453368, 1180219413) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 209 67 67 30 276 5 = (22453368, 1180219413) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 67 + 276 = 40 + 303 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 303 = 40 + 263 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 263 = 40 + 223 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 223 = 40 + 183 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 183 = 40 + 143 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 143 = 40 + 103 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 103 = 40 + 63 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 63 = 40 + 23 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  exact hPK_o5_8
private theorem row_o5_ok : rowCheck win7.lo win7.hi 1 (win7.ones 5) = true := by
  change rowCheck 1781 1940 1 ⟨154, 209, 67, 67, 30, 5, 30672⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win7.o6: S=161, D=219, w=70, t=70, u=32, g=6, A=19237
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 726, 759, 791, 822, 852, 881, 909, 936, 962, 987, 1011, 1034, 1056, 1077, 1097, 1116, 1134, 1151, 1167, 1182, 1196, 1209, 1221, 1232, 1242, 1251, 1259, 1266, 1272, 1277, 1281, 1284, 1286]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269]
private theorem hMF_o6 : cFastB 70 70 32 289 70 70 = 1287 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1287 = 35 := by decide +kernel
private theorem hML_o6 : buildCMid 70 70 32 289 (nmin (219 + 1) 70) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1287 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 219 70 70 32 = (238095, 30098211, 10756097) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 161 70 70 32 80 140 0 = 901770 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 161 70 70 32 80 60 901770 = 7301223 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 161 70 70 32 60 0 7301223 = 11130752 := by decide +kernel
private theorem hTR_o6 : triRankFastB 161 219 70 70 32 = 11130752 := by
  apply triRankFastB_of_chunk
  rw [show 219 + 1 = 80 + 140 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 140 = 80 + 60 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 219 70 70 32 289 6 35 cML_o6 rIL_o6 1287 40 319 0 0 = (1163001, 11637897) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 219 70 70 32 289 6 35 cML_o6 rIL_o6 1287 40 279 1163001 11637897 = (7691714, 107169534) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 219 70 70 32 289 6 35 cML_o6 rIL_o6 1287 40 239 7691714 107169534 = (15367171, 378155461) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 219 70 70 32 289 6 35 cML_o6 rIL_o6 1287 40 199 15367171 378155461 = (21074536, 793842673) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 219 70 70 32 289 6 35 cML_o6 rIL_o6 1287 40 159 21074536 793842673 = (24722716, 1202798833) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 219 70 70 32 289 6 35 cML_o6 rIL_o6 1287 40 119 24722716 1202798833 = (26337596, 1444714669) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 219 70 70 32 289 6 35 cML_o6 rIL_o6 1287 40 79 26337596 1444714669 = (26541358, 1482051965) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 219 70 70 32 289 6 35 cML_o6 rIL_o6 1287 40 39 26541358 1482051965 = (26541358, 1482051965) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 219 70 70 32 289 6 35 cML_o6 rIL_o6 1287 39 0 26541358 1482051965 = (26541358, 1482051965) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 219 70 70 32 289 6 = (26541358, 1482051965) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 70 + 289 = 40 + 319 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 319 = 40 + 279 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 279 = 40 + 239 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 239 = 40 + 199 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 199 = 40 + 159 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 159 = 40 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 119 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  exact hPK_o6_8
private theorem row_o6_ok : rowCheck win7.lo win7.hi 1 (win7.ones 6) = true := by
  change rowCheck 1781 1940 1 ⟨161, 219, 70, 70, 32, 6, 19237⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win7.o7: S=168, D=228, w=73, t=73, u=33, g=7, A=41834
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 663, 697, 731, 765, 799, 833, 866, 898, 929, 959, 988, 1016, 1043, 1069, 1094, 1118, 1141, 1163, 1184, 1204, 1223, 1241, 1258, 1274, 1289, 1303, 1316, 1328, 1339, 1349, 1358, 1366, 1373, 1379, 1384, 1388, 1391, 1393]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360]
private theorem hMF_o7 : cFastB 73 73 33 301 73 73 = 1394 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1394 = 37 := by decide +kernel
private theorem hML_o7 : buildCMid 73 73 33 301 (nmin (228 + 1) 73) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1394 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 228 73 73 33 = (268345, 35323960, 12633040) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 168 73 73 33 80 149 0 = 950720 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 168 73 73 33 80 69 950720 = 7713485 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 168 73 73 33 69 0 7713485 = 13124170 := by decide +kernel
private theorem hTR_o7 : triRankFastB 168 228 73 73 33 = 13124170 := by
  apply triRankFastB_of_chunk
  rw [show 228 + 1 = 80 + 149 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 149 = 80 + 69 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  exact hTR_o7_2
private theorem hPK_o7_0 : pluckerChunk 228 73 73 33 301 7 37 cML_o7 rIL_o7 1394 40 334 0 0 = (1210601, 13323210) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 228 73 73 33 301 7 37 cML_o7 rIL_o7 1394 40 294 1210601 13323210 = (8189671, 120427530) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 228 73 73 33 301 7 37 cML_o7 rIL_o7 1394 40 254 8189671 120427530 = (16966453, 424241302) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 228 73 73 33 301 7 37 cML_o7 rIL_o7 1394 40 214 16966453 424241302 = (23635287, 902572272) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 228 73 73 33 301 7 37 cML_o7 rIL_o7 1394 40 174 23635287 902572272 = (28073847, 1395838812) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 228 73 73 33 301 7 37 cML_o7 rIL_o7 1394 40 134 28073847 1395838812 = (30289437, 1726892038) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 228 73 73 33 301 7 37 cML_o7 rIL_o7 1394 40 94 30289437 1726892038 = (30724277, 1807030145) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 228 73 73 33 301 7 37 cML_o7 rIL_o7 1394 40 54 30724277 1807030145 = (30724417, 1807061398) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 228 73 73 33 301 7 37 cML_o7 rIL_o7 1394 40 14 30724417 1807061398 = (30724417, 1807061398) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 228 73 73 33 301 7 37 cML_o7 rIL_o7 1394 14 0 30724417 1807061398 = (30724417, 1807061398) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 228 73 73 33 301 7 = (30724417, 1807061398) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 73 + 301 = 40 + 334 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 334 = 40 + 294 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 294 = 40 + 254 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 254 = 40 + 214 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 214 = 40 + 174 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 174 = 40 + 134 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 134 = 40 + 94 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 94 = 40 + 54 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 54 = 40 + 14 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  exact hPK_o7_9
private theorem row_o7_ok : rowCheck win7.lo win7.hi 1 (win7.ones 7) = true := by
  change rowCheck 1781 1940 1 ⟨168, 228, 73, 73, 33, 7, 41834⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win7.o8: S=175, D=238, w=76, t=76, u=34, g=8, A=37673
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 735, 770, 805, 840, 875, 910, 944, 977, 1009, 1040, 1070, 1099, 1127, 1154, 1180, 1205, 1229, 1252, 1274, 1295, 1315, 1334, 1352, 1369, 1385, 1400, 1414, 1427, 1439, 1450, 1460, 1469, 1477, 1484, 1490, 1495, 1499, 1502, 1504]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492]
private theorem hMF_o8 : cFastB 76 76 34 314 76 76 = 1505 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1505 = 38 := by decide +kernel
private theorem hML_o8 : buildCMid 76 76 34 314 (nmin (238 + 1) 76) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1505 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 238 76 76 34 = (302505, 41553050, 14817355) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 175 76 76 34 80 159 0 = 963505 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 175 76 76 34 80 79 963505 = 7959315 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 175 76 76 34 79 0 7959315 = 15371440 := by decide +kernel
private theorem hTR_o8 : triRankFastB 175 238 76 76 34 = 15371440 := by
  apply triRankFastB_of_chunk
  rw [show 238 + 1 = 80 + 159 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 159 = 80 + 79 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  exact hTR_o8_2
private theorem hPK_o8_0 : pluckerChunk 238 76 76 34 314 8 38 cML_o8 rIL_o8 1505 40 350 0 0 = (1264151, 15174962) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 238 76 76 34 314 8 38 cML_o8 rIL_o8 1505 40 310 1264151 15174962 = (8693056, 135070400) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 238 76 76 34 314 8 38 cML_o8 rIL_o8 1505 40 270 8693056 135070400 = (18728297, 475584437) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 238 76 76 34 314 8 38 cML_o8 rIL_o8 1505 40 230 18728297 475584437 = (26516568, 1025237032) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 238 76 76 34 314 8 38 cML_o8 rIL_o8 1505 40 190 26516568 1025237032 = (31897428, 1617603272) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 238 76 76 34 314 8 38 cML_o8 rIL_o8 1505 40 150 31897428 1617603272 = (34870913, 2060217020) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 238 76 76 34 314 8 38 cML_o8 rIL_o8 1505 40 110 34870913 2060217020 = (35702363, 2214161816) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 238 76 76 34 314 8 38 cML_o8 rIL_o8 1505 40 70 35702363 2214161816 = (35717525, 2217495401) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 238 76 76 34 314 8 38 cML_o8 rIL_o8 1505 40 30 35717525 2217495401 = (35717525, 2217495401) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 238 76 76 34 314 8 38 cML_o8 rIL_o8 1505 30 0 35717525 2217495401 = (35717525, 2217495401) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 238 76 76 34 314 8 = (35717525, 2217495401) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 76 + 314 = 40 + 350 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 350 = 40 + 310 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 310 = 40 + 270 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 270 = 40 + 230 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 230 = 40 + 190 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 190 = 40 + 150 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 150 = 40 + 110 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 110 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  exact hPK_o8_9
private theorem row_o8_ok : rowCheck win7.lo win7.hi 1 (win7.ones 8) = true := by
  change rowCheck 1781 1940 1 ⟨175, 238, 76, 76, 34, 8, 37673⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win7.o9: S=141, D=192, w=61, t=61, u=28, g=1, A=795
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 608, 635, 661, 686, 710, 733, 755, 776, 796, 815, 833, 850, 866, 881, 895, 908, 920, 931, 941, 950, 958, 965, 971, 976, 980, 983, 985]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958]
private theorem hMF_o9 : cFastB 61 61 28 253 61 61 = 986 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 986 = 31 := by decide +kernel
private theorem hML_o9 : buildCMid 61 61 28 253 (nmin (192 + 1) 61) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 986 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 192 61 61 28 = (160225, 17743070, 6306340) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 141 61 61 28 80 113 0 = 787539 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 141 61 61 28 80 33 787539 = 5799305 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 141 61 61 28 33 0 5799305 = 6562875 := by decide +kernel
private theorem hTR_o9 : triRankFastB 141 192 61 61 28 = 6562875 := by
  apply triRankFastB_of_chunk
  rw [show 192 + 1 = 80 + 113 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 113 = 80 + 33 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 192 61 61 28 253 1 31 cML_o9 rIL_o9 986 40 274 0 0 = (1032101, 5171934) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 192 61 61 28 253 1 31 cML_o9 rIL_o9 986 40 234 1032101 5171934 = (6137371, 58806180) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 192 61 61 28 253 1 31 cML_o9 rIL_o9 986 40 194 6137371 58806180 = (11212988, 225926484) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 192 61 61 28 253 1 31 cML_o9 rIL_o9 986 40 154 11212988 225926484 = (14764868, 477003624) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 192 61 61 28 253 1 31 cML_o9 rIL_o9 986 40 114 14764868 477003624 = (16739432, 692804652) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 192 61 61 28 253 1 31 cML_o9 rIL_o9 986 40 74 16739432 692804652 = (17284252, 771571089) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 192 61 61 28 253 1 31 cML_o9 rIL_o9 986 40 34 17284252 771571089 = (17290707, 772718386) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 192 61 61 28 253 1 31 cML_o9 rIL_o9 986 34 0 17290707 772718386 = (17290707, 772718386) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 192 61 61 28 253 1 = (17290707, 772718386) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 61 + 253 = 40 + 274 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 274 = 40 + 234 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 234 = 40 + 194 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 194 = 40 + 154 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 154 = 40 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 114 = 40 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 74 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  exact hPK_o9_7
private theorem row_o9_ok : rowCheck win7.lo win7.hi 1 (win7.ones 9) = true := by
  change rowCheck 1781 1940 1 ⟨141, 192, 61, 61, 28, 1, 795⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win7.h0: S=54, D=73, w=23, t=23, u=11, g=1, A=83
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 101, 111, 120, 128, 135, 141, 146, 150, 153, 155]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153]
private theorem hMF_h0 : cFastB 23 23 11 96 23 23 = 156 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 156 = 12 := by decide +kernel
private theorem hML_h0 : buildCMid 23 23 11 96 (nmin (73 + 1) 23) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 156 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 73 23 23 11 = (9750, 409916, 143832) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 54 23 23 11 74 0 0 = 156302 := by decide +kernel
private theorem hTR_h0 : triRankFastB 54 73 23 23 11 = 156302 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 73 23 23 11 96 1 12 cML_h0 rIL_h0 156 40 79 0 0 = (216723, 1574608) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 73 23 23 11 96 1 12 cML_h0 rIL_h0 156 40 39 216723 1574608 = (379818, 6663719) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 73 23 23 11 96 1 12 cML_h0 rIL_h0 156 39 0 379818 6663719 = (385012, 6974673) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 73 23 23 11 96 1 = (385012, 6974673) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 23 + 96 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  exact hPK_h0_2
private theorem row_h0_ok : rowCheck win7.lo win7.hi 2 (win7.h0) = true := by
  change rowCheck 1781 1940 2 ⟨54, 73, 23, 23, 11, 1, 83⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win7.h1: S=144, D=195, w=64, t=64, u=30, g=18, A=170
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 650, 679, 707, 734, 760, 785, 809, 832, 854, 875, 895, 914, 932, 949, 965, 980, 994, 1007, 1019, 1030, 1040, 1049, 1057, 1064, 1070, 1075, 1079, 1082, 1084]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511, 543, 576, 609, 643, 677, 712, 747, 783, 819, 856, 893, 931, 969, 1008, 1047]
private theorem hMF_h1 : cFastB 64 64 30 259 64 64 = 1085 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 1085 = 32 := by decide +kernel
private theorem hML_h1 : buildCMid 64 64 30 259 (nmin (195 + 1) 64) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 18 1085 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 195 64 64 30 = (177940, 20097455, 7352270) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 144 64 64 30 80 116 0 = 904252 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 144 64 64 30 80 36 904252 = 6466300 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 144 64 64 30 36 0 6466300 = 7455680 := by decide +kernel
private theorem hTR_h1 : triRankFastB 144 195 64 64 30 = 7455680 := by
  apply triRankFastB_of_chunk
  rw [show 195 + 1 = 80 + 116 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  rw [show 116 = 80 + 36 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_1]
  exact hTR_h1_2
private theorem hPK_h1_0 : pluckerChunk 195 64 64 30 259 18 32 cML_h1 rIL_h1 1085 40 283 0 0 = (948801, 20887305) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 195 64 64 30 259 18 32 cML_h1 rIL_h1 1085 40 243 948801 20887305 = (5754985, 158571123) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 195 64 64 30 259 18 32 cML_h1 rIL_h1 1085 40 203 5754985 158571123 = (10265319, 425351857) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 195 64 64 30 259 18 32 cML_h1 rIL_h1 1085 40 163 10265319 425351857 = (13039859, 698812357) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 195 64 64 30 259 18 32 cML_h1 rIL_h1 1085 40 123 13039859 698812357 = (14095874, 842712517) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 195 64 64 30 259 18 32 cML_h1 rIL_h1 1085 40 83 14095874 842712517 = (14145394, 851142510) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 195 64 64 30 259 18 32 cML_h1 rIL_h1 1085 40 43 14145394 851142510 = (14145394, 851142510) := by decide +kernel
private theorem hPK_h1_7 : pluckerChunk 195 64 64 30 259 18 32 cML_h1 rIL_h1 1085 40 3 14145394 851142510 = (14145394, 851142510) := by decide +kernel
private theorem hPK_h1_8 : pluckerChunk 195 64 64 30 259 18 32 cML_h1 rIL_h1 1085 3 0 14145394 851142510 = (14145394, 851142510) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 195 64 64 30 259 18 = (14145394, 851142510) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 64 + 259 = 40 + 283 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 283 = 40 + 243 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 243 = 40 + 203 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 203 = 40 + 163 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 163 = 40 + 123 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 123 = 40 + 83 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  rw [show 83 = 40 + 43 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_6]
  rw [show 43 = 40 + 3 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_7]
  exact hPK_h1_8
private theorem row_h1_ok : rowCheck win7.lo win7.hi 2 (win7.h1) = true := by
  change rowCheck 1781 1940 2 ⟨144, 195, 64, 64, 30, 18, 170⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win7_ok : windowCheck win7 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
