import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win14.o0: S=114, D=155, w=49, t=49, u=22, g=0, A=21046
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
private theorem row_o0_ok : rowCheck win14.lo win14.hi 1 (win14.ones 0) = true := by
  change rowCheck 2701 2830 1 ⟨114, 155, 49, 49, 22, 0, 21046⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win14.o1: S=126, D=171, w=55, t=55, u=25, g=1, A=41504
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 506, 530, 553, 575, 596, 616, 635, 653, 670, 686, 701, 715, 728, 740, 751, 761, 770, 778, 785, 791, 796, 800, 803, 805]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781]
private theorem hMF_o1 : cFastB 55 55 25 226 55 55 = 806 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 806 = 28 := by decide +kernel
private theorem hML_o1 : buildCMid 55 55 25 226 (nmin (171 + 1) 55) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 806 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 171 55 55 25 = (116467, 11504441, 4126200) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 126 55 55 25 80 92 0 = 748110 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 126 55 55 25 80 12 748110 = 4233804 := by decide +kernel
private theorem hTR_o1_2 : triRankChunk 126 55 55 25 12 0 4233804 = 4276665 := by decide +kernel
private theorem hTR_o1 : triRankFastB 126 171 55 55 25 = 4276665 := by
  apply triRankFastB_of_chunk
  rw [show 171 + 1 = 80 + 92 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  rw [show 92 = 80 + 12 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_1]
  exact hTR_o1_2
private theorem hPK_o1_0 : pluckerChunk 171 55 55 25 226 1 28 cML_o1 rIL_o1 806 40 241 0 0 = (907151, 4550565) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 171 55 55 25 226 1 28 cML_o1 rIL_o1 806 40 201 907151 4550565 = (4816892, 50573204) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 171 55 55 25 226 1 28 cML_o1 rIL_o1 806 40 161 4816892 50573204 = (8190933, 180598419) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 171 55 55 25 226 1 28 cML_o1 rIL_o1 806 40 121 8190933 180598419 = (10288573, 342296479) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 171 55 55 25 226 1 28 cML_o1 rIL_o1 806 40 81 10288573 342296479 = (11119833, 437047935) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 171 55 55 25 226 1 28 cML_o1 rIL_o1 806 40 41 11119833 437047935 = (11177619, 445451266) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 171 55 55 25 226 1 28 cML_o1 rIL_o1 806 40 1 11177619 445451266 = (11177619, 445451266) := by decide +kernel
private theorem hPK_o1_7 : pluckerChunk 171 55 55 25 226 1 28 cML_o1 rIL_o1 806 1 0 11177619 445451266 = (11177619, 445451266) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 171 55 55 25 226 1 = (11177619, 445451266) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 55 + 226 = 40 + 241 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 241 = 40 + 201 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 201 = 40 + 161 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 161 = 40 + 121 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 121 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_6]
  exact hPK_o1_7
private theorem row_o1_ok : rowCheck win14.lo win14.hi 1 (win14.ones 1) = true := by
  change rowCheck 2701 2830 1 ⟨126, 171, 55, 55, 25, 1, 41504⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win14.o2: S=139, D=189, w=60, t=60, u=27, g=2, A=54257
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 601, 627, 652, 676, 699, 721, 742, 762, 781, 799, 816, 832, 847, 861, 874, 886, 897, 907, 916, 924, 931, 937, 942, 946, 949, 951]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891, 921]
private theorem hMF_o2 : cFastB 60 60 27 249 60 60 = 952 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 952 = 30 := by decide +kernel
private theorem hML_o2 : buildCMid 60 60 27 249 (nmin (189 + 1) 60) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 952 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 189 60 60 27 = (152320, 16602166, 5887532) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 139 60 60 27 80 110 0 = 779068 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 139 60 60 27 80 30 779068 = 5583340 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 139 60 60 27 30 0 5583340 = 6164459 := by decide +kernel
private theorem hTR_o2 : triRankFastB 139 189 60 60 27 = 6164459 := by
  apply triRankFastB_of_chunk
  rw [show 189 + 1 = 80 + 110 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 110 = 80 + 30 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 189 60 60 27 249 2 30 cML_o2 rIL_o2 952 40 269 0 0 = (1008301, 6061879) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 189 60 60 27 249 2 30 cML_o2 rIL_o2 952 40 229 1008301 6061879 = (5878682, 63964614) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 189 60 60 27 249 2 30 cML_o2 rIL_o2 952 40 189 5878682 63964614 = (10555643, 233179963) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 189 60 60 27 249 2 30 cML_o2 rIL_o2 952 40 149 10555643 233179963 = (13742563, 470521963) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 189 60 60 27 249 2 30 cML_o2 rIL_o2 952 40 109 13742563 470521963 = (15407573, 658352877) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 189 60 60 27 249 2 30 cML_o2 rIL_o2 952 40 69 15407573 658352877 = (15769233, 711547943) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 189 60 60 27 249 2 30 cML_o2 rIL_o2 952 40 29 15769233 711547943 = (15769539, 711603948) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 189 60 60 27 249 2 30 cML_o2 rIL_o2 952 29 0 15769539 711603948 = (15769539, 711603948) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 189 60 60 27 249 2 = (15769539, 711603948) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 60 + 249 = 40 + 269 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 269 = 40 + 229 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 229 = 40 + 189 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 189 = 40 + 149 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 149 = 40 + 109 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 109 = 40 + 69 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 69 = 40 + 29 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  exact hPK_o2_7
private theorem row_o2_ok : rowCheck win14.lo win14.hi 1 (win14.ones 2) = true := by
  change rowCheck 2701 2830 1 ⟨139, 189, 60, 60, 27, 2, 54257⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win14.o3: S=150, D=204, w=66, t=66, u=30, g=3, A=32156
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 682, 712, 741, 769, 796, 822, 847, 871, 894, 916, 937, 957, 976, 994, 1011, 1027, 1042, 1056, 1069, 1081, 1092, 1102, 1111, 1119, 1126, 1132, 1137, 1141, 1144, 1146]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138]
private theorem hMF_o3 : cFastB 66 66 30 270 66 66 = 1147 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 1147 = 33 := by decide +kernel
private theorem hML_o3 : buildCMid 66 66 30 270 (nmin (204 + 1) 66) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 1147 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 204 66 66 30 = (197284, 23266895, 8393994) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 150 66 66 30 80 125 0 = 879031 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 150 66 66 30 80 45 879031 = 6757186 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 150 66 66 30 45 0 6757186 = 8580231 := by decide +kernel
private theorem hTR_o3 : triRankFastB 150 204 66 66 30 = 8580231 := by
  apply triRankFastB_of_chunk
  rw [show 204 + 1 = 80 + 125 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 125 = 80 + 45 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 204 66 66 30 270 3 33 cML_o3 rIL_o3 1147 40 296 0 0 = (1091601, 7651026) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 204 66 66 30 270 3 33 cML_o3 rIL_o3 1147 40 256 1091601 7651026 = (6924237, 77551715) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 204 66 66 30 270 3 33 cML_o3 rIL_o3 1147 40 216 6924237 77551715 = (13269682, 286825069) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 204 66 66 30 270 3 33 cML_o3 rIL_o3 1147 40 176 13269682 286825069 = (17864087, 609860166) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 204 66 66 30 270 3 33 cML_o3 rIL_o3 1147 40 136 17864087 609860166 = (20623307, 911385146) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 204 66 66 30 270 3 33 cML_o3 rIL_o3 1147 40 96 20623307 911385146 = (21625872, 1057703240) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 204 66 66 30 270 3 33 cML_o3 rIL_o3 1147 40 56 21625872 1057703240 = (21683523, 1067985413) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 204 66 66 30 270 3 33 cML_o3 rIL_o3 1147 40 16 21683523 1067985413 = (21683523, 1067985413) := by decide +kernel
private theorem hPK_o3_8 : pluckerChunk 204 66 66 30 270 3 33 cML_o3 rIL_o3 1147 16 0 21683523 1067985413 = (21683523, 1067985413) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 204 66 66 30 270 3 = (21683523, 1067985413) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 66 + 270 = 40 + 296 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 296 = 40 + 256 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 256 = 40 + 216 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 216 = 40 + 176 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 176 = 40 + 136 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 136 = 40 + 96 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 96 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_7]
  exact hPK_o3_8
private theorem row_o3_ok : rowCheck win14.lo win14.hi 1 (win14.ones 3) = true := by
  change rowCheck 2701 2830 1 ⟨150, 204, 66, 66, 30, 3, 32156⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win14.o4: S=162, D=220, w=71, t=71, u=32, g=4, A=32157
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 726, 759, 792, 824, 855, 885, 914, 942, 969, 995, 1020, 1044, 1067, 1089, 1110, 1130, 1149, 1167, 1184, 1200, 1215, 1229, 1242, 1254, 1265, 1275, 1284, 1292, 1299, 1305, 1310, 1314, 1317, 1319]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266, 1302]
private theorem hMF_o4 : cFastB 71 71 32 291 71 71 = 1320 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1320 = 36 := by decide +kernel
private theorem hML_o4 : buildCMid 71 71 32 291 (nmin (220 + 1) 71) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1320 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 220 71 71 32 = (244860, 31133080, 11204688) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 162 71 71 32 80 141 0 = 939829 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 162 71 71 32 80 61 939829 = 7508764 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 162 71 71 32 61 0 7508764 = 11523929 := by decide +kernel
private theorem hTR_o4 : triRankFastB 162 220 71 71 32 = 11523929 := by
  apply triRankFastB_of_chunk
  rw [show 220 + 1 = 80 + 141 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 141 = 80 + 61 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 220 71 71 32 291 4 36 cML_o4 rIL_o4 1320 40 322 0 0 = (1180851, 9454212) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 220 71 71 32 291 4 36 cML_o4 rIL_o4 1320 40 282 1180851 9454212 = (7874523, 92814223) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 220 71 71 32 291 4 36 cML_o4 rIL_o4 1320 40 242 7874523 92814223 = (16007989, 344694897) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 220 71 71 32 291 4 36 cML_o4 rIL_o4 1320 40 202 16007989 344694897 = (22181877, 759909521) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 220 71 71 32 291 4 36 cML_o4 rIL_o4 1320 40 162 22181877 759909521 = (26244357, 1192765001) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 220 71 71 32 291 4 36 cML_o4 rIL_o4 1320 40 122 26244357 1192765001 = (28209588, 1476822174) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 220 71 71 32 291 4 36 cML_o4 rIL_o4 1320 40 82 28209588 1476822174 = (28560038, 1539459732) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 220 71 71 32 291 4 36 cML_o4 rIL_o4 1320 40 42 28560038 1539459732 = (28560038, 1539459732) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 220 71 71 32 291 4 36 cML_o4 rIL_o4 1320 40 2 28560038 1539459732 = (28560038, 1539459732) := by decide +kernel
private theorem hPK_o4_9 : pluckerChunk 220 71 71 32 291 4 36 cML_o4 rIL_o4 1320 2 0 28560038 1539459732 = (28560038, 1539459732) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 220 71 71 32 291 4 = (28560038, 1539459732) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 71 + 291 = 40 + 322 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 322 = 40 + 282 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 282 = 40 + 242 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 242 = 40 + 202 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 202 = 40 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 162 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_8]
  exact hPK_o4_9
private theorem row_o4_ok : rowCheck win14.lo win14.hi 1 (win14.ones 4) = true := by
  change rowCheck 2701 2830 1 ⟨162, 220, 71, 71, 32, 4, 32157⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win14.o5: S=173, D=235, w=76, t=76, u=34, g=5, A=48164
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 735, 770, 805, 840, 875, 910, 944, 977, 1009, 1040, 1070, 1099, 1127, 1154, 1180, 1205, 1229, 1252, 1274, 1295, 1315, 1334, 1352, 1369, 1385, 1400, 1414, 1427, 1439, 1450, 1460, 1469, 1477, 1484, 1490, 1495, 1499, 1502, 1504]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437, 1476]
private theorem hMF_o5 : cFastB 76 76 34 311 76 76 = 1505 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1505 = 38 := by decide +kernel
private theorem hML_o5 : buildCMid 76 76 34 311 (nmin (235 + 1) 76) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1505 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 235 76 76 34 = (297990, 40482995, 14590450) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 173 76 76 34 80 156 0 = 1000763 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 173 76 76 34 80 76 1000763 = 8105115 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 173 76 76 34 76 0 8105115 = 14960390 := by decide +kernel
private theorem hTR_o5 : triRankFastB 173 235 76 76 34 = 14960390 := by
  apply triRankFastB_of_chunk
  rw [show 235 + 1 = 80 + 156 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 156 = 80 + 76 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 235 76 76 34 311 5 38 cML_o5 rIL_o5 1505 40 347 0 0 = (1264151, 11382509) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 235 76 76 34 311 5 38 cML_o5 rIL_o5 1505 40 307 1264151 11382509 = (8694061, 108820472) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 235 76 76 34 311 5 38 cML_o5 rIL_o5 1505 40 267 8694061 108820472 = (18841736, 404505703) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 235 76 76 34 311 5 38 cML_o5 rIL_o5 1505 40 227 18841736 404505703 = (26832330, 916966316) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 235 76 76 34 311 5 38 cML_o5 rIL_o5 1505 40 187 26832330 916966316 = (32418630, 1495422216) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 235 76 76 34 311 5 38 cML_o5 rIL_o5 1505 40 147 32418630 1495422216 = (35597540, 1947778710) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 235 76 76 34 311 5 38 cML_o5 rIL_o5 1505 40 107 35597540 1947778710 = (36594670, 2125996014) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 235 76 76 34 311 5 38 cML_o5 rIL_o5 1505 40 67 36594670 2125996014 = (36629215, 2133336063) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 235 76 76 34 311 5 38 cML_o5 rIL_o5 1505 40 27 36629215 2133336063 = (36629215, 2133336063) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 235 76 76 34 311 5 38 cML_o5 rIL_o5 1505 27 0 36629215 2133336063 = (36629215, 2133336063) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 235 76 76 34 311 5 = (36629215, 2133336063) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 76 + 311 = 40 + 347 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 347 = 40 + 307 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 307 = 40 + 267 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 267 = 40 + 227 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 227 = 40 + 187 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 187 = 40 + 147 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 147 = 40 + 107 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 107 = 40 + 67 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 67 = 40 + 27 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  exact hPK_o5_9
private theorem row_o5_ok : rowCheck win14.lo win14.hi 1 (win14.ones 5) = true := by
  change rowCheck 2701 2830 1 ⟨173, 235, 76, 76, 34, 5, 48164⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win14.o6: S=184, D=250, w=80, t=80, u=37, g=6, A=47668
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 779, 817, 855, 893, 931, 969, 1006, 1042, 1077, 1111, 1144, 1176, 1207, 1237, 1266, 1294, 1321, 1347, 1372, 1396, 1419, 1441, 1462, 1482, 1501, 1519, 1536, 1552, 1567, 1581, 1594, 1606, 1617, 1627, 1636, 1644, 1651, 1657, 1662, 1666, 1669, 1671]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659]
private theorem hMF_o6 : cFastB 80 80 37 330 80 80 = 1672 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1672 = 40 := by decide +kernel
private theorem hML_o6 : buildCMid 80 80 37 330 (nmin (250 + 1) 80) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1672 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 250 80 80 37 = (352792, 50919506, 18239335) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 184 80 80 37 80 171 0 = 1025168 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 184 80 80 37 80 91 1025168 = 8477343 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 184 80 80 37 80 11 8477343 = 18809566 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 184 80 80 37 11 0 18809566 = 18860045 := by decide +kernel
private theorem hTR_o6 : triRankFastB 184 250 80 80 37 = 18860045 := by
  apply triRankFastB_of_chunk
  rw [show 250 + 1 = 80 + 171 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 171 = 80 + 91 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 91 = 80 + 11 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  exact hTR_o6_3
private theorem hPK_o6_0 : pluckerChunk 250 80 80 37 330 6 40 cML_o6 rIL_o6 1672 40 370 0 0 = (1347451, 13477406) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 250 80 80 37 330 6 40 cML_o6 rIL_o6 1672 40 330 1347451 13477406 = (9384236, 126008136) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 250 80 80 37 330 6 40 cML_o6 rIL_o6 1672 40 290 9384236 126008136 = (21614831, 467905613) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 250 80 80 37 330 6 40 cML_o6 rIL_o6 1672 40 250 21614831 467905613 = (31518455, 1081278736) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 250 80 80 37 330 6 40 cML_o6 rIL_o6 1672 40 210 31518455 1081278736 = (38756815, 1814923856) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 250 80 80 37 330 6 40 cML_o6 rIL_o6 1672 40 170 38756815 1814923856 = (43319975, 2456162576) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 250 80 80 37 330 6 40 cML_o6 rIL_o6 1672 40 130 43319975 2456162576 = (45281446, 2805561566) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 250 80 80 37 330 6 40 cML_o6 rIL_o6 1672 40 90 45281446 2805561566 = (45532910, 2858918382) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 250 80 80 37 330 6 40 cML_o6 rIL_o6 1672 40 50 45532910 2858918382 = (45532910, 2858918382) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 250 80 80 37 330 6 40 cML_o6 rIL_o6 1672 40 10 45532910 2858918382 = (45532910, 2858918382) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 250 80 80 37 330 6 40 cML_o6 rIL_o6 1672 10 0 45532910 2858918382 = (45532910, 2858918382) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 250 80 80 37 330 6 = (45532910, 2858918382) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 80 + 330 = 40 + 370 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 370 = 40 + 330 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 330 = 40 + 290 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 290 = 40 + 250 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 250 = 40 + 210 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 210 = 40 + 170 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 170 = 40 + 130 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 130 = 40 + 90 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 90 = 40 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 50 = 40 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  exact hPK_o6_10
private theorem row_o6_ok : rowCheck win14.lo win14.hi 1 (win14.ones 6) = true := by
  change rowCheck 2701 2830 1 ⟨184, 250, 80, 80, 37, 6, 47668⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win14.o7: S=195, D=265, w=85, t=85, u=39, g=7, A=35861
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 860, 900, 940, 980, 1020, 1060, 1100, 1139, 1177, 1214, 1250, 1285, 1319, 1352, 1384, 1415, 1445, 1474, 1502, 1529, 1555, 1580, 1604, 1627, 1649, 1670, 1690, 1709, 1727, 1744, 1760, 1775, 1789, 1802, 1814, 1825, 1835, 1844, 1852, 1859, 1865, 1870, 1874, 1877, 1879]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852]
private theorem hMF_o7 : cFastB 85 85 39 350 85 85 = 1880 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1880 = 43 := by decide +kernel
private theorem hML_o7 : buildCMid 85 85 39 350 (nmin (265 + 1) 85) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1880 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 265 85 85 39 = (420180, 64304460, 23072220) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 195 85 85 39 80 186 0 = 1085335 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 195 85 85 39 80 106 1085335 = 9009075 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 195 85 85 39 80 26 9009075 = 23204720 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 195 85 85 39 26 0 23204720 = 23782115 := by decide +kernel
private theorem hTR_o7 : triRankFastB 195 265 85 85 39 = 23782115 := by
  apply triRankFastB_of_chunk
  rw [show 265 + 1 = 80 + 186 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 186 = 80 + 106 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 106 = 80 + 26 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 265 85 85 39 350 7 43 cML_o7 rIL_o7 1880 40 395 0 0 = (1430751, 15738903) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 265 85 85 39 350 7 43 cML_o7 rIL_o7 1880 40 355 1430751 15738903 = (10018391, 144425133) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 265 85 85 39 350 7 43 cML_o7 rIL_o7 1880 40 315 10018391 144425133 = (24716812, 535678734) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 265 85 85 39 350 7 43 cML_o7 rIL_o7 1880 40 275 24716812 535678734 = (37035885, 1260750433) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 265 85 85 39 350 7 43 cML_o7 rIL_o7 1880 40 235 37035885 1260750433 = (46374045, 2176846113) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 265 85 85 39 350 7 43 cML_o7 rIL_o7 1880 40 195 46374045 2176846113 = (52704205, 3047386593) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 265 85 85 39 350 7 43 cML_o7 rIL_o7 1880 40 155 52704205 3047386593 = (56039186, 3634262903) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 265 85 85 39 350 7 43 cML_o7 rIL_o7 1880 40 115 56039186 3634262903 = (56896756, 3816242241) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 265 85 85 39 350 7 43 cML_o7 rIL_o7 1880 40 75 56896756 3816242241 = (56907989, 3819030041) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 265 85 85 39 350 7 43 cML_o7 rIL_o7 1880 40 35 56907989 3819030041 = (56907989, 3819030041) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 265 85 85 39 350 7 43 cML_o7 rIL_o7 1880 35 0 56907989 3819030041 = (56907989, 3819030041) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 265 85 85 39 350 7 = (56907989, 3819030041) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 85 + 350 = 40 + 395 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 395 = 40 + 355 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 355 = 40 + 315 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 315 = 40 + 275 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 275 = 40 + 235 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 235 = 40 + 195 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 195 = 40 + 155 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 155 = 40 + 115 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 115 = 40 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 75 = 40 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  exact hPK_o7_10
private theorem row_o7_ok : rowCheck win14.lo win14.hi 1 (win14.ones 7) = true := by
  change rowCheck 2701 2830 1 ⟨195, 265, 85, 85, 39, 7, 35861⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win14.o8: S=205, D=279, w=90, t=90, u=41, g=8, A=40453
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 945, 987, 1029, 1071, 1113, 1155, 1197, 1239, 1280, 1320, 1359, 1397, 1434, 1470, 1505, 1539, 1572, 1604, 1635, 1665, 1694, 1722, 1749, 1775, 1800, 1824, 1847, 1869, 1890, 1910, 1929, 1947, 1964, 1980, 1995, 2009, 2022, 2034, 2045, 2055, 2064, 2072, 2079, 2085, 2090, 2094, 2097, 2099]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054]
private theorem hMF_o8 : cFastB 90 90 41 369 90 90 = 2100 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 2100 = 45 := by decide +kernel
private theorem hML_o8 : buildCMid 90 90 41 369 (nmin (279 + 1) 90) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 2100 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 279 90 90 41 = (493500, 79574075, 28678265) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 205 90 90 41 80 200 0 = 1145931 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 205 90 90 41 80 120 1145931 = 9523793 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 205 90 90 41 80 40 9523793 = 27251629 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 205 90 90 41 40 0 27251629 = 29269239 := by decide +kernel
private theorem hTR_o8 : triRankFastB 205 279 90 90 41 = 29269239 := by
  apply triRankFastB_of_chunk
  rw [show 279 + 1 = 80 + 200 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 200 = 80 + 120 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 120 = 80 + 40 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 279 90 90 41 369 8 45 cML_o8 rIL_o8 2100 40 419 0 0 = (1508101, 18095761) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 279 90 90 41 369 8 45 cML_o8 rIL_o8 2100 40 379 1508101 18095761 = (10604691, 163413381) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 279 90 90 41 369 8 45 cML_o8 rIL_o8 2100 40 339 10604691 163413381 = (27758610, 604603016) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 279 90 90 41 369 8 45 cML_o8 rIL_o8 2100 40 299 27758610 604603016 = (42747175, 1442378798) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 279 90 90 41 369 8 45 cML_o8 rIL_o8 2100 40 259 42747175 1442378798 = (54435775, 2550185798) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 279 90 90 41 369 8 45 cML_o8 rIL_o8 2100 40 219 54435775 2550185798 = (62764375, 3669080798) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 279 90 90 41 369 8 45 cML_o8 rIL_o8 2100 40 179 62764375 3669080798 = (67733385, 4530344032) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 279 90 90 41 369 8 45 cML_o8 rIL_o8 2100 40 139 67733385 4530344032 = (69589945, 4921616086) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 279 90 90 41 369 8 45 cML_o8 rIL_o8 2100 40 99 69589945 4921616086 = (69748565, 4960532028) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 279 90 90 41 369 8 45 cML_o8 rIL_o8 2100 40 59 69748565 4960532028 = (69748565, 4960532028) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 279 90 90 41 369 8 45 cML_o8 rIL_o8 2100 40 19 69748565 4960532028 = (69748565, 4960532028) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 279 90 90 41 369 8 45 cML_o8 rIL_o8 2100 19 0 69748565 4960532028 = (69748565, 4960532028) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 279 90 90 41 369 8 = (69748565, 4960532028) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 90 + 369 = 40 + 419 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 419 = 40 + 379 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 379 = 40 + 339 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 339 = 40 + 299 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 299 = 40 + 259 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 259 = 40 + 219 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 219 = 40 + 179 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 179 = 40 + 139 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 139 = 40 + 99 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 99 = 40 + 59 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 59 = 40 + 19 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  exact hPK_o8_11
private theorem row_o8_ok : rowCheck win14.lo win14.hi 1 (win14.ones 8) = true := by
  change rowCheck 2701 2830 1 ⟨205, 279, 90, 90, 41, 8, 40453⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win14.o9: S=162, D=220, w=71, t=71, u=33, g=1, A=792
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 663, 697, 731, 765, 798, 830, 861, 891, 920, 948, 975, 1001, 1026, 1050, 1073, 1095, 1116, 1136, 1155, 1173, 1190, 1206, 1221, 1235, 1248, 1260, 1271, 1281, 1290, 1298, 1305, 1311, 1316, 1320, 1323, 1325]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222, 1257, 1293]
private theorem hMF_o9 : cFastB 71 71 33 291 71 71 = 1326 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1326 = 36 := by decide +kernel
private theorem hML_o9 : buildCMid 71 71 33 291 (nmin (220 + 1) 71) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1326 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 220 71 71 33 = (245973, 31275257, 11280911) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 162 71 71 33 80 141 0 = 944384 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 162 71 71 33 80 61 944384 = 7543071 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 162 71 71 33 61 0 7543071 = 11575725 := by decide +kernel
private theorem hTR_o9 : triRankFastB 162 220 71 71 33 = 11575725 := by
  apply triRankFastB_of_chunk
  rw [show 220 + 1 = 80 + 141 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 141 = 80 + 61 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 220 71 71 33 291 1 36 cML_o9 rIL_o9 1326 40 322 0 0 = (1198701, 6000426) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 220 71 71 33 291 1 36 cML_o9 rIL_o9 1326 40 282 1198701 6000426 = (8022640, 69630320) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 220 71 71 33 291 1 36 cML_o9 rIL_o9 1326 40 242 8022640 69630320 = (16500699, 284272421) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 220 71 71 33 291 1 36 cML_o9 rIL_o9 1326 40 202 16500699 284272421 = (23112182, 677872096) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 220 71 71 33 291 1 36 cML_o9 rIL_o9 1326 40 162 23112182 677872096 = (27605582, 1121850156) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 220 71 71 33 291 1 36 cML_o9 rIL_o9 1326 40 122 27605582 1121850156 = (29983552, 1447869339) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 220 71 71 33 291 1 36 cML_o9 rIL_o9 1326 40 82 29983552 1447869339 = (30571092, 1549087926) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 220 71 71 33 291 1 36 cML_o9 rIL_o9 1326 40 42 30571092 1549087926 = (30575224, 1549944398) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 220 71 71 33 291 1 36 cML_o9 rIL_o9 1326 40 2 30575224 1549944398 = (30575224, 1549944398) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 220 71 71 33 291 1 36 cML_o9 rIL_o9 1326 2 0 30575224 1549944398 = (30575224, 1549944398) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 220 71 71 33 291 1 = (30575224, 1549944398) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 71 + 291 = 40 + 322 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 322 = 40 + 282 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 282 = 40 + 242 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 242 = 40 + 202 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 202 = 40 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 162 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_8]
  exact hPK_o9_9
private theorem row_o9_ok : rowCheck win14.lo win14.hi 1 (win14.ones 9) = true := by
  change rowCheck 2701 2830 1 ⟨162, 220, 71, 71, 33, 1, 792⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win14.h0: S=42, D=57, w=17, t=17, u=8, g=1, A=73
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
private theorem row_h0_ok : rowCheck win14.lo win14.hi 2 (win14.h0) = true := by
  change rowCheck 2701 2830 2 ⟨42, 57, 17, 17, 8, 1, 73⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win14.h1: S=112, D=152, w=49, t=49, u=23, g=12, A=142
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 395, 417, 438, 458, 477, 495, 512, 528, 543, 557, 570, 582, 593, 603, 612, 620, 627, 633, 638, 642, 645, 647]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442, 468, 495, 522, 550, 578, 607, 636]
private theorem hMF_h1 : cFastB 49 49 23 201 49 49 = 648 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 648 = 25 := by decide +kernel
private theorem hML_h1 : buildCMid 49 49 23 201 (nmin (152 + 1) 49) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 12 648 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 152 49 49 23 = (83268, 7313220, 2631736) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 112 49 49 23 80 73 0 = 680274 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 112 49 49 23 73 0 680274 = 2719221 := by decide +kernel
private theorem hTR_h1 : triRankFastB 112 152 49 49 23 = 2719221 := by
  apply triRankFastB_of_chunk
  rw [show 152 + 1 = 80 + 73 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  exact hTR_h1_1
private theorem hPK_h1_0 : pluckerChunk 152 49 49 23 201 12 25 cML_h1 rIL_h1 648 40 210 0 0 = (728651, 11678056) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 152 49 49 23 201 12 25 cML_h1 rIL_h1 648 40 170 728651 11678056 = (3208596, 82245299) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 152 49 49 23 201 12 25 cML_h1 rIL_h1 648 40 130 3208596 82245299 = (4799756, 186054379) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 152 49 49 23 201 12 25 cML_h1 rIL_h1 648 40 90 4799756 186054379 = (5363990, 243642306) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 152 49 49 23 201 12 25 cML_h1 rIL_h1 648 40 50 5363990 243642306 = (5377864, 245508416) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 152 49 49 23 201 12 25 cML_h1 rIL_h1 648 40 10 5377864 245508416 = (5377864, 245508416) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 152 49 49 23 201 12 25 cML_h1 rIL_h1 648 10 0 5377864 245508416 = (5377864, 245508416) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 152 49 49 23 201 12 = (5377864, 245508416) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 49 + 201 = 40 + 210 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 210 = 40 + 170 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 170 = 40 + 130 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 130 = 40 + 90 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 90 = 40 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 50 = 40 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  exact hPK_h1_6
private theorem row_h1_ok : rowCheck win14.lo win14.hi 2 (win14.h1) = true := by
  change rowCheck 2701 2830 2 ⟨112, 152, 49, 49, 23, 12, 142⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win14_ok : windowCheck win14 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
