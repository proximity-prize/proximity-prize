import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win13.o0: S=114, D=155, w=49, t=49, u=22, g=0, A=20014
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
private theorem row_o0_ok : rowCheck win13.lo win13.hi 1 (win13.ones 0) = true := by
  change rowCheck 2551 2700 1 ⟨114, 155, 49, 49, 22, 0, 20014⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win13.o1: S=126, D=171, w=55, t=55, u=25, g=1, A=16507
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
private theorem row_o1_ok : rowCheck win13.lo win13.hi 1 (win13.ones 1) = true := by
  change rowCheck 2551 2700 1 ⟨126, 171, 55, 55, 25, 1, 16507⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win13.o2: S=138, D=187, w=60, t=60, u=27, g=2, A=33719
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 601, 627, 652, 676, 699, 721, 742, 762, 781, 799, 816, 832, 847, 861, 874, 886, 897, 907, 916, 924, 931, 937, 942, 946, 949, 951]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891, 921]
private theorem hMF_o2 : cFastB 60 60 27 247 60 60 = 952 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 952 = 30 := by decide +kernel
private theorem hML_o2 : buildCMid 60 60 27 247 (nmin (187 + 1) 60) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 952 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 187 60 60 27 = (150416, 16243262, 5812016) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 138 60 60 27 80 108 0 = 809347 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 138 60 60 27 80 28 809347 = 5582532 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 138 60 60 27 28 0 5582532 = 6060597 := by decide +kernel
private theorem hTR_o2 : triRankFastB 138 187 60 60 27 = 6060597 := by
  apply triRankFastB_of_chunk
  rw [show 187 + 1 = 80 + 108 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 108 = 80 + 28 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 187 60 60 27 247 2 30 cML_o2 rIL_o2 952 40 267 0 0 = (996401, 5990801) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 187 60 60 27 247 2 30 cML_o2 rIL_o2 952 40 227 996401 5990801 = (5801878, 63125842) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 187 60 60 27 247 2 30 cML_o2 rIL_o2 952 40 187 5801878 63125842 = (10402679, 229509513) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 187 60 60 27 247 2 30 cML_o2 rIL_o2 952 40 147 10402679 229509513 = (13513439, 461039753) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 187 60 60 27 247 2 30 cML_o2 rIL_o2 952 40 107 13513439 461039753 = (15103162, 640130899) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 187 60 60 27 247 2 30 cML_o2 rIL_o2 952 40 67 15103162 640130899 = (15421022, 686725042) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 187 60 60 27 247 2 30 cML_o2 rIL_o2 952 40 27 15421022 686725042 = (15421053, 686730750) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 187 60 60 27 247 2 30 cML_o2 rIL_o2 952 27 0 15421053 686730750 = (15421053, 686730750) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 187 60 60 27 247 2 = (15421053, 686730750) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 60 + 247 = 40 + 267 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 267 = 40 + 227 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 227 = 40 + 187 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 187 = 40 + 147 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 147 = 40 + 107 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 107 = 40 + 67 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 67 = 40 + 27 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  exact hPK_o2_7
private theorem row_o2_ok : rowCheck win13.lo win13.hi 1 (win13.ones 2) = true := by
  change rowCheck 2551 2700 1 ⟨138, 187, 60, 60, 27, 2, 33719⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win13.o3: S=149, D=203, w=65, t=65, u=29, g=3, A=30051
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 675, 704, 732, 759, 785, 810, 834, 857, 879, 900, 920, 939, 957, 974, 990, 1005, 1019, 1032, 1044, 1055, 1065, 1074, 1082, 1089, 1095, 1100, 1104, 1107, 1109]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104]
private theorem hMF_o3 : cFastB 65 65 29 268 65 65 = 1110 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 1110 = 33 := by decide +kernel
private theorem hML_o3 : buildCMid 65 65 29 268 (nmin (203 + 1) 65) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 1110 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 203 65 65 29 = (190365, 22310630, 7966565) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 149 65 65 29 80 124 0 = 837844 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 149 65 65 29 80 44 837844 = 6518010 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 149 65 65 29 44 0 6518010 = 8220065 := by decide +kernel
private theorem hTR_o3 : triRankFastB 149 203 65 65 29 = 8220065 := by
  apply triRankFastB_of_chunk
  rw [show 203 + 1 = 80 + 124 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 124 = 80 + 44 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 203 65 65 29 268 3 33 cML_o3 rIL_o3 1110 40 293 0 0 = (1085651, 7609537) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 203 65 65 29 268 3 33 cML_o3 rIL_o3 1110 40 253 1085651 7609537 = (6798146, 77029648) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 203 65 65 29 268 3 33 cML_o3 rIL_o3 1110 40 213 6798146 77029648 = (12873774, 283029093) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 203 65 65 29 268 3 33 cML_o3 rIL_o3 1110 40 173 12873774 283029093 = (17243613, 595553999) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 203 65 65 29 268 3 33 cML_o3 rIL_o3 1110 40 133 17243613 595553999 = (19837453, 882042019) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 203 65 65 29 268 3 33 cML_o3 rIL_o3 1110 40 93 19837453 882042019 = (20741478, 1014877981) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 203 65 65 29 268 3 33 cML_o3 rIL_o3 1110 40 53 20741478 1014877981 = (20783943, 1022493735) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 203 65 65 29 268 3 33 cML_o3 rIL_o3 1110 40 13 20783943 1022493735 = (20783943, 1022493735) := by decide +kernel
private theorem hPK_o3_8 : pluckerChunk 203 65 65 29 268 3 33 cML_o3 rIL_o3 1110 13 0 20783943 1022493735 = (20783943, 1022493735) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 203 65 65 29 268 3 = (20783943, 1022493735) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 65 + 268 = 40 + 293 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 293 = 40 + 253 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 253 = 40 + 213 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 213 = 40 + 173 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 173 = 40 + 133 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 133 = 40 + 93 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 93 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_7]
  exact hPK_o3_8
private theorem row_o3_ok : rowCheck win13.lo win13.hi 1 (win13.ones 3) = true := by
  change rowCheck 2551 2700 1 ⟨149, 203, 65, 65, 29, 3, 30051⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win13.o4: S=159, D=216, w=70, t=70, u=32, g=4, A=37450
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 726, 759, 791, 822, 852, 881, 909, 936, 962, 987, 1011, 1034, 1056, 1077, 1097, 1116, 1134, 1151, 1167, 1182, 1196, 1209, 1221, 1232, 1242, 1251, 1259, 1266, 1272, 1277, 1281, 1284, 1286]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266]
private theorem hMF_o4 : cFastB 70 70 32 286 70 70 = 1287 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1287 = 35 := by decide +kernel
private theorem hML_o4 : buildCMid 70 70 32 286 (nmin (216 + 1) 70) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1287 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 216 70 70 32 = (234234, 29256513, 10577138) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 159 70 70 32 80 137 0 = 936665 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 159 70 70 32 80 57 936665 = 7409027 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 159 70 70 32 57 0 7409027 = 10807565 := by decide +kernel
private theorem hTR_o4 : triRankFastB 159 216 70 70 32 = 10807565 := by
  apply triRankFastB_of_chunk
  rw [show 216 + 1 = 80 + 137 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 137 = 80 + 57 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 216 70 70 32 286 4 35 cML_o4 rIL_o4 1287 40 316 0 0 = (1157051, 9264456) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 216 70 70 32 286 4 35 cML_o4 rIL_o4 1287 40 276 1157051 9264456 = (7651993, 90742900) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 216 70 70 32 286 4 35 cML_o4 rIL_o4 1287 40 236 7651993 90742900 = (15362613, 334982781) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 216 70 70 32 286 4 35 cML_o4 rIL_o4 1287 40 196 15362613 334982781 = (21146013, 729910773) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 216 70 70 32 286 4 35 cML_o4 rIL_o4 1287 40 156 21146013 729910773 = (24870513, 1130362513) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 216 70 70 32 286 4 35 cML_o4 rIL_o4 1287 40 116 24870513 1130362513 = (26561579, 1375937242) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 216 70 70 32 286 4 35 cML_o4 rIL_o4 1287 40 76 26561579 1375937242 = (26800688, 1418668422) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 216 70 70 32 286 4 35 cML_o4 rIL_o4 1287 40 36 26800688 1418668422 = (26800688, 1418668422) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 216 70 70 32 286 4 35 cML_o4 rIL_o4 1287 36 0 26800688 1418668422 = (26800688, 1418668422) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 216 70 70 32 286 4 = (26800688, 1418668422) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 70 + 286 = 40 + 316 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 316 = 40 + 276 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 276 = 40 + 236 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 236 = 40 + 196 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 196 = 40 + 156 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 156 = 40 + 116 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 116 = 40 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 76 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  exact hPK_o4_8
private theorem row_o4_ok : rowCheck win13.lo win13.hi 1 (win13.ones 4) = true := by
  change rowCheck 2551 2700 1 ⟨159, 216, 70, 70, 32, 4, 37450⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win13.o5: S=170, D=231, w=74, t=74, u=34, g=5, A=47915
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 735, 770, 805, 840, 874, 907, 939, 970, 1000, 1029, 1057, 1084, 1110, 1135, 1159, 1182, 1204, 1225, 1245, 1264, 1282, 1299, 1315, 1330, 1344, 1357, 1369, 1380, 1390, 1399, 1407, 1414, 1420, 1425, 1429, 1432, 1434]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399]
private theorem hMF_o5 : cFastB 74 74 34 305 74 74 = 1435 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1435 = 37 := by decide +kernel
private theorem hML_o5 : buildCMid 74 74 34 305 (nmin (231 + 1) 74) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1435 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 231 74 74 34 = (279825, 37322915, 13370980) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 170 74 74 34 80 152 0 = 958274 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 170 74 74 34 80 72 958274 = 7822529 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 170 74 74 34 72 0 7822529 = 13822655 := by decide +kernel
private theorem hTR_o5 : triRankFastB 170 231 74 74 34 = 13822655 := by
  apply triRankFastB_of_chunk
  rw [show 231 + 1 = 80 + 152 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 152 = 80 + 72 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 231 74 74 34 305 5 37 cML_o5 rIL_o5 1435 40 339 0 0 = (1240351, 11168953) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 231 74 74 34 305 5 37 cML_o5 rIL_o5 1435 40 299 1240351 11168953 = (8460331, 106564857) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 231 74 74 34 305 5 37 cML_o5 rIL_o5 1435 40 259 8460331 106564857 = (17884021, 393419904) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 231 74 74 34 305 5 37 cML_o5 rIL_o5 1435 40 219 17884021 393419904 = (25207886, 878402887) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 231 74 74 34 305 5 37 cML_o5 rIL_o5 1435 40 179 25207886 878402887 = (30237306, 1409680847) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 231 74 74 34 305 5 37 cML_o5 rIL_o5 1435 40 139 30237306 1409680847 = (32972917, 1804117512) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 231 74 74 34 305 5 37 cML_o5 rIL_o5 1435 40 99 32972917 1804117512 = (33709287, 1936674228) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 231 74 74 34 305 5 37 cML_o5 rIL_o5 1435 40 59 33709287 1936674228 = (33719728, 1938914961) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 231 74 74 34 305 5 37 cML_o5 rIL_o5 1435 40 19 33719728 1938914961 = (33719728, 1938914961) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 231 74 74 34 305 5 37 cML_o5 rIL_o5 1435 19 0 33719728 1938914961 = (33719728, 1938914961) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 231 74 74 34 305 5 = (33719728, 1938914961) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 74 + 305 = 40 + 339 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 339 = 40 + 299 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 299 = 40 + 259 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 259 = 40 + 219 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 219 = 40 + 179 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 179 = 40 + 139 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 139 = 40 + 99 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 99 = 40 + 59 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 59 = 40 + 19 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  exact hPK_o5_9
private theorem row_o5_ok : rowCheck win13.lo win13.hi 1 (win13.ones 5) = true := by
  change rowCheck 2551 2700 1 ⟨170, 231, 74, 74, 34, 5, 47915⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win13.o6: S=181, D=246, w=79, t=79, u=36, g=6, A=26089
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 740, 777, 814, 851, 888, 925, 962, 998, 1033, 1067, 1100, 1132, 1163, 1193, 1222, 1250, 1277, 1303, 1328, 1352, 1375, 1397, 1418, 1438, 1457, 1475, 1492, 1508, 1523, 1537, 1550, 1562, 1573, 1583, 1592, 1600, 1607, 1613, 1618, 1622, 1625, 1627]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618]
private theorem hMF_o6 : cFastB 79 79 36 325 79 79 = 1628 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1628 = 40 := by decide +kernel
private theorem hML_o6 : buildCMid 79 79 36 325 (nmin (246 + 1) 79) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1628 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 246 79 79 36 = (337810, 47998324, 17225498) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 181 79 79 36 80 167 0 = 1018308 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 181 79 79 36 80 87 1018308 = 8379572 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 181 79 79 36 80 7 8379572 = 17733072 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 181 79 79 36 7 0 17733072 = 17747898 := by decide +kernel
private theorem hTR_o6 : triRankFastB 181 246 79 79 36 = 17747898 := by
  apply triRankFastB_of_chunk
  rw [show 246 + 1 = 80 + 167 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 167 = 80 + 87 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 87 = 80 + 7 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  exact hTR_o6_3
private theorem hPK_o6_0 : pluckerChunk 246 79 79 36 325 6 40 cML_o6 rIL_o6 1628 40 364 0 0 = (1323651, 13240050) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 246 79 79 36 325 6 40 cML_o6 rIL_o6 1628 40 324 1323651 13240050 = (9199513, 123606475) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 246 79 79 36 325 6 40 cML_o6 rIL_o6 1628 40 284 9199513 123606475 = (20832899, 456872132) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 246 79 79 36 325 6 40 cML_o6 rIL_o6 1628 40 244 20832899 456872132 = (30172920, 1045795581) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 246 79 79 36 325 6 40 cML_o6 rIL_o6 1628 40 204 30172920 1045795581 = (36915320, 1736873261) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 246 79 79 36 325 6 40 cML_o6 rIL_o6 1628 40 164 36915320 1736873261 = (41052920, 2322654941) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 246 79 79 36 325 6 40 cML_o6 rIL_o6 1628 40 124 41052920 2322654941 = (42693360, 2616126155) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 246 79 79 36 325 6 40 cML_o6 rIL_o6 1628 40 84 42693360 2616126155 = (42849505, 2649320881) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 246 79 79 36 325 6 40 cML_o6 rIL_o6 1628 40 44 42849505 2649320881 = (42849505, 2649320881) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 246 79 79 36 325 6 40 cML_o6 rIL_o6 1628 40 4 42849505 2649320881 = (42849505, 2649320881) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 246 79 79 36 325 6 40 cML_o6 rIL_o6 1628 4 0 42849505 2649320881 = (42849505, 2649320881) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 246 79 79 36 325 6 = (42849505, 2649320881) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 79 + 325 = 40 + 364 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 364 = 40 + 324 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 324 = 40 + 284 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 284 = 40 + 244 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 244 = 40 + 204 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 204 = 40 + 164 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 164 = 40 + 124 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 124 = 40 + 84 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 84 = 40 + 44 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 44 = 40 + 4 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  exact hPK_o6_10
private theorem row_o6_ok : rowCheck win13.lo win13.hi 1 (win13.ones 6) = true := by
  change rowCheck 2551 2700 1 ⟨181, 246, 79, 79, 36, 6, 26089⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win13.o7: S=191, D=260, w=83, t=83, u=38, g=7, A=39757
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 819, 858, 897, 936, 975, 1014, 1053, 1091, 1128, 1164, 1199, 1233, 1266, 1298, 1329, 1359, 1388, 1416, 1443, 1469, 1494, 1518, 1541, 1563, 1584, 1604, 1623, 1641, 1658, 1674, 1689, 1703, 1716, 1728, 1739, 1749, 1758, 1766, 1773, 1779, 1784, 1788, 1791, 1793]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765]
private theorem hMF_o7 : cFastB 83 83 38 343 83 83 = 1794 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1794 = 42 := by decide +kernel
private theorem hML_o7 : buildCMid 83 83 38 343 (nmin (260 + 1) 83) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1794 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 260 83 83 38 = (393783, 59091071, 21111779) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 191 83 83 38 80 181 0 = 1036424 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 191 83 83 38 80 101 1036424 = 8694335 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 191 83 83 38 80 21 8694335 = 21490201 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 191 83 83 38 21 0 21490201 = 21801897 := by decide +kernel
private theorem hTR_o7 : triRankFastB 191 260 83 83 38 = 21801897 := by
  apply triRankFastB_of_chunk
  rw [show 260 + 1 = 80 + 181 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 181 = 80 + 101 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 101 = 80 + 21 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 260 83 83 38 343 7 42 cML_o7 rIL_o7 1794 40 386 0 0 = (1401001, 15412458) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 260 83 83 38 343 7 42 cML_o7 rIL_o7 1794 40 346 1401001 15412458 = (9792226, 141200280) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 260 83 83 38 343 7 42 cML_o7 rIL_o7 1794 40 306 9792226 141200280 = (23511306, 520903561) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 260 83 83 38 343 7 42 cML_o7 rIL_o7 1794 40 266 23511306 520903561 = (34826272, 1210477585) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 260 83 83 38 343 7 42 cML_o7 rIL_o7 1794 40 226 34826272 1210477585 = (43287352, 2059329245) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 260 83 83 38 343 7 42 cML_o7 rIL_o7 1794 40 186 43287352 2059329245 = (48878032, 2840198505) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 260 83 83 38 343 7 42 cML_o7 rIL_o7 1794 40 146 48878032 2840198505 = (51625542, 3328864118) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 260 83 83 38 343 7 42 cML_o7 rIL_o7 1794 40 106 51625542 3328864118 = (52185782, 3448371578) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 260 83 83 38 343 7 42 cML_o7 rIL_o7 1794 40 66 52185782 3448371578 = (52186498, 3448552129) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 260 83 83 38 343 7 42 cML_o7 rIL_o7 1794 40 26 52186498 3448552129 = (52186498, 3448552129) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 260 83 83 38 343 7 42 cML_o7 rIL_o7 1794 26 0 52186498 3448552129 = (52186498, 3448552129) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 260 83 83 38 343 7 = (52186498, 3448552129) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 83 + 343 = 40 + 386 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 386 = 40 + 346 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 346 = 40 + 306 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 306 = 40 + 266 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 266 = 40 + 226 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 226 = 40 + 186 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 186 = 40 + 146 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 146 = 40 + 106 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 106 = 40 + 66 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 66 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  exact hPK_o7_10
private theorem row_o7_ok : rowCheck win13.lo win13.hi 1 (win13.ones 7) = true := by
  change rowCheck 2551 2700 1 ⟨191, 260, 83, 83, 38, 7, 39757⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win13.o8: S=201, D=273, w=88, t=88, u=40, g=8, A=34012
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 902, 943, 984, 1025, 1066, 1107, 1148, 1189, 1229, 1268, 1306, 1343, 1379, 1414, 1448, 1481, 1513, 1544, 1574, 1603, 1631, 1658, 1684, 1709, 1733, 1756, 1778, 1799, 1819, 1838, 1856, 1873, 1889, 1904, 1918, 1931, 1943, 1954, 1964, 1973, 1981, 1988, 1994, 1999, 2003, 2006, 2008]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008]
private theorem hMF_o8 : cFastB 88 88 40 361 88 88 = 2009 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 2009 = 44 := by decide +kernel
private theorem hML_o8 : buildCMid 88 88 40 361 (nmin (273 + 1) 88) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 2009 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 273 88 88 40 = (462070, 72896565, 26249020) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 201 88 88 40 80 194 0 = 1137734 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 201 88 88 40 80 114 1137734 = 9382477 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 201 88 88 40 80 34 9382477 = 25692757 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 201 88 88 40 34 0 25692757 = 26951182 := by decide +kernel
private theorem hTR_o8 : triRankFastB 201 273 88 88 40 = 26951182 := by
  apply triRankFastB_of_chunk
  rw [show 273 + 1 = 80 + 194 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 194 = 80 + 114 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 114 = 80 + 34 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 273 88 88 40 361 8 44 cML_o8 rIL_o8 2009 40 409 0 0 = (1472401, 17668327) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 273 88 88 40 361 8 44 cML_o8 rIL_o8 2009 40 369 1472401 17668327 = (10334091, 159273447) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 273 88 88 40 361 8 44 cML_o8 rIL_o8 2009 40 329 10334091 159273447 = (26417180, 586563361) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 273 88 88 40 361 8 44 cML_o8 rIL_o8 2009 40 289 26417180 586563361 = (40189778, 1383755096) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 273 88 88 40 361 8 44 cML_o8 rIL_o8 2009 40 249 40189778 1383755096 = (50788318, 2411756916) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 273 88 88 40 361 8 44 cML_o8 rIL_o8 2009 40 209 50788318 2411756916 = (58172458, 3419753936) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 273 88 88 40 361 8 44 cML_o8 rIL_o8 2009 40 169 58172458 3419753936 = (62345292, 4151203765) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 273 88 88 40 361 8 44 cML_o8 rIL_o8 2009 40 129 62345292 4151203765 = (63674872, 4433439880) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 273 88 88 40 361 8 44 cML_o8 rIL_o8 2009 40 89 63674872 4433439880 = (63732962, 4447791322) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 273 88 88 40 361 8 44 cML_o8 rIL_o8 2009 40 49 63732962 4447791322 = (63732962, 4447791322) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 273 88 88 40 361 8 44 cML_o8 rIL_o8 2009 40 9 63732962 4447791322 = (63732962, 4447791322) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 273 88 88 40 361 8 44 cML_o8 rIL_o8 2009 9 0 63732962 4447791322 = (63732962, 4447791322) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 273 88 88 40 361 8 = (63732962, 4447791322) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 88 + 361 = 40 + 409 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 409 = 40 + 369 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 369 = 40 + 329 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 329 = 40 + 289 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 289 = 40 + 249 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 249 = 40 + 209 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 209 = 40 + 169 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 169 = 40 + 129 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 129 = 40 + 89 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 89 = 40 + 49 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 49 = 40 + 9 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  exact hPK_o8_11
private theorem row_o8_ok : rowCheck win13.lo win13.hi 1 (win13.ones 8) = true := by
  change rowCheck 2551 2700 1 ⟨201, 273, 88, 88, 40, 8, 34012⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win13.o9: S=158, D=215, w=69, t=69, u=32, g=1, A=797
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 726, 758, 789, 819, 848, 876, 903, 929, 954, 978, 1001, 1023, 1044, 1064, 1083, 1101, 1118, 1134, 1149, 1163, 1176, 1188, 1199, 1209, 1218, 1226, 1233, 1239, 1244, 1248, 1251, 1253]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222]
private theorem hMF_o9 : cFastB 69 69 32 284 69 69 = 1254 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1254 = 35 := by decide +kernel
private theorem hML_o9 : buildCMid 69 69 32 284 (nmin (215 + 1) 69) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1254 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 215 69 69 32 = (227601, 28260980, 10143265) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 158 69 69 32 80 136 0 = 898406 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 158 69 69 32 80 56 898406 = 7199407 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 158 69 69 32 56 0 7199407 = 10430030 := by decide +kernel
private theorem hTR_o9 : triRankFastB 158 215 69 69 32 = 10430030 := by
  apply triRankFastB_of_chunk
  rw [show 215 + 1 = 80 + 136 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 136 = 80 + 56 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 215 69 69 32 284 1 35 cML_o9 rIL_o9 1254 40 313 0 0 = (1168951, 5852481) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 215 69 69 32 284 1 35 cML_o9 rIL_o9 1254 40 273 1168951 5852481 = (7690526, 67712685) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 215 69 69 32 284 1 35 cML_o9 rIL_o9 1254 40 233 7690526 67712685 = (15435994, 274141003) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 215 69 69 32 284 1 35 cML_o9 rIL_o9 1254 40 193 15435994 274141003 = (21372723, 640789908) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 215 69 69 32 284 1 35 cML_o9 rIL_o9 1254 40 153 21372723 640789908 = (25304523, 1037918648) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 215 69 69 32 284 1 35 cML_o9 rIL_o9 1254 40 113 25304523 1037918648 = (27243534, 1307379488) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 215 69 69 32 284 1 35 cML_o9 rIL_o9 1254 40 73 27243534 1307379488 = (27614124, 1371530678) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 215 69 69 32 284 1 35 cML_o9 rIL_o9 1254 40 33 27614124 1371530678 = (27614156, 1371537465) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 215 69 69 32 284 1 35 cML_o9 rIL_o9 1254 33 0 27614156 1371537465 = (27614156, 1371537465) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 215 69 69 32 284 1 = (27614156, 1371537465) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 69 + 284 = 40 + 313 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 313 = 40 + 273 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 273 = 40 + 233 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 233 = 40 + 193 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 193 = 40 + 153 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 153 = 40 + 113 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 113 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  exact hPK_o9_8
private theorem row_o9_ok : rowCheck win13.lo win13.hi 1 (win13.ones 9) = true := by
  change rowCheck 2551 2700 1 ⟨158, 215, 69, 69, 32, 1, 797⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win13.h0: S=44, D=60, w=18, t=18, u=8, g=1, A=73
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 71, 78, 84, 89, 93, 96, 98]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97]
private theorem hMF_h0 : cFastB 18 18 8 78 18 18 = 99 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 99 = 9 := by decide +kernel
private theorem hML_h0 : buildCMid 18 18 8 78 (nmin (60 + 1) 18) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 99 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 60 18 18 8 = (5148, 176781, 59034) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 44 18 18 8 61 0 0 = 67274 := by decide +kernel
private theorem hTR_h0 : triRankFastB 44 60 18 18 8 = 67274 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 60 18 18 8 78 1 9 cML_h0 rIL_h0 99 40 56 0 0 = (119148, 1069640) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 60 18 18 8 78 1 9 cML_h0 rIL_h0 99 40 16 119148 1069640 = (164126, 2528889) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 60 18 18 8 78 1 9 cML_h0 rIL_h0 99 16 0 164126 2528889 = (164126, 2528889) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 60 18 18 8 78 1 = (164126, 2528889) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 18 + 78 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  exact hPK_h0_2
private theorem row_h0_ok : rowCheck win13.lo win13.hi 2 (win13.h0) = true := by
  change rowCheck 2551 2700 2 ⟨44, 60, 18, 18, 8, 1, 73⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win13.h1: S=112, D=152, w=49, t=49, u=23, g=12, A=142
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
private theorem row_h1_ok : rowCheck win13.lo win13.hi 2 (win13.h1) = true := by
  change rowCheck 2551 2700 2 ⟨112, 152, 49, 49, 23, 12, 142⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win13_ok : windowCheck win13 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
