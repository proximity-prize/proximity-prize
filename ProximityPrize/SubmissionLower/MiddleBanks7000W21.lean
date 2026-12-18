import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win21.o0: S=114, D=155, w=49, t=49, u=22, g=0, A=26555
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
private theorem row_o0_ok : rowCheck win21.lo win21.hi 1 (win21.ones 0) = true := by
  change rowCheck 3451 3510 1 ⟨114, 155, 49, 49, 22, 0, 26555⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win21.o1: S=130, D=177, w=56, t=56, u=25, g=1, A=60139
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 532, 556, 579, 601, 622, 642, 661, 679, 696, 712, 727, 741, 754, 766, 777, 787, 796, 804, 811, 817, 822, 826, 829, 831]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809]
private theorem hMF_o1 : cFastB 56 56 25 233 56 56 = 832 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 832 = 28 := by decide +kernel
private theorem hML_o1 : buildCMid 56 56 25 233 (nmin (177 + 1) 56) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 832 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 177 56 56 25 = (124800, 12733136, 4497922) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 130 56 56 25 80 98 0 = 724354 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 130 56 56 25 80 18 724354 = 4586567 := by decide +kernel
private theorem hTR_o1_2 : triRankChunk 130 56 56 25 18 0 4586567 = 4720232 := by decide +kernel
private theorem hTR_o1 : triRankFastB 130 177 56 56 25 = 4720232 := by
  apply triRankFastB_of_chunk
  rw [show 177 + 1 = 80 + 98 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  rw [show 98 = 80 + 18 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_1]
  exact hTR_o1_2
private theorem hPK_o1_0 : pluckerChunk 177 56 56 25 233 1 28 cML_o1 rIL_o1 832 40 249 0 0 = (942851, 4728099) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 177 56 56 25 233 1 28 cML_o1 rIL_o1 832 40 209 942851 4728099 = (5111810, 52884342) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 177 56 56 25 233 1 28 cML_o1 rIL_o1 832 40 169 5111810 52884342 = (8810788, 192155727) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 177 56 56 25 233 1 28 cML_o1 rIL_o1 832 40 129 8810788 192155727 = (11195868, 373884607) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 177 56 56 25 233 1 28 cML_o1 rIL_o1 832 40 89 11195868 373884607 = (12259858, 494875273) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 177 56 56 25 233 1 28 cML_o1 rIL_o1 832 40 49 12259858 494875273 = (12381748, 512644146) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 177 56 56 25 233 1 28 cML_o1 rIL_o1 832 40 9 12381748 512644146 = (12381748, 512644146) := by decide +kernel
private theorem hPK_o1_7 : pluckerChunk 177 56 56 25 233 1 28 cML_o1 rIL_o1 832 9 0 12381748 512644146 = (12381748, 512644146) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 177 56 56 25 233 1 = (12381748, 512644146) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 56 + 233 = 40 + 249 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 249 = 40 + 209 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 209 = 40 + 169 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 169 = 40 + 129 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 129 = 40 + 89 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 89 = 40 + 49 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  rw [show 49 = 40 + 9 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_6]
  exact hPK_o1_7
private theorem row_o1_ok : rowCheck win21.lo win21.hi 1 (win21.ones 1) = true := by
  change rowCheck 3451 3510 1 ⟨130, 177, 56, 56, 25, 1, 60139⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win21.o2: S=145, D=197, w=63, t=63, u=29, g=2, A=31399
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 644, 672, 699, 725, 750, 774, 797, 819, 840, 860, 879, 897, 914, 930, 945, 959, 972, 984, 995, 1005, 1014, 1022, 1029, 1035, 1040, 1044, 1047, 1049]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891, 921, 952, 983, 1015, 1047]
private theorem hMF_o2 : cFastB 63 63 29 260 63 63 = 1050 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 1050 = 32 := by decide +kernel
private theorem hML_o2 : buildCMid 63 63 29 260 (nmin (197 + 1) 63) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 1050 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 197 63 63 29 = (174825, 19880875, 7107770) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 145 63 63 29 80 118 0 = 830691 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 145 63 63 29 80 38 830691 = 6232575 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 145 63 63 29 38 0 6232575 = 7376750 := by decide +kernel
private theorem hTR_o2 : triRankFastB 145 197 63 63 29 = 7376750 := by
  apply triRankFastB_of_chunk
  rw [show 197 + 1 = 80 + 118 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 118 = 80 + 38 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 197 63 63 29 260 2 32 cML_o2 rIL_o2 1050 40 283 0 0 = (1055901, 6346191) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 197 63 63 29 260 2 32 cML_o2 rIL_o2 1050 40 243 1055901 6346191 = (6458841, 67502502) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 197 63 63 29 260 2 32 cML_o2 rIL_o2 1050 40 203 6458841 67502502 = (12014088, 253064268) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 197 63 63 29 260 2 32 cML_o2 rIL_o2 1050 40 163 12014088 253064268 = (15950848, 532945888) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 197 63 63 29 260 2 32 cML_o2 rIL_o2 1050 40 123 15950848 532945888 = (18207646, 780853362) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 197 63 63 29 260 2 32 cML_o2 rIL_o2 1050 40 83 18207646 780853362 = (18904906, 882454252) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 197 63 63 29 260 2 32 cML_o2 rIL_o2 1050 40 43 18904906 882454252 = (18922402, 885574063) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 197 63 63 29 260 2 32 cML_o2 rIL_o2 1050 40 3 18922402 885574063 = (18922402, 885574063) := by decide +kernel
private theorem hPK_o2_8 : pluckerChunk 197 63 63 29 260 2 32 cML_o2 rIL_o2 1050 3 0 18922402 885574063 = (18922402, 885574063) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 197 63 63 29 260 2 = (18922402, 885574063) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 63 + 260 = 40 + 283 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 283 = 40 + 243 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 243 = 40 + 203 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 203 = 40 + 163 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 163 = 40 + 123 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 123 = 40 + 83 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 83 = 40 + 43 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  rw [show 43 = 40 + 3 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_7]
  exact hPK_o2_8
private theorem row_o2_ok : rowCheck win21.lo win21.hi 1 (win21.ones 2) = true := by
  change rowCheck 3451 3510 1 ⟨145, 197, 63, 63, 29, 2, 31399⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win21.o3: S=160, D=217, w=70, t=70, u=32, g=3, A=31381
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 726, 759, 791, 822, 852, 881, 909, 936, 962, 987, 1011, 1034, 1056, 1077, 1097, 1116, 1134, 1151, 1167, 1182, 1196, 1209, 1221, 1232, 1242, 1251, 1259, 1266, 1272, 1277, 1281, 1284, 1286]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138, 1172, 1207, 1242, 1278]
private theorem hMF_o3 : cFastB 70 70 32 287 70 70 = 1287 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 1287 = 35 := by decide +kernel
private theorem hML_o3 : buildCMid 70 70 32 287 (nmin (217 + 1) 70) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 1287 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 217 70 70 32 = (235521, 29535792, 10636791) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 160 70 70 32 80 138 0 = 936665 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 160 70 70 32 80 58 936665 = 7417945 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 160 70 70 32 58 0 7417945 = 10968440 := by decide +kernel
private theorem hTR_o3 : triRankFastB 160 217 70 70 32 = 10968440 := by
  apply triRankFastB_of_chunk
  rw [show 217 + 1 = 80 + 138 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 138 = 80 + 58 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 217 70 70 32 287 3 35 cML_o3 rIL_o3 1287 40 317 0 0 = (1168951, 8190383) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 217 70 70 32 287 3 35 cML_o3 rIL_o3 1287 40 277 1168951 8190383 = (7740400, 83755224) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 217 70 70 32 287 3 35 cML_o3 rIL_o3 1287 40 237 7740400 83755224 = (15600631, 318123566) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 217 70 70 32 287 3 35 cML_o3 rIL_o3 1287 40 197 15600631 318123566 = (21559550, 710705410) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 217 70 70 32 287 3 35 cML_o3 rIL_o3 1287 40 157 21559550 710705410 = (25459970, 1120782370) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 217 70 70 32 287 3 35 cML_o3 rIL_o3 1287 40 117 25459970 1120782370 = (27319125, 1386659375) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 217 70 70 32 287 3 35 cML_o3 rIL_o3 1287 40 77 27319125 1386659375 = (27633755, 1442317927) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 217 70 70 32 287 3 35 cML_o3 rIL_o3 1287 40 37 27633755 1442317927 = (27633755, 1442317927) := by decide +kernel
private theorem hPK_o3_8 : pluckerChunk 217 70 70 32 287 3 35 cML_o3 rIL_o3 1287 37 0 27633755 1442317927 = (27633755, 1442317927) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 217 70 70 32 287 3 = (27633755, 1442317927) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 70 + 287 = 40 + 317 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 317 = 40 + 277 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 277 = 40 + 237 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 237 = 40 + 197 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 197 = 40 + 157 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 157 = 40 + 117 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 117 = 40 + 77 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  rw [show 77 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_7]
  exact hPK_o3_8
private theorem row_o3_ok : rowCheck win21.lo win21.hi 1 (win21.ones 3) = true := by
  change rowCheck 3451 3510 1 ⟨160, 217, 70, 70, 32, 3, 31381⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win21.o4: S=175, D=238, w=76, t=76, u=34, g=4, A=43929
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 735, 770, 805, 840, 875, 910, 944, 977, 1009, 1040, 1070, 1099, 1127, 1154, 1180, 1205, 1229, 1252, 1274, 1295, 1315, 1334, 1352, 1369, 1385, 1400, 1414, 1427, 1439, 1450, 1460, 1469, 1477, 1484, 1490, 1495, 1499, 1502, 1504]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266, 1302, 1339, 1376, 1414, 1452, 1491]
private theorem hMF_o4 : cFastB 76 76 34 314 76 76 = 1505 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1505 = 38 := by decide +kernel
private theorem hML_o4 : buildCMid 76 76 34 314 (nmin (238 + 1) 76) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1505 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 238 76 76 34 = (302505, 41553050, 14817355) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 175 76 76 34 80 159 0 = 963505 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 175 76 76 34 80 79 963505 = 7959315 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 175 76 76 34 79 0 7959315 = 15371440 := by decide +kernel
private theorem hTR_o4 : triRankFastB 175 238 76 76 34 = 15371440 := by
  apply triRankFastB_of_chunk
  rw [show 238 + 1 = 80 + 159 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 159 = 80 + 79 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 238 76 76 34 314 4 38 cML_o4 rIL_o4 1505 40 350 0 0 = (1287951, 10308114) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 238 76 76 34 314 4 38 cML_o4 rIL_o4 1505 40 310 1287951 10308114 = (8873456, 102108144) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 238 76 76 34 314 4 38 cML_o4 rIL_o4 1505 40 270 8873456 102108144 = (19302651, 388925873) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 238 76 76 34 314 4 38 cML_o4 rIL_o4 1505 40 230 19302651 388925873 = (27612768, 902843610) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 238 76 76 34 314 4 38 cML_o4 rIL_o4 1505 40 190 27612768 902843610 = (33520668, 1500978810) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 238 76 76 34 314 4 38 cML_o4 rIL_o4 1505 40 150 33520668 1500978810 = (37020649, 1991431213) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 238 76 76 34 314 4 38 cML_o4 rIL_o4 1505 40 110 37020649 1991431213 = (38268899, 2212286573) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 238 76 76 34 314 4 38 cML_o4 rIL_o4 1505 40 70 38268899 2212286573 = (38345913, 2228477321) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 238 76 76 34 314 4 38 cML_o4 rIL_o4 1505 40 30 38345913 2228477321 = (38345913, 2228477321) := by decide +kernel
private theorem hPK_o4_9 : pluckerChunk 238 76 76 34 314 4 38 cML_o4 rIL_o4 1505 30 0 38345913 2228477321 = (38345913, 2228477321) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 238 76 76 34 314 4 = (38345913, 2228477321) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 76 + 314 = 40 + 350 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 350 = 40 + 310 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 310 = 40 + 270 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 270 = 40 + 230 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 230 = 40 + 190 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 190 = 40 + 150 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 150 = 40 + 110 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 110 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_8]
  exact hPK_o4_9
private theorem row_o4_ok : rowCheck win21.lo win21.hi 1 (win21.ones 4) = true := by
  change rowCheck 3451 3510 1 ⟨175, 238, 76, 76, 34, 4, 43929⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win21.o5: S=189, D=257, w=82, t=82, u=37, g=5, A=56754
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 779, 817, 855, 893, 931, 969, 1007, 1045, 1082, 1118, 1153, 1187, 1220, 1252, 1283, 1313, 1342, 1370, 1397, 1423, 1448, 1472, 1495, 1517, 1538, 1558, 1577, 1595, 1612, 1628, 1643, 1657, 1670, 1682, 1693, 1703, 1712, 1720, 1727, 1733, 1738, 1742, 1745, 1747]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437, 1476, 1515, 1555, 1595, 1636, 1677, 1719]
private theorem hMF_o5 : cFastB 82 82 37 339 82 82 = 1748 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1748 = 41 := by decide +kernel
private theorem hML_o5 : buildCMid 82 82 37 339 (nmin (257 + 1) 82) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1748 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 257 82 82 37 = (379316, 56258943, 20067857) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 189 82 82 37 80 178 0 = 1029739 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 189 82 82 37 80 98 1029739 = 8599665 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 189 82 82 37 80 18 8599665 = 20614201 := by decide +kernel
private theorem hTR_o5_3 : triRankChunk 189 82 82 37 18 0 20614201 = 20815126 := by decide +kernel
private theorem hTR_o5 : triRankFastB 189 257 82 82 37 = 20815126 := by
  apply triRankFastB_of_chunk
  rw [show 257 + 1 = 80 + 178 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 178 = 80 + 98 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  rw [show 98 = 80 + 18 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_2]
  exact hTR_o5_3
private theorem hPK_o5_0 : pluckerChunk 257 82 82 37 339 5 41 cML_o5 rIL_o5 1748 40 381 0 0 = (1395051, 12557067) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 257 82 82 37 339 5 41 cML_o5 rIL_o5 1748 40 341 1395051 12557067 = (9744945, 121058852) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 257 82 82 37 339 5 41 cML_o5 rIL_o5 1748 40 301 9744945 121058852 = (23116213, 460925638) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 257 82 82 37 339 5 41 cML_o5 rIL_o5 1748 40 261 23116213 460925638 = (34188372, 1100131024) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 257 82 82 37 339 5 41 cML_o5 rIL_o5 1748 40 221 34188372 1100131024 = (42486652, 1904830184) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 257 82 82 37 339 5 41 cML_o5 rIL_o5 1748 40 181 42486652 1904830184 = (47988132, 2654614144) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 257 82 82 37 339 5 41 cML_o5 rIL_o5 1748 40 141 47988132 2654614144 = (50720602, 3131187761) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 257 82 82 37 339 5 41 cML_o5 rIL_o5 1748 40 101 50720602 3131187761 = (51301652, 3253096771) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 257 82 82 37 339 5 41 cML_o5 rIL_o5 1748 40 61 51301652 3253096771 = (51302916, 3253409981) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 257 82 82 37 339 5 41 cML_o5 rIL_o5 1748 40 21 51302916 3253409981 = (51302916, 3253409981) := by decide +kernel
private theorem hPK_o5_10 : pluckerChunk 257 82 82 37 339 5 41 cML_o5 rIL_o5 1748 21 0 51302916 3253409981 = (51302916, 3253409981) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 257 82 82 37 339 5 = (51302916, 3253409981) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 82 + 339 = 40 + 381 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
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
private theorem row_o5_ok : rowCheck win21.lo win21.hi 1 (win21.ones 5) = true := by
  change rowCheck 3451 3510 1 ⟨189, 257, 82, 82, 37, 5, 56754⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win21.o6: S=203, D=276, w=88, t=88, u=40, g=6, A=60747
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 902, 943, 984, 1025, 1066, 1107, 1148, 1189, 1229, 1268, 1306, 1343, 1379, 1414, 1448, 1481, 1513, 1544, 1574, 1603, 1631, 1658, 1684, 1709, 1733, 1756, 1778, 1799, 1819, 1838, 1856, 1873, 1889, 1904, 1918, 1931, 1943, 1954, 1964, 1973, 1981, 1988, 1994, 1999, 2003, 2006, 2008]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659, 1701, 1743, 1786, 1829, 1873, 1917, 1962, 2007]
private theorem hMF_o6 : cFastB 88 88 40 364 88 88 = 2009 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 2009 = 44 := by decide +kernel
private theorem hML_o6 : buildCMid 88 88 40 364 (nmin (276 + 1) 88) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 2009 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 276 88 88 40 = (468097, 74553990, 26600308) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 203 88 88 40 80 197 0 = 1095513 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 203 88 88 40 80 117 1095513 = 9207963 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 203 88 88 40 80 37 9207963 = 25979841 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 203 88 88 40 37 0 25979841 = 27588305 := by decide +kernel
private theorem hTR_o6 : triRankFastB 203 276 88 88 40 = 27588305 := by
  apply triRankFastB_of_chunk
  rw [show 276 + 1 = 80 + 197 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 197 = 80 + 117 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 117 = 80 + 37 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  exact hTR_o6_3
private theorem hPK_o6_0 : pluckerChunk 276 88 88 40 364 6 44 cML_o6 rIL_o6 2009 40 412 0 0 = (1502151, 15020220) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 276 88 88 40 364 6 44 cML_o6 rIL_o6 2009 40 372 1502151 15020220 = (10559591, 141604210) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 276 88 88 40 364 6 44 cML_o6 rIL_o6 2009 40 332 10559591 141604210 = (27086562, 537822116) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 276 88 88 40 364 6 44 cML_o6 rIL_o6 2009 40 292 27086562 537822116 = (41428478, 1309570981) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 276 88 88 40 364 6 44 cML_o6 rIL_o6 2009 40 252 41428478 1309570981 = (52619418, 2345732221) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 276 88 88 40 364 6 44 cML_o6 rIL_o6 2009 40 212 52619418 2345732221 = (60595958, 3399637461) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 276 88 88 40 364 6 44 cML_o6 rIL_o6 2009 40 172 60595958 3399637461 = (65358718, 4214254925) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 276 88 88 40 364 6 44 cML_o6 rIL_o6 2009 40 132 65358718 4214254925 = (67147468, 4586850866) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 276 88 88 40 364 6 44 cML_o6 rIL_o6 2009 40 92 67147468 4586850866 = (67301699, 4624269305) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 276 88 88 40 364 6 44 cML_o6 rIL_o6 2009 40 52 67301699 4624269305 = (67301699, 4624269305) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 276 88 88 40 364 6 44 cML_o6 rIL_o6 2009 40 12 67301699 4624269305 = (67301699, 4624269305) := by decide +kernel
private theorem hPK_o6_11 : pluckerChunk 276 88 88 40 364 6 44 cML_o6 rIL_o6 2009 12 0 67301699 4624269305 = (67301699, 4624269305) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 276 88 88 40 364 6 = (67301699, 4624269305) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 88 + 364 = 40 + 412 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 412 = 40 + 372 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 372 = 40 + 332 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 332 = 40 + 292 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 292 = 40 + 252 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 252 = 40 + 212 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 212 = 40 + 172 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 172 = 40 + 132 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 132 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_10]
  exact hPK_o6_11
private theorem row_o6_ok : rowCheck win21.lo win21.hi 1 (win21.ones 6) = true := by
  change rowCheck 3451 3510 1 ⟨203, 276, 88, 88, 40, 6, 60747⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win21.o7: S=217, D=295, w=94, t=94, u=43, g=7, A=56129
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1034, 1078, 1122, 1166, 1210, 1254, 1298, 1342, 1385, 1427, 1468, 1508, 1547, 1585, 1622, 1658, 1693, 1727, 1760, 1792, 1823, 1853, 1882, 1910, 1937, 1963, 1988, 2012, 2035, 2057, 2078, 2098, 2117, 2135, 2152, 2168, 2183, 2197, 2210, 2222, 2233, 2243, 2252, 2260, 2267, 2273, 2278, 2282, 2285, 2287]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852, 1896, 1941, 1986, 2032, 2078, 2125, 2172, 2220, 2268]
private theorem hMF_o7 : cFastB 94 94 43 389 94 94 = 2288 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 2288 = 47 := by decide +kernel
private theorem hML_o7 : buildCMid 94 94 43 389 (nmin (295 + 1) 94) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 2288 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 295 94 94 43 = (569712, 96978596, 34607650) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 217 94 94 43 80 216 0 = 1160994 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 217 94 94 43 80 136 1160994 = 9790902 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 217 94 94 43 80 56 9790902 = 30531567 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 217 94 94 43 56 0 30531567 = 35891285 := by decide +kernel
private theorem hTR_o7 : triRankFastB 217 295 94 94 43 = 35891285 := by
  apply triRankFastB_of_chunk
  rw [show 295 + 1 = 80 + 216 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 216 = 80 + 136 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 136 = 80 + 56 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 295 94 94 43 389 7 47 cML_o7 rIL_o7 2288 40 443 0 0 = (1609251, 17697573) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 295 94 94 43 389 7 47 cML_o7 rIL_o7 2288 40 403 1609251 17697573 = (11371391, 163771803) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 295 94 94 43 389 7 47 cML_o7 rIL_o7 2288 40 363 11371391 163771803 = (31123101, 619718769) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 295 94 94 43 389 7 47 cML_o7 rIL_o7 2288 40 323 31123101 619718769 = (49272357, 1530151049) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 295 94 94 43 389 7 47 cML_o7 rIL_o7 2288 40 283 49272357 1530151049 = (63903252, 2819590063) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 295 94 94 43 389 7 47 cML_o7 rIL_o7 2288 40 243 63903252 2819590063 = (74873652, 4221512543) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 295 94 94 43 389 7 47 cML_o7 rIL_o7 2288 40 203 74873652 4221512543 = (82183252, 5443095823) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 295 94 94 43 389 7 47 cML_o7 rIL_o7 2288 40 163 82183252 5443095823 = (85882638, 6202913999) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 295 94 94 43 389 7 47 cML_o7 rIL_o7 2288 40 123 85882638 6202913999 = (86778948, 6419662553) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 295 94 94 43 389 7 47 cML_o7 rIL_o7 2288 40 83 86778948 6419662553 = (86787838, 6422143947) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 295 94 94 43 389 7 47 cML_o7 rIL_o7 2288 40 43 86787838 6422143947 = (86787838, 6422143947) := by decide +kernel
private theorem hPK_o7_11 : pluckerChunk 295 94 94 43 389 7 47 cML_o7 rIL_o7 2288 40 3 86787838 6422143947 = (86787838, 6422143947) := by decide +kernel
private theorem hPK_o7_12 : pluckerChunk 295 94 94 43 389 7 47 cML_o7 rIL_o7 2288 3 0 86787838 6422143947 = (86787838, 6422143947) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 295 94 94 43 389 7 = (86787838, 6422143947) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 94 + 389 = 40 + 443 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 443 = 40 + 403 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 403 = 40 + 363 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 363 = 40 + 323 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 323 = 40 + 283 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 283 = 40 + 243 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 243 = 40 + 203 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 203 = 40 + 163 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 163 = 40 + 123 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 123 = 40 + 83 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  rw [show 83 = 40 + 43 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_10]
  rw [show 43 = 40 + 3 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_11]
  exact hPK_o7_12
private theorem row_o7_ok : rowCheck win21.lo win21.hi 1 (win21.ones 7) = true := by
  change rowCheck 3451 3510 1 ⟨217, 295, 94, 94, 43, 7, 56129⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win21.o8: S=230, D=313, w=100, t=100, u=46, g=8, A=58205
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1175, 1222, 1269, 1316, 1363, 1410, 1457, 1504, 1550, 1595, 1639, 1682, 1724, 1765, 1805, 1844, 1882, 1919, 1955, 1990, 2024, 2057, 2089, 2120, 2150, 2179, 2207, 2234, 2260, 2285, 2309, 2332, 2354, 2375, 2395, 2414, 2432, 2449, 2465, 2480, 2494, 2507, 2519, 2530, 2540, 2549, 2557, 2564, 2570, 2575, 2579, 2582, 2584]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101, 2148, 2196, 2244, 2293, 2342, 2392, 2442, 2493, 2544]
private theorem hMF_o8 : cFastB 100 100 46 413 100 100 = 2585 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 2585 = 50 := by decide +kernel
private theorem hML_o8 : buildCMid 100 100 46 413 (nmin (313 + 1) 100) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 2585 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 313 100 100 46 = (682440, 123299330, 44124916) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 230 100 100 46 80 234 0 = 1226343 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 230 100 100 46 80 154 1226343 = 10355244 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 230 100 100 46 80 74 10355244 = 33962677 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 230 100 100 46 74 0 33962677 = 45470528 := by decide +kernel
private theorem hTR_o8 : triRankFastB 230 313 100 100 46 = 45470528 := by
  apply triRankFastB_of_chunk
  rw [show 313 + 1 = 80 + 234 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 234 = 80 + 154 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 154 = 80 + 74 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 313 100 100 46 413 8 50 cML_o8 rIL_o8 2585 40 473 0 0 = (1710401, 20517887) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 313 100 100 46 413 8 50 cML_o8 rIL_o8 2585 40 433 1710401 20517887 = (12138091, 186873007) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 313 100 100 46 413 8 50 cML_o8 rIL_o8 2585 40 393 12138091 186873007 = (34983640, 703863877) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 313 100 100 46 413 8 50 cML_o8 rIL_o8 2585 40 353 34983640 703863877 = (57403444, 1753731208) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 313 100 100 46 413 8 50 cML_o8 rIL_o8 2585 40 313 57403444 1753731208 = (75959230, 3306160129) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 313 100 100 46 413 8 50 cML_o8 rIL_o8 2585 40 273 75959230 3306160129 = (90383130, 5085401429) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 313 100 100 46 413 8 50 cML_o8 rIL_o8 2585 40 233 90383130 5085401429 = (100671030, 6761210729) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 313 100 100 46 413 8 50 cML_o8 rIL_o8 2585 40 193 100671030 6761210729 = (106826024, 8003399923) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 313 100 100 46 413 8 50 cML_o8 rIL_o8 2585 40 153 106826024 8003399923 = (109216164, 8575742557) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 313 100 100 46 413 8 50 cML_o8 rIL_o8 2585 40 113 109216164 8575742557 = (109472660, 8646231578) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 313 100 100 46 413 8 50 cML_o8 rIL_o8 2585 40 73 109472660 8646231578 = (109472660, 8646231578) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 313 100 100 46 413 8 50 cML_o8 rIL_o8 2585 40 33 109472660 8646231578 = (109472660, 8646231578) := by decide +kernel
private theorem hPK_o8_12 : pluckerChunk 313 100 100 46 413 8 50 cML_o8 rIL_o8 2585 33 0 109472660 8646231578 = (109472660, 8646231578) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 313 100 100 46 413 8 = (109472660, 8646231578) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 100 + 413 = 40 + 473 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 473 = 40 + 433 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 433 = 40 + 393 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 393 = 40 + 353 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 353 = 40 + 313 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 313 = 40 + 273 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 273 = 40 + 233 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 233 = 40 + 193 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 193 = 40 + 153 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 153 = 40 + 113 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 113 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_11]
  exact hPK_o8_12
private theorem row_o8_ok : rowCheck win21.lo win21.hi 1 (win21.ones 8) = true := by
  change rowCheck 3451 3510 1 ⟨230, 313, 100, 100, 46, 8, 58205⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win21.o9: S=190, D=258, w=84, t=84, u=39, g=1, A=797
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 860, 900, 940, 980, 1020, 1060, 1099, 1137, 1174, 1210, 1245, 1279, 1312, 1344, 1375, 1405, 1434, 1462, 1489, 1515, 1540, 1564, 1587, 1609, 1630, 1650, 1669, 1687, 1704, 1720, 1735, 1749, 1762, 1774, 1785, 1795, 1804, 1812, 1819, 1825, 1830, 1834, 1837, 1839]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222, 1257, 1293, 1329, 1366, 1403, 1441, 1479, 1518, 1557, 1597, 1637, 1678, 1719, 1761, 1803]
private theorem hMF_o9 : cFastB 84 84 39 342 84 84 = 1840 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1840 = 42 := by decide +kernel
private theorem hML_o9 : buildCMid 84 84 39 342 (nmin (258 + 1) 84) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1840 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 258 84 84 39 = (399280, 59607260, 21673020) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 190 84 84 39 80 179 0 = 1124497 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 190 84 84 39 80 99 1124497 = 9117085 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 190 84 84 39 80 19 9117085 = 21752680 := by decide +kernel
private theorem hTR_o9_3 : triRankChunk 190 84 84 39 19 0 21752680 = 21987425 := by decide +kernel
private theorem hTR_o9 : triRankFastB 190 258 84 84 39 = 21987425 := by
  apply triRankFastB_of_chunk
  rw [show 258 + 1 = 80 + 179 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 179 = 80 + 99 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  rw [show 99 = 80 + 19 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_2]
  exact hTR_o9_3
private theorem hPK_o9_0 : pluckerChunk 258 84 84 39 342 1 42 cML_o9 rIL_o9 1840 40 386 0 0 = (1424801, 7124808) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 258 84 84 39 342 1 42 cML_o9 rIL_o9 1840 40 346 1424801 7124808 = (9973291, 83940498) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 258 84 84 39 342 1 42 cML_o9 rIL_o9 1840 40 306 9973291 83940498 = (24502486, 356198440) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 258 84 84 39 342 1 42 cML_o9 rIL_o9 1840 40 266 24502486 356198440 = (37018354, 933887407) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 258 84 84 39 342 1 42 cML_o9 rIL_o9 1840 40 226 37018354 933887407 = (46684563, 1748616858) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 258 84 84 39 342 1 42 cML_o9 rIL_o9 1840 40 186 46684563 1748616858 = (53406803, 2580034098) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 258 84 84 39 342 1 42 cML_o9 rIL_o9 1840 40 146 53406803 2580034098 = (57193678, 3194222836) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 258 84 84 39 342 1 42 cML_o9 rIL_o9 1840 40 106 57193678 3194222836 = (58408178, 3435480968) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 258 84 84 39 342 1 42 cML_o9 rIL_o9 1840 40 66 58408178 3435480968 = (58460928, 3447759168) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 258 84 84 39 342 1 42 cML_o9 rIL_o9 1840 40 26 58460928 3447759168 = (58460928, 3447759168) := by decide +kernel
private theorem hPK_o9_10 : pluckerChunk 258 84 84 39 342 1 42 cML_o9 rIL_o9 1840 26 0 58460928 3447759168 = (58460928, 3447759168) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 258 84 84 39 342 1 = (58460928, 3447759168) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 84 + 342 = 40 + 386 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 386 = 40 + 346 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 346 = 40 + 306 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 306 = 40 + 266 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 266 = 40 + 226 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 226 = 40 + 186 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 186 = 40 + 146 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 146 = 40 + 106 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  rw [show 106 = 40 + 66 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_8]
  rw [show 66 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_9]
  exact hPK_o9_10
private theorem row_o9_ok : rowCheck win21.lo win21.hi 1 (win21.ones 9) = true := by
  change rowCheck 3451 3510 1 ⟨190, 258, 84, 84, 39, 1, 797⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win21.h0: S=35, D=48, w=14, t=14, u=6, g=1, A=68
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 48, 53, 57, 60, 62]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61]
private theorem hMF_h0 : cFastB 14 14 6 62 14 14 = 63 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 63 = 7 := by decide +kernel
private theorem hML_h0 : buildCMid 14 14 6 62 (nmin (48 + 1) 14) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 63 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 48 14 14 6 = (2646, 72429, 23436) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 35 14 14 6 49 0 0 = 27566 := by decide +kernel
private theorem hTR_h0 : triRankFastB 35 48 14 14 6 = 27566 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 48 14 14 6 62 1 7 cML_h0 rIL_h0 63 40 36 0 0 = (58538, 596779) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 48 14 14 6 62 1 7 cML_h0 rIL_h0 63 36 0 58538 596779 = (66238, 844996) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 48 14 14 6 62 1 = (66238, 844996) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 14 + 62 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  exact hPK_h0_1
private theorem row_h0_ok : rowCheck win21.lo win21.hi 2 (win21.h0) = true := by
  change rowCheck 3451 3510 2 ⟨35, 48, 14, 14, 6, 1, 68⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win21.h1: S=108, D=147, w=47, t=47, u=22, g=13, A=153
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 367, 388, 408, 427, 445, 462, 478, 493, 507, 520, 532, 543, 553, 562, 570, 577, 583, 588, 592, 595, 597]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352, 377, 403, 429, 456, 483, 511, 539, 568, 597]
private theorem hMF_h1 : cFastB 47 47 22 194 47 47 = 598 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 598 = 24 := by decide +kernel
private theorem hML_h1 : buildCMid 47 47 22 194 (nmin (147 + 1) 47) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 13 598 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 147 47 47 22 = (74451, 6316973, 2256622) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 108 47 47 22 80 68 0 = 639436 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 108 47 47 22 68 0 639436 = 2339317 := by decide +kernel
private theorem hTR_h1 : triRankFastB 108 147 47 47 22 = 2339317 := by
  apply triRankFastB_of_chunk
  rw [show 147 + 1 = 80 + 68 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  exact hTR_h1_1
private theorem hPK_h1_0 : pluckerChunk 147 47 47 22 194 13 24 cML_h1 rIL_h1 598 40 201 0 0 = (692951, 11800773) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 147 47 47 22 194 13 24 cML_h1 rIL_h1 598 40 161 692951 11800773 = (2859276, 78546297) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 147 47 47 22 194 13 24 cML_h1 rIL_h1 598 40 121 2859276 78546297 = (4152196, 166917957) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 147 47 47 22 194 13 24 cML_h1 rIL_h1 598 40 81 4152196 166917957 = (4515876, 204700990) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 147 47 47 22 194 13 24 cML_h1 rIL_h1 598 40 41 4515876 204700990 = (4516901, 204842959) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 147 47 47 22 194 13 24 cML_h1 rIL_h1 598 40 1 4516901 204842959 = (4516901, 204842959) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 147 47 47 22 194 13 24 cML_h1 rIL_h1 598 1 0 4516901 204842959 = (4516901, 204842959) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 147 47 47 22 194 13 = (4516901, 204842959) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 47 + 194 = 40 + 201 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 201 = 40 + 161 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 161 = 40 + 121 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 121 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  exact hPK_h1_6
private theorem row_h1_ok : rowCheck win21.lo win21.hi 2 (win21.h1) = true := by
  change rowCheck 3451 3510 2 ⟨108, 147, 47, 47, 22, 13, 153⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win21_ok : windowCheck win21 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
