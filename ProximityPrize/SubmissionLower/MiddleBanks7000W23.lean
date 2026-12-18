import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win23.o0: S=114, D=155, w=49, t=49, u=22, g=0, A=27042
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
private theorem row_o0_ok : rowCheck win23.lo win23.hi 1 (win23.ones 0) = true := by
  change rowCheck 3550 3569 1 ⟨114, 155, 49, 49, 22, 0, 27042⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win23.o1: S=130, D=177, w=56, t=56, u=26, g=1, A=34978
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 512, 537, 561, 584, 606, 627, 647, 666, 684, 701, 717, 732, 746, 759, 771, 782, 792, 801, 809, 816, 822, 827, 831, 834, 836]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809]
private theorem hMF_o1 : cFastB 56 56 26 233 56 56 = 837 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 837 = 28 := by decide +kernel
private theorem hML_o1 : buildCMid 56 56 26 233 (nmin (177 + 1) 56) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 837 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 177 56 56 26 = (125550, 12810006, 4538412) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 130 56 56 26 80 98 0 = 728769 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 130 56 56 26 80 18 728769 = 4614612 := by decide +kernel
private theorem hTR_o1_2 : triRankChunk 130 56 56 26 18 0 4614612 = 4748277 := by decide +kernel
private theorem hTR_o1 : triRankFastB 130 177 56 56 26 = 4748277 := by
  apply triRankFastB_of_chunk
  rw [show 177 + 1 = 80 + 98 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  rw [show 98 = 80 + 18 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_1]
  exact hTR_o1_2
private theorem hPK_o1_0 : pluckerChunk 177 56 56 26 233 1 28 cML_o1 rIL_o1 837 40 249 0 0 = (942851, 4728099) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 177 56 56 26 233 1 28 cML_o1 rIL_o1 837 40 209 942851 4728099 = (5131302, 52899123) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 177 56 56 26 233 1 28 cML_o1 rIL_o1 837 40 169 5131302 52899123 = (8856341, 192694592) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 177 56 56 26 233 1 28 cML_o1 rIL_o1 837 40 129 8856341 192694592 = (11259521, 375508172) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 177 56 56 26 233 1 28 cML_o1 rIL_o1 837 40 89 11259521 375508172 = (12333611, 497511220) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 177 56 56 26 233 1 28 cML_o1 rIL_o1 837 40 49 12333611 497511220 = (12457826, 515601170) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 177 56 56 26 233 1 28 cML_o1 rIL_o1 837 40 9 12457826 515601170 = (12457826, 515601170) := by decide +kernel
private theorem hPK_o1_7 : pluckerChunk 177 56 56 26 233 1 28 cML_o1 rIL_o1 837 9 0 12457826 515601170 = (12457826, 515601170) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 177 56 56 26 233 1 = (12457826, 515601170) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 56 + 233 = 40 + 249 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 249 = 40 + 209 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 209 = 40 + 169 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 169 = 40 + 129 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 129 = 40 + 89 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 89 = 40 + 49 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  rw [show 49 = 40 + 9 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_6]
  exact hPK_o1_7
private theorem row_o1_ok : rowCheck win23.lo win23.hi 1 (win23.ones 1) = true := by
  change rowCheck 3550 3569 1 ⟨130, 177, 56, 56, 26, 1, 34978⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win23.o2: S=146, D=199, w=63, t=63, u=29, g=2, A=32007
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 644, 672, 699, 725, 750, 774, 797, 819, 840, 860, 879, 897, 914, 930, 945, 959, 972, 984, 995, 1005, 1014, 1022, 1029, 1035, 1040, 1044, 1047, 1049]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891, 921, 952, 983, 1015, 1047]
private theorem hMF_o2 : cFastB 63 63 29 262 63 63 = 1050 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 1050 = 32 := by decide +kernel
private theorem hML_o2 : buildCMid 63 63 29 262 (nmin (199 + 1) 63) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 1050 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 199 63 63 29 = (176925, 20297725, 7195380) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 146 63 63 29 80 120 0 = 799413 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 146 63 63 29 80 40 799413 = 6184594 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 146 63 63 29 40 0 6184594 = 7497069 := by decide +kernel
private theorem hTR_o2 : triRankFastB 146 199 63 63 29 = 7497069 := by
  apply triRankFastB_of_chunk
  rw [show 199 + 1 = 80 + 120 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 120 = 80 + 40 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 199 63 63 29 262 2 32 cML_o2 rIL_o2 1050 40 285 0 0 = (1067801, 6417269) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 199 63 63 29 262 2 32 cML_o2 rIL_o2 1050 40 245 1067801 6417269 = (6539231, 68341280) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 199 63 63 29 262 2 32 cML_o2 rIL_o2 1050 40 205 6539231 68341280 = (12178478, 256778552) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 199 63 63 29 262 2 32 cML_o2 rIL_o2 1050 40 165 12178478 256778552 = (16199238, 542772652) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 199 63 63 29 262 2 32 cML_o2 rIL_o2 1050 40 125 16199238 542772652 = (18540003, 800148217) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 199 63 63 29 262 2 32 cML_o2 rIL_o2 1050 40 85 18540003 800148217 = (19302503, 911508922) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 199 63 63 29 262 2 32 cML_o2 rIL_o2 1050 40 45 19302503 911508922 = (19327730, 916009586) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 199 63 63 29 262 2 32 cML_o2 rIL_o2 1050 40 5 19327730 916009586 = (19327730, 916009586) := by decide +kernel
private theorem hPK_o2_8 : pluckerChunk 199 63 63 29 262 2 32 cML_o2 rIL_o2 1050 5 0 19327730 916009586 = (19327730, 916009586) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 199 63 63 29 262 2 = (19327730, 916009586) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 63 + 262 = 40 + 285 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 285 = 40 + 245 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 245 = 40 + 205 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 205 = 40 + 165 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 165 = 40 + 125 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 125 = 40 + 85 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 85 = 40 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  rw [show 45 = 40 + 5 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_7]
  exact hPK_o2_8
private theorem row_o2_ok : rowCheck win23.lo win23.hi 1 (win23.ones 2) = true := by
  change rowCheck 3550 3569 1 ⟨146, 199, 63, 63, 29, 2, 32007⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win23.o3: S=161, D=219, w=70, t=70, u=32, g=3, A=28369
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 726, 759, 791, 822, 852, 881, 909, 936, 962, 987, 1011, 1034, 1056, 1077, 1097, 1116, 1134, 1151, 1167, 1182, 1196, 1209, 1221, 1232, 1242, 1251, 1259, 1266, 1272, 1277, 1281, 1284, 1286]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138, 1172, 1207, 1242, 1278]
private theorem hMF_o3 : cFastB 70 70 32 289 70 70 = 1287 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 1287 = 35 := by decide +kernel
private theorem hML_o3 : buildCMid 70 70 32 289 (nmin (219 + 1) 70) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 1287 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 219 70 70 32 = (238095, 30098211, 10756097) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 161 70 70 32 80 140 0 = 901770 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 161 70 70 32 80 60 901770 = 7301223 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 161 70 70 32 60 0 7301223 = 11130752 := by decide +kernel
private theorem hTR_o3 : triRankFastB 161 219 70 70 32 = 11130752 := by
  apply triRankFastB_of_chunk
  rw [show 219 + 1 = 80 + 140 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 140 = 80 + 60 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 219 70 70 32 289 3 35 cML_o3 rIL_o3 1287 40 319 0 0 = (1180851, 8273361) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 219 70 70 32 289 3 35 cML_o3 rIL_o3 1287 40 279 1180851 8273361 = (7827014, 84684202) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 219 70 70 32 289 3 35 cML_o3 rIL_o3 1287 40 239 7827014 84684202 = (15790205, 322173762) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 219 70 70 32 289 3 35 cML_o3 rIL_o3 1287 40 199 15790205 322173762 = (21852084, 721679448) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 219 70 70 32 289 3 35 cML_o3 rIL_o3 1287 40 159 21852084 721679448 = (25855464, 1142797248) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 219 70 70 32 289 3 35 cML_o3 rIL_o3 1287 40 119 25855464 1142797248 = (27813065, 1423091000) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 219 70 70 32 289 3 35 cML_o3 rIL_o3 1287 40 79 27813065 1423091000 = (28175355, 1487348623) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 219 70 70 32 289 3 35 cML_o3 rIL_o3 1287 40 39 28175355 1487348623 = (28175364, 1487350581) := by decide +kernel
private theorem hPK_o3_8 : pluckerChunk 219 70 70 32 289 3 35 cML_o3 rIL_o3 1287 39 0 28175364 1487350581 = (28175364, 1487350581) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 219 70 70 32 289 3 = (28175364, 1487350581) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 70 + 289 = 40 + 319 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 319 = 40 + 279 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 279 = 40 + 239 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 239 = 40 + 199 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 199 = 40 + 159 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 159 = 40 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 119 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_7]
  exact hPK_o3_8
private theorem row_o3_ok : rowCheck win23.lo win23.hi 1 (win23.ones 3) = true := by
  change rowCheck 3550 3569 1 ⟨161, 219, 70, 70, 32, 3, 28369⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win23.o4: S=175, D=238, w=77, t=77, u=35, g=4, A=36512
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 738, 774, 810, 846, 882, 918, 953, 987, 1020, 1052, 1083, 1113, 1142, 1170, 1197, 1223, 1248, 1272, 1295, 1317, 1338, 1358, 1377, 1395, 1412, 1428, 1443, 1457, 1470, 1482, 1493, 1503, 1512, 1520, 1527, 1533, 1538, 1542, 1545, 1547]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266, 1302, 1339, 1376, 1414, 1452, 1491, 1530]
private theorem hMF_o4 : cFastB 77 77 35 315 77 77 = 1548 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1548 = 39 := by decide +kernel
private theorem hML_o4 : buildCMid 77 77 35 315 (nmin (238 + 1) 77) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1548 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 238 77 77 35 = (310374, 42706482, 15417612) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 175 77 77 35 80 159 0 = 1008493 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 175 77 77 35 80 79 1008493 = 8211852 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 175 77 77 35 79 0 8211852 = 15734100 := by decide +kernel
private theorem hTR_o4 : triRankFastB 175 238 77 77 35 = 15734100 := by
  apply triRankFastB_of_chunk
  rw [show 238 + 1 = 80 + 159 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 159 = 80 + 79 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 238 77 77 35 315 4 39 cML_o4 rIL_o4 1548 40 352 0 0 = (1287951, 10308114) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 238 77 77 35 315 4 39 cML_o4 rIL_o4 1548 40 312 1287951 10308114 = (8902719, 102123240) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 238 77 77 35 315 4 39 cML_o4 rIL_o4 1548 40 272 8902719 102123240 = (19644743, 389945877) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 238 77 77 35 315 4 39 cML_o4 rIL_o4 1548 40 232 19644743 389945877 = (28234483, 911047490) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 238 77 77 35 315 4 39 cML_o4 rIL_o4 1548 40 192 28234483 911047490 = (34355523, 1523284050) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 238 77 77 35 315 4 39 cML_o4 rIL_o4 1548 40 152 34355523 1523284050 = (37999844, 2029546532) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 238 77 77 35 315 4 39 cML_o4 rIL_o4 1548 40 112 37999844 2029546532 = (39323634, 2262245871) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 238 77 77 35 315 4 39 cML_o4 rIL_o4 1548 40 72 39323634 2262245871 = (39412948, 2280923757) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 238 77 77 35 315 4 39 cML_o4 rIL_o4 1548 40 32 39412948 2280923757 = (39412948, 2280923757) := by decide +kernel
private theorem hPK_o4_9 : pluckerChunk 238 77 77 35 315 4 39 cML_o4 rIL_o4 1548 32 0 39412948 2280923757 = (39412948, 2280923757) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 238 77 77 35 315 4 = (39412948, 2280923757) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 77 + 315 = 40 + 352 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 352 = 40 + 312 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 312 = 40 + 272 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 272 = 40 + 232 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 232 = 40 + 192 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 192 = 40 + 152 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 152 = 40 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 112 = 40 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  rw [show 72 = 40 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_8]
  exact hPK_o4_9
private theorem row_o4_ok : rowCheck win23.lo win23.hi 1 (win23.ones 4) = true := by
  change rowCheck 3550 3569 1 ⟨175, 238, 77, 77, 35, 4, 36512⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win23.o5: S=190, D=258, w=83, t=83, u=38, g=5, A=37826
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 819, 858, 897, 936, 975, 1014, 1053, 1091, 1128, 1164, 1199, 1233, 1266, 1298, 1329, 1359, 1388, 1416, 1443, 1469, 1494, 1518, 1541, 1563, 1584, 1604, 1623, 1641, 1658, 1674, 1689, 1703, 1716, 1728, 1739, 1749, 1758, 1766, 1773, 1779, 1784, 1788, 1791, 1793]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437, 1476, 1515, 1555, 1595, 1636, 1677, 1719, 1761]
private theorem hMF_o5 : cFastB 83 83 38 341 83 83 = 1794 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1794 = 42 := by decide +kernel
private theorem hML_o5 : buildCMid 83 83 38 341 (nmin (258 + 1) 83) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1794 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 258 83 83 38 = (390195, 58159985, 20914465) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 190 83 83 38 80 179 0 = 1076522 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 190 83 83 38 80 99 1076522 = 8857364 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 190 83 83 38 80 19 8857364 = 21298724 := by decide +kernel
private theorem hTR_o5_3 : triRankChunk 190 83 83 38 19 0 21298724 = 21533469 := by decide +kernel
private theorem hTR_o5 : triRankFastB 190 258 83 83 38 = 21533469 := by
  apply triRankFastB_of_chunk
  rw [show 258 + 1 = 80 + 179 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 179 = 80 + 99 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  rw [show 99 = 80 + 19 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_2]
  exact hTR_o5_3
private theorem hPK_o5_0 : pluckerChunk 258 83 83 38 341 5 42 cML_o5 rIL_o5 1794 40 384 0 0 = (1401001, 12610456) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 258 83 83 38 341 5 42 cML_o5 rIL_o5 1794 40 344 1401001 12610456 = (9792232, 121614591) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 258 83 83 38 341 5 42 cML_o5 rIL_o5 1794 40 304 9792232 121614591 = (23574233, 464032279) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 258 83 83 38 341 5 42 cML_o5 rIL_o5 1794 40 264 23574233 464032279 = (35054659, 1114040628) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 258 83 83 38 341 5 42 cML_o5 rIL_o5 1794 40 224 35054659 1114040628 = (43693739, 1941402168) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 258 83 83 38 341 5 42 cML_o5 rIL_o5 1794 40 184 43693739 1941402168 = (49462419, 2720762108) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 258 83 83 38 341 5 42 cML_o5 rIL_o5 1794 40 144 49462419 2720762108 = (52385059, 3227243336) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 258 83 83 38 341 5 42 cML_o5 rIL_o5 1794 40 104 52385059 3227243336 = (53052359, 3366670156) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 258 83 83 38 341 5 42 cML_o5 rIL_o5 1794 40 64 53052359 3366670156 = (53055611, 3367470108) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 258 83 83 38 341 5 42 cML_o5 rIL_o5 1794 40 24 53055611 3367470108 = (53055611, 3367470108) := by decide +kernel
private theorem hPK_o5_10 : pluckerChunk 258 83 83 38 341 5 42 cML_o5 rIL_o5 1794 24 0 53055611 3367470108 = (53055611, 3367470108) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 258 83 83 38 341 5 = (53055611, 3367470108) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 83 + 341 = 40 + 384 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 384 = 40 + 344 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 344 = 40 + 304 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 304 = 40 + 264 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 264 = 40 + 224 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 224 = 40 + 184 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 184 = 40 + 144 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 144 = 40 + 104 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 104 = 40 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  rw [show 64 = 40 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_9]
  exact hPK_o5_10
private theorem row_o5_ok : rowCheck win23.lo win23.hi 1 (win23.ones 5) = true := by
  change rowCheck 3550 3569 1 ⟨190, 258, 83, 83, 38, 5, 37826⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win23.o6: S=204, D=277, w=89, t=89, u=41, g=6, A=50821
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 945, 987, 1029, 1071, 1113, 1155, 1197, 1238, 1278, 1317, 1355, 1392, 1428, 1463, 1497, 1530, 1562, 1593, 1623, 1652, 1680, 1707, 1733, 1758, 1782, 1805, 1827, 1848, 1868, 1887, 1905, 1922, 1938, 1953, 1967, 1980, 1992, 2003, 2013, 2022, 2030, 2037, 2043, 2048, 2052, 2055, 2057]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659, 1701, 1743, 1786, 1829, 1873, 1917, 1962, 2007, 2053]
private theorem hMF_o6 : cFastB 89 89 41 366 89 89 = 2058 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 2058 = 45 := by decide +kernel
private theorem hML_o6 : buildCMid 89 89 41 366 (nmin (277 + 1) 89) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 2058 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 277 89 89 41 = (480543, 76890310, 27639717) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 204 89 89 41 80 198 0 = 1144090 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 204 89 89 41 80 118 1144090 = 9471156 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 204 89 89 41 80 38 9471156 = 26729952 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 204 89 89 41 38 0 26729952 = 28471302 := by decide +kernel
private theorem hTR_o6 : triRankFastB 204 277 89 89 41 = 28471302 := by
  apply triRankFastB_of_chunk
  rw [show 277 + 1 = 80 + 198 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 198 = 80 + 118 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 118 = 80 + 38 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  exact hTR_o6_3
private theorem hPK_o6_0 : pluckerChunk 277 89 89 41 366 6 45 cML_o6 rIL_o6 2058 40 415 0 0 = (1508101, 15079559) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 277 89 89 41 366 6 45 cML_o6 rIL_o6 2058 40 375 1508101 15079559 = (10604691, 142203999) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 277 89 89 41 366 6 45 cML_o6 rIL_o6 2058 40 335 10604691 142203999 = (27540369, 540895230) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 277 89 89 41 366 6 45 cML_o6 rIL_o6 2058 40 295 27540369 540895230 = (42360548, 1322978677) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 277 89 89 41 366 6 45 cML_o6 rIL_o6 2058 40 255 42360548 1322978677 = (53964267, 2383464253) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 277 89 89 41 366 6 45 cML_o6 rIL_o6 2058 40 215 53964267 2383464253 = (62275187, 3471666513) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 277 89 89 41 366 6 45 cML_o6 rIL_o6 2058 40 175 62275187 3471666513 = (67293716, 4324240414) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 277 89 89 41 366 6 45 cML_o6 rIL_o6 2058 40 135 67293716 4324240414 = (69243176, 4728241954) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 277 89 89 41 366 6 45 cML_o6 rIL_o6 2058 40 95 69243176 4728241954 = (69435471, 4774709588) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 277 89 89 41 366 6 45 cML_o6 rIL_o6 2058 40 55 69435471 4774709588 = (69435471, 4774709588) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 277 89 89 41 366 6 45 cML_o6 rIL_o6 2058 40 15 69435471 4774709588 = (69435471, 4774709588) := by decide +kernel
private theorem hPK_o6_11 : pluckerChunk 277 89 89 41 366 6 45 cML_o6 rIL_o6 2058 15 0 69435471 4774709588 = (69435471, 4774709588) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 277 89 89 41 366 6 = (69435471, 4774709588) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 89 + 366 = 40 + 415 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 415 = 40 + 375 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 375 = 40 + 335 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 335 = 40 + 295 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 295 = 40 + 255 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 255 = 40 + 215 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 215 = 40 + 175 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 175 = 40 + 135 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 135 = 40 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 95 = 40 + 55 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  rw [show 55 = 40 + 15 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_10]
  exact hPK_o6_11
private theorem row_o6_ok : rowCheck win23.lo win23.hi 1 (win23.ones 6) = true := by
  change rowCheck 3550 3569 1 ⟨204, 277, 89, 89, 41, 6, 50821⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win23.o7: S=219, D=298, w=95, t=95, u=43, g=7, A=52605
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1034, 1078, 1122, 1166, 1210, 1254, 1298, 1342, 1386, 1429, 1471, 1512, 1552, 1591, 1629, 1666, 1702, 1737, 1771, 1804, 1836, 1867, 1897, 1926, 1954, 1981, 2007, 2032, 2056, 2079, 2101, 2122, 2142, 2161, 2179, 2196, 2212, 2227, 2241, 2254, 2266, 2277, 2287, 2296, 2304, 2311, 2317, 2322, 2326, 2329, 2331]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852, 1896, 1941, 1986, 2032, 2078, 2125, 2172, 2220, 2268, 2317]
private theorem hMF_o7 : cFastB 95 95 43 393 95 95 = 2332 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 2332 = 48 := by decide +kernel
private theorem hML_o7 : buildCMid 95 95 43 393 (nmin (298 + 1) 95) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 2332 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 298 95 95 43 = (586498, 100856668, 35977854) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 219 95 95 43 80 219 0 = 1162341 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 219 95 95 43 80 139 1162341 = 9836736 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 219 95 95 43 80 59 9836736 = 31042276 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 219 95 95 43 59 0 31042276 = 37237575 := by decide +kernel
private theorem hTR_o7 : triRankFastB 219 298 95 95 43 = 37237575 := by
  apply triRankFastB_of_chunk
  rw [show 298 + 1 = 80 + 219 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 219 = 80 + 139 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 139 = 80 + 59 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 298 95 95 43 393 7 48 cML_o7 rIL_o7 2332 40 448 0 0 = (1627101, 17893440) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 298 95 95 43 393 7 48 cML_o7 rIL_o7 2332 40 408 1627101 17893440 = (11506691, 165706470) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 298 95 95 43 393 7 48 cML_o7 rIL_o7 2332 40 368 11506691 165706470 = (31767217, 627990083) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 298 95 95 43 393 7 48 cML_o7 rIL_o7 2332 40 328 31767217 627990083 = (50580477, 1555919804) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 298 95 95 43 393 7 48 cML_o7 rIL_o7 2332 40 288 50580477 1555919804 = (65826796, 2883431804) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 298 95 95 43 393 7 48 cML_o7 rIL_o7 2332 40 248 65826796 2883431804 = (77342516, 4342969044) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 298 95 95 43 393 7 48 cML_o7 rIL_o7 2332 40 208 77342516 4342969044 = (85127036, 5636119084) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 298 95 95 43 393 7 48 cML_o7 rIL_o7 2332 40 168 85127036 5636119084 = (89215706, 6472362464) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 298 95 95 43 393 7 48 cML_o7 rIL_o7 2332 40 128 89215706 6472362464 = (90323506, 6739643016) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 298 95 95 43 393 7 48 cML_o7 rIL_o7 2332 40 88 90323506 6739643016 = (90346592, 6746050578) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 298 95 95 43 393 7 48 cML_o7 rIL_o7 2332 40 48 90346592 6746050578 = (90346592, 6746050578) := by decide +kernel
private theorem hPK_o7_11 : pluckerChunk 298 95 95 43 393 7 48 cML_o7 rIL_o7 2332 40 8 90346592 6746050578 = (90346592, 6746050578) := by decide +kernel
private theorem hPK_o7_12 : pluckerChunk 298 95 95 43 393 7 48 cML_o7 rIL_o7 2332 8 0 90346592 6746050578 = (90346592, 6746050578) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 298 95 95 43 393 7 = (90346592, 6746050578) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 95 + 393 = 40 + 448 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 448 = 40 + 408 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 408 = 40 + 368 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 368 = 40 + 328 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 328 = 40 + 288 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 288 = 40 + 248 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 248 = 40 + 208 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 208 = 40 + 168 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 168 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_10]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_11]
  exact hPK_o7_12
private theorem row_o7_ok : rowCheck win23.lo win23.hi 1 (win23.ones 7) = true := by
  change rowCheck 3550 3569 1 ⟨219, 298, 95, 95, 43, 7, 52605⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win23.o8: S=231, D=314, w=102, t=102, u=47, g=8, A=49936
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1224, 1272, 1320, 1368, 1416, 1464, 1512, 1560, 1607, 1653, 1698, 1742, 1785, 1827, 1868, 1908, 1947, 1985, 2022, 2058, 2093, 2127, 2160, 2192, 2223, 2253, 2282, 2310, 2337, 2363, 2388, 2412, 2435, 2457, 2478, 2498, 2517, 2535, 2552, 2568, 2583, 2597, 2610, 2622, 2633, 2643, 2652, 2660, 2667, 2673, 2678, 2682, 2685, 2687]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101, 2148, 2196, 2244, 2293, 2342, 2392, 2442, 2493, 2544, 2596, 2648]
private theorem hMF_o8 : cFastB 102 102 47 416 102 102 = 2688 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 2688 = 51 := by decide +kernel
private theorem hML_o8 : buildCMid 102 102 47 416 (nmin (314 + 1) 102) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 2688 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 314 102 102 47 = (709632, 128898784, 46785536) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 231 102 102 47 80 235 0 = 1328454 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 231 102 102 47 80 155 1328454 = 10880590 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 231 102 102 47 80 75 10880590 = 35394352 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 231 102 102 47 75 0 35394352 = 47419953 := by decide +kernel
private theorem hTR_o8 : triRankFastB 231 314 102 102 47 = 47419953 := by
  apply triRankFastB_of_chunk
  rw [show 314 + 1 = 80 + 235 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 235 = 80 + 155 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 155 = 80 + 75 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 314 102 102 47 416 8 51 cML_o8 rIL_o8 2688 40 478 0 0 = (1716351, 20589126) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 314 102 102 47 416 8 51 cML_o8 rIL_o8 2688 40 438 1716351 20589126 = (12183191, 187562996) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 314 102 102 47 416 8 51 cML_o8 rIL_o8 2688 40 398 12183191 187562996 = (35586054, 707269171) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 314 102 102 47 416 8 51 cML_o8 rIL_o8 2688 40 358 35586054 707269171 = (59080592, 1769129221) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 314 102 102 47 416 8 51 cML_o8 rIL_o8 2688 40 318 59080592 1769129221 = (78616228, 3360013401) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 314 102 102 47 416 8 51 cML_o8 rIL_o8 2688 40 278 78616228 3360013401 = (93859508, 5205651321) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 314 102 102 47 416 8 51 cML_o8 rIL_o8 2688 40 238 93859508 5205651321 = (104801988, 6963308441) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 314 102 102 47 416 8 51 cML_o8 rIL_o8 2688 40 198 104801988 6963308441 = (111446034, 8289445221) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 314 102 102 47 416 8 51 cML_o8 rIL_o8 2688 40 158 111446034 8289445221 = (114137624, 8928298496) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 314 102 102 47 416 8 51 cML_o8 rIL_o8 2688 40 118 114137624 8928298496 = (114477148, 9020973032) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 314 102 102 47 416 8 51 cML_o8 rIL_o8 2688 40 78 114477148 9020973032 = (114477148, 9020973032) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 314 102 102 47 416 8 51 cML_o8 rIL_o8 2688 40 38 114477148 9020973032 = (114477148, 9020973032) := by decide +kernel
private theorem hPK_o8_12 : pluckerChunk 314 102 102 47 416 8 51 cML_o8 rIL_o8 2688 38 0 114477148 9020973032 = (114477148, 9020973032) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 314 102 102 47 416 8 = (114477148, 9020973032) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 102 + 416 = 40 + 478 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 478 = 40 + 438 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 438 = 40 + 398 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 398 = 40 + 358 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 358 = 40 + 318 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 318 = 40 + 278 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 278 = 40 + 238 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 238 = 40 + 198 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 198 = 40 + 158 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 158 = 40 + 118 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 118 = 40 + 78 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  rw [show 78 = 40 + 38 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_11]
  exact hPK_o8_12
private theorem row_o8_ok : rowCheck win23.lo win23.hi 1 (win23.ones 8) = true := by
  change rowCheck 3550 3569 1 ⟨231, 314, 102, 102, 47, 8, 49936⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win23.o9: S=194, D=263, w=86, t=86, u=40, g=1, A=797
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 902, 943, 984, 1025, 1066, 1107, 1147, 1186, 1224, 1261, 1297, 1332, 1366, 1399, 1431, 1462, 1492, 1521, 1549, 1576, 1602, 1627, 1651, 1674, 1696, 1717, 1737, 1756, 1774, 1791, 1807, 1822, 1836, 1849, 1861, 1872, 1882, 1891, 1899, 1906, 1912, 1917, 1921, 1924, 1926]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222, 1257, 1293, 1329, 1366, 1403, 1441, 1479, 1518, 1557, 1597, 1637, 1678, 1719, 1761, 1803, 1846, 1889]
private theorem hMF_o9 : cFastB 86 86 40 349 86 86 = 1927 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1927 = 43 := by decide +kernel
private theorem hML_o9 : buildCMid 86 86 40 349 (nmin (263 + 1) 86) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1927 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 263 86 86 40 = (425867, 64845477, 23668193) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 194 86 86 40 80 184 0 = 1176448 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 194 86 86 40 80 104 1176448 = 9442385 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 194 86 86 40 80 24 9442385 = 23518196 := by decide +kernel
private theorem hTR_o9_3 : triRankChunk 194 86 86 40 24 0 23518196 = 23977746 := by decide +kernel
private theorem hTR_o9 : triRankFastB 194 263 86 86 40 = 23977746 := by
  apply triRankFastB_of_chunk
  rw [show 263 + 1 = 80 + 184 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 184 = 80 + 104 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  rw [show 104 = 80 + 24 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_2]
  exact hTR_o9_3
private theorem hPK_o9_0 : pluckerChunk 263 86 86 40 349 1 43 cML_o9 rIL_o9 1927 40 395 0 0 = (1454551, 7272753) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 263 86 86 40 349 1 43 cML_o9 rIL_o9 1927 40 355 1454551 7272753 = (10198791, 85811943) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 263 86 86 40 349 1 43 cML_o9 rIL_o9 1927 40 315 10198791 85811943 = (25697747, 365494618) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 263 86 86 40 349 1 43 cML_o9 rIL_o9 1927 40 275 25697747 365494618 = (39261219, 966681310) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 263 86 86 40 349 1 43 cML_o9 rIL_o9 1927 40 235 39261219 966681310 = (49872442, 1836830863) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 263 86 86 40 349 1 43 cML_o9 rIL_o9 1927 40 195 49872442 1836830863 = (57400702, 2751154263) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 263 86 86 40 349 1 43 cML_o9 rIL_o9 1927 40 155 57400702 2751154263 = (61849263, 3463663890) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 263 86 86 40 349 1 43 cML_o9 rIL_o9 1927 40 115 61849263 3463663890 = (63490633, 3787131678) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 263 86 86 40 349 1 43 cML_o9 rIL_o9 1927 40 75 63490633 3787131678 = (63621660, 3817401514) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 263 86 86 40 349 1 43 cML_o9 rIL_o9 1927 40 35 63621660 3817401514 = (63621660, 3817401514) := by decide +kernel
private theorem hPK_o9_10 : pluckerChunk 263 86 86 40 349 1 43 cML_o9 rIL_o9 1927 35 0 63621660 3817401514 = (63621660, 3817401514) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 263 86 86 40 349 1 = (63621660, 3817401514) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 86 + 349 = 40 + 395 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 395 = 40 + 355 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 355 = 40 + 315 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 315 = 40 + 275 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 275 = 40 + 235 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 235 = 40 + 195 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 195 = 40 + 155 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 155 = 40 + 115 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  rw [show 115 = 40 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_8]
  rw [show 75 = 40 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_9]
  exact hPK_o9_10
private theorem row_o9_ok : rowCheck win23.lo win23.hi 1 (win23.ones 9) = true := by
  change rowCheck 3550 3569 1 ⟨194, 263, 86, 86, 40, 1, 797⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win23.h0: S=33, D=45, w=13, t=13, u=6, g=1, A=72
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 41, 46, 50, 53, 55]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53]
private theorem hMF_h0 : cFastB 13 13 6 58 13 13 = 56 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 56 = 7 := by decide +kernel
private theorem hML_h0 : buildCMid 13 13 6 58 (nmin (45 + 1) 13) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 56 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 45 13 13 6 = (2212, 56700, 18284) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 33 13 13 6 46 0 0 = 21952 := by decide +kernel
private theorem hTR_h0 : triRankFastB 33 45 13 13 6 = 21952 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 45 13 13 6 58 1 7 cML_h0 rIL_h0 56 40 31 0 0 = (47510, 491651) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 45 13 13 6 58 1 7 cML_h0 rIL_h0 56 31 0 47510 491651 = (51623, 623879) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 45 13 13 6 58 1 = (51623, 623879) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 13 + 58 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  exact hPK_h0_1
private theorem row_h0_ok : rowCheck win23.lo win23.hi 2 (win23.h0) = true := by
  change rowCheck 3550 3569 2 ⟨33, 45, 13, 13, 6, 1, 72⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win23.h1: S=111, D=151, w=49, t=49, u=23, g=12, A=142
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 395, 417, 438, 458, 477, 495, 512, 528, 543, 557, 570, 582, 593, 603, 612, 620, 627, 633, 638, 642, 645, 647]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442, 468, 495, 522, 550, 578, 607, 636]
private theorem hMF_h1 : cFastB 49 49 23 200 49 49 = 648 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 648 = 25 := by decide +kernel
private theorem hML_h1 : buildCMid 49 49 23 200 (nmin (151 + 1) 49) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 12 648 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 151 49 49 23 = (82620, 7214724, 2610708) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 111 49 49 23 80 72 0 = 680274 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 111 49 49 23 72 0 680274 = 2662521 := by decide +kernel
private theorem hTR_h1 : triRankFastB 111 151 49 49 23 = 2662521 := by
  apply triRankFastB_of_chunk
  rw [show 151 + 1 = 80 + 72 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  exact hTR_h1_1
private theorem hPK_h1_0 : pluckerChunk 151 49 49 23 200 12 25 cML_h1 rIL_h1 648 40 209 0 0 = (722701, 11583017) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 151 49 49 23 200 12 25 cML_h1 rIL_h1 648 40 169 722701 11583017 = (3177784, 81424191) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 151 49 49 23 200 12 25 cML_h1 rIL_h1 648 40 129 3177784 81424191 = (4743024, 183493711) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 151 49 49 23 200 12 25 cML_h1 rIL_h1 648 40 89 4743024 183493711 = (5283409, 238553067) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 151 49 49 23 200 12 25 cML_h1 rIL_h1 648 40 49 5283409 238553067 = (5294637, 240062939) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 151 49 49 23 200 12 25 cML_h1 rIL_h1 648 40 9 5294637 240062939 = (5294637, 240062939) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 151 49 49 23 200 12 25 cML_h1 rIL_h1 648 9 0 5294637 240062939 = (5294637, 240062939) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 151 49 49 23 200 12 = (5294637, 240062939) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 49 + 200 = 40 + 209 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 209 = 40 + 169 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 169 = 40 + 129 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 129 = 40 + 89 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 89 = 40 + 49 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 49 = 40 + 9 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  exact hPK_h1_6
private theorem row_h1_ok : rowCheck win23.lo win23.hi 2 (win23.h1) = true := by
  change rowCheck 3550 3569 2 ⟨111, 151, 49, 49, 23, 12, 142⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win23_ok : windowCheck win23 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
