import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win22.o0: S=114, D=155, w=49, t=49, u=22, g=0, A=26877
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
private theorem row_o0_ok : rowCheck win22.lo win22.hi 1 (win22.ones 0) = true := by
  change rowCheck 3511 3549 1 ⟨114, 155, 49, 49, 22, 0, 26877⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win22.o1: S=130, D=177, w=56, t=56, u=26, g=1, A=30675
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
private theorem row_o1_ok : rowCheck win22.lo win22.hi 1 (win22.ones 1) = true := by
  change rowCheck 3511 3549 1 ⟨130, 177, 56, 56, 26, 1, 30675⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win22.o2: S=145, D=197, w=63, t=63, u=29, g=2, A=51010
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
private theorem row_o2_ok : rowCheck win22.lo win22.hi 1 (win22.ones 2) = true := by
  change rowCheck 3511 3549 1 ⟨145, 197, 63, 63, 29, 2, 51010⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win22.o3: S=161, D=219, w=70, t=70, u=31, g=3, A=48513
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 624, 656, 688, 720, 752, 784, 815, 845, 874, 902, 929, 955, 980, 1004, 1027, 1049, 1070, 1090, 1109, 1127, 1144, 1160, 1175, 1189, 1202, 1214, 1225, 1235, 1244, 1252, 1259, 1265, 1270, 1274, 1277, 1279]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138, 1172, 1207, 1242, 1278]
private theorem hMF_o3 : cFastB 70 70 31 289 70 70 = 1280 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 1280 = 35 := by decide +kernel
private theorem hML_o3 : buildCMid 70 70 31 289 (nmin (219 + 1) 70) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 1280 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 219 70 70 31 = (236800, 29933760, 10669360) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 161 70 70 31 80 140 0 = 896639 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 161 70 70 31 80 60 896639 = 7261414 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 161 70 70 31 60 0 7261414 = 11070979 := by decide +kernel
private theorem hTR_o3 : triRankFastB 161 219 70 70 31 = 11070979 := by
  apply triRankFastB_of_chunk
  rw [show 219 + 1 = 80 + 140 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 140 = 80 + 60 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 219 70 70 31 289 3 35 cML_o3 rIL_o3 1280 40 319 0 0 = (1180851, 8273361) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 219 70 70 31 289 3 35 cML_o3 rIL_o3 1280 40 279 1180851 8273361 = (7810151, 84676290) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 219 70 70 31 289 3 35 cML_o3 rIL_o3 1280 40 239 7810151 84676290 = (15723825, 321708862) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 219 70 70 31 289 3 35 cML_o3 rIL_o3 1280 40 199 15723825 321708862 = (21746145, 719444123) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 219 70 70 31 289 3 35 cML_o3 rIL_o3 1280 40 159 21746145 719444123 = (25721105, 1138148323) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 219 70 70 31 289 3 35 cML_o3 rIL_o3 1280 40 119 25721105 1138148323 = (27661486, 1416275126) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 219 70 70 31 289 3 35 cML_o3 rIL_o3 1280 40 79 27661486 1416275126 = (28017756, 1479523393) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 219 70 70 31 289 3 35 cML_o3 rIL_o3 1280 40 39 28017756 1479523393 = (28017758, 1479523830) := by decide +kernel
private theorem hPK_o3_8 : pluckerChunk 219 70 70 31 289 3 35 cML_o3 rIL_o3 1280 39 0 28017758 1479523830 = (28017758, 1479523830) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 219 70 70 31 289 3 = (28017758, 1479523830) := by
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
private theorem row_o3_ok : rowCheck win22.lo win22.hi 1 (win22.ones 3) = true := by
  change rowCheck 3511 3549 1 ⟨161, 219, 70, 70, 31, 3, 48513⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win22.o4: S=175, D=238, w=76, t=76, u=35, g=4, A=46565
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 738, 774, 810, 846, 882, 917, 951, 984, 1016, 1047, 1077, 1106, 1134, 1161, 1187, 1212, 1236, 1259, 1281, 1302, 1322, 1341, 1359, 1376, 1392, 1407, 1421, 1434, 1446, 1457, 1467, 1476, 1484, 1491, 1497, 1502, 1506, 1509, 1511]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266, 1302, 1339, 1376, 1414, 1452, 1491]
private theorem hMF_o4 : cFastB 76 76 35 314 76 76 = 1512 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1512 = 38 := by decide +kernel
private theorem hML_o4 : buildCMid 76 76 35 314 (nmin (238 + 1) 76) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1512 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 238 76 76 35 = (303912, 41747202, 14920038) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 175 76 76 35 80 159 0 = 968265 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 175 76 76 35 80 79 968265 = 7996373 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 175 76 76 35 79 0 7996373 = 15442091 := by decide +kernel
private theorem hTR_o4 : triRankFastB 175 238 76 76 35 = 15442091 := by
  apply triRankFastB_of_chunk
  rw [show 238 + 1 = 80 + 159 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 159 = 80 + 79 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 238 76 76 35 314 4 38 cML_o4 rIL_o4 1512 40 350 0 0 = (1287951, 10308114) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 238 76 76 35 314 4 38 cML_o4 rIL_o4 1512 40 310 1287951 10308114 = (8883333, 102112647) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 238 76 76 35 314 4 38 cML_o4 rIL_o4 1512 40 270 8883333 102112647 = (19367428, 389266265) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 238 76 76 35 314 4 38 cML_o4 rIL_o4 1512 40 230 19367428 389266265 = (27723223, 904967794) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 238 76 76 35 314 4 38 cML_o4 rIL_o4 1512 40 190 27723223 904967794 = (33665703, 1505837194) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 238 76 76 35 314 4 38 cML_o4 rIL_o4 1512 40 150 33665703 1505837194 = (37189064, 1999090997) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 238 76 76 35 314 4 38 cML_o4 rIL_o4 1512 40 110 37189064 1999090997 = (38449494, 2221911012) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 238 76 76 35 314 4 38 cML_o4 rIL_o4 1512 40 70 38449494 2221911012 = (38528440, 2238493510) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 238 76 76 35 314 4 38 cML_o4 rIL_o4 1512 40 30 38528440 2238493510 = (38528440, 2238493510) := by decide +kernel
private theorem hPK_o4_9 : pluckerChunk 238 76 76 35 314 4 38 cML_o4 rIL_o4 1512 30 0 38528440 2238493510 = (38528440, 2238493510) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 238 76 76 35 314 4 = (38528440, 2238493510) := by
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
private theorem row_o4_ok : rowCheck win22.lo win22.hi 1 (win22.ones 4) = true := by
  change rowCheck 3511 3549 1 ⟨175, 238, 76, 76, 35, 4, 46565⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win22.o5: S=190, D=258, w=83, t=83, u=37, g=5, A=47931
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 779, 817, 855, 893, 931, 969, 1007, 1045, 1083, 1120, 1156, 1191, 1225, 1258, 1290, 1321, 1351, 1380, 1408, 1435, 1461, 1486, 1510, 1533, 1555, 1576, 1596, 1615, 1633, 1650, 1666, 1681, 1695, 1708, 1720, 1731, 1741, 1750, 1758, 1765, 1771, 1776, 1780, 1783, 1785]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437, 1476, 1515, 1555, 1595, 1636, 1677, 1719, 1761]
private theorem hMF_o5 : cFastB 83 83 37 341 83 83 = 1786 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1786 = 42 := by decide +kernel
private theorem hML_o5 : buildCMid 83 83 37 341 (nmin (258 + 1) 83) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1786 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 258 83 83 37 = (388455, 57899441, 20776177) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 190 83 83 37 80 179 0 = 1071482 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 190 83 83 37 80 99 1071482 = 8817864 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 190 83 83 37 80 19 8817864 = 21203888 := by decide +kernel
private theorem hTR_o5_3 : triRankChunk 190 83 83 37 19 0 21203888 = 21438633 := by decide +kernel
private theorem hTR_o5 : triRankFastB 190 258 83 83 37 = 21438633 := by
  apply triRankFastB_of_chunk
  rw [show 258 + 1 = 80 + 179 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 179 = 80 + 99 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  rw [show 99 = 80 + 19 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_2]
  exact hTR_o5_3
private theorem hPK_o5_0 : pluckerChunk 258 83 83 37 341 5 42 cML_o5 rIL_o5 1786 40 384 0 0 = (1401001, 12610456) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 258 83 83 37 341 5 42 cML_o5 rIL_o5 1786 40 344 1401001 12610456 = (9790032, 121613541) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 258 83 83 37 341 5 42 cML_o5 rIL_o5 1786 40 304 9790032 121613541 = (23504459, 463791351) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 258 83 83 37 341 5 42 cML_o5 rIL_o5 1786 40 264 23504459 463791351 = (34925109, 1111887454) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 258 83 83 37 341 5 42 cML_o5 rIL_o5 1786 40 224 34925109 1111887454 = (43516989, 1935870194) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 258 83 83 37 341 5 42 cML_o5 rIL_o5 1786 40 184 43516989 1935870194 = (49251269, 2711371334) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 258 83 83 37 341 5 42 cML_o5 rIL_o5 1786 40 144 49251269 2711371334 = (52152309, 3214538758) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 258 83 83 37 341 5 42 cML_o5 rIL_o5 1786 40 104 52152309 3214538758 = (52810809, 3352234852) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 258 83 83 37 341 5 42 cML_o5 rIL_o5 1786 40 64 52810809 3352234852 = (52813837, 3352980415) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 258 83 83 37 341 5 42 cML_o5 rIL_o5 1786 40 24 52813837 3352980415 = (52813837, 3352980415) := by decide +kernel
private theorem hPK_o5_10 : pluckerChunk 258 83 83 37 341 5 42 cML_o5 rIL_o5 1786 24 0 52813837 3352980415 = (52813837, 3352980415) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 258 83 83 37 341 5 = (52813837, 3352980415) := by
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
private theorem row_o5_ok : rowCheck win22.lo win22.hi 1 (win22.ones 5) = true := by
  change rowCheck 3511 3549 1 ⟨190, 258, 83, 83, 37, 5, 47931⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win22.o6: S=204, D=277, w=89, t=89, u=40, g=6, A=54428
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 902, 943, 984, 1025, 1066, 1107, 1148, 1189, 1230, 1270, 1309, 1347, 1384, 1420, 1455, 1489, 1522, 1554, 1585, 1615, 1644, 1672, 1699, 1725, 1750, 1774, 1797, 1819, 1840, 1860, 1879, 1897, 1914, 1930, 1945, 1959, 1972, 1984, 1995, 2005, 2014, 2022, 2029, 2035, 2040, 2044, 2047, 2049]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659, 1701, 1743, 1786, 1829, 1873, 1917, 1962, 2007]
private theorem hMF_o6 : cFastB 89 89 40 366 89 89 = 2050 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 2050 = 45 := by decide +kernel
private theorem hML_o6 : buildCMid 89 89 40 366 (nmin (277 + 1) 89) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 2050 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 277 89 89 40 = (478675, 76590050, 27480045) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 204 89 89 40 80 198 0 = 1139442 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 204 89 89 40 80 118 1139442 = 9434256 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 204 89 89 40 80 38 9434256 = 26620560 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 204 89 89 40 38 0 26620560 = 28361910 := by decide +kernel
private theorem hTR_o6 : triRankFastB 204 277 89 89 40 = 28361910 := by
  apply triRankFastB_of_chunk
  rw [show 277 + 1 = 80 + 198 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 198 = 80 + 118 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 118 = 80 + 38 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  exact hTR_o6_3
private theorem hPK_o6_0 : pluckerChunk 277 89 89 40 366 6 45 cML_o6 rIL_o6 2050 40 415 0 0 = (1508101, 15079559) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 277 89 89 40 366 6 45 cML_o6 rIL_o6 2050 40 375 1508101 15079559 = (10604691, 142203999) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 277 89 89 40 366 6 45 cML_o6 rIL_o6 2050 40 335 10604691 142203999 = (27476178, 540748540) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 277 89 89 40 366 6 45 cML_o6 rIL_o6 2050 40 295 27476178 540748540 = (42229644, 1321068370) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 277 89 89 40 366 6 45 cML_o6 rIL_o6 2050 40 255 42229644 1321068370 = (53778924, 2378005150) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 277 89 89 40 366 6 45 cML_o6 rIL_o6 2050 40 215 53778924 2378005150 = (62048204, 3461804330) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 277 89 89 40 366 6 45 cML_o6 rIL_o6 2050 40 175 62048204 3461804330 = (67037893, 4310144826) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 277 89 89 40 366 6 45 cML_o6 rIL_o6 2050 40 135 67037893 4310144826 = (68971313, 4711119618) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 277 89 89 40 366 6 45 cML_o6 rIL_o6 2050 40 95 68971313 4711119618 = (69159978, 4756742979) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 277 89 89 40 366 6 45 cML_o6 rIL_o6 2050 40 55 69159978 4756742979 = (69159978, 4756742979) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 277 89 89 40 366 6 45 cML_o6 rIL_o6 2050 40 15 69159978 4756742979 = (69159978, 4756742979) := by decide +kernel
private theorem hPK_o6_11 : pluckerChunk 277 89 89 40 366 6 45 cML_o6 rIL_o6 2050 15 0 69159978 4756742979 = (69159978, 4756742979) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 277 89 89 40 366 6 = (69159978, 4756742979) := by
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
private theorem row_o6_ok : rowCheck win22.lo win22.hi 1 (win22.ones 6) = true := by
  change rowCheck 3511 3549 1 ⟨204, 277, 89, 89, 40, 6, 54428⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win22.o7: S=218, D=296, w=95, t=95, u=43, g=7, A=54406
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1034, 1078, 1122, 1166, 1210, 1254, 1298, 1342, 1386, 1429, 1471, 1512, 1552, 1591, 1629, 1666, 1702, 1737, 1771, 1804, 1836, 1867, 1897, 1926, 1954, 1981, 2007, 2032, 2056, 2079, 2101, 2122, 2142, 2161, 2179, 2196, 2212, 2227, 2241, 2254, 2266, 2277, 2287, 2296, 2304, 2311, 2317, 2322, 2326, 2329, 2331]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852, 1896, 1941, 1986, 2032, 2078, 2125, 2172, 2220, 2268, 2317]
private theorem hMF_o7 : cFastB 95 95 43 391 95 95 = 2332 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 2332 = 48 := by decide +kernel
private theorem hML_o7 : buildCMid 95 95 43 391 (nmin (296 + 1) 95) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 2332 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 296 95 95 43 = (581834, 99469128, 35684418) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 218 95 95 43 80 217 0 = 1207092 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 218 95 95 43 80 137 1207092 = 10025532 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 218 95 95 43 80 57 10025532 = 31194062 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 218 95 95 43 57 0 31194062 = 36837316 := by decide +kernel
private theorem hTR_o7 : triRankFastB 218 296 95 95 43 = 36837316 := by
  apply triRankFastB_of_chunk
  rw [show 296 + 1 = 80 + 217 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 217 = 80 + 137 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 137 = 80 + 57 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 296 95 95 43 391 7 48 cML_o7 rIL_o7 2332 40 446 0 0 = (1615201, 17762862) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 296 95 95 43 391 7 48 cML_o7 rIL_o7 2332 40 406 1615201 17762862 = (11416491, 164416692) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 296 95 95 43 391 7 48 cML_o7 rIL_o7 2332 40 366 11416491 164416692 = (31500973, 622720705) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 296 95 95 43 391 7 48 cML_o7 rIL_o7 2332 40 326 31500973 622720705 = (50127673, 1541357106) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 296 95 95 43 391 7 48 cML_o7 rIL_o7 2332 40 286 50127673 1541357106 = (65187432, 2852441904) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 296 95 95 43 391 7 48 cML_o7 rIL_o7 2332 40 246 65187432 2852441904 = (76516592, 4288090744) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 296 95 95 43 391 7 48 cML_o7 rIL_o7 2332 40 206 76516592 4288090744 = (84114552, 5549889984) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 296 95 95 43 391 7 48 cML_o7 rIL_o7 2332 40 166 84114552 5549889984 = (88026382, 6349496654) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 296 95 95 43 391 7 48 cML_o7 rIL_o7 2332 40 126 88026382 6349496654 = (89028062, 6590927612) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 296 95 95 43 391 7 48 cML_o7 rIL_o7 2332 40 86 89028062 6590927612 = (89042826, 6595029364) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 296 95 95 43 391 7 48 cML_o7 rIL_o7 2332 40 46 89042826 6595029364 = (89042826, 6595029364) := by decide +kernel
private theorem hPK_o7_11 : pluckerChunk 296 95 95 43 391 7 48 cML_o7 rIL_o7 2332 40 6 89042826 6595029364 = (89042826, 6595029364) := by decide +kernel
private theorem hPK_o7_12 : pluckerChunk 296 95 95 43 391 7 48 cML_o7 rIL_o7 2332 6 0 89042826 6595029364 = (89042826, 6595029364) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 296 95 95 43 391 7 = (89042826, 6595029364) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 95 + 391 = 40 + 446 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 446 = 40 + 406 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 406 = 40 + 366 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 366 = 40 + 326 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 326 = 40 + 286 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 286 = 40 + 246 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 246 = 40 + 206 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 206 = 40 + 166 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 166 = 40 + 126 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 126 = 40 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  rw [show 86 = 40 + 46 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_10]
  rw [show 46 = 40 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_11]
  exact hPK_o7_12
private theorem row_o7_ok : rowCheck win22.lo win22.hi 1 (win22.ones 7) = true := by
  change rowCheck 3511 3549 1 ⟨218, 296, 95, 95, 43, 7, 54406⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win22.o8: S=231, D=314, w=101, t=101, u=46, g=8, A=61894
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1175, 1222, 1269, 1316, 1363, 1410, 1457, 1504, 1551, 1597, 1642, 1686, 1729, 1771, 1812, 1852, 1891, 1929, 1966, 2002, 2037, 2071, 2104, 2136, 2167, 2197, 2226, 2254, 2281, 2307, 2332, 2356, 2379, 2401, 2422, 2442, 2461, 2479, 2496, 2512, 2527, 2541, 2554, 2566, 2577, 2587, 2596, 2604, 2611, 2617, 2622, 2626, 2629, 2631]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101, 2148, 2196, 2244, 2293, 2342, 2392, 2442, 2493, 2544, 2596]
private theorem hMF_o8 : cFastB 101 101 46 415 101 101 = 2632 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 2632 = 51 := by decide +kernel
private theorem hML_o8 : buildCMid 101 101 46 415 (nmin (314 + 1) 101) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 2632 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 314 101 101 46 = (696164, 126289940, 45421364) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 231 101 101 46 80 235 0 = 1274595 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 231 101 101 46 80 155 1274595 = 10598388 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 231 101 101 46 80 75 10598388 = 34644833 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 231 101 101 46 75 0 34644833 = 46603038 := by decide +kernel
private theorem hTR_o8 : triRankFastB 231 314 101 101 46 = 46603038 := by
  apply triRankFastB_of_chunk
  rw [show 314 + 1 = 80 + 235 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 235 = 80 + 155 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 155 = 80 + 75 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 314 101 101 46 415 8 51 cML_o8 rIL_o8 2632 40 476 0 0 = (1716351, 20589126) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 314 101 101 46 415 8 51 cML_o8 rIL_o8 2632 40 436 1716351 20589126 = (12183191, 187562996) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 314 101 101 46 415 8 51 cML_o8 rIL_o8 2632 40 396 12183191 187562996 = (35334072, 706938583) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 314 101 101 46 415 8 51 cML_o8 rIL_o8 2632 40 356 35334072 706938583 = (58298449, 1764655354) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 314 101 101 46 415 8 51 cML_o8 rIL_o8 2632 40 316 58298449 1764655354 = (77356741, 3338960974) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 314 101 101 46 415 8 51 cML_o8 rIL_o8 2632 40 276 77356741 3338960974 = (92209781, 5155164654) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 314 101 101 46 415 8 51 cML_o8 rIL_o8 2632 40 236 92209781 5155164654 = (102851621, 6877301134) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 314 101 101 46 415 8 51 cML_o8 rIL_o8 2632 40 196 102851621 6877301134 = (109284627, 8169001240) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 314 101 101 46 415 8 51 cML_o8 rIL_o8 2632 40 156 109284627 8169001240 = (111854777, 8782027579) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 314 101 101 46 415 8 51 cML_o8 rIL_o8 2632 40 116 111854777 8782027579 = (112161525, 8866081390) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 314 101 101 46 415 8 51 cML_o8 rIL_o8 2632 40 76 112161525 8866081390 = (112161525, 8866081390) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 314 101 101 46 415 8 51 cML_o8 rIL_o8 2632 40 36 112161525 8866081390 = (112161525, 8866081390) := by decide +kernel
private theorem hPK_o8_12 : pluckerChunk 314 101 101 46 415 8 51 cML_o8 rIL_o8 2632 36 0 112161525 8866081390 = (112161525, 8866081390) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 314 101 101 46 415 8 = (112161525, 8866081390) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 101 + 415 = 40 + 476 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 476 = 40 + 436 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 436 = 40 + 396 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 396 = 40 + 356 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 356 = 40 + 316 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 316 = 40 + 276 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 276 = 40 + 236 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 236 = 40 + 196 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 196 = 40 + 156 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 156 = 40 + 116 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 116 = 40 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  rw [show 76 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_11]
  exact hPK_o8_12
private theorem row_o8_ok : rowCheck win22.lo win22.hi 1 (win22.ones 8) = true := by
  change rowCheck 3511 3549 1 ⟨231, 314, 101, 101, 46, 8, 61894⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win22.o9: S=193, D=262, w=85, t=85, u=40, g=1, A=797
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 902, 943, 984, 1025, 1066, 1106, 1145, 1183, 1220, 1256, 1291, 1325, 1358, 1390, 1421, 1451, 1480, 1508, 1535, 1561, 1586, 1610, 1633, 1655, 1676, 1696, 1715, 1733, 1750, 1766, 1781, 1795, 1808, 1820, 1831, 1841, 1850, 1858, 1865, 1871, 1876, 1880, 1883, 1885]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222, 1257, 1293, 1329, 1366, 1403, 1441, 1479, 1518, 1557, 1597, 1637, 1678, 1719, 1761, 1803, 1846]
private theorem hMF_o9 : cFastB 85 85 40 347 85 85 = 1886 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1886 = 43 := by decide +kernel
private theorem hML_o9 : buildCMid 85 85 40 347 (nmin (262 + 1) 85) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1886 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 262 85 85 40 = (415863, 63016918, 22863650) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 193 85 85 40 80 183 0 = 1130859 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 193 85 85 40 80 103 1130859 = 9207530 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 193 85 85 40 80 23 9207530 = 22877741 := by decide +kernel
private theorem hTR_o9_3 : triRankChunk 193 85 85 40 23 0 22877741 = 23283691 := by decide +kernel
private theorem hTR_o9 : triRankFastB 193 262 85 85 40 = 23283691 := by
  apply triRankFastB_of_chunk
  rw [show 262 + 1 = 80 + 183 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 183 = 80 + 103 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  rw [show 103 = 80 + 23 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_2]
  exact hTR_o9_3
private theorem hPK_o9_0 : pluckerChunk 262 85 85 40 347 1 43 cML_o9 rIL_o9 1886 40 392 0 0 = (1448601, 7243164) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 262 85 85 40 347 1 43 cML_o9 rIL_o9 1886 40 352 1448601 7243164 = (10153691, 85437654) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 262 85 85 40 347 1 43 cML_o9 rIL_o9 1886 40 312 10153691 85437654 = (25301810, 363480461) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 262 85 85 40 347 1 43 cML_o9 rIL_o9 1886 40 272 25301810 363480461 = (38470757, 958595427) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 262 85 85 40 347 1 43 cML_o9 rIL_o9 1886 40 232 38470757 958595427 = (48733738, 1811602768) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 262 85 85 40 347 1 43 cML_o9 rIL_o9 1886 40 192 48733738 1811602768 = (55979218, 2699560268) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 262 85 85 40 347 1 43 cML_o9 rIL_o9 1886 40 152 55979218 2699560268 = (60211367, 3381856738) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 262 85 85 40 347 1 43 cML_o9 rIL_o9 1886 40 112 60211367 3381856738 = (61719587, 3680473905) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 262 85 85 40 347 1 43 cML_o9 rIL_o9 1886 40 72 61719587 3680473905 = (61823623, 3704598014) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 262 85 85 40 347 1 43 cML_o9 rIL_o9 1886 40 32 61823623 3704598014 = (61823623, 3704598014) := by decide +kernel
private theorem hPK_o9_10 : pluckerChunk 262 85 85 40 347 1 43 cML_o9 rIL_o9 1886 32 0 61823623 3704598014 = (61823623, 3704598014) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 262 85 85 40 347 1 = (61823623, 3704598014) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 85 + 347 = 40 + 392 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 392 = 40 + 352 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 352 = 40 + 312 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 312 = 40 + 272 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 272 = 40 + 232 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 232 = 40 + 192 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 192 = 40 + 152 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 152 = 40 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  rw [show 112 = 40 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_8]
  rw [show 72 = 40 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_9]
  exact hPK_o9_10
private theorem row_o9_ok : rowCheck win22.lo win22.hi 1 (win22.ones 9) = true := by
  change rowCheck 3511 3549 1 ⟨193, 262, 85, 85, 40, 1, 797⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win22.h0: S=33, D=45, w=13, t=13, u=6, g=1, A=74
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
private theorem row_h0_ok : rowCheck win22.lo win22.hi 2 (win22.h0) = true := by
  change rowCheck 3511 3549 2 ⟨33, 45, 13, 13, 6, 1, 74⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win22.h1: S=108, D=147, w=47, t=47, u=22, g=13, A=153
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
private theorem row_h1_ok : rowCheck win22.lo win22.hi 2 (win22.h1) = true := by
  change rowCheck 3511 3549 2 ⟨108, 147, 47, 47, 22, 13, 153⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win22_ok : windowCheck win22 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
