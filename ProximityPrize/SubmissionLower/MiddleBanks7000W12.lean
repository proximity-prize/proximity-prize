import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win12.o0: S=114, D=155, w=49, t=49, u=22, g=0, A=18832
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
private theorem row_o0_ok : rowCheck win12.lo win12.hi 1 (win12.ones 0) = true := by
  change rowCheck 2451 2550 1 ⟨114, 155, 49, 49, 22, 0, 18832⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win12.o1: S=125, D=170, w=54, t=54, u=25, g=1, A=26634
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 480, 504, 527, 549, 570, 590, 609, 627, 644, 660, 675, 689, 702, 714, 725, 735, 744, 752, 759, 765, 770, 774, 777, 779]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753]
private theorem hMF_o1 : cFastB 54 54 25 224 54 54 = 780 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 780 = 27 := by decide +kernel
private theorem hML_o1 : buildCMid 54 54 25 224 (nmin (170 + 1) 54) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 780 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 170 54 54 25 = (112320, 11012365, 3913130) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 125 54 54 25 80 91 0 = 715360 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 125 54 54 25 80 11 715360 = 4055516 := by decide +kernel
private theorem hTR_o1_2 : triRankChunk 125 54 54 25 11 0 4055516 = 4089121 := by decide +kernel
private theorem hTR_o1 : triRankFastB 125 170 54 54 25 = 4089121 := by
  apply triRankFastB_of_chunk
  rw [show 170 + 1 = 80 + 91 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  rw [show 91 = 80 + 11 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_1]
  exact hTR_o1_2
private theorem hPK_o1_0 : pluckerChunk 170 54 54 25 224 1 27 cML_o1 rIL_o1 780 40 238 0 0 = (901201, 4520976) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 170 54 54 25 224 1 27 cML_o1 rIL_o1 780 40 198 901201 4520976 = (4698202, 50128217) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 170 54 54 25 224 1 27 cML_o1 rIL_o1 780 40 158 4698202 50128217 = (7915981, 177259265) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 170 54 54 25 224 1 27 cML_o1 rIL_o1 780 40 118 7915981 177259265 = (9895621, 331958225) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 170 54 54 25 224 1 27 cML_o1 rIL_o1 780 40 78 9895621 331958225 = (10653516, 419006524) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 170 54 54 25 224 1 27 cML_o1 rIL_o1 780 40 38 10653516 419006524 = (10698033, 425512392) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 170 54 54 25 224 1 27 cML_o1 rIL_o1 780 38 0 10698033 425512392 = (10698033, 425512392) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 170 54 54 25 224 1 = (10698033, 425512392) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 54 + 224 = 40 + 238 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 238 = 40 + 198 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 198 = 40 + 158 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 158 = 40 + 118 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 118 = 40 + 78 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 78 = 40 + 38 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win12.lo win12.hi 1 (win12.ones 1) = true := by
  change rowCheck 2451 2550 1 ⟨125, 170, 54, 54, 25, 1, 26634⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win12.o2: S=136, D=185, w=59, t=59, u=27, g=2, A=29716
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 573, 599, 624, 648, 671, 693, 714, 734, 753, 771, 788, 804, 819, 833, 846, 858, 869, 879, 888, 896, 903, 909, 914, 918, 921, 923]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891, 921]
private theorem hMF_o2 : cFastB 59 59 27 244 59 59 = 924 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 924 = 30 := by decide +kernel
private theorem hML_o2 : buildCMid 59 59 27 244 (nmin (185 + 1) 59) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 924 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 185 59 59 27 = (144606, 15436960, 5502140) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 136 59 59 27 80 106 0 = 775054 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 136 59 59 27 80 26 775054 = 5334574 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 136 59 59 27 26 0 5334574 = 5718685 := by decide +kernel
private theorem hTR_o2 : triRankFastB 136 185 59 59 27 = 5718685 := by
  apply triRankFastB_of_chunk
  rw [show 185 + 1 = 80 + 106 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 106 = 80 + 26 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 185 59 59 27 244 2 30 cML_o2 rIL_o2 924 40 263 0 0 = (984501, 5919723) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 185 59 59 27 244 2 30 cML_o2 rIL_o2 924 40 223 984501 5919723 = (5646954, 62225648) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 185 59 59 27 244 2 30 cML_o2 rIL_o2 924 40 183 5646954 62225648 = (10021989, 224333606) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 185 59 59 27 244 2 30 cML_o2 rIL_o2 924 40 143 10021989 224333606 = (12945149, 444947926) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 185 59 59 27 244 2 30 cML_o2 rIL_o2 924 40 103 12945149 444947926 = (14393309, 609373959) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 185 59 59 27 244 2 30 cML_o2 rIL_o2 924 40 63 14393309 609373959 = (14648729, 646902032) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 185 59 59 27 244 2 30 cML_o2 rIL_o2 924 40 23 14648729 646902032 = (14648729, 646902032) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 185 59 59 27 244 2 30 cML_o2 rIL_o2 924 23 0 14648729 646902032 = (14648729, 646902032) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 185 59 59 27 244 2 = (14648729, 646902032) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 59 + 244 = 40 + 263 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 263 = 40 + 223 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 223 = 40 + 183 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 183 = 40 + 143 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 143 = 40 + 103 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 103 = 40 + 63 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 63 = 40 + 23 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  exact hPK_o2_7
private theorem row_o2_ok : rowCheck win12.lo win12.hi 1 (win12.ones 2) = true := by
  change rowCheck 2451 2550 1 ⟨136, 185, 59, 59, 27, 2, 29716⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win12.o3: S=147, D=200, w=64, t=64, u=29, g=3, A=20633
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 674, 702, 729, 755, 780, 804, 827, 849, 870, 890, 909, 927, 944, 960, 975, 989, 1002, 1014, 1025, 1035, 1044, 1052, 1059, 1065, 1070, 1074, 1077, 1079]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071]
private theorem hMF_o3 : cFastB 64 64 29 264 64 64 = 1080 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 1080 = 32 := by decide +kernel
private theorem hML_o3 : buildCMid 64 64 29 264 (nmin (200 + 1) 64) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 1080 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 200 64 64 29 = (182520, 21073590, 7530065) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 147 64 64 29 80 121 0 = 834480 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 147 64 64 29 80 41 834480 = 6382520 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 147 64 64 29 41 0 6382520 = 7791320 := by decide +kernel
private theorem hTR_o3 : triRankFastB 147 200 64 64 29 = 7791320 := by
  apply triRankFastB_of_chunk
  rw [show 200 + 1 = 80 + 121 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 121 = 80 + 41 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 200 64 64 29 264 3 32 cML_o3 rIL_o3 1080 40 288 0 0 = (1067801, 7485070) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 200 64 64 29 264 3 32 cML_o3 rIL_o3 1080 40 248 1067801 7485070 = (6607046, 75585736) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 200 64 64 29 264 3 32 cML_o3 rIL_o3 1080 40 208 6607046 75585736 = (12373104, 275724639) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 200 64 64 29 264 3 32 cML_o3 rIL_o3 1080 40 168 12373104 275724639 = (16469704, 572946039) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 200 64 64 29 264 3 32 cML_o3 rIL_o3 1080 40 128 16469704 572946039 = (18838309, 836744109) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 200 64 64 29 264 3 32 cML_o3 rIL_o3 1080 40 88 18838309 836744109 = (19591309, 947769068) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 200 64 64 29 264 3 32 cML_o3 rIL_o3 1080 40 48 19591309 947769068 = (19613629, 951787891) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 200 64 64 29 264 3 32 cML_o3 rIL_o3 1080 40 8 19613629 951787891 = (19613629, 951787891) := by decide +kernel
private theorem hPK_o3_8 : pluckerChunk 200 64 64 29 264 3 32 cML_o3 rIL_o3 1080 8 0 19613629 951787891 = (19613629, 951787891) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 200 64 64 29 264 3 = (19613629, 951787891) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 64 + 264 = 40 + 288 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 288 = 40 + 248 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 248 = 40 + 208 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 208 = 40 + 168 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 168 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_7]
  exact hPK_o3_8
private theorem row_o3_ok : rowCheck win12.lo win12.hi 1 (win12.ones 3) = true := by
  change rowCheck 2451 2550 1 ⟨147, 200, 64, 64, 29, 3, 20633⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win12.o4: S=158, D=215, w=68, t=68, u=31, g=4, A=28678
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 624, 656, 688, 720, 751, 781, 810, 838, 865, 891, 916, 940, 963, 985, 1006, 1026, 1045, 1063, 1080, 1096, 1111, 1125, 1138, 1150, 1161, 1171, 1180, 1188, 1195, 1201, 1206, 1210, 1213, 1215]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195]
private theorem hMF_o4 : cFastB 68 68 31 283 68 68 = 1216 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1216 = 34 := by decide +kernel
private theorem hML_o4 : buildCMid 68 68 31 283 (nmin (215 + 1) 68) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1216 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 215 68 68 31 = (221312, 27428400, 9712064) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 158 68 68 31 80 136 0 = 857219 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 158 68 68 31 80 56 857219 = 6971004 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 158 68 68 31 56 0 6971004 = 10168427 := by decide +kernel
private theorem hTR_o4 : triRankFastB 158 215 68 68 31 = 10168427 := by
  apply triRankFastB_of_chunk
  rw [show 215 + 1 = 80 + 136 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 136 = 80 + 56 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 215 68 68 31 283 4 34 cML_o4 rIL_o4 1216 40 311 0 0 = (1151101, 9217017) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 215 68 68 31 283 4 34 cML_o4 rIL_o4 1216 40 271 1151101 9217017 = (7483307, 90145728) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 215 68 68 31 283 4 34 cML_o4 rIL_o4 1216 40 231 7483307 90145728 = (14685482, 329995174) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 215 68 68 31 283 4 34 cML_o4 rIL_o4 1216 40 191 14685482 329995174 = (20038247, 707714776) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 215 68 68 31 283 4 34 cML_o4 rIL_o4 1216 40 151 20038247 707714776 = (23445447, 1081731776) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 215 68 68 31 283 4 34 cML_o4 rIL_o4 1216 40 111 23445447 1081731776 = (24936302, 1301348191) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 215 68 68 31 283 4 34 cML_o4 rIL_o4 1216 40 71 24936302 1301348191 = (25116590, 1333869355) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 215 68 68 31 283 4 34 cML_o4 rIL_o4 1216 40 31 25116590 1333869355 = (25116590, 1333869355) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 215 68 68 31 283 4 34 cML_o4 rIL_o4 1216 31 0 25116590 1333869355 = (25116590, 1333869355) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 215 68 68 31 283 4 = (25116590, 1333869355) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 68 + 283 = 40 + 311 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 311 = 40 + 271 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 271 = 40 + 231 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 231 = 40 + 191 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 191 = 40 + 151 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 151 = 40 + 111 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 111 = 40 + 71 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 71 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  exact hPK_o4_8
private theorem row_o4_ok : rowCheck win12.lo win12.hi 1 (win12.ones 4) = true := by
  change rowCheck 2451 2550 1 ⟨158, 215, 68, 68, 31, 4, 28678⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win12.o5: S=167, D=227, w=73, t=73, u=33, g=5, A=29069
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 663, 697, 731, 765, 799, 833, 866, 898, 929, 959, 988, 1016, 1043, 1069, 1094, 1118, 1141, 1163, 1184, 1204, 1223, 1241, 1258, 1274, 1289, 1303, 1316, 1328, 1339, 1349, 1358, 1366, 1373, 1379, 1384, 1388, 1391, 1393]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361]
private theorem hMF_o5 : cFastB 73 73 33 300 73 73 = 1394 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1394 = 37 := by decide +kernel
private theorem hML_o5 : buildCMid 73 73 33 300 (nmin (227 + 1) 73) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1394 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 227 73 73 33 = (266951, 35006128, 12565703) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 167 73 73 33 80 148 0 = 950720 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 167 73 73 33 80 68 950720 = 7712020 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 167 73 73 33 68 0 7712020 = 12940859 := by decide +kernel
private theorem hTR_o5 : triRankFastB 167 227 73 73 33 = 12940859 := by
  apply triRankFastB_of_chunk
  rw [show 227 + 1 = 80 + 148 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 148 = 80 + 68 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 227 73 73 33 300 5 37 cML_o5 rIL_o5 1394 40 333 0 0 = (1216551, 10955397) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 227 73 73 33 300 5 37 cML_o5 rIL_o5 1394 40 293 1216551 10955397 = (8235688, 104314497) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 227 73 73 33 300 5 37 cML_o5 rIL_o5 1394 40 253 8235688 104314497 = (17148437, 382664547) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 227 73 73 33 300 5 37 cML_o5 rIL_o5 1394 40 213 17148437 382664547 = (24001661, 844364850) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 227 73 73 33 300 5 37 cML_o5 rIL_o5 1394 40 173 24001661 844364850 = (28625381, 1337958990) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 227 73 73 33 300 5 37 cML_o5 rIL_o5 1394 40 133 28625381 1337958990 = (31024261, 1686044172) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 227 73 73 33 300 5 37 cML_o5 rIL_o5 1394 40 93 31024261 1686044172 = (31572651, 1784938804) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 227 73 73 33 300 5 37 cML_o5 rIL_o5 1394 40 53 31572651 1784938804 = (31574628, 1785367027) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 227 73 73 33 300 5 37 cML_o5 rIL_o5 1394 40 13 31574628 1785367027 = (31574628, 1785367027) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 227 73 73 33 300 5 37 cML_o5 rIL_o5 1394 13 0 31574628 1785367027 = (31574628, 1785367027) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 227 73 73 33 300 5 = (31574628, 1785367027) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 73 + 300 = 40 + 333 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 333 = 40 + 293 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 293 = 40 + 253 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 253 = 40 + 213 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 213 = 40 + 173 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 173 = 40 + 133 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 133 = 40 + 93 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 93 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  exact hPK_o5_9
private theorem row_o5_ok : rowCheck win12.lo win12.hi 1 (win12.ones 5) = true := by
  change rowCheck 2451 2550 1 ⟨167, 227, 73, 73, 33, 5, 29069⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win12.o6: S=177, D=241, w=77, t=77, u=35, g=6, A=29123
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 738, 774, 810, 846, 882, 918, 953, 987, 1020, 1052, 1083, 1113, 1142, 1170, 1197, 1223, 1248, 1272, 1295, 1317, 1338, 1358, 1377, 1395, 1412, 1428, 1443, 1457, 1470, 1482, 1493, 1503, 1512, 1520, 1527, 1533, 1538, 1542, 1545, 1547]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537]
private theorem hMF_o6 : cFastB 77 77 35 318 77 77 = 1548 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1548 = 39 := by decide +kernel
private theorem hML_o6 : buildCMid 77 77 35 318 (nmin (241 + 1) 77) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1548 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 241 77 77 35 = (315018, 43821042, 15654366) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 177 77 77 35 80 162 0 = 970877 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 177 77 77 35 80 82 970877 = 8063429 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 177 77 77 35 80 2 8063429 = 16160828 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 177 77 77 35 2 0 16160828 = 16161533 := by decide +kernel
private theorem hTR_o6 : triRankFastB 177 241 77 77 35 = 16161533 := by
  apply triRankFastB_of_chunk
  rw [show 241 + 1 = 80 + 162 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 162 = 80 + 82 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 82 = 80 + 2 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  exact hTR_o6_3
private theorem hPK_o6_0 : pluckerChunk 241 77 77 35 318 6 39 cML_o6 rIL_o6 1548 40 355 0 0 = (1293901, 12943355) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 241 77 77 35 318 6 39 cML_o6 rIL_o6 1548 40 315 1293901 12943355 = (8947285, 120589679) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 241 77 77 35 318 6 39 cML_o6 rIL_o6 1548 40 275 8947285 120589679 = (19672865, 442351873) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 241 77 77 35 318 6 39 cML_o6 rIL_o6 1548 40 235 19672865 442351873 = (28168553, 996493051) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 241 77 77 35 318 6 39 cML_o6 rIL_o6 1548 40 195 28168553 996493051 = (34190913, 1627036051) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 241 77 77 35 318 6 39 cML_o6 rIL_o6 1548 40 155 34190913 1627036051 = (37736512, 2136273525) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 241 77 77 35 318 6 39 cML_o6 rIL_o6 1548 40 115 37736512 2136273525 = (38970132, 2358917359) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 241 77 77 35 318 6 39 cML_o6 rIL_o6 1548 40 75 38970132 2358917359 = (39038915, 2373638086) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 241 77 77 35 318 6 39 cML_o6 rIL_o6 1548 40 35 39038915 2373638086 = (39038915, 2373638086) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 241 77 77 35 318 6 39 cML_o6 rIL_o6 1548 35 0 39038915 2373638086 = (39038915, 2373638086) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 241 77 77 35 318 6 = (39038915, 2373638086) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 77 + 318 = 40 + 355 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 355 = 40 + 315 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 315 = 40 + 275 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 275 = 40 + 235 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 235 = 40 + 195 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 195 = 40 + 155 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 155 = 40 + 115 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 115 = 40 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 75 = 40 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  exact hPK_o6_9
private theorem row_o6_ok : rowCheck win12.lo win12.hi 1 (win12.ones 6) = true := by
  change rowCheck 2451 2550 1 ⟨177, 241, 77, 77, 35, 6, 29123⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win12.o7: S=186, D=253, w=81, t=81, u=37, g=7, A=47621
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 779, 817, 855, 893, 931, 969, 1007, 1044, 1080, 1115, 1149, 1182, 1214, 1245, 1275, 1304, 1332, 1359, 1385, 1410, 1434, 1457, 1479, 1500, 1520, 1539, 1557, 1574, 1590, 1605, 1619, 1632, 1644, 1655, 1665, 1674, 1682, 1689, 1695, 1700, 1704, 1707, 1709]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680]
private theorem hMF_o7 : cFastB 81 81 37 334 81 81 = 1710 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1710 = 41 := by decide +kernel
private theorem hML_o7 : buildCMid 81 81 37 334 (nmin (253 + 1) 81) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1710 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 253 81 81 37 = (365085, 53329200, 19094791) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 186 81 81 37 80 174 0 = 1027611 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 186 81 81 37 80 94 1027611 = 8540309 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 186 81 81 37 80 14 8540309 = 19598219 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 186 81 81 37 14 0 19598219 = 19696919 := by decide +kernel
private theorem hTR_o7 : triRankFastB 186 253 81 81 37 = 19696919 := by
  apply triRankFastB_of_chunk
  rw [show 253 + 1 = 80 + 174 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 174 = 80 + 94 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 94 = 80 + 14 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 253 81 81 37 334 7 41 cML_o7 rIL_o7 1710 40 375 0 0 = (1359351, 14955435) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 253 81 81 37 334 7 41 cML_o7 rIL_o7 1710 40 335 1359351 14955435 = (9474397, 136684697) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 253 81 81 37 334 7 41 cML_o7 rIL_o7 1710 40 295 9474397 136684697 = (22087156, 500617237) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 253 81 81 37 334 7 41 cML_o7 rIL_o7 1710 40 255 22087156 500617237 = (32313279, 1145408602) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 253 81 81 37 334 7 41 cML_o7 rIL_o7 1710 40 215 32313279 1145408602 = (39812719, 1914195862) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 253 81 81 37 334 7 41 cML_o7 rIL_o7 1710 40 175 39812719 1914195862 = (44576159, 2589362322) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 253 81 81 37 334 7 41 cML_o7 rIL_o7 1710 40 135 44576159 2589362322 = (46666645, 2964602492) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 253 81 81 37 334 7 41 cML_o7 rIL_o7 1710 40 95 46666645 2964602492 = (46954264, 3026103828) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 253 81 81 37 334 7 41 cML_o7 rIL_o7 1710 40 55 46954264 3026103828 = (46954264, 3026103828) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 253 81 81 37 334 7 41 cML_o7 rIL_o7 1710 40 15 46954264 3026103828 = (46954264, 3026103828) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 253 81 81 37 334 7 41 cML_o7 rIL_o7 1710 15 0 46954264 3026103828 = (46954264, 3026103828) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 253 81 81 37 334 7 = (46954264, 3026103828) := by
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
private theorem row_o7_ok : rowCheck win12.lo win12.hi 1 (win12.ones 7) = true := by
  change rowCheck 2451 2550 1 ⟨186, 253, 81, 81, 37, 7, 47621⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win12.o8: S=194, D=264, w=86, t=86, u=40, g=8, A=63177
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 902, 943, 984, 1025, 1066, 1107, 1147, 1186, 1224, 1261, 1297, 1332, 1366, 1399, 1431, 1462, 1492, 1521, 1549, 1576, 1602, 1627, 1651, 1674, 1696, 1717, 1737, 1756, 1774, 1791, 1807, 1822, 1836, 1849, 1861, 1872, 1882, 1891, 1899, 1906, 1912, 1917, 1921, 1924, 1926]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917]
private theorem hMF_o8 : cFastB 86 86 40 350 86 86 = 1927 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1927 = 43 := by decide +kernel
private theorem hML_o8 : buildCMid 86 86 40 350 (nmin (264 + 1) 86) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1927 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 264 86 86 40 = (427794, 65354205, 23778114) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 194 86 86 40 80 185 0 = 1133471 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 194 86 86 40 80 105 1133471 = 9269276 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 194 86 86 40 80 25 9269276 = 23463267 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 194 86 86 40 25 0 23463267 = 23978067 := by decide +kernel
private theorem hTR_o8 : triRankFastB 194 264 86 86 40 = 23978067 := by
  apply triRankFastB_of_chunk
  rw [show 264 + 1 = 80 + 185 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 185 = 80 + 105 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 105 = 80 + 25 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 264 86 86 40 350 8 43 cML_o8 rIL_o8 1927 40 396 0 0 = (1418851, 17027176) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 264 86 86 40 350 8 43 cML_o8 rIL_o8 1927 40 356 1418851 17027176 = (9928191, 153063546) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 264 86 86 40 350 8 43 cML_o8 rIL_o8 1927 40 316 9928191 153063546 = (24775437, 560273716) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 264 86 86 40 350 8 43 cML_o8 rIL_o8 1927 40 276 24775437 560273716 = (37215379, 1304155296) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 264 86 86 40 350 8 43 cML_o8 rIL_o8 1927 40 236 37215379 1304155296 = (46598399, 2233673196) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 264 86 86 40 350 8 43 cML_o8 rIL_o8 1927 40 196 46598399 2233673196 = (52898219, 3106034296) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 264 86 86 40 350 8 43 cML_o8 rIL_o8 1927 40 156 52898219 3106034296 = (56133195, 3678211292) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 264 86 86 40 350 8 43 cML_o8 rIL_o8 1927 40 116 56133195 3678211292 = (56901825, 3841919483) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 264 86 86 40 350 8 43 cML_o8 rIL_o8 1927 40 76 56901825 3841919483 = (56907545, 3843349179) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 264 86 86 40 350 8 43 cML_o8 rIL_o8 1927 40 36 56907545 3843349179 = (56907545, 3843349179) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 264 86 86 40 350 8 43 cML_o8 rIL_o8 1927 36 0 56907545 3843349179 = (56907545, 3843349179) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 264 86 86 40 350 8 = (56907545, 3843349179) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 86 + 350 = 40 + 396 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 396 = 40 + 356 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 356 = 40 + 316 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 316 = 40 + 276 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 276 = 40 + 236 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 236 = 40 + 196 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 196 = 40 + 156 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 156 = 40 + 116 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 116 = 40 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 76 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  exact hPK_o8_10
private theorem row_o8_ok : rowCheck win12.lo win12.hi 1 (win12.ones 8) = true := by
  change rowCheck 2451 2550 1 ⟨194, 264, 86, 86, 40, 8, 63177⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win12.o9: S=154, D=209, w=68, t=68, u=31, g=1, A=789
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 624, 656, 688, 720, 751, 781, 810, 838, 865, 891, 916, 940, 963, 985, 1006, 1026, 1045, 1063, 1080, 1096, 1111, 1125, 1138, 1150, 1161, 1171, 1180, 1188, 1195, 1201, 1206, 1210, 1213, 1215]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187]
private theorem hMF_o9 : cFastB 68 68 31 277 68 68 = 1216 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1216 = 34 := by decide +kernel
private theorem hML_o9 : buildCMid 68 68 31 277 (nmin (209 + 1) 68) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1216 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 209 68 68 31 = (214016, 25878000, 9383648) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 154 68 68 31 80 130 0 = 925009 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 154 68 68 31 80 50 925009 = 7144858 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 154 68 68 31 50 0 7144858 = 9572317 := by decide +kernel
private theorem hTR_o9 : triRankFastB 154 209 68 68 31 = 9572317 := by
  apply triRankFastB_of_chunk
  rw [show 209 + 1 = 80 + 130 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 130 = 80 + 50 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 209 68 68 31 277 1 34 cML_o9 rIL_o9 1216 40 305 0 0 = (1133251, 5674947) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 209 68 68 31 277 1 34 cML_o9 rIL_o9 1216 40 265 1133251 5674947 = (7363343, 65437419) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 209 68 68 31 277 1 34 cML_o9 rIL_o9 1216 40 225 7363343 65437419 = (14567658, 262793735) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 209 68 68 31 277 1 34 cML_o9 rIL_o9 1216 40 185 14567658 262793735 = (19998303, 604332166) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 209 68 68 31 277 1 34 cML_o9 rIL_o9 1216 40 145 19998303 604332166 = (23484223, 960054046) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 209 68 68 31 277 1 34 cML_o9 rIL_o9 1216 40 105 23484223 960054046 = (25054119, 1179194688) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 209 68 68 31 277 1 34 cML_o9 rIL_o9 1216 40 65 25054119 1179194688 = (25269288, 1216362165) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 209 68 68 31 277 1 34 cML_o9 rIL_o9 1216 40 25 25269288 1216362165 = (25269288, 1216362165) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 209 68 68 31 277 1 34 cML_o9 rIL_o9 1216 25 0 25269288 1216362165 = (25269288, 1216362165) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 209 68 68 31 277 1 = (25269288, 1216362165) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 68 + 277 = 40 + 305 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 305 = 40 + 265 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 265 = 40 + 225 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 225 = 40 + 185 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 185 = 40 + 145 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 145 = 40 + 105 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 105 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  exact hPK_o9_8
private theorem row_o9_ok : rowCheck win12.lo win12.hi 1 (win12.ones 9) = true := by
  change rowCheck 2451 2550 1 ⟨154, 209, 68, 68, 31, 1, 789⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win12.h0: S=44, D=60, w=18, t=18, u=8, g=1, A=77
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
private theorem row_h0_ok : rowCheck win12.lo win12.hi 2 (win12.h0) = true := by
  change rowCheck 2451 2550 2 ⟨44, 60, 18, 18, 8, 1, 77⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win12.h1: S=127, D=172, w=56, t=56, u=26, g=16, A=169
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 512, 537, 561, 584, 606, 627, 647, 666, 684, 701, 717, 732, 746, 759, 771, 782, 792, 801, 809, 816, 822, 827, 831, 834, 836]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553, 584, 616, 648, 681, 714, 748, 782, 817]
private theorem hMF_h1 : cFastB 56 56 26 228 56 56 = 837 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 837 = 28 := by decide +kernel
private theorem hML_h1 : buildCMid 56 56 26 228 (nmin (172 + 1) 56) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 16 837 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 172 56 56 26 = (121365, 12077631, 4383207) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 127 56 56 26 80 93 0 = 786310 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 127 56 56 26 80 13 786310 = 4440810 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 127 56 56 26 13 0 4440810 = 4494500 := by decide +kernel
private theorem hTR_h1 : triRankFastB 127 172 56 56 26 = 4494500 := by
  apply triRankFastB_of_chunk
  rw [show 172 + 1 = 80 + 93 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  rw [show 93 = 80 + 13 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_1]
  exact hTR_h1_2
private theorem hPK_h1_0 : pluckerChunk 172 56 56 26 228 16 28 cML_h1 rIL_h1 837 40 244 0 0 = (823851, 16494084) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 172 56 56 26 228 16 28 cML_h1 rIL_h1 837 40 204 823851 16494084 = (4311644, 119538330) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 172 56 56 26 228 16 28 cML_h1 rIL_h1 837 40 164 4311644 119538330 = (6976184, 290343850) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 172 56 56 26 228 16 28 cML_h1 rIL_h1 837 40 124 6976184 290343850 = (8301540, 426562063) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 172 56 56 26 228 16 28 cML_h1 rIL_h1 837 40 84 8301540 426562063 = (8496583, 453183626) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 172 56 56 26 228 16 28 cML_h1 rIL_h1 837 40 44 8496583 453183626 = (8496583, 453183626) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 172 56 56 26 228 16 28 cML_h1 rIL_h1 837 40 4 8496583 453183626 = (8496583, 453183626) := by decide +kernel
private theorem hPK_h1_7 : pluckerChunk 172 56 56 26 228 16 28 cML_h1 rIL_h1 837 4 0 8496583 453183626 = (8496583, 453183626) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 172 56 56 26 228 16 = (8496583, 453183626) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 56 + 228 = 40 + 244 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 244 = 40 + 204 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 204 = 40 + 164 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 164 = 40 + 124 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 124 = 40 + 84 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 84 = 40 + 44 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  rw [show 44 = 40 + 4 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_6]
  exact hPK_h1_7
private theorem row_h1_ok : rowCheck win12.lo win12.hi 2 (win12.h1) = true := by
  change rowCheck 2451 2550 2 ⟨127, 172, 56, 56, 26, 16, 169⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win12_ok : windowCheck win12 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
