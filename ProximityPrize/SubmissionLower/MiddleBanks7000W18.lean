import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win18.o0: S=114, D=155, w=49, t=49, u=22, g=0, A=24834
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
private theorem row_o0_ok : rowCheck win18.lo win18.hi 1 (win18.ones 0) = true := by
  change rowCheck 3201 3300 1 ⟨114, 155, 49, 49, 22, 0, 24834⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win18.o1: S=129, D=175, w=56, t=56, u=25, g=1, A=37012
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 532, 556, 579, 601, 622, 642, 661, 679, 696, 712, 727, 741, 754, 766, 777, 787, 796, 804, 811, 817, 822, 826, 829, 831]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809]
private theorem hMF_o1 : cFastB 56 56 25 231 56 56 = 832 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 832 = 28 := by decide +kernel
private theorem hML_o1 : buildCMid 56 56 25 231 (nmin (175 + 1) 56) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 832 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 175 56 56 25 = (123136, 12439440, 4436380) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 129 56 56 25 80 96 0 = 752602 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 129 56 56 25 80 16 752602 = 4539212 := by decide +kernel
private theorem hTR_o1_2 : triRankChunk 129 56 56 25 16 0 4539212 = 4635296 := by decide +kernel
private theorem hTR_o1 : triRankFastB 129 175 56 56 25 = 4635296 := by
  apply triRankFastB_of_chunk
  rw [show 175 + 1 = 80 + 96 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  rw [show 96 = 80 + 16 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_1]
  exact hTR_o1_2
private theorem hPK_o1_0 : pluckerChunk 175 56 56 25 231 1 28 cML_o1 rIL_o1 832 40 247 0 0 = (930951, 4668921) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 175 56 56 25 231 1 28 cML_o1 rIL_o1 832 40 207 930951 4668921 = (5040232, 52135806) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 175 56 56 25 231 1 28 cML_o1 rIL_o1 832 40 167 5040232 52135806 = (8672650, 188821147) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 175 56 56 25 231 1 28 cML_o1 rIL_o1 832 40 127 8672650 188821147 = (10991170, 365336187) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 175 56 56 25 231 1 28 cML_o1 rIL_o1 832 40 87 10991170 365336187 = (11992101, 478924700) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 175 56 56 25 231 1 28 cML_o1 rIL_o1 832 40 47 11992101 478924700 = (12092740, 493551586) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 175 56 56 25 231 1 28 cML_o1 rIL_o1 832 40 7 12092740 493551586 = (12092740, 493551586) := by decide +kernel
private theorem hPK_o1_7 : pluckerChunk 175 56 56 25 231 1 28 cML_o1 rIL_o1 832 7 0 12092740 493551586 = (12092740, 493551586) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 175 56 56 25 231 1 = (12092740, 493551586) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 56 + 231 = 40 + 247 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 247 = 40 + 207 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 207 = 40 + 167 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 167 = 40 + 127 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 127 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_6]
  exact hPK_o1_7
private theorem row_o1_ok : rowCheck win18.lo win18.hi 1 (win18.ones 1) = true := by
  change rowCheck 3201 3300 1 ⟨129, 175, 56, 56, 25, 1, 37012⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win18.o2: S=144, D=196, w=62, t=62, u=28, g=2, A=28993
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 609, 637, 664, 690, 715, 739, 762, 784, 805, 825, 844, 862, 879, 895, 910, 924, 937, 949, 960, 970, 979, 987, 994, 1000, 1005, 1009, 1012, 1014]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891, 921, 952, 983]
private theorem hMF_o2 : cFastB 62 62 28 258 62 62 = 1015 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 1015 = 31 := by decide +kernel
private theorem hML_o2 : buildCMid 62 62 28 258 (nmin (196 + 1) 62) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 1015 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 196 62 62 28 = (168490, 19036325, 6733510) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 144 62 62 28 80 117 0 = 791328 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 144 62 62 28 80 37 791328 = 6001404 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 144 62 62 28 37 0 6001404 = 7057064 := by decide +kernel
private theorem hTR_o2 : triRankFastB 144 196 62 62 28 = 7057064 := by
  apply triRankFastB_of_chunk
  rw [show 196 + 1 = 80 + 117 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 117 = 80 + 37 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 196 62 62 28 258 2 31 cML_o2 rIL_o2 1015 40 280 0 0 = (1049951, 6310652) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 196 62 62 28 258 2 31 cML_o2 rIL_o2 1015 40 240 1049951 6310652 = (6326301, 67023400) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 196 62 62 28 258 2 31 cML_o2 rIL_o2 1015 40 200 6326301 67023400 = (11635578, 249438079) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 196 62 62 28 258 2 31 cML_o2 rIL_o2 1015 40 160 11635578 249438079 = (15371318, 519523019) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 196 62 62 28 258 2 31 cML_o2 rIL_o2 1015 40 120 15371318 519523019 = (17483134, 753933343) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 196 62 62 28 258 2 31 cML_o2 rIL_o2 1015 40 80 17483134 753933343 = (18101644, 844623273) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 196 62 62 28 258 2 31 cML_o2 rIL_o2 1015 40 40 18101644 844623273 = (18112711, 846609596) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 196 62 62 28 258 2 31 cML_o2 rIL_o2 1015 40 0 18112711 846609596 = (18112711, 846609596) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 196 62 62 28 258 2 = (18112711, 846609596) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 62 + 258 = 40 + 280 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 280 = 40 + 240 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 240 = 40 + 200 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 200 = 40 + 160 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 160 = 40 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 120 = 40 + 80 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 80 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  exact hPK_o2_7
private theorem row_o2_ok : rowCheck win18.lo win18.hi 1 (win18.ones 2) = true := by
  change rowCheck 3201 3300 1 ⟨144, 196, 62, 62, 28, 2, 28993⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win18.o3: S=158, D=215, w=68, t=68, u=31, g=3, A=33059
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 624, 656, 688, 720, 751, 781, 810, 838, 865, 891, 916, 940, 963, 985, 1006, 1026, 1045, 1063, 1080, 1096, 1111, 1125, 1138, 1150, 1161, 1171, 1180, 1188, 1195, 1201, 1206, 1210, 1213, 1215]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138, 1172, 1207]
private theorem hMF_o3 : cFastB 68 68 31 283 68 68 = 1216 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 1216 = 34 := by decide +kernel
private theorem hML_o3 : buildCMid 68 68 31 283 (nmin (215 + 1) 68) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 1216 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 215 68 68 31 = (221312, 27428400, 9712064) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 158 68 68 31 80 136 0 = 857219 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 158 68 68 31 80 56 857219 = 6971004 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 158 68 68 31 56 0 6971004 = 10168427 := by decide +kernel
private theorem hTR_o3 : triRankFastB 158 215 68 68 31 = 10168427 := by
  apply triRankFastB_of_chunk
  rw [show 215 + 1 = 80 + 136 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 136 = 80 + 56 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 215 68 68 31 283 3 34 cML_o3 rIL_o3 1216 40 311 0 0 = (1157051, 8107405) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 215 68 68 31 283 3 34 cML_o3 rIL_o3 1216 40 271 1157051 8107405 = (7528407, 82751506) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 215 68 68 31 283 3 34 cML_o3 rIL_o3 1216 40 231 7528407 82751506 = (14826504, 311707167) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 215 68 68 31 283 3 34 cML_o3 rIL_o3 1216 40 191 14826504 311707167 = (20296016, 684492943) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 215 68 68 31 283 3 34 cML_o3 rIL_o3 1216 40 151 20296016 684492943 = (23820096, 1062913143) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 215 68 68 31 283 3 34 cML_o3 rIL_o3 1216 40 111 23820096 1062913143 = (25422042, 1295261036) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 215 68 68 31 283 3 34 cML_o3 rIL_o3 1216 40 71 25422042 1295261036 = (25646451, 1335278792) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 215 68 68 31 283 3 34 cML_o3 rIL_o3 1216 40 31 25646451 1335278792 = (25646451, 1335278792) := by decide +kernel
private theorem hPK_o3_8 : pluckerChunk 215 68 68 31 283 3 34 cML_o3 rIL_o3 1216 31 0 25646451 1335278792 = (25646451, 1335278792) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 215 68 68 31 283 3 = (25646451, 1335278792) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 68 + 283 = 40 + 311 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 311 = 40 + 271 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 271 = 40 + 231 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 231 = 40 + 191 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 191 = 40 + 151 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 151 = 40 + 111 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 111 = 40 + 71 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  rw [show 71 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_7]
  exact hPK_o3_8
private theorem row_o3_ok : rowCheck win18.lo win18.hi 1 (win18.ones 3) = true := by
  change rowCheck 3201 3300 1 ⟨158, 215, 68, 68, 31, 3, 33059⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win18.o4: S=171, D=233, w=74, t=74, u=34, g=4, A=35870
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 735, 770, 805, 840, 874, 907, 939, 970, 1000, 1029, 1057, 1084, 1110, 1135, 1159, 1182, 1204, 1225, 1245, 1264, 1282, 1299, 1315, 1330, 1344, 1357, 1369, 1380, 1390, 1399, 1407, 1414, 1420, 1425, 1429, 1432, 1434]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266, 1302, 1339, 1376, 1414]
private theorem hMF_o4 : cFastB 74 74 34 307 74 74 = 1435 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1435 = 37 := by decide +kernel
private theorem hML_o4 : buildCMid 74 74 34 307 (nmin (233 + 1) 74) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1435 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 233 74 74 34 = (282695, 37990190, 13511680) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 171 74 74 34 80 154 0 = 922287 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 171 74 74 34 80 74 922287 = 7682440 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 171 74 74 34 74 0 7682440 = 14015095 := by decide +kernel
private theorem hTR_o4 : triRankFastB 171 233 74 74 34 = 14015095 := by
  apply triRankFastB_of_chunk
  rw [show 233 + 1 = 80 + 154 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 154 = 80 + 74 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 233 74 74 34 307 4 37 cML_o4 rIL_o4 1435 40 341 0 0 = (1258201, 10070919) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 233 74 74 34 307 4 37 cML_o4 rIL_o4 1435 40 301 1258201 10070919 = (8594331, 99528318) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 233 74 74 34 307 4 37 cML_o4 rIL_o4 1435 40 261 8594331 99528318 = (18232756, 376525781) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 233 74 74 34 307 4 37 cML_o4 rIL_o4 1435 40 221 18232756 376525781 = (25803994, 860454404) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 233 74 74 34 307 4 37 cML_o4 rIL_o4 1435 40 181 25803994 860454404 = (31082014, 1405819924) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 233 74 74 34 307 4 37 cML_o4 rIL_o4 1435 40 141 31082014 1405819924 = (34064879, 1829414413) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 233 74 74 34 307 4 37 cML_o4 rIL_o4 1435 40 101 34064879 1829414413 = (34978299, 1992198348) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 233 74 74 34 307 4 37 cML_o4 rIL_o4 1435 40 61 34978299 1992198348 = (35005651, 1997992696) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 233 74 74 34 307 4 37 cML_o4 rIL_o4 1435 40 21 35005651 1997992696 = (35005651, 1997992696) := by decide +kernel
private theorem hPK_o4_9 : pluckerChunk 233 74 74 34 307 4 37 cML_o4 rIL_o4 1435 21 0 35005651 1997992696 = (35005651, 1997992696) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 233 74 74 34 307 4 = (35005651, 1997992696) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 74 + 307 = 40 + 341 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 341 = 40 + 301 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 301 = 40 + 261 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 261 = 40 + 221 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 221 = 40 + 181 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 181 = 40 + 141 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 141 = 40 + 101 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 101 = 40 + 61 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  rw [show 61 = 40 + 21 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_8]
  exact hPK_o4_9
private theorem row_o4_ok : rowCheck win18.lo win18.hi 1 (win18.ones 4) = true := by
  change rowCheck 3201 3300 1 ⟨171, 233, 74, 74, 34, 4, 35870⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win18.o5: S=184, D=250, w=80, t=80, u=37, g=5, A=36248
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 779, 817, 855, 893, 931, 969, 1006, 1042, 1077, 1111, 1144, 1176, 1207, 1237, 1266, 1294, 1321, 1347, 1372, 1396, 1419, 1441, 1462, 1482, 1501, 1519, 1536, 1552, 1567, 1581, 1594, 1606, 1617, 1627, 1636, 1644, 1651, 1657, 1662, 1666, 1669, 1671]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437, 1476, 1515, 1555, 1595, 1636]
private theorem hMF_o5 : cFastB 80 80 37 330 80 80 = 1672 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1672 = 40 := by decide +kernel
private theorem hML_o5 : buildCMid 80 80 37 330 (nmin (250 + 1) 80) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1672 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 250 80 80 37 = (352792, 50919506, 18239335) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 184 80 80 37 80 171 0 = 1025168 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 184 80 80 37 80 91 1025168 = 8477343 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 184 80 80 37 80 11 8477343 = 18809566 := by decide +kernel
private theorem hTR_o5_3 : triRankChunk 184 80 80 37 11 0 18809566 = 18860045 := by decide +kernel
private theorem hTR_o5 : triRankFastB 184 250 80 80 37 = 18860045 := by
  apply triRankFastB_of_chunk
  rw [show 250 + 1 = 80 + 171 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 171 = 80 + 91 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  rw [show 91 = 80 + 11 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_2]
  exact hTR_o5_3
private theorem hPK_o5_0 : pluckerChunk 250 80 80 37 330 5 40 cML_o5 rIL_o5 1672 40 370 0 0 = (1353401, 12183344) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 250 80 80 37 330 5 40 cML_o5 rIL_o5 1672 40 330 1353401 12183344 = (9429336, 117176029) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 250 80 80 37 330 5 40 cML_o5 rIL_o5 1672 40 290 9429336 117176029 = (21762326, 443404593) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 250 80 80 37 330 5 40 cML_o5 rIL_o5 1672 40 250 21762326 443404593 = (31813588, 1043668630) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 250 80 80 37 330 5 40 cML_o5 rIL_o5 1672 40 210 31813588 1043668630 = (39203468, 1775767950) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 250 80 80 37 330 5 40 cML_o5 rIL_o5 1672 40 170 39203468 1775767950 = (43918148, 2427582470) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 250 80 80 37 330 5 40 cML_o5 rIL_o5 1672 40 130 43918148 2427582470 = (46019952, 2797357979) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 250 80 80 37 330 5 40 cML_o5 rIL_o5 1672 40 90 46019952 2797357979 = (46327614, 2862012382) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 250 80 80 37 330 5 40 cML_o5 rIL_o5 1672 40 50 46327614 2862012382 = (46327614, 2862012382) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 250 80 80 37 330 5 40 cML_o5 rIL_o5 1672 40 10 46327614 2862012382 = (46327614, 2862012382) := by decide +kernel
private theorem hPK_o5_10 : pluckerChunk 250 80 80 37 330 5 40 cML_o5 rIL_o5 1672 10 0 46327614 2862012382 = (46327614, 2862012382) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 250 80 80 37 330 5 = (46327614, 2862012382) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 80 + 330 = 40 + 370 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 370 = 40 + 330 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 330 = 40 + 290 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 290 = 40 + 250 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 250 = 40 + 210 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 210 = 40 + 170 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 170 = 40 + 130 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 130 = 40 + 90 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 90 = 40 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  rw [show 50 = 40 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_9]
  exact hPK_o5_10
private theorem row_o5_ok : rowCheck win18.lo win18.hi 1 (win18.ones 5) = true := by
  change rowCheck 3201 3300 1 ⟨184, 250, 80, 80, 37, 5, 36248⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win18.o6: S=197, D=268, w=86, t=86, u=39, g=6, A=37958
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 860, 900, 940, 980, 1020, 1060, 1100, 1140, 1179, 1217, 1254, 1290, 1325, 1359, 1392, 1424, 1455, 1485, 1514, 1542, 1569, 1595, 1620, 1644, 1667, 1689, 1710, 1730, 1749, 1767, 1784, 1800, 1815, 1829, 1842, 1854, 1865, 1875, 1884, 1892, 1899, 1905, 1910, 1914, 1917, 1919]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659, 1701, 1743, 1786, 1829, 1873, 1917]
private theorem hMF_o6 : cFastB 86 86 39 354 86 86 = 1920 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1920 = 43 := by decide +kernel
private theorem hML_o6 : buildCMid 86 86 39 354 (nmin (268 + 1) 86) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1920 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 268 86 86 39 = (433920, 67162400, 24086520) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 197 86 86 39 80 189 0 = 1087316 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 197 86 86 39 80 109 1087316 = 9064835 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 197 86 86 39 80 29 9064835 = 23982355 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 197 86 86 39 29 0 23982355 = 24773475 := by decide +kernel
private theorem hTR_o6 : triRankFastB 197 268 86 86 39 = 24773475 := by
  apply triRankFastB_of_chunk
  rw [show 268 + 1 = 80 + 189 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 189 = 80 + 109 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 109 = 80 + 29 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  exact hTR_o6_3
private theorem hPK_o6_0 : pluckerChunk 268 86 86 39 354 6 43 cML_o6 rIL_o6 1920 40 400 0 0 = (1454551, 14545508) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 268 86 86 39 354 6 43 cML_o6 rIL_o6 1920 40 360 1454551 14545508 = (10198791, 136805898) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 268 86 86 39 354 6 43 cML_o6 rIL_o6 1920 40 320 10198791 136805898 = (25499655, 516798336) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 268 86 86 39 354 6 43 cML_o6 rIL_o6 1920 40 280 25499655 516798336 = (38510565, 1242744400) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 268 86 86 39 354 6 43 cML_o6 rIL_o6 1920 40 240 38510565 1242744400 = (48492405, 2189141480) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 268 86 86 39 354 6 43 cML_o6 rIL_o6 1920 40 200 48492405 2189141480 = (55402245, 3116933760) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 268 86 86 39 354 6 43 cML_o6 rIL_o6 1920 40 160 55402245 3116933760 = (59245931, 3781502688) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 268 86 86 39 354 6 43 cML_o6 rIL_o6 1920 40 120 59245931 3781502688 = (60420381, 4027629700) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 268 86 86 39 354 6 43 cML_o6 rIL_o6 1920 40 80 60420381 4027629700 = (60461814, 4037750475) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 268 86 86 39 354 6 43 cML_o6 rIL_o6 1920 40 40 60461814 4037750475 = (60461814, 4037750475) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 268 86 86 39 354 6 43 cML_o6 rIL_o6 1920 40 0 60461814 4037750475 = (60461814, 4037750475) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 268 86 86 39 354 6 = (60461814, 4037750475) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 86 + 354 = 40 + 400 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 400 = 40 + 360 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 360 = 40 + 320 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 320 = 40 + 280 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 280 = 40 + 240 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 240 = 40 + 200 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 200 = 40 + 160 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 160 = 40 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 120 = 40 + 80 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 80 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  exact hPK_o6_10
private theorem row_o6_ok : rowCheck win18.lo win18.hi 1 (win18.ones 6) = true := by
  change rowCheck 3201 3300 1 ⟨197, 268, 86, 86, 39, 6, 37958⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win18.o7: S=209, D=284, w=92, t=92, u=42, g=7, A=45731
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 989, 1032, 1075, 1118, 1161, 1204, 1247, 1290, 1332, 1373, 1413, 1452, 1490, 1527, 1563, 1598, 1632, 1665, 1697, 1728, 1758, 1787, 1815, 1842, 1868, 1893, 1917, 1940, 1962, 1983, 2003, 2022, 2040, 2057, 2073, 2088, 2102, 2115, 2127, 2138, 2148, 2157, 2165, 2172, 2178, 2183, 2187, 2190, 2192]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852, 1896, 1941, 1986, 2032, 2078, 2125, 2172]
private theorem hMF_o7 : cFastB 92 92 42 376 92 92 = 2193 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 2193 = 46 := by decide +kernel
private theorem hML_o7 : buildCMid 92 92 42 376 (nmin (284 + 1) 92) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 2193 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 284 92 92 42 = (524127, 86074519, 31138321) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 209 92 92 42 80 205 0 = 1197882 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 209 92 92 42 80 125 1197882 = 9843751 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 209 92 92 42 80 45 9843751 = 28879741 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 209 92 92 42 45 0 28879741 = 31732920 := by decide +kernel
private theorem hTR_o7 : triRankFastB 209 284 92 92 42 = 31732920 := by
  apply triRankFastB_of_chunk
  rw [show 284 + 1 = 80 + 205 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 205 = 80 + 125 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 125 = 80 + 45 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 284 92 92 42 376 7 46 cML_o7 rIL_o7 2193 40 428 0 0 = (1543801, 16979394) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 284 92 92 42 376 7 46 cML_o7 rIL_o7 2193 40 388 1543801 16979394 = (10875291, 156678024) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 284 92 92 42 376 7 46 cML_o7 rIL_o7 2193 40 348 10875291 156678024 = (29122393, 589831170) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 284 92 92 42 376 7 46 cML_o7 rIL_o7 2193 40 308 29122393 589831170 = (45473242, 1439988162) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 284 92 92 42 376 7 46 cML_o7 rIL_o7 2193 40 268 45473242 1439988162 = (58419667, 2609568154) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 284 92 92 42 376 7 46 cML_o7 rIL_o7 2193 40 228 58419667 2609568154 = (67857327, 3835905434) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 284 92 92 42 376 7 46 cML_o7 rIL_o7 2193 40 188 67857327 3835905434 = (73786192, 4838301269) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 284 92 92 42 376 7 46 cML_o7 rIL_o7 2193 40 148 73786192 4838301269 = (76353877, 5369394072) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 284 92 92 42 376 7 46 cML_o7 rIL_o7 2193 40 108 76353877 5369394072 = (76730248, 5460452909) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 284 92 92 42 376 7 46 cML_o7 rIL_o7 2193 40 68 76730248 5460452909 = (76730248, 5460452909) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 284 92 92 42 376 7 46 cML_o7 rIL_o7 2193 40 28 76730248 5460452909 = (76730248, 5460452909) := by decide +kernel
private theorem hPK_o7_11 : pluckerChunk 284 92 92 42 376 7 46 cML_o7 rIL_o7 2193 28 0 76730248 5460452909 = (76730248, 5460452909) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 284 92 92 42 376 7 = (76730248, 5460452909) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 92 + 376 = 40 + 428 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 428 = 40 + 388 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 388 = 40 + 348 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 348 = 40 + 308 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 308 = 40 + 268 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 268 = 40 + 228 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 228 = 40 + 188 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 188 = 40 + 148 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 148 = 40 + 108 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 108 = 40 + 68 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  rw [show 68 = 40 + 28 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_10]
  exact hPK_o7_11
private theorem row_o7_ok : rowCheck win18.lo win18.hi 1 (win18.ones 7) = true := by
  change rowCheck 3201 3300 1 ⟨209, 284, 92, 92, 42, 7, 45731⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win18.o8: S=223, D=303, w=97, t=97, u=44, g=8, A=48090
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1080, 1125, 1170, 1215, 1260, 1305, 1350, 1395, 1440, 1484, 1527, 1569, 1610, 1650, 1689, 1727, 1764, 1800, 1835, 1869, 1902, 1934, 1965, 1995, 2024, 2052, 2079, 2105, 2130, 2154, 2177, 2199, 2220, 2240, 2259, 2277, 2294, 2310, 2325, 2339, 2352, 2364, 2375, 2385, 2394, 2402, 2409, 2415, 2420, 2424, 2427, 2429]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101, 2148, 2196, 2244, 2293, 2342, 2392]
private theorem hMF_o8 : cFastB 97 97 44 400 97 97 = 2430 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 2430 = 49 := by decide +kernel
private theorem hML_o8 : buildCMid 97 97 44 400 (nmin (303 + 1) 97) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 2430 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 303 97 97 44 = (620865, 108616950, 38892345) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 223 97 97 44 80 224 0 = 1214292 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 223 97 97 44 80 144 1214292 = 10153695 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 223 97 97 44 80 64 10153695 = 32398174 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 223 97 97 44 64 0 32398174 = 40186014 := by decide +kernel
private theorem hTR_o8 : triRankFastB 223 303 97 97 44 = 40186014 := by
  apply triRankFastB_of_chunk
  rw [show 303 + 1 = 80 + 224 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 224 = 80 + 144 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 144 = 80 + 64 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 303 97 97 44 400 8 49 cML_o8 rIL_o8 2430 40 457 0 0 = (1650901, 19805497) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 303 97 97 44 400 8 49 cML_o8 rIL_o8 2430 40 417 1650901 19805497 = (11687091, 179973117) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 303 97 97 44 400 8 49 cML_o8 rIL_o8 2430 40 377 11687091 179973117 = (32827316, 674881713) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 303 97 97 44 400 8 49 cML_o8 rIL_o8 2430 40 337 32827316 674881713 = (52813505, 1663046502) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 303 97 97 44 400 8 49 cML_o8 rIL_o8 2430 40 297 52813505 1663046502 = (69096721, 3080471726) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 303 97 97 44 400 8 49 cML_o8 rIL_o8 2430 40 257 69096721 3080471726 = (81492881, 4651591026) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 303 97 97 44 400 8 49 cML_o8 rIL_o8 2430 40 217 81492881 4651591026 = (90001041, 6065499126) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 303 97 97 44 400 8 49 cML_o8 rIL_o8 2430 40 177 90001041 6065499126 = (94642555, 7015981557) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 303 97 97 44 400 8 49 cML_o8 rIL_o8 2430 40 137 94642555 7015981557 = (96044755, 7355159689) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 303 97 97 44 400 8 49 cML_o8 rIL_o8 2430 40 97 96044755 7355159689 = (96097543, 7369813923) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 303 97 97 44 400 8 49 cML_o8 rIL_o8 2430 40 57 96097543 7369813923 = (96097543, 7369813923) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 303 97 97 44 400 8 49 cML_o8 rIL_o8 2430 40 17 96097543 7369813923 = (96097543, 7369813923) := by decide +kernel
private theorem hPK_o8_12 : pluckerChunk 303 97 97 44 400 8 49 cML_o8 rIL_o8 2430 17 0 96097543 7369813923 = (96097543, 7369813923) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 303 97 97 44 400 8 = (96097543, 7369813923) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 97 + 400 = 40 + 457 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 457 = 40 + 417 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 417 = 40 + 377 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 377 = 40 + 337 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 337 = 40 + 297 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 297 = 40 + 257 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 257 = 40 + 217 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 217 = 40 + 177 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 177 = 40 + 137 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 137 = 40 + 97 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 97 = 40 + 57 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  rw [show 57 = 40 + 17 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_11]
  exact hPK_o8_12
private theorem row_o8_ok : rowCheck win18.lo win18.hi 1 (win18.ones 8) = true := by
  change rowCheck 3201 3300 1 ⟨223, 303, 97, 97, 44, 8, 48090⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win18.o9: S=179, D=243, w=79, t=79, u=37, g=1, A=795
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 779, 817, 855, 893, 931, 968, 1004, 1039, 1073, 1106, 1138, 1169, 1199, 1228, 1256, 1283, 1309, 1334, 1358, 1381, 1403, 1424, 1444, 1463, 1481, 1498, 1514, 1529, 1543, 1556, 1568, 1579, 1589, 1598, 1606, 1613, 1619, 1624, 1628, 1631, 1633]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222, 1257, 1293, 1329, 1366, 1403, 1441, 1479, 1518, 1557, 1597]
private theorem hMF_o9 : cFastB 79 79 37 322 79 79 = 1634 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1634 = 40 := by decide +kernel
private theorem hML_o9 : buildCMid 79 79 37 322 (nmin (243 + 1) 79) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1634 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 243 79 79 37 = (334153, 46975049, 17063824) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 179 79 79 37 80 164 0 = 1061635 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 179 79 79 37 80 84 1061635 = 8565620 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 179 79 79 37 80 4 8565620 = 17348103 := by decide +kernel
private theorem hTR_o9_3 : triRankChunk 179 79 79 37 4 0 17348103 = 17351638 := by decide +kernel
private theorem hTR_o9 : triRankFastB 179 243 79 79 37 = 17351638 := by
  apply triRankFastB_of_chunk
  rw [show 243 + 1 = 80 + 164 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 164 = 80 + 84 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  rw [show 84 = 80 + 4 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_2]
  exact hTR_o9_3
private theorem hPK_o9_0 : pluckerChunk 243 79 79 37 322 1 40 cML_o9 rIL_o9 1634 40 361 0 0 = (1335551, 6680973) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 243 79 79 37 322 1 40 cML_o9 rIL_o9 1634 40 321 1335551 6680973 = (9294127, 78325448) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 243 79 79 37 322 1 40 cML_o9 rIL_o9 1634 40 281 9294127 78325448 = (21296550, 328373506) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 243 79 79 37 322 1 40 cML_o9 rIL_o9 1634 40 241 21296550 328373506 = (31263929, 836667548) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 243 79 79 37 322 1 40 cML_o9 rIL_o9 1634 40 201 31263929 836667548 = (38652609, 1500898448) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 243 79 79 37 322 1 40 cML_o9 rIL_o9 1634 40 161 38652609 1500898448 = (43426889, 2117002948) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 243 79 79 37 322 1 40 cML_o9 rIL_o9 1634 40 121 43426889 2117002948 = (45643275, 2486497342) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 243 79 79 37 322 1 40 cML_o9 rIL_o9 1634 40 81 45643275 2486497342 = (46019265, 2562078396) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 243 79 79 37 322 1 40 cML_o9 rIL_o9 1634 40 41 46019265 2562078396 = (46019265, 2562078396) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 243 79 79 37 322 1 40 cML_o9 rIL_o9 1634 40 1 46019265 2562078396 = (46019265, 2562078396) := by decide +kernel
private theorem hPK_o9_10 : pluckerChunk 243 79 79 37 322 1 40 cML_o9 rIL_o9 1634 1 0 46019265 2562078396 = (46019265, 2562078396) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 243 79 79 37 322 1 = (46019265, 2562078396) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 79 + 322 = 40 + 361 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 361 = 40 + 321 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 321 = 40 + 281 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 281 = 40 + 241 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 241 = 40 + 201 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 201 = 40 + 161 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 161 = 40 + 121 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 121 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_8]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_9]
  exact hPK_o9_10
private theorem row_o9_ok : rowCheck win18.lo win18.hi 1 (win18.ones 9) = true := by
  change rowCheck 3201 3300 1 ⟨179, 243, 79, 79, 37, 1, 795⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win18.h0: S=36, D=49, w=15, t=15, u=6, g=1, A=73
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 55, 60, 64, 67, 69]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69]
private theorem hMF_h0 : cFastB 15 15 6 64 15 15 = 70 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 70 = 8 := by decide +kernel
private theorem hML_h0 : buildCMid 15 15 6 64 (nmin (49 + 1) 15) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 70 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 49 15 15 6 = (2975, 83615, 28000) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 36 15 15 6 50 0 0 = 31933 := by decide +kernel
private theorem hTR_h0 : triRankFastB 36 49 15 15 6 = 31933 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 49 15 15 6 64 1 8 cML_h0 rIL_h0 70 40 39 0 0 = (66178, 653694) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 49 15 15 6 64 1 8 cML_h0 rIL_h0 70 39 0 66178 653694 = (76510, 981611) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 49 15 15 6 64 1 = (76510, 981611) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 15 + 64 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  exact hPK_h0_1
private theorem row_h0_ok : rowCheck win18.lo win18.hi 2 (win18.h0) = true := by
  change rowCheck 3201 3300 2 ⟨36, 49, 15, 15, 6, 1, 73⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win18.h1: S=111, D=151, w=49, t=49, u=23, g=12, A=142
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
private theorem row_h1_ok : rowCheck win18.lo win18.hi 2 (win18.h1) = true := by
  change rowCheck 3201 3300 2 ⟨111, 151, 49, 49, 23, 12, 142⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win18_ok : windowCheck win18 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
