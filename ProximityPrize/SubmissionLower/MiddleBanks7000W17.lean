import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win17.o0: S=114, D=155, w=49, t=49, u=22, g=0, A=24020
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
private theorem row_o0_ok : rowCheck win17.lo win17.hi 1 (win17.ones 0) = true := by
  change rowCheck 3081 3200 1 ⟨114, 155, 49, 49, 22, 0, 24020⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win17.o1: S=128, D=174, w=56, t=56, u=25, g=1, A=34379
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 532, 556, 579, 601, 622, 642, 661, 679, 696, 712, 727, 741, 754, 766, 777, 787, 796, 804, 811, 817, 822, 826, 829, 831]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809]
private theorem hMF_o1 : cFastB 56 56 25 230 56 56 = 832 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 832 = 28 := by decide +kernel
private theorem hML_o1 : buildCMid 56 56 25 230 (nmin (174 + 1) 56) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 832 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 174 56 56 25 = (122304, 12293840, 4405609) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 128 56 56 25 80 95 0 = 752602 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 128 56 56 25 80 15 752602 = 4471364 := by decide +kernel
private theorem hTR_o1_2 : triRankChunk 128 56 56 25 15 0 4471364 = 4551264 := by decide +kernel
private theorem hTR_o1 : triRankFastB 128 174 56 56 25 = 4551264 := by
  apply triRankFastB_of_chunk
  rw [show 174 + 1 = 80 + 95 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  rw [show 95 = 80 + 15 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_1]
  exact hTR_o1_2
private theorem hPK_o1_0 : pluckerChunk 174 56 56 25 230 1 28 cML_o1 rIL_o1 832 40 246 0 0 = (925001, 4639332) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 174 56 56 25 230 1 28 cML_o1 rIL_o1 832 40 206 925001 4639332 = (5004443, 51761538) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 174 56 56 25 230 1 28 cML_o1 rIL_o1 832 40 166 5004443 51761538 = (8603581, 187153857) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 174 56 56 25 230 1 28 cML_o1 rIL_o1 832 40 126 8603581 187153857 = (10888821, 361061977) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 174 56 56 25 230 1 28 cML_o1 rIL_o1 832 40 86 10888821 361061977 = (11858526, 470989616) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 174 56 56 25 230 1 28 cML_o1 rIL_o1 832 40 46 11858526 470989616 = (11949484, 484190426) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 174 56 56 25 230 1 28 cML_o1 rIL_o1 832 40 6 11949484 484190426 = (11949484, 484190426) := by decide +kernel
private theorem hPK_o1_7 : pluckerChunk 174 56 56 25 230 1 28 cML_o1 rIL_o1 832 6 0 11949484 484190426 = (11949484, 484190426) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 174 56 56 25 230 1 = (11949484, 484190426) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 56 + 230 = 40 + 246 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 246 = 40 + 206 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 206 = 40 + 166 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 166 = 40 + 126 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 126 = 40 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 86 = 40 + 46 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  rw [show 46 = 40 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_6]
  exact hPK_o1_7
private theorem row_o1_ok : rowCheck win17.lo win17.hi 1 (win17.ones 1) = true := by
  change rowCheck 3081 3200 1 ⟨128, 174, 56, 56, 25, 1, 34379⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win17.o2: S=142, D=193, w=62, t=62, u=28, g=2, A=33039
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 609, 637, 664, 690, 715, 739, 762, 784, 805, 825, 844, 862, 879, 895, 910, 924, 937, 949, 960, 970, 979, 987, 994, 1000, 1005, 1009, 1012, 1014]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891, 921, 952, 983]
private theorem hMF_o2 : cFastB 62 62 28 255 62 62 = 1015 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 1015 = 31 := by decide +kernel
private theorem hML_o2 : buildCMid 62 62 28 255 (nmin (193 + 1) 62) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 1015 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 193 62 62 28 = (165445, 18442550, 6608665) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 142 62 62 28 80 114 0 = 822226 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 142 62 62 28 80 34 822226 = 5995280 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 142 62 62 28 34 0 5995280 = 6828595 := by decide +kernel
private theorem hTR_o2 : triRankFastB 142 193 62 62 28 = 6828595 := by
  apply triRankFastB_of_chunk
  rw [show 193 + 1 = 80 + 114 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 114 = 80 + 34 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 193 62 62 28 255 2 31 cML_o2 rIL_o2 1015 40 277 0 0 = (1032101, 6204035) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 193 62 62 28 255 2 31 cML_o2 rIL_o2 1015 40 237 1032101 6204035 = (6207546, 65765233) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 193 62 62 28 255 2 31 cML_o2 rIL_o2 1015 40 197 6207546 65765233 = (11395023, 243888943) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 193 62 62 28 255 2 31 cML_o2 rIL_o2 1015 40 157 11395023 243888943 = (15008963, 504962303) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 193 62 62 28 255 2 31 cML_o2 rIL_o2 1015 40 117 15008963 504962303 = (16999243, 725524422) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 193 62 62 28 255 2 31 cML_o2 rIL_o2 1015 40 77 16999243 725524422 = (17530563, 803123659) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 193 62 62 28 255 2 31 cML_o2 rIL_o2 1015 40 37 17530563 803123659 = (17535643, 804036148) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 193 62 62 28 255 2 31 cML_o2 rIL_o2 1015 37 0 17535643 804036148 = (17535643, 804036148) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 193 62 62 28 255 2 = (17535643, 804036148) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 62 + 255 = 40 + 277 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 277 = 40 + 237 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 237 = 40 + 197 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 197 = 40 + 157 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 157 = 40 + 117 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 117 = 40 + 77 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 77 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  exact hPK_o2_7
private theorem row_o2_ok : rowCheck win17.lo win17.hi 1 (win17.ones 2) = true := by
  change rowCheck 3081 3200 1 ⟨142, 193, 62, 62, 28, 2, 33039⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win17.o3: S=155, D=211, w=68, t=68, u=31, g=3, A=38322
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 624, 656, 688, 720, 751, 781, 810, 838, 865, 891, 916, 940, 963, 985, 1006, 1026, 1045, 1063, 1080, 1096, 1111, 1125, 1138, 1150, 1161, 1171, 1180, 1188, 1195, 1201, 1206, 1210, 1213, 1215]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138, 1172, 1207]
private theorem hMF_o3 : cFastB 68 68 31 279 68 68 = 1216 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 1216 = 34 := by decide +kernel
private theorem hML_o3 : buildCMid 68 68 31 279 (nmin (211 + 1) 68) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 1216 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 211 68 68 31 = (216448, 26389936, 9493120) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 155 68 68 31 80 132 0 = 890687 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 155 68 68 31 80 52 890687 = 7051271 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 155 68 68 31 52 0 7051271 = 9719603 := by decide +kernel
private theorem hTR_o3 : triRankFastB 155 211 68 68 31 = 9719603 := by
  apply triRankFastB_of_chunk
  rw [show 211 + 1 = 80 + 132 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 132 = 80 + 52 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 211 68 68 31 279 3 34 cML_o3 rIL_o3 1216 40 307 0 0 = (1133251, 7941449) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 211 68 68 31 279 3 34 cML_o3 rIL_o3 1216 40 267 1133251 7941449 = (7358231, 80893550) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 211 68 68 31 279 3 34 cML_o3 rIL_o3 1216 40 227 7358231 80893550 = (14461768, 303631679) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 211 68 68 31 279 3 34 cML_o3 rIL_o3 1216 40 187 14461768 303631679 = (19736720, 662885583) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 211 68 68 31 279 3 34 cML_o3 rIL_o3 1216 40 147 19736720 662885583 = (23066240, 1019992183) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 211 68 68 31 279 3 34 cML_o3 rIL_o3 1216 40 107 23066240 1019992183 = (24488291, 1225666043) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 211 68 68 31 279 3 34 cML_o3 rIL_o3 1216 40 67 24488291 1225666043 = (24647195, 1253873624) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 211 68 68 31 279 3 34 cML_o3 rIL_o3 1216 40 27 24647195 1253873624 = (24647195, 1253873624) := by decide +kernel
private theorem hPK_o3_8 : pluckerChunk 211 68 68 31 279 3 34 cML_o3 rIL_o3 1216 27 0 24647195 1253873624 = (24647195, 1253873624) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 211 68 68 31 279 3 = (24647195, 1253873624) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 68 + 279 = 40 + 307 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 307 = 40 + 267 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 267 = 40 + 227 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 227 = 40 + 187 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 187 = 40 + 147 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 147 = 40 + 107 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 107 = 40 + 67 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  rw [show 67 = 40 + 27 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_7]
  exact hPK_o3_8
private theorem row_o3_ok : rowCheck win17.lo win17.hi 1 (win17.ones 3) = true := by
  change rowCheck 3081 3200 1 ⟨155, 211, 68, 68, 31, 3, 38322⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win17.o4: S=169, D=230, w=74, t=74, u=33, g=4, A=32891
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 663, 697, 731, 765, 799, 833, 867, 900, 932, 963, 993, 1022, 1050, 1077, 1103, 1128, 1152, 1175, 1197, 1218, 1238, 1257, 1275, 1292, 1308, 1323, 1337, 1350, 1362, 1373, 1383, 1392, 1400, 1407, 1413, 1418, 1422, 1425, 1427]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266, 1302, 1339, 1376, 1414]
private theorem hMF_o4 : cFastB 74 74 33 304 74 74 = 1428 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1428 = 37 := by decide +kernel
private theorem hML_o4 : buildCMid 74 74 33 304 (nmin (230 + 1) 74) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1428 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 230 74 74 33 = (277032, 36810151, 13204240) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 169 74 74 33 80 151 0 = 953332 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 169 74 74 33 80 71 953332 = 7783767 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 169 74 74 33 71 0 7783767 = 13566119 := by decide +kernel
private theorem hTR_o4 : triRankFastB 169 230 74 74 33 = 13566119 := by
  apply triRankFastB_of_chunk
  rw [show 230 + 1 = 80 + 151 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 151 = 80 + 71 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 230 74 74 33 304 4 37 cML_o4 rIL_o4 1428 40 338 0 0 = (1240351, 9928602) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 230 74 74 33 304 4 37 cML_o4 rIL_o4 1428 40 298 1240351 9928602 = (8448731, 97993642) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 230 74 74 33 304 4 37 cML_o4 rIL_o4 1428 40 258 8448731 97993642 = (17862436, 369584495) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 230 74 74 33 304 4 37 cML_o4 rIL_o4 1428 40 218 17862436 369584495 = (25218568, 840506748) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 230 74 74 33 304 4 37 cML_o4 rIL_o4 1428 40 178 25218568 840506748 = (30292608, 1365177388) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 230 74 74 33 304 4 37 cML_o4 rIL_o4 1428 40 138 30292608 1365177388 = (33083919, 1761469281) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 230 74 74 33 304 4 37 cML_o4 rIL_o4 1428 40 98 33083919 1761469281 = (33867829, 1900932592) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 230 74 74 33 304 4 37 cML_o4 rIL_o4 1428 40 58 33867829 1900932592 = (33882354, 1904013517) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 230 74 74 33 304 4 37 cML_o4 rIL_o4 1428 40 18 33882354 1904013517 = (33882354, 1904013517) := by decide +kernel
private theorem hPK_o4_9 : pluckerChunk 230 74 74 33 304 4 37 cML_o4 rIL_o4 1428 18 0 33882354 1904013517 = (33882354, 1904013517) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 230 74 74 33 304 4 = (33882354, 1904013517) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 74 + 304 = 40 + 338 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 338 = 40 + 298 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 298 = 40 + 258 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 258 = 40 + 218 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 218 = 40 + 178 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 178 = 40 + 138 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 138 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_8]
  exact hPK_o4_9
private theorem row_o4_ok : rowCheck win17.lo win17.hi 1 (win17.ones 4) = true := by
  change rowCheck 3081 3200 1 ⟨169, 230, 74, 74, 33, 4, 32891⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win17.o5: S=182, D=247, w=79, t=79, u=36, g=5, A=47896
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 740, 777, 814, 851, 888, 925, 962, 998, 1033, 1067, 1100, 1132, 1163, 1193, 1222, 1250, 1277, 1303, 1328, 1352, 1375, 1397, 1418, 1438, 1457, 1475, 1492, 1508, 1523, 1537, 1550, 1562, 1573, 1583, 1592, 1600, 1607, 1613, 1618, 1622, 1625, 1627]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437, 1476, 1515, 1555, 1595]
private theorem hMF_o5 : cFastB 79 79 36 326 79 79 = 1628 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1628 = 40 := by decide +kernel
private theorem hML_o5 : buildCMid 79 79 36 326 (nmin (247 + 1) 79) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1628 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 247 79 79 36 = (339438, 48400440, 17310672) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 182 79 79 36 80 168 0 = 1018308 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 182 79 79 36 80 88 1018308 = 8379572 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 182 79 79 36 80 8 8379572 = 17958678 := by decide +kernel
private theorem hTR_o5_3 : triRankChunk 182 79 79 36 8 0 17958678 = 17979888 := by decide +kernel
private theorem hTR_o5 : triRankFastB 182 247 79 79 36 = 17979888 := by
  apply triRankFastB_of_chunk
  rw [show 247 + 1 = 80 + 168 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 168 = 80 + 88 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  rw [show 88 = 80 + 8 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_2]
  exact hTR_o5_3
private theorem hPK_o5_0 : pluckerChunk 247 79 79 36 326 5 40 cML_o5 rIL_o5 1628 40 365 0 0 = (1335551, 12023177) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 247 79 79 36 326 5 40 cML_o5 rIL_o5 1628 40 325 1335551 12023177 = (9289679, 115509771) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 247 79 79 36 326 5 40 cML_o5 rIL_o5 1628 40 285 9289679 115509771 = (21089913, 435476622) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 247 79 79 36 326 5 40 cML_o5 rIL_o5 1628 40 245 21089913 435476622 = (30638959, 1016465037) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 247 79 79 36 326 5 40 cML_o5 rIL_o5 1628 40 205 30638959 1016465037 = (37593559, 1713528557) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 247 79 79 36 326 5 40 cML_o5 rIL_o5 1628 40 165 37593559 1713528557 = (41943359, 2319667277) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 247 79 79 36 326 5 40 cML_o5 rIL_o5 1628 40 125 41943359 2319667277 = (43772304, 2643053980) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 247 79 79 36 326 5 40 cML_o5 rIL_o5 1628 40 85 43772304 2643053980 = (43988808, 2688656798) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 247 79 79 36 326 5 40 cML_o5 rIL_o5 1628 40 45 43988808 2688656798 = (43988808, 2688656798) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 247 79 79 36 326 5 40 cML_o5 rIL_o5 1628 40 5 43988808 2688656798 = (43988808, 2688656798) := by decide +kernel
private theorem hPK_o5_10 : pluckerChunk 247 79 79 36 326 5 40 cML_o5 rIL_o5 1628 5 0 43988808 2688656798 = (43988808, 2688656798) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 247 79 79 36 326 5 = (43988808, 2688656798) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 79 + 326 = 40 + 365 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 365 = 40 + 325 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 325 = 40 + 285 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 285 = 40 + 245 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 245 = 40 + 205 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 205 = 40 + 165 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 165 = 40 + 125 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 125 = 40 + 85 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 85 = 40 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  rw [show 45 = 40 + 5 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_9]
  exact hPK_o5_10
private theorem row_o5_ok : rowCheck win17.lo win17.hi 1 (win17.ones 5) = true := by
  change rowCheck 3081 3200 1 ⟨182, 247, 79, 79, 36, 5, 47896⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win17.o6: S=195, D=265, w=85, t=85, u=38, g=6, A=35884
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 819, 858, 897, 936, 975, 1014, 1053, 1092, 1131, 1169, 1206, 1242, 1277, 1311, 1344, 1376, 1407, 1437, 1466, 1494, 1521, 1547, 1572, 1596, 1619, 1641, 1662, 1682, 1701, 1719, 1736, 1752, 1767, 1781, 1794, 1806, 1817, 1827, 1836, 1844, 1851, 1857, 1862, 1866, 1869, 1871]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659, 1701, 1743, 1786, 1829]
private theorem hMF_o6 : cFastB 85 85 38 350 85 85 = 1872 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1872 = 43 := by decide +kernel
private theorem hML_o6 : buildCMid 85 85 38 350 (nmin (265 + 1) 85) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1872 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 265 85 85 38 = (418392, 64029576, 22926540) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 195 85 85 38 80 186 0 = 1080491 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 195 85 85 38 80 106 1080491 = 8970711 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 195 85 85 38 80 26 8970711 = 23104740 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 195 85 85 38 26 0 23104740 = 23682135 := by decide +kernel
private theorem hTR_o6 : triRankFastB 195 265 85 85 38 = 23682135 := by
  apply triRankFastB_of_chunk
  rw [show 265 + 1 = 80 + 186 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 186 = 80 + 106 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 106 = 80 + 26 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  exact hTR_o6_3
private theorem hPK_o6_0 : pluckerChunk 265 85 85 38 350 6 43 cML_o6 rIL_o6 1872 40 395 0 0 = (1436701, 14367491) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 265 85 85 38 350 6 43 cML_o6 rIL_o6 1872 40 355 1436701 14367491 = (10062811, 135006171) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 265 85 85 38 350 6 43 cML_o6 rIL_o6 1872 40 315 10062811 135006171 = (24797086, 508579878) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 265 85 85 38 350 6 43 cML_o6 rIL_o6 1872 40 275 24797086 508579878 = (37212460, 1214727843) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 265 85 85 38 350 6 43 cML_o6 rIL_o6 1872 40 235 37212460 1214727843 = (46667180, 2122365603) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 265 85 85 38 350 6 43 cML_o6 rIL_o6 1872 40 195 46667180 2122365603 = (53126700, 2997145763) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 265 85 85 38 350 6 43 cML_o6 rIL_o6 1872 40 155 53126700 2997145763 = (56601355, 3601476690) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 265 85 85 38 350 6 43 cML_o6 rIL_o6 1872 40 115 56601355 3601476690 = (57558215, 3802704420) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 265 85 85 38 350 6 43 cML_o6 rIL_o6 1872 40 75 57558215 3802704420 = (57577360, 3807406903) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 265 85 85 38 350 6 43 cML_o6 rIL_o6 1872 40 35 57577360 3807406903 = (57577360, 3807406903) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 265 85 85 38 350 6 43 cML_o6 rIL_o6 1872 35 0 57577360 3807406903 = (57577360, 3807406903) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 265 85 85 38 350 6 = (57577360, 3807406903) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 85 + 350 = 40 + 395 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 395 = 40 + 355 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 355 = 40 + 315 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 315 = 40 + 275 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 275 = 40 + 235 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 235 = 40 + 195 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 195 = 40 + 155 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 155 = 40 + 115 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 115 = 40 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 75 = 40 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  exact hPK_o6_10
private theorem row_o6_ok : rowCheck win17.lo win17.hi 1 (win17.ones 6) = true := by
  change rowCheck 3081 3200 1 ⟨195, 265, 85, 85, 38, 6, 35884⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win17.o7: S=207, D=281, w=90, t=90, u=41, g=7, A=50417
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 945, 987, 1029, 1071, 1113, 1155, 1197, 1239, 1280, 1320, 1359, 1397, 1434, 1470, 1505, 1539, 1572, 1604, 1635, 1665, 1694, 1722, 1749, 1775, 1800, 1824, 1847, 1869, 1890, 1910, 1929, 1947, 1964, 1980, 1995, 2009, 2022, 2034, 2045, 2055, 2064, 2072, 2079, 2085, 2090, 2094, 2097, 2099]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852, 1896, 1941, 1986, 2032, 2078]
private theorem hMF_o7 : cFastB 90 90 41 371 90 90 = 2100 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 2100 = 45 := by decide +kernel
private theorem hML_o7 : buildCMid 90 90 41 371 (nmin (281 + 1) 90) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 2100 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 281 90 90 41 = (497700, 80752175, 28928683) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 207 90 90 41 80 202 0 = 1145931 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 207 90 90 41 80 122 1145931 = 9523793 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 207 90 90 41 80 42 9523793 = 27613284 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 207 90 90 41 42 0 27613284 = 29947539 := by decide +kernel
private theorem hTR_o7 : triRankFastB 207 281 90 90 41 = 29947539 := by
  apply triRankFastB_of_chunk
  rw [show 281 + 1 = 80 + 202 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 202 = 80 + 122 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 122 = 80 + 42 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 281 90 90 41 371 7 45 cML_o7 rIL_o7 2100 40 421 0 0 = (1525951, 16783527) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 281 90 90 41 371 7 45 cML_o7 rIL_o7 2100 40 381 1525951 16783527 = (10739991, 154743357) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 281 90 90 41 371 7 45 cML_o7 rIL_o7 2100 40 341 10739991 154743357 = (28161097, 580904020) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 281 90 90 41 371 7 45 cML_o7 rIL_o7 2100 40 301 28161097 580904020 = (43484909, 1407039535) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 281 90 90 41 371 7 45 cML_o7 rIL_o7 2100 40 261 43484909 1407039535 = (55522949, 2521775375) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 281 90 90 41 371 7 45 cML_o7 rIL_o7 2100 40 221 55522949 2521775375 = (64200989, 3668834415) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 281 90 90 41 371 7 45 cML_o7 rIL_o7 2100 40 181 64200989 3668834415 = (69519110, 4579432368) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 281 90 90 41 371 7 45 cML_o7 rIL_o7 2100 40 141 69519110 4579432368 = (71665520, 5027556283) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 281 90 90 41 371 7 45 cML_o7 rIL_o7 2100 40 101 71665520 5027556283 = (71908952, 5086812916) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 281 90 90 41 371 7 45 cML_o7 rIL_o7 2100 40 61 71908952 5086812916 = (71908952, 5086812916) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 281 90 90 41 371 7 45 cML_o7 rIL_o7 2100 40 21 71908952 5086812916 = (71908952, 5086812916) := by decide +kernel
private theorem hPK_o7_11 : pluckerChunk 281 90 90 41 371 7 45 cML_o7 rIL_o7 2100 21 0 71908952 5086812916 = (71908952, 5086812916) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 281 90 90 41 371 7 = (71908952, 5086812916) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 90 + 371 = 40 + 421 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 421 = 40 + 381 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 381 = 40 + 341 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 341 = 40 + 301 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 301 = 40 + 261 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 261 = 40 + 221 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 221 = 40 + 181 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 181 = 40 + 141 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 141 = 40 + 101 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 101 = 40 + 61 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  rw [show 61 = 40 + 21 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_10]
  exact hPK_o7_11
private theorem row_o7_ok : rowCheck win17.lo win17.hi 1 (win17.ones 7) = true := by
  change rowCheck 3081 3200 1 ⟨207, 281, 90, 90, 41, 7, 50417⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win17.o8: S=219, D=298, w=96, t=96, u=43, g=8, A=42296
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1034, 1078, 1122, 1166, 1210, 1254, 1298, 1342, 1386, 1430, 1473, 1515, 1556, 1596, 1635, 1673, 1710, 1746, 1781, 1815, 1848, 1880, 1911, 1941, 1970, 1998, 2025, 2051, 2076, 2100, 2123, 2145, 2166, 2186, 2205, 2223, 2240, 2256, 2271, 2285, 2298, 2310, 2321, 2331, 2340, 2348, 2355, 2361, 2366, 2370, 2373, 2375]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101, 2148, 2196, 2244, 2293, 2342]
private theorem hMF_o8 : cFastB 96 96 43 394 96 96 = 2376 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 2376 = 48 := by decide +kernel
private theorem hML_o8 : buildCMid 96 96 43 394 (nmin (298 + 1) 96) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 2376 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 298 96 96 43 = (596376, 102692898, 36926142) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 219 96 96 43 80 219 0 = 1208331 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 219 96 96 43 80 139 1208331 = 10070049 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 219 96 96 43 80 59 10070049 = 31595975 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 219 96 96 43 59 0 31595975 = 37794690 := by decide +kernel
private theorem hTR_o8 : triRankFastB 219 298 96 96 43 = 37794690 := by
  apply triRankFastB_of_chunk
  rw [show 298 + 1 = 80 + 219 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 219 = 80 + 139 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 139 = 80 + 59 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 298 96 96 43 394 8 48 cML_o8 rIL_o8 2376 40 450 0 0 = (1621151, 19449302) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 298 96 96 43 394 8 48 cML_o8 rIL_o8 2376 40 410 1621151 19449302 = (11461591, 176523172) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 298 96 96 43 394 8 48 cML_o8 rIL_o8 2376 40 370 11461591 176523172 = (31855002, 660477376) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 298 96 96 43 394 8 48 cML_o8 rIL_o8 2376 40 330 31855002 660477376 = (50876568, 1618919096) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 298 96 96 43 394 8 48 cML_o8 rIL_o8 2376 40 290 50876568 1618919096 = (66256926, 2975756528) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 298 96 96 43 394 8 48 cML_o8 rIL_o8 2376 40 250 66256926 2975756528 = (77836166, 4456729488) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 298 96 96 43 394 8 48 cML_o8 rIL_o8 2376 40 210 77836166 4456729488 = (85613806, 5757776048) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 298 96 96 43 394 8 48 cML_o8 rIL_o8 2376 40 170 85613806 5757776048 = (89631616, 6584213863) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 298 96 96 43 394 8 48 cML_o8 rIL_o8 2376 40 130 89631616 6584213863 = (90669246, 6835800473) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 298 96 96 43 394 8 48 cML_o8 rIL_o8 2376 40 90 90669246 6835800473 = (90685617, 6840372926) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 298 96 96 43 394 8 48 cML_o8 rIL_o8 2376 40 50 90685617 6840372926 = (90685617, 6840372926) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 298 96 96 43 394 8 48 cML_o8 rIL_o8 2376 40 10 90685617 6840372926 = (90685617, 6840372926) := by decide +kernel
private theorem hPK_o8_12 : pluckerChunk 298 96 96 43 394 8 48 cML_o8 rIL_o8 2376 10 0 90685617 6840372926 = (90685617, 6840372926) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 298 96 96 43 394 8 = (90685617, 6840372926) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 96 + 394 = 40 + 450 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 450 = 40 + 410 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 410 = 40 + 370 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 370 = 40 + 330 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 330 = 40 + 290 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 290 = 40 + 250 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 250 = 40 + 210 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 210 = 40 + 170 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 170 = 40 + 130 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 130 = 40 + 90 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 90 = 40 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  rw [show 50 = 40 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_11]
  exact hPK_o8_12
private theorem row_o8_ok : rowCheck win17.lo win17.hi 1 (win17.ones 8) = true := by
  change rowCheck 3081 3200 1 ⟨219, 298, 96, 96, 43, 8, 42296⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win17.o9: S=175, D=238, w=77, t=77, u=36, g=1, A=794
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 740, 777, 814, 851, 888, 924, 959, 993, 1026, 1058, 1089, 1119, 1148, 1176, 1203, 1229, 1254, 1278, 1301, 1323, 1344, 1364, 1383, 1401, 1418, 1434, 1449, 1463, 1476, 1488, 1499, 1509, 1518, 1526, 1533, 1539, 1544, 1548, 1551, 1553]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222, 1257, 1293, 1329, 1366, 1403, 1441, 1479, 1518]
private theorem hMF_o9 : cFastB 77 77 36 315 77 77 = 1554 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1554 = 39 := by decide +kernel
private theorem hML_o9 : buildCMid 77 77 36 315 (nmin (238 + 1) 77) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1554 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 238 77 77 36 = (311577, 42872788, 15507218) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 175 77 77 36 80 159 0 = 1012724 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 175 77 77 36 80 79 1012724 = 8243819 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 175 77 77 36 79 0 8243819 = 15794446 := by decide +kernel
private theorem hTR_o9 : triRankFastB 175 238 77 77 36 = 15794446 := by
  apply triRankFastB_of_chunk
  rw [show 238 + 1 = 80 + 159 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 159 = 80 + 79 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 238 77 77 36 315 1 39 cML_o9 rIL_o9 1554 40 352 0 0 = (1305801, 6533028) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 238 77 77 36 315 1 39 cML_o9 rIL_o9 1554 40 312 1305801 6533028 = (9044653, 76446618) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 238 77 77 36 315 1 39 cML_o9 rIL_o9 1554 40 272 9044653 76446618 = (20144229, 318837556) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 238 77 77 36 315 1 39 cML_o9 rIL_o9 1554 40 232 20144229 318837556 = (29241558, 801606389) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 238 77 77 36 315 1 39 cML_o9 rIL_o9 1554 40 192 29241558 801606389 = (35874878, 1412922649) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 238 77 77 36 315 1 39 cML_o9 rIL_o9 1554 40 152 35874878 1412922649 = (40021803, 1956926079) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 238 77 77 36 315 1 39 cML_o9 rIL_o9 1554 40 112 40021803 1956926079 = (41772583, 2251854407) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 238 77 77 36 315 1 39 cML_o9 rIL_o9 1554 40 72 41772583 2251854407 = (41982615, 2294268732) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 238 77 77 36 315 1 39 cML_o9 rIL_o9 1554 40 32 41982615 2294268732 = (41982615, 2294268732) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 238 77 77 36 315 1 39 cML_o9 rIL_o9 1554 32 0 41982615 2294268732 = (41982615, 2294268732) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 238 77 77 36 315 1 = (41982615, 2294268732) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 77 + 315 = 40 + 352 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 352 = 40 + 312 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 312 = 40 + 272 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 272 = 40 + 232 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 232 = 40 + 192 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 192 = 40 + 152 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 152 = 40 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 112 = 40 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  rw [show 72 = 40 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_8]
  exact hPK_o9_9
private theorem row_o9_ok : rowCheck win17.lo win17.hi 1 (win17.ones 9) = true := by
  change rowCheck 3081 3200 1 ⟨175, 238, 77, 77, 36, 1, 794⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win17.h0: S=38, D=52, w=15, t=15, u=7, g=1, A=72
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 51, 57, 62, 66, 69, 71]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69]
private theorem hMF_h0 : cFastB 15 15 7 67 15 15 = 72 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 72 = 8 := by decide +kernel
private theorem hML_h0 : buildCMid 15 15 7 67 (nmin (52 + 1) 15) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 72 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 52 15 15 7 = (3276, 97032, 31356) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 38 15 15 7 53 0 0 = 37152 := by decide +kernel
private theorem hTR_h0 : triRankFastB 38 52 15 15 7 = 37152 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 52 15 15 7 67 1 8 cML_h0 rIL_h0 72 40 42 0 0 = (74448, 742354) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 52 15 15 7 67 1 8 cML_h0 rIL_h0 72 40 2 74448 742354 = (89273, 1224849) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 52 15 15 7 67 1 8 cML_h0 rIL_h0 72 2 0 89273 1224849 = (89273, 1224849) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 52 15 15 7 67 1 = (89273, 1224849) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 15 + 67 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  exact hPK_h0_2
private theorem row_h0_ok : rowCheck win17.lo win17.hi 2 (win17.h0) = true := by
  change rowCheck 3081 3200 2 ⟨38, 52, 15, 15, 7, 1, 72⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win17.h1: S=137, D=186, w=60, t=60, u=28, g=16, A=169
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 579, 606, 632, 657, 681, 704, 726, 747, 767, 786, 804, 821, 837, 852, 866, 879, 891, 902, 912, 921, 929, 936, 942, 947, 951, 954, 956]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553, 584, 616, 648, 681, 714, 748, 782, 817, 852, 888, 924]
private theorem hMF_h1 : cFastB 60 60 28 246 60 60 = 957 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 957 = 30 := by decide +kernel
private theorem hML_h1 : buildCMid 60 60 28 246 (nmin (186 + 1) 60) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 16 957 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 186 60 60 28 = (150249, 16150013, 5819778) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 137 60 60 28 80 107 0 = 813721 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 137 60 60 28 80 27 813721 = 5559381 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 137 60 60 28 27 0 5559381 = 5988726 := by decide +kernel
private theorem hTR_h1 : triRankFastB 137 186 60 60 28 = 5988726 := by
  apply triRankFastB_of_chunk
  rw [show 186 + 1 = 80 + 107 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  rw [show 107 = 80 + 27 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_1]
  exact hTR_h1_2
private theorem hPK_h1_0 : pluckerChunk 186 60 60 28 246 16 30 cML_h1 rIL_h1 957 40 266 0 0 = (907151, 18157830) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 186 60 60 28 246 16 30 cML_h1 rIL_h1 957 40 226 907151 18157830 = (5168655, 137034000) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 186 60 60 28 246 16 30 cML_h1 rIL_h1 957 40 186 5168655 137034000 = (8826180, 357874862) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 186 60 60 28 246 16 30 cML_h1 rIL_h1 957 40 146 8826180 357874862 = (10952520, 569671222) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 186 60 60 28 246 16 30 cML_h1 rIL_h1 957 40 106 10952520 569671222 = (11596920, 657403208) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 186 60 60 28 246 16 30 cML_h1 rIL_h1 957 40 66 11596920 657403208 = (11604545, 658706816) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 186 60 60 28 246 16 30 cML_h1 rIL_h1 957 40 26 11604545 658706816 = (11604545, 658706816) := by decide +kernel
private theorem hPK_h1_7 : pluckerChunk 186 60 60 28 246 16 30 cML_h1 rIL_h1 957 26 0 11604545 658706816 = (11604545, 658706816) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 186 60 60 28 246 16 = (11604545, 658706816) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 60 + 246 = 40 + 266 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 266 = 40 + 226 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 226 = 40 + 186 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 186 = 40 + 146 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 146 = 40 + 106 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 106 = 40 + 66 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  rw [show 66 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_6]
  exact hPK_h1_7
private theorem row_h1_ok : rowCheck win17.lo win17.hi 2 (win17.h1) = true := by
  change rowCheck 3081 3200 2 ⟨137, 186, 60, 60, 28, 16, 169⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win17_ok : windowCheck win17 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
