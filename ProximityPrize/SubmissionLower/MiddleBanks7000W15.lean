import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win15.o0: S=114, D=155, w=49, t=49, u=22, g=0, A=22085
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
private theorem row_o0_ok : rowCheck win15.lo win15.hi 1 (win15.ones 0) = true := by
  change rowCheck 2831 2960 1 ⟨114, 155, 49, 49, 22, 0, 22085⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win15.o1: S=127, D=173, w=55, t=55, u=25, g=1, A=28651
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 506, 530, 553, 575, 596, 616, 635, 653, 670, 686, 701, 715, 728, 740, 751, 761, 770, 778, 785, 791, 796, 800, 803, 805]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781]
private theorem hMF_o1 : cFastB 55 55 25 228 55 55 = 806 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 806 = 28 := by decide +kernel
private theorem hML_o1 : buildCMid 55 55 25 228 (nmin (173 + 1) 55) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 806 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 173 55 55 25 = (118079, 11782511, 4184830) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 127 55 55 25 80 94 0 = 720106 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 127 55 55 25 80 14 720106 = 4291274 := by decide +kernel
private theorem hTR_o1_2 : triRankChunk 127 55 55 25 14 0 4291274 = 4356934 := by decide +kernel
private theorem hTR_o1 : triRankFastB 127 173 55 55 25 = 4356934 := by
  apply triRankFastB_of_chunk
  rw [show 173 + 1 = 80 + 94 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  rw [show 94 = 80 + 14 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_1]
  exact hTR_o1_2
private theorem hPK_o1_0 : pluckerChunk 173 55 55 25 228 1 28 cML_o1 rIL_o1 806 40 243 0 0 = (919051, 4609743) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 173 55 55 25 228 1 28 cML_o1 rIL_o1 806 40 203 919051 4609743 = (4887222, 51321740) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 173 55 55 25 228 1 28 cML_o1 rIL_o1 806 40 163 4887222 51321740 = (8325743, 183916233) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 173 55 55 25 228 1 28 cML_o1 rIL_o1 806 40 123 8325743 183916233 = (10487863, 350736373) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 173 55 55 25 228 1 28 cML_o1 rIL_o1 806 40 83 10487863 350736373 = (11378324, 452475267) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 173 55 55 25 228 1 28 cML_o1 rIL_o1 806 40 43 11378324 452475267 = (11451163, 463094897) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 173 55 55 25 228 1 28 cML_o1 rIL_o1 806 40 3 11451163 463094897 = (11451163, 463094897) := by decide +kernel
private theorem hPK_o1_7 : pluckerChunk 173 55 55 25 228 1 28 cML_o1 rIL_o1 806 3 0 11451163 463094897 = (11451163, 463094897) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 173 55 55 25 228 1 = (11451163, 463094897) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 55 + 228 = 40 + 243 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 243 = 40 + 203 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 203 = 40 + 163 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 163 = 40 + 123 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 123 = 40 + 83 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 83 = 40 + 43 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  rw [show 43 = 40 + 3 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_6]
  exact hPK_o1_7
private theorem row_o1_ok : rowCheck win15.lo win15.hi 1 (win15.ones 1) = true := by
  change rowCheck 2831 2960 1 ⟨127, 173, 55, 55, 25, 1, 28651⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win15.o2: S=140, D=190, w=61, t=61, u=28, g=2, A=23976
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 608, 635, 661, 686, 710, 733, 755, 776, 796, 815, 833, 850, 866, 881, 895, 908, 920, 931, 941, 950, 958, 965, 971, 976, 980, 983, 985]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891, 921, 952, 983]
private theorem hMF_o2 : cFastB 61 61 28 251 61 61 = 986 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 986 = 31 := by decide +kernel
private theorem hML_o2 : buildCMid 61 61 28 251 (nmin (190 + 1) 61) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 986 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 190 61 61 28 = (158253, 17365432, 6226706) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 140 61 61 28 80 111 0 = 818212 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 140 61 61 28 80 31 818212 = 5813189 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 140 61 61 28 31 0 5813189 = 6453828 := by decide +kernel
private theorem hTR_o2 : triRankFastB 140 190 61 61 28 = 6453828 := by
  apply triRankFastB_of_chunk
  rw [show 190 + 1 = 80 + 111 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 111 = 80 + 31 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 190 61 61 28 251 2 31 cML_o2 rIL_o2 986 40 272 0 0 = (1014251, 6097418) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 190 61 61 28 251 2 31 cML_o2 rIL_o2 986 40 232 1014251 6097418 = (6014145, 64453530) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 190 61 61 28 251 2 31 cML_o2 rIL_o2 986 40 192 6014145 64453530 = (10919031, 237000301) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 190 61 61 28 251 2 31 cML_o2 rIL_o2 986 40 152 10919031 237000301 = (14287631, 483828121) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 190 61 61 28 251 2 31 cML_o2 rIL_o2 986 40 112 14287631 483828121 = (16079597, 683965495) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 190 61 61 28 251 2 31 cML_o2 rIL_o2 986 40 72 16079597 683965495 = (16499107, 745342307) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 190 61 61 28 251 2 31 cML_o2 rIL_o2 986 40 32 16499107 745342307 = (16500244, 745548344) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 190 61 61 28 251 2 31 cML_o2 rIL_o2 986 32 0 16500244 745548344 = (16500244, 745548344) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 190 61 61 28 251 2 = (16500244, 745548344) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 61 + 251 = 40 + 272 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 272 = 40 + 232 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 232 = 40 + 192 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 192 = 40 + 152 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 152 = 40 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 112 = 40 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 72 = 40 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  exact hPK_o2_7
private theorem row_o2_ok : rowCheck win15.lo win15.hi 1 (win15.ones 2) = true := by
  change rowCheck 2831 2960 1 ⟨140, 190, 61, 61, 28, 2, 23976⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win15.o3: S=153, D=208, w=66, t=66, u=30, g=3, A=34784
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 682, 712, 741, 769, 796, 822, 847, 871, 894, 916, 937, 957, 976, 994, 1011, 1027, 1042, 1056, 1069, 1081, 1092, 1102, 1111, 1119, 1126, 1132, 1137, 1141, 1144, 1146]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138]
private theorem hMF_o3 : cFastB 66 66 30 274 66 66 = 1147 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 1147 = 33 := by decide +kernel
private theorem hML_o3 : buildCMid 66 66 30 274 (nmin (208 + 1) 66) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 1147 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 208 66 66 30 = (201872, 24214317, 8594378) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 153 66 66 30 80 129 0 = 846136 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 153 66 66 30 80 49 846136 = 6717071 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 153 66 66 30 49 0 6717071 = 8989830 := by decide +kernel
private theorem hTR_o3 : triRankFastB 153 208 66 66 30 = 8989830 := by
  apply triRankFastB_of_chunk
  rw [show 208 + 1 = 80 + 129 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 129 = 80 + 49 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 208 66 66 30 274 3 33 cML_o3 rIL_o3 1147 40 300 0 0 = (1115401, 7816982) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 208 66 66 30 274 3 33 cML_o3 rIL_o3 1147 40 260 1115401 7816982 = (7090893, 79409671) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 208 66 66 30 274 3 33 cML_o3 rIL_o3 1147 40 220 7090893 79409671 = (13619858, 294866685) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 208 66 66 30 274 3 33 cML_o3 rIL_o3 1147 40 180 13619858 294866685 = (18397783, 631089602) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 208 66 66 30 274 3 33 cML_o3 rIL_o3 1147 40 140 18397783 631089602 = (21340523, 953143142) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 208 66 66 30 274 3 33 cML_o3 rIL_o3 1147 40 100 21340523 953143142 = (22500932, 1123093534) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 208 66 66 30 274 3 33 cML_o3 rIL_o3 1147 40 60 22500932 1123093534 = (22594077, 1139757971) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 208 66 66 30 274 3 33 cML_o3 rIL_o3 1147 40 20 22594077 1139757971 = (22594077, 1139757971) := by decide +kernel
private theorem hPK_o3_8 : pluckerChunk 208 66 66 30 274 3 33 cML_o3 rIL_o3 1147 20 0 22594077 1139757971 = (22594077, 1139757971) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 208 66 66 30 274 3 = (22594077, 1139757971) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 66 + 274 = 40 + 300 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 300 = 40 + 260 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 260 = 40 + 220 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 220 = 40 + 180 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 180 = 40 + 140 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 140 = 40 + 100 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 100 = 40 + 60 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  rw [show 60 = 40 + 20 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_7]
  exact hPK_o3_8
private theorem row_o3_ok : rowCheck win15.lo win15.hi 1 (win15.ones 3) = true := by
  change rowCheck 2831 2960 1 ⟨153, 208, 66, 66, 30, 3, 34784⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win15.o4: S=165, D=224, w=72, t=72, u=32, g=4, A=36170
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 726, 759, 792, 825, 857, 888, 918, 947, 975, 1002, 1028, 1053, 1077, 1100, 1122, 1143, 1163, 1182, 1200, 1217, 1233, 1248, 1262, 1275, 1287, 1298, 1308, 1317, 1325, 1332, 1338, 1343, 1347, 1350, 1352]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266, 1302, 1339]
private theorem hMF_o4 : cFastB 72 72 32 296 72 72 = 1353 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1353 = 36 := by decide +kernel
private theorem hML_o4 : buildCMid 72 72 32 296 (nmin (224 + 1) 72) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1353 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 224 72 72 32 = (255717, 33087164, 11854216) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 165 72 72 32 80 145 0 = 942617 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 165 72 72 32 80 65 942617 = 7594573 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 165 72 72 32 65 0 7594573 = 12271148 := by decide +kernel
private theorem hTR_o4 : triRankFastB 165 224 72 72 32 = 12271148 := by
  apply triRankFastB_of_chunk
  rw [show 224 + 1 = 80 + 145 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 145 = 80 + 65 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 224 72 72 32 296 4 36 cML_o4 rIL_o4 1353 40 328 0 0 = (1204651, 9643968) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 224 72 72 32 296 4 36 cML_o4 rIL_o4 1353 40 288 1204651 9643968 = (8093555, 94881520) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 224 72 72 32 296 4 36 cML_o4 rIL_o4 1353 40 248 8093555 94881520 = (16659559, 354328552) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 224 72 72 32 296 4 36 cML_o4 rIL_o4 1353 40 208 16659559 354328552 = (23235502, 789838500) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 224 72 72 32 296 4 36 cML_o4 rIL_o4 1353 40 168 23235502 789838500 = (27647682, 1255654860) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 224 72 72 32 296 4 36 cML_o4 rIL_o4 1353 40 128 27647682 1255654860 = (29902682, 1579972772) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 224 72 72 32 296 4 36 cML_o4 rIL_o4 1353 40 88 29902682 1579972772 = (30392632, 1667562095) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 224 72 72 32 296 4 36 cML_o4 rIL_o4 1353 40 48 30392632 1667562095 = (30393571, 1667764558) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 224 72 72 32 296 4 36 cML_o4 rIL_o4 1353 40 8 30393571 1667764558 = (30393571, 1667764558) := by decide +kernel
private theorem hPK_o4_9 : pluckerChunk 224 72 72 32 296 4 36 cML_o4 rIL_o4 1353 8 0 30393571 1667764558 = (30393571, 1667764558) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 224 72 72 32 296 4 = (30393571, 1667764558) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 72 + 296 = 40 + 328 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 328 = 40 + 288 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 288 = 40 + 248 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 248 = 40 + 208 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 208 = 40 + 168 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 168 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_8]
  exact hPK_o4_9
private theorem row_o4_ok : rowCheck win15.lo win15.hi 1 (win15.ones 4) = true := by
  change rowCheck 2831 2960 1 ⟨165, 224, 72, 72, 32, 4, 36170⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win15.o5: S=176, D=239, w=77, t=77, u=35, g=5, A=37934
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 738, 774, 810, 846, 882, 918, 953, 987, 1020, 1052, 1083, 1113, 1142, 1170, 1197, 1223, 1248, 1272, 1295, 1317, 1338, 1358, 1377, 1395, 1412, 1428, 1443, 1457, 1470, 1482, 1493, 1503, 1512, 1520, 1527, 1533, 1538, 1542, 1545, 1547]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437, 1476, 1515]
private theorem hMF_o5 : cFastB 77 77 35 316 77 77 = 1548 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1548 = 39 := by decide +kernel
private theorem hML_o5 : buildCMid 77 77 35 316 (nmin (239 + 1) 77) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1548 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 239 77 77 35 = (311922, 43076454, 15496530) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 176 77 77 35 80 160 0 = 1008493 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 176 77 77 35 80 80 1008493 = 8211852 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 176 77 77 35 80 0 8211852 = 15946950 := by decide +kernel
private theorem hTR_o5 : triRankFastB 176 239 77 77 35 = 15946950 := by
  apply triRankFastB_of_chunk
  rw [show 239 + 1 = 80 + 160 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 160 = 80 + 80 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 239 77 77 35 316 5 39 cML_o5 rIL_o5 1548 40 353 0 0 = (1287951, 11596065) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 239 77 77 35 316 5 39 cML_o5 rIL_o5 1548 40 313 1287951 11596065 = (8902541, 111056654) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 239 77 77 35 316 5 39 cML_o5 rIL_o5 1548 40 273 8902541 111056654 = (19604757, 415040809) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 239 77 77 35 316 5 39 cML_o5 rIL_o5 1548 40 233 19604757 415040809 = (28113529, 950981703) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 239 77 77 35 316 5 39 cML_o5 rIL_o5 1548 40 193 28113529 950981703 = (34150929, 1569234863) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 239 77 77 35 316 5 39 cML_o5 rIL_o5 1548 40 153 34150929 1569234863 = (37711610, 2072346107) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 239 77 77 35 316 5 39 cML_o5 rIL_o5 1548 40 113 37711610 2072346107 = (38963240, 2295280627) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 239 77 77 35 316 5 39 cML_o5 rIL_o5 1548 40 73 38963240 2295280627 = (39036643, 2310809723) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 239 77 77 35 316 5 39 cML_o5 rIL_o5 1548 40 33 39036643 2310809723 = (39036643, 2310809723) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 239 77 77 35 316 5 39 cML_o5 rIL_o5 1548 33 0 39036643 2310809723 = (39036643, 2310809723) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 239 77 77 35 316 5 = (39036643, 2310809723) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 77 + 316 = 40 + 353 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 353 = 40 + 313 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 313 = 40 + 273 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 273 = 40 + 233 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 233 = 40 + 193 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 193 = 40 + 153 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 153 = 40 + 113 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 113 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  exact hPK_o5_9
private theorem row_o5_ok : rowCheck win15.lo win15.hi 1 (win15.ones 5) = true := by
  change rowCheck 2831 2960 1 ⟨176, 239, 77, 77, 35, 5, 37934⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win15.o6: S=188, D=256, w=82, t=82, u=37, g=6, A=33235
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 779, 817, 855, 893, 931, 969, 1007, 1045, 1082, 1118, 1153, 1187, 1220, 1252, 1283, 1313, 1342, 1370, 1397, 1423, 1448, 1472, 1495, 1517, 1538, 1558, 1577, 1595, 1612, 1628, 1643, 1657, 1670, 1682, 1693, 1703, 1712, 1720, 1727, 1733, 1738, 1742, 1745, 1747]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659, 1701, 1743]
private theorem hMF_o6 : cFastB 82 82 37 338 82 82 = 1748 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1748 = 41 := by decide +kernel
private theorem hML_o6 : buildCMid 82 82 37 338 (nmin (256 + 1) 82) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1748 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 256 82 82 37 = (377568, 55809707, 19972990) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 188 82 82 37 80 177 0 = 1029739 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 188 82 82 37 80 97 1029739 = 8599665 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 188 82 82 37 80 17 8599665 = 20385878 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 188 82 82 37 17 0 20385878 = 20556422 := by decide +kernel
private theorem hTR_o6 : triRankFastB 188 256 82 82 37 = 20556422 := by
  apply triRankFastB_of_chunk
  rw [show 256 + 1 = 80 + 177 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 177 = 80 + 97 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 97 = 80 + 17 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  exact hTR_o6_3
private theorem hPK_o6_0 : pluckerChunk 256 82 82 37 338 6 41 cML_o6 rIL_o6 1748 40 380 0 0 = (1383151, 13833440) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 256 82 82 37 338 6 41 cML_o6 rIL_o6 1748 40 340 1383151 13833440 = (9654758, 129606870) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 256 82 82 37 338 6 41 cML_o6 rIL_o6 1748 40 300 9654758 129606870 = (22853364, 484180966) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 256 82 82 37 338 6 41 cML_o6 rIL_o6 1748 40 260 22853364 484180966 = (33701935, 1134291189) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 256 82 82 37 338 6 41 cML_o6 rIL_o6 1748 40 220 33701935 1134291189 = (41770775, 1935254069) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 256 82 82 37 338 6 41 cML_o6 rIL_o6 1748 40 180 41770775 1935254069 = (47042815, 2665743349) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 256 82 82 37 338 6 41 cML_o6 rIL_o6 1748 40 140 47042815 2665743349 = (49556030, 3109515756) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 256 82 82 37 338 6 41 cML_o6 rIL_o6 1748 40 100 49556030 3109515756 = (50020080, 3207715075) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 256 82 82 37 338 6 41 cML_o6 rIL_o6 1748 40 60 50020080 3207715075 = (50020137, 3207729467) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 256 82 82 37 338 6 41 cML_o6 rIL_o6 1748 40 20 50020137 3207729467 = (50020137, 3207729467) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 256 82 82 37 338 6 41 cML_o6 rIL_o6 1748 20 0 50020137 3207729467 = (50020137, 3207729467) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 256 82 82 37 338 6 = (50020137, 3207729467) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 82 + 338 = 40 + 380 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 380 = 40 + 340 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 340 = 40 + 300 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 300 = 40 + 260 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 260 = 40 + 220 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 220 = 40 + 180 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 180 = 40 + 140 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 140 = 40 + 100 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 100 = 40 + 60 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 60 = 40 + 20 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  exact hPK_o6_10
private theorem row_o6_ok : rowCheck win15.lo win15.hi 1 (win15.ones 6) = true := by
  change rowCheck 2831 2960 1 ⟨188, 256, 82, 82, 37, 6, 33235⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win15.o7: S=200, D=272, w=87, t=87, u=39, g=7, A=33289
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 860, 900, 940, 980, 1020, 1060, 1100, 1140, 1180, 1219, 1257, 1294, 1330, 1365, 1399, 1432, 1464, 1495, 1525, 1554, 1582, 1609, 1635, 1660, 1684, 1707, 1729, 1750, 1770, 1789, 1807, 1824, 1840, 1855, 1869, 1882, 1894, 1905, 1915, 1924, 1932, 1939, 1945, 1950, 1954, 1957, 1959]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852, 1896, 1941]
private theorem hMF_o7 : cFastB 87 87 39 359 87 87 = 1960 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1960 = 44 := by decide +kernel
private theorem hML_o7 : buildCMid 87 87 39 359 (nmin (272 + 1) 87) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1960 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 272 87 87 39 = (449820, 70632520, 25239020) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 200 87 87 39 80 193 0 = 1089024 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 200 87 87 39 80 113 1089024 = 9117355 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 200 87 87 39 80 33 9117355 = 24944915 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 200 87 87 39 33 0 24944915 = 26096835 := by decide +kernel
private theorem hTR_o7 : triRankFastB 200 272 87 87 39 = 26096835 := by
  apply triRankFastB_of_chunk
  rw [show 272 + 1 = 80 + 193 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 193 = 80 + 113 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 113 = 80 + 33 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 272 87 87 39 359 7 44 cML_o7 rIL_o7 1960 40 406 0 0 = (1472401, 16195926) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 272 87 87 39 359 7 44 cML_o7 rIL_o7 1960 40 366 1472401 16195926 = (10334091, 148939356) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 272 87 87 39 359 7 44 cML_o7 rIL_o7 1960 40 326 10334091 148939356 = (26106516, 555257315) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 272 87 87 39 359 7 44 cML_o7 rIL_o7 1960 40 286 26106516 555257315 = (39576082, 1322251964) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 272 87 87 39 359 7 44 cML_o7 rIL_o7 1960 40 246 39576082 1322251964 = (49951162, 2318422404) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 272 87 87 39 359 7 44 cML_o7 rIL_o7 1960 40 206 49951162 2318422404 = (57190242, 3299447244) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 272 87 87 39 359 7 44 cML_o7 rIL_o7 1960 40 166 57190242 3299447244 = (61296360, 4015042968) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 272 87 87 39 359 7 44 cML_o7 rIL_o7 1960 40 126 61296360 4015042968 = (62620440, 4294691443) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 272 87 87 39 359 7 44 cML_o7 rIL_o7 1960 40 86 62620440 4294691443 = (62680980, 4309571904) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 272 87 87 39 359 7 44 cML_o7 rIL_o7 1960 40 46 62680980 4309571904 = (62680980, 4309571904) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 272 87 87 39 359 7 44 cML_o7 rIL_o7 1960 40 6 62680980 4309571904 = (62680980, 4309571904) := by decide +kernel
private theorem hPK_o7_11 : pluckerChunk 272 87 87 39 359 7 44 cML_o7 rIL_o7 1960 6 0 62680980 4309571904 = (62680980, 4309571904) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 272 87 87 39 359 7 = (62680980, 4309571904) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 87 + 359 = 40 + 406 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 406 = 40 + 366 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 366 = 40 + 326 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 326 = 40 + 286 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 286 = 40 + 246 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 246 = 40 + 206 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 206 = 40 + 166 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 166 = 40 + 126 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 126 = 40 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 86 = 40 + 46 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  rw [show 46 = 40 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_10]
  exact hPK_o7_11
private theorem row_o7_ok : rowCheck win15.lo win15.hi 1 (win15.ones 7) = true := by
  change rowCheck 2831 2960 1 ⟨200, 272, 87, 87, 39, 7, 33289⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win15.o8: S=210, D=285, w=92, t=92, u=42, g=8, A=45340
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 989, 1032, 1075, 1118, 1161, 1204, 1247, 1290, 1332, 1373, 1413, 1452, 1490, 1527, 1563, 1598, 1632, 1665, 1697, 1728, 1758, 1787, 1815, 1842, 1868, 1893, 1917, 1940, 1962, 1983, 2003, 2022, 2040, 2057, 2073, 2088, 2102, 2115, 2127, 2138, 2148, 2157, 2165, 2172, 2178, 2183, 2187, 2190, 2192]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101, 2148]
private theorem hMF_o8 : cFastB 92 92 42 377 92 92 = 2193 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 2193 = 46 := by decide +kernel
private theorem hML_o8 : buildCMid 92 92 42 377 (nmin (285 + 1) 92) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 2193 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 285 92 92 42 = (526320, 86699524, 31272008) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 210 92 92 42 80 206 0 = 1197882 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 210 92 92 42 80 126 1197882 = 9843751 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 210 92 92 42 80 46 9843751 = 29045807 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 210 92 92 42 46 0 29045807 = 32092572 := by decide +kernel
private theorem hTR_o8 : triRankFastB 210 285 92 92 42 = 32092572 := by
  apply triRankFastB_of_chunk
  rw [show 285 + 1 = 80 + 206 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 206 = 80 + 126 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 126 = 80 + 46 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 285 92 92 42 377 8 46 cML_o8 rIL_o8 2193 40 429 0 0 = (1543801, 18523195) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 285 92 92 42 377 8 46 cML_o8 rIL_o8 2193 40 389 1543801 18523195 = (10875291, 167553315) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 285 92 92 42 377 8 46 cML_o8 rIL_o8 2193 40 349 10875291 167553315 = (29102722, 622473714) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 285 92 92 42 377 8 46 cML_o8 rIL_o8 2193 40 309 29102722 622473714 = (45368930, 1500177900) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 285 92 92 42 377 8 46 cML_o8 rIL_o8 2193 40 269 45368930 1500177900 = (58212429, 2688861360) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 285 92 92 42 377 8 46 cML_o8 rIL_o8 2193 40 229 58212429 2688861360 = (67547129, 3922560700) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 285 92 92 42 377 8 46 cML_o8 rIL_o8 2193 40 189 67547129 3922560700 = (73373034, 4920573010) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 285 92 92 42 377 8 46 cML_o8 rIL_o8 2193 40 149 73373034 4920573010 = (75844899, 5437406723) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 285 92 92 42 377 8 46 cML_o8 rIL_o8 2193 40 109 75844899 5437406723 = (76181085, 5519483475) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 285 92 92 42 377 8 46 cML_o8 rIL_o8 2193 40 69 76181085 5519483475 = (76181085, 5519483475) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 285 92 92 42 377 8 46 cML_o8 rIL_o8 2193 40 29 76181085 5519483475 = (76181085, 5519483475) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 285 92 92 42 377 8 46 cML_o8 rIL_o8 2193 29 0 76181085 5519483475 = (76181085, 5519483475) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 285 92 92 42 377 8 = (76181085, 5519483475) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 92 + 377 = 40 + 429 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 429 = 40 + 389 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 389 = 40 + 349 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 349 = 40 + 309 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 309 = 40 + 269 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 269 = 40 + 229 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 229 = 40 + 189 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 189 = 40 + 149 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 149 = 40 + 109 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 109 = 40 + 69 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 69 = 40 + 29 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  exact hPK_o8_11
private theorem row_o8_ok : rowCheck win15.lo win15.hi 1 (win15.ones 8) = true := by
  change rowCheck 2831 2960 1 ⟨210, 285, 92, 92, 42, 8, 45340⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win15.o9: S=167, D=227, w=73, t=73, u=33, g=1, A=797
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 663, 697, 731, 765, 799, 833, 866, 898, 929, 959, 988, 1016, 1043, 1069, 1094, 1118, 1141, 1163, 1184, 1204, 1223, 1241, 1258, 1274, 1289, 1303, 1316, 1328, 1339, 1349, 1358, 1366, 1373, 1379, 1384, 1388, 1391, 1393]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222, 1257, 1293, 1329, 1366]
private theorem hMF_o9 : cFastB 73 73 33 300 73 73 = 1394 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1394 = 37 := by decide +kernel
private theorem hML_o9 : buildCMid 73 73 33 300 (nmin (227 + 1) 73) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1394 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 227 73 73 33 = (266951, 35006128, 12565703) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 167 73 73 33 80 148 0 = 950720 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 167 73 73 33 80 68 950720 = 7712020 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 167 73 73 33 68 0 7712020 = 12940859 := by decide +kernel
private theorem hTR_o9 : triRankFastB 167 227 73 73 33 = 12940859 := by
  apply triRankFastB_of_chunk
  rw [show 227 + 1 = 80 + 148 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 148 = 80 + 68 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 227 73 73 33 300 1 37 cML_o9 rIL_o9 1394 40 333 0 0 = (1240351, 6207549) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 227 73 73 33 300 1 37 cML_o9 rIL_o9 1394 40 293 1240351 6207549 = (8416088, 72282983) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 227 73 73 33 300 1 37 cML_o9 rIL_o9 1394 40 253 8416088 72282983 = (17732549, 297493435) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 227 73 73 33 300 1 37 cML_o9 rIL_o9 1394 40 213 17732549 297493435 = (25138314, 723063490) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 227 73 73 33 300 1 37 cML_o9 rIL_o9 1394 40 173 25138314 723063490 = (30320874, 1224453870) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 227 73 73 33 300 1 37 cML_o9 rIL_o9 1394 40 133 30320874 1224453870 = (33274434, 1624333298) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 227 73 73 33 300 1 37 cML_o9 rIL_o9 1394 40 93 33274434 1624333298 = (34209984, 1784831474) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 227 73 73 33 300 1 37 cML_o9 rIL_o9 1394 40 53 34209984 1784831474 = (34242744, 1791541732) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 227 73 73 33 300 1 37 cML_o9 rIL_o9 1394 40 13 34242744 1791541732 = (34242744, 1791541732) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 227 73 73 33 300 1 37 cML_o9 rIL_o9 1394 13 0 34242744 1791541732 = (34242744, 1791541732) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 227 73 73 33 300 1 = (34242744, 1791541732) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 73 + 300 = 40 + 333 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 333 = 40 + 293 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 293 = 40 + 253 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 253 = 40 + 213 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 213 = 40 + 173 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 173 = 40 + 133 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 133 = 40 + 93 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 93 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_8]
  exact hPK_o9_9
private theorem row_o9_ok : rowCheck win15.lo win15.hi 1 (win15.ones 9) = true := by
  change rowCheck 2831 2960 1 ⟨167, 227, 73, 73, 33, 1, 797⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win15.h0: S=39, D=53, w=16, t=16, u=7, g=1, A=76
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 59, 65, 70, 74, 77, 79]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78]
private theorem hMF_h0 : cFastB 16 16 7 69 16 16 = 80 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 80 = 8 := by decide +kernel
private theorem hML_h0 : buildCMid 16 16 7 69 (nmin (53 + 1) 16) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 80 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 53 16 16 7 = (3680, 111700, 37376) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 39 16 16 7 54 0 0 = 42883 := by decide +kernel
private theorem hTR_h0 : triRankFastB 39 53 16 16 7 = 42883 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 53 16 16 7 69 1 8 cML_h0 rIL_h0 80 40 45 0 0 = (83691, 804213) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 53 16 16 7 69 1 8 cML_h0 rIL_h0 80 40 5 83691 804213 = (102851, 1417587) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 53 16 16 7 69 1 8 cML_h0 rIL_h0 80 5 0 102851 1417587 = (102851, 1417587) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 53 16 16 7 69 1 = (102851, 1417587) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 16 + 69 = 40 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 45 = 40 + 5 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  exact hPK_h0_2
private theorem row_h0_ok : rowCheck win15.lo win15.hi 2 (win15.h0) = true := by
  change rowCheck 2831 2960 2 ⟨39, 53, 16, 16, 7, 1, 76⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win15.h1: S=137, D=186, w=60, t=60, u=28, g=16, A=168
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
private theorem row_h1_ok : rowCheck win15.lo win15.hi 2 (win15.h1) = true := by
  change rowCheck 2831 2960 2 ⟨137, 186, 60, 60, 28, 16, 168⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win15_ok : windowCheck win15 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
