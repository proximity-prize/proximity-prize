import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win9.o0: S=114, D=155, w=49, t=49, u=22, g=0, A=16726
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
private theorem row_o0_ok : rowCheck win9.lo win9.hi 1 (win9.ones 0) = true := by
  change rowCheck 2111 2280 1 ⟨114, 155, 49, 49, 22, 0, 16726⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win9.o1: S=124, D=169, w=54, t=54, u=24, g=1, A=21425
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 475, 499, 522, 544, 565, 585, 604, 622, 639, 655, 670, 684, 697, 709, 720, 730, 739, 747, 754, 760, 765, 769, 772, 774]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753]
private theorem hMF_o1 : cFastB 54 54 24 223 54 54 = 775 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 775 = 27 := by decide +kernel
private theorem hML_o1 : buildCMid 54 54 24 223 (nmin (169 + 1) 54) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 775 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 169 54 54 24 = (110825, 10809700, 3848075) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 124 54 54 24 80 90 0 = 710740 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 124 54 54 24 80 10 710740 = 3961471 := by decide +kernel
private theorem hTR_o1_2 : triRankChunk 124 54 54 24 10 0 3961471 = 3987266 := by decide +kernel
private theorem hTR_o1 : triRankFastB 124 169 54 54 24 = 3987266 := by
  apply triRankFastB_of_chunk
  rw [show 169 + 1 = 80 + 90 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  rw [show 90 = 80 + 10 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_1]
  exact hTR_o1_2
private theorem hPK_o1_0 : pluckerChunk 169 54 54 24 223 1 27 cML_o1 rIL_o1 775 40 237 0 0 = (895251, 4491387) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 169 54 54 24 223 1 27 cML_o1 rIL_o1 775 40 197 895251 4491387 = (4643714, 49732440) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 169 54 54 24 223 1 27 cML_o1 rIL_o1 775 40 157 4643714 49732440 = (7806208, 175036182) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 169 54 54 24 223 1 27 cML_o1 rIL_o1 775 40 117 7806208 175036182 = (9738548, 326207982) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 169 54 54 24 223 1 27 cML_o1 rIL_o1 775 40 77 9738548 326207982 = (10460464, 409109704) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 169 54 54 24 223 1 27 cML_o1 rIL_o1 775 40 37 10460464 409109704 = (10498309, 414640977) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 169 54 54 24 223 1 27 cML_o1 rIL_o1 775 37 0 10498309 414640977 = (10498309, 414640977) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 169 54 54 24 223 1 = (10498309, 414640977) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 54 + 223 = 40 + 237 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 237 = 40 + 197 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 197 = 40 + 157 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 157 = 40 + 117 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 117 = 40 + 77 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 77 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win9.lo win9.hi 1 (win9.ones 1) = true := by
  change rowCheck 2111 2280 1 ⟨124, 169, 54, 54, 24, 1, 21425⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win9.o2: S=134, D=182, w=58, t=58, u=26, g=2, A=34617
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 566, 591, 615, 638, 660, 681, 701, 720, 738, 755, 771, 786, 800, 813, 825, 836, 846, 855, 863, 870, 876, 881, 885, 888, 890]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861]
private theorem hMF_o2 : cFastB 58 58 26 240 58 58 = 891 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 891 = 29 := by decide +kernel
private theorem hML_o2 : buildCMid 58 58 26 240 (nmin (182 + 1) 58) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 891 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 182 58 58 26 = (137214, 14408658, 5123646) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 134 58 58 26 80 103 0 = 766173 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 134 58 58 26 80 23 766173 = 5088911 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 134 58 58 26 23 0 5088911 = 5359161 := by decide +kernel
private theorem hTR_o2 : triRankFastB 134 182 58 58 26 = 5359161 := by
  apply triRankFastB_of_chunk
  rw [show 182 + 1 = 80 + 103 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 103 = 80 + 23 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 182 58 58 26 240 2 29 cML_o2 rIL_o2 891 40 258 0 0 = (966651, 5813106) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 182 58 58 26 240 2 29 cML_o2 rIL_o2 891 40 218 966651 5813106 = (5434106, 60885693) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 182 58 58 26 240 2 29 cML_o2 rIL_o2 891 40 178 5434106 60885693 = (9525087, 216669288) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 182 58 58 26 240 2 29 cML_o2 rIL_o2 891 40 138 9525087 216669288 = (12211187, 422466988) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 182 58 58 26 240 2 29 cML_o2 rIL_o2 891 40 98 12211187 422466988 = (13477811, 567428665) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 182 58 58 26 240 2 29 cML_o2 rIL_o2 891 40 58 13477811 567428665 = (13660850, 594370010) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 182 58 58 26 240 2 29 cML_o2 rIL_o2 891 40 18 13660850 594370010 = (13660850, 594370010) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 182 58 58 26 240 2 29 cML_o2 rIL_o2 891 18 0 13660850 594370010 = (13660850, 594370010) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 182 58 58 26 240 2 = (13660850, 594370010) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 58 + 240 = 40 + 258 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 258 = 40 + 218 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 218 = 40 + 178 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 178 = 40 + 138 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 138 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  exact hPK_o2_7
private theorem row_o2_ok : rowCheck win9.lo win9.hi 1 (win9.ones 2) = true := by
  change rowCheck 2111 2280 1 ⟨134, 182, 58, 58, 26, 2, 34617⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win9.o3: S=144, D=196, w=62, t=62, u=28, g=3, A=23408
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 609, 637, 664, 690, 715, 739, 762, 784, 805, 825, 844, 862, 879, 895, 910, 924, 937, 949, 960, 970, 979, 987, 994, 1000, 1005, 1009, 1012, 1014]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006]
private theorem hMF_o3 : cFastB 62 62 28 258 62 62 = 1015 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 1015 = 31 := by decide +kernel
private theorem hML_o3 : buildCMid 62 62 28 258 (nmin (196 + 1) 62) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 1015 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 196 62 62 28 = (168490, 19036325, 6733510) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 144 62 62 28 80 117 0 = 791328 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 144 62 62 28 80 37 791328 = 6001404 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 144 62 62 28 37 0 6001404 = 7057064 := by decide +kernel
private theorem hTR_o3 : triRankFastB 144 196 62 62 28 = 7057064 := by
  apply triRankFastB_of_chunk
  rw [show 196 + 1 = 80 + 117 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 117 = 80 + 37 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 196 62 62 28 258 3 31 cML_o3 rIL_o3 1015 40 280 0 0 = (1044001, 7319114) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 196 62 62 28 258 3 31 cML_o3 rIL_o3 1015 40 240 1044001 7319114 = (6281204, 73600934) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 196 62 62 28 258 3 31 cML_o3 rIL_o3 1015 40 200 6281204 73600934 = (11500445, 264257300) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 196 62 62 28 258 3 31 cML_o3 rIL_o3 1015 40 160 11500445 264257300 = (15134905, 536069360) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 196 62 62 28 258 3 31 cML_o3 rIL_o3 1015 40 120 15134905 536069360 = (17145510, 764113940) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 196 62 62 28 258 3 31 cML_o3 rIL_o3 1015 40 80 17145510 764113940 = (17687810, 844779456) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 196 62 62 28 258 3 31 cML_o3 rIL_o3 1015 40 40 17687810 844779456 = (17693385, 845795706) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 196 62 62 28 258 3 31 cML_o3 rIL_o3 1015 40 0 17693385 845795706 = (17693385, 845795706) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 196 62 62 28 258 3 = (17693385, 845795706) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 62 + 258 = 40 + 280 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 280 = 40 + 240 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 240 = 40 + 200 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 200 = 40 + 160 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 160 = 40 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 120 = 40 + 80 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 80 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  exact hPK_o3_7
private theorem row_o3_ok : rowCheck win9.lo win9.hi 1 (win9.ones 3) = true := by
  change rowCheck 2111 2280 1 ⟨144, 196, 62, 62, 28, 3, 23408⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win9.o4: S=152, D=207, w=66, t=66, u=30, g=4, A=42942
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 682, 712, 741, 769, 796, 822, 847, 871, 894, 916, 937, 957, 976, 994, 1011, 1027, 1042, 1056, 1069, 1081, 1092, 1102, 1111, 1119, 1126, 1132, 1137, 1141, 1144, 1146]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126]
private theorem hMF_o4 : cFastB 66 66 30 273 66 66 = 1147 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1147 = 33 := by decide +kernel
private theorem hML_o4 : buildCMid 66 66 30 273 (nmin (207 + 1) 66) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1147 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 207 66 66 30 = (200725, 23975741, 8544282) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 152 66 66 30 80 128 0 = 846136 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 152 66 66 30 80 48 846136 = 6700256 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 152 66 66 30 48 0 6700256 = 8852190 := by decide +kernel
private theorem hTR_o4 : triRankFastB 152 207 66 66 30 = 8852190 := by
  apply triRankFastB_of_chunk
  rw [show 207 + 1 = 80 + 128 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 128 = 80 + 48 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 207 66 66 30 273 4 33 cML_o4 rIL_o4 1147 40 299 0 0 = (1103501, 8837505) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 207 66 66 30 273 4 33 cML_o4 rIL_o4 1147 40 259 1103501 8837505 = (7004129, 85962491) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 207 66 66 30 273 4 33 cML_o4 rIL_o4 1147 40 219 7004129 85962491 = (13393924, 309529815) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 207 66 66 30 273 4 33 cML_o4 rIL_o4 1147 40 179 13393924 309529815 = (18016424, 645823295) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 207 66 66 30 273 4 33 cML_o4 rIL_o4 1147 40 139 18016424 645823295 = (20803724, 957348775) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 207 66 66 30 273 4 33 cML_o4 rIL_o4 1147 40 99 20803724 957348775 = (21826583, 1109273065) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 207 66 66 30 273 4 33 cML_o4 rIL_o4 1147 40 59 21826583 1109273065 = (21887270, 1120257263) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 207 66 66 30 273 4 33 cML_o4 rIL_o4 1147 40 19 21887270 1120257263 = (21887270, 1120257263) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 207 66 66 30 273 4 33 cML_o4 rIL_o4 1147 19 0 21887270 1120257263 = (21887270, 1120257263) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 207 66 66 30 273 4 = (21887270, 1120257263) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 66 + 273 = 40 + 299 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 299 = 40 + 259 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 259 = 40 + 219 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 219 = 40 + 179 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 179 = 40 + 139 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 139 = 40 + 99 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 99 = 40 + 59 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 59 = 40 + 19 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  exact hPK_o4_8
private theorem row_o4_ok : rowCheck win9.lo win9.hi 1 (win9.ones 4) = true := by
  change rowCheck 2111 2280 1 ⟨152, 207, 66, 66, 30, 4, 42942⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win9.o5: S=161, D=219, w=70, t=70, u=32, g=5, A=29148
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 726, 759, 791, 822, 852, 881, 909, 936, 962, 987, 1011, 1034, 1056, 1077, 1097, 1116, 1134, 1151, 1167, 1182, 1196, 1209, 1221, 1232, 1242, 1251, 1259, 1266, 1272, 1277, 1281, 1284, 1286]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251]
private theorem hMF_o5 : cFastB 70 70 32 289 70 70 = 1287 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1287 = 35 := by decide +kernel
private theorem hML_o5 : buildCMid 70 70 32 289 (nmin (219 + 1) 70) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1287 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 219 70 70 32 = (238095, 30098211, 10756097) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 161 70 70 32 80 140 0 = 901770 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 161 70 70 32 80 60 901770 = 7301223 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 161 70 70 32 60 0 7301223 = 11130752 := by decide +kernel
private theorem hTR_o5 : triRankFastB 161 219 70 70 32 = 11130752 := by
  apply triRankFastB_of_chunk
  rw [show 219 + 1 = 80 + 140 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 140 = 80 + 60 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 219 70 70 32 289 5 35 cML_o5 rIL_o5 1287 40 319 0 0 = (1168951, 10528285) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 219 70 70 32 289 5 35 cML_o5 rIL_o5 1287 40 279 1168951 10528285 = (7736814, 99766685) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 219 70 70 32 289 5 35 cML_o5 rIL_o5 1287 40 239 7736814 99766685 = (15505891, 360152319) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 219 70 70 32 289 5 35 cML_o5 rIL_o5 1287 40 199 15505891 360152319 = (21325521, 771211131) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 219 70 70 32 289 5 35 cML_o5 rIL_o5 1287 40 159 21325521 771211131 = (25086021, 1184518971) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 219 70 70 32 289 5 35 cML_o5 rIL_o5 1287 40 119 25086021 1184518971 = (26808567, 1438945751) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 219 70 70 32 289 5 35 cML_o5 rIL_o5 1287 40 79 26808567 1438945751 = (27057126, 1484014980) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 219 70 70 32 289 5 35 cML_o5 rIL_o5 1287 40 39 27057126 1484014980 = (27057126, 1484014980) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 219 70 70 32 289 5 35 cML_o5 rIL_o5 1287 39 0 27057126 1484014980 = (27057126, 1484014980) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 219 70 70 32 289 5 = (27057126, 1484014980) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 70 + 289 = 40 + 319 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 319 = 40 + 279 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 279 = 40 + 239 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 239 = 40 + 199 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 199 = 40 + 159 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 159 = 40 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 119 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  exact hPK_o5_8
private theorem row_o5_ok : rowCheck win9.lo win9.hi 1 (win9.ones 5) = true := by
  change rowCheck 2111 2280 1 ⟨161, 219, 70, 70, 32, 5, 29148⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win9.o6: S=170, D=231, w=74, t=74, u=33, g=6, A=41387
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 663, 697, 731, 765, 799, 833, 867, 900, 932, 963, 993, 1022, 1050, 1077, 1103, 1128, 1152, 1175, 1197, 1218, 1238, 1257, 1275, 1292, 1308, 1323, 1337, 1350, 1362, 1373, 1383, 1392, 1400, 1407, 1413, 1418, 1422, 1425, 1427]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419]
private theorem hMF_o6 : cFastB 74 74 33 305 74 74 = 1428 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1428 = 37 := by decide +kernel
private theorem hML_o6 : buildCMid 74 74 33 305 (nmin (231 + 1) 74) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1428 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 231 74 74 33 = (278460, 37140019, 13274093) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 170 74 74 33 80 152 0 = 953332 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 170 74 74 33 80 72 953332 = 7784351 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 170 74 74 33 72 0 7784351 = 13756043 := by decide +kernel
private theorem hTR_o6 : triRankFastB 170 231 74 74 33 = 13756043 := by
  apply triRankFastB_of_chunk
  rw [show 231 + 1 = 80 + 152 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 152 = 80 + 72 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 231 74 74 33 305 6 37 cML_o6 rIL_o6 1428 40 339 0 0 = (1234401, 12349965) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 231 74 74 33 305 6 37 cML_o6 rIL_o6 1428 40 299 1234401 12349965 = (8402918, 114521640) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 231 74 74 33 305 6 37 cML_o6 rIL_o6 1428 40 259 8402918 114521640 = (17676635, 413482400) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 231 74 74 33 305 6 37 cML_o6 rIL_o6 1428 40 219 17676635 413482400 = (24832145, 904113835) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 231 74 74 33 305 6 37 cML_o6 rIL_o6 1428 40 179 24832145 904113835 = (29703625, 1430233995) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 231 74 74 33 305 6 37 cML_o6 rIL_o6 1428 40 139 29703625 1430233995 = (32293259, 1809643613) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 231 74 74 33 305 6 37 cML_o6 rIL_o6 1428 40 99 32293259 1809643613 = (32933799, 1926324019) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 231 74 74 33 305 6 37 cML_o6 rIL_o6 1428 40 59 32933799 1926324019 = (32938684, 1927387232) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 231 74 74 33 305 6 37 cML_o6 rIL_o6 1428 40 19 32938684 1927387232 = (32938684, 1927387232) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 231 74 74 33 305 6 37 cML_o6 rIL_o6 1428 19 0 32938684 1927387232 = (32938684, 1927387232) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 231 74 74 33 305 6 = (32938684, 1927387232) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 74 + 305 = 40 + 339 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 339 = 40 + 299 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 299 = 40 + 259 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 259 = 40 + 219 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 219 = 40 + 179 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 179 = 40 + 139 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 139 = 40 + 99 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 99 = 40 + 59 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 59 = 40 + 19 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  exact hPK_o6_9
private theorem row_o6_ok : rowCheck win9.lo win9.hi 1 (win9.ones 6) = true := by
  change rowCheck 2111 2280 1 ⟨170, 231, 74, 74, 33, 6, 41387⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win9.o7: S=178, D=242, w=78, t=78, u=35, g=7, A=31400
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 702, 738, 774, 810, 846, 882, 918, 954, 989, 1023, 1056, 1088, 1119, 1149, 1178, 1206, 1233, 1259, 1284, 1308, 1331, 1353, 1374, 1394, 1413, 1431, 1448, 1464, 1479, 1493, 1506, 1518, 1529, 1539, 1548, 1556, 1563, 1569, 1574, 1578, 1581, 1583]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556]
private theorem hMF_o7 : cFastB 78 78 35 320 78 78 = 1584 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1584 = 39 := by decide +kernel
private theorem hML_o7 : buildCMid 78 78 35 320 (nmin (242 + 1) 78) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1584 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 242 78 78 35 = (323136, 45187428, 16245744) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 178 78 78 35 80 163 0 = 1010936 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 178 78 78 35 80 83 1010936 = 8277000 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 178 78 78 35 80 3 8277000 = 16677695 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 178 78 78 35 3 0 16677695 = 16679460 := by decide +kernel
private theorem hTR_o7 : triRankFastB 178 242 78 78 35 = 16679460 := by
  apply triRankFastB_of_chunk
  rw [show 242 + 1 = 80 + 163 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 163 = 80 + 83 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 83 = 80 + 3 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 242 78 78 35 320 7 39 cML_o7 rIL_o7 1584 40 358 0 0 = (1293901, 14237256) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 242 78 78 35 320 7 39 cML_o7 rIL_o7 1584 40 318 1293901 14237256 = (8960247, 129578241) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 242 78 78 35 320 7 39 cML_o7 rIL_o7 1584 40 278 8960247 129578241 = (19909931, 468066539) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 242 78 78 35 320 7 39 cML_o7 rIL_o7 1584 40 238 19909931 468066539 = (28567270, 1042283372) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 242 78 78 35 320 7 39 cML_o7 rIL_o7 1584 40 198 28567270 1042283372 = (34693350, 1690559452) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 242 78 78 35 320 7 39 cML_o7 rIL_o7 1584 40 158 34693350 1690559452 = (38285069, 2210534844) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 242 78 78 35 320 7 39 cML_o7 rIL_o7 1584 40 118 38285069 2210534844 = (39516348, 2434239335) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 242 78 78 35 320 7 39 cML_o7 rIL_o7 1584 40 78 39516348 2434239335 = (39581116, 2448191796) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 242 78 78 35 320 7 39 cML_o7 rIL_o7 1584 40 38 39581116 2448191796 = (39581116, 2448191796) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 242 78 78 35 320 7 39 cML_o7 rIL_o7 1584 38 0 39581116 2448191796 = (39581116, 2448191796) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 242 78 78 35 320 7 = (39581116, 2448191796) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 78 + 320 = 40 + 358 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 358 = 40 + 318 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 318 = 40 + 278 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 278 = 40 + 238 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 238 = 40 + 198 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 198 = 40 + 158 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 158 = 40 + 118 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 118 = 40 + 78 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 78 = 40 + 38 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  exact hPK_o7_9
private theorem row_o7_ok : rowCheck win9.lo win9.hi 1 (win9.ones 7) = true := by
  change rowCheck 2111 2280 1 ⟨178, 242, 78, 78, 35, 7, 31400⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win9.o8: S=186, D=253, w=81, t=81, u=37, g=8, A=42503
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 779, 817, 855, 893, 931, 969, 1007, 1044, 1080, 1115, 1149, 1182, 1214, 1245, 1275, 1304, 1332, 1359, 1385, 1410, 1434, 1457, 1479, 1500, 1520, 1539, 1557, 1574, 1590, 1605, 1619, 1632, 1644, 1655, 1665, 1674, 1682, 1689, 1695, 1700, 1704, 1707, 1709]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698]
private theorem hMF_o8 : cFastB 81 81 37 334 81 81 = 1710 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1710 = 41 := by decide +kernel
private theorem hML_o8 : buildCMid 81 81 37 334 (nmin (253 + 1) 81) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1710 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 253 81 81 37 = (365085, 53329200, 19094791) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 186 81 81 37 80 174 0 = 1027611 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 186 81 81 37 80 94 1027611 = 8540309 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 186 81 81 37 80 14 8540309 = 19598219 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 186 81 81 37 14 0 19598219 = 19696919 := by decide +kernel
private theorem hTR_o8 : triRankFastB 186 253 81 81 37 = 19696919 := by
  apply triRankFastB_of_chunk
  rw [show 253 + 1 = 80 + 174 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 174 = 80 + 94 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 94 = 80 + 14 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 253 81 81 37 334 8 41 cML_o8 rIL_o8 1710 40 375 0 0 = (1353401, 16243547) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 253 81 81 37 334 8 41 cML_o8 rIL_o8 1710 40 335 1353401 16243547 = (9429297, 145471678) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 253 81 81 37 334 8 41 cML_o8 rIL_o8 1710 40 295 9429297 145471678 = (21941551, 524617640) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 253 81 81 37 334 8 41 cML_o8 rIL_o8 1710 40 255 21941551 524617640 = (32027839, 1181355840) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 253 81 81 37 334 8 41 cML_o8 rIL_o8 1710 40 215 32027839 1181355840 = (39384479, 1951084420) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 253 81 81 37 334 8 41 cML_o8 rIL_o8 1710 40 175 39384479 1951084420 = (44005119, 2615768200) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 253 81 81 37 334 8 41 cML_o8 rIL_o8 1710 40 135 44005119 2615768200 = (45963073, 2971247783) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 253 81 81 37 334 8 41 cML_o8 rIL_o8 1710 40 95 45963073 2971247783 = (46199373, 3022234583) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 253 81 81 37 334 8 41 cML_o8 rIL_o8 1710 40 55 46199373 3022234583 = (46199373, 3022234583) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 253 81 81 37 334 8 41 cML_o8 rIL_o8 1710 40 15 46199373 3022234583 = (46199373, 3022234583) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 253 81 81 37 334 8 41 cML_o8 rIL_o8 1710 15 0 46199373 3022234583 = (46199373, 3022234583) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 253 81 81 37 334 8 = (46199373, 3022234583) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 81 + 334 = 40 + 375 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 375 = 40 + 335 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 335 = 40 + 295 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 295 = 40 + 255 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 255 = 40 + 215 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 215 = 40 + 175 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 175 = 40 + 135 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 135 = 40 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 95 = 40 + 55 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 55 = 40 + 15 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  exact hPK_o8_10
private theorem row_o8_ok : rowCheck win9.lo win9.hi 1 (win9.ones 8) = true := by
  change rowCheck 2111 2280 1 ⟨186, 253, 81, 81, 37, 8, 42503⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win9.o9: S=148, D=201, w=65, t=65, u=29, g=1, A=793
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 675, 704, 732, 759, 785, 810, 834, 857, 879, 900, 920, 939, 957, 974, 990, 1005, 1019, 1032, 1044, 1055, 1065, 1074, 1082, 1089, 1095, 1100, 1104, 1107, 1109]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086]
private theorem hMF_o9 : cFastB 65 65 29 266 65 65 = 1110 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1110 = 33 := by decide +kernel
private theorem hML_o9 : buildCMid 65 65 29 266 (nmin (201 + 1) 65) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1110 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 201 65 65 29 = (188145, 21861080, 7871215) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 148 65 65 29 80 122 0 = 870351 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 148 65 65 29 80 42 870351 = 6581500 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 148 65 65 29 42 0 6581500 = 8090630 := by decide +kernel
private theorem hTR_o9 : triRankFastB 148 201 65 65 29 = 8090630 := by
  apply triRankFastB_of_chunk
  rw [show 201 + 1 = 80 + 122 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 122 = 80 + 42 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 201 65 65 29 266 1 33 cML_o9 rIL_o9 1110 40 291 0 0 = (1085651, 5438235) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 201 65 65 29 266 1 33 cML_o9 rIL_o9 1110 40 251 1085651 5438235 = (6806096, 62340664) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 201 65 65 29 266 1 33 cML_o9 rIL_o9 1110 40 211 6806096 62340664 = (12984013, 245877255) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 201 65 65 29 266 1 33 cML_o9 rIL_o9 1110 40 171 12984013 245877255 = (17495114, 545054721) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 201 65 65 29 266 1 33 cML_o9 rIL_o9 1110 40 131 17495114 545054721 = (20230314, 833047221) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 201 65 65 29 266 1 33 cML_o9 rIL_o9 1110 40 91 20230314 833047221 = (21258124, 979015665) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 201 65 65 29 266 1 33 cML_o9 rIL_o9 1110 40 51 21258124 979015665 = (21325754, 990801168) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 201 65 65 29 266 1 33 cML_o9 rIL_o9 1110 40 11 21325754 990801168 = (21325754, 990801168) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 201 65 65 29 266 1 33 cML_o9 rIL_o9 1110 11 0 21325754 990801168 = (21325754, 990801168) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 201 65 65 29 266 1 = (21325754, 990801168) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 65 + 266 = 40 + 291 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 291 = 40 + 251 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 251 = 40 + 211 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 211 = 40 + 171 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 171 = 40 + 131 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 131 = 40 + 91 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 91 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  exact hPK_o9_8
private theorem row_o9_ok : rowCheck win9.lo win9.hi 1 (win9.ones 9) = true := by
  change rowCheck 2111 2280 1 ⟨148, 201, 65, 65, 29, 1, 793⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win9.h0: S=50, D=68, w=21, t=21, u=10, g=1, A=76
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 87, 96, 104, 111, 117, 122, 126, 129, 131]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129]
private theorem hMF_h0 : cFastB 21 21 10 89 21 21 = 132 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 132 = 11 := by decide +kernel
private theorem hML_h0 : buildCMid 21 21 10 89 (nmin (68 + 1) 21) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 132 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 68 21 21 10 = (7722, 301642, 103928) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 50 21 21 10 69 0 0 = 114242 := by decide +kernel
private theorem hTR_h0 : triRankFastB 50 68 21 21 10 = 114242 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 68 21 21 10 89 1 11 cML_h0 rIL_h0 132 40 70 0 0 = (175846, 1390132) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 68 21 21 10 89 1 11 cML_h0 rIL_h0 132 40 30 175846 1390132 = (281516, 4781531) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 68 21 21 10 89 1 11 cML_h0 rIL_h0 132 30 0 281516 4781531 = (282192, 4822653) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 68 21 21 10 89 1 = (282192, 4822653) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 21 + 89 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  exact hPK_h0_2
private theorem row_h0_ok : rowCheck win9.lo win9.hi 2 (win9.h0) = true := by
  change rowCheck 2111 2280 2 ⟨50, 68, 21, 21, 10, 1, 76⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win9.h1: S=127, D=172, w=56, t=56, u=26, g=15, A=159
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 512, 537, 561, 584, 606, 627, 647, 666, 684, 701, 717, 732, 746, 759, 771, 782, 792, 801, 809, 816, 822, 827, 831, 834, 836]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510, 540, 570, 601, 632, 664, 696, 729, 762, 796, 830]
private theorem hMF_h1 : cFastB 56 56 26 228 56 56 = 837 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 837 = 28 := by decide +kernel
private theorem hML_h1 : buildCMid 56 56 26 228 (nmin (172 + 1) 56) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 15 837 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 172 56 56 26 = (121365, 12077631, 4383207) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 127 56 56 26 80 93 0 = 786310 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 127 56 56 26 80 13 786310 = 4440810 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 127 56 56 26 13 0 4440810 = 4494500 := by decide +kernel
private theorem hTR_h1 : triRankFastB 127 172 56 56 26 = 4494500 := by
  apply triRankFastB_of_chunk
  rw [show 172 + 1 = 80 + 93 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  rw [show 93 = 80 + 13 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_1]
  exact hTR_h1_2
private theorem hPK_h1_0 : pluckerChunk 172 56 56 26 228 15 28 cML_h1 rIL_h1 837 40 244 0 0 = (829801, 15783122) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 172 56 56 26 228 15 28 cML_h1 rIL_h1 837 40 204 829801 15783122 = (4351297, 115907183) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 172 56 56 26 228 15 28 cML_h1 rIL_h1 837 40 164 4351297 115907183 = (7058837, 285980463) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 172 56 56 26 228 15 28 cML_h1 rIL_h1 837 40 124 7058837 285980463 = (8427182, 424905311) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 172 56 56 26 228 15 28 cML_h1 rIL_h1 837 40 84 8427182 424905311 = (8645607, 454478348) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 172 56 56 26 228 15 28 cML_h1 rIL_h1 837 40 44 8645607 454478348 = (8645607, 454478348) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 172 56 56 26 228 15 28 cML_h1 rIL_h1 837 40 4 8645607 454478348 = (8645607, 454478348) := by decide +kernel
private theorem hPK_h1_7 : pluckerChunk 172 56 56 26 228 15 28 cML_h1 rIL_h1 837 4 0 8645607 454478348 = (8645607, 454478348) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 172 56 56 26 228 15 = (8645607, 454478348) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 56 + 228 = 40 + 244 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 244 = 40 + 204 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 204 = 40 + 164 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 164 = 40 + 124 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 124 = 40 + 84 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 84 = 40 + 44 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  rw [show 44 = 40 + 4 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_6]
  exact hPK_h1_7
private theorem row_h1_ok : rowCheck win9.lo win9.hi 2 (win9.h1) = true := by
  change rowCheck 2111 2280 2 ⟨127, 172, 56, 56, 26, 15, 159⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win9_ok : windowCheck win9 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
