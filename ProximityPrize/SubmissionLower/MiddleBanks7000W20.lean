import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win20.o0: S=114, D=155, w=49, t=49, u=22, g=0, A=26061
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
private theorem row_o0_ok : rowCheck win20.lo win20.hi 1 (win20.ones 0) = true := by
  change rowCheck 3376 3450 1 ⟨114, 155, 49, 49, 22, 0, 26061⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win20.o1: S=130, D=177, w=56, t=56, u=25, g=1, A=34676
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
private theorem row_o1_ok : rowCheck win20.lo win20.hi 1 (win20.ones 1) = true := by
  change rowCheck 3376 3450 1 ⟨130, 177, 56, 56, 25, 1, 34676⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win20.o2: S=145, D=197, w=63, t=63, u=28, g=2, A=37110
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 609, 638, 666, 693, 719, 744, 768, 791, 813, 834, 854, 873, 891, 908, 924, 939, 953, 966, 978, 989, 999, 1008, 1016, 1023, 1029, 1034, 1038, 1041, 1043]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891, 921, 952, 983, 1015]
private theorem hMF_o2 : cFastB 63 63 28 260 63 63 = 1044 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 1044 = 32 := by decide +kernel
private theorem hML_o2 : buildCMid 63 63 28 260 (nmin (197 + 1) 63) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 1044 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 197 63 63 28 = (173826, 19766748, 7047348) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 145 63 63 28 80 118 0 = 825798 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 145 63 63 28 80 38 825798 = 6195262 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 145 63 63 28 38 0 6195262 = 7335109 := by decide +kernel
private theorem hTR_o2 : triRankFastB 145 197 63 63 28 = 7335109 := by
  apply triRankFastB_of_chunk
  rw [show 197 + 1 = 80 + 118 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 118 = 80 + 38 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 197 63 63 28 260 2 32 cML_o2 rIL_o2 1044 40 283 0 0 = (1055901, 6346191) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 197 63 63 28 260 2 32 cML_o2 rIL_o2 1044 40 243 1055901 6346191 = (6439343, 67491887) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 197 63 63 28 260 2 32 cML_o2 rIL_o2 1044 40 203 6439343 67491887 = (11957808, 252537022) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 197 63 63 28 260 2 32 cML_o2 rIL_o2 1044 40 163 11957808 252537022 = (15866968, 530973462) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 197 63 63 28 260 2 32 cML_o2 rIL_o2 1044 40 123 15866968 530973462 = (18105766, 777210156) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 197 63 63 28 260 2 32 cML_o2 rIL_o2 1044 40 83 18105766 777210156 = (18794626, 877688380) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 197 63 63 28 260 2 32 cML_o2 rIL_o2 1044 40 43 18794626 877688380 = (18811447, 880691125) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 197 63 63 28 260 2 32 cML_o2 rIL_o2 1044 40 3 18811447 880691125 = (18811447, 880691125) := by decide +kernel
private theorem hPK_o2_8 : pluckerChunk 197 63 63 28 260 2 32 cML_o2 rIL_o2 1044 3 0 18811447 880691125 = (18811447, 880691125) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 197 63 63 28 260 2 = (18811447, 880691125) := by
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
private theorem row_o2_ok : rowCheck win20.lo win20.hi 1 (win20.ones 2) = true := by
  change rowCheck 3376 3450 1 ⟨145, 197, 63, 63, 28, 2, 37110⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win20.o3: S=159, D=216, w=69, t=69, u=32, g=3, A=40436
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 726, 758, 789, 819, 848, 876, 903, 929, 954, 978, 1001, 1023, 1044, 1064, 1083, 1101, 1118, 1134, 1149, 1163, 1176, 1188, 1199, 1209, 1218, 1226, 1233, 1239, 1244, 1248, 1251, 1253]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138, 1172, 1207, 1242]
private theorem hMF_o3 : cFastB 69 69 32 285 69 69 = 1254 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 1254 = 35 := by decide +kernel
private theorem hML_o3 : buildCMid 69 69 32 285 (nmin (216 + 1) 69) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 1254 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 216 69 69 32 = (228855, 28531844, 10200608) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 159 69 69 32 80 137 0 = 898406 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 159 69 69 32 80 57 898406 = 7208325 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 159 69 69 32 57 0 7208325 = 10586153 := by decide +kernel
private theorem hTR_o3 : triRankFastB 159 216 69 69 32 = 10586153 := by
  apply triRankFastB_of_chunk
  rw [show 216 + 1 = 80 + 137 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 137 = 80 + 57 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 216 69 69 32 285 3 35 cML_o3 rIL_o3 1254 40 314 0 0 = (1163001, 8148894) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 216 69 69 32 285 3 35 cML_o3 rIL_o3 1254 40 274 1163001 8148894 = (7643303, 83258519) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 216 69 69 32 285 3 35 cML_o3 rIL_o3 1254 40 234 7643303 83258519 = (15238784, 315150905) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 216 69 69 32 285 3 35 cML_o3 rIL_o3 1254 40 194 15238784 315150905 = (20964682, 698572510) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 216 69 69 32 285 3 35 cML_o3 rIL_o3 1254 40 154 20964682 698572510 = (24684562, 1093633370) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 216 69 69 32 285 3 35 cML_o3 rIL_o3 1254 40 114 24684562 1093633370 = (26418607, 1343281308) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 216 69 69 32 285 3 35 cML_o3 rIL_o3 1254 40 74 26418607 1343281308 = (26687419, 1391006335) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 216 69 69 32 285 3 35 cML_o3 rIL_o3 1254 40 34 26687419 1391006335 = (26687419, 1391006335) := by decide +kernel
private theorem hPK_o3_8 : pluckerChunk 216 69 69 32 285 3 35 cML_o3 rIL_o3 1254 34 0 26687419 1391006335 = (26687419, 1391006335) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 216 69 69 32 285 3 = (26687419, 1391006335) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 69 + 285 = 40 + 314 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 314 = 40 + 274 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 274 = 40 + 234 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 234 = 40 + 194 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 194 = 40 + 154 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 154 = 40 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 114 = 40 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  rw [show 74 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_7]
  exact hPK_o3_8
private theorem row_o3_ok : rowCheck win20.lo win20.hi 1 (win20.ones 3) = true := by
  change rowCheck 3376 3450 1 ⟨159, 216, 69, 69, 32, 3, 40436⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win20.o4: S=174, D=236, w=76, t=76, u=34, g=4, A=36791
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 735, 770, 805, 840, 875, 910, 944, 977, 1009, 1040, 1070, 1099, 1127, 1154, 1180, 1205, 1229, 1252, 1274, 1295, 1315, 1334, 1352, 1369, 1385, 1400, 1414, 1427, 1439, 1450, 1460, 1469, 1477, 1484, 1490, 1495, 1499, 1502, 1504]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266, 1302, 1339, 1376, 1414, 1452, 1491]
private theorem hMF_o4 : cFastB 76 76 34 312 76 76 = 1505 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1505 = 38 := by decide +kernel
private theorem hML_o4 : buildCMid 76 76 34 312 (nmin (236 + 1) 76) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1505 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 236 76 76 34 = (299495, 40838175, 14666085) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 174 76 76 34 80 157 0 = 1000763 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 174 76 76 34 80 77 1000763 = 8105115 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 174 76 76 34 77 0 8105115 = 15165070 := by decide +kernel
private theorem hTR_o4 : triRankFastB 174 236 76 76 34 = 15165070 := by
  apply triRankFastB_of_chunk
  rw [show 236 + 1 = 80 + 157 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 157 = 80 + 77 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 236 76 76 34 312 4 38 cML_o4 rIL_o4 1505 40 348 0 0 = (1276051, 10213236) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 236 76 76 34 312 4 38 cML_o4 rIL_o4 1505 40 308 1276051 10213236 = (8783926, 101088966) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 236 76 76 34 312 4 38 cML_o4 rIL_o4 1505 40 268 8783926 101088966 = (19092721, 384564685) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 236 76 76 34 312 4 38 cML_o4 rIL_o4 1505 40 228 19092721 384564685 = (27282438, 890902256) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 236 76 76 34 312 4 38 cML_o4 rIL_o4 1505 40 188 27282438 890902256 = (33069938, 1476652856) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 236 76 76 34 312 4 38 cML_o4 rIL_o4 1505 40 148 33069938 1476652856 = (36449689, 1949932368) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 236 76 76 34 312 4 38 cML_o4 rIL_o4 1505 40 108 36449689 1949932368 = (37603719, 2153831809) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 236 76 76 34 312 4 38 cML_o4 rIL_o4 1505 40 68 37603719 2153831809 = (37662998, 2166284187) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 236 76 76 34 312 4 38 cML_o4 rIL_o4 1505 40 28 37662998 2166284187 = (37662998, 2166284187) := by decide +kernel
private theorem hPK_o4_9 : pluckerChunk 236 76 76 34 312 4 38 cML_o4 rIL_o4 1505 28 0 37662998 2166284187 = (37662998, 2166284187) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 236 76 76 34 312 4 = (37662998, 2166284187) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 76 + 312 = 40 + 348 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 348 = 40 + 308 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 308 = 40 + 268 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 268 = 40 + 228 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 228 = 40 + 188 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 188 = 40 + 148 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 148 = 40 + 108 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 108 = 40 + 68 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  rw [show 68 = 40 + 28 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_8]
  exact hPK_o4_9
private theorem row_o4_ok : rowCheck win20.lo win20.hi 1 (win20.ones 4) = true := by
  change rowCheck 3376 3450 1 ⟨174, 236, 76, 76, 34, 4, 36791⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win20.o5: S=187, D=254, w=82, t=82, u=37, g=5, A=47353
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 779, 817, 855, 893, 931, 969, 1007, 1045, 1082, 1118, 1153, 1187, 1220, 1252, 1283, 1313, 1342, 1370, 1397, 1423, 1448, 1472, 1495, 1517, 1538, 1558, 1577, 1595, 1612, 1628, 1643, 1657, 1670, 1682, 1693, 1703, 1712, 1720, 1727, 1733, 1738, 1742, 1745, 1747]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437, 1476, 1515, 1555, 1595, 1636, 1677, 1719]
private theorem hMF_o5 : cFastB 82 82 37 336 82 82 = 1748 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1748 = 41 := by decide +kernel
private theorem hML_o5 : buildCMid 82 82 37 336 (nmin (254 + 1) 82) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1748 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 254 82 82 37 = (374072, 54916479, 19783256) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 187 82 82 37 80 175 0 = 1069501 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 187 82 82 37 80 95 1069501 = 8760256 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 187 82 82 37 80 15 8760256 = 20179221 := by decide +kernel
private theorem hTR_o5_3 : triRankChunk 187 82 82 37 15 0 20179221 = 20299241 := by decide +kernel
private theorem hTR_o5 : triRankFastB 187 254 82 82 37 = 20299241 := by
  apply triRankFastB_of_chunk
  rw [show 254 + 1 = 80 + 175 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 175 = 80 + 95 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  rw [show 95 = 80 + 15 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_2]
  exact hTR_o5_3
private theorem hPK_o5_0 : pluckerChunk 254 82 82 37 336 5 41 cML_o5 rIL_o5 1748 40 378 0 0 = (1377201, 12396900) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 254 82 82 37 336 5 41 cML_o5 rIL_o5 1748 40 338 1377201 12396900 = (9609684, 119394785) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 254 82 82 37 336 5 41 cML_o5 rIL_o5 1748 40 298 9609684 119394785 = (22771534, 453924088) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 254 82 82 37 336 5 41 cML_o5 rIL_o5 1748 40 258 22771534 453924088 = (33633933, 1080828031) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 254 82 82 37 336 5 41 cML_o5 rIL_o5 1748 40 218 33633933 1080828031 = (41722453, 1864904111) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 254 82 82 37 336 5 41 cML_o5 rIL_o5 1748 40 178 41722453 1864904111 = (47014173, 2585674591) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 254 82 82 37 336 5 41 cML_o5 rIL_o5 1748 40 138 47014173 2585674591 = (49549263, 3027249249) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 254 82 82 37 336 5 41 cML_o5 rIL_o5 1748 40 98 49549263 3027249249 = (50028963, 3127612089) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 254 82 82 37 336 5 41 cML_o5 rIL_o5 1748 40 58 50028963 3127612089 = (50029092, 3127644255) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 254 82 82 37 336 5 41 cML_o5 rIL_o5 1748 40 18 50029092 3127644255 = (50029092, 3127644255) := by decide +kernel
private theorem hPK_o5_10 : pluckerChunk 254 82 82 37 336 5 41 cML_o5 rIL_o5 1748 18 0 50029092 3127644255 = (50029092, 3127644255) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 254 82 82 37 336 5 = (50029092, 3127644255) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 82 + 336 = 40 + 378 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 378 = 40 + 338 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 338 = 40 + 298 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 298 = 40 + 258 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 258 = 40 + 218 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 218 = 40 + 178 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 178 = 40 + 138 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 138 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_9]
  exact hPK_o5_10
private theorem row_o5_ok : rowCheck win20.lo win20.hi 1 (win20.ones 5) = true := by
  change rowCheck 3376 3450 1 ⟨187, 254, 82, 82, 37, 5, 47353⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win20.o6: S=201, D=273, w=88, t=88, u=40, g=6, A=38714
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 902, 943, 984, 1025, 1066, 1107, 1148, 1189, 1229, 1268, 1306, 1343, 1379, 1414, 1448, 1481, 1513, 1544, 1574, 1603, 1631, 1658, 1684, 1709, 1733, 1756, 1778, 1799, 1819, 1838, 1856, 1873, 1889, 1904, 1918, 1931, 1943, 1954, 1964, 1973, 1981, 1988, 1994, 1999, 2003, 2006, 2008]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659, 1701, 1743, 1786, 1829, 1873, 1917, 1962, 2007]
private theorem hMF_o6 : cFastB 88 88 40 361 88 88 = 2009 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 2009 = 44 := by decide +kernel
private theorem hML_o6 : buildCMid 88 88 40 361 (nmin (273 + 1) 88) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 2009 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 273 88 88 40 = (462070, 72896565, 26249020) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 201 88 88 40 80 194 0 = 1137734 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 201 88 88 40 80 114 1137734 = 9382477 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 201 88 88 40 80 34 9382477 = 25692757 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 201 88 88 40 34 0 25692757 = 26951182 := by decide +kernel
private theorem hTR_o6 : triRankFastB 201 273 88 88 40 = 26951182 := by
  apply triRankFastB_of_chunk
  rw [show 273 + 1 = 80 + 194 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 194 = 80 + 114 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 114 = 80 + 34 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  exact hTR_o6_3
private theorem hPK_o6_0 : pluckerChunk 273 88 88 40 361 6 44 cML_o6 rIL_o6 2009 40 409 0 0 = (1484301, 14842203) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 273 88 88 40 361 6 44 cML_o6 rIL_o6 2009 40 369 1484301 14842203 = (10424291, 139804843) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 273 88 88 40 361 6 44 cML_o6 rIL_o6 2009 40 329 10424291 139804843 = (26714610, 530367806) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 273 88 88 40 361 6 44 cML_o6 rIL_o6 2009 40 289 26714610 530367806 = (40815446, 1288970779) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 273 88 88 40 361 6 44 cML_o6 rIL_o6 2009 40 249 40815446 1288970779 = (51765306, 2302533199) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 273 88 88 40 361 6 44 cML_o6 rIL_o6 2009 40 209 51765306 2302533199 = (59500766, 3324196419) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 273 88 88 40 361 6 44 cML_o6 rIL_o6 2009 40 169 59500766 3324196419 = (64023541, 4097140687) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 273 88 88 40 361 6 44 cML_o6 rIL_o6 2009 40 129 64023541 4097140687 = (65627061, 4430680268) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 273 88 88 40 361 6 44 cML_o6 rIL_o6 2009 40 89 65627061 4430680268 = (65737847, 4457528943) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 273 88 88 40 361 6 44 cML_o6 rIL_o6 2009 40 49 65737847 4457528943 = (65737847, 4457528943) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 273 88 88 40 361 6 44 cML_o6 rIL_o6 2009 40 9 65737847 4457528943 = (65737847, 4457528943) := by decide +kernel
private theorem hPK_o6_11 : pluckerChunk 273 88 88 40 361 6 44 cML_o6 rIL_o6 2009 9 0 65737847 4457528943 = (65737847, 4457528943) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 273 88 88 40 361 6 = (65737847, 4457528943) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 88 + 361 = 40 + 409 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 409 = 40 + 369 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 369 = 40 + 329 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 329 = 40 + 289 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 289 = 40 + 249 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 249 = 40 + 209 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 209 = 40 + 169 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 169 = 40 + 129 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 129 = 40 + 89 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 89 = 40 + 49 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  rw [show 49 = 40 + 9 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_10]
  exact hPK_o6_11
private theorem row_o6_ok : rowCheck win20.lo win20.hi 1 (win20.ones 6) = true := by
  change rowCheck 3376 3450 1 ⟨201, 273, 88, 88, 40, 6, 38714⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win20.o7: S=215, D=292, w=94, t=94, u=42, g=7, A=49725
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 989, 1032, 1075, 1118, 1161, 1204, 1247, 1290, 1333, 1376, 1418, 1459, 1499, 1538, 1576, 1613, 1649, 1684, 1718, 1751, 1783, 1814, 1844, 1873, 1901, 1928, 1954, 1979, 2003, 2026, 2048, 2069, 2089, 2108, 2126, 2143, 2159, 2174, 2188, 2201, 2213, 2224, 2234, 2243, 2251, 2258, 2264, 2269, 2273, 2276, 2278]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852, 1896, 1941, 1986, 2032, 2078, 2125, 2172, 2220, 2268]
private theorem hMF_o7 : cFastB 94 94 42 386 94 94 = 2279 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 2279 = 47 := by decide +kernel
private theorem hML_o7 : buildCMid 94 94 42 386 (nmin (292 + 1) 94) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 2279 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 292 94 94 42 = (560634, 94585337, 33980836) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 215 94 94 42 80 213 0 = 1200810 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 215 94 94 42 80 133 1200810 = 9939086 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 215 94 94 42 80 53 9939086 = 30397899 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 215 94 94 42 53 0 30397899 = 34978904 := by decide +kernel
private theorem hTR_o7 : triRankFastB 215 292 94 94 42 = 34978904 := by
  apply triRankFastB_of_chunk
  rw [show 292 + 1 = 80 + 213 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 213 = 80 + 133 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 133 = 80 + 53 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 292 94 94 42 386 7 47 cML_o7 rIL_o7 2279 40 440 0 0 = (1591401, 17501706) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 292 94 94 42 386 7 47 cML_o7 rIL_o7 2279 40 400 1591401 17501706 = (11236091, 161837136) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 292 94 94 42 386 7 47 cML_o7 rIL_o7 2279 40 360 11236091 161837136 = (30660718, 611695567) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 292 94 94 42 386 7 47 cML_o7 rIL_o7 2279 40 320 30660718 611695567 = (48454456, 1506381479) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 292 94 94 42 386 7 47 cML_o7 rIL_o7 2279 40 280 48454456 1506381479 = (62743322, 2767274189) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 292 94 94 42 386 7 47 cML_o7 rIL_o7 2279 40 240 62743322 2767274189 = (73386062, 4128391449) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 292 94 94 42 386 7 47 cML_o7 rIL_o7 2279 40 200 73386062 4128391449 = (80382402, 5298057509) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 292 94 94 42 386 7 47 cML_o7 rIL_o7 2279 40 160 80382402 5298057509 = (83802380, 6000357944) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 292 94 94 42 386 7 47 cML_o7 rIL_o7 2279 40 120 83802380 6000357944 = (84548920, 6180692427) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 292 94 94 42 386 7 47 cML_o7 rIL_o7 2279 40 80 84548920 6180692427 = (84551892, 6181525141) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 292 94 94 42 386 7 47 cML_o7 rIL_o7 2279 40 40 84551892 6181525141 = (84551892, 6181525141) := by decide +kernel
private theorem hPK_o7_11 : pluckerChunk 292 94 94 42 386 7 47 cML_o7 rIL_o7 2279 40 0 84551892 6181525141 = (84551892, 6181525141) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 292 94 94 42 386 7 = (84551892, 6181525141) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 94 + 386 = 40 + 440 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 440 = 40 + 400 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 400 = 40 + 360 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 360 = 40 + 320 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 320 = 40 + 280 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 280 = 40 + 240 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 240 = 40 + 200 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 200 = 40 + 160 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 160 = 40 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 120 = 40 + 80 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  rw [show 80 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_10]
  exact hPK_o7_11
private theorem row_o7_ok : rowCheck win20.lo win20.hi 1 (win20.ones 7) = true := by
  change rowCheck 3376 3450 1 ⟨215, 292, 94, 94, 42, 7, 49725⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win20.o8: S=228, D=310, w=100, t=100, u=45, g=8, A=42674
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1127, 1173, 1219, 1265, 1311, 1357, 1403, 1449, 1495, 1541, 1586, 1630, 1673, 1715, 1756, 1796, 1835, 1873, 1910, 1946, 1981, 2015, 2048, 2080, 2111, 2141, 2170, 2198, 2225, 2251, 2276, 2300, 2323, 2345, 2366, 2386, 2405, 2423, 2440, 2456, 2471, 2485, 2498, 2510, 2521, 2531, 2540, 2548, 2555, 2561, 2566, 2570, 2573, 2575]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101, 2148, 2196, 2244, 2293, 2342, 2392, 2442, 2493, 2544]
private theorem hMF_o8 : cFastB 100 100 45 410 100 100 = 2576 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 2576 = 50 := by decide +kernel
private theorem hML_o8 : buildCMid 100 100 45 410 (nmin (310 + 1) 100) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 2576 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 310 100 100 45 = (672336, 120456980, 43385245) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 228 100 100 45 80 231 0 = 1268940 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 228 100 100 45 80 151 1268940 = 10517899 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 228 100 100 45 80 71 10517899 = 34062999 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 228 100 100 45 71 0 34062999 = 44388877 := by decide +kernel
private theorem hTR_o8 : triRankFastB 228 310 100 100 45 = 44388877 := by
  apply triRankFastB_of_chunk
  rw [show 310 + 1 = 80 + 231 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 231 = 80 + 151 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 151 = 80 + 71 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 310 100 100 45 410 8 50 cML_o8 rIL_o8 2576 40 470 0 0 = (1692551, 20304170) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 310 100 100 45 410 8 50 cML_o8 rIL_o8 2576 40 430 1692551 20304170 = (12002791, 184803040) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 310 100 100 45 410 8 50 cML_o8 rIL_o8 2576 40 390 12002791 184803040 = (34510859, 695438918) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 310 100 100 45 410 8 50 cML_o8 rIL_o8 2576 40 350 34510859 695438918 = (56532264, 1729120874) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 310 100 100 45 410 8 50 cML_o8 rIL_o8 2576 40 310 56532264 1729120874 = (74702879, 3251226682) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 310 100 100 45 410 8 50 cML_o8 rIL_o8 2576 40 270 74702879 3251226682 = (88755919, 4986092522) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 310 100 100 45 410 8 50 cML_o8 rIL_o8 2576 40 230 88755919 4986092522 = (98687359, 6604599962) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 310 100 100 45 410 8 50 cML_o8 rIL_o8 2576 40 190 98687359 6604599962 = (104503430, 7778415247) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 310 100 100 45 410 8 50 cML_o8 rIL_o8 2576 40 150 104503430 7778415247 = (106642820, 8290558455) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 310 100 100 45 410 8 50 cML_o8 rIL_o8 2576 40 110 106642820 8290558455 = (106831155, 8342298920) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 310 100 100 45 410 8 50 cML_o8 rIL_o8 2576 40 70 106831155 8342298920 = (106831155, 8342298920) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 310 100 100 45 410 8 50 cML_o8 rIL_o8 2576 40 30 106831155 8342298920 = (106831155, 8342298920) := by decide +kernel
private theorem hPK_o8_12 : pluckerChunk 310 100 100 45 410 8 50 cML_o8 rIL_o8 2576 30 0 106831155 8342298920 = (106831155, 8342298920) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 310 100 100 45 410 8 = (106831155, 8342298920) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 100 + 410 = 40 + 470 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 470 = 40 + 430 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 430 = 40 + 390 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 390 = 40 + 350 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 350 = 40 + 310 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 310 = 40 + 270 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 270 = 40 + 230 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 230 = 40 + 190 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 190 = 40 + 150 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 150 = 40 + 110 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 110 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_11]
  exact hPK_o8_12
private theorem row_o8_ok : rowCheck win20.lo win20.hi 1 (win20.ones 8) = true := by
  change rowCheck 3376 3450 1 ⟨228, 310, 100, 100, 45, 8, 42674⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win20.o9: S=187, D=254, w=83, t=83, u=38, g=1, A=796
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 819, 858, 897, 936, 975, 1014, 1053, 1091, 1128, 1164, 1199, 1233, 1266, 1298, 1329, 1359, 1388, 1416, 1443, 1469, 1494, 1518, 1541, 1563, 1584, 1604, 1623, 1641, 1658, 1674, 1689, 1703, 1716, 1728, 1739, 1749, 1758, 1766, 1773, 1779, 1784, 1788, 1791, 1793]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222, 1257, 1293, 1329, 1366, 1403, 1441, 1479, 1518, 1557, 1597, 1637, 1678, 1719, 1761]
private theorem hMF_o9 : cFastB 83 83 38 337 83 83 = 1794 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1794 = 42 := by decide +kernel
private theorem hML_o9 : buildCMid 83 83 38 337 (nmin (254 + 1) 83) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1794 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 254 83 83 38 = (383019, 56319341, 20519837) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 187 83 83 38 80 175 0 = 1117637 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 187 83 83 38 80 95 1117637 = 9022142 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 187 83 83 38 80 15 9022142 = 20619334 := by decide +kernel
private theorem hTR_o9_3 : triRankChunk 187 83 83 38 15 0 20619334 = 20739354 := by decide +kernel
private theorem hTR_o9 : triRankFastB 187 254 83 83 38 = 20739354 := by
  apply triRankFastB_of_chunk
  rw [show 254 + 1 = 80 + 175 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 175 = 80 + 95 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  rw [show 95 = 80 + 15 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_2]
  exact hTR_o9_3
private theorem hPK_o9_0 : pluckerChunk 254 83 83 38 337 1 42 cML_o9 rIL_o9 1794 40 380 0 0 = (1401001, 7006452) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 254 83 83 38 337 1 42 cML_o9 rIL_o9 1794 40 340 1401001 7006452 = (9792244, 82443177) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 254 83 83 38 337 1 42 cML_o9 rIL_o9 1794 40 300 9792244 82443177 = (23704377, 348892447) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 254 83 83 38 337 1 42 cML_o9 rIL_o9 1794 40 260 23704377 348892447 = (35581785, 908910104) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 254 83 83 38 337 1 42 cML_o9 rIL_o9 1794 40 220 35581785 908910104 = (44667860, 1685455571) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 254 83 83 38 337 1 42 cML_o9 rIL_o9 1794 40 180 44667860 1685455571 = (50883540, 2461240511) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 254 83 83 38 337 1 42 cML_o9 rIL_o9 1794 40 140 50883540 2461240511 = (54244485, 3009550558) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 254 83 83 38 337 1 42 cML_o9 rIL_o9 1794 40 100 54244485 3009550558 = (55196665, 3199252729) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 254 83 83 38 337 1 42 cML_o9 rIL_o9 1794 40 60 55196665 3199252729 = (55218456, 3204351622) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 254 83 83 38 337 1 42 cML_o9 rIL_o9 1794 40 20 55218456 3204351622 = (55218456, 3204351622) := by decide +kernel
private theorem hPK_o9_10 : pluckerChunk 254 83 83 38 337 1 42 cML_o9 rIL_o9 1794 20 0 55218456 3204351622 = (55218456, 3204351622) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 254 83 83 38 337 1 = (55218456, 3204351622) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 83 + 337 = 40 + 380 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 380 = 40 + 340 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 340 = 40 + 300 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 300 = 40 + 260 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 260 = 40 + 220 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 220 = 40 + 180 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 180 = 40 + 140 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 140 = 40 + 100 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  rw [show 100 = 40 + 60 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_8]
  rw [show 60 = 40 + 20 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_9]
  exact hPK_o9_10
private theorem row_o9_ok : rowCheck win20.lo win20.hi 1 (win20.ones 9) = true := by
  change rowCheck 3376 3450 1 ⟨187, 254, 83, 83, 38, 1, 796⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win20.h0: S=36, D=49, w=14, t=14, u=6, g=1, A=70
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 48, 53, 57, 60, 62]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61]
private theorem hMF_h0 : cFastB 14 14 6 63 14 14 = 63 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 63 = 7 := by decide +kernel
private theorem hML_h0 : buildCMid 14 14 6 63 (nmin (49 + 1) 14) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 63 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 49 14 14 6 = (2709, 75516, 24010) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 36 14 14 6 50 0 0 = 29393 := by decide +kernel
private theorem hTR_h0 : triRankFastB 36 49 14 14 6 = 29393 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 49 14 14 6 63 1 7 cML_h0 rIL_h0 63 40 37 0 0 = (60484, 620645) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 49 14 14 6 63 1 7 cML_h0 rIL_h0 63 37 0 60484 620645 = (69177, 903569) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 49 14 14 6 63 1 = (69177, 903569) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 14 + 63 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  exact hPK_h0_1
private theorem row_h0_ok : rowCheck win20.lo win20.hi 2 (win20.h0) = true := by
  change rowCheck 3376 3450 2 ⟨36, 49, 14, 14, 6, 1, 70⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win20.h1: S=109, D=148, w=47, t=47, u=22, g=13, A=153
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 367, 388, 408, 427, 445, 462, 478, 493, 507, 520, 532, 543, 553, 562, 570, 577, 583, 588, 592, 595, 597]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352, 377, 403, 429, 456, 483, 511, 539, 568, 597]
private theorem hMF_h1 : cFastB 47 47 22 195 47 47 = 598 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 598 = 24 := by decide +kernel
private theorem hML_h1 : buildCMid 47 47 22 195 (nmin (148 + 1) 47) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 13 598 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 148 47 47 22 = (75049, 6405477, 2275229) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 109 47 47 22 80 69 0 = 639436 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 109 47 47 22 69 0 639436 = 2390446 := by decide +kernel
private theorem hTR_h1 : triRankFastB 109 148 47 47 22 = 2390446 := by
  apply triRankFastB_of_chunk
  rw [show 148 + 1 = 80 + 69 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  exact hTR_h1_1
private theorem hPK_h1_0 : pluckerChunk 148 47 47 22 195 13 24 cML_h1 rIL_h1 598 40 202 0 0 = (698901, 11901762) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 148 47 47 22 195 13 24 cML_h1 rIL_h1 598 40 162 698901 11901762 = (2888509, 79386479) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 148 47 47 22 195 13 24 cML_h1 rIL_h1 598 40 122 2888509 79386479 = (4205349, 169443259) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 148 47 47 22 195 13 24 cML_h1 rIL_h1 598 40 82 4205349 169443259 = (4589088, 209398865) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 148 47 47 22 195 13 24 cML_h1 rIL_h1 598 40 42 4589088 209398865 = (4590716, 209624016) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 148 47 47 22 195 13 24 cML_h1 rIL_h1 598 40 2 4590716 209624016 = (4590716, 209624016) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 148 47 47 22 195 13 24 cML_h1 rIL_h1 598 2 0 4590716 209624016 = (4590716, 209624016) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 148 47 47 22 195 13 = (4590716, 209624016) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 47 + 195 = 40 + 202 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 202 = 40 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 162 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  exact hPK_h1_6
private theorem row_h1_ok : rowCheck win20.lo win20.hi 2 (win20.h1) = true := by
  change rowCheck 3376 3450 2 ⟨109, 148, 47, 47, 22, 13, 153⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win20_ok : windowCheck win20 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
