import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win10.o0: S=114, D=155, w=49, t=49, u=22, g=0, A=17386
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
private theorem row_o0_ok : rowCheck win10.lo win10.hi 1 (win10.ones 0) = true := by
  change rowCheck 2281 2365 1 ⟨114, 155, 49, 49, 22, 0, 17386⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win10.o1: S=125, D=170, w=54, t=54, u=24, g=1, A=17532
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 475, 499, 522, 544, 565, 585, 604, 622, 639, 655, 670, 684, 697, 709, 720, 730, 739, 747, 754, 760, 765, 769, 772, 774]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753]
private theorem hMF_o1 : cFastB 54 54 24 224 54 54 = 775 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 775 = 27 := by decide +kernel
private theorem hML_o1 : buildCMid 54 54 24 224 (nmin (170 + 1) 54) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 775 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 170 54 54 24 = (111600, 10941450, 3875700) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 125 54 54 24 80 91 0 = 710740 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 125 54 54 24 80 11 710740 = 4029611 := by decide +kernel
private theorem hTR_o1_2 : triRankChunk 125 54 54 24 11 0 4029611 = 4063216 := by decide +kernel
private theorem hTR_o1 : triRankFastB 125 170 54 54 24 = 4063216 := by
  apply triRankFastB_of_chunk
  rw [show 170 + 1 = 80 + 91 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  rw [show 91 = 80 + 11 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_1]
  exact hTR_o1_2
private theorem hPK_o1_0 : pluckerChunk 170 54 54 24 224 1 27 cML_o1 rIL_o1 775 40 238 0 0 = (901201, 4520976) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 170 54 54 24 224 1 27 cML_o1 rIL_o1 775 40 198 901201 4520976 = (4678089, 50106651) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 170 54 54 24 224 1 27 cML_o1 rIL_o1 775 40 158 4678089 50106651 = (7871583, 176680899) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 170 54 54 24 224 1 27 cML_o1 rIL_o1 775 40 118 7871583 176680899 = (9834923, 330353359) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 170 54 54 24 224 1 27 cML_o1 rIL_o1 775 40 78 9834923 330353359 = (10584518, 416545739) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 170 54 54 24 224 1 27 cML_o1 rIL_o1 775 40 38 10584518 416545739 = (10627880, 422890125) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 170 54 54 24 224 1 27 cML_o1 rIL_o1 775 38 0 10627880 422890125 = (10627880, 422890125) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 170 54 54 24 224 1 = (10627880, 422890125) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 54 + 224 = 40 + 238 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 238 = 40 + 198 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 198 = 40 + 158 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 158 = 40 + 118 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 118 = 40 + 78 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 78 = 40 + 38 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win10.lo win10.hi 1 (win10.ones 1) = true := by
  change rowCheck 2281 2365 1 ⟨125, 170, 54, 54, 24, 1, 17532⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win10.o2: S=135, D=183, w=59, t=59, u=26, g=2, A=37240
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 593, 618, 642, 665, 687, 708, 728, 747, 765, 782, 798, 813, 827, 840, 852, 863, 873, 882, 890, 897, 903, 908, 912, 915, 917]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891]
private theorem hMF_o2 : cFastB 59 59 26 242 59 59 = 918 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 918 = 30 := by decide +kernel
private theorem hML_o2 : buildCMid 59 59 26 242 (nmin (183 + 1) 59) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 918 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 183 59 59 26 = (141831, 14997519, 5377626) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 135 59 59 26 80 104 0 = 799820 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 135 59 59 26 80 24 799820 = 5278016 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 135 59 59 26 24 0 5278016 = 5584166 := by decide +kernel
private theorem hTR_o2 : triRankFastB 135 183 59 59 26 = 5584166 := by
  apply triRankFastB_of_chunk
  rw [show 183 + 1 = 80 + 104 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 104 = 80 + 24 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 183 59 59 26 242 2 30 cML_o2 rIL_o2 918 40 261 0 0 = (972601, 5848645) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 183 59 59 26 242 2 30 cML_o2 rIL_o2 918 40 221 972601 5848645 = (5549486, 61369874) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 183 59 59 26 242 2 30 cML_o2 rIL_o2 918 40 181 5549486 61369874 = (9817917, 220041100) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 183 59 59 26 242 2 30 cML_o2 rIL_o2 918 40 141 9817917 220041100 = (12643877, 433579240) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 183 59 59 26 242 2 30 cML_o2 rIL_o2 918 40 101 12643877 433579240 = (14006122, 588206778) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 183 59 59 26 242 2 30 cML_o2 rIL_o2 918 40 61 14006122 588206778 = (14222320, 619898670) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 183 59 59 26 242 2 30 cML_o2 rIL_o2 918 40 21 14222320 619898670 = (14222320, 619898670) := by decide +kernel
private theorem hPK_o2_7 : pluckerChunk 183 59 59 26 242 2 30 cML_o2 rIL_o2 918 21 0 14222320 619898670 = (14222320, 619898670) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 183 59 59 26 242 2 = (14222320, 619898670) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 59 + 242 = 40 + 261 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 261 = 40 + 221 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 221 = 40 + 181 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 181 = 40 + 141 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 141 = 40 + 101 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 101 = 40 + 61 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  rw [show 61 = 40 + 21 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_6]
  exact hPK_o2_7
private theorem row_o2_ok : rowCheck win10.lo win10.hi 1 (win10.ones 2) = true := by
  change rowCheck 2281 2365 1 ⟨135, 183, 59, 59, 26, 2, 37240⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win10.o3: S=145, D=197, w=63, t=63, u=28, g=3, A=22611
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 609, 638, 666, 693, 719, 744, 768, 791, 813, 834, 854, 873, 891, 908, 924, 939, 953, 966, 978, 989, 999, 1008, 1016, 1023, 1029, 1034, 1038, 1041, 1043]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038]
private theorem hMF_o3 : cFastB 63 63 28 260 63 63 = 1044 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 1044 = 32 := by decide +kernel
private theorem hML_o3 : buildCMid 63 63 28 260 (nmin (197 + 1) 63) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 1044 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 197 63 63 28 = (173826, 19766748, 7047348) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 145 63 63 28 80 118 0 = 825798 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 145 63 63 28 80 38 825798 = 6195262 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 145 63 63 28 38 0 6195262 = 7335109 := by decide +kernel
private theorem hTR_o3 : triRankFastB 145 197 63 63 28 = 7335109 := by
  apply triRankFastB_of_chunk
  rw [show 197 + 1 = 80 + 118 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 118 = 80 + 38 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 197 63 63 28 260 3 32 cML_o3 rIL_o3 1044 40 283 0 0 = (1049951, 7360603) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 197 63 63 28 260 3 32 cML_o3 rIL_o3 1044 40 243 1049951 7360603 = (6394246, 74124109) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 197 63 63 28 260 3 32 cML_o3 rIL_o3 1044 40 203 6394246 74124109 = (11821337, 267716289) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 197 63 63 28 260 3 32 cML_o3 rIL_o3 1044 40 163 11821337 267716289 = (15625977, 548216209) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 197 63 63 28 260 3 32 cML_o3 rIL_o3 1044 40 123 15625977 548216209 = (17760297, 788160529) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 197 63 63 28 260 3 32 cML_o3 rIL_o3 1044 40 83 17760297 788160529 = (18368147, 878135929) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 197 63 63 28 260 3 32 cML_o3 rIL_o3 1044 40 43 18368147 878135929 = (18377472, 879825806) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 197 63 63 28 260 3 32 cML_o3 rIL_o3 1044 40 3 18377472 879825806 = (18377472, 879825806) := by decide +kernel
private theorem hPK_o3_8 : pluckerChunk 197 63 63 28 260 3 32 cML_o3 rIL_o3 1044 3 0 18377472 879825806 = (18377472, 879825806) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 197 63 63 28 260 3 = (18377472, 879825806) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 63 + 260 = 40 + 283 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 283 = 40 + 243 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 243 = 40 + 203 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 203 = 40 + 163 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 163 = 40 + 123 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 123 = 40 + 83 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 83 = 40 + 43 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  rw [show 43 = 40 + 3 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_7]
  exact hPK_o3_8
private theorem row_o3_ok : rowCheck win10.lo win10.hi 1 (win10.ones 3) = true := by
  change rowCheck 2281 2365 1 ⟨145, 197, 63, 63, 28, 3, 22611⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win10.o4: S=154, D=209, w=67, t=67, u=30, g=4, A=43241
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 682, 713, 743, 772, 800, 827, 853, 878, 902, 925, 947, 968, 988, 1007, 1025, 1042, 1058, 1073, 1087, 1100, 1112, 1123, 1133, 1142, 1150, 1157, 1163, 1168, 1172, 1175, 1177]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160]
private theorem hMF_o4 : cFastB 67 67 30 276 67 67 = 1178 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1178 = 34 := by decide +kernel
private theorem hML_o4 : buildCMid 67 67 30 276 (nmin (209 + 1) 67) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1178 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 209 67 67 30 = (207917, 25091989, 8972640) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 154 67 67 30 80 130 0 = 882395 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 154 67 67 30 80 50 882395 = 6917924 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 154 67 67 30 50 0 6917924 = 9324293 := by decide +kernel
private theorem hTR_o4 : triRankFastB 154 209 67 67 30 = 9324293 := by
  apply triRankFastB_of_chunk
  rw [show 209 + 1 = 80 + 130 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 130 = 80 + 50 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 209 67 67 30 276 4 34 cML_o4 rIL_o4 1178 40 303 0 0 = (1115401, 8932383) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 209 67 67 30 276 4 34 cML_o4 rIL_o4 1178 40 263 1115401 8932383 = (7151131, 87031680) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 209 67 67 30 276 4 34 cML_o4 rIL_o4 1178 40 223 7151131 87031680 = (13824415, 315185196) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 209 67 67 30 276 4 34 cML_o4 rIL_o4 1178 40 183 13824415 315185196 = (18693770, 664312308) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 209 67 67 30 276 4 34 cML_o4 rIL_o4 1178 40 143 18693770 664312308 = (21678330, 994928568) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 209 67 67 30 276 4 34 cML_o4 rIL_o4 1178 40 103 21678330 994928568 = (22835919, 1166012550) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 209 67 67 30 276 4 34 cML_o4 rIL_o4 1178 40 63 22835919 1166012550 = (22923305, 1181775083) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 209 67 67 30 276 4 34 cML_o4 rIL_o4 1178 40 23 22923305 1181775083 = (22923305, 1181775083) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 209 67 67 30 276 4 34 cML_o4 rIL_o4 1178 23 0 22923305 1181775083 = (22923305, 1181775083) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 209 67 67 30 276 4 = (22923305, 1181775083) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 67 + 276 = 40 + 303 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 303 = 40 + 263 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 263 = 40 + 223 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 223 = 40 + 183 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 183 = 40 + 143 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 143 = 40 + 103 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 103 = 40 + 63 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 63 = 40 + 23 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  exact hPK_o4_8
private theorem row_o4_ok : rowCheck win10.lo win10.hi 1 (win10.ones 4) = true := by
  change rowCheck 2281 2365 1 ⟨154, 209, 67, 67, 30, 4, 43241⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win10.o5: S=163, D=222, w=71, t=71, u=32, g=5, A=30575
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 726, 759, 792, 824, 855, 885, 914, 942, 969, 995, 1020, 1044, 1067, 1089, 1110, 1130, 1149, 1167, 1184, 1200, 1215, 1229, 1242, 1254, 1265, 1275, 1284, 1292, 1299, 1305, 1310, 1314, 1317, 1319]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287]
private theorem hMF_o5 : cFastB 71 71 32 293 71 71 = 1320 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1320 = 36 := by decide +kernel
private theorem hML_o5 : buildCMid 71 71 32 293 (nmin (222 + 1) 71) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1320 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 222 71 71 32 = (247500, 31717840, 11328680) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 163 71 71 32 80 143 0 = 904742 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 163 71 71 32 80 63 904742 = 7385529 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 163 71 71 32 63 0 7385529 = 11692379 := by decide +kernel
private theorem hTR_o5 : triRankFastB 163 222 71 71 32 = 11692379 := by
  apply triRankFastB_of_chunk
  rw [show 222 + 1 = 80 + 143 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 143 = 80 + 63 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 222 71 71 32 293 5 36 cML_o5 rIL_o5 1320 40 324 0 0 = (1186801, 10688452) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 222 71 71 32 293 5 36 cML_o5 rIL_o5 1320 40 284 1186801 10688452 = (7916631, 101469196) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 222 71 71 32 293 5 36 cML_o5 rIL_o5 1320 40 244 7916631 101469196 = (16058841, 368317076) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 222 71 71 32 293 5 36 cML_o5 rIL_o5 1320 40 204 16058841 368317076 = (22216915, 796849684) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 222 71 71 32 293 5 36 cML_o5 rIL_o5 1320 40 164 22216915 796849684 = (26263195, 1237543404) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 222 71 71 32 293 5 36 cML_o5 rIL_o5 1320 40 124 26263195 1237543404 = (28211089, 1523759536) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 222 71 71 32 293 5 36 cML_o5 rIL_o5 1320 40 84 28211089 1523759536 = (28549189, 1584997495) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 222 71 71 32 293 5 36 cML_o5 rIL_o5 1320 40 44 28549189 1584997495 = (28549189, 1584997495) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 222 71 71 32 293 5 36 cML_o5 rIL_o5 1320 40 4 28549189 1584997495 = (28549189, 1584997495) := by decide +kernel
private theorem hPK_o5_9 : pluckerChunk 222 71 71 32 293 5 36 cML_o5 rIL_o5 1320 4 0 28549189 1584997495 = (28549189, 1584997495) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 222 71 71 32 293 5 = (28549189, 1584997495) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 71 + 293 = 40 + 324 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 324 = 40 + 284 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 284 = 40 + 244 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 244 = 40 + 204 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 204 = 40 + 164 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 164 = 40 + 124 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 124 = 40 + 84 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 84 = 40 + 44 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  rw [show 44 = 40 + 4 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_8]
  exact hPK_o5_9
private theorem row_o5_ok : rowCheck win10.lo win10.hi 1 (win10.ones 5) = true := by
  change rowCheck 2281 2365 1 ⟨163, 222, 71, 71, 32, 5, 30575⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win10.o6: S=172, D=234, w=75, t=75, u=34, g=6, A=26210
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 735, 770, 805, 840, 875, 909, 942, 974, 1005, 1035, 1064, 1092, 1119, 1145, 1170, 1194, 1217, 1239, 1260, 1280, 1299, 1317, 1334, 1350, 1365, 1379, 1392, 1404, 1415, 1425, 1434, 1442, 1449, 1455, 1460, 1464, 1467, 1469]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458]
private theorem hMF_o6 : cFastB 75 75 34 309 75 75 = 1470 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1470 = 38 := by decide +kernel
private theorem hML_o6 : buildCMid 75 75 34 309 (nmin (234 + 1) 75) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1470 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 234 75 75 34 = (290325, 39228665, 14046655) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 172 75 75 34 80 155 0 = 961062 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 172 75 75 34 80 75 961062 = 7893060 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 172 75 75 34 75 0 7893060 = 14484295 := by decide +kernel
private theorem hTR_o6 : triRankFastB 172 234 75 75 34 = 14484295 := by
  apply triRankFastB_of_chunk
  rw [show 234 + 1 = 80 + 155 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 155 = 80 + 75 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 234 75 75 34 309 6 38 cML_o6 rIL_o6 1470 40 344 0 0 = (1252251, 12527982) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 234 75 75 34 309 6 38 cML_o6 rIL_o6 1470 40 304 1252251 12527982 = (8579556, 116352562) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 234 75 75 34 309 6 38 cML_o6 rIL_o6 1470 40 264 8579556 116352562 = (18322893, 422572126) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 234 75 75 34 309 6 38 cML_o6 rIL_o6 1470 40 224 18322893 422572126 = (25905816, 933681712) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 234 75 75 34 309 6 38 cML_o6 rIL_o6 1470 40 184 25905816 933681712 = (31138136, 1492776372) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 234 75 75 34 309 6 38 cML_o6 rIL_o6 1470 40 144 31138136 1492776372 = (34019717, 1912068210) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 234 75 75 34 309 6 38 cML_o6 rIL_o6 1470 40 104 34019717 1912068210 = (34825387, 2058368187) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 234 75 75 34 309 6 38 cML_o6 rIL_o6 1470 40 64 34825387 2058368187 = (34840094, 2061545366) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 234 75 75 34 309 6 38 cML_o6 rIL_o6 1470 40 24 34840094 2061545366 = (34840094, 2061545366) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 234 75 75 34 309 6 38 cML_o6 rIL_o6 1470 24 0 34840094 2061545366 = (34840094, 2061545366) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 234 75 75 34 309 6 = (34840094, 2061545366) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 75 + 309 = 40 + 344 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 344 = 40 + 304 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 304 = 40 + 264 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 264 = 40 + 224 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 224 = 40 + 184 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 184 = 40 + 144 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 144 = 40 + 104 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 104 = 40 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 64 = 40 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  exact hPK_o6_9
private theorem row_o6_ok : rowCheck win10.lo win10.hi 1 (win10.ones 6) = true := by
  change rowCheck 2281 2365 1 ⟨172, 234, 75, 75, 34, 6, 26210⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win10.o7: S=180, D=245, w=79, t=79, u=36, g=7, A=35152
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 740, 777, 814, 851, 888, 925, 962, 998, 1033, 1067, 1100, 1132, 1163, 1193, 1222, 1250, 1277, 1303, 1328, 1352, 1375, 1397, 1418, 1438, 1457, 1475, 1492, 1508, 1523, 1537, 1550, 1562, 1573, 1583, 1592, 1600, 1607, 1613, 1618, 1622, 1625, 1627]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597]
private theorem hMF_o7 : cFastB 79 79 36 324 79 79 = 1628 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1628 = 40 := by decide +kernel
private theorem hML_o7 : buildCMid 79 79 36 324 (nmin (245 + 1) 79) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1628 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 245 79 79 36 = (336182, 47597836, 17140324) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 180 79 79 36 80 166 0 = 1018308 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 180 79 79 36 80 86 1018308 = 8379572 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 180 79 79 36 80 6 8379572 = 17507666 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 180 79 79 36 6 0 17507666 = 17517536 := by decide +kernel
private theorem hTR_o7 : triRankFastB 180 245 79 79 36 = 17517536 := by
  apply triRankFastB_of_chunk
  rw [show 245 + 1 = 80 + 166 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 166 = 80 + 86 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 86 = 80 + 6 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 245 79 79 36 324 7 40 cML_o7 rIL_o7 1628 40 363 0 0 = (1311751, 14433123) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 245 79 79 36 324 7 40 cML_o7 rIL_o7 1628 40 323 1311751 14433123 = (9109347, 131522745) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 245 79 79 36 324 7 40 cML_o7 rIL_o7 1628 40 283 9109347 131522745 = (20577130, 477426135) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 245 79 79 36 324 7 40 cML_o7 rIL_o7 1628 40 243 20577130 477426135 = (29713730, 1072986090) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 245 79 79 36 324 7 40 cML_o7 rIL_o7 1628 40 203 29713730 1072986090 = (36250250, 1757171370) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 245 79 79 36 324 7 40 cML_o7 rIL_o7 1628 40 163 36250250 1757171370 = (40181971, 2322195216) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 245 79 79 36 324 7 40 cML_o7 rIL_o7 1628 40 123 40181971 2322195216 = (41644466, 2586743892) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 245 79 79 36 324 7 40 cML_o7 rIL_o7 1628 40 83 41644466 2586743892 = (41753055, 2610045809) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 245 79 79 36 324 7 40 cML_o7 rIL_o7 1628 40 43 41753055 2610045809 = (41753055, 2610045809) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 245 79 79 36 324 7 40 cML_o7 rIL_o7 1628 40 3 41753055 2610045809 = (41753055, 2610045809) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 245 79 79 36 324 7 40 cML_o7 rIL_o7 1628 3 0 41753055 2610045809 = (41753055, 2610045809) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 245 79 79 36 324 7 = (41753055, 2610045809) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 79 + 324 = 40 + 363 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 363 = 40 + 323 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 323 = 40 + 283 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 283 = 40 + 243 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 243 = 40 + 203 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 203 = 40 + 163 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 163 = 40 + 123 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 123 = 40 + 83 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 83 = 40 + 43 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 43 = 40 + 3 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  exact hPK_o7_10
private theorem row_o7_ok : rowCheck win10.lo win10.hi 1 (win10.ones 7) = true := by
  change rowCheck 2281 2365 1 ⟨180, 245, 79, 79, 36, 7, 35152⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win10.o8: S=190, D=258, w=83, t=83, u=37, g=8, A=29594
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 779, 817, 855, 893, 931, 969, 1007, 1045, 1083, 1120, 1156, 1191, 1225, 1258, 1290, 1321, 1351, 1380, 1408, 1435, 1461, 1486, 1510, 1533, 1555, 1576, 1596, 1615, 1633, 1650, 1666, 1681, 1695, 1708, 1720, 1731, 1741, 1750, 1758, 1765, 1771, 1776, 1780, 1783, 1785]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784]
private theorem hMF_o8 : cFastB 83 83 37 341 83 83 = 1786 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1786 = 42 := by decide +kernel
private theorem hML_o8 : buildCMid 83 83 37 341 (nmin (258 + 1) 83) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1786 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 258 83 83 37 = (388455, 57899441, 20776177) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 190 83 83 37 80 179 0 = 1071482 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 190 83 83 37 80 99 1071482 = 8817864 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 190 83 83 37 80 19 8817864 = 21203888 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 190 83 83 37 19 0 21203888 = 21438633 := by decide +kernel
private theorem hTR_o8 : triRankFastB 190 258 83 83 37 = 21438633 := by
  apply triRankFastB_of_chunk
  rw [show 258 + 1 = 80 + 179 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 179 = 80 + 99 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 99 = 80 + 19 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 258 83 83 37 341 8 42 cML_o8 rIL_o8 1786 40 384 0 0 = (1383151, 16599742) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 258 83 83 37 341 8 42 cML_o8 rIL_o8 1786 40 344 1383151 16599742 = (9654732, 148921623) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 258 83 83 37 341 8 42 cML_o8 rIL_o8 1786 40 304 9654732 148921623 = (23062607, 540238995) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 258 83 83 37 341 8 42 cML_o8 rIL_o8 1786 40 264 23062607 540238995 = (34030142, 1232376708) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 258 83 83 37 341 8 42 cML_o8 rIL_o8 1786 40 224 34030142 1232376708 = (42151702, 2065398688) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 258 83 83 37 341 8 42 cML_o8 rIL_o8 1786 40 184 42151702 2065398688 = (47415662, 2812313468) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 258 83 83 37 341 8 42 cML_o8 rIL_o8 1786 40 144 47415662 2812313468 = (49863792, 3252859803) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 258 83 83 37 341 8 42 cML_o8 rIL_o8 1786 40 104 49863792 3252859803 = (50275742, 3341415954) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 258 83 83 37 341 8 42 cML_o8 rIL_o8 1786 40 64 50275742 3341415954 = (50275742, 3341415954) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 258 83 83 37 341 8 42 cML_o8 rIL_o8 1786 40 24 50275742 3341415954 = (50275742, 3341415954) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 258 83 83 37 341 8 42 cML_o8 rIL_o8 1786 24 0 50275742 3341415954 = (50275742, 3341415954) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 258 83 83 37 341 8 = (50275742, 3341415954) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 83 + 341 = 40 + 384 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 384 = 40 + 344 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 344 = 40 + 304 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 304 = 40 + 264 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 264 = 40 + 224 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 224 = 40 + 184 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 184 = 40 + 144 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 144 = 40 + 104 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 104 = 40 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 64 = 40 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  exact hPK_o8_10
private theorem row_o8_ok : rowCheck win10.lo win10.hi 1 (win10.ones 8) = true := by
  change rowCheck 2281 2365 1 ⟨190, 258, 83, 83, 37, 8, 29594⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win10.o9: S=151, D=205, w=66, t=66, u=29, g=1, A=796
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 675, 705, 734, 762, 789, 815, 840, 864, 887, 909, 930, 950, 969, 987, 1004, 1020, 1035, 1049, 1062, 1074, 1085, 1095, 1104, 1112, 1119, 1125, 1130, 1134, 1137, 1139]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119]
private theorem hMF_o9 : cFastB 66 66 29 271 66 66 = 1140 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1140 = 33 := by decide +kernel
private theorem hML_o9 : buildCMid 66 66 29 271 (nmin (205 + 1) 66) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1140 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 205 66 66 29 = (197220, 23357935, 8367825) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 151 66 66 29 80 126 0 = 873515 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 151 66 66 29 80 46 873515 = 6737635 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 151 66 66 29 46 0 6737635 = 8663105 := by decide +kernel
private theorem hTR_o9 : triRankFastB 151 205 66 66 29 = 8663105 := by
  apply triRankFastB_of_chunk
  rw [show 205 + 1 = 80 + 126 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 126 = 80 + 46 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 205 66 66 29 271 1 33 cML_o9 rIL_o9 1140 40 297 0 0 = (1109451, 5556591) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 205 66 66 29 271 1 33 cML_o9 rIL_o9 1140 40 257 1109451 5556591 = (7035486, 63869549) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 205 66 66 29 271 1 33 cML_o9 rIL_o9 1140 40 217 7035486 63869549 = (13574660, 253591821) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 205 66 66 29 271 1 33 cML_o9 rIL_o9 1140 40 177 13574660 253591821 = (18417063, 569783520) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 205 66 66 29 271 1 33 cML_o9 rIL_o9 1140 40 137 18417063 569783520 = (21435703, 884851880) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 205 66 66 29 271 1 33 cML_o9 rIL_o9 1140 40 97 21435703 884851880 = (22676414, 1060436617) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 205 66 66 29 271 1 33 cML_o9 rIL_o9 1140 40 57 22676414 1060436617 = (22794511, 1080989503) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 205 66 66 29 271 1 33 cML_o9 rIL_o9 1140 40 17 22794511 1080989503 = (22794511, 1080989503) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 205 66 66 29 271 1 33 cML_o9 rIL_o9 1140 17 0 22794511 1080989503 = (22794511, 1080989503) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 205 66 66 29 271 1 = (22794511, 1080989503) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 66 + 271 = 40 + 297 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 297 = 40 + 257 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 257 = 40 + 217 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 217 = 40 + 177 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 177 = 40 + 137 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 137 = 40 + 97 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 97 = 40 + 57 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 57 = 40 + 17 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  exact hPK_o9_8
private theorem row_o9_ok : rowCheck win10.lo win10.hi 1 (win10.ones 9) = true := by
  change rowCheck 2281 2365 1 ⟨151, 205, 66, 66, 29, 1, 796⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win10.h0: S=47, D=64, w=20, t=20, u=9, g=1, A=75
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 84, 92, 99, 105, 110, 114, 117, 119]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118]
private theorem hMF_h0 : cFastB 20 20 9 84 20 20 = 120 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 120 = 10 := by decide +kernel
private theorem hML_h0 : buildCMid 20 20 9 84 (nmin (64 + 1) 20) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 120 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 64 20 20 9 = (6600, 242990, 84205) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 47 20 20 9 65 0 0 = 91561 := by decide +kernel
private theorem hTR_h0 : triRankFastB 47 64 20 20 9 = 91561 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 64 20 20 9 84 1 10 cML_h0 rIL_h0 120 40 64 0 0 = (151055, 1246078) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 64 20 20 9 84 1 10 cML_h0 rIL_h0 120 40 24 151055 1246078 = (226455, 3652479) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 64 20 20 9 84 1 10 cML_h0 rIL_h0 120 24 0 226455 3652479 = (226472, 3653534) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 64 20 20 9 84 1 = (226472, 3653534) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 20 + 84 = 40 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 64 = 40 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  exact hPK_h0_2
private theorem row_h0_ok : rowCheck win10.lo win10.hi 2 (win10.h0) = true := by
  change rowCheck 2281 2365 2 ⟨47, 64, 20, 20, 9, 1, 75⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win10.h1: S=128, D=174, w=56, t=56, u=26, g=15, A=159
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 512, 537, 561, 584, 606, 627, 647, 666, 684, 701, 717, 732, 746, 759, 771, 782, 792, 801, 809, 816, 822, 827, 831, 834, 836]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510, 540, 570, 601, 632, 664, 696, 729, 762, 796, 830]
private theorem hMF_h1 : cFastB 56 56 26 230 56 56 = 837 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 837 = 28 := by decide +kernel
private theorem hML_h1 : buildCMid 56 56 26 230 (nmin (174 + 1) 56) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 15 837 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 174 56 56 26 = (123039, 12368070, 4445289) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 128 56 56 26 80 95 0 = 757182 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 128 56 56 26 80 15 757182 = 4498394 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 128 56 56 26 15 0 4498394 = 4578294 := by decide +kernel
private theorem hTR_h1 : triRankFastB 128 174 56 56 26 = 4578294 := by
  apply triRankFastB_of_chunk
  rw [show 174 + 1 = 80 + 95 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  rw [show 95 = 80 + 15 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_1]
  exact hTR_h1_2
private theorem hPK_h1_0 : pluckerChunk 174 56 56 26 230 15 28 cML_h1 rIL_h1 837 40 246 0 0 = (841701, 16008900) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 174 56 56 26 230 15 28 cML_h1 rIL_h1 837 40 206 841701 16008900 = (4423135, 117856575) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 174 56 56 26 230 15 28 cML_h1 rIL_h1 837 40 166 4423135 117856575 = (7197635, 292223975) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 174 56 56 26 230 15 28 cML_h1 rIL_h1 837 40 126 7197635 292223975 = (8632935, 438120919) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 174 56 56 26 230 15 28 cML_h1 rIL_h1 837 40 86 8632935 438120919 = (8887976, 472756990) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 174 56 56 26 230 15 28 cML_h1 rIL_h1 837 40 46 8887976 472756990 = (8887976, 472756990) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 174 56 56 26 230 15 28 cML_h1 rIL_h1 837 40 6 8887976 472756990 = (8887976, 472756990) := by decide +kernel
private theorem hPK_h1_7 : pluckerChunk 174 56 56 26 230 15 28 cML_h1 rIL_h1 837 6 0 8887976 472756990 = (8887976, 472756990) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 174 56 56 26 230 15 = (8887976, 472756990) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 56 + 230 = 40 + 246 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 246 = 40 + 206 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 206 = 40 + 166 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 166 = 40 + 126 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 126 = 40 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 86 = 40 + 46 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  rw [show 46 = 40 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_6]
  exact hPK_h1_7
private theorem row_h1_ok : rowCheck win10.lo win10.hi 2 (win10.h1) = true := by
  change rowCheck 2281 2365 2 ⟨128, 174, 56, 56, 26, 15, 159⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win10_ok : windowCheck win10 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
