import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win5.o0: S=100, D=136, w=43, t=43, u=20, g=0, A=85058
private def cML_o0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 314, 333, 351, 368, 384, 399, 413, 426, 438, 449, 459, 468, 476, 483, 489, 494, 498, 501, 503]
private def rIL_o0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342, 361, 380, 400, 420, 441, 462, 484]
private theorem hMF_o0 : cFastB 43 43 20 179 43 43 = 504 := by decide +kernel
private theorem hsB_o0 : Nat.sqrt 504 = 22 := by decide +kernel
private theorem hML_o0 : buildCMid 43 43 20 179 (nmin (136 + 1) 43) 0 = cML_o0 := by decide +kernel
private theorem hRL_o0 : buildRInf 0 504 200 1 = rIL_o0 := by decide +kernel
private theorem hTS_o0 : triStatsFast 136 43 43 20 = (58212, 4562880, 1613178) := by decide +kernel
private theorem hTR_o0_0 : triRankChunk 100 43 43 20 80 57 0 = 582768 := by decide +kernel
private theorem hTR_o0_1 : triRankChunk 100 43 43 20 57 0 582768 = 1699968 := by decide +kernel
private theorem hTR_o0 : triRankFastB 100 136 43 43 20 = 1699968 := by
  apply triRankFastB_of_chunk
  rw [show 136 + 1 = 80 + 57 by decide, triRankChunk_add, Nat.zero_add, hTR_o0_0]
  exact hTR_o0_1
private theorem hPK_o0_0 : pluckerChunk 136 43 43 20 179 0 22 cML_o0 rIL_o0 504 40 182 0 0 = (704851, 2839688) := by decide +kernel
private theorem hPK_o0_1 : pluckerChunk 136 43 43 20 179 0 22 cML_o0 rIL_o0 504 40 142 704851 2839688 = (2716451, 32273455) := by decide +kernel
private theorem hPK_o0_2 : pluckerChunk 136 43 43 20 179 0 22 cML_o0 rIL_o0 504 40 102 2716451 32273455 = (4025645, 95506565) := by decide +kernel
private theorem hPK_o0_3 : pluckerChunk 136 43 43 20 179 0 22 cML_o0 rIL_o0 504 40 62 4025645 95506565 = (4536571, 138959116) := by decide +kernel
private theorem hPK_o0_4 : pluckerChunk 136 43 43 20 179 0 22 cML_o0 rIL_o0 504 40 22 4536571 138959116 = (4562766, 141981402) := by decide +kernel
private theorem hPK_o0_5 : pluckerChunk 136 43 43 20 179 0 22 cML_o0 rIL_o0 504 22 0 4562766 141981402 = (4562766, 141981402) := by decide +kernel
private theorem hPK_o0 : pluckerUGFast 136 43 43 20 179 0 = (4562766, 141981402) := by
  apply pluckerUGFast_of_chunk hMF_o0 hsB_o0 hML_o0 hRL_o0
  rw [show 43 + 179 = 40 + 182 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_0]
  rw [show 182 = 40 + 142 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_1]
  rw [show 142 = 40 + 102 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_2]
  rw [show 102 = 40 + 62 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_3]
  rw [show 62 = 40 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_4]
  exact hPK_o0_5
private theorem row_o0_ok : rowCheck win5.lo win5.hi 1 (win5.ones 0) = true := by
  change rowCheck 2101 2450 1 ⟨100, 136, 43, 43, 20, 0, 85058⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win5.o1: S=111, D=151, w=48, t=47, u=22, g=1, A=14332
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 390, 411, 431, 450, 468, 485, 501, 516, 530, 543, 555, 566, 576, 585, 593, 600, 606, 611, 615, 618]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597]
private theorem hMF_o1 : cFastB 48 47 22 199 47 48 = 620 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 620 = 24 := by decide +kernel
private theorem hML_o1 : buildCMid 48 47 22 199 (nmin (151 + 1) 47) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 620 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 151 48 47 22 = (79384, 6912353, 2453018) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 111 48 47 22 80 72 0 = 644112 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 111 48 47 22 72 0 644112 = 2568342 := by decide +kernel
private theorem hTR_o1 : triRankFastB 111 151 48 47 22 = 2568342 := by
  apply triRankFastB_of_chunk
  rw [show 151 + 1 = 80 + 72 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  exact hTR_o1_1
private theorem hPK_o1_0 : pluckerChunk 151 48 47 22 199 1 24 cML_o1 rIL_o1 620 40 207 0 0 = (788151, 3958785) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 151 48 47 22 199 1 24 cML_o1 rIL_o1 620 40 167 788151 3958785 = (3524076, 42369010) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 151 48 47 22 199 1 24 cML_o1 rIL_o1 620 40 127 3524076 42369010 = (5518119, 133706678) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 151 48 47 22 199 1 24 cML_o1 rIL_o1 620 40 87 5518119 133706678 = (6521374, 217918465) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 151 48 47 22 199 1 24 cML_o1 rIL_o1 620 40 47 6521374 217918465 = (6692011, 237812803) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 151 48 47 22 199 1 24 cML_o1 rIL_o1 620 40 7 6692011 237812803 = (6692011, 237812803) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 151 48 47 22 199 1 24 cML_o1 rIL_o1 620 7 0 6692011 237812803 = (6692011, 237812803) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 151 48 47 22 199 1 = (6692011, 237812803) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 48 + 199 = 40 + 207 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 207 = 40 + 167 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 167 = 40 + 127 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 127 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win5.lo win5.hi 1 (win5.ones 1) = true := by
  change rowCheck 2101 2450 1 ⟨111, 151, 48, 47, 22, 1, 14332⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win5.o2: S=123, D=168, w=52, t=52, u=23, g=2, A=9053
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 467, 489, 510, 530, 549, 567, 584, 600, 615, 629, 642, 654, 665, 675, 684, 692, 699, 705, 710, 714, 717, 719]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693]
private theorem hMF_o2 : cFastB 52 52 23 220 52 52 = 720 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 720 = 26 := by decide +kernel
private theorem hML_o2 : buildCMid 52 52 23 220 (nmin (168 + 1) 52) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 720 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 168 52 52 23 = (102960, 9942900, 3443660) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 123 52 52 23 80 89 0 = 644640 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 123 52 52 23 80 9 644640 = 3665289 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 123 52 52 23 9 0 3665289 = 3684594 := by decide +kernel
private theorem hTR_o2 : triRankFastB 123 168 52 52 23 = 3684594 := by
  apply triRankFastB_of_chunk
  rw [show 168 + 1 = 80 + 89 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 89 = 80 + 9 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 168 52 52 23 220 2 26 cML_o2 rIL_o2 720 40 232 0 0 = (883351, 5315560) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 168 52 52 23 220 2 26 cML_o2 rIL_o2 720 40 192 883351 5315560 = (4374246, 54404420) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 168 52 52 23 220 2 26 cML_o2 rIL_o2 720 40 152 4374246 54404420 = (7176313, 178371512) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 168 52 52 23 220 2 26 cML_o2 rIL_o2 720 40 112 7176313 178371512 = (8829553, 315637952) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 168 52 52 23 220 2 26 cML_o2 rIL_o2 720 40 72 8829553 315637952 = (9373394, 380356537) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 168 52 52 23 220 2 26 cML_o2 rIL_o2 720 40 32 9373394 380356537 = (9387478, 382475930) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 168 52 52 23 220 2 26 cML_o2 rIL_o2 720 32 0 9387478 382475930 = (9387478, 382475930) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 168 52 52 23 220 2 = (9387478, 382475930) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 52 + 220 = 40 + 232 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 232 = 40 + 192 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 192 = 40 + 152 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 152 = 40 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 112 = 40 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 72 = 40 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  exact hPK_o2_6
private theorem row_o2_ok : rowCheck win5.lo win5.hi 1 (win5.ones 2) = true := by
  change rowCheck 2101 2450 1 ⟨123, 168, 52, 52, 23, 2, 9053⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win5.o3: S=131, D=178, w=57, t=57, u=25, g=3, A=6172
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 533, 558, 582, 605, 627, 648, 668, 687, 705, 722, 738, 753, 767, 780, 792, 803, 813, 822, 830, 837, 843, 848, 852, 855, 857]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852]
private theorem hMF_o3 : cFastB 57 57 25 235 57 57 = 858 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 858 = 29 := by decide +kernel
private theorem hML_o3 : buildCMid 57 57 25 235 (nmin (178 + 1) 57) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 858 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 178 57 57 25 = (129129, 13269542, 4728022) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 131 57 57 25 80 99 0 = 756616 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 131 57 57 25 80 19 756616 = 4768284 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 131 57 57 25 19 0 4768284 = 4924559 := by decide +kernel
private theorem hTR_o3 : triRankFastB 131 178 57 57 25 = 4924559 := by
  apply triRankFastB_of_chunk
  rw [show 178 + 1 = 80 + 99 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 99 = 80 + 19 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 178 57 57 25 235 3 29 cML_o3 rIL_o3 858 40 252 0 0 = (936901, 6572312) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 178 57 57 25 235 3 29 cML_o3 rIL_o3 858 40 212 936901 6572312 = (5138017, 64794612) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 178 57 57 25 235 3 29 cML_o3 rIL_o3 858 40 172 5138017 64794612 = (8839200, 218091373) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 178 57 57 25 235 3 29 cML_o3 rIL_o3 858 40 132 8839200 218091373 = (11179040, 405667553) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 178 57 57 25 235 3 29 cML_o3 rIL_o3 858 40 92 11179040 405667553 = (12161639, 521088056) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 178 57 57 25 235 3 29 cML_o3 rIL_o3 858 40 52 12161639 521088056 = (12249447, 534206034) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 178 57 57 25 235 3 29 cML_o3 rIL_o3 858 40 12 12249447 534206034 = (12249447, 534206034) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 178 57 57 25 235 3 29 cML_o3 rIL_o3 858 12 0 12249447 534206034 = (12249447, 534206034) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 178 57 57 25 235 3 = (12249447, 534206034) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 57 + 235 = 40 + 252 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 252 = 40 + 212 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 212 = 40 + 172 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 172 = 40 + 132 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 132 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  exact hPK_o3_7
private theorem row_o3_ok : rowCheck win5.lo win5.hi 1 (win5.ones 3) = true := by
  change rowCheck 2101 2450 1 ⟨131, 178, 57, 57, 25, 3, 6172⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win5.o4: S=140, D=190, w=60, t=60, u=27, g=4, A=7514
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 601, 627, 652, 676, 699, 721, 742, 762, 781, 799, 816, 832, 847, 861, 874, 886, 897, 907, 916, 924, 931, 937, 942, 946, 949, 951]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931]
private theorem hMF_o4 : cFastB 60 60 27 250 60 60 = 952 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 952 = 30 := by decide +kernel
private theorem hML_o4 : buildCMid 60 60 27 250 (nmin (190 + 1) 60) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 952 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 190 60 60 27 = (153272, 16783046, 5925290) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 140 60 60 27 80 111 0 = 779068 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 140 60 60 27 80 31 779068 = 5629204 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 140 60 60 27 31 0 5629204 = 6269179 := by decide +kernel
private theorem hTR_o4 : triRankFastB 140 190 60 60 27 = 6269179 := by
  apply triRankFastB_of_chunk
  rw [show 190 + 1 = 80 + 111 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 111 = 80 + 31 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 190 60 60 27 250 4 30 cML_o4 rIL_o4 952 40 270 0 0 = (1002351, 8031042) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 190 60 60 27 250 4 30 cML_o4 rIL_o4 952 40 230 1002351 8031042 = (5826959, 76840724) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 190 60 60 27 250 4 30 cML_o4 rIL_o4 952 40 190 5826959 76840724 = (10372831, 261227511) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 190 60 60 27 250 4 30 cML_o4 rIL_o4 952 40 150 10372831 261227511 = (13414351, 502424271) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 190 60 60 27 250 4 30 cML_o4 rIL_o4 952 40 110 13414351 502424271 = (14934742, 681070155) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 190 60 60 27 250 4 30 cML_o4 rIL_o4 952 40 70 14934742 681070155 = (15209332, 722582215) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 190 60 60 27 250 4 30 cML_o4 rIL_o4 952 40 30 15209332 722582215 = (15209332, 722582215) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 190 60 60 27 250 4 30 cML_o4 rIL_o4 952 30 0 15209332 722582215 = (15209332, 722582215) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 190 60 60 27 250 4 = (15209332, 722582215) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 60 + 250 = 40 + 270 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 270 = 40 + 230 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 230 = 40 + 190 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 190 = 40 + 150 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 150 = 40 + 110 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 110 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  exact hPK_o4_7
private theorem row_o4_ok : rowCheck win5.lo win5.hi 1 (win5.ones 4) = true := by
  change rowCheck 2101 2450 1 ⟨140, 190, 60, 60, 27, 4, 7514⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win5.o5: S=145, D=198, w=63, t=63, u=29, g=5, A=41887
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 644, 672, 699, 725, 750, 774, 797, 819, 840, 860, 879, 897, 914, 930, 945, 959, 972, 984, 995, 1005, 1014, 1022, 1029, 1035, 1040, 1044, 1047, 1049]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044]
private theorem hMF_o5 : cFastB 63 63 29 261 63 63 = 1050 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1050 = 32 := by decide +kernel
private theorem hML_o5 : buildCMid 63 63 29 261 (nmin (198 + 1) 63) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1050 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 198 63 63 29 = (175875, 20088775, 7151575) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 145 63 63 29 80 119 0 = 799413 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 145 63 63 29 80 39 799413 = 6155094 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 145 63 63 29 39 0 6155094 = 7376844 := by decide +kernel
private theorem hTR_o5 : triRankFastB 145 198 63 63 29 = 7376844 := by
  apply triRankFastB_of_chunk
  rw [show 198 + 1 = 80 + 119 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 119 = 80 + 39 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 198 63 63 29 261 5 32 cML_o5 rIL_o5 1050 40 284 0 0 = (1044001, 9407116) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 198 63 63 29 261 5 32 cML_o5 rIL_o5 1050 40 244 1044001 9407116 = (6363757, 87667485) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 198 63 63 29 261 5 32 cML_o5 rIL_o5 1050 40 204 6363757 87667485 = (11694720, 298985905) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 198 63 63 29 261 5 32 cML_o5 rIL_o5 1050 40 164 11694720 298985905 = (15375040, 586889885) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 198 63 63 29 261 5 32 cML_o5 rIL_o5 1050 40 124 15375040 586889885 = (17375510, 820640444) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 198 63 63 29 261 5 32 cML_o5 rIL_o5 1050 40 84 17375510 820640444 = (17877250, 896922718) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 198 63 63 29 261 5 32 cML_o5 rIL_o5 1050 40 44 17877250 896922718 = (17880158, 897465123) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 198 63 63 29 261 5 32 cML_o5 rIL_o5 1050 40 4 17880158 897465123 = (17880158, 897465123) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 198 63 63 29 261 5 32 cML_o5 rIL_o5 1050 4 0 17880158 897465123 = (17880158, 897465123) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 198 63 63 29 261 5 = (17880158, 897465123) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 63 + 261 = 40 + 284 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 284 = 40 + 244 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 244 = 40 + 204 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 204 = 40 + 164 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 164 = 40 + 124 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 124 = 40 + 84 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 84 = 40 + 44 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 44 = 40 + 4 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  exact hPK_o5_8
private theorem row_o5_ok : rowCheck win5.lo win5.hi 1 (win5.ones 5) = true := by
  change rowCheck 2101 2450 1 ⟨145, 198, 63, 63, 29, 5, 41887⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win5.o6: S=155, D=211, w=68, t=68, u=30, g=6, A=9896
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 682, 713, 744, 774, 803, 831, 858, 884, 909, 933, 956, 978, 999, 1019, 1038, 1056, 1073, 1089, 1104, 1118, 1131, 1143, 1154, 1164, 1173, 1181, 1188, 1194, 1199, 1203, 1206, 1208]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197]
private theorem hMF_o6 : cFastB 68 68 30 279 68 68 = 1209 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1209 = 34 := by decide +kernel
private theorem hML_o6 : buildCMid 68 68 30 279 (nmin (211 + 1) 68) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1209 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 211 68 68 30 = (215202, 26237315, 9412158) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 155 68 68 30 80 132 0 = 885367 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 155 68 68 30 80 52 885367 = 7010251 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 155 68 68 30 52 0 7010251 = 9664394 := by decide +kernel
private theorem hTR_o6 : triRankFastB 155 211 68 68 30 = 9664394 := by
  apply triRankFastB_of_chunk
  rw [show 211 + 1 = 80 + 132 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 132 = 80 + 52 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 211 68 68 30 279 6 34 cML_o6 rIL_o6 1209 40 307 0 0 = (1115401, 11163185) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 211 68 68 30 279 6 34 cML_o6 rIL_o6 1209 40 267 1115401 11163185 = (7204234, 102236291) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 211 68 68 30 279 6 34 cML_o6 rIL_o6 1209 40 227 7204234 102236291 = (13982480, 353986569) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 211 68 68 30 279 6 34 cML_o6 rIL_o6 1209 40 187 13982480 353986569 = (18889820, 722691229) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 211 68 68 30 279 6 34 cML_o6 rIL_o6 1209 40 147 18889820 722691229 = (21862760, 1062283889) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 211 68 68 30 279 6 34 cML_o6 rIL_o6 1209 40 107 21862760 1062283889 = (22967684, 1229372435) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 211 68 68 30 279 6 34 cML_o6 rIL_o6 1209 40 67 22967684 1229372435 = (23036996, 1242129293) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 211 68 68 30 279 6 34 cML_o6 rIL_o6 1209 40 27 23036996 1242129293 = (23036996, 1242129293) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 211 68 68 30 279 6 34 cML_o6 rIL_o6 1209 27 0 23036996 1242129293 = (23036996, 1242129293) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 211 68 68 30 279 6 = (23036996, 1242129293) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 68 + 279 = 40 + 307 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 307 = 40 + 267 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 267 = 40 + 227 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 227 = 40 + 187 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 187 = 40 + 147 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 147 = 40 + 107 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 107 = 40 + 67 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 67 = 40 + 27 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  exact hPK_o6_8
private theorem row_o6_ok : rowCheck win5.lo win5.hi 1 (win5.ones 6) = true := by
  change rowCheck 2101 2450 1 ⟨155, 211, 68, 68, 30, 6, 9896⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win5.o7: S=165, D=225, w=71, t=71, u=31, g=7, A=9359
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 624, 656, 688, 720, 752, 784, 816, 847, 877, 906, 934, 961, 987, 1012, 1036, 1059, 1081, 1102, 1122, 1141, 1159, 1176, 1192, 1207, 1221, 1234, 1246, 1257, 1267, 1276, 1284, 1291, 1297, 1302, 1306, 1309, 1311]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285]
private theorem hMF_o7 : cFastB 71 71 31 296 71 71 = 1312 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1312 = 36 := by decide +kernel
private theorem hML_o7 : buildCMid 71 71 31 296 (nmin (225 + 1) 71) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1312 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 225 71 71 31 = (249936, 32406400, 11411840) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 165 71 71 31 80 146 0 = 865085 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 165 71 71 31 80 66 865085 = 7218101 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 165 71 71 31 66 0 7218101 = 11961131 := by decide +kernel
private theorem hTR_o7 : triRankFastB 165 225 71 71 31 = 11961131 := by
  apply triRankFastB_of_chunk
  rw [show 225 + 1 = 80 + 146 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 146 = 80 + 66 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  exact hTR_o7_2
private theorem hPK_o7_0 : pluckerChunk 225 71 71 31 296 7 36 cML_o7 rIL_o7 1312 40 327 0 0 = (1192751, 13127343) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 225 71 71 31 296 7 36 cML_o7 rIL_o7 1312 40 287 1192751 13127343 = (7938172, 118380663) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 225 71 71 31 296 7 36 cML_o7 rIL_o7 1312 40 247 7938172 118380663 = (15995976, 411745133) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 225 71 71 31 296 7 36 cML_o7 rIL_o7 1312 40 207 15995976 411745133 = (22042411, 859737155) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 225 71 71 31 296 7 36 cML_o7 rIL_o7 1312 40 167 22042411 859737155 = (25989651, 1307578275) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 225 71 71 31 296 7 36 cML_o7 rIL_o7 1312 40 127 25989651 1307578275 = (27850512, 1589543021) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 225 71 71 31 296 7 36 cML_o7 rIL_o7 1312 40 87 27850512 1589543021 = (28142694, 1643787747) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 225 71 71 31 296 7 36 cML_o7 rIL_o7 1312 40 47 28142694 1643787747 = (28142694, 1643787747) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 225 71 71 31 296 7 36 cML_o7 rIL_o7 1312 40 7 28142694 1643787747 = (28142694, 1643787747) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 225 71 71 31 296 7 36 cML_o7 rIL_o7 1312 7 0 28142694 1643787747 = (28142694, 1643787747) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 225 71 71 31 296 7 = (28142694, 1643787747) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 71 + 296 = 40 + 327 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 327 = 40 + 287 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 287 = 40 + 247 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 247 = 40 + 207 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 207 = 40 + 167 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 167 = 40 + 127 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 127 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  exact hPK_o7_9
private theorem row_o7_ok : rowCheck win5.lo win5.hi 1 (win5.ones 7) = true := by
  change rowCheck 2101 2450 1 ⟨165, 225, 71, 71, 31, 7, 9359⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win5.o8: S=173, D=235, w=75, t=74, u=32, g=8, A=13888
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 726, 759, 792, 825, 858, 891, 924, 956, 987, 1017, 1046, 1074, 1101, 1127, 1152, 1176, 1199, 1221, 1242, 1262, 1281, 1299, 1316, 1332, 1347, 1361, 1374, 1386, 1397, 1407, 1416, 1424, 1431, 1437, 1442, 1446, 1449]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413]
private theorem hMF_o8 : cFastB 75 74 32 310 74 75 = 1451 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1451 = 38 := by decide +kernel
private theorem hML_o8 : buildCMid 75 74 32 310 (nmin (235 + 1) 74) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1451 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 235 75 74 32 = (288061, 39062401, 13854195) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 173 75 74 32 80 156 0 = 947602 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 173 75 74 32 80 76 947602 = 7790690 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 173 75 74 32 76 0 7790690 = 14500042 := by decide +kernel
private theorem hTR_o8 : triRankFastB 173 235 75 74 32 = 14500042 := by
  apply triRankFastB_of_chunk
  rw [show 235 + 1 = 80 + 156 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 156 = 80 + 76 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  exact hTR_o8_2
private theorem hPK_o8_0 : pluckerChunk 235 75 74 32 310 8 38 cML_o8 rIL_o8 1451 40 345 0 0 = (1246301, 14961245) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 235 75 74 32 310 8 38 cML_o8 rIL_o8 1451 40 305 1246301 14961245 = (8500717, 132946262) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 235 75 74 32 310 8 38 cML_o8 rIL_o8 1451 40 265 8500717 132946262 = (17971237, 463969811) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 235 75 74 32 310 8 38 cML_o8 rIL_o8 1451 40 225 17971237 463969811 = (25255915, 988114691) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 235 75 74 32 310 8 38 cML_o8 rIL_o8 1451 40 185 25255915 988114691 = (30219175, 1541266611) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 235 75 74 32 310 8 38 cML_o8 rIL_o8 1451 40 145 30219175 1541266611 = (32862605, 1938021224) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 235 75 74 32 310 8 38 cML_o8 rIL_o8 1451 40 105 32862605 1938021224 = (33510865, 2058590856) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 235 75 74 32 310 8 38 cML_o8 rIL_o8 1451 40 65 33510865 2058590856 = (33515429, 2059603474) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 235 75 74 32 310 8 38 cML_o8 rIL_o8 1451 40 25 33515429 2059603474 = (33515429, 2059603474) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 235 75 74 32 310 8 38 cML_o8 rIL_o8 1451 25 0 33515429 2059603474 = (33515429, 2059603474) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 235 75 74 32 310 8 = (33515429, 2059603474) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 75 + 310 = 40 + 345 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 345 = 40 + 305 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 305 = 40 + 265 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 265 = 40 + 225 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 225 = 40 + 185 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 185 = 40 + 145 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 145 = 40 + 105 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 105 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  exact hPK_o8_9
private theorem row_o8_ok : rowCheck win5.lo win5.hi 1 (win5.ones 8) = true := by
  change rowCheck 2101 2450 1 ⟨173, 235, 75, 74, 32, 8, 13888⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win5.o9: S=159, D=219, w=73, t=72, u=32, g=1, A=797
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 726, 759, 792, 825, 858, 890, 921, 951, 980, 1008, 1035, 1061, 1086, 1110, 1133, 1155, 1176, 1196, 1215, 1233, 1250, 1266, 1281, 1295, 1308, 1320, 1331, 1341, 1350, 1358, 1365, 1371, 1376, 1380, 1383]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222, 1257, 1293, 1329, 1366]
private theorem hMF_o9 : cFastB 73 72 32 292 72 73 = 1385 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1385 = 37 := by decide +kernel
private theorem hML_o9 : buildCMid 73 72 32 292 (nmin (219 + 1) 72) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1385 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 219 73 72 32 = (254184, 32304678, 11914292) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 159 73 72 32 80 140 0 = 943633 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 159 73 72 32 80 60 943633 = 7622498 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 159 73 72 32 60 0 7622498 = 11454347 := by decide +kernel
private theorem hTR_o9 : triRankFastB 159 219 73 72 32 = 11454347 := by
  apply triRankFastB_of_chunk
  rw [show 219 + 1 = 80 + 140 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 140 = 80 + 60 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 219 73 72 32 292 1 37 cML_o9 rIL_o9 1385 40 325 0 0 = (1192751, 5970837) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 219 73 72 32 292 1 37 cML_o9 rIL_o9 1385 40 285 1192751 5970837 = (8046139, 69283523) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 219 73 72 32 292 1 37 cML_o9 rIL_o9 1385 40 245 8046139 69283523 = (16852979, 283328390) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 219 73 72 32 292 1 37 cML_o9 rIL_o9 1385 40 205 16852979 283328390 = (23759112, 680950914) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 219 73 72 32 292 1 37 cML_o9 rIL_o9 1385 40 165 23759112 680950914 = (28456172, 1135491774) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 219 73 72 32 292 1 37 cML_o9 rIL_o9 1385 40 125 28456172 1135491774 = (30944558, 1471622831) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 219 73 72 32 292 1 37 cML_o9 rIL_o9 1385 40 85 30944558 1471622831 = (31567968, 1577877369) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 219 73 72 32 292 1 37 cML_o9 rIL_o9 1385 40 45 31567968 1577877369 = (31573133, 1578938653) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 219 73 72 32 292 1 37 cML_o9 rIL_o9 1385 40 5 31573133 1578938653 = (31573133, 1578938653) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 219 73 72 32 292 1 37 cML_o9 rIL_o9 1385 5 0 31573133 1578938653 = (31573133, 1578938653) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 219 73 72 32 292 1 = (31573133, 1578938653) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 73 + 292 = 40 + 325 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 325 = 40 + 285 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 285 = 40 + 245 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 245 = 40 + 205 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 205 = 40 + 165 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 165 = 40 + 125 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 125 = 40 + 85 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 85 = 40 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  rw [show 45 = 40 + 5 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_8]
  exact hPK_o9_9
private theorem row_o9_ok : rowCheck win5.lo win5.hi 1 (win5.ones 9) = true := by
  change rowCheck 2101 2450 1 ⟨159, 219, 73, 72, 32, 1, 797⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win5.h0: S=44, D=60, w=18, t=18, u=8, g=1, A=85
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
private theorem row_h0_ok : rowCheck win5.lo win5.hi 2 (win5.h0) = true := by
  change rowCheck 2101 2450 2 ⟨44, 60, 18, 18, 8, 1, 85⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win5.h1: S=128, D=174, w=55, t=55, u=25, g=21, A=197
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 506, 530, 553, 575, 596, 616, 635, 653, 670, 686, 701, 715, 728, 740, 751, 761, 770, 778, 785, 791, 796, 800, 803, 805]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 396, 429, 463, 497, 532, 567, 603, 639, 676, 713, 751, 789]
private theorem hMF_h1 : cFastB 55 55 25 229 55 55 = 806 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 806 = 28 := by decide +kernel
private theorem hML_h1 : buildCMid 55 55 25 229 (nmin (174 + 1) 55) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 21 806 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 174 55 55 25 = (118885, 11922755, 4214145) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 128 55 55 25 80 95 0 = 720106 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 128 55 55 25 80 15 720106 = 4358037 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 128 55 55 25 15 0 4358037 = 4437937 := by decide +kernel
private theorem hTR_h1 : triRankFastB 128 174 55 55 25 = 4437937 := by
  apply triRankFastB_of_chunk
  rw [show 174 + 1 = 80 + 95 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  rw [show 95 = 80 + 15 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_1]
  exact hTR_h1_2
private theorem hPK_h1_0 : pluckerChunk 174 55 55 25 229 21 28 cML_h1 rIL_h1 806 40 244 0 0 = (806001, 20167572) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 174 55 55 25 229 21 28 cML_h1 rIL_h1 806 40 204 806001 20167572 = (4100578, 136888765) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 174 55 55 25 229 21 28 cML_h1 rIL_h1 806 40 164 4100578 136888765 = (6525418, 309007985) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 174 55 55 25 229 21 28 cML_h1 rIL_h1 806 40 124 6525418 309007985 = (7660808, 433330979) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 174 55 55 25 229 21 28 cML_h1 rIL_h1 806 40 84 7660808 433330979 = (7780438, 450411929) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 174 55 55 25 229 21 28 cML_h1 rIL_h1 806 40 44 7780438 450411929 = (7780438, 450411929) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 174 55 55 25 229 21 28 cML_h1 rIL_h1 806 40 4 7780438 450411929 = (7780438, 450411929) := by decide +kernel
private theorem hPK_h1_7 : pluckerChunk 174 55 55 25 229 21 28 cML_h1 rIL_h1 806 4 0 7780438 450411929 = (7780438, 450411929) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 174 55 55 25 229 21 = (7780438, 450411929) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 55 + 229 = 40 + 244 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 244 = 40 + 204 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 204 = 40 + 164 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 164 = 40 + 124 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 124 = 40 + 84 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 84 = 40 + 44 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  rw [show 44 = 40 + 4 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_6]
  exact hPK_h1_7
private theorem row_h1_ok : rowCheck win5.lo win5.hi 2 (win5.h1) = true := by
  change rowCheck 2101 2450 2 ⟨128, 174, 55, 55, 25, 21, 197⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win5_ok : windowCheck win5 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
