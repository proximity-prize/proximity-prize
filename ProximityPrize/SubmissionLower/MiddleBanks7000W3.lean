import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win3.o0: S=102, D=139, w=43, t=43, u=20, g=0, A=7771
private def cML_o0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 314, 333, 351, 368, 384, 399, 413, 426, 438, 449, 459, 468, 476, 483, 489, 494, 498, 501, 503]
private def rIL_o0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342, 361, 380, 400, 420, 441, 462, 484]
private theorem hMF_o0 : cFastB 43 43 20 182 43 43 = 504 := by decide +kernel
private theorem hsB_o0 : Nat.sqrt 504 = 22 := by decide +kernel
private theorem hML_o0 : buildCMid 43 43 20 182 (nmin (139 + 1) 43) 0 = cML_o0 := by decide +kernel
private theorem hRL_o0 : buildRInf 0 504 200 1 = rIL_o0 := by decide +kernel
private theorem hTS_o0 : triStatsFast 139 43 43 20 = (59724, 4771536, 1656186) := by decide +kernel
private theorem hTR_o0_0 : triRankChunk 102 43 43 20 80 60 0 = 561123 := by decide +kernel
private theorem hTR_o0_1 : triRankChunk 102 43 43 20 60 0 561123 = 1780635 := by decide +kernel
private theorem hTR_o0 : triRankFastB 102 139 43 43 20 = 1780635 := by
  apply triRankFastB_of_chunk
  rw [show 139 + 1 = 80 + 60 by decide, triRankChunk_add, Nat.zero_add, hTR_o0_0]
  exact hTR_o0_1
private theorem hPK_o0_0 : pluckerChunk 139 43 43 20 182 0 22 cML_o0 rIL_o0 504 40 185 0 0 = (722701, 2910605) := by decide +kernel
private theorem hPK_o0_1 : pluckerChunk 139 43 43 20 182 0 22 cML_o0 rIL_o0 504 40 145 722701 2910605 = (2794403, 33255448) := by decide +kernel
private theorem hPK_o0_2 : pluckerChunk 139 43 43 20 182 0 22 cML_o0 rIL_o0 504 40 105 2794403 33255448 = (4164077, 99546416) := by decide +kernel
private theorem hPK_o0_3 : pluckerChunk 139 43 43 20 182 0 22 cML_o0 rIL_o0 504 40 65 4164077 99546416 = (4732237, 148126009) := by decide +kernel
private theorem hPK_o0_4 : pluckerChunk 139 43 43 20 182 0 22 cML_o0 rIL_o0 504 40 25 4732237 148126009 = (4771419, 152670900) := by decide +kernel
private theorem hPK_o0_5 : pluckerChunk 139 43 43 20 182 0 22 cML_o0 rIL_o0 504 25 0 4771419 152670900 = (4771419, 152670900) := by decide +kernel
private theorem hPK_o0 : pluckerUGFast 139 43 43 20 182 0 = (4771419, 152670900) := by
  apply pluckerUGFast_of_chunk hMF_o0 hsB_o0 hML_o0 hRL_o0
  rw [show 43 + 182 = 40 + 185 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_0]
  rw [show 185 = 40 + 145 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_1]
  rw [show 145 = 40 + 105 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_2]
  rw [show 105 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_3]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_4]
  exact hPK_o0_5
private theorem row_o0_ok : rowCheck win3.lo win3.hi 1 (win3.ones 0) = true := by
  change rowCheck 1501 1750 1 ⟨102, 139, 43, 43, 20, 0, 7771⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win3.o1: S=108, D=147, w=46, t=46, u=21, g=1, A=24166
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 362, 382, 401, 419, 436, 452, 467, 481, 494, 506, 517, 527, 536, 544, 551, 557, 562, 566, 569, 571]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549]
private theorem hMF_o1 : cFastB 46 46 21 193 46 46 = 572 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 572 = 23 := by decide +kernel
private theorem hML_o1 : buildCMid 46 46 21 193 (nmin (147 + 1) 46) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 572 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 147 46 46 21 = (71500, 6049901, 2118677) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 108 46 46 21 80 68 0 = 605896 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 108 46 46 21 68 0 605896 = 2255154 := by decide +kernel
private theorem hTR_o1 : triRankFastB 108 147 46 46 21 = 2255154 := by
  apply triRankFastB_of_chunk
  rw [show 147 + 1 = 80 + 68 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  exact hTR_o1_1
private theorem hPK_o1_0 : pluckerChunk 147 46 46 21 193 1 23 cML_o1 rIL_o1 572 40 199 0 0 = (764351, 3840429) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 147 46 46 21 193 1 23 cML_o1 rIL_o1 572 40 159 764351 3840429 = (3228503, 40556443) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 147 46 46 21 193 1 23 cML_o1 rIL_o1 572 40 119 3228503 40556443 = (4947346, 122934085) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 147 46 46 21 193 1 23 cML_o1 rIL_o1 572 40 79 4947346 122934085 = (5752626, 191966062) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 147 46 46 21 193 1 23 cML_o1 rIL_o1 572 40 39 5752626 191966062 = (5852041, 203630916) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 147 46 46 21 193 1 23 cML_o1 rIL_o1 572 39 0 5852041 203630916 = (5852041, 203630916) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 147 46 46 21 193 1 = (5852041, 203630916) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 46 + 193 = 40 + 199 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 199 = 40 + 159 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 159 = 40 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 119 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  exact hPK_o1_5
private theorem row_o1_ok : rowCheck win3.lo win3.hi 1 (win3.ones 1) = true := by
  change rowCheck 1501 1750 1 ⟨108, 147, 46, 46, 21, 1, 24166⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win3.o2: S=114, D=155, w=49, t=49, u=23, g=2, A=24112
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 395, 417, 438, 458, 477, 495, 512, 528, 543, 557, 570, 582, 593, 603, 612, 620, 627, 633, 638, 642, 645, 647]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641]
private theorem hMF_o2 : cFastB 49 49 23 204 49 49 = 648 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 648 = 25 := by decide +kernel
private theorem hML_o2 : buildCMid 49 49 23 204 (nmin (155 + 1) 49) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 648 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 155 49 49 23 = (85212, 7612596, 2694820) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 114 49 49 23 80 76 0 = 654962 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 114 49 49 23 76 0 654962 = 2834619 := by decide +kernel
private theorem hTR_o2 : triRankFastB 114 155 49 49 23 = 2834619 := by
  apply triRankFastB_of_chunk
  rw [show 155 + 1 = 80 + 76 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  exact hTR_o2_1
private theorem hPK_o2_0 : pluckerChunk 155 49 49 23 204 2 25 cML_o2 rIL_o2 648 40 213 0 0 = (806001, 4853553) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 155 49 49 23 204 2 25 cML_o2 rIL_o2 648 40 173 806001 4853553 = (3703598, 48591299) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 155 49 49 23 204 2 25 cML_o2 rIL_o2 648 40 133 3703598 48591299 = (5843852, 149547250) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 155 49 49 23 204 2 25 cML_o2 rIL_o2 648 40 93 5843852 149547250 = (6948267, 243926204) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 155 49 49 23 204 2 25 cML_o2 rIL_o2 648 40 53 6948267 243926204 = (7157407, 268735430) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 155 49 49 23 204 2 25 cML_o2 rIL_o2 648 40 13 7157407 268735430 = (7157407, 268735430) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 155 49 49 23 204 2 25 cML_o2 rIL_o2 648 13 0 7157407 268735430 = (7157407, 268735430) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 155 49 49 23 204 2 = (7157407, 268735430) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 49 + 204 = 40 + 213 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 213 = 40 + 173 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 173 = 40 + 133 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 133 = 40 + 93 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 93 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  exact hPK_o2_6
private theorem row_o2_ok : rowCheck win3.lo win3.hi 1 (win3.ones 2) = true := by
  change rowCheck 1501 1750 1 ⟨114, 155, 49, 49, 23, 2, 24112⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win3.o3: S=124, D=168, w=53, t=53, u=23, g=3, A=4875
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 468, 491, 513, 534, 554, 573, 591, 608, 624, 639, 653, 666, 678, 689, 699, 708, 716, 723, 729, 734, 738, 741, 743]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738]
private theorem hMF_o3 : cFastB 53 53 23 221 53 53 = 744 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 744 = 27 := by decide +kernel
private theorem hML_o3 : buildCMid 53 53 23 221 (nmin (168 + 1) 53) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 744 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 168 53 53 23 = (106020, 10262860, 3605840) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 124 53 53 23 80 89 0 = 700627 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 124 53 53 23 80 9 700627 = 3834591 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 124 53 53 23 9 0 3834591 = 3854061 := by decide +kernel
private theorem hTR_o3 : triRankFastB 124 168 53 53 23 = 3854061 := by
  apply triRankFastB_of_chunk
  rw [show 168 + 1 = 80 + 89 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 89 = 80 + 9 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 168 53 53 23 221 3 27 cML_o3 rIL_o3 744 40 234 0 0 = (877401, 6157422) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 168 53 53 23 221 3 27 cML_o3 rIL_o3 744 40 194 877401 6157422 = (4412231, 59619828) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 168 53 53 23 221 3 27 cML_o3 rIL_o3 744 40 154 4412231 59619828 = (7253275, 189091169) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 168 53 53 23 221 3 27 cML_o3 rIL_o3 744 40 114 7253275 189091169 = (8906875, 328558009) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 168 53 53 23 221 3 27 cML_o3 rIL_o3 744 40 74 8906875 328558009 = (9422944, 390554727) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 168 53 53 23 221 3 27 cML_o3 rIL_o3 744 40 34 9422944 390554727 = (9432898, 392068170) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 168 53 53 23 221 3 27 cML_o3 rIL_o3 744 34 0 9432898 392068170 = (9432898, 392068170) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 168 53 53 23 221 3 = (9432898, 392068170) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 53 + 221 = 40 + 234 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 234 = 40 + 194 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 194 = 40 + 154 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 154 = 40 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 114 = 40 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 74 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  exact hPK_o3_6
private theorem row_o3_ok : rowCheck win3.lo win3.hi 1 (win3.ones 3) = true := by
  change rowCheck 1501 1750 1 ⟨124, 168, 53, 53, 23, 3, 4875⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win3.o4: S=130, D=177, w=55, t=55, u=25, g=4, A=4525
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 506, 530, 553, 575, 596, 616, 635, 653, 670, 686, 701, 715, 728, 740, 751, 761, 770, 778, 785, 791, 796, 800, 803, 805]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782]
private theorem hMF_o4 : cFastB 55 55 25 232 55 55 = 806 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 806 = 28 := by decide +kernel
private theorem hML_o4 : buildCMid 55 55 25 232 (nmin (177 + 1) 55) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 806 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 177 55 55 25 = (121303, 12348323, 4302090) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 130 55 55 25 80 98 0 = 692798 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 130 55 55 25 80 18 692798 = 4468750 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 130 55 55 25 18 0 4468750 = 4602415 := by decide +kernel
private theorem hTR_o4 : triRankFastB 130 177 55 55 25 = 4602415 := by
  apply triRankFastB_of_chunk
  rw [show 177 + 1 = 80 + 98 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 98 = 80 + 18 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 177 55 55 25 232 4 28 cML_o4 rIL_o4 806 40 247 0 0 = (925001, 7414335) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 177 55 55 25 232 4 28 cML_o4 rIL_o4 806 40 207 925001 7414335 = (4893114, 69619728) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 177 55 55 25 232 4 28 cML_o4 rIL_o4 806 40 167 4893114 69619728 = (8232758, 221874069) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 177 55 55 25 232 4 28 cML_o4 rIL_o4 806 40 127 8232758 221874069 = (10286958, 395543529) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 177 55 55 25 232 4 28 cML_o4 rIL_o4 806 40 87 10286958 395543529 = (11074147, 491116678) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 177 55 55 25 232 4 28 cML_o4 rIL_o4 806 40 47 11074147 491116678 = (11119511, 498057766) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 177 55 55 25 232 4 28 cML_o4 rIL_o4 806 40 7 11119511 498057766 = (11119511, 498057766) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 177 55 55 25 232 4 28 cML_o4 rIL_o4 806 7 0 11119511 498057766 = (11119511, 498057766) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 177 55 55 25 232 4 = (11119511, 498057766) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 55 + 232 = 40 + 247 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 247 = 40 + 207 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 207 = 40 + 167 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 167 = 40 + 127 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 127 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  exact hPK_o4_7
private theorem row_o4_ok : rowCheck win3.lo win3.hi 1 (win3.ones 4) = true := by
  change rowCheck 1501 1750 1 ⟨130, 177, 55, 55, 25, 4, 4525⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win3.o5: S=132, D=180, w=57, t=57, u=26, g=5, A=22865
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 539, 564, 588, 611, 633, 654, 674, 693, 711, 728, 744, 759, 773, 786, 798, 809, 819, 828, 836, 843, 849, 854, 858, 861, 863]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855]
private theorem hMF_o5 : cFastB 57 57 26 237 57 57 = 864 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 864 = 29 := by decide +kernel
private theorem hML_o5 : buildCMid 57 57 26 237 (nmin (180 + 1) 57) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 864 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 180 57 57 26 = (131760, 13672944, 4842378) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 132 57 57 26 80 101 0 = 733260 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 132 57 57 26 80 21 733260 = 4840824 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 132 57 57 26 21 0 4840824 = 5048031 := by decide +kernel
private theorem hTR_o5 : triRankFastB 132 180 57 57 26 = 5048031 := by
  apply triRankFastB_of_chunk
  rw [show 180 + 1 = 80 + 101 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 101 = 80 + 21 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 180 57 57 26 237 5 29 cML_o5 rIL_o5 864 40 254 0 0 = (936901, 8446114) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 180 57 57 26 237 5 29 cML_o5 rIL_o5 864 40 214 936901 8446114 = (5144286, 76972496) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 180 57 57 26 237 5 29 cML_o5 rIL_o5 864 40 174 5144286 76972496 = (8795958, 243421471) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 180 57 57 26 237 5 29 cML_o5 rIL_o5 864 40 134 8795958 243421471 = (11070878, 435764911) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 180 57 57 26 237 5 29 cML_o5 rIL_o5 864 40 94 11070878 435764911 = (11981827, 546630119) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 180 57 57 26 237 5 29 cML_o5 rIL_o5 864 40 54 11981827 546630119 = (12046663, 556589344) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 180 57 57 26 237 5 29 cML_o5 rIL_o5 864 40 14 12046663 556589344 = (12046663, 556589344) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 180 57 57 26 237 5 29 cML_o5 rIL_o5 864 14 0 12046663 556589344 = (12046663, 556589344) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 180 57 57 26 237 5 = (12046663, 556589344) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 57 + 237 = 40 + 254 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 254 = 40 + 214 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 214 = 40 + 174 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 174 = 40 + 134 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 134 = 40 + 94 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 94 = 40 + 54 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 54 = 40 + 14 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  exact hPK_o5_7
private theorem row_o5_ok : rowCheck win3.lo win3.hi 1 (win3.ones 5) = true := by
  change rowCheck 1501 1750 1 ⟨132, 180, 57, 57, 26, 5, 22865⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win3.o6: S=141, D=192, w=60, t=60, u=27, g=6, A=5198
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 601, 627, 652, 676, 699, 721, 742, 762, 781, 799, 816, 832, 847, 861, 874, 886, 897, 907, 916, 924, 931, 937, 942, 946, 949, 951]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929]
private theorem hMF_o6 : cFastB 60 60 27 252 60 60 = 952 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 952 = 30 := by decide +kernel
private theorem hML_o6 : buildCMid 60 60 27 252 (nmin (192 + 1) 60) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 952 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 192 60 60 27 = (155176, 17147662, 6000806) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 141 60 60 27 80 113 0 = 749546 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 141 60 60 27 80 33 749546 = 5613008 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 141 60 60 27 33 0 5613008 = 6374923 := by decide +kernel
private theorem hTR_o6 : triRankFastB 141 192 60 60 27 = 6374923 := by
  apply triRankFastB_of_chunk
  rw [show 192 + 1 = 80 + 113 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 113 = 80 + 33 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 192 60 60 27 252 6 30 cML_o6 rIL_o6 952 40 272 0 0 = (1002351, 10035744) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 192 60 60 27 252 6 30 cML_o6 rIL_o6 952 40 232 1002351 10035744 = (5813980, 90050240) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 192 60 60 27 252 6 30 cML_o6 rIL_o6 952 40 192 5813980 90050240 = (10281385, 289348757) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 192 60 60 27 252 6 30 cML_o6 rIL_o6 952 40 152 10281385 289348757 = (13235705, 536489317) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 192 60 60 27 252 6 30 cML_o6 rIL_o6 952 40 112 13235705 536489317 = (14669100, 711092749) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 192 60 60 27 252 6 30 cML_o6 rIL_o6 952 40 72 14669100 711092749 = (14894127, 746020402) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 192 60 60 27 252 6 30 cML_o6 rIL_o6 952 40 32 14894127 746020402 = (14894127, 746020402) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 192 60 60 27 252 6 30 cML_o6 rIL_o6 952 32 0 14894127 746020402 = (14894127, 746020402) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 192 60 60 27 252 6 = (14894127, 746020402) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 60 + 252 = 40 + 272 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 272 = 40 + 232 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 232 = 40 + 192 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 192 = 40 + 152 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 152 = 40 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 112 = 40 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 72 = 40 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  exact hPK_o6_7
private theorem row_o6_ok : rowCheck win3.lo win3.hi 1 (win3.ones 6) = true := by
  change rowCheck 1501 1750 1 ⟨141, 192, 60, 60, 27, 6, 5198⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win3.o7: S=146, D=198, w=63, t=63, u=28, g=7, A=4959
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 609, 638, 666, 693, 719, 744, 768, 791, 813, 834, 854, 873, 891, 908, 924, 939, 953, 966, 978, 989, 999, 1008, 1016, 1023, 1029, 1034, 1038, 1041, 1043]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038]
private theorem hMF_o7 : cFastB 63 63 28 261 63 63 = 1044 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1044 = 32 := by decide +kernel
private theorem hML_o7 : buildCMid 63 63 28 261 (nmin (198 + 1) 63) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1044 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 198 63 63 28 = (174870, 19973460, 7090790) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 146 63 63 28 80 119 0 = 825798 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 146 63 63 28 80 39 825798 = 6227437 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 146 63 63 28 39 0 6227437 = 7454647 := by decide +kernel
private theorem hTR_o7 : triRankFastB 146 198 63 63 28 = 7454647 := by
  apply triRankFastB_of_chunk
  rw [show 198 + 1 = 80 + 119 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 119 = 80 + 39 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  exact hTR_o7_2
private theorem hPK_o7_0 : pluckerChunk 198 63 63 28 261 7 32 cML_o7 rIL_o7 1044 40 284 0 0 = (1032101, 11364540) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 198 63 63 28 261 7 32 cML_o7 rIL_o7 1044 40 244 1032101 11364540 = (6254390, 100262586) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 198 63 63 28 261 7 32 cML_o7 rIL_o7 1044 40 204 6254390 100262586 = (11390148, 323988775) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 198 63 63 28 261 7 32 cML_o7 rIL_o7 1044 40 164 11390148 323988775 = (14872348, 611311775) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 198 63 63 28 261 7 32 cML_o7 rIL_o7 1044 40 124 14872348 611311775 = (16684558, 830661353) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 198 63 63 28 261 7 32 cML_o7 rIL_o7 1044 40 84 16684558 830661353 = (17062438, 889491999) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 198 63 63 28 261 7 32 cML_o7 rIL_o7 1044 40 44 17062438 889491999 = (17062606, 889524435) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 198 63 63 28 261 7 32 cML_o7 rIL_o7 1044 40 4 17062606 889524435 = (17062606, 889524435) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 198 63 63 28 261 7 32 cML_o7 rIL_o7 1044 4 0 17062606 889524435 = (17062606, 889524435) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 198 63 63 28 261 7 = (17062606, 889524435) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 63 + 261 = 40 + 284 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 284 = 40 + 244 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 244 = 40 + 204 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 204 = 40 + 164 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 164 = 40 + 124 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 124 = 40 + 84 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 84 = 40 + 44 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 44 = 40 + 4 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  exact hPK_o7_8
private theorem row_o7_ok : rowCheck win3.lo win3.hi 1 (win3.ones 7) = true := by
  change rowCheck 1501 1750 1 ⟨146, 198, 63, 63, 28, 7, 4959⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win3.o8: S=151, D=206, w=65, t=65, u=29, g=8, A=5387
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 675, 704, 732, 759, 785, 810, 834, 857, 879, 900, 920, 939, 957, 974, 990, 1005, 1019, 1032, 1044, 1055, 1065, 1074, 1082, 1089, 1095, 1100, 1104, 1107, 1109]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082]
private theorem hMF_o8 : cFastB 65 65 29 271 65 65 = 1110 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1110 = 33 := by decide +kernel
private theorem hML_o8 : buildCMid 65 65 29 271 (nmin (206 + 1) 65) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1110 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 206 65 65 29 = (193695, 22993280, 8109590) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 151 65 65 29 80 127 0 = 806149 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 151 65 65 29 80 47 806149 = 6464939 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 151 65 65 29 47 0 6464939 = 8482119 := by decide +kernel
private theorem hTR_o8 : triRankFastB 151 206 65 65 29 = 8482119 := by
  apply triRankFastB_of_chunk
  rw [show 206 + 1 = 80 + 127 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 127 = 80 + 47 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  exact hTR_o8_2
private theorem hPK_o8_0 : pluckerChunk 206 65 65 29 271 8 33 cML_o8 rIL_o8 1110 40 296 0 0 = (1073751, 12895314) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 206 65 65 29 271 8 33 cML_o8 rIL_o8 1110 40 256 1073751 12895314 = (6696490, 112210365) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 206 65 65 29 271 8 33 cML_o8 rIL_o8 1110 40 216 6696490 112210365 = (12478036, 363299756) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 206 65 65 29 271 8 33 cML_o8 rIL_o8 1110 40 176 12478036 363299756 = (16504676, 694997976) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 206 65 65 29 271 8 33 cML_o8 rIL_o8 1110 40 136 16504676 694997976 = (18755317, 967875539) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 206 65 65 29 271 8 33 cML_o8 rIL_o8 1110 40 96 18755317 967875539 = (19372077, 1064782804) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 206 65 65 29 271 8 33 cML_o8 rIL_o8 1110 40 56 19372077 1064782804 = (19379097, 1066126024) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 206 65 65 29 271 8 33 cML_o8 rIL_o8 1110 40 16 19379097 1066126024 = (19379097, 1066126024) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 206 65 65 29 271 8 33 cML_o8 rIL_o8 1110 16 0 19379097 1066126024 = (19379097, 1066126024) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 206 65 65 29 271 8 = (19379097, 1066126024) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 65 + 271 = 40 + 296 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 296 = 40 + 256 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 256 = 40 + 216 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 216 = 40 + 176 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 176 = 40 + 136 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 136 = 40 + 96 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 96 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  exact hPK_o8_8
private theorem row_o8_ok : rowCheck win3.lo win3.hi 1 (win3.ones 8) = true := by
  change rowCheck 1501 1750 1 ⟨151, 206, 65, 65, 29, 8, 5387⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win3.o9: S=159, D=220, w=74, t=74, u=32, g=1, A=797
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 726, 759, 792, 825, 858, 891, 923, 954, 984, 1013, 1041, 1068, 1094, 1119, 1143, 1166, 1188, 1209, 1229, 1248, 1266, 1283, 1299, 1314, 1328, 1341, 1353, 1364, 1374, 1383, 1391, 1398, 1404, 1409, 1413, 1416, 1418]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222, 1257, 1293, 1329, 1366, 1403]
private theorem hMF_o9 : cFastB 74 74 32 294 74 74 = 1419 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1419 = 37 := by decide +kernel
private theorem hML_o9 : buildCMid 74 74 32 294 (nmin (220 + 1) 74) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1419 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 220 74 74 32 = (261096, 33377245, 12389850) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 159 74 74 32 80 141 0 = 947188 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 159 74 74 32 80 61 947188 = 7692689 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 159 74 74 32 61 0 7692689 = 11672693 := by decide +kernel
private theorem hTR_o9 : triRankFastB 159 220 74 74 32 = 11672693 := by
  apply triRankFastB_of_chunk
  rw [show 220 + 1 = 80 + 141 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 141 = 80 + 61 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 220 74 74 32 294 1 37 cML_o9 rIL_o9 1419 40 328 0 0 = (1198701, 6000426) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 220 74 74 32 294 1 37 cML_o9 rIL_o9 1419 40 288 1198701 6000426 = (8123541, 69670851) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 220 74 74 32 294 1 37 cML_o9 rIL_o9 1419 40 248 8123541 69670851 = (17206693, 285540234) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 220 74 74 32 294 1 37 cML_o9 rIL_o9 1419 40 208 17206693 285540234 = (24370678, 690498060) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 220 74 74 32 294 1 37 cML_o9 rIL_o9 1419 40 168 24370678 690498060 = (29274058, 1159655720) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 220 74 74 32 294 1 37 cML_o9 rIL_o9 1419 40 128 29274058 1159655720 = (31913208, 1513483747) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 220 74 74 32 294 1 37 cML_o9 rIL_o9 1419 40 88 31913208 1513483747 = (32613128, 1632255656) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 220 74 74 32 294 1 37 cML_o9 rIL_o9 1419 40 48 32613128 1632255656 = (32622124, 1634093309) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 220 74 74 32 294 1 37 cML_o9 rIL_o9 1419 40 8 32622124 1634093309 = (32622124, 1634093309) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 220 74 74 32 294 1 37 cML_o9 rIL_o9 1419 8 0 32622124 1634093309 = (32622124, 1634093309) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 220 74 74 32 294 1 = (32622124, 1634093309) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 74 + 294 = 40 + 328 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 328 = 40 + 288 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 288 = 40 + 248 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 248 = 40 + 208 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 208 = 40 + 168 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 168 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_8]
  exact hPK_o9_9
private theorem row_o9_ok : rowCheck win3.lo win3.hi 1 (win3.ones 9) = true := by
  change rowCheck 1501 1750 1 ⟨159, 220, 74, 74, 32, 1, 797⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win3.h0: S=59, D=80, w=25, t=25, u=12, g=1, A=76
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 116, 127, 137, 146, 154, 161, 167, 172, 176, 179, 181]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179]
private theorem hMF_h0 : cFastB 25 25 12 105 25 25 = 182 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 182 = 13 := by decide +kernel
private theorem hML_h0 : buildCMid 25 25 12 105 (nmin (80 + 1) 25) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 182 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 80 25 25 12 = (12467, 573846, 200200) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 59 25 25 12 80 1 0 = 217421 := by decide +kernel
private theorem hTR_h0_1 : triRankChunk 59 25 25 12 1 0 217421 = 217480 := by decide +kernel
private theorem hTR_h0 : triRankFastB 59 80 25 25 12 = 217480 := by
  apply triRankFastB_of_chunk
  rw [show 80 + 1 = 80 + 1 by decide, triRankChunk_add, Nat.zero_add, hTR_h0_0]
  exact hTR_h0_1
private theorem hPK_h0_0 : pluckerChunk 80 25 25 12 105 1 13 cML_h0 rIL_h0 182 40 90 0 0 = (268916, 1806063) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 80 25 25 12 105 1 13 cML_h0 rIL_h0 182 40 50 268916 1806063 = (519319, 9353168) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 80 25 25 12 105 1 13 cML_h0 rIL_h0 182 40 10 519319 9353168 = (541619, 10689230) := by decide +kernel
private theorem hPK_h0_3 : pluckerChunk 80 25 25 12 105 1 13 cML_h0 rIL_h0 182 10 0 541619 10689230 = (541619, 10689230) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 80 25 25 12 105 1 = (541619, 10689230) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 25 + 105 = 40 + 90 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 90 = 40 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  rw [show 50 = 40 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_2]
  exact hPK_h0_3
private theorem row_h0_ok : rowCheck win3.lo win3.hi 2 (win3.h0) = true := by
  change rowCheck 1501 1750 2 ⟨59, 80, 25, 25, 12, 1, 76⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win3.h1: S=120, D=163, w=52, t=52, u=24, g=15, A=143
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 449, 472, 494, 515, 535, 554, 572, 589, 605, 620, 634, 647, 659, 670, 680, 689, 697, 704, 710, 715, 719, 722, 724]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510, 540, 570, 601, 632, 664, 696]
private theorem hMF_h1 : cFastB 52 52 24 215 52 52 = 725 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 725 = 26 := by decide +kernel
private theorem hML_h1 : buildCMid 52 52 24 215 (nmin (163 + 1) 52) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 15 725 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 163 52 52 24 = (100050, 9410500, 3354650) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 120 52 52 24 80 84 0 = 701216 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 120 52 52 24 80 4 701216 = 3498636 := by decide +kernel
private theorem hTR_h1_2 : triRankChunk 120 52 52 24 4 0 3498636 = 3500991 := by decide +kernel
private theorem hTR_h1 : triRankFastB 120 163 52 52 24 = 3500991 := by
  apply triRankFastB_of_chunk
  rw [show 163 + 1 = 80 + 84 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  rw [show 84 = 80 + 4 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_1]
  exact hTR_h1_2
private theorem hPK_h1_0 : pluckerChunk 163 52 52 24 215 15 26 cML_h1 rIL_h1 725 40 227 0 0 = (776251, 14767121) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 163 52 52 24 215 15 26 cML_h1 rIL_h1 725 40 187 776251 14767121 = (3698475, 103468033) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 163 52 52 24 215 15 26 cML_h1 rIL_h1 725 40 147 3698475 103468033 = (5725855, 238383173) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 163 52 52 24 215 15 26 cML_h1 rIL_h1 725 40 107 5725855 238383173 = (6594531, 329162690) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 163 52 52 24 215 15 26 cML_h1 rIL_h1 725 40 67 6594531 329162690 = (6654520, 337385940) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 163 52 52 24 215 15 26 cML_h1 rIL_h1 725 40 27 6654520 337385940 = (6654520, 337385940) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 163 52 52 24 215 15 26 cML_h1 rIL_h1 725 27 0 6654520 337385940 = (6654520, 337385940) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 163 52 52 24 215 15 = (6654520, 337385940) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 52 + 215 = 40 + 227 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 227 = 40 + 187 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 187 = 40 + 147 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 147 = 40 + 107 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 107 = 40 + 67 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 67 = 40 + 27 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  exact hPK_h1_6
private theorem row_h1_ok : rowCheck win3.lo win3.hi 2 (win3.h1) = true := by
  change rowCheck 1501 1750 2 ⟨120, 163, 52, 52, 24, 15, 143⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win3_ok : windowCheck win3 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
