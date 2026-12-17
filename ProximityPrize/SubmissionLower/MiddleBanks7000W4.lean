import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win4.o0: S=101, D=137, w=43, t=42, u=19, g=0, A=33267
private def cML_o0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 329, 347, 364, 380, 395, 409, 422, 434, 445, 455, 464, 472, 479, 485, 490, 494, 497]
private def rIL_o0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342, 361, 380, 400, 420, 441, 462, 484]
private theorem hMF_o0 : cFastB 43 42 19 180 42 43 = 499 := by decide +kernel
private theorem hsB_o0 : Nat.sqrt 499 = 22 := by decide +kernel
private theorem hML_o0 : buildCMid 43 42 19 180 (nmin (137 + 1) 42) 0 = cML_o0 := by decide +kernel
private theorem hRL_o0 : buildRInf 0 499 200 1 = rIL_o0 := by decide +kernel
private theorem hTS_o0 : triStatsFast 137 43 42 19 = (58155, 4586450, 1604095) := by decide +kernel
private theorem hTR_o0_0 : triRankChunk 101 43 42 19 80 58 0 = 576707 := by decide +kernel
private theorem hTR_o0_1 : triRankChunk 101 43 42 19 58 0 576707 = 1724192 := by decide +kernel
private theorem hTR_o0 : triRankFastB 101 137 43 42 19 = 1724192 := by
  apply triRankFastB_of_chunk
  rw [show 137 + 1 = 80 + 58 by decide, triRankChunk_add, Nat.zero_add, hTR_o0_0]
  exact hTR_o0_1
private theorem hPK_o0_0 : pluckerChunk 137 43 42 19 180 0 22 cML_o0 rIL_o0 499 40 183 0 0 = (710801, 2863327) := by decide +kernel
private theorem hPK_o0_1 : pluckerChunk 137 43 42 19 180 0 22 cML_o0 rIL_o0 499 40 143 710801 2863327 = (2721512, 32525695) := by decide +kernel
private theorem hPK_o0_2 : pluckerChunk 137 43 42 19 180 0 22 cML_o0 rIL_o0 499 40 103 2721512 32525695 = (4034781, 96248691) := by decide +kernel
private theorem hPK_o0_3 : pluckerChunk 137 43 42 19 180 0 22 cML_o0 rIL_o0 499 40 63 4034781 96248691 = (4556545, 140798570) := by decide +kernel
private theorem hPK_o0_4 : pluckerChunk 137 43 42 19 180 0 22 cML_o0 rIL_o0 499 40 23 4556545 140798570 = (4585655, 144168752) := by decide +kernel
private theorem hPK_o0_5 : pluckerChunk 137 43 42 19 180 0 22 cML_o0 rIL_o0 499 23 0 4585655 144168752 = (4585655, 144168752) := by decide +kernel
private theorem hPK_o0 : pluckerUGFast 137 43 42 19 180 0 = (4585655, 144168752) := by
  apply pluckerUGFast_of_chunk hMF_o0 hsB_o0 hML_o0 hRL_o0
  rw [show 43 + 180 = 40 + 183 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_0]
  rw [show 183 = 40 + 143 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_1]
  rw [show 143 = 40 + 103 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_2]
  rw [show 103 = 40 + 63 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_3]
  rw [show 63 = 40 + 23 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_4]
  exact hPK_o0_5
private theorem row_o0_ok : rowCheck win4.lo win4.hi 1 (win4.ones 0) = true := by
  change rowCheck 1751 2100 1 ⟨101, 137, 43, 42, 19, 0, 33267⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win4.o1: S=108, D=147, w=47, t=46, u=21, g=1, A=39270
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 384, 404, 423, 441, 458, 474, 489, 503, 516, 528, 539, 549, 558, 566, 573, 579, 584, 588, 591]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573]
private theorem hMF_o1 : cFastB 47 46 21 194 46 47 = 593 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 593 = 24 := by decide +kernel
private theorem hML_o1 : buildCMid 47 46 21 194 (nmin (147 + 1) 46) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 593 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 147 47 46 21 = (73852, 6264724, 2229221) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 108 47 46 21 80 68 0 = 633744 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 108 47 46 21 68 0 633744 = 2321382 := by decide +kernel
private theorem hTR_o1 : triRankFastB 108 147 47 46 21 = 2321382 := by
  apply triRankFastB_of_chunk
  rw [show 147 + 1 = 80 + 68 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  exact hTR_o1_1
private theorem hPK_o1_0 : pluckerChunk 147 47 46 21 194 1 24 cML_o1 rIL_o1 593 40 201 0 0 = (764351, 3840429) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 147 47 46 21 194 1 24 cML_o1 rIL_o1 593 40 161 764351 3840429 = (3305861, 40690814) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 147 47 46 21 194 1 24 cML_o1 rIL_o1 593 40 121 3305861 40690814 = (5101335, 124913022) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 147 47 46 21 194 1 24 cML_o1 rIL_o1 593 40 81 5101335 124913022 = (5949835, 196812220) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 147 47 46 21 194 1 24 cML_o1 rIL_o1 593 40 41 5949835 196812220 = (6059635, 209606208) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 147 47 46 21 194 1 24 cML_o1 rIL_o1 593 40 1 6059635 209606208 = (6059635, 209606208) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 147 47 46 21 194 1 24 cML_o1 rIL_o1 593 1 0 6059635 209606208 = (6059635, 209606208) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 147 47 46 21 194 1 = (6059635, 209606208) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 47 + 194 = 40 + 201 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 201 = 40 + 161 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 161 = 40 + 121 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 121 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win4.lo win4.hi 1 (win4.ones 1) = true := by
  change rowCheck 1751 2100 1 ⟨108, 147, 47, 46, 21, 1, 39270⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win4.o2: S=120, D=163, w=51, t=51, u=21, g=2, A=21052
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 429, 451, 472, 492, 511, 529, 546, 562, 577, 591, 604, 616, 627, 637, 646, 654, 661, 667, 672, 676, 679, 681]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667]
private theorem hMF_o2 : cFastB 51 51 21 214 51 51 = 682 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 682 = 26 := by decide +kernel
private theorem hML_o2 : buildCMid 51 51 21 214 (nmin (163 + 1) 51) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 682 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 163 51 51 21 = (94457, 8861567, 3073158) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 120 51 51 21 80 84 0 = 652543 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 120 51 51 21 80 4 652543 = 3315426 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 120 51 51 21 4 0 3315426 = 3317781 := by decide +kernel
private theorem hTR_o2 : triRankFastB 120 163 51 51 21 = 3317781 := by
  apply triRankFastB_of_chunk
  rw [show 163 + 1 = 80 + 84 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 84 = 80 + 4 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 163 51 51 21 214 2 26 cML_o2 rIL_o2 682 40 225 0 0 = (853601, 5137865) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 163 51 51 21 214 2 26 cML_o2 rIL_o2 682 40 185 853601 5137865 = (4065619, 52017876) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 163 51 51 21 214 2 26 cML_o2 rIL_o2 682 40 145 4065619 52017876 = (6558823, 165612554) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 163 51 51 21 214 2 26 cML_o2 rIL_o2 682 40 105 6558823 165612554 = (7962863, 283863894) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 163 51 51 21 214 2 26 cML_o2 rIL_o2 682 40 65 7962863 283863894 = (8346478, 329627521) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 163 51 51 21 214 2 26 cML_o2 rIL_o2 682 40 25 8346478 329627521 = (8349122, 330029301) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 163 51 51 21 214 2 26 cML_o2 rIL_o2 682 25 0 8349122 330029301 = (8349122, 330029301) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 163 51 51 21 214 2 = (8349122, 330029301) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 51 + 214 = 40 + 225 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 225 = 40 + 185 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 185 = 40 + 145 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 145 = 40 + 105 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 105 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  exact hPK_o2_6
private theorem row_o2_ok : rowCheck win4.lo win4.hi 1 (win4.ones 2) = true := by
  change rowCheck 1751 2100 1 ⟨120, 163, 51, 51, 21, 2, 21052⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win4.o3: S=130, D=177, w=55, t=55, u=22, g=3, A=35967
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 437, 460, 483, 506, 529, 551, 572, 592, 611, 629, 646, 662, 677, 691, 704, 716, 727, 737, 746, 754, 761, 767, 772, 776, 779, 781]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766]
private theorem hMF_o3 : cFastB 55 55 22 232 55 55 = 782 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 782 = 27 := by decide +kernel
private theorem hML_o3 : buildCMid 55 55 22 232 (nmin (177 + 1) 55) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 782 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 177 55 55 22 = (117691, 11979067, 4116816) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 130 55 55 22 80 98 0 = 672732 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 130 55 55 22 80 18 672732 = 4333980 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 130 55 55 22 18 0 4333980 = 4467645 := by decide +kernel
private theorem hTR_o3 : triRankFastB 130 177 55 55 22 = 4467645 := by
  apply triRankFastB_of_chunk
  rw [show 177 + 1 = 80 + 98 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 98 = 80 + 18 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 177 55 55 22 232 3 27 cML_o3 rIL_o3 782 40 247 0 0 = (930951, 6530823) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 177 55 55 22 232 3 27 cML_o3 rIL_o3 782 40 207 930951 6530823 = (4835518, 63878849) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 177 55 55 22 232 3 27 cML_o3 rIL_o3 782 40 167 4835518 63878849 = (8128387, 208616935) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 177 55 55 22 232 3 27 cML_o3 rIL_o3 782 40 127 8128387 208616935 = (10175867, 378295595) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 177 55 55 22 232 3 27 cML_o3 rIL_o3 782 40 87 10175867 378295595 = (10990082, 475965506) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 177 55 55 22 232 3 27 cML_o3 rIL_o3 782 40 47 10990082 475965506 = (11045384, 484354774) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 177 55 55 22 232 3 27 cML_o3 rIL_o3 782 40 7 11045384 484354774 = (11045384, 484354774) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 177 55 55 22 232 3 27 cML_o3 rIL_o3 782 7 0 11045384 484354774 = (11045384, 484354774) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 177 55 55 22 232 3 = (11045384, 484354774) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 55 + 232 = 40 + 247 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 247 = 40 + 207 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 207 = 40 + 167 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 167 = 40 + 127 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 127 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  exact hPK_o3_7
private theorem row_o3_ok : rowCheck win4.lo win4.hi 1 (win4.ones 3) = true := by
  change rowCheck 1751 2100 1 ⟨130, 177, 55, 55, 22, 3, 35967⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win4.o4: S=132, D=180, w=56, t=56, u=25, g=4, A=36241
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 532, 556, 579, 601, 622, 642, 661, 679, 696, 712, 727, 741, 754, 766, 777, 787, 796, 804, 811, 817, 822, 826, 829, 831]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811]
private theorem hMF_o4 : cFastB 56 56 25 236 56 56 = 832 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 832 = 28 := by decide +kernel
private theorem hML_o4 : buildCMid 56 56 25 236 (nmin (180 + 1) 56) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 832 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 180 56 56 25 = (127296, 13179920, 4590235) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 132 56 56 25 80 101 0 = 696812 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 132 56 56 25 80 21 696812 = 4685303 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 132 56 56 25 21 0 4685303 = 4892510 := by decide +kernel
private theorem hTR_o4 : triRankFastB 132 180 56 56 25 = 4892510 := by
  apply triRankFastB_of_chunk
  rw [show 180 + 1 = 80 + 101 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 101 = 80 + 21 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 180 56 56 25 236 4 28 cML_o4 rIL_o4 832 40 252 0 0 = (942851, 7556652) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 180 56 56 25 236 4 28 cML_o4 rIL_o4 832 40 212 942851 7556652 = (5084351, 71266494) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 180 56 56 25 236 4 28 cML_o4 rIL_o4 832 40 172 5084351 71266494 = (8649306, 230323826) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 180 56 56 25 236 4 28 cML_o4 rIL_o4 832 40 132 8649306 230323826 = (10888946, 417511506) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 180 56 56 25 236 4 28 cML_o4 rIL_o4 832 40 92 10888946 417511506 = (11812137, 529056862) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 180 56 56 25 236 4 28 cML_o4 rIL_o4 832 40 52 11812137 529056862 = (11886276, 540374683) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 180 56 56 25 236 4 28 cML_o4 rIL_o4 832 40 12 11886276 540374683 = (11886276, 540374683) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 180 56 56 25 236 4 28 cML_o4 rIL_o4 832 12 0 11886276 540374683 = (11886276, 540374683) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 180 56 56 25 236 4 = (11886276, 540374683) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 56 + 236 = 40 + 252 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 252 = 40 + 212 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 212 = 40 + 172 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 172 = 40 + 132 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 132 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  exact hPK_o4_7
private theorem row_o4_ok : rowCheck win4.lo win4.hi 1 (win4.ones 4) = true := by
  change rowCheck 1751 2100 1 ⟨132, 180, 56, 56, 25, 4, 36241⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win4.o5: S=138, D=188, w=60, t=60, u=26, g=5, A=29399
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 594, 620, 645, 669, 692, 714, 735, 755, 774, 792, 809, 825, 840, 854, 867, 879, 890, 900, 909, 917, 924, 930, 935, 939, 942, 944]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916]
private theorem hMF_o5 : cFastB 60 60 26 248 60 60 = 945 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 945 = 30 := by decide +kernel
private theorem hML_o5 : buildCMid 60 60 26 248 (nmin (188 + 1) 60) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 945 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 188 60 60 26 = (150255, 16300935, 5786361) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 138 60 60 26 80 109 0 = 773326 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 138 60 60 26 80 29 773326 = 5491299 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 138 60 60 26 29 0 5491299 = 6016773 := by decide +kernel
private theorem hTR_o5 : triRankFastB 138 188 60 60 26 = 6016773 := by
  apply triRankFastB_of_chunk
  rw [show 188 + 1 = 80 + 109 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 109 = 80 + 29 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 188 60 60 26 248 5 30 cML_o5 rIL_o5 945 40 268 0 0 = (984501, 8873226) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 188 60 60 26 248 5 30 cML_o5 rIL_o5 945 40 228 984501 8873226 = (5679808, 81737510) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 188 60 60 26 248 5 30 cML_o5 rIL_o5 945 40 188 5679808 81737510 = (10032811, 267837817) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 188 60 60 26 248 5 30 cML_o5 rIL_o5 945 40 148 10032811 267837817 = (12887471, 500853057) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 188 60 60 26 248 5 30 cML_o5 rIL_o5 945 40 108 12887471 500853057 = (14234636, 661991124) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 188 60 60 26 248 5 30 cML_o5 rIL_o5 945 40 68 14234636 661991124 = (14427042, 691374113) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 188 60 60 26 248 5 30 cML_o5 rIL_o5 945 40 28 14427042 691374113 = (14427042, 691374113) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 188 60 60 26 248 5 30 cML_o5 rIL_o5 945 28 0 14427042 691374113 = (14427042, 691374113) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 188 60 60 26 248 5 = (14427042, 691374113) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 60 + 248 = 40 + 268 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 268 = 40 + 228 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 228 = 40 + 188 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 188 = 40 + 148 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 148 = 40 + 108 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 108 = 40 + 68 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 68 = 40 + 28 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  exact hPK_o5_7
private theorem row_o5_ok : rowCheck win4.lo win4.hi 1 (win4.ones 5) = true := by
  change rowCheck 1751 2100 1 ⟨138, 188, 60, 60, 26, 5, 29399⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win4.o6: S=146, D=198, w=63, t=63, u=27, g=6, A=31860
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 602, 630, 658, 685, 711, 736, 760, 783, 805, 826, 846, 865, 883, 900, 916, 931, 945, 958, 970, 981, 991, 1000, 1008, 1015, 1021, 1026, 1030, 1033, 1035]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026]
private theorem hMF_o6 : cFastB 63 63 27 261 63 63 = 1036 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1036 = 32 := by decide +kernel
private theorem hML_o6 : buildCMid 63 63 27 261 (nmin (198 + 1) 63) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1036 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 198 63 63 27 = (173530, 19819716, 7011102) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 146 63 63 27 80 119 0 = 819472 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 146 63 63 27 80 39 819472 = 6177881 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 146 63 63 27 39 0 6177881 = 7398395 := by decide +kernel
private theorem hTR_o6 : triRankFastB 146 198 63 63 27 = 7398395 := by
  apply triRankFastB_of_chunk
  rw [show 198 + 1 = 80 + 119 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 119 = 80 + 39 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 198 63 63 27 261 6 32 cML_o6 rIL_o6 1036 40 284 0 0 = (1038051, 10391778) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 198 63 63 27 261 6 32 cML_o6 rIL_o6 1036 40 244 1038051 10391778 = (6271963, 93946749) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 198 63 63 27 261 6 32 cML_o6 rIL_o6 1036 40 204 6271963 93946749 = (11439965, 310262305) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 198 63 63 27 261 6 32 cML_o6 rIL_o6 1036 40 164 11439965 310262305 = (14972285, 595164145) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 198 63 63 27 261 6 32 cML_o6 rIL_o6 1036 40 124 14972285 595164145 = (16847261, 818735811) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 198 63 63 27 261 6 32 cML_o6 rIL_o6 1036 40 84 16847261 818735811 = (17272491, 884294332) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 198 63 63 27 261 6 32 cML_o6 rIL_o6 1036 40 44 17272491 884294332 = (17273290, 884446194) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 198 63 63 27 261 6 32 cML_o6 rIL_o6 1036 40 4 17273290 884446194 = (17273290, 884446194) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 198 63 63 27 261 6 32 cML_o6 rIL_o6 1036 4 0 17273290 884446194 = (17273290, 884446194) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 198 63 63 27 261 6 = (17273290, 884446194) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 63 + 261 = 40 + 284 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 284 = 40 + 244 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 244 = 40 + 204 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 204 = 40 + 164 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 164 = 40 + 124 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 124 = 40 + 84 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 84 = 40 + 44 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 44 = 40 + 4 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  exact hPK_o6_8
private theorem row_o6_ok : rowCheck win4.lo win4.hi 1 (win4.ones 6) = true := by
  change rowCheck 1751 2100 1 ⟨146, 198, 63, 63, 27, 6, 31860⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win4.o7: S=154, D=209, w=66, t=66, u=28, g=7, A=20594
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 609, 638, 667, 696, 725, 753, 780, 806, 831, 855, 878, 900, 921, 941, 960, 978, 995, 1011, 1026, 1040, 1053, 1065, 1076, 1086, 1095, 1103, 1110, 1116, 1121, 1125, 1128, 1130]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106]
private theorem hMF_o7 : cFastB 66 66 28 275 66 66 = 1131 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1131 = 33 := by decide +kernel
private theorem hML_o7 : buildCMid 66 66 28 275 (nmin (209 + 1) 66) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1131 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 209 66 66 28 = (200187, 24111412, 8467739) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 154 66 66 28 80 130 0 = 834193 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 154 66 66 28 80 50 834193 = 6637461 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 154 66 66 28 50 0 6637461 = 9003131 := by decide +kernel
private theorem hTR_o7 : triRankFastB 154 209 66 66 28 = 9003131 := by
  apply triRankFastB_of_chunk
  rw [show 209 + 1 = 80 + 130 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 130 = 80 + 50 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  exact hTR_o7_2
private theorem hPK_o7_0 : pluckerChunk 209 66 66 28 275 7 33 cML_o7 rIL_o7 1131 40 301 0 0 = (1097551, 12082719) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 209 66 66 28 275 7 33 cML_o7 rIL_o7 1131 40 261 1097551 12082719 = (6902786, 107617963) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 209 66 66 28 275 7 33 cML_o7 rIL_o7 1131 40 221 6902786 107617963 = (13022405, 358197730) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 209 66 66 28 275 7 33 cML_o7 rIL_o7 1131 40 181 13022405 358197730 = (17365785, 703954690) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 209 66 66 28 275 7 33 cML_o7 rIL_o7 1131 40 141 17365785 703954690 = (19899565, 1004498850) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 209 66 66 28 275 7 33 cML_o7 rIL_o7 1131 40 101 19899565 1004498850 = (20718106, 1131483820) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 209 66 66 28 275 7 33 cML_o7 rIL_o7 1131 40 61 20718106 1131483820 = (20743590, 1136282561) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 209 66 66 28 275 7 33 cML_o7 rIL_o7 1131 40 21 20743590 1136282561 = (20743590, 1136282561) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 209 66 66 28 275 7 33 cML_o7 rIL_o7 1131 21 0 20743590 1136282561 = (20743590, 1136282561) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 209 66 66 28 275 7 = (20743590, 1136282561) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 66 + 275 = 40 + 301 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 301 = 40 + 261 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 261 = 40 + 221 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 221 = 40 + 181 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 181 = 40 + 141 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 141 = 40 + 101 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 101 = 40 + 61 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 61 = 40 + 21 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  exact hPK_o7_8
private theorem row_o7_ok : rowCheck win4.lo win4.hi 1 (win4.ones 7) = true := by
  change rowCheck 1751 2100 1 ⟨154, 209, 66, 66, 28, 7, 20594⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win4.o8: S=162, D=220, w=69, t=69, u=29, g=8, A=17545
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 675, 705, 735, 765, 795, 824, 852, 879, 905, 930, 954, 977, 999, 1020, 1040, 1059, 1077, 1094, 1110, 1125, 1139, 1152, 1164, 1175, 1185, 1194, 1202, 1209, 1215, 1220, 1224, 1227, 1229]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224]
private theorem hMF_o8 : cFastB 69 69 29 289 69 69 = 1230 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1230 = 35 := by decide +kernel
private theorem hML_o8 : buildCMid 69 69 29 289 (nmin (220 + 1) 69) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1230 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 220 69 69 29 = (229395, 29058340, 10137690) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 162 69 69 29 80 141 0 = 847691 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 162 69 69 29 80 61 847691 = 6969060 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 162 69 69 29 61 0 6969060 = 10853420 := by decide +kernel
private theorem hTR_o8 : triRankFastB 162 220 69 69 29 = 10853420 := by
  apply triRankFastB_of_chunk
  rw [show 220 + 1 = 80 + 141 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 141 = 80 + 61 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  exact hTR_o8_2
private theorem hPK_o8_0 : pluckerChunk 220 69 69 29 289 8 35 cML_o8 rIL_o8 1230 40 318 0 0 = (1157051, 13892660) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 220 69 69 29 289 8 35 cML_o8 rIL_o8 1230 40 278 1157051 13892660 = (7524375, 122185369) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 220 69 69 29 289 8 35 cML_o8 rIL_o8 1230 40 238 7524375 122185369 = (14698962, 409375062) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 220 69 69 29 289 8 35 cML_o8 rIL_o8 1230 40 198 14698962 409375062 = (19954362, 821789162) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 220 69 69 29 289 8 35 cML_o8 rIL_o8 1230 40 158 19954362 821789162 = (23241762, 1208883262) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 220 69 69 29 289 8 35 cML_o8 rIL_o8 1230 40 118 23241762 1208883262 = (24593593, 1418883614) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 220 69 69 29 289 8 35 cML_o8 rIL_o8 1230 40 78 24593593 1418883614 = (24716562, 1442082780) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 220 69 69 29 289 8 35 cML_o8 rIL_o8 1230 40 38 24716562 1442082780 = (24716562, 1442082780) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 220 69 69 29 289 8 35 cML_o8 rIL_o8 1230 38 0 24716562 1442082780 = (24716562, 1442082780) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 220 69 69 29 289 8 = (24716562, 1442082780) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 69 + 289 = 40 + 318 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 318 = 40 + 278 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 278 = 40 + 238 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 238 = 40 + 198 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 198 = 40 + 158 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 158 = 40 + 118 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 118 = 40 + 78 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 78 = 40 + 38 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  exact hPK_o8_8
private theorem row_o8_ok : rowCheck win4.lo win4.hi 1 (win4.ones 8) = true := by
  change rowCheck 1751 2100 1 ⟨162, 220, 69, 69, 29, 8, 17545⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win4.o9: S=162, D=220, w=73, t=73, u=32, g=1, A=797
private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 726, 759, 792, 825, 858, 890, 921, 951, 980, 1008, 1035, 1061, 1086, 1110, 1133, 1155, 1176, 1196, 1215, 1233, 1250, 1266, 1281, 1295, 1308, 1320, 1331, 1341, 1350, 1358, 1365, 1371, 1376, 1380, 1383, 1385]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222, 1257, 1293, 1329, 1366]
private theorem hMF_o9 : cFastB 73 73 32 293 73 73 = 1386 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 1386 = 37 := by decide +kernel
private theorem hML_o9 : buildCMid 73 73 32 293 (nmin (220 + 1) 73) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 1386 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 220 73 73 32 = (255717, 32631060, 11991804) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 162 73 73 32 80 141 0 = 1018623 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 162 73 73 32 80 61 1018623 = 7913691 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 162 73 73 32 61 0 7913691 = 11976708 := by decide +kernel
private theorem hTR_o9 : triRankFastB 162 220 73 73 32 = 11976708 := by
  apply triRankFastB_of_chunk
  rw [show 220 + 1 = 80 + 141 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 141 = 80 + 61 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  exact hTR_o9_2
private theorem hPK_o9_0 : pluckerChunk 220 73 73 32 293 1 37 cML_o9 rIL_o9 1386 40 326 0 0 = (1198701, 6000426) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 220 73 73 32 293 1 37 cML_o9 rIL_o9 1386 40 286 1198701 6000426 = (8091267, 69658252) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 220 73 73 32 293 1 37 cML_o9 rIL_o9 1386 40 246 8091267 69658252 = (16959427, 285076918) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 220 73 73 32 293 1 37 cML_o9 rIL_o9 1386 40 206 16959427 285076918 = (23926727, 686043538) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 220 73 73 32 293 1 37 cML_o9 rIL_o9 1386 40 166 23926727 686043538 = (28683607, 1146290758) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 220 73 73 32 293 1 37 cML_o9 rIL_o9 1386 40 126 28683607 1146290758 = (31229057, 1490214008) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 220 73 73 32 293 1 37 cML_o9 rIL_o9 1386 40 86 31229057 1490214008 = (31888077, 1602640438) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 220 73 73 32 293 1 37 cML_o9 rIL_o9 1386 40 46 31888077 1602640438 = (31895082, 1604078626) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 220 73 73 32 293 1 37 cML_o9 rIL_o9 1386 40 6 31895082 1604078626 = (31895082, 1604078626) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 220 73 73 32 293 1 37 cML_o9 rIL_o9 1386 6 0 31895082 1604078626 = (31895082, 1604078626) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 220 73 73 32 293 1 = (31895082, 1604078626) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 73 + 293 = 40 + 326 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 326 = 40 + 286 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 286 = 40 + 246 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 246 = 40 + 206 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 206 = 40 + 166 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 166 = 40 + 126 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 126 = 40 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 86 = 40 + 46 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  rw [show 46 = 40 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_8]
  exact hPK_o9_9
private theorem row_o9_ok : rowCheck win4.lo win4.hi 1 (win4.ones 9) = true := by
  change rowCheck 1751 2100 1 ⟨162, 220, 73, 73, 32, 1, 797⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win4.h0: S=51, D=69, w=21, t=21, u=9, g=1, A=83
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 94, 102, 109, 115, 120, 124, 127, 129]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129]
private theorem hMF_h0 : cFastB 21 21 9 90 21 21 = 130 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 130 = 11 := by decide +kernel
private theorem hML_h0 : buildCMid 21 21 9 90 (nmin (69 + 1) 21) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 130 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 69 21 21 9 = (7735, 306020, 103315) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 51 21 21 9 70 0 0 = 117796 := by decide +kernel
private theorem hTR_h0 : triRankFastB 51 69 21 21 9 = 117796 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 69 21 21 9 90 1 11 cML_h0 rIL_h0 130 40 71 0 0 = (177120, 1411012) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 69 21 21 9 90 1 11 cML_h0 rIL_h0 130 40 31 177120 1411012 = (285521, 4929054) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 69 21 21 9 90 1 11 cML_h0 rIL_h0 130 31 0 285521 4929054 = (286435, 4984943) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 69 21 21 9 90 1 = (286435, 4984943) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 21 + 90 = 40 + 71 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 71 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  exact hPK_h0_2
private theorem row_h0_ok : rowCheck win4.lo win4.hi 2 (win4.h0) = true := by
  change rowCheck 1751 2100 2 ⟨51, 69, 21, 21, 9, 1, 83⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win4.h1: S=108, D=147, w=46, t=45, u=20, g=15, A=159
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 377, 396, 414, 431, 447, 462, 476, 489, 501, 512, 522, 531, 539, 546, 552, 557, 561, 564]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510, 540]
private theorem hMF_h1 : cFastB 46 45 20 193 45 46 = 566 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 566 = 23 := by decide +kernel
private theorem hML_h1 : buildCMid 46 45 20 193 (nmin (147 + 1) 45) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 15 566 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 147 46 45 20 = (70773, 5986938, 2086495) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 108 46 45 20 80 68 0 = 599249 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 108 46 45 20 68 0 599249 = 2233194 := by decide +kernel
private theorem hTR_h1 : triRankFastB 108 147 46 45 20 = 2233194 := by
  apply triRankFastB_of_chunk
  rw [show 147 + 1 = 80 + 68 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  exact hTR_h1_1
private theorem hPK_h1_0 : pluckerChunk 147 46 45 20 193 15 23 cML_h1 rIL_h1 566 40 199 0 0 = (681051, 12960897) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 147 46 45 20 193 15 23 cML_h1 rIL_h1 566 40 159 681051 12960897 = (2686952, 80927711) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 147 46 45 20 193 15 23 cML_h1 rIL_h1 566 40 119 2686952 80927711 = (3840712, 163895691) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 147 46 45 20 193 15 23 cML_h1 rIL_h1 566 40 79 3840712 163895691 = (4126287, 194386017) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 147 46 45 20 193 15 23 cML_h1 rIL_h1 566 40 39 4126287 194386017 = (4126313, 194389770) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 147 46 45 20 193 15 23 cML_h1 rIL_h1 566 39 0 4126313 194389770 = (4126313, 194389770) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 147 46 45 20 193 15 = (4126313, 194389770) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 46 + 193 = 40 + 199 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 199 = 40 + 159 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 159 = 40 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 119 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  exact hPK_h1_5
private theorem row_h1_ok : rowCheck win4.lo win4.hi 2 (win4.h1) = true := by
  change rowCheck 1751 2100 2 ⟨108, 147, 46, 45, 20, 15, 159⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win4_ok : windowCheck win4 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
