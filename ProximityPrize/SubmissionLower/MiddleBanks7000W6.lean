import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win6.o0: S=101, D=137, w=43, t=42, u=19, g=0, A=47246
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
private theorem row_o0_ok : rowCheck win6.lo win6.hi 1 (win6.ones 0) = true := by
  change rowCheck 2451 2800 1 ⟨101, 137, 43, 42, 19, 0, 47246⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win6.o1: S=116, D=158, w=50, t=47, u=21, g=1, A=47246
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 429, 450, 470, 489, 507, 524, 540, 555, 569, 582, 594, 605, 615, 624, 632, 639, 645, 650]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647]
private theorem hMF_o1 : cFastB 50 47 21 208 47 50 = 654 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 654 = 25 := by decide +kernel
private theorem hML_o1 : buildCMid 50 47 21 208 (nmin (158 + 1) 47) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 654 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 158 50 47 21 = (87778, 7985850, 2793639) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 116 50 47 21 80 79 0 = 640979 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 116 50 47 21 79 0 640979 = 2968772 := by decide +kernel
private theorem hTR_o1 : triRankFastB 116 158 50 47 21 = 2968772 := by
  apply triRankFastB_of_chunk
  rw [show 158 + 1 = 80 + 79 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  exact hTR_o1_1
private theorem hPK_o1_0 : pluckerChunk 158 50 47 21 208 1 25 cML_o1 rIL_o1 654 40 218 0 0 = (829801, 4165908) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 158 50 47 21 208 1 25 cML_o1 rIL_o1 654 40 178 829801 4165908 = (3855221, 45105563) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 158 50 47 21 208 1 25 cML_o1 rIL_o1 654 40 138 3855221 45105563 = (6164364, 147385093) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 158 50 47 21 208 1 25 cML_o1 rIL_o1 654 40 98 6164364 147385093 = (7428729, 252081863) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 158 50 47 21 208 1 25 cML_o1 rIL_o1 654 40 58 7428729 252081863 = (7736949, 288194389) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 158 50 47 21 208 1 25 cML_o1 rIL_o1 654 40 18 7736949 288194389 = (7737550, 288285034) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 158 50 47 21 208 1 25 cML_o1 rIL_o1 654 18 0 7737550 288285034 = (7737550, 288285034) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 158 50 47 21 208 1 = (7737550, 288285034) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 50 + 208 = 40 + 218 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 218 = 40 + 178 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 178 = 40 + 138 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 138 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win6.lo win6.hi 1 (win6.ones 1) = true := by
  change rowCheck 2451 2800 1 ⟨116, 158, 50, 47, 21, 1, 47246⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win6.o2: S=124, D=169, w=55, t=52, u=24, g=2, A=60175
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 475, 500, 524, 547, 569, 590, 610, 629, 647, 664, 680, 695, 709, 722, 734, 745, 755, 764, 772, 779, 785, 790]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775]
private theorem hMF_o2 : cFastB 55 52 24 224 52 55 = 794 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 794 = 28 := by decide +kernel
private theorem hML_o2 : buildCMid 55 52 24 224 (nmin (169 + 1) 52) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 794 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 169 55 52 24 = (113302, 11067891, 3984777) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 124 55 52 24 80 90 0 = 734506 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 124 55 52 24 80 10 734506 = 4043142 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 124 55 52 24 10 0 4043142 = 4068937 := by decide +kernel
private theorem hTR_o2 : triRankFastB 124 169 55 52 24 = 4068937 := by
  apply triRankFastB_of_chunk
  rw [show 169 + 1 = 80 + 90 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 90 = 80 + 10 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 169 55 52 24 224 2 28 cML_o2 rIL_o2 794 40 239 0 0 = (889301, 5351099) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 169 55 52 24 224 2 28 cML_o2 rIL_o2 794 40 199 889301 5351099 = (4660202, 55130536) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 169 55 52 24 224 2 28 cML_o2 rIL_o2 794 40 159 4660202 55130536 = (7834174, 186393035) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 169 55 52 24 224 2 28 cML_o2 rIL_o2 794 40 119 7834174 186393035 = (9745294, 339328195) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 169 55 52 24 224 2 28 cML_o2 rIL_o2 794 40 79 9745294 339328195 = (10424174, 418346272) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 169 55 52 24 224 2 28 cML_o2 rIL_o2 794 40 39 10424174 418346272 = (10452395, 422519250) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 169 55 52 24 224 2 28 cML_o2 rIL_o2 794 39 0 10452395 422519250 = (10452395, 422519250) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 169 55 52 24 224 2 = (10452395, 422519250) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 55 + 224 = 40 + 239 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 239 = 40 + 199 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 199 = 40 + 159 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 159 = 40 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 119 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  exact hPK_o2_6
private theorem row_o2_ok : rowCheck win6.lo win6.hi 1 (win6.ones 2) = true := by
  change rowCheck 2451 2800 1 ⟨124, 169, 55, 52, 24, 2, 60175⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win6.o3: S=132, D=180, w=58, t=58, u=25, g=3, A=49093
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 533, 559, 584, 608, 631, 653, 674, 694, 713, 731, 748, 764, 779, 793, 806, 818, 829, 839, 848, 856, 863, 869, 874, 878, 881, 883]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882]
private theorem hMF_o3 : cFastB 58 58 25 238 58 58 = 884 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 884 = 29 := by decide +kernel
private theorem hML_o3 : buildCMid 58 58 25 238 (nmin (180 + 1) 58) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 884 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 180 58 58 25 = (134368, 13974051, 4996862) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 132 58 58 25 80 101 0 = 760188 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 132 58 58 25 80 21 760188 = 4925716 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 132 58 58 25 21 0 4925716 = 5132923 := by decide +kernel
private theorem hTR_o3 : triRankFastB 132 180 58 58 25 = 5132923 := by
  apply triRankFastB_of_chunk
  rw [show 180 + 1 = 80 + 101 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 101 = 80 + 21 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 180 58 58 25 238 3 29 cML_o3 rIL_o3 884 40 256 0 0 = (948801, 6655290) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 180 58 58 25 238 3 29 cML_o3 rIL_o3 884 40 216 948801 6655290 = (5288296, 65805247) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 180 58 58 25 238 3 29 cML_o3 rIL_o3 884 40 176 5288296 65805247 = (9189370, 223773698) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 180 58 58 25 238 3 29 cML_o3 rIL_o3 884 40 136 9189370 223773698 = (11691010, 421837258) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 180 58 58 25 238 3 29 cML_o3 rIL_o3 884 40 96 11691010 421837258 = (12789755, 550068963) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 180 58 58 25 238 3 29 cML_o3 rIL_o3 884 40 56 12789755 550068963 = (12908735, 567793562) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 180 58 58 25 238 3 29 cML_o3 rIL_o3 884 40 16 12908735 567793562 = (12908735, 567793562) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 180 58 58 25 238 3 29 cML_o3 rIL_o3 884 16 0 12908735 567793562 = (12908735, 567793562) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 180 58 58 25 238 3 = (12908735, 567793562) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 58 + 238 = 40 + 256 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 256 = 40 + 216 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 216 = 40 + 176 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 176 = 40 + 136 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 136 = 40 + 96 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 96 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  exact hPK_o3_7
private theorem row_o3_ok : rowCheck win6.lo win6.hi 1 (win6.ones 3) = true := by
  change rowCheck 2451 2800 1 ⟨132, 180, 58, 58, 25, 3, 49093⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win6.o4: S=142, D=194, w=61, t=61, u=27, g=4, A=95691
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 602, 629, 655, 680, 704, 727, 749, 770, 790, 809, 827, 844, 860, 875, 889, 902, 914, 925, 935, 944, 952, 959, 965, 970, 974, 977, 979]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962]
private theorem hMF_o4 : cFastB 61 61 27 255 61 61 = 980 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 980 = 31 := by decide +kernel
private theorem hML_o4 : buildCMid 61 61 27 255 (nmin (194 + 1) 61) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 980 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 194 61 61 27 = (161210, 18013870, 6328252) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 142 61 61 27 80 115 0 = 752910 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 142 61 61 27 80 35 752910 = 5736768 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 142 61 61 27 35 0 5736768 = 6632775 := by decide +kernel
private theorem hTR_o4 : triRankFastB 142 194 61 61 27 = 6632775 := by
  apply triRankFastB_of_chunk
  rw [show 194 + 1 = 80 + 115 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 115 = 80 + 35 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 194 61 61 27 255 4 31 cML_o4 rIL_o4 980 40 276 0 0 = (1026151, 8220798) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 194 61 61 27 255 4 31 cML_o4 rIL_o4 980 40 236 1026151 8220798 = (6059037, 78958412) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 194 61 61 27 255 4 31 cML_o4 rIL_o4 980 40 196 6059037 78958412 = (10913563, 271519437) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 194 61 61 27 255 4 31 cML_o4 rIL_o4 980 40 156 10913563 271519437 = (14224043, 530793677) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 194 61 61 27 255 4 31 cML_o4 rIL_o4 980 40 116 14224043 530793677 = (15967113, 734332791) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 194 61 61 27 255 4 31 cML_o4 rIL_o4 980 40 76 15967113 734332791 = (16353263, 792765110) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 194 61 61 27 255 4 31 cML_o4 rIL_o4 980 40 36 16353263 792765110 = (16353752, 792856625) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 194 61 61 27 255 4 31 cML_o4 rIL_o4 980 36 0 16353752 792856625 = (16353752, 792856625) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 194 61 61 27 255 4 = (16353752, 792856625) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 61 + 255 = 40 + 276 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 276 = 40 + 236 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 236 = 40 + 196 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 196 = 40 + 156 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 156 = 40 + 116 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 116 = 40 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 76 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  exact hPK_o4_7
private theorem row_o4_ok : rowCheck win6.lo win6.hi 1 (win6.ones 4) = true := by
  change rowCheck 2451 2800 1 ⟨142, 194, 61, 61, 27, 4, 95691⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win6.o5: S=154, D=209, w=66, t=66, u=28, g=5, A=41010
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 609, 638, 667, 696, 725, 753, 780, 806, 831, 855, 878, 900, 921, 941, 960, 978, 995, 1011, 1026, 1040, 1053, 1065, 1076, 1086, 1095, 1103, 1110, 1116, 1121, 1125, 1128, 1130]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111]
private theorem hMF_o5 : cFastB 66 66 28 275 66 66 = 1131 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1131 = 33 := by decide +kernel
private theorem hML_o5 : buildCMid 66 66 28 275 (nmin (209 + 1) 66) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1131 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 209 66 66 28 = (200187, 24111412, 8467739) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 154 66 66 28 80 130 0 = 834193 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 154 66 66 28 80 50 834193 = 6637461 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 154 66 66 28 50 0 6637461 = 9003131 := by decide +kernel
private theorem hTR_o5 : triRankFastB 154 209 66 66 28 = 9003131 := by
  apply triRankFastB_of_chunk
  rw [show 209 + 1 = 80 + 130 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 130 = 80 + 50 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 209 66 66 28 275 5 33 cML_o5 rIL_o5 1131 40 301 0 0 = (1109451, 9994395) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 209 66 66 28 275 5 33 cML_o5 rIL_o5 1131 40 261 1109451 9994395 = (6992610, 93945255) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 209 66 66 28 275 5 33 cML_o5 rIL_o5 1131 40 221 6992610 93945255 = (13281396, 328201112) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 209 66 66 28 275 5 33 cML_o5 rIL_o5 1131 40 181 13281396 328201112 = (17813856, 669884352) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 209 66 66 28 275 5 33 cML_o5 rIL_o5 1131 40 141 17813856 669884352 = (20536716, 981481192) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 209 66 66 28 275 5 33 cML_o5 rIL_o5 1131 40 101 20536716 981481192 = (21518992, 1130055086) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 209 66 66 28 275 5 33 cML_o5 rIL_o5 1131 40 61 21518992 1130055086 = (21571957, 1139795915) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 209 66 66 28 275 5 33 cML_o5 rIL_o5 1131 40 21 21571957 1139795915 = (21571957, 1139795915) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 209 66 66 28 275 5 33 cML_o5 rIL_o5 1131 21 0 21571957 1139795915 = (21571957, 1139795915) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 209 66 66 28 275 5 = (21571957, 1139795915) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 66 + 275 = 40 + 301 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 301 = 40 + 261 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 261 = 40 + 221 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 221 = 40 + 181 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 181 = 40 + 141 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 141 = 40 + 101 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 101 = 40 + 61 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 61 = 40 + 21 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  exact hPK_o5_8
private theorem row_o5_ok : rowCheck win6.lo win6.hi 1 (win6.ones 5) = true := by
  change rowCheck 2451 2800 1 ⟨154, 209, 66, 66, 28, 5, 41010⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win6.o6: S=164, D=222, w=70, t=70, u=30, g=6, A=54875
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 682, 713, 744, 775, 806, 836, 865, 893, 920, 946, 971, 995, 1018, 1040, 1061, 1081, 1100, 1118, 1135, 1151, 1166, 1180, 1193, 1205, 1216, 1226, 1235, 1243, 1250, 1256, 1261, 1265, 1268, 1270]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269]
private theorem hMF_o6 : cFastB 70 70 30 292 70 70 = 1271 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1271 = 35 := by decide +kernel
private theorem hML_o6 : buildCMid 70 70 30 292 (nmin (222 + 1) 70) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1271 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 222 70 70 30 = (238948, 30565008, 10735300) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 164 70 70 30 80 143 0 = 890261 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 164 70 70 30 80 63 890261 = 7223838 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 164 70 70 30 63 0 7223838 = 11482420 := by decide +kernel
private theorem hTR_o6 : triRankFastB 164 222 70 70 30 = 11482420 := by
  apply triRankFastB_of_chunk
  rw [show 222 + 1 = 80 + 143 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 143 = 80 + 63 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 222 70 70 30 292 6 35 cML_o6 rIL_o6 1271 40 322 0 0 = (1180851, 11815914) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 222 70 70 30 292 6 35 cML_o6 rIL_o6 1271 40 282 1180851 11815914 = (7780772, 108935693) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 222 70 70 30 292 6 35 cML_o6 rIL_o6 1271 40 242 7780772 108935693 = (15499760, 383748421) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 222 70 70 30 292 6 35 cML_o6 rIL_o6 1271 40 202 15499760 383748421 = (21274210, 806306995) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 222 70 70 30 292 6 35 cML_o6 rIL_o6 1271 40 162 21274210 806306995 = (25015070, 1227160575) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 222 70 70 30 292 6 35 cML_o6 rIL_o6 1271 40 122 25015070 1227160575 = (26739190, 1486513291) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 222 70 70 30 292 6 35 cML_o6 rIL_o6 1271 40 82 26739190 1486513291 = (26989081, 1532552717) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 222 70 70 30 292 6 35 cML_o6 rIL_o6 1271 40 42 26989081 1532552717 = (26989081, 1532552717) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 222 70 70 30 292 6 35 cML_o6 rIL_o6 1271 40 2 26989081 1532552717 = (26989081, 1532552717) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 222 70 70 30 292 6 35 cML_o6 rIL_o6 1271 2 0 26989081 1532552717 = (26989081, 1532552717) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 222 70 70 30 292 6 = (26989081, 1532552717) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 70 + 292 = 40 + 322 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 322 = 40 + 282 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 282 = 40 + 242 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 242 = 40 + 202 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 202 = 40 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 162 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  exact hPK_o6_9
private theorem row_o6_ok : rowCheck win6.lo win6.hi 1 (win6.ones 6) = true := by
  change rowCheck 2451 2800 1 ⟨164, 222, 70, 70, 30, 6, 54875⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win6.o7: S=172, D=234, w=73, t=73, u=32, g=7, A=76207
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 726, 759, 792, 825, 858, 890, 921, 951, 980, 1008, 1035, 1061, 1086, 1110, 1133, 1155, 1176, 1196, 1215, 1233, 1250, 1266, 1281, 1295, 1308, 1320, 1331, 1341, 1350, 1358, 1365, 1371, 1376, 1380, 1383, 1385]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360]
private theorem hMF_o7 : cFastB 73 73 32 307 73 73 = 1386 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1386 = 37 := by decide +kernel
private theorem hML_o7 : buildCMid 73 73 32 307 (nmin (234 + 1) 73) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1386 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 234 73 73 32 = (275121, 37045470, 12926738) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 172 73 73 32 80 155 0 = 875104 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 172 73 73 32 80 75 875104 = 7398506 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 172 73 73 32 75 0 7398506 = 13793048 := by decide +kernel
private theorem hTR_o7 : triRankFastB 172 234 73 73 32 = 13793048 := by
  apply triRankFastB_of_chunk
  rw [show 234 + 1 = 80 + 155 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 155 = 80 + 75 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  exact hTR_o7_2
private theorem hPK_o7_0 : pluckerChunk 234 73 73 32 307 7 37 cML_o7 rIL_o7 1386 40 340 0 0 = (1246301, 13714944) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 234 73 73 32 307 7 37 cML_o7 rIL_o7 1386 40 300 1246301 13714944 = (8438056, 124284112) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 234 73 73 32 307 7 37 cML_o7 rIL_o7 1386 40 260 8438056 124284112 = (17490179, 438995882) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 234 73 73 32 307 7 37 cML_o7 rIL_o7 1386 40 220 17490179 438995882 = (24446053, 939297848) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 234 73 73 32 307 7 37 cML_o7 rIL_o7 1386 40 180 24446053 939297848 = (29184453, 1467168228) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 234 73 73 32 307 7 37 cML_o7 rIL_o7 1386 40 140 29184453 1467168228 = (31707003, 1845513756) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 234 73 73 32 307 7 37 cML_o7 rIL_o7 1386 40 100 31707003 1845513756 = (32323243, 1959927576) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 234 73 73 32 307 7 37 cML_o7 rIL_o7 1386 40 60 32323243 1959927576 = (32327291, 1960823486) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 234 73 73 32 307 7 37 cML_o7 rIL_o7 1386 40 20 32327291 1960823486 = (32327291, 1960823486) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 234 73 73 32 307 7 37 cML_o7 rIL_o7 1386 20 0 32327291 1960823486 = (32327291, 1960823486) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 234 73 73 32 307 7 = (32327291, 1960823486) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 73 + 307 = 40 + 340 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 340 = 40 + 300 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 300 = 40 + 260 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 260 = 40 + 220 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 220 = 40 + 180 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 180 = 40 + 140 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 140 = 40 + 100 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 100 = 40 + 60 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 60 = 40 + 20 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  exact hPK_o7_9
private theorem row_o7_ok : rowCheck win6.lo win6.hi 1 (win6.ones 7) = true := by
  change rowCheck 2451 2800 1 ⟨172, 234, 73, 73, 32, 7, 76207⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win6.o8: S=180, D=245, w=78, t=78, u=34, g=8, A=19442
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 735, 770, 805, 840, 875, 910, 945, 980, 1014, 1047, 1079, 1110, 1140, 1169, 1197, 1224, 1250, 1275, 1299, 1322, 1344, 1365, 1385, 1404, 1422, 1439, 1455, 1470, 1484, 1497, 1509, 1520, 1530, 1539, 1547, 1554, 1560, 1565, 1569, 1572, 1574]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573]
private theorem hMF_o8 : cFastB 78 78 34 323 78 78 = 1575 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1575 = 39 := by decide +kernel
private theorem hML_o8 : buildCMid 78 78 34 323 (nmin (245 + 1) 78) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 1575 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 245 78 78 34 = (326025, 46082400, 16353120) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 180 78 78 34 80 166 0 = 967474 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 180 78 78 34 80 86 967474 = 8080730 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 180 78 78 34 80 6 8080730 = 17018960 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 180 78 78 34 6 0 17018960 = 17028830 := by decide +kernel
private theorem hTR_o8 : triRankFastB 180 245 78 78 34 = 17028830 := by
  apply triRankFastB_of_chunk
  rw [show 245 + 1 = 80 + 166 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 166 = 80 + 86 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 86 = 80 + 6 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 245 78 78 34 323 8 39 cML_o8 rIL_o8 1575 40 361 0 0 = (1305801, 15673635) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 245 78 78 34 323 8 39 cML_o8 rIL_o8 1575 40 321 1305801 15673635 = (9038891, 139929211) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 245 78 78 34 323 8 39 cML_o8 rIL_o8 1575 40 281 9038891 139929211 = (20010076, 497308808) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 245 78 78 34 323 8 39 cML_o8 rIL_o8 1575 40 241 20010076 497308808 = (28669838, 1091031386) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 245 78 78 34 323 8 39 cML_o8 rIL_o8 1575 40 201 28669838 1091031386 = (34811298, 1755023106) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 245 78 78 34 323 8 39 cML_o8 rIL_o8 1575 40 161 34811298 1755023106 = (38432763, 2287892475) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 245 78 78 34 323 8 39 cML_o8 rIL_o8 1575 40 121 38432763 2287892475 = (39688988, 2519299002) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 245 78 78 34 323 8 39 cML_o8 rIL_o8 1575 40 81 39688988 2519299002 = (39757265, 2534186717) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 245 78 78 34 323 8 39 cML_o8 rIL_o8 1575 40 41 39757265 2534186717 = (39757265, 2534186717) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 245 78 78 34 323 8 39 cML_o8 rIL_o8 1575 40 1 39757265 2534186717 = (39757265, 2534186717) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 245 78 78 34 323 8 39 cML_o8 rIL_o8 1575 1 0 39757265 2534186717 = (39757265, 2534186717) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 245 78 78 34 323 8 = (39757265, 2534186717) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 78 + 323 = 40 + 361 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 361 = 40 + 321 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 321 = 40 + 281 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 281 = 40 + 241 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 241 = 40 + 201 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 201 = 40 + 161 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 161 = 40 + 121 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 121 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  exact hPK_o8_10
private theorem row_o8_ok : rowCheck win6.lo win6.hi 1 (win6.ones 8) = true := by
  change rowCheck 2451 2800 1 ⟨180, 245, 78, 78, 34, 8, 19442⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win6.o9: S=162, D=220, w=73, t=73, u=32, g=1, A=797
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
private theorem row_o9_ok : rowCheck win6.lo win6.hi 1 (win6.ones 9) = true := by
  change rowCheck 2451 2800 1 ⟨162, 220, 73, 73, 32, 1, 797⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

-- Row win6.h0: S=42, D=57, w=17, t=17, u=7, g=1, A=76
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87]
private theorem hMF_h0 : cFastB 17 17 7 74 17 17 = 88 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 88 = 9 := by decide +kernel
private theorem hML_h0 : buildCMid 17 17 7 74 (nmin (57 + 1) 17) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 88 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 57 17 17 7 = (4356, 141988, 46772) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 42 17 17 7 58 0 0 = 54795 := by decide +kernel
private theorem hTR_h0 : triRankFastB 42 57 17 17 7 = 54795 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 57 17 17 7 74 1 9 cML_h0 rIL_h0 88 40 51 0 0 = (100644, 942206) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 57 17 17 7 74 1 9 cML_h0 rIL_h0 88 40 11 100644 942206 = (131336, 1938424) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 57 17 17 7 74 1 9 cML_h0 rIL_h0 88 11 0 131336 1938424 = (131336, 1938424) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 57 17 17 7 74 1 = (131336, 1938424) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 17 + 74 = 40 + 51 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 51 = 40 + 11 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  exact hPK_h0_2
private theorem row_h0_ok : rowCheck win6.lo win6.hi 2 (win6.h0) = true := by
  change rowCheck 2451 2800 2 ⟨42, 57, 17, 17, 7, 1, 76⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win6.h1: S=109, D=148, w=47, t=47, u=21, g=15, A=159
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 384, 404, 423, 441, 458, 474, 489, 503, 516, 528, 539, 549, 558, 566, 573, 579, 584, 588, 591, 593]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510, 540, 570]
private theorem hMF_h1 : cFastB 47 47 21 195 47 47 = 594 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 594 = 24 := by decide +kernel
private theorem hML_h1 : buildCMid 47 47 21 195 (nmin (148 + 1) 47) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 15 594 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 148 47 47 21 = (74547, 6362433, 2252393) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 109 47 47 21 80 69 0 = 635134 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 109 47 47 21 69 0 635134 = 2374630 := by decide +kernel
private theorem hTR_h1 : triRankFastB 109 148 47 47 21 = 2374630 := by
  apply triRankFastB_of_chunk
  rw [show 148 + 1 = 80 + 69 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  exact hTR_h1_1
private theorem hPK_h1_0 : pluckerChunk 148 47 47 21 195 15 24 cML_h1 rIL_h1 594 40 202 0 0 = (687001, 13073786) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 148 47 47 21 195 15 24 cML_h1 rIL_h1 594 40 162 687001 13073786 = (2808532, 83427471) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 148 47 47 21 195 15 24 cML_h1 rIL_h1 594 40 122 2808532 83427471 = (4055892, 171871771) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 148 47 47 21 195 15 24 cML_h1 rIL_h1 594 40 82 4055892 171871771 = (4385352, 206847616) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 148 47 47 21 195 15 24 cML_h1 rIL_h1 594 40 42 4385352 206847616 = (4385616, 206885193) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 148 47 47 21 195 15 24 cML_h1 rIL_h1 594 40 2 4385616 206885193 = (4385616, 206885193) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 148 47 47 21 195 15 24 cML_h1 rIL_h1 594 2 0 4385616 206885193 = (4385616, 206885193) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 148 47 47 21 195 15 = (4385616, 206885193) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 47 + 195 = 40 + 202 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 202 = 40 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 162 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  exact hPK_h1_6
private theorem row_h1_ok : rowCheck win6.lo win6.hi 2 (win6.h1) = true := by
  change rowCheck 2451 2800 2 ⟨109, 148, 47, 47, 21, 15, 159⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win6_ok : windowCheck win6 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
