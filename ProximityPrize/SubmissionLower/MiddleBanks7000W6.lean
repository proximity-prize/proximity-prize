import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win6.o0: S=96, D=131, w=41, t=40, u=18, g=0, A=796319
private def cML_o0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 303, 320, 336, 351, 365, 378, 390, 401, 411, 420, 428, 435, 441, 446, 450, 453]
private def rIL_o0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342, 361, 380, 400, 420, 441]
private theorem hMF_o0 : cFastB 41 40 18 172 40 41 = 455 := by decide +kernel
private theorem hsB_o0 : Nat.sqrt 455 = 21 := by decide +kernel
private theorem hML_o0 : buildCMid 41 40 18 172 (nmin (131 + 1) 40) 0 = cML_o0 := by decide +kernel
private theorem hRL_o0 : buildRInf 0 455 200 1 = rIL_o0 := by decide +kernel
private theorem hTS_o0 : triStatsFast 131 41 40 18 = (50753, 3825842, 1333527) := by decide +kernel
private theorem hTR_o0_0 : triRankChunk 96 41 40 18 80 52 0 = 537561 := by decide +kernel
private theorem hTR_o0_1 : triRankChunk 96 41 40 18 52 0 537561 = 1420207 := by decide +kernel
private theorem hTR_o0 : triRankFastB 96 131 41 40 18 = 1420207 := by
  apply triRankFastB_of_chunk
  rw [show 131 + 1 = 80 + 52 by decide, triRankChunk_add, Nat.zero_add, hTR_o0_0]
  exact hTR_o0_1
private theorem hPK_o0_0 : pluckerChunk 131 41 40 18 172 0 21 cML_o0 rIL_o0 455 40 173 0 0 = (674763, 2721453) := by decide +kernel
private theorem hPK_o0_1 : pluckerChunk 131 41 40 18 172 0 21 cML_o0 rIL_o0 455 40 133 674763 2721453 = (2401884, 30139784) := by decide +kernel
private theorem hPK_o0_2 : pluckerChunk 131 41 40 18 172 0 21 cML_o0 rIL_o0 455 40 93 2401884 30139784 = (3465744, 83976584) := by decide +kernel
private theorem hPK_o0_3 : pluckerChunk 131 41 40 18 172 0 21 cML_o0 rIL_o0 455 40 53 3465744 83976584 = (3818404, 114442940) := by decide +kernel
private theorem hPK_o0_4 : pluckerChunk 131 41 40 18 172 0 21 cML_o0 rIL_o0 455 40 13 3818404 114442940 = (3825082, 115223018) := by decide +kernel
private theorem hPK_o0_5 : pluckerChunk 131 41 40 18 172 0 21 cML_o0 rIL_o0 455 13 0 3825082 115223018 = (3825082, 115223018) := by decide +kernel
private theorem hPK_o0 : pluckerUGFast 131 41 40 18 172 0 = (3825082, 115223018) := by
  apply pluckerUGFast_of_chunk hMF_o0 hsB_o0 hML_o0 hRL_o0
  rw [show 41 + 172 = 40 + 173 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_0]
  rw [show 173 = 40 + 133 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_1]
  rw [show 133 = 40 + 93 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_2]
  rw [show 93 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_3]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_4]
  exact hPK_o0_5
private theorem row_o0_ok : rowCheck win6.lo win6.hi 1 (win6.ones 0) = true := by
  change rowCheck 2951 3100 1 ⟨96, 131, 41, 40, 18, 0, 796319⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win6.o1: S=108, D=147, w=46, t=46, u=20, g=1, A=74289
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 377, 396, 414, 431, 447, 462, 476, 489, 501, 512, 522, 531, 539, 546, 552, 557, 561, 564, 566]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549]
private theorem hMF_o1 : cFastB 46 46 20 193 46 46 = 567 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 567 = 23 := by decide +kernel
private theorem hML_o1 : buildCMid 46 46 20 193 (nmin (147 + 1) 46) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 567 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 147 46 46 20 = (70875, 5996781, 2091187) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 108 46 46 20 80 68 0 = 600621 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 108 46 46 20 68 0 600621 = 2235699 := by decide +kernel
private theorem hTR_o1 : triRankFastB 108 147 46 46 20 = 2235699 := by
  apply triRankFastB_of_chunk
  rw [show 147 + 1 = 80 + 68 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  exact hTR_o1_1
private theorem hPK_o1_0 : pluckerChunk 147 46 46 20 193 1 23 cML_o1 rIL_o1 567 40 199 0 0 = (764351, 3840429) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 147 46 46 20 193 1 23 cML_o1 rIL_o1 567 40 159 764351 3840429 = (3206575, 40472961) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 147 46 46 20 193 1 23 cML_o1 rIL_o1 567 40 119 3206575 40472961 = (4907318, 122228603) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 147 46 46 20 193 1 23 cML_o1 rIL_o1 567 40 79 4907318 122228603 = (5702498, 190510621) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 147 46 46 20 193 1 23 cML_o1 rIL_o1 567 40 39 5702498 190510621 = (5799588, 201918225) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 147 46 46 20 193 1 23 cML_o1 rIL_o1 567 39 0 5799588 201918225 = (5799588, 201918225) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 147 46 46 20 193 1 = (5799588, 201918225) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 46 + 193 = 40 + 199 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 199 = 40 + 159 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 159 = 40 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 119 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  exact hPK_o1_5
private theorem row_o1_ok : rowCheck win6.lo win6.hi 1 (win6.ones 1) = true := by
  change rowCheck 2951 3100 1 ⟨108, 147, 46, 46, 20, 1, 74289⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win6.o2: S=123, D=167, w=53, t=52, u=23, g=2, A=4266
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 468, 491, 513, 534, 554, 573, 591, 608, 624, 639, 653, 666, 678, 689, 699, 708, 716, 723, 729, 734, 738, 741]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720]
private theorem hMF_o2 : cFastB 53 52 23 220 52 53 = 743 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 743 = 27 := by decide +kernel
private theorem hML_o2 : buildCMid 53 52 23 220 (nmin (167 + 1) 52) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 743 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 167 53 52 23 = (105161, 10125218, 3573773) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 123 53 52 23 80 88 0 = 699271 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 123 53 52 23 80 8 699271 = 3764180 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 123 53 52 23 8 0 3764180 = 3778310 := by decide +kernel
private theorem hTR_o2 : triRankFastB 123 167 53 52 23 = 3778310 := by
  apply triRankFastB_of_chunk
  rw [show 167 + 1 = 80 + 88 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 88 = 80 + 8 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 167 53 52 23 220 2 27 cML_o2 rIL_o2 743 40 233 0 0 = (877401, 5280021) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 167 53 52 23 220 2 27 cML_o2 rIL_o2 743 40 193 877401 5280021 = (4420187, 54079600) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 167 53 52 23 220 2 27 cML_o2 rIL_o2 743 40 153 4420187 54079600 = (7297523, 178557042) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 167 53 52 23 220 2 27 cML_o2 rIL_o2 743 40 113 7297523 178557042 = (8990503, 317342842) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 167 53 52 23 220 2 27 cML_o2 rIL_o2 743 40 73 8990503 317342842 = (9542096, 382388812) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 167 53 52 23 220 2 27 cML_o2 rIL_o2 743 40 33 9542096 382388812 = (9556012, 384469693) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 167 53 52 23 220 2 27 cML_o2 rIL_o2 743 33 0 9556012 384469693 = (9556012, 384469693) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 167 53 52 23 220 2 = (9556012, 384469693) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 53 + 220 = 40 + 233 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 233 = 40 + 193 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 193 = 40 + 153 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 153 = 40 + 113 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 113 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  exact hPK_o2_6
private theorem row_o2_ok : rowCheck win6.lo win6.hi 1 (win6.ones 2) = true := by
  change rowCheck 2951 3100 1 ⟨123, 167, 53, 52, 23, 2, 4266⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win6.o3: S=135, D=184, w=58, t=56, u=25, g=3, A=5260
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 533, 559, 584, 608, 631, 653, 674, 694, 713, 731, 748, 764, 779, 793, 806, 818, 829, 839, 848, 856, 863, 869, 874, 878]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852]
private theorem hMF_o3 : cFastB 58 56 25 242 56 58 = 881 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 881 = 29 := by decide +kernel
private theorem hML_o3 : buildCMid 58 56 25 242 (nmin (184 + 1) 56) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 881 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 184 58 56 25 = (137521, 14573156, 5109820) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 135 58 56 25 80 105 0 = 727556 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 135 58 56 25 80 25 727556 = 5057503 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 135 58 56 25 25 0 5057503 = 5399728 := by decide +kernel
private theorem hTR_o3 : triRankFastB 135 184 58 56 25 = 5399728 := by
  apply triRankFastB_of_chunk
  rw [show 184 + 1 = 80 + 105 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 105 = 80 + 25 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 184 58 56 25 242 3 29 cML_o3 rIL_o3 881 40 260 0 0 = (972601, 6821246) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 184 58 56 25 242 3 29 cML_o3 rIL_o3 881 40 220 972601 6821246 = (5427578, 67653134) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 184 58 56 25 242 3 29 cML_o3 rIL_o3 881 40 180 5427578 67653134 = (9455046, 231387064) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 184 58 56 25 242 3 29 cML_o3 rIL_o3 881 40 140 9455046 231387064 = (12086826, 440445024) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 184 58 56 25 242 3 29 cML_o3 rIL_o3 881 40 100 12086826 440445024 = (13314771, 584435644) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 184 58 56 25 242 3 29 cML_o3 rIL_o3 881 40 60 13314771 584435644 = (13482816, 609635084) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 184 58 56 25 242 3 29 cML_o3 rIL_o3 881 40 20 13482816 609635084 = (13482816, 609635084) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 184 58 56 25 242 3 29 cML_o3 rIL_o3 881 20 0 13482816 609635084 = (13482816, 609635084) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 184 58 56 25 242 3 = (13482816, 609635084) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 58 + 242 = 40 + 260 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 260 = 40 + 220 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 220 = 40 + 180 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 180 = 40 + 140 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 140 = 40 + 100 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 100 = 40 + 60 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 60 = 40 + 20 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  exact hPK_o3_7
private theorem row_o3_ok : rowCheck win6.lo win6.hi 1 (win6.ones 3) = true := by
  change rowCheck 2951 3100 1 ⟨135, 184, 58, 56, 25, 3, 5260⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win6.o4: S=144, D=196, w=62, t=61, u=27, g=4, A=5943
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 602, 630, 657, 683, 708, 732, 755, 777, 798, 818, 837, 855, 872, 888, 903, 917, 930, 942, 953, 963, 972, 980, 987, 993, 998, 1002, 1005]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994]
private theorem hMF_o4 : cFastB 62 61 27 258 61 62 = 1007 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1007 = 31 := by decide +kernel
private theorem hML_o4 : buildCMid 62 61 27 258 (nmin (196 + 1) 61) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1007 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 196 62 61 27 = (167193, 18887037, 6656610) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 144 62 61 27 80 117 0 = 784452 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 144 62 61 27 80 37 784452 = 5953667 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 144 62 61 27 37 0 5953667 = 7004672 := by decide +kernel
private theorem hTR_o4 : triRankFastB 144 196 62 61 27 = 7004672 := by
  apply triRankFastB_of_chunk
  rw [show 196 + 1 = 80 + 117 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 117 = 80 + 37 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 196 62 61 27 258 4 31 cML_o4 rIL_o4 1007 40 280 0 0 = (1038051, 8315676) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 196 62 61 27 258 4 31 cML_o4 rIL_o4 1007 40 240 1038051 8315676 = (6209319, 80048482) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 196 62 61 27 258 4 31 cML_o4 rIL_o4 1007 40 200 6209319 80048482 = (11295486, 277462461) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 196 62 61 27 258 4 31 cML_o4 rIL_o4 1007 40 160 11295486 277462461 = (14799906, 548515981) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 196 62 61 27 258 4 31 cML_o4 rIL_o4 1007 40 120 14799906 548515981 = (16693377, 768001179) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 196 62 61 27 258 4 31 cML_o4 rIL_o4 1007 40 80 16693377 768001179 = (17157927, 838121417) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 196 62 61 27 258 4 31 cML_o4 rIL_o4 1007 40 40 17157927 838121417 = (17160037, 838512875) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 196 62 61 27 258 4 31 cML_o4 rIL_o4 1007 40 0 17160037 838512875 = (17160037, 838512875) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 196 62 61 27 258 4 = (17160037, 838512875) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 62 + 258 = 40 + 280 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 280 = 40 + 240 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 240 = 40 + 200 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 200 = 40 + 160 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 160 = 40 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 120 = 40 + 80 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 80 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  exact hPK_o4_7
private theorem row_o4_ok : rowCheck win6.lo win6.hi 1 (win6.ones 4) = true := by
  change rowCheck 2951 3100 1 ⟨144, 196, 62, 61, 27, 4, 5943⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win6.o5: S=155, D=211, w=67, t=65, u=29, g=5, A=6657
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 675, 705, 735, 764, 792, 819, 845, 870, 894, 917, 939, 960, 980, 999, 1017, 1034, 1050, 1065, 1079, 1092, 1104, 1115, 1125, 1134, 1142, 1149, 1155, 1160, 1164]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145]
private theorem hMF_o5 : cFastB 67 65 29 278 65 67 = 1167 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1167 = 34 := by decide +kernel
private theorem hML_o5 : buildCMid 67 65 29 278 (nmin (211 + 1) 65) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1167 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 211 67 65 29 = (208408, 25352778, 8957217) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 155 67 65 29 80 132 0 = 839358 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 155 67 65 29 80 52 839358 = 6762790 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 155 67 65 29 52 0 6762790 = 9388850 := by decide +kernel
private theorem hTR_o5 : triRankFastB 155 211 67 65 29 = 9388850 := by
  apply triRankFastB_of_chunk
  rw [show 211 + 1 = 80 + 132 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 132 = 80 + 52 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 211 67 65 29 278 5 34 cML_o5 rIL_o5 1167 40 305 0 0 = (1121351, 10101173) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 211 67 65 29 278 5 34 cML_o5 rIL_o5 1167 40 265 1121351 10101173 = (7160755, 95136154) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 211 67 65 29 278 5 34 cML_o5 rIL_o5 1167 40 225 7160755 95136154 = (13767070, 335260026) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 211 67 65 29 278 5 34 cML_o5 rIL_o5 1167 40 185 13767070 335260026 = (18568730, 692055286) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 211 67 65 29 278 5 34 cML_o5 rIL_o5 1167 40 145 18568730 692055286 = (21503190, 1024842546) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 211 67 65 29 278 5 34 cML_o5 rIL_o5 1167 40 105 21503190 1024842546 = (22626566, 1193848049) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 211 67 65 29 278 5 34 cML_o5 rIL_o5 1167 40 65 22626566 1193848049 = (22705580, 1208317295) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 211 67 65 29 278 5 34 cML_o5 rIL_o5 1167 40 25 22705580 1208317295 = (22705580, 1208317295) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 211 67 65 29 278 5 34 cML_o5 rIL_o5 1167 25 0 22705580 1208317295 = (22705580, 1208317295) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 211 67 65 29 278 5 = (22705580, 1208317295) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 67 + 278 = 40 + 305 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 305 = 40 + 265 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 265 = 40 + 225 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 225 = 40 + 185 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 185 = 40 + 145 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 145 = 40 + 105 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 105 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  exact hPK_o5_8
private theorem row_o5_ok : rowCheck win6.lo win6.hi 1 (win6.ones 5) = true := by
  change rowCheck 2951 3100 1 ⟨155, 211, 67, 65, 29, 5, 6657⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win6.o6: S=163, D=222, w=70, t=69, u=30, g=6, A=15944
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 682, 713, 744, 775, 806, 836, 865, 893, 920, 946, 971, 995, 1018, 1040, 1061, 1081, 1100, 1118, 1135, 1151, 1166, 1180, 1193, 1205, 1216, 1226, 1235, 1243, 1250, 1256, 1261, 1265, 1268]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269]
private theorem hMF_o6 : cFastB 70 69 30 292 69 70 = 1270 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1270 = 35 := by decide +kernel
private theorem hML_o6 : buildCMid 70 69 30 292 (nmin (222 + 1) 69) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1270 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 222 70 69 30 = (238795, 30542670, 10724590) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 163 70 69 30 80 143 0 = 855286 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 163 70 69 30 80 63 855286 = 7090037 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 163 70 69 30 63 0 7090037 = 11312947 := by decide +kernel
private theorem hTR_o6 : triRankFastB 163 222 70 69 30 = 11312947 := by
  apply triRankFastB_of_chunk
  rw [show 222 + 1 = 80 + 143 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 143 = 80 + 63 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 222 70 69 30 292 6 35 cML_o6 rIL_o6 1270 40 322 0 0 = (1180851, 11815914) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 222 70 69 30 292 6 35 cML_o6 rIL_o6 1270 40 282 1180851 11815914 = (7779242, 108934181) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 222 70 69 30 292 6 35 cML_o6 rIL_o6 1270 40 242 7779242 108934181 = (15492110, 383718728) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 222 70 69 30 292 6 35 cML_o6 rIL_o6 1270 40 202 15492110 383718728 = (21261106, 806125828) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 222 70 69 30 292 6 35 cML_o6 rIL_o6 1270 40 162 21261106 806125828 = (24998106, 1226700528) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 222 70 69 30 292 6 35 cML_o6 rIL_o6 1270 40 122 24998106 1226700528 = (26719966, 1485775904) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 222 70 69 30 292 6 35 cML_o6 rIL_o6 1270 40 82 26719966 1485775904 = (26969191, 1531699128) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 222 70 69 30 292 6 35 cML_o6 rIL_o6 1270 40 42 26969191 1531699128 = (26969191, 1531699128) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 222 70 69 30 292 6 35 cML_o6 rIL_o6 1270 40 2 26969191 1531699128 = (26969191, 1531699128) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 222 70 69 30 292 6 35 cML_o6 rIL_o6 1270 2 0 26969191 1531699128 = (26969191, 1531699128) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 222 70 69 30 292 6 = (26969191, 1531699128) := by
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
  change rowCheck 2951 3100 1 ⟨163, 222, 70, 69, 30, 6, 15944⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win6.o7: S=177, D=241, w=76, t=74, u=32, g=7, A=8298
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 726, 759, 792, 825, 858, 891, 924, 957, 989, 1020, 1050, 1079, 1107, 1134, 1160, 1185, 1209, 1232, 1254, 1275, 1295, 1314, 1332, 1349, 1365, 1380, 1394, 1407, 1419, 1430, 1440, 1449, 1457, 1464, 1470, 1475, 1479]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476]
private theorem hMF_o7 : cFastB 76 74 32 317 74 76 = 1482 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1482 = 38 := by decide +kernel
private theorem hML_o7 : buildCMid 76 74 32 317 (nmin (241 + 1) 74) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1482 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 241 76 74 32 = (302440, 41988492, 14715081) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 177 76 74 32 80 162 0 = 910640 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 177 76 74 32 80 82 910640 = 7693830 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 177 76 74 32 80 2 7693830 = 15561153 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 177 76 74 32 2 0 15561153 = 15561858 := by decide +kernel
private theorem hTR_o7 : triRankFastB 177 241 76 74 32 = 15561858 := by
  apply triRankFastB_of_chunk
  rw [show 241 + 1 = 80 + 162 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 162 = 80 + 82 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 82 = 80 + 2 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 241 76 74 32 317 7 38 cML_o7 rIL_o7 1482 40 353 0 0 = (1287951, 14171967) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 241 76 74 32 317 7 38 cML_o7 rIL_o7 1482 40 313 1287951 14171967 = (8835233, 128874232) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 241 76 74 32 317 7 38 cML_o7 rIL_o7 1482 40 273 8835233 128874232 = (18972441, 460756771) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 241 76 74 32 317 7 38 cML_o7 rIL_o7 1482 40 233 18972441 460756771 = (26918192, 1009039758) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 241 76 74 32 317 7 38 cML_o7 rIL_o7 1482 40 193 26918192 1009039758 = (32493592, 1614196518) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 241 76 74 32 317 7 38 cML_o7 rIL_o7 1482 40 153 32493592 1614196518 = (35697873, 2086647045) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 241 76 74 32 317 7 38 cML_o7 rIL_o7 1482 40 113 35697873 2086647045 = (36719243, 2274733013) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 241 76 74 32 317 7 38 cML_o7 rIL_o7 1482 40 73 36719243 2274733013 = (36756344, 2282822763) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 241 76 74 32 317 7 38 cML_o7 rIL_o7 1482 40 33 36756344 2282822763 = (36756344, 2282822763) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 241 76 74 32 317 7 38 cML_o7 rIL_o7 1482 33 0 36756344 2282822763 = (36756344, 2282822763) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 241 76 74 32 317 7 = (36756344, 2282822763) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 76 + 317 = 40 + 353 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 353 = 40 + 313 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 313 = 40 + 273 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 273 = 40 + 233 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 233 = 40 + 193 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 193 = 40 + 153 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 153 = 40 + 113 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 113 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  exact hPK_o7_9
private theorem row_o7_ok : rowCheck win6.lo win6.hi 1 (win6.ones 7) = true := by
  change rowCheck 2951 3100 1 ⟨177, 241, 76, 74, 32, 7, 8298⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win6.o8: S=214, D=292, w=92, t=87, u=40, g=11, A=34384
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 902, 943, 984, 1025, 1066, 1107, 1148, 1189, 1230, 1271, 1312, 1353, 1393, 1432, 1470, 1507, 1543, 1578, 1612, 1645, 1677, 1708, 1738, 1767, 1795, 1822, 1848, 1873, 1897, 1920, 1942, 1963, 1983, 2002, 2020, 2037, 2053, 2068, 2082, 2095, 2107, 2118, 2128, 2137, 2145, 2152]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308, 331, 354, 378, 402, 427, 452, 478, 504, 531, 558, 586, 614, 643, 672, 702, 732, 763, 794, 826, 858, 891, 924, 958, 992, 1027, 1062, 1098, 1134, 1171, 1208, 1246, 1284, 1323, 1362, 1402, 1442, 1483, 1524, 1566, 1608, 1651, 1694, 1738, 1782, 1827, 1872, 1918, 1964, 2011, 2058, 2106, 2154]
private theorem hMF_o8 : cFastB 92 87 40 384 87 92 = 2158 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 2158 = 46 := by decide +kernel
private theorem hML_o8 : buildCMid 92 87 40 384 (nmin (292 + 1) 87) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 11 2158 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 292 92 87 40 = (533676, 89718713, 31499009) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 214 92 87 40 80 213 0 = 1038223 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 214 92 87 40 80 133 1038223 = 9133273 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 214 92 87 40 80 53 9133273 = 28572473 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 214 92 87 40 53 0 28572473 = 33103629 := by decide +kernel
private theorem hTR_o8 : triRankFastB 214 292 92 87 40 = 33103629 := by
  apply triRankFastB_of_chunk
  rw [show 292 + 1 = 80 + 213 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 213 = 80 + 133 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 133 = 80 + 53 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 292 92 87 40 384 11 46 cML_o8 rIL_o8 2158 40 436 0 0 = (1567601, 23510954) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 292 92 87 40 384 11 46 cML_o8 rIL_o8 2158 40 396 1567601 23510954 = (11055691, 203480344) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 292 92 87 40 384 11 46 cML_o8 rIL_o8 2158 40 356 11055691 203480344 = (29316536, 731497043) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 292 92 87 40 384 11 46 cML_o8 rIL_o8 2158 40 316 29316536 731497043 = (45413123, 1700949830) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 292 92 87 40 384 11 46 cML_o8 rIL_o8 2158 40 276 45413123 1700949830 = (58093723, 2962761390) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 292 92 87 40 384 11 46 cML_o8 rIL_o8 2158 40 236 58093723 2962761390 = (67321523, 4247027350) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 292 92 87 40 384 11 46 cML_o8 rIL_o8 2158 40 196 67321523 4247027350 = (73096523, 5277523710) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 292 92 87 40 384 11 46 cML_o8 rIL_o8 2158 40 156 73096523 5277523710 = (75539562, 5806297408) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 292 92 87 40 384 11 46 cML_o8 rIL_o8 2158 40 116 75539562 5806297408 = (75857058, 5886218067) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 292 92 87 40 384 11 46 cML_o8 rIL_o8 2158 40 76 75857058 5886218067 = (75857058, 5886218067) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 292 92 87 40 384 11 46 cML_o8 rIL_o8 2158 40 36 75857058 5886218067 = (75857058, 5886218067) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 292 92 87 40 384 11 46 cML_o8 rIL_o8 2158 36 0 75857058 5886218067 = (75857058, 5886218067) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 292 92 87 40 384 11 = (75857058, 5886218067) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 92 + 384 = 40 + 436 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 436 = 40 + 396 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 396 = 40 + 356 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 356 = 40 + 316 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 316 = 40 + 276 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 276 = 40 + 236 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 236 = 40 + 196 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 196 = 40 + 156 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 156 = 40 + 116 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 116 = 40 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 76 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  exact hPK_o8_11
private theorem row_o8_ok : rowCheck win6.lo win6.hi 1 (win6.ones 8) = true := by
  change rowCheck 2951 3100 1 ⟨214, 292, 92, 87, 40, 11, 34384⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win6.h0: S=37, D=50, w=15, t=15, u=6, g=1, A=70
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 55, 60, 64, 67, 69]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69]
private theorem hMF_h0 : cFastB 15 15 6 65 15 15 = 70 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 70 = 8 := by decide +kernel
private theorem hML_h0 : buildCMid 15 15 6 65 (nmin (50 + 1) 15) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 70 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 50 15 15 6 = (3045, 87115, 28679) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 37 15 15 6 51 0 0 = 33998 := by decide +kernel
private theorem hTR_h0 : triRankFastB 37 50 15 15 6 = 33998 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 50 15 15 6 65 1 8 cML_h0 rIL_h0 70 40 40 0 0 = (68299, 678516) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 50 15 15 6 65 1 8 cML_h0 rIL_h0 70 40 0 68299 678516 = (79842, 1048454) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 50 15 15 6 65 1 = (79842, 1048454) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 15 + 65 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  exact hPK_h0_1
private theorem row_h0_ok : rowCheck win6.lo win6.hi 2 (win6.h0) = true := by
  change rowCheck 2951 3100 2 ⟨37, 50, 15, 15, 6, 1, 70⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win6.h1: S=106, D=144, w=46, t=46, u=20, g=13, A=139
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 377, 396, 414, 431, 447, 462, 476, 489, 501, 512, 522, 531, 539, 546, 552, 557, 561, 564, 566]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352, 377, 403, 429, 456, 483, 511, 539]
private theorem hMF_h1 : cFastB 46 46 20 190 46 46 = 567 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 567 = 23 := by decide +kernel
private theorem hML_h1 : buildCMid 46 46 20 190 (nmin (144 + 1) 46) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 13 567 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 144 46 46 20 = (69174, 5748435, 2039674) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 106 46 46 20 80 65 0 = 623847 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 106 46 46 20 65 0 623847 = 2139837 := by decide +kernel
private theorem hTR_h1 : triRankFastB 106 144 46 46 20 = 2139837 := by
  apply triRankFastB_of_chunk
  rw [show 144 + 1 = 80 + 65 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  exact hTR_h1_1
private theorem hPK_h1_0 : pluckerChunk 144 46 46 20 190 13 23 cML_h1 rIL_h1 567 40 196 0 0 = (675101, 11497806) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 144 46 46 20 190 13 23 cML_h1 rIL_h1 567 40 156 675101 11497806 = (2669064, 74382650) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 144 46 46 20 190 13 23 cML_h1 rIL_h1 567 40 116 2669064 74382650 = (3812724, 153682430) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 144 46 46 20 190 13 23 cML_h1 rIL_h1 567 40 76 3812724 153682430 = (4091009, 182648251) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 144 46 46 20 190 13 23 cML_h1 rIL_h1 567 40 36 4091009 182648251 = (4091037, 182652206) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 144 46 46 20 190 13 23 cML_h1 rIL_h1 567 36 0 4091037 182652206 = (4091037, 182652206) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 144 46 46 20 190 13 = (4091037, 182652206) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 46 + 190 = 40 + 196 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 196 = 40 + 156 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 156 = 40 + 116 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 116 = 40 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 76 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  exact hPK_h1_5
private theorem row_h1_ok : rowCheck win6.lo win6.hi 2 (win6.h1) = true := by
  change rowCheck 2951 3100 2 ⟨106, 144, 46, 46, 20, 13, 139⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win6_ok : windowCheck win6 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
