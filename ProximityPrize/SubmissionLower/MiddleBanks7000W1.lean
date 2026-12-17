import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win1.o0: S=96, D=131, w=41, t=40, u=18, g=0, A=173625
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
private theorem row_o0_ok : rowCheck win1.lo win1.hi 1 (win1.ones 0) = true := by
  change rowCheck 1821 1970 1 ⟨96, 131, 41, 40, 18, 0, 173625⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win1.o1: S=105, D=143, w=45, t=44, u=19, g=1, A=12259
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 369, 387, 404, 420, 435, 449, 462, 474, 485, 495, 504, 512, 519, 525, 530, 534, 537]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526]
private theorem hMF_o1 : cFastB 45 44 19 188 44 45 = 539 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 539 = 23 := by decide +kernel
private theorem hML_o1 : buildCMid 45 44 19 188 (nmin (143 + 1) 44) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 539 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 143 45 44 19 = (65511, 5394564, 1882755) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 105 45 44 19 80 64 0 = 587511 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 105 45 44 19 64 0 587511 = 2006932 := by decide +kernel
private theorem hTR_o1 : triRankFastB 105 143 45 44 19 = 2006932 := by
  apply triRankFastB_of_chunk
  rw [show 143 + 1 = 80 + 64 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  exact hTR_o1_1
private theorem hPK_o1_0 : pluckerChunk 143 45 44 19 188 1 23 cML_o1 rIL_o1 539 40 193 0 0 = (740551, 3722073) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 143 45 44 19 188 1 23 cML_o1 rIL_o1 539 40 153 740551 3722073 = (2987108, 38710677) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 143 45 44 19 188 1 23 cML_o1 rIL_o1 539 40 113 2987108 38710677 = (4500810, 113291176) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 143 45 44 19 188 1 23 cML_o1 rIL_o1 539 40 73 4500810 113291176 = (5155691, 170040910) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 143 45 44 19 188 1 23 cML_o1 rIL_o1 539 40 33 5155691 170040910 = (5211630, 176620545) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 143 45 44 19 188 1 23 cML_o1 rIL_o1 539 33 0 5211630 176620545 = (5211630, 176620545) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 143 45 44 19 188 1 = (5211630, 176620545) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 45 + 188 = 40 + 193 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 193 = 40 + 153 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 153 = 40 + 113 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 113 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  exact hPK_o1_5
private theorem row_o1_ok : rowCheck win1.lo win1.hi 1 (win1.ones 1) = true := by
  change rowCheck 1821 1970 1 ⟨105, 143, 45, 44, 19, 1, 12259⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win1.o2: S=116, D=158, w=49, t=48, u=21, g=2, A=2442
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 428, 448, 467, 485, 502, 518, 533, 547, 560, 572, 583, 593, 602, 610, 617, 623, 628, 632, 635]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616]
private theorem hMF_o2 : cFastB 49 48 21 207 48 49 = 637 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 637 = 25 := by decide +kernel
private theorem hML_o2 : buildCMid 49 48 21 207 (nmin (158 + 1) 48) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 637 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 158 49 48 21 = (85701, 7783699, 2689456) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 116 49 48 21 80 79 0 = 619229 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 116 49 48 21 79 0 619229 = 2904691 := by decide +kernel
private theorem hTR_o2 : triRankFastB 116 158 49 48 21 = 2904691 := by
  apply triRankFastB_of_chunk
  rw [show 158 + 1 = 80 + 79 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  exact hTR_o2_1
private theorem hPK_o2_0 : pluckerChunk 158 49 48 21 207 2 25 cML_o2 rIL_o2 637 40 216 0 0 = (823851, 4960170) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 158 49 48 21 207 2 25 cML_o2 rIL_o2 637 40 176 823851 4960170 = (3749061, 49684483) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 158 49 48 21 207 2 25 cML_o2 rIL_o2 637 40 136 3749061 49684483 = (5922273, 153048569) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 158 49 48 21 207 2 25 cML_o2 rIL_o2 637 40 96 5922273 153048569 = (7076989, 252378713) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 158 49 48 21 207 2 25 cML_o2 rIL_o2 637 40 56 7076989 252378713 = (7323319, 281881402) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 158 49 48 21 207 2 25 cML_o2 rIL_o2 637 40 16 7323319 281881402 = (7323340, 281884671) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 158 49 48 21 207 2 25 cML_o2 rIL_o2 637 16 0 7323340 281884671 = (7323340, 281884671) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 158 49 48 21 207 2 = (7323340, 281884671) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 49 + 207 = 40 + 216 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 216 = 40 + 176 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 176 = 40 + 136 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 136 = 40 + 96 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 96 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  exact hPK_o2_6
private theorem row_o2_ok : rowCheck win1.lo win1.hi 1 (win1.ones 2) = true := by
  change rowCheck 1821 1970 1 ⟨116, 158, 49, 48, 21, 2, 2442⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win1.o3: S=123, D=167, w=53, t=52, u=22, g=3, A=2574
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 437, 460, 483, 505, 526, 546, 565, 583, 600, 616, 631, 645, 658, 670, 681, 691, 700, 708, 715, 721, 726, 730, 733]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711]
private theorem hMF_o3 : cFastB 53 52 22 220 52 53 = 735 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 735 = 27 := by decide +kernel
private theorem hML_o3 : buildCMid 53 52 22 220 (nmin (167 + 1) 52) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 735 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 167 53 52 22 = (104029, 10015718, 3517781) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 123 53 52 22 80 88 0 = 691931 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 123 53 52 22 80 8 691931 = 3724224 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 123 53 52 22 8 0 3724224 = 3738354 := by decide +kernel
private theorem hTR_o3 : triRankFastB 123 167 53 52 22 = 3738354 := by
  apply triRankFastB_of_chunk
  rw [show 167 + 1 = 80 + 88 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 88 = 80 + 8 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 167 53 52 22 220 3 27 cML_o3 rIL_o3 735 40 233 0 0 = (871451, 6115933) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 167 53 52 22 220 3 27 cML_o3 rIL_o3 735 40 193 871451 6115933 = (4341656, 59038966) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 167 53 52 22 220 3 27 cML_o3 rIL_o3 735 40 153 4341656 59038966 = (7112832, 185978177) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 167 53 52 22 220 3 27 cML_o3 rIL_o3 735 40 113 7112832 185978177 = (8710692, 321091297) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 167 53 52 22 220 3 27 cML_o3 rIL_o3 735 40 73 8710692 321091297 = (9191152, 378841527) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 167 53 52 22 220 3 27 cML_o3 rIL_o3 735 40 33 9191152 378841527 = (9198381, 379943027) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 167 53 52 22 220 3 27 cML_o3 rIL_o3 735 33 0 9198381 379943027 = (9198381, 379943027) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 167 53 52 22 220 3 = (9198381, 379943027) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 53 + 220 = 40 + 233 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 233 = 40 + 193 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 193 = 40 + 153 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 153 = 40 + 113 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 113 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  exact hPK_o3_6
private theorem row_o3_ok : rowCheck win1.lo win1.hi 1 (win1.ones 3) = true := by
  change rowCheck 1821 1970 1 ⟨123, 167, 53, 52, 22, 3, 2574⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win1.o4: S=124, D=169, w=53, t=53, u=23, g=4, A=22135
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 468, 491, 513, 534, 554, 573, 591, 608, 624, 639, 653, 666, 678, 689, 699, 708, 716, 723, 729, 734, 738, 741, 743]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726]
private theorem hMF_o4 : cFastB 53 53 23 222 53 53 = 744 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 744 = 27 := by decide +kernel
private theorem hML_o4 : buildCMid 53 53 23 222 (nmin (169 + 1) 53) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 744 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 169 53 53 23 = (106764, 10388596, 3631812) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 124 53 53 23 80 90 0 = 674200 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 124 53 53 23 80 10 674200 = 3828320 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 124 53 53 23 10 0 3828320 = 3854115 := by decide +kernel
private theorem hTR_o4 : triRankFastB 124 169 53 53 23 = 3854115 := by
  apply triRankFastB_of_chunk
  rw [show 169 + 1 = 80 + 90 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 90 = 80 + 10 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 169 53 53 23 222 4 27 cML_o4 rIL_o4 744 40 235 0 0 = (877401, 7034823) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 169 53 53 23 222 4 27 cML_o4 rIL_o4 744 40 195 877401 7034823 = (4401545, 65095294) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 169 53 53 23 222 4 27 cML_o4 rIL_o4 744 40 155 4401545 65095294 = (7206099, 199157506) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 169 53 53 23 222 4 27 cML_o4 rIL_o4 744 40 115 7206099 199157506 = (8822019, 339124666) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 169 53 53 23 222 4 27 cML_o4 rIL_o4 744 40 75 8822019 339124666 = (9305368, 398218992) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 169 53 53 23 222 4 27 cML_o4 rIL_o4 744 40 35 9305368 398218992 = (9312296, 399289643) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 169 53 53 23 222 4 27 cML_o4 rIL_o4 744 35 0 9312296 399289643 = (9312296, 399289643) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 169 53 53 23 222 4 = (9312296, 399289643) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 53 + 222 = 40 + 235 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 235 = 40 + 195 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 195 = 40 + 155 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 155 = 40 + 115 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 115 = 40 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 75 = 40 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  exact hPK_o4_6
private theorem row_o4_ok : rowCheck win1.lo win1.hi 1 (win1.ones 4) = true := by
  change rowCheck 1821 1970 1 ⟨124, 169, 53, 53, 23, 4, 22135⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win1.o5: S=134, D=182, w=57, t=56, u=25, g=5, A=3552
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 533, 558, 582, 605, 627, 648, 668, 687, 705, 722, 738, 753, 767, 780, 792, 803, 813, 822, 830, 837, 843, 848, 852, 855]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855]
private theorem hMF_o5 : cFastB 57 56 25 239 56 57 = 857 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 857 = 29 := by decide +kernel
private theorem hML_o5 : buildCMid 57 56 25 239 (nmin (182 + 1) 56) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 857 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 182 57 56 25 = (132435, 13873961, 4849852) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 134 57 56 25 80 103 0 = 726809 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 134 57 56 25 80 23 726809 = 4919523 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 134 57 56 25 23 0 4919523 = 5189773 := by decide +kernel
private theorem hTR_o5 : triRankFastB 134 182 57 56 25 = 5189773 := by
  apply triRankFastB_of_chunk
  rw [show 182 + 1 = 80 + 103 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 103 = 80 + 23 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 182 57 56 25 239 5 29 cML_o5 rIL_o5 857 40 256 0 0 = (948801, 8552892) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 182 57 56 25 239 5 29 cML_o5 rIL_o5 857 40 216 948801 8552892 = (5191219, 77996366) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 182 57 56 25 239 5 29 cML_o5 rIL_o5 857 40 176 5191219 77996366 = (8876964, 246745639) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 182 57 56 25 239 5 29 cML_o5 rIL_o5 857 40 136 8876964 246745639 = (11196784, 443480239) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 182 57 56 25 239 5 29 cML_o5 rIL_o5 857 40 96 11196784 443480239 = (12159018, 561015783) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 182 57 56 25 239 5 29 cML_o5 rIL_o5 857 40 56 12159018 561015783 = (12238006, 573194227) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 182 57 56 25 239 5 29 cML_o5 rIL_o5 857 40 16 12238006 573194227 = (12238006, 573194227) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 182 57 56 25 239 5 29 cML_o5 rIL_o5 857 16 0 12238006 573194227 = (12238006, 573194227) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 182 57 56 25 239 5 = (12238006, 573194227) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 57 + 239 = 40 + 256 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 256 = 40 + 216 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 216 = 40 + 176 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 176 = 40 + 136 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 136 = 40 + 96 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 96 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  exact hPK_o5_7
private theorem row_o5_ok : rowCheck win1.lo win1.hi 1 (win1.ones 5) = true := by
  change rowCheck 1821 1970 1 ⟨134, 182, 57, 56, 25, 5, 3552⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win1.o6: S=140, D=190, w=60, t=59, u=26, g=6, A=3575
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 594, 620, 645, 669, 692, 714, 735, 755, 774, 792, 809, 825, 840, 854, 867, 879, 890, 900, 909, 917, 924, 930, 935, 939, 942]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929]
private theorem hMF_o6 : cFastB 60 59 26 250 59 60 = 944 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 944 = 30 := by decide +kernel
private theorem hML_o6 : buildCMid 60 59 26 250 (nmin (190 + 1) 59) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 944 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 190 60 59 26 = (152014, 16642715, 5853219) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 140 60 59 26 80 111 0 = 771969 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 140 60 59 26 80 31 771969 = 5580695 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 140 60 59 26 31 0 5580695 = 6219560 := by decide +kernel
private theorem hTR_o6 : triRankFastB 140 190 60 59 26 = 6219560 := by
  apply triRankFastB_of_chunk
  rw [show 190 + 1 = 80 + 111 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 111 = 80 + 31 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 190 60 59 26 250 6 30 cML_o6 rIL_o6 944 40 270 0 0 = (990451, 9917066) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 190 60 59 26 250 6 30 cML_o6 rIL_o6 944 40 230 990451 9917066 = (5709021, 88761532) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 190 60 59 26 250 6 30 cML_o6 rIL_o6 944 40 190 5709021 88761532 = (10057716, 283489326) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 190 60 59 26 250 6 30 cML_o6 rIL_o6 944 40 150 10057716 283489326 = (12905636, 522169886) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 190 60 59 26 250 6 30 cML_o6 rIL_o6 944 40 110 12905636 522169886 = (14246922, 685586933) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 190 60 59 26 250 6 30 cML_o6 rIL_o6 944 40 70 14246922 685586933 = (14434126, 714597864) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 190 60 59 26 250 6 30 cML_o6 rIL_o6 944 40 30 14434126 714597864 = (14434126, 714597864) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 190 60 59 26 250 6 30 cML_o6 rIL_o6 944 30 0 14434126 714597864 = (14434126, 714597864) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 190 60 59 26 250 6 = (14434126, 714597864) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 60 + 250 = 40 + 270 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 270 = 40 + 230 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 230 = 40 + 190 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 190 = 40 + 150 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 150 = 40 + 110 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 110 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  exact hPK_o6_7
private theorem row_o6_ok : rowCheck win1.lo win1.hi 1 (win1.ones 6) = true := by
  change rowCheck 1821 1970 1 ⟨140, 190, 60, 59, 26, 6, 3575⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win1.o7: S=145, D=197, w=63, t=62, u=27, g=7, A=3926
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 602, 630, 658, 685, 711, 736, 760, 783, 805, 826, 846, 865, 883, 900, 916, 931, 945, 958, 970, 981, 991, 1000, 1008, 1015, 1021, 1026, 1030, 1033]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005]
private theorem hMF_o7 : cFastB 63 62 27 260 62 63 = 1035 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1035 = 32 := by decide +kernel
private theorem hML_o7 : buildCMid 63 62 27 260 (nmin (197 + 1) 62) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1035 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 197 63 62 27 = (172359, 19597038, 6959631) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 145 63 62 27 80 118 0 = 818092 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 145 63 62 27 80 38 818092 = 6141281 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 145 63 62 27 38 0 6141281 = 7275348 := by decide +kernel
private theorem hTR_o7 : triRankFastB 145 197 63 62 27 = 7275348 := by
  apply triRankFastB_of_chunk
  rw [show 197 + 1 = 80 + 118 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 118 = 80 + 38 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  exact hTR_o7_2
private theorem hPK_o7_0 : pluckerChunk 197 63 62 27 260 7 32 cML_o7 rIL_o7 1035 40 283 0 0 = (1026151, 11299251) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 197 63 62 27 260 7 32 cML_o7 rIL_o7 1035 40 243 1026151 11299251 = (6185086, 99524164) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 197 63 62 27 260 7 32 cML_o7 rIL_o7 1035 40 203 6185086 99524164 = (11228688, 320164357) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 197 63 62 27 260 7 32 cML_o7 rIL_o7 1035 40 163 11228688 320164357 = (14632348, 601670277) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 197 63 62 27 260 7 32 cML_o7 rIL_o7 1035 40 123 14632348 601670277 = (16380632, 813543781) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 197 63 62 27 260 7 32 cML_o7 rIL_o7 1035 40 83 16380632 813543781 = (16726542, 867391043) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 197 63 62 27 260 7 32 cML_o7 rIL_o7 1035 40 43 16726542 867391043 = (16726572, 867396868) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 197 63 62 27 260 7 32 cML_o7 rIL_o7 1035 40 3 16726572 867396868 = (16726572, 867396868) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 197 63 62 27 260 7 32 cML_o7 rIL_o7 1035 3 0 16726572 867396868 = (16726572, 867396868) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 197 63 62 27 260 7 = (16726572, 867396868) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 63 + 260 = 40 + 283 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 283 = 40 + 243 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 243 = 40 + 203 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 203 = 40 + 163 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 163 = 40 + 123 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 123 = 40 + 83 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 83 = 40 + 43 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 43 = 40 + 3 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  exact hPK_o7_8
private theorem row_o7_ok : rowCheck win1.lo win1.hi 1 (win1.ones 7) = true := by
  change rowCheck 1821 1970 1 ⟨145, 197, 63, 62, 27, 7, 3926⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win1.o8: S=176, D=240, w=74, t=73, u=30, g=11, A=4257
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 682, 713, 744, 775, 806, 837, 868, 899, 930, 960, 989, 1017, 1044, 1070, 1095, 1119, 1142, 1164, 1185, 1205, 1224, 1242, 1259, 1275, 1290, 1304, 1317, 1329, 1340, 1350, 1359, 1367, 1374, 1380, 1385, 1389, 1392]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308, 331, 354, 378, 402, 427, 452, 478, 504, 531, 558, 586, 614, 643, 672, 702, 732, 763, 794, 826, 858, 891, 924, 958, 992, 1027, 1062, 1098, 1134, 1171, 1208, 1246, 1284, 1323, 1362]
private theorem hMF_o8 : cFastB 74 73 30 314 73 74 = 1394 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1394 = 37 := by decide +kernel
private theorem hML_o8 : buildCMid 74 73 30 314 (nmin (240 + 1) 73) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 11 1394 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 240 74 73 30 = (284413, 39214666, 13427072) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 176 74 73 30 80 161 0 = 828017 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 176 74 73 30 80 81 828017 = 7195072 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 176 74 73 30 80 1 7195072 = 14579798 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 176 74 73 30 1 0 14579798 = 14579974 := by decide +kernel
private theorem hTR_o8 : triRankFastB 176 240 74 73 30 = 14579974 := by
  apply triRankFastB_of_chunk
  rw [show 240 + 1 = 80 + 161 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 161 = 80 + 81 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 81 = 80 + 1 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 240 74 73 30 314 11 37 cML_o8 rIL_o8 1394 40 348 0 0 = (1258201, 18878326) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 240 74 73 30 314 11 37 cML_o8 rIL_o8 1394 40 308 1258201 18878326 = (8502013, 160077572) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 240 74 73 30 314 11 37 cML_o8 rIL_o8 1394 40 268 8502013 160077572 = (17583889, 529683203) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 240 74 73 30 314 11 37 cML_o8 rIL_o8 1394 40 228 17583889 529683203 = (24500409, 1076560423) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 240 74 73 30 314 11 37 cML_o8 rIL_o8 1394 40 188 24500409 1076560423 = (29186529, 1632482443) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 240 74 73 30 314 11 37 cML_o8 rIL_o8 1394 40 148 29186529 1632482443 = (31643164, 2019177959) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 240 74 73 30 314 11 37 cML_o8 rIL_o8 1394 40 108 31643164 2019177959 = (32189124, 2124714258) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 240 74 73 30 314 11 37 cML_o8 rIL_o8 1394 40 68 32189124 2124714258 = (32190380, 2125004187) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 240 74 73 30 314 11 37 cML_o8 rIL_o8 1394 40 28 32190380 2125004187 = (32190380, 2125004187) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 240 74 73 30 314 11 37 cML_o8 rIL_o8 1394 28 0 32190380 2125004187 = (32190380, 2125004187) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 240 74 73 30 314 11 = (32190380, 2125004187) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 74 + 314 = 40 + 348 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 348 = 40 + 308 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 308 = 40 + 268 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 268 = 40 + 228 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 228 = 40 + 188 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 188 = 40 + 148 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 148 = 40 + 108 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 108 = 40 + 68 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 68 = 40 + 28 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  exact hPK_o8_9
private theorem row_o8_ok : rowCheck win1.lo win1.hi 1 (win1.ones 8) = true := by
  change rowCheck 1821 1970 1 ⟨176, 240, 74, 73, 30, 11, 4257⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win1.h0: S=50, D=68, w=21, t=20, u=9, g=1, A=78
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 94, 102, 109, 115, 120, 124, 127]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118]
private theorem hMF_h0 : cFastB 21 20 9 89 20 21 = 129 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 129 = 11 := by decide +kernel
private theorem hML_h0 : buildCMid 21 20 9 89 (nmin (68 + 1) 20) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 129 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 68 21 20 9 = (7557, 294914, 100522) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 50 21 20 9 69 0 0 = 111975 := by decide +kernel
private theorem hTR_h0 : triRankFastB 50 68 21 20 9 = 111975 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 68 21 20 9 89 1 11 cML_h0 rIL_h0 129 40 70 0 0 = (172793, 1380822) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 68 21 20 9 89 1 11 cML_h0 rIL_h0 129 40 30 172793 1380822 = (275163, 4688407) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 68 21 20 9 89 1 11 cML_h0 rIL_h0 129 30 0 275163 4688407 = (275755, 4724590) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 68 21 20 9 89 1 = (275755, 4724590) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 21 + 89 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  exact hPK_h0_2
private theorem row_h0_ok : rowCheck win1.lo win1.hi 2 (win1.h0) = true := by
  change rowCheck 1821 1970 2 ⟨50, 68, 21, 20, 9, 1, 78⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win1.h1: S=113, D=154, w=49, t=48, u=22, g=16, A=152
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 413, 434, 454, 473, 491, 508, 524, 539, 553, 566, 578, 589, 599, 608, 616, 623, 629, 634, 638, 641]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553, 584, 616]
private theorem hMF_h1 : cFastB 49 48 22 203 48 49 = 643 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 643 = 25 := by decide +kernel
private theorem hML_h1 : buildCMid 49 48 22 203 (nmin (154 + 1) 48) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 16 643 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 154 49 48 22 = (83936, 7454811, 2643808) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 113 49 48 22 80 75 0 = 649524 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 113 49 48 22 75 0 649524 = 2756966 := by decide +kernel
private theorem hTR_h1 : triRankFastB 113 154 49 48 22 = 2756966 := by
  apply triRankFastB_of_chunk
  rw [show 154 + 1 = 80 + 75 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  exact hTR_h1_1
private theorem hPK_h1_0 : pluckerChunk 154 49 48 22 203 16 25 cML_h1 rIL_h1 643 40 212 0 0 = (716751, 14354982) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 154 49 48 22 203 16 25 cML_h1 rIL_h1 643 40 172 716751 14354982 = (3113407, 93780512) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 154 49 48 22 203 16 25 cML_h1 rIL_h1 643 40 132 3113407 93780512 = (4610707, 199291852) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 154 49 48 22 203 16 25 cML_h1 rIL_h1 643 40 92 4610707 199291852 = (5093813, 250941512) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 154 49 48 22 203 16 25 cML_h1 rIL_h1 643 40 52 5093813 250941512 = (5098738, 251634642) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 154 49 48 22 203 16 25 cML_h1 rIL_h1 643 40 12 5098738 251634642 = (5098738, 251634642) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 154 49 48 22 203 16 25 cML_h1 rIL_h1 643 12 0 5098738 251634642 = (5098738, 251634642) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 154 49 48 22 203 16 = (5098738, 251634642) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 49 + 203 = 40 + 212 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 212 = 40 + 172 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 172 = 40 + 132 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 132 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  exact hPK_h1_6
private theorem row_h1_ok : rowCheck win1.lo win1.hi 2 (win1.h1) = true := by
  change rowCheck 1821 1970 2 ⟨113, 154, 49, 48, 22, 16, 152⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win1_ok : windowCheck win1 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
