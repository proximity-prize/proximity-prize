import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win2.o0: S=96, D=131, w=41, t=40, u=18, g=0, A=200213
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
private theorem row_o0_ok : rowCheck win2.lo win2.hi 1 (win2.ones 0) = true := by
  change rowCheck 1971 2100 1 ⟨96, 131, 41, 40, 18, 0, 200213⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win2.o1: S=105, D=143, w=45, t=44, u=19, g=1, A=80638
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
private theorem row_o1_ok : rowCheck win2.lo win2.hi 1 (win2.ones 1) = true := by
  change rowCheck 1971 2100 1 ⟨105, 143, 45, 44, 19, 1, 80638⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win2.o2: S=117, D=159, w=50, t=49, u=21, g=2, A=2539
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 429, 450, 470, 489, 507, 524, 540, 555, 569, 582, 594, 605, 615, 624, 632, 639, 645, 650, 654, 657]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641]
private theorem hMF_o2 : cFastB 50 49 21 209 49 50 = 659 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 659 = 25 := by decide +kernel
private theorem hML_o2 : buildCMid 50 49 21 209 (nmin (159 + 1) 49) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 659 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 159 50 49 21 = (88990, 8147700, 2842455) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 117 50 49 21 80 80 0 = 647592 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 117 50 49 21 80 0 647592 = 3044117 := by decide +kernel
private theorem hTR_o2 : triRankFastB 117 159 50 49 21 = 3044117 := by
  apply triRankFastB_of_chunk
  rw [show 159 + 1 = 80 + 80 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  exact hTR_o2_1
private theorem hPK_o2_0 : pluckerChunk 159 50 49 21 209 2 25 cML_o2 rIL_o2 659 40 219 0 0 = (829801, 4995709) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 159 50 49 21 209 2 25 cML_o2 rIL_o2 659 40 179 829801 4995709 = (3859045, 50228805) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 159 50 49 21 209 2 25 cML_o2 rIL_o2 659 40 139 3859045 50228805 = (6148146, 156793101) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 159 50 49 21 209 2 25 cML_o2 rIL_o2 659 40 99 6148146 156793101 = (7384051, 261918981) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 159 50 49 21 209 2 25 cML_o2 rIL_o2 659 40 59 7384051 261918981 = (7667291, 295683499) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 159 50 49 21 209 2 25 cML_o2 rIL_o2 659 40 19 7667291 295683499 = (7667499, 295715493) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 159 50 49 21 209 2 25 cML_o2 rIL_o2 659 19 0 7667499 295715493 = (7667499, 295715493) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 159 50 49 21 209 2 = (7667499, 295715493) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 50 + 209 = 40 + 219 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 219 = 40 + 179 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 179 = 40 + 139 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 139 = 40 + 99 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 99 = 40 + 59 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 59 = 40 + 19 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  exact hPK_o2_6
private theorem row_o2_ok : rowCheck win2.lo win2.hi 1 (win2.ones 2) = true := by
  change rowCheck 1971 2100 1 ⟨117, 159, 50, 49, 21, 2, 2539⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win2.o3: S=117, D=159, w=51, t=51, u=23, g=3, A=93256
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 443, 465, 486, 506, 525, 543, 560, 576, 591, 605, 618, 630, 641, 651, 660, 668, 675, 681, 686, 690, 693, 695]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684]
private theorem hMF_o3 : cFastB 51 51 23 210 51 51 = 696 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 696 = 26 := by decide +kernel
private theorem hML_o3 : buildCMid 51 51 23 210 (nmin (159 + 1) 51) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 696 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 159 51 51 23 = (93612, 8594672, 3072224) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 117 51 51 23 80 80 0 = 691589 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 117 51 51 23 80 0 691589 = 3189501 := by decide +kernel
private theorem hTR_o3 : triRankFastB 117 159 51 51 23 = 3189501 := by
  apply triRankFastB_of_chunk
  rw [show 159 + 1 = 80 + 80 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  exact hTR_o3_1
private theorem hPK_o3_0 : pluckerChunk 159 51 51 23 210 3 26 cML_o3 rIL_o3 696 40 221 0 0 = (823851, 5784021) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 159 51 51 23 210 3 26 cML_o3 rIL_o3 696 40 181 823851 5784021 = (3953458, 55186742) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 159 51 51 23 210 3 26 cML_o3 rIL_o3 696 40 141 3953458 55186742 = (6330016, 168010600) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 159 51 51 23 210 3 26 cML_o3 rIL_o3 696 40 101 6330016 168010600 = (7594232, 276633264) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 159 51 51 23 210 3 26 cML_o3 rIL_o3 696 40 61 7594232 276633264 = (7867142, 309339689) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 159 51 51 23 210 3 26 cML_o3 rIL_o3 696 40 21 7867142 309339689 = (7867204, 309349334) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 159 51 51 23 210 3 26 cML_o3 rIL_o3 696 21 0 7867204 309349334 = (7867204, 309349334) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 159 51 51 23 210 3 = (7867204, 309349334) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 51 + 210 = 40 + 221 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 221 = 40 + 181 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 181 = 40 + 141 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 141 = 40 + 101 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 101 = 40 + 61 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 61 = 40 + 21 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  exact hPK_o3_6
private theorem row_o3_ok : rowCheck win2.lo win2.hi 1 (win2.ones 3) = true := by
  change rowCheck 1971 2100 1 ⟨117, 159, 51, 51, 23, 3, 93256⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win2.o4: S=130, D=176, w=56, t=55, u=24, g=4, A=3470
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 475, 500, 525, 549, 572, 594, 615, 635, 654, 672, 689, 705, 720, 734, 747, 759, 770, 780, 789, 797, 804, 810, 815, 819, 822]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811]
private theorem hMF_o4 : cFastB 56 55 24 232 55 56 = 824 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 824 = 28 := by decide +kernel
private theorem hML_o4 : buildCMid 56 55 24 232 (nmin (176 + 1) 55) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 824 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 176 56 55 24 = (122804, 12465464, 4405124) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 130 56 55 24 80 97 0 = 744973 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 130 56 55 24 80 17 744973 = 4563117 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 130 56 55 24 17 0 4563117 = 4677459 := by decide +kernel
private theorem hTR_o4 : triRankFastB 130 176 56 55 24 = 4677459 := by
  apply triRankFastB_of_chunk
  rw [show 176 + 1 = 80 + 97 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 97 = 80 + 17 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 176 56 55 24 232 4 28 cML_o4 rIL_o4 824 40 248 0 0 = (919051, 7366896) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 176 56 55 24 232 4 28 cML_o4 rIL_o4 824 40 208 919051 7366896 = (4910516, 69144054) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 176 56 55 24 232 4 28 cML_o4 rIL_o4 824 40 168 4910516 69144054 = (8303804, 221078604) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 176 56 55 24 232 4 28 cML_o4 rIL_o4 824 40 128 8303804 221078604 = (10384244, 395139324) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 176 56 55 24 232 4 28 cML_o4 rIL_o4 824 40 88 10384244 395139324 = (11172050, 490076651) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 176 56 55 24 232 4 28 cML_o4 rIL_o4 824 40 48 11172050 490076651 = (11215698, 496721900) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 176 56 55 24 232 4 28 cML_o4 rIL_o4 824 40 8 11215698 496721900 = (11215698, 496721900) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 176 56 55 24 232 4 28 cML_o4 rIL_o4 824 8 0 11215698 496721900 = (11215698, 496721900) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 176 56 55 24 232 4 = (11215698, 496721900) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 56 + 232 = 40 + 248 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 248 = 40 + 208 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 208 = 40 + 168 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 168 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  exact hPK_o4_7
private theorem row_o4_ok : rowCheck win2.lo win2.hi 1 (win2.ones 4) = true := by
  change rowCheck 1971 2100 1 ⟨130, 176, 56, 55, 24, 4, 3470⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win2.o5: S=137, D=186, w=59, t=58, u=25, g=5, A=3531
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 533, 559, 585, 610, 634, 657, 679, 700, 720, 739, 757, 774, 790, 805, 819, 832, 844, 855, 865, 874, 882, 889, 895, 900, 904, 907]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885]
private theorem hMF_o5 : cFastB 59 58 25 245 58 59 = 909 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 909 = 30 := by decide +kernel
private theorem hML_o5 : buildCMid 59 58 25 245 (nmin (186 + 1) 58) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 909 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 186 59 58 25 = (143197, 15355585, 5407403) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 137 59 58 25 80 107 0 = 761989 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 137 59 58 25 80 27 761989 = 5297927 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 137 59 58 25 27 0 5297927 = 5727161 := by decide +kernel
private theorem hTR_o5 : triRankFastB 137 186 59 58 25 = 5727161 := by
  apply triRankFastB_of_chunk
  rw [show 186 + 1 = 80 + 107 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 107 = 80 + 27 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 186 59 58 25 245 5 30 cML_o5 rIL_o5 909 40 264 0 0 = (972601, 8766448) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 186 59 58 25 245 5 30 cML_o5 rIL_o5 909 40 224 972601 8766448 = (5494554, 80437247) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 186 59 58 25 245 5 30 cML_o5 rIL_o5 909 40 184 5494554 80437247 = (9585210, 259995278) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 186 59 58 25 245 5 30 cML_o5 rIL_o5 909 40 144 9585210 259995278 = (12231350, 479222278) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 186 59 58 25 245 5 30 cML_o5 rIL_o5 909 40 104 12231350 479222278 = (13429870, 623817047) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 186 59 58 25 245 5 30 cML_o5 rIL_o5 909 40 64 13429870 623817047 = (13573774, 645883130) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 186 59 58 25 245 5 30 cML_o5 rIL_o5 909 40 24 13573774 645883130 = (13573774, 645883130) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 186 59 58 25 245 5 30 cML_o5 rIL_o5 909 24 0 13573774 645883130 = (13573774, 645883130) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 186 59 58 25 245 5 = (13573774, 645883130) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 59 + 245 = 40 + 264 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 264 = 40 + 224 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 224 = 40 + 184 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 184 = 40 + 144 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 144 = 40 + 104 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 104 = 40 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 64 = 40 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  exact hPK_o5_7
private theorem row_o5_ok : rowCheck win2.lo win2.hi 1 (win2.ones 5) = true := by
  change rowCheck 1971 2100 1 ⟨137, 186, 59, 58, 25, 5, 3531⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win2.o6: S=144, D=196, w=62, t=61, u=26, g=6, A=3724
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 594, 621, 648, 674, 699, 723, 746, 768, 789, 809, 828, 846, 863, 879, 894, 908, 921, 933, 944, 954, 963, 971, 978, 984, 989, 993, 996]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993]
private theorem hMF_o6 : cFastB 62 61 26 258 61 62 = 998 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 998 = 31 := by decide +kernel
private theorem hML_o6 : buildCMid 62 61 26 258 (nmin (196 + 1) 61) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 998 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 196 62 61 26 = (165699, 18717498, 6570018) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 144 62 61 26 80 117 0 = 777553 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 144 62 61 26 80 37 777553 = 5898134 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 144 62 61 26 37 0 5898134 = 6943142 := by decide +kernel
private theorem hTR_o6 : triRankFastB 144 196 62 61 26 = 6943142 := by
  apply triRankFastB_of_chunk
  rw [show 196 + 1 = 80 + 117 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 117 = 80 + 37 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 196 62 61 26 258 6 31 cML_o6 rIL_o6 998 40 280 0 0 = (1026151, 10273100) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 196 62 61 26 258 6 31 cML_o6 rIL_o6 998 40 240 1026151 10273100 = (6086989, 92560067) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 196 62 61 26 258 6 31 cML_o6 rIL_o6 998 40 200 6086989 92560067 = (10960617, 301987515) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 196 62 61 26 258 6 31 cML_o6 rIL_o6 998 40 160 10960617 301987515 = (14253857, 571682615) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 196 62 61 26 258 6 31 cML_o6 rIL_o6 998 40 120 14253857 571682615 = (15950917, 775934993) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 196 62 61 26 258 6 31 cML_o6 rIL_o6 998 40 80 15950917 775934993 = (16291567, 828660746) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 196 62 61 26 258 6 31 cML_o6 rIL_o6 998 40 40 16291567 828660746 = (16291614, 828669808) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 196 62 61 26 258 6 31 cML_o6 rIL_o6 998 40 0 16291614 828669808 = (16291614, 828669808) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 196 62 61 26 258 6 = (16291614, 828669808) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 62 + 258 = 40 + 280 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 280 = 40 + 240 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 240 = 40 + 200 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 200 = 40 + 160 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 160 = 40 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 120 = 40 + 80 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 80 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  exact hPK_o6_7
private theorem row_o6_ok : rowCheck win2.lo win2.hi 1 (win2.ones 6) = true := by
  change rowCheck 1971 2100 1 ⟨144, 196, 62, 61, 26, 6, 3724⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win2.o7: S=146, D=199, w=63, t=61, u=27, g=7, A=44354
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 602, 630, 658, 685, 711, 736, 760, 783, 805, 826, 846, 865, 883, 900, 916, 931, 945, 958, 970, 981, 991, 1000, 1008, 1015, 1021, 1026, 1030]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005]
private theorem hMF_o7 : cFastB 63 61 27 262 61 63 = 1033 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1033 = 32 := by decide +kernel
private theorem hML_o7 : buildCMid 63 61 27 262 (nmin (199 + 1) 61) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1033 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 199 63 61 27 = (174153, 19971915, 7028187) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 146 63 61 27 80 120 0 = 784588 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 146 63 61 27 80 40 784588 = 6085575 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 146 63 61 27 40 0 6085575 = 7384841 := by decide +kernel
private theorem hTR_o7 : triRankFastB 146 199 63 61 27 = 7384841 := by
  apply triRankFastB_of_chunk
  rw [show 199 + 1 = 80 + 120 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 120 = 80 + 40 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  exact hTR_o7_2
private theorem hPK_o7_0 : pluckerChunk 199 63 61 27 262 7 32 cML_o7 rIL_o7 1033 40 285 0 0 = (1038051, 11429829) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 199 63 61 27 262 7 32 cML_o7 rIL_o7 1033 40 245 1038051 11429829 = (6260050, 100804864) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 199 63 61 27 262 7 32 cML_o7 rIL_o7 1033 40 205 6260050 100804864 = (11375622, 325046818) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 199 63 61 27 262 7 32 cML_o7 rIL_o7 1033 40 165 11375622 325046818 = (14853802, 613161138) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 199 63 61 27 262 7 32 cML_o7 rIL_o7 1033 40 125 14853802 613161138 = (16679438, 834809796) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 199 63 61 27 262 7 32 cML_o7 rIL_o7 1033 40 85 16679438 834809796 = (17071608, 896062133) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 199 63 61 27 262 7 32 cML_o7 rIL_o7 1033 40 45 17071608 896062133 = (17071907, 896119856) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 199 63 61 27 262 7 32 cML_o7 rIL_o7 1033 40 5 17071907 896119856 = (17071907, 896119856) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 199 63 61 27 262 7 32 cML_o7 rIL_o7 1033 5 0 17071907 896119856 = (17071907, 896119856) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 199 63 61 27 262 7 = (17071907, 896119856) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 63 + 262 = 40 + 285 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 285 = 40 + 245 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 245 = 40 + 205 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 205 = 40 + 165 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 165 = 40 + 125 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 125 = 40 + 85 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 85 = 40 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 45 = 40 + 5 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  exact hPK_o7_8
private theorem row_o7_ok : rowCheck win2.lo win2.hi 1 (win2.ones 7) = true := by
  change rowCheck 1971 2100 1 ⟨146, 199, 63, 61, 27, 7, 44354⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win2.o8: S=178, D=242, w=76, t=75, u=31, g=11, A=4815
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 624, 656, 688, 720, 752, 784, 816, 848, 880, 912, 944, 976, 1007, 1037, 1066, 1094, 1121, 1147, 1172, 1196, 1219, 1241, 1262, 1282, 1301, 1319, 1336, 1352, 1367, 1381, 1394, 1406, 1417, 1427, 1436, 1444, 1451, 1457, 1462, 1466, 1469]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308, 331, 354, 378, 402, 427, 452, 478, 504, 531, 558, 586, 614, 643, 672, 702, 732, 763, 794, 826, 858, 891, 924, 958, 992, 1027, 1062, 1098, 1134, 1171, 1208, 1246, 1284, 1323, 1362, 1402, 1442]
private theorem hMF_o8 : cFastB 76 75 31 318 75 76 = 1471 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1471 = 38 := by decide +kernel
private theorem hML_o8 : buildCMid 76 75 31 318 (nmin (242 + 1) 75) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 11 1471 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 242 76 75 31 = (301593, 42027383, 14628060) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 178 76 75 31 80 163 0 = 905716 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 178 76 75 31 80 83 905716 = 7639346 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 178 76 75 31 80 3 7639346 = 15645672 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 178 76 75 31 3 0 15645672 = 15647437 := by decide +kernel
private theorem hTR_o8 : triRankFastB 178 242 76 75 31 = 15647437 := by
  apply triRankFastB_of_chunk
  rw [show 242 + 1 = 80 + 163 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 163 = 80 + 83 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 83 = 80 + 3 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 242 76 75 31 318 11 38 cML_o8 rIL_o8 1471 40 354 0 0 = (1270101, 19056504) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 242 76 75 31 318 11 38 cML_o8 rIL_o8 1471 40 314 1270101 19056504 = (8674875, 161932150) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 242 76 75 31 318 11 38 cML_o8 rIL_o8 1471 40 274 8674875 161932150 = (18422230, 541860806) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 242 76 75 31 318 11 38 cML_o8 rIL_o8 1471 40 234 18422230 541860806 = (25908488, 1117504706) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 242 76 75 31 318 11 38 cML_o8 rIL_o8 1471 40 194 25908488 1117504706 = (31041148, 1715356386) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 242 76 75 31 318 11 38 cML_o8 rIL_o8 1471 40 154 31041148 1715356386 = (33820618, 2147199264) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 242 76 75 31 318 11 38 cML_o8 rIL_o8 1471 40 114 33820618 2147199264 = (34523717, 2282024334) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 242 76 75 31 318 11 38 cML_o8 rIL_o8 1471 40 74 34523717 2282024334 = (34529742, 2283396985) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 242 76 75 31 318 11 38 cML_o8 rIL_o8 1471 40 34 34529742 2283396985 = (34529742, 2283396985) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 242 76 75 31 318 11 38 cML_o8 rIL_o8 1471 34 0 34529742 2283396985 = (34529742, 2283396985) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 242 76 75 31 318 11 = (34529742, 2283396985) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 76 + 318 = 40 + 354 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 354 = 40 + 314 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 314 = 40 + 274 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 274 = 40 + 234 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 234 = 40 + 194 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 194 = 40 + 154 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 154 = 40 + 114 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 114 = 40 + 74 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 74 = 40 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  exact hPK_o8_9
private theorem row_o8_ok : rowCheck win2.lo win2.hi 1 (win2.ones 8) = true := by
  change rowCheck 1971 2100 1 ⟨178, 242, 76, 75, 31, 11, 4815⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win2.h0: S=47, D=64, w=19, t=19, u=8, g=1, A=79
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 80, 87, 93, 98, 102, 105, 107]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107]
private theorem hMF_h0 : cFastB 19 19 8 83 19 19 = 108 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 108 = 10 := by decide +kernel
private theorem hML_h0 : buildCMid 19 19 8 83 (nmin (64 + 1) 19) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 108 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 64 19 19 8 = (5994, 219276, 72252) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 47 19 19 8 65 0 0 = 83879 := by decide +kernel
private theorem hTR_h0 : triRankFastB 47 64 19 19 8 = 83879 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 64 19 19 8 83 1 10 cML_h0 rIL_h0 108 40 62 0 0 = (139335, 1209379) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 64 19 19 8 83 1 10 cML_h0 rIL_h0 108 40 22 139335 1209379 = (204335, 3347453) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 64 19 19 8 83 1 10 cML_h0 rIL_h0 108 22 0 204335 3347453 = (204336, 3347517) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 64 19 19 8 83 1 = (204336, 3347517) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 19 + 83 = 40 + 62 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 62 = 40 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  exact hPK_h0_2
private theorem row_h0_ok : rowCheck win2.lo win2.hi 2 (win2.h0) = true := by
  change rowCheck 1971 2100 2 ⟨47, 64, 19, 19, 8, 1, 79⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win2.h1: S=102, D=138, w=44, t=43, u=20, g=13, A=139
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 335, 354, 372, 389, 405, 420, 434, 447, 459, 470, 480, 489, 497, 504, 510, 515, 519, 522]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352, 377, 403, 429, 456, 483, 511]
private theorem hMF_h1 : cFastB 44 43 20 182 43 44 = 524 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 524 = 22 := by decide +kernel
private theorem hML_h1 : buildCMid 44 43 20 182 (nmin (138 + 1) 43) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 13 524 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 138 44 43 20 = (61330, 4882080, 1734690) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 102 44 43 20 80 59 0 = 610531 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 102 44 43 20 59 0 610531 = 1837391 := by decide +kernel
private theorem hTR_h1 : triRankFastB 102 138 44 43 20 = 1837391 := by
  apply triRankFastB_of_chunk
  rw [show 138 + 1 = 80 + 59 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  exact hTR_h1_1
private theorem hPK_h1_0 : pluckerChunk 138 44 43 20 182 13 22 cML_h1 rIL_h1 524 40 186 0 0 = (639401, 10891872) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 138 44 43 20 182 13 22 cML_h1 rIL_h1 524 40 146 639401 10891872 = (2364518, 67469448) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 138 44 43 20 182 13 22 cML_h1 rIL_h1 524 40 106 2364518 67469448 = (3277238, 132148968) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 138 44 43 20 182 13 22 cML_h1 rIL_h1 524 40 66 3277238 132148968 = (3435683, 148631967) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 138 44 43 20 182 13 22 cML_h1 rIL_h1 524 40 26 3435683 148631967 = (3435683, 148631967) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 138 44 43 20 182 13 22 cML_h1 rIL_h1 524 26 0 3435683 148631967 = (3435683, 148631967) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 138 44 43 20 182 13 = (3435683, 148631967) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 44 + 182 = 40 + 186 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 186 = 40 + 146 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 146 = 40 + 106 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 106 = 40 + 66 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 66 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  exact hPK_h1_5
private theorem row_h1_ok : rowCheck win2.lo win2.hi 2 (win2.h1) = true := by
  change rowCheck 1971 2100 2 ⟨102, 138, 44, 43, 20, 13, 139⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win2_ok : windowCheck win2 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
