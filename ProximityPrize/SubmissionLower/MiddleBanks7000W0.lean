import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win0.o0: S=96, D=131, w=41, t=40, u=18, g=0, A=147539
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
private theorem row_o0_ok : rowCheck win0.lo win0.hi 1 (win0.ones 0) = true := by
  change rowCheck 1641 1820 1 ⟨96, 131, 41, 40, 18, 0, 147539⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win0.o1: S=103, D=140, w=44, t=44, u=19, g=1, A=31961
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 349, 367, 384, 400, 415, 429, 442, 454, 465, 475, 484, 492, 499, 505, 510, 514, 517, 519]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503]
private theorem hMF_o1 : cFastB 44 44 19 184 44 44 = 520 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 520 = 22 := by decide +kernel
private theorem hML_o1 : buildCMid 44 44 19 184 (nmin (140 + 1) 44) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 520 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 140 44 44 19 = (61880, 4989010, 1744410) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 103 44 44 19 80 61 0 = 583853 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 103 44 44 19 61 0 583853 = 1864484 := by decide +kernel
private theorem hTR_o1 : triRankFastB 103 140 44 44 19 = 1864484 := by
  apply triRankFastB_of_chunk
  rw [show 140 + 1 = 80 + 61 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  exact hTR_o1_1
private theorem hPK_o1_0 : pluckerChunk 140 44 44 19 184 1 22 cML_o1 rIL_o1 520 40 188 0 0 = (722701, 3633306) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 140 44 44 19 184 1 22 cML_o1 rIL_o1 520 40 148 722701 3633306 = (2835424, 37440973) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 140 44 44 19 184 1 22 cML_o1 rIL_o1 520 40 108 2835424 37440973 = (4222033, 107002420) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 140 44 44 19 184 1 22 cML_o1 rIL_o1 520 40 68 4222033 107002420 = (4782843, 155887471) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 140 44 44 19 184 1 22 cML_o1 rIL_o1 520 40 28 4782843 155887471 = (4817350, 159950976) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 140 44 44 19 184 1 22 cML_o1 rIL_o1 520 28 0 4817350 159950976 = (4817350, 159950976) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 140 44 44 19 184 1 = (4817350, 159950976) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 44 + 184 = 40 + 188 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 188 = 40 + 148 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 148 = 40 + 108 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 108 = 40 + 68 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 68 = 40 + 28 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  exact hPK_o1_5
private theorem row_o1_ok : rowCheck win0.lo win0.hi 1 (win0.ones 1) = true := by
  change rowCheck 1641 1820 1 ⟨103, 140, 44, 44, 19, 1, 31961⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win0.o2: S=113, D=154, w=49, t=48, u=21, g=2, A=2222
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 428, 448, 467, 485, 502, 518, 533, 547, 560, 572, 583, 593, 602, 610, 617, 623, 628, 632, 635]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616]
private theorem hMF_o2 : cFastB 49 48 21 203 48 49 = 637 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 637 = 25 := by decide +kernel
private theorem hML_o2 : buildCMid 49 48 21 203 (nmin (154 + 1) 48) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 637 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 154 49 48 21 = (83153, 7384937, 2607416) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 113 49 48 21 80 75 0 = 643519 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 113 49 48 21 75 0 643519 = 2731636 := by decide +kernel
private theorem hTR_o2 : triRankFastB 113 154 49 48 21 = 2731636 := by
  apply triRankFastB_of_chunk
  rw [show 154 + 1 = 80 + 75 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  exact hTR_o2_1
private theorem hPK_o2_0 : pluckerChunk 154 49 48 21 203 2 25 cML_o2 rIL_o2 637 40 212 0 0 = (800051, 4818014) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 154 49 48 21 203 2 25 cML_o2 rIL_o2 637 40 172 800051 4818014 = (3627261, 48014231) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 154 49 48 21 203 2 25 cML_o2 rIL_o2 637 40 132 3627261 48014231 = (5698553, 146359005) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 154 49 48 21 203 2 25 cML_o2 rIL_o2 637 40 92 5698553 146359005 = (6751554, 236618132) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 154 49 48 21 203 2 25 cML_o2 rIL_o2 637 40 52 6751554 236618132 = (6938286, 258778999) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 154 49 48 21 203 2 25 cML_o2 rIL_o2 637 40 12 6938286 258778999 = (6938286, 258778999) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 154 49 48 21 203 2 25 cML_o2 rIL_o2 637 12 0 6938286 258778999 = (6938286, 258778999) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 154 49 48 21 203 2 = (6938286, 258778999) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 49 + 203 = 40 + 212 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 212 = 40 + 172 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 172 = 40 + 132 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 132 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  exact hPK_o2_6
private theorem row_o2_ok : rowCheck win0.lo win0.hi 1 (win0.ones 2) = true := by
  change rowCheck 1641 1820 1 ⟨113, 154, 49, 48, 21, 2, 2222⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win0.o3: S=119, D=162, w=51, t=51, u=22, g=3, A=2511
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 437, 459, 480, 500, 519, 537, 554, 570, 585, 599, 612, 624, 635, 645, 654, 662, 669, 675, 680, 684, 687, 689]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684]
private theorem hMF_o3 : cFastB 51 51 22 213 51 51 = 690 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 690 = 26 := by decide +kernel
private theorem hML_o3 : buildCMid 51 51 22 213 (nmin (162 + 1) 51) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 690 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 162 51 51 22 = (94875, 8853505, 3102585) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 119 51 51 22 80 83 0 = 659979 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 119 51 51 22 80 3 659979 = 3289629 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 119 51 51 22 3 0 3289629 = 3290804 := by decide +kernel
private theorem hTR_o3 : triRankFastB 119 162 51 51 22 = 3290804 := by
  apply triRankFastB_of_chunk
  rw [show 162 + 1 = 80 + 83 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 83 = 80 + 3 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 162 51 51 22 213 3 26 cML_o3 rIL_o3 690 40 224 0 0 = (841701, 5908488) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 162 51 51 22 213 3 26 cML_o3 rIL_o3 690 40 184 841701 5908488 = (4024752, 56476699) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 162 51 51 22 213 3 26 cML_o3 rIL_o3 690 40 144 4024752 56476699 = (6459567, 172585983) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 162 51 51 22 213 3 26 cML_o3 rIL_o3 690 40 104 6459567 172585983 = (7791567, 287512883) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 162 51 51 22 213 3 26 cML_o3 rIL_o3 690 40 64 7791567 287512883 = (8113926, 326446588) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 162 51 51 22 213 3 26 cML_o3 rIL_o3 690 40 24 8113926 326446588 = (8114532, 326540390) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 162 51 51 22 213 3 26 cML_o3 rIL_o3 690 24 0 8114532 326540390 = (8114532, 326540390) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 162 51 51 22 213 3 = (8114532, 326540390) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 51 + 213 = 40 + 224 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 224 = 40 + 184 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 184 = 40 + 144 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 144 = 40 + 104 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 104 = 40 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 64 = 40 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  exact hPK_o3_6
private theorem row_o3_ok : rowCheck win0.lo win0.hi 1 (win0.ones 3) = true := by
  change rowCheck 1641 1820 1 ⟨119, 162, 51, 51, 22, 3, 2511⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win0.o4: S=127, D=173, w=54, t=53, u=23, g=4, A=2524
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 468, 492, 515, 537, 558, 578, 597, 615, 632, 648, 663, 677, 690, 702, 713, 723, 732, 740, 747, 753, 758, 762, 765]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754]
private theorem hMF_o4 : cFastB 54 53 23 227 53 54 = 767 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 767 = 27 := by decide +kernel
private theorem hML_o4 : buildCMid 54 53 23 227 (nmin (173 + 1) 53) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 767 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 173 54 53 23 = (112776, 11224844, 3899644) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 127 54 53 23 80 94 0 = 676452 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 127 54 53 23 80 14 676452 = 4110854 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 127 54 53 23 14 0 4110854 = 4176514 := by decide +kernel
private theorem hTR_o4 : triRankFastB 127 173 54 53 23 = 4176514 := by
  apply triRankFastB_of_chunk
  rw [show 173 + 1 = 80 + 94 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 94 = 80 + 14 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 173 54 53 23 227 4 27 cML_o4 rIL_o4 767 40 241 0 0 = (901201, 7224579) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 173 54 53 23 227 4 27 cML_o4 rIL_o4 767 40 201 901201 7224579 = (4614536, 67260866) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 173 54 53 23 227 4 27 cML_o4 rIL_o4 767 40 161 4614536 67260866 = (7644110, 209358217) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 173 54 53 23 227 4 27 cML_o4 rIL_o4 767 40 121 7644110 209358217 = (9449050, 364249517) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 173 54 53 23 227 4 27 cML_o4 rIL_o4 767 40 81 9449050 364249517 = (10064035, 439352011) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 173 54 53 23 227 4 27 cML_o4 rIL_o4 767 40 41 10064035 439352011 = (10083499, 442346923) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 173 54 53 23 227 4 27 cML_o4 rIL_o4 767 40 1 10083499 442346923 = (10083499, 442346923) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 173 54 53 23 227 4 27 cML_o4 rIL_o4 767 1 0 10083499 442346923 = (10083499, 442346923) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 173 54 53 23 227 4 = (10083499, 442346923) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 54 + 227 = 40 + 241 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 241 = 40 + 201 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 201 = 40 + 161 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 161 = 40 + 121 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 121 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  exact hPK_o4_7
private theorem row_o4_ok : rowCheck win0.lo win0.hi 1 (win0.ones 4) = true := by
  change rowCheck 1641 1820 1 ⟨127, 173, 54, 53, 23, 4, 2524⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win0.o5: S=132, D=179, w=57, t=56, u=24, g=5, A=2957
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 475, 500, 525, 550, 574, 597, 619, 640, 660, 679, 697, 714, 730, 745, 759, 772, 784, 795, 805, 814, 822, 829, 835, 840, 844, 847]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825]
private theorem hMF_o5 : cFastB 57 56 24 236 56 57 = 849 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 849 = 29 := by decide +kernel
private theorem hML_o5 : buildCMid 57 56 24 236 (nmin (179 + 1) 56) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 849 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 179 57 56 24 = (128652, 13282886, 4688464) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 132 57 56 24 80 100 0 = 748337 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 132 57 56 24 80 20 748337 = 4782366 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 132 57 56 24 20 0 4782366 = 4963701 := by decide +kernel
private theorem hTR_o5 : triRankFastB 132 179 57 56 24 = 4963701 := by
  apply triRankFastB_of_chunk
  rw [show 179 + 1 = 80 + 100 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 100 = 80 + 20 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 179 57 56 24 236 5 29 cML_o5 rIL_o5 849 40 253 0 0 = (930951, 8392725) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 179 57 56 24 236 5 29 cML_o5 rIL_o5 849 40 213 930951 8392725 = (5050613, 76215987) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 179 57 56 24 236 5 29 cML_o5 rIL_o5 849 40 173 5050613 76215987 = (8594399, 238972349) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 179 57 56 24 236 5 29 cML_o5 rIL_o5 849 40 133 8594399 238972349 = (10784899, 424942289) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 179 57 56 24 236 5 29 cML_o5 rIL_o5 849 40 93 10784899 424942289 = (11638245, 529017383) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 179 57 56 24 236 5 29 cML_o5 rIL_o5 849 40 53 11638245 529017383 = (11691661, 537239515) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 179 57 56 24 236 5 29 cML_o5 rIL_o5 849 40 13 11691661 537239515 = (11691661, 537239515) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 179 57 56 24 236 5 29 cML_o5 rIL_o5 849 13 0 11691661 537239515 = (11691661, 537239515) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 179 57 56 24 236 5 = (11691661, 537239515) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 57 + 236 = 40 + 253 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 253 = 40 + 213 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 213 = 40 + 173 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 173 = 40 + 133 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 133 = 40 + 93 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 93 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  exact hPK_o5_7
private theorem row_o5_ok : rowCheck win0.lo win0.hi 1 (win0.ones 5) = true := by
  change rowCheck 1641 1820 1 ⟨132, 179, 57, 56, 24, 5, 2957⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win0.o6: S=138, D=188, w=59, t=58, u=25, g=6, A=2937
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 533, 559, 585, 610, 634, 657, 679, 700, 720, 739, 757, 774, 790, 805, 819, 832, 844, 855, 865, 874, 882, 889, 895, 900, 904, 907]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898]
private theorem hMF_o6 : cFastB 59 58 25 247 58 59 = 909 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 909 = 30 := by decide +kernel
private theorem hML_o6 : buildCMid 59 58 25 247 (nmin (188 + 1) 58) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 909 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 188 59 58 25 = (145015, 15696460, 5477875) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 138 59 58 25 80 109 0 = 733145 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 138 59 58 25 80 29 733145 = 5301076 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 138 59 58 25 29 0 5301076 = 5825886 := by decide +kernel
private theorem hTR_o6 : triRankFastB 138 188 59 58 25 = 5825886 := by
  apply triRankFastB_of_chunk
  rw [show 188 + 1 = 80 + 109 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 109 = 80 + 29 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 188 59 58 25 247 6 30 cML_o6 rIL_o6 909 40 266 0 0 = (978551, 9798388) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 188 59 58 25 247 6 30 cML_o6 rIL_o6 909 40 226 978551 9798388 = (5525142, 87320364) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 188 59 58 25 247 6 30 cML_o6 rIL_o6 909 40 186 5525142 87320364 = (9616359, 275067741) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 188 59 58 25 247 6 30 cML_o6 rIL_o6 909 40 146 9616359 275067741 = (12260059, 499712421) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 188 59 58 25 247 6 30 cML_o6 rIL_o6 909 40 106 12260059 499712421 = (13455205, 646497748) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 188 59 58 25 247 6 30 cML_o6 rIL_o6 909 40 66 13455205 646497748 = (13595261, 668286992) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 188 59 58 25 247 6 30 cML_o6 rIL_o6 909 40 26 13595261 668286992 = (13595261, 668286992) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 188 59 58 25 247 6 30 cML_o6 rIL_o6 909 26 0 13595261 668286992 = (13595261, 668286992) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 188 59 58 25 247 6 = (13595261, 668286992) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 59 + 247 = 40 + 266 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 266 = 40 + 226 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 226 = 40 + 186 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 186 = 40 + 146 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 146 = 40 + 106 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 106 = 40 + 66 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 66 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  exact hPK_o6_7
private theorem row_o6_ok : rowCheck win0.lo win0.hi 1 (win0.ones 6) = true := by
  change rowCheck 1641 1820 1 ⟨138, 188, 59, 58, 25, 6, 2937⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win0.o7: S=139, D=189, w=60, t=60, u=27, g=7, A=4215
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 601, 627, 652, 676, 699, 721, 742, 762, 781, 799, 816, 832, 847, 861, 874, 886, 897, 907, 916, 924, 931, 937, 942, 946, 949, 951]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940]
private theorem hMF_o7 : cFastB 60 60 27 249 60 60 = 952 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 952 = 30 := by decide +kernel
private theorem hML_o7 : buildCMid 60 60 27 249 (nmin (189 + 1) 60) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 952 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 189 60 60 27 = (152320, 16602166, 5887532) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 139 60 60 27 80 110 0 = 779068 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 139 60 60 27 80 30 779068 = 5583340 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 139 60 60 27 30 0 5583340 = 6164459 := by decide +kernel
private theorem hTR_o7 : triRankFastB 139 189 60 60 27 = 6164459 := by
  apply triRankFastB_of_chunk
  rw [show 189 + 1 = 80 + 110 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 110 = 80 + 30 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  exact hTR_o7_2
private theorem hPK_o7_0 : pluckerChunk 189 60 60 27 249 7 30 cML_o7 rIL_o7 952 40 269 0 0 = (978551, 10776939) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 189 60 60 27 249 7 30 cML_o7 rIL_o7 952 40 229 978551 10776939 = (5654228, 94019389) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 189 60 60 27 249 7 30 cML_o7 rIL_o7 952 40 189 5654228 94019389 = (9935256, 292968988) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 189 60 60 27 249 7 30 cML_o7 rIL_o7 952 40 149 9935256 292968988 = (12700216, 529559228) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 189 60 60 27 249 7 30 cML_o7 rIL_o7 952 40 109 12700216 529559228 = (13948042, 683582466) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 189 60 60 27 249 7 30 cML_o7 rIL_o7 952 40 69 13948042 683582466 = (14093554, 706321643) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 189 60 60 27 249 7 30 cML_o7 rIL_o7 952 40 29 14093554 706321643 = (14093554, 706321643) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 189 60 60 27 249 7 30 cML_o7 rIL_o7 952 29 0 14093554 706321643 = (14093554, 706321643) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 189 60 60 27 249 7 = (14093554, 706321643) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 60 + 249 = 40 + 269 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 269 = 40 + 229 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 229 = 40 + 189 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 189 = 40 + 149 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 149 = 40 + 109 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 109 = 40 + 69 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 69 = 40 + 29 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  exact hPK_o7_7
private theorem row_o7_ok : rowCheck win0.lo win0.hi 1 (win0.ones 7) = true := by
  change rowCheck 1641 1820 1 ⟨139, 189, 60, 60, 27, 7, 4215⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win0.o8: S=174, D=238, w=70, t=69, u=30, g=11, A=16149
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 682, 713, 744, 775, 806, 836, 865, 893, 920, 946, 971, 995, 1018, 1040, 1061, 1081, 1100, 1118, 1135, 1151, 1166, 1180, 1193, 1205, 1216, 1226, 1235, 1243, 1250, 1256, 1261, 1265, 1268]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308, 331, 354, 378, 402, 427, 452, 478, 504, 531, 558, 586, 614, 643, 672, 702, 732, 763, 794, 826, 858, 891, 924, 958, 992, 1027, 1062, 1098, 1134, 1171, 1208, 1246]
private theorem hMF_o8 : cFastB 70 69 30 308 69 70 = 1270 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 1270 = 35 := by decide +kernel
private theorem hML_o8 : buildCMid 70 69 30 308 (nmin (238 + 1) 69) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 11 1270 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 238 70 69 30 = (259115, 35226430, 11660910) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 174 70 69 30 80 159 0 = 700085 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 174 70 69 30 80 79 700085 = 6475603 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 174 70 69 30 79 0 6475603 = 13185583 := by decide +kernel
private theorem hTR_o8 : triRankFastB 174 238 70 69 30 = 13185583 := by
  apply triRankFastB_of_chunk
  rw [show 238 + 1 = 80 + 159 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 159 = 80 + 79 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  exact hTR_o8_2
private theorem hPK_o8_0 : pluckerChunk 238 70 69 30 308 11 35 cML_o8 rIL_o8 1270 40 338 0 0 = (1246301, 18700148) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 238 70 69 30 308 11 35 cML_o8 rIL_o8 1270 40 298 1246301 18700148 = (8244344, 158184011) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 238 70 69 30 308 11 35 cML_o8 rIL_o8 1270 40 258 8244344 158184011 = (16345469, 514384262) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 238 70 69 30 308 11 35 cML_o8 rIL_o8 1270 40 218 16345469 514384262 = (22445069, 1020570962) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 238 70 69 30 308 11 35 cML_o8 rIL_o8 1270 40 178 22445069 1020570962 = (26512669, 1518861662) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 238 70 69 30 308 11 35 cML_o8 rIL_o8 1270 40 138 26512669 1518861662 = (28550054, 1847016794) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 238 70 69 30 308 11 35 cML_o8 rIL_o8 1270 40 98 28550054 1847016794 = (28921614, 1919843337) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 238 70 69 30 308 11 35 cML_o8 rIL_o8 1270 40 58 28921614 1919843337 = (28921614, 1919843337) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 238 70 69 30 308 11 35 cML_o8 rIL_o8 1270 40 18 28921614 1919843337 = (28921614, 1919843337) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 238 70 69 30 308 11 35 cML_o8 rIL_o8 1270 18 0 28921614 1919843337 = (28921614, 1919843337) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 238 70 69 30 308 11 = (28921614, 1919843337) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 70 + 308 = 40 + 338 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 338 = 40 + 298 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 298 = 40 + 258 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 258 = 40 + 218 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 218 = 40 + 178 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 178 = 40 + 138 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 138 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  exact hPK_o8_9
private theorem row_o8_ok : rowCheck win0.lo win0.hi 1 (win0.ones 8) = true := by
  change rowCheck 1641 1820 1 ⟨174, 238, 70, 69, 30, 11, 16149⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win0.h0: S=50, D=68, w=21, t=21, u=9, g=1, A=85
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 94, 102, 109, 115, 120, 124, 127, 129]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129]
private theorem hMF_h0 : cFastB 21 21 9 89 21 21 = 130 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 130 = 11 := by decide +kernel
private theorem hML_h0 : buildCMid 21 21 9 89 (nmin (68 + 1) 21) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 130 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 68 21 21 9 = (7605, 297050, 101530) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 50 21 21 9 69 0 0 = 112531 := by decide +kernel
private theorem hTR_h0 : triRankFastB 50 68 21 21 9 = 112531 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 68 21 21 9 89 1 11 cML_h0 rIL_h0 130 40 70 0 0 = (173705, 1382047) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 68 21 21 9 89 1 11 cML_h0 rIL_h0 130 40 30 173705 1382047 = (277175, 4713436) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 68 21 21 9 89 1 11 cML_h0 rIL_h0 130 30 0 277175 4713436 = (277795, 4751273) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 68 21 21 9 89 1 = (277795, 4751273) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 21 + 89 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  exact hPK_h0_2
private theorem row_h0_ok : rowCheck win0.lo win0.hi 2 (win0.h0) = true := by
  change rowCheck 1641 1820 2 ⟨50, 68, 21, 21, 9, 1, 85⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win0.h1: S=113, D=153, w=50, t=49, u=23, g=14, A=134
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 419, 441, 462, 482, 501, 519, 536, 552, 567, 581, 594, 606, 617, 627, 636, 644, 651, 657, 662, 666, 669]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526, 555, 585, 615, 646]
private theorem hMF_h1 : cFastB 50 49 23 203 49 50 = 671 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 671 = 25 := by decide +kernel
private theorem hML_h1 : buildCMid 50 49 23 203 (nmin (153 + 1) 49) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 14 671 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 153 50 49 23 = (86584, 7666652, 2786164) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 113 50 49 23 80 74 0 = 711084 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 113 50 49 23 74 0 711084 = 2855589 := by decide +kernel
private theorem hTR_h1 : triRankFastB 113 153 50 49 23 = 2855589 := by
  apply triRankFastB_of_chunk
  rw [show 153 + 1 = 80 + 74 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  exact hTR_h1_1
private theorem hPK_h1_0 : pluckerChunk 153 50 49 23 203 14 25 cML_h1 rIL_h1 671 40 213 0 0 = (722701, 13028419) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 153 50 49 23 203 14 25 cML_h1 rIL_h1 671 40 173 722701 13028419 = (3241312, 89278262) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 153 50 49 23 203 14 25 cML_h1 rIL_h1 671 40 133 3241312 89278262 = (4856772, 197527482) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 153 50 49 23 203 14 25 cML_h1 rIL_h1 671 40 93 4856772 197527482 = (5410717, 254996682) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 153 50 49 23 203 14 25 cML_h1 rIL_h1 671 40 53 5410717 254996682 = (5421113, 256418577) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 153 50 49 23 203 14 25 cML_h1 rIL_h1 671 40 13 5421113 256418577 = (5421113, 256418577) := by decide +kernel
private theorem hPK_h1_6 : pluckerChunk 153 50 49 23 203 14 25 cML_h1 rIL_h1 671 13 0 5421113 256418577 = (5421113, 256418577) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 153 50 49 23 203 14 = (5421113, 256418577) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 50 + 203 = 40 + 213 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 213 = 40 + 173 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 173 = 40 + 133 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 133 = 40 + 93 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 93 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_5]
  exact hPK_h1_6
private theorem row_h1_ok : rowCheck win0.lo win0.hi 2 (win0.h1) = true := by
  change rowCheck 1641 1820 2 ⟨113, 153, 50, 49, 23, 14, 134⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win0_ok : windowCheck win0 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
